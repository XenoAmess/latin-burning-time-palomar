module

public import Burning.Units
public import Burning.Pair
public import Mathlib.Tactic.Linarith

@[expose] public section

open scoped Pointwise
namespace Burning

variable {p : ℕ} [NeZero p] {I : Type} [Fintype I] [DecidableEq I]

private def replaceTwo {α : Type} (x : I → α) (i j : I) (a b : α) (k : I) : α :=
  if k = i then a else if k = j then b else x k

private theorem sum_without_two (x : I → ℕ) (i j : I) (hij : i ≠ j) :
    ∑ k, x k = (∑ k ∈ (Finset.univ.erase i).erase j, x k) + (x i + x j) := by
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.sum_erase_add Finset.univ x (Finset.mem_univ i),
      ← Finset.sum_erase_add _ x hj, add_assoc, add_comm (x j)]

private theorem sum_two {α : Type} (f : α → ℕ) (x : I → α) (i j : I) (hij : i ≠ j)
    (a b : α) :
    (∑ k, f (replaceTwo x i j a b k)) =
      (∑ k ∈ (Finset.univ.erase i).erase j, f (x k)) + (f a + f b) := by
  rw [sum_without_two (fun k => f (replaceTwo x i j a b k)) i j hij]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨hkj, hki⟩ := Finset.mem_erase.mp hk
    simp [replaceTwo, hkj, (Finset.mem_erase.mp hki).1]
  · simp [replaceTwo, hij.symm]

private theorem sum_replaceTwo (x : I → ℕ) (i j : I) (hij : i ≠ j)
    (a b : ℕ) (h : a + b = x i + x j) :
    (∑ k, replaceTwo x i j a b k) = ∑ k, x k := by
  rw [sum_without_two x i j hij, ← h]
  exact sum_two id x i j hij a b

private theorem squares_decrease (r s : ℕ) (h : r+1 < s) :
    (r+1)^2 + (s-1)^2 < r^2 + s^2 := by
  have hs : s = (s - 1) + 1 := by omega
  have hrs : r < s - 1 := by omega
  conv => rhs; rw [hs]
  nlinarith

private theorem unsmooth_step (x : I → ZMod p) (i j : I) (hij : i ≠ j)
    (h : (x i).val + 1 < (x j).val) (u v : ℕ) :
    replaceTwo x i j (↑((x i).val + 1 : ℕ)) (↑((x j).val - 1 : ℕ)) ∈
      u • units p I + -(v • units p I) → x ∈ u • units p I + -(v • units p I) := by
  rw [signed_units_iff, signed_units_iff]
  rintro ⟨a, b, ha, hb, hab⟩
  have hi : (a i : ZMod p) - b i = ↑((x i).val + 1 : ℕ) := by
    simpa [replaceTwo] using (hab i).symm
  have hj : (a j : ZMod p) - b j = ↑((x j).val - 1 : ℕ) := by
    simpa [replaceTwo, hij.symm] using (hab j).symm
  obtain ⟨A, C, B, D, hac, hbd, hr, hs⟩ := rebalance_pair h (x j).val_lt hi hj
  refine ⟨replaceTwo a i j A C, replaceTwo b i j B D,
    (sum_replaceTwo _ _ _ hij _ _ hac).trans ha,
    (sum_replaceTwo _ _ _ hij _ _ hbd).trans hb, ?_⟩
  intro k
  by_cases hki : k = i
  · subst k
    simpa [replaceTwo] using hr.symm
  by_cases hkj : k = j
  · subst k
    simpa [replaceTwo, hij.symm] using hs.symm
  simpa [replaceTwo, hki, hkj] using hab k

/-- Keeping the total of the least nonnegative representatives fixed, one
can make a block as even as possible without enlarging its set of feasible
pairs of positive and negative slot counts. -/
theorem smooth (x : I → ZMod p) :
    ∃ y : I → ZMod p, (∀ i j, (y i).val ≤ (y j).val + 1) ∧
      (∑ i, (y i).val) = (∑ i, (x i).val) ∧
      ∀ u v : ℕ, y ∈ u • units p I + -(v • units p I) →
        x ∈ u • units p I + -(v • units p I) := by
  induction x using WellFounded.induction
      (measure (fun z : I → ZMod p => ∑ k, (z k).val ^ 2)).wf with
  | h x ih =>
    by_cases hbal : ∀ i j, (x i).val ≤ (x j).val + 1
    · exact ⟨x, hbal, rfl, fun _ _ hx => hx⟩
    obtain ⟨j, hj⟩ := not_forall.mp hbal
    obtain ⟨i, hi⟩ := not_forall.mp hj
    have h : (x i).val + 1 < (x j).val := not_le.mp hi
    have hij : i ≠ j := by
      rintro rfl
      omega
    let a : ZMod p := ↑((x i).val + 1 : ℕ)
    let b : ZMod p := ↑((x j).val - 1 : ℕ)
    let z := replaceTwo x i j a b
    have ha : a.val = (x i).val + 1 := ZMod.val_natCast_of_lt (h.trans (x j).val_lt)
    have hb : b.val = (x j).val - 1 :=
      ZMod.val_natCast_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (x j).val_lt)
    have hsum : (∑ k, (z k).val) = ∑ k, (x k).val := by
      rw [sum_two ZMod.val x i j hij a b, sum_without_two (fun k => (x k).val) i j hij]
      omega
    have hlt : (∑ k, (z k).val ^ 2) < ∑ k, (x k).val ^ 2 := by
      rw [sum_two (fun w => w.val ^ 2) x i j hij a b,
          sum_without_two (fun k => (x k).val ^ 2) i j hij, ha, hb]
      exact Nat.add_lt_add_left (squares_decrease _ _ h) _
    obtain ⟨y, hy, he, hf⟩ := ih z hlt
    exact ⟨y, hy, he.trans hsum, fun u v hmem =>
      unsmooth_step x i j hij h u v (hf u v hmem)⟩

end Burning
