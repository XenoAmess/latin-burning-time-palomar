module

public import Burning.Basic

@[expose] public section

/-!
After the first propagation step every vertex already present can be derived
again at the next step. The resulting recurrence has an exact sumset solution.
-/

open scoped Pointwise
namespace Burning

theorem diag_succ (n : ℕ) : diag (n+1) = 2 * off n := rfl

private theorem coeff_identity (n : ℕ) :
    diag n + 2 * off n = 2^n ∧ diag n + 2 * (n%2) = off n + 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have e : off (n+1) = diag n + off n := by
      rw [off, pow_succ]
      omega
    rw [diag_succ, e, pow_succ]
    omega

theorem off_succ (n : ℕ) : off (n+1) = diag n + off n := by
  have h := coeff_identity n
  rw [off, pow_succ]
  omega

theorem diag_add_two_off (n : ℕ) : diag n + 2 * off n = 2^n :=
  (coeff_identity n).1

theorem diag_parity (n : ℕ) : diag n + 2 * (n%2) = off n + 1 :=
  (coeff_identity n).2

variable {G : Type*} [AddCommGroup G] {A B C : Set G}

private theorem initial_subset (A B C : Set G) (t : ℕ) : A ⊆ burn A B C t := by
  induction t with
  | zero => rw [burn]
  | succ t ih => rw [burn]; exact ih.trans Set.subset_union_left

/-- Once the first round is over, the union with the preceding round is redundant. -/
theorem burn_step (h : two A B C) (n : ℕ) :
    burn A B C (n+2) = -(burn B C A (n+1) + burn C A B (n+1)) := by
  rw [burn]
  apply Set.union_eq_right.mpr
  simp only [burn]
  refine Set.union_subset ?_ (Set.neg_subset_neg.mpr
    (Set.add_subset_add Set.subset_union_left Set.subset_union_left))
  have aux : B.Nonempty ∨ C.Nonempty := by
    rcases h with h | h | h
    · exact Or.inl h.2
    · exact Or.inl h.1
    · exact Or.inr h.1
  intro x hx
  apply Set.mem_neg.mpr
  apply Set.mem_add.mpr
  rcases aux with ⟨b, hb⟩ | ⟨c, hc⟩
  · have hb' := initial_subset B C A n hb
    refine ⟨b, Or.inl hb', -(x+b),
      Or.inr (Set.neg_mem_neg.mpr (Set.add_mem_add hx hb')), ?_⟩
    rw [neg_add_rev, add_neg_cancel_left]
  · have hc' := initial_subset C A B n hc
    refine ⟨-(c+x), Or.inr (Set.neg_mem_neg.mpr (Set.add_mem_add hc' hx)),
      c, Or.inl hc', ?_⟩
    rw [neg_add_rev, neg_add_cancel_right]

theorem frontier (h : two A B C) (n : ℕ) :
    (if n%2 = 0 then burn A B C (n+1) else -(burn A B C (n+1))) =
      diag n • (A ∪ -(B+C)) + off n • (B ∪ -(C+A)) + off n • (C ∪ -(A+B)) := by
  induction n generalizing A B C with
  | zero =>
    have ho : off 0 = 0 := rfl
    simp only [burn, diag, ho, one_smul, zero_smul, add_zero, ite_true]
  | succ n ih =>
    have h₁ := ih (A := B) (B := C) (C := A) (Or.rotate h)
    have h₂ := ih (A := C) (B := A) (C := B) (Or.rotate (Or.rotate h))
    rw [burn_step h n, diag_succ, off_succ, two_mul, add_nsmul, add_nsmul, add_nsmul]
    by_cases hn : n%2 = 0
    · have hn' : (n+1)%2 ≠ 0 := by omega
      rw [ite_eq_right hn', neg_neg]
      rw [ite_eq_left hn] at h₁ h₂
      rw [h₁, h₂]
      ac_rfl
    · have hn' : (n+1)%2 = 0 := by omega
      rw [ite_eq_left hn', neg_add]
      rw [ite_eq_right hn] at h₁ h₂
      rw [h₁, h₂]
      ac_rfl

theorem burn_eq_univ_iff (h : two A B C) (n : ℕ) :
    burn A B C (n+1) = Set.univ ↔
      diag n • (A ∪ -(B+C)) + off n • (B ∪ -(C+A)) + off n • (C ∪ -(A+B)) = Set.univ := by
  rw [← frontier h n]
  split
  · rfl
  · exact ⟨fun e => by rw [e, Set.neg_univ], fun e => by
      rw [← neg_neg (burn A B C (n+1)), e, Set.neg_univ]⟩

end Burning
