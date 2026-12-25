module

public import Burning.Loads

@[expose] public section

open scoped Pointwise
namespace Burning
variable {p : ℕ} [NeZero p] {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

omit [DecidableEq I] [Nonempty I] in
/-- Cut just below the top `t` residues, resolving ties arbitrarily. -/
private theorem cut (w : I → ZMod p) (t : ℕ) (ht : t ≤ Fintype.card I) :
    ∃ (q : ℕ) (s : Finset I), q ≤ p ∧ s.card = t ∧
      (∀ i ∈ s, q ≤ (w i).val) ∧ (∀ i ∉ s, (w i).val ≤ q) := by
  let above (q : ℕ) := Finset.univ.filter fun i => q < (w i).val
  let weak (q : ℕ) := Finset.univ.filter fun i => q ≤ (w i).val
  have hp : (above p).card ≤ t := by
    have he : above p = ∅ := by
      ext i
      simp [above, not_lt.mpr (w i).val_le]
    simp [he]
  have he : ∃ q, (above q).card ≤ t := ⟨p,hp⟩
  let q := Nat.find he
  have hq : q ≤ p := Nat.find_min' he hp
  have hsub : above q ⊆ weak q := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.le⟩
  have hw : t ≤ (weak q).card := by
    by_cases h : q = 0
    · simpa [weak, h] using ht
    · have hi := Nat.find_min he (show q-1 < q by omega)
      have hcut : above (q-1) = weak q := by
        ext i
        simp only [above, weak, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      rw [hcut] at hi
      omega
  obtain ⟨s, h₁, h₂, hs⟩ :=
    Finset.exists_subsuperset_card_eq hsub (Nat.find_spec he) hw
  refine ⟨q, s, hq, hs, fun i hi => (Finset.mem_filter.mp (h₂ hi)).2, ?_⟩
  intro i hi
  exact le_of_not_gt fun h => hi (h₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))

/-- An integral vector of shifts with the prescribed sum, and a supporting
slope witnessing equality coordinate by coordinate. -/
private theorem attain (w : I → ZMod p) (t : ℤ) :
    ∃ (q : ℤ) (h : I → ℤ), 0 ≤ q ∧ q ≤ p ∧ (∑ i, h i) = t ∧
      ∀ i, ((((w i).val : ℤ) - p*h i).toNat : ℤ) =
        min ((w i).val : ℤ) q - q*h i := by
  obtain ⟨j⟩ := ‹Nonempty I›
  by_cases hneg : t ≤ 0
  · refine ⟨p, fun i => if i = j then t else 0, by omega, le_rfl, by simp, ?_⟩
    intro i
    dsimp only
    have hl := (w i).val_le
    have ht : (if i = j then t else 0) ≤ 0 := by split <;> omega
    have hn := mul_nonpos_of_nonneg_of_nonpos (show (0:ℤ) ≤ p by omega) ht
    rw [min_eq_left (by omega), Int.toNat_of_nonneg (by omega)]
  by_cases hbig : Fintype.card I ≤ t
  · refine ⟨0, fun i => 1 + if i = j then t-Fintype.card I else 0,
      le_rfl, by omega, ?_, ?_⟩
    · simp [Finset.sum_add_distrib]
    · intro i
      dsimp only
      have hl := (w i).val_le
      have ht : 1 ≤ (1 : ℤ) + if i = j then t-Fintype.card I else 0 := by split <;> omega
      have hn := mul_le_mul_of_nonneg_left ht (show (0:ℤ) ≤ p by omega)
      rw [min_eq_right (by omega), Int.toNat_of_nonpos (by omega)]
      simp
  obtain ⟨q,s,hq,hs,h₁,h₂⟩ := cut w t.toNat (by omega)
  refine ⟨q, fun i => if i ∈ s then 1 else 0, by omega, by omega, ?_, ?_⟩
  · rw [Finset.sum_boole]
    have h : (Finset.univ.filter fun i => i ∈ s) = s := by ext; simp
    rw [h, hs, Int.toNat_of_nonneg (by omega)]
  · intro i
    dsimp only
    by_cases hi : i ∈ s
    · have hl := (w i).val_le
      have := h₁ i hi
      rw [ite_eq_left hi, min_eq_right (by omega), mul_one, mul_one]
      omega
    · have := h₂ i hi
      rw [ite_eq_right hi, min_eq_left (by omega), mul_zero, mul_zero]
      omega

/-- Complete an integral lift by adding equal numbers of positive and negative
copies of a fixed unit vector. -/
private theorem pad {w : I → ZMod p} {u v : ℕ} (z : I → ℤ)
    (hz : ∀ i, (z i : ZMod p) = w i)
    (he : (∑ i, z i) = (u:ℤ) - v) (hl : (∑ i, (z i).toNat) ≤ u) :
    w ∈ u • units p I + -(v • units p I) := by
  obtain ⟨j⟩ := ‹Nonempty I›
  let A := ∑ i, (z i).toNat
  let B := ∑ i, (-z i).toNat
  have hs : (A : ℤ) - B = (u:ℤ) - v := by
    unfold A B
    rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib, ← he]
    exact Finset.sum_congr rfl fun i _ => Int.toNat_sub_toNat_neg _
  change A ≤ u at hl
  let d := u-A
  rw [signed_units_iff]
  refine ⟨fun i => (z i).toNat + if i = j then d else 0,
    fun i => (-z i).toNat + if i = j then d else 0, ?_, ?_, ?_⟩
  · simp [Finset.sum_add_distrib]
    exact show A+d = u by unfold d; omega
  · simp [Finset.sum_add_distrib]
    exact show B+d = v by unfold d; omega
  · intro i
    dsimp only
    rw [Nat.cast_add, Nat.cast_add, add_sub_add_right_eq_sub, ← hz i]
    have hi := congrArg (fun a : ℤ => (a : ZMod p)) (Int.toNat_sub_toNat_neg (z i))
    simpa only [Int.cast_sub, Int.cast_natCast] using hi.symm

omit [DecidableEq I] [Nonempty I] in
private theorem lower_bound {w : I → ZMod p} {u v : ℕ} (a b : I → ℕ)
    (ha : (∑ i, a i) = u) (hb : (∑ i, b i) = v)
    (hw : ∀ i, w i = (a i : ZMod p) - b i)
    {t : ℤ} (ht : mass w - p*t = (u:ℤ) - v)
    {q : ℤ} (hq : 0 ≤ q) (hp : q ≤ p) :
    (∑ i, min ((w i).val : ℤ) q) - q*t ≤ u := by
  have hdiv (i : I) : (p : ℤ) ∣ ((w i).val : ℤ) - (a i - (b i : ℤ)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, hw i, sub_self]
  choose h hh using hdiv
  have hs : (∑ i, h i) = t := by
    apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr (NeZero.ne p))
    rw [Finset.mul_sum]
    have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hh i)
    rw [← he, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        ← Nat.cast_sum _ a, ← Nat.cast_sum _ b, ha, hb]
    unfold mass at ht
    omega
  rw [← hs, Finset.mul_sum, ← Finset.sum_sub_distrib, ← ha, Nat.cast_sum]
  apply Finset.sum_le_sum
  intro i _
  have hi := hh i
  by_cases ht : h i ≤ 0
  · have := mul_le_mul_of_nonpos_right hp ht
    omega
  · have hpos := mul_le_mul_of_nonneg_left (show 1 ≤ h i by omega) hq
    omega

/-- Dual description of the exact cost of a block of prescribed net mass. -/
theorem cost_iff {w : I → ZMod p} {d k x : ℤ} {u v : ℕ} (hv : Valid w d k)
    (he : (u : ℤ) - v = d-k-p*x) :
    w ∈ u • units p I + -(v • units p I) ↔
      ∀ q : ℤ, 0 ≤ q → q ≤ p → line w d k q - q*x ≤ u := by
  let t := (mass w - d + k) / p + x
  have ht : mass w - p*t = (u:ℤ) - v := by
    unfold t
    rw [mul_add, Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hv)]
    omega
  have hl (q : ℤ) : line w d k q - q*x =
      (∑ i, min ((w i).val : ℤ) q) - q*t := by
    unfold line t
    rw [mul_add]
    omega
  constructor
  · intro hm q hq hp
    obtain ⟨a,b,ha,hb,hw⟩ := (signed_units_iff _ _ _ _ _).mp hm
    rw [hl]
    exact lower_bound a b ha hb hw ht hq hp
  · intro hall
    obtain ⟨q,h,hq,hp,hs,hb⟩ := attain w t
    apply pad (fun i => ((w i).val : ℤ) - p*h i)
    · intro i
      simp
    · rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hs]
      exact ht
    · have hu := hall q hq hp
      rw [hl, ← hs, Finset.mul_sum, ← Finset.sum_sub_distrib] at hu
      apply (Int.ofNat_le).mp
      rw [Nat.cast_sum]
      simp only [hb]
      exact hu

end Burning
