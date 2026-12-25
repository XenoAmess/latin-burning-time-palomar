module

public import Burning.Units
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

open scoped Pointwise
namespace Burning

variable {I : Type} [Fintype I]

/-- Hamming weight of a single colour block. -/
def wt (x : I → ZMod 2) : ℕ := (Finset.univ.filter fun i => x i ≠ 0).card

theorem wt_le (x : I → ZMod 2) : wt x ≤ Fintype.card I :=
  Finset.card_le_univ _

theorem wt_eq_sum_val (x : I → ZMod 2) : wt x = ∑ i, (x i).val := by
  unfold wt
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  split
  · rename_i hi
    have h : (x i).val ≠ 0 := by
      intro he
      apply hi
      rw [← ZMod.natCast_zmod_val (x i), he, Nat.cast_zero]
    have := (x i).val_lt
    omega
  · rename_i hi
    simp [not_ne_iff.mp hi]

theorem wt_sum (x : I → ZMod 2) : (∑ i, x i) = (wt x : ZMod 2) := by
  simp only [wt_eq_sum_val, Nat.cast_sum, ZMod.natCast_zmod_val]

theorem exists_wt (I : Type) [DecidableEq I] [Fintype I] (n : ℕ)
    (h : n ≤ Fintype.card I) : ∃ x : I → ZMod 2, wt x = n := by
  obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset I)) h
  refine ⟨fun i => if i ∈ s then 1 else 0, ?_⟩
  rw [wt, ← hs]
  congr 1
  ext i
  by_cases h : i ∈ s <;> simp [h]

omit [Fintype I] in
private theorem neg_blocks (S : Set (I → ZMod 2)) : -S = S := by
  ext x
  have h : -x = x := funext fun i => ZMod.neg_eq_self_mod_two (x i)
  rw [Set.mem_neg, h]

/-- Every nonzero coordinate needs one slot. Additional slots can be paired
in any nonempty block. In an empty block only a total of zero is possible. -/
theorem weight_iff [DecidableEq I] (x : I → ZMod 2) (u v : ℕ) :
    x ∈ u • units 2 I + -(v • units 2 I) ↔
      wt x ≤ u+v ∧ wt x % 2 = (u+v)%2 ∧ (Nonempty I ∨ u+v = 0) := by
  rw [neg_blocks, ← add_nsmul, units_iff, ← ZMod.natCast_eq_natCast_iff']
  constructor
  · rintro ⟨a, ha, hx⟩
    rw [← ha]
    refine ⟨?_, ?_, ?_⟩
    · rw [wt_eq_sum_val]
      apply Finset.sum_le_sum
      intro i _
      rw [hx i, ZMod.val_natCast]
      exact Nat.mod_le _ _
    · rw [← wt_sum, Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ => hx i
    · by_cases h : Nonempty I
      · exact .inl h
      · let _ : IsEmpty I := not_nonempty_iff.mp h
        exact .inr (by simp)
  · rintro ⟨h, hp, hi⟩
    rcases hi with hj | hzero
    · obtain ⟨j⟩ := hj
      let d := u+v - wt x
      have hd : (d : ZMod 2) = 0 := by
        dsimp [d]
        rw [Nat.cast_sub h, hp, sub_self]
      refine ⟨fun i => (x i).val + if i = j then d else 0, ?_, ?_⟩
      · rw [Finset.sum_add_distrib, ← wt_eq_sum_val]
        simpa [d] using Nat.add_sub_of_le h
      · intro i
        by_cases he : i = j <;> simp [he, hd]
    · refine ⟨fun i => (x i).val, ?_, fun i => (ZMod.natCast_zmod_val _).symm⟩
      rw [← wt_eq_sum_val]
      omega

end Burning
