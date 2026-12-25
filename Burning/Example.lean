module

public import Burning.Common

@[expose] public section

namespace Burning

/-- Pointwise bounds at the same tilt 7 for all three block sizes. -/
private def caps (d k q : ℤ) : Prop :=
  topLine 11 11 d k q - q*7 ≤ max 12 (15-k) ∧
  topLine 11 12 d k q - q*7 ≤ min 16 (22-k) ∧
  topLine 11 13 d k q - q*7 ≤ max 16 (min 20 (22-k))

private instance (d k q : ℤ) : Decidable (caps d k q) := by
  unfold caps
  infer_instance

private theorem cap_table : ∀ k : Fin 11, ∀ q : Fin 12,
    caps 42 k.val q.val ∧ caps 43 k.val q.val := by
  decide +kernel

private theorem cap_bounds (k q : ℤ) (hk : 0 ≤ k) (hk' : k < 11) (hq : RangeQ 11 q) :
    caps 42 k q ∧ caps 43 k q := by
  obtain ⟨h₁,h₂⟩ := hq
  have t := cap_table ⟨k.toNat, by omega⟩ ⟨q.toNat, by omega⟩
  simpa only [Int.toNat_of_nonneg hk, Int.toNat_of_nonneg h₁] using t

/-- The three cyclic orders of the unequal allocation pass the deadline. -/
theorem eleven_pass : AllCheck 11 11 12 13 42 43 43 ∧
    AllCheck 11 12 13 11 42 43 43 ∧ AllCheck 11 13 11 12 42 43 43 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    intro k hk hk' i j l hi hj hl _ <;>
    refine ⟨7, ?_⟩ <;>
    have hi' := (cap_bounds k i hk hk' hi).1 <;>
    have hj' := (cap_bounds k j hk hk' hj).2 <;>
    have hl' := (cap_bounds k l hk hk' hl).2 <;>
    unfold caps at hi' hj' hl' <;>
    simp only [Nat.cast_ofNat] <;>
    omega

/-- A single triple has total slope 11, leaving a deficit independent of x. -/
theorem eleven_fail : ¬ AllCheck 11 12 12 12 42 43 43 := by
  intro h
  obtain ⟨x,_,_,_,hx⟩ := h 6 (by decide) (by decide) 3 4 4
    (by unfold RangeQ; decide) (by unfold RangeQ; decide) (by unfold RangeQ; decide) (by decide)
  have hi : topLine 11 12 42 6 3 = 36 := by decide +kernel
  have hj : topLine 11 12 43 6 4 = 44 := by decide +kernel
  simp only [Nat.cast_ofNat] at hx
  rw [hi, hj, show (11 : ℤ)-3-4-4 = 0 by decide, zero_mul] at hx
  omega

end Burning
