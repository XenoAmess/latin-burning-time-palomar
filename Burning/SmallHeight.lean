module

public import Burning.HeightMono

@[expose] public section

/-!
Lower bounds for short blocks. Fixing the lift index z leaves a minimum
of two affine functions of the integer q. Testing the nearest integers to
their crossing suffices for the bounds used in the deadline estimates.
-/

namespace Burning
variable {p : ℕ}

theorem ht_two_lower (hp : 5 ≤ p) : ((p : ℤ)-1)/2 ≤ ht p 2 := by
  have h := height_bound (a := 2) (m := 0)
    (show RangeQ p ((p : ℤ)/2) from ⟨by omega, by omega⟩) 1
  simp only [Nat.cast_ofNat, zero_add, mul_one] at h
  unfold ht
  omega

theorem ht_three_lower (hp : 5 ≤ p) : 2*(p : ℤ)/3 ≤ ht p 3 := by
  have h := height_bound (a := 3) (m := 0)
    (show RangeQ p (((p : ℤ)+2)/3) from ⟨by omega, by omega⟩) 1
  simp only [Nat.cast_ofNat, zero_add, mul_one] at h
  unfold ht
  omega

theorem gt_three_lower (hp : 5 ≤ p) : 2*((p : ℤ)+1)/3 ≤ gt p 3 := by
  have h := height_bound (a := 3) (m := 1)
    (show RangeQ p (((p : ℤ)+3)/3) from ⟨by omega, by omega⟩) 1
  simp only [Nat.cast_ofNat, mul_one] at h
  unfold gt
  omega

theorem ht_four_lower (hp : 5 ≤ p) : (p : ℤ)-1 ≤ ht p 4 := by
  have h := height_bound (a := 4) (m := 0)
    (show RangeQ p ((p : ℤ)/2) from ⟨by omega, by omega⟩) 2
  simp only [Nat.cast_ofNat, zero_add] at h
  unfold ht
  omega

theorem ht_five_lower (hp : 5 ≤ p) : 6*((p : ℤ)-1) ≤ 5*ht p 5 := by
  have lo := height_bound (a := 5) (m := 0)
    (show RangeQ p (2*(p : ℤ)/5) from ⟨by omega, by omega⟩) 2
  have hi := height_bound (a := 5) (m := 0)
    (show RangeQ p ((2*(p : ℤ)+4)/5) from ⟨by omega, by omega⟩) 2
  simp only [Nat.cast_ofNat, zero_add] at lo hi
  unfold ht
  omega

theorem ht_five_five : 6 ≤ ht 5 5 := by
  unfold ht
  exact height_bound (show RangeQ 5 2 from ⟨by decide, by decide⟩) 2

theorem ht_seven_five : 8 ≤ ht 7 5 := by
  unfold ht
  exact height_bound (show RangeQ 7 3 from ⟨by decide, by decide⟩) 2

end Burning
