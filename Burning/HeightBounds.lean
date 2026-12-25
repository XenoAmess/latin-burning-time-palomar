module

public import Burning.Height
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Burning

/-- Maximum of the product of two nonnegative integers with sum p. -/
def halfProd (p : ℕ) : ℤ := ((p:ℤ)/2)*((p:ℤ)-((p:ℤ)/2))

theorem halfProd_bounds (p : ℕ) :
    (p:ℤ)^2-1 ≤ 4*halfProd p ∧ 4*halfProd p ≤ (p:ℤ)^2 := by
  unfold halfProd
  rcases (show (p:ℤ) = 2*((p:ℤ)/2) ∨ (p:ℤ) = 2*((p:ℤ)/2) + 1 by omega) with h | h
  · have he : 4 * ((p:ℤ)/2 * (p - (p:ℤ)/2)) = (p:ℤ)^2 := by
      nlinarith [congrArg (fun z : ℤ => z^2) h]
    omega
  · have he : 4 * ((p:ℤ)/2 * (p - (p:ℤ)/2)) = (p:ℤ)^2 - 1 := by
      nlinarith [congrArg (fun z : ℤ => z^2) h]
    omega

theorem le_halfProd (p : ℕ) (q : ℤ) : q*(p-q) ≤ halfProd p := by
  have h := (halfProd_bounds p).1
  have he : 4 * (q*(p-q)) ≤ (p:ℤ)^2 := by nlinarith [sq_nonneg ((p:ℤ)-2*q)]
  omega

variable {p : ℕ} [NeZero p]

/-- The remainder correction costs at most one coordinate. -/
theorem topLine_scaled_bounds (n : ℕ) (d k q : ℤ) (hq : RangeQ p q) :
    ((n:ℤ)-1)*(q*(p-q)) + q*(d-k) ≤ (p:ℤ)*topLine p n d k q ∧
    (p:ℤ)*topLine p n d k q ≤ (n:ℤ)*(q*(p-q)) + q*(d-k) := by
  have hp : (0:ℤ) < p := Int.natCast_pos.mpr (NeZero.pos _)
  let s := (n:ℤ)*q - d + k
  let L := s / p
  let r := s % p
  have hr : 0 ≤ r := Int.emod_nonneg s hp.ne'
  have hr' : r < p := Int.emod_lt_of_pos s hp
  have hs : r + p*L = (n:ℤ)*q - d + k := Int.emod_add_mul_ediv s p
  have he : (p:ℤ)*topLine p n d k q =
      (n:ℤ)*(q*(p-q)) + q*(d-k) - (p*min r q - q*r) := by
    change (p:ℤ)*(n*q-q*L-min r q) = _
    calc
      _ = (n:ℤ)*(q*(p-q)) + q*(n*q - (r+p*L)) - (p*min r q-q*r) := by ring
      _ = _ := by rw [hs]; ring
  have hb : 0 ≤ p*min r q - q*r ∧ p*min r q - q*r ≤ q*(p-q) := by
    rcases le_total r q with h|h
    · rw [min_eq_left h]
      constructor
      · exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right hq.2 hr)
      · nlinarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hq.2)]
    · rw [min_eq_right h]
      constructor
      · nlinarith only [mul_le_mul_of_nonneg_left hr'.le hq.1]
      · nlinarith only [mul_le_mul_of_nonneg_left h hq.1]
  rw [he, sub_mul, one_mul]
  omega

theorem ht_upper (n : ℕ) (_hn : 0<n) : (p:ℤ)*ht p n ≤ (n:ℤ)*halfProd p := by
  obtain ⟨q,hq,he⟩ := (height_spec p n 0).2
  unfold ht
  rw [← he]
  have hu := (topLine_scaled_bounds n 0 0 q hq).2
  rw [sub_zero, mul_zero, add_zero] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left (le_halfProd p q) (by omega))

theorem ht_lower (n : ℕ) (_hn : 0<n) : ((n:ℤ)-1)*halfProd p ≤ (p:ℤ)*ht p n := by
  have hq : RangeQ p ((p:ℤ)/2) := ⟨by omega, by omega⟩
  have hl := (topLine_scaled_bounds n 0 0 _ hq).1
  rw [sub_zero, mul_zero, add_zero] at hl
  exact hl.trans (mul_le_mul_of_nonneg_left ((height_spec p n 0).1 _ hq) (by omega))

theorem ht_coarse (n : ℕ) (hn : 0<n) : 4*ht p n ≤ (n:ℤ)*p := by
  have hp : (0:ℤ) < p := Int.natCast_pos.mpr (NeZero.pos _)
  apply le_of_mul_le_mul_left _ hp
  nlinarith only [ht_upper (p:=p) n hn,
    mul_le_mul_of_nonneg_left (halfProd_bounds p).2 (show (0:ℤ) ≤ n by omega)]

theorem ht_one : ht p 1 = 0 := by
  have hp : (0:ℤ) < p := Int.natCast_pos.mpr (NeZero.pos _)
  obtain ⟨q,⟨h₁,h₂⟩,he⟩ := (height_spec p 1 0).2
  unfold ht
  rw [← he]
  simp only [topLine, Nat.cast_one, one_mul, sub_zero, add_zero]
  rcases h₂.eq_or_lt with h | h
  · rw [h, Int.ediv_self hp.ne', Int.emod_self, min_eq_left hp.le]
    ring
  · rw [Int.ediv_eq_zero_of_lt h₁ h, Int.emod_eq_of_lt h₁ h, min_self]
    ring

end Burning
