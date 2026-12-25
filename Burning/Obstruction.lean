module

public import Burning.WindowDefs

@[expose] public section
namespace Burning

variable {p N a b c n : ℕ} [Fact p.Prime]

/-- At total slope p the certificate variable cancels. -/
private theorem full_slope_bound {d e f : ℕ} (h : AllCheck p a b c d e f)
    {i j l : ℤ} (hi : RangeQ p i) (hj : RangeQ p j) (hl : RangeQ p l)
    (hs : i+j+l = p) :
    ((a:ℤ)-1)*wtQ p i + ((b:ℤ)-1)*wtQ p j + ((c:ℤ)-1)*wtQ p l +
      (i*d+j*e+l*f) ≤ (p:ℤ)*(d+e+f) := by
  have hp : (0:ℤ) < p := Int.natCast_pos.mpr (Fact.out : p.Prime).pos
  obtain ⟨x, _, _, _, hx⟩ := h 0 le_rfl hp i j l hi hj hl hs.le
  rw [show (p:ℤ)-i-j-l = 0 by omega, zero_mul, add_zero, sub_zero] at hx
  have ea := (topLine_scaled_bounds a d 0 i hi).1
  have eb := (topLine_scaled_bounds b e 0 j hj).1
  have ec := (topLine_scaled_bounds c f 0 l hl).1
  unfold wtQ
  linarith only [ea, eb, ec, mul_le_mul_of_nonneg_left hx hp.le]

/-- Rotate the target and slopes together. Each slope sees each of the
three slot counts once, so their combined contribution is exactly pD. -/
private theorem rotate_slope_bound (ha : 0 < a) (hd : Deadline p a b c n)
    {i j l : ℤ} (hi : RangeQ p i) (hj : RangeQ p j) (hl : RangeQ p l)
    (hs : i+j+l = p) :
    3*(((a:ℤ)-1)*wtQ p i + ((b:ℤ)-1)*wtQ p j + ((c:ℤ)-1)*wtQ p l)
      ≤ 2*(p:ℤ)*2^n := by
  simp only [Deadline, ite_eq_right ha.ne'] at hd
  have h₁ := full_slope_bound hd.1 hi hj hl hs
  have h₂ := full_slope_bound hd.2.1 hj hl hi (by omega)
  have h₃ := full_slope_bound hd.2.2 hl hi hj (by omega)
  have e : (diag n:ℤ)+off n+off n = 2^n := by
    have e' := congrArg (fun x : ℕ => (x:ℤ)) (diag_add_two_off n)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] at e'
    omega
  rw [← e]
  have r := congrArg (fun x : ℤ => x*((diag n:ℤ)+off n+off n)) hs
  linarith only [h₁, h₂, h₃, r]

/-- The gap between the two adjacent critical weights charges the spread
of a successful positive allocation. -/
theorem positive_obstruction (hp : 5 ≤ p) (h : Allocation N a b c)
    (ha : 0 < a) (hd : Deadline p a b c n) :
    8*scale p*((N:ℤ)-3) + (p:ℤ)*((c:ℤ)-a) ≤ 8*(p:ℤ)*2^n := by
  let q := (p:ℤ)/3
  have hq : RangeQ p q := ⟨by omega, by omega⟩
  have hr : RangeQ p (q+1) := ⟨by omega, by omega⟩
  have gap : (p:ℤ) ≤ 4*(wtQ p (q+1)-wtQ p q) := by
    have he : wtQ p (q+1)-wtQ p q = (p:ℤ)-2*q-1 := by unfold wtQ; ring
    rw [he]
    rcases scale_cases hp with e|e <;> omega
  obtain ⟨hab,hbc,_,hs⟩ := h
  have eN : (N:ℤ) = a + (b:ℤ) + c := by omega
  have hscale := scale_eq hp
  rcases scale_cases hp with e|e
  · have eq : (p:ℤ) = 3*q+1 := e
    have h₁ := rotate_slope_bound ha hd hq hq hr (by omega)
    have h₂ : 2*wtQ p q + wtQ p (q+1) = 2*scale p := by
      unfold wtQ
      linarith only [hscale, congrArg (fun x : ℤ => x^2) eq,
        congrArg (fun x : ℤ => x*q) eq, eq]
    have h₃ := mul_le_mul_of_nonneg_right gap
      (show (0:ℤ) ≤ 3*c-N by omega)
    have h₄ := mul_le_mul_of_nonneg_left (show (c:ℤ)-a ≤ 3*c-N by omega)
      (show (0:ℤ) ≤ p by omega)
    rw [eN] at h₃ h₄ ⊢
    linarith only [h₁, h₃, h₄, congrArg (fun x : ℤ => x*((a:ℤ)+b+c-3)) h₂]
  · have eq : (p:ℤ) = 3*q+2 := e
    have h₁ := rotate_slope_bound ha hd hq hr hr (by omega)
    have h₂ : wtQ p q + 2*wtQ p (q+1) = 2*scale p := by
      unfold wtQ
      linarith only [hscale, congrArg (fun x : ℤ => x^2) eq,
        congrArg (fun x : ℤ => x*q) eq, eq]
    have h₃ := mul_le_mul_of_nonneg_right gap
      (show (0:ℤ) ≤ N-3*a by omega)
    have h₄ := mul_le_mul_of_nonneg_left (show (c:ℤ)-a ≤ N-3*a by omega)
      (show (0:ℤ) ≤ p by omega)
    rw [eN] at h₃ h₄ ⊢
    linarith only [h₁, h₃, h₄, congrArg (fun x : ℤ => x*((a:ℤ)+b+c-3)) h₂]

end Burning
