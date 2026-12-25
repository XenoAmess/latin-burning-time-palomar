module

public import Burning.WindowDefs

@[expose] public section
namespace Burning

/-- An empty first part forces a lower bound from the larger of the
other two parts. Below the upper cutoff this leaves only small sizes. -/
theorem empty_window {p N b c n : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (h : Allocation N 0 b c) (hd : Deadline p 0 b c n) :
    scale p*((N:ℤ)-3) ≤ (p:ℤ)*2^n ∧
      ((p:ℤ)*2^n < scale p*((N:ℤ)+7) → (N:ℤ) < 27*p) := by
  obtain ⟨_,hbc,hb,hN⟩ := h
  have hc : 0 < c := by omega
  have hp' : (5:ℤ) ≤ p := by omega
  have hA := scale_pos hp
  have hscale : (p:ℤ) ≤ scale p := by nlinarith only [scale_eq hp,hp']
  have hhalf : 3*scale p ≤ 4*halfProd p := by
    rw [scale_eq hp]
    exact (halfProd_bounds p).1
  have hslow := (empty_deadline hbc).mp hd
  have hgt : ht p c ≤ gt p c := (height_shift (p:=p) c 0).1
  have htD : 3*ht p c - 1 ≤ (2:ℤ)^n := by
    unfold Slow at hslow
    split at hslow <;> omega
  have hgap : 9*scale p*((N:ℤ)-2) - 8*p ≤ 8*(p:ℤ)*2^n := by
    have hu := mul_le_mul_of_nonneg_left htD (by omega : (0:ℤ) ≤ p)
    have hv := mul_le_mul_of_nonneg_left hhalf (by omega : (0:ℤ) ≤ (c:ℤ)-1)
    have hw := mul_le_mul_of_nonneg_left
      (show (N:ℤ)-2 ≤ 2*((c:ℤ)-1) by omega) hA.le
    linarith only [hu,hv,hw,ht_lower (p:=p) c hc]
  constructor
  · have hn := mul_le_mul_of_nonneg_left (show (2:ℤ) ≤ N by omega) hA.le
    linarith only [hgap,hscale,hn]
  · intro hfail
    have hn : (N:ℤ) < 82 := by
      by_contra hbad
      have ht := mul_le_mul_of_nonneg_left (show (82:ℤ) ≤ N by omega) hA.le
      linarith only [hgap,hscale,hfail,ht]
    omega

/-- The gap between extreme block sizes is small whenever a successful
positive allocation lies below the upper cutoff. -/
theorem balance_gap {p N a b c n : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (h : Allocation N a b c)
    (hpos : 8*scale p*((N:ℤ)-3) + (p:ℤ)*((c:ℤ)-a) ≤ 8*(p:ℤ)*2^n)
    (hfail : (p:ℤ)*2^n < scale p*((N:ℤ)+7)) : (c:ℤ)-a < 27*p := by
  rw [← h.2.2.2] at hpos hfail
  by_contra hbad
  have hprod := mul_le_mul_of_nonneg_left
    (show (27:ℤ)*p ≤ (c:ℤ)-a by omega) (by omega : (0:ℤ) ≤ p)
  linarith only [hprod,hpos,hfail,scale_eq hp, sq_nonneg (p:ℤ)]

end Burning
