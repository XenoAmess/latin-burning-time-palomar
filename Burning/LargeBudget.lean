module

public import Burning.Height
public import Burning.HeightMono
public import Burning.HeightBounds

@[expose] public section

/-!
For seven or more seeds the same two integer estimates work at every
prime at least five. A singleton contributes exactly zero to the height,
which saves one unit of the common scale in the extreme unbalanced case.
-/

namespace Burning

private theorem scaled_gap {a b c : ℕ} {A B C H P : ℤ}
    (ha : 0 < a) (hab : a ≤ b) (hn : 7 ≤ a+b+c)
    (hp : 0 ≤ P) (ha' : A ≤ a*P) (hb' : B ≤ b*P) (hc' : C ≤ c*P)
    (hh : (((a+b+c-1 : ℕ) : ℤ)-1)*P ≤ H) (hs : a = 1 → A = 0) :
    4*P ≤ 3*H-(A+B+C)-C ∧ 8*P ≤ 6*H-3*(A+B+C) := by
  have h : ((a+b+c-1 : ℕ) : ℤ)-1 = (a:ℤ)+b+c-2 := by omega
  rw [h, sub_mul, add_mul, add_mul] at hh
  have hsum := mul_le_mul_of_nonneg_right (show (7:ℤ) ≤ (a:ℤ)+b+c by omega) hp
  rw [add_mul, add_mul] at hsum
  constructor
  · by_cases h1 : a = 1
    · have ha0 := hs h1
      have hb := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ b by omega) hp
      rw [h1, Nat.cast_one, one_mul] at hsum hh
      rw [one_mul] at hb
      omega
    · have hb := mul_le_mul_of_nonneg_right (show (4:ℤ) ≤ (a:ℤ)+b by omega) hp
      rw [add_mul] at hb
      omega
  · omega

/-- The discarded remainder is strictly smaller than the factor on
the right. Thus rounding the integer conclusion loses nothing. -/
private theorem integer_gap {p x e : ℤ} (hp : 0 ≤ p) (he : e < p)
    (h : e*(p^2-1) ≤ p*x) : e*p ≤ x := by
  by_contra hbad
  have hu := mul_le_mul_of_nonneg_left (show x ≤ e*p-1 by omega) hp
  rw [show p*(e*p-1) = e*(p^2-1)+e-p by ring] at hu
  omega

private theorem unscale_gap {a b c h p P : ℤ} (hp : 5 ≤ p)
    (hh : p^2-1 ≤ 4*P)
    (hg : 4*P ≤ 3*(p*h)-(p*a+p*b+p*c)-p*c ∧
      8*P ≤ 6*(p*h)-3*(p*a+p*b+p*c)) :
    p ≤ 3*h-(a+b+c)-c ∧ 2*p ≤ 6*h-3*(a+b+c) := by
  constructor
  · rw [← one_mul p]
    apply integer_gap (by omega) (by omega)
    rw [one_mul, show p*(3*h-(a+b+c)-c) = 3*(p*h)-(p*a+p*b+p*c)-p*c by ring]
    exact hh.trans hg.1
  · apply integer_gap (by omega) (by omega)
    rw [show p*(6*h-3*(a+b+c)) = 6*(p*h)-3*(p*a+p*b+p*c) by ring]
    omega

/-- Among positive allocations of at least seven seeds, the concentrated
deadline leaves room for every residue of the expansion count. -/
theorem large_budget {p a b c D : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (ha : 0<a)
    (hab : a≤b) (hbc : b≤c) (hn : 7 ≤ a+b+c)
    (hD : 3 * ht p (a+b+c-1) + 1 ≤ D ∨ 3 * gt p (a+b+c-1) - 1 ≤ D) :
    let s := ht p a + ht p b + ht p c
    s + ht p c + p - 1 ≤ (D:ℤ) ∧ 3*s + 2*p - 2 ≤ 2*(D:ℤ) := by
  have hP : 0 ≤ halfProd p := by simpa using le_halfProd p 0
  have hg := scaled_gap ha hab hn hP (ht_upper (p:=p) a ha)
    (ht_upper (p:=p) b (by omega)) (ht_upper (p:=p) c (by omega))
    (ht_lower (p:=p) (a+b+c-1) (by omega)) (by intro h; rw [h, ht_one, mul_zero])
  obtain ⟨h₁,h₂⟩ := unscale_gap (by omega) (halfProd_bounds p).1 hg
  have hh : ht p (a+b+c-1) ≤ gt p (a+b+c-1) :=
    (height_shift (p:=p) (a+b+c-1) 0).1
  dsimp only
  omega

end Burning
