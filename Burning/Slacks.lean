module

public import Burning.WindowDefs
public import Burning.Slopes

@[expose] public section
namespace Burning

private theorem weighted_displacement {p N a : ℕ} {i : ℤ}
    (ha : |3*(a:ℤ)-N| ≤ 54*p) (hi : RangeQ p i) :
    (3*(a:ℤ)-N)*(wtQ p i - wtQ p ((p:ℤ)/3)) ≤
      54*(p:ℤ)^2 * |i-(p:ℤ)/3| := by
  let q := (p:ℤ)/3
  have he : wtQ p i - wtQ p q = (p-i-q)*(i-q) := by unfold wtQ; ring
  have hm : |(p:ℤ)-i-q| ≤ p := by
    obtain ⟨hl,hu⟩ := hi
    unfold q
    exact abs_le.mpr ⟨by omega,by omega⟩
  have hd : |wtQ p i - wtQ p q| ≤ p * |i-q| := by
    rw [he, abs_mul]
    exact mul_le_mul_of_nonneg_right hm (abs_nonneg _)
  calc
    _ ≤ |(3*(a:ℤ)-N)*(wtQ p i - wtQ p q)| := le_abs_self _
    _ = _ := abs_mul _ _
    _ ≤ (54*(p:ℤ))*(p*|i-q|) :=
      mul_le_mul ha hd (abs_nonneg _) (by omega)
    _ = _ := by unfold q; ring

variable {p N a b c : ℕ} [Fact p.Prime]

/-- At sufficiently large rank, the displacement of the three sizes
cannot cancel the loss away from the critical triples of slopes. -/
theorem gap_margin (hp : 5 ≤ p) (hN : 120*(p:ℤ)^2 ≤ N)
    (ha : |3*(a:ℤ)-N| ≤ 54*p) (hb : |3*(b:ℤ)-N| ≤ 54*p)
    (hc : |3*(c:ℤ)-N| ≤ 54*p) (hsum : a+b+c=N) {i j l : ℤ}
    (hi : RangeQ p i) (hj : RangeQ p j) (hl : RangeQ p l)
    (hs : i+j+l ≤ p) (hn : ¬ Critical p i j l) :
    3*((a:ℤ)*wtQ p i + b*wtQ p j + c*wtQ p l)+3*(p:ℤ)^2 ≤
      2*scale p*((N:ℤ)-3) := by
  obtain ⟨hg,hd⟩ := slopes_gap hp hs hn
  let K := 2*scale p - (wtQ p i + wtQ p j + wtQ p l)
  have hk : 2 ≤ K := by unfold K; omega
  have hd' := mul_le_mul_of_nonneg_left hd (sq_nonneg (p:ℤ))
  have hs' : (3*(a:ℤ)-N + (3*(b:ℤ)-N) + (3*(c:ℤ)-N)) *
      wtQ p ((p:ℤ)/3) = 0 := mul_eq_zero_of_left (by omega) _
  have estimate :
      3*((a:ℤ)*wtQ p i + b*wtQ p j + c*wtQ p l) ≤
        (N:ℤ)*(2*scale p-K)+108*(p:ℤ)^2*K := by
    unfold K
    linarith only [weighted_displacement ha hi, weighted_displacement hb hj,
      weighted_displacement hc hl, hs', hd']
  have hloss := mul_le_mul_of_nonneg_left hk
    (show (0:ℤ) ≤ N-108*(p:ℤ)^2 by omega)
  linarith only [hN, scale_eq hp, estimate, hloss, sq_nonneg (p:ℤ)]

/-- The individual block constraints have a uniform margin throughout
the same window, including at a critical slope. -/
theorem individual_margin (hp : 5 ≤ p) (hN : 120*(p:ℤ)^2 ≤ N)
    (ha : |3*(a:ℤ)-N| ≤ 54*p) {i : ℤ} (hi : RangeQ p i) :
    3*(a:ℤ)*wtQ p i + 2*(p:ℤ) ≤ scale p*((N:ℤ)-3) := by
  have hp' : (5:ℤ) ≤ p := by omega
  have hu : 4*wtQ p i ≤ (p:ℤ)^2 := by
    unfold wtQ
    nlinarith only [sq_nonneg ((p:ℤ)-2*i)]
  have hw : 0 ≤ wtQ p i := mul_nonneg hi.1 (sub_nonneg.mpr hi.2)
  have ha' : 3*(a:ℤ) ≤ N+54*(p:ℤ) := by have := (abs_le.mp ha).2; omega
  have ht := mul_le_mul ha' hu (by omega) (by omega)
  have h₁ : 4*(p:ℤ) ≤ (p:ℤ)^2-4 := by nlinarith
  have h₂ : (p:ℤ) ≤ (p:ℤ)^2 := by nlinarith
  have hs := mul_le_mul_of_nonneg_right h₁ (show (0:ℤ) ≤ N by omega)
  have hm := mul_le_mul_of_nonneg_left hN (show (0:ℤ) ≤ p by omega)
  have hg := mul_le_mul_of_nonneg_left hp' (sq_nonneg (p:ℤ))
  have he := congrArg (fun z : ℤ => z*((N:ℤ)-3)) (scale_eq hp)
  linarith only [ht,hs,hm,hg,he,h₂,hp']

end Burning
