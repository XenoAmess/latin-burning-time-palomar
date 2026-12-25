module

public import Burning.WindowDefs

@[expose] public section
namespace Burning

private theorem deviation (x : ℤ) :
    0 ≤ x*(x-1) ∧ (x*(x-1) < 2 → 0 ≤ x ∧ x ≤ 1) ∧
    (0 ≤ x → x ≤ 1 → x*(x-1) = 0) ∧ 2*|x| ≤ x*(x-1)+2 := by
  by_cases hn : x < 0
  · rw [abs_of_nonpos hn.le]
    have h := mul_le_mul_of_nonpos_right (show x ≤ -1 by omega) (show x-1 ≤ 0 by omega)
    rw [neg_one_mul] at h
    have h' : -2*x ≤ x*(x-1) := by nlinarith
    omega
  by_cases hp : 2 ≤ x
  · rw [abs_of_nonneg (by omega : 0 ≤ x)]
    have h := mul_le_mul_of_nonneg_right hp (show 0 ≤ x-1 by omega)
    omega
  rcases (show x = 0 ∨ x = 1 by omega) with rfl|rfl <;> simp

variable {p : ℕ} [Fact p.Prime] {i j l : ℤ}

/-- The loss from the optimal slope triple splits into a penalty for the
unused sum and three nonnegative products of consecutive integers. -/
private theorem slope_identity (hp : 5 ≤ p) (i j l : ℤ) :
    let q := (p:ℤ)/3
    2*scale p - (wtQ p i + wtQ p j + wtQ p l) =
      ((p:ℤ)-2*q-1)*(p-(i+j+l)) +
      (i-q)*(i-q-1) + (j-q)*(j-q-1) + (l-q)*(l-q-1) := by
  let q := (p:ℤ)/3
  have hc : ((p:ℤ)-3*q-1)*((p:ℤ)-3*q-2) = 0 := by
    rcases scale_cases hp with h|h
    · exact mul_eq_zero_of_left (by unfold q; omega) _
    · exact mul_eq_zero_of_right _ (by unfold q; omega)
  dsimp only [wtQ]
  unfold q at hc
  nlinarith only [scale_eq hp,hc]

private theorem slope_estimates (hp : 5 ≤ p) (hs : i+j+l ≤ p) :
    let q := (p:ℤ)/3
    let loss := 2*scale p - (wtQ p i + wtQ p j + wtQ p l)
    0 ≤ loss ∧ (loss < 2 → Critical p i j l) ∧
      (Critical p i j l → loss = 0) ∧
      2*(|i-q|+|j-q|+|l-q|) ≤ loss+6 := by
  let q := (p:ℤ)/3
  have hq : 2 ≤ (p:ℤ)-2*q-1 := by
    have h := scale_cases hp
    unfold q
    omega
  have hsum := mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr hs)
  have he := slope_identity hp i j l
  obtain ⟨hi,hi',hi0,hi''⟩ := deviation (i-q)
  obtain ⟨hj,hj',hj0,hj''⟩ := deviation (j-q)
  obtain ⟨hl,hl',hl0,hl''⟩ := deviation (l-q)
  dsimp only [q] at *
  refine ⟨by omega,?_,?_,by omega⟩
  · intro h
    have := hi' (by omega)
    have := hj' (by omega)
    have := hl' (by omega)
    unfold Critical
    omega
  · rintro ⟨h,ai,aj,al⟩
    rw [h,sub_self,mul_zero] at he
    have := hi0 (by omega) (by omega)
    have := hj0 (by omega) (by omega)
    have := hl0 (by omega) (by omega)
    omega

/-- Among triples of total slope at most p, the maximum occurs precisely
at the balanced triples of total slope p. -/
theorem slopes_max (hp : 5 ≤ p) {i j l : ℤ} (hs : i+j+l ≤ p) :
    wtQ p i + wtQ p j + wtQ p l ≤ 2*scale p ∧
      (wtQ p i + wtQ p j + wtQ p l = 2*scale p ↔ Critical p i j l) := by
  obtain ⟨h,hc,he,_⟩ := slope_estimates hp hs
  exact ⟨by omega,fun e => hc (by omega),fun h' => by have := he h'; omega⟩

/-- Away from the maximizing triples, the integer gap controls the
total absolute displacement of the slopes. -/
theorem slopes_gap (hp : 5 ≤ p) {i j l : ℤ} (hs : i+j+l ≤ p) (hn : ¬ Critical p i j l) :
    2 + wtQ p i + wtQ p j + wtQ p l ≤ 2*scale p ∧
      2*(|i-(p:ℤ)/3| + |j-(p:ℤ)/3| + |l-(p:ℤ)/3|) ≤
        4*(2*scale p - (wtQ p i + wtQ p j + wtQ p l)) := by
  obtain ⟨_,hc,_,h⟩ := slope_estimates hp hs
  have := mt hc hn
  omega

end Burning
