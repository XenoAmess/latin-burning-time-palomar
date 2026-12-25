module

public import Burning.Loads
public import Mathlib.Data.Int.Interval

@[expose] public section

namespace Burning

/-- An index attaining the tilted maximum over the integer interval [0,p]. -/
def Active (p : ℕ) (A : ℤ → ℤ) (x q : ℤ) : Prop :=
  RangeQ p q ∧ Peak p A x (A q - q*x)

theorem peak_exists (p : ℕ) (f : ℤ → ℤ) (x : ℤ) : ∃ y, Peak p f x y := by
  have h : (Finset.Icc 0 (p : ℤ)).Nonempty :=
    ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  obtain ⟨q,hq,hm⟩ := Finset.exists_max_image _ (fun j => f j - j*x) h
  obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp hq
  exact ⟨_, fun j hj hj' => hm j (Finset.mem_Icc.mpr ⟨hj,hj'⟩), q, hl, hr, rfl⟩

theorem Peak.unique {p : ℕ} {f : ℤ → ℤ} {x y z : ℤ} (h : Peak p f x y)
    (h' : Peak p f x z) : y = z := by
  obtain ⟨q,hq,hq',rfl⟩ := h.2
  obtain ⟨r,hr,hr',rfl⟩ := h'.2
  exact le_antisymm (h'.1 q hq hq') (h.1 r hr hr')

variable {p : ℕ} {I : Type} [Fintype I]

/-- Summing the decreasing differences of the truncations proves
discrete concavity, since the remaining term has constant difference. -/
theorem line_concave (w : I → ZMod p) (d k : ℤ) {i j : ℤ} (hij : i ≤ j) :
    line w d k (j+1) - line w d k j ≤ line w d k (i+1) - line w d k i := by
  have hs : (∑ a, (min ((w a).val : ℤ) (j+1) - min ((w a).val : ℤ) j)) ≤
      ∑ a, (min ((w a).val : ℤ) (i+1) - min ((w a).val : ℤ) i) := by
    apply Finset.sum_le_sum
    intro a _
    omega
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hs
  simp only [line, add_mul, one_mul]
  omega

/-- A nonnegative last difference forces all earlier tilted
differences to be nonnegative. -/
private theorem line_left (w : I → ZMod p) (d k x : ℤ) {a b : ℤ}
    (hab : a ≤ b) (hs : x ≤ line w d k b - line w d k (b-1)) :
    line w d k a - a*x ≤ line w d k b - b*x := by
  by_cases h : a = b
  · rw [h]
  have e := line_concave w d k (show a ≤ b-1 by omega)
  rw [sub_add_cancel] at e
  have h' := line_left w d k x (show a+1 ≤ b by omega) hs
  rw [add_mul, one_mul] at h'
  omega
termination_by (b-a).toNat
decreasing_by omega

/-- The smallest maximizing index for x also maximizes at x+1.
Integrality turns strict growth on the last left edge into a unit gain. -/
theorem active_adj (w : I → ZMod p) (d k x : ℤ) :
    ∃ q : ℤ, Active p (line w d k) x q ∧ Active p (line w d k) (x+1) q := by
  obtain ⟨y,hy⟩ := peak_exists p (line w d k) x
  let S := (Finset.Icc 0 (p : ℤ)).filter (fun j => line w d k j - j*x = y)
  have hS : S.Nonempty := by
    obtain ⟨j,hj,hj',e⟩ := hy.2
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj,hj'⟩, e⟩⟩
  let q := S.min' hS
  have hq : q ∈ S := S.min'_mem hS
  obtain ⟨hq',eq⟩ := Finset.mem_filter.mp hq
  obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp hq'
  refine ⟨q, ⟨⟨hl,hr⟩, eq.symm ▸ hy⟩, ⟨hl,hr⟩, ?_, q, hl, hr, rfl⟩
  intro j hj hj'
  by_cases h : q ≤ j
  · have hle := hy.1 j hj hj'
    rw [mul_add, mul_add, mul_one, mul_one]
    omega
  have he : line w d k (q-1) - (q-1)*x ≠ y := by
    intro e
    have hm : q-1 ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, e⟩
    have : q ≤ q-1 := S.min'_le _ hm
    omega
  have hle := hy.1 (q-1) (by omega) (by omega)
  rw [sub_mul, one_mul] at he hle
  exact line_left w d k (x+1) (by omega) (by omega)

/-- The maximizing indices form an integer interval. -/
theorem active_between (w : I → ZMod p) (d k x : ℤ) {i j q : ℤ}
    (hi : Active p (line w d k) x i) (hj : Active p (line w d k) x j)
    (hiq : i ≤ q) (hqj : q ≤ j) : Active p (line w d k) x q := by
  by_cases h : i = j
  · have : q = i := by omega
    rwa [this]
  have hl := hi.1.1
  have hr := hj.1.2
  have hs := hj.2.1 (j-1) (by omega) (by omega)
  rw [sub_mul, one_mul] at hs
  have ht := line_concave w d k (show q-1 ≤ j-1 by omega)
  rw [sub_add_cancel, sub_add_cancel] at ht
  have he := line_left w d k x hiq (by omega)
  refine ⟨⟨by omega, by omega⟩, ?_, q, by omega, by omega, rfl⟩
  exact fun l hl hr => (hi.2.1 l hl hr).trans he

end Burning
