module

public import Burning.Peak
public import Mathlib.Order.Int.LeastGreatest

@[expose] public section

/-!
An integer separation argument for three tilted maxima.
The proof only uses consecutive active indices at an integer and
a common active index across each pair of consecutive integers.
-/

namespace Burning

variable {p : ℕ} {A B C : ℤ → ℤ} {x i j l : ℤ}

private structure Regular (p : ℕ) (A : ℤ → ℤ) : Prop where
  adj (x : ℤ) : ∃ q, Active p A x q ∧ Active p A (x+1) q
  between {x i j q : ℤ} : Active p A x i → Active p A x j →
    i ≤ q → q ≤ j → Active p A x q

private noncomputable def Regular.env (a : Regular p A) (x : ℤ) : ℤ :=
  let q := (a.adj x).choose
  A q - q*x

private theorem Regular.isPeak (a : Regular p A) (x : ℤ) : Peak p A x (a.env x) :=
  (a.adj x).choose_spec.1.2

private theorem Regular.value (a : Regular p A) (h : Active p A x i) :
    a.env x = A i - i*x := by
  obtain ⟨hu, j, hj, hj', he⟩ := a.isPeak x
  exact le_antisymm (he ▸ h.2.1 j hj hj') (hu i h.1.1 h.1.2)

private theorem Regular.step (a : Regular p A) (h : Active p A x i)
    (h' : Active p A (x+1) i) : a.env (x+1) = a.env x - i := by
  rw [a.value h, a.value h', Int.mul_add, Int.mul_one]
  omega

/-- An active index can only decrease as the tilt increases. -/
private theorem active_order (h : Active p A x i) (h' : Active p A (x+1) j) :
    j ≤ i := by
  have u := h.2.1 j h'.1.1 h'.1.2
  have v := h'.2.1 i h.1.1 h.1.2
  simp only [Int.mul_add, Int.mul_one] at v
  omega

private noncomputable def total (a : Regular p A) (b : Regular p B) (c : Regular p C)
    (x : ℤ) := a.env x + b.env x + c.env x + (p:ℤ)*x

private theorem total_min (a : Regular p A) (b : Regular p B) (c : Regular p C) :
    ∃ x, ∀ y, total a b c x ≤ total a b c y := by
  have bound : ∃ d, ∀ z, (∃ y, total a b c y = z) → d ≤ z := by
    refine ⟨A p + B 0 + C 0, ?_⟩
    rintro z ⟨y,rfl⟩
    have u := (a.isPeak y).1 p (by omega) le_rfl
    have v := (b.isPeak y).1 0 le_rfl (by omega)
    have w := (c.isPeak y).1 0 le_rfl (by omega)
    simp only [Int.zero_mul] at v w
    unfold total
    omega
  obtain ⟨z, ⟨x, rfl⟩, h⟩ := Int.exists_least_of_bdd bound ⟨_, 0, rfl⟩
  exact ⟨x, fun y => h _ ⟨y, rfl⟩⟩


private theorem Regular.span (a : Regular p A) (x : ℤ) :
    ∃ lo hi : ℤ, lo ≤ hi ∧ a.env (x+1) = a.env x - lo ∧
      a.env (x-1) = a.env x + hi ∧
      ∀ q, lo ≤ q → q ≤ hi → Active p A x q := by
  obtain ⟨i,hi,hi'⟩ := a.adj x
  obtain ⟨j,hj,hj'⟩ := a.adj (x-1)
  have es := a.step hj hj'
  rw [sub_add_cancel] at es hj'
  exact ⟨i,j,active_order hj' hi', a.step hi hi', by omega, fun _ => a.between hi hj'⟩

/-- Integer intervals add without gaps. -/
private theorem choose_indices {u v w r s t : ℤ} (hr : u ≤ r) (hs : v ≤ s) (ht : w ≤ t)
    (hl : u+v+w ≤ p) (hu : (p:ℤ) ≤ r+s+t) :
    ∃ i j l : ℤ, u ≤ i ∧ i ≤ r ∧ v ≤ j ∧ j ≤ s ∧ w ≤ l ∧ l ≤ t ∧ i+j+l = p := by
  let i := max u ((p:ℤ)-s-t)
  let j := max v ((p:ℤ)-i-t)
  refine ⟨i, j, (p:ℤ)-i-j, ?_⟩
  unfold j i
  omega

/-- At a minimizer one can pick active indices with vanishing total slope. -/
private theorem minimizer_indices (a : Regular p A) (b : Regular p B) (c : Regular p C)
    (h : ∀ y, total a b c x ≤ total a b c y) :
    ∃ i j l : ℤ, Active p A x i ∧ Active p B x j ∧ Active p C x l ∧ i+j+l = p := by
  obtain ⟨u,r,hr,ar,al,ha⟩ := a.span x
  obtain ⟨v,s,hs,br,bl,hb⟩ := b.span x
  obtain ⟨w,t,ht,cr,cl,hc⟩ := c.span x
  have right := h (x+1)
  have left := h (x-1)
  unfold total at right left
  rw [Int.mul_add, Int.mul_one] at right
  rw [Int.mul_sub, Int.mul_one] at left
  obtain ⟨i,j,l,hi,hi',hj,hj',hl,hl',he⟩ :=
    choose_indices (p := p) hr hs ht (by omega) (by omega)
  exact ⟨i,j,l,ha i hi hi',hb j hj hj',hc l hl hl',he⟩

variable {d e f k : ℤ}

/-- The constant-slope tests in Check ensure a feasible total. -/
private theorem feasible_total (a : Regular p A) (b : Regular p B) (c : Regular p C)
    (h : Check p d e f k A B C) : ∃ x, total a b c x ≤ d+e+f-k := by
  obtain ⟨x,hx⟩ := total_min a b c
  obtain ⟨i,j,l,hi,hj,hl,he⟩ := minimizer_indices a b c hx
  obtain ⟨y,_,_,_,hy⟩ := h i j l hi.1 hj.1 hl.1 (by omega)
  rw [show (p:ℤ)-i-j-l = 0 by omega, Int.zero_mul] at hy
  refine ⟨x, ?_⟩
  unfold total
  rw [a.value hi, b.value hj, c.value hl, ← he, Int.add_mul, Int.add_mul]
  omega


/-- The feasible totals have a right endpoint because p is positive. -/
private theorem right_endpoint [NeZero p] (a : Regular p A) (b : Regular p B)
    (c : Regular p C) (h : Check p d e f k A B C) :
    ∃ x, total a b c x ≤ d+e+f-k ∧ d+e+f-k < total a b c (x+1) := by
  have hp : 0 < p := NeZero.pos p
  have bound : ∃ z, ∀ y : ℤ, total a b c y ≤ d+e+f-k → y ≤ z := by
    refine ⟨max 0 (d+e+f-k - (A 0+B 0+C 0)), ?_⟩
    intro y hy
    have u := (a.isPeak y).1 0 le_rfl (by omega)
    have v := (b.isPeak y).1 0 le_rfl (by omega)
    have w := (c.isPeak y).1 0 le_rfl (by omega)
    simp only [Int.zero_mul] at u v w
    unfold total at hy
    by_cases hy' : 0 ≤ y
    · have hm := Int.mul_le_mul_of_nonneg_right (by omega : (1:ℤ) ≤ p) hy'
      rw [Int.one_mul] at hm
      omega
    · omega
  obtain ⟨x,hx,hmax⟩ := Int.exists_greatest_of_bdd bound (feasible_total a b c h)
  exact ⟨x,hx,lt_of_not_ge fun hx' => by have := hmax (x+1) hx'; omega⟩

/-- The lines active from the endpoint to its successor have positive
total slope. A test witness therefore lies weakly to the left of the
endpoint, so its three individual upper bounds persist there. -/
private theorem dual_regular [NeZero p] (a : Regular p A) (b : Regular p B)
    (c : Regular p C) (h : Check p d e f k A B C) :
    ∃ x u v w : ℤ, Peak p A x u ∧ Peak p B x v ∧ Peak p C x w ∧
      u ≤ d ∧ v ≤ e ∧ w ≤ f ∧ u+v+w+(p:ℤ)*x ≤ d+e+f-k := by
  obtain ⟨x, hx, hx'⟩ := right_endpoint a b c h
  obtain ⟨i,hi,hi'⟩ := a.adj x
  obtain ⟨j,hj,hj'⟩ := b.adj x
  obtain ⟨l,hl,hl'⟩ := c.adj x
  have hs : i+j+l < p := by
    unfold total at hx hx'
    rw [a.step hi hi', b.step hj hj', c.step hl hl', Int.mul_add, Int.mul_one] at hx'
    omega
  obtain ⟨y,hy₁,hy₂,hy₃,hy⟩ := h i j l hi.1 hj.1 hl.1 hs.le
  have hxy : y ≤ x := by
    have hm : A i+B j+C l+((p:ℤ)-i-j-l)*(x+1) = total a b c (x+1) := by
      unfold total
      rw [a.value hi', b.value hj', c.value hl', Int.sub_mul, Int.sub_mul, Int.sub_mul]
      omega
    by_contra hbad
    have := Int.mul_le_mul_of_nonneg_left (by omega : x+1 ≤ y)
      (by omega : 0 ≤ (p:ℤ)-i-j-l)
    omega
  refine ⟨x, _, _, _, a.isPeak x, b.isPeak x, c.isPeak x, ?_, ?_, ?_, hx⟩
  · rw [a.value hi]
    have := Int.mul_le_mul_of_nonneg_left hxy hi.1.1
    omega
  · rw [b.value hj]
    have := Int.mul_le_mul_of_nonneg_left hxy hj.1.1
    omega
  · rw [c.value hl]
    have := Int.mul_le_mul_of_nonneg_left hxy hl.1.1
    omega


variable [NeZero p] {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

omit [NeZero p] in
private theorem line_regular (w : I → ZMod p) (d k : ℤ) :
    Regular p (line w d k) where
  adj := active_adj w d k
  between := fun {x} _ _ _ => active_between w d k x

/-- The finitely many line tests have a simultaneous integer witness
for all three maxima and their total. No residue hypothesis is needed. -/
theorem dual (w : I → ZMod p) (v : J → ZMod p) (u : K → ZMod p) (d e f k : ℤ)
    (h : Check p d e f k (line w d k) (line v e k) (line u f k)) :
    ∃ x a b c : ℤ, Peak p (line w d k) x a ∧ Peak p (line v e k) x b ∧
      Peak p (line u f k) x c ∧ a ≤ d ∧ b ≤ e ∧ c ≤ f ∧
      a+b+c+(p:ℤ)*x ≤ d+e+f-k :=
  dual_regular (line_regular w d k) (line_regular v e k) (line_regular u f k) h


omit [NeZero p] in
/-- A single feasible tilt supplies a witness for every line test. -/
theorem check_of_peak {a b c : ℤ} (ha : Peak p A x a) (hb : Peak p B x b)
    (hc : Peak p C x c) (ha' : a ≤ d) (hb' : b ≤ e) (hc' : c ≤ f)
    (ht : a+b+c+(p:ℤ)*x ≤ d+e+f-k) : Check p d e f k A B C := by
  intro i j l hi hj hl _
  have u := ha.1 i hi.1 hi.2
  have v := hb.1 j hj.1 hj.2
  have w := hc.1 l hl.1 hl.2
  refine ⟨x,u.trans ha',v.trans hb',w.trans hc',?_⟩
  rw [Int.sub_mul, Int.sub_mul, Int.sub_mul]
  omega

end Burning
