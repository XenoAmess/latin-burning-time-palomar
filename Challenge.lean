module

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Order.Int.LeastGreatest

@[expose] public section
open scoped Pointwise
namespace Burning
/- The sections below follow the proof modules. The README maps the paper to these statements. -/
section -- Burning.Basic
variable {G : Type*} [AddCommGroup G]
def burn (A B C : Set G) : ℕ → Set G
  | 0 => A
  | t+1 => burn A B C t ∪ -(burn B C A t + burn C A B t)
def Full (A B C : Set G) (t : ℕ) : Prop :=
  burn A B C t = Set.univ ∧ burn B C A t = Set.univ ∧ burn C A B t = Set.univ
def diag : ℕ → ℕ
  | 0 => 1
  | n+1 => 2 * ((2^n + (n % 2)) / 3)
def off (n : ℕ) : ℕ := (2^n + (n % 2)) / 3
def two (A B C : Set G) : Prop :=
  (A.Nonempty ∧ B.Nonempty) ∨ (B.Nonempty ∧ C.Nonempty) ∨ (C.Nonempty ∧ A.Nonempty)
end
section -- Burning.Basis
abbrev V (p r : ℕ) := Fin r → ZMod p
abbrev Lift (p r : ℕ) := V p r × (ZMod p × ZMod p)
variable {p r : ℕ} [Fact p.Prime]
def liftSeed (A B C : Set (V p r)) : A ⊕ B ⊕ C → Lift p r
  | .inl a => (a, 1, 0)
  | .inr (.inl b) => (b, 0, 1)
  | .inr (.inr c) => (c, -1, -1)
theorem lift_burn_mem {A B C : Set (V p r)} {S : Submodule (ZMod p) (Lift p r)} {i j k : ZMod p × ZMod p}
    (hijk : i + j + k = 0) (ha : ∀ x ∈ A, (x,i) ∈ S) (hb : ∀ y ∈ B, (y,j) ∈ S) (hc : ∀ z ∈ C, (z,k) ∈ S) (t :
    ℕ) : ∀ x ∈ burn A B C t, (x,i) ∈ S := by sorry
theorem liftSeed_span (A B C : Set (V p r)) (h : ∃ t, Full A B C t) : Submodule.span (ZMod p) (Set.range
    (liftSeed A B C)) = ⊤ := by sorry
theorem finrank_lift (p r : ℕ) [Fact p.Prime] : Module.finrank (ZMod p) (Lift p r) = r + 2 := by sorry
theorem full_card_ge (A B C : Set (V p r)) (h : ∃ t, Full A B C t) : r + 2 ≤ Nat.card A + Nat.card B +
    Nat.card C := by sorry
noncomputable def seedBasis (A B C : Set (V p r)) (h : ∃ t, Full A B C t)
    (hc : Nat.card A + Nat.card B + Nat.card C = r + 2) :
    Module.Basis (A ⊕ B ⊕ C) (ZMod p) (Lift p r) := by
  letI := Fintype.ofFinite (A ⊕ B ⊕ C)
  apply basisOfTopLeSpanOfCardEqFinrank (liftSeed A B C) (liftSeed_span A B C h).ge
  rwa [finrank_lift, ← Nat.card_eq_fintype_card, Nat.card_sum, Nat.card_sum, ← add_assoc]
theorem seedBasis_apply (A B C : Set (V p r)) (h : ∃ t, Full A B C t) (hc : Nat.card A + Nat.card B + Nat.card
    C = r + 2) (i : A ⊕ B ⊕ C) : seedBasis A B C h hc i = liftSeed A B C i := by sorry
theorem two_of_span {A B C : Set (V p r)} (h : Submodule.span (ZMod p) (Set.range (liftSeed A B C)) = ⊤) : two
    A B C := by sorry
theorem two_of_full {A B C : Set (V p r)} (h : ∃ t, Full A B C t) : two A B C := by sorry
theorem full_of_liftSeed_span {A B C : Set (V p r)} (h : Submodule.span (ZMod p) (Set.range (liftSeed A B C))
    = ⊤) : ∃ t, Full A B C t := by sorry
theorem full_iff_liftSeed_span (A B C : Set (V p r)) : (∃ t, Full A B C t) ↔ Submodule.span (ZMod p)
    (Set.range (liftSeed A B C)) = ⊤ := by sorry
theorem realizeAB (p r i j k : ℕ) [Fact p.Prime] (h : i+j+k = r) : ∃ A B C : Set (V p r), Nat.card A = i+1 ∧
    Nat.card B = j+1 ∧ Nat.card C = k ∧ 0 ∈ A ∧ 0 ∈ B ∧ ∃ t, Full A B C t := by sorry
theorem realize (p r a b c : ℕ) [Fact p.Prime] (ht : a+b+c = r+2) (h2 : (0 < a ∧ 0 < b) ∨ (0 < b ∧ 0 < c) ∨ (0
    < c ∧ 0 < a)) : ∃ A B C : Set (V p r), Nat.card A = a ∧ Nat.card B = b ∧ Nat.card C = c ∧ ∃ t, Full A B C
    t := by sorry
theorem two_cards {A B C : Set (V p r)} (h : two A B C) : (0 < Nat.card A ∧ 0 < Nat.card B) ∨ (0 < Nat.card B
    ∧ 0 < Nat.card C) ∨ (0 < Nat.card C ∧ 0 < Nat.card A) := by sorry
theorem minimum_size (p r : ℕ) [Fact p.Prime] : IsLeast {n : ℕ | ∃ A B C : Set (V p r), Nat.card A + Nat.card
    B + Nat.card C = n ∧ ∃ t, Full A B C t} (r+2) := by sorry
end
section -- Burning.Units
def units (p : ℕ) (I : Type) [NeZero p] [DecidableEq I] : Set (I → ZMod p) :=
  Set.range (fun i : I => Pi.single i (1 : ZMod p))
theorem units_iff (p : ℕ) (I : Type) [NeZero p] [Fintype I] [DecidableEq I] (x : I → ZMod p) (u : ℕ) : x ∈ u •
    units p I ↔ ∃ a : I → ℕ, (∑ i, a i) = u ∧ ∀ i, x i = (a i : ZMod p) := by sorry
theorem signed_units_iff (p : ℕ) (I : Type) [NeZero p] [Fintype I] [DecidableEq I] (x : I → ZMod p) (u v : ℕ)
    : x ∈ u • units p I + -(v • units p I) ↔ ∃ a b : I → ℕ, (∑ i, a i) = u ∧ (∑ i, b i) = v ∧ ∀ i, x i = (a i
    : ZMod p) - (b i : ZMod p) := by sorry
end
section -- Burning.Transport
variable {p : ℕ} [NeZero p] {I : Type} [Fintype I] [DecidableEq I]
variable {G : Type} [AddCommGroup G] [Module (ZMod p) G]
def evalBlock (f : I → G) (x : I → ZMod p) : G :=
  ∑ i, x i • f i
theorem eval_iff (f : I → G) (v : G) (u w : ℕ) : v ∈ u • Set.range f + -(w • Set.range f) ↔ ∃ x : I → ZMod p,
    x ∈ u • units p I + -(w • units p I) ∧ evalBlock (p := p) f x = v := by sorry
theorem sum_slots {x : I → ZMod p} {u w : ℕ} (h : x ∈ u • units p I + -(w • units p I)) : (∑ i, x i) = (u :
    ZMod p) - (w : ZMod p) := by sorry
end
section -- Burning.Frontier
theorem diag_succ (n : ℕ) : diag (n+1) = 2 * off n := by sorry
theorem off_succ (n : ℕ) : off (n+1) = diag n + off n := by sorry
theorem diag_add_two_off (n : ℕ) : diag n + 2 * off n = 2^n := by sorry
theorem diag_parity (n : ℕ) : diag n + 2 * (n%2) = off n + 1 := by sorry
variable {G : Type*} [AddCommGroup G] {A B C : Set G}
theorem burn_step (h : two A B C) (n : ℕ) : burn A B C (n+2) = -(burn B C A (n+1) + burn C A B (n+1)) := by
    sorry
theorem frontier (h : two A B C) (n : ℕ) : (if n%2 = 0 then burn A B C (n+1) else -(burn A B C (n+1))) = diag
    n • (A ∪ -(B+C)) + off n • (B ∪ -(C+A)) + off n • (C ∪ -(A+B)) := by sorry
theorem burn_eq_univ_iff (h : two A B C) (n : ℕ) : burn A B C (n+1) = Set.univ ↔ diag n • (A ∪ -(B+C)) + off n
    • (B ∪ -(C+A)) + off n • (C ∪ -(A+B)) = Set.univ := by sorry
end
section -- Burning.Slots
variable {G : Type*} [AddCommGroup G]
theorem split_union_iff (A B : Set G) (x : G) (m : ℕ) : x ∈ m • (A ∪ B) ↔ ∃ a : ℕ, a ≤ m ∧ x ∈ (m-a) • A + a •
    B := by sorry
theorem slots_iff (A B C : Set G) (x : G) (m n k : ℕ) : x ∈ m • (A ∪ -(B+C)) + n • (B ∪ -(C+A)) + k • (C ∪
    -(A+B)) ↔ ∃ a b c : ℕ, a ≤ m ∧ b ≤ n ∧ c ≤ k ∧ x ∈ ((m-a) • A + -((b+c) • A)) + ((n-b) • B + -((c+a) • B))
    + ((k-c) • C + -((a+b) • C)) := by sorry
end
section -- Burning.Coordinates
variable {p r : ℕ} [Fact p.Prime]
variable {A B C : Set (V p r)} [Fintype A] [Fintype B] [Fintype C]
def blockValue (x : A → ZMod p) (y : B → ZMod p) (z : C → ZMod p) : V p r :=
  evalBlock Subtype.val x + evalBlock Subtype.val y + evalBlock Subtype.val z
def Fits {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [DecidableEq I]
    [DecidableEq J] [DecidableEq K] (m l : ℕ)
    (x : I → ZMod p) (y : J → ZMod p) (z : K → ZMod p) : Prop :=
  ∃ a b c : ℕ, a ≤ m ∧ b ≤ l ∧ c ≤ l ∧
    x ∈ (m-a) • units p I + -((b+c) • units p I) ∧
    y ∈ (l-b) • units p J + -((c+a) • units p J) ∧
    z ∈ (l-c) • units p K + -((a+b) • units p K)
def Covers (p : ℕ) [Fact p.Prime] (I J K : Type) [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K] (n : ℕ) : Prop :=
  ∀ (x : I → ZMod p) (y : J → ZMod p) (z : K → ZMod p),
    (∑ i, x i) - (∑ i, z i) = (diag n : ZMod p) - (off n : ZMod p) →
    (∑ i, y i) = (∑ i, z i) → Fits (diag n) (off n) x y z
theorem burn_coords (h : ∃ t, Full A B C t) (hc : Nat.card A + Nat.card B + Nat.card C = r+2) (ht : two A B C)
    (n : ℕ) : burn A B C (n+1) = Set.univ ↔ Covers p A B C n := by sorry
end
section -- Burning.Loads
variable {p : ℕ} [NeZero p] {I : Type} [Fintype I]
def mass (w : I → ZMod p) : ℤ := ∑ i, ((w i).val : ℤ)
def line (w : I → ZMod p) (d k q : ℤ) : ℤ :=
  (∑ i, min ((w i).val : ℤ) q) - q * ((mass w - d + k) / p)
def topLine (p n : ℕ) (d k q : ℤ) : ℤ :=
  let s := (n : ℤ) * q - d + k
  (n : ℤ) * q - q * (s / p) - min (s % p) q
def Peak (p : ℕ) (f : ℤ → ℤ) (x y : ℤ) : Prop :=
  (∀ q : ℤ, 0 ≤ q → q ≤ p → f q - q*x ≤ y) ∧
  ∃ q : ℤ, 0 ≤ q ∧ q ≤ p ∧ f q - q*x = y
def Valid (w : I → ZMod p) (d k : ℤ) : Prop := (mass w - d + k) % p = 0
def RangeQ (p : ℕ) (q : ℤ) : Prop := 0 ≤ q ∧ q ≤ p
def Check (p : ℕ) (d e f k : ℤ) (A B C : ℤ → ℤ) : Prop :=
  ∀ i j l : ℤ, RangeQ p i → RangeQ p j → RangeQ p l → i+j+l ≤ p →
    ∃ x : ℤ, A i - i*x ≤ d ∧ B j - j*x ≤ e ∧ C l - l*x ≤ f ∧
      A i + B j + C l + ((p : ℤ)-i-j-l)*x ≤ d+e+f-k
end
section -- Burning.Common
variable {p : ℕ} [NeZero p]
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]
def Supply (d e f : ℕ) (w : I → ZMod p) (v : J → ZMod p) (u : K → ZMod p) : Prop :=
  ∃ a b c : ℕ, a ≤ d ∧ b ≤ e ∧ c ≤ f ∧
    w ∈ (d-a) • units p I + -((b+c) • units p I) ∧
    v ∈ (e-b) • units p J + -((c+a) • units p J) ∧
    u ∈ (f-c) • units p K + -((a+b) • units p K)
def AllSupply (p : ℕ) [NeZero p] (I J K : Type) [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K] (d e f : ℕ) : Prop :=
  ∀ k : ℤ, 0 ≤ k → k < p → ∀ (w : I → ZMod p) (v : J → ZMod p) (u : K → ZMod p),
    Valid w d k → Valid v e k → Valid u f k → Supply d e f w v u
def AllCheck (p a b c d e f : ℕ) : Prop :=
  ∀ k : ℤ, 0 ≤ k → k < p → Check p d e f k
    (topLine p a d k) (topLine p b e k) (topLine p c f k)
def EmptyCheck (p b c d e f : ℕ) : Prop :=
  ∀ q : ℤ, RangeQ p q → topLine p b e d q ≤ e ∧ topLine p c f d q ≤ f
end
section -- Burning.Residues
variable {p : ℕ} [NeZero p]
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]
variable {d e f : ℕ}
omit [DecidableEq I] in
theorem valid_iff (w : I → ZMod p) (d k : ℤ) : Valid w d k ↔ (∑ i, w i) = (d : ZMod p) - k := by sorry
theorem allSupply_any (h : AllSupply p I J K d e f) (k : ℤ) (w : I → ZMod p) (v : J → ZMod p) (u : K → ZMod p)
    (hw : Valid w d k) (hv : Valid v e k) (hu : Valid u f k) : Supply d e f w v u := by sorry
theorem rotate_supply (h : AllSupply p I J K d e f) : AllSupply p J K I e f d := by sorry
theorem covers_supply {p : ℕ} [Fact p.Prime] (n : ℕ) : Covers p I J K n ↔ AllSupply p I J K (diag n) (off n)
    (off n) := by sorry
end
section -- Burning.Peak
def Active (p : ℕ) (A : ℤ → ℤ) (x q : ℤ) : Prop :=
  RangeQ p q ∧ Peak p A x (A q - q*x)
theorem peak_exists (p : ℕ) (f : ℤ → ℤ) (x : ℤ) : ∃ y, Peak p f x y := by sorry
theorem Peak.unique {p : ℕ} {f : ℤ → ℤ} {x y z : ℤ} (h : Peak p f x y) (h' : Peak p f x z) : y = z := by sorry
variable {p : ℕ} {I : Type} [Fintype I]
theorem line_concave (w : I → ZMod p) (d k : ℤ) {i j : ℤ} (hij : i ≤ j) : line w d k (j+1) - line w d k j ≤
    line w d k (i+1) - line w d k i := by sorry
theorem active_adj (w : I → ZMod p) (d k x : ℤ) : ∃ q : ℤ, Active p (line w d k) x q ∧ Active p (line w d k)
    (x+1) q := by sorry
theorem active_between (w : I → ZMod p) (d k x : ℤ) {i j q : ℤ} (hi : Active p (line w d k) x i) (hj : Active
    p (line w d k) x j) (hiq : i ≤ q) (hqj : q ≤ j) : Active p (line w d k) x q := by sorry
end
section -- Burning.Dual
variable {p : ℕ} {A B C : ℤ → ℤ} {x i j l : ℤ}
variable {d e f k : ℤ}
variable [NeZero p] {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
theorem dual (w : I → ZMod p) (v : J → ZMod p) (u : K → ZMod p) (d e f k : ℤ) (h : Check p d e f k (line w d
    k) (line v e k) (line u f k)) : ∃ x a b c : ℤ, Peak p (line w d k) x a ∧ Peak p (line v e k) x b ∧ Peak p
    (line u f k) x c ∧ a ≤ d ∧ b ≤ e ∧ c ≤ f ∧ a+b+c+(p:ℤ)*x ≤ d+e+f-k := by sorry
omit [NeZero p] in
theorem check_of_peak {a b c : ℤ} (ha : Peak p A x a) (hb : Peak p B x b) (hc : Peak p C x c) (ha' : a ≤ d)
    (hb' : b ≤ e) (hc' : c ≤ f) (ht : a+b+c+(p:ℤ)*x ≤ d+e+f-k) : Check p d e f k A B C := by sorry
end
section -- Burning.Cost
variable {p : ℕ} [NeZero p] {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
theorem cost_iff {w : I → ZMod p} {d k x : ℤ} {u v : ℕ} (hv : Valid w d k) (he : (u : ℤ) - v = d-k-p*x) : w ∈
    u • units p I + -(v • units p I) ↔ ∀ q : ℤ, 0 ≤ q → q ≤ p → line w d k q - q*x ≤ u := by sorry
end
section -- Burning.Supply
variable {p : ℕ} [NeZero p] {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]
  [Nonempty I] [Nonempty J] [Nonempty K]
theorem supply_iff {d e f : ℕ} {w : I → ZMod p} {v : J → ZMod p} {u : K → ZMod p} {k : ℤ} (hw : Valid w d k)
    (hv : Valid v e k) (hu : Valid u f k) : Supply d e f w v u ↔ ∃ x a b c : ℤ, Peak p (line w d k) x a ∧ Peak
    p (line v e k) x b ∧ Peak p (line u f k) x c ∧ a ≤ d ∧ b ≤ e ∧ c ≤ f ∧ a+b+c+p*x ≤ (d:ℤ)+e+f-k := by sorry
end
section -- Burning.TopLine
variable {p : ℕ} {I : Type} [Fintype I]
theorem topLine_bound {w : I → ZMod p} {d k q : ℤ} (hv : Valid w d k) (hq : RangeQ p q) : line w d k q ≤
    topLine p (Fintype.card I) d k q := by sorry
variable [NeZero p]
theorem topLine_attain (I : Type) [Fintype I] [Nonempty I] (d k q : ℤ) (hq : RangeQ p q) : ∃ w : I → ZMod p,
    Valid w d k ∧ line w d k q = topLine p (Fintype.card I) d k q := by sorry
end
section -- Burning.EmptyPrime
variable {p : ℕ} [NeZero p]
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]
theorem allSupply_empty {p : ℕ} [NeZero p] (I J K : Type) [Fintype I] [Fintype J] [Fintype K] [DecidableEq I]
    [DecidableEq J] [DecidableEq K] [IsEmpty I] [Nonempty J] [Nonempty K] (d e f : ℕ) : AllSupply p I J K d e
    f ↔ EmptyCheck p (Fintype.card J) (Fintype.card K) d e f := by sorry
end
section -- Burning.Extrema
def Allocation (N a b c : ℕ) : Prop :=
  a ≤ b ∧ b ≤ c ∧ 0 < b ∧ a + b + c = N
def Can (H a b c : ℕ) : Prop :=
  if a = 0 then c ≤ (2 * H + 2) / 3 else c ≤ H ∧ b + c ≤ (4 * H + 2) / 3
variable {N H a b c : ℕ}
theorem balanced_allocation (hN : 3 ≤ N) : Allocation N (N / 3) ((N + 1) / 3) ((N + 2) / 3) := by sorry
theorem concentrated_allocation (hN : 3 ≤ N) : Allocation N 0 1 (N - 1) := by sorry
theorem balanced_can_iff (hN : 3 ≤ N) : Can H (N / 3) ((N + 1) / 3) ((N + 2) / 3) ↔ 2 * N ≤ 3 * ((4 * H + 2) /
    3) := by sorry
theorem concentrated_can_iff : Can H 0 1 (N - 1) ↔ N - 1 ≤ (2 * H + 2) / 3 := by sorry
theorem can_lower_bound (ha : Allocation N a b c) (hc : Can H a b c) : 2 * N ≤ 3 * ((4 * H + 2) / 3) := by
    sorry
theorem can_upper_bound (ha : Allocation N a b c) (h : N - 1 ≤ (2 * H + 2) / 3) : Can H a b c := by sorry
theorem exists_can_iff (hN : 3 ≤ N) : (∃ a b c, Allocation N a b c ∧ Can H a b c) ↔ 2 * N ≤ 3 * ((4 * H + 2) /
    3) := by sorry
theorem all_can_iff (hN : 3 ≤ N) : (∀ a b c, Allocation N a b c → Can H a b c) ↔ N - 1 ≤ (2 * H + 2) / 3 := by
    sorry
end
section -- Burning.Criterion
variable {p : ℕ} [NeZero p]
theorem allSupply_pos (I J K : Type) [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J]
    [DecidableEq K] [Nonempty I] [Nonempty J] [Nonempty K] (d e f : ℕ) : AllSupply p I J K d e f ↔ AllCheck p
    (Fintype.card I) (Fintype.card J) (Fintype.card K) d e f := by sorry
def Deadline (p a b c n : ℕ) : Prop :=
  let m := diag n
  let l := off n
  if a = 0 then
    EmptyCheck p b c m l l ∧ EmptyCheck p b c l m l ∧ EmptyCheck p b c l l m
  else
    AllCheck p a b c m l l ∧ AllCheck p b c a m l l ∧ AllCheck p c a b m l l
variable {p r : ℕ} [Fact p.Prime] {A B C : Set (V p r)}
theorem full_rotate (h : ∃ t, Full A B C t) : ∃ t, Full B C A t := by sorry
theorem full_supply [Fintype A] [Fintype B] [Fintype C] (h : ∃ t, Full A B C t) (hc : Nat.card A + Nat.card B
    + Nat.card C = r+2) (n : ℕ) : Full A B C (n+1) ↔ AllSupply p A B C (diag n) (off n) (off n) ∧ AllSupply p
    B C A (diag n) (off n) (off n) ∧ AllSupply p C A B (diag n) (off n) (off n) := by sorry
theorem full_deadline (h : ∃ t, Full A B C t) (hc : Nat.card A + Nat.card B + Nat.card C = r+2) (hb : 0 <
    Nat.card B) (hc' : 0 < Nat.card C) (n : ℕ) : Full A B C (n+1) ↔ Deadline p (Nat.card A) (Nat.card B)
    (Nat.card C) n := by sorry
end
section -- Burning.Weight
attribute [-instance] ZMod.instField
variable {I : Type} [Fintype I]
def wt (x : I → ZMod 2) : ℕ := (Finset.univ.filter fun i => x i ≠ 0).card
theorem wt_le (x : I → ZMod 2) : wt x ≤ Fintype.card I := by sorry
theorem wt_eq_sum_val (x : I → ZMod 2) : wt x = ∑ i, (x i).val := by sorry
theorem wt_sum (x : I → ZMod 2) : (∑ i, x i) = (wt x : ZMod 2) := by sorry
theorem exists_wt (I : Type) [DecidableEq I] [Fintype I] (n : ℕ) (h : n ≤ Fintype.card I) : ∃ x : I → ZMod 2,
    wt x = n := by sorry
theorem weight_iff [DecidableEq I] (x : I → ZMod 2) (u v : ℕ) : x ∈ u • units 2 I + -(v • units 2 I) ↔ wt x ≤
    u+v ∧ wt x % 2 = (u+v)%2 ∧ (Nonempty I ∨ u+v = 0) := by sorry
end
section -- Burning.BinaryArith
theorem binary_slots_iff {m n k x y z : ℕ} (hp : 0 < m+n+k) (hpar : (x%2 = (n+k)%2 ∧ y%2 = (k+m)%2 ∧ z%2 =
    (m+n)%2) ∨ (x%2 ≠ (n+k)%2 ∧ y%2 ≠ (k+m)%2 ∧ z%2 ≠ (m+n)%2)) : (∃ a b c : ℕ, a ≤ m ∧ b ≤ n ∧ c ≤ k ∧ x ≤
    m-a+(b+c) ∧ x%2 = (m-a+(b+c))%2 ∧ y ≤ n-b+(c+a) ∧ y%2 = (n-b+(c+a))%2 ∧ z ≤ k-c+(a+b) ∧ z%2 =
    (k-c+(a+b))%2) ↔ x ≤ m+n+k ∧ y ≤ m+n+k ∧ z ≤ m+n+k ∧ x+y ≤ m+n+k+k ∧ y+z ≤ m+n+k+m ∧ z+x ≤ m+n+k+n := by
    sorry
end
section -- Burning.Universal
def Good (n a b c : ℕ) : Prop :=
  ∀ x y z : ℕ, x ≤ a → y ≤ b → z ≤ c → x%2 ≠ y%2 → y%2 = z%2 →
    (∃ i j k : ℕ, i ≤ diag n ∧ j ≤ off n ∧ k ≤ off n ∧
      x ≤ diag n-i+(j+k) ∧ x%2 = (diag n-i+(j+k))%2 ∧
      (0 < a ∨ diag n-i+(j+k) = 0) ∧
      y ≤ off n-j+(k+i) ∧ y%2 = (off n-j+(k+i))%2 ∧
      (0 < b ∨ off n-j+(k+i) = 0) ∧
      z ≤ off n-k+(i+j) ∧ z%2 = (off n-k+(i+j))%2 ∧
      (0 < c ∨ off n-k+(i+j) = 0))
variable {n a b c x y z : ℕ}
theorem good_pos_iff (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) : (Good n a b c ∧ Good n b c a ∧ Good n c a b) ↔
    Can (2^n) a b c := by sorry
end
section -- Burning.Empty
theorem empty_good_iff {n b c : ℕ} (hb : 0 < b) (hbc : b ≤ c) : (Good n 0 b c ∧ Good n b c 0 ∧ Good n c 0 b) ↔
    Can (2^n) 0 b c := by sorry
end
section -- Burning.Spectrum
def OnTime (n a b c : ℕ) : Prop :=
  Can (2^n) a b c ∧ ∀ j < n, ¬ Can (2^j) a b c
def Spectrum (N n : ℕ) : Prop :=
  ∃ a b c, Allocation N a b c ∧ OnTime n a b c
variable {N n m j a b c : ℕ}
theorem can_mono (h : j ≤ n) (hc : Can (2^j) a b c) : Can (2^n) a b c := by sorry
theorem onTime_succ_iff : OnTime (n+1) a b c ↔ Can (2^(n+1)) a b c ∧ ¬ Can (2^n) a b c := by sorry
theorem spectrum_iff (hN : 3 ≤ N) : Spectrum N n ↔ 2*N ≤ 3 * ((4 * 2^n + 2) / 3) ∧ (n = 0 ∨ (2 * 2^(n-1) + 2)
    / 3 < N - 1) := by sorry
theorem spectrum_width (hN : 3 ≤ N) (h : Spectrum N n) (h' : Spectrum N m) : m ≤ n + 2 := by sorry
theorem spectrum_between (hN : 3 ≤ N) (h : Spectrum N n) (h' : Spectrum N m) (hn : n ≤ j) (hm : j ≤ m) :
    Spectrum N j := by sorry
theorem spectrum_middle (hN : 3 ≤ N) (h : Spectrum N n) (h' : Spectrum N (n+2)) : Allocation N 0 (N/2)
    ((N+1)/2) ∧ OnTime (n+1) 0 (N/2) ((N+1)/2) := by sorry
theorem sharp_spectrum {k : ℕ} (hk : 1 ≤ k) : Spectrum (2 * 4^k + 1) n ↔ 2*k ≤ n ∧ n ≤ 2*k + 2 := by sorry
theorem nine_spectrum : Spectrum 9 n ↔ 2 ≤ n ∧ n ≤ 4 := by sorry
theorem nine_fastest (ha : Allocation 9 a b c) : Can (2^2) a b c ↔ a = 3 ∧ b = 3 ∧ c = 3 := by sorry
end
section -- Burning.Binary
theorem covers_good (I J K : Type) [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J]
    [DecidableEq K] (n : ℕ) : Covers 2 I J K n ↔ Good n (Fintype.card I) (Fintype.card J) (Fintype.card K) :=
    by sorry
variable {r : ℕ} {A B C : Set (V 2 r)}
theorem binary_deadline (h : ∃ t, Full A B C t) (hc : Nat.card A + Nat.card B + Nat.card C = r+2) (hab :
    Nat.card A ≤ Nat.card B) (hbc : Nat.card B ≤ Nat.card C) (n : ℕ) : Full A B C (n+1) ↔ Can (2^n) (Nat.card
    A) (Nat.card B) (Nat.card C) := by sorry
theorem binary_check {a b c n : ℕ} (ht : Allocation (r+2) a b c) : Deadline 2 a b c n ↔ Can (2^n) a b c := by
    sorry
end
section -- Burning.TripleLines
def Tlocal (a b c d e f : ℕ) : Prop :=
  let D := d + e + f
  2*a ≤ D+d ∧ 2*b ≤ D+e ∧ 2*c ≤ D+f ∧
  2*a+d ≤ 2*D ∧ 2*b+e ≤ 2*D ∧ 2*c+f ≤ 2*D ∧
  4*a+2*b+e ≤ 3*D+d+2 ∧ 4*b+2*a+d ≤ 3*D+e+2 ∧
  4*b+2*c+f ≤ 3*D+e+2 ∧ 4*c+2*b+e ≤ 3*D+f+2 ∧
  4*c+2*a+d ≤ 3*D+f+2 ∧ 4*a+2*c+f ≤ 3*D+d+2 ∧
  2*(a+b)+d+2*e ≤ 3*D+2 ∧ 2*(b+a)+e+2*d ≤ 3*D+2 ∧
  2*(b+c)+e+2*f ≤ 3*D+2 ∧ 2*(c+b)+f+2*e ≤ 3*D+2 ∧
  2*(c+a)+f+2*d ≤ 3*D+2 ∧ 2*(a+c)+d+2*f ≤ 3*D+2 ∧
  ∀ k : ℤ, 0 ≤ k → k < 3 →
    (2*(a:ℤ)+d-k)/3 + (2*(b:ℤ)+e-k)/3 + (2*(c:ℤ)+f-k)/3 + k ≤ (D:ℤ)
variable {a b c d e f : ℕ} {i j l k : ℤ}
theorem three_local : AllCheck 3 a b c d e f ↔ Tlocal a b c d e f := by sorry
end
section -- Burning.Ternary
theorem ternary_local_iff {a b c : ℕ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (n : ℕ) : (Tlocal a b c (diag
    n) (off n) (off n) ∧ Tlocal b c a (diag n) (off n) (off n) ∧ Tlocal c a b (diag n) (off n) (off n)) ↔
    a+b+c ≤ 2^n+1 ∧ 2*c ≤ 2^n+2^n/3 ∧ 2*c+b ≤ (3*2^n+1)/2 := by sorry
theorem ternary_iff {a b c : ℕ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (n : ℕ) : (AllCheck 3 a b c (diag n)
    (off n) (off n) ∧ AllCheck 3 b c a (diag n) (off n) (off n) ∧ AllCheck 3 c a b (diag n) (off n) (off n)) ↔
    a+b+c ≤ 2^n+1 ∧ 2*c ≤ 2^n+2^n/3 ∧ 2*c+b ≤ (3*2^n+1)/2 := by sorry
end
section -- Burning.TernaryEnds
def ThreeCan (D a b c : ℕ) : Prop :=
  if a = 0 then 2*c ≤ D+1
  else a+b+c ≤ D+1 ∧ 2*c ≤ D+D/3 ∧ 2*c+b ≤ (3*D+1)/2
variable {N D a b c n : ℕ}
theorem three_empty_iff (hbc : b ≤ c) : (EmptyCheck 3 b c (diag n) (off n) (off n) ∧ EmptyCheck 3 b c (off n)
    (diag n) (off n) ∧ EmptyCheck 3 b c (off n) (off n) (diag n)) ↔ 2*c ≤ 2^n+1 := by sorry
theorem balanced_threeCan_iff (hN : 3 ≤ N) : ThreeCan D (N/3) ((N+1)/3) ((N+2)/3) ↔ N ≤ D+1 := by sorry
theorem concentrated_threeCan_iff : ThreeCan D 0 1 (N-1) ↔ 2*(N-1) ≤ D+1 := by sorry
theorem threeCan_lower_bound (ha : Allocation N a b c) (hc : ThreeCan D a b c) : N ≤ D+1 := by sorry
theorem threeCan_upper_bound (ha : Allocation N a b c) (h : 2*(N-1) ≤ D+1) : ThreeCan D a b c := by sorry
theorem exists_threeCan_iff (hN : 3 ≤ N) : (∃ a b c, Allocation N a b c ∧ ThreeCan D a b c) ↔ N ≤ D+1 := by
    sorry
theorem all_threeCan_iff (hN : 3 ≤ N) : (∀ a b c, Allocation N a b c → ThreeCan D a b c) ↔ 2*(N-1) ≤ D+1 := by
    sorry
end
section -- Burning.Height
noncomputable def height (p a : ℕ) (m : ℤ) : ℤ :=
  Classical.choose (peak_exists p (topLine p a m 0) 0)
theorem height_spec (p a : ℕ) (m : ℤ) : (∀ q, RangeQ p q → topLine p a m 0 q ≤ height p a m) ∧ ∃ q, RangeQ p q
    ∧ topLine p a m 0 q = height p a m := by sorry
noncomputable def ht (p a : ℕ) : ℤ := height p a 0
noncomputable def gt (p a : ℕ) : ℤ := height p a 1
end
section -- Burning.HeightMono
variable {p a b : ℕ} [NeZero p] {m q : ℤ}
omit [NeZero p] in
theorem topLine_z_bound (a : ℕ) (m : ℤ) (hq : RangeQ p q) (z : ℤ) : min ((a : ℤ)*q) (m+p*z)-q*z ≤ topLine p a
    m 0 q := by sorry
theorem topLine_z_attain (a : ℕ) (m q : ℤ) : ∃ z : ℤ, min ((a : ℤ)*q) (m+p*z)-q*z = topLine p a m 0 q := by
    sorry
omit [NeZero p] in
theorem height_bound (hq : RangeQ p q) (z : ℤ) : min ((a : ℤ)*q) (m+p*z)-q*z ≤ height p a m := by sorry
theorem height_attain (a : ℕ) (m : ℤ) : ∃ q z : ℤ, RangeQ p q ∧ min ((a : ℤ)*q) (m+p*z)-q*z = height p a m :=
    by sorry
theorem height_mono (hab : a ≤ b) (m : ℤ) : height p a m ≤ height p b m := by sorry
theorem height_shift (a : ℕ) (m : ℤ) : height p a m ≤ height p a (m+1) ∧ height p a (m+1) ≤ height p a m + 1
    := by sorry
theorem height_neg (a : ℕ) (m : ℤ) : height p a (-m) = height p a m - m := by sorry
theorem height_neg_one (a : ℕ) : height p a (-1) = gt p a - 1 := by sorry
theorem height_step (a : ℕ) (ha : 0 < a) : ht p a + 1 ≤ gt p (a+1) := by sorry
end
section -- Burning.Ends
variable {p a b c n N : ℕ} [NeZero p]
theorem ternary_check (h : Allocation N a b c) : Deadline 3 a b c n ↔ ThreeCan (2^n) a b c := by sorry
def Slow (p c n : ℕ) : Prop :=
  if n%2 = 0 then 3*ht p c + 1 ≤ ((2:ℤ)^n) else 3*gt p c - 1 ≤ ((2:ℤ)^n)
theorem empty_deadline (hbc : b ≤ c) : Deadline p 0 b c n ↔ Slow p c n := by sorry
theorem slow_mono (h : b ≤ c) (hs : Slow p c n) : Slow p b n := by sorry
end
section -- Burning.SmallHeight
variable {p : ℕ}
theorem ht_two_lower (hp : 5 ≤ p) : ((p : ℤ)-1)/2 ≤ ht p 2 := by sorry
theorem ht_three_lower (hp : 5 ≤ p) : 2*(p : ℤ)/3 ≤ ht p 3 := by sorry
theorem gt_three_lower (hp : 5 ≤ p) : 2*((p : ℤ)+1)/3 ≤ gt p 3 := by sorry
theorem ht_four_lower (hp : 5 ≤ p) : (p : ℤ)-1 ≤ ht p 4 := by sorry
theorem ht_five_lower (hp : 5 ≤ p) : 6*((p : ℤ)-1) ≤ 5*ht p 5 := by sorry
theorem ht_five_five : 6 ≤ ht 5 5 := by sorry
theorem ht_seven_five : 8 ≤ ht 7 5 := by sorry
end
section -- Burning.HeightBounds
def halfProd (p : ℕ) : ℤ := ((p:ℤ)/2)*((p:ℤ)-((p:ℤ)/2))
theorem halfProd_bounds (p : ℕ) : (p:ℤ)^2-1 ≤ 4*halfProd p ∧ 4*halfProd p ≤ (p:ℤ)^2 := by sorry
theorem le_halfProd (p : ℕ) (q : ℤ) : q*(p-q) ≤ halfProd p := by sorry
variable {p : ℕ} [NeZero p]
theorem topLine_scaled_bounds (n : ℕ) (d k q : ℤ) (hq : RangeQ p q) : ((n:ℤ)-1)*(q*(p-q)) + q*(d-k) ≤
    (p:ℤ)*topLine p n d k q ∧ (p:ℤ)*topLine p n d k q ≤ (n:ℤ)*(q*(p-q)) + q*(d-k) := by sorry
theorem ht_upper (n : ℕ) (_hn : 0<n) : (p:ℤ)*ht p n ≤ (n:ℤ)*halfProd p := by sorry
theorem ht_lower (n : ℕ) (_hn : 0<n) : ((n:ℤ)-1)*halfProd p ≤ (p:ℤ)*ht p n := by sorry
theorem ht_coarse (n : ℕ) (hn : 0<n) : 4*ht p n ≤ (n:ℤ)*p := by sorry
theorem ht_one : ht p 1 = 0 := by sorry
end
section -- Burning.SmallBudget
variable {p a b c D : ℕ}
theorem small_budget [Fact p.Prime] (hp : 5 ≤ p)
    (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (hn : a+b+c ≤ 6)
    (hD : 3 * ht p (a+b+c-1) + 1 ≤ D ∨ 3 * gt p (a+b+c-1) - 1 ≤ D) :
    let s := ht p a + ht p b + ht p c
    s + ht p c + p - 1 ≤ (D:ℤ) ∧ 3*s + 2*p - 2 ≤ 2*(D:ℤ) := by sorry
end
section -- Burning.LargeBudget
theorem large_budget {p a b c D : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (ha : 0<a)
    (hab : a≤b) (hbc : b≤c) (hn : 7 ≤ a+b+c)
    (hD : 3 * ht p (a+b+c-1) + 1 ≤ D ∨ 3 * gt p (a+b+c-1) - 1 ≤ D) :
    let s := ht p a + ht p b + ht p c
    s + ht p c + p - 1 ≤ (D:ℤ) ∧ 3*s + 2*p - 2 ≤ 2*(D:ℤ) := by sorry
end
section -- Burning.SlowPos
variable {p : ℕ} [NeZero p]
theorem slow_positive {a b c d e f : ℕ} {h : ℤ}
    (hh : ht p a ≤ h ∧ ht p b ≤ h ∧ ht p c ≤ h)
    (hmin : h ≤ d ∧ h ≤ e ∧ h ≤ f)
    (hclose : d≤e+1 ∧ e≤d+1 ∧ e≤f+1 ∧ f≤e+1 ∧ f≤d+1 ∧ d≤f+1)
    (hbudget : let s := ht p a + ht p b + ht p c
               s + h + p - 1 ≤ (d:ℤ)+e+f ∧ 3*s + 2*p - 2 ≤ 2*((d:ℤ)+e+f)) :
    AllCheck p a b c d e f := by sorry
end
section -- Burning.Slowest
variable {a b c n N p : ℕ} [Fact p.Prime]
theorem slowest (hN : 3 ≤ N) : (∀ a b c, Allocation N a b c → Deadline p a b c n) ↔ Slow p (N-1) n := by sorry
end
section -- Burning.Family
def familyU (h : ℕ) : ℕ := (2^(7+4*h)-128)/120
theorem family_power (h : ℕ) : 2^(7+4*h) = 128 + 120 * familyU h := by sorry
theorem familyU_strict : StrictMono familyU := by sorry
theorem family_coeff (h : ℕ) : diag (7+4*h) = 42 + 40 * familyU h ∧ off (7+4*h) = 43 + 40 * familyU h := by
    sorry
theorem expand_allCheck {a b c d e f : ℕ} (ha : AllCheck 11 a b c d e f) (u : ℕ) : AllCheck 11 (a+11*u)
    (b+11*u) (c+11*u) (d+40*u) (e+40*u) (f+40*u) := by sorry
theorem family_pass (h : ℕ) {a b c : ℕ} (ha : AllCheck 11 a b c 42 43 43) : AllCheck 11 (a+11*familyU h)
    (b+11*familyU h) (c+11*familyU h) (diag (7+4*h)) (off (7+4*h)) (off (7+4*h)) := by sorry
theorem family_fail (h : ℕ) : ¬ AllCheck 11 (12+11*familyU h) (12+11*familyU h) (12+11*familyU h) (diag
    (7+4*h)) (off (7+4*h)) (off (7+4*h)) := by sorry
end
section -- Burning.Example
theorem eleven_pass : AllCheck 11 11 12 13 42 43 43 ∧ AllCheck 11 12 13 11 42 43 43 ∧ AllCheck 11 13 11 12 42
    43 43 := by sorry
theorem eleven_fail : ¬ AllCheck 11 12 12 12 42 43 43 := by sorry
end
section -- Burning.Eleven
theorem imbalanced (h : ℕ) : Deadline 11 (11+11*familyU h) (12+11*familyU h) (13+11*familyU h) (7+4*h) ∧
    ¬Deadline 11 (12+11*familyU h) (12+11*familyU h) (12+11*familyU h) (7+4*h) := by sorry
theorem earlier_impossible (h : ℕ) {a b c : ℕ} (hA : Allocation (36+33*familyU h) a b c) : ¬Deadline 11 a b c
    (6+4*h) := by sorry
end
section -- Burning.NextEleven
theorem next_eleven (h : ℕ) : Deadline 11 (12+11*familyU h) (12+11*familyU h) (12+11*familyU h) (8+4*h) := by
    sorry
end
section -- Burning.Times
variable {p r a b c n : ℕ} [Fact p.Prime]
variable {A B C : Set (V p r)}
def Minimum (A B C : Set (V p r)) : Prop :=
  (∃ t, Full A B C t) ∧ Nat.card A + Nat.card B + Nat.card C = r+2
theorem unsatisfied_zero (h : Minimum A B C) : ¬ Full A B C 0 := by sorry
theorem sorted_times (h : Minimum A B C) : ∃ a b c, Allocation (r+2) a b c ∧ ∀ n, Full A B C (n+1) ↔ Deadline
    p a b c n := by sorry
theorem allocation_times (p : ℕ) [Fact p.Prime] (ha : Allocation (r+2) a b c) : ∃ A B C : Set (V p r), Minimum
    A B C ∧ Nat.card A = a ∧ Nat.card B = b ∧ Nat.card C = c ∧ ∀ n, Full A B C (n+1) ↔ Deadline p a b c n :=
    by sorry
theorem some_deadline : (∃ A B C : Set (V p r), Minimum A B C ∧ Full A B C (n+1)) ↔ ∃ a b c, Allocation (r+2)
    a b c ∧ Deadline p a b c n := by sorry
theorem every_deadline (hr : 0 < r) : (∀ A B C : Set (V p r), Minimum A B C → Full A B C (n+1)) ↔ Slow p (r+1)
    n := by sorry
end
section -- Burning.Results
variable {p r a b c n : ℕ} [Fact p.Prime]
variable {A B C : Set (V p r)}
def Exactly (A B C : Set (V p r)) (t : ℕ) : Prop :=
  Full A B C t ∧ ∀ j, j < t → ¬ Full A B C j
theorem full_mono {G : Type} [AddCommGroup G] {X Y Z : Set G} {i j : ℕ} (e : Full X Y Z i) (h : i ≤ j) : Full
    X Y Z j := by sorry
theorem exact_succ_iff {G : Type} [AddCommGroup G] {X Y Z : Set G} : (Full X Y Z (n+1) ∧ ∀ j, j < n+1 → ¬ Full
    X Y Z j) ↔ Full X Y Z (n+1) ∧ ¬ Full X Y Z n := by sorry
theorem binary_fast (hr : 0 < r) : (∃ A B C : Set (V 2 r), Minimum A B C ∧ Full A B C (n+1)) ↔ 2*(r+2) ≤ 3 *
    ((4 * 2^n + 2) / 3) := by sorry
theorem ternary_fast (hr : 0 < r) : (∃ A B C : Set (V 3 r), Minimum A B C ∧ Full A B C (n+1)) ↔ r+2 ≤ 2^n+1 :=
    by sorry
theorem binary_spectrum : (∃ A B C : Set (V 2 r), Minimum A B C ∧ Exactly A B C (n+1)) ↔ Spectrum (r+2) n :=
    by sorry
local instance instFactPrimeOfNatNat_burning : Fact (Nat.Prime 11) := ⟨by decide⟩
theorem eleven_times (h : ℕ) :
    let u := familyU h
    let r := 34+33*u
    (∀ A B C : Set (V 11 r), Minimum A B C → ¬ Full A B C (7+4*h)) ∧
    (∃ A B C : Set (V 11 r), Minimum A B C ∧ Nat.card A = 11+11*u ∧
      Nat.card B = 12+11*u ∧ Nat.card C = 13+11*u ∧ Exactly A B C (8+4*h)) ∧
    (∃ A B C : Set (V 11 r), Minimum A B C ∧ Nat.card A = 12+11*u ∧
      Nat.card B = 12+11*u ∧ Nat.card C = 12+11*u ∧ Exactly A B C (9+4*h)) := by sorry
theorem ternary_gap {N : ℕ} (hN : 3 ≤ N) (hfast : N ≤ 2^n+1) (hprev : ∀ j < n, ¬ N ≤ 2^j+1) : ¬ 2*(N-1) ≤
    2^n+1 ∧ 2*(N-1) ≤ 2^(n+1)+1 := by sorry
end
section -- Burning.Paired
theorem pair_nonempty (B C : ℤ → ℤ) (m : ℤ) : ((Finset.Icc 0 (max 0 m)).image (fun b => B b + C
    (m-b))).Nonempty := by sorry
def pairMax (B C : ℤ → ℤ) (m : ℤ) : ℤ :=
  ((Finset.Icc 0 (max 0 m)).image (fun b => B b + C (m-b))).max' (pair_nonempty B C m)
theorem pairMax_spec (B C : ℤ → ℤ) (m : ℤ) (hm : 0 ≤ m) : (∀ b, 0 ≤ b → b ≤ m → B b + C (m-b) ≤ pairMax B C m)
    ∧ ∃ b, 0 ≤ b ∧ b ≤ m ∧ B b + C (m-b) = pairMax B C m := by sorry
def ceilBound (z d a : ℤ) : ℤ := -((d-z)/a)
theorem ceilBound_le {a : ℤ} (ha : 0 < a) (z d x : ℤ) : ceilBound z d a ≤ x ↔ z-a*x ≤ d := by sorry
def PairTest (p : ℕ) (d budget : ℤ) (A B C : ℤ → ℤ) : Prop :=
  ∀ a m : ℤ, 0 < a → 0 ≤ m → a+m ≤ p →
    A a + pairMax B C m + ((p:ℤ)-a-m)*ceilBound (A a) d a ≤ budget
def Paired (p : ℕ) (d e f k : ℤ) (A B C : ℤ → ℤ) : Prop :=
  PairTest p d (d+e+f-k) A B C ∧ PairTest p e (d+e+f-k) B C A ∧
    PairTest p f (d+e+f-k) C A B
variable {p : ℕ} {d e f k T : ℤ} {A B C : ℤ → ℤ}
theorem PairTest.iff_triples : PairTest p d T A B C ↔ ∀ a b c : ℤ, 0 < a → 0 ≤ b → 0 ≤ c → a+b+c ≤ p → A a + B
    b + C c + ((p:ℤ)-a-b-c)*ceilBound (A a) d a ≤ T := by sorry
theorem check_iff_paired (hp : 0 < p) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) (hA : A 0 = 0) (hB : B 0 = 0) (hC
    : C 0 = 0) : Check p d e f k A B C ↔ Paired p d e f k A B C := by sorry
theorem topLine_zero (p n : ℕ) [NeZero p] (d k : ℤ) : topLine p n d k 0 = 0 := by sorry
theorem allCheck_iff_paired (p a b c d e f : ℕ) [NeZero p] : AllCheck p a b c d e f ↔ ∀ k : ℤ, 0 ≤ k → k < p →
    Paired p d e f k (topLine p a d k) (topLine p b e k) (topLine p c f k) := by sorry
end
section -- Burning.Bounds
def scanSize (p : ℕ) : ℕ :=
  3*p*(3*(p+1) + 3*(p + (∑ m ∈ Finset.range p, (m+1)) +
    (∑ j ∈ Finset.range p, (p-j))))
theorem scan_cubic {p : ℕ} (hp : 1 ≤ p) : scanSize p ≤ 45*p^3 := by sorry
theorem allocation_count (N : ℕ) : Nat.card {x : ℕ × ℕ × ℕ // Allocation N x.1 x.2.1 x.2.2} ≤ (N+1)^2 := by
    sorry
theorem saturation {p r t : ℕ} [Fact p.Prime] : IsLeast {n : ℕ | ∃ A B C : Set (V p r), Nat.card A + Nat.card
    B + Nat.card C = n ∧ Full A B C t} (r+2) ↔ ∃ A B C : Set (V p r), Minimum A B C ∧ Full A B C t := by sorry
theorem binary_rank_one : Can 1 1 1 1 ∧ ¬ Can 1 0 1 2 ∧ Can 2 0 1 2 := by sorry
end
section -- Burning.Arithmetic
inductive Power : ℕ → ℕ → ℕ → Prop
  | zero : Power 0 1 0
  | one : Power 1 2 0
  | digit {n v c : ℕ} (hn : 2 ≤ n) (prev : Power (n/2) v c) :
      Power n (v*v*2^(n%2)) (c+2)
theorem power_log (n : ℕ) : Power n (2^n) (2*n.log2) := by sorry
def ScalarStep (x y z : ℤ) : Prop :=
  z = x ∨ z = y ∨ z = -x ∨ z = x+y ∨ z = x-y ∨ z = x*y ∨
    z = x/y ∨ (0 < y ∧ z = x%y) ∨ z = min x y ∨ z = max x y
theorem scalar_step {b : ℕ} {x y z : ℤ} (hb : 1 ≤ b) (hx : x.natAbs ≤ 2^b) (hy : y.natAbs ≤ 2^b) (hz :
    ScalarStep x y z) : z.natAbs ≤ 2^(2*b) := by sorry
def Scalar (b : ℕ) : ℕ → ℤ → Prop
  | 0, z => z.natAbs ≤ 2^b
  | k+1, z => ∃ x y, Scalar b k x ∧ Scalar b k y ∧ ScalarStep x y z
theorem scalar_width {b k : ℕ} (hb : 1 ≤ b) {z : ℤ} (h : Scalar b k z) : z.natAbs ≤ 2^(2^k*b) := by sorry
theorem scalar_inputs (n N p : ℕ) : max (max (2^n) N) (max p 3) ≤ 2^(n+N.log2+p.log2+2) := by sorry
theorem binary_floors (n : ℕ) : (2 * 2^n + 2) / 3 = 2^n - 2^n/3 ∧ (4 * 2^n + 2) / 3 = 2^n + 2^n/3 + 1 := by
    sorry
end
section -- Burning.RankOne
theorem rank_one_example (v : V 2 1) : Exactly ({0} : Set (V 2 1)) {0} {1} 1 ∧ Exactly (Set.univ : Set (V 2
    1)) {v} ∅ 2 := by sorry
end
section -- Burning.Pair
theorem rebalance_pair {p : ℕ} [NeZero p] {r s U V W T : ℕ} (hrs : r+1 < s) (hsp : s < p) (h1 : (U : ZMod p) -
    W = ↑(r+1 : ℕ)) (h2 : (V : ZMod p) - T = ↑(s-1 : ℕ)) : ∃ U' V' W' T' : ℕ, U' + V' = U + V ∧ W' + T' = W +
    T ∧ (U' : ZMod p) - W' = r ∧ (V' : ZMod p) - T' = s := by sorry
end
section -- Burning.Smooth
variable {p : ℕ} [NeZero p] {I : Type} [Fintype I] [DecidableEq I]
theorem smooth (x : I → ZMod p) : ∃ y : I → ZMod p, (∀ i j, (y i).val ≤ (y j).val + 1) ∧ (∑ i, (y i).val) = (∑
    i, (x i).val) ∧ ∀ u v : ℕ, y ∈ u • units p I + -(v • units p I) → x ∈ u • units p I + -(v • units p I) :=
    by sorry
end
section -- Burning.Transfer
variable {p r : ℕ} [Fact p.Prime]
theorem move_seed {A B C : Set (V p r)} (h : Minimum A B C) (ha : 0 ∈ A) (hb : 0 ∈ B) {x : V p r} (hx : x ∈ A)
    (hn : x ≠ 0) : x ∉ C ∧ Minimum (A \ {x}) B (insert x C) := by sorry
local instance instFactPrimeOfNatNat_burning_1 : Fact (Nat.Prime 11) := ⟨by decide⟩
theorem eleven_transfer (h : ℕ) :
    let u := familyU h
    let m := 12+11*u
    let r := 34+33*u
    ∃ (A B C : Set (V 11 r)) (x : V 11 r), 0 ∈ A ∧ 0 ∈ B ∧
      x ∈ A ∧ x ≠ 0 ∧ x ∉ C ∧ Nat.card A = m ∧ Nat.card B = m ∧ Nat.card C = m ∧
      Minimum A B C ∧ Exactly A B C (9+4*h) ∧
      Minimum (A \ {x}) B (insert x C) ∧ Exactly (A \ {x}) B (insert x C) (8+4*h) := by sorry
end
section -- Burning.WindowDefs
def scale (p : ℕ) : ℤ := ((p:ℤ)^2-1)/3
def wtQ (p : ℕ) (i : ℤ) : ℤ := i*(p-i)
def Critical (p : ℕ) (i j l : ℤ) : Prop :=
  i+j+l = p ∧ ((p:ℤ)/3 ≤ i ∧ i ≤ (p:ℤ)/3+1) ∧
  ((p:ℤ)/3 ≤ j ∧ j ≤ (p:ℤ)/3+1) ∧ ((p:ℤ)/3 ≤ l ∧ l ≤ (p:ℤ)/3+1)
variable {p : ℕ} [Fact p.Prime]
theorem scale_cases (hp : 5 ≤ p) : (p:ℤ)=3*((p:ℤ)/3)+1 ∨ (p:ℤ)=3*((p:ℤ)/3)+2 := by sorry
theorem scale_eq (hp : 5 ≤ p) : 3*scale p = (p:ℤ)^2-1 := by sorry
theorem scale_pos (hp : 5 ≤ p) : 0 < scale p := by sorry
end
section -- Burning.FullSlope
def Tight (p a b c d e f : ℕ) (i j l : ℤ) : Prop :=
  ∀ k : ℤ, 0 ≤ k → k < p →
    topLine p a d k i + topLine p b e k j + topLine p c f k l ≤ (d:ℤ)+e+f-k
def CriticalCheck (p a b c d e f : ℕ) : Prop :=
  ∀ i j l : ℤ, Critical p i j l → Tight p a b c d e f i j l
def CriticalDeadline (p a b c n : ℕ) : Prop :=
  CriticalCheck p a b c (diag n) (off n) (off n) ∧
  CriticalCheck p b c a (diag n) (off n) (off n) ∧
  CriticalCheck p c a b (diag n) (off n) (off n)
end
section -- Burning.GapDefs
def Face (p Z a b c i j l x y z e f g : ℤ) : Prop :=
  2*Z + 2*(i*a+j*b+l*c) + (p+i)*x + (p+j)*y + (p+l)*z ≤
    3 * max (p*x+i*a-e) (max (p*y+j*b-f) (p*z+l*c-g))
def Faces (p Z a b c i j l e f g : ℤ) : Prop :=
  ∀ x y z : ℤ, (x-a)%3 = 0 → (y-b)%3 = 0 → (z-c)%3 = 0 →
    Face p Z a b c i j l x y z e f g
def Split (i j l : ℤ) : Prop :=
  (i = 2 ∧ j = -1 ∧ l = -1) ∨ (i = -1 ∧ j = 2 ∧ l = -1) ∨ (i = -1 ∧ j = -1 ∧ l = 2)
def FarPhase (p m n u : ℕ) : Prop :=
  p = 192*m+13 ∧ n%2 = 1 ∧
  16*(2:ℤ)^n = 3*(p:ℤ)^2+5 + 16*((p:ℤ)^2-1)*u
end
section -- Burning.Facets
theorem tight_iff_facets {p a b c d e f : ℕ} [NeZero p] {i j l : ℤ} (hi : RangeQ p i) (hj : RangeQ p j) (hl :
    RangeQ p l) (hs : i+j+l = p) : Tight p a b c d e f i j l ↔ ∀ x y z : ℤ, i*(a-x) + j*(b-y) + l*(c-z) + min
    ((d:ℤ)+p*x-a*i) (min ((e:ℤ)+p*y-b*j) ((f:ℤ)+p*z-c*l)) ≤ (d:ℤ)+e+f := by sorry
theorem tight_iff_three {p a b c d e f : ℕ} [NeZero p] {i j l : ℤ} (hi : RangeQ p i) (hj : RangeQ p j) (hl :
    RangeQ p l) (hs : i+j+l = p) : Tight p a b c d e f i j l ↔ ∀ k : ℤ, (k = ((d:ℤ)-a*i)%p ∨ k = ((e:ℤ)-b*j)%p
    ∨ k = ((f:ℤ)-c*l)%p) → topLine p a d k i + topLine p b e k j + topLine p c f k l ≤ (d:ℤ)+e+f-k := by sorry
end
section -- Burning.Normalize
theorem tight_iff_faces {p a b c d e f : ℕ} [NeZero p] {i j l : ℤ}
    (hi : RangeQ p i) (hj : RangeQ p j) (hl : RangeQ p l) (hs : i+j+l = p)
    (u : ℤ) (hsp : Split (3*i-p) (3*j-p) (3*l-p)) :
    let D : ℤ := (d:ℤ)+e+f
    let Z : ℤ := (p:ℤ)*((a:ℤ)+b+c)-3*D-3*u
    Tight p a b c d e f i j l ↔ Faces p Z ((a:ℤ)-p*u) ((b:ℤ)-p*u) ((c:ℤ)-p*u)
      (3*i-p) (3*j-p) (3*l-p) (3*d-D) (3*e-D) (3*f-D) := by sorry
end
section -- Burning.PhaseBounds
theorem phase_bounds {p m n u N : ℕ} [Fact p.Prime] (hf : FarPhase p m n u) (hu : 40*p ≤ u) (hN : N =
    3*p*u+108*m+8) : 120*(p:ℤ)^2 ≤ N ∧ scale p*((N:ℤ)-3) ≤ (p:ℤ)*2^n ∧ (p:ℤ)*2^n < scale p*((N:ℤ)+7) ∧
    (p:ℤ)*2^n < 2*scale p*((N:ℤ)-3) ∧ (p:ℤ)*N-3*2^n-3*u = 132*(m:ℤ)+8 := by sorry
end
section -- Burning.SharpWin
theorem sharp_win {m i j l e f g : ℤ} (hm : 0 ≤ m) (hs : Split i j l) (he : e ≤ 1) (hf : f ≤ 1) (hg : g ≤ 1) :
    Faces (192*m+13) (132*m+8) (6*m) (36*m+4) (66*m+4) i j l e f g := by sorry
end
section -- Burning.SharpLoss
theorem sharp_loss {m a b c : ℤ} (hm : 0 ≤ m) (hs : a+b+c=108*m+8) (hab : a≤b) (hbc : b≤c) (h₁ : Faces
    (192*m+13) (132*m+8) a b c 2 (-1) (-1) (-2) 1 1) (h₂ : Faces (192*m+13) (132*m+8) b c a 2 (-1) (-1) (-2) 1
    1) (h₃ : Faces (192*m+13) (132*m+8) c a b 2 (-1) (-1) (-2) 1 1) : 60*m+4 ≤ c-a := by sorry
end
section -- Burning.Slopes
variable {p : ℕ} [Fact p.Prime] {i j l : ℤ}
theorem slopes_max (hp : 5 ≤ p) {i j l : ℤ} (hs : i+j+l ≤ p) : wtQ p i + wtQ p j + wtQ p l ≤ 2*scale p ∧ (wtQ
    p i + wtQ p j + wtQ p l = 2*scale p ↔ Critical p i j l) := by sorry
theorem slopes_gap (hp : 5 ≤ p) {i j l : ℤ} (hs : i+j+l ≤ p) (hn : ¬ Critical p i j l) : 2 + wtQ p i + wtQ p j
    + wtQ p l ≤ 2*scale p ∧ 2*(|i-(p:ℤ)/3| + |j-(p:ℤ)/3| + |l-(p:ℤ)/3|) ≤ 4*(2*scale p - (wtQ p i + wtQ p j +
    wtQ p l)) := by sorry
end
section -- Burning.BalancedWin
theorem safe_slopes {p a b c d e f : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (hclose : d≤e+1 ∧ e≤d+1 ∧ e≤f+1 ∧ f≤e+1 ∧
    f≤d+1 ∧ d≤f+1) (k : ℤ) {i j l : ℤ} (hi : RangeQ p i) (hj : RangeQ p j) (hl : RangeQ p l) (_hs : i+j+l ≤ p)
    (hind : 3*(a:ℤ)*wtQ p i ≤ (p:ℤ)*((d:ℤ)+e+f-2) ∧ 3*(b:ℤ)*wtQ p j ≤ (p:ℤ)*((d:ℤ)+e+f-2) ∧ 3*(c:ℤ)*wtQ p l ≤
    (p:ℤ)*((d:ℤ)+e+f-2)) (ht : 3*((a:ℤ)*wtQ p i + b*wtQ p j + c*wtQ p l) + 3*(p:ℤ)^2 ≤ 2*(p:ℤ)*((d:ℤ)+e+f) ∨
    (i+j+l=p ∧ topLine p a d k i + topLine p b e k j + topLine p c f k l ≤ (d:ℤ)+e+f-k)) : ∃ x : ℤ, topLine p
    a d k i - i*x ≤ d ∧ topLine p b e k j - j*x ≤ e ∧ topLine p c f k l - l*x ≤ f ∧ topLine p a d k i +
    topLine p b e k j + topLine p c f k l + ((p : ℤ)-i-j-l)*x ≤ (d:ℤ)+e+f-k := by sorry
variable {p N : ℕ} [Fact p.Prime]
theorem balanced_win {n : ℕ} (hp : 5 ≤ p) (hN : 3 ≤ N) (hbig : scale p*((N:ℤ)+7) ≤ (p:ℤ)*2^n) : Deadline p
    (N/3) ((N+1)/3) ((N+2)/3) n := by sorry
end
section -- Burning.Slacks
variable {p N a b c : ℕ} [Fact p.Prime]
theorem gap_margin (hp : 5 ≤ p) (hN : 120*(p:ℤ)^2 ≤ N) (ha : |3*(a:ℤ)-N| ≤ 54*p) (hb : |3*(b:ℤ)-N| ≤ 54*p) (hc
    : |3*(c:ℤ)-N| ≤ 54*p) (hsum : a+b+c=N) {i j l : ℤ} (hi : RangeQ p i) (hj : RangeQ p j) (hl : RangeQ p l)
    (hs : i+j+l ≤ p) (hn : ¬ Critical p i j l) : 3*((a:ℤ)*wtQ p i + b*wtQ p j + c*wtQ p l)+3*(p:ℤ)^2 ≤ 2*scale
    p*((N:ℤ)-3) := by sorry
theorem individual_margin (hp : 5 ≤ p) (hN : 120*(p:ℤ)^2 ≤ N) (ha : |3*(a:ℤ)-N| ≤ 54*p) {i : ℤ} (hi : RangeQ p
    i) : 3*(a:ℤ)*wtQ p i + 2*(p:ℤ) ≤ scale p*((N:ℤ)-3) := by sorry
end
section -- Burning.Obstruction
variable {p N a b c n : ℕ} [Fact p.Prime]
theorem positive_obstruction (hp : 5 ≤ p) (h : Allocation N a b c) (ha : 0 < a) (hd : Deadline p a b c n) :
    8*scale p*((N:ℤ)-3) + (p:ℤ)*((c:ℤ)-a) ≤ 8*(p:ℤ)*2^n := by sorry
end
section -- Burning.EdgeWindow
theorem empty_window {p N b c n : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (h : Allocation N 0 b c) (hd : Deadline p 0 b
    c n) : scale p*((N:ℤ)-3) ≤ (p:ℤ)*2^n ∧ ((p:ℤ)*2^n < scale p*((N:ℤ)+7) → (N:ℤ) < 27*p) := by sorry
theorem balance_gap {p N a b c n : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (h : Allocation N a b c) (hpos : 8*scale
    p*((N:ℤ)-3) + (p:ℤ)*((c:ℤ)-a) ≤ 8*(p:ℤ)*2^n) (hfail : (p:ℤ)*2^n < scale p*((N:ℤ)+7)) : (c:ℤ)-a < 27*p :=
    by sorry
end
section -- Burning.Window
variable {p N a b c n : ℕ} [Fact p.Prime]
theorem deadline_window (hp : 5 ≤ p) (h : Allocation N a b c) (hd : Deadline p a b c n) : scale p*((N:ℤ)-3) ≤
    (p:ℤ)*2^n ∧ ((p:ℤ)*2^n < scale p*((N:ℤ)+7) → (c:ℤ)-a < 27*p) := by sorry
omit [Fact p.Prime] in
theorem critical_ranges (hp : 5 ≤ p) {i j l : ℤ} (hs : Critical p i j l) : RangeQ p i ∧ RangeQ p j ∧ RangeQ p
    l := by sorry
omit [Fact p.Prime] in
theorem critical_necessary (hp : 5 ≤ p) (ha : 0 < a) (hd : Deadline p a b c n) : CriticalDeadline p a b c n :=
    by sorry
theorem critical_deadline (hp : 5 ≤ p) (hN : 120*(p:ℤ)^2 ≤ N) (hlow : scale p*((N:ℤ)-3) ≤ (p:ℤ)*2^n) (h :
    Allocation N a b c) (hw : (c:ℤ)-a < 27*p) : Deadline p a b c n ↔ CriticalDeadline p a b c n := by sorry
end
section -- Burning.Radius
def distance (N a b c : ℕ) : ℕ :=
  (a - N/3) + (b - (N+1)/3) + (c - (N+2)/3)
theorem distance_eq {N a b c : ℕ} (h : Allocation N a b c) : distance N a b c = max (N/3-a) (c-(N+2)/3) := by
    sorry
theorem distance_bounds {N a b c : ℕ} (h : Allocation N a b c) : 3*distance N a b c ≤ 2*(c-a) ∧ c-a ≤
    2*distance N a b c + 1 := by sorry
theorem nearby_count (p N : ℕ) : Nat.card {x : ℕ × ℕ × ℕ // Allocation N x.1 x.2.1 x.2.2 ∧ x.2.2-x.1 < 27*p} ≤
    (27*p)^2 := by sorry
end
section -- Burning.Separation
variable {p m n u a b c N : ℕ} [Fact p.Prime]
theorem phase_distance_lower (hf : FarPhase p m n u) (hu : 40*p ≤ u) (hN : N = 3*p*u+108*m+8) (h : Allocation
    N a b c) (ht : Deadline p a b c n) : 60*m+4 ≤ c-a ∧ 30*m+2 ≤ distance N a b c := by sorry
theorem phase_distance_upper (hf : FarPhase p m n u) (hu : 40*p ≤ u)
    (hN : N = 3*p*u+108*m+8) :
    let a := p*u+6*m
    let b := p*u+36*m+4
    let c := p*u+66*m+4
    Allocation N a b c ∧ distance N a b c = 30*m+2 ∧ Deadline p a b c n := by sorry
end
section -- Burning.Phases
theorem large_progression (L : ℕ) : ∃ p h : ℕ, p.Prime ∧ L < p ∧ 1 ≤ h ∧ p = 192*h+13 := by sorry
theorem large_phase {p h : ℕ} (he : p = 192*h+13) (L : ℕ) : ∃ n u : ℕ, n % 2 = 1 ∧ L ≤ u ∧ 16*(2:ℤ)^n =
    3*(p:ℤ)^2+5 + 16*((p:ℤ)^2-1)*u := by sorry
end
section -- Burning.Optimal
def Distances (p N n : ℕ) : Set ℕ :=
  {d | ∃ a b c, Allocation N a b c ∧ Deadline p a b c n ∧ distance N a b c = d}
def Nearest (p N n d : ℕ) : Prop :=
  (∀ j < n, ¬ (Distances p N j).Nonempty) ∧ IsLeast (Distances p N n) d
variable {p N n d r : ℕ} [Fact p.Prime]
theorem distances_iff : (Distances p (r+2) n).Nonempty ↔ ∃ A B C : Set (V p r), Minimum A B C ∧ Full A B C
    (n+1) := by sorry
theorem nearest_times (h : Nearest p (r+2) n d) : (∀ A B C : Set (V p r), Minimum A B C → ¬ Full A B C n) ∧ ∃
    A B C : Set (V p r), Minimum A B C ∧ Exactly A B C (n+1) ∧ Allocation (r+2) (Nat.card A) (Nat.card B)
    (Nat.card C) ∧ distance (r+2) (Nat.card A) (Nat.card B) (Nat.card C) = d := by sorry
theorem nearest_exists (p : ℕ) [Fact p.Prime] (hr : 0 < r) : ∃ n d, Nearest p (r+2) n d := by sorry
theorem close_to_balance (hN : 3 ≤ N) (h : Nearest p N n d) : d < 18*p := by sorry
theorem sharp_distance {m u : ℕ} (hf : FarPhase p m n u) (hu : 40*p ≤ u) (hN : N = 3*p*u+108*m+8) : Nearest p
    N n (30*m+2) := by sorry
theorem infinitely_many_ranks {m : ℕ} (he : p = 192*m+13) (R : ℕ) : ∃ r n, R < r ∧ Nearest p (r+2) n (30*m+2)
    := by sorry
theorem linear_distance (L : ℕ) : ∃ p, p.Prime ∧ L < p ∧ ∀ R : ℕ, ∃ r n d, R < r ∧ Nearest p (r+2) n d ∧ 32*d
    = 5*p-1 := by sorry
end
section -- Burning.Reduced
variable {p N a b c d e f n : ℕ} [Fact p.Prime]
def Few (p a b c d e f : ℕ) (i j l : ℤ) : Prop :=
  ∀ k : ℤ, (k = ((d:ℤ)-a*i)%p ∨ k = ((e:ℤ)-b*j)%p ∨ k = ((f:ℤ)-c*l)%p) →
    topLine p a d k i + topLine p b e k j + topLine p c f k l ≤ (d:ℤ)+e+f-k
def Nine (p a b c d e f : ℕ) : Prop :=
  let q := (p:ℤ)/3
  let t := if (p:ℤ) = 3*q+1 then q else q+1
  let s := (p:ℤ)-2*t
  Few p a b c d e f s t t ∧ Few p a b c d e f t s t ∧ Few p a b c d e f t t s
theorem critical_nine (hp : 5 ≤ p) : CriticalCheck p a b c d e f ↔ Nine p a b c d e f := by sorry
theorem twenty_seven (hp : 5 ≤ p) (hN : 120*(p:ℤ)^2 ≤ N) (hlow : scale p*((N:ℤ)-3) ≤ (p:ℤ)*2^n) (h :
    Allocation N a b c) (hw : (c:ℤ)-a < 27*p) : Deadline p a b c n ↔ Nine p a b c (diag n) (off n) (off n) ∧
    Nine p b c a (diag n) (off n) (off n) ∧ Nine p c a b (diag n) (off n) (off n) := by sorry
theorem thirteen_example : Nearest 13 30428 17 2 ∧ Allocation 30428 10140 10144 10144 ∧ Deadline 13 10140
    10144 10144 17 := by sorry
end
section -- Burning.Candidates
def WindowAt (p N n : ℕ) : Prop :=
  scale p*((N:ℤ)-3) ≤ (p:ℤ)*2^n ∧ (p:ℤ)*2^n < scale p*((N:ℤ)+7)
def center (p n : ℕ) : ℤ := ((p:ℤ)*2^n)/scale p
variable {p N n d start : ℕ} [Fact p.Prime]
theorem ten_totals (hp : 5 ≤ p) : WindowAt p N n ↔ center p n - 6 ≤ (N:ℤ) ∧ (N:ℤ) ≤ center p n + 3 := by sorry
theorem positive_window (hp : 5 ≤ p) (hN : 3 ≤ N) (hd : 0 < d) (h : Nearest p N n d) : WindowAt p N n := by
    sorry
theorem next_balanced (hp : 5 ≤ p) (hN : 13 ≤ N) (h : scale p*((N:ℤ)-3) ≤ (p:ℤ)*2^n) : Deadline p (N/3)
    ((N+1)/3) ((N+2)/3) (n+1) := by sorry
theorem no_earlier (hp : 5 ≤ p) (hN : 13 ≤ N) (h : WindowAt p N n) : ∀ j < n, ¬ (Distances p N j).Nonempty :=
    by sorry
theorem center_eventually (hp : 5 ≤ p) : ∃ start, 120*(p:ℤ)^2 + 6 ≤ center p start := by sorry
theorem large_total (hp : 5 ≤ p) (hs : 120*(p:ℤ)^2 + 6 ≤ center p start) (hn : start ≤ n) (hw : WindowAt p N
    n) : 120*(p:ℤ)^2 ≤ N := by sorry
end
section -- Burning.PowerCycle
theorem power_cycle {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (start n : ℕ) (hn : start ≤ n) : ∃ m u : ℕ, start ≤ m
    ∧ m < start+p^2 ∧ m ≤ n ∧ (2:ℤ)^n = 2^m + 3 * scale p * u := by sorry
end
section -- Burning.RepeatSlope
theorem repeat_critical {p a b c n n' u : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (he : (2:ℤ)^n' = 2^n + 3 * scale p *
    u) : CriticalDeadline p (a+p*u) (b+p*u) (c+p*u) n' ↔ CriticalDeadline p a b c n := by sorry
end
section -- Burning.Repeat
variable {p N n m u d start : ℕ} [Fact p.Prime]
theorem repeat_center (hp : 5 ≤ p) (he : (2:ℤ)^n = 2^m + 3 * scale p * u) : center p n = center p m +
    3*((p:ℤ)*u) := by sorry
theorem repeat_distances (hp : 5 ≤ p) (hN : 120*(p:ℤ)^2 ≤ N) (hw : WindowAt p N m) (he : (2:ℤ)^n = 2^m + 3 *
    scale p * u) : Distances p (N+3*(p*u)) n = Distances p N m := by sorry
theorem finite_search (hp : 5 ≤ p) (hs : 120*(p:ℤ)^2 + 6 ≤ center p start) (hN : 3 ≤ N) (hd : 0 < d) (h :
    Nearest p N n d) : ∃ M k, 3 ≤ M ∧ k < start+p^2 ∧ WindowAt p M k ∧ Nearest p M k d := by sorry
end
section -- Burning.Revised
theorem worked_thirteen :
    let row := fun (a b : ℕ) =>
      let d : ℤ := diag 17
      let e : ℤ := off 17
      let k := (e-4*b)%13
      (k, topLine 13 a d k 5, topLine 13 b e k 4,
        k + topLine 13 a d k 5 + 2 * topLine 13 b e k 4)
    (diag 17, off 17) = (43690, 43691) ∧
    row 10142 10143 = (12, 48005, 41528, 131073) ∧
    row 10140 10144 = (8, 48000, 41532, 131072) := by sorry
theorem revised_preceding (h : ℕ) {a b c : ℕ} (ha : Allocation (36 + 33 * familyU h) a b c) : ¬ Deadline 11 a
    b c (6 + 4 * h) := by sorry
theorem revised_following (h : ℕ) : Deadline 11 (12+11*familyU h) (12+11*familyU h) (12+11*familyU h) (8+4*h)
    := by sorry
theorem revised_five_columns (d k q : ℤ) (hd : d = 42 ∨ d = 43) (hk : 0 ≤ k) (hk' : k ≤ 10) (hq : RangeQ 11 q)
    : topLine 11 11 d k q - q*7 ≤ max 12 (15-k) ∧ topLine 11 12 d k q - q*7 ≤ min 16 (22-k) ∧ topLine 11 13 d
    k q - q*7 ≤ max 16 (min 20 (22-k)) := by sorry
end
end Burning
