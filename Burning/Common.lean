module

public import Burning.Loads

@[expose] public section

open scoped Pointwise
namespace Burning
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

end Burning
