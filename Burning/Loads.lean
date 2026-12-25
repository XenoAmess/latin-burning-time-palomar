module

public import Burning.Coordinates
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped Pointwise
namespace Burning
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
end Burning
