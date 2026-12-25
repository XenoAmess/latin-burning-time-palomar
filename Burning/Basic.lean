module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Data.ZMod.Basic

@[expose] public section
open scoped Pointwise
namespace Burning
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
end Burning
