module

public import Burning.WindowDefs

@[expose] public section
namespace Burning

def Tight (p a b c d e f : ℕ) (i j l : ℤ) : Prop :=
  ∀ k : ℤ, 0 ≤ k → k < p →
    topLine p a d k i + topLine p b e k j + topLine p c f k l ≤ (d:ℤ)+e+f-k

def CriticalCheck (p a b c d e f : ℕ) : Prop :=
  ∀ i j l : ℤ, Critical p i j l → Tight p a b c d e f i j l

def CriticalDeadline (p a b c n : ℕ) : Prop :=
  CriticalCheck p a b c (diag n) (off n) (off n) ∧
  CriticalCheck p b c a (diag n) (off n) (off n) ∧
  CriticalCheck p c a b (diag n) (off n) (off n)

end Burning
