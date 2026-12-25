module

public import Burning.Frontier
public import Burning.TripleLines

@[expose] public section

namespace Burning

/-- If two of the three numerators have the same residue, choose that
residue as the common shift. At most two units can be lost to rounding. -/
private theorem shared (A B C D : ℤ)
    (h : ∀ k : ℤ, 0 ≤ k → k < 3 → (A-k)/3 + (B-k)/3 + (C-k)/3 + k ≤ D)
    (he : A % 3 = B % 3 ∨ B % 3 = C % 3 ∨ C % 3 = A % 3) :
    A + B + C ≤ 3 * D + 2 := by
  rcases he with hab | hbc | hca
  · have := h (A%3) (by omega) (by omega)
    omega
  · have := h (B%3) (by omega) (by omega)
    omega
  · have := h (C%3) (by omega) (by omega)
    omega

private theorem shift (A B C t : ℤ) (ht : t = 1 ∨ t = -1) :
    B%3 = C%3 ∨ C%3 = A%3 ∨ A%3 = B%3 ∨
      (A+t)%3 = B%3 ∨ (A+t)%3 = C%3 := by
  omega

private theorem local_sum {a b c d e : ℕ} (h : Tlocal a b c d e e)
    (he : (2*(a:ℤ)+d)%3 = (2*(b:ℤ)+e)%3 ∨ (2*(b:ℤ)+e)%3 = (2*(c:ℤ)+e)%3 ∨
      (2*(c:ℤ)+e)%3 = (2*(a:ℤ)+d)%3) : a+b+c ≤ d+e+e+1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hu⟩ := h
  have := shared _ _ _ _ hu he
  omega

/-- The diagonal count differs from the off-diagonal count by one.
Either two off-diagonal residues agree, or shifting the first residue to
the diagonal makes it equal to one of the two others. -/
private theorem global_sum {a b c d e : ℕ}
    (hd : d = e + 1 ∨ e = d + 1)
    (h₁ : Tlocal a b c d e e) (h₂ : Tlocal b c a d e e) (h₃ : Tlocal c a b d e e) :
    a+b+c ≤ d+e+e+1 := by
  have h := shift (2*(a:ℤ)+e) (2*(b:ℤ)+e) (2*(c:ℤ)+e) (d-e) (by omega)
  rw [show 2*(a:ℤ)+e+((d:ℤ)-e) = 2*(a:ℤ)+d by omega] at h
  rcases h with h | h | h | h | h
  · exact local_sum h₁ (Or.inr (Or.inl h))
  · have := local_sum h₂ (Or.inr (Or.inl h))
    omega
  · have := local_sum h₃ (Or.inr (Or.inl h))
    omega
  · exact local_sum h₁ (Or.inl h)
  · exact local_sum h₁ (Or.inr (Or.inr h.symm))

private theorem local_thresholds {a b c d e D : ℕ}
    (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (hd : d = e + 1 ∨ e = d + 1)
    (hs : d+2*e = D) :
    (Tlocal a b c d e e ∧ Tlocal b c a d e e ∧ Tlocal c a b d e e) ↔
      a+b+c ≤ D+1 ∧ 2*c ≤ D+D/3 ∧ 2*c+b ≤ (3*D+1)/2 := by
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    have hsum := global_sum hd h₁ h₂ h₃
    obtain ⟨_, hb₂, _, _, _, _, _, hcb, _⟩ := h₂
    obtain ⟨hc₃, _, _, _, _, _, _, _, _, _, _, hbc', _⟩ := h₃
    omega
  · rintro ⟨h₁, h₂, h₃⟩
    unfold Tlocal
    dsimp only
    repeat' first | refine And.intro ?_ ?_ | intro k hk hk' | omega

/-- For a sorted allocation with three nonempty parts, the three cyclic
ternary tests reduce to a total bound, a one-part bound and a pair bound. -/
theorem ternary_local_iff {a b c : ℕ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (n : ℕ) :
    (Tlocal a b c (diag n) (off n) (off n) ∧
     Tlocal b c a (diag n) (off n) (off n) ∧
     Tlocal c a b (diag n) (off n) (off n)) ↔
        a+b+c ≤ 2^n+1 ∧ 2*c ≤ 2^n+2^n/3 ∧ 2*c+b ≤ (3*2^n+1)/2 := by
  apply local_thresholds ha hab hbc _ (diag_add_two_off n)
  have := diag_parity n
  omega

/-- Exact deadline test for ternary allocations with all parts occupied. -/
theorem ternary_iff {a b c : ℕ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (n : ℕ) :
    (AllCheck 3 a b c (diag n) (off n) (off n) ∧
     AllCheck 3 b c a (diag n) (off n) (off n) ∧
     AllCheck 3 c a b (diag n) (off n) (off n)) ↔
        a+b+c ≤ 2^n+1 ∧ 2*c ≤ 2^n+2^n/3 ∧ 2*c+b ≤ (3*2^n+1)/2 := by
  rw [three_local, three_local, three_local]
  exact ternary_local_iff ha hab hbc n

end Burning
