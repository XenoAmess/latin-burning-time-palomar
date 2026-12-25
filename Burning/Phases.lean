module

public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.NumberTheory.PowModTotient

@[expose] public section
namespace Burning

/-- Primes in the progression used for the lower-bound family. -/
theorem large_progression (L : ℕ) :
    ∃ p h : ℕ, p.Prime ∧ L < p ∧ 1 ≤ h ∧ p = 192*h+13 := by
  obtain ⟨p,hp,hpr,he⟩ := Nat.forall_exists_prime_gt_and_modEq (L+13)
    (by decide : 192 ≠ 0) (by decide : Nat.Coprime 13 192)
  change p % 192 = 13 at he
  exact ⟨p,p/192,hpr,by omega,by omega,by omega⟩

/-- Euler's theorem provides arbitrarily large even exponents. The
quotient of the power minus one by g has forced residue 3 modulo 16. -/
private theorem phase_quotient {g : ℕ} (hg : g % 16 = 5) (L : ℕ) :
    ∃ n u : ℕ, n % 2 = 1 ∧ L ≤ u ∧ 2^(n+1) = g*(3+16*u)+1 := by
  have hg' : 0 < g := by omega
  have hc : Nat.Coprime 2 g := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))
  let M := 4 + g*(3+16*L)
  let r := g.totient * (2*M)
  have hr : 2*M ≤ r := Nat.le_mul_of_pos_left _ (Nat.totient_pos.mpr hg')
  have hev : r % 2 = 0 := by
    have e : r = 2*(g.totient*M) := by unfold r; ring
    omega
  have hM : 4 + g*(3+16*L) ≤ r := by unfold M at hr; omega
  have hmod : 2^r ≡ 1 [MOD g] := by
    unfold r
    rw [pow_mul]
    simpa only [one_pow] using (Nat.ModEq.pow_totient hc).pow (2*M)
  have hl : 1 ≤ 2^r := Nat.one_le_pow _ _ (by decide)
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' hl).mp hmod.symm
  have he : 2^r = g*t+1 := Nat.eq_add_of_sub_eq hl ht
  have h16 : 2^r % 16 = 0 :=
    Nat.dvd_iff_mod_eq_zero.mp (Nat.pow_dvd_pow 2 (show 4 ≤ r by omega))
  have htmod : g*t % 16 = 15 := by omega
  rw [Nat.mul_mod, hg] at htmod
  have ht' : t = 3+16*(t/16) := by omega
  have hlower : 3+16*L ≤ t := by
    apply Nat.le_of_mul_le_mul_left _ hg'
    have hpow : r < 2^r := Nat.lt_two_pow_self
    omega
  refine ⟨r-1,t/16,by omega,by omega,?_⟩
  rw [Nat.sub_add_cancel (by omega : 1 ≤ r), he, ← ht']

/-- Each prime in the progression admits infinitely many odd deadline
indices with the required phase relative to the quadratic scale. -/
theorem large_phase {p h : ℕ} (he : p = 192*h+13) (L : ℕ) :
    ∃ n u : ℕ, n % 2 = 1 ∧ L ≤ u ∧
      16*(2:ℤ)^n = 3*(p:ℤ)^2+5 + 16*((p:ℤ)^2-1)*u := by
  let g := 4608*h^2+624*h+21
  have hg : g % 16 = 5 := by unfold g; omega
  have hsq : p^2 = 8*g+1 := by unfold g; rw [he]; ring
  obtain ⟨n,u,hn,hu,hr⟩ := phase_quotient hg L
  rw [pow_succ] at hr
  have hsq' : (p:ℤ)^2 = 8*g+1 := by exact_mod_cast hsq
  have hr' : (2:ℤ)^n*2 = (g:ℤ)*(3+16*u)+1 := by exact_mod_cast hr
  refine ⟨n,u,hn,hu,?_⟩
  rw [hsq']
  linarith only [hr']

end Burning
