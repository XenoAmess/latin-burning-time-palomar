module

public import Burning.Reduced

@[expose] public section
namespace Burning

/-- Prior to the first occurrence of the desired residue no two powers
can coincide modulo the given modulus. A coincidence would persist
under the same number of further doublings. -/
private theorem short_residue {M : ℕ} (hM : 0 < M) (start n : ℕ) (hn : start ≤ n) :
    ∃ m : ℕ, start ≤ m ∧ m ≤ start+M ∧ m ≤ n ∧ 2^m ≡ 2^n [MOD M] := by
  let P (m : ℕ) := start ≤ m ∧ 2^m ≡ 2^n [MOD M]
  have hw : ∃ m, P m := ⟨n, hn, Nat.ModEq.refl _⟩
  let m := Nat.find hw
  obtain ⟨hs,he⟩ : P m := Nat.find_spec hw
  have bound {t : ℕ} (ht : P t) : m ≤ t := Nat.find_min' hw ht
  have distinct {i j : ℕ} (hi : start ≤ i) (hij : i < j) (hj : j ≤ m)
      (e : 2^i ≡ 2^j [MOD M]) : False := by
    have e' := e.mul_right (2^(m-j))
    rw [← Nat.pow_add, ← Nat.pow_add, show j+(m-j)=m by omega] at e'
    have h := bound (t := i+(m-j)) ⟨by omega, e'.trans he⟩
    omega
  let f : Fin (m-start) → Fin M :=
    fun i => ⟨2^(start+i.val) % M, Nat.mod_lt _ hM⟩
  have hinj : Function.Injective f := by
    intro i j h
    have eq : 2^(start+i.val) ≡ 2^(start+j.val) [MOD M] := congrArg Fin.val h
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · exact (distinct (by omega) (by omega) (by omega) eq).elim
    · exact heq
    · exact (distinct (by omega) (by omega) (by omega) eq.symm).elim
  have hcard := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_fin, Fintype.card_fin] at hcard
  exact ⟨m,hs,by omega,bound ⟨hn, Nat.ModEq.refl _⟩,he⟩

/-- Any deadline exponent reduces to one of the first p² exponents
after the chosen starting point, with an integral nonnegative shift. -/
theorem power_cycle {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (start n : ℕ)
    (hn : start ≤ n) :
    ∃ m u : ℕ, start ≤ m ∧ m < start+p^2 ∧ m ≤ n ∧
      (2:ℤ)^n = 2^m + 3 * scale p * u := by
  have hp2 : 25 ≤ p^2 := Nat.pow_le_pow_left hp 2
  obtain ⟨m,hs,hu,hle,he⟩ := short_residue (M := p^2-1) (by omega) start n hn
  have hpow : 2^m ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide) hle
  obtain ⟨u,h⟩ := (Nat.modEq_iff_dvd' hpow).mp he
  have e : 2^n = 2^m + (p^2-1)*u := by omega
  have e' : (2:ℤ)^n = 2^m + ((p^2-1:ℕ) : ℤ)*u := by exact_mod_cast e
  rw [Nat.cast_sub (by omega : 1 ≤ p^2), Nat.cast_pow, Nat.cast_one, ← scale_eq hp] at e'
  exact ⟨m,u,hs,by omega,hle,e'⟩

end Burning
