module

public import Burning.Basic
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Group.Pointwise.Set.BigOperators

@[expose] public section

open scoped Pointwise
namespace Burning

def units (p : ℕ) (I : Type) [NeZero p] [DecidableEq I] : Set (I → ZMod p) :=
  Set.range (fun i : I => Pi.single i (1 : ZMod p))

/-- A sum of unit vectors records the multiplicity of each index modulo p. -/
theorem units_iff (p : ℕ) (I : Type) [NeZero p] [Fintype I] [DecidableEq I]
    (x : I → ZMod p) (u : ℕ) :
    x ∈ u • units p I ↔ ∃ a : I → ℕ, (∑ i, a i) = u ∧ ∀ i, x i = (a i : ZMod p) := by
  constructor
  · induction u generalizing x with
    | zero =>
      rw [zero_smul, Set.mem_zero]
      rintro rfl
      exact ⟨fun _ => 0, by simp, by simp⟩
    | succ u ih =>
      rw [succ_nsmul, Set.mem_add]
      rintro ⟨y, hy, _, ⟨i, rfl⟩, rfl⟩
      obtain ⟨a, ha, he⟩ := ih y hy
      refine ⟨fun j => a j + if j = i then 1 else 0, ?_, ?_⟩
      · simp [Finset.sum_add_distrib, ha]
      · intro j
        by_cases hij : j = i <;> simp [hij, he]
  · rintro ⟨a, rfl, he⟩
    rw [← Finset.sum_nsmul_assoc, Set.mem_fintype_sum]
    refine ⟨fun i => a i • Pi.single i (1 : ZMod p), fun i => Set.nsmul_mem_nsmul ⟨i, rfl⟩, ?_⟩
    funext j
    simp [Finset.sum_apply, Pi.single_apply, nsmul_eq_mul, mul_ite, he]

/-- Exact signed multiplicities, including the case of an empty index set. -/
theorem signed_units_iff (p : ℕ) (I : Type) [NeZero p] [Fintype I] [DecidableEq I]
    (x : I → ZMod p) (u v : ℕ) :
    x ∈ u • units p I + -(v • units p I) ↔
      ∃ a b : I → ℕ, (∑ i, a i) = u ∧ (∑ i, b i) = v ∧
        ∀ i, x i = (a i : ZMod p) - (b i : ZMod p) := by
  rw [Set.mem_add]
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩
    obtain ⟨a, ha, he⟩ := (units_iff p I y u).mp hy
    obtain ⟨b, hb, hf⟩ := (units_iff p I (-z) v).mp (Set.mem_neg.mp hz)
    refine ⟨a, b, ha, hb, fun i => ?_⟩
    rw [← he, ← hf, Pi.add_apply, Pi.neg_apply, sub_neg_eq_add]
  · rintro ⟨a, b, ha, hb, he⟩
    refine ⟨fun i => (a i : ZMod p), (units_iff _ _ _ _).mpr ⟨a, ha, fun _ => rfl⟩,
      -(fun i => (b i : ZMod p)), Set.neg_mem_neg.mpr ((units_iff _ _ _ _).mpr
      ⟨b, hb, fun _ => rfl⟩), ?_⟩
    funext i
    exact (sub_eq_add_neg _ _).symm.trans (he i).symm

end Burning
