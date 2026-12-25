module

public import Burning.Basic

@[expose] public section
open scoped Pointwise
namespace Burning
variable {G : Type*} [AddCommGroup G]

/-- Split a repeated sum from a union according to the number of summands
drawn from its second set.  Empty sets are allowed. -/
theorem split_union_iff (A B : Set G) (x : G) (m : ℕ) :
    x ∈ m • (A ∪ B) ↔ ∃ a : ℕ, a ≤ m ∧ x ∈ (m-a) • A + a • B := by
  constructor
  · induction m generalizing x with
    | zero =>
      intro hx
      exact ⟨0, le_rfl, by simpa using hx⟩
    | succ m ih =>
      rw [succ_nsmul, Set.mem_add]
      rintro ⟨y, hy, z, hz, rfl⟩
      obtain ⟨a, ha, h⟩ := ih y hy
      rcases hz with hA | hB
      · refine ⟨a, by omega, ?_⟩
        rw [show m + 1 - a = m - a + 1 by omega, succ_nsmul, add_right_comm]
        exact Set.add_mem_add h hA
      · refine ⟨a+1, by omega, ?_⟩
        rw [Nat.add_sub_add_right, succ_nsmul, ← add_assoc]
        exact Set.add_mem_add h hB
  · rintro ⟨a, ha, h⟩
    have h₁ : (m-a) • A ⊆ (m-a) • (A ∪ B) :=
      Set.nsmul_subset_nsmul_left Set.subset_union_left
    have h₂ : a • B ⊆ a • (A ∪ B) :=
      Set.nsmul_subset_nsmul_left Set.subset_union_right
    have hx := Set.add_subset_add h₁ h₂ h
    rwa [← add_nsmul, Nat.sub_add_cancel ha] at hx

private theorem slot_regroup (A B C : Set G) (m n k a b c : ℕ) :
    ((m-a) • A + a • (-(B+C))) + ((n-b) • B + b • (-(C+A))) +
      ((k-c) • C + c • (-(A+B))) =
    ((m-a) • A + -((b+c) • A)) + ((n-b) • B + -((c+a) • B)) +
      ((k-c) • C + -((a+b) • C)) := by
  simp only [neg_nsmul, nsmul_add, add_nsmul, neg_add]
  ac_rfl

/-- In each of three blocks of slots, either keep a seed or expand it into
the negative sum of one seed of each other colour. Regroup the resulting
signed summands by their seed colours. -/
theorem slots_iff (A B C : Set G) (x : G) (m n k : ℕ) :
    x ∈ m • (A ∪ -(B+C)) + n • (B ∪ -(C+A)) + k • (C ∪ -(A+B)) ↔
    ∃ a b c : ℕ, a ≤ m ∧ b ≤ n ∧ c ≤ k ∧
      x ∈ ((m-a) • A + -((b+c) • A)) + ((n-b) • B + -((c+a) • B)) +
        ((k-c) • C + -((a+b) • C)) := by
  constructor
  · intro hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Set.mem_add.mp hx
    obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_add.mp hy
    obtain ⟨a, ha, h₁⟩ := (split_union_iff _ _ _ _).mp hu
    obtain ⟨b, hb, h₂⟩ := (split_union_iff _ _ _ _).mp hv
    obtain ⟨c, hc, h₃⟩ := (split_union_iff _ _ _ _).mp hz
    refine ⟨a, b, c, ha, hb, hc, ?_⟩
    rw [← slot_regroup]
    exact Set.add_mem_add (Set.add_mem_add h₁ h₂) h₃
  · rintro ⟨a, b, c, ha, hb, hc, hx⟩
    rw [← slot_regroup] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Set.mem_add.mp hx
    obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_add.mp hy
    refine Set.add_mem_add (Set.add_mem_add ?_ ?_) ?_
    · exact (split_union_iff _ _ _ _).mpr ⟨a, ha, hu⟩
    · exact (split_union_iff _ _ _ _).mpr ⟨b, hb, hv⟩
    · exact (split_union_iff _ _ _ _).mpr ⟨c, hc, hz⟩
end Burning
