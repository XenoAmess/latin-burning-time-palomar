module

public import Burning.WindowDefs

@[expose] public section
namespace Burning

/-- Total surplus with respect to the sorted balanced allocation. -/
def distance (N a b c : ℕ) : ℕ :=
  (a - N/3) + (b - (N+1)/3) + (c - (N+2)/3)

theorem distance_eq {N a b c : ℕ} (h : Allocation N a b c) :
    distance N a b c = max (N/3-a) (c-(N+2)/3) := by
  unfold Allocation at h
  unfold distance
  omega

theorem distance_bounds {N a b c : ℕ} (h : Allocation N a b c) :
    3*distance N a b c ≤ 2*(c-a) ∧ c-a ≤ 2*distance N a b c + 1 := by
  rw [distance_eq h]
  unfold Allocation at h
  omega

/-- Both gaps from the smallest block determine the allocation when the
sum is fixed. Bounding the gaps bounds the number of candidates. -/
theorem nearby_count (p N : ℕ) :
    Nat.card {x : ℕ × ℕ × ℕ // Allocation N x.1 x.2.1 x.2.2 ∧ x.2.2-x.1 < 27*p} ≤
      (27*p)^2 := by
  let f : {x : ℕ × ℕ × ℕ // Allocation N x.1 x.2.1 x.2.2 ∧ x.2.2-x.1 < 27*p} →
      Fin (27*p) × Fin (27*p) := fun x =>
    ⟨⟨x.1.2.1-x.1.1, lt_of_le_of_lt (Nat.sub_le_sub_right x.2.1.2.1 _) x.2.2⟩,
      ⟨x.1.2.2-x.1.1, x.2.2⟩⟩
  have hinj : Function.Injective f := by
    rintro ⟨⟨a,b,c⟩,h⟩ ⟨⟨i,j,k⟩,h'⟩ e
    simp only [f, Prod.mk.injEq, Fin.mk.injEq] at e
    change Allocation N a b c ∧ _ at h
    change Allocation N i j k ∧ _ at h'
    unfold Allocation at h h'
    apply Subtype.ext
    change (a,b,c) = (i,j,k)
    simp only [Prod.mk.injEq]
    omega
  simpa only [Nat.card_prod, Nat.card_fin, pow_two] using Nat.card_le_card_of_injective f hinj

end Burning
