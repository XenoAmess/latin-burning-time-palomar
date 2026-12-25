module

public import Burning.Results
public import Burning.Paired

@[expose] public section
namespace Burning

/-- Number of scalar evaluations in a full scan, allowing no early exit.
For each target and residue, tabulate the three intercepts. For each choice
of distinguished part form p ceilings, the candidate entries for each pair
maximum, and the tests indexed by a = j+1 and m ≤ p-a. -/
def scanSize (p : ℕ) : ℕ :=
  3*p*(3*(p+1) + 3*(p + (∑ m ∈ Finset.range p, (m+1)) +
    (∑ j ∈ Finset.range p, (p-j))))

theorem scan_cubic {p : ℕ} (hp : 1 ≤ p) : scanSize p ≤ 45*p^3 := by
  have u := Finset.sum_le_card_nsmul (Finset.range p) (fun m => m+1) p
    (fun m hm => Finset.mem_range.mp hm)
  have v := Finset.sum_le_card_nsmul (Finset.range p) (fun j => p-j) p
    (fun _ _ => Nat.sub_le _ _)
  simp only [Finset.card_range, smul_eq_mul] at u v
  have w : p ≤ p*p := by simpa using Nat.mul_le_mul_left p hp
  rw [scanSize, show 45*p^3 = 3*p*(15*(p*p)) by ring]
  exact Nat.mul_le_mul_left _ (by omega)

theorem allocation_count (N : ℕ) :
    Nat.card {x : ℕ × ℕ × ℕ // Allocation N x.1 x.2.1 x.2.2} ≤ (N+1)^2 := by
  let f : {x : ℕ × ℕ × ℕ // Allocation N x.1 x.2.1 x.2.2} → Fin (N+1) × Fin (N+1) :=
    fun x => ⟨⟨x.1.1, by have := x.2.2.2.2; omega⟩,⟨x.1.2.1, by have := x.2.2.2.2; omega⟩⟩
  have hinj : Function.Injective f := by
    rintro ⟨⟨a,b,c⟩,h⟩ ⟨⟨i,j,k⟩,h'⟩ e
    simp only [f, Prod.mk.injEq, Fin.mk.injEq] at e
    have s : a+b+c = N := h.2.2.2
    have t : i+j+k = N := h'.2.2.2
    apply Subtype.ext
    change (a,b,c) = (i,j,k)
    simp only [Prod.mk.injEq]
    omega
  simpa only [Nat.card_prod, Nat.card_fin, pow_two] using Nat.card_le_card_of_injective f hinj

/-- Saturation of the seed budget at a given deadline. -/
theorem saturation {p r t : ℕ} [Fact p.Prime] :
    IsLeast {n : ℕ | ∃ A B C : Set (V p r),
      Nat.card A + Nat.card B + Nat.card C = n ∧ Full A B C t} (r+2) ↔
      ∃ A B C : Set (V p r), Minimum A B C ∧ Full A B C t := by
  constructor
  · rintro ⟨⟨A,B,C,h,e⟩,_⟩
    exact ⟨A,B,C,⟨⟨t,e⟩,h⟩,e⟩
  · rintro ⟨A,B,C,h,e⟩
    refine ⟨⟨A,B,C,h.2,e⟩, ?_⟩
    rintro n ⟨X,Y,Z,rfl,he⟩
    exact full_card_ge X Y Z ⟨_,he⟩

theorem binary_rank_one :
    Can 1 1 1 1 ∧ ¬ Can 1 0 1 2 ∧ Can 2 0 1 2 := by
  unfold Can
  decide

end Burning
