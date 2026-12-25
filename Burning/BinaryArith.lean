module

public import Burning.Basic

@[expose] public section

namespace Burning

/-- Moving a surplus of leaves from one block removes the same number
of slots from each other block. -/
private theorem transfer {x y X Y u : ℕ}
    (h : (x % 2 = X % 2 ∧ y % 2 = Y % 2) ∨
         (x % 2 ≠ X % 2 ∧ y % 2 ≠ Y % 2))
    (hu : x + u = X + Y) : y % 2 = u % 2 := by
  have e := congrArg (· % 2) hu
  rw [Nat.add_mod x u, Nat.add_mod X Y] at e
  rcases h with ⟨a,b⟩ | ⟨a,b⟩ <;> omega

/-- Three occupied seed blocks. The set of reachable binary weights,
within a fixed parity class, is cut out by six inequalities. -/
theorem binary_slots_iff {m n k x y z : ℕ} (hp : 0 < m+n+k)
    (hpar : (x%2 = (n+k)%2 ∧ y%2 = (k+m)%2 ∧ z%2 = (m+n)%2) ∨
      (x%2 ≠ (n+k)%2 ∧ y%2 ≠ (k+m)%2 ∧ z%2 ≠ (m+n)%2)) :
    (∃ a b c : ℕ, a ≤ m ∧ b ≤ n ∧ c ≤ k ∧
      x ≤ m-a+(b+c) ∧ x%2 = (m-a+(b+c))%2 ∧
      y ≤ n-b+(c+a) ∧ y%2 = (n-b+(c+a))%2 ∧
      z ≤ k-c+(a+b) ∧ z%2 = (k-c+(a+b))%2) ↔
    x ≤ m+n+k ∧ y ≤ m+n+k ∧ z ≤ m+n+k ∧
      x+y ≤ m+n+k+k ∧ y+z ≤ m+n+k+m ∧ z+x ≤ m+n+k+n := by
  constructor
  · rintro ⟨a,b,c,ha,hb,hc,hx,_,hy,_,hz,_⟩
    omega
  rintro ⟨hx,hy,hz,hxy,hyz,hzx⟩
  by_cases ex : n+k < x
  · refine ⟨m+n+k-x, n, k, by omega, le_rfl, le_rfl, by omega, by omega,
      by omega, ?_, by omega, ?_⟩
    · apply transfer (x := x) (X := n+k) (Y := k+m) _ (by omega)
      rcases hpar with ⟨a,b,_⟩ | ⟨a,b,_⟩
      · exact Or.inl ⟨a,b⟩
      · exact Or.inr ⟨a,b⟩
    · apply transfer (x := x) (X := n+k) (Y := m+n) _ (by omega)
      rcases hpar with ⟨a,_,b⟩ | ⟨a,_,b⟩
      · exact Or.inl ⟨a,b⟩
      · exact Or.inr ⟨a,b⟩
  by_cases ey : k+m < y
  · refine ⟨m, m+n+k-y, k, le_rfl, by omega, le_rfl, by omega, ?_,
      by omega, by omega, by omega, ?_⟩
    · apply transfer (x := y) (X := k+m) (Y := n+k) _ (by omega)
      rcases hpar with ⟨b,a,_⟩ | ⟨b,a,_⟩
      · exact Or.inl ⟨a,b⟩
      · exact Or.inr ⟨a,b⟩
    · apply transfer (x := y) (X := k+m) (Y := m+n) _ (by omega)
      rcases hpar with ⟨_,a,b⟩ | ⟨_,a,b⟩
      · exact Or.inl ⟨a,b⟩
      · exact Or.inr ⟨a,b⟩
  by_cases ez : m+n < z
  · refine ⟨m, n, m+n+k-z, le_rfl, le_rfl, by omega, by omega, ?_,
      by omega, ?_, by omega, by omega⟩
    · apply transfer (x := z) (X := m+n) (Y := n+k) _ (by omega)
      rcases hpar with ⟨b,_,a⟩ | ⟨b,_,a⟩
      · exact Or.inl ⟨a,b⟩
      · exact Or.inr ⟨a,b⟩
    · apply transfer (x := z) (X := m+n) (Y := k+m) _ (by omega)
      rcases hpar with ⟨_,b,a⟩ | ⟨_,b,a⟩
      · exact Or.inl ⟨a,b⟩
      · exact Or.inr ⟨a,b⟩
  rcases hpar with ⟨a,b,c⟩ | ⟨a,b,c⟩
  · exact ⟨m,n,k,le_rfl,le_rfl,le_rfl,by omega,by omega,by omega,by omega,by omega,by omega⟩
  by_cases hm : 0 < m
  · exact ⟨m-1,n,k,by omega,le_rfl,le_rfl,by omega,by omega,by omega,by omega,by omega,by omega⟩
  by_cases hn : 0 < n
  · exact ⟨m,n-1,k,le_rfl,by omega,le_rfl,by omega,by omega,by omega,by omega,by omega,by omega⟩
  exact ⟨m,n,k-1,le_rfl,le_rfl,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩

end Burning
