module

public import Burning.Slowest
public import Burning.Eleven
public import Burning.NextEleven

@[expose] public section

open scoped Pointwise
namespace Burning
variable {p r a b c n : ℕ} [Fact p.Prime]
variable {A B C : Set (V p r)}

def Minimum (A B C : Set (V p r)) : Prop :=
  (∃ t, Full A B C t) ∧ Nat.card A + Nat.card B + Nat.card C = r+2

theorem unsatisfied_zero (h : Minimum A B C) : ¬ Full A B C 0 := by
  rintro ⟨ha,hb,hc⟩
  simp only [burn] at ha hb hc
  have he := h.2
  rw [ha,hb,hc,Nat.card_congr (Equiv.Set.univ _),V,Nat.card_fun,Nat.card_zmod,Nat.card_fin] at he
  have hp := Nat.pow_le_pow_left (Fact.out : Nat.Prime p).two_le r
  have := Nat.lt_two_pow_self (n:=r)
  omega

private theorem swap (t : ℕ) : burn A B C t = burn A C B t := by
  induction t generalizing A B C with
  | zero => rfl
  | succ t ih =>
    simp only [burn]
    rw [ih (A:=A) (B:=B) (C:=C),ih (A:=B) (B:=C) (C:=A),
        ih (A:=C) (B:=A) (C:=B),add_comm]

theorem sorted_times (h : Minimum A B C) :
    ∃ a b c, Allocation (r+2) a b c ∧ ∀ n, Full A B C (n+1) ↔ Deadline p a b c n := by
  have ord {X Y Z : Set (V p r)}
      (e : ∀ t, Full A B C t ↔ Full X Y Z t)
      (s : Nat.card X + Nat.card Y + Nat.card Z = r+2)
      (hx : Nat.card X ≤ Nat.card Y) (hy : Nat.card Y ≤ Nat.card Z) :
      ∃ a b c, Allocation (r+2) a b c ∧ ∀ n, Full A B C (n+1) ↔ Deadline p a b c n := by
    have ht := h.1.imp fun t => (e t).mp
    have := two_cards (two_of_full ht)
    exact ⟨_,_,_,⟨hx,hy,by omega,s⟩,fun n => (e _).trans (full_deadline ht s (by omega) (by omega) n)⟩
  have he := h.2
  have sw (t : ℕ) : Full A B C t ↔ Full A C B t := by
    rw [Full, Full, swap (A:=A) (B:=B) (C:=C), swap (A:=B) (B:=C) (C:=A),
      swap (A:=C) (B:=A) (C:=B), and_comm (a:=burn B A C t = Set.univ)]
  have rot (X Y Z : Set (V p r)) (t : ℕ) : Full X Y Z t ↔ Full Y Z X t :=
    ⟨fun ⟨x,y,z⟩ => ⟨y,z,x⟩,fun ⟨y,z,x⟩ => ⟨x,y,z⟩⟩
  by_cases h₁ : Nat.card A ≤ Nat.card B
  · by_cases h₂ : Nat.card B ≤ Nat.card C
    · exact ord (fun t => Iff.rfl) he h₁ h₂
    · by_cases h₃ : Nat.card A ≤ Nat.card C
      · exact ord sw (by omega) h₃ (by omega)
      · exact ord (fun t => (rot A B C t).trans (rot B C A t)) (by omega) (by omega) h₁
  · by_cases h₂ : Nat.card A ≤ Nat.card C
    · exact ord (fun t => (sw t).trans ((rot A C B t).trans (rot C B A t))) (by omega) (by omega) h₂
    · by_cases h₃ : Nat.card B ≤ Nat.card C
      · exact ord (rot A B C) (by omega) h₃ (by omega)
      · exact ord (fun t => (sw t).trans (rot A C B t)) (by omega) (by omega) (by omega)

theorem allocation_times (p : ℕ) [Fact p.Prime] (ha : Allocation (r+2) a b c) :
    ∃ A B C : Set (V p r), Minimum A B C ∧ Nat.card A = a ∧ Nat.card B = b ∧
      Nat.card C = c ∧ ∀ n, Full A B C (n+1) ↔ Deadline p a b c n := by
  obtain ⟨_,hbc,hb,hs⟩ := ha
  obtain ⟨A,B,C,rfl,rfl,rfl,h⟩ := realize p r _ _ _ hs (.inr (.inl ⟨hb,by omega⟩))
  exact ⟨A,B,C,⟨h,hs⟩,rfl,rfl,rfl,fun n => full_deadline h hs hb (by omega) n⟩

theorem some_deadline :
    (∃ A B C : Set (V p r), Minimum A B C ∧ Full A B C (n+1)) ↔
      ∃ a b c, Allocation (r+2) a b c ∧ Deadline p a b c n := by
  constructor
  · rintro ⟨A,B,C,h,e⟩
    obtain ⟨a,b,c,h',e'⟩ := sorted_times h
    exact ⟨a,b,c,h',(e' _).mp e⟩
  · rintro ⟨a,b,c,h,e⟩
    obtain ⟨A,B,C,h',_,_,_,e'⟩ := allocation_times p h
    exact ⟨A,B,C,h',(e' _).mpr e⟩

theorem every_deadline (hr : 0 < r) :
    (∀ A B C : Set (V p r), Minimum A B C → Full A B C (n+1)) ↔ Slow p (r+1) n := by
  rw [show r+1 = r+2-1 by omega, ← slowest (by omega)]
  constructor
  · intro h a b c ha
    obtain ⟨A,B,C,h',_,_,_,e'⟩ := allocation_times p ha
    exact (e' _).mp (h A B C h')
  · intro h A B C h'
    obtain ⟨a,b,c,ha,e⟩ := sorted_times h'
    exact (e _).mpr (h a b c ha)

end Burning
