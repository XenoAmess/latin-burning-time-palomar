module

public import Burning.Optimal

@[expose] public section
namespace Burning

variable {p N a b c d e f n : ℕ} [Fact p.Prime]

def Few (p a b c d e f : ℕ) (i j l : ℤ) : Prop :=
  ∀ k : ℤ, (k = ((d:ℤ)-a*i)%p ∨ k = ((e:ℤ)-b*j)%p ∨ k = ((f:ℤ)-c*l)%p) →
    topLine p a d k i + topLine p b e k j + topLine p c f k l ≤ (d:ℤ)+e+f-k

def Nine (p a b c d e f : ℕ) : Prop :=
  let q := (p:ℤ)/3
  let t := if (p:ℤ) = 3*q+1 then q else q+1
  let s := (p:ℤ)-2*t
  Few p a b c d e f s t t ∧ Few p a b c d e f t s t ∧ Few p a b c d e f t t s

theorem critical_nine (hp : 5 ≤ p) :
    CriticalCheck p a b c d e f ↔ Nine p a b c d e f := by
  let q := (p:ℤ)/3
  let t := if (p:ℤ) = 3*q+1 then q else q+1
  let s := (p:ℤ)-2*t
  have hc (i j l : ℤ) : Critical p i j l ↔
      (i=s ∧ j=t ∧ l=t) ∨ (i=t ∧ j=s ∧ l=t) ∨ (i=t ∧ j=t ∧ l=s) := by
    unfold Critical s t q
    have := scale_cases hp
    split <;> omega
  have he {i j l : ℤ} (h : Critical p i j l) :
      Tight p a b c d e f i j l ↔ Few p a b c d e f i j l := by
    obtain ⟨hi,hj,hl⟩ := critical_ranges hp h
    exact tight_iff_three hi hj hl h.1
  constructor
  · intro h
    have ha := (hc s t t).mpr (by simp)
    have hb := (hc t s t).mpr (by simp)
    have hg := (hc t t s).mpr (by simp)
    exact ⟨(he ha).mp (h _ _ _ ha),(he hb).mp (h _ _ _ hb),(he hg).mp (h _ _ _ hg)⟩
  · rintro ⟨h₁,h₂,h₃⟩ i j l hs
    apply (he hs).mpr
    rcases (hc i j l).mp hs with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact h₁
    · exact h₂
    · exact h₃

theorem twenty_seven (hp : 5 ≤ p) (hN : 120*(p:ℤ)^2 ≤ N)
    (hlow : scale p*((N:ℤ)-3) ≤ (p:ℤ)*2^n) (h : Allocation N a b c)
    (hw : (c:ℤ)-a < 27*p) :
    Deadline p a b c n ↔
      Nine p a b c (diag n) (off n) (off n) ∧
      Nine p b c a (diag n) (off n) (off n) ∧
      Nine p c a b (diag n) (off n) (off n) := by
  rw [critical_deadline hp hN hlow h hw,CriticalDeadline,
    critical_nine hp,critical_nine hp,critical_nine hp]

/-- An explicit instance in characteristic 13. -/
theorem thirteen_example : Nearest 13 30428 17 2 ∧
    Allocation 30428 10140 10144 10144 ∧ Deadline 13 10140 10144 10144 17 := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  have h : FarPhase 13 0 17 780 := by unfold FarPhase; decide
  have hu : 40*13 ≤ 780 := by decide
  have hn : 30428 = 3*13*780+108*0+8 := by decide
  obtain ⟨ha,_,hd⟩ := phase_distance_upper h hu hn
  exact ⟨sharp_distance h hu hn,ha,hd⟩

end Burning
