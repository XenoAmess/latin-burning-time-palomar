module

public import Burning.Common

@[expose] public section

namespace Burning

/-- The ternary constraints at one fixed target colour. -/
def Tlocal (a b c d e f : ℕ) : Prop :=
  let D := d + e + f
  2*a ≤ D+d ∧ 2*b ≤ D+e ∧ 2*c ≤ D+f ∧
  2*a+d ≤ 2*D ∧ 2*b+e ≤ 2*D ∧ 2*c+f ≤ 2*D ∧
  4*a+2*b+e ≤ 3*D+d+2 ∧ 4*b+2*a+d ≤ 3*D+e+2 ∧
  4*b+2*c+f ≤ 3*D+e+2 ∧ 4*c+2*b+e ≤ 3*D+f+2 ∧
  4*c+2*a+d ≤ 3*D+f+2 ∧ 4*a+2*c+f ≤ 3*D+d+2 ∧
  2*(a+b)+d+2*e ≤ 3*D+2 ∧ 2*(b+a)+e+2*d ≤ 3*D+2 ∧
  2*(b+c)+e+2*f ≤ 3*D+2 ∧ 2*(c+b)+f+2*e ≤ 3*D+2 ∧
  2*(c+a)+f+2*d ≤ 3*D+2 ∧ 2*(a+c)+d+2*f ≤ 3*D+2 ∧
  ∀ k : ℤ, 0 ≤ k → k < 3 →
    (2*(a:ℤ)+d-k)/3 + (2*(b:ℤ)+e-k)/3 + (2*(c:ℤ)+f-k)/3 + k ≤ (D:ℤ)


variable {a b c d e f : ℕ} {i j l k : ℤ}

private theorem tzero (a d : ℕ) (k : ℤ) : topLine 3 a d k 0 = 0 := by
  simp only [topLine, Nat.cast_ofNat]
  omega

private theorem tone (a d : ℕ) (k : ℤ) :
    topLine 3 a d k 1 = (2*(a:ℤ)+d-k)/3 := by
  simp only [topLine, Nat.cast_ofNat]
  omega

private theorem ttwo (a d : ℕ) (k : ℤ) :
    topLine 3 a d k 2 = (2*(a:ℤ)+2*d-2*k)/3 := by
  simp only [topLine, Nat.cast_ofNat]
  omega

private theorem tthree (a d : ℕ) (k : ℤ) :
    topLine 3 a d k 3 = (d:ℤ)-k := by
  simp only [topLine, Nat.cast_ofNat]
  omega

private def Tfits (a b c d e f : ℕ) (i j l : ℤ) : Prop :=
  ∀ k : ℤ, 0 ≤ k → k < 3 →
    ∃ x : ℤ, topLine 3 a d k i - i*x ≤ d ∧
      topLine 3 b e k j - j*x ≤ e ∧ topLine 3 c f k l - l*x ≤ f ∧
      topLine 3 a d k i + topLine 3 b e k j + topLine 3 c f k l +
        (3-i-j-l)*x ≤ (d:ℤ)+e+f-k

private theorem fits_rotate :
    Tfits a b c d e f i j l ↔ Tfits b c a e f d j l i := by
  have hs : 3-i-j-l = 3-j-l-i := by omega
  unfold Tfits
  rw [hs]
  constructor <;> intro h k h₁ h₂ <;> obtain ⟨x,hx⟩ := h k h₁ h₂ <;> exact ⟨x, by omega⟩

private theorem fits_swap :
    Tfits a b c d e f i j l ↔ Tfits b a c e d f j i l := by
  have hs : 3-i-j-l = 3-j-i-l := by omega
  unfold Tfits
  rw [hs]
  constructor <;> intro h k h₁ h₂ <;> obtain ⟨x,hx⟩ := h k h₁ h₂ <;> exact ⟨x, by omega⟩


private theorem fit000 : Tfits a b c d e f 0 0 0 := by
  simp only [Tfits, tzero]
  exact fun k _ _ => ⟨-k, by omega⟩

private theorem fit300 : Tfits a b c d e f 3 0 0 := by
  simp only [Tfits, tzero, tthree]
  exact fun k _ _ => ⟨0, by omega⟩

private theorem fit100 :
    Tfits a b c d e f 1 0 0 ↔ 2*a ≤ (d+e+f)+d := by
  simp only [Tfits, tzero, tone]
  constructor
  · intro h
    obtain ⟨x,hx⟩ := h ((2*(a:ℤ)+d)%3) (by omega) (by omega)
    omega
  · intro h k _ _
    exact ⟨(2*(a:ℤ)+d-k)/3 - d, by omega⟩

private theorem fit200 :
    Tfits a b c d e f 2 0 0 ↔ 2*a+d ≤ 2*(d+e+f) := by
  simp only [Tfits, tzero, ttwo]
  constructor
  · intro h
    obtain ⟨x,hx⟩ := h (((a:ℤ)+d)%3) (by omega) (by omega)
    omega
  · intro h k _ _
    exact ⟨(d:ℤ)+e+f-k - (2*(a:ℤ)+2*d-2*k)/3, by omega⟩

private theorem fit110 :
    Tfits a b c d e f 1 1 0 ↔
      4*a+2*b+e ≤ 3*(d+e+f)+d+2 ∧ 4*b+2*a+d ≤ 3*(d+e+f)+e+2 := by
  simp only [Tfits, tzero, tone]
  constructor
  · intro h
    constructor
    · obtain ⟨x,hx⟩ := h ((2*(a:ℤ)+d)%3) (by omega) (by omega)
      omega
    · obtain ⟨x,hx⟩ := h ((2*(b:ℤ)+e)%3) (by omega) (by omega)
      omega
  · intro h k _ _
    exact ⟨(d:ℤ)+e+f-k - (2*(a:ℤ)+d-k)/3 - (2*(b:ℤ)+e-k)/3, by omega⟩

private theorem fit120 :
    Tfits a b c d e f 1 2 0 ↔ 2*(a+b)+d+2*e ≤ 3*(d+e+f)+2 := by
  simp only [Tfits, tzero, tone, ttwo]
  constructor
  · intro h
    obtain ⟨x,hx⟩ := h ((2*(a:ℤ)+d)%3) (by omega) (by omega)
    omega
  · intro h k _ _
    exact ⟨(a:ℤ)+b+d+e, by omega⟩


private theorem three_ones (z u v : ℤ) :
    (∃ x : ℤ, z - 1*x ≤ d ∧ u - 1*x ≤ e ∧ v - 1*x ≤ f ∧
      z+u+v+(3-1-1-1)*x ≤ (d:ℤ)+e+f-k) ↔ z+u+v+k ≤ ((d+e+f:ℕ) : ℤ) := by
  constructor
  · rintro ⟨x,hx⟩
    omega
  · intro h
    exact ⟨max (max z u) v, by omega⟩

private theorem fit111 :
    Tfits a b c d e f 1 1 1 ↔
      ∀ k : ℤ, 0 ≤ k → k < 3 →
        (2*(a:ℤ)+d-k)/3 + (2*(b:ℤ)+e-k)/3 + (2*(c:ℤ)+f-k)/3 + k ≤
          ((d+e+f:ℕ) : ℤ) := by
  simp only [Tfits, tone, three_ones]


private theorem q_cases {P : ℤ → ℤ → ℤ → Prop}
    (h : P 0 0 0 ∧
      P 3 0 0 ∧
      P 0 3 0 ∧
      P 0 0 3 ∧
      P 1 0 0 ∧
      P 0 1 0 ∧
      P 0 0 1 ∧
      P 2 0 0 ∧
      P 0 2 0 ∧
      P 0 0 2 ∧
      P 1 1 0 ∧
      P 0 1 1 ∧
      P 1 0 1 ∧
      P 1 2 0 ∧
      P 2 1 0 ∧
      P 0 1 2 ∧
      P 0 2 1 ∧
      P 2 0 1 ∧
      P 1 0 2 ∧
      P 1 1 1)
    (i j l : ℤ) (hi : RangeQ 3 i) (hj : RangeQ 3 j) (hl : RangeQ 3 l)
    (hs : i+j+l ≤ (3:ℤ)) : P i j l := by
  have cases4 : ∀ z, RangeQ 3 z → z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by
    unfold RangeQ
    omega
  obtain ⟨h000,h300,h030,h003,h100,h010,h001,h200,h020,h002,h110,h011,h101,h120,h210,h012,h021,h201,h102,h111⟩ := h
  rcases cases4 i hi with rfl|rfl|rfl|rfl <;>
    rcases cases4 j hj with rfl|rfl|rfl|rfl <;>
      rcases cases4 l hl with rfl|rfl|rfl|rfl <;> first | assumption | omega

private theorem all_table :
    AllCheck 3 a b c d e f ↔
    Tfits a b c d e f 0 0 0 ∧
    Tfits a b c d e f 3 0 0 ∧
    Tfits a b c d e f 0 3 0 ∧
    Tfits a b c d e f 0 0 3 ∧
    Tfits a b c d e f 1 0 0 ∧
    Tfits a b c d e f 0 1 0 ∧
    Tfits a b c d e f 0 0 1 ∧
    Tfits a b c d e f 2 0 0 ∧
    Tfits a b c d e f 0 2 0 ∧
    Tfits a b c d e f 0 0 2 ∧
    Tfits a b c d e f 1 1 0 ∧
    Tfits a b c d e f 0 1 1 ∧
    Tfits a b c d e f 1 0 1 ∧
    Tfits a b c d e f 1 2 0 ∧
    Tfits a b c d e f 2 1 0 ∧
    Tfits a b c d e f 0 1 2 ∧
    Tfits a b c d e f 0 2 1 ∧
    Tfits a b c d e f 2 0 1 ∧
    Tfits a b c d e f 1 0 2 ∧
    Tfits a b c d e f 1 1 1 := by
  constructor
  · intro hall
    have h : ∀ i j l : ℤ, RangeQ 3 i → RangeQ 3 j → RangeQ 3 l →
        i+j+l ≤ 3 → Tfits a b c d e f i j l :=
      fun i j l hi hj hl hs k hk hk' => hall k hk hk' i j l hi hj hl hs
    have r0 : RangeQ 3 0 := by unfold RangeQ; decide
    have r1 : RangeQ 3 1 := by unfold RangeQ; decide
    have r2 : RangeQ 3 2 := by unfold RangeQ; decide
    have r3 : RangeQ 3 3 := by unfold RangeQ; decide
    exact ⟨h 0 0 0 r0 r0 r0 (by decide),
      h 3 0 0 r3 r0 r0 (by decide),
      h 0 3 0 r0 r3 r0 (by decide),
      h 0 0 3 r0 r0 r3 (by decide),
      h 1 0 0 r1 r0 r0 (by decide),
      h 0 1 0 r0 r1 r0 (by decide),
      h 0 0 1 r0 r0 r1 (by decide),
      h 2 0 0 r2 r0 r0 (by decide),
      h 0 2 0 r0 r2 r0 (by decide),
      h 0 0 2 r0 r0 r2 (by decide),
      h 1 1 0 r1 r1 r0 (by decide),
      h 0 1 1 r0 r1 r1 (by decide),
      h 1 0 1 r1 r0 r1 (by decide),
      h 1 2 0 r1 r2 r0 (by decide),
      h 2 1 0 r2 r1 r0 (by decide),
      h 0 1 2 r0 r1 r2 (by decide),
      h 0 2 1 r0 r2 r1 (by decide),
      h 2 0 1 r2 r0 r1 (by decide),
      h 1 0 2 r1 r0 r2 (by decide),
      h 1 1 1 r1 r1 r1 (by decide)⟩
  · intro h k hk hk' i j l hi hj hl hs
    exact q_cases (P := Tfits a b c d e f) h i j l hi hj hl hs k hk hk'


/-- For three residues, eliminating the integer witness and the first
nineteen line triples leaves only the three all-one tests. -/
theorem three_local : AllCheck 3 a b c d e f ↔ Tlocal a b c d e f := by
  have rot030 : Tfits a b c d e f 0 3 0 ↔ Tfits b c a e f d 3 0 0 :=
    fits_rotate
  have rot003 : Tfits a b c d e f 0 0 3 ↔ Tfits c a b f d e 3 0 0 :=
    (fits_rotate.trans fits_rotate)
  have rot010 : Tfits a b c d e f 0 1 0 ↔ Tfits b c a e f d 1 0 0 :=
    fits_rotate
  have rot001 : Tfits a b c d e f 0 0 1 ↔ Tfits c a b f d e 1 0 0 :=
    (fits_rotate.trans fits_rotate)
  have rot020 : Tfits a b c d e f 0 2 0 ↔ Tfits b c a e f d 2 0 0 :=
    fits_rotate
  have rot002 : Tfits a b c d e f 0 0 2 ↔ Tfits c a b f d e 2 0 0 :=
    (fits_rotate.trans fits_rotate)
  have rot011 : Tfits a b c d e f 0 1 1 ↔ Tfits b c a e f d 1 1 0 :=
    fits_rotate
  have rot101 : Tfits a b c d e f 1 0 1 ↔ Tfits c a b f d e 1 1 0 :=
    (fits_rotate.trans fits_rotate)
  have rot210 : Tfits a b c d e f 2 1 0 ↔ Tfits b a c e d f 1 2 0 :=
    fits_swap
  have rot012 : Tfits a b c d e f 0 1 2 ↔ Tfits b c a e f d 1 2 0 :=
    fits_rotate
  have rot021 : Tfits a b c d e f 0 2 1 ↔ Tfits c b a f e d 1 2 0 :=
    (fits_rotate.trans fits_swap)
  have rot201 : Tfits a b c d e f 2 0 1 ↔ Tfits c a b f d e 1 2 0 :=
    (fits_rotate.trans fits_rotate)
  have rot102 : Tfits a b c d e f 1 0 2 ↔ Tfits a c b d f e 1 2 0 :=
    ((fits_rotate.trans fits_rotate).trans fits_swap)
  simp only [all_table, rot030, rot003, rot010, rot001, rot020, rot002,
    rot011, rot101, rot210, rot012, rot021, rot201, rot102,
    fit000, fit300, fit100, fit200, fit110, fit120, fit111,
    true_and, and_assoc, Tlocal, Nat.add_comm, Nat.add_left_comm]

end Burning
