module

public import Burning.Normalize
public import Burning.PhaseBounds
public import Burning.SharpWin
public import Burning.SharpLoss
public import Burning.Window
public import Burning.Radius

@[expose] public section
namespace Burning
variable {p m n u a b c N : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
private theorem phase_signs (hf : FarPhase p m n u) :
    (diag n:ℤ)+off n+off n = 2^n ∧ 3*(diag n:ℤ)-2^n = -2 ∧ 3*(off n:ℤ)-2^n = 1 := by
  have h := diag_parity n
  have := hf.2.1
  have hs : (diag n:ℤ)+2*off n=2^n := by exact_mod_cast diag_add_two_off n
  omega

omit [Fact p.Prime] in
private theorem rotate_faces {p Z a b c i j l e f g : ℤ}
    (h : Faces p Z a b c i j l e f g) : Faces p Z b c a j l i f g e := by
  intro y z x hy hz hx
  have he := h x y z hx hy hz
  unfold Face at *
  rw [show j*b+l*c+i*a=i*a+j*b+l*c by ring]
  rw [show max (p*y+j*b-f) (max (p*z+l*c-g) (p*x+i*a-e)) =
      max (p*x+i*a-e) (max (p*y+j*b-f) (p*z+l*c-g)) by
        rw [← max_assoc, max_comm (max _ _)]]
  linarith only [he]

private theorem phase_check (hf : FarPhase p m n u)
    (hz : (p:ℤ)*((a:ℤ)+b+c)-3*2^n-3*u = 132*(m:ℤ)+8) :
    CriticalCheck p a b c (diag n) (off n) (off n) ↔
    ∀ i j l : ℤ, Split i j l → Faces (192*m+13) (132*m+8)
      ((a:ℤ)-p*u) ((b:ℤ)-p*u) ((c:ℤ)-p*u) i j l (-2) 1 1 := by
  have hpe : (p:ℤ)=192*m+13 := by exact_mod_cast hf.1
  have hp : 5 ≤ p := by omega
  obtain ⟨hd,hd',ho⟩ := phase_signs hf
  have equiv (i j l : ℤ) (hc : Critical p i j l) :
      Tight p a b c (diag n) (off n) (off n) i j l ↔
      Faces (192*m+13) (132*m+8) ((a:ℤ)-p*u) ((b:ℤ)-p*u) ((c:ℤ)-p*u)
        (3*i-p) (3*j-p) (3*l-p) (-2) 1 1 := by
    obtain ⟨hi,hj,hl⟩ := critical_ranges hp hc
    have sp : Split (3*i-p) (3*j-p) (3*l-p) := by
      unfold Critical at hc
      unfold Split
      omega
    have t := tight_iff_faces (a:=a) (b:=b) (c:=c) (d:=diag n) (e:=off n)
      (f:=off n) hi hj hl hc.1 u sp
    dsimp only at t
    rw [hd,hz,hd',ho] at t
    simpa only [hpe] using t
  constructor
  · intro h i j l sp
    let x := (i+p)/3
    let y := (j+p)/3
    let z := (l+p)/3
    unfold Split at sp
    have hc : Critical p x y z := by unfold Critical x y z; omega
    have e := (equiv x y z hc).mp (h x y z hc)
    rwa [show 3*x-(p:ℤ)=i by unfold x; omega, show 3*y-(p:ℤ)=j by unfold y; omega,
      show 3*z-(p:ℤ)=l by unfold z; omega] at e
  · intro h i j l hc
    apply (equiv i j l hc).mpr
    apply h
    unfold Critical at hc
    unfold Split
    omega

private theorem phase_tight (hf : FarPhase p m n u) (hu : 40*p ≤ u)
    (hN : N = 3*p*u+108*m+8) (hs : a+b+c=N) :
    CriticalDeadline p a b c n ↔
    let x := (a:ℤ)-p*u
    let y := (b:ℤ)-p*u
    let z := (c:ℤ)-p*u
    let test := fun (a b c : ℤ) => ∀ i j l : ℤ, Split i j l →
      Faces (192*m+13) (132*m+8) a b c i j l (-2) 1 1
    test x y z ∧ test y z x ∧ test z x y := by
  have hz := (phase_bounds hf hu hN).2.2.2.2
  simp only [CriticalDeadline]
  rw [phase_check hf (show (p:ℤ)*((a:ℤ)+b+c)-3*2^n-3*u = 132*(m:ℤ)+8 by
        rw [show (a:ℤ)+b+c=N by omega]; exact hz),
      phase_check hf (show (p:ℤ)*((b:ℤ)+c+a)-3*2^n-3*u = 132*(m:ℤ)+8 by
        rw [show (b:ℤ)+c+a=N by omega]; exact hz),
      phase_check hf (show (p:ℤ)*((c:ℤ)+a+b)-3*2^n-3*u = 132*(m:ℤ)+8 by
        rw [show (c:ℤ)+a+b=N by omega]; exact hz)]

theorem phase_distance_lower (hf : FarPhase p m n u) (hu : 40*p ≤ u)
    (hN : N = 3*p*u+108*m+8) (h : Allocation N a b c) (ht : Deadline p a b c n) :
    60*m+4 ≤ c-a ∧ 30*m+2 ≤ distance N a b c := by
  have hp : 5 ≤ p := by have := hf.1; omega
  obtain ⟨hl,hmin,hupp,_,_⟩ := phase_bounds hf hu hN
  have hw := (deadline_window hp h ht).2 hupp
  have hcrit := (critical_deadline hp hl hmin h hw).mp ht
  obtain ⟨e₁,e₂,e₃⟩ := (phase_tight hf hu hN h.2.2.2).mp hcrit
  have s : Split 2 (-1) (-1) := by unfold Split; omega
  have e := distance_bounds h
  have hn : (N:ℤ)=3*((p:ℤ)*u)+108*m+8 := by rw [← mul_assoc]; exact_mod_cast hN
  obtain ⟨hab,hbc,_,hs⟩ := h
  have hv := sharp_loss (Int.natCast_nonneg m) (by omega) (by omega) (by omega)
    (e₁ _ _ _ s) (e₂ _ _ _ s) (e₃ _ _ _ s)
  omega

theorem phase_distance_upper (hf : FarPhase p m n u) (hu : 40*p ≤ u)
    (hN : N = 3*p*u+108*m+8) :
    let a := p*u+6*m
    let b := p*u+36*m+4
    let c := p*u+66*m+4
    Allocation N a b c ∧ distance N a b c = 30*m+2 ∧ Deadline p a b c n := by
  let a := p*u+6*m
  let b := p*u+36*m+4
  let c := p*u+66*m+4
  have hn : N=3*(p*u)+108*m+8 := by rwa [← mul_assoc]
  have h : Allocation N a b c := by unfold Allocation a b c; omega
  have hp : 5 ≤ p := by have := hf.1; omega
  have hw : (c:ℤ)-a < 27*p := by unfold a c; have := hf.1; omega
  obtain ⟨hl,hmin,_⟩ := phase_bounds hf hu hN
  refine ⟨h, ?_, (critical_deadline hp hl hmin h hw).mpr ((phase_tight hf hu hN h.2.2.2).mpr ?_)⟩
  · change distance N a b c = _
    rw [distance_eq h]
    unfold a c
    omega
  dsimp only
  rw [show (a:ℤ)-p*u=6*m by unfold a; push_cast; omega,
      show (b:ℤ)-p*u=36*m+4 by unfold b; push_cast; omega,
      show (c:ℤ)-p*u=66*m+4 by unfold c; push_cast; omega]
  refine ⟨?_,?_,?_⟩ <;> intro i j l sp
  · exact sharp_win (by omega) sp (by omega) (by omega) (by omega)
  · exact rotate_faces (sharp_win (by omega) (by unfold Split at *; omega)
      (by omega) (by omega) (by omega))
  · exact rotate_faces (rotate_faces (sharp_win (by omega) (by unfold Split at *; omega)
      (by omega) (by omega) (by omega)))

end Burning
