import OMAStatements.S_mo_294769
import Mathlib
namespace OMA.P_mo_294769
open OMA.S_mo_294769
theorem total_lin {P : Type} (c e : Int) (D1 D2 D3 : P → Int) (l : List P) :
    total (fun q => c * (D1 q - e * D2 q) + D3 q) l
      = c * (total D1 l - e * total D2 l) + total D3 l := by
  induction l with
  | nil => simp [total]
  | cons x xs ih => simp only [total, ih]; ring
theorem total_zero {P : Type} (D : P → Int) (l : List P) (h0 : ∀ q, 0 ≤ D q)
    (ht : total D l = 0) : ∀ p ∈ l, D p = 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hnn : ∀ m : List P, 0 ≤ total D m := by
      intro m; induction m with
      | nil => simp [total]
      | cons y ys ih2 => simp only [total]; have := h0 y; omega
    simp only [total] at ht
    have h1 := h0 x
    have h2 := hnn xs
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · omega
    · exact ih (by omega) p hp
end OMA.P_mo_294769
/-- W n is the image of the section locus of (n+1)(K - (2g-2)·point), a family divisor;
a section is an exact equality because each A+F ≥ 0 has total 0 over a list through any point. -/
theorem OMA.solution : type_of% @OMA.S_mo_294769.main := by
  intro g S M C f point family closedS closedM hpt hK hP hlin hsec himg
  let A : Nat → OMA.S_mo_294769.Divs C := fun n s p =>
    ((n:Int)+1) * ((C s).K p - (2*g-2) * point s p)
  have hA : ∀ n, family (A n) := by
    intro n
    have := hlin _ _ hK hP ((n:Int)+1) (-(((n:Int)+1) * (2*g-2)))
    convert this using 1
    funext s p
    simp only [A]; ring
  refine ⟨fun n => OMA.S_mo_294769.image f (OMA.S_mo_294769.sectionExists C (A n)),
    fun n => himg _ (hsec _ (hA n)), ?_⟩
  intro x
  constructor
  · rintro ⟨n, s, hfs, F, hF, hnn⟩
    refine ⟨s, hfs, n, F, hF, ?_⟩
    have hptEq : ∀ p, point s p = (C s).pt p := by
      intro p
      by_cases hp : p = (C s).mark
      · subst hp; rw [(hpt s).1, (C s).ptMark]
      · rw [(hpt s).2 p hp, (C s).ptOther p hp]
    intro p
    obtain ⟨l, hpl, hKl, hFl, hptl⟩ := (C s).degrees F hF p
    have htot := OMA.P_mo_294769.total_lin ((n:Int)+1) (2*g-2) (C s).K (point s) F l
    have hpointl : OMA.S_mo_294769.total (point s) l = 1 := by
      rw [← hptl]; congr 1; funext q; exact hptEq q
    rw [hKl, hFl, hpointl] at htot
    have h0 := OMA.P_mo_294769.total_zero _ l (fun q => hnn q) (by rw [htot]; ring) p hpl
    simp only [A] at h0
    linarith
  · rintro ⟨s, hfs, n, F, hF, heq⟩
    exact ⟨n, s, hfs, F, hF, fun p => by simp only [A]; rw [heq p]; simp⟩
