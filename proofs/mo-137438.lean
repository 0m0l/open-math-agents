import OMAStatements.S_mo_137438
import Mathlib

namespace OMA.P_mo_137438
open OMA.S_mo_137438

lemma mul_right_inv' {G V : Type} (A : GroupAction G V) (g : G) : A.mul g (A.inv g) = A.one := by
  calc A.mul g (A.inv g) = A.mul A.one (A.mul g (A.inv g)) := (A.one_mul _).symm
    _ = A.mul (A.mul (A.inv (A.inv g)) (A.inv g)) (A.mul g (A.inv g)) := by
        rw [A.mul_left_inv]
    _ = A.mul (A.inv (A.inv g)) (A.mul (A.mul (A.inv g) g) (A.inv g)) := by
        simp only [A.mul_assoc]
    _ = A.one := by rw [A.mul_left_inv, A.one_mul, A.mul_left_inv]

lemma act_inv_act {G V : Type} (A : GroupAction G V) (g : G) (x : V) :
    A.act (A.inv g) (A.act g x) = x := by rw [← A.act_mul, A.mul_left_inv, A.act_one]

lemma act_act_inv {G V : Type} (A : GroupAction G V) (g : G) (x : V) :
    A.act g (A.act (A.inv g) x) = x := by rw [← A.act_mul, mul_right_inv', A.act_one]

def cg {U : Type} (UG : AbelianUnitGroup U) : CommGroup U where
  mul := UG.mul
  one := UG.one
  inv := UG.inv
  mul_assoc := UG.mul_assoc
  one_mul := UG.one_mul
  mul_one a := by show UG.mul a UG.one = a; rw [UG.mul_comm]; exact UG.one_mul a
  mul_comm := UG.mul_comm
  inv_mul_cancel := UG.mul_left_inv

lemma sep_iff {G V I Z : Type} (A : GroupAction G V) (F : I → V → Z)
    (hF : ∀ i, isGInvariant A (F i)) :
    separatesOrbits A F ↔
      ∀ m1 m2 : CoarseModuli A,
        inducedModuliMap A F hF m1 = inducedModuliMap A F hF m2 → m1 = m2 := by
  constructor
  · intro hs m1 m2
    refine Quotient.inductionOn₂ (s₁ := orbitSetoid A) (s₂ := orbitSetoid A) m1 m2 ?_
    intro x y h
    apply Quotient.sound
    exact hs x y (fun i => congrFun h i)
  · intro hi x y h
    have := hi (coarseProj A x) (coarseProj A y) (funext fun i => h i)
    exact Quotient.exact this

end OMA.P_mo_137438

open OMA.S_mo_137438 OMA.P_mo_137438 in
/-- Orbit quotient universal property via Quotient.lift (surjectivity of any categorical
quotient by uniqueness of Prop-valued factorizations), group/cocycle algebra in the
derived CommGroup, and x*x = y*y ↔ y = ±x for the μ₂ example. -/
theorem OMA.solution : type_of% @OMA.S_mo_137438.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G V A
    have projInv : isGInvariant A (coarseProj A) := fun g x =>
      (Quotient.sound (s := orbitSetoid A) ⟨g, rfl⟩).symm
    have catQ : isCategoricalQuotient A (coarseProj A) := by
      refine ⟨projInv, fun Z f hf => ?_⟩
      refine ⟨fun m => Quotient.liftOn (s := orbitSetoid A) m f
        (fun a b ⟨g, hg⟩ => by rw [← hg, hf g a]), fun x => rfl, fun g hg => ?_⟩
      funext m
      refine Quotient.inductionOn (s := orbitSetoid A) m (fun x => ?_)
      exact hg x
    refine ⟨fun x => A.act_one x, fun x g h hg hh => ?_, fun x g hg => ?_,
      fun x y h g hxy => ?_, fun x y => ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩, catQ, ?_⟩
    · show A.act (A.mul g h) x = x; rw [A.act_mul, hh, hg]
    · show A.act (A.inv g) x = x; conv_lhs => rw [← hg]
      exact act_inv_act A g x
    · subst hxy
      show A.act g (A.act h x) = A.act h x ↔ A.act (A.mul (A.inv h) (A.mul g h)) x = x
      rw [A.act_mul, A.act_mul]
      constructor
      · intro e; rw [e, act_inv_act]
      · intro e
        have := congrArg (A.act h) e
        rwa [act_act_inv] at this
    · intro M π hπ
      obtain ⟨φ, hφ, hφu⟩ := catQ.2 M π hπ.1
      obtain ⟨ψ, hψ, _⟩ := hπ.2 (CoarseModuli A) (coarseProj A) projInv
      refine ⟨φ, ⟨hφ, fun m1 m2 h => ?_, fun y => ?_⟩, hφu⟩
      · revert h
        refine Quotient.inductionOn₂ (s₁ := orbitSetoid A) (s₂ := orbitSetoid A) m1 m2 ?_
        intro x y h
        have h' : π x = π y := by rw [← hφ x, ← hφ y]; exact h
        have := congrArg ψ h'
        rw [hψ, hψ] at this
        exact this
      · obtain ⟨fb, _, hfb⟩ := hπ.2 Prop (fun _ => True) (fun _ _ => rfl)
        have h1 := hfb (fun m => ∃ x, π x = m) (fun x => eq_true ⟨x, rfl⟩)
        have h2 := hfb (fun _ => True) (fun _ => rfl)
        have h3 : (∃ x, π x = y) = True := by rw [congrFun (h1.trans h2.symm) y]
        obtain ⟨x, hx⟩ := of_eq_true h3
        refine ⟨coarseProj A x, ?_⟩
        rw [hφ, hx]
  · intro G V U A UG
    letI := cg UG
    have hmul : ∀ a b : U, UG.mul a b = a * b := fun _ _ => rfl
    have hone : UG.one = (1 : U) := rfl
    have hinv : ∀ a : U, UG.inv a = a⁻¹ := fun _ => rfl
    have ratioCoc : ∀ lam1 lam2, isLinearization A UG lam1 → isLinearization A UG lam2 →
        isLinearization A UG (ratioLin UG lam1 lam2) := by
      rintro lam1 lam2 ⟨h11, h12⟩ ⟨h21, h22⟩
      refine ⟨fun x => ?_, fun g h x => ?_⟩
      · simp only [ratioLin, h11, h21, hmul, hone, hinv]; simp
      · simp only [ratioLin, h12, h22, hmul, hinv]
        simp only [mul_inv]
        ac_rfl
    refine ⟨?_, ratioCoc, ?_, ?_, ?_⟩
    · rintro lam chi ⟨h1, h2⟩ ⟨c1, c2⟩
      refine ⟨fun x => ?_, fun g h x => ?_⟩
      · simp only [twistLin, h1, c1, hmul, hone]; simp
      · simp only [twistLin, h2, c2, hmul]
        ac_rfl
    · intro lam1 lam2 x0 hl1 hl2 hc
      obtain ⟨r1, r2⟩ := ratioCoc lam1 lam2 hl1 hl2
      refine ⟨r1 x0, fun g h => ?_⟩
      show ratioLin UG lam1 lam2 (A.mul g h) x0 = UG.mul (ratioLin UG lam1 lam2 g x0) (ratioLin UG lam1 lam2 h x0)
      rw [r2, hc g (A.act h x0) x0]
    · intro s
      refine ⟨fun x => ?_, fun g h x => ?_⟩
      · simp only [coboundaryLin, A.act_one, hmul, hinv, hone]; simp
      · simp only [coboundaryLin, A.act_mul, hmul, hinv]
        simp
    · intro lam s
      simp only [coboundaryLin, hmul, hinv]
      constructor
      · intro h g x; rw [← h]; simp
      · intro h g x; rw [h]; simp
  · exact fun G V I Z A F hF => sep_iff A F hF
  · have hinv : isGInvariant signAction (fun x : Int => x * x) := by
      intro g x; cases g <;> simp [signAction]
    have hsep : separatesOrbits signAction (fun (_ : Unit) (x : Int) => x * x) := by
      intro x y h
      have h' := h ()
      simp only at h'
      rcases mul_self_eq_mul_self_iff.mp h' with e | e
      · exact ⟨false, by simp [signAction, e]⟩
      · exact ⟨true, by simp [signAction, e]⟩
    refine ⟨⟨by simp [stab, signAction], by simp [stab, signAction]⟩, ?_, hinv, hsep, ?_⟩
    · intro x hx g
      cases g <;> simp [stab, signAction]
      omega
    · intro hF
      exact (sep_iff signAction _ hF).mp hsep
