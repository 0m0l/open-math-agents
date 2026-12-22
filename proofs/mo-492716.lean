import OMAStatements.S_mo_492716
import Mathlib

/-!
Specialization commutes with dehomogenization on constants and variables.
For the pushout, evaluate the chart variables using the left leg of a cocone
and coefficients using its right leg. The mapped ideal lies in the kernel.
-/

open OMA.S_mo_492716 MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry in
theorem OMA.solution : type_of% @OMA.S_mo_492716.main := by
  intro k L _ _ f r m N q b a i I J g s
  have hd : s.comp (dehom (C : k →+* Parameters k N q) i) = dehom f i := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp [dehom, s, g, pointMap]
    · intro x
      by_cases hx : x = i <;> simp [dehom, hx, s]
  have hd' (p : MvPolynomial (Fin (r + 1)) k) :
      s (dehom C i p) = dehom f i p := RingHom.congr_fun hd p
  have hc (x : Parameters k N q) : s (C x) = C (g x) := MvPolynomial.map_C g x
  have hx (x : ChartVars i) : s (X x) = X x := MvPolynomial.map_X g x
  have hg (x : Fin N × Fin q) : g (X x) = a x := eval₂Hom_X' f a x
  have h : Ideal.map s I = J := by
    unfold I J universalIdeal graphIdeal
    rw [Ideal.map_span, ← Set.range_comp]
    simp only [Function.comp_def, map_add, map_sum, map_mul, hc, hg, hd']
  refine ⟨h, ?_⟩
  apply isPullback_SpecMap_of_isPushout
  refine IsPushout.of_isColimit' ⟨?_⟩ ?_
  · apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change Ideal.Quotient.mk J (s (C x)) = Ideal.Quotient.mk J (C (g x))
    rw [hc]
  apply PushoutCocone.isColimitAux'
  intro t
  let u : (ChartRing i (Parameters k N q) ⧸ I) →+* t.pt := t.inl.hom
  let v : L →+* t.pt := t.inr.hom
  let w : ChartRing i L →+* t.pt :=
    eval₂Hom v (fun j => u (Ideal.Quotient.mk I (X j)))
  have he : w.comp s = u.comp (Ideal.Quotient.mk I) := by
    apply MvPolynomial.ringHom_ext
    · intro x
      rw [RingHom.comp_apply, hc, show w (C (g x)) = v (g x) from eval₂Hom_C _ _ _]
      exact congrArg (fun z => CommRingCat.Hom.hom z x) t.condition.symm
    · intro j
      rw [RingHom.comp_apply, hx]
      exact eval₂Hom_X' _ _ _
  have hk : J ≤ RingHom.ker w := by
    rw [← h, Ideal.map_le_iff_le_comap]
    intro x hx'
    change w.comp s x = 0
    rw [he, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hx', map_zero]
  let l := Ideal.Quotient.lift J w (fun x xx => hk xx)
  refine ⟨CommRingCat.ofHom l, ?_, ?_, ?_⟩
  · apply CommRingCat.hom_ext
    apply Ideal.Quotient.ringHom_ext
    exact he
  · apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact eval₂Hom_C v (fun j => u (Ideal.Quotient.mk I (X j))) x
  · intro z zl zr
    apply CommRingCat.hom_ext
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro x
      change z.hom (Ideal.Quotient.mk J (C x)) = w (C x)
      rw [show w (C x) = v x from eval₂Hom_C _ _ _]
      exact congrArg (fun y => CommRingCat.Hom.hom y x) zr
    · intro j
      change z.hom (Ideal.Quotient.mk J (X j)) = w (X j)
      rw [show w (X j) = u (Ideal.Quotient.mk I (X j)) from eval₂Hom_X' _ _ _]
      have ez : z.hom (Ideal.Quotient.mk J (s (X j))) = u (Ideal.Quotient.mk I (X j)) :=
        congrArg (fun y => CommRingCat.Hom.hom y (Ideal.Quotient.mk I (X j))) zl
      rw [hx] at ez
      exact ez
