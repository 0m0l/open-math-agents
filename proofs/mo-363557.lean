import OMAStatements.S_mo_363557
import Mathlib

/-!
# Composing equal-characteristic and mixed-characteristic deformations

Source: https://mathoverflow.net/questions/363557
Credit: @futurum-dev

Over an algebraically closed field k of characteristic p, suppose a k-point of a
moduli space deforms both to a k[[t]]-point B and to a Witt-vector point C.
Must there be a W(k)[[t]]-point whose reductions modulo p and t are B and C?
The answer is negative. Even for a scheme, two points with the same special
fiber need not come from one simultaneous deformation.
-/


namespace X363b
open AlgebraicGeometry CategoryTheory OMA.S_mo_363557

universe v

theorem solution (p : ℕ) [hp : Fact p.Prime] (k : Type v) [Field k] [CharP k p]
    [IsAlgClosed k] :
    ¬ ∀ (M : Scheme.{v}) (B : point (PowerSeries k) M) (C : point (WittVector p k) M),
      specialize PowerSeries.constantCoeff B = specialize WittVector.constantCoeff C →
      ∃ D : point (PowerSeries (WittVector p k)) M,
        specialize (PowerSeries.map WittVector.constantCoeff) D = B ∧
        specialize PowerSeries.constantCoeff D = C := by
  intro H
  let W := WittVector p k
  let I : Ideal (Polynomial W) := Ideal.span {(p : Polynomial W) * Polynomial.X}
  let R := Polynomial W ⧸ I
  -- B : x ↦ t
  let β0 : Polynomial W →+* PowerSeries k :=
    Polynomial.eval₂RingHom ((PowerSeries.C).comp WittVector.constantCoeff) PowerSeries.X
  have hβ : ∀ a ∈ I, β0 a = 0 := by
    intro a ha
    rw [Ideal.mem_span_singleton] at ha
    obtain ⟨c, rfl⟩ := ha
    have hp0 : (p : PowerSeries k) = 0 := by
      rw [← map_natCast (PowerSeries.C (R := k)), CharP.cast_eq_zero, map_zero]
    simp [β0, hp0]
  let β : R →+* PowerSeries k := Ideal.Quotient.lift I β0 hβ
  let γ0 : Polynomial W →+* W := Polynomial.eval₂RingHom (RingHom.id W) 0
  have hγ : ∀ a ∈ I, γ0 a = 0 := by
    intro a ha
    rw [Ideal.mem_span_singleton] at ha
    obtain ⟨c, rfl⟩ := ha
    simp [γ0]
  let γ : R →+* W := Ideal.Quotient.lift I γ0 hγ
  let B : point (PowerSeries k) (Spec (CommRingCat.of R)) := Spec.map (CommRingCat.ofHom β)
  let C : point W (Spec (CommRingCat.of R)) := Spec.map (CommRingCat.ofHom γ)
  have hBC : specialize PowerSeries.constantCoeff B = specialize WittVector.constantCoeff C := by
    simp only [specialize, B, C, ← Spec.map_comp]
    congr 1
    ext1
    apply Ideal.Quotient.ringHom_ext
    apply Polynomial.ringHom_ext
    · intro a
      simp [β, γ, β0, γ0]
      rfl
    · simp [β, γ, β0, γ0]
  obtain ⟨D, hD1, -⟩ := H _ B C hBC
  rw [← Spec.map_preimage D] at hD1
  simp only [specialize, B, ← Spec.map_comp] at hD1
  have h2 := Spec.map_injective hD1
  set δ := Spec.preimage D
  set f := δ.hom (Ideal.Quotient.mk I Polynomial.X) with hf
  have hmap : PowerSeries.map WittVector.constantCoeff f = PowerSeries.X := by
    have e := congrArg (fun φ => φ.hom (Ideal.Quotient.mk I Polynomial.X)) h2
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply] at e
    rw [hf, e]
    show Ideal.Quotient.lift I β0 hβ (Ideal.Quotient.mk I Polynomial.X) = PowerSeries.X
    rw [Ideal.Quotient.lift_mk]
    simp [β0]
  have hpf : (p : PowerSeries W) * f = 0 := by
    have hmem : (p : Polynomial W) * Polynomial.X ∈ I := Ideal.subset_span rfl
    have h0 : Ideal.Quotient.mk I ((p : Polynomial W) * Polynomial.X) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    have := congrArg δ.hom h0
    simp only [map_mul, map_natCast, map_zero] at this
    exact this
  have hpne : (p : PowerSeries W) ≠ 0 := by
    rw [← map_natCast PowerSeries.C]
    exact fun h => WittVector.p_nonzero p k (PowerSeries.C_injective (h.trans (map_zero _).symm))
  have hf0 : f = 0 := (mul_eq_zero.mp hpf).resolve_left hpne
  rw [hf0, map_zero] at hmap
  exact PowerSeries.X_ne_zero hmap.symm

end X363b

theorem OMA.solution : type_of% @OMA.S_mo_363557.main := by
  intro p _ k _ _ _
  exact X363b.solution p k
