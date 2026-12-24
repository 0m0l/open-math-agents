import OMAReductions.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! A domain algebraic over the ring of selected coordinates has injective
evaluation when evaluation is injective on that ring. -/

namespace OMA.P_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3

open OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
open Polynomial

private noncomputable abbrev K := algebraicClosure ℚ ℂ

private noncomputable def relations {ι : Type} {m : ι → ℕ} (v : ∀ i, Fin (m i) → ℂ) :
    Ideal (MvPolynomial (Σ i, Fin (m i)) K) :=
  Ideal.span {P | ∃ (i : ι) (U : MvPolynomial (Fin (m i)) K),
    P = MvPolynomial.rename (Sigma.mk i) U ∧ MvPolynomial.aeval (v i) U = 0}

private theorem injective_of_algebraic {R T L : Type} [CommRing R]
    [CommRing T] [IsDomain T] [CommRing L] [Algebra R T]
    (f : T →+* L) (hf : Function.Injective (f.comp (algebraMap R T)))
    (halg : ∀ x : T, IsAlgebraic R x) : Function.Injective f := by
  apply (injective_iff_map_eq_zero f).2
  intro x hx
  by_contra hn
  obtain ⟨p, hp, hpx⟩ := halg x
  obtain ⟨r, hr⟩ := (Polynomial.X_pow_dvd_iff.mpr
    (fun n hn => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hn) :
    Polynomial.X ^ p.natTrailingDegree ∣ p)
  have hr0 : r.coeff 0 ≠ 0 := by
    have hc := congrArg (fun P : R[X] => P.coeff (0 + p.natTrailingDegree)) hr
    rw [Polynomial.coeff_X_pow_mul] at hc
    rw [zero_add] at hc
    rw [← hc]
    exact
      (mt Polynomial.trailingCoeff_eq_zero.mp hp)
  have hroot : Polynomial.aeval x r = 0 := by
    rw [hr, map_mul, map_pow, Polynomial.aeval_X] at hpx
    exact (mul_eq_zero.mp hpx).resolve_left (pow_ne_zero _ hn)
  have hz := congrArg f hroot
  rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂, hx,
    Polynomial.eval₂_at_zero] at hz
  exact hr0 (hf (by simpa only [map_zero] using hz))

private theorem algebraic_of_generators {R T K σ : Type} [CommRing R] [IsDomain R]
    [CommRing T] [CommRing K] [Algebra R T]
    (f : MvPolynomial σ K →+* T) (hs : Function.Surjective f)
    (hC : ∀ c, IsAlgebraic R (f (MvPolynomial.C c)))
    (hX : ∀ i, IsAlgebraic R (f (MvPolynomial.X i))) : ∀ x : T, IsAlgebraic R x := by
  intro x
  obtain ⟨P, rfl⟩ := hs x
  induction P using MvPolynomial.induction_on with
  | C c => exact hC c
  | add P Q hP hQ => rw [map_add]; exact hP.add hQ
  | mul_X P i hP => rw [map_mul]; exact hP.mul (hX i)

set_option maxHeartbeats 750000 in
private theorem descent_aux {F L ι : Type} [Field F] [Field L] [Algebra F L]
    (m : ι → ℕ) (v : ∀ i, Fin (m i) → L) (s : ∀ i, Set (Fin (m i)))
    (hInd : AlgebraicIndependent F (fun p : Σ i, s i => v p.1 p.2.val))
    (hAlg : ∀ i j, ∃ P : Polynomial (MvPolynomial (s i) F), P ≠ 0 ∧
      P.eval₂ (MvPolynomial.aeval (fun t : s i => v i t.val)).toRingHom (v i j) = 0)
    (J : Ideal (MvPolynomial (Σ i, Fin (m i)) F))
    (hJdef : J = Ideal.span {P | ∃ (i : ι) (U : MvPolynomial (Fin (m i)) F),
      P = MvPolynomial.rename (Sigma.mk i) U ∧ MvPolynomial.aeval (v i) U = 0})
    (hPrime : J.IsPrime)
    (P : MvPolynomial (Σ i, Fin (m i)) F)
    (hP : MvPolynomial.aeval (fun p => v p.1 p.2) P = 0) : P ∈ J := by
  let T := MvPolynomial (Σ i, Fin (m i)) F ⧸ J
  let R := MvPolynomial (Σ i, s i) F
  let e := MvPolynomial.aeval (R := F) (fun p : Σ i, Fin (m i) => v p.1 p.2)
  let j : (Σ i, s i) → (Σ i, Fin (m i)) := fun p => ⟨p.1, p.2.val⟩
  let mk := Ideal.Quotient.mkₐ F J
  let f : R →ₐ[F] T := mk.comp (MvPolynomial.rename j)
  let _ : J.IsPrime := hPrime
  let _ : IsDomain T := by dsimp [T]; infer_instance
  let _ : Algebra R T := @RingHom.toAlgebra R T inferInstance inferInstance f.toRingHom
  have hJ : ∀ p ∈ J, e p = 0 := by
    have hle : J ≤ RingHom.ker e.toRingHom := by
      rw [hJdef]
      refine Ideal.span_le.2 ?_
      rintro p ⟨i, U, rfl, hU⟩
      change e (MvPolynomial.rename (Sigma.mk i) U) = 0
      dsimp only [e]
      rw [MvPolynomial.aeval_rename]
      exact hU
    exact fun p hp => hle hp
  let g : T →ₐ[F] L := Ideal.Quotient.liftₐ J e hJ
  have hgmk : g.comp mk = e := Ideal.Quotient.liftₐ_comp J e hJ
  have hgf : g.comp f = MvPolynomial.aeval (fun p : Σ i, s i => v p.1 p.2.val) := by
    change g.comp (mk.comp (MvPolynomial.rename j)) = _
    rw [← AlgHom.comp_assoc, hgmk, MvPolynomial.aeval_comp_rename]
    rfl
  have hfinj : Function.Injective (g.toRingHom.comp (algebraMap R T)) := by
    change Function.Injective (g.comp f)
    have hInd' := algebraicIndependent_iff_injective_aeval.1 hInd
    rw [hgf]
    exact hInd'
  have hvar (i : ι) (k : Fin (m i)) : IsAlgebraic R (mk (MvPolynomial.X ⟨i, k⟩)) := by
    obtain ⟨U, hU, hUv⟩ := hAlg i k
    let u : MvPolynomial (s i) F →ₐ[F] R := MvPolynomial.rename (fun t : s i => (⟨i, t⟩ : Σ i, s i))
    let b : MvPolynomial (s i) F →ₐ[F] MvPolynomial (Fin (m i)) F :=
      MvPolynomial.rename Subtype.val
    let V := U.eval₂ b.toRingHom (MvPolynomial.X k)
    have hcoeff : (MvPolynomial.aeval (R := F) (v i)).toRingHom.comp b.toRingHom =
        (MvPolynomial.aeval (fun t : s i => v i t.val)).toRingHom := by
      exact congrArg AlgHom.toRingHom (MvPolynomial.aeval_comp_rename (R := F)
        (g := v i) (k := (Subtype.val : s i → Fin (m i))))
    have hV : MvPolynomial.aeval (v i) V = 0 := by
      change (MvPolynomial.aeval (v i)).toRingHom (U.eval₂ b.toRingHom (MvPolynomial.X k)) = 0
      rw [Polynomial.hom_eval₂, hcoeff]
      change U.eval₂ _ (MvPolynomial.aeval (v i) (MvPolynomial.X k)) = 0
      rwa [MvPolynomial.aeval_X]
    let ri : MvPolynomial (Fin (m i)) F →ₐ[F] MvPolynomial (Σ i, Fin (m i)) F :=
      MvPolynomial.rename (fun t : Fin (m i) => ⟨i, t⟩)
    have hVmem : ri V ∈ J := by
      rw [hJdef]
      exact Ideal.subset_span ⟨i, V, rfl, hV⟩
    have hVzero : (mk.comp ri) V = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hVmem
    have hpair : (mk.comp ri).comp b = f.comp u := by
      change (mk.comp (MvPolynomial.rename (fun t : Fin (m i) => ⟨i, t⟩))).comp
          (MvPolynomial.rename Subtype.val) =
        (mk.comp (MvPolynomial.rename j)).comp (MvPolynomial.rename (fun t : s i => ⟨i, t⟩))
      rw [AlgHom.comp_assoc, AlgHom.comp_assoc, MvPolynomial.rename_comp_rename,
        MvPolynomial.rename_comp_rename]
      rfl
    have hx : (mk.comp ri) (MvPolynomial.X k) = mk (MvPolynomial.X ⟨i, k⟩) := by
      change mk (MvPolynomial.rename (fun t : Fin (m i) => ⟨i, t⟩) (MvPolynomial.X k)) = _
      rw [MvPolynomial.rename_X]
    refine ⟨U.map u.toRingHom, ?_, ?_⟩
    · intro hu
      apply hU
      have hi : Function.Injective (fun t : s i => (⟨i, t⟩ : Σ i, s i)) := by
        intro x y h
        cases h
        rfl
      apply Polynomial.map_injective _ (MvPolynomial.rename_injective _ hi)
      rw [Polynomial.map_zero]
      exact hu
    · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      change U.eval₂ (f.toRingHom.comp u.toRingHom) (mk (MvPolynomial.X ⟨i, k⟩)) = 0
      change (mk.comp ri).toRingHom (U.eval₂ b.toRingHom (MvPolynomial.X k)) = 0 at hVzero
      rw [Polynomial.hom_eval₂] at hVzero
      have hpair' := congrArg AlgHom.toRingHom hpair
      change (mk.comp ri).toRingHom.comp b.toRingHom = f.toRingHom.comp u.toRingHom at hpair'
      rw [hpair'] at hVzero
      change U.eval₂ _ ((mk.comp ri) (MvPolynomial.X k)) = 0 at hVzero
      rwa [hx] at hVzero
  have hconst (c : F) : IsAlgebraic R (mk (MvPolynomial.C c)) := by
    have hx := isAlgebraic_algebraMap (R := R) (A := T) (MvPolynomial.C c)
    change IsAlgebraic R (f (MvPolynomial.C c)) at hx
    dsimp only [f, AlgHom.comp_apply] at hx
    rw [MvPolynomial.rename_C] at hx
    exact hx
  have hall : ∀ x : T, IsAlgebraic R x :=
    algebraic_of_generators mk.toRingHom Ideal.Quotient.mk_surjective hconst
      (fun p => hvar p.1 p.2)
  have hginj := injective_of_algebraic g.toRingHom hfinj hall
  apply Ideal.Quotient.eq_zero_iff_mem.1
  change mk P = 0
  apply hginj
  change g (mk P) = g 0
  simpa only [← AlgHom.comp_apply, hgmk, map_zero] using hP

theorem descent : H3 := by
  intro ι m v s hInd hAlg hPrime P hP
  exact descent_aux m v s hInd hAlg (relations v) rfl hPrime P hP

end OMA.P_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H3 :=
  OMA.P_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3.descent
