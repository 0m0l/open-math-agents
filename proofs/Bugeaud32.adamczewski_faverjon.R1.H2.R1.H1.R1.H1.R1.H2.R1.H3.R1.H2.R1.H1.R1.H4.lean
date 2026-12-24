import OMAReductions.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Choose a transcendence basis from the generators of each block. The union
spans algebraically, and the transcendence-degree equality gives independence. -/

namespace OMA.P_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4

open OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
open Polynomial

private noncomputable abbrev K := algebraicClosure ℚ ℂ


private abbrev Generated (K : Type) {L σ : Type} [Field K] [Field L] [Algebra K L]
    (v : σ → L) := Algebra.adjoin K (Set.range v)

private def coord (K : Type) {L σ : Type} [Field K] [Field L] [Algebra K L]
    (v : σ → L) (j : σ) : Generated K v := ⟨v j, Algebra.subset_adjoin (Set.mem_range_self j)⟩

private theorem coord_top (K : Type) {L σ : Type} [Field K] [Field L] [Algebra K L]
    (v : σ → L) : Algebra.adjoin K (Set.range (coord K v)) = ⊤ := by
  rw [Algebra.adjoin_range_eq_range_aeval, AlgHom.range_eq_top]
  intro x
  have hx := x.property
  change (x : L) ∈ Algebra.adjoin K (Set.range v) at hx
  rw [Algebra.adjoin_range_eq_range_aeval] at hx
  obtain ⟨P, hP⟩ := hx
  refine ⟨P, Subtype.ext ?_⟩
  have he : (Generated K v).val.comp (MvPolynomial.aeval (coord K v)) = MvPolynomial.aeval v := by
    ext j
    simp [coord]
  exact (DFunLike.congr_fun he P).trans hP

private theorem choose_basis {K L σ : Type} [Field K] [Field L] [Algebra K L]
    (v : σ → L) : ∃ s : Set σ,
      IsTranscendenceBasis K (fun j : s => coord K v j.val) := by
  classical
  let x := coord K v
  let _ : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range x)) (Generated K v) := by
    have h (a : Generated K v) : a ∈ Algebra.adjoin K (Set.range x) := by
      rw [coord_top K v]
      trivial
    exact ⟨fun a => isAlgebraic_algebraMap (A := Generated K v)
      (⟨a, h a⟩ : Algebra.adjoin K (Set.range x))⟩
  obtain ⟨t, ht, hb⟩ := exists_isTranscendenceBasis_subset (R := K) (Set.range x)
  have hex (e : t) : ∃ i, x i = e.val := ht e.property
  choose i hi using hex
  have hii : Function.Injective i := by
    intro a b h
    apply Subtype.ext
    rw [← hi a, ← hi b, h]
  let s := Set.range i
  let e : t ≃ s := Equiv.ofInjective i hii
  refine ⟨s, (isTranscendenceBasis_equiv' e ?_).1 hb⟩
  funext a
  exact hi a

private theorem polynomial_witness {K E L σ : Type} [Field K] [CommRing E] [IsDomain E]
    [CommRing L] [Algebra K E] [Algebra K L]
    (v : σ → E) (h : IsTranscendenceBasis K v) (g : E →ₐ[K] L) (x : E) :
    ∃ P : Polynomial (MvPolynomial σ K), P ≠ 0 ∧
      P.eval₂ (MvPolynomial.aeval (g ∘ v)).toRingHom (g x) = 0 := by
  let D := Algebra.adjoin K (Set.range v)
  have := h.isAlgebraic
  obtain ⟨Q, hQ, hroot⟩ := Algebra.IsAlgebraic.isAlgebraic (R := D) x
  let e := h.1.aevalEquiv
  refine ⟨Q.map e.symm.toRingHom, ?_, ?_⟩
  · intro h0
    apply hQ
    apply Polynomial.map_injective e.symm.toRingHom e.symm.injective
    rwa [Polynomial.map_zero]
  · have hcoeff : (MvPolynomial.aeval (g ∘ v)).toRingHom.comp e.symm.toRingHom =
        g.toRingHom.comp (algebraMap D E) := by
      ext c
      have hc := h.1.algebraMap_aevalEquiv (e.symm c)
      rw [show h.1.aevalEquiv (e.symm c) = c from e.apply_symm_apply c] at hc
      change MvPolynomial.aeval (g ∘ v) (e.symm c) = g (algebraMap D E c)
      rw [hc]; exact (MvPolynomial.comp_aeval_apply v g _).symm
    rw [Polynomial.eval₂_map, hcoeff]
    have he := congrArg g.toRingHom hroot
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, map_zero] at he
    exact he


private theorem convert {K L ι : Type} [Field K] [Field L] [Algebra K L] [Finite ι]
    (m : ι → ℕ) (v : ∀ i, Fin (m i) → L)
    (hd : Algebra.trdeg K (Generated K (fun p : Σ i, Fin (m i) => v p.1 p.2)) =
      Cardinal.sum (fun i => Algebra.trdeg K (Generated K (v i)))) :
    ∃ s : ∀ i, Set (Fin (m i)),
      AlgebraicIndependent K (fun p : Σ i, s i => v p.1 p.2.val) ∧
      ∀ i j, ∃ P : Polynomial (MvPolynomial (s i) K), P ≠ 0 ∧
        P.eval₂ (MvPolynomial.aeval (fun t : s i => v i t.val)).toRingHom (v i j) = 0 := by
  classical
  choose s hs using fun i => choose_basis (K := K) (v i)
  let V := fun p : Σ i, Fin (m i) => v p.1 p.2
  let E := Generated K V
  let x := coord K V
  let y := fun j : Σ i, s i => x ⟨j.1, j.2.val⟩
  let D := Algebra.adjoin K (Set.range y)
  let W := Subalgebra.algebraicClosure D E
  have hGen : Algebra.adjoin K (Set.range x) = ⊤ := coord_top K V
  have hAlg (i : ι) (j : Fin (m i)) : IsAlgebraic D (x ⟨i, j⟩) := by
    have hle : Generated K (v i) ≤ E := Algebra.adjoin_mono (by
      rintro _ ⟨j, rfl⟩
      exact ⟨⟨i, j⟩, rfl⟩)
    let g := Subalgebra.inclusion hle
    let b := fun t : s i => coord K (v i) t.val
    let c := MvPolynomial.aeval (R := K) (fun t : s i =>
      (⟨y ⟨i, t⟩, Algebra.subset_adjoin (Set.mem_range_self (⟨i, t⟩ : Σ i, s i))⟩ : D))
    have hcomp : D.val.comp c = MvPolynomial.aeval (g ∘ b) := by
      ext t
      simp [c, g, b, y, x, coord, V]
    have hci : Function.Injective (D.val.comp c) := by
      rw [hcomp]
      exact algebraicIndependent_iff_injective_aeval.1
        ((hs i).1.map' (f := g) (Subalgebra.inclusion_injective hle))
    have hc : Function.Injective c := fun _ _ h => hci (congrArg D.val h)
    obtain ⟨P, hP, hPv⟩ := polynomial_witness b (hs i) g (coord K (v i) j)
    refine ⟨P.map c.toRingHom, ?_, ?_⟩
    · intro hz
      apply hP
      apply Polynomial.map_injective _ hc
      rwa [Polynomial.map_zero]
    · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcc : (algebraMap D E).comp c.toRingHom = (MvPolynomial.aeval (g ∘ b)).toRingHom :=
        congrArg AlgHom.toRingHom hcomp
      rw [hcc]
      exact hPv
  have hW : (⊤ : Subalgebra K E) ≤ W.restrictScalars K := by
    rw [← hGen]
    apply Algebra.adjoin_le
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact hAlg i j
  let _ : Algebra.IsAlgebraic D E := ⟨fun e => hW (show e ∈ (⊤ : Subalgebra K E) from trivial)⟩
  have hcard : Cardinal.mk (Σ i, s i) ≤ Algebra.trdeg K E := by
    rw [Cardinal.mk_sigma, hd]
    apply le_of_eq
    congr 1
    funext i
    exact (hs i).cardinalMk_eq_trdeg
  have hy := (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite K y hcard).1
  refine ⟨s, hy.map' (f := E.val) Subtype.val_injective, ?_⟩
  intro i j
  exact polynomial_witness (fun t : s i => coord K (v i) t.val) (hs i)
    (Generated K (v i)).val (coord K (v i) j)


end OMA.P_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4

theorem OMA.solution : OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H4 := by
  intro ι _ m v h
  exact OMA.P_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4.convert m v h
