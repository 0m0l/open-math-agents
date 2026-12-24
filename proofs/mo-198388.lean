/-
Proof of MathOverflow 198388:
In the flag variety SL_n(ℂ)/B (n ≥ 1), every intersection of a B-orbit and a
w B w⁻¹-orbit (w ∈ S_n) is affine, whereas such intersections are not in general
equidimensional (explicit counterexample in SL_5(ℂ)/B with irreducible
components of Krull dimensions 6 and 5).
-/
import OMAStatements.S_mo_198388
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Parity
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Topology.KrullDimension

namespace OMA.S_mo_198388.Proof

open scoped Matrix

/-! ### Section 1: Affine and flag Zariski topology and rational maps -/

private noncomputable def substPoly {α β : Type*}
    (P : β → MvPolynomial α ℂ) : MvPolynomial β ℂ →+* MvPolynomial α ℂ :=
  MvPolynomial.eval₂Hom MvPolynomial.C P

private lemma eval_substPoly {α β : Type*}
    (P : β → MvPolynomial α ℂ) (x : α → ℂ) (p : MvPolynomial β ℂ) :
    MvPolynomial.eval x (substPoly P p) =
      MvPolynomial.eval (fun b => MvPolynomial.eval x (P b)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [substPoly]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p b hp =>
    rw [map_mul, map_mul, hp, map_mul]
    simp [substPoly]

private lemma isClosed_affineZariski_iff {ι : Type*} (S : Set (ι → ℂ)) :
    @IsClosed (ι → ℂ) (affineZariski ι) S ↔
      ∃ F : Set (MvPolynomial ι ℂ), S = {x | ∀ p ∈ F, MvPolynomial.eval x p = 0} := by
  rw [affineZariski, isClosed_induced_iff]
  constructor
  · rintro ⟨T, hT, rfl⟩
    rw [PrimeSpectrum.isClosed_iff_zeroLocus] at hT
    rcases hT with ⟨F, rfl⟩
    refine ⟨F, ?_⟩
    ext x
    simp [PrimeSpectrum.mem_zeroLocus, evalPrime, Set.subset_def, RingHom.mem_ker]
  · rintro ⟨F, rfl⟩
    refine ⟨PrimeSpectrum.zeroLocus F, PrimeSpectrum.isClosed_zeroLocus F, ?_⟩
    ext x
    simp [PrimeSpectrum.mem_zeroLocus, evalPrime, Set.subset_def, RingHom.mem_ker]

private lemma isClosed_zeroLocus {ι : Type*} (F : Set (MvPolynomial ι ℂ)) :
    @IsClosed (ι → ℂ) (affineZariski ι) {x | ∀ p ∈ F, MvPolynomial.eval x p = 0} :=
  (isClosed_affineZariski_iff _).mpr ⟨F, rfl⟩

private lemma isClosed_vanishing {ι : Type*} (p : MvPolynomial ι ℂ) :
    @IsClosed (ι → ℂ) (affineZariski ι) {x | MvPolynomial.eval x p = 0} := by
  refine (isClosed_affineZariski_iff _).mpr ⟨{p}, ?_⟩
  ext x
  simp

private lemma isOpen_nonvanishing {ι : Type*} (p : MvPolynomial ι ℂ) :
    @IsOpen (ι → ℂ) (affineZariski ι) {x | MvPolynomial.eval x p ≠ 0} := by
  let _ : TopologicalSpace (ι → ℂ) := affineZariski ι
  have heq : {x : ι → ℂ | MvPolynomial.eval x p ≠ 0} =
      {x : ι → ℂ | MvPolynomial.eval x p = 0}ᶜ := rfl
  rw [heq, isOpen_compl_iff]
  exact isClosed_vanishing p

private lemma isOpen_slZariski_nonvanishing {n : ℕ}
    (p : MvPolynomial (Fin n × Fin n) ℂ) :
    @IsOpen (SL n) (slZariski n)
      {g | MvPolynomial.eval (Function.uncurry g.1) p ≠ 0} := by
  let _ : TopologicalSpace (Fin n × Fin n → ℂ) := affineZariski (Fin n × Fin n)
  let _ : TopologicalSpace (SL n) := slZariski n
  exact (isOpen_nonvanishing p).preimage continuous_induced_dom

private lemma continuous_poly_map {α β : Type*}
    (P : β → MvPolynomial α ℂ) :
    @Continuous (α → ℂ) (β → ℂ) (affineZariski α) (affineZariski β)
      (fun x b => MvPolynomial.eval x (P b)) := by
  let _ : TopologicalSpace (α → ℂ) := affineZariski α
  let _ : TopologicalSpace (β → ℂ) := affineZariski β
  rw [continuous_iff_isClosed]
  intro S hS
  rw [isClosed_affineZariski_iff] at hS ⊢
  rcases hS with ⟨F, rfl⟩
  refine ⟨(fun p => substPoly P p) '' F, ?_⟩
  ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_image, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · intro h p hp
    rw [eval_substPoly]
    exact h p hp
  · intro h p hp
    have := h p hp
    rwa [eval_substPoly] at this

private lemma exists_clearDenom {α β : Type*}
    (P : β → MvPolynomial α ℂ) (Q : MvPolynomial α ℂ)
    (p : MvPolynomial β ℂ) (D : ℕ) (hD : p.totalDegree ≤ D) :
    ∃ r : MvPolynomial α ℂ,
      ∀ x : α → ℂ, MvPolynomial.eval x Q ≠ 0 →
        MvPolynomial.eval x r =
          (MvPolynomial.eval x Q) ^ D *
            MvPolynomial.eval (fun b => MvPolynomial.eval x (P b) / MvPolynomial.eval x Q) p := by
  open Classical in
  let r : MvPolynomial α ℂ :=
    ∑ d ∈ p.support,
      MvPolynomial.C (p.coeff d) * Q ^ (D - d.sum (fun _ k => k)) *
        ∏ b ∈ d.support, (P b) ^ (d b)
  refine ⟨r, fun x hx => ?_⟩
  have hr_eval : MvPolynomial.eval x r =
      ∑ d ∈ p.support,
        p.coeff d * MvPolynomial.eval x Q ^ (D - d.sum (fun _ k => k)) *
          ∏ b ∈ d.support, MvPolynomial.eval x (P b) ^ (d b) := by
    simp [r]
  rw [hr_eval]
  conv_rhs => arg 2; rw [MvPolynomial.eval_eq]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd_le : d.sum (fun _ k => k) ≤ D :=
    (MvPolynomial.le_totalDegree hd).trans hD
  have hprod :
      ∏ b ∈ d.support, (MvPolynomial.eval x (P b) / MvPolynomial.eval x Q) ^ (d b) =
        (∏ b ∈ d.support, (MvPolynomial.eval x (P b)) ^ (d b)) /
          (MvPolynomial.eval x Q) ^ (d.sum (fun _ k => k)) := by
    simp only [div_pow, Finset.prod_div_distrib]
    congr 1
    rw [Finsupp.sum, Finset.prod_pow_eq_pow_sum]
  have hpow : (MvPolynomial.eval x Q) ^ (d.sum (fun _ k => k)) ≠ 0 := pow_ne_zero _ hx
  have hsplit : (MvPolynomial.eval x Q) ^ D =
      (MvPolynomial.eval x Q) ^ (D - d.sum (fun _ k => k)) *
        (MvPolynomial.eval x Q) ^ (d.sum (fun _ k => k)) := by
    rw [← pow_add, Nat.sub_add_cancel hd_le]
  rw [hprod]
  calc
    p.coeff d * MvPolynomial.eval x Q ^ (D - d.sum (fun _ k => k)) *
        ∏ b ∈ d.support, MvPolynomial.eval x (P b) ^ d b
      = MvPolynomial.eval x Q ^ (D - d.sum (fun _ k => k)) *
          MvPolynomial.eval x Q ^ d.sum (fun _ k => k) *
          (p.coeff d *
            ((∏ b ∈ d.support, MvPolynomial.eval x (P b) ^ d b) /
              MvPolynomial.eval x Q ^ d.sum (fun _ k => k))) := by
        field_simp [hpow]
    _ = MvPolynomial.eval x Q ^ D *
          (p.coeff d *
            ((∏ b ∈ d.support, MvPolynomial.eval x (P b) ^ d b) /
              MvPolynomial.eval x Q ^ d.sum (fun _ k => k))) := by
        rw [← hsplit]

private lemma isOpen_flagZariski_of_saturated {n : ℕ} (W : Set (SL n))
    (hopen : @IsOpen (SL n) (slZariski n) W)
    (hsat : ∀ g ∈ W, ∀ b ∈ borelSubgroup n, g * b ∈ W) :
    @IsOpen (Flag n) (flagZariski n) ((QuotientGroup.mk : SL n → Flag n) '' W) := by
  change @IsOpen (SL n) (slZariski n) (QuotientGroup.mk ⁻¹' (QuotientGroup.mk '' W))
  have heq : (QuotientGroup.mk : SL n → Flag n) ⁻¹' (QuotientGroup.mk '' W) = W := by
    ext g
    simp only [Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨h, hh, hgh⟩
      have hmem : h⁻¹ * g ∈ borelSubgroup n := QuotientGroup.eq.mp hgh
      have := hsat h hh (h⁻¹ * g) hmem
      rwa [mul_inv_cancel_left] at this
    · intro hg
      exact ⟨g, hg, rfl⟩
  rw [heq]
  exact hopen

private lemma continuousOn_affine_of_rational {α β : Type*}
    {S : Set (α → ℂ)} {f : (α → ℂ) → (β → ℂ)}
    (P : β → MvPolynomial α ℂ) (Q : MvPolynomial α ℂ)
    (hQ : ∀ x ∈ S, MvPolynomial.eval x Q ≠ 0)
    (hf : ∀ x ∈ S, ∀ b, f x b = MvPolynomial.eval x (P b) / MvPolynomial.eval x Q) :
    @ContinuousOn (α → ℂ) (β → ℂ) (affineZariski α) (affineZariski β) f S := by
  let _ : TopologicalSpace (α → ℂ) := affineZariski α
  let _ : TopologicalSpace (β → ℂ) := affineZariski β
  rw [continuousOn_iff_isClosed]
  intro T hT
  rw [isClosed_affineZariski_iff] at hT
  rcases hT with ⟨F, rfl⟩
  let G : Set (MvPolynomial α ℂ) :=
    {r | ∃ p ∈ F, ∀ x : α → ℂ, MvPolynomial.eval x Q ≠ 0 →
      MvPolynomial.eval x r =
        (MvPolynomial.eval x Q) ^ p.totalDegree *
          MvPolynomial.eval (fun b => MvPolynomial.eval x (P b) / MvPolynomial.eval x Q) p}
  refine ⟨{x | ∀ r ∈ G, MvPolynomial.eval x r = 0}, isClosed_zeroLocus G, ?_⟩
  ext x
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hfx, hx⟩
    refine ⟨fun r hr => ?_, hx⟩
    rcases hr with ⟨p, hp, hrp⟩
    rw [hrp x (hQ x hx)]
    have hfun : (fun b => MvPolynomial.eval x (P b) / MvPolynomial.eval x Q) = f x :=
      funext fun b => (hf x hx b).symm
    rw [hfun, hfx p hp, mul_zero]
  · rintro ⟨hGx, hx⟩
    refine ⟨fun p hp => ?_, hx⟩
    obtain ⟨r, hr⟩ := exists_clearDenom P Q p p.totalDegree le_rfl
    have hrx := hGx r ⟨p, hp, hr⟩
    rw [hr x (hQ x hx)] at hrx
    have hfun : (fun b => MvPolynomial.eval x (P b) / MvPolynomial.eval x Q) = f x :=
      funext fun b => (hf x hx b).symm
    rw [hfun] at hrx
    exact (mul_eq_zero.mp hrx).resolve_left (pow_ne_zero _ (hQ x hx))

private lemma continuousOn_flag_of_rational {n m : ℕ}
    {X : Set (Flag n)} {φ : Flag n → Fin m → ℂ}
    (P : Fin m → MvPolynomial (Fin n × Fin n) ℂ)
    (Q : MvPolynomial (Fin n × Fin n) ℂ)
    (hQ : ∀ g : SL n, (QuotientGroup.mk g : Flag n) ∈ X →
      MvPolynomial.eval (Function.uncurry g.1) Q ≠ 0)
    (hQ_sat : ∀ g : SL n, ∀ b ∈ borelSubgroup n,
      MvPolynomial.eval (Function.uncurry g.1) Q ≠ 0 →
      MvPolynomial.eval (Function.uncurry (g * b).1) Q ≠ 0)
    (hP_inv : ∀ g : SL n, ∀ b ∈ borelSubgroup n,
      MvPolynomial.eval (Function.uncurry g.1) Q ≠ 0 →
      ∀ i, MvPolynomial.eval (Function.uncurry (g * b).1) (P i) /
            MvPolynomial.eval (Function.uncurry (g * b).1) Q =
          MvPolynomial.eval (Function.uncurry g.1) (P i) /
            MvPolynomial.eval (Function.uncurry g.1) Q)
    (hφ : ∀ g : SL n, (QuotientGroup.mk g : Flag n) ∈ X →
      ∀ i, φ (QuotientGroup.mk g) i =
        MvPolynomial.eval (Function.uncurry g.1) (P i) /
          MvPolynomial.eval (Function.uncurry g.1) Q) :
    @ContinuousOn (Flag n) (Fin m → ℂ) (flagZariski n) (affineZariski (Fin m)) φ X := by
  let _ : TopologicalSpace (Flag n) := flagZariski n
  let _ : TopologicalSpace (Fin m → ℂ) := affineZariski (Fin m)
  rw [continuousOn_iff]
  intro x hx U hU hφx
  have hUc : @IsClosed (Fin m → ℂ) (affineZariski (Fin m)) Uᶜ := hU.isClosed_compl
  rw [isClosed_affineZariski_iff] at hUc
  rcases hUc with ⟨F, hF⟩
  have hnot : ¬ ∀ p ∈ F, MvPolynomial.eval (φ x) p = 0 := by
    intro hall
    have : φ x ∈ Uᶜ := hF.symm ▸ hall
    exact this hφx
  have hex : ∃ p ∈ F, MvPolynomial.eval (φ x) p ≠ 0 := by
    by_contra h
    exact hnot fun p hp => by_contra fun hne => h ⟨p, hp, hne⟩
  rcases hex with ⟨p, hpF, hpx⟩
  obtain ⟨r, hr⟩ := exists_clearDenom P Q p p.totalDegree le_rfl
  let W : Set (SL n) :=
    {g | MvPolynomial.eval (Function.uncurry g.1) (Q * r) ≠ 0}
  have hW_open : @IsOpen (SL n) (slZariski n) W := isOpen_slZariski_nonvanishing (Q * r)
  have hW_sat : ∀ g ∈ W, ∀ b ∈ borelSubgroup n, g * b ∈ W := by
    intro g hg b hb
    simp only [W, Set.mem_ofPred_eq, map_mul, mul_ne_zero_iff] at hg ⊢
    have hQb : MvPolynomial.eval (Function.uncurry (g * b).1) Q ≠ 0 := hQ_sat g b hb hg.1
    refine ⟨hQb, ?_⟩
    rw [hr _ hQb]
    have hfun : (fun i => MvPolynomial.eval (Function.uncurry (g * b).1) (P i) /
        MvPolynomial.eval (Function.uncurry (g * b).1) Q) =
      (fun i => MvPolynomial.eval (Function.uncurry g.1) (P i) /
        MvPolynomial.eval (Function.uncurry g.1) Q) := funext fun i => hP_inv g b hb hg.1 i
    rw [hfun]
    have hrg := hg.2
    rw [hr _ hg.1] at hrg
    exact mul_ne_zero (pow_ne_zero _ hQb) (right_ne_zero_of_mul hrg)
  refine ⟨QuotientGroup.mk '' W, isOpen_flagZariski_of_saturated W hW_open hW_sat, ?_, ?_⟩
  · rcases QuotientGroup.mk_surjective x with ⟨g, rfl⟩
    refine ⟨g, ?_, rfl⟩
    simp only [W, Set.mem_ofPred_eq, map_mul]
    have hQg := hQ g hx
    refine mul_ne_zero hQg ?_
    rw [hr _ hQg]
    have hfun : (fun i => MvPolynomial.eval (Function.uncurry g.1) (P i) /
        MvPolynomial.eval (Function.uncurry g.1) Q) = φ (QuotientGroup.mk g) :=
      funext fun i => (hφ g hx i).symm
    rw [hfun]
    exact mul_ne_zero (pow_ne_zero _ hQg) hpx
  · rintro z ⟨⟨g, hgW, rfl⟩, hzX⟩
    by_contra hzU
    have hzUc : φ (QuotientGroup.mk g) ∈ Uᶜ := hzU
    rw [hF] at hzUc
    have hp0 : MvPolynomial.eval (φ (QuotientGroup.mk g)) p = 0 := hzUc p hpF
    simp only [W, Set.mem_ofPred_eq, map_mul, mul_ne_zero_iff] at hgW
    have hrg := hgW.2
    rw [hr _ hgW.1] at hrg
    have hfun : (fun i => MvPolynomial.eval (Function.uncurry g.1) (P i) /
        MvPolynomial.eval (Function.uncurry g.1) Q) = φ (QuotientGroup.mk g) :=
      funext fun i => (hφ g hzX i).symm
    rw [hfun, hp0, mul_zero] at hrg
    exact hrg rfl

private lemma regular_pullback_of_rational {n m : ℕ}
    {X : Set (Flag n)} {V : Set (Fin m → ℂ)} {φ : Flag n → Fin m → ℂ}
    (P : Fin m → MvPolynomial (Fin n × Fin n) ℂ)
    (Q : MvPolynomial (Fin n × Fin n) ℂ)
    (hQ : ∀ g : SL n, (QuotientGroup.mk g : Flag n) ∈ X →
      MvPolynomial.eval (Function.uncurry g.1) Q ≠ 0)
    (hφ : ∀ g : SL n, (QuotientGroup.mk g : Flag n) ∈ X →
      ∀ i, φ (QuotientGroup.mk g) i =
        MvPolynomial.eval (Function.uncurry g.1) (P i) /
          MvPolynomial.eval (Function.uncurry g.1) Q)
    (W : Set (Fin m → ℂ)) (_hW : W ⊆ V) (h : (Fin m → ℂ) → ℂ)
    (hh : IsRegularOnAffine W h) :
    IsRegularOnFlag (X ∩ φ ⁻¹' W) (h ∘ φ) := by
  intro g ⟨hgX, hgW⟩
  obtain ⟨p, q, hqg, hpq⟩ := hh (φ (QuotientGroup.mk g)) hgW
  let D := max p.totalDegree q.totalDegree
  obtain ⟨p', hp'⟩ := exists_clearDenom P Q p D (le_max_left _ _)
  obtain ⟨q', hq'⟩ := exists_clearDenom P Q q D (le_max_right _ _)
  have hQg := hQ g hgX
  refine ⟨p', q', ?_, ?_⟩
  · rw [hq' _ hQg]
    have hfun : (fun i => MvPolynomial.eval (Function.uncurry g.1) (P i) /
        MvPolynomial.eval (Function.uncurry g.1) Q) = φ (QuotientGroup.mk g) :=
      funext fun i => (hφ g hgX i).symm
    rw [hfun]
    exact mul_ne_zero (pow_ne_zero _ hQg) hqg
  · intro g' ⟨hg'X, hg'W⟩ hq'g'
    have hQg' := hQ g' hg'X
    have hfun : (fun i => MvPolynomial.eval (Function.uncurry g'.1) (P i) /
        MvPolynomial.eval (Function.uncurry g'.1) Q) = φ (QuotientGroup.mk g') :=
      funext fun i => (hφ g' hg'X i).symm
    rw [hq' _ hQg', hfun] at hq'g'
    have hq_ne : MvPolynomial.eval (φ (QuotientGroup.mk g')) q ≠ 0 :=
      right_ne_zero_of_mul hq'g'
    have heq := hpq (φ (QuotientGroup.mk g')) hg'W hq_ne
    rw [hp' _ hQg', hq' _ hQg', hfun]
    change h (φ (QuotientGroup.mk g')) * _ = _
    linear_combination MvPolynomial.eval (Function.uncurry g'.1) Q ^ D * heq

private lemma regular_pullback_of_poly_lift {n m : ℕ}
    {X : Set (Flag n)} {V : Set (Fin m → ℂ)} {ψ : (Fin m → ℂ) → Flag n}
    (Ψ : (Fin m → ℂ) → SL n)
    (ΨP : Fin n × Fin n → MvPolynomial (Fin m) ℂ)
    (hΨP : ∀ y i j, (Ψ y).1 i j = MvPolynomial.eval y (ΨP (i, j)))
    (hψ : ∀ y ∈ V, ψ y = QuotientGroup.mk (Ψ y))
    (U : Set (Flag n)) (_hU : U ⊆ X) (f : Flag n → ℂ)
    (hf : IsRegularOnFlag U f) :
    IsRegularOnAffine (V ∩ ψ ⁻¹' U) (f ∘ ψ) := by
  intro y ⟨hyV, hyU⟩
  have hgy : (QuotientGroup.mk (Ψ y) : Flag n) ∈ U := by
    rw [← hψ y hyV]; exact hyU
  obtain ⟨p, q, hqy, hpq⟩ := hf (Ψ y) hgy
  refine ⟨substPoly ΨP p, substPoly ΨP q, ?_, ?_⟩
  · rw [eval_substPoly]
    have hfun : (fun ij : Fin n × Fin n => MvPolynomial.eval y (ΨP ij)) =
        Function.uncurry (Ψ y).1 := funext fun ⟨i, j⟩ => (hΨP y i j).symm
    rwa [hfun]
  · intro y' ⟨hy'V, hy'U⟩ hqy'
    rw [eval_substPoly] at hqy'
    have hfun : (fun ij : Fin n × Fin n => MvPolynomial.eval y' (ΨP ij)) =
        Function.uncurry (Ψ y').1 := funext fun ⟨i, j⟩ => (hΨP y' i j).symm
    rw [hfun] at hqy'
    have hgy' : (QuotientGroup.mk (Ψ y') : Flag n) ∈ U := by
      rw [← hψ y' hy'V]; exact hy'U
    have heq := hpq (Ψ y') hgy' hqy'
    rw [eval_substPoly, eval_substPoly, hfun]
    change f (ψ y') * _ = _
    rw [hψ y' hy'V]
    exact heq

/-! ### Section 2: Triangular, permutation, and minor identities -/

private abbrev UpperTri {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ i j : Fin n, j < i → M i j = 0

private abbrev LowerUnitri {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  (∀ i j : Fin n, i < j → M i j = 0) ∧ (∀ i : Fin n, M i i = 1)

private def permMat {n : ℕ} (u : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => if i = u j then 1 else 0

private lemma permMat_one {n : ℕ} : permMat (1 : Equiv.Perm (Fin n)) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [permMat, Matrix.one_apply, h]

private lemma permMat_mul {n : ℕ} (u v : Equiv.Perm (Fin n)) :
    permMat u * permMat v = permMat (u * v) := by
  ext i j
  simp only [Matrix.mul_apply, permMat, Equiv.Perm.coe_mul, Function.comp_apply]
  rw [Finset.sum_eq_single (v j)]
  · by_cases h : i = u (v j) <;> simp [h]
  · intro k _ hk
    simp [hk]
  · intro h
    exact (h (Finset.mem_univ _)).elim

private lemma permMat_mul_apply {n : ℕ} (u : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    (permMat u * A) i j = A (u.symm i) j := by
  simp only [Matrix.mul_apply, permMat]
  rw [Finset.sum_eq_single (u.symm i)]
  · simp
  · intro k _ hk
    have hne : i ≠ u k := fun h => hk (by rw [h, Equiv.symm_apply_apply])
    simp [hne]
  · intro h
    exact (h (Finset.mem_univ _)).elim

private lemma mul_permMat_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (u : Equiv.Perm (Fin n)) (i j : Fin n) :
    (A * permMat u) i j = A i (u j) := by
  simp only [Matrix.mul_apply, permMat]
  rw [Finset.sum_eq_single (u j)]
  · simp
  · intro k _ hk
    simp [hk]
  · intro h
    exact (h (Finset.mem_univ _)).elim

private lemma permMat_det {n : ℕ} (u : Equiv.Perm (Fin n)) :
    (permMat u).det = ((Equiv.Perm.sign u : ℤ) : ℂ) := by
  have heq : permMat u = (1 : Matrix (Fin n) (Fin n) ℂ).submatrix u.symm id := by
    ext i j
    simp only [permMat, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
    by_cases h : i = u j
    · subst h; simp
    · have h' : u.symm i ≠ j := fun hh => h (by rw [← hh, Equiv.apply_symm_apply])
      simp [h, h']
  rw [heq, Matrix.det_permute, Matrix.det_one, mul_one]
  change ((Equiv.Perm.sign u⁻¹ : ℤ) : ℂ) = _
  rw [Equiv.Perm.sign_inv]

private lemma permMat_inv_mul {n : ℕ} (u : Equiv.Perm (Fin n)) :
    permMat u⁻¹ * permMat u = 1 := by
  rw [permMat_mul, inv_mul_cancel, permMat_one]

private lemma permMat_mul_inv {n : ℕ} (u : Equiv.Perm (Fin n)) :
    permMat u * permMat u⁻¹ = 1 := by
  rw [permMat_mul, mul_inv_cancel, permMat_one]

private lemma upperTri_one {n : ℕ} : UpperTri (1 : Matrix (Fin n) (Fin n) ℂ) :=
  fun _ _ h => Matrix.one_apply_ne (ne_of_gt h)

private lemma upperTri_mul {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : UpperTri A) (hB : UpperTri B) : UpperTri (A * B) :=
  fun _ _ h => Matrix.BlockTriangular.mul hA hB h

private lemma upperTri_det {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : UpperTri A) :
    A.det = ∏ i : Fin n, A i i :=
  Matrix.det_of_isUpperTriangular hA

private lemma upperTri_inv {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : UpperTri A) (hd : A.det ≠ 0) :
    UpperTri A⁻¹ ∧ A⁻¹.det ≠ 0 := by
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hd
  let _ : Invertible A := Matrix.invertibleOfIsUnitDet A hunit
  have hi : UpperTri A⁻¹ := fun _ _ h => Matrix.blockTriangular_inv_of_blockTriangular hA h
  have hdi : A⁻¹.det ≠ 0 := by
    have hm : A.det * A⁻¹.det = 1 := by
      rw [← Matrix.det_mul, Matrix.mul_nonsing_inv _ hunit, Matrix.det_one]
    exact right_ne_zero_of_mul (hm.symm ▸ one_ne_zero)
  exact ⟨hi, hdi⟩

private lemma upperTri_diag_ne_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : UpperTri A) (hd : A.det ≠ 0) (i : Fin n) : A i i ≠ 0 := by
  rw [upperTri_det hA] at hd
  exact Finset.prod_ne_zero_iff.mp hd i (Finset.mem_univ i)

private lemma lowerUnitri_det {n : ℕ} {L : Matrix (Fin n) (Fin n) ℂ}
    (hL : LowerUnitri L) : L.det = 1 := by
  rw [Matrix.det_of_isLowerTriangular L (fun i j hij => hL.1 i j hij)]
  simp [hL.2]

private lemma lowerUnitri_mul {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : LowerUnitri A) (hB : LowerUnitri B) : LowerUnitri (A * B) := by
  constructor
  · intro i j hij
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rcases lt_or_ge i k with hik | hki
    · rw [hA.1 i k hik, zero_mul]
    · rw [hB.1 k j (lt_of_le_of_lt hki hij), mul_zero]
  · intro i
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [hA.2 i, hB.2 i, mul_one]
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with hlt | hgt
      · rw [hB.1 k i hlt, mul_zero]
      · rw [hA.1 i k hgt, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim

private lemma upperTri_diagonal {n : ℕ} (d : Fin n → ℂ) :
    UpperTri (Matrix.diagonal d) :=
  fun _ _ hij => Matrix.diagonal_apply_ne d (ne_of_gt hij)

private lemma isWeylLift_conj_borel {n : ℕ} {w : Equiv.Perm (Fin n)} {g : SL n}
    (hg : isWeylLift w g) (b : SL n) :
    (∃ b' ∈ borelSubgroup n, g * b' * g⁻¹ = b) ↔
      (∃ b' : Matrix (Fin n) (Fin n) ℂ, UpperTri b' ∧ b'.det ≠ 0 ∧
        permMat w * b' * permMat w⁻¹ = b.1) := by
  rcases hg with ⟨d, hd⟩
  have hg_eq : g.1 = permMat w * Matrix.diagonal d := by
    ext i j
    rw [hd i j, Matrix.mul_diagonal, permMat]
    split_ifs <;> simp
  have hdet_d : (Matrix.diagonal d).det ≠ 0 := by
    intro h0
    have h1 : g.1.det = 0 := by rw [hg_eq, Matrix.det_mul, h0, mul_zero]
    rw [g.2] at h1
    exact one_ne_zero h1
  have hd_ne : ∀ j, d j ≠ 0 := fun j => by
    rw [Matrix.det_diagonal] at hdet_d
    exact Finset.prod_ne_zero_iff.mp hdet_d j (Finset.mem_univ j)
  have hginv : g⁻¹.1 = Matrix.diagonal (fun j => (d j)⁻¹) * permMat w⁻¹ := by
    have hmul : g.1 * (Matrix.diagonal (fun j => (d j)⁻¹) * permMat w⁻¹) = 1 := by
      rw [hg_eq, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal d),
        Matrix.diagonal_mul_diagonal]
      have h1 : Matrix.diagonal (fun i => d i * (d i)⁻¹) = 1 := by
        ext i j; by_cases hij : i = j <;> simp [hij, hd_ne, Matrix.one_apply]
      rw [h1, Matrix.one_mul, permMat_mul_inv]
    have hgi : g.1 * g⁻¹.1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    have hl : g⁻¹.1 * g.1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    calc
      g⁻¹.1 = g⁻¹.1 * 1 := (Matrix.mul_one _).symm
      _ = g⁻¹.1 * (g.1 * (Matrix.diagonal (fun j => (d j)⁻¹) * permMat w⁻¹)) := by rw [hmul]
      _ = (g⁻¹.1 * g.1) * (Matrix.diagonal (fun j => (d j)⁻¹) * permMat w⁻¹) := by
          rw [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun j => (d j)⁻¹) * permMat w⁻¹ := by rw [hl, Matrix.one_mul]
  constructor
  · rintro ⟨b', hb', rfl⟩
    refine ⟨Matrix.diagonal d * b'.1 * Matrix.diagonal (fun j => (d j)⁻¹), ?_, ?_, ?_⟩
    · exact upperTri_mul (upperTri_mul (upperTri_diagonal d) hb') (upperTri_diagonal _)
    · rw [Matrix.det_mul, Matrix.det_mul, b'.2, mul_one, Matrix.det_diagonal, Matrix.det_diagonal,
        ← Finset.prod_mul_distrib]
      simp [hd_ne]
    · simp only [Matrix.SpecialLinearGroup.coe_mul, hg_eq, hginv, Matrix.mul_assoc]
  · rintro ⟨b', hb', _, heq⟩
    let c : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.diagonal (fun j => (d j)⁻¹) * b' * Matrix.diagonal d
    have hc_tri : UpperTri c :=
      upperTri_mul (upperTri_mul (upperTri_diagonal _) hb') (upperTri_diagonal d)
    have hconj : g.1 * c * g⁻¹.1 = b.1 := by
      rw [hg_eq, hginv]
      simp only [c, Matrix.mul_assoc]
      have h1 : Matrix.diagonal d * (Matrix.diagonal (fun j => (d j)⁻¹) *
          (b' * (Matrix.diagonal d * (Matrix.diagonal (fun j => (d j)⁻¹) * permMat w⁻¹)))) =
          b' * permMat w⁻¹ := by
        rw [← Matrix.mul_assoc (Matrix.diagonal d), Matrix.diagonal_mul_diagonal]
        have hd1 : Matrix.diagonal (fun i => d i * (d i)⁻¹) = 1 := by
          ext i j; by_cases hij : i = j <;> simp [hij, hd_ne, Matrix.one_apply]
        rw [hd1, Matrix.one_mul]
        congr 1
        rw [← Matrix.mul_assoc (Matrix.diagonal d), Matrix.diagonal_mul_diagonal, hd1,
          Matrix.one_mul]
      rw [h1, ← Matrix.mul_assoc]
      exact heq
    have hc_det : c.det = 1 := by
      have h := congrArg Matrix.det hconj
      rw [Matrix.det_mul, Matrix.det_mul, g.2, g⁻¹.2, one_mul, mul_one, b.2] at h
      exact h
    refine ⟨⟨c, hc_det⟩, hc_tri, ?_⟩
    exact Subtype.ext hconj

private def colIdx {n : ℕ} (j : Fin n) (c : Fin (j.val + 1)) : Fin n :=
  ⟨c.val, by omega⟩

private def rowIdx {n : ℕ} (j a : Fin n) (r : Fin (j.val + 1)) : Fin n :=
  if h : r.val < j.val then ⟨r.val, by omega⟩ else a

private noncomputable def prinMinor {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) : ℂ :=
  (A.submatrix (colIdx j) (colIdx j)).det

private noncomputable def extMinor {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (j a : Fin n) : ℂ :=
  (A.submatrix (rowIdx j a) (colIdx j)).det

private lemma submatrix_mul_upperTri {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    (hB : UpperTri B) (j : Fin n) (ρ : Fin (j.val + 1) → Fin n) :
    (A * B).submatrix ρ (colIdx j) =
      A.submatrix ρ (colIdx j) * B.submatrix (colIdx j) (colIdx j) := by
  ext r c
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  have hzero : ∀ k : Fin n, k ∉ Finset.image (colIdx j) Finset.univ →
      A (ρ r) k * B k (colIdx j c) = 0 := by
    intro k hk
    have hgt : colIdx j c < k := by
      by_contra hle
      have hkv : k.val < j.val + 1 := by
        have := not_lt.mp hle
        change k.val ≤ c.val at this
        omega
      exact hk (Finset.mem_image.mpr ⟨⟨k.val, hkv⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    rw [hB k (colIdx j c) hgt, mul_zero]
  rw [← Finset.sum_subset (Finset.subset_univ _) (fun k _ hk => hzero k hk)]
  rw [Finset.sum_image]
  intro k₁ _ k₂ _ h
  exact Fin.ext (by
    have := congrArg (Fin.val : Fin n → ℕ) h
    exact this)

private lemma upperTri_submatrix_colIdx {n : ℕ} {B : Matrix (Fin n) (Fin n) ℂ}
    (hB : UpperTri B) (j : Fin n) :
    UpperTri (B.submatrix (colIdx j) (colIdx j)) :=
  fun r c hcr => hB (colIdx j r) (colIdx j c) hcr

private lemma prinMinor_mul_upperTri {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    (hB : UpperTri B) (j : Fin n) :
    prinMinor (A * B) j = prinMinor A j * ∏ r : Fin (j.val + 1), B (colIdx j r) (colIdx j r) := by
  unfold prinMinor
  rw [submatrix_mul_upperTri A B hB j (colIdx j), Matrix.det_mul,
    upperTri_det (upperTri_submatrix_colIdx hB j)]
  rfl

private lemma extMinor_mul_upperTri {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    (hB : UpperTri B) (j a : Fin n) :
    extMinor (A * B) j a =
      extMinor A j a * ∏ r : Fin (j.val + 1), B (colIdx j r) (colIdx j r) := by
  unfold extMinor
  rw [submatrix_mul_upperTri A B hB j (rowIdx j a), Matrix.det_mul,
    upperTri_det (upperTri_submatrix_colIdx hB j)]
  rfl

private lemma prinMinor_lowerUnitri {n : ℕ} {L : Matrix (Fin n) (Fin n) ℂ}
    (hL : LowerUnitri L) (j : Fin n) : prinMinor L j = 1 := by
  unfold prinMinor
  apply lowerUnitri_det
  exact ⟨fun r c hrc => hL.1 (colIdx j r) (colIdx j c) hrc, fun r => hL.2 (colIdx j r)⟩

private lemma extMinor_lowerUnitri {n : ℕ} {L : Matrix (Fin n) (Fin n) ℂ}
    (hL : LowerUnitri L) {j a : Fin n} (_hja : j < a) :
    extMinor L j a = L a j := by
  unfold extMinor
  have hlt : ∀ r c : Fin (j.val + 1), r < c → L (rowIdx j a r) (colIdx j c) = 0 := by
    intro r c hrc
    have hrj : r.val < j.val := by omega
    apply hL.1
    simp only [rowIdx, hrj, ↓reduceDIte, colIdx]
    exact hrc
  have hlt' : (L.submatrix (rowIdx j a) (colIdx j)).BlockTriangular OrderDual.toDual :=
    fun r c hrc => hlt r c hrc
  rw [Matrix.det_of_isLowerTriangular _ hlt']
  have hlast : (⟨j.val, Nat.lt_succ_self _⟩ : Fin (j.val + 1)) ∈ Finset.univ := Finset.mem_univ _
  rw [Finset.prod_eq_single ⟨j.val, Nat.lt_succ_self _⟩]
  · simp [rowIdx, colIdx]
  · intro r _ hr
    have hrj : r.val < j.val := by
      have : r.val ≠ j.val := fun h => hr (Fin.ext h)
      omega
    simp [rowIdx, hrj, colIdx, hL.2]
  · intro h; exact (h hlast).elim

private lemma extMinor_lowerUnitri_mul_upperTri {n : ℕ} {L U : Matrix (Fin n) (Fin n) ℂ}
    (hL : LowerUnitri L) (hU : UpperTri U) {j a : Fin n} (hja : j < a) :
    extMinor (L * U) j a = L a j * prinMinor (L * U) j := by
  rw [extMinor_mul_upperTri L U hU j a, prinMinor_mul_upperTri L U hU j,
    extMinor_lowerUnitri hL hja, prinMinor_lowerUnitri hL j, one_mul]

private lemma prinMinor_lowerUnitri_mul_upperTri_ne_zero {n : ℕ}
    {L U : Matrix (Fin n) (Fin n) ℂ} (hL : LowerUnitri L) (hU : UpperTri U)
    (hdU : U.det ≠ 0) (j : Fin n) :
    prinMinor (L * U) j ≠ 0 := by
  rw [prinMinor_mul_upperTri L U hU j, prinMinor_lowerUnitri hL j, one_mul]
  exact Finset.prod_ne_zero_iff.mpr fun r _ => upperTri_diag_ne_zero hU hdU (colIdx j r)

private lemma upperTri_of_conj_lowerUnitri {n : ℕ} (y : Equiv.Perm (Fin n))
    {L : Matrix (Fin n) (Fin n) ℂ} (hL : LowerUnitri L)
    (hzero : ∀ j a : Fin n, j < a → y j < y a → L a j = 0) :
    UpperTri (permMat y * L * permMat y⁻¹) ∧ (permMat y * L * permMat y⁻¹).det = 1 := by
  constructor
  · intro r s hsr
    rw [Matrix.mul_assoc, permMat_mul_apply, mul_permMat_apply]
    change L (y.symm r) (y.symm s) = 0
    have hys : y (y.symm s) < y (y.symm r) := by simpa using hsr
    rcases lt_trichotomy (y.symm r) (y.symm s) with hlt | heq | hgt
    · exact hL.1 _ _ hlt
    · exfalso; rw [heq] at hys; exact lt_irrefl _ hys
    · exact hzero _ _ hgt hys
  · rw [Matrix.det_mul, Matrix.det_mul, lowerUnitri_det hL, mul_one,
      permMat_det, permMat_det, Equiv.Perm.sign_inv]
    rcases Int.units_eq_one_or (Equiv.Perm.sign y) with h | h <;> simp [h]

/-! ### Section 3: Bruhat decomposition, canonical representatives, and LU factorization -/

private lemma gl_bruhat_decomp : ∀ {n : ℕ} (g : Matrix (Fin n) (Fin n) ℂ), g.det ≠ 0 →
    ∃ (u : Equiv.Perm (Fin n)) (b₁ b₂ : Matrix (Fin n) (Fin n) ℂ),
      UpperTri b₁ ∧ b₁.det ≠ 0 ∧ UpperTri b₂ ∧ b₂.det ≠ 0 ∧
        g = b₁ * permMat u * b₂
  | 0, g, _ => by
    refine ⟨1, 1, 1, upperTri_one, by simp, upperTri_one, by simp, ?_⟩
    ext i; exact Fin.elim0 i
  | n + 1, g, hg => by
    open Classical in
    have hrow_ne : ∃ j : Fin (n + 1), g (Fin.last n) j ≠ 0 := by
      by_contra h
      have h0 : ∀ j, g (Fin.last n) j = 0 := fun j => by_contra fun hj => h ⟨j, hj⟩
      exact hg (Matrix.det_eq_zero_of_row_eq_zero (Fin.last n) h0)
    let S_nz : Finset (Fin (n + 1)) := Finset.univ.filter fun j => g (Fin.last n) j ≠ 0
    have hS_ne : S_nz.Nonempty := by
      rcases hrow_ne with ⟨j, hj⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    let j0 : Fin (n + 1) := S_nz.min' hS_ne
    have hj0_ne : g (Fin.last n) j0 ≠ 0 :=
      (Finset.mem_filter.mp (Finset.min'_mem S_nz hS_ne)).2
    have hj0_min : ∀ j : Fin (n + 1), j < j0 → g (Fin.last n) j = 0 := by
      intro j hj
      by_contra hne
      have hmem : j ∈ Finset.univ.filter fun j => g (Fin.last n) j ≠ 0 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
      exact not_le_of_gt hj (Finset.min'_le _ j hmem)
    let p : ℂ := g (Fin.last n) j0
    -- R clears row (last n) to the right of j0 (upper unitriangular)
    let R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun i j =>
      if i = j then 1 else if i = j0 ∧ j0 < j then -g (Fin.last n) j / p else 0
    have hR_tri : UpperTri R := by
      intro i j hij
      have hne : i ≠ j := ne_of_gt hij
      simp only [R, hne, ↓reduceIte]
      split_ifs with h
      · exfalso; exact lt_asymm hij (h.1 ▸ h.2)
      · rfl
    have hR_det : R.det = 1 := by
      rw [upperTri_det hR_tri]
      simp [R]
    let g1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := g * R
    have hg1_row : ∀ j, g1 (Fin.last n) j = if j = j0 then p else 0 := by
      intro j
      change (g * R) (Fin.last n) j = _
      rw [Matrix.mul_apply]
      rcases lt_trichotomy j j0 with hlt | rfl | hgt
      · rw [if_neg (ne_of_lt hlt)]
        refine Finset.sum_eq_zero fun k _ => ?_
        have hnot : ¬ (k = j0 ∧ j0 < j) := fun h => lt_asymm hlt h.2
        by_cases hkj : k = j
        · subst hkj; simp [R, hj0_min k hlt]
        · simp [R, hkj, hnot]
      · rw [if_pos rfl, Finset.sum_eq_single j0]
        · simp [R, p]
        · intro k _ hk; simp [R, hk]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [if_neg (ne_of_gt hgt), Finset.sum_eq_add j j0 (ne_of_gt hgt)]
        · simp only [R, ↓reduceIte, ne_of_lt hgt, hgt, and_self, mul_one]
          change g (Fin.last n) j + p * (-g (Fin.last n) j / p) = 0
          have hp : p ≠ 0 := hj0_ne
          field_simp [hp]
          ring
        · intro k _ hk2; simp [R, hk2]
        · intro h; exact (h (Finset.mem_univ _)).elim
        · intro h; exact (h (Finset.mem_univ _)).elim
    -- L clears col j0 above row (last n) and scales row (last n) by p⁻¹ (upper triangular)
    let L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun i k =>
      if i = Fin.last n then (if k = Fin.last n then p⁻¹ else 0)
      else if i = k then 1
      else if k = Fin.last n then -g1 i j0 / p else 0
    have hL_tri : UpperTri L := by
      intro i k hki
      simp only [L]
      split_ifs with h1 h2 h3 h4
      · exfalso; exact ne_of_lt hki (h2.trans h1.symm)
      · rfl
      · exfalso; exact ne_of_gt hki h3
      · exfalso; subst h4; exact not_lt_of_ge (Fin.le_last i) hki
      · rfl
    have hL_det : L.det ≠ 0 := by
      rw [upperTri_det hL_tri]
      refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
      by_cases hi : i = Fin.last n
      · subst hi; simp only [L, ↓reduceIte]; exact inv_ne_zero hj0_ne
      · simp [L, hi]
    let g2 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := L * g1
    have hg2_row : ∀ j, g2 (Fin.last n) j = if j = j0 then 1 else 0 := by
      intro j
      change (L * g1) (Fin.last n) j = _
      rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last n)]
      · simp only [L, ↓reduceIte, hg1_row]
        have hp : p ≠ 0 := hj0_ne
        split_ifs <;> simp [hp]
      · intro k _ hk; simp [L, hk]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hg2_col : ∀ i, g2 i j0 = if i = Fin.last n then 1 else 0 := by
      intro i
      by_cases hi : i = Fin.last n
      · subst hi; simp [hg2_row]
      · rw [if_neg hi]
        change (L * g1) i j0 = 0
        rw [Matrix.mul_apply, Finset.sum_eq_add i (Fin.last n) hi]
        · simp only [L, hi, ↓reduceIte, one_mul, hg1_row]
          have hp : p ≠ 0 := hj0_ne
          field_simp [hp]
          ring
        · intro k _ hk; simp [L, hi, Ne.symm hk.1, hk.2]
        · intro h; exact (h (Finset.mem_univ _)).elim
        · intro h; exact (h (Finset.mem_univ _)).elim
    have hg2_det : g2.det ≠ 0 := by
      simp only [g2, g1, Matrix.det_mul, hR_det, mul_one]
      exact mul_ne_zero hL_det hg
    let gsub : Matrix (Fin n) (Fin n) ℂ := g2.submatrix Fin.castSucc j0.succAbove
    have hgsub_det : gsub.det ≠ 0 := by
      rw [Matrix.det_succ_row g2 (Fin.last n)] at hg2_det
      rw [Finset.sum_eq_single j0] at hg2_det
      · simp only [hg2_row, ↓reduceIte, mul_one] at hg2_det
        have hsub : g2.submatrix (Fin.last n).succAbove j0.succAbove = gsub := by
          ext i j; simp [gsub, Fin.succAbove_last]
        rw [hsub] at hg2_det
        exact right_ne_zero_of_mul hg2_det
      · intro j _ hj; simp [hg2_row, hj]
      · intro h; exact (h (Finset.mem_univ _)).elim
    obtain ⟨u', b1', b2', hb1', hdb1', hb2', hdb2', heq'⟩ := gl_bruhat_decomp gsub hgsub_det
    -- Clean bijection Option (Fin n) ≃ Fin (n + 1) sending none ↦ j0, some k ↦ j0.succAbove k
    let eCol : Option (Fin n) ≃ Fin (n + 1) :=
      { toFun := fun o => o.elim j0 j0.succAbove
        invFun := fun j =>
          if h : j = j0 then none
          else if hlt : j.val < j0.val then some ⟨j.val, by omega⟩
          else some ⟨j.val - 1, by have : j.val ≠ j0.val := fun e => h (Fin.ext e); omega⟩
        left_inv := fun o => by
          cases o with
          | none => simp
          | some k =>
            have hne : j0.succAbove k ≠ j0 := Fin.succAbove_ne j0 k
            dsimp only [Option.elim_some]
            rw [dif_neg hne]
            by_cases hlt : k.castSucc < j0
            · have hval : (j0.succAbove k).val = k.val := by
                rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; rfl
              have hv : (j0.succAbove k).val < j0.val := by rw [hval]; exact hlt
              rw [dif_pos hv]
              exact congrArg some (Fin.ext hval)
            · have hge : j0 ≤ k.castSucc := le_of_not_gt hlt
              have hval : (j0.succAbove k).val = k.val + 1 := by
                rw [Fin.succAbove_of_le_castSucc _ _ hge]; rfl
              have hv : ¬ ((j0.succAbove k).val < j0.val) := by
                rw [hval]; have : j0.val ≤ k.val := hge; omega
              rw [dif_neg hv]
              exact congrArg some (Fin.ext (by dsimp only; omega))
        right_inv := fun j => by
          by_cases h : j = j0
          · subst h; simp
          · simp only [h, ↓reduceDIte]
            by_cases hlt : j.val < j0.val
            · simp only [hlt, ↓reduceDIte, Option.elim_some]
              have hk : (⟨j.val, by omega⟩ : Fin n).castSucc < j0 := hlt
              rw [Fin.succAbove_of_castSucc_lt _ _ hk]
              exact Fin.ext rfl
            · simp only [hlt, ↓reduceDIte, Option.elim_some]
              have hne : j.val ≠ j0.val := fun e => h (Fin.ext e)
              have hk : j0 ≤ (⟨j.val - 1, by omega⟩ : Fin n).castSucc := by
                show j0.val ≤ j.val - 1; omega
              rw [Fin.succAbove_of_le_castSucc _ _ hk]
              apply Fin.ext; simp; omega }
    let eRow : Option (Fin n) ≃ Fin (n + 1) :=
      { toFun := fun o => o.elim (Fin.last n) Fin.castSucc
        invFun := fun i => if h : i.val < n then some ⟨i.val, h⟩ else none
        left_inv := fun o => by
          cases o with
          | none => simp [Fin.last]
          | some k => simp [k.isLt]
        right_inv := fun i => by
          by_cases h : i.val < n
          · simp [h]
          · simp only [h, ↓reduceDIte, Option.elim_none]
            apply Fin.ext; simp [Fin.last]; omega }
    let u : Equiv.Perm (Fin (n + 1)) :=
      eCol.symm.trans ((Equiv.optionCongr u').trans eRow)
    let b1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun i k =>
      match eRow.symm i, eRow.symm k with
      | none, none => 1
      | some i', some k' => b1' i' k'
      | _, _ => 0
    let b2 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun k j =>
      match eCol.symm k, eCol.symm j with
      | none, none => 1
      | some k', some j' => b2' k' j'
      | _, _ => 0
    have heRow_mono : ∀ a b : Fin n, a < b → eRow (some a) < eRow (some b) :=
      fun _ _ h => h
    have heCol_mono : ∀ a b : Fin n, a < b → eCol (some a) < eCol (some b) :=
      fun _ _ h => Fin.succAbove_lt_succAbove_iff.mpr h
    have hb1_tri : UpperTri b1 := by
      intro i k hki
      simp only [b1]
      generalize hi : eRow.symm i = oi
      generalize hk : eRow.symm k = ok
      cases oi with
      | none =>
        cases ok with
        | none =>
          exfalso; have := eRow.symm.injective (hi.trans hk.symm); exact ne_of_gt hki this
        | some _ => rfl
      | some i' =>
        cases ok with
        | none => rfl
        | some k' =>
          apply hb1'
          by_contra hle
          have hi_eq : i = eRow (some i') := (eRow.symm_apply_eq.mp hi)
          have hk_eq : k = eRow (some k') := (eRow.symm_apply_eq.mp hk)
          rcases eq_or_lt_of_le (le_of_not_gt hle) with rfl | hlt
          · exact ne_of_gt hki (hi_eq.trans hk_eq.symm)
          · exact lt_asymm hki (hi_eq ▸ hk_eq ▸ heRow_mono _ _ hlt)
    have hb2_tri : UpperTri b2 := by
      intro k j hjk
      simp only [b2]
      generalize hk : eCol.symm k = ok
      generalize hj : eCol.symm j = oj
      cases ok with
      | none =>
        cases oj with
        | none =>
          exfalso; have := eCol.symm.injective (hk.trans hj.symm); exact ne_of_gt hjk this
        | some _ => rfl
      | some k' =>
        cases oj with
        | none => rfl
        | some j' =>
          apply hb2'
          by_contra hle
          have hk_eq : k = eCol (some k') := (eCol.symm_apply_eq.mp hk)
          have hj_eq : j = eCol (some j') := (eCol.symm_apply_eq.mp hj)
          rcases eq_or_lt_of_le (le_of_not_gt hle) with rfl | hlt
          · exact ne_of_gt hjk (hk_eq.trans hj_eq.symm)
          · exact lt_asymm hjk (hk_eq ▸ hj_eq ▸ heCol_mono _ _ hlt)
    have hb1_det : b1.det ≠ 0 := by
      rw [upperTri_det hb1_tri]
      refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
      simp only [b1]
      cases h : eRow.symm i with
      | none => exact one_ne_zero
      | some i' => exact upperTri_diag_ne_zero hb1' hdb1' i'
    have hb2_det : b2.det ≠ 0 := by
      rw [upperTri_det hb2_tri]
      refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
      simp only [b2]
      cases h : eCol.symm j with
      | none => exact one_ne_zero
      | some j' => exact upperTri_diag_ne_zero hb2' hdb2' j'
    have hg2_eq : g2 = b1 * permMat u * b2 := by
      ext i j
      rw [Matrix.mul_apply]
      rw [← Equiv.sum_comp eCol]
      have hterm : ∀ o : Option (Fin n),
          (b1 * permMat u) i (eCol o) * b2 (eCol o) j =
            b1 i (eRow (o.map u')) * b2 (eCol o) j := by
        intro o
        rw [mul_permMat_apply]
        congr 2
        simp [u]
      simp_rw [hterm]
      rw [Fintype.sum_option]
      generalize hi : eRow.symm i = oi
      generalize hj : eCol.symm j = oj
      have hi_eq : i = eRow oi := eRow.symm_apply_eq.mp hi
      have hj_eq : j = eCol oj := eCol.symm_apply_eq.mp hj
      subst hi_eq; subst hj_eq
      cases oi with
      | none =>
        cases oj with
        | none =>
          have hsum0 : ∑ k : Fin n, b1 (eRow none) (eRow (Option.map u' (some k))) *
              b2 (eCol (some k)) (eCol none) = 0 :=
            Finset.sum_eq_zero fun k _ => by simp [b1]
          rw [hsum0, add_zero]
          simpa [b1, b2, eRow, eCol] using hg2_row j0
        | some j' =>
          have h0 : b1 (eRow none) (eRow none) * b2 (eCol none) (eCol (some j')) = 0 := by
            simp [b2]
          have hsum0 : ∑ k : Fin n, b1 (eRow none) (eRow (some (u' k))) *
              b2 (eCol (some k)) (eCol (some j')) = 0 :=
            Finset.sum_eq_zero fun k _ => by simp [b1]
          rw [Option.map_none, h0, zero_add]
          simp only [Option.map_some, hsum0]
          simpa [eRow, eCol, Fin.succAbove_ne] using hg2_row (j0.succAbove j')
      | some i' =>
        cases oj with
        | none =>
          have h0 : b1 (eRow (some i')) (eRow none) * b2 (eCol none) (eCol none) = 0 := by
            simp [b1]
          have hsum0 : ∑ k : Fin n, b1 (eRow (some i')) (eRow (some (u' k))) *
              b2 (eCol (some k)) (eCol none) = 0 :=
            Finset.sum_eq_zero fun k _ => by simp [b2]
          rw [Option.map_none, h0, zero_add]
          simp only [Option.map_some, hsum0]
          simpa [eRow, eCol, Fin.castSucc_ne_last] using hg2_col i'.castSucc
        | some j' =>
          have h0 : b1 (eRow (some i')) (eRow none) * b2 (eCol none) (eCol (some j')) = 0 := by
            simp [b1]
          rw [Option.map_none, h0, zero_add]
          have hsub_eq := congrFun (congrFun heq' i') j'
          simp only [gsub, Matrix.submatrix_apply] at hsub_eq
          rw [Matrix.mul_apply] at hsub_eq
          simp_rw [mul_permMat_apply] at hsub_eq
          have hterm_eq : ∀ x : Fin n,
              b1 (eRow (some i')) (eRow (Option.map u' (some x))) *
                b2 (eCol (some x)) (eCol (some j')) =
              b1' i' (u' x) * b2' x j' := fun x => by
            dsimp only [b1, b2, Option.map_some]
            rw [eRow.symm_apply_apply, eRow.symm_apply_apply,
              eCol.symm_apply_apply, eCol.symm_apply_apply]
          simp_rw [hterm_eq]
          exact hsub_eq
    obtain ⟨hLi, hLdi⟩ := upperTri_inv hL_tri hL_det
    obtain ⟨hRi, hRdi⟩ := upperTri_inv hR_tri (by rw [hR_det]; exact one_ne_zero)
    have hL_unit : IsUnit L.det := isUnit_iff_ne_zero.mpr hL_det
    have hR_unit : IsUnit R.det := isUnit_iff_ne_zero.mpr (by rw [hR_det]; exact one_ne_zero)
    refine ⟨u, L⁻¹ * b1, b2 * R⁻¹, upperTri_mul hLi hb1_tri,
      by rw [Matrix.det_mul]; exact mul_ne_zero hLdi hb1_det,
      upperTri_mul hb2_tri hRi,
      by rw [Matrix.det_mul]; exact mul_ne_zero hb2_det hRdi, ?_⟩
    have h1 : L⁻¹ * g2 * R⁻¹ = g := by
      simp only [g2, g1]
      rw [← Matrix.mul_assoc L⁻¹ L, Matrix.nonsing_inv_mul _ hL_unit, Matrix.one_mul,
        Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hR_unit, Matrix.mul_one]
    calc
      g = L⁻¹ * g2 * R⁻¹ := h1.symm
      _ = L⁻¹ * (b1 * permMat u * b2) * R⁻¹ := by rw [hg2_eq]
      _ = L⁻¹ * b1 * permMat u * (b2 * R⁻¹) := by simp [Matrix.mul_assoc]

private lemma bruhat_canonical_rep {n : ℕ} (u : Equiv.Perm (Fin n))
    {b₁ : Matrix (Fin n) (Fin n) ℂ} (hb₁ : UpperTri b₁) (hd₁ : b₁.det ≠ 0) :
    ∃ (L b₂ : Matrix (Fin n) (Fin n) ℂ),
      LowerUnitri L ∧ (∀ j a : Fin n, j < a → u j < u a → L a j = 0) ∧
      UpperTri b₂ ∧ b₂.det ≠ 0 ∧ b₁ * permMat u = permMat u * L * b₂ := by
  have hstep : ∀ m : ℕ, m ≤ n →
      ∃ R : Matrix (Fin n) (Fin n) ℂ, UpperTri R ∧ R.det ≠ 0 ∧
        let A := b₁ * permMat u * R
        (∀ i j : Fin n, u j < i → A i j = 0) ∧
        (∀ j : Fin n, A (u j) j ≠ 0) ∧
        (∀ i j : Fin n, n - m ≤ i.val → i < u j → u.symm i < j → A i j = 0) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨1, upperTri_one, by simp, ?_, ?_, ?_⟩
      · intro i j hij; rw [Matrix.mul_one, mul_permMat_apply]; exact hb₁ i (u j) hij
      · intro j; rw [Matrix.mul_one, mul_permMat_apply]; exact upperTri_diag_ne_zero hb₁ hd₁ (u j)
      · intro i _ hi; omega
    | succ m ih =>
      intro hmn
      obtain ⟨R, hR_tri, hR_det, hbelow, hpiv, hclr⟩ := ih (by omega)
      let A := b₁ * permMat u * R
      let i0 : Fin n := ⟨n - (m + 1), by omega⟩
      let k0 : Fin n := u.symm i0
      have huk0 : u k0 = i0 := Equiv.apply_symm_apply u i0
      have hpiv0 : A i0 k0 ≠ 0 := by rw [← huk0]; exact hpiv k0
      let E : Matrix (Fin n) (Fin n) ℂ := fun r c =>
        if r = c then 1
        else if r = k0 ∧ k0 < c ∧ i0 < u c then -A i0 c / A i0 k0
        else 0
      have hE_tri : UpperTri E := by
        intro r c hcr
        have hne : r ≠ c := ne_of_gt hcr
        simp only [E, hne, ↓reduceIte]
        split_ifs with h
        · exfalso; exact lt_asymm hcr (h.1 ▸ h.2.1)
        · rfl
      have hE_det : E.det = 1 := by
        rw [upperTri_det hE_tri]; simp [E]
      have hAE : ∀ i j : Fin n, (A * E) i j =
          if k0 < j ∧ i0 < u j then A i j + A i k0 * (-A i0 j / A i0 k0) else A i j := by
        intro i j
        rw [Matrix.mul_apply]
        by_cases hcond : k0 < j ∧ i0 < u j
        · rw [if_pos hcond, Finset.sum_eq_add j k0 (ne_of_gt hcond.1)]
          · simp [E, ne_of_lt hcond.1, hcond]
          · intro r _ hr2; simp [E, hr2]
          · intro h; exact (h (Finset.mem_univ _)).elim
          · intro h; exact (h (Finset.mem_univ _)).elim
        · rw [if_neg hcond, Finset.sum_eq_single j]
          · simp [E]
          · intro r _ hr
            have hnot : ¬ (r = k0 ∧ k0 < j ∧ i0 < u j) := fun h => hcond h.2
            simp [E, hr, hnot]
          · intro h; exact (h (Finset.mem_univ _)).elim
      refine ⟨R * E, upperTri_mul hR_tri hE_tri,
        by rw [Matrix.det_mul, hE_det, mul_one]; exact hR_det, ?_, ?_, ?_⟩
      · intro i j hij
        show (b₁ * permMat u * (R * E)) i j = 0
        rw [← Matrix.mul_assoc]
        change (A * E) i j = 0
        rw [hAE]
        split_ifs with hc
        · have hi_gt : u k0 < i := by rw [huk0]; exact lt_trans hc.2 hij
          have h1 : A i j = 0 := hbelow i j hij
          have h2 : A i k0 = 0 := hbelow i k0 hi_gt
          rw [h1, h2, zero_mul, add_zero]
        · exact hbelow i j hij
      · intro j
        show (b₁ * permMat u * (R * E)) (u j) j ≠ 0
        rw [← Matrix.mul_assoc]
        change (A * E) (u j) j ≠ 0
        rw [hAE]
        split_ifs with hc
        · have hi_gt : u k0 < u j := by rw [huk0]; exact hc.2
          have h2 : A (u j) k0 = 0 := hbelow (u j) k0 hi_gt
          rw [h2, zero_mul, add_zero]
          exact hpiv j
        · exact hpiv j
      · intro i j hi hij hkj
        show (b₁ * permMat u * (R * E)) i j = 0
        rw [← Matrix.mul_assoc]
        change (A * E) i j = 0
        rw [hAE]
        by_cases hi0 : i = i0
        · subst hi0
          have hc : k0 < j ∧ i0 < u j := ⟨hkj, hij⟩
          rw [if_pos hc]
          field_simp [hpiv0]
          ring
        · have hi_ge : n - m ≤ i.val := by
            have : i.val ≠ n - (m + 1) := fun e => hi0 (Fin.ext e)
            omega
          have hi_gt : u k0 < i := by
            rw [huk0]
            show n - (m + 1) < i.val
            omega
          split_ifs with hc
          · have h1 : A i j = 0 := hclr i j hi_ge hij hkj
            have h2 : A i k0 = 0 := hbelow i k0 hi_gt
            rw [h1, h2, zero_mul, add_zero]
          · exact hclr i j hi_ge hij hkj
  obtain ⟨R, hR_tri, hR_det, hbelow, hpiv, hclr⟩ := hstep n le_rfl
  let A := b₁ * permMat u * R
  let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun j => (A (u j) j)⁻¹
  have hD_tri : UpperTri D := upperTri_diagonal _
  have hD_det : D.det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => inv_ne_zero (hpiv j)
  let M : Matrix (Fin n) (Fin n) ℂ := A * D
  let L : Matrix (Fin n) (Fin n) ℂ := permMat u⁻¹ * M
  have hL_uni : LowerUnitri L := by
    constructor
    · intro a j haj
      show (permMat u⁻¹ * (A * D)) a j = 0
      rw [permMat_mul_apply, show u⁻¹.symm a = u a from rfl, Matrix.mul_diagonal]
      rcases lt_trichotomy (u a) (u j) with hlt | heq | hgt
      · have hkj : u.symm (u a) < j := by simpa using haj
        have h1 : A (u a) j = 0 := hclr (u a) j (by omega) hlt hkj
        rw [h1, zero_mul]
      · exfalso; exact ne_of_lt haj (u.injective heq)
      · have h1 : A (u a) j = 0 := hbelow (u a) j hgt
        rw [h1, zero_mul]
    · intro j
      simp only [L, permMat_mul_apply, Equiv.Perm.inv_def, Equiv.symm_symm, M,
        Matrix.mul_diagonal, D]
      exact mul_inv_cancel₀ (hpiv j)
  have hL_zero : ∀ j a : Fin n, j < a → u j < u a → L a j = 0 := by
    intro j a _ hu
    have h1 : A (u a) j = 0 := hbelow (u a) j hu
    show (permMat u⁻¹ * (A * D)) a j = 0
    rw [permMat_mul_apply, show u⁻¹.symm a = u a from rfl, Matrix.mul_diagonal, h1, zero_mul]
  let RD := R * D
  have hRD_tri : UpperTri RD := upperTri_mul hR_tri hD_tri
  have hRD_det : RD.det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hR_det hD_det
  obtain ⟨hRDi, hRDdi⟩ := upperTri_inv hRD_tri hRD_det
  refine ⟨L, RD⁻¹, hL_uni, hL_zero, hRDi, hRDdi, ?_⟩
  have hRD_unit : IsUnit RD.det := isUnit_iff_ne_zero.mpr hRD_det
  calc
    b₁ * permMat u = b₁ * permMat u * (RD * RD⁻¹) := by
      rw [Matrix.mul_nonsing_inv _ hRD_unit, Matrix.mul_one]
    _ = M * RD⁻¹ := by simp [M, A, RD, Matrix.mul_assoc]
    _ = permMat u * (permMat u⁻¹ * M) * RD⁻¹ := by
      rw [← Matrix.mul_assoc (permMat u), permMat_mul_inv, Matrix.one_mul]
    _ = permMat u * L * RD⁻¹ := rfl

private lemma lowerUnitri_inv {n : ℕ} {L : Matrix (Fin n) (Fin n) ℂ}
    (hL : LowerUnitri L) : LowerUnitri L⁻¹ := by
  have hunit : IsUnit L.det := by rw [lowerUnitri_det hL]; exact isUnit_one
  have hT_tri : UpperTri Lᵀ := fun i j hij => hL.1 j i hij
  have hT_det : Lᵀ.det ≠ 0 := by rw [Matrix.det_transpose, lowerUnitri_det hL]; exact one_ne_zero
  obtain ⟨hTi, _⟩ := upperTri_inv hT_tri hT_det
  have hinv_T : L⁻¹ᵀ = Lᵀ⁻¹ := Matrix.transpose_nonsing_inv L
  constructor
  · intro i j hij
    have := hTi j i hij
    rwa [← hinv_T, Matrix.transpose_apply] at this
  · intro i
    have hm := congrFun (congrFun (Matrix.nonsing_inv_mul L hunit) i) i
    rw [Matrix.one_apply_eq, Matrix.mul_apply] at hm
    rw [Finset.sum_eq_single i] at hm
    · rwa [hL.2 i, mul_one] at hm
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with hlt | hgt
      · rw [hL.1 k i hlt, mul_zero]
      · have h0 : L⁻¹ i k = 0 := by
          have := hTi k i hgt
          rwa [← hinv_T, Matrix.transpose_apply] at this
        rw [h0, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim

private lemma lu_decomp_of_prinMinor : ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ),
    (∀ j : Fin n, prinMinor A j ≠ 0) →
    ∃ (L U : Matrix (Fin n) (Fin n) ℂ), LowerUnitri L ∧ UpperTri U ∧ U.det ≠ 0 ∧ A = L * U
  | 0, A, _ => by
    refine ⟨1, 1, ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩, upperTri_one, by simp, ?_⟩
    ext i; exact Fin.elim0 i
  | n + 1, A, hpm => by
    let A0 : Matrix (Fin n) (Fin n) ℂ := A.submatrix Fin.castSucc Fin.castSucc
    have hpm0 : ∀ j : Fin n, prinMinor A0 j ≠ 0 := fun j => by
      have heq : prinMinor A0 j = prinMinor A j.castSucc := by
        unfold prinMinor A0; congr 1
      rw [heq]; exact hpm j.castSucc
    obtain ⟨L0, U0, hL0, hU0, hdU0, hA0⟩ := lu_decomp_of_prinMinor A0 hpm0
    have hdL0 : L0.det = 1 := lowerUnitri_det hL0
    have hL0u : IsUnit L0.det := by rw [hdL0]; exact isUnit_one
    have hU0u : IsUnit U0.det := isUnit_iff_ne_zero.mpr hdU0
    let v : Fin n → ℂ := fun i => A i.castSucc (Fin.last n)
    let w : Fin n → ℂ := fun j => A (Fin.last n) j.castSucc
    let uVec : Fin n → ℂ := L0⁻¹.mulVec v
    let lVec : Fin n → ℂ := U0⁻¹.vecMul w
    let s : ℂ := A (Fin.last n) (Fin.last n) - dotProduct lVec uVec
    let L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun i j =>
      if hi : i.val < n then
        if hj : j.val < n then L0 ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else
        if hj : j.val < n then lVec ⟨j.val, hj⟩ else 1
    let U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun i j =>
      if hi : i.val < n then
        if hj : j.val < n then U0 ⟨i.val, hi⟩ ⟨j.val, hj⟩ else uVec ⟨i.val, hi⟩
      else
        if hj : j.val < n then 0 else s
    have hL_uni : LowerUnitri L := by
      constructor
      · intro i j hij
        simp only [L]
        split_ifs with hi hj hj
        · exact hL0.1 _ _ hij
        · rfl
        · exfalso; change i.val < j.val at hij; omega
        · exfalso; change i.val < j.val at hij; omega
      · intro i; simp only [L]; split_ifs with hi <;> [exact hL0.2 _; rfl]
    have hU_tri : UpperTri U := by
      intro i j hij
      simp only [U]
      split_ifs with hi hj hj
      · exact hU0 _ _ hij
      · exfalso; change j.val < i.val at hij; omega
      · rfl
      · exfalso; change j.val < i.val at hij; omega
    have hLU : A = L * U := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
      by_cases hi : i.val < n
      · have hi_eq : i = (⟨i.val, hi⟩ : Fin n).castSucc := Fin.ext rfl
        by_cases hj : j.val < n
        · have hj_eq : j = (⟨j.val, hj⟩ : Fin n).castSucc := Fin.ext rfl
          have h0 := congrFun (congrFun hA0 ⟨i.val, hi⟩) ⟨j.val, hj⟩
          simp only [A0, Matrix.submatrix_apply, Matrix.mul_apply] at h0
          rw [hi_eq, hj_eq, h0]
          simp [L, U, hi, hj, Fin.last]
        · have hj_eq : j = Fin.last n := Fin.ext (by simp [Fin.last]; omega)
          rw [hi_eq, hj_eq]
          simp only [L, U, Fin.val_castSucc, hi, Fin.val_last, lt_irrefl, ↓reduceDIte,
            zero_mul, add_zero, Fin.eta]
          have hv : L0.mulVec uVec = v := by
            simp only [uVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hL0u,
              Matrix.one_mulVec]
          have := congrFun hv ⟨i.val, hi⟩
          simpa [v, Matrix.mulVec, dotProduct] using this.symm
      · have hi_eq : i = Fin.last n := Fin.ext (by simp [Fin.last]; omega)
        by_cases hj : j.val < n
        · have hj_eq : j = (⟨j.val, hj⟩ : Fin n).castSucc := Fin.ext rfl
          rw [hi_eq, hj_eq]
          simp only [L, U, Fin.val_last, lt_irrefl, ↓reduceDIte, Fin.val_castSucc, hj,
            mul_zero, add_zero, Fin.eta]
          have hw : U0.vecMul lVec = w := by
            simp only [lVec, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hU0u,
              Matrix.vecMul_one]
          have := congrFun hw ⟨j.val, hj⟩
          simpa [w, Matrix.vecMul, dotProduct] using this.symm
        · have hj_eq : j = Fin.last n := Fin.ext (by simp [Fin.last]; omega)
          rw [hi_eq, hj_eq]
          simp [L, U, s, dotProduct, Fin.last]
    have hAdet : A.det ≠ 0 := by
      have heq : A.det = prinMinor A (Fin.last n) := by
        unfold prinMinor
        congr 1
      rw [heq]; exact hpm (Fin.last n)
    have hdU : U.det ≠ 0 := by
      intro h0
      apply hAdet
      rw [hLU, Matrix.det_mul, h0, mul_zero]
    exact ⟨L, U, hL_uni, hU_tri, hdU, hLU⟩

private lemma mem_gl_bruhat_iff_minors {n : ℕ} (y : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℂ) :
    (∃ b₁ b₂ : Matrix (Fin n) (Fin n) ℂ,
      UpperTri b₁ ∧ b₁.det ≠ 0 ∧ UpperTri b₂ ∧ b₂.det ≠ 0 ∧ A = b₁ * permMat y * b₂) ↔
    (∀ j : Fin n, prinMinor (permMat y⁻¹ * A) j ≠ 0) ∧
      (∀ j a : Fin n, j < a → y j < y a → extMinor (permMat y⁻¹ * A) j a = 0) := by
  constructor
  · rintro ⟨b₁, b₂, hb₁, hd₁, hb₂, hd₂, rfl⟩
    obtain ⟨L, b', hL, hLz, hb', hdb', heq⟩ := bruhat_canonical_rep y hb₁ hd₁
    have hM : permMat y⁻¹ * (b₁ * permMat y * b₂) = L * (b' * b₂) := by
      calc
        permMat y⁻¹ * (b₁ * permMat y * b₂)
          = permMat y⁻¹ * (permMat y * L * b' * b₂) := by rw [heq]
        _ = (permMat y⁻¹ * permMat y) * (L * (b' * b₂)) := by simp [Matrix.mul_assoc]
        _ = L * (b' * b₂) := by rw [permMat_inv_mul, Matrix.one_mul]
    rw [hM]
    have hU : UpperTri (b' * b₂) := upperTri_mul hb' hb₂
    have hdU : (b' * b₂).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hdb' hd₂
    refine ⟨fun j => prinMinor_lowerUnitri_mul_upperTri_ne_zero hL hU hdU j, ?_⟩
    intro j a hja hy
    rw [extMinor_lowerUnitri_mul_upperTri hL hU hja, hLz j a hja hy, zero_mul]
  · rintro ⟨hpm, hzm⟩
    obtain ⟨L, U, hL, hU, hdU, hLU⟩ := lu_decomp_of_prinMinor (permMat y⁻¹ * A) hpm
    have hLz : ∀ j a : Fin n, j < a → y j < y a → L a j = 0 := by
      intro j a hja hy
      have h0 := hzm j a hja hy
      rw [hLU, extMinor_lowerUnitri_mul_upperTri hL hU hja] at h0
      exact (mul_eq_zero.mp h0).resolve_right
        (prinMinor_lowerUnitri_mul_upperTri_ne_zero hL hU hdU j)
    obtain ⟨hb1, hdb1⟩ := upperTri_of_conj_lowerUnitri y hL hLz
    refine ⟨permMat y * L * permMat y⁻¹, U, hb1, by rw [hdb1]; exact one_ne_zero, hU, hdU, ?_⟩
    calc
      A = permMat y * (permMat y⁻¹ * A) := by
        rw [← Matrix.mul_assoc, permMat_mul_inv, Matrix.one_mul]
      _ = permMat y * (L * U) := by rw [hLU]
      _ = permMat y * L * permMat y⁻¹ * permMat y * U := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (permMat y⁻¹), permMat_inv_mul, Matrix.one_mul]

private def signDiag {n : ℕ} (u : Equiv.Perm (Fin n)) (j : Fin n) : ℂ :=
  if j.val = 0 then ((Equiv.Perm.sign u : ℤ) : ℂ) else 1

private lemma prod_signDiag {n : ℕ} (hn : 1 ≤ n) (u : Equiv.Perm (Fin n)) :
    ∏ j : Fin n, signDiag u j = ((Equiv.Perm.sign u : ℤ) : ℂ) := by
  let z0 : Fin n := ⟨0, hn⟩
  rw [Finset.prod_eq_single z0]
  · simp [signDiag, z0]
  · intro j _ hj
    have : j.val ≠ 0 := fun h => hj (Fin.ext h)
    simp [signDiag, this]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma signDiag_ne_zero {n : ℕ} (u : Equiv.Perm (Fin n)) (j : Fin n) :
    signDiag u j ≠ 0 := by
  simp only [signDiag]
  split_ifs
  · exact_mod_cast (Equiv.Perm.sign u).ne_zero
  · exact one_ne_zero

private lemma sign_sq_one {n : ℕ} (u : Equiv.Perm (Fin n)) :
    ((Equiv.Perm.sign u : ℤ) : ℂ) * ((Equiv.Perm.sign u : ℤ) : ℂ) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign u) with h | h <;> simp [h]

private lemma sl_bruhat_of_gl_bruhat {n : ℕ} (hn : 1 ≤ n) (u : Equiv.Perm (Fin n))
    (g : SL n) {b₁ b₂ : Matrix (Fin n) (Fin n) ℂ}
    (hb₁ : UpperTri b₁) (hd₁ : b₁.det ≠ 0) (hb₂ : UpperTri b₂) (_hd₂ : b₂.det ≠ 0)
    (heq : g.1 = b₁ * permMat u * b₂) :
    ∃ b₁' b₂' : SL n, b₁' ∈ borelSubgroup n ∧ b₂' ∈ borelSubgroup n ∧
      g = b₁' * ⟨permMat u * Matrix.diagonal (signDiag u), by
        rw [Matrix.det_mul, permMat_det, Matrix.det_diagonal, prod_signDiag hn,
          sign_sq_one]⟩ * b₂' := by
  let s1 : ℂ := b₁.det
  let D1 : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.diagonal fun j => if j.val = 0 then s1⁻¹ else 1
  let D1i : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.diagonal fun j => if j.val = 0 then s1 else 1
  let c1 : Matrix (Fin n) (Fin n) ℂ := b₁ * D1
  have hD1_det : D1.det = s1⁻¹ := by
    rw [Matrix.det_diagonal, Finset.prod_eq_single (⟨0, hn⟩ : Fin n)]
    · simp
    · intro j _ hj; have : j.val ≠ 0 := fun e => hj (Fin.ext e); simp [this]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hc1_tri : UpperTri c1 := upperTri_mul hb₁ (upperTri_diagonal _)
  have hc1_det : c1.det = 1 := by
    rw [Matrix.det_mul, hD1_det]; exact mul_inv_cancel₀ hd₁
  let Du : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (signDiag u)
  let c2 : Matrix (Fin n) (Fin n) ℂ :=
    Du * (permMat u⁻¹ * D1i * permMat u) * b₂
  have hconj_diag : permMat u⁻¹ * D1i * permMat u =
      Matrix.diagonal (fun j => if (u j).val = 0 then s1 else 1) := by
    ext i j
    rw [Matrix.mul_assoc, permMat_mul_apply, mul_permMat_apply]
    simp only [D1i, Equiv.Perm.inv_def, Equiv.symm_symm, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h; simp
    · have : u i ≠ u j := fun e => h (u.injective e)
      simp [h, this]
  have hc2_tri : UpperTri c2 := by
    refine upperTri_mul (upperTri_mul (upperTri_diagonal _) ?_) hb₂
    rw [hconj_diag]; exact upperTri_diagonal _
  have hD1_mul : D1 * D1i = 1 := by
    ext i j
    rw [Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst hij
      by_cases h0 : i.val = 0
      · simp [h0, s1, inv_mul_cancel₀ hd₁]
      · simp [h0]
    · simp [hij]
  have hDu_sq : Du * Du = 1 := by
    ext i j
    rw [Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst hij
      by_cases h0 : i.val = 0
      · simp [signDiag, h0, sign_sq_one]
      · simp [signDiag, h0]
    · simp [hij]
  have hprod : c1 * (permMat u * Du) * c2 = g.1 := by
    rw [heq]
    simp only [c1, c2, Matrix.mul_assoc]
    have hstep1 : Du * (Du * (permMat u⁻¹ * (D1i * (permMat u * b₂)))) =
        permMat u⁻¹ * (D1i * (permMat u * b₂)) := by
      rw [← Matrix.mul_assoc Du Du, hDu_sq, Matrix.one_mul]
    rw [hstep1]
    have hstep2 : permMat u * (permMat u⁻¹ * (D1i * (permMat u * b₂))) =
        D1i * (permMat u * b₂) := by
      rw [← Matrix.mul_assoc (permMat u), permMat_mul_inv, Matrix.one_mul]
    rw [hstep2]
    have hstep3 : D1 * (D1i * (permMat u * b₂)) = permMat u * b₂ := by
      rw [← Matrix.mul_assoc D1 D1i, hD1_mul, Matrix.one_mul]
    rw [hstep3]
  have hc2_det : c2.det = 1 := by
    have h := congrArg Matrix.det hprod
    rw [Matrix.det_mul, Matrix.det_mul, hc1_det, one_mul, Matrix.det_mul, permMat_det,
      Matrix.det_diagonal, prod_signDiag hn, sign_sq_one, one_mul, g.2] at h
    exact h
  exact ⟨⟨c1, hc1_det⟩, ⟨c2, hc2_det⟩, hc1_tri, hc2_tri, Subtype.ext hprod.symm⟩

private lemma mem_borelOrbit_perm_iff {n : ℕ} (hn : 1 ≤ n) (u : Equiv.Perm (Fin n))
    (g : SL n) :
    (QuotientGroup.mk g : Flag n) ∈
      borelOrbit (QuotientGroup.mk ⟨permMat u * Matrix.diagonal (signDiag u), by
        rw [Matrix.det_mul, permMat_det, Matrix.det_diagonal, prod_signDiag hn,
          sign_sq_one]⟩) ↔
      ∃ b₁ b₂ : Matrix (Fin n) (Fin n) ℂ,
        UpperTri b₁ ∧ b₁.det ≠ 0 ∧ UpperTri b₂ ∧ b₂.det ≠ 0 ∧
          g.1 = b₁ * permMat u * b₂ := by
  let pu : SL n := ⟨permMat u * Matrix.diagonal (signDiag u), by
    rw [Matrix.det_mul, permMat_det, Matrix.det_diagonal, prod_signDiag hn, sign_sq_one]⟩
  constructor
  · rintro ⟨b₁, hb₁, hmk⟩
    have hrel : (b₁ * pu)⁻¹ * g ∈ borelSubgroup n := QuotientGroup.eq.mp hmk
    let b₂ : SL n := (b₁ * pu)⁻¹ * g
    have hg_eq : g = b₁ * pu * b₂ := by dsimp only [b₂]; group
    refine ⟨b₁.1, Matrix.diagonal (signDiag u) * b₂.1, hb₁, by rw [b₁.2]; exact one_ne_zero,
      upperTri_mul (upperTri_diagonal _) hrel,
      by rw [Matrix.det_mul, Matrix.det_diagonal, prod_signDiag hn, b₂.2, mul_one]
         exact_mod_cast (Equiv.Perm.sign u).ne_zero, ?_⟩
    have hval := congrArg Subtype.val hg_eq
    change g.1 = (b₁.1 * (permMat u * Matrix.diagonal (signDiag u))) * b₂.1 at hval
    simpa only [Matrix.mul_assoc] using hval
  · rintro ⟨b₁, b₂, hb₁, hd₁, hb₂, hd₂, heq⟩
    obtain ⟨b₁', b₂', hb₁', hb₂', hgp⟩ := sl_bruhat_of_gl_bruhat hn u g hb₁ hd₁ hb₂ hd₂ heq
    refine ⟨b₁', hb₁', ?_⟩
    change QuotientGroup.mk (b₁' * pu) = QuotientGroup.mk g
    apply QuotientGroup.eq.mpr
    have : (b₁' * pu)⁻¹ * g = b₂' := by rw [hgp]; dsimp only [pu]; group
    rw [this]; exact hb₂'

/-! ### Section 4: Polynomial minors and Part 1 (every orbit intersection is affine) -/

private noncomputable def varMat (n : ℕ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℂ) :=
  fun i j => MvPolynomial.X (i, j)

private noncomputable def prinMinorPoly {ι : Type*} {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (MvPolynomial ι ℂ)) (j : Fin n) : MvPolynomial ι ℂ :=
  (M.submatrix (colIdx j) (colIdx j)).det

private noncomputable def extMinorPoly {ι : Type*} {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (MvPolynomial ι ℂ)) (j a : Fin n) : MvPolynomial ι ℂ :=
  (M.submatrix (rowIdx j a) (colIdx j)).det

private lemma eval_prinMinorPoly {ι : Type*} {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (MvPolynomial ι ℂ)) (j : Fin n) (x : ι → ℂ) :
    MvPolynomial.eval x (prinMinorPoly M j) = prinMinor (M.map (MvPolynomial.eval x)) j := by
  unfold prinMinorPoly prinMinor
  rw [RingHom.map_det]
  congr 1

private lemma eval_extMinorPoly {ι : Type*} {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (MvPolynomial ι ℂ)) (j a : Fin n) (x : ι → ℂ) :
    MvPolynomial.eval x (extMinorPoly M j a) = extMinor (M.map (MvPolynomial.eval x)) j a := by
  unfold extMinorPoly extMinor
  rw [RingHom.map_det]
  congr 1

private noncomputable def permLeftPoly {ι : Type*} {n : ℕ}
    (u : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) (MvPolynomial ι ℂ)) :
    Matrix (Fin n) (Fin n) (MvPolynomial ι ℂ) :=
  fun i j => M (u.symm i) j

private lemma map_permLeftPoly {ι : Type*} {n : ℕ}
    (u : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) (MvPolynomial ι ℂ)) (x : ι → ℂ) :
    (permLeftPoly u M).map (MvPolynomial.eval x) = permMat u * (M.map (MvPolynomial.eval x)) := by
  ext i j
  simp [permLeftPoly, permMat_mul_apply]

private lemma map_varMat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (varMat n).map (MvPolynomial.eval (Function.uncurry A)) = A := by
  ext i j
  simp [varMat, Function.uncurry]

private lemma part1_all_affine :
    ∀ (n : ℕ), 1 ≤ n → ∀ (w : Equiv.Perm (Fin n)) (g : SL n), isWeylLift w g →
      ∀ x y : Flag n, IsAffine (borelOrbit x ∩ conjBorelOrbit g y) := by
  intro n hn w gw hgw x y
  open Classical in
  rcases QuotientGroup.mk_surjective x with ⟨gx, rfl⟩
  rcases QuotientGroup.mk_surjective y with ⟨gy, rfl⟩
  -- Reduce B-orbit of gx to B-orbit of pu
  obtain ⟨u, bx1, bx2, hbx1, hdbx1, hbx2, hdbx2, hgx⟩ :=
    gl_bruhat_decomp gx.1 (by rw [gx.2]; exact one_ne_zero)
  have hBx_eq : ∀ h : SL n, (QuotientGroup.mk h : Flag n) ∈ borelOrbit (QuotientGroup.mk gx) ↔
      ∃ b₁ b₂ : Matrix (Fin n) (Fin n) ℂ,
        UpperTri b₁ ∧ b₁.det ≠ 0 ∧ UpperTri b₂ ∧ b₂.det ≠ 0 ∧
          h.1 = b₁ * permMat u * b₂ := by
    intro h
    obtain ⟨bx1', bx2', hbx1', hbx2', hgx'⟩ :=
      sl_bruhat_of_gl_bruhat hn u gx hbx1 hdbx1 hbx2 hdbx2 hgx
    rw [← mem_borelOrbit_perm_iff hn u h]
    set pu : SL n := ⟨permMat u * Matrix.diagonal (signDiag u), by
      rw [Matrix.det_mul, permMat_det, Matrix.det_diagonal, prod_signDiag hn, sign_sq_one]⟩
    change gx = bx1' * pu * bx2' at hgx'
    change (∃ b ∈ borelSubgroup n, QuotientGroup.mk (b * gx) = QuotientGroup.mk h) ↔
      (∃ b ∈ borelSubgroup n, QuotientGroup.mk (b * pu) = QuotientGroup.mk h)
    constructor
    · rintro ⟨b, hb, hmk⟩
      refine ⟨b * bx1', (borelSubgroup n).mul_mem hb hbx1', ?_⟩
      apply QuotientGroup.eq.mpr
      have hrel : (b * gx)⁻¹ * h ∈ borelSubgroup n := QuotientGroup.eq.mp hmk
      have he : (b * bx1' * pu)⁻¹ * h = bx2' * ((b * gx)⁻¹ * h) := by
        rw [hgx']; group
      rw [he]
      exact (borelSubgroup n).mul_mem hbx2' hrel
    · rintro ⟨b, hb, hmk⟩
      refine ⟨b * bx1'⁻¹, (borelSubgroup n).mul_mem hb ((borelSubgroup n).inv_mem hbx1'), ?_⟩
      apply QuotientGroup.eq.mpr
      have hrel : (b * pu)⁻¹ * h ∈ borelSubgroup n := QuotientGroup.eq.mp hmk
      have he : (b * bx1'⁻¹ * gx)⁻¹ * h = bx2'⁻¹ * ((b * pu)⁻¹ * h) := by
        rw [hgx']; group
      rw [he]
      exact (borelSubgroup n).mul_mem ((borelSubgroup n).inv_mem hbx2') hrel
  -- Reduce (gw B gw⁻¹)-orbit of gy to permMat w * (B * permMat y0 * B)
  have hgy_det : (permMat w⁻¹ * gy.1).det ≠ 0 := by
    rw [Matrix.det_mul, permMat_det, gy.2, mul_one]
    exact_mod_cast (Equiv.Perm.sign w⁻¹).ne_zero
  obtain ⟨y0, by1, by2, hby1, hdby1, hby2, hdby2, hgy⟩ := gl_bruhat_decomp _ hgy_det
  have hCy_eq : ∀ h : SL n,
      (QuotientGroup.mk h : Flag n) ∈ conjBorelOrbit gw (QuotientGroup.mk gy) ↔
      ∃ b₁ b₂ : Matrix (Fin n) (Fin n) ℂ,
        UpperTri b₁ ∧ b₁.det ≠ 0 ∧ UpperTri b₂ ∧ b₂.det ≠ 0 ∧
          permMat w⁻¹ * h.1 = b₁ * permMat y0 * b₂ := by
    intro h
    constructor
    · rintro ⟨b, hb, hmk⟩
      have hrel : (gw * b * gw⁻¹ * gy)⁻¹ * h ∈ borelSubgroup n := QuotientGroup.eq.mp hmk
      obtain ⟨b', hb', hdb', hconj⟩ :=
        (isWeylLift_conj_borel hgw (gw * b * gw⁻¹)).mp ⟨b, hb, rfl⟩
      let br : SL n := (gw * b * gw⁻¹ * gy)⁻¹ * h
      have hh_eq : h.1 = (permMat w * b' * permMat w⁻¹) * gy.1 * br.1 := by
        have := congrArg Subtype.val
          (show h = (gw * b * gw⁻¹) * gy * br by dsimp only [br]; group)
        simpa [hconj, Matrix.mul_assoc] using this
      refine ⟨b' * by1, by2 * br.1, upperTri_mul hb' hby1,
        by rw [Matrix.det_mul]; exact mul_ne_zero hdb' hdby1,
        upperTri_mul hby2 hrel,
        by rw [Matrix.det_mul, br.2, mul_one]; exact hdby2, ?_⟩
      calc
        permMat w⁻¹ * h.1
          = permMat w⁻¹ * (permMat w * b' * permMat w⁻¹ * gy.1 * br.1) := by rw [hh_eq]
        _ = b' * (permMat w⁻¹ * gy.1) * br.1 := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (permMat w⁻¹), permMat_inv_mul, Matrix.one_mul]
        _ = b' * (by1 * permMat y0 * by2) * br.1 := by rw [hgy]
        _ = (b' * by1) * permMat y0 * (by2 * br.1) := by simp [Matrix.mul_assoc]
    · rintro ⟨b₁, b₂, hb₁, hd₁, hb₂, hd₂, hwh⟩
      obtain ⟨hby1i, hdby1i⟩ := upperTri_inv hby1 hdby1
      obtain ⟨hby2i, hdby2i⟩ := upperTri_inv hby2 hdby2
      let b' : Matrix (Fin n) (Fin n) ℂ := b₁ * by1⁻¹
      have hb' : UpperTri b' := upperTri_mul hb₁ hby1i
      have hdb' : b'.det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hd₁ hdby1i
      let d_conj : Matrix (Fin n) (Fin n) ℂ := permMat w * b' * permMat w⁻¹
      -- Scale b' to det 1 in SL n using h = d_conj * gy * (by2⁻¹ * b₂)
      let c_r : Matrix (Fin n) (Fin n) ℂ := by2⁻¹ * b₂
      have hcr_tri : UpperTri c_r := upperTri_mul hby2i hb₂
      have hby1_u : IsUnit by1.det := isUnit_iff_ne_zero.mpr hdby1
      have hby2_u : IsUnit by2.det := isUnit_iff_ne_zero.mpr hdby2
      have hfact : h.1 = d_conj * gy.1 * c_r := by
        have hgy' : gy.1 = permMat w * (by1 * permMat y0 * by2) := by
          rw [← hgy, ← Matrix.mul_assoc, permMat_mul_inv, Matrix.one_mul]
        have hh' : h.1 = permMat w * (b₁ * permMat y0 * b₂) := by
          rw [← hwh, ← Matrix.mul_assoc, permMat_mul_inv, Matrix.one_mul]
        rw [hh', hgy']
        simp only [d_conj, b', c_r, Matrix.mul_assoc]
        congr 1
        rw [← Matrix.mul_assoc (permMat w⁻¹), permMat_inv_mul, Matrix.one_mul]
        rw [← Matrix.mul_assoc by1⁻¹, Matrix.nonsing_inv_mul _ hby1_u, Matrix.one_mul]
        rw [← Matrix.mul_assoc by2, Matrix.mul_nonsing_inv _ hby2_u, Matrix.one_mul]
      -- Scale b' by D0 so det b'_sl = 1, absorb into c_r across permMat y0?
      -- Easier: scale b' on right by diag(s⁻¹, 1, ...), absorb across permMat w⁻¹ * gy!
      -- Even simpler: scale b₁ in b₁ * permMat y0 * b₂ by diag(det(b')⁻¹, 1, ...)!
      let s : ℂ := b'.det
      let Ds : Matrix (Fin n) (Fin n) ℂ :=
        Matrix.diagonal fun j => if j.val = 0 then s⁻¹ else 1
      let Dsi : Matrix (Fin n) (Fin n) ℂ :=
        Matrix.diagonal fun j => if j.val = 0 then s else 1
      have hDs_det : Ds.det = s⁻¹ := by
        rw [Matrix.det_diagonal, Finset.prod_eq_single (⟨0, hn⟩ : Fin n)]
        · simp
        · intro j _ hj; have : j.val ≠ 0 := fun e => hj (Fin.ext e); simp [this]
        · intro h0; exact (h0 (Finset.mem_univ _)).elim
      have hDs_mul : Ds * Dsi = 1 := by
        ext i j; rw [Matrix.diagonal_mul_diagonal]
        by_cases hij : i = j
        · subst hij
          by_cases h0 : i.val = 0
          · simp [h0, s, inv_mul_cancel₀ hdb']
          · simp [h0]
        · simp [hij]
      let b'' : Matrix (Fin n) (Fin n) ℂ := b₁ * Ds * by1⁻¹
      have hb''_tri : UpperTri b'' := upperTri_mul (upperTri_mul hb₁ (upperTri_diagonal _)) hby1i
      have hb''_det : b''.det = 1 := by
        rw [Matrix.det_mul, Matrix.det_mul, hDs_det]
        have hs_eq : s = b₁.det * by1⁻¹.det := Matrix.det_mul b₁ by1⁻¹
        rw [hs_eq]
        field_simp [hd₁, hdby1i]
      let d_sl : SL n := ⟨permMat w * b'' * permMat w⁻¹, by
        rw [Matrix.det_mul, Matrix.det_mul, hb''_det, mul_one, permMat_det, permMat_det,
          Equiv.Perm.sign_inv]
        exact sign_sq_one w⟩
      obtain ⟨b_sl, hb_sl, hconj_sl⟩ :=
        (isWeylLift_conj_borel hgw d_sl).mpr
          ⟨b'', hb''_tri, by rw [hb''_det]; exact one_ne_zero, rfl⟩
      let cr' : Matrix (Fin n) (Fin n) ℂ := by2⁻¹ * (permMat y0⁻¹ * Dsi * permMat y0) * b₂
      have hconj_y0 : permMat y0⁻¹ * Dsi * permMat y0 =
          Matrix.diagonal (fun j => if (y0 j).val = 0 then s else 1) := by
        ext i j
        rw [Matrix.mul_assoc, permMat_mul_apply, mul_permMat_apply]
        simp only [Dsi, Equiv.Perm.inv_def, Equiv.symm_symm, Matrix.diagonal_apply]
        by_cases hij : i = j
        · subst hij; simp
        · have : y0 i ≠ y0 j := fun e => hij (y0.injective e)
          simp [hij, this]
      have hcr'_tri : UpperTri cr' := by
        refine upperTri_mul (upperTri_mul hby2i ?_) hb₂
        rw [hconj_y0]; exact upperTri_diagonal _
      have hfact' : d_sl.1 * gy.1 * cr' = h.1 := by
        have hgy' : gy.1 = permMat w * (by1 * permMat y0 * by2) := by
          rw [← hgy, ← Matrix.mul_assoc, permMat_mul_inv, Matrix.one_mul]
        have hh' : h.1 = permMat w * (b₁ * permMat y0 * b₂) := by
          rw [← hwh, ← Matrix.mul_assoc, permMat_mul_inv, Matrix.one_mul]
        rw [hh', hgy']
        simp only [d_sl, b'', cr', Matrix.mul_assoc]
        congr 1
        rw [← Matrix.mul_assoc (permMat w⁻¹), permMat_inv_mul, Matrix.one_mul]
        rw [← Matrix.mul_assoc by1⁻¹, Matrix.nonsing_inv_mul _ hby1_u, Matrix.one_mul]
        rw [← Matrix.mul_assoc by2, Matrix.mul_nonsing_inv _ hby2_u, Matrix.one_mul]
        rw [← Matrix.mul_assoc (permMat y0), permMat_mul_inv, Matrix.one_mul]
        rw [← Matrix.mul_assoc Ds, hDs_mul, Matrix.one_mul]
      have hcr'_det : cr'.det = 1 := by
        have hm := congrArg Matrix.det hfact'
        rw [Matrix.det_mul, Matrix.det_mul, d_sl.2, gy.2, one_mul, one_mul, h.2] at hm
        exact hm
      refine ⟨b_sl, hb_sl, ?_⟩
      change QuotientGroup.mk (gw * b_sl * gw⁻¹ * gy) = QuotientGroup.mk h
      apply QuotientGroup.eq.mpr
      have he : (gw * b_sl * gw⁻¹ * gy)⁻¹ * h = ⟨cr', hcr'_det⟩ := by
        apply Subtype.ext
        rw [hconj_sl]
        have h1 : (d_sl * gy)⁻¹.1 * (d_sl * gy).1 = 1 := by
          rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
            Matrix.SpecialLinearGroup.coe_one]
        calc
          ((d_sl * gy)⁻¹ * h).1 = (d_sl * gy)⁻¹.1 * h.1 := rfl
          _ = (d_sl * gy)⁻¹.1 * ((d_sl * gy).1 * cr') := by
              rw [← hfact']; simp [Matrix.mul_assoc]
          _ = ((d_sl * gy)⁻¹.1 * (d_sl * gy).1) * cr' := by rw [Matrix.mul_assoc]
          _ = cr' := by rw [h1, Matrix.one_mul]
      rw [he]
      exact hcr'_tri
  -- Index inversion coordinates of u: {p : Fin n × Fin n // p.2 < p.1 ∧ u p.1 < u p.2}
  let InvU := {p : Fin n × Fin n // p.2 < p.1 ∧ u p.1 < u p.2}
  let k : ℕ := Fintype.card InvU
  let eInv : InvU ≃ Fin k := Fintype.equivFin InvU
  -- Lower unitriangular matrix L_u(z) for z : Fin (k + 1) → ℂ (using first k coords)
  let LuPoly : Matrix (Fin n) (Fin n) (MvPolynomial (Fin (k + 1)) ℂ) := fun a j =>
    if a = j then 1
    else if h : j < a ∧ u a < u j then MvPolynomial.X (eInv ⟨(a, j), h⟩).castSucc
    else 0
  let MuPoly : Matrix (Fin n) (Fin n) (MvPolynomial (Fin (k + 1)) ℂ) :=
    fun i j => LuPoly (u.symm i) j * MvPolynomial.C (signDiag u j)
  let MuMat (z : Fin (k + 1) → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
    MuPoly.map (MvPolynomial.eval z)
  have hLu_uni : ∀ z : Fin (k + 1) → ℂ, LowerUnitri (LuPoly.map (MvPolynomial.eval z)) := by
    intro z
    constructor
    · intro a j haj
      change MvPolynomial.eval z (LuPoly a j) = 0
      dsimp only [LuPoly]
      rw [if_neg (ne_of_lt haj), dif_neg (fun h => lt_asymm haj h.1)]
      exact map_zero _
    · intro i
      change MvPolynomial.eval z (LuPoly i i) = 1
      dsimp only [LuPoly]
      rw [if_pos rfl]
      exact map_one _
  have hLu_zero : ∀ z : Fin (k + 1) → ℂ, ∀ j a : Fin n, j < a → u j < u a →
      (LuPoly.map (MvPolynomial.eval z)) a j = 0 := by
    intro z j a hja hy
    change MvPolynomial.eval z (LuPoly a j) = 0
    dsimp only [LuPoly]
    rw [if_neg (ne_of_gt hja), dif_neg (fun h => lt_asymm hy h.2)]
    exact map_zero _
  have hMu_eq : ∀ z : Fin (k + 1) → ℂ,
      MuMat z = permMat u * (LuPoly.map (MvPolynomial.eval z)) *
        Matrix.diagonal (signDiag u) := by
    intro z
    ext i j
    rw [Matrix.mul_diagonal, permMat_mul_apply]
    show MvPolynomial.eval z (MuPoly i j) = _
    simp [MuPoly, Matrix.map_apply]
  have hMu_det : ∀ z : Fin (k + 1) → ℂ, (MuMat z).det = 1 := by
    intro z
    rw [hMu_eq, Matrix.det_mul, Matrix.det_mul, permMat_det,
      lowerUnitri_det (hLu_uni z), mul_one, Matrix.det_diagonal, prod_signDiag hn, sign_sq_one]
  let MuSL (z : Fin (k + 1) → ℂ) : SL n := ⟨MuMat z, hMu_det z⟩
  -- Polynomials in h ∈ SL_n extracting z : Fin k → ℂ
  let Qu : MvPolynomial (Fin n × Fin n) ℂ :=
    ∏ j : Fin n, prinMinorPoly (permLeftPoly u⁻¹ (varMat n)) j
  let Pr (r : Fin k) : MvPolynomial (Fin n × Fin n) ℂ :=
    let p := (eInv.symm r).1
    extMinorPoly (permLeftPoly u⁻¹ (varMat n)) p.2 p.1 *
      ∏ j ∈ Finset.univ.erase p.2, prinMinorPoly (permLeftPoly u⁻¹ (varMat n)) j
  have hQu_eval : ∀ h : Matrix (Fin n) (Fin n) ℂ,
      MvPolynomial.eval (Function.uncurry h) Qu =
        ∏ j : Fin n, prinMinor (permMat u⁻¹ * h) j := by
    intro h
    simp only [Qu, map_prod, eval_prinMinorPoly, map_permLeftPoly, map_varMat]
  have hPr_div : ∀ (h : Matrix (Fin n) (Fin n) ℂ) (r : Fin k),
      MvPolynomial.eval (Function.uncurry h) Qu ≠ 0 →
      MvPolynomial.eval (Function.uncurry h) (Pr r) /
          MvPolynomial.eval (Function.uncurry h) Qu =
        extMinor (permMat u⁻¹ * h) (eInv.symm r).1.2 (eInv.symm r).1.1 /
          prinMinor (permMat u⁻¹ * h) (eInv.symm r).1.2 := by
    intro h r hQ
    let p := (eInv.symm r).1
    have hsplit : MvPolynomial.eval (Function.uncurry h) Qu =
        prinMinor (permMat u⁻¹ * h) p.2 *
          ∏ j ∈ Finset.univ.erase p.2, prinMinor (permMat u⁻¹ * h) j := by
      rw [hQu_eval, Finset.mul_prod_erase _ _ (Finset.mem_univ p.2)]
    have hPe : MvPolynomial.eval (Function.uncurry h) (Pr r) =
        extMinor (permMat u⁻¹ * h) p.2 p.1 *
          ∏ j ∈ Finset.univ.erase p.2, prinMinor (permMat u⁻¹ * h) j := by
      simp only [Pr, p, map_mul, map_prod, eval_extMinorPoly, eval_prinMinorPoly,
        map_permLeftPoly, map_varMat]
    rw [hPe, hsplit]
    have hrest_ne : (∏ j ∈ Finset.univ.erase p.2, prinMinor (permMat u⁻¹ * h) j) ≠ 0 := by
      rw [hsplit] at hQ; exact right_ne_zero_of_mul hQ
    have hp_ne : prinMinor (permMat u⁻¹ * h) p.2 ≠ 0 := by
      rw [hsplit] at hQ; exact left_ne_zero_of_mul hQ
    exact mul_div_mul_right _ _ hrest_ne
  have hQu_sat : ∀ (h : SL n) (b : SL n), b ∈ borelSubgroup n →
      MvPolynomial.eval (Function.uncurry h.1) Qu ≠ 0 →
      MvPolynomial.eval (Function.uncurry (h * b).1) Qu ≠ 0 := by
    intro h b hb hQ
    rw [hQu_eval] at hQ ⊢
    refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
    change prinMinor (permMat u⁻¹ * (h.1 * b.1)) j ≠ 0
    rw [← Matrix.mul_assoc, prinMinor_mul_upperTri _ _ hb]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mp hQ j (Finset.mem_univ j)) ?_
    refine Finset.prod_ne_zero_iff.mpr fun r _ =>
      upperTri_diag_ne_zero hb (by rw [b.2]; exact one_ne_zero) _
  have hPr_inv : ∀ (h : SL n) (b : SL n), b ∈ borelSubgroup n →
      MvPolynomial.eval (Function.uncurry h.1) Qu ≠ 0 → ∀ r : Fin k,
      MvPolynomial.eval (Function.uncurry (h * b).1) (Pr r) /
          MvPolynomial.eval (Function.uncurry (h * b).1) Qu =
        MvPolynomial.eval (Function.uncurry h.1) (Pr r) /
          MvPolynomial.eval (Function.uncurry h.1) Qu := by
    intro h b hb hQ r
    rw [hPr_div (h * b).1 r (hQu_sat h b hb hQ), hPr_div h.1 r hQ]
    change extMinor (permMat u⁻¹ * (h.1 * b.1)) _ _ /
        prinMinor (permMat u⁻¹ * (h.1 * b.1)) _ = _
    rw [← Matrix.mul_assoc, extMinor_mul_upperTri _ _ hb, prinMinor_mul_upperTri _ _ hb]
    have hdiag_ne : (∏ t : Fin ((eInv.symm r).1.2.val + 1),
        b.1 (colIdx _ t) (colIdx _ t)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun t _ =>
        upperTri_diag_ne_zero hb (by rw [b.2]; exact one_ne_zero) _
    have hpm_ne : prinMinor (permMat u⁻¹ * h.1) (eInv.symm r).1.2 ≠ 0 := by
      rw [hQu_eval] at hQ
      exact Finset.prod_ne_zero_iff.mp hQ _ (Finset.mem_univ _)
    field_simp [hdiag_ne, hpm_ne]
  -- Minor polynomials for w⁻¹ * Mu(z) ∈ B * y0 * B
  let WyMuPoly : Matrix (Fin n) (Fin n) (MvPolynomial (Fin (k + 1)) ℂ) :=
    permLeftPoly y0⁻¹ (permLeftPoly w⁻¹ MuPoly)
  have hWyMu_eval : ∀ z : Fin (k + 1) → ℂ,
      WyMuPoly.map (MvPolynomial.eval z) = permMat y0⁻¹ * (permMat w⁻¹ * MuMat z) := by
    intro z
    simp [WyMuPoly, map_permLeftPoly, MuMat]
  -- f(z) using only first k coordinates
  let embedK : Fin (k + 1) → MvPolynomial (Fin k) ℂ := fun i =>
    if h : i.val < k then MvPolynomial.X ⟨i.val, h⟩ else 0
  let fPolyK : MvPolynomial (Fin k) ℂ :=
    substPoly embedK (∏ j : Fin n, prinMinorPoly WyMuPoly j)
  let fPoly : MvPolynomial (Fin (k + 1)) ℂ :=
    ∏ j : Fin n, prinMinorPoly WyMuPoly j
  have hfPoly_indep : ∀ z z' : Fin (k + 1) → ℂ,
      (∀ r : Fin k, z r.castSucc = z' r.castSucc) →
      MvPolynomial.eval z fPoly = MvPolynomial.eval z' fPoly := by
    intro z z' hzz
    have hLu : LuPoly.map (MvPolynomial.eval z) = LuPoly.map (MvPolynomial.eval z') := by
      ext a j
      change MvPolynomial.eval z (LuPoly a j) = MvPolynomial.eval z' (LuPoly a j)
      dsimp only [LuPoly]
      split_ifs <;> simp [hzz]
    have hMu : MuMat z = MuMat z' := by rw [hMu_eq, hMu_eq, hLu]
    simp only [fPoly, map_prod, eval_prinMinorPoly, hWyMu_eval, hMu]
  have hfPolyK_eval : ∀ z : Fin (k + 1) → ℂ,
      MvPolynomial.eval (fun r : Fin k => z r.castSucc) fPolyK =
        MvPolynomial.eval z fPoly := by
    intro z
    simp only [fPolyK, eval_substPoly]
    apply hfPoly_indep
    intro r; simp [embedK, r.isLt]
  -- Clear denominators in fPolyK(Pr / Qu)
  let Df : ℕ := fPolyK.totalDegree
  obtain ⟨Fnum, hFnum⟩ := exists_clearDenom Pr Qu fPolyK Df le_rfl
  let Qtot : MvPolynomial (Fin n × Fin n) ℂ := Qu * Fnum
  let Ptot : Fin (k + 1) → MvPolynomial (Fin n × Fin n) ℂ := fun i =>
    if h : i.val < k then Pr ⟨i.val, h⟩ * Fnum else Qu ^ (Df + 1)
  -- Closed subset V ⊆ ℂ^(k+1)
  let Fset : Set (MvPolynomial (Fin (k + 1)) ℂ) :=
    {MvPolynomial.X (Fin.last k) * fPoly - 1} ∪
      {p | ∃ j a : Fin n, j < a ∧ y0 j < y0 a ∧ p = extMinorPoly WyMuPoly j a}
  let V : Set (Fin (k + 1) → ℂ) := {z | ∀ p ∈ Fset, MvPolynomial.eval z p = 0}
  have hV_closed : @IsClosed (Fin (k + 1) → ℂ) (affineZariski (Fin (k + 1))) V :=
    isClosed_zeroLocus Fset
  have hV_iff : ∀ z : Fin (k + 1) → ℂ, z ∈ V ↔
      z (Fin.last k) * MvPolynomial.eval z fPoly = 1 ∧
      ∀ j a : Fin n, j < a → y0 j < y0 a →
        extMinor (permMat y0⁻¹ * (permMat w⁻¹ * MuMat z)) j a = 0 := by
    intro z
    simp only [V, Fset, Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · intro h
      refine ⟨sub_eq_zero.mp (by
        have := h _ (Or.inl rfl)
        simpa [map_sub, map_mul, MvPolynomial.eval_X, map_one] using this),
        fun j a hja hy => ?_⟩
      have := h _ (Or.inr ⟨j, a, hja, hy, rfl⟩)
      rwa [eval_extMinorPoly, hWyMu_eval] at this
    · rintro ⟨h1, h2⟩ p (rfl | ⟨j, a, hja, hy, rfl⟩)
      · simp [map_sub, map_mul, MvPolynomial.eval_X, map_one, h1]
      · rw [eval_extMinorPoly, hWyMu_eval]; exact h2 j a hja hy
  -- Helper: on {h | eval h Qu ≠ 0}, z_raw h r = eval h (Pr r) / eval h Qu recovers L_u when h ∈ C_u
  let zRaw (h : SL n) : Fin k → ℂ := fun r =>
    MvPolynomial.eval (Function.uncurry h.1) (Pr r) /
      MvPolynomial.eval (Function.uncurry h.1) Qu
  have hMu_rep : ∀ h : SL n,
      (QuotientGroup.mk h : Flag n) ∈ borelOrbit (QuotientGroup.mk gx) →
      MvPolynomial.eval (Function.uncurry h.1) Qu ≠ 0 ∧
      ∃ z : Fin (k + 1) → ℂ, (∀ r : Fin k, z r.castSucc = zRaw h r) ∧
        QuotientGroup.mk (MuSL z) = (QuotientGroup.mk h : Flag n) := by
    intro h hh
    obtain ⟨b₁, b₂, hb₁, hd₁, hb₂, hd₂, hheq⟩ := (hBx_eq h).mp hh
    have hpm := ((mem_gl_bruhat_iff_minors u h.1).mp ⟨b₁, b₂, hb₁, hd₁, hb₂, hd₂, hheq⟩).1
    have hzm := ((mem_gl_bruhat_iff_minors u h.1).mp ⟨b₁, b₂, hb₁, hd₁, hb₂, hd₂, hheq⟩).2
    have hQne : MvPolynomial.eval (Function.uncurry h.1) Qu ≠ 0 := by
      rw [hQu_eval]; exact Finset.prod_ne_zero_iff.mpr fun j _ => hpm j
    refine ⟨hQne, ?_⟩
    obtain ⟨L, U, hL, hU, hdU, hLU⟩ := lu_decomp_of_prinMinor (permMat u⁻¹ * h.1) hpm
    have hLz : ∀ j a : Fin n, j < a → u j < u a → L a j = 0 := by
      intro j a hja hu
      have h0 := hzm j a hja hu
      rw [hLU, extMinor_lowerUnitri_mul_upperTri hL hU hja] at h0
      exact (mul_eq_zero.mp h0).resolve_right
        (prinMinor_lowerUnitri_mul_upperTri_ne_zero hL hU hdU j)
    let z : Fin (k + 1) → ℂ := fun i =>
      if hi : i.val < k then zRaw h ⟨i.val, hi⟩ else 0
    have hz_eq : ∀ r : Fin k, z r.castSucc = zRaw h r := fun r => by simp [z, r.isLt]
    have hL_eq : LuPoly.map (MvPolynomial.eval z) = L := by
      ext a j
      rcases lt_trichotomy a j with hlt | rfl | hgt
      · rw [hL.1 a j hlt, (hLu_uni z).1 a j hlt]
      · rw [hL.2 a, (hLu_uni z).2 a]
      · by_cases hu : u a < u j
        · have hmem : j < a ∧ u a < u j := ⟨hgt, hu⟩
          change MvPolynomial.eval z (LuPoly a j) = L a j
          dsimp only [LuPoly]
          rw [if_neg (ne_of_gt hgt), dif_pos hmem, MvPolynomial.eval_X, hz_eq]
          simp only [zRaw, hPr_div h.1 _ hQne, Equiv.symm_apply_apply]
          rw [hLU, extMinor_lowerUnitri_mul_upperTri hL hU hgt]
          have hne := prinMinor_lowerUnitri_mul_upperTri_ne_zero hL hU hdU j
          field_simp [hne]
        · have hu' : u j < u a := lt_of_le_of_ne (le_of_not_gt hu)
            (fun e => ne_of_gt hgt (u.injective e.symm))
          rw [hLu_zero z j a hgt hu', hLz j a hgt hu']
    refine ⟨z, hz_eq, ?_⟩
    apply QuotientGroup.eq.mpr
    let br : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (signDiag u) * U
    have hbr_tri : UpperTri br := upperTri_mul (upperTri_diagonal _) hU
    have hDu_sq : Matrix.diagonal (signDiag u) * Matrix.diagonal (signDiag u) = 1 := by
      ext i j; rw [Matrix.diagonal_mul_diagonal]
      by_cases hij : i = j
      · subst hij
        by_cases h0 : i.val = 0
        · simp [signDiag, h0, sign_sq_one]
        · simp [signDiag, h0]
      · simp [hij]
    have hprod : (MuSL z).1 * br = h.1 := by
      show MuMat z * br = h.1
      rw [hMu_eq, hL_eq]
      simp only [br, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Matrix.diagonal (signDiag u)), hDu_sq, Matrix.one_mul, ← hLU,
        ← Matrix.mul_assoc, permMat_mul_inv, Matrix.one_mul]
    have he : ((MuSL z)⁻¹ * h).1 = br := by
      have h1 : (MuSL z)⁻¹.1 * (MuSL z).1 = 1 := by
        rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
          Matrix.SpecialLinearGroup.coe_one]
      calc
        ((MuSL z)⁻¹ * h).1 = (MuSL z)⁻¹.1 * h.1 := rfl
        _ = (MuSL z)⁻¹.1 * ((MuSL z).1 * br) := by rw [hprod]
        _ = ((MuSL z)⁻¹.1 * (MuSL z).1) * br := by rw [Matrix.mul_assoc]
        _ = br := by rw [h1, Matrix.one_mul]
    show ∀ i j : Fin n, j < i → ((MuSL z)⁻¹ * h).1 i j = 0
    rw [he]; exact hbr_tri
  have hMu_zRaw : ∀ z : Fin (k + 1) → ℂ,
      MvPolynomial.eval (Function.uncurry (MuSL z).1) Qu ≠ 0 ∧
      ∀ r : Fin k, zRaw (MuSL z) r = z r.castSucc := by
    intro z
    have hLU : permMat u⁻¹ * (MuSL z).1 =
        LuPoly.map (MvPolynomial.eval z) * Matrix.diagonal (signDiag u) := by
      show permMat u⁻¹ * MuMat z = _
      rw [hMu_eq]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (permMat u⁻¹), permMat_inv_mul, Matrix.one_mul]
    have hD_tri : UpperTri (Matrix.diagonal (signDiag u)) := upperTri_diagonal _
    have hD_det : (Matrix.diagonal (signDiag u)).det ≠ 0 := by
      rw [Matrix.det_diagonal, prod_signDiag hn]
      exact_mod_cast (Equiv.Perm.sign u).ne_zero
    have hQne : MvPolynomial.eval (Function.uncurry (MuSL z).1) Qu ≠ 0 := by
      rw [hQu_eval, hLU]
      exact Finset.prod_ne_zero_iff.mpr fun j _ =>
        prinMinor_lowerUnitri_mul_upperTri_ne_zero (hLu_uni z) hD_tri hD_det j
    refine ⟨hQne, fun r => ?_⟩
    simp only [zRaw, hPr_div (MuSL z).1 r hQne, hLU]
    have hja : (eInv.symm r).1.2 < (eInv.symm r).1.1 := (eInv.symm r).2.1
    have hua : u (eInv.symm r).1.1 < u (eInv.symm r).1.2 := (eInv.symm r).2.2
    rw [extMinor_lowerUnitri_mul_upperTri (hLu_uni z) hD_tri hja]
    have hpm_ne := prinMinor_lowerUnitri_mul_upperTri_ne_zero (hLu_uni z) hD_tri hD_det
      (eInv.symm r).1.2
    have hmul : (LuPoly.map (MvPolynomial.eval z)) (eInv.symm r).1.1 (eInv.symm r).1.2 *
        prinMinor (LuPoly.map (MvPolynomial.eval z) * Matrix.diagonal (signDiag u))
          (eInv.symm r).1.2 /
        prinMinor (LuPoly.map (MvPolynomial.eval z) * Matrix.diagonal (signDiag u))
          (eInv.symm r).1.2 =
        (LuPoly.map (MvPolynomial.eval z)) (eInv.symm r).1.1 (eInv.symm r).1.2 := by
      field_simp [hpm_ne]
    rw [hmul]
    change MvPolynomial.eval z (LuPoly (eInv.symm r).1.1 (eInv.symm r).1.2) = z r.castSucc
    dsimp only [LuPoly]
    rw [if_neg (ne_of_gt hja), dif_pos ⟨hja, hua⟩, MvPolynomial.eval_X, Equiv.apply_symm_apply]
  -- Define φ and ψ
  let X : Set (Flag n) :=
    borelOrbit (QuotientGroup.mk gx) ∩ conjBorelOrbit gw (QuotientGroup.mk gy)
  let φ : Flag n → Fin (k + 1) → ℂ := fun q i =>
    let h := Quotient.out q
    MvPolynomial.eval (Function.uncurry h.1) (Ptot i) /
      MvPolynomial.eval (Function.uncurry h.1) Qtot
  let ψ : (Fin (k + 1) → ℂ) → Flag n := fun z => QuotientGroup.mk (MuSL z)
  -- Qtot saturation and Ptot/Qtot B-invariance
  have hQtot_sat : ∀ (h b : SL n), b ∈ borelSubgroup n →
      MvPolynomial.eval (Function.uncurry h.1) Qtot ≠ 0 →
      MvPolynomial.eval (Function.uncurry (h * b).1) Qtot ≠ 0 := by
    intro h b hb hQt
    simp only [Qtot, map_mul, mul_ne_zero_iff] at hQt ⊢
    have hQb := hQu_sat h b hb hQt.1
    refine ⟨hQb, ?_⟩
    rw [hFnum _ hQb]
    have hfun : (fun r => MvPolynomial.eval (Function.uncurry (h * b).1) (Pr r) /
        MvPolynomial.eval (Function.uncurry (h * b).1) Qu) =
      (fun r => MvPolynomial.eval (Function.uncurry h.1) (Pr r) /
        MvPolynomial.eval (Function.uncurry h.1) Qu) := funext (hPr_inv h b hb hQt.1)
    rw [hfun]
    have hFh := hQt.2
    rw [hFnum _ hQt.1] at hFh
    exact mul_ne_zero (pow_ne_zero _ hQb) (right_ne_zero_of_mul hFh)
  have hPtot_inv : ∀ (h b : SL n), b ∈ borelSubgroup n →
      MvPolynomial.eval (Function.uncurry h.1) Qtot ≠ 0 → ∀ i,
      MvPolynomial.eval (Function.uncurry (h * b).1) (Ptot i) /
          MvPolynomial.eval (Function.uncurry (h * b).1) Qtot =
        MvPolynomial.eval (Function.uncurry h.1) (Ptot i) /
          MvPolynomial.eval (Function.uncurry h.1) Qtot := by
    intro h b hb hQt i
    have hQtb := hQtot_sat h b hb hQt
    simp only [Qtot, map_mul, mul_ne_zero_iff] at hQt hQtb
    by_cases hi : i.val < k
    · simp only [Ptot, hi, ↓reduceDIte, Qtot, map_mul]
      have h1 := mul_div_mul_right
        (MvPolynomial.eval (Function.uncurry (h * b).1) (Pr ⟨i.val, hi⟩))
        (MvPolynomial.eval (Function.uncurry (h * b).1) Qu) hQtb.2
      have h2 := mul_div_mul_right
        (MvPolynomial.eval (Function.uncurry h.1) (Pr ⟨i.val, hi⟩))
        (MvPolynomial.eval (Function.uncurry h.1) Qu) hQt.2
      rw [h1, h2]
      exact hPr_inv h b hb hQt.1 ⟨i.val, hi⟩
    · simp only [Ptot, hi, ↓reduceDIte, Qtot, map_mul, map_pow]
      rw [hFnum _ hQtb.1, hFnum _ hQt.1]
      have hfun : (fun r => MvPolynomial.eval (Function.uncurry (h * b).1) (Pr r) /
          MvPolynomial.eval (Function.uncurry (h * b).1) Qu) =
        (fun r => MvPolynomial.eval (Function.uncurry h.1) (Pr r) /
          MvPolynomial.eval (Function.uncurry h.1) Qu) := funext (hPr_inv h b hb hQt.1)
      rw [hfun]
      have hfne : MvPolynomial.eval (fun r => MvPolynomial.eval (Function.uncurry h.1) (Pr r) /
          MvPolynomial.eval (Function.uncurry h.1) Qu) fPolyK ≠ 0 := by
        have := hQt.2; rw [hFnum _ hQt.1] at this; exact right_ne_zero_of_mul this
      have hq1 := hQt.1; have hq2 := hQtb.1
      rw [pow_succ, pow_succ]
      generalize hq1v : MvPolynomial.eval (Function.uncurry h.1) Qu = q1v at hq1 ⊢
      generalize hq2v : MvPolynomial.eval (Function.uncurry (h * b).1) Qu = q2v at hq2 ⊢
      generalize hfv : MvPolynomial.eval (fun r => MvPolynomial.eval (Function.uncurry h.1)
        (Pr r) / q1v) fPolyK = fv at hfne ⊢
      field_simp [hq1, hq2, hfne]
  have hQtot_on_X : ∀ h : SL n, (QuotientGroup.mk h : Flag n) ∈ X →
      MvPolynomial.eval (Function.uncurry h.1) Qtot ≠ 0 := by
    intro h ⟨hB, hC⟩
    obtain ⟨hQne, z, hz_eq, hmk⟩ := hMu_rep h hB
    have hMC : (QuotientGroup.mk (MuSL z) : Flag n) ∈ conjBorelOrbit gw (QuotientGroup.mk gy) := by
      rwa [hmk]
    have hpm := ((mem_gl_bruhat_iff_minors y0 _).mp ((hCy_eq (MuSL z)).mp hMC)).1
    have hfne : MvPolynomial.eval z fPoly ≠ 0 := by
      simp only [fPoly, map_prod, eval_prinMinorPoly, hWyMu_eval]
      exact Finset.prod_ne_zero_iff.mpr fun j _ => hpm j
    simp only [Qtot, map_mul]
    refine mul_ne_zero hQne ?_
    rw [hFnum _ hQne]
    have hfun : (fun r : Fin k => MvPolynomial.eval (Function.uncurry h.1) (Pr r) /
        MvPolynomial.eval (Function.uncurry h.1) Qu) = (fun r : Fin k => z r.castSucc) :=
      funext fun r => (hz_eq r).symm
    rw [hfun, hfPolyK_eval]
    exact mul_ne_zero (pow_ne_zero _ hQne) hfne
  have hφ_eval : ∀ h : SL n, (QuotientGroup.mk h : Flag n) ∈ X → ∀ i,
      φ (QuotientGroup.mk h) i =
        MvPolynomial.eval (Function.uncurry h.1) (Ptot i) /
          MvPolynomial.eval (Function.uncurry h.1) Qtot := by
    intro h hh i
    simp only [φ]
    set h' := Quotient.out (QuotientGroup.mk h : Flag n)
    have hmk : (QuotientGroup.mk h' : Flag n) = QuotientGroup.mk h := Quotient.out_eq _
    have hrel : h⁻¹ * h' ∈ borelSubgroup n := QuotientGroup.eq.mp hmk.symm
    have heq : h * (h⁻¹ * h') = h' := mul_inv_cancel_left h h'
    change MvPolynomial.eval (Function.uncurry h'.1) (Ptot i) /
      MvPolynomial.eval (Function.uncurry h'.1) Qtot = _
    rw [← heq]
    exact hPtot_inv h (h⁻¹ * h') hrel (hQtot_on_X h hh) i
  refine ⟨k + 1, V, hV_closed, φ, ψ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- x ∈ X → φ x ∈ V ∧ ψ (φ x) = x
    intro q hq
    rcases QuotientGroup.mk_surjective q with ⟨h, rfl⟩
    obtain ⟨hQne, z, hz_eq, hmk⟩ := hMu_rep h hq.1
    have hQt := hQtot_on_X h hq
    have hφ_cast : ∀ r : Fin k, φ (QuotientGroup.mk h) r.castSucc = z r.castSucc := by
      intro r
      rw [hφ_eval h hq r.castSucc]
      dsimp only [Ptot]
      rw [dif_pos (show r.castSucc.val < k from r.isLt)]
      simp only [Qtot, map_mul]
      have hFn : MvPolynomial.eval (Function.uncurry h.1) Fnum ≠ 0 := by
        simp only [Qtot, map_mul, mul_ne_zero_iff] at hQt; exact hQt.2
      rw [hz_eq r, show (⟨(r.castSucc).val, r.isLt⟩ : Fin k) = r from Fin.ext rfl]
      exact mul_div_mul_right (MvPolynomial.eval (Function.uncurry h.1) (Pr r))
        (MvPolynomial.eval (Function.uncurry h.1) Qu) hFn
    have hMu_same : MuSL (φ (QuotientGroup.mk h)) = MuSL z := by
      apply Subtype.ext
      show MuMat (φ (QuotientGroup.mk h)) = MuMat z
      rw [hMu_eq, hMu_eq]
      congr 2; ext a j
      change MvPolynomial.eval (φ (QuotientGroup.mk h)) (LuPoly a j) =
        MvPolynomial.eval z (LuPoly a j)
      dsimp only [LuPoly]
      split_ifs with h1 h2
      · rw [map_one, map_one]
      · simp only [MvPolynomial.eval_X]; exact hφ_cast _
      · rw [map_zero, map_zero]
    have hψφ : ψ (φ (QuotientGroup.mk h)) = QuotientGroup.mk h :=
      (congrArg QuotientGroup.mk hMu_same).trans hmk
    refine ⟨(hV_iff _).mpr ⟨?_, ?_⟩, hψφ⟩
    · rw [hφ_eval h hq (Fin.last k)]
      simp only [Ptot, Fin.val_last, lt_irrefl, ↓reduceDIte, Qtot, map_mul, map_pow]
      rw [hfPoly_indep _ z hφ_cast, ← hfPolyK_eval z]
      rw [hFnum _ hQne]
      have hfun : (fun r : Fin k => MvPolynomial.eval (Function.uncurry h.1) (Pr r) /
          MvPolynomial.eval (Function.uncurry h.1) Qu) = (fun r : Fin k => z r.castSucc) :=
        funext fun r => (hz_eq r).symm
      rw [hfun]
      have hfne : MvPolynomial.eval (fun r : Fin k => z r.castSucc) fPolyK ≠ 0 := by
        simp only [Qtot, map_mul, mul_ne_zero_iff] at hQt
        have := hQt.2; rw [hFnum _ hQne, hfun] at this; exact right_ne_zero_of_mul this
      rw [pow_succ]
      generalize hq_v : MvPolynomial.eval (Function.uncurry h.1) Qu = qv at hQne ⊢
      generalize hf_v : MvPolynomial.eval (fun r : Fin k => z r.castSucc) fPolyK = fv at hfne ⊢
      field_simp [hQne, hfne]
    · intro j a hja hy
      have hMC : (QuotientGroup.mk (MuSL (φ (QuotientGroup.mk h))) : Flag n) ∈
          conjBorelOrbit gw (QuotientGroup.mk gy) := by
        rw [hMu_same, hmk]; exact hq.2
      exact ((mem_gl_bruhat_iff_minors y0 _).mp ((hCy_eq _).mp hMC)).2 j a hja hy
  · -- z ∈ V → ψ z ∈ X ∧ φ (ψ z) = z
    intro z hz
    obtain ⟨h1, h2⟩ := (hV_iff z).mp hz
    have hfne : MvPolynomial.eval z fPoly ≠ 0 :=
      right_ne_zero_of_mul (by rw [h1]; exact one_ne_zero)
    have hpm_y : ∀ j : Fin n, prinMinor (permMat y0⁻¹ * (permMat w⁻¹ * MuMat z)) j ≠ 0 := by
      simp only [fPoly, map_prod, eval_prinMinorPoly, hWyMu_eval] at hfne
      exact fun j => Finset.prod_ne_zero_iff.mp hfne j (Finset.mem_univ j)
    have hψB : ψ z ∈ borelOrbit (QuotientGroup.mk gx) := by
      apply (hBx_eq (MuSL z)).mpr
      obtain ⟨hb1, hdb1⟩ := upperTri_of_conj_lowerUnitri u (hLu_uni z) (hLu_zero z)
      refine ⟨permMat u * LuPoly.map (MvPolynomial.eval z) * permMat u⁻¹,
        Matrix.diagonal (signDiag u), hb1, by rw [hdb1]; exact one_ne_zero,
        upperTri_diagonal _,
        by rw [Matrix.det_diagonal, prod_signDiag hn]; exact_mod_cast (Equiv.Perm.sign u).ne_zero,
        ?_⟩
      show MuMat z = _
      rw [hMu_eq]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (permMat u⁻¹), permMat_inv_mul, Matrix.one_mul]
    have hψC : ψ z ∈ conjBorelOrbit gw (QuotientGroup.mk gy) :=
      (hCy_eq (MuSL z)).mpr ((mem_gl_bruhat_iff_minors y0 _).mpr ⟨hpm_y, h2⟩)
    have hψX : ψ z ∈ X := ⟨hψB, hψC⟩
    refine ⟨hψX, ?_⟩
    obtain ⟨hQne, hzR⟩ := hMu_zRaw z
    have hQt := hQtot_on_X (MuSL z) hψX
    ext i
    rw [hφ_eval (MuSL z) hψX i]
    by_cases hi : i.val < k
    · simp only [Ptot, hi, ↓reduceDIte, Qtot, map_mul]
      have hFn : MvPolynomial.eval (Function.uncurry (MuSL z).1) Fnum ≠ 0 := by
        simp only [Qtot, map_mul, mul_ne_zero_iff] at hQt; exact hQt.2
      have : MvPolynomial.eval (Function.uncurry (MuSL z).1) (Pr ⟨i.val, hi⟩) *
          MvPolynomial.eval (Function.uncurry (MuSL z).1) Fnum /
          (MvPolynomial.eval (Function.uncurry (MuSL z).1) Qu *
            MvPolynomial.eval (Function.uncurry (MuSL z).1) Fnum) =
          zRaw (MuSL z) ⟨i.val, hi⟩ :=
        mul_div_mul_right
          (MvPolynomial.eval (Function.uncurry (MuSL z).1) (Pr ⟨i.val, hi⟩))
          (MvPolynomial.eval (Function.uncurry (MuSL z).1) Qu) hFn
      rw [this, hzR ⟨i.val, hi⟩]
      rfl
    · have hi_eq : i = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
      subst hi_eq
      simp only [Ptot, Fin.val_last, lt_irrefl, ↓reduceDIte, Qtot, map_mul, map_pow]
      rw [hFnum _ hQne]
      have hfun : (fun r : Fin k => MvPolynomial.eval (Function.uncurry (MuSL z).1) (Pr r) /
          MvPolynomial.eval (Function.uncurry (MuSL z).1) Qu) = (fun r : Fin k => z r.castSucc) :=
        funext hzR
      rw [hfun, hfPolyK_eval, pow_succ]
      have hcalc : z (Fin.last k) = (MvPolynomial.eval z fPoly)⁻¹ :=
        eq_inv_of_mul_eq_one_left h1
      rw [hcalc]
      generalize hq_v : MvPolynomial.eval (Function.uncurry (MuSL z).1) Qu = qv at hQne ⊢
      generalize hf_v : MvPolynomial.eval z fPoly = fv at hfne ⊢
      field_simp [hQne, hfne]
  · exact continuousOn_flag_of_rational Ptot Qtot hQtot_on_X hQtot_sat hPtot_inv hφ_eval
  · -- ContinuousOn ψ V (polynomial lift to SL n composed with mk)
    let _ : TopologicalSpace (Fin (k + 1) → ℂ) := affineZariski (Fin (k + 1))
    let _ : TopologicalSpace (SL n) := slZariski n
    let _ : TopologicalSpace (Flag n) := flagZariski n
    have hcont_Mu : @Continuous (Fin (k + 1) → ℂ) (SL n)
        (affineZariski (Fin (k + 1))) (slZariski n) MuSL := by
      rw [slZariski, continuous_induced_rng]
      exact continuous_poly_map (fun ij : Fin n × Fin n => MuPoly ij.1 ij.2)
    have hcont_mk : @Continuous (SL n) (Flag n) (slZariski n) (flagZariski n)
        QuotientGroup.mk := continuous_coinduced_rng
    exact (hcont_mk.comp hcont_Mu).continuousOn
  · exact regular_pullback_of_rational Ptot Qtot hQtot_on_X hφ_eval
  · exact regular_pullback_of_poly_lift MuSL (fun ij => MuPoly ij.1 ij.2)
      (fun _ _ _ => rfl) (fun _ _ => rfl)

/-! ### Section 5: Irreducibility and Krull dimension of affine Zariski sets -/

private lemma exists_eval_ne_zero {k : ℕ} (p : MvPolynomial (Fin k) ℂ) (hp : p ≠ 0) :
    ∃ x : Fin k → ℂ, MvPolynomial.eval x p ≠ 0 := by
  let _ : Infinite ℂ := Infinite.of_injective Nat.cast Nat.cast_injective
  by_contra h
  apply hp
  apply MvPolynomial.funext
  intro x
  rw [map_zero]
  exact by_contra fun hne => h ⟨x, hne⟩

private lemma isIrreducible_affineZariski_univ (k : ℕ) :
    @IsIrreducible (Fin k → ℂ) (affineZariski (Fin k)) Set.univ := by
  let _ : TopologicalSpace (Fin k → ℂ) := affineZariski (Fin k)
  refine ⟨Set.univ_nonempty, ?_⟩
  intro U V hU hV ⟨x, _, hxU⟩ ⟨y, _, hyV⟩
  have hUc := hU.isClosed_compl
  have hVc := hV.isClosed_compl
  rw [isClosed_affineZariski_iff] at hUc hVc
  rcases hUc with ⟨FU, hFU⟩
  rcases hVc with ⟨FV, hFV⟩
  have hexU : ∃ p ∈ FU, MvPolynomial.eval x p ≠ 0 := by
    by_contra h
    have : x ∈ Uᶜ := hFU.symm ▸ fun p hp => by_contra fun hne => h ⟨p, hp, hne⟩
    exact this hxU
  have hexV : ∃ q ∈ FV, MvPolynomial.eval y q ≠ 0 := by
    by_contra h
    have : y ∈ Vᶜ := hFV.symm ▸ fun q hq => by_contra fun hne => h ⟨q, hq, hne⟩
    exact this hyV
  rcases hexU with ⟨p, hpU, hpx⟩
  rcases hexV with ⟨q, hqV, hqy⟩
  have hp0 : p ≠ 0 := fun h0 => hpx (by simp [h0])
  have hq0 : q ≠ 0 := fun h0 => hqy (by simp [h0])
  obtain ⟨z, hz⟩ := exists_eval_ne_zero (p * q) (mul_ne_zero hp0 hq0)
  rw [map_mul] at hz
  refine ⟨z, Set.mem_univ z, ?_, ?_⟩
  · by_contra hzU
    have hzc : z ∈ Uᶜ := hzU
    rw [hFU] at hzc
    exact left_ne_zero_of_mul hz (hzc p hpU)
  · by_contra hzV
    have hzc : z ∈ Vᶜ := hzV
    rw [hFV] at hzc
    exact right_ne_zero_of_mul hz (hzc q hqV)

private lemma isIrreducible_nonvanishing {k : ℕ} (g : MvPolynomial (Fin k) ℂ)
    (hne : ∃ x : Fin k → ℂ, MvPolynomial.eval x g ≠ 0) :
    @IsIrreducible (Fin k → ℂ) (affineZariski (Fin k))
      {x | MvPolynomial.eval x g ≠ 0} := by
  let _ : TopologicalSpace (Fin k → ℂ) := affineZariski (Fin k)
  refine ⟨hne, ?_⟩
  have huniv : IsPreirreducible (Set.univ : Set (Fin k → ℂ)) :=
    (isIrreducible_affineZariski_univ k).isPreirreducible
  exact huniv.open_subset (isOpen_nonvanishing g) (Set.subset_univ _)

private lemma topologicalKrullDim_affineZariski_le (k : ℕ) :
    @topologicalKrullDim (Fin k → ℂ) (affineZariski (Fin k)) ≤ (k : WithBot ℕ∞) := by
  let _ : TopologicalSpace (Fin k → ℂ) := affineZariski (Fin k)
  have hind : Topology.IsInducing (evalPrime : (Fin k → ℂ) →
      PrimeSpectrum (MvPolynomial (Fin k) ℂ)) := Topology.IsInducing.induced evalPrime
  calc
    topologicalKrullDim (Fin k → ℂ)
      ≤ topologicalKrullDim (PrimeSpectrum (MvPolynomial (Fin k) ℂ)) :=
        hind.topologicalKrullDim_le
    _ = ringKrullDim (MvPolynomial (Fin k) ℂ) :=
        PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (MvPolynomial (Fin k) ℂ)
    _ = ringKrullDim ℂ + (Nat.card (Fin k) : WithBot ℕ∞) :=
        MvPolynomial.ringKrullDim_of_isNoetherianRing
    _ = (k : WithBot ℕ∞) := by
        rw [ringKrullDim_eq_zero_of_field ℂ, zero_add, Nat.card_eq_fintype_card,
          Fintype.card_fin]

private lemma mem_irreducibleComponents_of_union_two {α : Type*} [TopologicalSpace α]
    {Z₁ Z₂ : Set α} (hZ₁_cl : IsClosed Z₁) (hZ₂_cl : IsClosed Z₂)
    (hZ₁_ir : IsIrreducible Z₁) (_hZ₂_ir : IsIrreducible Z₂)
    (hcov : Z₁ ∪ Z₂ = Set.univ) (h12 : ¬ Z₁ ⊆ Z₂) :
    Z₁ ∈ irreducibleComponents α := by
  refine ⟨hZ₁_ir, ?_⟩
  intro K hK hZ₁K
  have hKcov : K ⊆ Z₁ ∪ Z₂ := hcov ▸ Set.subset_univ K
  by_contra hnot1
  have hu : (K ∩ Z₁ᶜ).Nonempty := by
    by_contra hemp
    exact hnot1 fun x hx => by_contra fun hx1 => hemp ⟨x, hx, hx1⟩
  have hv : (K ∩ Z₂ᶜ).Nonempty := by
    by_contra hemp
    have hK2 : K ⊆ Z₂ := fun x hx => by_contra fun hx2 => hemp ⟨x, hx, hx2⟩
    exact h12 (hZ₁K.trans hK2)
  rcases hK.isPreirreducible Z₁ᶜ Z₂ᶜ hZ₁_cl.isOpen_compl hZ₂_cl.isOpen_compl hu hv with
    ⟨x, hxK, hx1, hx2⟩
  rcases hKcov hxK with h1 | h2
  · exact hx1 h1
  · exact hx2 h2

private lemma irreducibleComponents_homeo {α β : Type*}
    [tα : TopologicalSpace α] [tβ : TopologicalSpace β]
    (e : α ≃ₜ β) {Z : Set α} (hZ : Z ∈ irreducibleComponents α) :
    e '' Z ∈ irreducibleComponents β := by
  refine ⟨hZ.1.image e e.continuous.continuousOn, ?_⟩
  intro K hK hZK
  have hpre_ir : IsIrreducible (e.symm '' K) := hK.image e.symm e.symm.continuous.continuousOn
  have hsub : Z ⊆ e.symm '' K := by
    intro x hx
    exact ⟨e x, hZK ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
  have hle : e.symm '' K ⊆ Z := hZ.2 hpre_ir hsub
  intro y hy
  exact ⟨e.symm y, hle ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩

/-! ### Section 6: Explicit `SL_5(ℂ)` non-equidimensional counterexample -/

private def w5 : Equiv.Perm (Fin 5) := Equiv.swap 0 4 * Equiv.swap 2 3

private def y5 : Equiv.Perm (Fin 5) := Equiv.swap 0 4

private lemma w5_val : w5 0 = 4 ∧ w5 1 = 1 ∧ w5 2 = 3 ∧ w5 3 = 2 ∧ w5 4 = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private lemma y5_val : y5 0 = 4 ∧ y5 1 = 1 ∧ y5 2 = 2 ∧ y5 3 = 3 ∧ y5 4 = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private lemma w5_inv : w5⁻¹ = w5 := by
  ext i; fin_cases i <;> rfl

private lemma w5_sign : Equiv.Perm.sign w5 = 1 := by
  rw [w5, map_mul, Equiv.Perm.sign_swap (by omega : (0 : Fin 5) ≠ 4),
    Equiv.Perm.sign_swap (by omega : (2 : Fin 5) ≠ 3)]
  rfl

private lemma w5_det : (permMat w5).det = 1 := by
  rw [permMat_det, w5_sign]; simp

private lemma y5_sign : Equiv.Perm.sign y5 = -1 := by
  rw [y5, Equiv.Perm.sign_swap (by omega : (0 : Fin 5) ≠ 4)]

private def d5Neg : Fin 5 → ℂ := ![(-1 : ℂ), 1, 1, 1, 1]

private lemma d5Neg_det : (Matrix.diagonal d5Neg).det = -1 := by
  rw [Matrix.det_diagonal, Fin.prod_univ_five]
  simp [d5Neg]

private def gW5 : SL 5 := ⟨permMat w5, w5_det⟩

private lemma gW5_isWeylLift : isWeylLift w5 gW5 :=
  ⟨fun _ => 1, fun _ _ => rfl⟩

private def yp5 : SL 5 :=
  ⟨Matrix.diagonal d5Neg * permMat y5, by
    rw [Matrix.det_mul, d5Neg_det, permMat_det, y5_sign]; norm_num⟩

private def vp5 : SL 5 := gW5 * yp5

private def L5 (a b1 b2 b3 e1 e2 e3 f : ℂ) : Matrix (Fin 5) (Fin 5) ℂ :=
  !![1, 0, 0, 0, 0;
     e1, 1, 0, 0, 0;
     e3, 0, 1, 0, 0;
     e2, 0, f, 1, 0;
     a, b1, b2, b3, 1]

private def M5 (a b1 b2 b3 e1 e2 e3 f : ℂ) : Matrix (Fin 5) (Fin 5) ℂ :=
  permMat w5 * L5 a b1 b2 b3 e1 e2 e3 f

private lemma L5_lowerUnitri (a b1 b2 b3 e1 e2 e3 f : ℂ) :
    LowerUnitri (L5 a b1 b2 b3 e1 e2 e3 f) := by
  constructor
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [L5]
  · intro i
    fin_cases i <;> simp [L5]

private lemma L5_zero_noninv (a b1 b2 b3 e1 e2 e3 f : ℂ) :
    ∀ j r : Fin 5, j < r → w5 j < w5 r → L5 a b1 b2 b3 e1 e2 e3 f r j = 0 := by
  intro j r hjr hw
  have ⟨hw0, hw1, hw2, hw3, hw4⟩ := w5_val
  fin_cases j <;> fin_cases r <;> simp_all [L5]

private lemma M5_det (a b1 b2 b3 e1 e2 e3 f : ℂ) :
    (M5 a b1 b2 b3 e1 e2 e3 f).det = 1 := by
  rw [M5, Matrix.det_mul, w5_det, lowerUnitri_det (L5_lowerUnitri _ _ _ _ _ _ _ _), mul_one]

private def M5SL (a b1 b2 b3 e1 e2 e3 f : ℂ) : SL 5 :=
  ⟨M5 a b1 b2 b3 e1 e2 e3 f, M5_det a b1 b2 b3 e1 e2 e3 f⟩

private lemma w5_mul_w5 : permMat w5 * permMat w5 = 1 := by
  rw [permMat_mul, show w5 * w5 = 1 from by ext i; fin_cases i <;> rfl, permMat_one]

private lemma w5_mul_M5 (a b1 b2 b3 e1 e2 e3 f : ℂ) :
    permMat w5 * M5 a b1 b2 b3 e1 e2 e3 f = L5 a b1 b2 b3 e1 e2 e3 f := by
  rw [M5, ← Matrix.mul_assoc, w5_mul_w5, Matrix.one_mul]

private lemma L5_mem_y5_bruhat_mp {a b1 b2 b3 e1 e2 e3 f : ℂ}
    {bL bR : Matrix (Fin 5) (Fin 5) ℂ}
    (hbL : UpperTri bL) (hdL : bL.det ≠ 0) (hbR : UpperTri bR) (hdR : bR.det ≠ 0)
    (heq : L5 a b1 b2 b3 e1 e2 e3 f = bL * permMat y5 * bR) :
    a ≠ 0 ∧ a - e1 * b1 ≠ 0 ∧ a - e3 * b2 ≠ 0 ∧ a - e2 * b3 ≠ 0 ∧
      e2 * b1 = 0 ∧ e3 * b1 = 0 ∧ f * a = e2 * b2 := by
  have ⟨hy0, hy1, hy2, hy3, hy4⟩ := y5_val
  have entry : ∀ i j : Fin 5,
      L5 a b1 b2 b3 e1 e2 e3 f i j = ∑ k : Fin 5, bL i (y5 k) * bR k j := fun i j => by
    have h := congrFun (congrFun heq i) j
    rw [Matrix.mul_apply] at h
    simpa only [mul_permMat_apply] using h
  have hL0 : ∀ i j : Fin 5, j < i → bL i j = 0 := hbL
  have hR0 : ∀ i j : Fin 5, j < i → bR i j = 0 := hbR
  have hLne : ∀ i : Fin 5, bL i i ≠ 0 := upperTri_diag_ne_zero hbL hdL
  have hRne : ∀ i : Fin 5, bR i i ≠ 0 := upperTri_diag_ne_zero hbR hdR
  have h4 : ∀ j : Fin 5, L5 a b1 b2 b3 e1 e2 e3 f 4 j = bL 4 4 * bR 0 j := by
    intro j
    rw [entry 4 j, Fin.sum_univ_five, hy0, hy1, hy2, hy3, hy4]
    simp [hL0 4 0 (by omega), hL0 4 1 (by omega), hL0 4 2 (by omega), hL0 4 3 (by omega)]
  have h40 : a = bL 4 4 * bR 0 0 := by simpa [L5] using h4 0
  have h41 : b1 = bL 4 4 * bR 0 1 := by simpa [L5] using h4 1
  have h42 : b2 = bL 4 4 * bR 0 2 := by simpa [L5] using h4 2
  have h43 : b3 = bL 4 4 * bR 0 3 := by simpa [L5] using h4 3
  have ha : a ≠ 0 := by rw [h40]; exact mul_ne_zero (hLne 4) (hRne 0)
  have h3 : ∀ j : Fin 5, L5 a b1 b2 b3 e1 e2 e3 f 3 j =
      bL 3 4 * bR 0 j + bL 3 3 * bR 3 j := by
    intro j
    rw [entry 3 j, Fin.sum_univ_five, hy0, hy1, hy2, hy3, hy4]
    simp [hL0 3 0 (by omega), hL0 3 1 (by omega), hL0 3 2 (by omega)]
  have h30 : e2 = bL 3 4 * bR 0 0 := by
    have := h3 0; simpa [L5, hR0 3 0 (by omega)] using this
  have h31 : (0 : ℂ) = bL 3 4 * bR 0 1 := by
    have := h3 1; simpa [L5, hR0 3 1 (by omega)] using this
  have h32 : f = bL 3 4 * bR 0 2 := by
    have := h3 2; simpa [L5, hR0 3 2 (by omega)] using this
  have h33 : (1 : ℂ) = bL 3 4 * bR 0 3 + bL 3 3 * bR 3 3 := by
    have := h3 3; simpa [L5] using this
  have h2 : ∀ j : Fin 5, L5 a b1 b2 b3 e1 e2 e3 f 2 j =
      bL 2 4 * bR 0 j + bL 2 2 * bR 2 j + bL 2 3 * bR 3 j := by
    intro j
    rw [entry 2 j, Fin.sum_univ_five, hy0, hy1, hy2, hy3, hy4]
    simp [hL0 2 0 (by omega), hL0 2 1 (by omega), add_assoc]
  have h20 : e3 = bL 2 4 * bR 0 0 := by
    have := h2 0; simpa [L5, hR0 2 0 (by omega), hR0 3 0 (by omega)] using this
  have h21 : (0 : ℂ) = bL 2 4 * bR 0 1 := by
    have := h2 1; simpa [L5, hR0 2 1 (by omega), hR0 3 1 (by omega)] using this
  have h22 : (1 : ℂ) = bL 2 4 * bR 0 2 + bL 2 2 * bR 2 2 := by
    have := h2 2; simpa [L5, hR0 3 2 (by omega)] using this
  have h10 : e1 = bL 1 4 * bR 0 0 := by
    have := entry 1 0; rw [Fin.sum_univ_five, hy0, hy1, hy2, hy3, hy4] at this
    simpa [L5, hL0 1 0 (by omega), hR0 1 0 (by omega), hR0 2 0 (by omega),
      hR0 3 0 (by omega), hR0 4 0 (by omega)] using this
  have h11 : (1 : ℂ) = bL 1 4 * bR 0 1 + bL 1 1 * bR 1 1 := by
    have := entry 1 1; rw [Fin.sum_univ_five, hy0, hy1, hy2, hy3, hy4] at this
    simpa [L5, hL0 1 0 (by omega), hR0 2 1 (by omega),
      hR0 3 1 (by omega), hR0 4 1 (by omega)] using this
  refine ⟨ha, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : a - e1 * b1 = a * (bL 1 1 * bR 1 1) := by
      rw [h40, h10, h41]; linear_combination bL 4 4 * bR 0 0 * h11
    rw [this]; exact mul_ne_zero ha (mul_ne_zero (hLne 1) (hRne 1))
  · have : a - e3 * b2 = a * (bL 2 2 * bR 2 2) := by
      rw [h40, h20, h42]; linear_combination bL 4 4 * bR 0 0 * h22
    rw [this]; exact mul_ne_zero ha (mul_ne_zero (hLne 2) (hRne 2))
  · have : a - e2 * b3 = a * (bL 3 3 * bR 3 3) := by
      rw [h40, h30, h43]; linear_combination bL 4 4 * bR 0 0 * h33
    rw [this]; exact mul_ne_zero ha (mul_ne_zero (hLne 3) (hRne 3))
  · rw [h30, h41]; linear_combination -bR 0 0 * bL 4 4 * h31
  · rw [h20, h41]; linear_combination -bR 0 0 * bL 4 4 * h21
  · rw [h32, h40, h30, h42]; ring

private lemma L5_mem_y5_bruhat_mpr {a b1 b2 b3 e1 e2 e3 f : ℂ}
    (ha : a ≠ 0) (hd1 : a - e1 * b1 ≠ 0) (hd2 : a - e3 * b2 ≠ 0) (hd3 : a - e2 * b3 ≠ 0)
    (he2b1 : e2 * b1 = 0) (he3b1 : e3 * b1 = 0) (hf : f * a = e2 * b2) :
    ∃ bL bR : Matrix (Fin 5) (Fin 5) ℂ,
      UpperTri bL ∧ bL.det ≠ 0 ∧ UpperTri bR ∧ bR.det ≠ 0 ∧
        L5 a b1 b2 b3 e1 e2 e3 f = bL * permMat y5 * bR := by
  let d1 := a - e1 * b1
  let d2 := a - e3 * b2
  let d3 := a - e2 * b3
  let v0 := -b1 / d1
  let v1 := (-b2 + v0 * e1 * b2) / d2
  let v2 := (-b3 + v0 * e1 * b3 + v1 * e3 * b3) / d3
  let s := -(a * a) / (d1 * d2 * d3)
  let bL : Matrix (Fin 5) (Fin 5) ℂ :=
    !![1, v0, v1, v2, a⁻¹;
       0, 1, 0, 0, e1 / a;
       0, 0, 1, 0, e3 / a;
       0, 0, 0, 1, e2 / a;
       0, 0, 0, 0, 1]
  let bR : Matrix (Fin 5) (Fin 5) ℂ :=
    !![a, b1, b2, b3, 1;
       0, d1 / a, -e1 * b2 / a, -e1 * b3 / a, -e1 / a;
       0, 0, d2 / a, -e3 * b3 / a, -e3 / a;
       0, 0, 0, d3 / a, -e2 / a;
       0, 0, 0, 0, s]
  have hbL : UpperTri bL := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [bL]
  have hbR : UpperTri bR := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [bR]
  have hdbL : bL.det ≠ 0 := by
    rw [upperTri_det hbL, Fin.prod_univ_five]; simp [bL]
  have hdbR : bR.det ≠ 0 := by
    rw [upperTri_det hbR, Fin.prod_univ_five]
    dsimp only [bR, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.head_cons]
    have hs_ne : s ≠ 0 := by
      simp only [s]; exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero ha ha))
        (mul_ne_zero (mul_ne_zero hd1 hd2) hd3)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha (div_ne_zero hd1 ha))
      (div_ne_zero hd2 ha)) (div_ne_zero hd3 ha)) hs_ne
  refine ⟨bL, bR, hbL, hdbL, hbR, hdbR, ?_⟩
  have hv0 : v0 * d1 = -b1 := div_mul_cancel₀ _ hd1
  have hv1 : v1 * d2 = -b2 + v0 * e1 * b2 := div_mul_cancel₀ _ hd2
  have hv2 : v2 * d3 = -b3 + v0 * e1 * b3 + v1 * e3 * b3 := div_mul_cancel₀ _ hd3
  have h04 : a⁻¹ + v0 * (-e1 / a) + v1 * (-e3 / a) + v2 * (-e2 / a) + s = 0 := by
    have : (a⁻¹ + v0 * (-e1 / a) + v1 * (-e3 / a) + v2 * (-e2 / a) + s) *
        (a * d1 * d2 * d3) = 0 := by
      have hs : s * (d1 * d2 * d3) = -(a * a) :=
        div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero hd1 hd2) hd3)
      have haa : a⁻¹ * a = 1 := inv_mul_cancel₀ ha
      have h1 : (-e1 / a) * a = -e1 := div_mul_cancel₀ _ ha
      have h2 : (-e3 / a) * a = -e3 := div_mul_cancel₀ _ ha
      have h3 : (-e2 / a) * a = -e2 := div_mul_cancel₀ _ ha
      have hexp : (a⁻¹ + v0 * (-e1 / a) + v1 * (-e3 / a) + v2 * (-e2 / a) + s) *
          (a * d1 * d2 * d3) =
          (d1 * d2 * d3) - (v0 * d1) * e1 * (d2 * d3) - (v1 * d2) * e3 * (d1 * d3) -
          (v2 * d3) * e2 * (d1 * d2) + a * (s * (d1 * d2 * d3)) := by
        linear_combination d1 * d2 * d3 * haa + v0 * d1 * d2 * d3 * h1 +
          v1 * d1 * d2 * d3 * h2 + v2 * d1 * d2 * d3 * h3
      rw [hexp, hs, hv0, hv1, hv2]
      have hd1e : d1 + e1 * b1 = a := by dsimp [d1]; ring
      have hd2e : d2 + e3 * b2 = a := by dsimp [d2]; ring
      have hsub1 : (-b2 + v0 * e1 * b2) * d1 = -b2 * a := by
        linear_combination e1 * b2 * hv0 - b2 * hd1e
      have hsub2 : (-b3 + v0 * e1 * b3 + v1 * e3 * b3) * (d1 * d2) = -b3 * a * a := by
        linear_combination d1 * e3 * b3 * hv1 + (e1 * b3 * d2 + e1 * b2 * e3 * b3) * hv0 +
          (-b3 * d2 - e3 * b2 * b3) * hd1e - b3 * a * hd2e
      have hsub3 : d1 * d2 * d3 - (-b1) * e1 * (d2 * d3) = a * d2 * d3 := by
        dsimp [d1]; ring
      have hfin : a * d2 * d3 - (-b2 * a) * e3 * d3 = a * a * d3 := by
        dsimp [d2]; ring
      have hfin2 : a * a * d3 - (-b3 * a * a) * e2 + a * -(a * a) = 0 := by
        dsimp [d3]; ring
      linear_combination hsub3 - e3 * d3 * hsub1 - e2 * hsub2 + hfin + hfin2
    exact (mul_eq_zero.mp this).resolve_right
      (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hd1) hd2) hd3)
  have ⟨hy0, hy1, hy2, hy3, hy4⟩ := y5_val
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_five]
  simp only [mul_permMat_apply, hy0, hy1, hy2, hy3, hy4]
  have hba : a⁻¹ * a = 1 := inv_mul_cancel₀ ha
  have hd1e : d1 + e1 * b1 = a := by dsimp [d1]; ring
  have hd2e : d2 + e3 * b2 = a := by dsimp [d2]; ring
  have hd3e : d3 + e2 * b3 = a := by dsimp [d3]; ring
  fin_cases i <;> fin_cases j <;> simp [L5, bL, bR]
  · exact hba.symm
  · field_simp [ha]; linear_combination -hv0
  · field_simp [ha]; linear_combination -hv1
  · field_simp [ha]; linear_combination -hv2
  · linear_combination -h04
  · rw [div_mul_cancel₀ _ ha]
  · field_simp [ha]; linear_combination -hd1e
  · field_simp [ha]; ring
  · field_simp [ha]; ring
  · ring
  · rw [div_mul_cancel₀ _ ha]
  · rcases mul_eq_zero.mp he3b1 with h | h <;> simp [h]
  · field_simp [ha]; linear_combination -hd2e
  · field_simp [ha]; ring
  · ring
  · rw [div_mul_cancel₀ _ ha]
  · rcases mul_eq_zero.mp he2b1 with h | h <;> simp [h]
  · field_simp [ha]; exact hf
  · field_simp [ha]; linear_combination -hd3e
  · ring

private lemma isIrreducible_of_subtype_image {α : Type*} [TopologicalSpace α]
    {T : Set α} {S : Set T} (h : IsIrreducible (Subtype.val '' S)) : IsIrreducible S := by
  refine ⟨?_, ?_⟩
  · rcases h.nonempty with ⟨_, ⟨x, hx, rfl⟩⟩; exact ⟨x, hx⟩
  · intro u v hu hv ⟨x, hxS, hxu⟩ ⟨y, hyS, hyv⟩
    rw [isOpen_induced_iff] at hu hv
    rcases hu with ⟨U, hU, rfl⟩
    rcases hv with ⟨V, hV, rfl⟩
    rcases h.isPreirreducible U V hU hV ⟨x.1, ⟨x, hxS, rfl⟩, hxu⟩
      ⟨y.1, ⟨y, hyS, rfl⟩, hyv⟩ with ⟨_, ⟨z, hzS, rfl⟩, hzU, hzV⟩
    exact ⟨z, hzS, hzU, hzV⟩

private lemma topologicalKrullDim_image_homeo {α β : Type*}
    [TopologicalSpace α] [TopologicalSpace β]
    (e : α ≃ₜ β) (Z : Set α) :
    topologicalKrullDim Z = topologicalKrullDim (↥(e '' Z)) := by
  have h1 : ∀ x : Z, e x.1 ∈ e '' Z := fun x => ⟨x.1, x.2, rfl⟩
  have h2 : ∀ y : ↥(e '' Z), e.symm y.1 ∈ Z := fun y => by
    rcases y.2 with ⟨x, hx, hxy⟩; rw [← hxy, e.symm_apply_apply]; exact hx
  have hf : Topology.IsInducing (fun x : Z => (⟨e x.1, h1 x⟩ : ↥(e '' Z))) := by
    rw [← Topology.IsInducing.subtypeVal.of_comp_iff]
    exact e.isInducing.comp Topology.IsInducing.subtypeVal
  have hg : Topology.IsInducing (fun y : ↥(e '' Z) => (⟨e.symm y.1, h2 y⟩ : Z)) := by
    rw [← Topology.IsInducing.subtypeVal.of_comp_iff]
    exact e.symm.isInducing.comp Topology.IsInducing.subtypeVal
  exact le_antisymm hf.topologicalKrullDim_le hg.topologicalKrullDim_le

private def S7 : Set (Fin 7 → ℂ) := {p |
  p 0 ≠ 0 ∧ p 0 - p 4 * p 1 ≠ 0 ∧ p 0 - p 6 * p 2 ≠ 0 ∧ p 0 - p 5 * p 3 ≠ 0 ∧
    p 5 * p 1 = 0 ∧ p 6 * p 1 = 0}

private noncomputable def g1Poly : MvPolynomial (Fin 6) ℂ :=
  let X6 := @MvPolynomial.X ℂ (Fin 6) _
  X6 0 * (X6 0 - X6 5 * X6 1) * (X6 0 - X6 4 * X6 2)

private lemma d1_krullDim_ge_six :
    let D1 : Set (Fin 6 → ℂ) := {v | MvPolynomial.eval v g1Poly ≠ 0}
    (6 : WithBot ℕ∞) ≤
      @topologicalKrullDim D1 ((affineZariski (Fin 6)).induced Subtype.val) := by
  let _ : TopologicalSpace (Fin 6 → ℂ) := affineZariski (Fin 6)
  let X6 := @MvPolynomial.X ℂ (Fin 6) _
  let D1 : Set (Fin 6 → ℂ) := {v | MvPolynomial.eval v g1Poly ≠ 0}
  let tD1 : TopologicalSpace D1 := (affineZariski (Fin 6)).induced Subtype.val
  let Fset (k : Fin 7) : Set D1 :=
    {v | ∀ j : Fin 6, k.val ≤ j.val → v.1 j = if j.val = 0 then 1 else 0}
  have hF_cl : ∀ k : Fin 7, @IsClosed D1 tD1 (Fset k) := by
    intro k
    have heq : Fset k = ⋂ (j : {j : Fin 6 // k.val ≤ j.val}),
        Subtype.val ⁻¹' {v : Fin 6 → ℂ | MvPolynomial.eval v
          (X6 j.1 - MvPolynomial.C (if j.1.val = 0 then (1 : ℂ) else 0)) = 0} := by
      ext v; simp [Fset, X6, sub_eq_zero]
    rw [heq]
    exact isClosed_iInter fun j =>
      (isClosed_vanishing _).preimage continuous_subtype_val
  have hF_ir : ∀ k : Fin 7, @IsIrreducible D1 tD1 (Fset k) := by
    intro k
    let _ : TopologicalSpace (Fin k.val → ℂ) := affineZariski (Fin k.val)
    let emb : (Fin k.val → ℂ) → (Fin 6 → ℂ) := fun u j =>
      if h : j.val < k.val then u ⟨j.val, h⟩ else if j.val = 0 then 1 else 0
    let embP : Fin 6 → MvPolynomial (Fin k.val) ℂ := fun j =>
      if h : j.val < k.val then MvPolynomial.X ⟨j.val, h⟩
      else MvPolynomial.C (if j.val = 0 then 1 else 0)
    have hemb_eval : ∀ (u : Fin k.val → ℂ) (j : Fin 6),
        MvPolynomial.eval u (embP j) = emb u j := by
      intro u j
      dsimp only [emb, embP]
      by_cases h : j.val < k.val
      · rw [dif_pos h, dif_pos h, MvPolynomial.eval_X]
      · rw [dif_neg h, dif_neg h, MvPolynomial.eval_C]
    have hemb_cont : Continuous emb := by
      have heq : emb = fun u j => MvPolynomial.eval u (embP j) := by
        ext u j; exact (hemb_eval u j).symm
      rw [heq]; exact continuous_poly_map embP
    let gk : MvPolynomial (Fin k.val) ℂ := substPoly embP g1Poly
    let Uk : Set (Fin k.val → ℂ) := {u | MvPolynomial.eval u gk ≠ 0}
    let u0 : Fin k.val → ℂ := fun i => if i.val = 0 then 1 else 0
    have hu0_emb : emb u0 = ![1, 0, 0, 0, 0, 0] := by
      ext j
      dsimp only [emb, u0]
      by_cases h : j.val < k.val
      · rw [dif_pos h]; fin_cases j <;> simp
      · rw [dif_neg h]; fin_cases j <;> simp
    have hu0 : u0 ∈ Uk := by
      change MvPolynomial.eval u0 (substPoly embP g1Poly) ≠ 0
      rw [eval_substPoly]
      have hfun : (fun j => MvPolynomial.eval u0 (embP j)) = ![1, 0, 0, 0, 0, 0] := by
        ext j; rw [hemb_eval, hu0_emb]
      rw [hfun]; simp [g1Poly]
    have hUk_ir : IsIrreducible Uk := isIrreducible_nonvanishing gk ⟨u0, hu0⟩
    have himg : emb '' Uk = Subtype.val '' (Fset k) := by
      ext v; constructor
      · rintro ⟨u, hu, rfl⟩
        have hvD : emb u ∈ D1 := by
          change MvPolynomial.eval (emb u) g1Poly ≠ 0
          have hfun : emb u = fun j => MvPolynomial.eval u (embP j) :=
            funext fun j => (hemb_eval u j).symm
          rw [hfun, ← eval_substPoly]; exact hu
        refine ⟨⟨emb u, hvD⟩, fun j hj => ?_, rfl⟩
        dsimp only [emb]; rw [dif_neg (not_lt_of_ge hj)]
      · rintro ⟨⟨v, hvD⟩, hvF, rfl⟩
        let u : Fin k.val → ℂ := fun i => v ⟨i.val, by omega⟩
        have heq : emb u = v := by
          ext j; dsimp only [emb, u]
          by_cases h : j.val < k.val
          · rw [dif_pos h]
          · rw [dif_neg h]; exact (hvF j (le_of_not_gt h)).symm
        refine ⟨u, ?_, heq⟩
        change MvPolynomial.eval u (substPoly embP g1Poly) ≠ 0
        rw [eval_substPoly]
        have hfun : (fun j => MvPolynomial.eval u (embP j)) = v := by
          ext j; rw [hemb_eval, heq]
        rw [hfun]; exact hvD
    have hsub_ir : IsIrreducible (Subtype.val '' (Fset k)) := by
      rw [← himg]; exact hUk_ir.image emb hemb_cont.continuousOn
    exact isIrreducible_of_subtype_image hsub_ir
  let chain : LTSeries (TopologicalSpace.IrreducibleCloseds D1) :=
    { length := 6
      toFun := fun k => ⟨Fset k, hF_ir k, hF_cl k⟩
      step := fun i => by
        change (⟨Fset i.castSucc, hF_ir i.castSucc, hF_cl i.castSucc⟩ :
            TopologicalSpace.IrreducibleCloseds D1) <
          ⟨Fset i.succ, hF_ir i.succ, hF_cl i.succ⟩
        refine lt_of_le_of_ne ?_ ?_
        · intro v hv j hj
          exact hv j (le_trans (Nat.le_succ i.val) hj)
        · intro heq
          have hset : Fset i.castSucc = Fset i.succ := congrArg SetLike.coe heq
          let w : Fin 6 → ℂ := fun j =>
            if j.val = 0 then (if i.val = 0 then 2 else 1)
            else if j.val = i.val then 1 else 0
          have hwD : w ∈ D1 := by
            change MvPolynomial.eval w g1Poly ≠ 0
            fin_cases i <;> simp [g1Poly, w] <;> norm_num
          have hw_succ : (⟨w, hwD⟩ : D1) ∈ Fset i.succ := by
            intro j hj
            change i.val + 1 ≤ j.val at hj
            have hj0 : j.val ≠ 0 := by omega
            have hji : j.val ≠ i.val := by omega
            change w j = if j.val = 0 then 1 else 0
            dsimp only [w]
            rw [if_neg hj0, if_neg hji, if_neg hj0]
          have hbad := (hset ▸ hw_succ) ⟨i.val, i.isLt⟩ le_rfl
          change w ⟨i.val, i.isLt⟩ = if i.val = 0 then 1 else 0 at hbad
          by_cases hi0 : i.val = 0
          · dsimp only [w] at hbad
            rw [if_pos hi0, if_pos hi0, if_pos hi0] at hbad
            norm_num at hbad
          · dsimp only [w] at hbad
            rw [if_neg hi0, if_pos rfl, if_neg hi0] at hbad
            exact one_ne_zero hbad }
  change (6 : WithBot ℕ∞) ≤ Order.krullDim (@TopologicalSpace.IrreducibleCloseds D1 tD1)
  exact le_iSup (fun s : LTSeries (@TopologicalSpace.IrreducibleCloseds D1 tD1) =>
    (s.length : WithBot ℕ∞)) chain

private lemma s7_two_components_diff_dim :
    let tS7 : TopologicalSpace S7 := (affineZariski (Fin 7)).induced Subtype.val
    ∃ Z1 ∈ @irreducibleComponents S7 tS7, ∃ Z2 ∈ @irreducibleComponents S7 tS7,
      @topologicalKrullDim Z1 (tS7.induced Subtype.val) ≠
        @topologicalKrullDim Z2 (tS7.induced Subtype.val) := by
  let _ : TopologicalSpace (Fin 7 → ℂ) := affineZariski (Fin 7)
  let tS7 : TopologicalSpace S7 := (affineZariski (Fin 7)).induced Subtype.val
  let X7 := @MvPolynomial.X ℂ (Fin 7) _
  let Z1 : Set S7 := {p | p.1 1 = 0}
  let Z2 : Set S7 := {p | p.1 5 = 0 ∧ p.1 6 = 0}
  have hZ1_cl : @IsClosed S7 tS7 Z1 := by
    have heq : Z1 = Subtype.val ⁻¹' {p : Fin 7 → ℂ | MvPolynomial.eval p (X7 1) = 0} := by
      ext p; simp [Z1, X7]
    rw [heq]
    exact (isClosed_vanishing (X7 1)).preimage continuous_subtype_val
  have hZ2_cl : @IsClosed S7 tS7 Z2 := by
    have heq5 : {p : S7 | p.1 5 = 0} =
        Subtype.val ⁻¹' {p : Fin 7 → ℂ | MvPolynomial.eval p (X7 5) = 0} := by
      ext p; simp [X7]
    have heq6 : {p : S7 | p.1 6 = 0} =
        Subtype.val ⁻¹' {p : Fin 7 → ℂ | MvPolynomial.eval p (X7 6) = 0} := by
      ext p; simp [X7]
    have h5 : @IsClosed S7 tS7 {p | p.1 5 = 0} :=
      heq5 ▸ (isClosed_vanishing (X7 5)).preimage continuous_subtype_val
    have h6 : @IsClosed S7 tS7 {p | p.1 6 = 0} :=
      heq6 ▸ (isClosed_vanishing (X7 6)).preimage continuous_subtype_val
    exact h5.inter h6
  have hcov : Z1 ∪ Z2 = Set.univ := by
    ext ⟨p, _, _, _, _, he2, he3⟩
    simp only [Set.mem_union, Set.mem_univ, iff_true, Z1, Z2, Set.mem_ofPred_eq]
    by_cases h : p 1 = 0
    · exact Or.inl h
    · exact Or.inr ⟨(mul_eq_zero.mp he2).resolve_right h, (mul_eq_zero.mp he3).resolve_right h⟩
  have h12 : ¬ Z1 ⊆ Z2 := by
    intro hsub
    let p : Fin 7 → ℂ := ![1, 0, 0, 0, 0, 1, 0]
    have hp : p ∈ S7 := by simp [S7, p]
    have hp2 := hsub (show (⟨p, hp⟩ : S7) ∈ Z1 by simp [Z1, p])
    simp [Z2, p] at hp2
  have h21 : ¬ Z2 ⊆ Z1 := by
    intro hsub
    let p : Fin 7 → ℂ := ![1, 1, 0, 0, 0, 0, 0]
    have hp : p ∈ S7 := by simp [S7, p]
    have hp1 := hsub (show (⟨p, hp⟩ : S7) ∈ Z2 by simp [Z2, p])
    simp [Z1, p] at hp1
  let X6 := @MvPolynomial.X ℂ (Fin 6) _
  let g1 : MvPolynomial (Fin 6) ℂ := g1Poly
  let D1 : Set (Fin 6 → ℂ) := {v | MvPolynomial.eval v g1 ≠ 0}
  let ι1 : (Fin 6 → ℂ) → (Fin 7 → ℂ) := fun v => ![v 0, 0, v 1, v 2, v 3, v 4, v 5]
  let π1 : (Fin 7 → ℂ) → (Fin 6 → ℂ) := fun p => ![p 0, p 2, p 3, p 4, p 5, p 6]
  have hD1_map : ∀ v : Fin 6 → ℂ, v ∈ D1 ↔ ι1 v ∈ S7 := by
    intro v
    simp only [D1, S7, g1, g1Poly, ι1, Set.mem_ofPred_eq, map_mul, map_sub, MvPolynomial.eval_X,
      mul_ne_zero_iff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      mul_zero, sub_zero, and_true, and_self_left]
    tauto
  have hcont_ι1 : @Continuous (Fin 6 → ℂ) (Fin 7 → ℂ)
      (affineZariski (Fin 6)) (affineZariski (Fin 7)) ι1 := by
    let P : Fin 7 → MvPolynomial (Fin 6) ℂ := ![X6 0, 0, X6 1, X6 2, X6 3, X6 4, X6 5]
    convert continuous_poly_map P using 1
    ext v i; fin_cases i <;> simp [ι1, P, X6]
  have hcont_π1 : @Continuous (Fin 7 → ℂ) (Fin 6 → ℂ)
      (affineZariski (Fin 7)) (affineZariski (Fin 6)) π1 := by
    let P : Fin 6 → MvPolynomial (Fin 7) ℂ := ![X7 0, X7 2, X7 3, X7 4, X7 5, X7 6]
    convert continuous_poly_map P using 1
    ext p i; fin_cases i <;> simp [π1, P, X7]
  let tD1 : TopologicalSpace D1 := (affineZariski (Fin 6)).induced Subtype.val
  let tZ1 : TopologicalSpace Z1 := tS7.induced Subtype.val
  let e1 : @Homeomorph D1 Z1 tD1 tZ1 :=
    { toFun := fun v => ⟨⟨ι1 v.1, (hD1_map v.1).mp v.2⟩, by simp [Z1, ι1]⟩
      invFun := fun p => ⟨π1 p.1.1, (hD1_map (π1 p.1.1)).mpr (by
        have hp1 : p.1.1 1 = 0 := p.2
        have heq : ι1 (π1 p.1.1) = p.1.1 := by
          ext i; fin_cases i <;> simp [ι1, π1, hp1]
        rw [heq]; exact p.1.2)⟩
      left_inv := fun v => Subtype.ext (by ext i; fin_cases i <;> simp [ι1, π1])
      right_inv := fun p => Subtype.ext (Subtype.ext (by
        have hp1 : p.1.1 1 = 0 := p.2
        ext i; fin_cases i <;> simp [ι1, π1, hp1]))
      continuous_toFun := by
        let _ : TopologicalSpace (Fin 6 → ℂ) := affineZariski (Fin 6)
        exact Continuous.subtype_mk
          (Continuous.subtype_mk (hcont_ι1.comp continuous_subtype_val) _) _
      continuous_invFun := by
        let _ : TopologicalSpace (Fin 6 → ℂ) := affineZariski (Fin 6)
        exact Continuous.subtype_mk
          (hcont_π1.comp (continuous_subtype_val.comp continuous_subtype_val)) _ }
  have hD1_ir : @IsIrreducible (Fin 6 → ℂ) (affineZariski (Fin 6)) D1 :=
    isIrreducible_nonvanishing g1 ⟨![1, 0, 0, 0, 0, 0], by simp [g1, g1Poly]⟩
  have hZ1_ir : @IsIrreducible S7 tS7 Z1 := by
    have himg : ι1 '' D1 = Subtype.val '' Z1 := by
      ext p; constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨⟨ι1 v, (hD1_map v).mp hv⟩, by simp [Z1, ι1], rfl⟩
      · rintro ⟨⟨p, hpS⟩, hp1, rfl⟩
        have hp1' : p 1 = 0 := hp1
        have heq : ι1 (π1 p) = p := by ext i; fin_cases i <;> simp [ι1, π1, hp1']
        exact ⟨π1 p, (hD1_map _).mpr (heq.symm ▸ hpS), heq⟩
    have hsub : @IsIrreducible (Fin 7 → ℂ) (affineZariski (Fin 7)) (Subtype.val '' Z1) := by
      let _ : TopologicalSpace (Fin 6 → ℂ) := affineZariski (Fin 6)
      rw [← himg]; exact hD1_ir.image ι1 hcont_ι1.continuousOn
    exact isIrreducible_of_subtype_image hsub
  let X5p := @MvPolynomial.X ℂ (Fin 5) _
  let g2 : MvPolynomial (Fin 5) ℂ := X5p 0 * (X5p 0 - X5p 4 * X5p 1)
  let D2 : Set (Fin 5 → ℂ) := {v | MvPolynomial.eval v g2 ≠ 0}
  let ι2 : (Fin 5 → ℂ) → (Fin 7 → ℂ) := fun v => ![v 0, v 1, v 2, v 3, v 4, 0, 0]
  let π2 : (Fin 7 → ℂ) → (Fin 5 → ℂ) := fun p => ![p 0, p 1, p 2, p 3, p 4]
  have hD2_map : ∀ v : Fin 5 → ℂ, v ∈ D2 ↔ ι2 v ∈ S7 := by
    intro v
    simp only [D2, S7, g2, X5p, ι2, Set.mem_ofPred_eq, map_mul, map_sub, MvPolynomial.eval_X,
      mul_ne_zero_iff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      zero_mul, sub_zero, and_true, and_self]
    tauto
  have hcont_ι2 : @Continuous (Fin 5 → ℂ) (Fin 7 → ℂ)
      (affineZariski (Fin 5)) (affineZariski (Fin 7)) ι2 := by
    let P : Fin 7 → MvPolynomial (Fin 5) ℂ := ![X5p 0, X5p 1, X5p 2, X5p 3, X5p 4, 0, 0]
    convert continuous_poly_map P using 1
    ext v i; fin_cases i <;> simp [ι2, P, X5p]
  have hcont_π2 : @Continuous (Fin 7 → ℂ) (Fin 5 → ℂ)
      (affineZariski (Fin 7)) (affineZariski (Fin 5)) π2 := by
    let P : Fin 5 → MvPolynomial (Fin 7) ℂ := ![X7 0, X7 1, X7 2, X7 3, X7 4]
    convert continuous_poly_map P using 1
    ext p i; fin_cases i <;> simp [π2, P, X7]
  let tD2 : TopologicalSpace D2 := (affineZariski (Fin 5)).induced Subtype.val
  let tZ2 : TopologicalSpace Z2 := tS7.induced Subtype.val
  let e2 : @Homeomorph D2 Z2 tD2 tZ2 :=
    { toFun := fun v => ⟨⟨ι2 v.1, (hD2_map v.1).mp v.2⟩, by simp [Z2, ι2]⟩
      invFun := fun p => ⟨π2 p.1.1, (hD2_map (π2 p.1.1)).mpr (by
        have hp5 : p.1.1 5 = 0 := p.2.1
        have hp6 : p.1.1 6 = 0 := p.2.2
        have heq : ι2 (π2 p.1.1) = p.1.1 := by
          ext i; fin_cases i <;> simp [ι2, π2, hp5, hp6]
        rw [heq]; exact p.1.2)⟩
      left_inv := fun v => Subtype.ext (by ext i; fin_cases i <;> simp [ι2, π2])
      right_inv := fun p => Subtype.ext (Subtype.ext (by
        have hp5 : p.1.1 5 = 0 := p.2.1
        have hp6 : p.1.1 6 = 0 := p.2.2
        ext i; fin_cases i <;> simp [ι2, π2, hp5, hp6]))
      continuous_toFun := by
        let _ : TopologicalSpace (Fin 5 → ℂ) := affineZariski (Fin 5)
        exact Continuous.subtype_mk
          (Continuous.subtype_mk (hcont_ι2.comp continuous_subtype_val) _) _
      continuous_invFun := by
        let _ : TopologicalSpace (Fin 5 → ℂ) := affineZariski (Fin 5)
        exact Continuous.subtype_mk
          (hcont_π2.comp (continuous_subtype_val.comp continuous_subtype_val)) _ }
  have hD2_ir : @IsIrreducible (Fin 5 → ℂ) (affineZariski (Fin 5)) D2 :=
    isIrreducible_nonvanishing g2 ⟨![1, 0, 0, 0, 0], by simp [g2, X5p]⟩
  have hZ2_ir : @IsIrreducible S7 tS7 Z2 := by
    have himg : ι2 '' D2 = Subtype.val '' Z2 := by
      ext p; constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨⟨ι2 v, (hD2_map v).mp hv⟩, by simp [Z2, ι2], rfl⟩
      · rintro ⟨⟨p, hpS⟩, ⟨hp5, hp6⟩, rfl⟩
        have hp5' : p 5 = 0 := hp5
        have hp6' : p 6 = 0 := hp6
        have heq : ι2 (π2 p) = p := by ext i; fin_cases i <;> simp [ι2, π2, hp5', hp6']
        exact ⟨π2 p, (hD2_map _).mpr (heq.symm ▸ hpS), heq⟩
    have hsub : @IsIrreducible (Fin 7 → ℂ) (affineZariski (Fin 7)) (Subtype.val '' Z2) := by
      let _ : TopologicalSpace (Fin 5 → ℂ) := affineZariski (Fin 5)
      rw [← himg]; exact hD2_ir.image ι2 hcont_ι2.continuousOn
    exact isIrreducible_of_subtype_image hsub
  refine ⟨Z1, @mem_irreducibleComponents_of_union_two S7 tS7 Z1 Z2
      hZ1_cl hZ2_cl hZ1_ir hZ2_ir hcov h12,
    Z2, @mem_irreducibleComponents_of_union_two S7 tS7 Z2 Z1
      hZ2_cl hZ1_cl hZ2_ir hZ1_ir (Set.union_comm Z1 Z2 ▸ hcov) h21, ?_⟩
  intro hdimZ
  have hdim_eq : @topologicalKrullDim D1 tD1 = @topologicalKrullDim D2 tD2 := by
    rw [@IsHomeomorph.topologicalKrullDim_eq D1 Z1 tD1 tZ1 e1 e1.isHomeomorph,
      @IsHomeomorph.topologicalKrullDim_eq D2 Z2 tD2 tZ2 e2 e2.isHomeomorph]
    exact hdimZ
  have hle5 : @topologicalKrullDim D2 tD2 ≤ (5 : WithBot ℕ∞) :=
    (@topologicalKrullDim_subspace_le (Fin 5 → ℂ) (affineZariski (Fin 5)) D2).trans
      (topologicalKrullDim_affineZariski_le 5)
  have hge6 : (6 : WithBot ℕ∞) ≤ @topologicalKrullDim D1 tD1 := d1_krullDim_ge_six
  rw [hdim_eq] at hge6
  have h65 : (6 : WithBot ℕ∞) ≤ (5 : WithBot ℕ∞) := hge6.trans hle5
  norm_cast at h65
private lemma part2_not_all_equidimensional :
    ¬ (∀ (n : ℕ), 1 ≤ n → ∀ (w : Equiv.Perm (Fin n)) (g : SL n), isWeylLift w g →
      ∀ x y : Flag n, IsEquidimensional (borelOrbit x ∩ conjBorelOrbit g y)) := by
  intro hall
  have hEq5 : IsEquidimensional
      (borelOrbit (QuotientGroup.mk gW5) ∩ conjBorelOrbit gW5 (QuotientGroup.mk vp5)) :=
    hall 5 (by omega) w5 gW5 gW5_isWeylLift (QuotientGroup.mk gW5) (QuotientGroup.mk vp5)
  let X5 : Set (Flag 5) :=
    borelOrbit (QuotientGroup.mk gW5) ∩ conjBorelOrbit gW5 (QuotientGroup.mk vp5)
  -- Membership characterization in X5
  have hB5 : ∀ h : SL 5, (QuotientGroup.mk h : Flag 5) ∈ borelOrbit (QuotientGroup.mk gW5) ↔
      ∃ b₁ b₂ : Matrix (Fin 5) (Fin 5) ℂ,
        UpperTri b₁ ∧ b₁.det ≠ 0 ∧ UpperTri b₂ ∧ b₂.det ≠ 0 ∧
          h.1 = b₁ * permMat w5 * b₂ := by
    intro h
    have hD : Matrix.diagonal (signDiag w5) = 1 := by
      ext i j; by_cases hij : i = j
      · subst hij; by_cases h0 : i.val = 0 <;> simp [signDiag, h0, w5_sign]
      · simp [hij]
    have hpu : (⟨permMat w5 * Matrix.diagonal (signDiag w5), by
        rw [Matrix.det_mul, permMat_det, Matrix.det_diagonal, prod_signDiag (by omega),
          sign_sq_one]⟩ : SL 5) = gW5 :=
      Subtype.ext (show permMat w5 * Matrix.diagonal (signDiag w5) = permMat w5 by
        rw [hD, Matrix.mul_one])
    rw [← hpu]
    exact mem_borelOrbit_perm_iff (by omega) w5 h
  have hC5 : ∀ h : SL 5,
      (QuotientGroup.mk h : Flag 5) ∈ conjBorelOrbit gW5 (QuotientGroup.mk vp5) ↔
      ∃ b₁ b₂ : Matrix (Fin 5) (Fin 5) ℂ,
        UpperTri b₁ ∧ b₁.det ≠ 0 ∧ UpperTri b₂ ∧ b₂.det ≠ 0 ∧
          permMat w5 * h.1 = b₁ * permMat y5 * b₂ := by
    intro h
    have hw_sq : gW5 * gW5 = 1 := Subtype.ext w5_mul_w5
    have hw_inv : gW5⁻¹ = gW5 := by
      have : gW5⁻¹ * (gW5 * gW5) = gW5⁻¹ * 1 := congrArg (gW5⁻¹ * ·) hw_sq
      simpa [mul_assoc] using this.symm
    have hconj_mem : (QuotientGroup.mk h : Flag 5) ∈ conjBorelOrbit gW5 (QuotientGroup.mk vp5) ↔
        (QuotientGroup.mk (gW5 * h) : Flag 5) ∈ borelOrbit (QuotientGroup.mk yp5) := by
      constructor
      · rintro ⟨b, hb, hmk⟩
        refine ⟨b, hb, ?_⟩
        change QuotientGroup.mk (b * yp5) = QuotientGroup.mk (gW5 * h)
        have hrel : (gW5 * b * gW5⁻¹ * vp5)⁻¹ * h ∈ borelSubgroup 5 := QuotientGroup.eq.mp hmk
        apply QuotientGroup.eq.mpr
        have he : (b * yp5)⁻¹ * (gW5 * h) = (gW5 * b * gW5⁻¹ * vp5)⁻¹ * h := by
          have hv : gW5 * b * gW5⁻¹ * vp5 = gW5 * (b * yp5) := by
            simp only [vp5, mul_assoc, inv_mul_cancel_left]
          rw [hv, mul_inv_rev gW5 (b * yp5), hw_inv, mul_assoc]
        rw [he]; exact hrel
      · rintro ⟨b, hb, hmk⟩
        refine ⟨b, hb, ?_⟩
        change QuotientGroup.mk (gW5 * b * gW5⁻¹ * vp5) = QuotientGroup.mk h
        have hrel : (b * yp5)⁻¹ * (gW5 * h) ∈ borelSubgroup 5 := QuotientGroup.eq.mp hmk
        apply QuotientGroup.eq.mpr
        have he : (gW5 * b * gW5⁻¹ * vp5)⁻¹ * h = (b * yp5)⁻¹ * (gW5 * h) := by
          have hv : gW5 * b * gW5⁻¹ * vp5 = gW5 * (b * yp5) := by
            simp only [vp5, mul_assoc, inv_mul_cancel_left]
          rw [hv, mul_inv_rev gW5 (b * yp5), hw_inv, mul_assoc]
        rw [he]; exact hrel
    rw [hconj_mem]
    have hD : Matrix.diagonal (signDiag y5) = Matrix.diagonal d5Neg := by
      ext i j; by_cases hij : i = j
      · subst hij; fin_cases i <;> simp [signDiag, d5Neg, y5_sign]
      · simp [hij]
    have hyp_rel : ∃ c : SL 5, c ∈ borelSubgroup 5 ∧
        yp5 = c * ⟨permMat y5 * Matrix.diagonal (signDiag y5), by
          rw [Matrix.det_mul, permMat_det, Matrix.det_diagonal, prod_signDiag (by omega),
            sign_sq_one]⟩ := by
      let cMat : Matrix (Fin 5) (Fin 5) ℂ := Matrix.diagonal ![(-1 : ℂ), 1, 1, 1, -1]
      have hc_det : cMat.det = 1 := by
        rw [Matrix.det_diagonal, Fin.prod_univ_five]; simp
      refine ⟨⟨cMat, hc_det⟩, upperTri_diagonal _, Subtype.ext ?_⟩
      show Matrix.diagonal d5Neg * permMat y5 =
        cMat * (permMat y5 * Matrix.diagonal (signDiag y5))
      rw [hD]; ext i j
      rw [← Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal,
        Matrix.diagonal_mul, permMat]
      have ⟨hy0, hy1, hy2, hy3, hy4⟩ := y5_val
      fin_cases i <;> fin_cases j <;>
        simp [d5Neg, hy0, hy1, hy2, hy3, hy4]
    rcases hyp_rel with ⟨c, hc, hyp_eq⟩
    let py : SL 5 := ⟨permMat y5 * Matrix.diagonal (signDiag y5), by
      rw [Matrix.det_mul, permMat_det, Matrix.det_diagonal, prod_signDiag (by omega),
        sign_sq_one]⟩
    have hsame : borelOrbit (QuotientGroup.mk yp5) = borelOrbit (QuotientGroup.mk py) := by
      ext q; constructor
      · rintro ⟨b, hb, rfl⟩
        refine ⟨b * c, (borelSubgroup 5).mul_mem hb hc, ?_⟩
        change QuotientGroup.mk (b * c * py) = QuotientGroup.mk (b * yp5)
        rw [hyp_eq, mul_assoc]
      · rintro ⟨b, hb, rfl⟩
        refine ⟨b * c⁻¹, (borelSubgroup 5).mul_mem hb ((borelSubgroup 5).inv_mem hc), ?_⟩
        change QuotientGroup.mk (b * c⁻¹ * yp5) = QuotientGroup.mk (b * py)
        rw [hyp_eq, mul_assoc]; congr 2; exact inv_mul_cancel_left c py
    rw [hsame, mem_borelOrbit_perm_iff (by omega) y5 (gW5 * h)]
    rfl
  let ψ7 : (Fin 7 → ℂ) → Flag 5 := fun p =>
    QuotientGroup.mk (M5SL (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (p 5 * p 2 / p 0))
  -- Rational coordinate extraction φ7 : Flag 5 → (Fin 7 → ℂ)
  let Q5 : MvPolynomial (Fin 5 × Fin 5) ℂ :=
    ∏ j : Fin 5, prinMinorPoly (permLeftPoly w5 (varMat 5)) j
  let ext5 (j r : Fin 5) : MvPolynomial (Fin 5 × Fin 5) ℂ :=
    extMinorPoly (permLeftPoly w5 (varMat 5)) j r *
      ∏ j' ∈ Finset.univ.erase j, prinMinorPoly (permLeftPoly w5 (varMat 5)) j'
  let P7 : Fin 7 → MvPolynomial (Fin 5 × Fin 5) ℂ := fun i =>
    match i with
    | ⟨0, _⟩ => ext5 0 4
    | ⟨1, _⟩ => ext5 1 4
    | ⟨2, _⟩ => ext5 2 4
    | ⟨3, _⟩ => ext5 3 4
    | ⟨4, _⟩ => ext5 0 1
    | ⟨5, _⟩ => ext5 0 3
    | ⟨6, _⟩ => ext5 0 2
  have hQ5_eval : ∀ h : Matrix (Fin 5) (Fin 5) ℂ,
      MvPolynomial.eval (Function.uncurry h) Q5 =
        ∏ j : Fin 5, prinMinor (permMat w5 * h) j := fun h => by
    simp [Q5, map_prod, eval_prinMinorPoly, map_permLeftPoly, map_varMat]
  have hext5_div : ∀ (h : Matrix (Fin 5) (Fin 5) ℂ) (j r : Fin 5),
      MvPolynomial.eval (Function.uncurry h) Q5 ≠ 0 →
      MvPolynomial.eval (Function.uncurry h) (ext5 j r) /
          MvPolynomial.eval (Function.uncurry h) Q5 =
        extMinor (permMat w5 * h) j r / prinMinor (permMat w5 * h) j := by
    intro h j r hQ
    have hsplit : MvPolynomial.eval (Function.uncurry h) Q5 =
        prinMinor (permMat w5 * h) j *
          ∏ j' ∈ Finset.univ.erase j, prinMinor (permMat w5 * h) j' := by
      rw [hQ5_eval, Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    have hPe : MvPolynomial.eval (Function.uncurry h) (ext5 j r) =
        extMinor (permMat w5 * h) j r *
          ∏ j' ∈ Finset.univ.erase j, prinMinor (permMat w5 * h) j' := by
      simp [ext5, map_mul, map_prod, eval_extMinorPoly, eval_prinMinorPoly,
        map_permLeftPoly, map_varMat]
    rw [hPe, hsplit]
    have h1 : prinMinor (permMat w5 * h) j ≠ 0 := by rw [hsplit] at hQ; exact left_ne_zero_of_mul hQ
    have h2 : (∏ j' ∈ Finset.univ.erase j, prinMinor (permMat w5 * h) j') ≠ 0 := by
      rw [hsplit] at hQ; exact right_ne_zero_of_mul hQ
    field_simp [h1, h2]
  have hQ5_sat : ∀ (h b : SL 5), b ∈ borelSubgroup 5 →
      MvPolynomial.eval (Function.uncurry h.1) Q5 ≠ 0 →
      MvPolynomial.eval (Function.uncurry (h * b).1) Q5 ≠ 0 := by
    intro h b hb hQ
    rw [hQ5_eval] at hQ ⊢
    refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
    change prinMinor (permMat w5 * (h.1 * b.1)) j ≠ 0
    rw [← Matrix.mul_assoc, prinMinor_mul_upperTri _ _ hb]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mp hQ j (Finset.mem_univ j))
      (Finset.prod_ne_zero_iff.mpr fun t _ =>
        upperTri_diag_ne_zero hb (by rw [b.2]; exact one_ne_zero) _)
  have hP7_inv : ∀ (h b : SL 5), b ∈ borelSubgroup 5 →
      MvPolynomial.eval (Function.uncurry h.1) Q5 ≠ 0 → ∀ i : Fin 7,
      MvPolynomial.eval (Function.uncurry (h * b).1) (P7 i) /
          MvPolynomial.eval (Function.uncurry (h * b).1) Q5 =
        MvPolynomial.eval (Function.uncurry h.1) (P7 i) /
          MvPolynomial.eval (Function.uncurry h.1) Q5 := by
    intro h b hb hQ i
    have hratio : ∀ j r : Fin 5,
        MvPolynomial.eval (Function.uncurry (h * b).1) (ext5 j r) /
            MvPolynomial.eval (Function.uncurry (h * b).1) Q5 =
          MvPolynomial.eval (Function.uncurry h.1) (ext5 j r) /
            MvPolynomial.eval (Function.uncurry h.1) Q5 := by
      intro j r
      rw [hext5_div _ j r (hQ5_sat h b hb hQ), hext5_div _ j r hQ]
      change extMinor (permMat w5 * (h.1 * b.1)) j r /
          prinMinor (permMat w5 * (h.1 * b.1)) j = _
      rw [← Matrix.mul_assoc, extMinor_mul_upperTri _ _ hb, prinMinor_mul_upperTri _ _ hb]
      have hd : (∏ t : Fin (j.val + 1), b.1 (colIdx j t) (colIdx j t)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun t _ =>
          upperTri_diag_ne_zero hb (by rw [b.2]; exact one_ne_zero) _
      have hp : prinMinor (permMat w5 * h.1) j ≠ 0 := by
        rw [hQ5_eval] at hQ; exact Finset.prod_ne_zero_iff.mp hQ j (Finset.mem_univ j)
      field_simp [hd, hp]
    fin_cases i <;> exact hratio _ _
  let φ7 : Flag 5 → Fin 7 → ℂ := fun q i =>
    let h := Quotient.out q
    MvPolynomial.eval (Function.uncurry h.1) (P7 i) /
      MvPolynomial.eval (Function.uncurry h.1) Q5
  have hQ5_on_X5 : ∀ h : SL 5, (QuotientGroup.mk h : Flag 5) ∈ X5 →
      MvPolynomial.eval (Function.uncurry h.1) Q5 ≠ 0 := by
    intro h hh
    have hpm := ((mem_gl_bruhat_iff_minors w5 h.1).mp ((hB5 h).mp hh.1)).1
    rw [hQ5_eval, ← w5_inv]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => hpm j
  have hφ7_eval : ∀ h : SL 5, (QuotientGroup.mk h : Flag 5) ∈ X5 → ∀ i : Fin 7,
      φ7 (QuotientGroup.mk h) i =
        MvPolynomial.eval (Function.uncurry h.1) (P7 i) /
          MvPolynomial.eval (Function.uncurry h.1) Q5 := by
    intro h hh i
    simp only [φ7]
    set h' := Quotient.out (QuotientGroup.mk h : Flag 5)
    have hmk : (QuotientGroup.mk h' : Flag 5) = QuotientGroup.mk h := Quotient.out_eq _
    have hrel : h⁻¹ * h' ∈ borelSubgroup 5 := QuotientGroup.eq.mp hmk.symm
    have heq : h * (h⁻¹ * h') = h' := mul_inv_cancel_left h h'
    change MvPolynomial.eval (Function.uncurry h'.1) (P7 i) /
      MvPolynomial.eval (Function.uncurry h'.1) Q5 = _
    rw [← heq]
    exact hP7_inv h (h⁻¹ * h') hrel (hQ5_on_X5 h hh) i
  have hφ7_M5 : ∀ a b1 b2 b3 e1 e2 e3 f : ℂ,
      MvPolynomial.eval (Function.uncurry (M5SL a b1 b2 b3 e1 e2 e3 f).1) Q5 ≠ 0 ∧
      (fun i : Fin 7 =>
        MvPolynomial.eval (Function.uncurry (M5SL a b1 b2 b3 e1 e2 e3 f).1) (P7 i) /
          MvPolynomial.eval (Function.uncurry (M5SL a b1 b2 b3 e1 e2 e3 f).1) Q5) =
        ![a, b1, b2, b3, e1, e2, e3] := by
    intro a b1 b2 b3 e1 e2 e3 f
    have hL : permMat w5 * (M5SL a b1 b2 b3 e1 e2 e3 f).1 = L5 a b1 b2 b3 e1 e2 e3 f :=
      w5_mul_M5 _ _ _ _ _ _ _ _
    have hLu := L5_lowerUnitri a b1 b2 b3 e1 e2 e3 f
    have hQne : MvPolynomial.eval (Function.uncurry (M5SL a b1 b2 b3 e1 e2 e3 f).1) Q5 ≠ 0 := by
      rw [hQ5_eval, hL]
      exact Finset.prod_ne_zero_iff.mpr fun j _ => by
        rw [prinMinor_lowerUnitri hLu j]; exact one_ne_zero
    refine ⟨hQne, funext fun i => ?_⟩
    have hcell : ∀ j r : Fin 5, j < r →
        MvPolynomial.eval (Function.uncurry (M5SL a b1 b2 b3 e1 e2 e3 f).1) (ext5 j r) /
          MvPolynomial.eval (Function.uncurry (M5SL a b1 b2 b3 e1 e2 e3 f).1) Q5 =
          L5 a b1 b2 b3 e1 e2 e3 f r j := fun j r hjr => by
      rw [hext5_div _ j r hQne, hL, extMinor_lowerUnitri hLu hjr, prinMinor_lowerUnitri hLu j,
        div_one]
    fin_cases i
    · simpa [P7, L5] using hcell 0 4 (by omega)
    · simpa [P7, L5] using hcell 1 4 (by omega)
    · simpa [P7, L5] using hcell 2 4 (by omega)
    · simpa [P7, L5] using hcell 3 4 (by omega)
    · simpa [P7, L5] using hcell 0 1 (by omega)
    · simpa [P7, L5] using hcell 0 3 (by omega)
    · simpa [P7, L5] using hcell 0 2 (by omega)
  -- Bijection S7 ↔ X5
  have hψ7_maps : ∀ p ∈ S7, ψ7 p ∈ X5 ∧ φ7 (ψ7 p) = p := by
    intro p ⟨ha, hd1, hd2, hd3, he2b1, he3b1⟩
    let f := p 5 * p 2 / p 0
    have hf : f * p 0 = p 5 * p 2 := div_mul_cancel₀ _ ha
    have hB : ψ7 p ∈ borelOrbit (QuotientGroup.mk gW5) := by
      apply (hB5 _).mpr
      obtain ⟨hb1, hdb1⟩ := upperTri_of_conj_lowerUnitri w5 (L5_lowerUnitri _ _ _ _ _ _ _ f)
        (L5_zero_noninv _ _ _ _ _ _ _ f)
      refine ⟨permMat w5 * L5 (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) f * permMat w5⁻¹, 1,
        hb1, by rw [hdb1]; exact one_ne_zero, upperTri_one, by simp, ?_⟩
      show M5 (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) f = _
      rw [M5, Matrix.mul_one, Matrix.mul_assoc, Matrix.mul_assoc, permMat_inv_mul,
        Matrix.mul_one]
    have hC : ψ7 p ∈ conjBorelOrbit gW5 (QuotientGroup.mk vp5) := by
      apply (hC5 _).mpr
      dsimp only [ψ7, M5SL]
      rw [w5_mul_M5]
      exact L5_mem_y5_bruhat_mpr ha hd1 hd2 hd3 he2b1 he3b1 hf
    have hmem : ψ7 p ∈ X5 := ⟨hB, hC⟩
    refine ⟨hmem, funext fun i => ?_⟩
    rw [hφ7_eval _ hmem i]
    have hvals := congrFun (hφ7_M5 (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) f).2 i
    fin_cases i <;> simpa using hvals
  have hφ7_maps : ∀ q ∈ X5, φ7 q ∈ S7 ∧ ψ7 (φ7 q) = q := by
    intro q hq
    rcases QuotientGroup.mk_surjective q with ⟨h, rfl⟩
    have hpm := ((mem_gl_bruhat_iff_minors w5 h.1).mp ((hB5 h).mp hq.1)).1
    have hzm := ((mem_gl_bruhat_iff_minors w5 h.1).mp ((hB5 h).mp hq.1)).2
    rw [w5_inv] at hpm hzm
    obtain ⟨L, U, hL, hU, hdU, hLU⟩ := lu_decomp_of_prinMinor (permMat w5 * h.1) hpm
    have hL_eq : L = L5 (L 4 0) (L 4 1) (L 4 2) (L 4 3) (L 1 0) (L 3 0) (L 2 0) (L 3 2) := by
      have h0 : ∀ j r : Fin 5, j < r → w5 j < w5 r → L r j = 0 := by
        intro j r hjr hw
        have hz := hzm j r hjr hw
        rw [hLU, extMinor_lowerUnitri_mul_upperTri hL hU hjr] at hz
        exact (mul_eq_zero.mp hz).resolve_right
          (prinMinor_lowerUnitri_mul_upperTri_ne_zero hL hU hdU j)
      ext r j
      fin_cases r <;> fin_cases j
      all_goals
        first
        | rfl
        | (simpa [L5] using hL.2 _)
        | (simpa [L5] using hL.1 _ _ (by omega))
        | (simpa [L5] using
            h0 _ _ (by omega) (by have ⟨h0, h1, h2, h3, h4⟩ := w5_val; simp_all))
    let m5 := M5SL (L 4 0) (L 4 1) (L 4 2) (L 4 3) (L 1 0) (L 3 0) (L 2 0) (L 3 2)
    have hmk_eq : (QuotientGroup.mk m5 : Flag 5) = QuotientGroup.mk h := by
      apply QuotientGroup.eq.mpr
      have hprod : m5.1 * U = h.1 := by
        show permMat w5 * L5 _ _ _ _ _ _ _ _ * U = h.1
        rw [← hL_eq, Matrix.mul_assoc, ← hLU, ← Matrix.mul_assoc, w5_mul_w5, Matrix.one_mul]
      have he : (m5⁻¹ * h).1 = U := by
        have h1 : m5⁻¹.1 * m5.1 = 1 := by
          rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
            Matrix.SpecialLinearGroup.coe_one]
        calc
          (m5⁻¹ * h).1 = m5⁻¹.1 * h.1 := rfl
          _ = m5⁻¹.1 * (m5.1 * U) := by rw [hprod]
          _ = (m5⁻¹.1 * m5.1) * U := by rw [Matrix.mul_assoc]
          _ = U := by rw [h1, Matrix.one_mul]
      show ∀ i j : Fin 5, j < i → (m5⁻¹ * h).1 i j = 0
      rw [he]; exact hU
    have hm5C : (QuotientGroup.mk m5 : Flag 5) ∈ conjBorelOrbit gW5 (QuotientGroup.mk vp5) := by
      rw [hmk_eq]; exact hq.2
    obtain ⟨bL, bR, hbL, hdL, hbR, hdR, hbru⟩ := (hC5 m5).mp hm5C
    rw [show permMat w5 * m5.1 = L5 _ _ _ _ _ _ _ _ from w5_mul_M5 _ _ _ _ _ _ _ _] at hbru
    obtain ⟨ha, hd1, hd2, hd3, he2b1, he3b1, hf⟩ :=
      L5_mem_y5_bruhat_mp hbL hdL hbR hdR hbru
    have hφ_eq : φ7 (QuotientGroup.mk h) =
        ![L 4 0, L 4 1, L 4 2, L 4 3, L 1 0, L 3 0, L 2 0] := by
      rw [← hmk_eq]
      funext i
      rw [hφ7_eval m5 (hmk_eq.symm ▸ hq) i]
      exact congrFun (hφ7_M5 _ _ _ _ _ _ _ _).2 i
    refine ⟨?_, ?_⟩
    · rw [hφ_eq]; exact ⟨ha, hd1, hd2, hd3, he2b1, he3b1⟩
    · rw [hφ_eq]
      have hfeq : L 3 0 * L 4 2 / L 4 0 = L 3 2 := by
        rw [← hf]; exact mul_div_cancel_right₀ _ ha
      simp only [ψ7, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hfeq]
      exact hmk_eq
  -- Homeomorphism e7 : S7 ≃ₜ X5
  let tS7 : TopologicalSpace S7 := (affineZariski (Fin 7)).induced Subtype.val
  let tX5 : TopologicalSpace X5 := (flagZariski 5).induced Subtype.val
  have hcont_φ7 : @ContinuousOn (Flag 5) (Fin 7 → ℂ) (flagZariski 5)
      (affineZariski (Fin 7)) φ7 X5 :=
    continuousOn_flag_of_rational P7 Q5 hQ5_on_X5 hQ5_sat hP7_inv hφ7_eval
  have hcont_ψ7 : @ContinuousOn (Fin 7 → ℂ) (Flag 5) (affineZariski (Fin 7))
      (flagZariski 5) ψ7 S7 := by
    let X7 := @MvPolynomial.X ℂ (Fin 7) _
    let P_m : Matrix (Fin 5) (Fin 5) (MvPolynomial (Fin 7) ℂ) :=
      !![X7 0 * X7 0, X7 1 * X7 0, X7 2 * X7 0, X7 3 * X7 0, X7 0;
         X7 4 * X7 0, X7 0,        0,           0,           0;
         X7 5 * X7 0, 0,           X7 5 * X7 2, X7 0,        0;
         X7 6 * X7 0, 0,           X7 0,        0,           0;
         X7 0,        0,           0,           0,           0]
    let P_mat : Fin 5 × Fin 5 → MvPolynomial (Fin 7) ℂ := fun ij => P_m ij.1 ij.2
    have hcont_raw : @ContinuousOn (Fin 7 → ℂ) (Fin 5 × Fin 5 → ℂ)
        (affineZariski (Fin 7)) (affineZariski (Fin 5 × Fin 5))
        (fun p => Function.uncurry
          (M5 (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (p 5 * p 2 / p 0))) S7 := by
      refine continuousOn_affine_of_rational P_mat (MvPolynomial.X 0)
        (fun p hp => by simpa using hp.1) (fun p hp ⟨i, j⟩ => ?_)
      have ha : p 0 ≠ 0 := hp.1
      rw [MvPolynomial.eval_X]
      change M5 (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (p 5 * p 2 / p 0) i j =
        MvPolynomial.eval p (P_m i j) / p 0
      rw [M5, permMat_mul_apply]
      have hws : w5.symm = w5 := w5_inv
      rw [hws]
      have ⟨hw0, hw1, hw2, hw3, hw4⟩ := w5_val
      fin_cases i <;> fin_cases j <;>
        simp [P_m, X7, L5, hw0, hw1, hw2, hw3, hw4, ha]
    let _ : TopologicalSpace (Fin 7 → ℂ) := affineZariski (Fin 7)
    let _ : TopologicalSpace (Fin 5 × Fin 5 → ℂ) := affineZariski (Fin 5 × Fin 5)
    let _ : TopologicalSpace (SL 5) := slZariski 5
    let _ : TopologicalSpace (Flag 5) := flagZariski 5
    have hcont_sl : ContinuousOn (fun p : Fin 7 → ℂ =>
        M5SL (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (p 5 * p 2 / p 0)) S7 :=
      continuousOn_iff_continuous_domRestrict.mpr
        (continuous_induced_rng.mpr (continuousOn_iff_continuous_domRestrict.mp hcont_raw))
    exact (continuous_coinduced_rng.comp_continuousOn hcont_sl)
  let e7 : @Homeomorph S7 X5 tS7 tX5 :=
    { toFun := fun p => ⟨ψ7 p.1, (hψ7_maps p.1 p.2).1⟩
      invFun := fun q => ⟨φ7 q.1, (hφ7_maps q.1 q.2).1⟩
      left_inv := fun p => Subtype.ext (hψ7_maps p.1 p.2).2
      right_inv := fun q => Subtype.ext (hφ7_maps q.1 q.2).2
      continuous_toFun := by
        let _ : TopologicalSpace (Fin 7 → ℂ) := affineZariski (Fin 7)
        let _ : TopologicalSpace (Flag 5) := flagZariski 5
        exact Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp hcont_ψ7) _
      continuous_invFun := by
        let _ : TopologicalSpace (Fin 7 → ℂ) := affineZariski (Fin 7)
        let _ : TopologicalSpace (Flag 5) := flagZariski 5
        exact Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp hcont_φ7) _ }
  obtain ⟨Z1, hZ1, Z2, hZ2, hne⟩ := s7_two_components_diff_dim
  have heqX := hEq5 (e7 '' Z1) (@irreducibleComponents_homeo S7 X5 tS7 tX5 e7 Z1 hZ1)
    (e7 '' Z2) (@irreducibleComponents_homeo S7 X5 tS7 tX5 e7 Z2 hZ2)
  apply hne
  rw [@topologicalKrullDim_image_homeo S7 X5 tS7 tX5 e7 Z1,
    @topologicalKrullDim_image_homeo S7 X5 tS7 tX5 e7 Z2]
  exact heqX
end OMA.S_mo_198388.Proof

/-- Proof of MathOverflow 198388 resolving both binary questions:
every intersection of a `B`-orbit and a `w B w⁻¹`-orbit in `SL_n(ℂ)/B` is affine,
while such intersections are not in general equidimensional. -/
theorem OMA.solution : type_of% @OMA.S_mo_198388.main :=
  ⟨OMA.S_mo_198388.Proof.part1_all_affine,
    OMA.S_mo_198388.Proof.part2_not_all_equidimensional⟩
