import OMAStatements.S_mo_87319
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Topology.Constructions.SumProd

open scoped ContDiff Manifold

/-!
# Disproof of MathOverflow 87319

We refute Taro Sano's question using the classical Du Val `A₂` isolated rational surface
singularity (`n = 2`)
`0 ∈ V = {f₂(x₀, x₁, x₂) := x₀ x₁ + x₂³ = 0} ⊂ ℂ³`
with the cyclic group `G = ℤ/3ℤ` (`m = 3`) acting diagonally via `ρ(1) = diag(ζ, ζ², ζ)`, where
`ζ = exp(2πi/3)` is a primitive cube root of unity:

1. `f₂ = x₀ x₁ + x₂³` is irreducible in `ℂ[x₀, x₁, x₂]` and has a unique singular point at `0`.
2. Blowing up `0 ∈ ℂ³` once produces a smooth complex-surface resolution `μ : Bl₀(V) → V` covered
   by three affine `ℂ²` charts on which the pullback of the Poincaré residue `2`-form
   `s_V = Res(dx₀ ∧ dx₁ ∧ dx₂ / f₂)` extends to a nowhere-vanishing global holomorphic `2`-form,
   so `(V, 0)` is a rational singularity by Kempf's criterion.
3. `G = ℤ/3ℤ` leaves `f₂` strictly invariant (`χ = 1`) and acts freely on `ℂ³ \ {0}` (hence on
   `V \ {0}`), with `det(ρ(1)) = ζ⁴ = ζ`, Poincaré residue character `κ(1) = ζ⁻¹ = ζ²`, and
   bicanonical weight `κ(1)² = ζ`. (Geometrically, `U = V/G ≃ ℂ² / (1/9)(1, 2)` is a cyclic
   quotient rational surface singularity of Gorenstein index `3`, so `2 K_U` is not Cartier.)
4. The `G`-invariant local cohomology `H' = H²_0(V, ω_V⁻¹)^G` is nonzero: the continuous functional
   induced by the derivation `P ↦ (∂P/∂x₀)(0)` on `R = O_{V, 0}` has `G`-weight `ζ`, cancelling the
   weight `κ(-1)² = ζ²` of `Hom_R(ω_V⁻¹, ω_V)` to produce a nonzero element `η₁ ∈ H'`.
5. Every `R`-submodule `N ⊆ H²_0(V, ω_V⁻¹)` with `N ≃_R R/𝔪` lies in the `1`-dimensional `R`-socle
   spanned by the residue functional at `0`, which transforms under `1 ∈ ℤ/3ℤ` by `κ(-1)² = ζ² ≠ 1`,
   so no such `N` is contained in `H'`.
-/

namespace Mathoverflow87319

open OMA.S_mo_87319

/-! ### Section 1: The Du Val `A₂` hypersurface `f₂ = x₀ x₁ + x₂³` has an isolated singularity -/

private noncomputable def f2 : MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 2 ^ 3

private lemma eval_f2 (z : Fin 3 → ℂ) :
    MvPolynomial.eval z f2 = z 0 * z 1 + z 2 ^ 3 := by
  simp [f2]

private lemma pderiv_f2_zero : MvPolynomial.pderiv (0 : Fin 3) f2 = MvPolynomial.X 1 := by
  simp [f2, MvPolynomial.pderiv_X]

private lemma pderiv_f2_one : MvPolynomial.pderiv (1 : Fin 3) f2 = MvPolynomial.X 0 := by
  simp [f2]

private lemma pderiv_f2_two :
    MvPolynomial.pderiv (2 : Fin 3) f2 = 3 * MvPolynomial.X 2 ^ 2 := by
  simp [f2]

private lemma eval_pderiv_f2 (z : Fin 3 → ℂ) (i : Fin 3) :
    MvPolynomial.eval z (MvPolynomial.pderiv i f2) =
      match i with
      | ⟨0, _⟩ => z 1
      | ⟨1, _⟩ => z 0
      | ⟨2, _⟩ => 3 * z 2 ^ 2 := by
  fin_cases i
  · simp [pderiv_f2_zero]
  · simp [pderiv_f2_one]
  · simp [pderiv_f2_two]

private lemma f2_finSucc :
    MvPolynomial.finSuccEquiv ℂ 2 f2 =
      Polynomial.C (MvPolynomial.X 0) * Polynomial.X + Polynomial.C (MvPolynomial.X 1 ^ 3) := by
  change MvPolynomial.finSuccEquiv ℂ 2
    (MvPolynomial.X 0 * MvPolynomial.X (Fin.succ 0) + MvPolynomial.X (Fin.succ 1) ^ 3) = _
  rw [map_add, map_mul, map_pow, MvPolynomial.finSuccEquiv_X_zero,
    MvPolynomial.finSuccEquiv_X_succ, MvPolynomial.finSuccEquiv_X_succ, ← map_pow, mul_comm]

private lemma X0_fin2_ne_zero : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ≠ 0 := fun h => by
  have := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → ℂ)) h
  simp at this

private lemma X0_pow3_fin1_ne_zero :
    (MvPolynomial.X 0 ^ 3 : MvPolynomial (Fin 1) ℂ) ≠ 0 := fun h => by
  have := congrArg (MvPolynomial.eval (![1] : Fin 1 → ℂ)) h
  simp at this

private lemma f2_factor_unit {p q : MvPolynomial (Fin 3) ℂ}
    (hpq : MvPolynomial.finSuccEquiv ℂ 2 p * MvPolynomial.finSuccEquiv ℂ 2 q =
      MvPolynomial.finSuccEquiv ℂ 2 f2)
    (hdeg : (MvPolynomial.finSuccEquiv ℂ 2 p).natDegree = 0) : IsUnit p := by
  set e₂ := MvPolynomial.finSuccEquiv ℂ 2
  set a : MvPolynomial (Fin 2) ℂ := (e₂ p).coeff 0
  have hep : e₂ p = Polynomial.C a := Polynomial.eq_C_of_natDegree_eq_zero hdeg
  rw [hep, f2_finSucc] at hpq
  have hc1 : a * (e₂ q).coeff 1 = MvPolynomial.X 0 := by
    have h := congrArg (fun P => Polynomial.coeff P 1) hpq
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_one, mul_one, Polynomial.coeff_C_succ, add_zero] at h
    exact h
  have hc0 : a * (e₂ q).coeff 0 = MvPolynomial.X 1 ^ 3 := by
    have h := congrArg (fun P => Polynomial.coeff P 0) hpq
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_zero, mul_zero, zero_add, Polynomial.coeff_C_zero] at h
    exact h
  set e₁ := MvPolynomial.finSuccEquiv ℂ 1
  have he0 : e₁ a * e₁ ((e₂ q).coeff 0) = Polynomial.C (MvPolynomial.X 0 ^ 3) := by
    have h := congrArg e₁ hc0
    change e₁ (a * (e₂ q).coeff 0) = e₁ (MvPolynomial.X (Fin.succ 0) ^ 3) at h
    rwa [map_mul, map_pow, MvPolynomial.finSuccEquiv_X_succ, ← map_pow] at h
  have hC_ne : (Polynomial.C (MvPolynomial.X 0 ^ 3) :
      Polynomial (MvPolynomial (Fin 1) ℂ)) ≠ 0 :=
    Polynomial.C_ne_zero.mpr X0_pow3_fin1_ne_zero
  have hmul_ne : e₁ a * e₁ ((e₂ q).coeff 0) ≠ 0 := by rw [he0]; exact hC_ne
  have hadeg : (e₁ a).natDegree = 0 := by
    have hsum := (Polynomial.natDegree_mul (left_ne_zero_of_mul hmul_ne)
      (right_ne_zero_of_mul hmul_ne)).symm.trans (by rw [he0, Polynomial.natDegree_C])
    omega
  set b : MvPolynomial (Fin 1) ℂ := (e₁ a).coeff 0
  have hea : e₁ a = Polynomial.C b := Polynomial.eq_C_of_natDegree_eq_zero hadeg
  have he1 : Polynomial.C b * e₁ ((e₂ q).coeff 1) = Polynomial.X := by
    have h := congrArg e₁ hc1
    rwa [map_mul, hea, MvPolynomial.finSuccEquiv_X_zero] at h
  have hb1 : b * (e₁ ((e₂ q).coeff 1)).coeff 1 = 1 := by
    have h := congrArg (fun P => Polynomial.coeff P 1) he1
    rwa [Polynomial.coeff_C_mul, Polynomial.coeff_X_one] at h
  have hb : IsUnit b := IsUnit.of_mul_eq_one _ hb1
  have ha : IsUnit a := by
    rw [← e₁.symm_apply_apply a]
    exact (hea ▸ hb.map Polynomial.C).map e₁.symm.toRingHom
  rw [← e₂.symm_apply_apply p]
  exact (hep ▸ ha.map Polynomial.C).map e₂.symm.toRingHom

private lemma f2_irreducible : Irreducible f2 := by
  refine ⟨fun hu => ?_, fun p q hpq => ?_⟩
  · rcases hu with ⟨u, hu⟩
    have h0 := congrArg (MvPolynomial.eval (0 : Fin 3 → ℂ)) u.val_inv
    rw [hu, map_mul, eval_f2] at h0
    norm_num at h0
  · set e₂ := MvPolynomial.finSuccEquiv ℂ 2
    have he : e₂ p * e₂ q = e₂ f2 := by rw [← map_mul, hpq]
    have hdeg_f2 : (e₂ f2).natDegree = 1 := by
      rw [f2_finSucc, Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X _ X0_fin2_ne_zero]
    have hf2_ne : e₂ f2 ≠ 0 := fun h => by simp [h] at hdeg_f2
    have hmul_ne : e₂ p * e₂ q ≠ 0 := by rw [he]; exact hf2_ne
    have hsum : (e₂ p).natDegree + (e₂ q).natDegree = 1 :=
      (Polynomial.natDegree_mul (left_ne_zero_of_mul hmul_ne)
        (right_ne_zero_of_mul hmul_ne)).symm.trans (by rw [he, hdeg_f2])
    rcases (show (e₂ p).natDegree = 0 ∨ (e₂ q).natDegree = 0 by omega) with hp0 | hq0
    · exact Or.inl (f2_factor_unit he hp0)
    · exact Or.inr (f2_factor_unit ((mul_comm (e₂ q) (e₂ p)).trans he) hq0)

private lemma f2_isolated : IsIsolatedHypersurfaceSing f2 := by
  refine ⟨f2_irreducible,
    ⟨by change MvPolynomial.eval (0 : Fin 3 → ℂ) f2 = 0; rw [eval_f2]; norm_num,
      fun i => ?_⟩,
    ⟨Set.univ, isOpen_univ, trivial, fun z _ hz => funext fun i => ?_⟩⟩
  · fin_cases i <;> (rw [eval_pderiv_f2]; norm_num)
  · have h0 := hz.2 0; simp [eval_pderiv_f2] at h0
    have h1 := hz.2 1; simp [eval_pderiv_f2] at h1
    have h2 := hz.2 2; simp [eval_pderiv_f2] at h2
    fin_cases i <;> assumption

/-! ### Section 2: Complex projective plane `ℂℙ²` and single-blowup resolution of `A₂` -/

private abbrev C2 := Fin 2 → ℂ
private abbrev C3 := Fin 3 → ℂ
private abbrev NZ3 := {u : C3 // u ≠ 0}

private def cp2Setoid : Setoid NZ3 where
  r u v := ∃ c : ℂˣ, (c : ℂ) • u.1 = v.1
  iseqv :=
    { refl := fun u => ⟨1, one_smul ℂ u.1⟩
      symm := fun ⟨c, hc⟩ => ⟨c⁻¹, by rw [← hc, smul_smul]; simp⟩
      trans := fun ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ =>
        ⟨c₂ * c₁, by rw [← h₂, ← h₁, smul_smul, Units.val_mul]⟩ }

private abbrev CP2 := Quotient cp2Setoid

private def cp2Mk (u : NZ3) : CP2 := Quotient.mk cp2Setoid u

private lemma cp2Proj_isOpenMap : IsOpenMap cp2Mk := by
  intro U hU
  rw [isOpen_coinduced]
  have hsat : cp2Mk ⁻¹' (cp2Mk '' U) = ⋃ c : ℂˣ, (fun u : NZ3 =>
      (⟨(c : ℂ) • u.1, smul_ne_zero c.ne_zero u.2⟩ : NZ3)) ⁻¹' U := by
    ext u
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨v, hv, hvu⟩
      rcases Quotient.exact hvu with ⟨c, hc⟩
      refine ⟨c⁻¹, ?_⟩
      have heq : (⟨((c⁻¹ : ℂˣ) : ℂ) • u.1, smul_ne_zero (c⁻¹).ne_zero u.2⟩ : NZ3) = v := by
        apply Subtype.ext
        change ((c⁻¹ : ℂˣ) : ℂ) • u.1 = v.1
        rw [← hc, smul_smul, Units.inv_mul, one_smul]
      exact heq.symm ▸ hv
    · rintro ⟨c, hc⟩
      refine ⟨⟨(c : ℂ) • u.1, smul_ne_zero c.ne_zero u.2⟩, hc, Quotient.sound ⟨c⁻¹, ?_⟩⟩
      change ((c⁻¹ : ℂˣ) : ℂ) • ((c : ℂ) • u.1) = u.1
      rw [smul_smul, Units.inv_mul, one_smul]
  change IsOpen (cp2Mk ⁻¹' (cp2Mk '' U))
  rw [hsat]
  exact isOpen_iUnion fun c => hU.preimage
    (Continuous.subtype_mk ((continuous_const (y := (c : ℂ))).smul continuous_subtype_val) _)

private noncomputable def l2Norm (u : C3) : ℝ :=
  Real.sqrt (∑ i : Fin 3, ‖u i‖ ^ 2)

private lemma l2Norm_pos (u : NZ3) : 0 < l2Norm u.1 := by
  apply Real.sqrt_pos.mpr
  have ⟨i, hi⟩ : ∃ i : Fin 3, u.1 i ≠ 0 := Function.ne_iff.mp u.2
  exact Finset.sum_pos' (fun j _ => sq_nonneg ‖u.1 j‖)
    ⟨i, Finset.mem_univ i, sq_pos_of_pos (norm_pos_iff.mpr hi)⟩

private lemma l2Norm_smul (c : ℂ) (u : C3) : l2Norm (c • u) = ‖c‖ * l2Norm u := by
  unfold l2Norm
  have : (∑ i : Fin 3, ‖(c • u) i‖ ^ 2) = ‖c‖ ^ 2 * ∑ i : Fin 3, ‖u i‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_pow]
  rw [this, Real.sqrt_mul (sq_nonneg ‖c‖), Real.sqrt_sq (norm_nonneg c)]

private lemma continuous_l2Norm : Continuous l2Norm :=
  Real.continuous_sqrt.comp <|
    continuous_finsetSum _ fun i _ => ((continuous_apply i).norm).pow 2

private instance instCompactSpaceCP2 : CompactSpace CP2 := by
  constructor
  let S : Set C3 := {u : C3 | ∑ i : Fin 3, ‖u i‖ ^ 2 = 1}
  have hS_closed : IsClosed S :=
    isClosed_eq (continuous_finsetSum _ fun i _ => ((continuous_apply i).norm).pow 2)
      continuous_const
  have hS_bdd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : C3)]
    refine ⟨1, fun u hu => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hle : ‖u i‖ ^ 2 ≤ 1 := by
      have h1 : ∑ j : Fin 3, ‖u j‖ ^ 2 = 1 := hu
      rw [← h1]
      exact Finset.single_le_sum (fun j _ => sq_nonneg ‖u j‖) (Finset.mem_univ i)
    nlinarith [norm_nonneg (u i)]
  have hS_ne : ∀ u ∈ S, u ≠ 0 := fun u hu h0 => by
    have h1 : ∑ i : Fin 3, ‖u i‖ ^ 2 = 1 := hu
    simp [h0] at h1
  let fS : S → CP2 := fun u => cp2Mk ⟨u.1, hS_ne u.1 u.2⟩
  have hfS_cont : Continuous fS :=
    continuous_quot_mk.comp (continuous_subtype_val.subtype_mk _)
  have hsurj : Set.range fS = Set.univ := by
    ext p
    simp only [Set.mem_range, Set.mem_univ, iff_true]
    refine Quotient.inductionOn' p fun u => ?_
    set r := l2Norm u.1
    have hr : 0 < r := l2Norm_pos u
    have hc : ((r : ℂ))⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne')
    let v : C3 := ((r : ℂ))⁻¹ • u.1
    have hv : v ∈ S := by
      change ∑ i : Fin 3, ‖((r : ℂ)⁻¹ * u.1 i)‖ ^ 2 = 1
      have hsum : (∑ i : Fin 3, ‖((r : ℂ)⁻¹ * u.1 i)‖ ^ 2) =
          (r⁻¹) ^ 2 * ∑ i : Fin 3, ‖u.1 i‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_pow]
      rw [hsum]
      have hr2 : r ^ 2 = ∑ i : Fin 3, ‖u.1 i‖ ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)
      rw [← hr2, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hr.ne')]
    refine ⟨⟨v, hv⟩, Quotient.sound ⟨Units.mk0 (r : ℂ) (Complex.ofReal_ne_zero.mpr hr.ne'), ?_⟩⟩
    change (r : ℂ) • ((r : ℂ)⁻¹ • u.1) = u.1
    rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne'), one_smul]
  rw [← hsurj]
  have : CompactSpace S := isCompact_iff_compactSpace.mp
    (Metric.isCompact_iff_isClosed_bounded.mpr ⟨hS_closed, hS_bdd⟩)
  exact isCompact_range hfS_cont

private noncomputable def cp2SepRaw (i j : Fin 3) (q : NZ3 × NZ3) : ℝ :=
  ‖q.1.1 i * q.2.1 j - q.1.1 j * q.2.1 i‖ / (l2Norm q.1.1 * l2Norm q.2.1)

private noncomputable def cp2Sep (i j : Fin 3) (q : CP2 × CP2) : ℝ :=
  Quotient.liftOn₂' q.1 q.2 (fun u v => cp2SepRaw i j (u, v)) fun u₁ v₁ u₂ v₂ hu hv => by
    rcases hu with ⟨c, hc⟩
    rcases hv with ⟨d, hd⟩
    simp only [cp2SepRaw, ← hc, ← hd, l2Norm_smul, Pi.smul_apply, smul_eq_mul]
    have hnum : c.1 * u₁.1 i * (d.1 * v₁.1 j) - c.1 * u₁.1 j * (d.1 * v₁.1 i) =
        (c.1 * d.1) * (u₁.1 i * v₁.1 j - u₁.1 j * v₁.1 i) := by ring
    rw [hnum, norm_mul, norm_mul]
    have hc0 : ‖(c : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr c.ne_zero
    have hd0 : ‖(d : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr d.ne_zero
    have hcd : ‖(c : ℂ)‖ * ‖(d : ℂ)‖ ≠ 0 := mul_ne_zero hc0 hd0
    rw [show ‖(c : ℂ)‖ * l2Norm u₁.1 * (‖(d : ℂ)‖ * l2Norm v₁.1) =
        (‖(c : ℂ)‖ * ‖(d : ℂ)‖) * (l2Norm u₁.1 * l2Norm v₁.1) by ring,
      mul_div_mul_left _ _ hcd]

private lemma continuous_cp2Sep (i j : Fin 3) : Continuous (cp2Sep i j) := by
  have hqm : Topology.IsQuotientMap (Prod.map cp2Mk cp2Mk) :=
    (cp2Proj_isOpenMap.prodMap cp2Proj_isOpenMap).isQuotientMap
      (continuous_quot_mk.prodMap continuous_quot_mk)
      (Quotient.mk_surjective.prodMap Quotient.mk_surjective)
  rw [hqm.continuous_iff]
  change Continuous (cp2SepRaw i j)
  refine Continuous.div ?_ ?_ fun q => mul_ne_zero (l2Norm_pos q.1).ne' (l2Norm_pos q.2).ne'
  · exact (((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)) |>.sub
      (((continuous_apply j).comp (continuous_subtype_val.comp continuous_fst)).mul
        ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)))).norm
  · exact (continuous_l2Norm.comp (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_l2Norm.comp (continuous_subtype_val.comp continuous_snd))

private instance instT2SpaceCP2 : T2Space CP2 := by
  rw [t2_iff_isClosed_diagonal]
  have hdiag : Set.diagonal CP2 = ⋂ i : Fin 3, ⋂ j : Fin 3, cp2Sep i j ⁻¹' {(0 : ℝ)} := by
    ext ⟨p, q⟩
    simp only [Set.mem_diagonal_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
    refine Quotient.inductionOn₂' p q fun u v => ⟨fun h i j => ?_, fun h => ?_⟩
    · rcases Quotient.exact h with ⟨c, hc⟩
      change cp2SepRaw i j (u, v) = 0
      simp only [cp2SepRaw, ← hc, Pi.smul_apply, smul_eq_mul]
      have : u.1 i * (c.1 * u.1 j) - u.1 j * (c.1 * u.1 i) = 0 := by ring
      simp [this]
    · have hcross : ∀ i j : Fin 3, u.1 i * v.1 j = u.1 j * v.1 i := fun i j => by
        have hij : cp2SepRaw i j (u, v) = 0 := h i j
        rw [cp2SepRaw, div_eq_zero_iff] at hij
        rcases hij with h0 | h0
        · exact sub_eq_zero.mp (norm_eq_zero.mp h0)
        · exact absurd h0 (mul_ne_zero (l2Norm_pos u).ne' (l2Norm_pos v).ne')
      obtain ⟨k, hk⟩ := Function.ne_iff.mp u.2
      have hvk : v.1 k ≠ 0 := fun h0 => by
        apply v.2; ext j
        have := hcross k j; rw [h0, mul_zero] at this
        exact (mul_eq_zero.mp this).resolve_left hk
      refine Quotient.sound ⟨Units.mk0 (v.1 k / u.1 k) (div_ne_zero hvk hk), funext fun j => ?_⟩
      change (v.1 k / u.1 k) * u.1 j = v.1 j
      rw [div_mul_eq_mul_div, mul_comm (v.1 k), ← hcross k j, mul_div_cancel_left₀ _ hk]
  rw [hdiag]
  exact isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_singleton.preimage (continuous_cp2Sep i j)

/-- Defining relation of the strict transform `Bl₀(V(f₂)) ⊂ ℂ³ × ℂℙ²`. -/
private def inBlowup (x : C3) (p : CP2) : Prop :=
  Quotient.liftOn' p
    (fun u => (∀ i j : Fin 3, x i * u.1 j = x j * u.1 i) ∧
      u.1 0 * u.1 1 + x 2 * u.1 2 ^ 2 = 0)
    fun u v huv => propext <| by
      suffices ∀ (a b : NZ3), cp2Setoid.r a b →
          ((∀ i j, x i * a.1 j = x j * a.1 i) ∧ a.1 0 * a.1 1 + x 2 * a.1 2 ^ 2 = 0) →
          ((∀ i j, x i * b.1 j = x j * b.1 i) ∧ b.1 0 * b.1 1 + x 2 * b.1 2 ^ 2 = 0) from
        ⟨this u v huv, this v u (cp2Setoid.symm huv)⟩
      rintro a b ⟨c, hc⟩ ⟨h1, h2⟩
      rw [← hc]
      refine ⟨fun i j => ?_, ?_⟩
      · simp only [Pi.smul_apply, smul_eq_mul]
        calc x i * (c.1 * a.1 j) = c.1 * (x i * a.1 j) := by ring
          _ = c.1 * (x j * a.1 i) := by rw [h1 i j]
          _ = x j * (c.1 * a.1 i) := by ring
      · simp only [Pi.smul_apply, smul_eq_mul]
        calc c.1 * a.1 0 * (c.1 * a.1 1) + x 2 * (c.1 * a.1 2) ^ 2
            = c.1 ^ 2 * (a.1 0 * a.1 1 + x 2 * a.1 2 ^ 2) := by ring
          _ = 0 := by rw [h2, mul_zero]

private abbrev BlowupA2 := {q : C3 × CP2 // inBlowup q.1 q.2}

private def muA2 (y : BlowupA2) : C3 := y.1.1

private lemma isClosed_blowupSet : IsClosed {q : C3 × CP2 | inBlowup q.1 q.2} := by
  have hqm : Topology.IsQuotientMap (Prod.map (id : C3 → C3) cp2Mk) :=
    (IsOpenMap.id.prodMap cp2Proj_isOpenMap).isQuotientMap
      (continuous_id.prodMap continuous_quot_mk)
      (Function.surjective_id.prodMap Quotient.mk_surjective)
  rw [← hqm.isClosed_preimage]
  have hpre : Prod.map (id : C3 → C3) cp2Mk ⁻¹' {q : C3 × CP2 | inBlowup q.1 q.2} =
      (⋂ i : Fin 3, ⋂ j : Fin 3, {r : C3 × NZ3 | r.1 i * r.2.1 j = r.1 j * r.2.1 i}) ∩
        {r : C3 × NZ3 | r.2.1 0 * r.2.1 1 + r.1 2 * r.2.1 2 ^ 2 = 0} := by
    ext ⟨x, u⟩
    simp only [Set.mem_preimage, Prod.map_apply, id_eq, Set.mem_inter_iff, Set.mem_iInter]
    rfl
  rw [hpre]
  refine IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun j => ?_) ?_
  · exact isClosed_eq
      (((continuous_apply i).comp continuous_fst).mul
        ((continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)))
      (((continuous_apply j).comp continuous_fst).mul
        ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)))
  · exact isClosed_eq
      ((((continuous_apply 0).comp (continuous_subtype_val.comp continuous_snd)).mul
        ((continuous_apply 1).comp (continuous_subtype_val.comp continuous_snd))).add
        (((continuous_apply 2).comp continuous_fst).mul
          (((continuous_apply 2).comp (continuous_subtype_val.comp continuous_snd)).pow 2)))
      continuous_const

private lemma muA2_mem_locus (y : BlowupA2) : muA2 y ∈ HypersurfaceLocus f2 := by
  rcases y with ⟨⟨x, p⟩, hp⟩
  refine Quotient.inductionOn' p (fun u (h : (∀ i j, x i * u.1 j = x j * u.1 i) ∧
      u.1 0 * u.1 1 + x 2 * u.1 2 ^ 2 = 0) => ?_) hp
  change MvPolynomial.eval x f2 = 0
  rw [eval_f2]
  obtain ⟨k, hk⟩ := Function.ne_iff.mp u.2
  have hpow : (x 0 * x 1 + x 2 ^ 3) * u.1 k ^ 2 = 0 := by
    fin_cases k
    · calc (x 0 * x 1 + x 2 ^ 3) * u.1 0 ^ 2
          = x 0 * (x 1 * u.1 0) * u.1 0 + x 2 * (x 2 * u.1 0) ^ 2 := by ring
        _ = x 0 * (x 0 * u.1 1) * u.1 0 + x 2 * (x 0 * u.1 2) ^ 2 := by rw [h.1 1 0, h.1 2 0]
        _ = x 0 ^ 2 * (u.1 0 * u.1 1 + x 2 * u.1 2 ^ 2) := by ring
        _ = 0 := by rw [h.2, mul_zero]
    · calc (x 0 * x 1 + x 2 ^ 3) * u.1 1 ^ 2
          = (x 0 * u.1 1) * x 1 * u.1 1 + x 2 * (x 2 * u.1 1) ^ 2 := by ring
        _ = (x 1 * u.1 0) * x 1 * u.1 1 + x 2 * (x 1 * u.1 2) ^ 2 := by rw [h.1 0 1, h.1 2 1]
        _ = x 1 ^ 2 * (u.1 0 * u.1 1 + x 2 * u.1 2 ^ 2) := by ring
        _ = 0 := by rw [h.2, mul_zero]
    · calc (x 0 * x 1 + x 2 ^ 3) * u.1 2 ^ 2
          = (x 0 * u.1 2) * (x 1 * u.1 2) + x 2 ^ 3 * u.1 2 ^ 2 := by ring
        _ = (x 2 * u.1 0) * (x 2 * u.1 1) + x 2 ^ 3 * u.1 2 ^ 2 := by rw [h.1 0 2, h.1 1 2]
        _ = x 2 ^ 2 * (u.1 0 * u.1 1 + x 2 * u.1 2 ^ 2) := by ring
        _ = 0 := by rw [h.2, mul_zero]
  exact (mul_eq_zero.mp hpow).resolve_right (pow_ne_zero 2 hk)

private lemma muA2_isProper :
    IsProperMap (fun y : BlowupA2 =>
      (⟨muA2 y, trivial, muA2_mem_locus y⟩ :
        {z : C3 // z ∈ (Set.univ : Set C3) ∧ z ∈ HypersurfaceLocus f2})) := by
  let VW := {z : C3 // z ∈ (Set.univ : Set C3) ∧ z ∈ HypersurfaceLocus f2}
  let emb : BlowupA2 → VW × CP2 := fun y => (⟨y.1.1, trivial, muA2_mem_locus y⟩, y.1.2)
  have hemb : Topology.IsClosedEmbedding emb := by
    have hemb_cont : Continuous emb :=
      ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
        (continuous_snd.comp continuous_subtype_val)
    have hcomp_ind : Topology.IsInducing
        ((Prod.map (Subtype.val : VW → C3) (id : CP2 → CP2)) ∘ emb) :=
      Topology.IsInducing.subtypeVal
    refine ⟨⟨Topology.IsInducing.of_comp hemb_cont
        (continuous_subtype_val.prodMap continuous_id) hcomp_ind, fun a b hab => ?_⟩, ?_⟩
    · apply Subtype.ext
      exact Prod.ext (congrArg (fun r : VW × CP2 => r.1.1) hab)
        (congrArg (fun r : VW × CP2 => r.2) hab)
    · have hrange : Set.range emb =
          (Prod.map (Subtype.val : VW → C3) (id : CP2 → CP2)) ⁻¹'
            {q : C3 × CP2 | inBlowup q.1 q.2} := by
        ext ⟨z, p⟩
        simp only [Set.mem_range, Prod.map_apply, id_eq, Set.mem_preimage]
        exact ⟨fun ⟨y, hy⟩ => by
            have h1 : y.1.1 = z.1 := congrArg (fun r : VW × CP2 => r.1.1) hy
            have h2 : y.1.2 = p := congrArg (fun r : VW × CP2 => r.2) hy
            exact h1 ▸ h2 ▸ y.2,
          fun h => ⟨⟨(z.1, p), h⟩, rfl⟩⟩
      rw [hrange]
      exact isClosed_blowupSet.preimage (continuous_subtype_val.prodMap continuous_id)
  exact isProperMap_fst_of_compactSpace.comp hemb.isProperMap

/-! ### Three affine `ℂ²` charts on `Bl₀(V(f₂))` -/

private def cp2CoordNe (k : Fin 3) (p : CP2) : Prop :=
  Quotient.liftOn' p (fun u => u.1 k ≠ 0) fun u v huv => propext <| by
    rcases huv with ⟨c, hc⟩
    rw [← hc]; exact (mul_ne_zero_iff_left c.ne_zero).symm

private lemma isOpen_cp2CoordNe (k : Fin 3) : IsOpen {p : CP2 | cp2CoordNe k p} := by
  rw [isOpen_coinduced]
  exact isOpen_ne.preimage ((continuous_apply k).comp continuous_subtype_val)

private noncomputable def cp2Ratio (j k : Fin 3) (p : CP2) : ℂ :=
  Quotient.liftOn' p (fun u => u.1 j / u.1 k) fun u v huv => by
    rcases huv with ⟨c, hc⟩
    rw [← hc]; exact (mul_div_mul_left (u.1 j) (u.1 k) c.ne_zero).symm

private lemma continuousOn_cp2Ratio (j k : Fin 3) :
    ContinuousOn (cp2Ratio j k) {p : CP2 | cp2CoordNe k p} := by
  suffices Continuous (fun x : {p : CP2 | cp2CoordNe k p} => cp2Ratio j k x.1) from
    fun p hp V hV => by
      rcases mem_nhds_iff.mp (this.continuousAt (x := ⟨p, hp⟩) hV) with ⟨W, hWV, hWo, hpW⟩
      rcases isOpen_induced_iff.mp hWo with ⟨W', hW'o, rfl⟩
      exact mem_nhdsWithin.mpr ⟨W', hW'o, hpW, fun q hq => hWV (a := ⟨q, hq.2⟩) hq.1⟩
  all_goals
  let U : Set NZ3 := {u : NZ3 | u.1 k ≠ 0}
  let qU : U → {p : CP2 | cp2CoordNe k p} := fun u => ⟨cp2Mk u.1, u.2⟩
  have hqU_open : IsOpenMap qU := by
    intro W hW
    rcases isOpen_induced_iff.mp hW with ⟨W', hW', rfl⟩
    have hUopen : IsOpen U :=
      isOpen_compl_singleton.preimage ((continuous_apply k).comp continuous_subtype_val)
    have hUW : IsOpen ((Subtype.val '' (Subtype.val ⁻¹' W' : Set U)) : Set NZ3) :=
      hUopen.isOpenMap_subtype_val _ (hW'.preimage continuous_subtype_val)
    have : qU '' (Subtype.val ⁻¹' W') =
        Subtype.val ⁻¹' (cp2Mk '' (Subtype.val '' (Subtype.val ⁻¹' W' : Set U))) := by
      ext ⟨p, hp⟩
      simp only [Set.mem_image, Set.mem_preimage, Subtype.exists]
      constructor
      · rintro ⟨u, hunz, hu, huW, hup⟩
        exact ⟨u, hunz, ⟨u, hunz, hu, huW, rfl⟩, congrArg Subtype.val hup⟩
      · rintro ⟨_, _, ⟨u, hunz, hu, huW, heq⟩, hup⟩
        exact ⟨u, hunz, hu, huW, Subtype.ext ((congrArg cp2Mk heq).trans hup)⟩
    rw [this]
    exact (cp2Proj_isOpenMap _ hUW).preimage continuous_subtype_val
  have hqU_surj : Function.Surjective qU := fun ⟨p, hp⟩ =>
    Quotient.inductionOn' p (fun u (hu : u.1 k ≠ 0) => ⟨⟨u, hu⟩, rfl⟩) hp
  have hqm : Topology.IsQuotientMap qU :=
    hqU_open.isQuotientMap ((continuous_quot_mk.comp continuous_subtype_val).subtype_mk _) hqU_surj
  rw [hqm.continuous_iff]
  exact Continuous.div
    ((continuous_apply j).comp (continuous_subtype_val.comp continuous_subtype_val))
    ((continuous_apply k).comp (continuous_subtype_val.comp continuous_subtype_val))
    fun u => u.2

private def chartDom (k : Fin 3) : Set BlowupA2 :=
  {y : BlowupA2 | cp2CoordNe k y.1.2}

private lemma isOpen_chartDom (k : Fin 3) : IsOpen (chartDom k) :=
  (isOpen_cp2CoordNe k).preimage (continuous_snd.comp continuous_subtype_val)

private lemma chartDom_cover (y : BlowupA2) :
    y ∈ chartDom 0 ∨ y ∈ chartDom 1 ∨ y ∈ chartDom 2 := by
  change cp2CoordNe 0 y.1.2 ∨ cp2CoordNe 1 y.1.2 ∨ cp2CoordNe 2 y.1.2
  refine Quotient.inductionOn' y.1.2 fun u => ?_
  obtain ⟨k, hk⟩ := Function.ne_iff.mp u.2
  fin_cases k
  · exact Or.inl hk
  · exact Or.inr (Or.inl hk)
  · exact Or.inr (Or.inr hk)

private noncomputable def mu0 (v : C2) : C3 := ![v 0, -(v 0 ^ 2 * v 1 ^ 3), v 0 * v 1]
private noncomputable def mu1 (v : C2) : C3 := ![-(v 0 ^ 2 * v 1 ^ 3), v 0, v 0 * v 1]
private noncomputable def mu2 (v : C2) : C3 := ![-(v 0 ^ 2 * v 1), -(v 0 * v 1 ^ 2), -(v 0 * v 1)]

private noncomputable def inv0 (v : C2) : BlowupA2 :=
  ⟨(mu0 v, cp2Mk ⟨![1, -(v 0 * v 1 ^ 3), v 1], fun h =>
      one_ne_zero (congrFun h 0)⟩),
    ⟨fun i j => by fin_cases i <;> fin_cases j <;> simp [mu0] <;> try ring,
     by simp [mu0]; ring⟩⟩

private noncomputable def inv1 (v : C2) : BlowupA2 :=
  ⟨(mu1 v, cp2Mk ⟨![-(v 0 * v 1 ^ 3), 1, v 1], fun h =>
      one_ne_zero (congrFun h 1)⟩),
    ⟨fun i j => by fin_cases i <;> fin_cases j <;> simp [mu1] <;> try ring,
     by simp [mu1]; ring⟩⟩

private noncomputable def inv2 (v : C2) : BlowupA2 :=
  ⟨(mu2 v, cp2Mk ⟨![v 0, v 1, 1], fun h =>
      one_ne_zero (congrFun h 2)⟩),
    ⟨fun i j => by fin_cases i <;> fin_cases j <;> simp [mu2] <;> try ring,
     by simp [mu2]⟩⟩

private lemma continuous_vec3 {α : Type*} [TopologicalSpace α] {a b c : α → ℂ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    Continuous (fun x : α => (![a x, b x, c x] : C3)) :=
  continuous_pi fun i => by fin_cases i <;> simpa

private noncomputable def bChart0 : OpenPartialHomeomorph BlowupA2 C2 where
  toFun y := ![y.1.1 0, cp2Ratio 2 0 y.1.2]
  invFun := inv0
  source := chartDom 0
  target := Set.univ
  map_source' _ _ := trivial
  map_target' _ _ := one_ne_zero
  left_inv' := by
    rintro ⟨⟨x, p⟩, hp⟩ (h0 : cp2CoordNe 0 p)
    refine Quotient.inductionOn' p (fun u hp (hu0 : u.1 0 ≠ 0) => ?_) hp h0
    rcases hp with ⟨hinc, hst⟩
    have hu1 : u.1 1 / u.1 0 = -(x 0 * (u.1 2 / u.1 0) ^ 3) := by
      have hmul : u.1 1 * u.1 0 ^ 2 = -(x 0 * u.1 2 ^ 3) := by
        linear_combination u.1 0 * hst - u.1 2 ^ 2 * hinc 2 0
      rw [div_pow, div_eq_iff hu0]
      field_simp [hu0]; linear_combination hmul
    have hx1 : x 1 = -(x 0 ^ 2 * (u.1 2 / u.1 0) ^ 3) := by
      have : x 1 = x 0 * (u.1 1 / u.1 0) := by
        rw [mul_div_assoc', ← hinc 1 0, mul_div_cancel_right₀ _ hu0]
      rw [this, hu1]; ring
    have hx2 : x 2 = x 0 * (u.1 2 / u.1 0) := by
      rw [mul_div_assoc', ← hinc 2 0, mul_div_cancel_right₀ _ hu0]
    apply Subtype.ext
    refine Prod.ext (funext fun i => ?_)
      (Quotient.sound ⟨Units.mk0 (u.1 0) hu0, funext fun i => ?_⟩)
    · fin_cases i <;> simp [inv0, mu0, cp2Ratio, hx1, hx2]
    · fin_cases i
      · simp
      · change u.1 0 * -(x 0 * (u.1 2 / u.1 0) ^ 3) = u.1 1
        rw [← hu1, mul_div_cancel₀ _ hu0]
      · change u.1 0 * (u.1 2 / u.1 0) = u.1 2
        exact mul_div_cancel₀ _ hu0
  right_inv' v _ := funext fun i => by fin_cases i; (simp [inv0, mu0]); (change v 1 / 1 = v 1; simp)
  open_source := isOpen_chartDom 0
  open_target := isOpen_univ
  continuousOn_toFun := continuousOn_pi.mpr fun i => by
    fin_cases i
    · exact ((continuous_apply 0).comp (continuous_fst.comp continuous_subtype_val)).continuousOn
    · exact (continuousOn_cp2Ratio 2 0).comp
        (continuous_snd.comp continuous_subtype_val).continuousOn fun _ hy => hy
  continuousOn_invFun := by
    refine Continuous.continuousOn (Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _)
    · exact continuous_vec3 (continuous_apply 0)
        (((continuous_apply 0).pow 2).mul ((continuous_apply 1).pow 3)).neg
        ((continuous_apply 0).mul (continuous_apply 1))
    · exact continuous_quot_mk.comp ((continuous_vec3 continuous_const
        ((continuous_apply 0).mul ((continuous_apply 1).pow 3)).neg
        (continuous_apply 1)).subtype_mk _)

private noncomputable def bChart1 : OpenPartialHomeomorph BlowupA2 C2 where
  toFun y := ![y.1.1 1, cp2Ratio 2 1 y.1.2]
  invFun := inv1
  source := chartDom 1
  target := Set.univ
  map_source' _ _ := trivial
  map_target' _ _ := one_ne_zero
  left_inv' := by
    rintro ⟨⟨x, p⟩, hp⟩ (h1 : cp2CoordNe 1 p)
    refine Quotient.inductionOn' p (fun u hp (hu1 : u.1 1 ≠ 0) => ?_) hp h1
    rcases hp with ⟨hinc, hst⟩
    have hu0 : u.1 0 / u.1 1 = -(x 1 * (u.1 2 / u.1 1) ^ 3) := by
      have hmul : u.1 0 * u.1 1 ^ 2 = -(x 1 * u.1 2 ^ 3) := by
        linear_combination u.1 1 * hst - u.1 2 ^ 2 * hinc 2 1
      rw [div_pow, div_eq_iff hu1]
      field_simp [hu1]; linear_combination hmul
    have hx0 : x 0 = -(x 1 ^ 2 * (u.1 2 / u.1 1) ^ 3) := by
      have : x 0 = x 1 * (u.1 0 / u.1 1) := by
        rw [mul_div_assoc', ← hinc 0 1, mul_div_cancel_right₀ _ hu1]
      rw [this, hu0]; ring
    have hx2 : x 2 = x 1 * (u.1 2 / u.1 1) := by
      rw [mul_div_assoc', ← hinc 2 1, mul_div_cancel_right₀ _ hu1]
    apply Subtype.ext
    refine Prod.ext (funext fun i => ?_)
      (Quotient.sound ⟨Units.mk0 (u.1 1) hu1, funext fun i => ?_⟩)
    · fin_cases i <;> simp [inv1, mu1, cp2Ratio, hx0, hx2]
    · fin_cases i
      · change u.1 1 * -(x 1 * (u.1 2 / u.1 1) ^ 3) = u.1 0
        rw [← hu0, mul_div_cancel₀ _ hu1]
      · simp
      · change u.1 1 * (u.1 2 / u.1 1) = u.1 2
        exact mul_div_cancel₀ _ hu1
  right_inv' v _ := funext fun i => by fin_cases i; (simp [inv1, mu1]); (change v 1 / 1 = v 1; simp)
  open_source := isOpen_chartDom 1
  open_target := isOpen_univ
  continuousOn_toFun := continuousOn_pi.mpr fun i => by
    fin_cases i
    · exact ((continuous_apply 1).comp (continuous_fst.comp continuous_subtype_val)).continuousOn
    · exact (continuousOn_cp2Ratio 2 1).comp
        (continuous_snd.comp continuous_subtype_val).continuousOn fun _ hy => hy
  continuousOn_invFun := by
    refine Continuous.continuousOn (Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _)
    · exact continuous_vec3
        (((continuous_apply 0).pow 2).mul ((continuous_apply 1).pow 3)).neg
        (continuous_apply 0)
        ((continuous_apply 0).mul (continuous_apply 1))
    · exact continuous_quot_mk.comp ((continuous_vec3
        ((continuous_apply 0).mul ((continuous_apply 1).pow 3)).neg
        continuous_const (continuous_apply 1)).subtype_mk _)

private noncomputable def bChart2 : OpenPartialHomeomorph BlowupA2 C2 where
  toFun y := ![cp2Ratio 0 2 y.1.2, cp2Ratio 1 2 y.1.2]
  invFun := inv2
  source := chartDom 2
  target := Set.univ
  map_source' _ _ := trivial
  map_target' _ _ := one_ne_zero
  left_inv' := by
    rintro ⟨⟨x, p⟩, hp⟩ (h2 : cp2CoordNe 2 p)
    refine Quotient.inductionOn' p (fun u hp (hu2 : u.1 2 ≠ 0) => ?_) hp h2
    rcases hp with ⟨hinc, hst⟩
    set a := u.1 0 / u.1 2
    set b := u.1 1 / u.1 2
    have hx2 : x 2 = -(a * b) := by
      have : a * b + x 2 = 0 := by
        simp only [a, b]; field_simp [hu2]; linear_combination hst
      linear_combination this
    have hx0 : x 0 = -(a ^ 2 * b) := by
      have : x 0 = x 2 * a := by
        simp only [a]; rw [mul_div_assoc', ← hinc 0 2, mul_div_cancel_right₀ _ hu2]
      rw [this, hx2]; ring
    have hx1 : x 1 = -(a * b ^ 2) := by
      have : x 1 = x 2 * b := by
        simp only [b]; rw [mul_div_assoc', ← hinc 1 2, mul_div_cancel_right₀ _ hu2]
      rw [this, hx2]; ring
    apply Subtype.ext
    refine Prod.ext (funext fun i => ?_)
      (Quotient.sound ⟨Units.mk0 (u.1 2) hu2, funext fun i => ?_⟩)
    · fin_cases i <;> simp [inv2, mu2, cp2Ratio, a, b, hx0, hx1, hx2]
    · fin_cases i
      · exact mul_div_cancel₀ (u.1 0) hu2
      · exact mul_div_cancel₀ (u.1 1) hu2
      · simp
  right_inv' v _ := funext fun i => by
    fin_cases i; (change v 0 / 1 = v 0; simp); (change v 1 / 1 = v 1; simp)
  open_source := isOpen_chartDom 2
  open_target := isOpen_univ
  continuousOn_toFun := continuousOn_pi.mpr fun i => by
    fin_cases i
    · exact (continuousOn_cp2Ratio 0 2).comp
        (continuous_snd.comp continuous_subtype_val).continuousOn fun _ hy => hy
    · exact (continuousOn_cp2Ratio 1 2).comp
        (continuous_snd.comp continuous_subtype_val).continuousOn fun _ hy => hy
  continuousOn_invFun := by
    refine Continuous.continuousOn (Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _)
    · exact continuous_vec3
        (((continuous_apply 0).pow 2).mul (continuous_apply 1)).neg
        ((continuous_apply 0).mul ((continuous_apply 1).pow 2)).neg
        ((continuous_apply 0).mul (continuous_apply 1)).neg
    · exact continuous_quot_mk.comp ((continuous_vec3
        (continuous_apply 0) (continuous_apply 1) continuous_const).subtype_mk _)

private noncomputable def bChart (k : Fin 3) : OpenPartialHomeomorph BlowupA2 C2 :=
  match k with
  | ⟨0, _⟩ => bChart0
  | ⟨1, _⟩ => bChart1
  | ⟨2, _⟩ => bChart2

private noncomputable def chartIdx (y : BlowupA2) : Fin 3 := by
  classical
  exact if y ∈ chartDom 0 then 0 else if y ∈ chartDom 1 then 1 else 2

private lemma mem_bChart_chartIdx (y : BlowupA2) : y ∈ (bChart (chartIdx y)).source := by
  classical
  unfold chartIdx
  split_ifs with h0 h1
  · exact h0
  · exact h1
  · exact ((chartDom_cover y).resolve_left h0).resolve_left h1

private noncomputable instance instChartedBlowupA2 : ChartedSpace C2 BlowupA2 where
  atlas := Set.range bChart
  chartAt y := bChart (chartIdx y)
  mem_chart_source y := mem_bChart_chartIdx y
  chart_mem_atlas y := ⟨chartIdx y, rfl⟩

/-! ### Explicit holomorphic transition maps and their complex Fréchet derivatives -/

private noncomputable def trMap (i j : Fin 3) (v : C2) : C2 :=
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => v
  | ⟨1, _⟩, ⟨1, _⟩ => v
  | ⟨2, _⟩, ⟨2, _⟩ => v
  | ⟨0, _⟩, ⟨1, _⟩ => ![-(v 0 ^ 2 * v 1 ^ 3), -(v 0 * v 1 ^ 2)⁻¹]
  | ⟨1, _⟩, ⟨0, _⟩ => ![-(v 0 ^ 2 * v 1 ^ 3), -(v 0 * v 1 ^ 2)⁻¹]
  | ⟨0, _⟩, ⟨2, _⟩ => ![(v 1)⁻¹, -(v 0 * v 1 ^ 2)]
  | ⟨2, _⟩, ⟨0, _⟩ => ![-(v 0 ^ 2 * v 1), (v 0)⁻¹]
  | ⟨1, _⟩, ⟨2, _⟩ => ![-(v 0 * v 1 ^ 2), (v 1)⁻¹]
  | ⟨2, _⟩, ⟨1, _⟩ => ![-(v 0 * v 1 ^ 2), (v 1)⁻¹]

private def trCond (i j : Fin 3) (v : C2) : Prop :=
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => True
  | ⟨1, _⟩, ⟨1, _⟩ => True
  | ⟨2, _⟩, ⟨2, _⟩ => True
  | ⟨0, _⟩, ⟨1, _⟩ => v 0 ≠ 0 ∧ v 1 ≠ 0
  | ⟨1, _⟩, ⟨0, _⟩ => v 0 ≠ 0 ∧ v 1 ≠ 0
  | ⟨0, _⟩, ⟨2, _⟩ => v 1 ≠ 0
  | ⟨2, _⟩, ⟨0, _⟩ => v 0 ≠ 0
  | ⟨1, _⟩, ⟨2, _⟩ => v 1 ≠ 0
  | ⟨2, _⟩, ⟨1, _⟩ => v 1 ≠ 0

private lemma tr_eq (i j : Fin 3) (v : C2) (hv : (bChart i).symm v ∈ (bChart j).source) :
    trCond i j v ∧ bChart j ((bChart i).symm v) = trMap i j v := by
  fin_cases i <;> fin_cases j
  · exact ⟨trivial, (bChart0.right_inv trivial)⟩
  · have hne : -(v 0 * v 1 ^ 3) ≠ 0 := hv
    have h0 : v 0 ≠ 0 := fun h => hne (by simp [h])
    have h1 : v 1 ≠ 0 := fun h => hne (by simp [h])
    refine ⟨⟨h0, h1⟩, funext fun a => ?_⟩
    fin_cases a
    · change -(v 0 ^ 2 * v 1 ^ 3) = -(v 0 ^ 2 * v 1 ^ 3); rfl
    · change v 1 / -(v 0 * v 1 ^ 3) = -(v 0 * v 1 ^ 2)⁻¹
      field_simp [h0, h1]
  · have h1 : v 1 ≠ 0 := hv
    refine ⟨h1, funext fun a => ?_⟩
    fin_cases a; (change 1 / v 1 = (v 1)⁻¹; simp)
    (change -(v 0 * v 1 ^ 3) / v 1 = -(v 0 * v 1 ^ 2); field_simp [h1])
  · have hne : -(v 0 * v 1 ^ 3) ≠ 0 := hv
    have h0 : v 0 ≠ 0 := fun h => hne (by simp [h])
    have h1 : v 1 ≠ 0 := fun h => hne (by simp [h])
    refine ⟨⟨h0, h1⟩, funext fun a => ?_⟩
    fin_cases a
    · change -(v 0 ^ 2 * v 1 ^ 3) = -(v 0 ^ 2 * v 1 ^ 3); rfl
    · change v 1 / -(v 0 * v 1 ^ 3) = -(v 0 * v 1 ^ 2)⁻¹
      field_simp [h0, h1]
  · exact ⟨trivial, bChart1.right_inv trivial⟩
  · have h1 : v 1 ≠ 0 := hv
    refine ⟨h1, funext fun a => ?_⟩
    fin_cases a; (change -(v 0 * v 1 ^ 3) / v 1 = -(v 0 * v 1 ^ 2); field_simp [h1])
    (change 1 / v 1 = (v 1)⁻¹; simp)
  · have h0 : v 0 ≠ 0 := hv
    refine ⟨h0, funext fun a => ?_⟩
    fin_cases a; (change -(v 0 ^ 2 * v 1) = -(v 0 ^ 2 * v 1); rfl); (change 1 / v 0 = (v 0)⁻¹; simp)
  · have h1 : v 1 ≠ 0 := hv
    refine ⟨h1, funext fun a => ?_⟩
    fin_cases a; (change -(v 0 * v 1 ^ 2) = -(v 0 * v 1 ^ 2); rfl); (change 1 / v 1 = (v 1)⁻¹; simp)
  · exact ⟨trivial, bChart2.right_inv trivial⟩

private lemma contDiffAt_trMap (i j : Fin 3) (v : C2) (hc : trCond i j v) :
    ContDiffAt ℂ ∞ (trMap i j) v := by
  have c0 : ContDiffAt ℂ ∞ (fun w : C2 => w 0) v := (contDiff_apply ℂ ℂ (0 : Fin 2)).contDiffAt
  have c1 : ContDiffAt ℂ ∞ (fun w : C2 => w 1) v := (contDiff_apply ℂ ℂ (1 : Fin 2)).contDiffAt
  fin_cases i <;> fin_cases j
  · exact contDiffAt_id
  · exact contDiffAt_pi.mpr fun a => by
      fin_cases a
      · exact ((c0.pow 2).mul (c1.pow 3)).neg
      · exact ((c0.mul (c1.pow 2)).inv (mul_ne_zero hc.1 (pow_ne_zero 2 hc.2))).neg
  · exact contDiffAt_pi.mpr fun a => by
      fin_cases a
      · exact c1.inv hc
      · exact (c0.mul (c1.pow 2)).neg
  · exact contDiffAt_pi.mpr fun a => by
      fin_cases a
      · exact ((c0.pow 2).mul (c1.pow 3)).neg
      · exact ((c0.mul (c1.pow 2)).inv (mul_ne_zero hc.1 (pow_ne_zero 2 hc.2))).neg
  · exact contDiffAt_id
  · exact contDiffAt_pi.mpr fun a => by
      fin_cases a
      · exact (c0.mul (c1.pow 2)).neg
      · exact c1.inv hc
  · exact contDiffAt_pi.mpr fun a => by
      fin_cases a
      · exact ((c0.pow 2).mul c1).neg
      · exact c0.inv hc
  · exact contDiffAt_pi.mpr fun a => by
      fin_cases a
      · exact (c0.mul (c1.pow 2)).neg
      · exact c1.inv hc
  · exact contDiffAt_id

private instance instIsManifoldBlowupA2 :
    IsManifold (modelWithCornersSelf ℂ C2) ∞ BlowupA2 := by
  refine isManifold_of_contDiffOn (modelWithCornersSelf ℂ C2) ∞ BlowupA2 ?_
  rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩ v hv
  have hv' : v ∈ ((bChart i).symm ≫ₕ bChart j).source := by simpa using hv
  have hopen : IsOpen ((bChart i).symm ≫ₕ bChart j).source :=
    ((bChart i).symm ≫ₕ bChart j).open_source
  refine ((contDiffAt_trMap i j v (tr_eq i j v hv'.2).1).congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [hopen.mem_nhds hv'] with w hw
  exact (tr_eq i j w hw.2).2

private def signChart (k : Fin 3) : ℂ :=
  match k with
  | ⟨0, _⟩ => -1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1

private lemma fderiv_c2_apply {g : C2 → C2} {L₀ L₁ : C2 →L[ℂ] ℂ} {v : C2}
    (h₀ : HasFDerivAt (fun w : C2 => g w 0) L₀ v)
    (h₁ : HasFDerivAt (fun w : C2 => g w 1) L₁ v) (x : C2) :
    fderiv ℂ g v x 0 = L₀ x ∧ fderiv ℂ g v x 1 = L₁ x := by
  let L : Fin 2 → (C2 →L[ℂ] ℂ) := fun a => Fin.cases L₀ (fun _ => L₁) a
  have hF : HasFDerivAt g (ContinuousLinearMap.pi L) v :=
    hasFDerivAt_pi.mpr fun a => by fin_cases a; exact h₀; exact h₁
  rw [hF.fderiv]
  exact ⟨rfl, rfl⟩

private lemma det_fderiv_trMap (i j : Fin 3) (v : C2) (hc : trCond i j v) :
    signChart j *
      Matrix.det (fun a b : Fin 2 => fderiv ℂ (trMap i j) v (Pi.single b 1) a) =
        signChart i := by
  have d0 : HasFDerivAt (fun w : C2 => w 0) (ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2)) v :=
    hasFDerivAt_apply 0 v
  have d1 : HasFDerivAt (fun w : C2 => w 1) (ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2)) v :=
    hasFDerivAt_apply 1 v
  have hinv : ∀ {g : C2 → ℂ} {L : C2 →L[ℂ] ℂ}, g v ≠ 0 → HasFDerivAt g L v →
      HasFDerivAt (fun w => (g w)⁻¹) ((-(g v ^ 2)⁻¹) • L) v := fun {g L} hg hL => by
    refine ((hasFDerivAt_inv hg).comp v hL).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro w
    simp [smul_eq_mul, mul_comm]
  rw [show (Matrix.det fun a b : Fin 2 => fderiv ℂ (trMap i j) v (Pi.single b 1) a) =
      fderiv ℂ (trMap i j) v (Pi.single 0 1) 0 * fderiv ℂ (trMap i j) v (Pi.single 1 1) 1 -
      fderiv ℂ (trMap i j) v (Pi.single 1 1) 0 * fderiv ℂ (trMap i j) v (Pi.single 0 1) 1 from
    @Matrix.det_fin_two ℂ _ (fun a b => fderiv ℂ (trMap i j) v (Pi.single b 1) a)]
  fin_cases i <;> fin_cases j
  · dsimp only
    change signChart _ * (fderiv ℂ (fun w : C2 => w) v (Pi.single 0 1) 0 *
        fderiv ℂ (fun w : C2 => w) v (Pi.single 1 1) 1 -
        fderiv ℂ (fun w : C2 => w) v (Pi.single 1 1) 0 *
        fderiv ℂ (fun w : C2 => w) v (Pi.single 0 1) 1) = _
    rw [fderiv_fun_id]; simp [signChart]
  · have hA : HasFDerivAt (fun w : C2 => trMap 0 1 w 0) _ v :=
      ((d0.pow 2).mul (d1.pow 3)).neg
    have hB : HasFDerivAt (fun w : C2 => trMap 0 1 w 1) _ v :=
      (hinv (mul_ne_zero hc.1 (pow_ne_zero 2 hc.2)) (d0.mul (d1.pow 2))).neg
    obtain ⟨h00, h01⟩ := fderiv_c2_apply (g := trMap 0 1) hA hB (Pi.single 0 1)
    obtain ⟨h10, h11⟩ := fderiv_c2_apply (g := trMap 0 1) hA hB (Pi.single 1 1)
    change signChart 1 * (fderiv ℂ (trMap 0 1) v (Pi.single 0 1) 0 *
        fderiv ℂ (trMap 0 1) v (Pi.single 1 1) 1 -
        fderiv ℂ (trMap 0 1) v (Pi.single 1 1) 0 *
        fderiv ℂ (trMap 0 1) v (Pi.single 0 1) 1) = signChart 0
    rw [h00, h11, h10, h01]
    rcases hc with ⟨h0, h1⟩
    simp only [signChart, neg_apply, add_apply, smul_apply, ContinuousLinearMap.proj_apply,
      Pi.mul_apply, nsmul_eq_mul, smul_eq_mul, Pi.single_eq_same,
      Pi.single_eq_of_ne (Fin.ne_of_val_ne (by norm_num) : (0 : Fin 2) ≠ 1),
      Pi.single_eq_of_ne (Fin.ne_of_val_ne (by norm_num) : (1 : Fin 2) ≠ 0)]
    norm_num; field_simp [h0, h1]; ring
  · have hA : HasFDerivAt (fun w : C2 => trMap 0 2 w 0) _ v := hinv hc d1
    have hB : HasFDerivAt (fun w : C2 => trMap 0 2 w 1) _ v := (d0.mul (d1.pow 2)).neg
    obtain ⟨h00, h01⟩ := fderiv_c2_apply (g := trMap 0 2) hA hB (Pi.single 0 1)
    obtain ⟨h10, h11⟩ := fderiv_c2_apply (g := trMap 0 2) hA hB (Pi.single 1 1)
    change signChart 2 * (fderiv ℂ (trMap 0 2) v (Pi.single 0 1) 0 *
        fderiv ℂ (trMap 0 2) v (Pi.single 1 1) 1 -
        fderiv ℂ (trMap 0 2) v (Pi.single 1 1) 0 *
        fderiv ℂ (trMap 0 2) v (Pi.single 0 1) 1) = signChart 0
    rw [h00, h11, h10, h01]
    simp only [signChart, neg_apply, add_apply, smul_apply, ContinuousLinearMap.proj_apply,
      nsmul_eq_mul, smul_eq_mul, Pi.single_eq_same,
      Pi.single_eq_of_ne (Fin.ne_of_val_ne (by norm_num) : (0 : Fin 2) ≠ 1),
      Pi.single_eq_of_ne (Fin.ne_of_val_ne (by norm_num) : (1 : Fin 2) ≠ 0)]
    have hc' : v 1 ≠ 0 := hc
    norm_num; field_simp [hc']
  · have hA : HasFDerivAt (fun w : C2 => trMap 1 0 w 0) _ v :=
      ((d0.pow 2).mul (d1.pow 3)).neg
    have hB : HasFDerivAt (fun w : C2 => trMap 1 0 w 1) _ v :=
      (hinv (mul_ne_zero hc.1 (pow_ne_zero 2 hc.2)) (d0.mul (d1.pow 2))).neg
    obtain ⟨h00, h01⟩ := fderiv_c2_apply (g := trMap 1 0) hA hB (Pi.single 0 1)
    obtain ⟨h10, h11⟩ := fderiv_c2_apply (g := trMap 1 0) hA hB (Pi.single 1 1)
    change signChart 0 * (fderiv ℂ (trMap 1 0) v (Pi.single 0 1) 0 *
        fderiv ℂ (trMap 1 0) v (Pi.single 1 1) 1 -
        fderiv ℂ (trMap 1 0) v (Pi.single 1 1) 0 *
        fderiv ℂ (trMap 1 0) v (Pi.single 0 1) 1) = signChart 1
    rw [h00, h11, h10, h01]
    rcases hc with ⟨h0, h1⟩
    simp only [signChart, neg_apply, add_apply, smul_apply, ContinuousLinearMap.proj_apply,
      Pi.mul_apply, nsmul_eq_mul, smul_eq_mul, Pi.single_eq_same,
      Pi.single_eq_of_ne (Fin.ne_of_val_ne (by norm_num) : (0 : Fin 2) ≠ 1),
      Pi.single_eq_of_ne (Fin.ne_of_val_ne (by norm_num) : (1 : Fin 2) ≠ 0)]
    norm_num; field_simp [h0, h1]; ring
  · dsimp only
    change signChart _ * (fderiv ℂ (fun w : C2 => w) v (Pi.single 0 1) 0 *
        fderiv ℂ (fun w : C2 => w) v (Pi.single 1 1) 1 -
        fderiv ℂ (fun w : C2 => w) v (Pi.single 1 1) 0 *
        fderiv ℂ (fun w : C2 => w) v (Pi.single 0 1) 1) = _
    rw [fderiv_fun_id]; simp [signChart]
  · have hA : HasFDerivAt (fun w : C2 => trMap 1 2 w 0) _ v := (d0.mul (d1.pow 2)).neg
    have hB : HasFDerivAt (fun w : C2 => trMap 1 2 w 1) _ v := hinv hc d1
    obtain ⟨h00, h01⟩ := fderiv_c2_apply (g := trMap 1 2) hA hB (Pi.single 0 1)
    obtain ⟨h10, h11⟩ := fderiv_c2_apply (g := trMap 1 2) hA hB (Pi.single 1 1)
    change signChart 2 * (fderiv ℂ (trMap 1 2) v (Pi.single 0 1) 0 *
        fderiv ℂ (trMap 1 2) v (Pi.single 1 1) 1 -
        fderiv ℂ (trMap 1 2) v (Pi.single 1 1) 0 *
        fderiv ℂ (trMap 1 2) v (Pi.single 0 1) 1) = signChart 1
    rw [h00, h11, h10, h01]
    simp only [signChart, neg_apply, add_apply, smul_apply, ContinuousLinearMap.proj_apply,
      nsmul_eq_mul, smul_eq_mul, Pi.single_eq_same,
      Pi.single_eq_of_ne (Fin.ne_of_val_ne (by norm_num) : (0 : Fin 2) ≠ 1),
      Pi.single_eq_of_ne (Fin.ne_of_val_ne (by norm_num) : (1 : Fin 2) ≠ 0)]
    have hc' : v 1 ≠ 0 := hc
    norm_num; field_simp [hc']
  · have hA : HasFDerivAt (fun w : C2 => trMap 2 0 w 0) _ v := ((d0.pow 2).mul d1).neg
    have hB : HasFDerivAt (fun w : C2 => trMap 2 0 w 1) _ v := hinv hc d0
    obtain ⟨h00, h01⟩ := fderiv_c2_apply (g := trMap 2 0) hA hB (Pi.single 0 1)
    obtain ⟨h10, h11⟩ := fderiv_c2_apply (g := trMap 2 0) hA hB (Pi.single 1 1)
    change signChart 0 * (fderiv ℂ (trMap 2 0) v (Pi.single 0 1) 0 *
        fderiv ℂ (trMap 2 0) v (Pi.single 1 1) 1 -
        fderiv ℂ (trMap 2 0) v (Pi.single 1 1) 0 *
        fderiv ℂ (trMap 2 0) v (Pi.single 0 1) 1) = signChart 2
    rw [h00, h11, h10, h01]
    simp only [signChart, neg_apply, add_apply, smul_apply, ContinuousLinearMap.proj_apply,
      nsmul_eq_mul, smul_eq_mul, Pi.single_eq_same,
      Pi.single_eq_of_ne (Fin.ne_of_val_ne (by norm_num) : (0 : Fin 2) ≠ 1),
      Pi.single_eq_of_ne (Fin.ne_of_val_ne (by norm_num) : (1 : Fin 2) ≠ 0)]
    have hc' : v 0 ≠ 0 := hc
    norm_num; field_simp [hc']
  · have hA : HasFDerivAt (fun w : C2 => trMap 2 1 w 0) _ v := (d0.mul (d1.pow 2)).neg
    have hB : HasFDerivAt (fun w : C2 => trMap 2 1 w 1) _ v := hinv hc d1
    obtain ⟨h00, h01⟩ := fderiv_c2_apply (g := trMap 2 1) hA hB (Pi.single 0 1)
    obtain ⟨h10, h11⟩ := fderiv_c2_apply (g := trMap 2 1) hA hB (Pi.single 1 1)
    change signChart 1 * (fderiv ℂ (trMap 2 1) v (Pi.single 0 1) 0 *
        fderiv ℂ (trMap 2 1) v (Pi.single 1 1) 1 -
        fderiv ℂ (trMap 2 1) v (Pi.single 1 1) 0 *
        fderiv ℂ (trMap 2 1) v (Pi.single 0 1) 1) = signChart 2
    rw [h00, h11, h10, h01]
    simp only [signChart, neg_apply, add_apply, smul_apply, ContinuousLinearMap.proj_apply,
      nsmul_eq_mul, smul_eq_mul, Pi.single_eq_same,
      Pi.single_eq_of_ne (Fin.ne_of_val_ne (by norm_num) : (0 : Fin 2) ≠ 1),
      Pi.single_eq_of_ne (Fin.ne_of_val_ne (by norm_num) : (1 : Fin 2) ≠ 0)]
    have hc' : v 1 ≠ 0 := hc
    norm_num; field_simp [hc']
  · dsimp only
    change signChart _ * (fderiv ℂ (fun w : C2 => w) v (Pi.single 0 1) 0 *
        fderiv ℂ (fun w : C2 => w) v (Pi.single 1 1) 1 -
        fderiv ℂ (fun w : C2 => w) v (Pi.single 1 1) 0 *
        fderiv ℂ (fun w : C2 => w) v (Pi.single 0 1) 1) = _
    rw [fderiv_fun_id]; simp [signChart]

private noncomputable def muChart (k : Fin 3) : C2 → C3 :=
  match k with
  | ⟨0, _⟩ => mu0
  | ⟨1, _⟩ => mu1
  | ⟨2, _⟩ => mu2

private lemma muA2_comp_symm (k : Fin 3) : muA2 ∘ (bChart k).symm = muChart k := by
  ext v i; fin_cases k <;> rfl

private lemma contDiff_muChart (k : Fin 3) : ContDiff ℂ ∞ (muChart k) := by
  have c0 : ContDiff ℂ ∞ (fun w : C2 => w 0) := contDiff_apply ℂ ℂ (0 : Fin 2)
  have c1 : ContDiff ℂ ∞ (fun w : C2 => w 1) := contDiff_apply ℂ ℂ (1 : Fin 2)
  fin_cases k
  · exact contDiff_pi.mpr fun i => by
      fin_cases i
      · exact c0
      · exact ((c0.pow 2).mul (c1.pow 3)).neg
      · exact c0.mul c1
  · exact contDiff_pi.mpr fun i => by
      fin_cases i
      · exact ((c0.pow 2).mul (c1.pow 3)).neg
      · exact c0
      · exact c0.mul c1
  · exact contDiff_pi.mpr fun i => by
      fin_cases i
      · exact ((c0.pow 2).mul c1).neg
      · exact (c0.mul (c1.pow 2)).neg
      · exact (c0.mul c1).neg

private lemma muA2_holomorphic :
    ContMDiff (modelWithCornersSelf ℂ C2) (modelWithCornersSelf ℂ C3) ∞ muA2 := by
  intro y
  rw [contMDiffAt_iff]
  refine ⟨(continuous_fst.comp continuous_subtype_val).continuousAt, ?_⟩
  have heq : muA2 ∘ (extChartAt (modelWithCornersSelf ℂ C2) y).symm = muChart (chartIdx y) := by
    ext w i; exact congrFun (congrFun (muA2_comp_symm (chartIdx y)) w) i
  exact ((contDiff_muChart (chartIdx y)).contDiffAt.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun w => congrFun heq w)).contDiffWithinAt

private lemma mfderiv_muA2 (y : BlowupA2) :
    mfderiv (modelWithCornersSelf ℂ C2) (modelWithCornersSelf ℂ C3) muA2 y =
      fderiv ℂ (muChart (chartIdx y)) (bChart (chartIdx y) y) := by
  have hmd : MDifferentiableAt (modelWithCornersSelf ℂ C2) (modelWithCornersSelf ℂ C3) muA2 y :=
    (muA2_holomorphic y).mdifferentiableAt (by simp)
  simp only [mfderiv, hmd, ↓reduceIte]
  have h1 : Set.range (modelWithCornersSelf ℂ C2) = Set.univ := Set.range_id
  rw [h1, fderivWithin_univ]
  have h2 : writtenInExtChartAt (modelWithCornersSelf ℂ C2) (modelWithCornersSelf ℂ C3) y muA2 =
      muChart (chartIdx y) := by
    ext w i; exact congrFun (congrFun (muA2_comp_symm (chartIdx y)) w) i
  rw [h2]; rfl

private lemma fderiv_c3_apply {g : C2 → C3} {L₀ L₁ L₂ : C2 →L[ℂ] ℂ} {u : C2}
    (h₀ : HasFDerivAt (fun w : C2 => g w 0) L₀ u)
    (h₁ : HasFDerivAt (fun w : C2 => g w 1) L₁ u)
    (h₂ : HasFDerivAt (fun w : C2 => g w 2) L₂ u) (x : C2) :
    fderiv ℂ g u x 0 = L₀ x ∧ fderiv ℂ g u x 1 = L₁ x ∧ fderiv ℂ g u x 2 = L₂ x := by
  let L : Fin 3 → (C2 →L[ℂ] ℂ) := fun j =>
    match j with | ⟨0, _⟩ => L₀ | ⟨1, _⟩ => L₁ | ⟨2, _⟩ => L₂
  have hF : HasFDerivAt g (ContinuousLinearMap.pi L) u :=
    hasFDerivAt_pi.mpr fun j => by fin_cases j; exact h₀; exact h₁; exact h₂
  rw [hF.fderiv]; exact ⟨rfl, rfl, rfl⟩

private lemma fderiv_muChart_one (k : Fin 3) (u : C2) {L₀ L₁ L₂ : C2 →L[ℂ] ℂ}
    (h₀ : HasFDerivAt (fun w : C2 => muChart k w 0) L₀ u)
    (h₁ : HasFDerivAt (fun w : C2 => muChart k w 1) L₁ u)
    (h₂ : HasFDerivAt (fun w : C2 => muChart k w 2) L₂ u) (i : Fin 3) :
    Matrix.det (fun a c : Fin 2 =>
        fderiv ℂ (muChart k) u (Pi.single c 1) (i.succAbove a)) =
      match i with
      | ⟨0, _⟩ => L₁ (Pi.single 0 1) * L₂ (Pi.single 1 1) - L₁ (Pi.single 1 1) * L₂ (Pi.single 0 1)
      | ⟨1, _⟩ => L₀ (Pi.single 0 1) * L₂ (Pi.single 1 1) - L₀ (Pi.single 1 1) * L₂ (Pi.single 0 1)
      | ⟨2, _⟩ =>
        L₀ (Pi.single 0 1) * L₁ (Pi.single 1 1) - L₀ (Pi.single 1 1) * L₁ (Pi.single 0 1) := by
  obtain ⟨ha0, ha1, ha2⟩ := fderiv_c3_apply h₀ h₁ h₂ (Pi.single 0 1)
  obtain ⟨hb0, hb1, hb2⟩ := fderiv_c3_apply h₀ h₁ h₂ (Pi.single 1 1)
  rw [show (Matrix.det fun a c : Fin 2 =>
        fderiv ℂ (muChart k) u (Pi.single c 1) (i.succAbove a)) =
      fderiv ℂ (muChart k) u (Pi.single 0 1) (i.succAbove 0) *
        fderiv ℂ (muChart k) u (Pi.single 1 1) (i.succAbove 1) -
      fderiv ℂ (muChart k) u (Pi.single 1 1) (i.succAbove 0) *
        fderiv ℂ (muChart k) u (Pi.single 0 1) (i.succAbove 1) from
    @Matrix.det_fin_two ℂ _ (fun a c =>
      fderiv ℂ (muChart k) u (Pi.single c 1) (i.succAbove a))]
  fin_cases i
  · exact congrArg₂ Sub.sub (congrArg₂ (· * ·) ha1 hb2) (congrArg₂ (· * ·) hb1 ha2)
  · exact congrArg₂ Sub.sub (congrArg₂ (· * ·) ha0 hb2) (congrArg₂ (· * ·) hb0 ha2)
  · exact congrArg₂ Sub.sub (congrArg₂ (· * ·) ha0 hb1) (congrArg₂ (· * ·) hb0 ha1)

private lemma fderiv_muChart_det (k : Fin 3) (u : C2) (i : Fin 3) :
    MvPolynomial.eval (muChart k u) (MvPolynomial.pderiv i f2) * signChart k =
      (-1 : ℂ) ^ (i : ℕ) *
        Matrix.det (fun a c : Fin 2 =>
          fderiv ℂ (muChart k) u (Pi.single c 1) (i.succAbove a)) := by
  have d0 : HasFDerivAt (fun w : C2 => w 0) (ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2)) u :=
    hasFDerivAt_apply 0 u
  have d1 : HasFDerivAt (fun w : C2 => w 1) (ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2)) u :=
    hasFDerivAt_apply 1 u
  have hne01 : (0 : Fin 2) ≠ 1 := Fin.ne_of_val_ne (by norm_num)
  have hne10 : (1 : Fin 2) ≠ 0 := Fin.ne_of_val_ne (by norm_num)
  fin_cases k
  · have hdet := fderiv_muChart_one 0 u d0 ((d0.pow 2).mul (d1.pow 3)).neg (d0.mul d1) i
    refine Eq.trans ?_ (congrArg ((-1 : ℂ) ^ (i : ℕ) * ·) hdet.symm)
    fin_cases i <;>
      (simp only [muChart, mu0, eval_pderiv_f2, signChart, neg_apply, add_apply, smul_apply,
        ContinuousLinearMap.proj_apply, nsmul_eq_mul, smul_eq_mul, Pi.single_eq_same,
        Pi.single_eq_of_ne hne01, Pi.single_eq_of_ne hne10, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two];
       norm_num; try ring)
  · have hdet := fderiv_muChart_one 1 u ((d0.pow 2).mul (d1.pow 3)).neg d0 (d0.mul d1) i
    refine Eq.trans ?_ (congrArg ((-1 : ℂ) ^ (i : ℕ) * ·) hdet.symm)
    fin_cases i <;>
      (simp only [muChart, mu1, eval_pderiv_f2, signChart, neg_apply, add_apply, smul_apply,
        ContinuousLinearMap.proj_apply, nsmul_eq_mul, smul_eq_mul, Pi.single_eq_same,
        Pi.single_eq_of_ne hne01, Pi.single_eq_of_ne hne10, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two];
       norm_num; try ring)
  · have hdet := fderiv_muChart_one 2 u ((d0.pow 2).mul d1).neg
      (d0.mul (d1.pow 2)).neg (d0.mul d1).neg i
    refine Eq.trans ?_ (congrArg ((-1 : ℂ) ^ (i : ℕ) * ·) hdet.symm)
    fin_cases i <;>
      (simp only [muChart, mu2, eval_pderiv_f2, signChart, neg_apply, add_apply, smul_apply,
        ContinuousLinearMap.proj_apply, nsmul_eq_mul, smul_eq_mul, Pi.single_eq_same,
        Pi.single_eq_of_ne hne01, Pi.single_eq_of_ne hne10, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two];
       norm_num; try ring)

private lemma muA2_immersion_away (y : BlowupA2) (hy : muA2 y ≠ 0) :
    Function.Injective
      (mfderiv (modelWithCornersSelf ℂ C2) (modelWithCornersSelf ℂ C3) muA2 y) := by
  set k := chartIdx y
  set u := bChart k y
  have hmu : muChart k u = muA2 y := by
    rw [← muA2_comp_symm k, Function.comp_apply, (bChart k).left_inv (mem_bChart_chartIdx y)]
  have hnz : ∃ i : Fin 3, MvPolynomial.eval (muChart k u) (MvPolynomial.pderiv i f2) ≠ 0 := by
    by_contra hall
    push Not at hall
    rw [hmu] at hall
    have h0 := hall 0; simp [eval_pderiv_f2] at h0
    have h1 := hall 1; simp [eval_pderiv_f2] at h1
    have h2 := hall 2; simp [eval_pderiv_f2] at h2
    exact hy (funext fun j => by fin_cases j <;> assumption)
  obtain ⟨i, hi⟩ := hnz
  have hsk_all : ∀ c : Fin 3, signChart c ≠ 0 := fun c => by fin_cases c <;> simp [signChart]
  have hsk : signChart k ≠ 0 := hsk_all k
  have hdet_ne : Matrix.det (fun a c : Fin 2 =>
      fderiv ℂ (muChart k) u (Pi.single c 1) (i.succAbove a)) ≠ 0 := by
    intro h0
    have := fderiv_muChart_det k u i
    rw [h0, mul_zero] at this
    exact mul_ne_zero hi hsk this
  rw [mfderiv_muA2]
  intro w₁ w₂ hw
  let w₁' : C2 := w₁
  let w₂' : C2 := w₂
  set w : C2 := w₁' - w₂'
  have hw0 : fderiv ℂ (muChart k) u w = 0 := by
    rw [map_sub, sub_eq_zero]; exact hw
  have hlin : w = w 0 • Pi.single 0 1 + w 1 • Pi.single 1 1 := by
    ext c; fin_cases c <;> simp
  set M : Matrix (Fin 2) (Fin 2) ℂ := fun a c =>
    fderiv ℂ (muChart k) u (Pi.single c 1) (i.succAbove a)
  have hMw : M.mulVec w = 0 := by
    ext a
    have := congrFun hw0 (i.succAbove a)
    rw [hlin, map_add, map_smul, map_smul] at this
    simpa [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using this
  have hw_eq : w = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet_ne hMw
  exact sub_eq_zero.mp hw_eq

private lemma muA2_dense_away : Dense {y : BlowupA2 | muA2 y ≠ 0} := by
  intro y
  rw [mem_closure_iff_nhds]
  intro U hU
  set k := chartIdx y
  set u := bChart k y
  have htarg : ∀ c : Fin 3, (bChart c).target = Set.univ := fun c => by fin_cases c <;> rfl
  have hpre : (bChart k).symm ⁻¹' U ∈ nhds u := by
    apply ((bChart k).continuousOn_invFun.continuousAt
      (by rw [htarg k]; exact Filter.univ_mem)).preimage_mem_nhds
    change U ∈ nhds ((bChart k).symm u)
    rwa [(bChart k).left_inv (mem_bChart_chartIdx y)]
  rcases Metric.mem_nhds_iff.mp hpre with ⟨ε, hε, hball⟩
  let step (r : ℝ) : C2 := fun a => u a + (r : ℂ)
  have hstep : ∀ r : ℝ, 0 < r → r < ε → step r ∈ Metric.ball u ε := fun r hr hrε => by
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro a
    rw [dist_eq_norm, show step r a - u a = (r : ℂ) by simp [step],
      Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact hrε
  have h1 : step (ε / 2) ∈ Metric.ball u ε := hstep _ (half_pos hε) (by linarith)
  have h2 : step (ε / 3) ∈ Metric.ball u ε := hstep _ (by positivity) (by linarith)
  have h3 : step (ε / 4) ∈ Metric.ball u ε := hstep _ (by positivity) (by linarith)
  have hpick : ∃ v ∈ Metric.ball u ε, v 0 ≠ 0 ∧ v 1 ≠ 0 := by
    by_cases ha0 : step (ε / 2) 0 = 0
    · have hb0 : step (ε / 3) 0 ≠ 0 := fun h => by
        have : ((ε / 2 : ℝ) : ℂ) = ((ε / 3 : ℝ) : ℂ) := by linear_combination ha0 - h
        have : ε / 2 = ε / 3 := Complex.ofReal_injective this
        linarith
      have hc0 : step (ε / 4) 0 ≠ 0 := fun h => by
        have : ((ε / 2 : ℝ) : ℂ) = ((ε / 4 : ℝ) : ℂ) := by linear_combination ha0 - h
        have : ε / 2 = ε / 4 := Complex.ofReal_injective this
        linarith
      by_cases hb1 : step (ε / 3) 1 = 0
      · refine ⟨step (ε / 4), h3, hc0, fun h => ?_⟩
        have : ((ε / 3 : ℝ) : ℂ) = ((ε / 4 : ℝ) : ℂ) := by linear_combination hb1 - h
        have : ε / 3 = ε / 4 := Complex.ofReal_injective this
        linarith
      · exact ⟨step (ε / 3), h2, hb0, hb1⟩
    · by_cases ha1 : step (ε / 2) 1 = 0
      · have hb1 : step (ε / 3) 1 ≠ 0 := fun h => by
          have : ((ε / 2 : ℝ) : ℂ) = ((ε / 3 : ℝ) : ℂ) := by linear_combination ha1 - h
          have : ε / 2 = ε / 3 := Complex.ofReal_injective this
          linarith
        have hc1 : step (ε / 4) 1 ≠ 0 := fun h => by
          have : ((ε / 2 : ℝ) : ℂ) = ((ε / 4 : ℝ) : ℂ) := by linear_combination ha1 - h
          have : ε / 2 = ε / 4 := Complex.ofReal_injective this
          linarith
        by_cases hb0 : step (ε / 3) 0 = 0
        · refine ⟨step (ε / 4), h3, fun h => ?_, hc1⟩
          have : ((ε / 3 : ℝ) : ℂ) = ((ε / 4 : ℝ) : ℂ) := by linear_combination hb0 - h
          have : ε / 3 = ε / 4 := Complex.ofReal_injective this
          linarith
        · exact ⟨step (ε / 3), h2, hb0, hb1⟩
      · exact ⟨step (ε / 2), h1, ha0, ha1⟩
  rcases hpick with ⟨v, hv, hv0, hv1⟩
  refine ⟨(bChart k).symm v, hball hv, ?_⟩
  change (muA2 ∘ (bChart k).symm) v ≠ 0
  rw [muA2_comp_symm]
  have hnz_all : ∀ c : Fin 3, muChart c v ≠ 0 := fun c => by
    fin_cases c
    · intro h; exact hv0 (by simpa [muChart, mu0] using congrFun h 0)
    · intro h; exact hv0 (by simpa [muChart, mu1] using congrFun h 1)
    · intro h; exact mul_ne_zero hv0 hv1 (by simpa [muChart, mu2] using congrFun h 2)
  exact hnz_all k

private noncomputable def resA2 : HypersurfaceResolution f2 where
  nbhd := Set.univ
  isOpen_nbhd := isOpen_univ
  zero_mem_nbhd := trivial
  Carrier := BlowupA2
  instTop := inferInstance
  instT2 := inferInstance
  instCharted := instChartedBlowupA2
  instManifold := instIsManifoldBlowupA2
  toFun := muA2
  mapsTo y := ⟨trivial, muA2_mem_locus y⟩
  holomorphic := muA2_holomorphic
  isProper := muA2_isProper
  dense_away := muA2_dense_away
  invFun z := ⟨(z.1, cp2Mk ⟨z.1, z.2.2.2⟩),
    ⟨fun i j => mul_comm (z.1 i) (z.1 j), by
      have hz : z.1 0 * z.1 1 + z.1 2 ^ 3 = 0 := by simpa [HypersurfaceLocus, eval_f2] using z.2.2.1
      linear_combination hz⟩⟩
  continuous_invFun := Continuous.subtype_mk
    (continuous_subtype_val.prodMk
      (continuous_quot_mk.comp (continuous_subtype_val.subtype_mk _))) _
  right_inv _ := rfl
  left_inv := by
    rintro ⟨⟨x, p⟩, hp⟩ hx
    refine Quotient.inductionOn' p (fun u hp => ?_) hp
    apply Subtype.ext; refine Prod.ext rfl ?_
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
    have huk : u.1 k ≠ 0 := fun h0 => by
      apply u.2; ext j
      have := hp.1 k j; rw [h0, mul_zero] at this
      exact (mul_eq_zero.mp this).resolve_left hk
    refine Quotient.sound ⟨Units.mk0 (u.1 k / x k) (div_ne_zero huk hk), funext fun j => ?_⟩
    change (u.1 k / x k) * x j = u.1 j
    have hk' : x k ≠ 0 := hk
    have hjk : x j * u.1 k = x k * u.1 j := hp.1 j k
    rw [div_mul_eq_mul_div, mul_comm (u.1 k), hjk, mul_div_cancel_left₀ _ hk']
  immersion_away := muA2_immersion_away

private noncomputable def etaA2 (y : BlowupA2) :
    TangentSpace (modelWithCornersSelf ℂ C2) y [⋀^Fin 2]→ₗ[ℂ] ℂ :=
  signChart (chartIdx y) •
    (Matrix.detRowAlternating : (Fin 2 → ℂ) [⋀^Fin 2]→ₗ[ℂ] ℂ)

private lemma f2_rational : IsRationalHypersurfaceSing f2 := by
  refine ⟨resA2, etaA2, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    have hconst : ∀ u ∈ (bChart i).target,
        etaA2 ((bChart i).symm u)
          (fun b : Fin 2 =>
            mfderiv (modelWithCornersSelf ℂ C2) (modelWithCornersSelf ℂ C2)
              (bChart i).symm u (Pi.single b 1)) = signChart i := by
      intro u _
      set y := (bChart i).symm u
      set j := chartIdx y
      have hmem : (bChart i).symm u ∈ (bChart j).source := mem_bChart_chartIdx y
      have hopen : IsOpen ((bChart i).symm ⁻¹' (bChart j).source) := by
        have hsrc : (bChart i).target = Set.univ := by
          fin_cases i <;> rfl
        convert ((bChart i).symm ≫ₕ bChart j).open_source using 1
        ext w; simp [hsrc]
      have hev : (bChart j ∘ (bChart i).symm) =ᶠ[nhds u] trMap i j := by
        filter_upwards [hopen.mem_nhds hmem] with w hw
        exact (tr_eq i j w hw).2
      have hcd : ContMDiffAt (modelWithCornersSelf ℂ C2) (modelWithCornersSelf ℂ C2) ∞
          (bChart i).symm u := by
        rw [contMDiffAt_iff]
        have hsrc : (bChart i).target = Set.univ := by fin_cases i <;> rfl
        refine ⟨(bChart i).continuousOn_invFun.continuousAt
          (by rw [hsrc]; exact Filter.univ_mem), ?_⟩
        exact ((contDiffAt_trMap i j u (tr_eq i j u hmem).1).congr_of_eventuallyEq
          hev).contDiffWithinAt
      have hmf : mfderiv (modelWithCornersSelf ℂ C2) (modelWithCornersSelf ℂ C2)
          (bChart i).symm u = fderiv ℂ (trMap i j) u := by
        have hmd' : MDifferentiableAt (modelWithCornersSelf ℂ C2) (modelWithCornersSelf ℂ C2)
            (bChart i).symm u := hcd.mdifferentiableAt (by simp)
        simp only [mfderiv, hmd', ↓reduceIte]
        have h1 : Set.range (modelWithCornersSelf ℂ C2) = Set.univ := Set.range_id
        rw [h1, fderivWithin_univ]
        exact hev.fderiv_eq
      have hrow_col : Matrix.det (fun b a : Fin 2 => fderiv ℂ (trMap i j) u (Pi.single b 1) a) =
          Matrix.det (fun a b : Fin 2 => fderiv ℂ (trMap i j) u (Pi.single b 1) a) := by
        let M : Matrix (Fin 2) (Fin 2) ℂ := fun a b => fderiv ℂ (trMap i j) u (Pi.single b 1) a
        exact Matrix.det_transpose M
      have hdet_eq :
          Matrix.det (fun b a : Fin 2 =>
            mfderiv (modelWithCornersSelf ℂ C2) (modelWithCornersSelf ℂ C2)
              (bChart i).symm u (Pi.single b 1) a) =
          Matrix.det (fun b a : Fin 2 => fderiv ℂ (trMap i j) u (Pi.single b 1) a) :=
        congrArg Matrix.det (funext fun b => funext fun a => by rw [hmf]; rfl)
      change signChart j *
        Matrix.det (fun b a : Fin 2 =>
          mfderiv (modelWithCornersSelf ℂ C2) (modelWithCornersSelf ℂ C2)
            (bChart i).symm u (Pi.single b 1) a) = signChart i
      rw [hdet_eq, hrow_col]
      exact det_fderiv_trMap i j u (tr_eq i j u hmem).1
    exact contDiffOn_const.congr hconst
  · intro (y : BlowupA2) _ i (v : Fin 2 → TangentSpace (modelWithCornersSelf ℂ C2) y)
    change MvPolynomial.eval (muA2 y) (MvPolynomial.pderiv i f2) * etaA2 y v =
      (-1 : ℂ) ^ (i : ℕ) *
        Matrix.det (fun a b : Fin 2 =>
          mfderiv (modelWithCornersSelf ℂ C2) (modelWithCornersSelf ℂ C3) muA2 y (v b)
            (i.succAbove a))
    set k := chartIdx y
    set u := bChart k y
    have hmu : muA2 y = muChart k u := by
      rw [← muA2_comp_symm k, Function.comp_apply, (bChart k).left_inv (mem_bChart_chartIdx y)]
    let v' : Fin 2 → C2 := v
    set L := fderiv ℂ (muChart k) u
    set A : Matrix (Fin 2) (Fin 2) ℂ := fun a c => L (Pi.single c 1) (i.succAbove a)
    set B : Matrix (Fin 2) (Fin 2) ℂ := fun c b => v' b c
    have hAB : (fun a b : Fin 2 => L (v' b) (i.succAbove a)) = A * B := by
      ext a b
      have hvb : v' b = v' b 0 • Pi.single 0 1 + v' b 1 • Pi.single 1 1 :=
        funext fun c => by fin_cases c <;> simp
      calc L (v' b) (i.succAbove a)
          = L (v' b 0 • Pi.single 0 1 + v' b 1 • Pi.single 1 1) (i.succAbove a) := by rw [← hvb]
        _ = (A * B) a b := by
            rw [map_add, map_smul, map_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
              smul_eq_mul, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two]
            dsimp only [A, B]; ring
    have hdet_eq :
        Matrix.det (fun a b : Fin 2 =>
          mfderiv (modelWithCornersSelf ℂ C2) (modelWithCornersSelf ℂ C3) muA2 y (v b)
            (i.succAbove a)) = Matrix.det (A * B) := by
      rw [← hAB]
      exact congrArg Matrix.det (funext fun a => funext fun b => by rw [mfderiv_muA2]; rfl)
    have hBt : Matrix.det (fun b c : Fin 2 => v' b c) = Matrix.det B :=
      Matrix.det_transpose B
    rw [hdet_eq, hmu]
    change MvPolynomial.eval (muChart k u) (MvPolynomial.pderiv i f2) *
        (signChart k * Matrix.det (fun b c : Fin 2 => v' b c)) =
      (-1 : ℂ) ^ (i : ℕ) * Matrix.det (A * B)
    rw [Matrix.det_mul]
    rw [hBt, ← mul_assoc, fderiv_muChart_det k u i, mul_assoc]

/-! ### Section 3: Free `ℤ/3ℤ` action on `V(f₂) \ {0}` and local cohomology calculation -/

private noncomputable def zeta : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / 3)

private lemma zeta_cubed : zeta ^ 3 = 1 := by
  rw [zeta, ← Complex.exp_nat_mul]
  push_cast
  have : (3 : ℂ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I := by ring
  rw [this, Complex.exp_two_pi_mul_I]

private lemma zeta_ne_one : zeta ≠ 1 := by
  intro h
  have him : Complex.im zeta = Real.sin (2 * Real.pi / 3) := by
    have : (2 * Real.pi * Complex.I / 3 : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [zeta, this, Complex.exp_mul_I, Complex.add_im, Complex.cos_ofReal_im,
      Complex.mul_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hpos : 0 < Real.sin (2 * Real.pi / 3) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  rw [h, Complex.one_im] at him
  linarith

private lemma zeta_sq_ne_one : zeta ^ 2 ≠ 1 := by
  intro h
  apply zeta_ne_one
  have h1 : zeta * zeta ^ 2 = 1 := by
    rw [show zeta * zeta ^ 2 = zeta ^ 3 by ring, zeta_cubed]
  rwa [h, mul_one] at h1

private noncomputable def zetaUnit : ℂˣ where
  val := zeta
  inv := zeta ^ 2
  val_inv := by rw [show zeta * zeta ^ 2 = zeta ^ 3 by ring, zeta_cubed]
  inv_val := by rw [show zeta ^ 2 * zeta = zeta ^ 3 by ring, zeta_cubed]

private lemma zetaUnit_pow_mod (a b : ℕ) (hab : a % 3 = b % 3) :
    zetaUnit ^ a = zetaUnit ^ b := by
  have h3 : zetaUnit ^ 3 = 1 := Units.ext (by simp [zetaUnit, zeta_cubed])
  have hmod : ∀ n : ℕ, zetaUnit ^ n = zetaUnit ^ (n % 3) := fun n => by
    conv_lhs => rw [← Nat.div_add_mod n 3]
    rw [pow_add, pow_mul, h3, one_pow, one_mul]
  rw [hmod a, hmod b, hab]

private noncomputable def diagGL (k : ℕ) : Matrix.GeneralLinearGroup (Fin 3) ℂ where
  val := Matrix.diagonal ![zeta ^ k, zeta ^ (2 * k), zeta ^ k]
  inv := Matrix.diagonal ![zeta ^ (2 * k), zeta ^ k, zeta ^ (2 * k)]
  val_inv := by
    have h12 : zeta ^ k * zeta ^ (2 * k) = 1 := by
      rw [← pow_add, show k + 2 * k = 3 * k by ring, pow_mul, zeta_cubed, one_pow]
    rw [Matrix.diagonal_mul_diagonal]
    have h21 : zeta ^ (2 * k) * zeta ^ k = 1 := mul_comm (zeta ^ k) _ ▸ h12
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, h12, h21]
  inv_val := by
    have h12 : zeta ^ k * zeta ^ (2 * k) = 1 := by
      rw [← pow_add, show k + 2 * k = 3 * k by ring, pow_mul, zeta_cubed, one_pow]
    rw [Matrix.diagonal_mul_diagonal]
    have h21 : zeta ^ (2 * k) * zeta ^ k = 1 := mul_comm (zeta ^ k) _ ▸ h12
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, h12, h21]

private lemma diagGL_mod (a b : ℕ) (hab : a % 3 = b % 3) : diagGL a = diagGL b := by
  have h1 : zeta ^ a = zeta ^ b := congrArg Units.val (zetaUnit_pow_mod a b hab)
  have h2 : zeta ^ (2 * a) = zeta ^ (2 * b) :=
    congrArg Units.val (zetaUnit_pow_mod (2 * a) (2 * b) (by omega))
  exact Units.ext (by simp [diagGL, h1, h2])

private noncomputable def repA2 : CyclicGroup 3 →* Matrix.GeneralLinearGroup (Fin 3) ℂ where
  toFun g := diagGL (Multiplicative.toAdd g).val
  map_one' := by
    change diagGL (0 : ZMod 3).val = 1
    exact Units.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [diagGL])
  map_mul' g₁ g₂ := by
    have hval : (Multiplicative.toAdd (g₁ * g₂)).val % 3 =
        ((Multiplicative.toAdd g₁).val + (Multiplicative.toAdd g₂).val) % 3 := by
      change (Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂).val % 3 = _
      rw [ZMod.val_add, Nat.mod_mod]
    rw [diagGL_mod _ _ hval]
    refine Units.ext ?_
    change Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, pow_add, mul_add]

private lemma polyAct_repA2_X (g : CyclicGroup 3) :
    let k := (Multiplicative.toAdd g⁻¹).val
    polyAct repA2 g (MvPolynomial.X 0) = zeta ^ k • MvPolynomial.X 0 ∧
    polyAct repA2 g (MvPolynomial.X 1) = zeta ^ (2 * k) • MvPolynomial.X 1 ∧
    polyAct repA2 g (MvPolynomial.X 2) = zeta ^ k • MvPolynomial.X 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [polyAct, polyActVec, repA2, diagGL, Fin.sum_univ_three]

private noncomputable def actA2 : CyclicHypersurfaceAction 3 f2 where
  rep := repA2
  eigenChar := 1
  polyAct_f g := by
    obtain ⟨h0, h1, h2⟩ := polyAct_repA2_X g
    set k := (Multiplicative.toAdd g⁻¹).val
    change polyAct repA2 g (MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 2 ^ 3) =
      (((1 : CyclicGroup 3 →* ℂˣ) g : ℂˣ) : ℂ) • f2
    rw [MonoidHom.one_apply, Units.val_one, one_smul, map_add, map_mul, map_pow, h0, h1, h2]
    have hz1 : zeta ^ k * zeta ^ (2 * k) = 1 := by
      rw [← pow_add, show k + 2 * k = 3 * k by ring, pow_mul, zeta_cubed, one_pow]
    have hz2 : (zeta ^ k) ^ 3 = 1 := by
      rw [← pow_mul, mul_comm k 3, pow_mul, zeta_cubed, one_pow]
    rw [smul_mul_smul_comm, hz1, one_smul, smul_pow, hz2, one_smul]; rfl
  free_outside_origin g z _ hz hfix := by
    by_contra hg
    set a : ZMod 3 := Multiplicative.toAdd g
    have ha : a ≠ 0 := fun h => hg (Multiplicative.toAdd.injective h)
    have hval : a.val = 1 ∨ a.val = 2 := by
      have hlt : a.val < 3 := a.val_lt
      have hne0 : a.val ≠ 0 := fun h => ha ((ZMod.val_eq_zero a).mp h)
      omega
    have hzk : zeta ^ a.val ≠ 1 := by
      rcases hval with h1 | h2
      · simpa [h1] using zeta_ne_one
      · simpa [h2] using zeta_sq_ne_one
    have hz2k : zeta ^ (2 * a.val) ≠ 1 := by
      rcases hval with h1 | h2
      · simpa [h1] using zeta_sq_ne_one
      · have h4 : zeta ^ (2 * 2) = zeta := by
          calc zeta ^ (2 * 2) = zeta ^ 3 * zeta := by ring
            _ = zeta := by rw [zeta_cubed, one_mul]
        rw [h2, h4]; exact zeta_ne_one
    apply hz; ext i
    have hi := congrFun hfix i
    fin_cases i
    · have h : zeta ^ a.val * z 0 = z 0 := by
        simpa [repA2, diagGL, Matrix.mulVec_diagonal] using hi
      exact (mul_eq_zero.mp
        (show (zeta ^ a.val - 1) * z 0 = 0 by linear_combination h)).resolve_left
        (sub_ne_zero.mpr hzk)
    · have h : zeta ^ (2 * a.val) * z 1 = z 1 := by
        simpa [repA2, diagGL, Matrix.mulVec_diagonal] using hi
      exact (mul_eq_zero.mp
        (show (zeta ^ (2 * a.val) - 1) * z 1 = 0 by linear_combination h)).resolve_left
        (sub_ne_zero.mpr hz2k)
    · have h : zeta ^ a.val * z 2 = z 2 := by
        simpa [repA2, diagGL, Matrix.mulVec_diagonal] using hi
      exact (mul_eq_zero.mp
        (show (zeta ^ a.val - 1) * z 2 = 0 by linear_combination h)).resolve_left
        (sub_ne_zero.mpr hzk)

private def g1 : CyclicGroup 3 := Multiplicative.ofAdd (1 : ZMod 3)

private lemma residueChar_actA2 (g : CyclicGroup 3) :
    (residueChar actA2 g : ℂ) = zeta ^ (2 * (Multiplicative.toAdd g).val) := by
  set k := (Multiplicative.toAdd g).val
  have hdet : ((Matrix.GeneralLinearGroup.det (repA2 g) : ℂˣ) : ℂ) = zeta ^ k := by
    change Matrix.det (diagGL k).1 = zeta ^ k
    simp only [diagGL, Matrix.det_diagonal, Fin.prod_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two]
    calc zeta ^ k * zeta ^ (2 * k) * zeta ^ k
        = (zeta ^ 3) ^ k * zeta ^ k := by ring
      _ = zeta ^ k := by rw [zeta_cubed, one_pow, one_mul]
  have hmul : ((Matrix.GeneralLinearGroup.det (repA2 g) : ℂˣ) : ℂ) * (residueChar actA2 g : ℂ) =
      1 := by
    have hu : Matrix.GeneralLinearGroup.det (repA2 g) * residueChar actA2 g = 1 := by
      change Matrix.GeneralLinearGroup.det (repA2 g) *
        ((Matrix.GeneralLinearGroup.det (repA2 g))⁻¹ * (1 : ℂˣ)⁻¹) = 1
      simp
    simpa only [Units.val_mul, Units.val_one] using congrArg (Units.val : ℂˣ → ℂ) hu
  rw [hdet] at hmul
  have hprod : zeta ^ k * zeta ^ (2 * k) = 1 := by
    rw [← pow_add, show k + 2 * k = 3 * k by ring, pow_mul, zeta_cubed, one_pow]
  have hne : zeta ^ k ≠ 0 := pow_ne_zero k (Complex.exp_ne_zero _)
  exact mul_left_cancel₀ hne (hmul.trans hprod.symm)

/-! ### Explicit basis of `Hom_R(ω_V⁻¹, ω_V)` and residue/derivation functionals on `R` -/

private abbrev R2 := LocalRingAtOrigin f2 f2_isolated
private abbrev A2 := CoordRing f2
private noncomputable abbrev m2 : Ideal R2 := localMaxIdeal f2 f2_isolated

private noncomputable def antiGen : AnticanonicalModule f2 f2_isolated := LinearMap.id

private noncomputable def bicanGen : BicanonicalModule f2 f2_isolated where
  toFun φ := φ (1 : R2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma bican_eq_smul (ψ : BicanonicalModule f2 f2_isolated) :
    ψ = ψ antiGen • bicanGen := by
  apply LinearMap.ext; intro φ
  have hφ : φ = φ 1 • antiGen := by
    apply LinearMap.ext; intro w
    change φ w = φ 1 * w
    have := φ.map_smul w 1
    simpa [smul_eq_mul, mul_comm] using this
  conv_lhs => rw [hφ]
  rw [ψ.map_smul]
  simp [bicanGen, smul_eq_mul, mul_comm]

private lemma eval_zero_polyAct_repA2 (g : CyclicGroup 3) (P : MvPolynomial (Fin 3) ℂ) :
    MvPolynomial.eval (0 : C3) (polyAct repA2 g P) = MvPolynomial.eval (0 : C3) P := by
  have hcomp : (MvPolynomial.aeval (0 : C3)).comp (polyAct repA2 g) =
      MvPolynomial.aeval (0 : C3) :=
    MvPolynomial.algHom_ext fun i => by simp [polyAct, polyActVec, Fin.sum_univ_three]
  have hP := AlgHom.congr_fun hcomp P
  simpa only [AlgHom.comp_apply, MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.eval,
    Algebra.algebraMap_self] using hP

private lemma evalZeroCoord_actA2 (g : CyclicGroup 3) (a : A2) :
    evalZeroCoord f2 f2_isolated (coordAct actA2 g a) = evalZeroCoord f2 f2_isolated a := by
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact eval_zero_polyAct_repA2 g P

private lemma localAct_algebraMap_actA2 (g : CyclicGroup 3) (c : ℂ) :
    localAct f2_isolated actA2 g (algebraMap ℂ R2 c) = algebraMap ℂ R2 c :=
  (localActAlg f2_isolated actA2 g).commutes c

private lemma bicanonicalAct_bicanGen (g : CyclicGroup 3) :
    bicanonicalAct f2_isolated actA2 g bicanGen =
      algebraMap ℂ R2 ((residueChar actA2 g : ℂ) ^ 2) • bicanGen := by
  apply LinearMap.ext; intro φ
  simp only [bicanonicalAct, anticanonicalAct, bicanGen, LinearMap.coe_mk, AddHom.coe_mk, inv_inv]
  have hc1 : canonicalAct f2_isolated actA2 g 1 =
      algebraMap ℂ R2 (residueChar actA2 g : ℂ) := by
    simp [canonicalAct, Algebra.smul_def]
  rw [hc1, show algebraMap ℂ R2 (residueChar actA2 g : ℂ) =
      algebraMap ℂ R2 (residueChar actA2 g : ℂ) • (1 : R2) by simp [smul_eq_mul],
    φ.map_smul]
  simp only [canonicalAct, smul_eq_mul, map_mul, localAct_algebraMap_actA2,
    Algebra.smul_def, LinearMap.smul_apply,
    LinearMap.coe_mk, AddHom.coe_mk, map_pow]
  have hcan : localAct f2_isolated actA2 g (localAct f2_isolated actA2 g⁻¹ (φ 1)) = φ 1 :=
    (localActEquiv f2_isolated actA2 g).right_inv (φ 1)
  rw [hcan, sq, mul_assoc]

private noncomputable def resZero : R2 →+* ℂ :=
  IsLocalization.lift (M := (originIdeal f2 f2_isolated).primeCompl)
    (g := evalZeroCoord f2 f2_isolated)
    (fun u => Ne.isUnit u.2)

private lemma resZero_algebraMap_coord (a : A2) :
    resZero (algebraMap A2 R2 a) = evalZeroCoord f2 f2_isolated a :=
  IsLocalization.lift_eq (M := (originIdeal f2 f2_isolated).primeCompl)
    (fun u => Ne.isUnit u.2) a

private lemma resZero_algebraMap_C (c : ℂ) : resZero (algebraMap ℂ R2 c) = c := by
  rw [IsScalarTower.algebraMap_apply ℂ A2 R2, resZero_algebraMap_coord]
  exact MvPolynomial.eval_C c

private lemma resZero_eq_zero_of_mem_m2 {r : R2} (hr : r ∈ m2) : resZero r = 0 := by
  obtain ⟨⟨a, u⟩, hru⟩ := IsLocalization.mk'_surjective (originIdeal f2 f2_isolated).primeCompl r
  rw [← hru] at hr ⊢
  have ha : evalZeroCoord f2 f2_isolated a = 0 := by
    by_contra hne
    have hau : a ∈ (originIdeal f2 f2_isolated).primeCompl := hne
    have hunit : IsUnit (IsLocalization.mk' R2 a u) := by
      refine IsUnit.of_mul_eq_one (IsLocalization.mk' R2 u.1 ⟨a, hau⟩) ?_
      rw [← IsLocalization.mk'_mul]
      exact (IsLocalization.mk'_eq_iff_eq_mul.mpr (by simp [mul_comm]))
    exact hr hunit
  have hmul := congrArg resZero (IsLocalization.mk'_spec' R2 a u)
  rw [map_mul, resZero_algebraMap_coord, resZero_algebraMap_coord, ha] at hmul
  exact (mul_eq_zero.mp hmul).resolve_left u.2

private lemma sub_algebraMap_resZero_mem_m2 (r : R2) :
    r - algebraMap ℂ R2 (resZero r) ∈ m2 := by
  intro hu
  have h1 : IsUnit (resZero (r - algebraMap ℂ R2 (resZero r))) := hu.map resZero
  rw [map_sub, resZero_algebraMap_C, sub_self] at h1
  exact not_isUnit_zero h1

private noncomputable def deriv0Poly : MvPolynomial (Fin 3) ℂ →ₗ[ℂ] ℂ where
  toFun P := MvPolynomial.eval (0 : C3) (MvPolynomial.pderiv 0 P)
  map_add' _ _ := by simp
  map_smul' c P := by
    simp

private noncomputable def deriv0Coord : A2 →ₗ[ℂ] ℂ :=
  Submodule.liftQ ((hypersurfaceIdeal f2).restrictScalars ℂ) deriv0Poly
    (by
      intro P hP
      change P ∈ hypersurfaceIdeal f2 at hP
      rw [hypersurfaceIdeal, Ideal.mem_span_singleton] at hP
      rcases hP with ⟨Q, rfl⟩
      change MvPolynomial.eval (0 : C3) (MvPolynomial.pderiv 0 (f2 * Q)) = 0
      rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, pderiv_f2_zero, eval_f2]
      simp)

private lemma deriv0Coord_leibniz (a b : A2) :
    deriv0Coord (a * b) =
      deriv0Coord a * evalZeroCoord f2 f2_isolated b +
        evalZeroCoord f2 f2_isolated a * deriv0Coord b := by
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective b
  change MvPolynomial.eval (0 : C3) (MvPolynomial.pderiv 0 (P * Q)) =
    MvPolynomial.eval 0 (MvPolynomial.pderiv 0 P) * MvPolynomial.eval 0 Q +
      MvPolynomial.eval 0 P * MvPolynomial.eval 0 (MvPolynomial.pderiv 0 Q)
  rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul]

private lemma deriv0Coord_C (c : ℂ) : deriv0Coord (algebraMap ℂ A2 c) = 0 := by
  change MvPolynomial.eval (0 : C3) (MvPolynomial.pderiv 0 (MvPolynomial.C c)) = 0
  simp

private lemma deriv0Coord_coordAct (g : CyclicGroup 3) (a : A2) :
    deriv0Coord (coordAct actA2 g a) =
      zeta ^ (Multiplicative.toAdd g⁻¹).val * deriv0Coord a := by
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
  set k := (Multiplicative.toAdd g⁻¹).val
  change MvPolynomial.eval (0 : C3) (MvPolynomial.pderiv 0 (polyAct repA2 g P)) =
    zeta ^ k * MvPolynomial.eval (0 : C3) (MvPolynomial.pderiv 0 P)
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    rw [map_add, map_add, map_add, map_add, map_add, hp, hq, mul_add]
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, map_add, map_add,
      map_mul, map_mul, map_mul, map_mul, eval_zero_polyAct_repA2, hp]
    obtain ⟨h0, h1, h2⟩ := polyAct_repA2_X g
    fin_cases i
    · dsimp
      rw [h0, eval_zero_polyAct_repA2 g p, MvPolynomial.smul_eq_C_mul, MvPolynomial.pderiv_mul,
        MvPolynomial.pderiv_C, MvPolynomial.pderiv_X_self]
      simp only [MvPolynomial.eval_C, MvPolynomial.eval_X, Pi.zero_apply, mul_zero, zero_mul,
        zero_add, map_one, mul_one]
      exact mul_comm _ _
    · dsimp; rw [h1]; simp [Algebra.smul_def]
    · dsimp; rw [h2]; simp [Algebra.smul_def]

private noncomputable def deriv0Val (r : R2) : ℂ :=
  let a : A2 := (IsLocalization.sec (originIdeal f2 f2_isolated).primeCompl r).1
  let u := (IsLocalization.sec (originIdeal f2 f2_isolated).primeCompl r).2
  (deriv0Coord a * evalZeroCoord f2 f2_isolated u.1 -
      evalZeroCoord f2 f2_isolated a * deriv0Coord u.1) /
    (evalZeroCoord f2 f2_isolated u.1) ^ 2

private lemma deriv0Val_mk' (a : A2) (u : (originIdeal f2 f2_isolated).primeCompl) :
    deriv0Val (IsLocalization.mk' R2 a u) =
      (deriv0Coord a * evalZeroCoord f2 f2_isolated u.1 -
          evalZeroCoord f2 f2_isolated a * deriv0Coord u.1) /
        (evalZeroCoord f2 f2_isolated u.1) ^ 2 := by
  set r := IsLocalization.mk' R2 a u
  set s := IsLocalization.sec (originIdeal f2 f2_isolated).primeCompl r
  have heq : IsLocalization.mk' R2 s.1 s.2 = IsLocalization.mk' R2 a u :=
    IsLocalization.mk'_sec R2 r
  obtain ⟨w, hw⟩ := IsLocalization.eq.mp heq
  have hws : u.1 * s.1 * w.1 = s.2.1 * a * w.1 := by linear_combination hw
  have hd := congrArg deriv0Coord hws
  have he := congrArg (evalZeroCoord f2 f2_isolated) hws
  simp only [map_mul, deriv0Coord_leibniz] at hd he
  have hsu : evalZeroCoord f2 f2_isolated s.2.1 ≠ 0 := s.2.2
  have hu : evalZeroCoord f2 f2_isolated u.1 ≠ 0 := u.2
  have hw0 : evalZeroCoord f2 f2_isolated w.1 ≠ 0 := w.2
  have hcore : evalZeroCoord f2 f2_isolated w.1 ^ 2 *
      ((deriv0Coord s.1 * evalZeroCoord f2 f2_isolated s.2.1 -
          evalZeroCoord f2 f2_isolated s.1 * deriv0Coord s.2.1) *
          evalZeroCoord f2 f2_isolated u.1 ^ 2 -
        (deriv0Coord a * evalZeroCoord f2 f2_isolated u.1 -
          evalZeroCoord f2 f2_isolated a * deriv0Coord u.1) *
          evalZeroCoord f2 f2_isolated s.2.1 ^ 2) = 0 := by
    linear_combination
      evalZeroCoord f2 f2_isolated w.1 * evalZeroCoord f2 f2_isolated s.2.1 *
        evalZeroCoord f2 f2_isolated u.1 * hd -
      evalZeroCoord f2 f2_isolated s.2.1 * evalZeroCoord f2 f2_isolated u.1 *
        deriv0Coord w.1 * he -
      evalZeroCoord f2 f2_isolated w.1 *
        (evalZeroCoord f2 f2_isolated u.1 * deriv0Coord s.2.1 +
          evalZeroCoord f2 f2_isolated s.2.1 * deriv0Coord u.1) * he
  have hsub := (mul_eq_zero.mp hcore).resolve_left (pow_ne_zero 2 hw0)
  change (deriv0Coord s.1 * evalZeroCoord f2 f2_isolated s.2.1 -
      evalZeroCoord f2 f2_isolated s.1 * deriv0Coord s.2.1) /
      evalZeroCoord f2 f2_isolated s.2.1 ^ 2 = _
  rw [div_eq_div_iff (pow_ne_zero 2 hsu) (pow_ne_zero 2 hu)]
  exact sub_eq_zero.mp hsub

private noncomputable def deriv0Local : R2 →ₗ[ℂ] ℂ where
  toFun := deriv0Val
  map_add' r₁ r₂ := by
    obtain ⟨⟨a₁, u₁⟩, rfl⟩ :=
      IsLocalization.mk'_surjective (originIdeal f2 f2_isolated).primeCompl r₁
    obtain ⟨⟨a₂, u₂⟩, rfl⟩ :=
      IsLocalization.mk'_surjective (originIdeal f2 f2_isolated).primeCompl r₂
    change deriv0Val (IsLocalization.mk' R2 a₁ u₁ + IsLocalization.mk' R2 a₂ u₂) =
      deriv0Val (IsLocalization.mk' R2 a₁ u₁) + deriv0Val (IsLocalization.mk' R2 a₂ u₂)
    have hadd : IsLocalization.mk' R2 a₁ u₁ + IsLocalization.mk' R2 a₂ u₂ =
        IsLocalization.mk' R2 (a₁ * u₂.1 + a₂ * u₁.1) (u₁ * u₂) :=
      (IsLocalization.mk'_add a₁ a₂ u₁ u₂).symm
    rw [hadd, deriv0Val_mk', deriv0Val_mk', deriv0Val_mk']
    have hu1 : evalZeroCoord f2 f2_isolated u₁.1 ≠ 0 := u₁.2
    have hu2 : evalZeroCoord f2 f2_isolated u₂.1 ≠ 0 := u₂.2
    simp only [Submonoid.coe_mul, map_add, map_mul, deriv0Coord_leibniz]
    field_simp [hu1, hu2]; ring
  map_smul' c r := by
    obtain ⟨⟨a, u⟩, rfl⟩ :=
      IsLocalization.mk'_surjective (originIdeal f2 f2_isolated).primeCompl r
    have hsm : c • IsLocalization.mk' R2 a u =
        IsLocalization.mk' R2 (algebraMap ℂ A2 c * a) u := by
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply ℂ A2 R2,
        IsLocalization.mul_mk'_eq_mk'_of_mul]
    rw [hsm, deriv0Val_mk', deriv0Val_mk']
    have hc0 : evalZeroCoord f2 f2_isolated (algebraMap ℂ A2 c) = c := MvPolynomial.eval_C c
    simp only [map_mul, deriv0Coord_leibniz, deriv0Coord_C, hc0, smul_eq_mul, RingHom.id_apply]
    have hu : evalZeroCoord f2 f2_isolated u.1 ≠ 0 := u.2
    field_simp [hu]; ring

private lemma deriv0Local_leibniz (r₁ r₂ : R2) :
    deriv0Local (r₁ * r₂) = deriv0Local r₁ * resZero r₂ + resZero r₁ * deriv0Local r₂ := by
  obtain ⟨⟨a₁, u₁⟩, rfl⟩ :=
    IsLocalization.mk'_surjective (originIdeal f2 f2_isolated).primeCompl r₁
  obtain ⟨⟨a₂, u₂⟩, rfl⟩ :=
    IsLocalization.mk'_surjective (originIdeal f2 f2_isolated).primeCompl r₂
  have hres : ∀ (a : A2) (u : (originIdeal f2 f2_isolated).primeCompl),
      resZero (IsLocalization.mk' R2 a u) =
        evalZeroCoord f2 f2_isolated a / evalZeroCoord f2 f2_isolated u.1 := fun a u => by
    have := congrArg resZero (IsLocalization.mk'_spec' R2 a u)
    rw [map_mul, resZero_algebraMap_coord, resZero_algebraMap_coord] at this
    exact (eq_div_iff u.2).mpr (mul_comm (resZero _) _ ▸ this)
  change deriv0Val (IsLocalization.mk' R2 a₁ u₁ * IsLocalization.mk' R2 a₂ u₂) =
    deriv0Val (IsLocalization.mk' R2 a₁ u₁) * resZero (IsLocalization.mk' R2 a₂ u₂) +
      resZero (IsLocalization.mk' R2 a₁ u₁) * deriv0Val (IsLocalization.mk' R2 a₂ u₂)
  rw [← IsLocalization.mk'_mul, deriv0Val_mk', deriv0Val_mk', deriv0Val_mk', hres, hres]
  have hu1 : evalZeroCoord f2 f2_isolated u₁.1 ≠ 0 := u₁.2
  have hu2 : evalZeroCoord f2 f2_isolated u₂.1 ≠ 0 := u₂.2
  simp only [Submonoid.coe_mul, map_mul, deriv0Coord_leibniz]
  field_simp [hu1, hu2]; ring

private lemma deriv0Local_localAct (g : CyclicGroup 3) (r : R2) :
    deriv0Local (localAct f2_isolated actA2 g r) =
      zeta ^ (Multiplicative.toAdd g⁻¹).val * deriv0Local r := by
  obtain ⟨⟨a, u⟩, rfl⟩ := IsLocalization.mk'_surjective (originIdeal f2 f2_isolated).primeCompl r
  let ug : (originIdeal f2 f2_isolated).primeCompl :=
    ⟨coordAct actA2 g u.1, fun (h : evalZeroCoord f2 f2_isolated (coordAct actA2 g u.1) = 0) =>
      u.2 ((evalZeroCoord_actA2 g u.1).symm.trans h)⟩
  have hmk : localAct f2_isolated actA2 g (IsLocalization.mk' R2 a u) =
      IsLocalization.mk' R2 (coordAct actA2 g a) ug :=
    by
      have hspec := congrArg (localAct f2_isolated actA2 g) (IsLocalization.mk'_spec' R2 a u)
      have hmu : localAct f2_isolated actA2 g (algebraMap A2 R2 u.1) =
          algebraMap A2 R2 (coordAct actA2 g u.1) := (localActData f2_isolated actA2 g).2 u.1
      have hma : localAct f2_isolated actA2 g (algebraMap A2 R2 a) =
          algebraMap A2 R2 (coordAct actA2 g a) := (localActData f2_isolated actA2 g).2 a
      rw [map_mul, hmu, hma] at hspec
      exact (IsLocalization.eq_mk'_iff_mul_eq.mpr (by rw [mul_comm]; exact hspec))
  change deriv0Val (localAct f2_isolated actA2 g (IsLocalization.mk' R2 a u)) =
    zeta ^ (Multiplicative.toAdd g⁻¹).val * deriv0Val (IsLocalization.mk' R2 a u)
  rw [hmk, deriv0Val_mk', deriv0Val_mk', deriv0Coord_coordAct, deriv0Coord_coordAct,
    evalZeroCoord_actA2, evalZeroCoord_actA2]
  ring

private noncomputable def l1Hull : InjectiveHullAtOrigin f2 f2_isolated :=
  ⟨deriv0Local, ⟨2, fun s hs => by
    rw [pow_two] at hs
    refine Submodule.mul_induction_on hs (fun r₁ hr₁ r₂ hr₂ => ?_) (fun x y hx hy => ?_)
    · rw [deriv0Local_leibniz, resZero_eq_zero_of_mem_m2 hr₁, resZero_eq_zero_of_mem_m2 hr₂]
      ring
    · rw [map_add, hx, hy, add_zero]⟩⟩

private noncomputable def eta1Coh : LocalCohomologyAnticanonical f2 f2_isolated where
  toFun ψ := ψ antiGen • l1Hull
  map_add' _ _ := by simp [add_smul]
  map_smul' _ _ := by simp [mul_smul]

private lemma eta1Coh_ne_zero : eta1Coh ≠ 0 := by
  intro h0
  have hev : (eta1Coh bicanGen).1
      (algebraMap A2 R2 (Ideal.Quotient.mk (hypersurfaceIdeal f2) (MvPolynomial.X 0))) = 0 := by
    rw [h0]; rfl
  have hb : bicanGen antiGen = (1 : R2) := rfl
  simp only [eta1Coh, LinearMap.coe_mk, AddHom.coe_mk, hb, one_smul] at hev
  have hmk : algebraMap A2 R2 (Ideal.Quotient.mk (hypersurfaceIdeal f2) (MvPolynomial.X 0)) =
      IsLocalization.mk' R2 (Ideal.Quotient.mk (hypersurfaceIdeal f2) (MvPolynomial.X 0))
        (1 : (originIdeal f2 f2_isolated).primeCompl) :=
    (IsLocalization.mk'_one (M := (originIdeal f2 f2_isolated).primeCompl) R2 _).symm
  change deriv0Val _ = 0 at hev
  rw [hmk, deriv0Val_mk'] at hev
  have hdX : deriv0Coord (Ideal.Quotient.mk (hypersurfaceIdeal f2) (MvPolynomial.X 0)) = 1 := by
    change MvPolynomial.eval (0 : C3) (MvPolynomial.pderiv 0 (MvPolynomial.X 0)) = 1
    simp
  have hd1 : deriv0Coord (1 : A2) = 0 := by simpa using deriv0Coord_C 1
  have he1 : evalZeroCoord f2 f2_isolated (1 : A2) = 1 := map_one _
  simp only [Submonoid.coe_one, hdX, hd1, he1] at hev
  norm_num at hev

private lemma eta1Coh_invariant : eta1Coh ∈ anticanonicalInvariants f2_isolated actA2 := by
  intro g
  apply LinearMap.ext; intro ψ
  rw [bican_eq_smul ψ, map_smul, map_smul]
  congr 1
  have hull_ext : ∀ {x y : InjectiveHullAtOrigin f2 f2_isolated},
      x.toLinearMap = y.toLinearMap → x = y := by
    intro ⟨_, _⟩ ⟨_, _⟩ h; cases h; rfl
  apply hull_ext; apply LinearMap.ext; intro s
  change (eta1Coh (bicanonicalAct f2_isolated actA2 g⁻¹ bicanGen)).1
    (localAct f2_isolated actA2 g⁻¹ s) = (eta1Coh bicanGen).1 s
  set c : ℂ := (residueChar actA2 g⁻¹ : ℂ) ^ 2
  have hbc : bicanonicalAct f2_isolated actA2 g⁻¹ bicanGen = algebraMap ℂ R2 c • bicanGen :=
    bicanonicalAct_bicanGen g⁻¹
  have heta : eta1Coh bicanGen = l1Hull := by
    change (1 : R2) • l1Hull = l1Hull; exact one_smul R2 l1Hull
  rw [hbc, eta1Coh.map_smul, heta]
  change deriv0Local (algebraMap ℂ R2 c * localAct f2_isolated actA2 g⁻¹ s) = deriv0Local s
  rw [show algebraMap ℂ R2 c * localAct f2_isolated actA2 g⁻¹ s =
      c • localAct f2_isolated actA2 g⁻¹ s by rw [Algebra.smul_def],
    deriv0Local.map_smul, smul_eq_mul, deriv0Local_localAct]
  simp only [c, residueChar_actA2]
  have hprod : (zeta ^ (2 * (Multiplicative.toAdd g⁻¹).val)) ^ 2 *
      zeta ^ (Multiplicative.toAdd g⁻¹⁻¹).val = 1 := by
    rw [inv_inv]
    set a : ZMod 3 := Multiplicative.toAdd g
    set b : ZMod 3 := -a
    change (zeta ^ (2 * b.val)) ^ 2 * zeta ^ a.val = 1
    rw [← pow_mul, ← pow_add]
    have hmod : (2 * b.val * 2 + a.val) % 3 = 0 := by
      have hab : (a.val + b.val) % 3 = 0 := by
        rw [← ZMod.val_add]; simp [b]
      omega
    have := congrArg Units.val (zetaUnit_pow_mod (2 * b.val * 2 + a.val) 0 hmod)
    simpa [zetaUnit] using this
  rw [← mul_assoc, hprod, one_mul]

/-! ### No `R`-submodule of `H'` is isomorphic to `R / 𝔪` -/

private lemma exists_socle_of_contains {R H : Type} [CommRing R] [IsLocalRing R]
    [AddCommGroup H] [Module R H] {H' : Set H} (h : ContainsResidueSubmodule R H') :
    ∃ v : H, v ∈ H' ∧ v ≠ 0 ∧ ∀ r ∈ IsLocalRing.maximalIdeal R, r • v = 0 := by
  rcases h with ⟨N, hN, ⟨e⟩⟩
  let k1 : R ⧸ IsLocalRing.maximalIdeal R := Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) 1
  have hk1_ne : k1 ≠ 0 := fun h0 =>
    (IsLocalRing.maximalIdeal.isMaximal R).ne_top
      ((Ideal.eq_top_iff_one _).mpr ((Ideal.Quotient.eq_zero_iff_mem).mp h0))
  let v : N := e.symm k1
  refine ⟨v.1, hN v.2, fun h0 => hk1_ne ?_, fun r hr => ?_⟩
  · have hv0 : v = 0 := Subtype.ext h0
    simpa [v] using congrArg e hv0
  · have hrk : r • k1 = 0 := by
      change Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) (r * 1) = 0
      rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]; exact hr
    exact congrArg Subtype.val (show r • v = 0 by simp [v, ← e.symm.map_smul, hrk])

private lemma no_residue_submodule :
    ¬ ContainsResidueSubmodule R2 (anticanonicalInvariants f2_isolated actA2) := by
  intro hC
  obtain ⟨v, hvH, hv_ne, hv_kill⟩ := exists_socle_of_contains hC
  set l : InjectiveHullAtOrigin f2 f2_isolated := v bicanGen
  have hl_ne : l ≠ 0 := fun hl0 => hv_ne <| LinearMap.ext fun ψ => by
    rw [bican_eq_smul ψ, v.map_smul]; simp [l, hl0]
  have hl_m2 : ∀ r ∈ m2, l.1 r = 0 := fun r hr => by
    have hrv : (r • v) bicanGen = 0 := by rw [hv_kill r hr]; rfl
    have : (r • l).1 1 = 0 := congrArg (fun x : InjectiveHullAtOrigin f2 f2_isolated => x.1 1) hrv
    change l.1 (r * 1) = 0 at this
    rwa [mul_one] at this
  set c : ℂ := l.1 1
  have hull_ext : ∀ {x y : InjectiveHullAtOrigin f2 f2_isolated},
      x.toLinearMap = y.toLinearMap → x = y := by
    intro ⟨_, _⟩ ⟨_, _⟩ h; cases h; rfl
  have hc_ne : c ≠ 0 := fun hc0 => hl_ne <| hull_ext <| LinearMap.ext fun s => by
    have hsplit : s = algebraMap ℂ R2 (resZero s) + (s - algebraMap ℂ R2 (resZero s)) := by ring
    conv_lhs => rw [hsplit]
    rw [l.toLinearMap.map_add, hl_m2 _ (sub_algebraMap_resZero_mem_m2 s), add_zero,
      show algebraMap ℂ R2 (resZero s) = resZero s • (1 : R2) by simp [Algebra.smul_def],
      l.toLinearMap.map_smul, smul_eq_mul, show l.toLinearMap 1 = c from rfl, hc0, mul_zero]
    rfl
  have hinv : localCohomologyAct f2_isolated actA2 g1 v = v := hvH g1
  have heval := congrArg (fun η : LocalCohomologyAnticanonical f2 f2_isolated =>
    (η bicanGen).1 1) hinv
  change (v (bicanonicalAct f2_isolated actA2 g1⁻¹ bicanGen)).1
    (localAct f2_isolated actA2 g1⁻¹ 1) = c at heval
  rw [map_one, bicanonicalAct_bicanGen, v.map_smul] at heval
  change l.toLinearMap (algebraMap ℂ R2 ((residueChar actA2 g1⁻¹ : ℂ) ^ 2) * 1) = c at heval
  rw [mul_one, show algebraMap ℂ R2 ((residueChar actA2 g1⁻¹ : ℂ) ^ 2) =
      ((residueChar actA2 g1⁻¹ : ℂ) ^ 2) • (1 : R2) by simp [Algebra.smul_def],
    l.toLinearMap.map_smul, smul_eq_mul, residueChar_actA2] at heval
  have hg1_inv : (Multiplicative.toAdd g1⁻¹).val = 2 := by
    change (-(1 : ZMod 3)).val = 2; rfl
  have hpow : (zeta ^ (2 * 2)) ^ 2 = zeta ^ 2 := by
    calc (zeta ^ (2 * 2)) ^ 2 = (zeta ^ 3) ^ 2 * zeta ^ 2 := by ring
      _ = zeta ^ 2 := by rw [zeta_cubed, one_pow, one_mul]
  rw [hg1_inv, hpow] at heval
  exact zeta_sq_ne_one (mul_right_cancel₀ hc_ne (heval.trans (one_mul c).symm))

theorem not_main : ¬ (type_of% @OMA.S_mo_87319.main) := fun h =>
  no_residue_submodule
    (h 2 3 (by omega) (by omega) f2 f2_isolated f2_rational actA2
      ⟨eta1Coh, eta1Coh_invariant, eta1Coh_ne_zero⟩)

end Mathoverflow87319

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_87319.main) :=
  Mathoverflow87319.not_main
