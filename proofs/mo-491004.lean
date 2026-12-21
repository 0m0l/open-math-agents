import OMAStatements.S_mo_491004
import Mathlib.NumberTheory.ModularForms.Discriminant

namespace Mathoverflow491004

/-- The complex upper half-plane `{z : ℂ | 0 < z.im}`. -/
def upperHalfPlane : Set ℂ :=
  {z : ℂ | 0 < z.im}

/-- Fractional linear action of `SL(2, ℤ)` on `ℂ`. -/
noncomputable def moebius (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℂ) : ℂ :=
  ((γ 0 0 : ℂ) * z + (γ 0 1 : ℂ)) / ((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ))

/-- Orbit equivalence on the upper half-plane under `Γ ≤ SL(2, ℤ)`. -/
def SameOrbit (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ))
    (z w : upperHalfPlane) : Prop :=
  ∃ γ ∈ Γ, moebius γ z.1 = w.1

/-- Reduced stabilizer order `|Γ_z / (Γ ∩ {±1})|` at `z ∈ ℍ`. -/
noncomputable def ramificationIndex (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ))
    (z : ℂ) : ℕ :=
  Nat.card {γ : Matrix.SpecialLinearGroup (Fin 2) ℤ // γ ∈ Γ ∧ moebius γ z = z} / 2

/-- Meromorphic `Γ`-invariant function on `ℍ` with cusp growth. -/
def IsModularFunctionFor (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ))
    (f : ℂ → ℂ) : Prop :=
  MeromorphicOn f upperHalfPlane ∧
    (∀ z ∈ upperHalfPlane, meromorphicOrderAt f z ≠ ⊤) ∧
    (∀ γ ∈ Γ, ∀ z ∈ upperHalfPlane,
      Filter.EventuallyEq (nhdsWithin z {z}ᶜ) (fun w => f (moebius γ w)) f) ∧
    ∀ σ : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      ∃ (B : ℝ) (m : ℕ), ∀ z : ℂ, B ≤ z.im →
        ‖f (moebius σ z)‖ ≤ Real.exp (2 * Real.pi * (m : ℝ) * z.im)

/-- Finite nonzero cusp limit of `f (σ · z)` for every `σ ∈ SL(2, ℤ)`. -/
def HasNoCuspZerosOrPoles (f : ℂ → ℂ) : Prop :=
  ∀ σ : Matrix.SpecialLinearGroup (Fin 2) ℤ,
    ∃ c : ℂ, c ≠ 0 ∧
      Filter.Tendsto (fun z : ℂ => f (moebius σ z))
        (Filter.comap Complex.im Filter.atTop) (nhds c)

/-- Triple degree-zero divisor `ord_z(f) = 3 e_Γ(z) D(Γ z)` on `Γ \ ℍ`. -/
def HasTripleDegreeZeroDivisor (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ))
    (f : ℂ → ℂ) : Prop :=
  ∃ D : Quot (SameOrbit Γ) →₀ ℤ,
    (D.sum fun _ m => m) = 0 ∧
      ∀ z : upperHalfPlane,
        meromorphicOrderAt f z.1 =
          (((3 : ℤ) * (ramificationIndex Γ z.1 : ℤ) * D (Quot.mk (SameOrbit Γ) z) : ℤ) :
            WithTop ℤ)

/-- Local punctured cube-root relation `h w ^ 3 = f w` across `ℍ`. -/
def IsCubeRootOn (h f : ℂ → ℂ) : Prop :=
  ∀ z ∈ upperHalfPlane,
    Filter.EventuallyEq (nhdsWithin z {z}ᶜ) (fun w => (h w) ^ 3) f

/-- Lower-triangular parabolic element `S T^{-n} S⁻¹ = !![1, 0; n, 1]`. -/
def lowerParabolic (M : ℕ) : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ModularGroup.S * ModularGroup.T ^ (-(M : ℤ)) * ModularGroup.S⁻¹

/-- Parabolic predicate `γ ≠ ±1` and `tr(γ) ∈ {-2, 2}` in `SL(2, ℤ)`. -/
def IsParabolicElem (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Prop :=
  γ ≠ 1 ∧ γ ≠ -1 ∧ (γ 0 0 + γ 1 1 = 2 ∨ γ 0 0 + γ 1 1 = -2)

/-- Elliptic predicate `tr(γ) ∈ {-1, 0, 1}` in `SL(2, ℤ)`. -/
def IsEllipticElem (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Prop :=
  γ 0 0 + γ 1 1 = 0 ∨ γ 0 0 + γ 1 1 = 1 ∨ γ 0 0 + γ 1 1 = -1

/-- Normal subgroup `H ◁ Γ` of index `[Γ : H] = 3`. -/
def IsNormalIndexThree (Γ H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)) : Prop :=
  H ≤ Γ ∧ (H.subgroupOf Γ).Normal ∧ H.relIndex Γ = 3

/-- Subgroup `H ≤ Γ` containing `-1` and all parabolic/elliptic elements. -/
def IsUnramifiedSubgroup (Γ H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)) : Prop :=
  H ≤ Γ ∧ (-1 : Matrix.SpecialLinearGroup (Fin 2) ℤ) ∈ H ∧
    (∀ γ ∈ Γ, IsParabolicElem γ → γ ∈ H) ∧
    ∀ γ ∈ Γ, IsEllipticElem γ → γ ∈ H

/-- Shimura cubic subgroup `Δ₃(3p) ≤ Γ₀(3p)` via `d^{(p-1)/3} ≡ 1 (mod p)`. -/
def shimuraCubicSubgroup (p : ℕ) : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ) :=
  { carrier := {γ | γ ∈ CongruenceSubgroup.Gamma0 (3 * p) ∧
      (γ 1 1 : ZMod p) ^ ((p - 1) / 3) = 1}
    one_mem' := ⟨(CongruenceSubgroup.Gamma0 (3 * p)).one_mem,
      (congrArg (· ^ ((p - 1) / 3)) Int.cast_one).trans (one_pow ((p - 1) / 3))⟩
    mul_mem' := fun {a b} ha hb =>
      have h10 : (a 1 0 : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd (a 1 0) p).mpr
          (dvd_trans (dvd_mul_left (p : ℤ) 3)
            ((ZMod.intCast_zmod_eq_zero_iff_dvd (a 1 0) (3 * p)).mp
              (CongruenceSubgroup.Gamma0_mem.mp ha.1)))
      have hm11 : (a * b) 1 1 = a 1 0 * b 0 1 + a 1 1 * b 1 1 :=
        Fin.sum_univ_two fun k => a 1 k * b k 1
      have hdd : (((a * b) 1 1 : ℤ) : ZMod p) = (a 1 1 : ZMod p) * (b 1 1 : ZMod p) :=
        ((congrArg (Int.cast : ℤ → ZMod p) hm11).trans
          ((Int.cast_add _ _).trans
            (congrArg₂ (· + ·)
              ((Int.cast_mul _ _).trans ((congrArg (· * _) h10).trans (zero_mul _)))
              (Int.cast_mul _ _)))).trans (zero_add _)
      ⟨(CongruenceSubgroup.Gamma0 (3 * p)).mul_mem ha.1 hb.1,
        (congrArg (· ^ ((p - 1) / 3)) hdd).trans
          ((mul_pow (a 1 1 : ZMod p) (b 1 1 : ZMod p) ((p - 1) / 3)).trans
            ((congrArg₂ (· * ·) ha.2 hb.2).trans (one_mul 1)))⟩
    inv_mem' := fun {a} ha =>
      have h10 : (a 1 0 : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd (a 1 0) p).mpr
          (dvd_trans (dvd_mul_left (p : ℤ) 3)
            ((ZMod.intCast_zmod_eq_zero_iff_dvd (a 1 0) (3 * p)).mp
              (CongruenceSubgroup.Gamma0_mem.mp ha.1)))
      have hdet : (a 0 0 : ZMod p) * (a 1 1 : ZMod p) = 1 :=
        ((sub_zero ((a 0 0 : ZMod p) * (a 1 1 : ZMod p))).symm.trans
          (congrArg₂ (· - ·) (Int.cast_mul _ _).symm
            ((mul_zero (a 0 1 : ZMod p)).symm.trans
              ((congrArg ((a 0 1 : ZMod p) * ·) h10.symm).trans
                (Int.cast_mul _ _).symm)))).trans
          ((Int.cast_sub _ _).symm.trans
            ((congrArg (Int.cast : ℤ → ZMod p) ((Matrix.det_fin_two a.1).symm.trans a.2)).trans
              Int.cast_one))
      have hinv11 : a⁻¹ 1 1 = a 0 0 :=
        congr_fun (congr_fun (Matrix.adjugate_fin_two a.1) 1) 1
      ⟨(CongruenceSubgroup.Gamma0 (3 * p)).inv_mem ha.1,
        (congrArg (fun x : ℤ => (x : ZMod p) ^ ((p - 1) / 3)) hinv11).trans
          ((mul_one ((a 0 0 : ZMod p) ^ ((p - 1) / 3))).symm.trans
            ((congrArg (_ * ·) ha.2.symm).trans
              ((mul_pow (a 0 0 : ZMod p) (a 1 1 : ZMod p) ((p - 1) / 3)).symm.trans
                ((congrArg (· ^ ((p - 1) / 3)) hdet).trans (one_pow ((p - 1) / 3))))))⟩ }

/-- Genus of the modular curve `X₀(3p)` for a prime `p ≠ 3`. -/
def modularGenus3p (p : ℕ) : ℕ :=
  if p % 3 = 2 then (p - 2) / 3 else (p - 4) / 3

/-- Cusp-supported modular unit `u₆(z) = η(z)⁴ η(6z)⁸ / (η(2z)⁸ η(3z)⁴)` on `X₀(6)`. -/
noncomputable def cuspUnit6 (z : ℂ) : ℂ :=
  ModularForm.eta z ^ 4 * ModularForm.eta ((6 : ℂ) * z) ^ 8 /
    (ModularForm.eta ((2 : ℂ) * z) ^ 8 * ModularForm.eta ((3 : ℂ) * z) ^ 4)

/-- Degree-2 eta-quotient `B(z) = η(z) η(3z) / (η(7z) η(21z))` on `X₀(21)`. -/
noncomputable def etaQuotB21 (z : ℂ) : ℂ :=
  ModularForm.eta z * ModularForm.eta ((3 : ℂ) * z) /
    (ModularForm.eta ((7 : ℂ) * z) * ModularForm.eta ((21 : ℂ) * z))

/-- Degree-2 eta-quotient `C(z) = (η(3z) η(7z) / (η(z) η(21z)))²` on `X₀(21)`. -/
noncomputable def etaQuotC21 (z : ℂ) : ℂ :=
  (ModularForm.eta ((3 : ℂ) * z) * ModularForm.eta ((7 : ℂ) * z) /
    (ModularForm.eta z * ModularForm.eta ((21 : ℂ) * z))) ^ 2

/-- Weierstrass coordinate `X(z) = B(z) C(z) - 2` on `X₀(21)`. -/
noncomputable def weierstrassX21 (z : ℂ) : ℂ :=
  etaQuotB21 z * etaQuotC21 z - 2

/-- Weierstrass coordinate `Y(z) = (B C - 1) B + B C + 1` on `X₀(21)`. -/
noncomputable def weierstrassY21 (z : ℂ) : ℂ :=
  (etaQuotB21 z * etaQuotC21 z - 1) * etaQuotB21 z + etaQuotB21 z * etaQuotC21 z + 1

/-- The 3-division polynomial `3 x⁴ + x³ - 24 x² - 12 x - 17` of `X₀(21)`. -/
def threeDivPoly21 (x : ℝ) : ℝ :=
  3 * x ^ 4 + x ^ 3 - 24 * x ^ 2 - 12 * x - 17

/-- Unique real root `r₀ ∈ (299/100, 3)` of `threeDivPoly21`. -/
noncomputable def torsionX21 : ℝ :=
  sInf {x : ℝ | 2 ≤ x ∧ x ≤ 3 ∧ 0 ≤ threeDivPoly21 x}

/-- Positive-branch ordinate `y₀` of the real 3-torsion point `P₀ = (r₀, y₀)` on `X₀(21)`. -/
noncomputable def torsionY21 : ℝ :=
  (-torsionX21 + Real.sqrt (torsionX21 ^ 2 + 4 * (torsionX21 ^ 3 - 4 * torsionX21 - 1))) / 2

/-- Inflection tangent slope `m₀` at `P₀ = (r₀, y₀)` on `X₀(21)`. -/
noncomputable def torsionSlope21 : ℝ :=
  (3 * torsionX21 ^ 2 - 4 - torsionY21) / (2 * torsionY21 + torsionX21)

/-- Inflection tangent `L₀(z) = Y(z) - y₀ - m₀ (X(z) - r₀)` on `X₀(21)`. -/
noncomputable def inflectionLine21 (z : ℂ) : ℂ :=
  weierstrassY21 z - (torsionY21 : ℂ) -
    (torsionSlope21 : ℂ) * (weierstrassX21 z - (torsionX21 : ℂ))

/-- Explicit counterexample `g₂₁(z) = (X(z) - r₀)³ / L₀(z)²` on `X₀(21)`. -/
noncomputable def counterexample21 (z : ℂ) : ℂ :=
  (weierstrassX21 z - (torsionX21 : ℂ)) ^ 3 / inflectionLine21 z ^ 2

section
open CongruenceSubgroup ModularGroup Multiplicative
open Filter (Tendsto EventuallyEq Eventually eventually_atTop eventually_comap comap atTop map
  mem_atTop tendsto_comap_iff tendsto_atTop tendsto_id image_mem_map inter_mem eventually_all)
open Function (Surjective Bijective comp_apply)
open Function.Periodic (qParam)
open ModularForm (eta eta_q_eq_cexp eta_q_eq_pow eta_ne_zero multipliable_one_sub_pow)
open Metric (ball closedBall isOpen_ball isOpen_iff ball_mem_nhds mem_ball mem_ball_self
  ball_subset_ball ball_subset_closedBall tendsto_nhds continuousAt_iff continuousWithinAt_iff)
open Complex (exp log I I_sq I_re I_im I_ne_zero slitPlane isOpen_slitPlane slitPlane_ne_zero
  exp_ne_zero exp_add exp_log exp_nat_mul exp_zero exp_mul_I log_one log_re log_im ofReal_re
  ofReal_im ofReal_ne_zero ofReal_exp ofReal_cos ofReal_sin ofReal_neg ofReal_one ofReal_ofNat
  ofReal_injective ofReal_intCast continuous_exp continuous_im continuous_re norm_exp norm_real
  norm_ofNat abs_im_le_norm abs_re_le_norm exp_two_pi_mul_I exp_eq_exp_iff_exists_int
  exp_eq_one_iff exp_sub exp_neg exp_int_mul conj_I conj_ofReal add_im add_re mul_im mul_re
  neg_im neg_re div_im real_smul normSq normSq_pos normSq_eq_norm_sq mul_conj)
open Real (pi pi_pos pi_ne_zero two_le_pi sqrt sq_sqrt sqrt_pos sqrt_nonneg sqrt_sq sqrt_mul
  sqrt_lt_sqrt exp_pos exp_lt_one_iff exp_lt_exp add_one_le_exp norm_eq_abs)
open Finset (univ range mem_univ mem_filter mem_insert mem_singleton mem_image mem_range
  sum_congr sum_add_distrib prod_range_succ prod_range_zero prod_eq_zero prod_eq_zero_iff
  card_insert_of_notMem card_insert_le card_univ card_singleton card_pair card_image_of_injective
  card_union_of_disjoint sum_const coe_insert coe_singleton mem_coe mem_union mem_union_left
  mem_union_right mem_image_of_mem)
open Subgroup (closure_le closure_induction mem_subgroupOf index_ker relIndex relIndex_mul_index
  eq_top_iff' card_top)
open Matrix (det_fin_two det_fin_two_of adjugate_fin_two adjugate_fin_two_of of_apply
  cons_val_zero cons_val_one cons_val_fin_one mul_apply)
open Polynomial (derivative natDegree eval_sub eval_add eval_mul eval_pow eval_X eval_C
  eval_ofNat coeff coeff_add coeff_eq_zero_of_natDegree_lt coeff_C_mul_X_pow coeff_C_zero IsRoot
  mem_roots natDegree_le_of_dvd natDegree_derivative_le natDegree_add_le natDegree_sub_le
  natDegree_pow_le natDegree_C_mul_le le_natDegree_of_ne_zero)
open Fin (sum_univ_two)
open Set (mem_insert_iff mem_singleton_iff mem_iUnion₂ infinite_coe_iff ncard_coe_finset
  union_subset)
open WithTop (coe_nsmul coe_mul coe_inj coe_injective)
open Int (isCoprime_iff_gcd_eq_one natCast_dvd_natCast gcd_eq_gcd_ab mul_ediv_cancel')
open Nat (Coprime dvd_prime prime_two prime_three card_congr card_coe_set_eq card_of_isEmpty
  card_unique card_pos_iff totient_prime mul_dvd_mul_left)
open ZMod (val_one natCast_self)
open Equiv (subtypeEquivRight)
open Module (finrank)
open MonoidHom (mem_ker)
open List (mem_cons not_mem_nil)
open Prod (fst_add snd_add)
open Real (dist_eq log_lt_log sqrt_one)
open Complex (continuous_ofReal ofReal_inv)
open Nat (cast_ne_zero cast_pos cast_le add_le_add_right le_add_left succ_le_succ lcm_ne_zero
  dvd_lcm_left dvd_lcm_right recOnPosPrimePosCoprime gcd_pos_of_pos_right)
open Int (isUnit_iff natAbs_eq natAbs_pos natCast_pos cast_eq_zero gcd_dvd_left gcd_dvd_right
  gcdA gcdB reduceAdd reduceSub reduceNeg)
open Finset (disjoint_union_left min'_mem sum_eq_zero card_eq_zero)
open Metric (eventually_nhds_iff_ball)
open WithTop (coe_eq_zero mul_top)
open Subgroup (mem_sup_left mem_sup_right)
open Polynomial (roots)
open Finsupp (sum_single_index)
open LinearMap (finrank_range_add_finrank_ker)
open Submodule (finrank_quotient_add_finrank)
private abbrev SL2 : Type := Matrix.SpecialLinearGroup (Fin 2) ℤ
open Complex (intCast_re intCast_im div_re norm_le_abs_re_add_abs_im)
open Int (emod_nonneg emod_lt_of_pos mul_ediv_add_emod)
open Finsupp (add_apply)
private abbrev UHP : Set ℂ := upperHalfPlane
private abbrev inv_lt1 := @inv_lt_one_of_one_lt₀
private abbrev mul_le_L := @mul_le_mul_of_nonneg_left
private abbrev mul_le_R := @mul_le_mul_of_nonneg_right
private abbrev norm_pos := @norm_pos_iff
private abbrev d_norm := @dist_eq_norm
private abbrev sub_ext := @Subtype.ext
private abbrev u_ext := @Units.ext
private abbrev mhom_ext := @MonoidHom.ext
private abbrev sg_mul := @Subgroup.mul_mem
private abbrev sg_zpow := @Subgroup.zpow_mem
private abbrev sg_pow := @Subgroup.pow_mem
private abbrev sg_inv := @Subgroup.inv_mem
private abbrev SL2_mul := @Matrix.SpecialLinearGroup.coe_mul
private abbrev some_inj := @Option.some.inj
private abbrev mkQ_surj := @Submodule.Quotient.mk_surjective
private abbrev ev_nhdsW := @eventually_nhdsWithin_iff
private abbrev cAt_c := @continuousAt_const
private abbrev ord_cgr := @meromorphicOrderAt_congr
private abbrev ev_all := @Filter.Eventually.of_forall
private abbrev ev_mono := @Filter.Eventually.mono
private abbrev MulZ3 : Type := Multiplicative (ZMod 3)
private abbrev an_const := @analyticAt_const
private abbrev nhdsW_le := @nhdsWithin_le_nhds
private abbrev lim_const := @tendsto_const_nhds
private abbrev lim_uniq := @tendsto_nhds_unique
private abbrev cont_const := @continuous_const
private abbrev mul_dcan := @mul_div_cancel₀
private abbrev div_mcan := @div_mul_cancel₀
private abbrev mul_ican := @mul_inv_cancel_left₀
private abbrev IsUnram := IsUnramifiedSubgroup
private abbrev IsNormIdx3 := IsNormalIndexThree
private abbrev MeroOn := @MeromorphicOn
private abbrev MeroAt := @MeromorphicAt
private abbrev AnalAt := @AnalyticAt
private noncomputable abbrev imTop : Filter ℂ := comap Complex.im atTop
private noncomputable abbrev conjC := starRingEnd ℂ
private noncomputable abbrev pC := @Polynomial.C
private lemma sub_sclosure {G : Type*} [Group G] {k : Set G} : k ⊆ Subgroup.closure k :=
  Subgroup.subset_closure
private lemma mat_at {R : Type*} {A B : Matrix (Fin 2) (Fin 2) R} (h : A = B) (i j : Fin 2) :
    A i j = B i j := congr_fun (congr_fun h i) j
private lemma coprime_three {n : ℕ} (h : ¬ 3 ∣ n) : Nat.Coprime 3 n :=
  Nat.prime_three.coprime_iff_not_dvd.mpr h
private lemma card_fintype {α : Type*} [Fintype α] : Nat.card α = Fintype.card α :=
  Nat.card_eq_fintype_card
private lemma nc_dvd {a b : ℕ} (h : a ∣ b) : (a : ℤ) ∣ (b : ℤ) :=
  Int.natCast_dvd_natCast.mpr h
private lemma zm_dvd (z : ℤ) (n : ℕ) : (z : ZMod n) = 0 ↔ (n : ℤ) ∣ z :=
  ZMod.intCast_zmod_eq_zero_iff_dvd z n
private lemma zm_ndvd (a b : ℕ) : (a : ZMod b) = 0 ↔ b ∣ a := ZMod.natCast_eq_zero_iff a b
private lemma natCast_val {n : ℕ} [NeZero n] (a : ZMod n) : ((a.val : ℕ) : ZMod n) = a :=
  ZMod.natCast_zmod_val a
private lemma card_units_phi (n : ℕ) [NeZero n] : Fintype.card (ZMod n)ˣ = Nat.totient n :=
  ZMod.card_units_eq_totient n
private lemma val_pow {M : Type*} [Monoid M] (u : Mˣ) (n : ℕ) : ((u ^ n : Mˣ) : M) = (u : M) ^ n :=
  Units.val_pow_eq_pow_val u n
private lemma analAt_of_diff {f : ℂ → ℂ} {z : ℂ} (h : ∀ᶠ w in nhds z, DifferentiableAt ℂ f w) :
    AnalyticAt ℂ f z := Complex.analyticAt_iff_eventually_differentiableAt.mpr h
private lemma ord_top {f : ℂ → ℂ} {z : ℂ} :
    meromorphicOrderAt f z = ⊤ ↔ ∀ᶠ w in nhdsWithin z {z}ᶜ, f w = 0 := meromorphicOrderAt_eq_top_iff
private lemma ord_int {f : ℂ → ℂ} {z : ℂ} (hf : MeromorphicAt f z) {n : ℤ} :
    meromorphicOrderAt f z = n ↔ ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧ g z ≠ 0 ∧
      f =ᶠ[nhdsWithin z {z}ᶜ] fun w => (w - z) ^ n * g w := meromorphicOrderAt_eq_int_iff hf
private lemma ord_neTop {f : ℂ → ℂ} {z : ℂ} (hf : MeromorphicAt f z) :
    meromorphicOrderAt f z ≠ ⊤ ↔ ∀ᶠ w in nhdsWithin z {z}ᶜ, f w ≠ 0 :=
  meromorphicOrderAt_ne_top_iff_eventually_ne_zero hf
private lemma disj_left {α : Type*} {s t : Finset α} (h : ∀ ⦃a⦄, a ∈ s → a ∉ t) : Disjoint s t :=
  Finset.disjoint_left.mpr h
private lemma ev_nhds_iff {α : Type*} [PseudoMetricSpace α] {a : α} {p : α → Prop} :
    (∀ᶠ x in nhds a, p x) ↔ ∃ ε > 0, ∀ ⦃y⦄, dist y a < ε → p y := Metric.eventually_nhds_iff
private lemma SL2_coe_inv (g : SL2) :
    ((g⁻¹ : SL2) : Matrix (Fin 2) (Fin 2) ℤ) = (g : Matrix (Fin 2) (Fin 2) ℤ).adjugate :=
  Matrix.SpecialLinearGroup.coe_inv g

private lemma open_uhp : IsOpen UHP :=
  isOpen_lt cont_const continuous_im
private lemma pconn_uhp : IsPreconnected UHP :=
  (show Convex ℝ UHP from fun z hz w hw a b ha hb _ => by
    change 0 < (a • z + b • w).im; simp only [add_im, real_smul, mul_im,
      ofReal_re, ofReal_im, zero_mul, add_zero]
    rcases ha.eq_or_lt with rfl | ha
    · linarith [mul_pos (show 0 < b by linarith) hw]
    · linarith [mul_pos ha hz, mul_nonneg hb (show (0 : ℝ) < w.im from hw).le]).isPreconnected
private lemma I_mem_uhp : I ∈ UHP := by change 0 < I.im; simp
private lemma det_eq (γ : SL2) : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
  have h : γ.1.det = 1 := γ.2; rwa [det_fin_two] at h
private lemma sl2_row_ne_zero (γ : SL2) : γ 1 0 ≠ 0 ∨ γ 1 1 ≠ 0 := by
  by_contra h; have := det_eq γ
  simp [not_ne_iff.mp (h ∘ Or.inl), not_ne_iff.mp (h ∘ Or.inr)] at this
private lemma det_cast (γ : SL2) :
    (γ 0 0 : ℂ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by exact_mod_cast det_eq γ
private lemma mb_den (γ : SL2)
    {z : ℂ} (hz : z ∈ UHP) : (γ 1 0 : ℂ) * z + γ 1 1 ≠ 0 := fun h => by
  have hz' : 0 < z.im := hz
  have hc : γ 1 0 = 0 := by
    have := congrArg Complex.im h; simp at this; exact this.resolve_right hz'.ne'
  have hd : γ 1 1 = 0 := by exact_mod_cast (by simpa [hc] using h : (γ 1 1 : ℂ) = 0)
  have := det_eq γ; simp [hc, hd] at this
private lemma moeb_im (γ : SL2) (z : ℂ) :
    (moebius γ z).im = z.im / normSq ((γ 1 0 : ℂ) * z + γ 1 1) := by
  unfold moebius; rw [div_im, ← sub_div,
    show ((γ 0 0 : ℂ) * z + γ 0 1).im * ((γ 1 0 : ℂ) * z + γ 1 1).re -
      ((γ 0 0 : ℂ) * z + γ 0 1).re * ((γ 1 0 : ℂ) * z + γ 1 1).im =
      ((γ 0 0 : ℝ) * γ 1 1 - γ 0 1 * γ 1 0) * z.im by simp; ring,
    show (γ 0 0 : ℝ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 by exact_mod_cast det_eq γ, one_mul]
private lemma mb_mem (γ : SL2)
    {z : ℂ} (hz : z ∈ UHP) : moebius γ z ∈ UHP :=
  show 0 < (moebius γ z).im from
    (moeb_im γ z).symm ▸ div_pos hz (normSq_pos.mpr (mb_den γ hz))
private lemma mb_1 (z : ℂ) : moebius 1 z = z := by simp [moebius]
private lemma mb_neg (γ : SL2) (z : ℂ) : moebius (-γ) z = moebius γ z := by
  unfold moebius; simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Int.cast_neg]
  rw [← neg_div_neg_eq]; congr 1 <;> ring
private lemma mb_coc (γ1 γ2 : SL2)
    {z : ℂ} (hz : z ∈ UHP) : ((γ1 * γ2) 1 0 : ℂ) * z + (γ1 * γ2) 1 1 =
      ((γ1 1 0 : ℂ) * moebius γ2 z + γ1 1 1) * ((γ2 1 0 : ℂ) * z + γ2 1 1) := by
  have d := mb_den γ2 hz; unfold moebius
  simp only [SL2_mul, mul_apply, sum_univ_two, Int.cast_add, Int.cast_mul]; field_simp [d]; ring
private lemma mb_mul (γ1 γ2 : SL2)
    {z : ℂ} (hz : z ∈ UHP) : moebius (γ1 * γ2) z = moebius γ1 (moebius γ2 z) := by
  have d2 := mb_den γ2 hz; have d1 := mb_den γ1 (mb_mem γ2 hz); have d12 := mb_den (γ1 * γ2) hz
  unfold moebius at d1 ⊢
  simp only [SL2_mul, mul_apply, sum_univ_two, Int.cast_add, Int.cast_mul] at d12 ⊢
  field_simp [d2, d1, d12]; ring
private lemma mb_Tz (k : ℤ) (z : ℂ) : moebius (T ^ k) z = z + k := by
  have h := coe_T_zpow k; simp [moebius, mat_at h 0 0, mat_at h 0 1, mat_at h 1 0, mat_at h 1 1]
private lemma moeb_T (z : ℂ) : moebius T z = z + 1 := by simpa using mb_Tz 1 z
private lemma moeb_S (z : ℂ) : moebius S z = -1 / z := by simp [moebius, S, neg_div]
private lemma mb_an (γ : SL2)
    {z : ℂ} (hz : z ∈ UHP) : AnalAt ℂ (moebius γ) z :=
  ((an_const.mul analyticAt_id).add an_const).div
    ((an_const.mul analyticAt_id).add an_const) (mb_den γ hz)
private lemma hasDeriv_moeb (γ : SL2)
    {z : ℂ} (hz : z ∈ UHP) :
    HasDerivAt (moebius γ) (((γ 1 0 : ℂ) * z + γ 1 1) ^ 2)⁻¹ z := by
  have h1 : HasDerivAt (fun w : ℂ => (γ 0 0 : ℂ) * w + γ 0 1) (γ 0 0) z := by
    simpa using ((hasDerivAt_id z).const_mul (γ 0 0 : ℂ)).add_const (γ 0 1 : ℂ)
  have h2 : HasDerivAt (fun w : ℂ => (γ 1 0 : ℂ) * w + γ 1 1) (γ 1 0) z := by
    simpa using ((hasDerivAt_id z).const_mul (γ 1 0 : ℂ)).add_const (γ 1 1 : ℂ)
  have h := h1.div h2 (mb_den γ hz)
  rwa [show ((γ 0 0 : ℂ) * (γ 1 0 * z + γ 1 1) - (γ 0 0 * z + γ 0 1) * γ 1 0) = 1 by
    linear_combination det_cast γ, one_div] at h
private lemma mb_nhd (γ : SL2)
    {z : ℂ} (hz : z ∈ UHP) :
    Tendsto (moebius γ) (nhdsWithin z {z}ᶜ) (nhdsWithin (moebius γ z) {moebius γ z}ᶜ) :=
  tendsto_nhdsWithin_iff.mpr ⟨(mb_an γ hz).continuousAt.continuousWithinAt, by
    filter_upwards [self_mem_nhdsWithin, nhdsW_le (open_uhp.mem_nhds hz)]
      with w hw hu e
    have e' := congrArg (moebius γ⁻¹) e
    rw [← mb_mul γ⁻¹ γ hu, ← mb_mul γ⁻¹ γ hz, inv_mul_cancel, mb_1, mb_1] at e'
    exact hw e'⟩
private lemma lPar_c (M : ℕ) : (lowerParabolic M).1 = !![1, 0; (M : ℤ), 1] := by
  change S.1 * (T ^ (-(M : ℤ))).1 * (S⁻¹).1 = _
  rw [SL2_coe_inv, coe_S, coe_T_zpow,
    adjugate_fin_two_of]; ext i j; fin_cases i <;> fin_cases j <;> simp
private lemma isPar_T : IsParabolicElem T :=
  ⟨fun h => by simpa [T] using congrArg (fun g => g 0 1) h,
   fun h => by simpa [T] using congrArg (fun g => g 0 0) h, Or.inl rfl⟩
private lemma isPar_lowerPar {M : ℕ} (hM : M ≠ 0) : IsParabolicElem (lowerParabolic M) := by
  have c := lPar_c M; have h00 := mat_at c 0 0; have h10 := mat_at c 1 0; have h11 := mat_at c 1 1
  exact ⟨fun h => by
    simp [h] at h10; omega, fun h => by simp [h] at h00, Or.inl (by dsimp at *; omega)⟩
private lemma lowerPar_mem (M : ℕ) : lowerParabolic M ∈ Gamma0 M := by
  rw [Gamma0_mem]; simp [mat_at (lPar_c M) 1 0]
private lemma par_tr2_conj {γ : SL2} (hne : γ ≠ 1) (htr : γ 0 0 + γ 1 1 = 2) :
    ∃ (σ : SL2) (k : ℤ), k ≠ 0 ∧ γ = σ * T ^ k * σ⁻¹ := by
  have hup : ∀ τ : SL2, τ 0 0 = 1 → τ 1 0 = 0 → τ = T ^ (τ 0 1) := fun τ a c => by
    have d : τ 1 1 = 1 := by have := det_eq τ; rw [a, c] at this; linarith
    have hT := coe_T_zpow (τ 0 1)
    ext i j; have e := congr_fun (congr_fun hT i) j
    fin_cases i <;> fin_cases j <;> simpa [a, c, d] using e.symm
  have hdet := det_eq γ
  by_cases hc : γ 1 0 = 0
  · have ha : γ 0 0 = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp (by
      rw [hc, show γ 1 1 = 2 - γ 0 0 by omega] at hdet; linear_combination -hdet))
    have he := hup γ ha hc
    exact ⟨1, γ 0 1, fun hb => hne (by rw [he, hb, zpow_zero]), by simpa using he⟩
  · set g : ℤ := ↑(Int.gcd (γ 0 0 - 1) (γ 1 0))
    have hgn : g ≠ 0 := (natCast_pos.mpr (gcd_pos_of_pos_right _ (natAbs_pos.mpr hc))).ne'
    set u := (γ 0 0 - 1) / g; set v := γ 1 0 / g
    have hu : γ 0 0 - 1 = g * u := (mul_ediv_cancel' (Int.gcd_dvd_left _ _)).symm
    have hv : γ 1 0 = g * v := (mul_ediv_cancel' (Int.gcd_dvd_right _ _)).symm
    set s := gcdA (γ 0 0 - 1) (γ 1 0); set r := -gcdB (γ 0 0 - 1) (γ 1 0)
    have hdσ : u * s - r * v = 1 := mul_left_cancel₀ hgn (by
      linear_combination -(gcd_eq_gcd_ab (γ 0 0 - 1) (γ 1 0)) - s * hu + r * hv)
    let σ : SL2 := ⟨!![u, r; v, s], by rwa [det_fin_two_of]⟩; set τ := σ⁻¹ * γ * σ
    have hbu : (γ 0 0 - 1) * u + γ 0 1 * v = 0 := mul_left_cancel₀ hc (by
      have hbc : γ 0 1 * γ 1 0 = -((γ 0 0 - 1) ^ 2) := by
        rw [show γ 1 1 = 2 - γ 0 0 by omega] at hdet; linear_combination -hdet
      calc γ 1 0 * ((γ 0 0 - 1) * u + γ 0 1 * v)
          = (γ 0 0 - 1) * u * (g * v) + γ 0 1 * γ 1 0 * v := by rw [← hv]; ring
        _ = 0 := by rw [hbc, hu]; ring
        _ = γ 1 0 * 0 := (mul_zero _).symm)
    have hcu : γ 1 0 * u + (γ 1 1 - 1) * v = 0 := by
      rw [show γ 1 1 - 1 = -(γ 0 0 - 1) by omega, hu, hv]; ring
    have hσi : (σ⁻¹).1 = !![s, -r; -v, u] := (SL2_coe_inv σ).trans (adjugate_fin_two_of u r v s)
    have hτ := hup τ (by
        change (σ⁻¹.1 * γ.1 * σ.1) 0 0 = 1; rw [hσi]
        simp only [σ, mul_apply, sum_univ_two, of_apply,
          cons_val_zero, cons_val_one, cons_val_fin_one]
        linear_combination s * hbu - r * hcu + hdσ)
      (by change (σ⁻¹.1 * γ.1 * σ.1) 1 0 = 0; rw [hσi]
          simp only [σ, mul_apply, sum_univ_two, of_apply,
            cons_val_zero, cons_val_one, cons_val_fin_one]
          linear_combination -v * hbu + u * hcu)
    have hγc : γ = σ * T ^ (τ 0 1) * σ⁻¹ := by rw [← hτ]; dsimp only [τ]; group
    exact ⟨σ, τ 0 1, fun hk => hne (by rw [hγc, hk, zpow_zero, mul_one, mul_inv_cancel]), hγc⟩
private lemma par_conj_T {γ : SL2} (hγ : IsParabolicElem γ) : ∃ (σ : SL2) (k : ℤ),
      k ≠ 0 ∧ (γ = σ * T ^ k * σ⁻¹ ∨ γ = -(σ * T ^ k * σ⁻¹)) := by
  rcases hγ with ⟨h1, hm1, htr | htr⟩
  · exact let ⟨σ, k, hk, h⟩ := par_tr2_conj h1 htr; ⟨σ, k, hk, Or.inl h⟩
  · obtain ⟨σ, k, hk, h⟩ := par_tr2_conj (γ := -γ)
      (fun e => hm1 (by simpa using congrArg Neg.neg e)) (by change -γ 0 0 + -γ 1 1 = 2; omega)
    exact ⟨σ, k, hk, Or.inr (by simpa using congrArg Neg.neg h)⟩
private lemma ell_fixedPt {γ : SL2} (hγ : IsEllipticElem γ) : ∃ z ∈ UHP, moebius γ z = z := by
  have hts : (γ 0 0 + γ 1 1) ^ 2 ≤ 1 := by rcases hγ with h | h | h <;> simp [h]
  have hc : γ 1 0 ≠ 0 := fun h0 => by
    have had : γ 0 0 * γ 1 1 = 1 := by simpa [h0] using det_eq γ
    have hu : γ 0 0 = 1 ∨ γ 0 0 = -1 :=
      isUnit_iff.mp ⟨⟨γ 0 0, γ 1 1, had, mul_comm (γ 0 0) (γ 1 1) ▸ had⟩, rfl⟩
    rcases hu with h | h
    · have g : γ 1 1 = 1 := by rw [h] at had; omega
      rw [h, g] at hts; norm_num at hts
    · have g : γ 1 1 = -1 := by rw [h] at had; omega
      rw [h, g] at hts; norm_num at hts
  set Δ : ℝ := 4 - ((γ 0 0 : ℝ) + γ 1 1) ^ 2
  have hΔ : 0 < Δ := by linarith [show ((γ 0 0 : ℝ) + γ 1 1) ^ 2 ≤ 1 by exact_mod_cast hts]
  set s : ℝ := if 0 < γ 1 0 then 1 else -1
  set z : ℂ := ↑(((γ 0 0 : ℝ) - γ 1 1) / (2 * γ 1 0)) + ↑(s * sqrt Δ / (2 * γ 1 0)) * I
  have hz : z ∈ UHP := by
    change 0 < z.im; simp only [z, add_im, ofReal_im, mul_im,
      ofReal_re, I_re, I_im, mul_one, mul_zero, add_zero, zero_add]
    have hp := sqrt_pos.mpr hΔ
    by_cases h : 0 < γ 1 0
    · simpa [s, h] using div_pos hp (mul_pos two_pos (Int.cast_pos.mpr h))
    · simp only [s, h, ↓reduceIte, neg_one_mul, neg_div, neg_pos]
      exact div_neg_of_pos_of_neg hp (mul_neg_of_pos_of_neg two_pos (Int.cast_lt_zero.mpr (by
        omega)))
  refine ⟨z, hz, (div_eq_iff (mb_den γ hz)).mpr ?_⟩
  have hc' : (γ 1 0 : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hc
  have h2z : (2 : ℂ) * γ 1 0 * z - (γ 0 0 - γ 1 1) = (s * sqrt Δ : ℝ) * I := by
    simp only [z]; push_cast; field_simp [hc']; ring
  have hs2 : ((s * sqrt Δ : ℝ) : ℂ) ^ 2 = (Δ : ℝ) := by
    exact_mod_cast show (s * sqrt Δ) ^ 2 = Δ by
      rw [mul_pow, show s ^ 2 = 1 by dsimp [s]; split_ifs <;> norm_num, one_mul, sq_sqrt hΔ.le]
  have hq : ((2 : ℂ) * γ 1 0 * z - (γ 0 0 - γ 1 1)) ^ 2 = (γ 0 0 - γ 1 1) ^ 2 + 4 * γ 0 1 * γ 1 0 :=
    by
    rw [h2z, mul_pow, I_sq, hs2]; dsimp [Δ]; push_cast; linear_combination 4 * det_cast γ
  exact mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) hc') (by linear_combination -hq)
private lemma stab_aut_fac {γ : SL2}
    {z : ℂ} (hz : z ∈ UHP) (hfix : moebius γ z = z) :
    let ω : ℂ := (γ 1 0 : ℂ) * z + γ 1 1
    ω ≠ 0 ∧ ω ^ 2 - ((γ 0 0 + γ 1 1 : ℤ) : ℂ) * ω + 1 = 0 := by
  intro ω; refine ⟨mb_den γ hz, ?_⟩; have hf := (div_eq_iff (mb_den γ hz)).mp hfix; push_cast
  by_cases hc : γ 1 0 = 0
  · have : (γ 0 0 : ℂ) * γ 1 1 = 1 := by simpa [hc] using det_cast γ
    simp only [ω, hc, Int.cast_zero, zero_mul, zero_add]; linear_combination -this
  · linear_combination -(γ 1 0 : ℂ) * hf - det_cast γ
private lemma stab_aut_inj {z : ℂ} (hz : z ∈ UHP)
    {γ1 γ2 : SL2} (h1 : moebius γ1 z = z) (h2 : moebius γ2 z = z)
    (heq : (γ1 1 0 : ℂ) * z + γ1 1 1 = (γ2 1 0 : ℂ) * z + γ2 1 1) : γ1 = γ2 := by
  have lin : ∀ {a b c d : ℤ}, (a : ℂ) * z + b = c * z + d → a = c ∧ b = d := fun {a b c d} h => by
    have ac : a = c := by
      have hi := congrArg Complex.im h; simp only [add_im, mul_im,
        intCast_re, intCast_im, zero_mul, add_zero] at hi
      exact_mod_cast mul_right_cancel₀ (show (0 : ℝ) < z.im from hz).ne' hi
    exact ⟨ac, by exact_mod_cast add_left_cancel (ac ▸ h)⟩
  obtain ⟨hc, hd⟩ := lin heq
  obtain ⟨ha, hb⟩ := lin (((div_eq_iff (mb_den γ1 hz)).mp h1).trans
    (heq ▸ ((div_eq_iff (mb_den γ2 hz)).mp h2).symm))
  ext i j; fin_cases i <;> fin_cases j <;> assumption
private lemma stabilizer_trace_le_two {γ : SL2} {z : ℂ} (hz : z ∈ UHP) (hfix : moebius γ z = z) :
    -2 ≤ γ 0 0 + γ 1 1 ∧ γ 0 0 + γ 1 1 ≤ 2 := by
  obtain ⟨hω, hq⟩ := stab_aut_fac hz hfix
  set ω : ℂ := (γ 1 0 : ℂ) * z + γ 1 1; set t := γ 0 0 + γ 1 1
  have him := (div_eq_iff (normSq_pos.mpr hω).ne').mp
    ((moeb_im γ z).symm.trans (congrArg Complex.im hfix))
  have hn : ‖ω‖ = 1 := by
    have : ‖ω‖ ^ 2 = 1 := normSq_eq_norm_sq ω ▸ mul_left_cancel₀ hz.ne' (by linarith)
    nlinarith [norm_nonneg ω]
  have ht : (t : ℂ) = ω + ω⁻¹ := mul_left_cancel₀ hω
    (by rw [mul_add, ← sq, mul_inv_cancel₀ hω]; linear_combination -hq)
  have hb : |(t : ℝ)| ≤ 2 := by
    have h1 : ‖(t : ℂ)‖ ≤ 2 := (ht ▸ norm_add_le ω ω⁻¹).trans (by norm_num [hn])
    rw [← ofReal_intCast, norm_real, norm_eq_abs] at h1; exact_mod_cast h1
  exact ⟨by exact_mod_cast (abs_le.mp hb).1, by exact_mod_cast (abs_le.mp hb).2⟩
private lemma stab_aut_pow46 {γ : SL2}
    {z : ℂ} (hz : z ∈ UHP) (hfix : moebius γ z = z) :
    ((γ 1 0 : ℂ) * z + γ 1 1) ^ 4 = 1 ∨ ((γ 1 0 : ℂ) * z + γ 1 1) ^ 6 = 1 := by
  obtain ⟨_, hq⟩ := stab_aut_fac hz hfix; obtain ⟨h1, h2⟩ := stabilizer_trace_le_two hz hfix
  set ω : ℂ := (γ 1 0 : ℂ) * z + γ 1 1; set t := γ 0 0 + γ 1 1
  have : t = -2 ∨ t = -1 ∨ t = 0 ∨ t = 1 ∨ t = 2 := by omega
  rcases this with h | h | h | h | h <;> rw [h] at hq <;> push_cast at hq
  · have : ω = -1 := eq_neg_of_add_eq_zero_left
      (sq_eq_zero_iff.mp (show (ω + 1) ^ 2 = 0 by linear_combination hq))
    exact Or.inl (by rw [this]; norm_num)
  · exact Or.inr (by linear_combination (ω ^ 3 + 1) * (ω - 1) * hq)
  · exact Or.inl (by linear_combination (ω ^ 2 - 1) * hq)
  · exact Or.inr (by linear_combination (ω ^ 3 - 1) * (ω + 1) * hq)
  · have : ω = 1 := sub_eq_zero.mp
      (sq_eq_zero_iff.mp (show (ω - 1) ^ 2 = 0 by linear_combination hq))
    exact Or.inl (by rw [this]; norm_num)
private lemma stab_pm1_or_ell {γ : SL2}
    {z : ℂ} (hz : z ∈ UHP) (hfix : moebius γ z = z) :
    γ = 1 ∨ γ = -1 ∨ IsEllipticElem γ := by
  obtain ⟨_, hq⟩ := stab_aut_fac hz hfix; obtain ⟨h1, h2⟩ := stabilizer_trace_le_two hz hfix
  have : γ 0 0 + γ 1 1 = -2 ∨ γ 0 0 + γ 1 1 = 2 ∨ IsEllipticElem γ := by
    unfold IsEllipticElem; omega
  rcases this with h | h | he
  · rw [h] at hq; push_cast at hq
    exact Or.inr (Or.inl (stab_aut_inj hz hfix (by rw [mb_neg, mb_1])
      (by simpa using eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp (by linear_combination hq)))))
  · rw [h] at hq; push_cast at hq
    exact Or.inl (stab_aut_inj hz hfix (mb_1 z)
      (by simpa using sub_eq_zero.mp (sq_eq_zero_iff.mp (by linear_combination hq))))
  · exact Or.inr (Or.inr he)
private lemma ramIdx_one
    {Γ : Subgroup SL2}
    (hneg : (-1 : SL2) ∈ Γ) {z : ℂ} (hz : z ∈ UHP)
    (hno : ∀ γ ∈ Γ, IsEllipticElem γ → moebius γ z ≠ z) : ramificationIndex Γ z = 1 := by
  have hs : {γ : SL2 | γ ∈ Γ ∧ moebius γ z = z} =
      (({1, -1} : Finset SL2) : Set _) := Set.ext fun γ => by
    change (γ ∈ Γ ∧ moebius γ z = z) ↔ _
    simp only [coe_insert, coe_singleton, mem_insert_iff, mem_singleton_iff]
    exact ⟨fun ⟨hγ, hf⟩ => (stab_pm1_or_ell hz hf).imp_right fun h =>
        h.resolve_right fun he => hno γ hγ he hf,
      by rintro (rfl | rfl); exacts [⟨Γ.one_mem, mb_1 z⟩, ⟨hneg, by rw [mb_neg, mb_1]⟩]⟩
  unfold ramificationIndex; change Nat.card {γ | γ ∈ Γ ∧ moebius γ z = z} / 2 = 1
  rw [hs, card_coe_set_eq, ncard_coe_finset, card_pair
    fun h => by simpa using congrArg (fun g : SL2 => g 0 0) h]
private lemma prim_mu3_eq {ω u : ℂ} (hcyc : ω ^ 2 + ω + 1 = 0) (hu : u ^ 3 = 1) :
    u = 1 ∨ u = ω ∨ u = ω ^ 2 := by
  rcases mul_eq_zero.mp (show (u - 1) * (u - ω) * (u - ω ^ 2) = 0 by
    linear_combination hu + (u - u ^ 2) * hcyc + (u - 1) * ((ω - 1) * hcyc)) with h | h
  · exact (mul_eq_zero.mp h).imp sub_eq_zero.mp sub_eq_zero.mp |> fun r => r.imp_right Or.inl
  · exact Or.inr (Or.inr (sub_eq_zero.mp h))
private lemma ramIdx_three
    {Γ : Subgroup SL2}
    (hneg : (-1 : SL2) ∈ Γ)
    {δ : SL2} (hδ : δ ∈ Γ) (htr : δ 0 0 + δ 1 1 = -1)
    {z : ℂ} (hz : z ∈ UHP) (hfix : moebius δ z = z) : ramificationIndex Γ z = 3 := by
  let f (g : SL2) : ℂ := (g 1 0 : ℂ) * z + g 1 1
  set ω := f δ; obtain ⟨hω0, hq0⟩ := stab_aut_fac hz hfix
  have hcyc : ω ^ 2 + ω + 1 = 0 := by rw [htr] at hq0; push_cast at hq0; linear_combination hq0
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hcyc
  have hω1 : ω ≠ 1 := fun h => by norm_num [h] at hcyc
  have hf2 : f (δ ^ 2) = ω ^ 2 := by rw [sq, show f (δ * δ) = _ from mb_coc δ δ hz, hfix, ← sq]
  have hfn : ∀ g, f (-g) = -f g := fun g => by
    change ((-g 1 0 : ℤ) : ℂ) * z + (-g 1 1 : ℤ) = _; push_cast; ring
  have hfx2 : moebius (δ ^ 2) z = z := by rw [sq, mb_mul δ δ hz, hfix, hfix]
  let S6 : Finset _ := {-1, -δ, -(δ ^ 2), 1, δ, δ ^ 2}
  have hmem : ∀ g ∈ S6, g ∈ Γ ∧ moebius g z = z := by
    simp only [S6, mem_insert, mem_singleton]; rintro _ (rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [⟨hneg, by rw [mb_neg, mb_1]⟩, ⟨by simpa using Γ.mul_mem hneg hδ, by rw [mb_neg, hfix]⟩,
      ⟨by simpa using Γ.mul_mem hneg (Γ.pow_mem hδ 2), by rw [mb_neg, hfx2]⟩,
      ⟨Γ.one_mem, mb_1 z⟩, ⟨hδ, hfix⟩, ⟨Γ.pow_mem hδ 2, hfx2⟩]
  have hsub : {g | g ∈ Γ ∧ moebius g z = z} = (S6 : Set _) := Set.ext fun g =>
    ⟨fun ⟨_, hfg⟩ => by
      have h6 : f g ^ 6 = 1 := (stab_aut_pow46 hz hfg).elim (fun h4 => by
        have hm : f (g * δ) = f g * ω := by simpa [f, hfix] using mb_coc g δ hz
        rcases stab_aut_pow46 hz (by rw [mb_mul g δ hz, hfix, hfg]) with p4 | p6
        · exact (hω1 (by
            change f (g * δ) ^ 4 = 1 at p4; rwa [hm, mul_pow, h4, show ω ^ 4 = ω ^ 3 * ω by
            ring, hω3, one_mul, one_mul] at p4)).elim
        · change f (g * δ) ^ 6 = 1 at p6
          simpa [hm, mul_pow, show ω ^ 6 = (ω ^ 3) ^ 2 by ring, hω3] using p6) id
      have heq : ∀ h ∈ S6, f g = f h → g ∈ S6 := fun h hh e =>
        stab_aut_inj hz hfg (hmem h hh).2 e ▸ hh
      rcases mul_eq_zero.mp (show (f g ^ 3 - 1) * ((-f g) ^ 3 - 1) =
        0 by linear_combination -h6) with h | h
      · rcases prim_mu3_eq hcyc (sub_eq_zero.mp h) with e | e | e
        exacts [heq 1 (by simp [S6]) (by simpa [f] using e), heq δ (by simp [S6]) e, heq _ (by
          simp [S6]) (e.trans hf2.symm)]
      · rcases prim_mu3_eq hcyc (sub_eq_zero.mp h) with e | e | e <;> replace e :=
          neg_eq_iff_eq_neg.mp e
        exacts [heq (-1) (by simp [S6]) (by simpa [hfn, f] using e), heq (-δ) (by simp [S6]) (by
          simpa [hfn] using e),
          heq (-(δ ^ 2)) (by simp [S6]) (by simpa [hfn, hf2] using e)], hmem g⟩
  have h12 : (1 : ℂ) ≠ ω ^ 2 := fun e => hω1
    (by calc ω = ω ^ 3 * ω := by rw [hω3, one_mul]
      _ = (ω ^ 2) ^ 2 := by ring
      _ = 1 := by rw [← e, one_pow])
  have h23 : ω ≠ ω ^ 2 := fun e => hω1 (mul_left_cancel₀ hω0 (by rw [← sq, ← e, mul_one]))
  have hni : ∀ {u v : ℂ}, u ^ 3 = 1 → v ^ 3 = 1 → -u ≠ v := fun {u v} hu hv e => by
    have : (-u) ^ 3 = 1 := e.symm ▸ hv; rw [neg_pow] at this; norm_num [hu] at this
  have hω6 : (ω ^ 2) ^ 3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hω3, one_pow]
  have hc6 : S6.card = 6 := le_antisymm
    (by dsimp only [S6]
        exact (card_insert_le _ _).trans (succ_le_succ ((card_insert_le _ _).trans
          (succ_le_succ ((card_insert_le _ _).trans (succ_le_succ
            ((card_insert_le _ _).trans (succ_le_succ
              ((card_insert_le _ _).trans (succ_le_succ (by simp)))))))))))
    (by
      have hi : S6.image f = {-1, -ω, -(ω ^ 2), 1, ω, ω ^ 2} := by
        simp [S6, hfn, hf2, show f 1 = 1 by simp [f], show f δ = ω from rfl]
      refine (le_of_eq ?_).trans (hi ▸ Finset.card_image_le)
      rw [card_insert_of_notMem (by
        simp [neg_inj, hω1.symm, h12, hni (one_pow 3) (one_pow 3), hni (one_pow 3) hω3,
        hni (one_pow 3) hω6]),
        card_insert_of_notMem (by simp [neg_inj, h23, hni hω3 (one_pow 3), hni hω3 hω3,
          hni hω3 hω6]),
        card_insert_of_notMem (by simp [hni hω6 (one_pow 3), hni hω6 hω3, hni hω6 hω6]),
        card_insert_of_notMem (by simp [hω1.symm, h12]),
        card_insert_of_notMem (by simp [h23]), card_singleton])
  unfold ramificationIndex; change Nat.card {g | g ∈ Γ ∧ moebius g z = z} / 2 = 3
  rw [hsub, card_coe_set_eq, ncard_coe_finset, hc6]
private lemma clog_contAt {z : ℂ} (hz : z ∈ slitPlane) : ContinuousAt log z := by
  rw [show log = fun w : ℂ => ↑(Real.log ‖w‖) + ↑(Complex.arg w) * I by
    ext; apply Complex.ext <;> simp [log_re, log_im]]
  exact (continuous_ofReal.continuousAt.comp
    ((Real.continuousAt_log (norm_ne_zero_iff.mpr (slitPlane_ne_zero hz))).comp
      continuous_norm.continuousAt)).add
    ((continuous_ofReal.continuousAt.comp (Complex.continuousAt_arg hz)).mul cAt_c)
private lemma clog_analytic {z : ℂ} (hz : z ∈ slitPlane) : AnalAt ℂ log z :=
  analAt_of_diff
    (ev_mono (isOpen_slitPlane.mem_nhds hz) fun w hw =>
      ((Complex.hasStrictDerivAt_exp (log w)).of_local_left_inverse (clog_contAt hw) (exp_ne_zero _)
        (ev_mono (isOpen_slitPlane.mem_nhds hw) fun _ hu =>
          exp_log (slitPlane_ne_zero hu))).hasDerivAt.differentiableAt)
private lemma loc_cube {f : ℂ → ℂ} (hf : MeroOn f UHP)
    (hord : ∀ z ∈ UHP, ∃ m : ℤ, meromorphicOrderAt f z = ((3 * m : ℤ) : WithTop ℤ))
    {z0 : ℂ} (hz0 : z0 ∈ UHP) :
    ∃ (r : ℝ) (g : ℂ → ℂ), 0 < r ∧ ball z0 r ⊆ UHP ∧ MeroOn g (ball z0 r) ∧
      ∀ w ∈ ball z0 r, (fun z => g z ^ 3) =ᶠ[nhdsWithin w {w}ᶜ] f := by
  obtain ⟨m, hm⟩ := hord z0 hz0; obtain ⟨u, hua, hun, hfu⟩ := (ord_int (hf z0 hz0)).mp hm
  let v (z : ℂ) := u z / u z0; let k (z : ℂ) := exp (log (u z0) / 3) * exp (log (v z) / 3)
  have hva : AnalAt ℂ v z0 := hua.div an_const hun
  have hka : AnalAt ℂ k z0 := an_const.mul (analyticAt_cexp.comp
    (((clog_analytic (by simp [v, div_self hun])).comp hva).div an_const (by norm_num)))
  obtain ⟨r, hr, hb⟩ := eventually_nhds_iff_ball.mp (hka.eventually_analyticAt.and
    ((hva.continuousAt.eventually_ne (show v z0 ≠ 0 by simp [v, div_self hun])).and
      (inter_mem (open_uhp.mem_nhds hz0) (ev_nhdsW.mp hfu))))
  have he3 : ∀ {x : ℂ}, x ≠ 0 → exp (log x / 3) ^ 3 = x := fun hx => by
    rw [← exp_nat_mul]; push_cast; rw [mul_dcan _ (by norm_num), exp_log hx]
  have hgc : ∀ z ∈ ball z0 r, z ≠ z0 → ((z - z0) ^ m * k z) ^ 3 = f z := fun z hz hn => by
    obtain ⟨_, hvz, _, hfz⟩ := hb z hz
    rw [mul_pow, ← zpow_natCast, ← zpow_mul, mul_comm m, mul_pow, he3 hun, he3 hvz,
      mul_dcan _ hun]; exact (hfz hn).symm
  exact ⟨r, fun z => (z - z0) ^ m * k z, hr, fun z hz => (hb z hz).2.2.1,
    fun w hw =>
      (((MeromorphicAt.id w).sub (MeromorphicAt.const z0 w)).zpow m).mul (hb w hw).1.meromorphicAt,
    fun w hw => if e : w = z0 then e ▸ ev_nhdsW.mpr
        (by subst e; exact ev_mono (isOpen_ball.mem_nhds hw) hgc)
      else ev_mono (nhdsW_le
        ((isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨hw, e⟩)) fun z hz => hgc z hz.1 hz.2⟩
private lemma mu3_sep {u ζ : ℂ} (hu : u ^ 3 = 1) (hζ : ζ ^ 3 = 1)
    (hlt : ‖u - ζ‖ < 1) : u = ζ := by_contra fun hne => by
  have hζ0 : ζ ≠ 0 := fun h => by simp [h] at hζ
  have hn1 : ∀ {x : ℂ}, x ^ 3 = 1 → ‖x‖ = 1 := fun {x} hx => by
    nlinarith [show ‖x‖ ^ 3 = 1 by rw [← norm_pow, hx, norm_one], norm_nonneg x,
      sq_nonneg (‖x‖ - 1)]
  set v := u / ζ
  have hv3 : v ^ 3 = 1 := by rw [div_pow, hu, hζ, div_one]
  have hcyc : v ^ 2 + v + 1 = 0 := (mul_eq_zero.mp (show (v - 1) * (v ^ 2 + v + 1) = 0 by
    linear_combination hv3)).resolve_left
    (sub_ne_zero.mpr fun h => hne ((div_eq_one_iff_eq hζ0).mp h))
  have hmv : v * conjC v = 1 := (mul_conj v).trans (by
    have hv1 : ‖v‖ = 1 := by simp [v, hn1 hu, hn1 hζ]
    simp [normSq_eq_norm_sq, hv1])
  have hvc : v + conjC v = -1 := mul_left_cancel₀ (show v ≠ 0 from fun h => by norm_num [h] at hcyc)
    (by calc v * (v + conjC v) = v ^ 2 + v * conjC v := by ring
      _ = v * (-1) := by rw [hmv]; linear_combination hcyc)
  have hre : (v - 1).re = -3 / 2 := by have := congrArg Complex.re hvc; simp at this ⊢; linarith
  have hge := abs_re_le_norm (v - 1); rw [hre] at hge
  rw [show u - ζ = (v - 1) * ζ by simp [v, sub_mul, div_mcan _ hζ0], norm_mul, hn1 hζ,
    mul_one] at hlt
  norm_num at hge; linarith
private lemma cube_ratio {U : Set ℂ} {f g1 g2 : ℂ → ℂ}
    (hUo : IsOpen U) (hUc : IsPreconnected U) (hf : MeroOn f U)
    (hne : ∀ w ∈ U, meromorphicOrderAt f w ≠ ⊤) (hg1 : MeroOn g1 U) (hg2 : MeroOn g2 U)
    (hc1 : ∀ w ∈ U, (fun z => g1 z ^ 3) =ᶠ[nhdsWithin w {w}ᶜ] f)
    (hc2 : ∀ w ∈ U, (fun z => g2 z ^ 3) =ᶠ[nhdsWithin w {w}ᶜ] f) {w0 : ℂ} (hw0 : w0 ∈ U) :
    ∃ ζ : ℂ, ζ ^ 3 = 1 ∧ ∀ w ∈ U, g1 =ᶠ[nhdsWithin w {w}ᶜ] fun z => ζ * g2 z := by
  have hloc : ∀ w ∈ U, ∃ ζ : ℂ, ζ ^ 3 = 1 ∧ ∃ r > (0 : ℝ), ball w r ⊆ U ∧
      ∀ u ∈ ball w r, u ≠ w → g1 u = ζ * g2 u := fun w hw => by
    have hqm := (hg1 w hw).div (hg2 w hw); have hfn := (ord_neTop (hf w hw)).mp (hne w hw)
    have hq3 : ∀ᶠ z in nhdsWithin w {w}ᶜ, (g1 z / g2 z) ^ 3 = 1 := by
      filter_upwards [hc1 w hw, hc2 w hw, hfn] with z e1 e2 hz
      change g1 z ^ 3 = f z at e1; change g2 z ^ 3 = f z at e2; rw [div_pow, e1, e2, div_self hz]
    have hqo : meromorphicOrderAt (fun z => g1 z / g2 z) w = 0 := by
      have h0 : meromorphicOrderAt ((fun z => g1 z / g2 z) ^ 3) w = 0 :=
        (ord_cgr hq3).trans ((ord_int
          an_const.meromorphicAt).mpr ⟨fun _ => 1, an_const, one_ne_zero, by simp⟩)
      rw [show (fun z => g1 z / g2 z) = g1 / g2 from rfl, meromorphicOrderAt_pow hqm] at h0
      cases ho : meromorphicOrderAt (g1 / g2) w; · simp [ho] at h0
      rename_i k; rw [ho] at h0; change ((3 * k : ℤ) : WithTop ℤ) = (0 : ℤ) at h0
      exact_mod_cast (show k = 0 by have := coe_inj.mp h0; omega)
    obtain ⟨q, hqa, _, hqe⟩ := (ord_int hqm).mp hqo
    have hq3' : ∀ᶠ z in nhdsWithin w {w}ᶜ, q z ^ 3 = 1 := hq3.mp (hqe.mono fun z e h => by
        change ((g1 / g2) z) ^ 3 = 1 at h; rw [e] at h; simpa using h)
    have hqw : q w ^ 3 = 1 := lim_uniq (hqa.continuousAt.pow 3).continuousWithinAt
      (lim_const.congr' (hq3'.mono fun _ => Eq.symm))
    obtain ⟨r1, hr1, hc⟩ := ev_nhds_iff.mp (ev_nhdsW.mp
      (show ∀ᶠ z in nhdsWithin w {w}ᶜ, g1 z = q w * g2 z by
        filter_upwards [hqe, hq3', nhdsW_le (hqa.continuousAt.eventually
          (ball_mem_nhds (q w) one_pos)), hc2 w hw, hfn] with z he h3 hlt h2 hfz
        refine (div_eq_iff fun h0 => hfz (by
          change g2 z ^ 3 = f z at h2; rw [← h2, h0]; norm_num)).mp ?_
        exact (by simpa using he : g1 z / g2 z = q z).trans
          (mu3_sep h3 hqw (by simpa [d_norm] using hlt))))
    obtain ⟨r2, hr2, hU⟩ := isOpen_iff.mp hUo w hw
    exact ⟨q w, hqw, min r1 r2, lt_min hr1 hr2, (ball_subset_ball (min_le_right _ _)).trans hU,
      fun u hu => hc (lt_of_lt_of_le hu (min_le_left _ _))⟩
  have hun : ∀ {w}, w ∈ U → ∀ {a b : ℂ}, g1 =ᶠ[nhdsWithin w {w}ᶜ] (a * g2 ·) →
      g1 =ᶠ[nhdsWithin w {w}ᶜ] (b * g2 ·) → a = b := fun {w} hw {a b} e1 e2 =>
    let ⟨_, ⟨h1, h2⟩, c, fz⟩ := ((e1.and e2).and ((hc2 w hw).and
      ((ord_neTop (hf w hw)).mp (hne w hw)))).exists
    mul_right_cancel₀ (fun h0 => fz (by
      change g2 _ ^ 3 = f _ at c; rw [← c, h0]; norm_num)) (h1.symm.trans h2)
  have hbl : ∀ u (hu : u ∈ U), ∀ v ∈ ball u (hloc u hu).choose_spec.2.choose,
      g1 =ᶠ[nhdsWithin v {v}ᶜ] ((hloc u hu).choose * g2 ·) := fun u hu v hv => by
    have sp := (hloc u hu).choose_spec.2.choose_spec
    by_cases e : v = u
    · subst e; exact ev_nhdsW.mpr
        (ev_mono (ball_mem_nhds v sp.1) sp.2.2)
    · exact ev_nhdsW.mpr (ev_mono (inter_mem (isOpen_ball.mem_nhds hv) (isOpen_ne.mem_nhds e))
        fun z hz _ => sp.2.2 z hz.1 hz.2)
  have he0 : ∀ u (hu : u ∈ U), g1 =ᶠ[nhdsWithin u {u}ᶜ] ((hloc u hu).choose * g2 ·) :=
    fun u hu => hbl u hu u (mem_ball_self (hloc u hu).choose_spec.2.choose_spec.1)
  set ζ0 := (hloc w0 hw0).choose
  refine ⟨ζ0, (hloc w0 hw0).choose_spec.1, fun w hw => by_contra fun hnw => ?_⟩
  let P (u : ℂ) := g1 =ᶠ[nhdsWithin u {u}ᶜ] (ζ0 * g2 ·)
  obtain ⟨_, _, ⟨_, h1⟩, _, h2⟩ := hUc {u ∈ U | P u} {u ∈ U | ¬ P u}
    (isOpen_iff.mpr fun u ⟨hu, hp⟩ => ⟨_, (hloc u hu).choose_spec.2.choose_spec.1, fun v hv =>
      ⟨(hloc u hu).choose_spec.2.choose_spec.2.1 hv, (hbl u hu v hv).trans (by
        rw [hun hu (he0 u hu) hp])⟩⟩)
    (isOpen_iff.mpr fun u ⟨hu, hnp⟩ => ⟨_, (hloc u hu).choose_spec.2.choose_spec.1, fun v hv =>
      let hvU := (hloc u hu).choose_spec.2.choose_spec.2.1 hv
      ⟨hvU, fun hp => hnp ((he0 u hu).trans (by rw [hun hvU (hbl u hu v hv) hp]))⟩⟩)
    (fun u hu => (em (P u)).imp (⟨hu, ·⟩) (⟨hu, ·⟩)) ⟨w0, hw0, hw0, he0 w0 hw0⟩ ⟨w, hw, hw, hnw⟩
  exact h2 h1
private noncomputable def clMero (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  @dite ℂ (∃ L, Tendsto g (nhdsWithin z {z}ᶜ) (nhds L))
    (Classical.propDecidable _) (fun h => h.choose) (fun _ => 0)
private lemma clean_lim {g : ℂ → ℂ} {z L : ℂ}
    (hL : Tendsto g (nhdsWithin z {z}ᶜ) (nhds L)) : clMero g z = L := by
  have h : ∃ M, Tendsto g (nhdsWithin z {z}ᶜ) (nhds M) := ⟨L, hL⟩
  unfold clMero; rw [dif_pos h]; exact lim_uniq h.choose_spec hL
private lemma clean_zero {g : ℂ → ℂ} {z : ℂ}
    (h : ¬∃ L, Tendsto g (nhdsWithin z {z}ᶜ) (nhds L)) : clMero g z = 0 := by
  unfold clMero; exact dif_neg h
private lemma clean_neg {g : ℂ → ℂ} {z : ℂ}
    (hg : MeroAt g z) (hlt : meromorphicOrderAt g z < 0) : clMero g z = 0 :=
  clean_zero fun h => hlt.not_ge ((tendsto_nhds_iff_meromorphicOrderAt_nonneg hg).mp h)
private lemma clean_congr {g1 g2 : ℂ → ℂ} {z : ℂ}
    (heq : g1 =ᶠ[nhdsWithin z {z}ᶜ] g2) : clMero g1 z = clMero g2 z :=
  by
    by_cases h : ∃ L, Tendsto g2 (nhdsWithin z {z}ᶜ) (nhds L)
    · obtain ⟨_, hL⟩ := h
      exact (clean_lim (hL.congr' heq.symm)).trans
        (clean_lim hL).symm
    · exact (clean_zero fun ⟨L, hL⟩ => h ⟨L, hL.congr' heq⟩).trans
        (clean_zero h).symm
private lemma clean_cmul {g : ℂ → ℂ} {z ζ : ℂ} (hζ : ζ ≠ 0) :
    clMero (fun u => ζ * g u) z = ζ * clMero g z :=
  by
    by_cases h : ∃ L, Tendsto g (nhdsWithin z {z}ᶜ) (nhds L)
    · obtain ⟨_, hL⟩ := h
      exact (clean_lim (hL.const_mul ζ)).trans
        (congrArg (ζ * ·) (clean_lim hL).symm)
    · exact (clean_zero fun ⟨L, hL⟩ =>
        h ⟨ζ⁻¹ * L, by simpa [inv_mul_cancel_left₀ hζ] using hL.const_mul ζ⁻¹⟩).trans
        (by simp [clean_zero h])
private lemma clean_evEq {U : Set ℂ} {g : ℂ → ℂ}
    (hU : IsOpen U) (hg : MeroOn g U) {w : ℂ} (hw : w ∈ U) :
    EventuallyEq (nhdsWithin w {w}ᶜ) (clMero g) g := by
  filter_upwards [(hg w hw).eventually_analyticAt, nhdsW_le (hU.mem_nhds hw)] with z haz _
  exact clean_lim haz.continuousAt.continuousWithinAt.tendsto
private lemma glue_cubes {U1 U2 : Set ℂ} {f g1 g2 : ℂ → ℂ} (hU1 : IsOpen U1) (hU2 : IsOpen U2)
    (hconn : IsPreconnected (U1 ∩ U2)) (hne_inter : (U1 ∩ U2).Nonempty)
    (hf : MeroOn f (U1 ∪ U2))
    (hne : ∀ w ∈ U1 ∪ U2, meromorphicOrderAt f w ≠ ⊤)
    (hg1 : MeroOn g1 U1) (hg2 : MeroOn g2 U2)
    (hc1 : ∀ w ∈ U1, EventuallyEq (nhdsWithin w {w}ᶜ) (fun z => (g1 z) ^ 3) f)
    (hc2 : ∀ w ∈ U2, EventuallyEq (nhdsWithin w {w}ᶜ) (fun z => (g2 z) ^ 3) f) :
    ∃ g : ℂ → ℂ, MeroOn g (U1 ∪ U2) ∧
      ∀ w ∈ U1 ∪ U2, EventuallyEq (nhdsWithin w {w}ᶜ) (fun z => (g z) ^ 3) f := by
  obtain ⟨w0, hw0⟩ := hne_inter
  obtain ⟨ζ, hζ3, hrat⟩ := cube_ratio (hU1.inter hU2) hconn
    (fun w hw => hf w (Or.inl hw.1)) (fun w hw => hne w (Or.inl hw.1))
    (fun w hw => hg1 w hw.1) (fun w hw => hg2 w hw.2)
    (fun w hw => hc1 w hw.1) (fun w hw => hc2 w hw.2) hw0
  have hζ0 : ζ ≠ 0 := fun e => by norm_num [e] at hζ3
  let g1' := clMero g1; let g2' := clMero g2
  let g (z : ℂ) := @ite ℂ (z ∈ U1) (Classical.propDecidable _) (g1' z) (ζ * g2' z)
  have he1 : ∀ w ∈ U1, g =ᶠ[nhdsWithin w {w}ᶜ] g1 := fun w hw =>
    EventuallyEq.trans (ev_mono (nhdsW_le (hU1.mem_nhds hw))
      fun z hz => @if_pos _ (Classical.propDecidable _) hz ℂ _ _)
      (clean_evEq hU1 hg1 hw)
  have he2 : ∀ w ∈ U2, g =ᶠ[nhdsWithin w {w}ᶜ] fun z => ζ * g2 z := fun w hw =>
    EventuallyEq.trans (ev_mono (nhdsW_le (hU2.mem_nhds hw))
      fun z hz => by
        by_cases h1 : z ∈ U1
        · exact (@if_pos _ (Classical.propDecidable _) h1 ℂ _ _).trans
            ((clean_congr (hrat z ⟨h1, hz⟩)).trans (clean_cmul hζ0))
        · exact @if_neg _ (Classical.propDecidable _) h1 ℂ _ _)
      ((clean_evEq hU2 hg2 hw).mono fun _ => congrArg (ζ * ·))
  exact ⟨g, fun w hw => hw.elim (fun h => (hg1 w h).congr (he1 w h).symm)
      fun h => ((MeromorphicAt.const ζ w).mul (hg2 w h)).congr (he2 w h).symm,
    fun w hw => hw.elim (fun h => ((he1 w h).fun_comp (· ^ 3)).trans (hc1 w h))
      fun h => EventuallyEq.trans ((he2 w h).mono fun z (hz : g z = ζ * g2 z) => by
        change g z ^ 3 = (g2 z) ^ 3; rw [hz, mul_pow, hζ3, one_mul]) (hc2 w h)⟩
private def oRect (a b c d : ℝ) : Set ℂ := {z | a < z.re ∧ z.re < b ∧ c < z.im ∧ z.im < d}
private lemma open_rect (a b c d : ℝ) : IsOpen (oRect a b c d) :=
  (isOpen_lt cont_const continuous_re).inter
    ((isOpen_lt continuous_re cont_const).inter ((isOpen_lt cont_const continuous_im).inter
        (isOpen_lt continuous_im cont_const)))
private lemma conv_rect (a b c d : ℝ) : Convex ℝ (oRect a b c d) :=
  fun z hz w hw s t hs ht hst => by
    have hb : ∀ {L R x y : ℝ},
      L < x → x < R → L < y → y < R → L < s * x + t * y ∧ s * x + t * y < R :=
      fun {L R _ _} x1 x2 y1 y2 => hs.eq_or_lt.elim (fun e => by
        subst e; simp [show t = 1 by linarith, y1, y2])
        fun hs' => ⟨by linarith [mul_lt_mul_of_pos_left x1 hs', mul_le_L y1.le ht,
            (show s * L + t * L = L by rw [← add_mul, hst, one_mul])],
          by linarith [mul_lt_mul_of_pos_left x2 hs', mul_le_L y2.le ht,
            (show s * R + t * R = R by rw [← add_mul, hst, one_mul])]⟩
    simpa [oRect, real_smul, and_assoc] using
      And.intro (hb hz.1 hz.2.1 hw.1 hw.2.1) (hb hz.2.2.1 hz.2.2.2 hw.2.2.1 hw.2.2.2)
private lemma rect_ne {a b c d : ℝ} (hab : a < b) (hcd : c < d) : (oRect a b c d).Nonempty :=
  ⟨↑((a + b) / 2) + ↑((c + d) / 2) * I, by
    change a < _ ∧ _ < b ∧ c < _ ∧ _ < d
    simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
private lemma rect_cube {f : ℂ → ℂ}
    (hf : MeroOn f UHP) (hne : ∀ z ∈ UHP, meromorphicOrderAt f z ≠ ⊤)
    (hord : ∀ z ∈ UHP, ∃ m : ℤ, meromorphicOrderAt f z = ((3 * m : ℤ) : WithTop ℤ))
    {a b c d : ℝ} (hab : a < b) (hc_pos : 0 < c) (hcd : c < d) :
    ∃ g : ℂ → ℂ, MeroOn g (oRect a b c d) ∧
      ∀ w ∈ oRect a b c d, (fun z => g z ^ 3) =ᶠ[nhdsWithin w {w}ᶜ] f := by
  let Cr (S : Set ℂ) := S ⊆ UHP ∧ ∃ g : ℂ → ℂ, MeroOn g S ∧
    ∀ w ∈ S, (fun u => g u ^ 3) =ᶠ[nhdsWithin w {w}ᶜ] f
  have hgl : ∀ {U1 U2 V W : Set ℂ}, IsOpen U1 → IsOpen U2 → U1 ∩ U2 = V → U1 ∪ U2 = W →
      IsPreconnected V → V.Nonempty → Cr U1 → Cr U2 → Cr W :=
    fun {U1 U2 _ _} h1 h2 hi hu hpc hn ⟨s1, _, m1, c1⟩ ⟨s2, _, m2, c2⟩ =>
      let hs := union_subset s1 s2
      let ⟨g, m, c⟩ := glue_cubes h1 h2 (hi ▸ hpc) (hi ▸ hn)
        (fun w hw => hf w (hs hw)) (fun w hw => hne w (hs hw)) m1 m2 c1 c2
      hu ▸ (⟨hs, g, m, c⟩ : Cr (U1 ∪ U2))
  let K : Set ℂ := {z | a ≤ z.re ∧ z.re ≤ b ∧ c ≤ z.im ∧ z.im ≤ d}
  have hKc : IsCompact K := by
    rw [show K = (fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * I) '' (Set.Icc a b ×ˢ Set.Icc c d) by
      ext z; exact ⟨fun h => ⟨(z.re, z.im), ⟨⟨h.1, h.2.1⟩, h.2.2⟩, Complex.re_add_im z⟩,
        by rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩; simpa [K] using ⟨hx.1, hx.2, hy.1, hy.2⟩⟩]
    exact (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  let hloc (z : K) := loc_cube hf hord (hc_pos.trans_le z.2.2.2.1)
  obtain ⟨s, hs⟩ := hKc.elim_finite_subcover (fun z : K => ball z.1 ((hloc z).choose / 2))
    (fun _ => isOpen_ball) fun z hz => Set.mem_iUnion.mpr
      ⟨⟨z, hz⟩, mem_ball_self (half_pos (hloc ⟨z, hz⟩).choose_spec.choose_spec.1)⟩
  have hsne : s.Nonempty := let ⟨_, h1, h2, h3, h4⟩ := rect_ne hab hcd
    let ⟨i, hi, _⟩ := mem_iUnion₂.mp (hs ⟨h1.le, h2.le, h3.le, h4.le⟩); ⟨i, hi⟩
  let δ := (s.image fun i => (hloc i).choose / 2).min' (hsne.image _)
  have hδ : 0 < δ := by
    obtain ⟨i, _, hm⟩ := mem_image.mp
      (min'_mem (s.image fun i => (hloc i).choose / 2) (hsne.image _))
    dsimp only [δ]; rw [← hm]; exact half_pos (hloc i).choose_spec.choose_spec.1
  obtain ⟨M, hM⟩ := exists_nat_gt (max (b - a) (d - c) / (δ / 4))
  have hMp : (0 : ℝ) < M :=
    (div_pos ((sub_pos.mpr hab).trans_le (le_max_left _ _)) (by linarith)).trans hM
  have hM1 : 1 ≤ M := Nat.succ_le_of_lt (cast_pos.mp hMp)
  set hx := (b - a) / M; set hy := (d - c) / M; set ε := min (c / 2) (δ / 8)
  have hhx : 0 < hx ∧ hx < δ / 4 := ⟨div_pos (sub_pos.mpr hab) hMp, (div_lt_iff₀ hMp).mpr
    (by linarith [(div_lt_iff₀ (by linarith : 0 < δ / 4)).mp hM, le_max_left (b - a) (d - c)])⟩
  have hhy : 0 < hy ∧ hy < δ / 4 := ⟨div_pos (sub_pos.mpr hcd) hMp, (div_lt_iff₀ hMp).mpr
    (by linarith [(div_lt_iff₀ (by linarith : 0 < δ / 4)).mp hM, le_max_right (b - a) (d - c)])⟩
  have hε : 0 < ε ∧ ε ≤ δ / 8 := ⟨lt_min (half_pos hc_pos) (by linarith), min_le_right _ _⟩
  have hcell : ∀ i < M, ∀ j < M, Cr (oRect (a + i * hx - ε) (a + ↑(i + 1) * hx + ε)
      (c + j * hy - ε) (c + ↑(j + 1) * hy + ε)) := fun i hi j hj => by
    have hi1 : ((i + 1 : ℕ) : ℝ) * hx ≤ b - a :=
      (mul_le_R (by exact_mod_cast hi) hhx.1.le).trans_eq (mul_dcan _ hMp.ne')
    have hj1 : ((j + 1 : ℕ) : ℝ) * hy ≤ d - c :=
      (mul_le_R (by exact_mod_cast hj) hhy.1.le).trans_eq (mul_dcan _ hMp.ne')
    set zc : ℂ := ↑(a + (i + 1 / 2) * hx) + ↑(c + (j + 1 / 2) * hy) * I
    obtain ⟨k, hks, hzk⟩ := mem_iUnion₂.mp (@hs zc (by
      push_cast at hi1 hj1; change a ≤ zc.re ∧ zc.re ≤ b ∧ c ≤ zc.im ∧ zc.im ≤ d
      simp only [zc, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
      have hxp := hhx.1; have hyp := hhy.1; have ix := mul_nonneg (i.cast_nonneg (α := ℝ)) hxp.le
      have jy := mul_nonneg (j.cast_nonneg (α := ℝ)) hyp.le
      exact ⟨by linarith only [ix, hxp], by linarith only [hi1, hxp],
        by linarith only [jy, hyp], by linarith only [hj1, hyp]⟩))
    obtain ⟨_, hsub, hm, hc⟩ := (hloc k).choose_spec.choose_spec
    have hinc : oRect (a + i * hx - ε) (a + ↑(i + 1) * hx + ε)
        (c + j * hy - ε) (c + ↑(j + 1) * hy + ε) ⊆ ball k.1 (hloc k).choose :=
      fun w ⟨r1, r2, i1, i2⟩ => mem_ball.mpr ((dist_triangle w zc k.1).trans_lt (by
        have hle : δ ≤ (hloc k).choose / 2 := Finset.min'_le _ _ (mem_image_of_mem _ hks)
        have hdw : dist w zc < δ := by
          rw [d_norm]; push_cast at r2 i2; refine (norm_le_abs_re_add_abs_im _).trans_lt ?_
          have er := abs_lt.mpr ⟨show -(hx / 2 + ε) < w.re - (a + (i + 1 / 2) * hx) by
            linarith, by linarith⟩
          have ei := abs_lt.mpr ⟨show -(hy / 2 + ε) < w.im - (c + (j + 1 / 2) * hy) by
            linarith, by linarith⟩
          simp [zc]; linarith
        linarith [mem_ball.mp hzk]))
    exact ⟨hinc.trans hsub, _, hm.mono_set hinc, fun w hw => hc w (hinc hw)⟩
  have h1d : ∀ {p q r : ℝ}, p ≤ q - ε → q ≤ r → ∀ x, ((p < x ∧ x < q + ε) ∧ q - ε < x ∧ x < r + ε ↔
      q - ε < x ∧ x < q + ε) ∧ ((p < x ∧ x < q + ε) ∨ q - ε < x ∧ x < r + ε ↔ p < x ∧ x < r + ε) :=
    fun {_ q _} h1 h2 x => by
      have ep := hε.1
      exact ⟨⟨fun ⟨h, h'⟩ => ⟨h'.1, h.2⟩,
        fun ⟨u, v⟩ => ⟨⟨by linarith only [u, h1], v⟩, u, by linarith only [v, h2]⟩⟩,
      ⟨fun h => h.elim (fun ⟨u, v⟩ => ⟨u, by linarith only [v, h2]⟩)
        fun ⟨u, v⟩ => ⟨by linarith only [u, h1], v⟩,
       fun ⟨u, v⟩ => (lt_or_ge x (q + ε)).imp (⟨u, ·⟩) fun g => ⟨by linarith only [g, ep], v⟩⟩⟩
  have hstrip : ∀ j < M, ∀ k < M, Cr (oRect (a - ε) (a + ↑(k + 1) * hx + ε)
      (c + j * hy - ε) (c + ↑(j + 1) * hy + ε)) := fun j hj k => by
    induction k with
    | zero => exact fun hk => by simpa using hcell 0 hk j hj
    | succ k ih =>
      refine fun hk => hgl (open_rect _ _ _ _) (open_rect _ _ _ _)
        (V := oRect (a + ↑(k + 1) * hx - ε) (a + ↑(k + 1) * hx + ε)
          (c + j * hy - ε) (c + ↑(j + 1) * hy + ε)) ?_ ?_
        (conv_rect _ _ _ _).isPreconnected
        (rect_ne (by linarith [hε.1]) (by push_cast; linarith [hε.1, hhy.1]))
        (ih (Nat.lt_of_succ_lt hk)) (hcell (k + 1) hk j hj)
      · ext z; have h := (h1d (p := a - ε) (q := a + ↑(k + 1) * hx) (r := a + ↑(k + 2) * hx)
          (by linarith [show (0 : ℝ) ≤ ↑(k +
            1) * hx by positivity]) (by push_cast; linarith) z.re).1
        exact ⟨fun ⟨⟨p, q, r, s⟩, p', q', _⟩ =>
          ⟨(h.mp ⟨⟨p, q⟩, p', by push_cast at q' ⊢; linarith⟩).1, q, r, s⟩,
          fun ⟨p, q, r, s⟩ => let ⟨u, v⟩ := h.mpr ⟨p, q⟩; ⟨⟨u.1, u.2, r, s⟩, v.1, v.2, r, s⟩⟩
      · ext z; have h := (h1d (p := a - ε) (q := a + ↑(k + 1) * hx) (r := a + ↑(k + 2) * hx)
          (by linarith [show (0 : ℝ) ≤ ↑(k +
            1) * hx by positivity]) (by push_cast; linarith) z.re).2
        exact ⟨fun u => u.elim (fun ⟨p, q, r, s⟩ => let w := h.mp (Or.inl ⟨p, q⟩); ⟨w.1, w.2, r, s⟩)
          fun ⟨p, q, r, s⟩ => let w := h.mp (Or.inr ⟨p, q⟩); ⟨w.1, w.2, r, s⟩,
          fun ⟨p, q, r, s⟩ => (h.mpr ⟨p, q⟩).imp (fun w => ⟨w.1, w.2, r, s⟩) fun w => ⟨w.1, w.2, r,
            s⟩⟩
  have hbe : ∀ j < M, Cr (oRect (a - ε) (b + ε) (c + j * hy - ε) (c + ↑(j + 1) * hy + ε)) :=
    fun j hj => by
      have h := hstrip j hj (M - 1) (by omega)
      rwa [Nat.sub_add_cancel hM1, mul_dcan _ hMp.ne', add_sub_cancel] at h
  have hfull : ∀ j < M, Cr (oRect (a - ε) (b + ε) (c - ε) (c + ↑(j + 1) * hy + ε)) := fun j => by
    induction j with
    | zero => exact fun hj => by simpa using hbe 0 hj
    | succ j ih =>
      refine fun hj => hgl (open_rect _ _ _ _) (open_rect _ _ _ _)
        (V := oRect (a - ε) (b + ε) (c + ↑(j + 1) * hy - ε) (c + ↑(j + 1) * hy + ε)) ?_ ?_
        (conv_rect _ _ _ _).isPreconnected (rect_ne (by linarith [hε.1]) (by linarith [hε.1]))
        (ih (Nat.lt_of_succ_lt hj)) (hbe (j + 1) hj)
      · ext z; have := (h1d (p := c - ε) (q := c + ↑(j + 1) * hy) (r := c + ↑(j + 2) * hy)
          (by linarith [show (0 : ℝ) ≤ ↑(j +
            1) * hy by positivity]) (by push_cast; linarith) z.im).1
        exact ⟨fun ⟨⟨p, q, r, s⟩, _, _, r', s'⟩ => ⟨p, q, (this.mp ⟨⟨r, s⟩, r', s'⟩).1, s⟩,
          fun ⟨p, q, r, s⟩ => let ⟨u, v⟩ := this.mpr ⟨r, s⟩; ⟨⟨p, q, u.1, u.2⟩, p, q, v.1, v.2⟩⟩
      · ext z; have := (h1d (p := c - ε) (q := c + ↑(j + 1) * hy) (r := c + ↑(j + 2) * hy)
          (by linarith [show (0 : ℝ) ≤ ↑(j +
            1) * hy by positivity]) (by push_cast; linarith) z.im).2
        exact ⟨fun h => h.elim (fun ⟨p, q, r, s⟩ => ⟨p, q, this.mp (Or.inl ⟨r, s⟩)⟩)
          fun ⟨p, q, r, s⟩ => ⟨p, q, this.mp (Or.inr ⟨r, s⟩)⟩,
          fun ⟨p, q, r, s⟩ => (this.mpr ⟨r, s⟩).imp (fun u => ⟨p, q, u⟩) fun u => ⟨p, q, u⟩⟩
  obtain ⟨_, g, hm, hc⟩ := hfull (M - 1) (by omega)
  have hinc : oRect a b c d ⊆ oRect (a - ε) (b + ε) (c - ε) (c + ↑(M - 1 + 1) * hy + ε) := by
    rw [Nat.sub_add_cancel hM1, mul_dcan _ hMp.ne']
    have ep := hε.1; exact fun _ ⟨p, q, r, s⟩ => ⟨by
      linarith only [p, ep], by
      linarith only [q, ep], by linarith only [r, ep], by linarith only [s, ep]⟩
  exact ⟨g, hm.mono_set hinc, fun w hw => hc w (hinc hw)⟩
private def eRect (n : ℕ) : Set ℂ :=
  oRect (-(n + 2 : ℕ)) (n + 2 : ℕ) ((n + 2 : ℕ) : ℝ)⁻¹ (n + 2 : ℕ)
private lemma exh_mono {m n : ℕ} (hmn : m ≤ n) : eRect m ⊆ eRect n :=
  fun _ ⟨h1, h2, h3, h4⟩ =>
    have hle : ((m + 2 : ℕ) : ℝ) ≤ (n + 2 : ℕ) := cast_le.mpr (add_le_add_right hmn 2)
    ⟨by linarith, by linarith, (inv_anti₀ (by positivity) hle).trans_lt h3, h4.trans_le hle⟩
private lemma I_mem_exh (n : ℕ) : I ∈ eRect n := by
  have h1 : (2 : ℝ) ≤ (n + 2 : ℕ) := by push_cast; linarith [n.cast_nonneg (α := ℝ)]
  have h2 := inv_lt1 (show (1 : ℝ) < (n + 2 : ℕ) by linarith)
  exact ⟨by simp; linarith, by simp; linarith, by simpa using h2, by simp; linarith⟩
private lemma mem_exhRect {z : ℂ} (hz : z ∈ UHP) : ∃ n, z ∈ eRect n := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max |z.re| (max z.im z.im⁻¹))
  have hm := max_lt_iff.mp hn; obtain ⟨h2, h3⟩ := max_lt_iff.mp hm.2
  obtain ⟨r1, r2⟩ := abs_lt.mp (hm.1.trans (by push_cast; linarith : (n : ℝ) < (n + 2 : ℕ)))
  exact ⟨n, r1, r2, (inv_lt_comm₀ (by positivity) hz).mpr (h3.trans (by push_cast; linarith)),
    h2.trans (by push_cast; linarith)⟩

/-- Global meromorphic cube-root extraction on `ℍ` whenever `3 ∣ ord_z(f)`. -/
theorem exists_meromorphic_cubeRoot {f : ℂ → ℂ}
    (hf : MeromorphicOn f upperHalfPlane) (hne : ∀ z ∈ upperHalfPlane, meromorphicOrderAt f z ≠ ⊤)
    (hord : ∀ z ∈ upperHalfPlane, ∃ m : ℤ, meromorphicOrderAt f z = ((3 * m : ℤ) : WithTop ℤ)) :
    ∃ h : ℂ → ℂ, MeromorphicOn h upperHalfPlane ∧
      (∀ z ∈ upperHalfPlane, meromorphicOrderAt h z ≠ ⊤) ∧
      (∀ z ∈ upperHalfPlane, 0 ≤ meromorphicOrderAt h z → AnalyticAt ℂ h z) ∧ IsCubeRootOn h f := by
  have hrect : ∀ n : ℕ, ∃ g : ℂ → ℂ, MeroOn g (eRect n) ∧
      ∀ w ∈ eRect n, (fun z => g z ^ 3) =ᶠ[nhdsWithin w {w}ᶜ] f := fun n => by
    have : (2 : ℝ) ≤ ↑(n + 2) := by exact_mod_cast le_add_left 2 n
    exact rect_cube hf hne hord (by linarith) (by positivity)
      (lt_trans (inv_lt1 (by linarith)) (by linarith))
  have hr_sub : ∀ {n w}, w ∈ eRect n → w ∈ UHP := fun hw =>
    lt_trans (by positivity) hw.2.2.1
  have hnorm : ∀ n : ℕ, ∃ g : ℂ → ℂ, MeroOn g (eRect n) ∧
      (∀ w ∈ eRect n, (fun z => g z ^ 3) =ᶠ[nhdsWithin w {w}ᶜ] f) ∧
      ∀ w ∈ eRect 0, g =ᶠ[nhdsWithin w {w}ᶜ] (hrect 0).choose := fun n => by
    have hs := exh_mono (Nat.zero_le n)
    obtain ⟨hgm, hgc⟩ := (hrect n).choose_spec; obtain ⟨h0m, h0c⟩ := (hrect 0).choose_spec
    obtain ⟨ζ, hζ3, hr⟩ := cube_ratio (open_rect _ _ _ _)
      (conv_rect _ _ _ _).isPreconnected (fun _ h => hf _ (hr_sub h))
      (fun _ h => hne _ (hr_sub h)) h0m (hgm.mono_set hs) h0c (fun _ h => hgc _ (hs h))
      (I_mem_exh 0)
    exact ⟨fun z => ζ * (hrect n).choose z, fun w hw => (MeromorphicAt.const ζ w).mul (hgm w hw),
      fun w hw => (hgc w hw).mono fun _ hz => by dsimp at hz ⊢; rw [mul_pow, hζ3, one_mul, hz],
      fun w hw => (hr w hw).symm⟩
  let gn := fun n => clMero (hnorm n).choose
  have hcmp : ∀ {m n}, m ≤ n → ∀ w ∈ eRect m, gn m w = gn n w := fun {m n} hmn w hw => by
    have hs := exh_mono hmn
    obtain ⟨hm1, hc1, h01⟩ := (hnorm m).choose_spec; obtain ⟨hm2, hc2, h02⟩ := (hnorm n).choose_spec
    obtain ⟨ζ, _, hr⟩ := cube_ratio (open_rect _ _ _ _)
      (conv_rect _ _ _ _).isPreconnected (fun _ h => hf _ (hr_sub h))
      (fun _ h => hne _ (hr_sub h)) hm1 (hm2.mono_set hs) hc1 (fun _ h => hc2 _ (hs h))
      (I_mem_exh m)
    obtain ⟨z, hfz, hcz, e1, e2, hrz⟩ := (((ord_neTop (hf _ I_mem_uhp)).mp (hne _ I_mem_uhp)).and
      ((hc2 _ (hs (I_mem_exh m))).and ((h01 _ (I_mem_exh 0)).and
      ((h02 _ (I_mem_exh 0)).and (hr _ (I_mem_exh m)))))).exists
    change (hnorm n).choose z ^ 3 = f z at hcz
    have hζ1 : ζ = 1 := mul_right_cancel₀ (b := (hnorm n).choose z) (fun e => hfz (by
      rw [← hcz, e]; norm_num))
      (by simpa [e1, e2] using hrz.symm)
    exact clean_congr (by simpa [hζ1] using hr w hw)
  let _ : DecidablePred (· ∈ UHP) := Classical.decPred _
  let h0 : ℂ → ℂ := fun z => if hz : z ∈ UHP then
    gn (mem_exhRect hz).choose z else 0
  have heq0 : ∀ n, ∀ w ∈ eRect n, h0 =ᶠ[nhdsWithin w {w}ᶜ] (hnorm n).choose := fun n w hw =>
    EventuallyEq.trans
      (ev_mono (nhdsW_le ((open_rect _ _ _ _).mem_nhds hw))
        fun z hz => by
          have hzu := hr_sub hz; dsimp only [h0]; rw [dif_pos hzu]
          exact (le_total (mem_exhRect hzu).choose n).elim
            (fun h => hcmp h z (mem_exhRect hzu).choose_spec)
            (fun h => (hcmp h z hz).symm))
      (clean_evEq (open_rect _ _ _ _) (hnorm n).choose_spec.1 hw)
  have hm0 : MeroOn h0 UHP := fun z hz =>
    let ⟨n, hn⟩ := mem_exhRect hz; ((hnorm n).choose_spec.1 z hn).congr (heq0 n z hn).symm
  let h := clMero h0
  have hhe : ∀ {z}, z ∈ UHP → h =ᶠ[nhdsWithin z {z}ᶜ] h0 := fun hz =>
    clean_evEq open_uhp hm0 hz
  have hhm : MeroOn h UHP := fun z hz => (hm0 z hz).congr (hhe hz).symm
  have hhc : IsCubeRootOn h f := fun z hz => let ⟨n, hn⟩ := mem_exhRect hz
    (((hhe hz).trans (heq0 n z hn)).fun_comp (· ^ 3)).trans ((hnorm n).choose_spec.2.1 z hn)
  refine ⟨h, hhm, fun z hz ht => hne z hz (by_contra fun hn => by
      obtain ⟨w, hfw, hcw, hhw⟩ := (((ord_neTop
        (hf z hz)).mp hn).and ((hhc z hz).and (ord_top.mp ht))).exists
      exact hfw (by simp [← hcw, hhw])), fun z hz hnn => ?_, hhc⟩
  obtain ⟨L, hL⟩ := (tendsto_nhds_iff_meromorphicOrderAt_nonneg (hm0 z hz)).mpr
    (by rwa [← ord_cgr (hhe hz)])
  exact Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    ((hhm z hz).eventually_analyticAt.mono fun _ => AnalyticAt.differentiableAt)
    (continuousWithinAt_compl_self.mp ((clean_lim hL ▸ hL).congr' (hhe hz).symm))
private lemma ord_cube {h f : ℂ → ℂ} {z : ℂ} (hh : MeroAt h z) (_hne : meromorphicOrderAt h z ≠ ⊤)
    (hcube : (fun w => h w ^ 3) =ᶠ[nhdsWithin z {z}ᶜ] f) :
    meromorphicOrderAt f z = (3 : ℕ) • meromorphicOrderAt h z :=
  (ord_cgr hcube).symm.trans (by
    rw [show (fun w => h w ^ 3) = h ^ 3 from rfl, meromorphicOrderAt_pow hh]
    cases meromorphicOrderAt h z with
    | top => rfl
    | coe m =>
      change ((3 : ℤ) : WithTop ℤ) * (m : WithTop ℤ) = (3 : ℕ) • (m : WithTop ℤ)
      rw [← coe_mul, ← coe_nsmul]; congr 1)
private lemma cusp_cube_lim {h f : ℂ → ℂ} (_hh_mero : MeroOn h UHP)
    (hh_an : ∀ z ∈ UHP, 0 ≤ meromorphicOrderAt h z → AnalAt ℂ h z)
    (_hf_ne : ∀ z ∈ UHP, meromorphicOrderAt f z ≠ ⊤) (hcube : IsCubeRootOn h f)
    (σ : SL2) {c : ℂ} (hc : c ≠ 0)
    (hlim : Tendsto (fun z => f (moebius σ z)) imTop (nhds c)) :
    ∃ d : ℂ, d ≠ 0 ∧ d ^ 3 = c ∧ Tendsto (fun z => h (moebius σ z)) imTop (nhds d) := by
  have hc0 : 0 < ‖c‖ := norm_pos.mpr hc
  have hh3 : ∀ ε > (0 : ℝ), ∃ B > (0 : ℝ), ∀ z : ℂ, B < z.im →
      AnalAt ℂ h (moebius σ z) ∧ ‖h (moebius σ z) ^ 3 - c‖ ≤ ε := fun ε hε => by
    obtain ⟨B0, hB0⟩ := eventually_atTop.mp
      (eventually_comap.mp (hlim.eventually (ball_mem_nhds c hε)))
    have hBp : 0 < max B0 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    refine ⟨max B0 1, hBp, fun z hz => ?_⟩
    have hw := mb_mem σ (hBp.trans hz)
    have hfw : ∀ᶠ u in nhdsWithin (moebius σ z) {moebius σ z}ᶜ, ‖h u ^ 3 - c‖ < ε := by
      filter_upwards [hcube _ hw, nhdsW_le (open_uhp.mem_nhds hw),
        nhdsW_le ((mb_an σ⁻¹ hw).continuousAt.eventually
        ((isOpen_lt cont_const continuous_im).mem_nhds
          (by rwa [← mb_mul _ _ (hBp.trans hz), inv_mul_cancel, mb_1])))]
        with u hcu hu huB
      change h u ^ 3 = f u at hcu
      rw [hcu, show f u = f (moebius σ (moebius σ⁻¹ u)) by
        rw [← mb_mul _ _ hu, mul_inv_cancel, mb_1]]
      simpa [d_norm] using hB0 _ ((le_max_left _ _).trans huB.le) _ rfl
    have ha := hh_an _ hw (not_lt.mp fun hlt => by
      obtain ⟨u, u1, u2⟩ := (hfw.and ((tendsto_norm_cobounded_atTop.comp
        (tendsto_cobounded_of_meromorphicOrderAt_neg hlt)).eventually
        (mem_atTop (‖c‖ + ε + 1)))).exists
      dsimp at u2; have : ‖h u‖ ^ 3 < ‖c‖ + ε := by
        rw [← norm_pow]; linarith [norm_sub_norm_le (h u ^ 3) c]
      nlinarith [sq_nonneg (‖h u‖ - 1)])
    exact ⟨ha, le_of_tendsto ((ha.continuousAt.pow 3).sub cAt_c).norm.continuousWithinAt
      (hfw.mono fun _ => le_of_lt)⟩
  have hh3l : Tendsto (fun z => h (moebius σ z) ^ 3) _ (nhds c) :=
    tendsto_nhds.mpr fun ε hε => let ⟨B, _, hB⟩ := hh3 (ε / 2) (half_pos hε)
      eventually_comap.mpr (eventually_atTop.mpr
        ⟨B + 1, fun r hr z hz => by
          change z.im = r at hz; rw [d_norm]; linarith [(hB z (by linarith)).2]⟩)
  obtain ⟨B, hB, hBd⟩ := hh3 (‖c‖ / 2) (half_pos hc0); let c0 := exp (log c / 3)
  have hc03 : c0 ^ 3 = c := by
    rw [← exp_nat_mul]; push_cast; rw [mul_dcan _ (by norm_num), exp_log hc]
  let g := fun z => c0 * exp (log (h (moebius σ z) ^ 3 / c) / 3)
  have hgl : Tendsto g imTop (nhds c0) := by
    simpa [g, log_one] using (continuous_exp.continuousAt.tendsto.comp
      (((clog_contAt (by simp : (1 : ℂ) ∈ slitPlane)).tendsto.comp
        (by simpa [div_self hc] using hh3l.div_const c)).div_const (3 : ℂ))).const_mul c0
  have hsl : ∀ {z : ℂ}, B < z.im → h (moebius σ z) ^ 3 / c ∈ slitPlane := fun {z} hz => by
    have hl : ‖h (moebius σ z) ^ 3 / c - 1‖ ≤ 1 / 2 := by
      rw [div_sub_one hc, norm_div]
      exact ((div_le_div_iff_of_pos_right hc0).mpr (hBd z hz).2).trans
        (by rw [div_right_comm, div_self hc0.ne'])
    exact Or.inl (by have := (abs_le.mp ((abs_re_le_norm _).trans hl)).1; simp at this; linarith)
  have hgn : ∀ z, g z ≠ 0 := fun _ => mul_ne_zero (exp_ne_zero _) (exp_ne_zero _)
  let r := fun w => h (moebius σ w) / g w
  have hrc : ContinuousOn r {z : ℂ | B < z.im} := fun z (hz : B < z.im) => by
    have hc' := (hBd z hz).1.continuousAt.comp (mb_an σ (hB.trans hz)).continuousAt
    exact (hc'.div (cAt_c.mul (continuous_exp.continuousAt.comp
      ((ContinuousAt.comp (g := log) (f := fun w => h (moebius σ w) ^ 3 / c)
        (clog_contAt (hsl hz)) ((hc'.pow 3).div_const c)).div_const 3)))
      (hgn z)).continuousWithinAt
  have hr3 : ∀ {z : ℂ}, B < z.im → r z ^ 3 = 1 := fun {z} hz => by
    have hnz := slitPlane_ne_zero (hsl hz)
    have hg3 : g z ^ 3 = h (moebius σ z) ^ 3 := by
      dsimp only [g]; rw [mul_pow, hc03, ← exp_nat_mul]; push_cast
      rw [mul_dcan _ (by norm_num), exp_log hnz, mul_dcan _ hc]
    rw [div_pow, hg3, div_self fun e => hnz (by simp [e])]
  set z0 : ℂ := ↑(B + 1) * I; have hz0 : B < z0.im := by simp [z0]
  have hopen : ∀ P : ℂ → Prop, (∀ {a b}, a ^ 3 = 1 → b ^ 3 = 1 → a = b → P a → P b) →
      IsOpen {z : ℂ | B < z.im ∧ P (r z)} := fun P hP => isOpen_iff.mpr fun z ⟨hz, hp⟩ => by
    obtain ⟨δ1, d1, h1⟩ := isOpen_iff.mp (isOpen_lt cont_const continuous_im) z hz
    obtain ⟨δ2, d2, h2⟩ := continuousWithinAt_iff.mp (hrc z hz) 1 one_pos
    exact ⟨min δ1 δ2, lt_min d1 d2, fun u hu =>
      let huB := h1 (ball_subset_ball (min_le_left _ _) hu)
      ⟨huB, hP (hr3 hz) (hr3 huB) (mu3_sep (hr3 huB) (hr3 hz)
        (by simpa [d_norm] using
          h2 huB (ball_subset_ball (min_le_right _ _) hu))).symm hp⟩⟩
  have hpc : IsPreconnected {z : ℂ | B < z.im} :=
    (show Convex ℝ {z : ℂ | B < z.im} from fun x hx y hy a b ha hb hab => by
      change B < (a • x + b • y).im
      simp only [add_im, real_smul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
      rcases ha.eq_or_lt with rfl | ha
      · simp only [zero_add] at hab; subst hab; simpa using hy
      · calc B = (a + b) * B := by rw [hab, one_mul]
          _ < a * x.im + b * y.im := by
            nlinarith [show B < x.im from hx, show B < y.im from hy]).isPreconnected
  have hreq : ∀ z : ℂ, B < z.im → h (moebius σ z) = r z0 * g z := fun z hz =>
    (div_eq_iff (hgn z)).mp (by_contra fun hne => by
      obtain ⟨_, _, ⟨_, e⟩, _, ne⟩ := hpc {u | B < u.im ∧ r u = r z0}
        {u | B < u.im ∧ r u ≠ r z0}
        (hopen (· = r z0) fun _ _ e h => e ▸ h)
        (hopen (· ≠ r z0) fun _ _ e h => e ▸ h)
        (fun u hu => (em (r u = r z0)).imp (fun h => ⟨hu, h⟩) (fun h => ⟨hu, h⟩))
        ⟨z0, hz0, hz0, rfl⟩ ⟨z, hz, hz, hne⟩
      exact ne e)
  exact ⟨r z0 * c0, mul_ne_zero (fun e => by have := hr3 hz0; norm_num [e] at this)
    (exp_ne_zero _), by rw [mul_pow, hr3 hz0, hc03, one_mul],
    (hgl.const_mul _).congr' (eventually_comap.mpr (eventually_atTop.mpr ⟨B + 1, fun r hr z hz =>
        (hreq z (by change z.im = r at hz; linarith)).symm⟩))⟩

/-- Unramified normal index-1 or index-3 monodromy theorem for cube roots on `ℍ`. -/
theorem exists_unramified_normal_cubeRoot_subgroup
    {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)}
    (hneg : (-1 : Matrix.SpecialLinearGroup (Fin 2) ℤ) ∈ Γ)
    (hno_tr0 : ∀ γ ∈ Γ, γ 0 0 + γ 1 1 ≠ 0)
    {f : ℂ → ℂ}
    (hmod : IsModularFunctionFor Γ f)
    (hcusp : HasNoCuspZerosOrPoles f)
    (hdiv : HasTripleDegreeZeroDivisor Γ f) :
    ∃ (H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)) (h : ℂ → ℂ), IsCubeRootOn h f ∧
      IsUnramifiedSubgroup Γ H ∧ (H.subgroupOf Γ).Normal ∧ (H = Γ ∨ H.relIndex Γ = 3) ∧
      IsModularFunctionFor H h ∧ HasNoCuspZerosOrPoles h ∧
      ∀ (Γ' : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)) (h' : ℂ → ℂ),
        IsModularFunctionFor Γ' h' → IsCubeRootOn h' f → Γ' ⊓ Γ ≤ H := by
  obtain ⟨hf_m, hf_ne, hf_inv, _⟩ := hmod; obtain ⟨D, _, hD⟩ := hdiv
  obtain ⟨h0, hh₀_m, hh₀_ne, hh₀_an, hcube0⟩ := exists_meromorphic_cubeRoot hf_m hf_ne
    fun z hz => ⟨ramificationIndex Γ z * D (Quot.mk _ ⟨z, hz⟩), by
      simpa [mul_assoc] using hD ⟨z, hz⟩⟩
  let h := clMero h0
  have hcl : ∀ z ∈ UHP, h =ᶠ[nhdsWithin z {z}ᶜ] h0 := fun z hz => clean_evEq open_uhp hh₀_m hz
  have hh_m : MeroOn h UHP := fun z hz => (hh₀_m z hz).congr (hcl z hz).symm
  have hh_ne : ∀ z ∈ UHP, meromorphicOrderAt h z ≠ ⊤ :=
    fun z hz => (ord_cgr (hcl z hz)).symm ▸ hh₀_ne z hz
  have hh_an : ∀ z ∈ UHP, 0 ≤ meromorphicOrderAt h z → AnalAt ℂ h z := fun z hz ho => by
    have ha := hh₀_an z hz ((ord_cgr (hcl z hz)) ▸ ho)
    exact ha.congr ((ev_nhdsW.mp (hcl z hz)).mono fun w hw =>
      if e : w = z then e ▸ (clean_lim ha.continuousAt.continuousWithinAt).symm
      else (hw e).symm)
  have hcube : IsCubeRootOn h f :=
    fun z hz => (hcl z hz).mp ((hcube0 z hz).mono fun w (c : h0 w ^ 3 = f w) (e : h w = h0 w) =>
      show h w ^ 3 = f w by rwa [e])
  have hh_cusp : HasNoCuspZerosOrPoles h := fun σ =>
    let ⟨c, hc, hl⟩ := hcusp σ
    let ⟨d, hd, _, hdl⟩ := cusp_cube_lim hh_m hh_an hf_ne hcube σ hc hl; ⟨d, hd, hdl⟩
  have hI := I_mem_uhp
  have hmult : ∀ γ : Γ, ∃ ζ : ℂ, ζ ^ 3 = 1 ∧ ∀ z ∈ UHP,
      (fun w => h (moebius γ.1 w)) =ᶠ[nhdsWithin z {z}ᶜ] fun w => ζ * h w := fun γ =>
    cube_ratio open_uhp pconn_uhp hf_m hf_ne
      (fun z hz => (hh_m _ (mb_mem γ.1 hz)).comp_analyticAt (mb_an γ.1 hz))
      hh_m (fun z hz => EventuallyEq.trans ((mb_nhd γ.1 hz).eventually
        (hcube _ (mb_mem γ.1 hz))) (hf_inv γ.1 γ.2 z hz)) hcube hI
  have hunq : ∀ {a b : ℂ}, (∀ᶠ w in nhdsWithin I {I}ᶜ, a * h w = b * h w) → a = b :=
    fun hev => let ⟨_, hw, e⟩ := (((ord_neTop
      (hh_m _ hI)).mp (hh_ne _ hI)).and hev).exists; mul_right_cancel₀ hw e
  let χv (γ : Γ) := (hmult γ).choose
  have hχ3 : ∀ γ, χv γ ^ 3 = 1 := fun γ => (hmult γ).choose_spec.1
  have hχe : ∀ (γ : Γ) z, z ∈ UHP →
      (fun w => h (moebius γ.1 w)) =ᶠ[nhdsWithin z {z}ᶜ] fun w => χv γ * h w :=
    fun γ => (hmult γ).choose_spec.2
  let χ : Γ →* ℂˣ :=
    { toFun := fun γ => Units.mk0 (χv γ) fun e => by have := hχ3 γ; norm_num [e] at this
      map_one' := u_ext (hunq ((hχe 1 _ hI).mono fun w hw => by simpa [mb_1] using hw.symm))
      map_mul' := fun a b => u_ext (hunq (by
        filter_upwards [hχe (a * b) _ hI, (mb_nhd b.1 hI).eventually
          (hχe a _ (mb_mem b.1 hI)), hχe b _ hI, nhdsW_le (open_uhp.mem_nhds hI)] with w e1 e2 e3 hu
        change χv (a * b) * h w = (χv a * χv b) * h w
        exact e1.symm.trans (by
          rw [Submonoid.coe_mul, mb_mul _ _ hu]; exact e2.trans (by
          rw [show h (moebius b.1 w) = χv b * h w from e3, mul_assoc])))) }
  let H := χ.ker.map Γ.subtype
  have hH_le : H ≤ Γ := by rintro _ ⟨γ, _, rfl⟩; exact γ.2
  have hH_sub : H.subgroupOf Γ = χ.ker := by ext; simp [H, mem_subgroupOf]
  have hmem : ∀ γ (hγ : γ ∈ Γ), γ ∈ H ↔ χv ⟨γ, hγ⟩ = 1 := fun γ hγ =>
    ⟨fun ⟨x, hx, e⟩ => by
      have : x = ⟨γ, hγ⟩ := sub_ext e; subst this; exact congrArg Units.val hx,
     fun e => ⟨⟨γ, hγ⟩, u_ext e, rfl⟩⟩
  have hneg_H : (-1 : SL2) ∈ H := (hmem _ hneg).mpr
    (hunq ((hχe ⟨-1, hneg⟩ _ hI).mono fun w (hw : h (moebius (-1) w) = χv ⟨-1, hneg⟩ * h w) => by
      rw [mb_neg, mb_1] at hw; simpa using hw.symm))
  have hpar_pos : ∀ δ (hδ : δ ∈ Γ) σ (k : ℤ), δ = σ * T ^ k * σ⁻¹ → δ ∈ H :=
    fun δ hδ σ k hc => (hmem δ hδ).mpr <| by
      obtain ⟨d, hd, hdl⟩ := hh_cusp σ
      obtain ⟨B, hB⟩ := eventually_atTop.mp
        (eventually_comap.mp (hdl.eventually (eventually_ne_nhds hd)))
      obtain ⟨N, hN⟩ := exists_nat_gt (max B 1)
      have hseq : ∀ c : ℂ, c.im = 0 → Tendsto
          (fun n : ℕ => h (moebius σ (((n : ℂ) + 1) * I + c))) atTop (nhds d) :=
        fun c hci => hdl.comp (tendsto_comap_iff.mpr (by
          rw [show (Complex.im ∘ fun n : ℕ => ((n : ℂ) + 1) * I + c) =
            fun n : ℕ => (n : ℝ) + 1 by ext; simp [hci]]
          exact tendsto_natCast_atTop_atTop.atTop_add lim_const))
      have hog : ∀ z : ℂ, max B 1 ≤ z.im → AnalAt ℂ h (moebius σ z) := fun z hz =>
        have hu := mb_mem σ (one_pos.trans_le ((le_max_right B 1).trans hz))
        hh_an _ hu (not_lt.mp fun hl => hB _ ((le_max_left B 1).trans hz) z rfl
          (clean_neg (hh₀_m _ hu) ((ord_cgr (hcl _ hu)) ▸ hl)))
      refine mul_right_cancel₀ hd ((lim_uniq (((hseq 0 (by simp)).const_mul _).congr'
        (eventually_atTop.mpr ⟨N, fun n hn => ?_⟩)) (hseq k (by simp))).trans (one_mul d).symm)
      have hnr : max B 1 ≤ (n : ℝ) + 1 := by linarith [show (N : ℝ) ≤ n from cast_le.mpr hn]
      set zn : ℂ := ((n : ℂ) + 1) * I
      have hzn : zn ∈ UHP := by change 0 < zn.im; simp [zn]; linarith [le_max_right B 1]
      have hδw : moebius δ (moebius σ zn) = moebius σ (zn + k) := by
        rw [hc, ← mb_mul _ σ hzn, mul_assoc, inv_mul_cancel, mul_one, mb_mul σ _ hzn, mb_Tz]
      change χv ⟨δ, hδ⟩ * h (moebius σ (zn + 0)) = h (moebius σ (zn + k)); rw [add_zero, ← hδw]
      have hl : Tendsto (fun w => h (moebius δ w))
          (nhdsWithin (moebius σ zn) {moebius σ zn}ᶜ) (nhds (χv ⟨δ, hδ⟩ * h (moebius σ zn))) :=
        ((cAt_c.mul (hog zn (by simpa [zn]
          using hnr)).continuousAt).continuousWithinAt.tendsto).congr'
          (hχe ⟨δ, hδ⟩ _ (mb_mem σ hzn)).symm
      have hr : Tendsto (fun w => h (moebius δ w))
          (nhdsWithin (moebius σ zn) {moebius σ zn}ᶜ) (nhds (h (moebius δ (moebius σ zn)))) :=
        (ContinuousAt.comp (g := h)
          (by rw [hδw]; exact (hog (zn + k) (by simpa [zn] using hnr)).continuousAt)
          (mb_an δ (mb_mem σ hzn)).continuousAt).continuousWithinAt.tendsto
      exact lim_uniq hl hr
  have hell1 : ∀ δ ∈ Γ, δ 0 0 + δ 1 1 = -1 → δ ∈ H := fun δ hδ htr => (hmem δ hδ).mpr <| by
    obtain ⟨z0, hz0, hfix⟩ := ell_fixedPt (Or.inr (Or.inr htr))
    set m := D (Quot.mk (SameOrbit Γ) ⟨z0, hz0⟩)
    have hoh : meromorphicOrderAt h z0 = ((3 * m : ℤ) : WithTop ℤ) := by
      have h3 : (3 : ℕ) • meromorphicOrderAt h z0 = ((3 * 3 * m : ℤ) : WithTop ℤ) :=
        (ord_cube (hh_m z0 hz0) (hh_ne z0 hz0) (hcube z0 hz0)).symm.trans (by
          have hd0 : meromorphicOrderAt f z0 =
            ((3 * (ramificationIndex Γ z0 : ℤ) * m : ℤ) : WithTop ℤ) :=
            hD ⟨z0, hz0⟩
          rwa [ramIdx_three hneg hδ htr hz0 hfix] at hd0)
      cases ho : meromorphicOrderAt h z0; · exact (hh_ne z0 hz0 ho).elim
      rename_i k; rw [ho, ← coe_nsmul, nsmul_eq_mul] at h3
      have : 3 * k = 3 * 3 * m := coe_injective h3; exact_mod_cast (show k = 3 * m by omega)
    obtain ⟨u, hua, hun, hhu⟩ := (ord_int (hh_m z0 hz0)).mp hoh
    obtain ⟨hωn, hq⟩ := stab_aut_fac hz0 hfix; rw [htr] at hq; set ω := (δ 1 0 : ℂ) * z0 + δ 1 1
    have hω3 : ω ^ 3 = 1 := by push_cast at hq; linear_combination (ω - 1) * hq
    have hder : HasDerivAt (moebius δ) ω z0 := (mul_left_cancel₀ (pow_ne_zero 2 hωn) (by
        rw [mul_inv_cancel₀ (pow_ne_zero 2 hωn), ← pow_succ, hω3]) : (ω ^ 2)⁻¹ = ω) ▸
        hasDeriv_moeb δ hz0
    have hsl : Tendsto (fun w => ((moebius δ w - z0) / (w - z0)) ^ (3 * m))
        (nhdsWithin z0 {z0}ᶜ) (nhds 1) := by
      rw [← show ω ^ (3 * m) = 1 by rw [zpow_mul, show ω ^ (3 : ℤ) = ω ^ 3 from rfl, hω3, one_zpow]]
      exact ((hasDerivAt_iff_tendsto_slope.mp hder).congr
        fun w => by simp [slope_def_field, hfix]).zpow₀ _ (Or.inl hωn)
    have hul : Tendsto (fun w => u (moebius δ w) / u w) (nhdsWithin z0 {z0}ᶜ) (nhds 1) := by
      rw [← div_self hun]
      have hua' : ContinuousAt u (moebius δ z0) := by rw [hfix]; exact hua.continuousAt
      have hc0 : ContinuousWithinAt (u ∘ moebius δ) {z0}ᶜ z0 :=
        (hua'.comp (mb_an δ hz0).continuousAt).continuousWithinAt
      have hu1 : Tendsto (fun w => u (moebius δ w)) (nhdsWithin z0 {z0}ᶜ) (nhds (u z0)) :=
        by simpa only [Function.comp_def, hfix] using hc0.tendsto
      simpa only [Pi.div_def, div_self hun] using
        hu1.div hua.continuousAt.continuousWithinAt.tendsto hun
    refine (lim_uniq (by simpa using hsl.mul hul) (lim_const.congr' ?_)).symm
    filter_upwards [self_mem_nhdsWithin, hhu,
      (mb_nhd δ hz0).eventually (show ∀ᶠ y in nhdsWithin (moebius δ z0) {moebius δ z0}ᶜ,
        h y = (y - z0) ^ (3 * m) * u y by rw [hfix]; exact hhu),
      hχe ⟨δ, hδ⟩ z0 hz0, nhdsW_le (hua.continuousAt.eventually_ne hun)]
      with w hwn e1 e2 eχ huw
    have hhw : h w ≠ 0 := e1.symm ▸ mul_ne_zero (zpow_ne_zero _ (sub_ne_zero.mpr hwn)) huw
    rw [div_zpow, div_mul_div_comm, ← e2, ← e1, eχ, mul_div_cancel_right₀ _ hhw]
  have hidx : H = Γ ∨ H.relIndex Γ = 3 := by
    by_cases hall : ∀ γ : Γ, χv γ = 1
    · exact Or.inl (le_antisymm hH_le fun γ hγ => (hmem γ hγ).mpr (hall ⟨γ, hγ⟩))
    · obtain ⟨g, hg⟩ := not_forall.mp hall
      have hcyc : χv g ^ 2 + χv g + 1 = 0 := (mul_eq_zero.mp
        (show (χv g - 1) * _ = 0 by linear_combination hχ3 g)).resolve_left (sub_ne_zero.mpr hg)
      have hset : (χ.range : Set ℂˣ) = ({1, χ g, χ g ^ 2} : Finset ℂˣ) := Set.ext fun u =>
        ⟨fun ⟨γ, e⟩ => by
          rcases prim_mu3_eq hcyc (hχ3 γ) with h | h | h <;> rw [← e] <;>
            simp only [coe_insert, coe_singleton, mem_insert_iff, mem_singleton_iff]
          exacts [Or.inl (u_ext h), Or.inr (Or.inl (u_ext h)),
            Or.inr (Or.inr (u_ext (by rwa [val_pow])))],
         fun hx => by
            simp only [mem_coe, mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl
            exacts [⟨1, map_one χ⟩, ⟨g, rfl⟩, ⟨g ^ 2, map_pow χ g 2⟩]⟩
      have h1 : (1 : ℂˣ) ≠ χ g := fun e => hg (congrArg Units.val e.symm)
      have h2 : (1 : ℂˣ) ≠ χ g ^ 2 := fun e => h1 (by
        have : χ g ^ 3 = 1 := u_ext (by rw [val_pow]; exact hχ3 g)
        exact ((mul_one (χ g)).symm.trans ((congrArg (χ g * ·) e).trans
          ((pow_succ' (χ g) 2).symm.trans this))).symm)
      refine Or.inr (by
        rw [relIndex, hH_sub, index_ker]; change Nat.card (χ.range : Set ℂˣ) = 3
        rw [hset, card_coe_set_eq, ncard_coe_finset, card_insert_of_notMem (by simp [h1, h2]),
          card_insert_of_notMem (by
            simp only [mem_singleton]; exact fun e => h1 (mul_left_cancel (by
            rw [mul_one, ← sq, ← e]))),
          card_singleton])
  refine ⟨H, h, hcube, ⟨hH_le, hneg_H, fun γ hγ hp => by
      obtain ⟨σ, k, _, c | c⟩ := par_conj_T hp
      exacts [hpar_pos γ hγ σ k c, by simpa using H.mul_mem hneg_H (hpar_pos (-γ)
        (by simpa using Γ.mul_mem hneg hγ) σ k (by simpa using congrArg Neg.neg c))],
    fun γ hγ he => he.elim (fun h0 => (hno_tr0 γ hγ h0).elim) fun h => h.elim
      (fun h1 => by simpa using H.mul_mem hneg_H (hell1 (-γ) (by simpa using Γ.mul_mem hneg hγ)
        (by change -γ 0 0 + -γ 1 1 = -1; omega))) (hell1 γ hγ)⟩,
    hH_sub ▸ χ.normal_ker, hidx,
    ⟨hh_m, hh_ne, fun γ hγ z hz => by
      simpa [(hmem γ (hH_le hγ)).mp hγ] using hχe ⟨γ, hH_le hγ⟩ z hz,
     fun σ => by
       obtain ⟨d, _, hdl⟩ := hh_cusp σ
       obtain ⟨B, hB⟩ := eventually_atTop.mp
         (eventually_comap.mp (hdl.eventually (ball_mem_nhds d zero_lt_one)))
       obtain ⟨m, hm⟩ := exists_nat_gt (‖d‖ + 1); refine ⟨max B 1, m, fun z hz => ?_⟩
       have : ‖h (moebius σ z) - d‖ < 1 := by
         simpa [d_norm] using hB _ ((le_max_left _ _).trans hz) z rfl
       have : (m : ℝ) ≤ 2 * pi * m * z.im := by
         nlinarith [mul_le_R (show (1 : ℝ) ≤ 2 * pi * z.im by
           nlinarith [two_le_pi, (le_max_right B 1).trans hz]) m.cast_nonneg]
       linarith [norm_sub_norm_le (h (moebius σ z)) d, add_one_le_exp (2 * pi * m * z.im)]⟩,
    hh_cusp, fun Γ' h' hm' hc' γ ⟨hγ', hγ⟩ => (hmem γ hγ).mpr <| by
      obtain ⟨ζ, hζ3, hr⟩ := cube_ratio open_uhp pconn_uhp hf_m hf_ne hm'.1 hh_m hc' hcube hI
      have hζ0 : ζ ≠ 0 := fun e => by norm_num [e] at hζ3
      refine hunq ?_
      filter_upwards [hm'.2.2.1 γ hγ' _ hI, (mb_nhd γ hI).eventually
        (hr _ (mb_mem γ hI)), hr _ hI, hχe ⟨γ, hγ⟩ _ hI] with w e1 e2 e3 e4
      exact mul_left_cancel₀ hζ0 (by
        have e4' : h (moebius γ w) = χv ⟨γ, hγ⟩ * h w := e4
        have e2' : h' (moebius γ w) = ζ * h (moebius γ w) := e2
        calc ζ * (χv ⟨γ, hγ⟩ * h w) = ζ * h (moebius γ w) := by rw [e4']
          _ = h' w := e2'.symm.trans e1
          _ = ζ * (1 * h w) := by rw [one_mul]; exact e3)⟩
private lemma no_trace_zero_G0 (k : ℕ) :
    ∀ γ ∈ Gamma0 (3 * k), γ 0 0 + γ 1 1 ≠ 0 := fun γ hγ htr => by
  have ⟨q, hq⟩ : (3 : ℤ) ∣ γ 1 0 := dvd_trans ⟨k, by push_cast; ring⟩
    ((zm_dvd _ _).mp (Gamma0_mem.mp hγ))
  have hd := det_eq γ; rw [show γ 1 1 = -γ 0 0 by omega, hq] at hd
  set a := γ 0 0 / 3; set r := γ 0 0 % 3
  have ha : γ 0 0 = 3 * a + r := (mul_ediv_add_emod _ 3).symm
  have hr : r = 0 ∨ r = 1 ∨ r = 2 := by
    have := emod_nonneg (γ 0 0) (by omega : (3 : ℤ) ≠ 0)
    have := emod_lt_of_pos (γ 0 0) (by omega : (0 : ℤ) < 3); omega
  have hdv : (3 : ℤ) ∣ -(r ^ 2) - 1 :=
    ⟨a * (3 * a + 2 * r) + γ 0 1 * q, by rw [ha] at hd; linear_combination hd⟩
  rcases hr with e | e | e <;> (rw [e] at hdv; norm_num at hdv)
private lemma neg1_G0 (M : ℕ) : (-1 : SL2) ∈ Gamma0 M := by rw [Gamma0_mem]; simp
private lemma isCong_inter {M : ℕ} (hM : M ≠ 0)
    {Γ H : Subgroup SL2}
    (hΓ : IsCongruenceSubgroup Γ)
    (hle : Γ ⊓ Gamma0 M ≤ H) : IsCongruenceSubgroup H :=
  let ⟨N, hN, hNΓ⟩ := hΓ
  ⟨Nat.lcm N M, lcm_ne_zero hN hM, fun γ hγ => by
    rw [Gamma_mem] at hγ
    have f0 : ∀ {K} (hd : K ∣ Nat.lcm N M) {x : ℤ},
      (x : ZMod (Nat.lcm N M)) = 0 → (x : ZMod K) = 0 :=
      fun {K} hd {x} hx => (zm_dvd x K).mpr (dvd_trans (nc_dvd hd) ((zm_dvd _ _).mp hx))
    have dN := Nat.dvd_lcm_left N M
    have f1 : ∀ {x : ℤ}, (x : ZMod (Nat.lcm N M)) = 1 → (x : ZMod N) = 1 :=
      fun hx => sub_eq_zero.mp (by simpa using f0 dN (x := _ - 1) (by push_cast; simp [hx]))
    exact hle ⟨hNΓ (Gamma_mem.mpr ⟨f1 hγ.1, f0 dN hγ.2.1, f0 dN hγ.2.2.1, f1 hγ.2.2.2⟩),
      f0 (Nat.dvd_lcm_right N M) hγ.2.2.1⟩⟩
private def mMod (d : ℕ) (γ : SL2) (a b c e : ℤ) : Prop :=
  (d : ℤ) ∣ γ 0 0 - a ∧ (d : ℤ) ∣ γ 0 1 - b ∧ (d : ℤ) ∣ γ 1 0 - c ∧ (d : ℤ) ∣ γ 1 1 - e
private lemma slMatEqMod_refl (d : ℕ) (γ : SL2) :
    mMod d γ (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1) := by simp [mMod]
private lemma m_one (d : ℕ) : mMod d 1 1 0 0 1 := by simp [mMod]
private lemma m_cgr {d : ℕ} {γ : SL2}
    {a1 b1 c1 e1 a2 b2 c2 e2 : ℤ} (h : mMod d γ a1 b1 c1 e1)
    (ha : (d : ℤ) ∣ a1 - a2) (hb : (d : ℤ) ∣ b1 - b2)
    (hc : (d : ℤ) ∣ c1 - c2) (he : (d : ℤ) ∣ e1 - e2) : mMod d γ a2 b2 c2 e2 :=
  ⟨by simpa using dvd_add h.1 ha, by simpa using dvd_add h.2.1 hb,
   by simpa using dvd_add h.2.2.1 hc, by simpa using dvd_add h.2.2.2 he⟩
private lemma m_dvd {d1 d2 : ℕ} (hd : d1 ∣ d2)
    {γ : SL2} {a b c e : ℤ}
    (h : mMod d2 γ a b c e) : mMod d1 γ a b c e :=
  have d := nc_dvd hd
  ⟨d.trans h.1, d.trans h.2.1, d.trans h.2.2.1, d.trans h.2.2.2⟩
private lemma m_mul {d : ℕ} {γ1 γ2 : SL2}
    {a1 b1 c1 e1 a2 b2 c2 e2 : ℤ} (h1 : mMod d γ1 a1 b1 c1 e1)
    (h2 : mMod d γ2 a2 b2 c2 e2) : mMod d (γ1 * γ2)
      (a1 * a2 + b1 * c2) (a1 * b2 + b1 * e2) (c1 * a2 + e1 * c2) (c1 * b2 + e1 * e2) := by
  have f : ∀ {x y z w u v p q : ℤ}, (d : ℤ) ∣ x - u → (d : ℤ) ∣ y - v → (d : ℤ) ∣ z - p →
      (d : ℤ) ∣ w - q → (d : ℤ) ∣ x * z + y * w - (u * p + v * q) :=
    fun {x y z w u v p q} a b c e => by
      rw [show x * z + y * w - (u * p + v * q) =
        (x - u) * z + u * (z - p) + ((y - v) * w + v * (w - q)) by ring]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_left a _) (dvd_mul_of_dvd_right c _))
        (dvd_add (dvd_mul_of_dvd_left b _) (dvd_mul_of_dvd_right e _))
  have hm : ∀ i j, (γ1 * γ2) i j = γ1 i 0 * γ2 0 j + γ1 i 1 * γ2 1 j :=
    fun _ _ => by simp [mul_apply, sum_univ_two]
  exact ⟨hm 0 0 ▸ f h1.1 h1.2.1 h2.1 h2.2.2.1, hm 0 1 ▸ f h1.1 h1.2.1 h2.2.1 h2.2.2.2,
    hm 1 0 ▸ f h1.2.2.1 h1.2.2.2 h2.1 h2.2.2.1, hm 1 1 ▸ f h1.2.2.1 h1.2.2.2 h2.2.1 h2.2.2.2⟩
private lemma m_inv {d : ℕ} {γ : SL2}
    {a b c e : ℤ} (h : mMod d γ a b c e) : mMod d γ⁻¹ e (-b) (-c) a := by
  have hi := (SL2_coe_inv γ).trans (adjugate_fin_two γ.1)
  have e00 : γ⁻¹ 0 0 = γ 1 1 := mat_at hi 0 0; have e01 : γ⁻¹ 0 1 = -γ 0 1 := mat_at hi 0 1
  have e10 : γ⁻¹ 1 0 = -γ 1 0 := mat_at hi 1 0; have e11 : γ⁻¹ 1 1 = γ 0 0 := mat_at hi 1 1
  exact ⟨e00 ▸ h.2.2.2,
    let ⟨q, hq⟩ := h.2.1; ⟨-q, by rw [e01]; linear_combination -hq⟩,
    let ⟨q, hq⟩ := h.2.2.1; ⟨-q, by rw [e10]; linear_combination -hq⟩, e11 ▸ h.1⟩
private lemma m_upz {d : ℕ} {U : SL2} (hU : mMod d U 1 1 0 1) (k : ℤ) : mMod d (U ^ k) 1 k 0 1 := by
  have hn : ∀ n : ℕ, mMod d (U ^ n) 1 n 0 1 := fun n => by
    induction n with
    | zero => simpa using m_one d
    | succ n ih =>
      exact pow_succ U n ▸ m_cgr (m_mul ih hU)
        (by simp) ⟨0, by push_cast; ring⟩ (by simp) (by simp)
  rcases k with n | n; · simpa using hn n
  exact zpow_negSucc U n ▸ m_cgr (m_inv (hn (n + 1)))
    (by simp) (by change _ ∣ _ - -((n + 1 : ℕ) : ℤ); simp) (by simp) (by simp)
private lemma m_loz {d : ℕ} {V : SL2}
    {m : ℤ} (hV : mMod d V 1 0 m 1) (k : ℤ) : mMod d (V ^ k) 1 0 (m * k) 1 := by
  have hn : ∀ n : ℕ, mMod d (V ^ n) 1 0 (m * n) 1 := fun n => by
    induction n with
    | zero => simpa using m_one d
    | succ n ih =>
      exact pow_succ V n ▸ m_cgr (m_mul ih hV)
        (by simp) (by simp) ⟨0, by push_cast; ring⟩ (by simp)
  rcases k with n | n; · simpa using hn n
  exact zpow_negSucc V n ▸ m_cgr (m_inv (hn (n + 1)))
    (by simp) (by simp) ⟨0, by change _ - m * -((n + 1 : ℕ) : ℤ) = _; ring⟩ (by simp)
private lemma m_Gam {d : ℕ} {δ γ : SL2}
    (h : mMod d δ (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1)) : δ⁻¹ * γ ∈ Gamma d := by
  have hd := det_eq γ
  have h1 : mMod d (δ⁻¹ * γ) 1 0 0 1 := m_cgr
    (m_mul (m_inv h) (slMatEqMod_refl d γ))
    ⟨0, by linear_combination hd⟩ ⟨0, by ring⟩ ⟨0, by ring⟩ ⟨0, by linear_combination hd⟩
  have f1 : ∀ {x : ℤ}, (d : ℤ) ∣ x - 1 → (x : ZMod d) = 1 := fun {x} hx =>
    sub_eq_zero.mp (by simpa using (zm_dvd (x - 1) d).mpr hx)
  have f0 : ∀ {x : ℤ}, (d : ℤ) ∣ x - 0 → (x : ZMod d) = 0 := fun {x} hx =>
    (zm_dvd x d).mpr (by simpa using hx)
  exact Gamma_mem.mpr ⟨f1 h1.1, f0 h1.2.1, f0 h1.2.2.1, f1 h1.2.2.2⟩
private lemma int_inv_mod {a : ℤ} {d : ℕ} (h : IsCoprime a d) : ∃ r, (d : ℤ) ∣ a * r - 1 :=
  let ⟨r, s, e⟩ := h; ⟨r, -s, by linarith⟩
private lemma coprime_1_add {ℓ e : ℕ} (k : ℤ) : IsCoprime (1 + ℓ * k) ((ℓ ^ e : ℕ) : ℤ) := by
  simpa using IsCoprime.pow_right (n := e) (⟨1, -k, by ring⟩ : IsCoprime (1 + (ℓ : ℤ) * k) ℓ)
private lemma coprime_not_dvd {ℓ e : ℕ} (hℓ : ℓ.Prime) {a : ℤ} (ha : ¬(ℓ : ℤ) ∣ a) :
    IsCoprime a ((ℓ ^ e : ℕ) : ℤ) := by
  have hc : IsCoprime a (ℓ : ℤ) := isCoprime_iff_gcd_eq_one.mpr
    (hℓ.coprime_iff_not_dvd.mpr fun h => ha (Int.natCast_dvd.mpr (by simpa using h))).symm
  simpa using hc.pow_right (n := e)
private lemma wh_diag {ℓ e : ℕ} {U V : SL2}
    (hU : mMod (ℓ ^ e) U 1 1 0 1) (hV : mMod (ℓ ^ e) V 1 0 ℓ 1) (k r : ℤ)
    (hr : ((ℓ ^ e : ℕ) : ℤ) ∣ (1 + ℓ * k) * r - 1) :
    mMod (ℓ ^ e) (U ^ k * V * U ^ (-k * r) * V ^ (-(1 + ℓ * k))) (1 + ℓ * k) 0 0 r := by
  obtain ⟨q, hq⟩ := hr; set a : ℤ := 1 + ℓ * k; set s := -k * r; rw [mul_assoc (U ^ k * V)]
  have hq' : (1 + (ℓ : ℤ) * k) * r - 1 = (ℓ : ℤ) ^ e * q := by push_cast at hq; exact hq
  have c1 : mMod (ℓ ^ e) (U ^ k * V) a k ℓ 1 := m_cgr (m_mul (m_upz hU k) hV)
      ⟨0, by dsimp only [a]; ring⟩ (by simp) (by simp) (by simp)
  have c2 : mMod (ℓ ^ e) (U ^ s * V ^ (-a)) (1 - ℓ * a * s) s (-(ℓ * a)) 1 :=
    m_cgr (m_mul (m_upz hU s) (m_loz hV (-a)))
      ⟨0, by ring⟩ (by simp) ⟨0, by ring⟩ (by simp)
  exact m_cgr (m_mul c1 c2)
    ⟨ℓ * a * k * q, by
      dsimp only [a, s]; push_cast; linear_combination (ℓ : ℤ) * (1 + (ℓ : ℤ) * k) * k * hq'⟩
    ⟨-k * q, by dsimp only [a, s]; push_cast; linear_combination -k * hq'⟩
    ⟨ℓ * (ℓ * k * q), by dsimp only [a, s]; push_cast; linear_combination (ℓ : ℤ) ^ 2 * k * hq'⟩
    ⟨-q, by dsimp only [a, s]; push_cast; linear_combination -hq'⟩
private lemma wh_dvd {M ℓ e : ℕ} (_hℓ : ℓ.Prime)
    {P : Subgroup SL2} {U V : SL2}
    (hUP : U ∈ P) (hVP : V ∈ P) (hU : mMod (ℓ ^ e) U 1 1 0 1)
    (hV : mMod (ℓ ^ e) V 1 0 ℓ 1) (hℓM : ℓ ∣ M)
    {γ : SL2} (hγ : γ ∈ Gamma1 M) :
    ∃ δ ∈ P, mMod (ℓ ^ e) δ (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1) := by
  rw [Gamma1_mem] at hγ; have hm := nc_dvd hℓM
  obtain ⟨c0, hc0⟩ := hm.trans ((zm_dvd _ M).mp hγ.2.2)
  obtain ⟨k, hk⟩ := hm.trans ((zm_dvd (γ 0 0 - 1) M).mp (by push_cast; simp [hγ.1]))
  have ha : γ 0 0 = 1 + ℓ * k := by linarith
  obtain ⟨r, q, hq⟩ := int_inv_mod (coprime_1_add (ℓ := ℓ) (e := e) k)
  refine ⟨_, P.mul_mem (P.mul_mem (P.zpow_mem hVP (c0 * r))
      (P.mul_mem (P.mul_mem (P.mul_mem (P.zpow_mem hUP _) hVP) (P.zpow_mem hUP _)) (P.zpow_mem hVP
        _)))
    (P.zpow_mem hUP (γ 0 1 * r)), m_cgr (m_mul (m_mul (m_loz hV _) (ha ▸ wh_diag hU hV k r ⟨q, hq⟩))
      (m_upz hU _)) (by simp)
    ⟨γ 0 1 * q, by rw [← ha] at hq; linear_combination γ 0 1 * hq⟩
    ⟨ℓ * c0 * q, by rw [← ha] at hq; rw [hc0]; linear_combination (ℓ : ℤ) * c0 * hq⟩
    ⟨(ℓ * c0 * γ 0 1 * r + γ 1 1) * q, by
      have hd := det_eq γ; rw [← ha] at hq; rw [hc0] at hd
      linear_combination ((ℓ : ℤ) * c0 * γ 0 1 * r + γ 1 1) * hq - r * hd⟩⟩
private lemma sl2_mod_cop {d : ℕ}
    {P : Subgroup SL2}
    {U V : SL2} (hUP : U ∈ P) (hVP : V ∈ P)
    (hU : mMod d U 1 1 0 1) (hV : mMod d V 1 0 1 1)
    {a b c e : ℤ} (hdet : a * e - b * c = 1) (hcop : IsCoprime a (d : ℤ)) :
    ∃ δ ∈ P, mMod d δ a b c e := by
  obtain ⟨r, hr⟩ := int_inv_mod hcop; obtain ⟨q, hq⟩ := hr
  let w : ℤ → ℤ → SL2 := fun u v => U ^ u * V ^ (-v) * U ^ u
  have hwP : ∀ u v : ℤ, w u v ∈ P := fun u v =>
    P.mul_mem (P.mul_mem (P.zpow_mem hUP _) (P.zpow_mem hVP _)) (P.zpow_mem hUP _)
  have hw_mod : ∀ u v t : ℤ, u * v - 1 = (d : ℤ) * t → mMod d (w u v) 0 u (-v) 0 := by
    intro u v t huv; have h1 := m_mul (m_upz hU u) (m_loz hV (-v)); have h2 := m_mul h1 (m_upz hU u)
    refine m_cgr h2 ⟨-t, ?_⟩ ⟨-u * t, ?_⟩ ⟨0, ?_⟩ ⟨-t, ?_⟩
    · linear_combination -huv
    · linear_combination -u * huv
    · ring
    · linear_combination -huv
  let D := w a r * w (-1) (-1); have hDP : D ∈ P := P.mul_mem (hwP a r) (hwP (-1) (-1))
  have hD : mMod d D a 0 0 r := by
    have h1 := hw_mod a r q hq; have h2 := hw_mod (-1) (-1) 0 (by ring)
    refine m_cgr (m_mul h1 h2) ?_ ?_ ?_ ?_ <;> simp
  let δ := V ^ (c * r) * D * U ^ (b * r)
  have hδP : δ ∈ P := P.mul_mem (P.mul_mem (P.zpow_mem hVP _) hDP) (P.zpow_mem hUP _)
  have hVDU := m_mul (m_mul (m_loz hV (c * r)) hD)
    (m_upz hU (b * r))
  refine ⟨δ, hδP, m_cgr hVDU (by simp) ⟨b * q, ?_⟩ ⟨c * q, ?_⟩ ⟨(c * b * r + e) * q, ?_⟩⟩
  · linear_combination b * hq
  · linear_combination c * hq
  · linear_combination (c * b * r + e) * hq - r * hdet
private lemma whitehead_prime_pow_not_dvd {ℓ e : ℕ} (hℓ : ℓ.Prime)
    {P : Subgroup SL2}
    {U V : SL2} (hUP : U ∈ P) (hVP : V ∈ P)
    (hU : mMod (ℓ ^ e) U 1 1 0 1) (hV : mMod (ℓ ^ e) V 1 0 1 1)
    (γ : SL2) :
    ∃ δ ∈ P, mMod (ℓ ^ e) δ (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1) := by
  have hdet := det_eq γ
  by_cases ha : ¬(ℓ : ℤ) ∣ γ 0 0
  · exact sl2_mod_cop hUP hVP hU hV hdet (coprime_not_dvd hℓ ha)
  · have ha' : (ℓ : ℤ) ∣ γ 0 0 := not_not.mp ha
    have hac : ¬(ℓ : ℤ) ∣ γ 0 0 + γ 1 0 := by
      intro hd
      have hc : (ℓ : ℤ) ∣ γ 1 0 := by simpa using dvd_sub hd ha'
      have h1 : (ℓ : ℤ) ∣ 1 := by
        rw [← hdet]; exact dvd_sub (dvd_mul_of_dvd_left ha' _) (dvd_mul_of_dvd_right hc _)
      exact hℓ.not_dvd_one (natCast_dvd_natCast.mp h1)
    have hdet' : (γ 0 0 + γ 1 0) * γ 1 1 - (γ 0 1 + γ 1 1) * γ 1 0 = 1 := by linarith
    obtain ⟨δ', hδ'P, hδ'⟩ := sl2_mod_cop hUP hVP hU hV hdet'
      (coprime_not_dvd hℓ hac)
    refine ⟨U⁻¹ * δ', P.mul_mem (P.inv_mem hUP) hδ'P, ?_⟩
    refine m_cgr (m_mul (m_inv hU) hδ') ?_ ?_ ?_ ?_ <;>
      (refine ⟨0, ?_⟩; ring)
private lemma par_crt (M : ℕ) {d1 d2 : ℕ} (hcop : Coprime d1 d2)
    {δ : SL2}
    (hδ : δ ∈ Subgroup.closure ({T, lowerParabolic M} :
      Set SL2)) :
    ∃ η ∈ Subgroup.closure ({T, lowerParabolic M} :
      Set SL2), mMod d1 η 1 0 0 1 ∧ mMod d2 η (δ 0 0) (δ 0 1) (δ 1 0) (δ 1 1) := by
  set S : Set SL2 := {T, lowerParabolic M}; set P := Subgroup.closure S
  obtain ⟨u, v, huv⟩ : IsCoprime (d1 : ℤ) (d2 : ℤ) := hcop.isCoprime; set m : ℤ := u * (d1 : ℤ)
  have hm1 : (d1 : ℤ) ∣ m := dvd_mul_left (d1 : ℤ) u
  have hm2 : (d2 : ℤ) ∣ m - 1 := ⟨-v, by simp only [m]; linarith⟩
  have hT_mem : T ∈ P := sub_sclosure (by simp [S])
  have hL_mem : lowerParabolic M ∈ P := sub_sclosure (by simp [S])
  refine closure_induction (p := fun δ _ =>
      ∃ η ∈ P, mMod d1 η 1 0 0 1 ∧ mMod d2 η (δ 0 0) (δ 0 1) (δ 1 0) (δ 1 1))
    ?_ ?_ ?_ ?_ hδ
  · intro g hg; simp only [S, mem_insert_iff, mem_singleton_iff] at hg; rcases hg with rfl | rfl
    · have hT : ∀ k : ℕ, mMod k T 1 1 0 1 := fun k =>
        ⟨by simp [T], by simp [T],
         by simp [T], by simp [T]⟩
      exact ⟨T ^ m, P.zpow_mem hT_mem m, m_cgr (m_upz (hT d1) m) (by simp)
          (by simpa using hm1) (by simp) (by simp),
        m_cgr (m_upz (hT d2) m) (by simp [T]) (by simpa [T] using hm2) (by simp [T]) (by simp [T])⟩
    · have hc := lPar_c M; have h00 : lowerParabolic M 0 0 = 1 := mat_at hc 0 0
      have h01 : lowerParabolic M 0 1 = 0 := mat_at hc 0 1
      have h10 : lowerParabolic M 1 0 = (M : ℤ) := mat_at hc 1 0
      have h11 : lowerParabolic M 1 1 = 1 := mat_at hc 1 1
      have hL : ∀ k : ℕ, mMod k (lowerParabolic M) 1 0 (M : ℤ) 1 := fun k =>
        ⟨by simp [h00], by simp [h01], by simp [h10], by simp [h11]⟩
      exact ⟨lowerParabolic M ^ m, P.zpow_mem hL_mem m, m_cgr (m_loz (hL d1) m) (by simp) (by simp)
          (by simpa using dvd_mul_of_dvd_right hm1 (M : ℤ)) (by simp),
        m_cgr (m_loz (hL d2) m) (by simp [h00]) (by simp [h01])
          (by rw [h10, show (M : ℤ) * m - (M : ℤ) = (M : ℤ) * (m - 1) by ring]
              exact dvd_mul_of_dvd_right hm2 _) (by simp [h11])⟩
  · exact ⟨1, P.one_mem, m_one d1, m_one d2⟩
  · rintro x y _ _ ⟨η1, hη1P, hη11, hη12⟩ ⟨η2, hη2P, hη21, hη22⟩
    refine ⟨η1 * η2, P.mul_mem hη1P hη2P,
      m_cgr (m_mul hη11 hη21) (by simp) (by simp) (by simp) (by simp), ?_⟩
    have hm := m_mul hη12 hη22
    have hxy : ∀ i j : Fin 2, (x * y) i j = x i 0 * y 0 j + x i 1 * y 1 j := fun i j => by
      simp [mul_apply, sum_univ_two]
    exact ⟨by rw [hxy]; exact hm.1, by rw [hxy]; exact hm.2.1,
      by rw [hxy]; exact hm.2.2.1, by rw [hxy]; exact hm.2.2.2⟩
  · rintro x _ ⟨η, hηP, hη1, hη2⟩
    have hxi : (x⁻¹).1 = !![x 1 1, -x 0 1; -x 1 0, x 0 0] := by
      rw [SL2_coe_inv]; exact adjugate_fin_two x.1
    have hi := m_inv hη2
    refine ⟨η⁻¹, P.inv_mem hηP, m_cgr (m_inv hη1) (by simp) (by simp) (by simp) (by simp),
      ?_, ?_, ?_, ?_⟩
    · rw [show x⁻¹ 0 0 = x 1 1 from mat_at hxi 0 0]; exact hi.1
    · rw [show x⁻¹ 0 1 = -x 0 1 from mat_at hxi 0 1]; exact hi.2.1
    · rw [show x⁻¹ 1 0 = -x 1 0 from mat_at hxi 1 0]; exact hi.2.2.1
    · rw [show x⁻¹ 1 1 = x 0 0 from mat_at hxi 1 1]; exact hi.2.2.2
private lemma m_crt {d1 d2 : ℕ} (hcop : Coprime d1 d2)
    {γ : SL2} {a b c e : ℤ}
    (h1 : mMod d1 γ a b c e) (h2 : mMod d2 γ a b c e) :
    mMod (d1 * d2) γ a b c e := by
  have hcomb : ∀ x : ℤ, (d1 : ℤ) ∣ x → (d2 : ℤ) ∣ x → ((d1 * d2 : ℕ) : ℤ) ∣ x := by
    intro x hx1 hx2; rw [Nat.cast_mul]; exact hcop.isCoprime.mul_dvd hx1 hx2
  exact ⟨hcomb _ h1.1 h2.1, hcomb _ h1.2.1 h2.2.1,
    hcomb _ h1.2.2.1 h2.2.2.1, hcomb _ h1.2.2.2 h2.2.2.2⟩
private lemma par_wh {M : ℕ} (hM : Squarefree M) (d : ℕ) (hd : 0 < d) :
    ∀ γ ∈ Gamma1 M,
      ∃ δ ∈ Subgroup.closure
        ({T, lowerParabolic M} : Set SL2), mMod d δ (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1) := by
  set P := Subgroup.closure
    ({T, lowerParabolic M} : Set SL2)
  have hTP : T ∈ P := sub_sclosure (by simp)
  have hLP : lowerParabolic M ∈ P := sub_sclosure (by simp); revert hd
  refine recOnPosPrimePosCoprime ?_ ?_ ?_ ?_ d
  · intro ℓ e hℓ _ _ γ hγ
    have hU : mMod (ℓ ^ e) T 1 1 0 1 := ⟨by simp [T], by simp [T],
       by simp [T], by simp [T]⟩
    have hc := lPar_c M
    have hL : mMod (ℓ ^ e) (lowerParabolic M) 1 0 (M : ℤ) 1 :=
      ⟨by simp [mat_at hc 0 0], by simp [mat_at hc 0 1],
       by simp [mat_at hc 1 0], by simp [mat_at hc 1 1]⟩
    by_cases hℓM : ℓ ∣ M
    · obtain ⟨m, hm⟩ := hℓM
      have hnot : ¬ℓ ∣ m := fun hd =>
        (fun hu => hℓ.ne_one (Nat.isUnit_iff.mp hu)) (hM ℓ (by
          rw [hm]; exact Nat.mul_dvd_mul_left ℓ hd))
      have hcop : IsCoprime (m : ℤ) ((ℓ ^ e : ℕ) : ℤ) :=
        coprime_not_dvd hℓ (fun hd => hnot (natCast_dvd_natCast.mp hd))
      obtain ⟨r, hr⟩ := int_inv_mod hcop
      have hV : mMod (ℓ ^ e) (lowerParabolic M ^ r) 1 0 (ℓ : ℤ) 1 := by
        refine m_cgr (m_loz hL r) (by simp) (by simp) ?_ (by simp)
        rw [hm, Nat.cast_mul, show (ℓ : ℤ) * (m : ℤ) * r - (ℓ : ℤ) =
          (ℓ : ℤ) * ((m : ℤ) * r - 1) by ring]
        exact dvd_mul_of_dvd_right hr _
      exact wh_dvd hℓ hTP (P.zpow_mem hLP r) hU hV ⟨m, hm⟩ hγ
    · have hcop : IsCoprime (M : ℤ) ((ℓ ^ e : ℕ) : ℤ) :=
        coprime_not_dvd hℓ (fun hd => hℓM (natCast_dvd_natCast.mp hd))
      obtain ⟨r, hr⟩ := int_inv_mod hcop
      have hV : mMod (ℓ ^ e) (lowerParabolic M ^ r) 1 0 1 1 :=
        m_cgr (m_loz hL r) (by simp) (by simp) hr (by simp)
      exact whitehead_prime_pow_not_dvd hℓ hTP (P.zpow_mem hLP r) hU hV γ
  · intro h; exact absurd h (lt_irrefl 0)
  · intro _ γ _; exact ⟨1, P.one_mem, ⟨by simp, by simp, by simp, by simp⟩⟩
  · intro d1 d2 hd1 hd2 hcop ih1 ih2 _ γ hγ; obtain ⟨δ1, hδ1P, hδ1⟩ := ih1 (by omega) γ hγ
    obtain ⟨δ2, hδ2P, hδ2⟩ := ih2 (by omega) γ hγ
    obtain ⟨η1, hη1P, hη₁_d2, hη₁_d1⟩ := par_crt M hcop.symm hδ1P
    obtain ⟨η2, hη2P, hη₂_d1, hη₂_d2⟩ := par_crt M hcop hδ2P
    have hm1 : mMod d1 (η1 * η2) (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1) := by
      have h1 := m_cgr hη₁_d1 hδ1.1 hδ1.2.1 hδ1.2.2.1 hδ1.2.2.2
      exact m_cgr (m_mul h1 hη₂_d1) (by simp) (by simp) (by simp) (by simp)
    have hm2 : mMod d2 (η1 * η2) (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1) := by
      have h2 := m_cgr hη₂_d2 hδ2.1 hδ2.2.1 hδ2.2.2.1 hδ2.2.2.2
      exact m_cgr (m_mul hη₁_d2 h2) (by simp) (by simp) (by simp) (by simp)
    exact ⟨η1 * η2, P.mul_mem hη1P hη2P, m_crt hcop hm1 hm2⟩

/-- Two-parabolic generation of `Γ₁(M) / Γ(M)` by `T` and `P_M` for squarefree `M`. -/
theorem parabolic_whitehead_generation {M N : ℕ} (hM : Squarefree M) (hM0 : M ≠ 0) (hN0 : N ≠ 0) :
    CongruenceSubgroup.Gamma1 M ≤
      Subgroup.closure
        ({ModularGroup.T, lowerParabolic M} : Set (Matrix.SpecialLinearGroup (Fin 2) ℤ)) ⊔
        (CongruenceSubgroup.Gamma N ⊓ CongruenceSubgroup.Gamma0 M) := by
  have _ : M ≠ 0 := hM0; have _ : N ≠ 0 := hN0
  set P := Subgroup.closure
    ({T, lowerParabolic M} : Set SL2)
  have hP_le : P ≤ Gamma0 M := by
    rw [closure_le]; intro g hg; simp only [mem_insert_iff, mem_singleton_iff] at hg
    rcases hg with rfl | rfl
    · change (T 1 0 : ZMod M) = 0; simp [T]
    · exact lowerPar_mem M
  intro γ hγ; obtain ⟨δ, hδP, hδ⟩ := par_wh hM N (Nat.pos_of_ne_zero hN0) γ hγ
  have hε_N : δ⁻¹ * γ ∈ Gamma N := m_Gam hδ; have hγ0 : γ ∈ Gamma0 M := Gamma1_in_Gamma0 M hγ
  have hε_0 : δ⁻¹ * γ ∈ Gamma0 M := (Gamma0 M).mul_mem ((Gamma0 M).inv_mem (hP_le hδP)) hγ0
  have h1 : δ ∈ P ⊔ (Gamma N ⊓ Gamma0 M) := mem_sup_left hδP
  have h2 : δ⁻¹ * γ ∈ P ⊔ (Gamma N ⊓ Gamma0 M) := mem_sup_right ⟨hε_N, hε_0⟩
  simpa [mul_assoc] using
    (P ⊔ (Gamma N ⊓ Gamma0 M)).mul_mem h1 h2
private lemma mem_shim3 {p : ℕ}
    {γ : SL2} :
    γ ∈ shimuraCubicSubgroup p ↔ γ ∈ Gamma0 (3 * p) ∧ (γ 1 1 : ZMod p) ^ ((p - 1) / 3) = 1 :=
  Iff.rfl
private lemma exists_sl2_lift_diag {M : ℕ} {d : ℤ} (hcop : IsCoprime d (M : ℤ)) :
    ∃ γ ∈ Gamma0 M, γ 1 0 = (M : ℤ) ∧ γ 1 1 = d := by
  obtain ⟨a, b, hab⟩ := hcop
  let γ : SL2 := ⟨!![a, -b; (M : ℤ), d], by rw [det_fin_two_of]; linarith⟩; refine ⟨γ, ?_, rfl, rfl⟩
  rw [Gamma0_mem]; change ((M : ℤ) : ZMod M) = 0; simp
private lemma unit_hom_G0 (p : ℕ) [Fact p.Prime] :
    ∃ π : Gamma0 (3 * p) →* (ZMod p)ˣ,
      (∀ γ : Gamma0 (3 * p), ((π γ : (ZMod p)ˣ) : ZMod p) = (γ.1 1 1 : ZMod p)) ∧ Surjective π := by
  have hd_mul : ∀ a b : Gamma0 (3 * p),
      (((a * b).1 1 1 : ℤ) : ZMod p) = (a.1 1 1 : ZMod p) * (b.1 1 1 : ZMod p) := by
    intro a b
    have h10 : (a.1 1 0 : ZMod p) = 0 := (zm_dvd _ p).mpr
        (dvd_trans (dvd_mul_left (p : ℤ) 3) ((zm_dvd _ (3 * p)).mp (Gamma0_mem.mp a.2)))
    have hm : (a * b).1 1 1 = a.1 1 0 * b.1 0 1 + a.1 1 1 * b.1 1 1 := by
      change (a.1.1 * b.1.1) 1 1 = _; simp [mul_apply, sum_univ_two]
    rw [hm]; push_cast; rw [h10, zero_mul, zero_add]
  have hd_unit : ∀ a : Gamma0 (3 * p), (a.1 0 0 : ZMod p) * (a.1 1 1 : ZMod p) = 1 := by
    intro a
    have h10 : (a.1 1 0 : ZMod p) = 0 := (zm_dvd _ p).mpr
        (dvd_trans (dvd_mul_left (p : ℤ) 3) ((zm_dvd _ (3 * p)).mp (Gamma0_mem.mp a.2)))
    have hdet : ((a.1 0 0 * a.1 1 1 - a.1 0 1 * a.1 1 0 : ℤ) : ZMod p) = 1 := by
      rw [det_eq a.1, Int.cast_one]
    push_cast at hdet; rw [h10, mul_zero, sub_zero] at hdet; exact hdet
  let π : Gamma0 (3 * p) →* (ZMod p)ˣ :=
    { toFun := fun a => ⟨(a.1 1 1 : ZMod p), (a.1 0 0 : ZMod p),
        by rw [mul_comm]; exact hd_unit a, hd_unit a⟩
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; exact hd_mul a b }
  refine ⟨π, fun _ => rfl, ?_⟩
  intro u; have hp : p.Prime := Fact.out; have hu_ne : (u : ZMod p) ≠ 0 := Units.ne_zero u
  have _ : NeZero p := ⟨hp.ne_zero⟩; set k : ℕ := ZMod.val (u : ZMod p)
  have hk_cast : ((k : ℤ) : ZMod p) = (u : ZMod p) := by
    rw [Int.cast_natCast]; exact natCast_val (u : ZMod p)
  set d : ℤ := if (3 : ℤ) ∣ (k : ℤ) then (k : ℤ) + (p : ℤ) else (k : ℤ)
  have hd_cast : (d : ZMod p) = (u : ZMod p) := by
    by_cases h3 : (3 : ℤ) ∣ (k : ℤ)
    · simp only [d, h3, ↓reduceIte, Int.cast_add, hk_cast, Int.cast_natCast, natCast_self, add_zero]
    · simp only [d, h3, ↓reduceIte, hk_cast]
  have hd_cop_p : IsCoprime d (p : ℤ) := by
    have h1 := coprime_not_dvd (e := 1) hp (a := d) fun hd' => hu_ne
      (by rw [← hd_cast, zm_dvd]; exact hd')
    simpa using h1
  have hd_not3 : ¬(3 : ℤ) ∣ d := by
    by_cases h3 : (3 : ℤ) ∣ (k : ℤ)
    · simp only [d, h3, ↓reduceIte]; intro hd'
      have hp3 : 3 ∣ p := natCast_dvd_natCast.mp (by simpa using dvd_sub hd' h3)
      rcases (dvd_prime hp).mp hp3 with h | h
      · omega
      · subst h; have hku : ((k : ℤ) : ZMod 3) = 0 := (zm_dvd _ 3).mpr h3
        rw [hk_cast] at hku; exact hu_ne hku
    · simp [d, h3]
  have hd_cop : IsCoprime d ((3 * p : ℕ) : ℤ) := by
    rw [Nat.cast_mul]
    have h3c : IsCoprime d (3 : ℤ) := by simpa using coprime_not_dvd (e := 1) prime_three hd_not3
    exact h3c.mul_right hd_cop_p
  obtain ⟨γ, hγ, _, hγd⟩ := exists_sl2_lift_diag (M := 3 * p) hd_cop; refine ⟨⟨γ, hγ⟩, ?_⟩; ext
  change (γ 1 1 : ZMod p) = (u : ZMod p); rw [hγd, hd_cast]
private lemma sl2_lift_9p {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (u : (ZMod p)ˣ) :
    ∃ γ ∈ Gamma0 (9 * p), (γ 1 1 : ZMod p) = (u : ZMod p) ∧ (9 : ℤ) ∣ γ 1 1 - 1 ∧
      (9 : ℤ) ∣ γ 0 0 - 1 ∧ (9 : ℤ) ∣ γ 0 1 ∧ (9 : ℤ) ∣ γ 1 0 := by
  have hcop9p : IsCoprime (9 : ℤ) (p : ℤ) := by
    have h1 : Coprime 3 p := coprime_three fun hd =>
      hp3 (((dvd_prime hp).mp hd).resolve_left (by omega)).symm
    exact (h1.pow_left 2).isCoprime
  obtain ⟨r, s, hrs⟩ := hcop9p; have _ : NeZero p := ⟨hp.ne_zero⟩
  set k : ℤ := (ZMod.val (u : ZMod p) : ℤ)
  have hk_cast : (k : ZMod p) = (u : ZMod p) := by
    simp only [k, Int.cast_natCast]; exact natCast_val _
  set d : ℤ := 1 + 9 * r * (k - 1)
  have hd_mod9 : (9 : ℤ) ∣ d - 1 := ⟨r * (k - 1), by simp [d]; ring⟩
  have hd_modp : (p : ℤ) ∣ d - k := ⟨-s * (k - 1), by
    have : d - k = (9 * r - 1) * (k - 1) := by simp [d]; ring
    rw [this, show 9 * r - 1 = -(p : ℤ) * s by linarith]; ring⟩
  have hd_cast : (d : ZMod p) = (u : ZMod p) := by
    have h0 : ((d - k : ℤ) : ZMod p) = 0 := (zm_dvd _ p).mpr hd_modp
    push_cast at h0; rw [sub_eq_zero.mp h0, hk_cast]
  have hd_cop_p : IsCoprime d (p : ℤ) := by
    have _ : Fact p.Prime := ⟨hp⟩
    have h1 := coprime_not_dvd (e := 1) hp (a := d) fun hd' => Units.ne_zero u
      (by rw [← hd_cast, zm_dvd]; exact hd')
    simpa using h1
  have hd_cop : IsCoprime d ((81 * p : ℕ) : ℤ) := by
    have hd_cop_81 : IsCoprime d (81 : ℤ) := by
      have h3 : IsCoprime d (3 : ℤ) := ⟨1, -3 * r * (k - 1), by simp [d]; ring⟩
      simpa using h3.pow_right (n := 4)
    rw [Nat.cast_mul]; exact hd_cop_81.mul_right (by simpa using hd_cop_p)
  obtain ⟨a, b, hab⟩ := hd_cop
  let γ : SL2 := ⟨!![a, -9 * b; 9 * (p : ℤ), d], by
      rw [det_fin_two_of]; push_cast at hab; linarith⟩
  have hγ : γ ∈ Gamma0 (9 * p) := by
    rw [Gamma0_mem]; change ((9 * (p : ℤ) : ℤ) : ZMod (9 * p)) = 0
    exact (zm_dvd _ (9 * p)).mpr (by push_cast; exact dvd_rfl)
  have ha_mod9 : (9 : ℤ) ∣ a - 1 := by
    have had : (9 : ℤ) ∣ a * d - 1 := ⟨-9 * (p : ℤ) * b, by push_cast at hab; linarith⟩
    obtain ⟨q1, hq1⟩ := had; obtain ⟨q2, hq2⟩ := hd_mod9
    exact ⟨q1 - a * q2, by linear_combination hq1 - a * hq2⟩
  exact ⟨γ, hγ, hd_cast, hd_mod9, ha_mod9, ⟨-b, by change -9 * b = 9 * -b; ring⟩, ⟨(p : ℤ), rfl⟩⟩

/-- Congruence level `3p`, normality, index `3`, and parabolic containment for `Δ₃(3p)`. -/
theorem shimuraCubicSubgroup_properties {p : ℕ} (hp : p.Prime) (hmod : p % 3 = 1) :
    IsNormalIndexThree (CongruenceSubgroup.Gamma0 (3 * p)) (shimuraCubicSubgroup p) ∧
      CongruenceSubgroup.IsCongruenceSubgroup (shimuraCubicSubgroup p) ∧
      ¬CongruenceSubgroup.Gamma0 (9 * p) ≤ shimuraCubicSubgroup p := by
  have hp_fact : Fact p.Prime := ⟨hp⟩
  have hp3 : p ≠ 3 := by omega
  obtain ⟨π, hπ, hπ_surj⟩ := unit_hom_G0 p
  let powHom : (ZMod p)ˣ →* (ZMod p)ˣ := powMonoidHom ((p - 1) / 3)
  let ψ : Gamma0 (3 * p) →* (ZMod p)ˣ := powHom.comp π
  have hsub : (shimuraCubicSubgroup p).subgroupOf (Gamma0 (3 * p)) = ψ.ker := by
    ext γ
    simp only [mem_subgroupOf, mem_shim3, γ.2, true_and,
      mem_ker, ψ, powHom, MonoidHom.comp_apply, powMonoidHom_apply, Units.ext_iff,
      val_pow, hπ, Units.val_one]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord_g : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, card_fintype, card_units_phi, totient_prime hp]
  have hp2 := hp.two_le
  have h3_dvd : 3 ∣ p - 1 := by omega
  have hord_pow : orderOf (g ^ ((p - 1) / 3)) = 3 := by
    rw [orderOf_pow' g (by omega : (p - 1) / 3 ≠ 0), hord_g,
      Nat.gcd_eq_right (Nat.div_dvd_of_dvd h3_dvd),
      show (p - 1) / ((p - 1) / 3) = 3 from
        Nat.div_eq_of_eq_mul_left (by have := hp.two_le; omega) (by omega)]
  have hrange_card : Nat.card ψ.range = 3 := by
    have hrange_eq : ψ.range = Subgroup.zpowers (g ^ ((p - 1) / 3)) := by
      ext u; simp only [MonoidHom.mem_range, ψ, powHom, MonoidHom.comp_apply, powMonoidHom_apply]
      constructor
      · rintro ⟨γ, rfl⟩; obtain ⟨k, hk⟩ := hg (π γ); refine ⟨k, ?_⟩; rw [← hk]
        change (g ^ ((p - 1) / 3)) ^ k = (g ^ k) ^ ((p - 1) / 3)
        rw [← zpow_natCast, ← zpow_natCast (g ^ k), ← zpow_mul, ← zpow_mul, mul_comm _ k]
      · rintro ⟨k, rfl⟩; obtain ⟨γ, hγ⟩ := hπ_surj (g ^ k); refine ⟨γ, ?_⟩
        rw [hγ]; change (g ^ k) ^ ((p - 1) / 3) = (g ^ ((p - 1) / 3)) ^ k
        rw [← zpow_natCast (g ^ k), ← zpow_natCast g, ← zpow_mul, ← zpow_mul, mul_comm k]
    rw [hrange_eq, Nat.card_zpowers, hord_pow]
  have hle : shimuraCubicSubgroup p ≤ Gamma0 (3 * p) := fun _ h => (mem_shim3.mp h).1
  have hnorm : IsNormIdx3 (Gamma0 (3 * p)) (shimuraCubicSubgroup p) := by
    refine ⟨hle, hsub ▸ MonoidHom.normal_ker ψ, ?_⟩
    change ((shimuraCubicSubgroup p).subgroupOf (Gamma0 (3 * p))).index = 3
    rw [hsub, index_ker, hrange_card]
  have hcong : IsCongruenceSubgroup (shimuraCubicSubgroup p) := by
    refine ⟨3 * p, by omega, fun γ hγ => ?_⟩
    rw [Gamma_mem] at hγ; rw [mem_shim3, Gamma0_mem]; refine ⟨hγ.2.2.1, ?_⟩
    have hd1 : (γ 1 1 : ZMod p) = 1 := by
      have h0 : ((γ 1 1 - 1 : ℤ) : ZMod (3 * p)) = 0 := by push_cast; rw [hγ.2.2.2, sub_self]
      have hd : (p : ℤ) ∣ γ 1 1 - 1 := dvd_trans (dvd_mul_left (p : ℤ) 3)
        ((zm_dvd _ (3 * p)).mp h0)
      have h0' : ((γ 1 1 - 1 : ℤ) : ZMod p) = 0 := (zm_dvd _ p).mpr hd
      push_cast at h0'; exact sub_eq_zero.mp h0'
    rw [hd1, one_pow]
  have hnot9 : ¬Gamma0 (9 * p) ≤ shimuraCubicSubgroup p := by
    intro hle9; obtain ⟨γ, hγ9, hγd, _, _, _, _⟩ := sl2_lift_9p hp hp3 g
    have hmem := (mem_shim3.mp (hle9 hγ9)).2; rw [hγd] at hmem
    have hg1 : g ^ ((p - 1) / 3) = 1 := u_ext (by simpa using hmem)
    have : orderOf (g ^ ((p - 1) / 3)) = 1 := by rw [hg1, orderOf_one]
    omega
  exact ⟨hnorm, hcong, hnot9⟩

/-- The Shimura cubic subgroup `Δ₃(3p)` is unramified in `Γ₀(3p)` iff `p ≡ 1 (mod 9)`. -/
theorem isUnramified_shimuraCubicSubgroup_iff {p : ℕ} (hp : p.Prime) (hmod : p % 3 = 1) :
    IsUnramifiedSubgroup (CongruenceSubgroup.Gamma0 (3 * p)) (shimuraCubicSubgroup p) ↔
      p % 9 = 1 := by
  have _ : Fact p.Prime := ⟨hp⟩; have hp2 := hp.two_le
  have hp_odd := hp.eq_two_or_odd.resolve_left (by omega)
  have hneg1 : ((-1 : ZMod p)) ^ ((p - 1) / 3) = 1 := (Nat.even_iff.mpr (by omega)).neg_one_pow
  have had : ∀ {γ}, γ ∈ Gamma0 (3 * p) → (γ 0 0 : ZMod p) * (γ 1 1 : ZMod p) = 1 := fun {γ} hγ => by
    have hc : (γ 1 0 : ZMod p) = 0 := (zm_dvd _ p).mpr
      (dvd_trans (dvd_mul_left (p : ℤ) 3) ((zm_dvd _ _).mp (Gamma0_mem.mp hγ)))
    have h1 : ((γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 : ℤ) : ZMod p) = 1 := by rw [det_eq γ, Int.cast_one]
    simpa [hc] using h1
  refine ⟨fun ⟨_, _, _, hell⟩ => ?_, fun hp9 =>
    ⟨fun _ h => (mem_shim3.mp h).1, mem_shim3.mpr ⟨neg1_G0 _, by simpa using hneg1⟩,
     fun γ hγ ⟨_, _, htr⟩ => mem_shim3.mpr ⟨hγ, by
       rcases htr with h | h <;> replace h := congrArg (Int.cast : ℤ → ZMod p) h <;> push_cast at h
       · rw [sub_eq_zero.mp (sq_eq_zero_iff.mp (show ((γ 1 1 : ZMod p) - 1) ^ 2 = 0 by
           linear_combination (γ 1 1 : ZMod p) * h - had hγ)), one_pow]
       · rw [eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp (show ((γ 1 1 : ZMod p) + 1) ^ 2 = 0 by
           linear_combination (γ 1 1 : ZMod p) * h - had hγ)), hneg1]⟩,
     fun γ hγ he => mem_shim3.mpr ⟨hγ, by
       obtain ⟨m, hm⟩ : 3 ∣ (p - 1) / 3 := ⟨(p - 1) / 9, by omega⟩; rcases he with h0 | h1 | hm1
       · exact (no_trace_zero_G0 p γ hγ h0).elim
       · replace h1 := congrArg (Int.cast : ℤ → ZMod p) h1; push_cast at h1
         rw [hm, pow_mul, show (γ 1 1 : ZMod p) ^ 3 = -1 by
           linear_combination ((γ 1 1 : ZMod p) + 1) * ((γ 1 1 : ZMod p) * h1 - had hγ),
           (Nat.even_iff.mpr (by omega : m % 2 = 0)).neg_one_pow]
       · replace hm1 := congrArg (Int.cast : ℤ → ZMod p) hm1; push_cast at hm1
         rw [hm, pow_mul, show (γ 1 1 : ZMod p) ^ 3 = 1 by
           linear_combination ((γ 1 1 : ZMod p) - 1) * ((γ 1 1 : ZMod p) * hm1 - had hγ),
             one_pow]⟩⟩⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf (g ^ ((p - 1) / 3)) = 3 := by
    rw [orderOf_pow' g (by omega), orderOf_eq_card_of_forall_mem_zpowers hg,
      card_fintype, card_units_phi, totient_prime hp,
      Nat.gcd_eq_right (Nat.div_dvd_of_dvd (by omega))]
    exact Nat.div_eq_of_eq_mul_left (by omega) (by omega)
  set ωu := g ^ ((p - 1) / 3); set ω : ZMod p := ωu.1
  have hω3 : ω ^ 3 = 1 := by
    have h := congrArg Units.val (hord ▸ pow_orderOf_eq_one ωu); rwa [val_pow] at h
  have hcyc : ω ^ 2 + ω + 1 = 0 := (mul_eq_zero.mp (show (ω - 1) * _ = 0 by
    linear_combination hω3)).resolve_left (sub_ne_zero.mpr fun h => by
      have : ωu = 1 := u_ext h; rw [this, orderOf_one] at hord; omega)
  have hc3p : IsCoprime (3 : ℤ) p := (coprime_three fun h => by
    have := (dvd_prime hp).mp h; omega).isCoprime
  obtain ⟨r, s, hrs⟩ := hc3p; set d : ℤ := 1 + 3 * r * (ω.val - 1)
  have hdc : (d : ZMod p) = ω := by
    have h0 : ((d - ω.val : ℤ) : ZMod p) = 0 := (zm_dvd _ p).mpr
      ⟨-s * (ω.val - 1), by simp only [d]; linear_combination (ω.val - 1) * hrs⟩
    push_cast at h0; rw [sub_eq_zero.mp h0, natCast_val]
  obtain ⟨b, hb⟩ : ((3 * p : ℕ) : ℤ) ∣ d ^ 2 + d + 1 := by
    rw [Nat.cast_mul]; exact IsCoprime.mul_dvd ⟨r, s, hrs⟩
      ⟨3 * (r * (ω.val - 1)) ^ 2 + 3 * (r * (ω.val - 1)) + 1, by dsimp only [d]; ring⟩
      ((zm_dvd _ p).mp (by push_cast; rwa [hdc]))
  let γ : SL2 := ⟨!![-(d + 1), -b; ↑(3 * p), d], by rw [det_fin_two_of]; linarith⟩
  have hmem := (mem_shim3.mp (hell γ (Gamma0_mem.mpr ((zm_dvd _ (3 * p)).mpr dvd_rfl))
    (Or.inr (Or.inr (by change -(d + 1) + d = -1; omega))))).2
  change (d : ZMod p) ^ ((p - 1) / 3) = 1 at hmem; rw [hdc] at hmem
  have hdvd : orderOf ωu ∣ (p - 1) / 3 := orderOf_dvd_of_pow_eq_one
    (u_ext (by rw [val_pow, Units.val_one]; exact hmem))
  rw [hord] at hdvd; omega
private lemma sqfree_3p {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) : Squarefree (3 * p) :=
  (Nat.squarefree_mul (coprime_three fun h =>
    hp3 (((dvd_prime hp).mp h).resolve_left (by omega)).symm)).mpr
    ⟨prime_three.squarefree, hp.squarefree⟩

/-- Classification of unramified congruence normal index-3 subgroups of `Γ₀(3p)`. -/
theorem congruence_unramified_classification {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    {H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)}
    (hnorm : IsNormalIndexThree (CongruenceSubgroup.Gamma0 (3 * p)) H)
    (hunr : IsUnramifiedSubgroup (CongruenceSubgroup.Gamma0 (3 * p)) H)
    (hcong : CongruenceSubgroup.IsCongruenceSubgroup H) :
    p % 9 = 1 ∧ H = shimuraCubicSubgroup p := by
  have _ : Fact p.Prime := ⟨hp⟩; let Γ := Gamma0 (3 * p); obtain ⟨N, hN, hNH⟩ := hcong
  have h3p0 : 3 * p ≠ 0 := mul_ne_zero (by omega) hp.ne_zero
  have hΓ1 : Gamma1 (3 * p) ≤ H := (parabolic_whitehead_generation (sqfree_3p hp hp3) h3p0 hN).trans
      (sup_le ((closure_le _).mpr (by
        rintro g (rfl | rfl)
        · exact hunr.2.2.1 _ (by rw [Gamma0_mem]; simp [T])
            isPar_T
        · exact hunr.2.2.1 _ (lowerPar_mem _) (isPar_lowerPar h3p0)))
        (inf_le_left.trans hNH))
  let K := H.subgroupOf Γ; have _ : K.Normal := hnorm.2.1; have hKi : K.index = 3 := hnorm.2.2
  have hcube : ∀ γ : Γ, γ.1 ^ 3 ∈ H := fun γ => by
    have _ : Finite (Γ ⧸ K) := Nat.finite_of_card_ne_zero (by change K.index ≠ 0; omega)
    let _ : Fintype (Γ ⧸ K) := Fintype.ofFinite _
    have hf : Fintype.card (Γ ⧸ K) = 3 := (card_fintype (α := Γ ⧸ K)).symm.trans hKi
    exact (QuotientGroup.eq_one_iff (γ ^ 3)).mp (hf ▸ pow_card_eq_one (x := (γ : Γ ⧸ K)))
  obtain ⟨π, hπ, hπs⟩ := unit_hom_G0 p
  have hunit : ∀ γ : Γ, π γ = 1 → γ.1 ∈ H := fun γ h1 => by
    have hc3 : ∀ a : Γ, (a.1 1 0 : ZMod 3) = 0 := fun a => (zm_dvd _ 3).mpr
      (dvd_trans (nc_dvd (dvd_mul_right 3 p)) ((zm_dvd _ _).mp (Gamma0_mem.mp a.2)))
    have hm3 : ∀ a b : Γ,
      (((a * b).1 1 1 : ℤ) : ZMod 3) = (a.1 1 1 : ZMod 3) * b.1 1 1 := fun a b => by
      rw [show (a * b).1 1 1 = a.1 1 0 * b.1 0 1 + a.1 1 1 * b.1 1 1 by
        change (a.1.1 * b.1.1) 1 1 = _; simp [mul_apply, sum_univ_two]]; push_cast; simp [hc3 a]
    have _ : Fact (Nat.Prime 3) := ⟨prime_three⟩
    have h2 : ((γ * γ).1 1 1 : ZMod 3) = 1 := by
      rw [hm3, ← sq]
      simpa using ZMod.pow_card_sub_one_eq_one (a := (γ.1 1 1 : ZMod 3)) fun h0 => by
        have hd := congrArg (Int.cast : ℤ → ZMod 3) (det_eq γ.1); push_cast at hd
        simp [hc3 γ, h0] at hd
    set g4 := γ ^ 4
    have h43 : (g4.1 1 1 : ZMod 3) = 1 := by
      rw [show g4 = (γ * γ) * (γ * γ) by simp [g4, pow_succ, mul_assoc], hm3, h2, mul_one]
    have h4p : (g4.1 1 1 : ZMod p) = 1 := by
      have h4 := congrArg Units.val (map_pow π γ 4)
      rw [val_pow, h1, Units.val_one, one_pow] at h4; exact (hπ g4).symm.trans h4
    have hcop : IsCoprime (3 : ℤ) p := (coprime_three fun h =>
      hp3 (((dvd_prime hp).mp h).resolve_left (by omega)).symm).isCoprime
    have hd : (g4.1 1 1 : ZMod (3 * p)) = 1 := sub_eq_zero.mp (by
      simpa using (zm_dvd (g4.1 1 1 - 1) (3 * p)).mpr (by
        push_cast; exact hcop.mul_dvd ((zm_dvd _ 3).mp (by push_cast; simp [h43]))
          ((zm_dvd _ p).mp (by push_cast; simp [h4p]))))
    have hc := Gamma0_mem.mp g4.2
    have ha : (g4.1 0 0 : ZMod (3 * p)) = 1 := by
      simpa [hd, hc] using congrArg (Int.cast : ℤ → ZMod (3 * p)) (det_eq g4.1)
    rw [show γ.1 = (γ.1 ^ 3)⁻¹ * g4.1 by change _ = _ * γ.1 ^ 4; group]
    exact H.mul_mem (H.inv_mem (hcube γ)) (hΓ1 ((Gamma1_mem _ _).mpr ⟨ha, hd, hc⟩))
  have hcsub : ∀ γ : Γ, (∃ u : (ZMod p)ˣ, u ^ 3 = π γ) → γ.1 ∈ H := by
    rintro γ ⟨u, hu⟩; obtain ⟨δ, rfl⟩ := hπs u
    have hm := H.mul_mem (hcube δ) (hunit ((δ ^ 3)⁻¹ * γ) (by simp [← hu]))
    change δ.1 ^ 3 * ((δ.1 ^ 3)⁻¹ * γ.1) ∈ H at hm; simpa [mul_assoc] using hm
  have hmod1 : p % 3 = 1 := by
    have : p % 3 ≠ 0 := fun h =>
      hp3 (((dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h)).resolve_left (by omega)).symm
    by_contra h1; have h2 : p % 3 = 2 := by omega
    have htop : K = ⊤ := (eq_top_iff' K).mpr fun γ => hcsub γ
      ⟨π γ ^ (2 * ((p + 1) / 3) - 1), by
        have hc : π γ ^ (p - 1) = 1 := by
          rw [← (show Fintype.card (ZMod p)ˣ = p - 1 by
            rw [card_units_phi, totient_prime hp])]; exact pow_card_eq_one
        rw [← pow_mul, show (2 * ((p + 1) / 3) - 1) * 3 = (p - 1) * 2 + 1 by omega,
          pow_add, pow_mul, hc, one_pow, pow_one, one_mul]⟩
    rw [htop, Subgroup.index_top] at hKi; omega
  have hle : shimuraCubicSubgroup p ≤ H := fun γ hγ => by
    rw [mem_shim3] at hγ; obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    obtain ⟨m, hm⟩ := hg (π ⟨γ, hγ.1⟩)
    have hd : ((p - 1 : ℕ) : ℤ) ∣ m * ↑((p - 1) / 3) := by
      have hog : orderOf g = p - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, card_fintype,
          card_units_phi, totient_prime hp]
      conv_lhs => rw [← hog]
      exact orderOf_dvd_iff_zpow_eq_one.mpr (by
        dsimp only at hm; rw [zpow_mul, hm, zpow_natCast]
        exact u_ext (by rw [val_pow, hπ, hγ.2]; rfl))
    obtain ⟨t, ht⟩ := hd; have := hp.two_le
    have hmt : m = 3 * t := mul_right_cancel₀ (show (((p - 1) / 3 : ℕ) : ℤ) ≠ 0 by omega)
      (by rw [show ((p - 1 : ℕ) : ℤ) = 3 * ↑((p - 1) / 3) by omega] at ht; linarith)
    exact hcsub ⟨γ, hγ.1⟩ ⟨g ^ t, by rw [← zpow_natCast, ← zpow_mul, ← hm, hmt]; congr 1; ring⟩
  have heq : H = shimuraCubicSubgroup p := by
    let S := (shimuraCubicSubgroup p).subgroupOf Γ; have hSK : S ≤ K := fun _ h => hle h
    have hm := relIndex_mul_index hSK
    have hSi : S.index = 3 := (shimuraCubicSubgroup_properties hp hmod1).1.2.2; rw [hSi, hKi] at hm
    have htop := Subgroup.index_eq_one.mp (show S.relIndex K = 1 by omega)
    exact le_antisymm (fun γ hγ => show (⟨⟨γ, hnorm.1 hγ⟩, hγ⟩ : K) ∈ S.subgroupOf K by
      rw [htop]; trivial) hle
  exact ⟨(isUnramified_shimuraCubicSubgroup_iff hp hmod1).mp (by rwa [heq] at hunr), heq⟩

/-- Congruence cube-root trichotomy on `Γ₀(3p)` via `Γ₀(3p)` and `Δ₃(3p)`. -/
theorem cubeRoot_congruence_trichotomy {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) {f : ℂ → ℂ}
    (hmod : IsModularFunctionFor (CongruenceSubgroup.Gamma0 (3 * p)) f)
    (hcusp : HasNoCuspZerosOrPoles f)
    (hdiv : HasTripleDegreeZeroDivisor (CongruenceSubgroup.Gamma0 (3 * p)) f) :
    (∃ (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)) (h : ℂ → ℂ),
        CongruenceSubgroup.IsCongruenceSubgroup Γ ∧ IsModularFunctionFor Γ h ∧ IsCubeRootOn h f) ↔
      if p % 9 = 1 then
        ∃ h : ℂ → ℂ, IsModularFunctionFor (shimuraCubicSubgroup p) h ∧
          HasNoCuspZerosOrPoles h ∧ IsCubeRootOn h f
      else
        ∃ h : ℂ → ℂ, IsModularFunctionFor (CongruenceSubgroup.Gamma0 (3 * p)) h ∧
          HasNoCuspZerosOrPoles h ∧ IsCubeRootOn h f := by
  constructor
  · rintro ⟨Γ, h', hΓ_cong, hh'_mod, hh'_cube⟩
    obtain ⟨H, h, hcube, hunr, hHnorm, hidx, hh_mod, hh_cusp, hmin⟩ :=
      exists_unramified_normal_cubeRoot_subgroup (neg1_G0 (3 * p))
        (no_trace_zero_G0 p) hmod hcusp hdiv
    have hH_cong : IsCongruenceSubgroup H :=
      isCong_inter (mul_ne_zero (by omega) hp.ne_zero) hΓ_cong
        (hmin Γ h' hh'_mod hh'_cube)
    rcases hidx with rfl | hrel3
    · by_cases hp9 : p % 9 = 1
      · simp only [hp9, ↓reduceIte]
        have hle : shimuraCubicSubgroup p ≤ Gamma0 (3 * p) := fun _ hg => (mem_shim3.mp hg).1
        exact ⟨h, ⟨hh_mod.1, hh_mod.2.1, fun γ hγ => hh_mod.2.2.1 γ (hle hγ), hh_mod.2.2.2⟩,
          hh_cusp, hcube⟩
      · simp only [hp9, ↓reduceIte]; exact ⟨h, hh_mod, hh_cusp, hcube⟩
    · obtain ⟨hp9, rfl⟩ := congruence_unramified_classification hp hp3
        ⟨hunr.1, hHnorm, hrel3⟩ hunr hH_cong
      simp only [hp9, ↓reduceIte]; exact ⟨h, hh_mod, hh_cusp, hcube⟩
  · by_cases hp9 : p % 9 = 1
    · simp only [hp9, ↓reduceIte]; rintro ⟨h, hh_mod, _, hcube⟩
      obtain ⟨_, hcong, _⟩ := shimuraCubicSubgroup_properties hp (by omega)
      exact ⟨shimuraCubicSubgroup p, h, hcong, hh_mod, hcube⟩
    · simp only [hp9, ↓reduceIte]; rintro ⟨h, hh_mod, _, hcube⟩
      have _ : NeZero (3 * p) := ⟨mul_ne_zero (by omega) hp.ne_zero⟩
      exact ⟨Gamma0 (3 * p), h, CongruenceSubgroup.Gamma0_is_congruence (3 * p), hh_mod, hcube⟩

/-- Descent of cube roots from `Γ₀(9p)` to `Γ₀(3p)` for every prime `p ≠ 3`. -/
theorem cubeRoot_gamma0_9p_iff_gamma0_3p {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) {f : ℂ → ℂ}
    (hmod : IsModularFunctionFor (CongruenceSubgroup.Gamma0 (3 * p)) f)
    (hcusp : HasNoCuspZerosOrPoles f)
    (hdiv : HasTripleDegreeZeroDivisor (CongruenceSubgroup.Gamma0 (3 * p)) f) :
    (∃ h : ℂ → ℂ, IsModularFunctionFor (CongruenceSubgroup.Gamma0 (9 * p)) h ∧ IsCubeRootOn h f) ↔
      ∃ h : ℂ → ℂ, IsModularFunctionFor (CongruenceSubgroup.Gamma0 (3 * p)) h ∧
        HasNoCuspZerosOrPoles h ∧ IsCubeRootOn h f := by
  have h9le3 : Gamma0 (9 * p) ≤ Gamma0 (3 * p) := by
    intro γ hγ; rw [Gamma0_mem] at hγ ⊢
    exact (zm_dvd _ (3 * p)).mpr
      (dvd_trans ⟨3, by push_cast; ring⟩
        ((zm_dvd _ (9 * p)).mp hγ))
  constructor
  · rintro ⟨h', hh'_mod, hh'_cube⟩
    obtain ⟨H, h, hcube, hunr, hHnorm, hidx, hh_mod, hh_cusp, hmin⟩ :=
      exists_unramified_normal_cubeRoot_subgroup (neg1_G0 (3 * p))
        (no_trace_zero_G0 p) hmod hcusp hdiv
    have h9leH : Gamma0 (9 * p) ≤ H := fun γ hγ =>
      hmin (Gamma0 (9 * p)) h' hh'_mod hh'_cube ⟨hγ, h9le3 hγ⟩
    rcases hidx with rfl | hrel3
    · exact ⟨h, hh_mod, hh_cusp, hcube⟩
    · have hH_cong : IsCongruenceSubgroup H := isCong_inter (mul_ne_zero (by omega) hp.ne_zero)
          (let _ : NeZero (9 * p) :=
            ⟨mul_ne_zero (by omega) hp.ne_zero⟩; CongruenceSubgroup.Gamma0_is_congruence (9 * p))
          (hmin _ h' hh'_mod hh'_cube)
      obtain ⟨hp9, rfl⟩ := congruence_unramified_classification hp hp3
        ⟨hunr.1, hHnorm, hrel3⟩ hunr hH_cong
      obtain ⟨_, _, hnot9⟩ := shimuraCubicSubgroup_properties hp (by omega)
      exact False.elim (hnot9 h9leH)
  · rintro ⟨h, hh_mod, _, hcube⟩
    exact ⟨h, ⟨hh_mod.1, hh_mod.2.1, fun γ hγ => hh_mod.2.2.1 γ (h9le3 hγ), hh_mod.2.2.2⟩, hcube⟩
private lemma zmod3_smul {G : Type*} [Group G] (φ : G →* MulZ3)
    (g : G) (k : ZMod 3) : toAdd (φ (g ^ k.val)) = k * toAdd (φ g) := by
  rw [map_pow, toAdd_pow, nsmul_eq_mul, natCast_val]
private lemma card_idx3 (Γ : Subgroup SL2) (P : Subgroup SL2 → Prop) (Q : (Γ →* MulZ3) → Prop)
    (hQ0 : Q 1) (hQinv : ∀ φ, Q φ → Q φ⁻¹)
    (hQP : ∀ φ, φ ≠ 1 → (Q φ ↔ P (φ.ker.map Γ.subtype)))
    {d : ℕ} (hcard : Nat.card {φ : Γ →* MulZ3 // Q φ} = 3 ^ d) :
    Nat.card {H : Subgroup SL2 // IsNormIdx3 Γ H ∧ P H} = (3 ^ d - 1) / 2 := by
  have hsub : ∀ φ : Γ →* MulZ3, (φ.ker.map Γ.subtype).subgroupOf Γ = φ.ker := by
    intro φ; ext g; simp [mem_subgroupOf]
  have hnz : ∀ {φ : Γ →* MulZ3}, φ ≠ 1 →
      ∃ g : Γ, toAdd (φ g) ≠ 0 := fun {φ} hφ => by
    by_contra h; exact hφ (mhom_ext fun x => not_ne_iff.mp fun hx => h ⟨x, hx⟩)
  have hker_norm : ∀ φ : Γ →* MulZ3, φ ≠ 1 → IsNormIdx3 Γ (φ.ker.map Γ.subtype) := fun φ hφ => by
    obtain ⟨g, hg⟩ := hnz hφ
    have hrange : φ.range = ⊤ := (eq_top_iff' _).mpr fun y =>
      ⟨g ^ (toAdd y * (toAdd (φ g))⁻¹).val, toAdd.injective (by
          rw [zmod3_smul, mul_assoc, inv_mul_cancel₀ hg, mul_one])⟩
    refine ⟨by rintro _ ⟨x, _, rfl⟩; exact x.2, by rw [hsub]; exact φ.normal_ker, ?_⟩
    change ((φ.ker.map Γ.subtype).subgroupOf Γ).index = 3
    rw [hsub, index_ker, hrange, card_top, card_fintype]; rfl
  have hex_hom : ∀ H, IsNormIdx3 Γ H →
      ∃ φ : Γ →* MulZ3, φ ≠ 1 ∧ H = φ.ker.map Γ.subtype := fun H hH => by
    let K : Subgroup Γ := H.subgroupOf Γ; have _ : K.Normal := hH.2.1
    have hKc : Nat.card (Γ ⧸ K) = 3 := hH.2.2; have _ : Fact (Nat.Prime 3) := ⟨prime_three⟩
    have _ : IsCyclic (Γ ⧸ K) := isCyclic_of_prime_card hKc
    obtain ⟨q0, hq0⟩ := IsCyclic.exists_generator (α := Γ ⧸ K)
    have hord : orderOf q0 = 3 := by rw [orderOf_eq_card_of_forall_mem_zpowers hq0, hKc]
    have hq3 : ∀ m : ℤ, q0 ^ m = q0 ^ (m : ZMod 3).val := fun m => by
      obtain ⟨t, ht⟩ : (3 : ℤ) ∣ ((m : ZMod 3).val : ℤ) - m := (zm_dvd _ 3).mp (by push_cast; simp)
      rw [← zpow_natCast, show ((m : ZMod 3).val : ℤ) = m + 3 * t by linarith, zpow_add, zpow_mul,
        show q0 ^ (3 : ℤ) = q0 ^ (3 : ℕ) from rfl, ← hord, pow_orderOf_eq_one, one_zpow, mul_one]
    have hex : ∀ q : Γ ⧸ K, ∃ k : ZMod 3, q0 ^ k.val = q := fun q =>
      let ⟨m, hm⟩ := hq0 q; ⟨(m : ZMod 3), (hq3 m).symm.trans hm⟩
    have huniq : ∀ a b : ZMod 3, q0 ^ a.val = q0 ^ b.val → a = b := fun a b heq => by
      have hd := orderOf_dvd_iff_zpow_eq_one.mpr
        (show q0 ^ ((a.val : ℤ) - b.val) = 1 by
          rw [zpow_sub, zpow_natCast, zpow_natCast, heq]; group)
      rw [hord] at hd; have := a.val_lt; have := b.val_lt; exact ZMod.val_injective 3 (by omega)
    let ψ : (Γ ⧸ K) →* MulZ3 :=
      { toFun := fun q => ofAdd (hex q).choose
        map_one' := toAdd.injective (huniq _ 0 (by simpa using (hex 1).choose_spec))
        map_mul' := fun q1 q2 => toAdd.injective (huniq _ _ (by
          have h := hq3 (((hex q1).choose.val : ℤ) + (hex q2).choose.val)
          push_cast [natCast_val] at h
          calc q0 ^ (hex (q1 * q2)).choose.val = q1 * q2 := (hex (q1 * q2)).choose_spec
            _ = q0 ^ (hex q1).choose.val * q0 ^ (hex q2).choose.val := by
              rw [(hex q1).choose_spec, (hex q2).choose_spec]
            _ = q0 ^ ((hex q1).choose + (hex q2).choose).val := by
              rw [← zpow_natCast, ← zpow_natCast, ← zpow_add, h])) }
    let φ := ψ.comp (QuotientGroup.mk' K)
    have hφ0 : ∀ g : Γ, φ g = 1 ↔ (g : Γ ⧸ K) = 1 := fun g =>
      ⟨fun hg => by simpa [show (hex g).choose = 0 from hg] using ((hex g).choose_spec).symm,
       fun hg => toAdd.injective
         (huniq _ 0 (by
           change q0 ^ (hex (g : Γ ⧸ K)).choose.val = _
           simpa [hg] using (hex (g : Γ ⧸ K)).choose_spec))⟩
    refine ⟨φ, fun h1 => ?_, le_antisymm ?_ ?_⟩
    · obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective K q0
      rw [← hg, show (QuotientGroup.mk' K g : Γ ⧸ K) = (g : Γ ⧸ K) from rfl,
        (hφ0 g).mp (congrArg (· g) h1), orderOf_one] at hord; omega
    · exact fun x hx => ⟨⟨x, hH.1 hx⟩, (hφ0 _).mpr ((QuotientGroup.eq_one_iff _).mpr hx), rfl⟩
    · rintro _ ⟨g, hg, rfl⟩; exact (QuotientGroup.eq_one_iff g).mp ((hφ0 g).mp hg)
  have hker_eq : ∀ φ1 φ2 : Γ →* MulZ3, φ1 ≠ 1 →
      (φ1.ker.map Γ.subtype = φ2.ker.map Γ.subtype ↔ φ1 = φ2 ∨ φ1 = φ2⁻¹) := fun φ1 φ2 hφ1 => by
    refine ⟨fun heq => ?_, ?_⟩
    · have hk : φ1.ker = φ2.ker := by rw [← hsub φ1, ← hsub φ2, heq]
      obtain ⟨g, hg⟩ := hnz hφ1; set a := toAdd (φ1 g); set b := toAdd (φ2 g)
      have hg2 : b ≠ 0 := fun h0 => hg (show g ∈ φ1.ker from hk.symm ▸ h0)
      have hrel : ∀ x, toAdd (φ2 x) = b * a⁻¹ * toAdd (φ1 x) := by
        intro x; set m := toAdd (φ1 x) * a⁻¹
        have h1 : x * (g ^ m.val)⁻¹ ∈ φ1.ker := toAdd.injective (by
          rw [map_mul, map_inv, toAdd_mul, toAdd_inv, zmod3_smul]
          rw [show m * a = toAdd (φ1 x) by
            dsimp [m]; rw [mul_assoc, inv_mul_cancel₀ hg, mul_one], add_neg_cancel, toAdd_one])
        have h2 : toAdd (φ2 (x * (g ^ m.val)⁻¹)) = 0 :=
          congrArg toAdd (show x * (g ^ m.val)⁻¹ ∈ φ2.ker from hk ▸ h1)
        rw [map_mul, map_inv, toAdd_mul, toAdd_inv, zmod3_smul, ← sub_eq_add_neg] at h2
        rw [sub_eq_zero.mp h2]; simp only [m]; ring
      have hab : b * a⁻¹ = 1 ∨ b * a⁻¹ = -1 := by
        have hc : b * a⁻¹ ≠ 0 := mul_ne_zero hg2 (inv_ne_zero hg)
        revert hc; generalize b * a⁻¹ = c; intro hc; fin_cases c
        · exact (hc rfl).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hab with h | h
      · exact Or.inl (mhom_ext fun x => toAdd.injective (by simp [hrel x, h]))
      · exact Or.inr (mhom_ext fun x => toAdd.injective
          (show _ = -toAdd (φ2 x) by simp [hrel x, h]))
    · rintro (rfl | rfl); · rfl
      congr 1; ext x; exact inv_eq_one
  let V := {φ : Γ →* MulZ3 // Q φ}; let Nz := {v : V // v.1 ≠ 1}
  let S := {H : Subgroup SL2 // IsNormIdx3 Γ H ∧ P H}
  have _ : Finite V := Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  let _ : Fintype V := Fintype.ofFinite V; let _ : Fintype Nz := Fintype.ofFinite Nz
  let toS : Nz → S := fun v => ⟨v.1.1.ker.map Γ.subtype, hker_norm _ v.2, (hQP _ v.2).mp v.1.2⟩
  have hsurj : Surjective toS := fun ⟨H, hn, hp⟩ =>
    let ⟨φ, hφ, he⟩ := hex_hom H hn; ⟨⟨⟨φ, (hQP φ hφ).mpr (he ▸ hp)⟩, hφ⟩, sub_ext he.symm⟩
  have _ : Finite S := Finite.of_surjective toS hsurj; let _ : Fintype S := Fintype.ofFinite S
  let _ : DecidableEq S := Classical.decEq S; let _ : DecidableEq Nz := Classical.decEq Nz
  let _ : DecidableEq V := Classical.decEq V
  have hcNz : Fintype.card Nz = 3 ^ d - 1 := by
    have hV : Fintype.card V = 3 ^ d := by rwa [← card_fintype]
    have h1 := Fintype.card_subtype_compl (fun v : V => v = ⟨1, hQ0⟩)
    have h2 : Fintype.card Nz = Fintype.card {v : V // ¬v = ⟨1, hQ0⟩} :=
      Fintype.card_congr (subtypeEquivRight fun _ =>
        not_congr ⟨fun h => sub_ext h, congrArg Subtype.val⟩)
    have h1u : Fintype.card {v : V // v = ⟨1, hQ0⟩} = 1 := Fintype.card_unique; omega
  have hfib : ∀ s : S, (univ.filter fun v : Nz => toS v = s).card = 2 := fun s => by
    obtain ⟨v0, rfl⟩ := hsurj s; let v1 : Nz := ⟨⟨v0.1.1⁻¹, hQinv _ v0.1.2⟩, inv_ne_one.mpr v0.2⟩
    have hne : v0 ≠ v1 := fun he => v0.2 (mhom_ext fun x => by
      have hx : toAdd (v0.1.1 x) = -toAdd (v0.1.1 x) := congrArg (fun w : Nz => toAdd (w.1.1 x)) he
      have h2 : (2 : ZMod 3) * toAdd (v0.1.1 x) = 0 := by linear_combination hx
      exact toAdd.injective ((mul_eq_zero.mp h2).resolve_left fun h => by cases h))
    suffices (univ.filter fun v : Nz => toS v = toS v0) = {v0, v1} by
      rw [this, card_pair hne]
    ext v; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    rw [show (toS v = toS v0) ↔ (v.1.1.ker.map Γ.subtype = v0.1.1.ker.map Γ.subtype)
      from Subtype.ext_iff, hker_eq _ _ v.2]
    exact ⟨fun h => h.imp (fun e => sub_ext (sub_ext e)) (fun e => sub_ext (sub_ext e)),
      fun h => h.imp (congrArg fun w : Nz => w.1.1) (congrArg fun w : Nz => w.1.1)⟩
  have hm := Finset.card_eq_sum_card_fiberwise (f := toS) (s := univ) (t := univ)
    (fun _ _ => mem_univ _)
  simp only [card_univ, hfib, sum_const, smul_eq_mul] at hm
  rw [card_fintype]; exact (Nat.div_eq_of_eq_mul_left zero_lt_two (hcNz.symm.trans hm)).symm
private lemma char3_cube {Γ : Subgroup SL2} (φ : Γ →* MulZ3) (g : Γ) : φ (g ^ 3) = 1 :=
  toAdd.injective (by
    rw [map_pow, toAdd_pow, toAdd_one, nsmul_eq_mul]; exact zero_mul _)
private lemma char3_zpow3 {Γ : Subgroup SL2}
    (φ : Γ →* MulZ3) (g : Γ) (k : ℤ) : φ (g ^ (3 * k)) = 1 := by
  rw [zpow_mul, map_zpow, show g ^ (3 : ℤ) = g ^ (3 : ℕ) from rfl, char3_cube, one_zpow]
private lemma char3_neg1 {Γ : Subgroup SL2} (φ : Γ →* MulZ3) (hneg : (-1 : SL2) ∈ Γ) :
    φ ⟨-1, hneg⟩ = 1 := by
  have h := char3_cube φ ⟨-1, hneg⟩
  rwa [show (⟨-1, hneg⟩ : Γ) ^ 3 = ⟨-1, hneg⟩ from sub_ext (by simp [pow_three])] at h
private lemma char3_comm {Γ : Subgroup SL2}
    (φ : Γ →* MulZ3) (a b : Γ) : φ (a * b * a⁻¹ * b⁻¹) = 1 :=
  toAdd.injective (by simp only [map_mul, map_inv, toAdd_mul, toAdd_inv, toAdd_one]; ring)
private lemma m_T (k : ℕ) : mMod k T 1 1 0 1 :=
  ⟨by simp [T], by simp [T],
   by simp [T], by simp [T]⟩
private lemma m_lPar (k m : ℕ) : mMod k (lowerParabolic m) 1 0 (m : ℤ) 1 := by
  have hc := lPar_c m
  exact ⟨by simp [mat_at hc 0 0], by simp [mat_at hc 0 1],
    by simp [mat_at hc 1 0], by simp [mat_at hc 1 1]⟩
private lemma m_1mul {d : ℕ} {g1 g2 : SL2} (h1 : mMod d g1 1 0 0 1) (h2 : mMod d g2 1 0 0 1) :
    mMod d (g1 * g2) 1 0 0 1 :=
  m_cgr (m_mul h1 h2) (by simp) (by simp) (by simp) (by simp)
private lemma m_1z {d : ℕ} {g : SL2} (h : mMod d g 1 0 0 1) (k : ℤ) : mMod d (g ^ k) 1 0 0 1 := by
  simpa using m_loz (m := 0) (by simpa using h) k
private lemma T_mem_G0 (N : ℕ) : T ∈ Gamma0 N := by
  rw [Gamma0_mem]; change ((0 : ℤ) : ZMod N) = 0; simp
private lemma cube_1_add_9 (e : ℕ) (he : 2 ≤ e) (k : ℤ) :
    ∃ x : ℤ, ((3 ^ e : ℕ) : ℤ) ∣ (1 + 3 * x) ^ 3 - (1 + 9 * k) := by
  induction e, he using Nat.le_induction with
  | base => exact ⟨0, -k, by ring⟩
  | succ e he ih =>
    obtain ⟨x, q, hq⟩ := ih; set t : ℤ := ((3 ^ (e - 2) : ℕ) : ℤ)
    have h3t : 9 * t = ((3 ^ e : ℕ) : ℤ) := by
      push_cast [t]; rw [show (9 : ℤ) = 3 ^ 2 by norm_num, ← pow_add]; congr 1; omega
    refine ⟨x - t * q, -q * (2 * x + 3 * x ^ 2) + t * q ^ 2 * (1 + 3 * x) - t ^ 2 * q ^ 3, ?_⟩
    push_cast [pow_succ] at hq h3t ⊢
    linear_combination hq + (-q * (1 + 6 * x + 9 * x ^ 2) +
      3 * t * q ^ 2 * (1 + 3 * x) - 3 * t ^ 2 * q ^ 3) * h3t
private lemma ch3_cl {p d1 : ℕ} (φ : Gamma0 (3 * p) →* MulZ3)
    {U V : SL2}
    (hU0 : U ∈ Gamma0 (3 * p)) (hV0 : V ∈ Gamma0 (3 * p))
    (hU1 : mMod d1 U 1 0 0 1) (hV1 : mMod d1 V 1 0 0 1)
    (hφU : φ ⟨U, hU0⟩ = 1) (hφV : φ ⟨V, hV0⟩ = 1)
    {δ : SL2}
    (hδ : δ ∈ Subgroup.closure ({U, V} : Set SL2)) :
    ∃ hδ0 : δ ∈ Gamma0 (3 * p), mMod d1 δ 1 0 0 1 ∧ φ ⟨δ, hδ0⟩ = 1 := by
  refine closure_induction ?_ ?_ ?_ ?_ hδ
  · rintro g (rfl | rfl); exacts [⟨hU0, hU1, hφU⟩, ⟨hV0, hV1, hφV⟩]
  · exact ⟨Subgroup.one_mem _, m_one d1, map_one φ⟩
  · rintro x y _ _ ⟨hx0, hx1, hφx⟩ ⟨hy0, hy1, hφy⟩
    exact ⟨sg_mul _ hx0 hy0, m_1mul hx1 hy1,
      by change φ (⟨x, hx0⟩ * ⟨y, hy0⟩) = 1; rw [map_mul, hφx, hφy, one_mul]⟩
  · rintro x _ ⟨hx0, hx1, hφx⟩
    exact ⟨sg_inv _ hx0, m_cgr (m_inv hx1) (by simp) (by simp) (by simp) (by simp),
      by change φ (⟨x, hx0⟩⁻¹) = 1; rw [map_inv, hφx, inv_one]⟩
private lemma isol_UV {p d1 d2 m0 : ℕ} (hcop : Coprime d1 d2) (h3 : ¬3 ∣ d2)
    (hm : 3 * p ∣ d1 * m0) :
    ∃ (U V : SL2)
      (hU : U ∈ Gamma0 (3 * p)) (hV : V ∈ Gamma0 (3 * p)), mMod d1 U 1 0 0 1 ∧ mMod d1 V 1 0 0 1 ∧
      mMod d2 U 1 1 0 1 ∧ mMod d2 V 1 0 (m0 : ℤ) 1 ∧
      ∀ φ : Gamma0 (3 * p) →* MulZ3, φ ⟨U, hU⟩ = 1 ∧ φ ⟨V, hV⟩ = 1 := by
  obtain ⟨r3, s3, hr3⟩ := (coprime_three h3).isCoprime; obtain ⟨u, v, huv⟩ := hcop.isCoprime
  obtain ⟨q, hq⟩ : (d2 : ℤ) ∣ 3 * (r3 * u * d1) - 1 :=
    ⟨-s3 * u * d1 - v, by linear_combination u * d1 * hr3 + huv⟩
  let U0 := T ^ (r3 * u * (d1 : ℤ)); let V0 := lowerParabolic (d1 * m0) ^ (r3 * u)
  have hU0 : U0 ∈ Gamma0 (3 * p) := sg_zpow _ (T_mem_G0 _) _
  have hV0 : V0 ∈ Gamma0 (3 * p) := sg_zpow _
    (Gamma0_mem.mpr ((zm_dvd _ _).mpr (by
      rw [show lowerParabolic (d1 * m0) 1 0 = ↑(d1 * m0) from
        mat_at (lPar_c _) 1 0]
      exact nc_dvd hm))) _
  have hU3 : U0 ^ 3 = T ^ (3 * (r3 * u * (d1 : ℤ))) := by
    rw [← zpow_natCast, ← zpow_mul]; congr 1; ring
  have hV3 : V0 ^ 3 = lowerParabolic (d1 * m0) ^ (3 * (r3 * u)) := by
    rw [← zpow_natCast, ← zpow_mul]; congr 1; ring
  refine ⟨U0 ^ 3, V0 ^ 3, sg_pow _ hU0 3, sg_pow _ hV0 3, ?_, ?_, ?_, ?_,
    fun φ => ⟨char3_cube φ ⟨U0, hU0⟩, char3_cube φ ⟨V0, hV0⟩⟩⟩
  · rw [hU3]; exact m_cgr (m_upz (m_T d1) _)
      (by simp) ⟨3 * r3 * u, by ring⟩ (by simp) (by simp)
  · rw [hV3]; exact m_cgr (m_loz (m_lPar d1 _) _)
      (by simp) (by simp) ⟨m0 * (3 * (r3 * u)), by push_cast; ring⟩ (by simp)
  · rw [hU3]; exact m_cgr (m_upz (m_T d2) _)
      (by simp) ⟨q, hq⟩ (by simp) (by simp)
  · rw [hV3]; exact m_cgr (m_loz (m_lPar d2 _) _)
      (by simp) (by simp) ⟨m0 * q, by push_cast; linear_combination (m0 : ℤ) * hq⟩ (by simp)
private lemma iso_p_lift {p d1 b : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (_hb : 1 ≤ b)
    (hcop : Coprime d1 (p ^ b)) (h3d : 3 ∣ d1)
    (φ : Gamma0 (3 * p) →* MulZ3)
    {γ : SL2} (hγ : γ ∈ Gamma1 p) :
    ∃ (δ : _) (hδ : δ ∈ Gamma0 (3 * p)),
      mMod d1 δ 1 0 0 1 ∧ mMod (p ^ b) δ (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1) ∧ φ ⟨δ, hδ⟩ = 1 := by
  have h3p : ¬3 ∣ p ^ b := fun hd =>
    hp3 (((dvd_prime hp).mp (prime_three.dvd_of_dvd_pow hd)).resolve_left (by omega)).symm
  obtain ⟨U, V, hU0, hV0, hU1, hV1, hU2, hV2, hφUV⟩ :=
    isol_UV (p := p) (m0 := p) hcop h3p (Nat.mul_dvd_mul h3d dvd_rfl)
  obtain ⟨δ, hδP, hδ2⟩ := wh_dvd (M := p) (ℓ := p) (e := b) hp
    (sub_sclosure (Set.mem_insert U _)) (sub_sclosure (Set.mem_insert_of_mem U (Set.mem_singleton
      V))) hU2 hV2 dvd_rfl hγ
  obtain ⟨hδ0, hδ1, hφδ⟩ := ch3_cl φ hU0 hV0 hU1 hV1 (hφUV φ).1 (hφUV φ).2 (by simpa using hδP)
  exact ⟨δ, hδ0, hδ1, hδ2, hφδ⟩
private lemma cop3_prime {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) : Coprime 3 p :=
  coprime_three fun hd =>
    hp3 (((dvd_prime hp).mp hd).resolve_left (by omega)).symm
private lemma padic_split {p N : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hN : N ≠ 0) :
    ∃ a b K : ℕ, 2 ≤ a ∧ 1 ≤ b ∧ ¬3 ∣ K ∧ ¬p ∣ K ∧ N ∣ 3 ^ a * p ^ b * K := by
  set L := Nat.lcm (9 * p) N; have hL : L ≠ 0 := lcm_ne_zero (mul_ne_zero (by omega) hp.ne_zero) hN
  have _ : Fact (Nat.Prime 3) := ⟨prime_three⟩; have _ : Fact p.Prime := ⟨hp⟩
  set a := padicValNat 3 L; set b := padicValNat p L
  obtain ⟨K, hK⟩ := ((cop3_prime hp hp3).pow a b).mul_dvd_of_dvd_of_dvd
    (pow_padicValNat_dvd : 3 ^ a ∣ L) pow_padicValNat_dvd
  have h9p : 9 * p ∣ L := Nat.dvd_lcm_left _ _
  refine ⟨a, b, K, (padicValNat_dvd_iff_le hL).mp (dvd_trans (dvd_mul_right 9 p) h9p),
    (padicValNat_dvd_iff_le hL).mp (by simpa using dvd_trans (dvd_mul_left p 9) h9p),
    fun hd => Nat.not_succ_le_self a ((padicValNat_dvd_iff_le hL).mp
      ⟨p ^ b * (K / 3), by
        have h := Nat.mul_div_cancel' hd; calc L = 3 ^ a * p ^ b * (3 * (K / 3)) := by rw [hK, h]
        _ = 3 ^ (a + 1) * (p ^ b * (K / 3)) := by rw [pow_succ]; ring⟩),
    fun hd => Nat.not_succ_le_self b ((padicValNat_dvd_iff_le hL).mp
      ⟨3 ^ a * (K / p), by
        have h := Nat.mul_div_cancel' hd; calc L = 3 ^ a * p ^ b * (p * (K / p)) := by rw [hK, h]
        _ = p ^ (b + 1) * (3 ^ a * (K / p)) := by rw [pow_succ]; ring⟩),
    hK ▸ Nat.dvd_lcm_right _ _⟩
private lemma cong_9p {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (φ : Gamma0 (3 * p) →* MulZ3) {N : ℕ} (hN : N ≠ 0)
    (hkills : ∀ (γ) (hγ : γ ∈ Gamma0 (3 * p)), γ ∈ Gamma N → φ ⟨γ, hγ⟩ = 1)
    (γ : SL2) (hγ0 : γ ∈ Gamma0 (3 * p))
    (hγ9p : γ ∈ Gamma (9 * p)) : φ ⟨γ, hγ0⟩ = 1 := by
  obtain ⟨a, b, K, ha2, hb1, hK3, hKp, hNdvd⟩ := padic_split hp hp3 hN
  have hc3p := cop3_prime hp hp3; have hc3K := (coprime_three hK3).pow_left a
  have hcpK := (hp.coprime_iff_not_dvd.mpr hKp).pow_left b
  have h3_3a : 3 ∣ 3 ^ a := dvd_pow_self 3 (by omega)
  have hp_pb : p ∣ p ^ b := dvd_pow_self p (by omega); rw [Gamma_mem] at hγ9p
  have f0 : ∀ {x : ℤ}, (x : ZMod (9 * p)) = 0 → ((9 * p : ℕ) : ℤ) ∣ x := fun hx =>
    (zm_dvd _ _).mp hx
  have hdvd9p : mMod (9 * p) γ 1 0 0 1 :=
    ⟨f0 (by push_cast; rw [hγ9p.1, sub_self]), by simpa using f0 hγ9p.2.1,
     by simpa using f0 hγ9p.2.2.1, f0 (by push_cast; rw [hγ9p.2.2.2, sub_self])⟩
  have h1_3 : ∃ (δ : _) (hδ : δ ∈ Gamma0 (3 * p)),
      mMod (p ^ b * K) δ 1 0 0 1 ∧ mMod (3 ^ a) δ (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1) ∧
      φ ⟨δ, hδ⟩ = 1 := by
    obtain ⟨u, v, huv⟩ := ((hc3p.pow a b).mul_right hc3K).symm.isCoprime
    set m : ℤ := u * ↑(p ^ b * K)
    obtain ⟨qm, hqm⟩ : ((3 ^ a : ℕ) : ℤ) ∣ m - 1 := ⟨-v, by simp only [m]; linarith⟩
    let U3 := T ^ m; let V3 := lowerParabolic (3 * (p ^ b * K)) ^ u
    have hU0 : U3 ∈ Gamma0 (3 * p) := sg_zpow _ (T_mem_G0 _) m
    have hV0 : V3 ∈ Gamma0 (3 * p) := sg_zpow _
      (Gamma0_mem.mpr ((zm_dvd _ _).mpr (by
        rw [show lowerParabolic (3 * (p ^ b * K)) 1 0 = ↑(3 * (p ^ b * K)) from
          mat_at (lPar_c _) 1 0]
        exact nc_dvd (Nat.mul_dvd_mul_left 3 (dvd_mul_of_dvd_left hp_pb K))))) u
    have hU1 : mMod (p ^ b * K) U3 1 0 0 1 := m_cgr
      (m_upz (m_T _) m) (by simp) ⟨u, by simp [m]; ring⟩ (by simp) (by simp)
    have hU2 : mMod (3 ^ a) U3 1 1 0 1 := m_cgr
      (m_upz (m_T _) m) (by simp) ⟨qm, hqm⟩ (by simp) (by simp)
    have hV1 : mMod (p ^ b * K) V3 1 0 0 1 := m_cgr
      (m_loz (m_lPar _ _) u)
      (by simp) (by simp) ⟨3 * u, by push_cast; ring⟩ (by simp)
    have hV2 : mMod (3 ^ a) V3 1 0 3 1 := m_cgr
      (m_loz (m_lPar _ _) u)
      (by simp) (by simp) ⟨3 * qm, by push_cast [m] at hqm ⊢; linear_combination 3 * hqm⟩ (by simp)
    have hγ9 := m_dvd (dvd_mul_right 9 p) hdvd9p
    obtain ⟨ka, hka⟩ := hγ9.1; obtain ⟨kb, hkb⟩ := hγ9.2.1; obtain ⟨kc, hkc⟩ := hγ9.2.2.1
    obtain ⟨x, q1, hq1⟩ := cube_1_add_9 a ha2 ka
    obtain ⟨rx, q2, hq2⟩ := int_inv_mod (coprime_1_add (ℓ := 3) (e := a) x)
    let Dx := U3 ^ x * V3 * U3 ^ (-x * rx) * V3 ^ (-(1 + 3 * x))
    have hDx0 : Dx ∈ Gamma0 (3 * p) := sg_mul _ (sg_mul _ (sg_mul _
        (sg_zpow _ hU0 _) hV0) (sg_zpow _ hU0 _)) (sg_zpow _ hV0 _)
    have hDx2 := wh_diag (ℓ := 3) (e := a) hU2 hV2 x rx ⟨q2, hq2⟩
    have hDx1 : mMod (p ^ b * K) Dx 1 0 0 1 := m_1mul (m_1mul (m_1mul
        (m_1z hU1 _) hV1) (m_1z hU1 _)) (m_1z hV1 _)
    set r := rx ^ 3; set w := 1 + 3 * x
    have hae : γ 0 0 = 1 + 9 * ka := by push_cast at hka; linarith
    have hbe : γ 0 1 = 9 * kb := by push_cast at hkb; linarith
    have hce : γ 1 0 = 9 * kc := by push_cast at hkc; linarith
    have hq : γ 0 0 * r - 1 = ((3 ^ a : ℕ) : ℤ) * (-r * q1 + (w ^ 2 * rx ^ 2 + w * rx + 1) * q2) :=
      by
      push_cast at hq1 hq2 ⊢
      have h1 : 1 + 9 * ka = w ^ 3 - (3 : ℤ) ^ a * q1 := by linarith [hq1]
      have h2 : w * rx - 1 = (3 : ℤ) ^ a * q2 := by linarith [hq2]
      rw [hae, h1]; dsimp only [r]; linear_combination (w ^ 2 * rx ^ 2 + w * rx + 1) * h2
    have hD3 : mMod (3 ^ a) (Dx ^ 3) (γ 0 0) 0 0 r := by
      rw [show Dx ^ 3 = Dx * Dx * Dx by simp [pow_succ, mul_assoc]]
      exact m_cgr (m_mul (m_mul hDx2 hDx2) hDx2)
        ⟨q1, by rw [hae]; simpa [pow_three, mul_assoc] using hq1⟩
        (by simp) (by simp) ⟨0, by simp [r]; ring⟩
    let δ := V3 ^ (3 * (kc * r)) * Dx ^ 3 * U3 ^ (3 * (3 * kb * r))
    have hδ0 : δ ∈ Gamma0 (3 * p) := sg_mul _
      (sg_mul _ (sg_zpow _ hV0 _) (sg_pow _ hDx0 3))
      (sg_zpow _ hU0 _)
    refine ⟨δ, hδ0, m_1mul (m_1mul (m_1z hV1 _) (by simpa using m_1z hDx1 3)) (m_1z hU1 _), ?_, ?_⟩
    · set q := -r * q1 + (w ^ 2 * rx ^ 2 + w * rx + 1) * q2; have hdet := det_eq γ
      refine m_cgr (m_mul (m_mul (m_loz hV2 _) hD3) (m_upz hU2 _))
        (by simp) ⟨9 * kb * q, by rw [hbe]; linear_combination 9 * kb * hq⟩
        ⟨9 * kc * q, by rw [hce]; linear_combination 9 * kc * hq⟩
        ⟨(9 * kc * (9 * kb) * r + γ 1 1) * q, ?_⟩
      rw [hbe, hce] at hdet; linear_combination (9 * kc * (9 * kb) * r + γ 1 1) * hq - r * hdet
    · change φ (⟨V3, hV0⟩ ^ (3 * (kc * r)) * ⟨Dx, hDx0⟩ ^ 3 * ⟨U3, hU0⟩ ^ (3 * (3 * kb * r))) = 1
      rw [map_mul, map_mul, char3_zpow3, char3_cube, char3_zpow3, one_mul, one_mul]
  have hγp1 : γ ∈ Gamma1 p := by
    have hm := m_dvd (dvd_mul_left p 9) hdvd9p
    have t1 : ∀ {x : ℤ}, (p : ℤ) ∣ x - 1 → (x : ZMod p) = 1 := fun {x} hx =>
      sub_eq_zero.mp (by simpa using (zm_dvd (x - 1) p).mpr hx)
    exact (Gamma1_mem p γ).mpr ⟨t1 hm.1, t1 hm.2.2.2, (zm_dvd _ p).mpr (by simpa using hm.2.2.1)⟩
  obtain ⟨δp, hδp0, hδp1, hδp2, hφp⟩ := iso_p_lift hp hp3 hb1
    ((hc3p.symm.pow b a).mul_right hcpK).symm (dvd_mul_of_dvd_left h3_3a K) φ hγp1
  have h1_K : ∃ (δ : _) (hδ : δ ∈ Gamma0 (3 * p)),
      mMod (3 ^ a * p ^ b) δ 1 0 0 1 ∧ mMod K δ (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1) ∧
      φ ⟨δ, hδ⟩ = 1 := by
    obtain ⟨U, V, hU0, hV0, hU1, hV1, hU2, hV2, hφUV⟩ :=
      isol_UV (p := p) (m0 := 1) (hc3K.mul_left hcpK) hK3
        (by simpa using Nat.mul_dvd_mul h3_3a hp_pb)
    rw [Nat.cast_one] at hV2; set PK := Subgroup.closure ({U, V} : Set SL2)
    have hUP : U ∈ PK := sub_sclosure (by simp); have hVP : V ∈ PK := sub_sclosure (by simp)
    have hgen : ∃ δ ∈ PK, mMod K δ (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1) := by
      have hmem : γ ∈ Subgroup.closure ({S, T} : Set _) := by
        change γ ∈ Subgroup.closure _; rw [SpecialLinearGroup.SL2Z_generators]; trivial
      refine closure_induction ?_ ?_ ?_ ?_ hmem
      · rintro g (rfl | rfl)
        · refine ⟨U⁻¹ * V * U⁻¹, PK.mul_mem (PK.mul_mem (PK.inv_mem hUP) hVP) (PK.inv_mem hUP),
            m_cgr (m_mul (m_mul (m_inv hU2) hV2) (m_inv hU2)) ?_ ?_ ?_ ?_⟩ <;> simp [S]
        · exact ⟨U, hUP, m_cgr hU2 (by simp [T]) (by simp [T]) (by simp [T]) (by simp [T])⟩
      · exact ⟨1, PK.one_mem, m_one K⟩
      · rintro w1 w2 _ _ ⟨η1, h1P, h1⟩ ⟨η2, h2P, h2⟩; have hm := m_mul h1 h2
        have hw : ∀ i j, (w1 * w2) i j = w1 i 0 * w2 0 j + w1 i 1 * w2 1 j := fun i j => by
          simp [mul_apply, sum_univ_two]
        exact ⟨η1 * η2, PK.mul_mem h1P h2P, by rw [hw]; exact hm.1, by rw [hw]; exact hm.2.1,
          by rw [hw]; exact hm.2.2.1, by rw [hw]; exact hm.2.2.2⟩
      · rintro w _ ⟨η, hP, h⟩
        have hwi : (w⁻¹).1 = !![w 1 1, -w 0 1; -w 1 0, w 0 0] :=
          (SL2_coe_inv w).trans (adjugate_fin_two w.1)
        have hi := m_inv h
        exact ⟨η⁻¹, PK.inv_mem hP,
          by rw [show w⁻¹ 0 0 = w 1 1 from mat_at hwi 0 0]; exact hi.1,
          by rw [show w⁻¹ 0 1 = -w 0 1 from mat_at hwi 0 1]; exact hi.2.1,
          by rw [show w⁻¹ 1 0 = -w 1 0 from mat_at hwi 1 0]; exact hi.2.2.1,
          by rw [show w⁻¹ 1 1 = w 0 0 from mat_at hwi 1 1]; exact hi.2.2.2⟩
    obtain ⟨δ, hδP, hδ2⟩ := hgen
    obtain ⟨hδ0, hδ1, hφδ⟩ := ch3_cl φ hU0 hV0 hU1 hV1 (hφUV φ).1 (hφUV φ).2 hδP
    exact ⟨δ, hδ0, hδ1, hδ2, hφδ⟩
  obtain ⟨δ3, hδ30, hδ31, hδ32, hφ3⟩ := h1_3; obtain ⟨δK, hδK0, hδK1, hδK2, hφK⟩ := h1_K
  let δ := δ3 * δp * δK; have hδ0 := sg_mul _ (sg_mul _ hδ30 hδp0) hδK0
  have hL : mMod (3 ^ a * p ^ b * K) δ (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1) :=
    m_crt (hc3K.mul_left hcpK) (m_crt (hc3p.pow a b) (m_cgr (m_mul (m_mul hδ32
        (m_dvd (dvd_mul_right _ _) hδp1))
        (m_dvd (dvd_mul_right _ _) hδK1)) (by simp) (by simp) (by simp) (by simp))
      (m_cgr (m_mul (m_mul (m_dvd (dvd_mul_right _ _) hδ31) hδp2)
        (m_dvd (dvd_mul_left _ _) hδK1)) (by simp) (by simp) (by simp) (by simp)))
      (m_cgr (m_mul (m_mul (m_dvd (dvd_mul_left _ _) hδ31) (m_dvd (dvd_mul_left _ _) hδp1))
        hδK2) (by simp) (by simp) (by simp) (by simp))
  have hε0 := sg_mul _ (sg_inv _ hδ0) hγ0
  rw [show (⟨γ, hγ0⟩ : Gamma0 (3 * p)) =
      ⟨δ3, hδ30⟩ * ⟨δp, hδp0⟩ * ⟨δK, hδK0⟩ * ⟨δ⁻¹ * γ, hε0⟩ from sub_ext (by simp [δ, mul_assoc]),
    map_mul, map_mul, map_mul, hφ3, hφp, hφK, hkills _ hε0 (m_Gam
      (m_dvd hNdvd hL)), one_mul, one_mul, one_mul]
private lemma entry_mod3_3p {p : ℕ} (g : Gamma0 (3 * p)) :
    g.1 1 0 = 3 * (g.1 1 0 / 3) ∧ (g.1 0 0 : ZMod 3) * (g.1 1 1 : ZMod 3) = 1 ∧
      (g.1 0 0 : ZMod 3) ≠ 0 ∧ (g.1 0 0 : ZMod 3) ^ 2 = 1 := by
  have hc : g.1 1 0 = 3 * (g.1 1 0 / 3) := (mul_ediv_cancel'
    (dvd_trans (dvd_mul_right 3 (p : ℤ)) ((zm_dvd _ (3 * p)).mp (Gamma0_mem.mp g.2)))).symm
  have h1 : ((g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 : ℤ) : ZMod 3) = 1 := by
    rw [det_eq g.1, Int.cast_one]
  rw [hc] at h1; push_cast at h1
  have h2 : (g.1 0 0 : ZMod 3) * (g.1 1 1 : ZMod 3) = 1 := by
    simpa [show (3 : ZMod 3) = 0 from rfl] using h1
  have h3 : (g.1 0 0 : ZMod 3) ≠ 0 := fun h0 => by rw [h0, zero_mul] at h2; cases h2
  refine ⟨hc, h2, h3, ?_⟩; have : Fact (Nat.Prime 3) := ⟨prime_three⟩
  simpa using ZMod.pow_card_sub_one_eq_one h3
private def lvl9 (p : ℕ) : Gamma0 (3 * p) →* Multiplicative (ZMod 3 × ZMod 3) where
  toFun γ := ofAdd
    (((γ.1 0 0 * γ.1 0 1 : ℤ) : ZMod 3), ((γ.1 0 0 * (γ.1 1 0 / 3) : ℤ) : ZMod 3))
  map_one' := by change (((1 * 0 : ℤ) : ZMod 3), ((1 * (0 / 3) : ℤ) : ZMod 3)) = (0, 0); simp
  map_mul' γ1 γ2 := by
    obtain ⟨hc1, hd1, _, hs1⟩ := entry_mod3_3p γ1; obtain ⟨hc2, hd2, _, hs2⟩ := entry_mod3_3p γ2
    have hm : ∀ i j, (γ1 * γ2).1 i j = γ1.1 i 0 * γ2.1 0 j + γ1.1 i 1 * γ2.1 1 j := fun i j => by
      change (γ1.1.1 * γ2.1.1) i j = _; simp [mul_apply, sum_univ_two]
    have hm10 : (γ1 * γ2).1 1 0 / 3 = (γ1.1 1 0 / 3) * γ2.1 0 0 + γ1.1 1 1 * (γ2.1 1 0 / 3) := by
      rw [show (γ1 * γ2).1 1 0 = 3 * ((γ1.1 1 0 / 3) * γ2.1 0 0 + γ1.1 1 1 * (γ2.1 1 0 / 3)) by
        linear_combination hm 1 0 + γ2.1 0 0 * hc1 + γ1.1 1 1 * hc2,
        Int.mul_ediv_cancel_left _ (by omega)]
    have ha : (((γ1 * γ2).1 0 0 : ℤ) : ZMod 3) = (γ1.1 0 0 : ZMod 3) * (γ2.1 0 0 : ZMod 3) := by
      rw [hm 0 0, hc2]; push_cast; simp [show (3 : ZMod 3) = 0 from rfl]
    change ((((γ1 * γ2).1 0 0 * (γ1 * γ2).1 0 1 : ℤ) : ZMod 3),
      (((γ1 * γ2).1 0 0 * ((γ1 * γ2).1 1 0 / 3) : ℤ) : ZMod 3)) = _
    apply Prod.ext <;> dsimp only <;> rw [Int.cast_mul, ha]
    · change _ = (γ1.1 0 0 * γ1.1 0 1 : ℤ) + ((γ2.1 0 0 * γ2.1 0 1 : ℤ) : ZMod 3)
      rw [hm 0 1]; push_cast
      linear_combination (γ2.1 0 0 : ZMod 3) * (γ2.1 0 1 : ZMod 3) * hs1 +
        (γ1.1 0 0 : ZMod 3) * (γ1.1 0 1 : ZMod 3) * hd2
    · change _ = (γ1.1 0 0 * (γ1.1 1 0 / 3) : ℤ) + ((γ2.1 0 0 * (γ2.1 1 0 / 3) : ℤ) : ZMod 3)
      rw [hm10]; push_cast
      linear_combination (γ1.1 0 0 : ZMod 3) * ((γ1.1 1 0 / 3 : ℤ) : ZMod 3) * hs2 +
        (γ2.1 0 0 : ZMod 3) * ((γ2.1 1 0 / 3 : ℤ) : ZMod 3) * hd1
private lemma ch3_ker9 {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (φ : Gamma0 (3 * p) →* MulZ3)
    (hk9p : ∀ (γ) (hγ : γ ∈ Gamma0 (3 * p)), γ ∈ Gamma (9 * p) → φ ⟨γ, hγ⟩ = 1)
    {γ : Gamma0 (3 * p)}
    (h9 : lvl9 p γ = 1) (hp1 : (γ.1 1 1 : ZMod p) = 1) : φ γ = 1 := by
  have _ : Fact p.Prime := ⟨hp⟩; let g := γ ^ 4
  have hφg : φ γ = φ g := by rw [show g = γ ^ 3 * γ from rfl, map_mul, char3_cube, one_mul]
  rw [hφg]
  have h9g : lvl9 p g = 1 := by simp [g, h9]
  obtain ⟨π, hπ, _⟩ := unit_hom_G0 p
  have hpg : (g.1 1 1 : ZMod p) = 1 := by
    have h4 := congrArg Units.val (map_pow π γ 4); rw [val_pow, hπ γ, hp1, hπ g] at h4
    simpa using h4
  have hm3 : ∀ x y : Gamma0 (3 * p),
      (((x * y).1 0 0 : ℤ) : ZMod 3) = (x.1 0 0 : ZMod 3) * (y.1 0 0 : ZMod 3) := fun x y => by
    have hm : (x * y).1 0 0 = x.1 0 0 * y.1 0 0 + x.1 0 1 * y.1 1 0 := by
      change (x.1.1 * y.1.1) 0 0 = _; simp [mul_apply, sum_univ_two]
    rw [hm, (entry_mod3_3p y).1]; push_cast; simp [show (3 : ZMod 3) = 0 from rfl]
  have ha1 : (g.1 0 0 : ZMod 3) = 1 := by
    have h2 : ((γ * γ).1 0 0 : ZMod 3) = 1 := by rw [hm3, ← sq, (entry_mod3_3p γ).2.2.2]
    rw [show g = (γ * γ) * (γ * γ) by simp [g, pow_succ, mul_assoc], hm3, h2, mul_one]
  obtain ⟨ka, hka⟩ : (3 : ℤ) ∣ g.1 0 0 - 1 := (zm_dvd _ 3).mp (by push_cast; simp [ha1])
  obtain ⟨kb, hkb⟩ : (3 : ℤ) ∣ g.1 0 1 := (zm_dvd _ 3).mp (by
    have h := congrArg (fun x => (toAdd x).1) h9g
    simpa [lvl9, ha1] using h)
  obtain ⟨kc, hkc⟩ : (9 : ℤ) ∣ g.1 1 0 := by
    obtain ⟨t, ht⟩ : (3 : ℤ) ∣ g.1 1 0 / 3 := (zm_dvd _ 3).mp (by
      have h := congrArg (fun x => (toAdd x).2) h9g
      simpa [lvl9, ha1] using h)
    exact ⟨t, by have := (entry_mod3_3p g).1; linarith⟩
  have hcop9p : Coprime 9 p := (cop3_prime hp hp3).pow_left 2
  obtain ⟨u, v, huv⟩ := hcop9p.symm.isCoprime; let U9 := T ^ (u * (p : ℤ))
  let V9 := lowerParabolic (3 * p) ^ u; have hU0 : U9 ∈ Gamma0 (3 * p) := sg_zpow _ (T_mem_G0 _) _
  have hV0 : V9 ∈ Gamma0 (3 * p) := sg_zpow _ (lowerPar_mem _) u
  have hU_p : mMod p U9 1 0 0 1 := m_cgr
    (m_upz (m_T p) _) (by simp) ⟨u, by ring⟩ (by simp) (by simp)
  have hU_9 : mMod 9 U9 1 1 0 1 := m_cgr
    (m_upz (m_T 9) _) (by simp) ⟨-v, by linarith⟩ (by simp) (by simp)
  have hV_p : mMod p V9 1 0 0 1 := m_cgr
    (m_loz (m_lPar p _) u)
    (by simp) (by simp) ⟨3 * u, by push_cast; ring⟩ (by simp)
  have hV_9 : mMod 9 V9 1 0 3 1 := m_cgr
    (m_loz (m_lPar 9 _) u)
    (by simp) (by simp) ⟨-3 * v, by push_cast at huv ⊢; linarith⟩ (by simp)
  let D4 := U9 * V9 * U9⁻¹ * V9⁻¹ * U9 ^ 3
  have hD0 := sg_mul _ (sg_mul _ (sg_mul _ (sg_mul _ hU0 hV0) (sg_inv _ hU0)) (sg_inv _ hV0))
    (sg_pow _ hU0 3)
  have hD_p : mMod p D4 1 0 0 1 := m_1mul
    (m_1mul (m_1mul (m_1mul hU_p hV_p)
      (by simpa using m_1z hU_p (-1))) (by simpa using m_1z hV_p (-1)))
    (by simpa using m_1z hU_p 3)
  have hD_9 : mMod 9 D4 4 0 0 7 := by
    have h2 := m_upz hU_9 3; rw [zpow_ofNat] at h2
    refine m_cgr (m_mul (m_mul (m_mul (m_mul hU_9 hV_9) (m_inv hU_9)) (m_inv hV_9)) h2)
      ?_ ?_ ?_ ?_ <;> norm_num
  have hDz : ∀ k : ℤ, mMod 9 (D4 ^ k) (1 + 3 * k) 0 0 (1 - 3 * k) := by
    have hn : ∀ n : ℕ, mMod 9 (D4 ^ n) (1 + 3 * n) 0 0 (1 - 3 * n) := fun n => by
      induction n with
      | zero => simpa using m_one 9
      | succ n ih =>
        exact pow_succ D4 n ▸ m_cgr (m_mul ih hD_9)
          ⟨n, by push_cast; ring⟩ (by simp) (by simp) ⟨1 - 2 * n, by push_cast; ring⟩
    rintro (n | n); · simpa using hn n
    exact zpow_negSucc D4 n ▸ m_cgr (m_inv (hn (n + 1)))
      ⟨0, by change 1 - 3 * ((n + 1 : ℕ) : ℤ) - (1 + 3 * -((n + 1 : ℕ) : ℤ)) = _; ring⟩
      (by simp) (by simp)
      ⟨0, by change 1 + 3 * ((n + 1 : ℕ) : ℤ) - (1 - 3 * -((n + 1 : ℕ) : ℤ)) = _; ring⟩
  let δ9 := D4 ^ ka * U9 ^ (3 * (kb * (1 - 3 * ka)))
  have hδ90 := sg_mul _ (sg_zpow _ hD0 ka)
    (sg_zpow _ hU0 (3 * (kb * (1 - 3 * ka))))
  have hδ₉_p := m_1mul (m_1z hD_p ka)
    (m_1z hU_p (3 * (kb * (1 - 3 * ka))))
  have hδ₉_9 : mMod 9 δ9 (g.1 0 0) (g.1 0 1) (g.1 1 0) (g.1 1 1) := by
    have hdet := det_eq g.1
    have ha' : g.1 0 0 = 1 + 3 * ka := by linarith
    refine m_cgr (m_mul (hDz ka) (m_upz hU_9 _))
      (by simp [ha']) ⟨-3 * ka ^ 2 * kb, by rw [hkb]; ring⟩ ⟨-kc, by rw [hkc]; ring⟩
      ⟨-(g.1 1 1 * ka ^ 2 + 3 * kb * kc * (1 - 3 * ka)),
        by rw [ha', hkb, hkc] at hdet; linear_combination -(1 - 3 * ka) * hdet⟩
  have hφ9 : φ ⟨δ9, hδ90⟩ = 1 := by
    have hφD : φ ⟨D4, hD0⟩ = 1 := by
      change φ (⟨U9, hU0⟩ * ⟨V9, hV0⟩ * ⟨U9, hU0⟩⁻¹ * ⟨V9, hV0⟩⁻¹ * ⟨U9, hU0⟩ ^ 3) = 1
      rw [map_mul, char3_comm, char3_cube, one_mul]
    change φ (⟨D4, hD0⟩ ^ ka * ⟨U9, hU0⟩ ^ (3 * (kb * (1 - 3 * ka)))) = 1
    rw [map_mul, map_zpow, hφD, one_zpow, char3_zpow3, one_mul]
  have hgp1 : g.1 ∈ Gamma1 p := by
    have hcp : (g.1 1 0 : ZMod p) = 0 := (zm_dvd _ p).mpr
      (dvd_trans (dvd_mul_left (p : ℤ) 3) ((zm_dvd _ (3 * p)).mp (Gamma0_mem.mp g.2)))
    have h1 : ((g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 : ℤ) : ZMod p) = 1 := by
      rw [det_eq g.1, Int.cast_one]
    exact (Gamma1_mem p g.1).mpr ⟨by simpa [hpg, hcp] using h1, hpg, hcp⟩
  obtain ⟨δp, hδp0, hδp_9, hδp_p, hφp⟩ := iso_p_lift (b := 1) hp hp3 le_rfl
    (by simpa using hcop9p) (by norm_num) φ hgp1
  rw [pow_one] at hδp_p
  have h9pm : mMod (9 * p) (δ9 * δp) (g.1 0 0) (g.1 0 1) (g.1 1 0) (g.1 1 1) := m_crt hcop9p
      (m_cgr (m_mul hδ₉_9 hδp_9) (by simp) (by simp) (by simp) (by simp))
      (m_cgr (m_mul hδ₉_p hδp_p) (by simp) (by simp) (by simp) (by simp))
  have hε0 := sg_mul _ (sg_inv _ (sg_mul _ hδ90 hδp0)) g.2
  rw [show g = ⟨δ9, hδ90⟩ * ⟨δp, hδp0⟩ * ⟨(δ9 * δp)⁻¹ * g.1, hε0⟩ from
    sub_ext (show g.1 = δ9 * δp * ((δ9 * δp)⁻¹ * g.1) by group),
    map_mul, map_mul, hφ9, hφp, hk9p _ hε0 (m_Gam h9pm), one_mul, one_mul]
private lemma cong_char {p : ℕ} (hp : p.Prime)
    {φ : Gamma0 (3 * p) →* MulZ3} :
    (∃ N : ℕ, N ≠ 0 ∧ ∀ (γ) (hγ : γ ∈ Gamma0 (3 * p)), γ ∈ Gamma N → φ ⟨γ, hγ⟩ = 1) ↔
      IsCongruenceSubgroup
        (φ.ker.map (Gamma0 (3 * p)).subtype) := by
  refine ⟨fun ⟨N, hN, hk⟩ => ⟨Nat.lcm N (3 * p),
    lcm_ne_zero hN (mul_ne_zero (by omega) hp.ne_zero), fun γ hγ => ?_⟩,
    fun ⟨N, hN, hle⟩ => ⟨N, hN, fun γ hγ0 hγN => by
      obtain ⟨g, hg, he⟩ := hle hγN; rwa [show ⟨γ, hγ0⟩ = g from sub_ext he.symm]⟩⟩
  rw [Gamma_mem] at hγ
  have f0 : ∀ {M : ℕ} (hd : M ∣ Nat.lcm N (3 * p)) {x : ℤ},
      (x : ZMod (Nat.lcm N (3 * p))) = 0 → (x : ZMod M) = 0 := fun {_} hd {x} hx =>
    (zm_dvd _ _).mpr (dvd_trans (nc_dvd hd) ((zm_dvd _ _).mp hx))
  have f1 : ∀ {x : ℤ}, (x : ZMod (Nat.lcm N (3 * p))) = 1 → (x : ZMod N) = 1 := fun hx =>
    sub_eq_zero.mp (by simpa using f0 (Nat.dvd_lcm_left _ _) (x := _ - 1) (by simp [hx]))
  have hγ0 : γ ∈ Gamma0 (3 * p) := Gamma0_mem.mpr (f0 (Nat.dvd_lcm_right _ _) hγ.2.2.1)
  exact ⟨⟨γ, hγ0⟩, hk γ hγ0 (Gamma_mem.mpr
    ⟨f1 hγ.1, f0 (Nat.dvd_lcm_left _ _) hγ.2.1, f0 (Nat.dvd_lcm_left _ _) hγ.2.2.1,
     f1 hγ.2.2.2⟩), rfl⟩

/-- Exact count of congruence normal index-3 subgroups of `Γ₀(3p)`: `4` or `13`. -/
theorem card_congruence_normal_index3 {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) :
    Nat.card {H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ) //
      IsNormalIndexThree (CongruenceSubgroup.Gamma0 (3 * p)) H ∧
        CongruenceSubgroup.IsCongruenceSubgroup H} =
      if p % 3 = 2 then 4 else 13 := by
  have _ : Fact p.Prime := ⟨hp⟩; let Γ := Gamma0 (3 * p)
  let Q : (Γ →* MulZ3) → Prop := fun φ =>
    ∀ (γ) (hγ : γ ∈ Γ), γ ∈ Gamma (9 * p) → φ ⟨γ, hγ⟩ = 1
  have hQ_iff : ∀ φ : Γ →* MulZ3, Q φ ↔ IsCongruenceSubgroup (φ.ker.map Γ.subtype) := fun φ =>
    ⟨fun h => (cong_char hp).mp ⟨9 * p, mul_ne_zero (by omega) hp.ne_zero, h⟩,
      fun h => let ⟨N, hN, hk⟩ := (cong_char hp).mpr h; cong_9p hp hp3 φ hN hk⟩
  let tG : Γ := ⟨T, T_mem_G0 _⟩; let lG : Γ := ⟨lowerParabolic (3 * p), lowerPar_mem _⟩
  have h9_T : toAdd (lvl9 p tG) = (1, 0) := by
    change (((1 * 1 : ℤ) : ZMod 3), ((1 * (0 / 3) : ℤ) : ZMod 3)) = (1, 0); simp
  have h9_L : toAdd (lvl9 p lG) = (0, (p : ZMod 3)) := by
    have hc := lPar_c (3 * p)
    change (((lowerParabolic (3 * p) 0 0 * lowerParabolic (3 * p) 0 1 : ℤ) : ZMod 3),
      ((lowerParabolic (3 * p) 0 0 * (lowerParabolic (3 * p) 1 0 / 3) : ℤ) : ZMod 3)) = _
    rw [mat_at hc 0 0, mat_at hc 0 1,
      show lowerParabolic (3 * p) 1 0 = 3 * (p : ℤ) by simpa using mat_at hc 1 0,
      Int.mul_ediv_cancel_left _ (by omega)]; simp
  have hp3z : (p : ZMod 3) ≠ 0 := fun h0 =>
    hp3 (((dvd_prime hp).mp ((zm_ndvd p 3).mp h0)).resolve_left (by omega)).symm
  have h9_of_dvd : ∀ g : Γ, (3 : ℤ) ∣ g.1 0 1 → (9 : ℤ) ∣ g.1 1 0 → lvl9 p g = 1 := by
    rintro g hb ⟨t, ht⟩
    change (((g.1 0 0 * g.1 0 1 : ℤ) : ZMod 3), ((g.1 0 0 * (g.1 1 0 / 3) : ℤ) : ZMod 3)) = (0, 0)
    rw [Int.cast_mul, (zm_dvd _ 3).mpr hb, mul_zero,
      show g.1 1 0 = 3 * (3 * t) by linarith, Int.mul_ediv_cancel_left _ (by omega)]
    push_cast; simp [show (3 : ZMod 3) = 0 from rfl]
  have h9Q : ∀ (γ) (hγ : γ ∈ Γ), γ ∈ Gamma (9 * p) → lvl9 p ⟨γ, hγ⟩ = 1 := fun γ hγ h9 => by
    rw [Gamma_mem] at h9
    exact h9_of_dvd ⟨γ, hγ⟩ (dvd_trans ⟨3 * p, by push_cast; ring⟩
        ((zm_dvd _ _).mp h9.2.1))
      (dvd_trans (dvd_mul_right 9 (p : ℤ)) ((zm_dvd _ _).mp h9.2.2.1))
  obtain ⟨π, hπ, _⟩ := unit_hom_G0 p
  have hlift : ∀ v : (ZMod p)ˣ, ∃ η : Γ, lvl9 p η = 1 ∧ π η = v := fun v => by
    obtain ⟨η, hη9p, hηd, _, _, ⟨tb, htb⟩, hc⟩ := sl2_lift_9p hp hp3 v
    have hη0 : η ∈ Γ := Gamma0_mem.mpr
      ((zm_dvd _ _).mpr (dvd_trans ⟨3, by push_cast; ring⟩
        ((zm_dvd _ _).mp (Gamma0_mem.mp hη9p))))
    exact ⟨⟨η, hη0⟩, h9_of_dvd ⟨η, hη0⟩ ⟨3 * tb, by linarith⟩ hc, u_ext (by rw [hπ, hηd])⟩
  have hkill_cube : ∀ (δ : Γ →* MulZ3), Q δ → δ tG = 1 → δ lG = 1 →
      ∀ g : Γ, (∃ v : (ZMod p)ˣ, v ^ 3 = π g) → δ g = 1 := by
    rintro δ hQδ hT hL g ⟨v, hv⟩; set xy := toAdd (lvl9 p g); set c2 := xy.2 * (p : ZMod 3)⁻¹
    obtain ⟨η, h9η, hπη⟩ := hlift v
    let g2 : Γ := g * (tG ^ xy.1.val)⁻¹ * (lG ^ c2.val)⁻¹ * (η ^ 3)⁻¹
    have hπT : π tG = 1 := u_ext (by simp [tG, hπ, T])
    have hπL : π lG = 1 := u_ext (by
      simp [lG, hπ, congr_fun (congr_fun (lPar_c (3 * p)) 1) 1])
    have h9g₂ : lvl9 p g2 = 1 := toAdd.injective (by
      simp only [g2, map_mul, map_inv, map_pow, h9η, one_pow, inv_one, mul_one,
        toAdd_mul, toAdd_inv, toAdd_pow, h9_T, h9_L, toAdd_one]
      ext <;> simp [xy, c2, nsmul_eq_mul, mul_assoc, inv_mul_cancel₀ hp3z])
    have hpg2 : (g2.1 1 1 : ZMod p) = 1 := by
      have hm : π g2 = 1 := by simp [g2, hπT, hπL, hπη, hv]
      simpa [hπ] using congrArg Units.val hm
    have hδ2 : δ g2 = δ g := by simp [g2, hT, hL, char3_cube]
    exact hδ2 ▸ ch3_ker9 hp hp3 δ hQδ h9g₂ hpg2
  let hmk : ∀ (χ : Γ →* MulZ3), Q χ →
      ZMod 3 × ZMod 3 × ZMod 3 → {φ : Γ →* MulZ3 // Q φ} := fun χ hχ a =>
    ⟨{ toFun := fun g => ofAdd (a.1 * (toAdd (lvl9 p g)).1 + a.2.1 * (toAdd (lvl9 p g)).2 +
          a.2.2 * toAdd (χ g))
       map_one' := toAdd.injective (by simp)
       map_mul' := fun x y => toAdd.injective (by
         simp only [map_mul, toAdd_mul, toAdd_ofAdd, fst_add, snd_add]; ring) },
     fun γ hγ0 hγ9 => toAdd.injective (by
       change a.1 * (toAdd (lvl9 p ⟨γ, hγ0⟩)).1 + a.2.1 * (toAdd (lvl9 p ⟨γ, hγ0⟩)).2 +
         a.2.2 * toAdd (χ ⟨γ, hγ0⟩) = 0
       rw [h9Q γ hγ0 hγ9, hχ γ hγ0 hγ9]; simp)⟩
  have hfin : ∀ {d : ℕ}, Nat.card {φ : Γ →* MulZ3 // Q φ} = 3 ^ d → Nat.card {H : Subgroup SL2 //
        IsNormIdx3 Γ H ∧ IsCongruenceSubgroup H} = (3 ^ d - 1) / 2 :=
    fun hc => card_idx3 Γ IsCongruenceSubgroup Q
      (fun _ _ _ => rfl) (fun φ hφ γ hγ0 hγ9 => by simp [hφ γ hγ0 hγ9]) (fun φ _ => hQ_iff φ) hc
  by_cases hmod2 : p % 3 = 2
  · simp only [hmod2, ↓reduceIte]; refine (hfin (d := 2) ?_).trans (by norm_num)
    let f : ZMod 3 × ZMod 3 → {φ : Γ →* MulZ3 // Q φ} :=
      fun ab => hmk 1 (fun _ _ _ => rfl) (ab.1, ab.2, 0)
    have hbij : Bijective f := ⟨fun a b h => Prod.ext
      (by simpa [f, hmk, h9_T] using congrArg (fun v => toAdd (v.1 tG)) h)
      (mul_right_cancel₀ hp3z (by
        simpa [f, hmk, h9_L] using congrArg (fun v => toAdd (v.1 lG)) h)), fun ⟨φ, hQφ⟩ => by
      let ab : ZMod 3 × ZMod 3 := (toAdd (φ tG), toAdd (φ lG) * (p : ZMod 3)⁻¹)
      refine ⟨ab, sub_ext (mhom_ext fun g => inv_mul_eq_one.mp ?_)⟩
      refine hkill_cube ((f ab).1⁻¹ * φ) (fun γ h0 h9 => by simp [(f ab).2 γ h0 h9, hQφ γ h0 h9])
        (by apply toAdd.injective; simp [f, hmk, h9_T, ab])
        (by apply toAdd.injective
            simp [f, hmk, h9_L, ab, mul_assoc, inv_mul_cancel₀ hp3z]) g ?_
      have hc : (π g) ^ (p - 1) = 1 := by
        rw [← (show Fintype.card (ZMod p)ˣ = p - 1 by
          rw [card_units_phi, totient_prime hp])]; exact pow_card_eq_one
      exact ⟨(π g) ^ (2 * ((p + 1) / 3) - 1), by
        rw [← pow_mul, show (2 * ((p + 1) / 3) - 1) * 3 = (p - 1) * 2 + 1 by omega,
          pow_add, pow_mul, hc, one_pow, pow_one, one_mul]⟩⟩
    rw [← card_congr (Equiv.ofBijective f hbij), card_fintype]; rfl
  · simp only [hmod2, ↓reduceIte]
    have h3_p1 : 3 ∣ p - 1 := by
      have : p % 3 ≠ 0 := fun h =>
        hp3 (((dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h)).resolve_left (by omega)).symm
      omega
    obtain ⟨gen, hgen⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hord : orderOf gen = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hgen, card_fintype,
        card_units_phi, totient_prime hp]
    have hdvd3 : ∀ {m : ℤ}, gen ^ m = 1 → (m : ZMod 3) = 0 := fun hm =>
      (zm_dvd _ 3).mpr (dvd_trans (nc_dvd h3_p1) (hord ▸ orderOf_dvd_iff_zpow_eq_one.mpr hm))
    let uLog : (ZMod p)ˣ →* MulZ3 :=
      { toFun := fun u => ofAdd ((hgen u).choose : ZMod 3)
        map_one' := toAdd.injective (hdvd3 (hgen 1).choose_spec)
        map_mul' := fun u1 u2 => toAdd.injective (sub_eq_zero.mp (by
          change ((hgen (u1 * u2)).choose : ZMod 3) -
            (((hgen u1).choose : ZMod 3) + ((hgen u2).choose : ZMod 3)) = 0
          rw [← Int.cast_add, ← Int.cast_sub]; apply hdvd3
          have e12 : gen ^ (hgen (u1 * u2)).choose = u1 * u2 := (hgen (u1 * u2)).choose_spec
          have e1 : gen ^ (hgen u1).choose = u1 := (hgen u1).choose_spec
          have e2 : gen ^ (hgen u2).choose = u2 := (hgen u2).choose_spec
          rw [zpow_sub, zpow_add, e12, e1, e2]; group)) }
    let χ : Γ →* MulZ3 := uLog.comp π
    have hχQ : Q χ := fun γ hγ0 hγ9 => by
      rw [Gamma_mem] at hγ9
      have hd1 : (γ 1 1 : ZMod p) = 1 := sub_eq_zero.mp (by
        simpa using (zm_dvd (γ 1 1 - 1) p).mpr
          (dvd_trans (dvd_mul_left (p : ℤ) 9) ((zm_dvd _ (9 * p)).mp
            (by push_cast; simp [hγ9.2.2.2]))))
      simpa [χ] using congrArg uLog (show π ⟨γ, hγ0⟩ = 1 from u_ext (by rw [hπ, hd1]; rfl))
    obtain ⟨ηg, h9E, hπE⟩ := hlift gen
    have hχE : toAdd (χ ηg) = 1 := sub_eq_zero.mp (by
      simp only [χ, MonoidHom.comp_apply, hπE]; change ((hgen gen).choose : ZMod 3) - 1 = 0
      rw [← Int.cast_one, ← Int.cast_sub]
      exact hdvd3 (m := (hgen gen).choose - 1) (by
        have eg : gen ^ (hgen gen).choose = gen := (hgen gen).choose_spec
        rw [zpow_sub, zpow_one, eg, mul_inv_cancel]))
    have hχT : χ tG = 1 := by
      simpa [χ] using congrArg uLog (show π tG = 1 from u_ext (by simp [tG, hπ, T]))
    have hχL : χ lG = 1 := by simpa [χ] using congrArg uLog (show π lG = 1 from
      u_ext (by simp [lG, hπ, congr_fun (congr_fun (lPar_c (3 * p)) 1) 1]))
    refine (hfin (d := 3) ?_).trans (by norm_num); let f := hmk χ hχQ
    have hbij : Bijective f := ⟨fun a b h => Prod.ext
      (by simpa [f, hmk, h9_T, hχT] using congrArg (fun v => toAdd (v.1 tG)) h)
      (Prod.ext (mul_right_cancel₀ hp3z (by
          simpa [f, hmk, h9_L, hχL] using congrArg (fun v => toAdd (v.1 lG)) h))
        (by simpa [f, hmk, h9E, hχE] using congrArg (fun v => toAdd (v.1 ηg)) h)),
      fun ⟨φ, hQφ⟩ => by
        let a : ZMod 3 × ZMod 3 × ZMod 3 := (toAdd (φ tG),
          toAdd (φ lG) * (p : ZMod 3)⁻¹, toAdd (φ ηg))
        refine ⟨a, sub_ext (mhom_ext fun g => inv_mul_eq_one.mp ?_)⟩
        let g1 := g * (ηg ^ (toAdd (χ g)).val)⁻¹
        have hδE : ((f a).1⁻¹ * φ) ηg = 1 := toAdd.injective (by simp [f, hmk, h9E, hχE, a])
        have heq : ((f a).1⁻¹ * φ) g1 = ((f a).1⁻¹ * φ) g := by
          dsimp only [g1]; rw [map_mul, map_inv, map_pow, hδE, one_pow, inv_one, mul_one]
        change ((f a).1⁻¹ * φ) g = 1; rw [← heq]
        refine hkill_cube ((f a).1⁻¹ * φ) (fun γ h0 h9 => by simp [(f a).2 γ h0 h9, hQφ γ h0 h9])
          (toAdd.injective (by simp [f, hmk, h9_T, hχT, a]))
          (toAdd.injective (by simp [f, hmk, h9_L, hχL, a, mul_assoc, inv_mul_cancel₀ hp3z])) g1 ?_
        have hχ1 : χ g1 = 1 := toAdd.injective (by
          simp [g1, hχE])
        obtain ⟨k, hk⟩ := (zm_dvd _ 3).mp hχ1
        exact ⟨gen ^ k, by
          rw [← zpow_natCast, ← zpow_mul, mul_comm k, ← hk]; exact (hgen _).choose_spec⟩⟩
    rw [← card_congr (Equiv.ofBijective f hbij), card_fintype]; rfl

/-- Exact count of unramified congruence normal index-3 subgroups of `Γ₀(3p)`. -/
theorem card_congruence_unramified_normal_index3 {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) :
    Nat.card {H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ) //
      IsNormalIndexThree (CongruenceSubgroup.Gamma0 (3 * p)) H ∧
        IsUnramifiedSubgroup (CongruenceSubgroup.Gamma0 (3 * p)) H ∧
        CongruenceSubgroup.IsCongruenceSubgroup H} =
      if p % 9 = 1 then 1 else 0 := by
  by_cases hp9 : p % 9 = 1
  · simp only [hp9, ↓reduceIte]; obtain ⟨hn, hc, _⟩ := shimuraCubicSubgroup_properties hp (by omega)
    let _ : Unique {H : Subgroup SL2 // IsNormIdx3 (Gamma0 (3 * p)) H ∧ IsUnram (Gamma0 (3 * p)) H ∧
          IsCongruenceSubgroup H} :=
      ⟨⟨⟨shimuraCubicSubgroup p, hn, (isUnramified_shimuraCubicSubgroup_iff hp (by omega)).mpr hp9,
        hc⟩⟩, fun ⟨_, hn', hu', hc'⟩ =>
        sub_ext (congruence_unramified_classification hp hp3 hn' hu' hc').2⟩
    exact card_unique
  · simp only [hp9, ↓reduceIte]
    have _ : IsEmpty {H : Subgroup SL2 // IsNormIdx3 (Gamma0 (3 * p)) H ∧
          IsUnram (Gamma0 (3 * p)) H ∧ IsCongruenceSubgroup H} :=
      ⟨fun ⟨_, hn, hu, hc⟩ => hp9 (congruence_unramified_classification hp hp3 hn hu hc).1⟩
    exact card_of_isEmpty

/-- Normality, index `3`, and ramification of `Γ₀(9p)` inside `Γ₀(3p)`. -/
theorem gamma0_9p_normal_index3 {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) :
    IsNormalIndexThree (CongruenceSubgroup.Gamma0 (3 * p)) (CongruenceSubgroup.Gamma0 (9 * p)) ∧
      CongruenceSubgroup.IsCongruenceSubgroup (CongruenceSubgroup.Gamma0 (9 * p)) := by
  have _ : NeZero (9 * p) := ⟨mul_ne_zero (by omega) hp.ne_zero⟩
  refine ⟨?_, CongruenceSubgroup.Gamma0_is_congruence (9 * p)⟩; let Γ := Gamma0 (3 * p)
  have hp3z : (p : ZMod 3) ≠ 0 := fun h0 =>
    hp3 (((dvd_prime hp).mp ((zm_ndvd p 3).mp h0)).resolve_left (by omega)).symm
  let ψ : Γ →* MulZ3 :=
    { toFun := fun g => ofAdd (toAdd (lvl9 p g)).2
      map_one' := rfl
      map_mul' := fun x y => by rw [map_mul, toAdd_mul, ← ofAdd_add]; rfl }
  have hle : Gamma0 (9 * p) ≤ Γ := fun γ hγ =>
    Gamma0_mem.mpr ((zm_dvd _ _).mpr (dvd_trans ⟨3, by push_cast; ring⟩
        ((zm_dvd _ _).mp (Gamma0_mem.mp hγ))))
  have hsub : (Gamma0 (9 * p)).subgroupOf Γ = ψ.ker := by
    ext g; obtain ⟨k, hk⟩ := (zm_dvd _ _).mp (Gamma0_mem.mp g.2)
    have hdiv : g.1 1 0 / 3 = p * k := by
      rw [show g.1 1 0 = 3 * ((p : ℤ) * k) by push_cast at hk; linarith,
        Int.mul_ediv_cancel_left _ (by omega)]
    change g.1 ∈ Gamma0 (9 * p) ↔ ((g.1 0 0 * (g.1 1 0 / 3) : ℤ) : ZMod 3) = 0
    rw [Gamma0_mem, zm_dvd, hdiv, Int.cast_mul,
      Int.cast_mul, Int.cast_natCast, mul_eq_zero, mul_eq_zero,
      or_iff_right (entry_mod3_3p g).2.2.1, or_iff_right hp3z, zm_dvd]
    have hp0 : (p : ℤ) ≠ 0 := cast_ne_zero.mpr hp.ne_zero
    exact ⟨fun ⟨t, ht⟩ => ⟨t, mul_left_cancel₀ (mul_ne_zero (by norm_num : (3 : ℤ) ≠ 0) hp0)
      (by rw [hk] at ht; push_cast at ht; linear_combination ht)⟩,
      fun ⟨t, ht⟩ => ⟨t, by rw [hk, ht]; push_cast; ring⟩⟩
  let lG : Γ := ⟨lowerParabolic (3 * p), lowerPar_mem _⟩
  have hψL : toAdd (ψ lG) = (p : ZMod 3) := by
    have hc := lPar_c (3 * p)
    change ((lowerParabolic (3 * p) 0 0 * (lowerParabolic (3 * p) 1 0 / 3) : ℤ) : ZMod 3) = _
    rw [mat_at hc 0 0, show lowerParabolic (3 * p) 1 0 = 3 * (p : ℤ) by
      simpa using mat_at hc 1 0, Int.mul_ediv_cancel_left _ (by omega)]; simp
  have hrange : ψ.range = ⊤ := (eq_top_iff' _).mpr fun y =>
    ⟨lG ^ (toAdd y * (p : ZMod 3)⁻¹).val, toAdd.injective
      (by rw [zmod3_smul, hψL, mul_assoc, inv_mul_cancel₀ hp3z, mul_one])⟩
  refine ⟨hle, by rw [hsub]; exact ψ.normal_ker, ?_⟩
  change ((Gamma0 (9 * p)).subgroupOf Γ).index = 3
  rw [hsub, index_ker, hrange, card_top, card_fintype]; rfl
private def modV : SL2 :=
  T * S
private lemma modV_coe : modV.1 = !![1, -1; 1, 0] := by
  change T.1 * S.1 = _; rw [coe_T, coe_S]
  ext i j; fin_cases i <;> fin_cases j <;> simp
private lemma modS_sq : S ^ 2 = -1 := by
  apply sub_ext; change (S.1) ^ 2 = -1
  rw [sq, coe_S]; ext i j; fin_cases i <;> fin_cases j <;> simp
private lemma modV_cube : modV ^ 3 = -1 := by
  apply sub_ext; change (modV.1) ^ 3 = -1
  rw [pow_three, modV_coe]; ext i j; fin_cases i <;> fin_cases j <;> simp
private lemma modularT_eq_neg_V_S : T = -(modV * S) := by
  unfold modV
  rw [mul_assoc, ← sq, modS_sq]; ext i j; fin_cases i <;> fin_cases j <;> simp
private lemma sl2_gen_SV : Subgroup.closure ({S, modV} : Set SL2) = ⊤ := by
  refine eq_top_iff.mpr (SpecialLinearGroup.SL2Z_generators ▸ (closure_le _).mpr ?_)
  have hS : S ∈ Subgroup.closure ({S, modV} : Set _) := sub_sclosure (by simp)
  have hV : modV ∈ Subgroup.closure ({S, modV} : Set _) := sub_sclosure (by simp)
  rintro g (rfl | rfl); · exact hS
  rw [modularT_eq_neg_V_S, ← neg_one_mul, ← modS_sq]
  exact sg_mul _ (sg_pow _ hS 2) (sg_mul _ hV hS)
private lemma sl2_ind_S_V (P : SL2 → Prop)
    (h1 : P 1) (hm : ∀ {a b}, P a → P b → P (a * b)) (hi : ∀ {a}, P a → P a⁻¹)
    (hS : P S) (hV : P modV) (γ : SL2) : P γ := by
  let M : Subgroup SL2 :=
    { carrier := {g | P g}, mul_mem' := @hm, one_mem' := h1, inv_mem' := @hi }
  have htop : M = ⊤ := eq_top_iff.mpr (sl2_gen_SV ▸ (closure_le _).mpr
    (by rintro g (rfl | rfl); exacts [hS, hV]))
  exact (show γ ∈ M by rw [htop]; trivial)
private def PmEq (a b : SL2) : Prop := a = b ∨ a = -b
private lemma pmEq_symm {a b : SL2} (h : PmEq a b) : PmEq b a :=
  h.elim (fun e => Or.inl e.symm) fun e => Or.inr (by simp [e])
private lemma pmEq_trans {a b c : SL2} (h1 : PmEq a b) (h2 : PmEq b c) : PmEq a c := by
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp [PmEq]
private lemma pmEq_mul_left (g : SL2) {a b} (h : PmEq a b) :
    PmEq (g * a) (g * b) := by rcases h with rfl | rfl <;> simp [PmEq]
private inductive PWord : Type
  | nil : PWord
  | consS : PWord → PWord
  | consV : Bool → PWord → PWord
private def PWord.mulS : PWord → PWord
  | .consS w => w | w => .consS w
private def PWord.mulV : PWord → PWord
  | .consV false w => .consV true w | .consV true w => w | w => .consV false w
private def PWord.Valid : PWord → Prop
  | .nil => True
  | .consS w => (match w with | .consS _ => False | _ => True) ∧ w.Valid
  | .consV _ w => (match w with | .consV _ _ => False | _ => True) ∧ w.Valid
private lemma PWord.valid_mulS {w : PWord} (hw : w.Valid) : w.mulS.Valid := by
  cases w; exacts [⟨trivial, trivial⟩, hw.2, ⟨trivial, hw⟩]
private lemma PWord.valid_mulV {w : PWord} (hw : w.Valid) : w.mulV.Valid := by
  cases w with
  | nil => exact ⟨trivial, trivial⟩
  | consS _ => exact ⟨trivial, hw⟩
  | consV b _ => cases b; exacts [hw, hw.2]
private def PWord.toSL : PWord → SL2
  | .nil => 1
  | .consS w => S * w.toSL
  | .consV false w => modV * w.toSL
  | .consV true w => modV ^ 2 * w.toSL
private def PWord.evalG {G : Type*} [Group G] (gS gV : G) : PWord → G
  | .nil => 1
  | .consS w => gS * w.evalG gS gV
  | .consV false w => gV * w.evalG gS gV
  | .consV true w => gV ^ 2 * w.evalG gS gV
private lemma PWord.evalG_mulS {G : Type*} [Group G] {gS gV : G} (hS : gS ^ 2 = 1)
    (w : PWord) : w.mulS.evalG gS gV = gS * w.evalG gS gV := by
  cases w <;> simp [mulS, evalG, ← mul_assoc, ← sq, hS]
private lemma PWord.evalG_mulV {G : Type*} [Group G] {gS gV : G} (hV : gV ^ 3 = 1)
    (w : PWord) : w.mulV.evalG gS gV = gV * w.evalG gS gV := by
  rcases w with _ | _ | (_ | _) <;>
    simp [mulV, evalG, sq, ← mul_assoc, show gV * gV * gV = 1 by
      simpa [pow_succ, mul_assoc] using hV]
private lemma PWord.toSL_mulS (w : PWord) : PmEq w.mulS.toSL (S * w.toSL) := by
  cases w <;> simp [PmEq, mulS, toSL, ← mul_assoc, ← sq, modS_sq]
private lemma PWord.toSL_mulV (w : PWord) : PmEq w.mulV.toSL (modV * w.toSL) := by
  rcases w with _ | _ | (_ | _) <;> simp [PmEq, mulV, toSL, sq, ← mul_assoc,
    show modV * modV * modV = -1 by simpa [pow_succ, mul_assoc] using modV_cube]
private def IsIrrat (x : ℝ) : Prop := ∀ q : ℚ, x ≠ (q : ℝ)
private lemma isIrrat_sqrt_two : IsIrrat (sqrt 2) := fun q hq => by
  have hsq : (q : ℚ) ^ 2 = 2 := by
    exact_mod_cast (show (q : ℝ) ^ 2 = 2 by rw [← hq, sq_sqrt (by norm_num)])
  have hq2 : q.num ^ 2 = 2 * (q.den : ℤ) ^ 2 := by
    rw [← Rat.num_div_den q, div_pow,
      div_eq_iff (pow_ne_zero 2 (cast_ne_zero.mpr q.pos.ne'))] at hsq
    exact_mod_cast hsq
  have hev : ∀ z : ℤ, (2 : ℤ) ∣ z ^ 2 → (2 : ℤ) ∣ z := fun z ⟨m, hm⟩ => by
    rcases Int.even_or_odd z with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k, by ring⟩
    · exfalso; have : 4 * (k * k + k) + 1 = 2 * m := by linarith
      omega
  obtain ⟨k, hk⟩ := hev q.num ⟨_, hq2⟩
  have hd2 : 2 ∣ q.den := natCast_dvd_natCast.mp
    (hev q.den ⟨k ^ 2, by rw [hk] at hq2; linarith⟩)
  have hn2 : 2 ∣ q.num.natAbs := natCast_dvd_natCast.mp ⟨k.natAbs, by
    simpa [Int.natAbs_mul] using congrArg (fun x : ℤ => (x.natAbs : ℤ)) hk⟩
  have h1 := Nat.dvd_gcd hn2 hd2; rw [q.reduced] at h1; omega
private noncomputable def rMoeb (γ : SL2) (x : ℝ) : ℝ :=
  ((γ 0 0 : ℝ) * x + γ 0 1) / ((γ 1 0 : ℝ) * x + γ 1 1)
private lemma realMoebius_denom_ne (γ : SL2)
    {x : ℝ} (hx : IsIrrat x) : (γ 1 0 : ℝ) * x + γ 1 1 ≠ 0 := fun h => by
  by_cases hc : γ 1 0 = 0
  · exact (sl2_row_ne_zero γ).elim (· hc) (· (by simpa [hc] using h))
  · exact hx (-γ 1 1 / γ 1 0) (by
      push_cast; rw [eq_div_iff (Int.cast_ne_zero.mpr hc)]; linarith)
private lemma irrational_realMoebius (γ : SL2)
    {x : ℝ} (hx : IsIrrat x) : IsIrrat (rMoeb γ x) := fun q hq => by
  have heq := (div_eq_iff (realMoebius_denom_ne γ hx)).mp hq
  by_cases h0 : (γ 0 0 : ℚ) - q * γ 1 0 = 0
  · have h0r : (γ 0 0 : ℝ) = q * γ 1 0 := sub_eq_zero.mp (by exact_mod_cast h0)
    have h1r : (γ 0 1 : ℝ) = q * γ 1 1 := by rw [h0r] at heq; linarith
    have hdet : (γ 0 0 : ℝ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by exact_mod_cast det_eq γ
    rw [h0r, h1r] at hdet; linarith
  · exact hx ((q * γ 1 1 - γ 0 1) / (γ 0 0 - q * γ 1 0)) (by
      have h0r : (γ 0 0 : ℝ) - q * γ 1 0 ≠ 0 := by exact_mod_cast h0
      push_cast; rw [eq_div_iff h0r]; linarith)
private lemma realMoebius_mul (γ1 γ2 : SL2)
    {x : ℝ} (hx : IsIrrat x) : rMoeb (γ1 * γ2) x = rMoeb γ1 (rMoeb γ2 x) := by
  have hd2 := realMoebius_denom_ne γ2 hx
  have hd1 := realMoebius_denom_ne γ1 (irrational_realMoebius γ2 hx)
  have hd₁₂ := realMoebius_denom_ne (γ1 * γ2) hx
  have hm : ∀ i j, ((γ1 * γ2) i j : ℝ) = γ1 i 0 * γ2 0 j + γ1 i 1 * γ2 1 j := fun i j => by
    exact_mod_cast (by simp [mul_apply, sum_univ_two] : (γ1 * γ2) i j = _)
  unfold rMoeb at hd1 ⊢; simp only [hm] at hd₁₂ ⊢; field_simp [hd2, hd1, hd₁₂]; ring
private lemma ping_pong_bounds : (∀ x : ℝ, 0 < x → rMoeb S x < 0) ∧
    (∀ x : ℝ, x < 0 → 1 < rMoeb modV x) ∧
    (∀ x : ℝ, x < 0 → 0 < rMoeb (modV ^ 2) x ∧ rMoeb (modV ^ 2) x < 1) := by
  have h1 := modV_coe
  have h2 : (modV ^ 2).1 = !![0, -1; 1, -1] := by
    change modV.1 ^ 2 = _; rw [sq, h1]; ext i j; fin_cases i <;> fin_cases j <;> simp
  refine ⟨fun x hx => by simp [rMoeb, S, neg_div, inv_pos.mpr hx], fun x hx => ?_, fun x hx => ?_⟩
  · have : rMoeb modV x = 1 + (-x)⁻¹ := by
      simp only [rMoeb, show modV 0 0 = 1 from mat_at h1 0 0,
        show modV 0 1 = -1 from mat_at h1 0 1,
        show modV 1 0 = 1 from mat_at h1 1 0,
        show modV 1 1 = 0 from mat_at h1 1 1]
      push_cast; field_simp [hx.ne]; ring
    linarith [inv_pos.mpr (neg_pos.mpr hx)]
  · have : rMoeb (modV ^ 2) x = (1 - x)⁻¹ := by
      simp only [rMoeb, show (modV ^ 2) 0 0 = 0 from mat_at h2 0 0,
        show (modV ^ 2) 0 1 = -1 from mat_at h2 0 1,
        show (modV ^ 2) 1 0 = 1 from mat_at h2 1 0,
        show (modV ^ 2) 1 1 = -1 from mat_at h2 1 1]
      push_cast; rw [inv_eq_one_div, div_eq_div_iff (by linarith) (by linarith)]; ring
    rw [this]; exact ⟨inv_pos.mpr (by linarith), inv_lt1 (by linarith)⟩
private def PWord.endsS : PWord → Bool
  | .nil => false | .consS .nil => true | .consV _ .nil => false
  | .consS v => v.endsS | .consV _ v => v.endsS
private lemma PWord.eq_nil_of_toSL_eq_pm_one (w : PWord) (hw : w.Valid)
    (h1 : PmEq w.toSL 1) : w = .nil := by
  obtain ⟨hS, hV1, hV2⟩ := ping_pong_bounds
  have himg : ∀ u : PWord, u.Valid → u ≠ .nil → ∀ x : ℝ, IsIrrat x →
      (if u.endsS then 0 < x else x < 0) →
      match u with
      | .nil => True | .consS .nil => rMoeb u.toSL x < 0
      | .consS (.consV false _) => -1 < rMoeb u.toSL x ∧ rMoeb u.toSL x < 0
      | .consS (.consV true _) => rMoeb u.toSL x < -1
      | .consS (.consS _) => False
      | .consV false _ => 1 < rMoeb u.toSL x
      | .consV true _ => 0 < rMoeb u.toSL x ∧ rMoeb u.toSL x < 1 := by
    intro u; induction u with
    | nil => intro _ h; exact (h rfl).elim
    | consS u ih =>
      intro hu _ x hx hp; rcases u with _ | _ | (⟨⟩ | ⟨⟩)
      · exact hS x hp
      · exact hu.1.elim
      · have hih := ih hu.2 (by simp) x hx hp
        have hSe : ∀ y, rMoeb S y = -1 / y := fun y => by simp [rMoeb, S]
        rw [show (consS _).toSL = S * _ from rfl, realMoebius_mul _ _ hx, hSe]
        exact ⟨by rw [lt_div_iff₀ (by linarith)]; linarith,
          div_neg_of_neg_of_pos (by linarith) (by linarith)⟩
      · have hih := ih hu.2 (by simp) x hx hp
        rw [show (consS _).toSL = S * _ from rfl, realMoebius_mul _ _ hx]
        have hSe : ∀ y, rMoeb S y = -1 / y := fun y => by simp [rMoeb, S]
        rw [hSe]; exact (div_lt_iff₀ hih.1).mpr (by linarith [hih.2])
    | consV b u ih =>
      intro hu _ x hx hn
      cases u with
      | nil => cases b; exacts [by simpa [toSL] using hV1 x hn, by simpa [toSL] using hV2 x hn]
      | consV _ _ => exact hu.1.elim
      | consS v =>
        have hih := ih hu.2 (by simp) x hx hn
        have hlt : rMoeb (consS v).toSL x < 0 := by
          rcases v with _ | _ | (⟨⟩ | ⟨⟩); exacts [hih, hu.2.1.elim, hih.2, by linarith]
        cases b
        · rw [show (consV false _).toSL = modV * _ from rfl, realMoebius_mul _ _ hx]
          exact hV1 _ hlt
        · rw [show (consV true _).toSL = modV ^ 2 * _ from rfl, realMoebius_mul _ _ hx]
          exact hV2 _ hlt
  by_contra hne; have hs2 := isIrrat_sqrt_two
  have h12 : 1 < sqrt 2 ∧ sqrt 2 < 2 :=
    ⟨by rw [← sqrt_one]; exact sqrt_lt_sqrt (by norm_num) (by norm_num),
     by rw [show (2 : ℝ) = sqrt (2 ^ 2) from (sqrt_sq (by norm_num)).symm]
        exact sqrt_lt_sqrt (by norm_num) (by norm_num)⟩
  have hfx : ∀ y, rMoeb w.toSL y = y := fun y => by rcases h1 with h | h <;> simp [h, rMoeb]
  have app := fun x (hx : IsIrrat x) hp => himg w hw hne x hx hp
  rcases w with _ | (_ | _ | (⟨⟩ | ⟨⟩)) | (⟨⟩ | ⟨⟩)
  · exact hne rfl
  · have := app _ hs2 (by dsimp [endsS]; linarith); rw [hfx] at this; linarith
  · exact hw.1
  · cases he : (consS (consV false _)).endsS
    · have := (app (-sqrt 2) (fun q h => hs2 (-q) (by push_cast; linarith))
        (by rw [he, if_neg Bool.false_ne_true]; linarith)).1; rw [hfx] at this; linarith
    · have := (app _ hs2 (by rw [he, if_pos rfl]; linarith)).2; rw [hfx] at this; linarith
  · cases he : (consS (consV true _)).endsS
    · have := app (1 - sqrt 2) (fun q h => hs2 (1 - q) (by push_cast; linarith))
        (by rw [he, if_neg Bool.false_ne_true]; linarith); rw [hfx] at this; linarith
    · have := app _ hs2 (by rw [he, if_pos rfl]; linarith); rw [hfx] at this; linarith
  · cases he : (consV false _).endsS
    · have := app (-sqrt 2) (fun q h => hs2 (-q) (by push_cast; linarith))
        (by rw [he, if_neg Bool.false_ne_true]; linarith); rw [hfx] at this; linarith
    · have := app (sqrt 2 - 1) (fun q h => hs2 (q + 1) (by push_cast; linarith))
        (by rw [he, if_pos rfl]; linarith); rw [hfx] at this; linarith
  · cases he : (consV true _).endsS
    · have := (app (-sqrt 2) (fun q h => hs2 (-q) (by push_cast; linarith))
        (by rw [he, if_neg Bool.false_ne_true]; linarith)).1; rw [hfx] at this; linarith
    · have := (app _ hs2 (by rw [he, if_pos rfl]; linarith)).2; rw [hfx] at this; linarith
private lemma psl2_free_lift {G : Type*} [Group G] (gS gV : G) (hS : gS ^ 2 = 1) (hV : gV ^ 3 = 1) :
    ∃ ρ : SL2 →* G, ρ S = gS ∧ ρ modV = gV := by
  let Rep (γ : SL2) (w : PWord) : Prop := w.Valid ∧ PmEq γ w.toSL
  have hrS : ∀ {γ w}, Rep γ w → Rep (S * γ) w.mulS := fun {_ w} ⟨hw, h⟩ =>
    ⟨w.valid_mulS hw, pmEq_trans (pmEq_mul_left _ h) (pmEq_symm w.toSL_mulS)⟩
  have hrV : ∀ {γ w}, Rep γ w → Rep (modV * γ) w.mulV := fun {_ w} ⟨hw, h⟩ =>
    ⟨w.valid_mulV hw, pmEq_trans (pmEq_mul_left _ h) (pmEq_symm w.toSL_mulV)⟩
  have hrN : ∀ {γ w}, Rep γ w → Rep (-γ) w := fun ⟨hw, h⟩ =>
    ⟨hw, pmEq_trans (Or.inr rfl) h⟩
  have huniq : ∀ {γ w1 w2}, Rep γ w1 → Rep γ w2 → w1 = w2 := by
    have hstep : ∀ w1 : PWord, w1.Valid → ∀ w2 : PWord, w2.Valid →
        PmEq w1.toSL w2.toSL → w1 = w2 := by
      intro w1; induction w1 with
      | nil => exact fun _ w2 hw2 h => (w2.eq_nil_of_toSL_eq_pm_one hw2 (pmEq_symm h)).symm
      | consS u ih =>
        intro hw1 w2 hw2 h
        have h' : PmEq u.toSL w2.mulS.toSL := pmEq_trans
          (Or.inr (by simp [PWord.toSL, ← mul_assoc, ← sq, modS_sq] :
            u.toSL = -(S * (PWord.consS u).toSL)))
          (pmEq_trans (pmEq_mul_left _ h) (pmEq_symm w2.toSL_mulS))
        have heq := ih hw1.2 _ (w2.valid_mulS hw2) h'; subst heq
        cases w2; exacts [hw1.1.elim, rfl, hw1.1.elim]
      | consV b u ih =>
        intro hw1 w2 hw2 h
        cases b
        · have hw2' : PmEq w2.mulV.mulV.toSL (modV ^ 2 * w2.toSL) := pmEq_trans w2.mulV.toSL_mulV
              (by simpa [sq, mul_assoc] using pmEq_mul_left modV w2.toSL_mulV)
          have h' : PmEq u.toSL w2.mulV.mulV.toSL := pmEq_trans
            (Or.inr (by simp [PWord.toSL, ← mul_assoc,
              show modV ^ 2 * modV = modV ^ 3 by group, modV_cube]))
            (pmEq_trans (pmEq_mul_left (modV ^ 2) h) (pmEq_symm hw2'))
          have heq := ih hw1.2 _ (PWord.valid_mulV (w2.valid_mulV hw2)) h'
          cases w2 with
          | nil => subst heq; exact hw1.1.elim
          | consS _ => subst heq; exact hw1.1.elim
          | consV c v =>
            cases c
            · simpa [PWord.mulV] using congrArg (PWord.consV false) heq
            · simp only [PWord.mulV] at heq; subst heq
              rcases v with _ | _ | (⟨⟩ | ⟨⟩)
              exacts [hw1.1.elim, hw1.1.elim, hw1.1.elim, hw2.1.elim]
        · have h' : PmEq u.toSL w2.mulV.toSL := pmEq_trans
            (Or.inr (by simp [PWord.toSL, ← mul_assoc,
              show modV * modV ^ 2 = modV ^ 3 by group, modV_cube]))
            (pmEq_trans (pmEq_mul_left modV h) (pmEq_symm w2.toSL_mulV))
          have heq := ih hw1.2 _ (w2.valid_mulV hw2) h'; rcases w2 with _ | _ | (⟨⟩ | ⟨⟩)
          · subst heq; exact hw1.1.elim
          · subst heq; exact hw1.1.elim
          · simp only [PWord.mulV] at heq; subst heq; exact hw1.1.elim
          · simpa [PWord.mulV] using congrArg (PWord.consV true) heq
    exact fun {_ _ _} ⟨h1, e1⟩ ⟨h2, e2⟩ => hstep _ h1 _ h2 (pmEq_trans (pmEq_symm e1) e2)
  have hSi : S⁻¹ = -S := mul_left_cancel (a := S)
    (by rw [mul_inv_cancel, mul_neg, ← sq, modS_sq, neg_neg])
  have hVi : modV⁻¹ = -(modV ^ 2) := mul_left_cancel (a := modV)
    (by rw [mul_inv_cancel, mul_neg, show modV * modV ^ 2 = modV ^ 3 by group, modV_cube, neg_neg])
  have hact : ∀ γ, (∀ δ, (∃ w, Rep δ w) → ∃ w, Rep (γ * δ) w) ∧
      (∀ δ, (∃ w, Rep δ w) → ∃ w, Rep (γ⁻¹ * δ) w) :=
    sl2_ind_S_V _ ⟨by simp, by simp⟩
      (fun ha hb => ⟨fun δ h => mul_assoc _ _ δ ▸ ha.1 _ (hb.1 _ h),
        fun δ h => by rw [mul_inv_rev, mul_assoc]; exact hb.2 _ (ha.2 _ h)⟩)
      (fun ha => ⟨ha.2, by simpa using ha.1⟩)
      ⟨fun _ ⟨_, hw⟩ => ⟨_, hrS hw⟩, fun _ ⟨_, hw⟩ => ⟨_, by rw [hSi, neg_mul]; exact hrN (hrS hw)⟩⟩
      ⟨fun _ ⟨_, hw⟩ => ⟨_, hrV hw⟩, fun _ ⟨_, hw⟩ => ⟨_, by
        rw [hVi, neg_mul, sq, mul_assoc]; exact hrN (hrV (hrV hw))⟩⟩
  have hex : ∀ γ, ∃ w, Rep γ w := fun γ => by simpa using (hact γ).1 1 ⟨.nil, trivial, Or.inl rfl⟩
  let fn : SL2 → G := fun γ => (hex γ).choose.evalG gS gV
  have hfS : ∀ γ, fn (S * γ) = gS * fn γ := fun γ => by
    simp only [fn, huniq (hex _).choose_spec (hrS (hex γ).choose_spec), PWord.evalG_mulS hS]
  have hfV : ∀ γ, fn (modV * γ) = gV * fn γ := fun γ => by
    simp only [fn, huniq (hex _).choose_spec (hrV (hex γ).choose_spec), PWord.evalG_mulV hV]
  have hf1 : fn 1 = 1 := by
    simp [fn, huniq (hex 1).choose_spec (show Rep 1 .nil from ⟨trivial, Or.inl rfl⟩), PWord.evalG]
  refine ⟨⟨⟨fn, hf1⟩, sl2_ind_S_V (fun g => ∀ δ, fn (g * δ) = fn g * fn δ)
    (by simp [hf1]) (fun ha hb δ => by rw [mul_assoc, ha, hb, ha, mul_assoc])
    (fun {a} ha δ => mul_left_cancel (a := fn a) (by
      rw [← mul_assoc, ← ha, ← mul_assoc, mul_inv_cancel, one_mul, ← ha, mul_inv_cancel, hf1,
        one_mul]))
    (fun δ => by rw [hfS, show fn S = gS by simpa [hf1] using hfS 1])
    (fun δ => by rw [hfV, show fn modV = gV by simpa [hf1] using hfV 1])⟩,
    by simpa [hf1] using hfS 1, by simpa [hf1] using hfV 1⟩
private def p1Act {q : ℕ} [Fact q.Prime] (u : Option (ZMod q)) (γ : SL2) : Option (ZMod q) :=
  let row : ZMod q × ZMod q := match u with
    | none => ((γ 1 0 : ZMod q), (γ 1 1 : ZMod q))
    | some x => (x * (γ 1 0 : ZMod q) + (γ 0 0 : ZMod q),
                 x * (γ 1 1 : ZMod q) + (γ 0 1 : ZMod q))
  if row.1 = 0 then none else some (row.2 * row.1⁻¹)
private lemma p1Act_one {q : ℕ} [Fact q.Prime] (u : Option (ZMod q)) : p1Act u 1 = u := by
  cases u <;> simp [p1Act]
private lemma p1Act_mul {q : ℕ} [Fact q.Prime] (u : Option (ZMod q)) (γ1 γ2 : SL2) :
    p1Act (p1Act u γ1) γ2 = p1Act u (γ1 * γ2) := by
  have hnorm : ∀ c d : ZMod q, (c ≠ 0 ∨ d ≠ 0) → p1Act (if c = 0 then none else some (d * c⁻¹)) γ2 =
        let c' := c * (γ2 0 0 : ZMod q) + d * (γ2 1 0 : ZMod q)
        let d' := c * (γ2 0 1 : ZMod q) + d * (γ2 1 1 : ZMod q)
        if c' = 0 then none else some (d' * c'⁻¹) := by
    intro c d hcd
    by_cases hc : c = 0
    · have hd : d ≠ 0 := hcd.resolve_left (not_not.mpr hc)
      simp only [hc, ↓reduceIte, p1Act, zero_mul, zero_add]
      by_cases h10 : (γ2 1 0 : ZMod q) = 0
      · simp [h10]
      · have hmul : d * (γ2 1 0 : ZMod q) ≠ 0 := mul_ne_zero hd h10
        simp only [h10, hmul, ↓reduceIte, mul_inv_rev]; congr 1; field_simp [hd]
    · simp only [hc, ↓reduceIte, p1Act]
      have hc' : d * c⁻¹ * (γ2 1 0 : ZMod q) + (γ2 0 0 : ZMod q) =
          (c * (γ2 0 0 : ZMod q) + d * (γ2 1 0 : ZMod q)) * c⁻¹ := by
        field_simp [hc]; ring
      have hd' : d * c⁻¹ * (γ2 1 1 : ZMod q) + (γ2 0 1 : ZMod q) =
          (c * (γ2 0 1 : ZMod q) + d * (γ2 1 1 : ZMod q)) * c⁻¹ := by
        field_simp [hc]; ring
      rw [hc', hd']
      by_cases h0 : c * (γ2 0 0 : ZMod q) + d * (γ2 1 0 : ZMod q) = 0
      · simp [h0]
      · have hm : (c * (γ2 0 0 : ZMod q) + d * (γ2 1 0 : ZMod q)) * c⁻¹ ≠ 0 :=
          mul_ne_zero h0 (inv_ne_zero hc)
        simp only [h0, hm, ↓reduceIte, mul_inv_rev, _root_.inv_inv]
        congr 1; calc (c * (γ2 0 1 : ZMod q) + d * (γ2 1 1 : ZMod q)) * c⁻¹ *
              (c * (c * (γ2 0 0 : ZMod q) + d * (γ2 1 0 : ZMod q))⁻¹)
            = (c * (γ2 0 1 : ZMod q) + d * (γ2 1 1 : ZMod q)) * (c⁻¹ * c) *
                (c * (γ2 0 0 : ZMod q) + d * (γ2 1 0 : ZMod q))⁻¹ := by ring
          _ = _ := by rw [inv_mul_cancel₀ hc, mul_one]
  have hdet1 : (γ1 0 0 : ZMod q) * (γ1 1 1 : ZMod q) -
      (γ1 0 1 : ZMod q) * (γ1 1 0 : ZMod q) = 1 := by
    have : ((γ1 0 0 * γ1 1 1 - γ1 0 1 * γ1 1 0 : ℤ) : ZMod q) = 1 := by rw [det_eq γ1, Int.cast_one]
    push_cast at this; exact this
  have hm : ∀ i j : Fin 2, (((γ1 * γ2) i j : ℤ) : ZMod q) =
      (γ1 i 0 : ZMod q) * (γ2 0 j : ZMod q) + (γ1 i 1 : ZMod q) * (γ2 1 j : ZMod q) :=
    fun i j => by
      have : (γ1 * γ2) i j = γ1 i 0 * γ2 0 j + γ1 i 1 * γ2 1 j := by simp [mul_apply, sum_univ_two]
      rw [this]; push_cast; rfl
  cases u with
  | none =>
    have hne : (γ1 1 0 : ZMod q) ≠ 0 ∨ (γ1 1 1 : ZMod q) ≠ 0 := by
      by_cases h : (γ1 1 0 : ZMod q) = 0
      · right; intro h'; rw [h, h'] at hdet1; simp at hdet1
      · exact Or.inl h
    change p1Act (if (γ1 1 0 : ZMod q) =
      0 then none else some ((γ1 1 1 : ZMod q) * (γ1 1 0 : ZMod q)⁻¹)) γ2 = _
    rw [hnorm _ _ hne]
    change _ = if ((γ1 * γ2) 1 0 : ZMod q) = 0 then _ else _
    rw [hm 1 0, hm 1 1]
  | some x =>
    have hne : x * (γ1 1 0 : ZMod q) + (γ1 0 0 : ZMod q) ≠ 0 ∨
        x * (γ1 1 1 : ZMod q) + (γ1 0 1 : ZMod q) ≠ 0 := by
      by_cases h : x * (γ1 1 0 : ZMod q) + (γ1 0 0 : ZMod q) = 0
      · right; intro h'
        have : (1 : ZMod q) = 0 := by
          linear_combination -hdet1 + (γ1 1 1 : ZMod q) * h - (γ1 1 0 : ZMod q) * h'
        exact one_ne_zero this
      · exact Or.inl h
    change p1Act (if x * (γ1 1 0 : ZMod q) + (γ1 0 0 : ZMod q) = 0 then none else
      some ((x * (γ1 1 1 : ZMod q) + (γ1 0 1 : ZMod q)) * (x * (γ1 1 0 : ZMod q) +
        (γ1 0 0 : ZMod q))⁻¹)) γ2 = _
    rw [hnorm _ _ hne]
    change _ = if x * ((γ1 * γ2) 1 0 : ZMod q) + ((γ1 * γ2) 0 0 : ZMod q) = 0 then _ else _
    rw [hm 0 0, hm 0 1, hm 1 0, hm 1 1]
    have h1 : (x * (γ1 1 0 : ZMod q) + (γ1 0 0 : ZMod q)) * (γ2 0 0 : ZMod q) +
        (x * (γ1 1 1 : ZMod q) + (γ1 0 1 : ZMod q)) * (γ2 1 0 : ZMod q) =
      x * ((γ1 1 0 : ZMod q) * (γ2 0 0 : ZMod q) + (γ1 1 1 : ZMod q) * (γ2 1 0 : ZMod q)) +
        ((γ1 0 0 : ZMod q) * (γ2 0 0 : ZMod q) + (γ1 0 1 : ZMod q) * (γ2 1 0 : ZMod q)) := by ring
    have h2 : (x * (γ1 1 0 : ZMod q) + (γ1 0 0 : ZMod q)) * (γ2 0 1 : ZMod q) +
        (x * (γ1 1 1 : ZMod q) + (γ1 0 1 : ZMod q)) * (γ2 1 1 : ZMod q) =
      x * ((γ1 1 0 : ZMod q) * (γ2 0 1 : ZMod q) + (γ1 1 1 : ZMod q) * (γ2 1 1 : ZMod q)) +
        ((γ1 0 0 : ZMod q) * (γ2 0 1 : ZMod q) + (γ1 0 1 : ZMod q) * (γ2 1 1 : ZMod q)) := by ring
    rw [h1, h2]
private abbrev Cos3p (p : ℕ) := Option (ZMod 3) × Option (ZMod p)
private def cAct {p : ℕ} [Fact p.Prime] (x : Cos3p p) (γ : SL2) : Cos3p p :=
  let _ : Fact (Nat.Prime 3) := ⟨prime_three⟩
  (p1Act x.1 γ, p1Act x.2 γ)
private lemma cAct_1 {p : ℕ} [Fact p.Prime] (x : Cos3p p) : cAct x 1 = x := by
  let _ : Fact (Nat.Prime 3) := ⟨prime_three⟩; exact Prod.ext (p1Act_one x.1) (p1Act_one x.2)
private lemma cAct_mul {p : ℕ} [Fact p.Prime] (x : Cos3p p) (γ1 γ2 : SL2) :
    cAct (cAct x γ1) γ2 = cAct x (γ1 * γ2) := by
  let _ : Fact (Nat.Prime 3) := ⟨prime_three⟩
  exact Prod.ext (p1Act_mul x.1 γ1 γ2) (p1Act_mul x.2 γ1 γ2)
private lemma cosetAct_stab_iff {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (γ : SL2) :
    let _ : Fact p.Prime := ⟨hp⟩
    cAct ((none, none) : Cos3p p) γ = (none, none) ↔ γ ∈ Gamma0 (3 * p) := by
  let _ : Fact p.Prime := ⟨hp⟩; let _ : Fact (Nat.Prime 3) := ⟨prime_three⟩
  have hcop : IsCoprime (3 : ℤ) (p : ℤ) := (coprime_three fun hd =>
      hp3 (((dvd_prime hp).mp hd).resolve_left (by omega)).symm).isCoprime
  simp only [cAct, p1Act, Prod.mk.injEq, ite_eq_left_iff, reduceCtorEq, imp_false, not_not,
    Gamma0_mem, zm_dvd, Nat.cast_mul]
  exact ⟨fun ⟨h1, h2⟩ => hcop.mul_dvd h1 h2,
    fun h => ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩⟩
private lemma cosetAct_trans {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) :
    let _ : Fact p.Prime := ⟨hp⟩
    ∀ x : Cos3p p, ∃ σ : SL2, cAct ((none, none) : Cos3p p) σ = x := by
  intro _; let _ : Fact (Nat.Prime 3) := ⟨prime_three⟩
  have hcop : Coprime 3 p := coprime_three fun hd =>
    hp3 (((dvd_prime hp).mp hd).resolve_left (by omega)).symm
  obtain ⟨r, s, hrs⟩ : IsCoprime (3 : ℤ) (p : ℤ) := hcop.isCoprime
  have hT_act : ∀ {q : ℕ} [Fact q.Prime] (k : ℤ) (u : Option (ZMod q)),
      p1Act u (T ^ k) = u.map (· + (k : ZMod q)) := by
    intro q _ k u; have hT := coe_T_zpow k; have h00 : (T ^ k) 0 0 = 1 := mat_at hT 0 0
    have h01 : (T ^ k) 0 1 = k := mat_at hT 0 1; have h10 : (T ^ k) 1 0 = 0 := mat_at hT 1 0
    have h11 : (T ^ k) 1 1 = 1 := mat_at hT 1 1
    cases u <;> simp [p1Act, h00, h01, h10, h11]
  have hcrt : ∀ (a : ZMod 3) (b : ZMod p), ∃ k : ℤ, (k : ZMod 3) = a ∧ (k : ZMod p) = b := by
    intro a b
    refine ⟨(a.val : ℤ) + 3 * r * ((b.val : ℤ) - (a.val : ℤ)), by
      have h30 : (3 : ZMod 3) = 0 := rfl; push_cast; simp [h30], ?_⟩
    have h3r : (3 : ZMod p) * (r : ZMod p) = 1 := by
      have := congrArg ((↑) : ℤ → ZMod p) hrs; push_cast at this; simpa [mul_comm] using this
    push_cast; rw [h3r]; simp
  rintro ⟨u3, up⟩
  cases u3 with
  | none =>
    cases up with
    | none => exact ⟨1, cAct_1 _⟩
    | some y =>
      let σ0 := lowerParabolic 3; have hc := lPar_c 3
      have h0 : cAct ((none, none) : Cos3p p) σ0 = (none, some ((3 : ZMod p)⁻¹)) := by
        have h10 : σ0 1 0 = 3 := mat_at hc 1 0; have h11 : σ0 1 1 = 1 := mat_at hc 1 1
        have h3ne : (3 : ZMod p) ≠ 0 := fun h0 =>
          hp3 (((dvd_prime prime_three).mp ((zm_ndvd 3 p).mp h0)).resolve_left (ne_of_gt hp.one_lt))
        simp [cAct, p1Act, h10, h11, h3ne, show (3 : ZMod 3) = 0 from rfl]
      obtain ⟨k, _, hkp⟩ := hcrt 0 (y - (3 : ZMod p)⁻¹); refine ⟨σ0 * T ^ k, ?_⟩
      rw [← cAct_mul, h0]; simp [cAct, hT_act, hkp]
  | some x =>
    cases up with
    | none =>
      let σ0 := lowerParabolic p; have hc := lPar_c p
      have h0 : cAct ((none, none) : Cos3p p) σ0 = (some ((p : ZMod 3)⁻¹), none) := by
        have h10 : σ0 1 0 = (p : ℤ) := mat_at hc 1 0; have h11 : σ0 1 1 = 1 := mat_at hc 1 1
        have hpne : (p : ZMod 3) ≠ 0 := fun h0 =>
          hp3 (((dvd_prime hp).mp ((zm_ndvd p 3).mp h0)).resolve_left (by omega)).symm
        simp [cAct, p1Act, h10, h11, hpne]
      obtain ⟨k, hk3, _⟩ := hcrt (x - (p : ZMod 3)⁻¹) 0; refine ⟨σ0 * T ^ k, ?_⟩
      rw [← cAct_mul, h0]; simp [cAct, hT_act, hk3]
    | some y =>
      have h0 : cAct ((none, none) : Cos3p p) S = (some 0, some 0) := by simp [cAct, p1Act, S]
      obtain ⟨k, hk3, hkp⟩ := hcrt x y; refine ⟨S * T ^ k, ?_⟩
      rw [← cAct_mul, h0]; simp [cAct, hT_act, hk3, hkp]
private structure CocSD (Ω : Type*) where
  perm : Equiv.Perm Ω
  val : Ω → ZMod 3
private instance (Ω : Type*) : Group (CocSD Ω) where
  mul a b := ⟨a.perm.trans b.perm, fun x => a.val x + b.val (a.perm x)⟩
  one := ⟨Equiv.refl Ω, fun _ => 0⟩
  inv a := ⟨a.perm.symm, fun x => -a.val (a.perm.symm x)⟩
  mul_assoc a b c := by
    cases a; cases b; cases c
    exact (CocSD.mk.injEq _ _ _ _).mpr ⟨rfl, funext fun _ => add_assoc _ _ _⟩
  one_mul a := by
    cases a; exact (CocSD.mk.injEq _ _ _ _).mpr ⟨rfl, funext fun _ => zero_add _⟩
  mul_one a := by
    cases a; exact (CocSD.mk.injEq _ _ _ _).mpr ⟨rfl, funext fun _ => add_zero _⟩
  inv_mul_cancel a := by
    cases a; refine (CocSD.mk.injEq _ _ _ _).mpr ⟨?_, ?_⟩
    · exact Equiv.ext fun x => Equiv.apply_symm_apply _ x
    · exact funext fun _ => neg_add_cancel _
private def shZ1 (p : ℕ) [Fact p.Prime] :
    Submodule (ZMod 3) ((Cos3p p → ZMod 3) × (Cos3p p → ZMod 3)) where
  carrier := {fv |
    (∀ x, fv.1 x + fv.1 (cAct x S) = 0) ∧ (∀ x, fv.2 x + fv.2 (cAct x modV) +
      fv.2 (cAct (cAct x modV) modV) = 0)}
  add_mem' {a b} ha hb := ⟨fun x => by
      change (a.1 x + b.1 x) + (a.1 _ + b.1 _) = 0
      linear_combination ha.1 x + hb.1 x,
     fun x => by
      change (a.2 x + b.2 x) + (a.2 _ + b.2 _) + (a.2 _ + b.2 _) = 0
      linear_combination ha.2 x + hb.2 x⟩
  zero_mem' := ⟨fun _ => by simp, fun _ => by simp⟩
  smul_mem' c {a} ha := ⟨fun x => by
      change c * a.1 x + c * a.1 _ = 0
      linear_combination c * ha.1 x,
     fun x => by
      change c * a.2 x + c * a.2 _ + c * a.2 _ = 0
      linear_combination c * ha.2 x⟩
private def shCob (p : ℕ) [Fact p.Prime] : (Cos3p p → ZMod 3) →ₗ[ZMod 3] shZ1 p where
  toFun h := ⟨(fun x => h (cAct x S) - h x, fun x => h (cAct x modV) - h x), by
    have hS2 : ∀ x : Cos3p p, cAct (cAct x S) S = x := by
      intro x; rw [cAct_mul, ← sq, modS_sq]; let _ : Fact (Nat.Prime 3) := ⟨prime_three⟩
      rcases x with ⟨u, v⟩
      have hneg : ∀ {q : ℕ} [Fact q.Prime] (w : Option (ZMod q)), p1Act w (-1) = w := by
        intro q _ w
        have h00 : ((-1 : SL2) 0 0 : ZMod q) = -1 := by simp
        have h01 : ((-1 : SL2) 0 1 : ZMod q) = 0 := by simp
        have h10 : ((-1 : SL2) 1 0 : ZMod q) = 0 := by simp
        have h11 : ((-1 : SL2) 1 1 : ZMod q) = -1 := by simp
        cases w <;> simp [p1Act]
      exact Prod.ext (hneg u) (hneg v)
    have hV3 : ∀ x : Cos3p p, cAct (cAct (cAct x modV) modV) modV = x := by
      intro x; rw [cAct_mul, cAct_mul, ← pow_three, modV_cube]
      let _ : Fact (Nat.Prime 3) := ⟨prime_three⟩; rcases x with ⟨u, v⟩
      have hneg : ∀ {q : ℕ} [Fact q.Prime] (w : Option (ZMod q)), p1Act w (-1) = w := by
        intro q _ w
        have h00 : ((-1 : SL2) 0 0 : ZMod q) = -1 := by simp
        have h01 : ((-1 : SL2) 0 1 : ZMod q) = 0 := by simp
        have h10 : ((-1 : SL2) 1 0 : ZMod q) = 0 := by simp
        have h11 : ((-1 : SL2) 1 1 : ZMod q) = -1 := by simp
        cases w <;> simp [p1Act]
      exact Prod.ext (hneg u) (hneg v)
    exact ⟨fun x => by dsimp only; rw [hS2 x]; ring, fun x => by dsimp only; rw [hV3 x]; ring⟩⟩
  map_add' a b := by apply sub_ext; ext x <;> (dsimp; ring)
  map_smul' c a := by apply sub_ext; ext x <;> (dsimp; ring)
private lemma cAct_neg {p : ℕ} [Fact p.Prime] (x : Cos3p p) (γ : SL2) : cAct x (-γ) = cAct x γ := by
  have h1 : -γ = γ * (-1) := by simp
  rw [h1, ← cAct_mul]; let _ : Fact (Nat.Prime 3) := ⟨prime_three⟩
  have hneg : ∀ {q : ℕ} [Fact q.Prime] (w : Option (ZMod q)), p1Act w (-1) = w := by
    intro q _ w
    have h00 : ((-1 : SL2) 0 0 : ZMod q) = -1 := by simp
    have h01 : ((-1 : SL2) 0 1 : ZMod q) = 0 := by simp
    have h10 : ((-1 : SL2) 1 0 : ZMod q) = 0 := by simp
    have h11 : ((-1 : SL2) 1 1 : ZMod q) = -1 := by simp
    cases w <;> simp [p1Act]
  exact Prod.ext (hneg _) (hneg _)
private def cPerm {p : ℕ} [Fact p.Prime] (γ : SL2) : Equiv.Perm (Cos3p p) where
  toFun x := cAct x γ
  invFun x := cAct x γ⁻¹
  left_inv x := by dsimp; rw [cAct_mul, mul_inv_cancel, cAct_1]
  right_inv x := by dsimp; rw [cAct_mul, inv_mul_cancel, cAct_1]
private lemma shapiroLift_aux {p : ℕ} [Fact p.Prime] (fv : shZ1 p) :
    (⟨cPerm S, fv.1.1⟩ : CocSD (Cos3p p)) ^ 2 = 1 ∧
      (⟨cPerm modV, fv.1.2⟩ : CocSD (Cos3p p)) ^ 3 = 1 := by
  have hpS : (cPerm (p := p) S).trans (cPerm S) = Equiv.refl _ := Equiv.ext fun x => by
    change cAct (cAct x S) S = x; rw [cAct_mul, ← sq, modS_sq, cAct_neg, cAct_1]
  have hpV : ((cPerm (p := p) modV).trans (cPerm modV)).trans
      (cPerm modV) = Equiv.refl _ := Equiv.ext fun x => by
    change cAct (cAct (cAct x modV) modV) modV = x
    rw [cAct_mul, cAct_mul, ← pow_three, modV_cube, cAct_neg, cAct_1]
  refine ⟨?_, ?_⟩
  · rw [sq]; exact (CocSD.mk.injEq _ _ _ _).mpr ⟨hpS, funext fun x => fv.2.1 x⟩
  · rw [pow_three, ← mul_assoc]; exact (CocSD.mk.injEq _ _ _ _).mpr
      ⟨hpV, funext fun x => fv.2.2 x⟩
private noncomputable def shapL {p : ℕ} [Fact p.Prime] (fv : shZ1 p) : SL2 →* CocSD (Cos3p p) :=
  (psl2_free_lift _ _ (shapiroLift_aux fv).1 (shapiroLift_aux fv).2).choose
private lemma shap_SV {p : ℕ} [Fact p.Prime] (fv : shZ1 p) : shapL fv S = ⟨cPerm S, fv.1.1⟩ ∧
      shapL fv modV = ⟨cPerm modV, fv.1.2⟩ :=
  (psl2_free_lift _ _ (shapiroLift_aux fv).1 (shapiroLift_aux fv).2).choose_spec
private lemma shapiroLift_perm {p : ℕ} [Fact p.Prime] (fv : shZ1 p) (γ : SL2) :
    (shapL fv γ).perm = cPerm γ := by
  let M : Subgroup SL2 :=
    { carrier := {g | (shapL fv g).perm = cPerm g}
      one_mem' := by
        change (shapL fv 1).perm = cPerm 1; rw [map_one]; exact Equiv.ext fun x => (cAct_1 x).symm
      mul_mem' := fun {a b} ha hb => by
        have hm : (shapL fv (a * b)).perm =
            (shapL fv a).perm.trans (shapL fv b).perm := by rw [map_mul]; rfl
        change (shapL fv (a * b)).perm = cPerm (a * b)
        rw [hm, ha, hb]; exact Equiv.ext fun x => cAct_mul x a b
      inv_mem' := fun {a} ha => by
        have hm := map_inv (shapL fv) a; change (shapL fv a⁻¹).perm = cPerm a⁻¹
        rw [hm]; change (shapL fv a).perm.symm = cPerm a⁻¹
        rw [ha]; exact Equiv.ext fun _ => rfl }
  have htop : M = ⊤ := eq_top_iff.mpr (by
    rw [← sl2_gen_SV, closure_le]; rintro g (rfl | rfl)
    · exact congrArg CocSD.perm (shap_SV fv).1
    · exact congrArg CocSD.perm (shap_SV fv).2)
  have : γ ∈ M := by rw [htop]; trivial
  exact this
private lemma shap_mul {p : ℕ} [Fact p.Prime] (fv : shZ1 p) (γ1 γ2 : SL2) (x : Cos3p p) :
    (shapL fv (γ1 * γ2)).val x = (shapL fv γ1).val x + (shapL fv γ2).val (cAct x γ1) := by
  rw [map_mul]; change (shapL fv γ1).val x + (shapL fv γ2).val ((shapL fv γ1).perm x) = _
  rw [shapiroLift_perm]; rfl
private lemma shap_neg1 {p : ℕ} [Fact p.Prime] (fv : shZ1 p) (x : Cos3p p) :
    (shapL fv (-1)).val x = 0 := by
  rw [← modS_sq, sq, shap_mul, (shap_SV fv).1]; exact fv.2.1 x
private lemma shap_conj {p : ℕ} [Fact p.Prime] (fv : shZ1 p) (σ g : SL2) (x : Cos3p p)
    (hfix : cAct (cAct x σ) g = cAct x σ) :
    (shapL fv (σ * g * σ⁻¹)).val x = (shapL fv g).val (cAct x σ) := by
  have hinv : (shapL fv σ).val x + (shapL fv σ⁻¹).val (cAct x σ) = 0 := by
    rw [← shap_mul, mul_inv_cancel, map_one]; rfl
  rw [shap_mul, shap_mul, ← cAct_mul, hfix]; linear_combination hinv
private lemma shap_T {p : ℕ} [Fact p.Prime] (fv : shZ1 p) (x : Cos3p p) :
    (shapL fv T).val x = fv.1.2 x + fv.1.1 (cAct x modV) := by
  rw [modularT_eq_neg_V_S, show -(modV * S) = (-1) * (modV * S)
    by simp, shap_mul, shap_neg1, zero_add,
    show cAct x (-1) = x by simpa [cAct_1] using cAct_neg x 1,
    shap_mul, (shap_SV fv).1, (shap_SV fv).2]
private noncomputable def shEv {p : ℕ} [Fact p.Prime] (fv : shZ1 p) : Gamma0 (3 * p) →* MulZ3 where
  toFun γ := ofAdd ((shapL fv γ.1).val (none, none))
  map_one' := by change (shapL fv 1).val (none, none) = 0; rw [map_one]; rfl
  map_mul' a b := by
    have hfix : cAct ((none, none) : Cos3p p) a.1 = (none, none) := by
      let _ : Fact (Nat.Prime 3) := ⟨prime_three⟩
      have hd := (zm_dvd _ (3 * p)).mp
        (Gamma0_mem.mp a.2)
      have h3 : (a.1 1 0 : ZMod 3) = 0 := (zm_dvd _ 3).mpr (dvd_trans (dvd_mul_right 3 (p : ℤ)) hd)
      have hp : (a.1 1 0 : ZMod p) = 0 := (zm_dvd _ p).mpr (dvd_trans (dvd_mul_left (p : ℤ) 3) hd)
      simp [cAct, p1Act, h3, hp]
    change (shapL fv (a.1 * b.1)).val (none, none) =
      (shapL fv a.1).val (none, none) + (shapL fv b.1).val (none, none)
    rw [shap_mul, hfix]
private lemma shap_exact {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) :
    let _ : Fact p.Prime := ⟨hp⟩
    (∀ fv1 fv2 : shZ1 p, ∀ c : ZMod 3, ∀ g, toAdd (shEv (fv1 + fv2) g) =
        toAdd (shEv fv1 g) + toAdd (shEv fv2 g) ∧
      toAdd (shEv (c • fv1) g) = c * toAdd (shEv fv1 g)) ∧
    (∀ fv : shZ1 p, shEv fv = 1 ↔ fv ∈ LinearMap.range (shCob p)) ∧ Surjective (shEv (p := p)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hcoc_eq : ∀ (fv : shZ1 p) (F : SL2 → Cos3p p → ZMod 3),
      (∀ x, F 1 x = 0) → (∀ a b x, F (a * b) x = F a x + F b (cAct x a)) →
      (∀ x, F S x = fv.1.1 x) → (∀ x, F modV x = fv.1.2 x) →
      ∀ γ x, (shapL fv γ).val x = F γ x := fun fv F h1 hm hS hV =>
    sl2_ind_S_V (fun g => ∀ x, (shapL fv g).val x = F g x)
      (fun x => by rw [map_one, h1]; rfl)
      (fun ha hb x => by rw [shap_mul, hm, ha, hb])
      (fun {a} ha x => by
        have e1 := shap_mul fv a⁻¹ a x; rw [inv_mul_cancel, map_one] at e1
        have e2 := hm a⁻¹ a x; rw [inv_mul_cancel, h1] at e2
        change 0 = _ at e1; rw [ha] at e1; linear_combination -e1 + e2)
      (fun x => by rw [(shap_SV fv).1, hS]) (fun x => by rw [(shap_SV fv).2, hV])
  have htr := cosetAct_trans hp hp3
  refine ⟨fun fv1 fv2 c g => ⟨hcoc_eq (fv1 + fv2)
      (fun γ x => (shapL fv1 γ).val x + (shapL fv2 γ).val x)
      (fun _ => by simp [map_one]; rfl) (fun _ _ _ => by simp only [shap_mul]; ring)
      (fun _ => by simp [(shap_SV _).1]) (fun _ => by simp [(shap_SV _).2]) g.1 _,
    hcoc_eq (c • fv1) (fun γ x => c * (shapL fv1 γ).val x)
      (fun _ => by rw [map_one]; exact mul_zero c)
      (fun _ _ _ => by simp only [shap_mul]; ring)
      (fun _ => by simp [(shap_SV _).1]) (fun _ => by simp [(shap_SV _).2]) g.1 _⟩,
    fun fv => ⟨fun h0 => ?_, fun ⟨h, hh⟩ => hh ▸ mhom_ext fun g => ?_⟩, fun φ => ?_⟩
  · let σ := fun x : Cos3p p => (htr x).choose
    have hσ : ∀ x, cAct (none, none) (σ x) = x := fun x => (htr x).choose_spec
    let h : Cos3p p → ZMod 3 := fun x => (shapL fv (σ x)).val (none, none)
    have hany : ∀ g, (shapL fv g).val (none, none) = h (cAct (none, none) g) := fun g => by
      set x := cAct ((none, none) : Cos3p p) g
      have hfx : cAct ((none, none) : Cos3p p) (g * (σ x)⁻¹) = (none, none) := by
        rw [← cAct_mul]; change cAct x _ = _
        nth_rw 1 [← hσ x]; rw [cAct_mul, mul_inv_cancel, cAct_1]
      have hv0 : (shapL fv (g * (σ x)⁻¹)).val (none, none) = 0 := congrArg (fun f : _ →* MulZ3 =>
          toAdd (f ⟨_, (cosetAct_stab_iff hp hp3 _).mp hfx⟩)) h0
      conv_lhs => rw [show g = g * (σ x)⁻¹ * σ x by group, shap_mul, hfx, hv0, zero_add]
    refine ⟨h, sub_ext (Prod.ext (funext fun x => ?_) (funext fun x => ?_))⟩
    · have := hany (σ x * S); rw [← cAct_mul, hσ, shap_mul, hσ, (shap_SV fv).1] at this
      exact eq_of_sub_eq_zero (by change h _ - h x - _ = 0; linear_combination -this)
    · have := hany (σ x * modV); rw [← cAct_mul, hσ, shap_mul, hσ, (shap_SV fv).2] at this
      exact eq_of_sub_eq_zero (by change h _ - h x - _ = 0; linear_combination -this)
  · change (shapL (shCob p h) g.1).val (none, none) = 0
    rw [hcoc_eq _ (fun γ x => h (cAct x γ) - h x) (fun _ => by simp [cAct_1])
      (fun _ _ _ => by simp [cAct_mul]) (fun _ => rfl) (fun _ => rfl),
      (cosetAct_stab_iff hp hp3 g.1).mpr g.2, sub_self]
  · let σ : Cos3p p → SL2 := fun x =>
      if x = (none, none) then 1 else (htr x).choose
    have hσ : ∀ x, cAct (none, none) (σ x) = x := fun x => by
      by_cases hx : x = (none, none) <;> simp [σ, hx, cAct_1, (htr x).choose_spec]
    have hm : ∀ x g, σ x * g * (σ (cAct x g))⁻¹ ∈ Gamma0 (3 * p) :=
      fun x g => (cosetAct_stab_iff hp hp3 _).mp (by
        rw [← cAct_mul, ← cAct_mul, hσ]; nth_rw 1 [← hσ (cAct x g)]
        rw [cAct_mul, mul_inv_cancel, cAct_1])
    let sch := fun x g => toAdd (φ ⟨σ x * g * (σ (cAct x g))⁻¹, hm x g⟩)
    have hsm : ∀ x a b, sch x (a * b) = sch x a + sch (cAct x a) b := fun x a b => by
      change toAdd (φ _) = _; rw [← toAdd_mul, ← map_mul]
      congr 2; apply sub_ext; simp only [← cAct_mul, Subgroup.coe_mul]; group
    have hsn : ∀ x, sch x (-1) = 0 := fun x => by
      have hf : cAct x (-1) = x := by simpa [cAct_1] using cAct_neg x 1
      change toAdd (φ _) = 0
      rw [show (⟨_, hm x (-1)⟩ : Gamma0 (3 * p)) = ⟨-1, neg1_G0 _⟩
        from sub_ext (by simp [hf]), char3_neg1, toAdd_one]
    let fv : shZ1 p := ⟨(fun x => sch x S, fun x => sch x modV),
      fun x => by rw [← hsm, ← sq, modS_sq, hsn],
      fun x => by rw [add_assoc, ← hsm, ← hsm, show modV * (modV * modV) = -1 by
        rw [← modV_cube]; simp [pow_succ, mul_assoc], hsn]⟩
    refine ⟨fv, mhom_ext fun g => toAdd.injective ?_⟩
    change (shapL fv g.1).val (none, none) = _
    rw [hcoc_eq fv (fun γ x => sch x γ) (fun x => by
      change toAdd (φ _) = 0
      rw [show (⟨_, hm x 1⟩ : Gamma0 (3 * p)) = 1
        from sub_ext (by simp [cAct_1]), map_one, toAdd_one])
      (fun a b x => hsm x a b) (fun _ => rfl) (fun _ => rfl)]
    dsimp [sch]; congr 2; apply sub_ext; simp [(cosetAct_stab_iff hp hp3 g.1).mpr g.2, σ]
private lemma finrank_anti {α : Type*} [Fintype α]
    (τ : Equiv.Perm α) (hinv : ∀ x, τ (τ x) = x) (hnofix : ∀ x, τ x ≠ x) :
    ∀ (S : Submodule (ZMod 3) (α → ZMod 3)), (∀ f, f ∈ S ↔ ∀ x, f x + f (τ x) = 0) →
      finrank (ZMod 3) S = Fintype.card α / 2 := by
  intro S hS
  let _ : LinearOrder α := LinearOrder.lift' (Fintype.equivFin α) (Fintype.equivFin α).injective
  let half : Finset α := univ.filter fun x => x < τ x
  have hcard : 2 * half.card = Fintype.card α := by
    have hcomp : (univ.filter fun x => ¬x < τ x) = Finset.image τ half := by
      ext x; simp only [mem_filter, mem_univ, true_and, mem_image, half]; constructor
      · intro h; have hlt : τ x < x := lt_of_le_of_ne (not_lt.mp h) (hnofix x)
        exact ⟨τ x, by rwa [hinv], hinv x⟩
      · rintro ⟨y, hy, rfl⟩; rw [hinv]; exact not_lt.mpr (le_of_lt hy)
    have hsum := Finset.card_filter_add_card_filter_not (s := univ)
      (fun x : α => x < τ x)
    rw [hcomp, card_image_of_injective _ τ.injective, card_univ] at hsum
    change half.card + half.card = Fintype.card α at hsum; omega
  let e : S ≃ₗ[ZMod 3] (half → ZMod 3) :=
    { toFun := fun f x => f.1 x.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun g => ⟨fun x =>
        if hx : x < τ x then g ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩
        else -g ⟨τ x, mem_filter.mpr ⟨mem_univ _, by
          rw [hinv]; exact lt_of_le_of_ne (not_lt.mp hx) (hnofix x)⟩⟩,
        (hS _).mpr fun x => by
          by_cases hx : x < τ x
          · have hnx : ¬τ x < x := not_lt.mpr (le_of_lt hx); simp [hx, hnx, hinv]
          · have hpx : τ x < x := lt_of_le_of_ne (not_lt.mp hx) (hnofix x)
            simp [hx, hpx, hinv]⟩
      left_inv := fun f => sub_ext (funext fun x => by
        dsimp only
        by_cases hx : x < τ x
        · simp [hx]
        · simp only [hx, ↓reduceDIte]; linear_combination -((hS f.1).mp f.2 x))
      right_inv := fun g => funext fun ⟨x, hx⟩ => by
        have hlt : x < τ x := (mem_filter.mp hx).2
        simp [hlt] }
  change finrank (ZMod 3) S = Fintype.card α / 2
  rw [LinearEquiv.finrank_eq e, Module.finrank_pi, Fintype.card_coe]; omega
private lemma ord3_part {α : Type*} [Fintype α] [DecidableEq α]
    (ρ : Equiv.Perm α) (hord : ∀ x, ρ (ρ (ρ x)) = x) :
    ∃ mins : Finset α, Disjoint mins (mins.image ρ) ∧ Disjoint mins (mins.image fun x => ρ (ρ x)) ∧
      Disjoint (mins.image ρ) (mins.image fun x => ρ (ρ x)) ∧ univ.filter (fun x => ρ x ≠ x) =
        mins ∪ mins.image ρ ∪ mins.image (fun x => ρ (ρ x)) := by
  let _ : LinearOrder α := LinearOrder.lift' (Fintype.equivFin α) (Fintype.equivFin α).injective
  let mins : Finset α := univ.filter fun x => x < ρ x ∧ x < ρ (ρ x)
  have hm : ∀ {x}, x ∈ mins → x < ρ x ∧ x < ρ (ρ x) := fun h => (mem_filter.mp h).2
  have hd01 : Disjoint mins (mins.image ρ) := disj_left fun x hx h1 => by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp h1
    exact not_lt.mpr (hm hy).1.le (by simpa [hord] using (hm hx).2)
  have hd02 : Disjoint mins (mins.image fun x => ρ (ρ x)) := disj_left fun x hx h2 => by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp h2
    exact not_lt.mpr (hm hy).2.le (by simpa [hord] using (hm hx).1)
  refine ⟨mins, hd01, hd02, disj_left fun _ h1 h2 => by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp h1; obtain ⟨z, hz, he⟩ := mem_image.mp h2
    exact Finset.disjoint_left.mp hd01 (ρ.injective he ▸ hy) (mem_image_of_mem ρ hz), ?_⟩
  ext x; simp only [mem_filter, mem_univ, true_and, mem_union, mem_image, mins]
  refine ⟨fun hne => ?_, ?_⟩
  · have h02 : x ≠ ρ (ρ x) := fun h => hne (by simpa [hord] using congrArg ρ h)
    rcases lt_or_gt_of_ne hne.symm with h01 | h10
    · exact (lt_or_gt_of_ne h02).elim (fun h => Or.inl (Or.inl ⟨h01, h⟩)) fun h20 =>
        Or.inl (Or.inr ⟨ρ (ρ x), ⟨by rwa [hord], by rw [hord]; exact h20.trans h01⟩, hord x⟩)
    · exact (lt_or_gt_of_ne (fun h : ρ x = _ => hne (ρ.injective h.symm))).elim
        (fun h12 => Or.inr ⟨ρ x, ⟨h12, by rwa [hord]⟩, hord x⟩) fun h21 =>
        Or.inl (Or.inr ⟨ρ (ρ x), ⟨by rw [hord]; exact h21.trans h10, by rwa [hord]⟩, hord x⟩)
  · rintro ((h | ⟨y, h, rfl⟩) | ⟨y, h, rfl⟩)
    exacts [h.1.ne', fun e => h.1.ne' (ρ.injective e), fun e => h.2.ne (by rwa [hord] at e)]
private lemma finrank_ord3 {α : Type*} [Fintype α] [DecidableEq α]
    (ρ : Equiv.Perm α) (hord : ∀ x, ρ (ρ (ρ x)) = x) :
    let fix : Finset α := univ.filter fun x => ρ x = x
    3 ∣ Fintype.card α - fix.card ∧
    ∀ (S : Submodule (ZMod 3) (α → ZMod 3)), (∀ f, f ∈ S ↔ ∀ x, f x + f (ρ x) + f (ρ (ρ x)) = 0) →
      finrank (ZMod 3) S = 2 * ((Fintype.card α - fix.card) / 3) + fix.card := by
  intro fix; obtain ⟨mins, hd01, hd02, hd12, hunion⟩ := ord3_part ρ hord
  set m1 := mins.image ρ; set m2 := mins.image fun x => ρ (ρ x)
  have hc1 : m1.card = mins.card := card_image_of_injective _ ρ.injective
  have hc2 : m2.card = mins.card := card_image_of_injective _ (ρ.injective.comp ρ.injective)
  have hcard3 : Fintype.card α - fix.card = 3 * mins.card := by
    have hs := Finset.card_filter_add_card_filter_not (s := univ) (fun x : α => ρ x = x)
    change fix.card + (univ.filter fun x => ρ x ≠ x).card = _ at hs
    rw [hunion, card_union_of_disjoint (disjoint_union_left.mpr ⟨hd02, hd12⟩),
      card_union_of_disjoint hd01, hc1, hc2, card_univ] at hs; omega
  let free : Finset α := mins ∪ m1 ∪ fix
  have hnf : ∀ x ∈ univ.filter (fun x => ρ x ≠ x), x ∉ fix := fun x hx hf =>
    (mem_filter.mp hx).2 (mem_filter.mp hf).2
  have hdf : Disjoint (mins ∪ m1) fix := disj_left fun x hx =>
    hnf x (hunion ▸ mem_union_left _ hx)
  have hnot : ∀ x, x ∉ free ↔ x ∈ m2 := fun x => by
    refine ⟨fun hn => ?_, fun hm hf => ?_⟩
    · by_cases h : ρ x = x
      · exact (hn (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩))).elim
      · exact (mem_union.mp (hunion ▸ mem_filter.mpr ⟨mem_univ _, h⟩)).resolve_left
          fun h1 => hn (mem_union_left _ h1)
    · rcases mem_union.mp hf with h1 | hfx
      · exact Finset.disjoint_left.mp (disjoint_union_left.mpr ⟨hd02, hd12⟩) h1 hm
      · exact hnf x (hunion ▸ mem_union_right _ hm) hfx
  have hsh : ∀ x ∈ m2, ρ x ∈ free ∧ ρ (ρ x) ∈ free := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx; rw [hord]
    exact ⟨mem_union_left _ (mem_union_left _ hy),
      mem_union_left _ (mem_union_right _ (mem_image_of_mem ρ hy))⟩
  refine ⟨⟨mins.card, hcard3⟩, fun S hS => ?_⟩
  let e : S ≃ₗ[ZMod 3] (free → ZMod 3) :=
    { toFun := fun f x => f.1 x.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
      invFun := fun g => ⟨fun x => if hx : x ∈ free then g ⟨x, hx⟩
        else -g ⟨ρ x, (hsh x ((hnot x).mp hx)).1⟩ - g ⟨ρ (ρ x), (hsh x ((hnot x).mp hx)).2⟩,
        (hS _).mpr fun x => by
          by_cases hfx : ρ x = x
          · have hx : x ∈ free := mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hfx⟩)
            simp only [hfx, hx, ↓reduceDIte]
            rw [show g ⟨x, hx⟩ + g ⟨x, hx⟩ + g ⟨x, hx⟩ = (3 : ZMod 3) * g ⟨x, hx⟩ by ring]
            exact zero_mul _
          · have hm : (x ∈ mins ∨ x ∈ m1) ∨ x ∈ m2 := by
              have h : x ∈ mins ∪ m1 ∪ m2 := hunion ▸ mem_filter.mpr ⟨mem_univ _, hfx⟩
              rwa [mem_union, mem_union] at h
            have h0 : ∀ {y}, y ∈ mins → y ∈ free ∧ ρ y ∈ free ∧ ρ (ρ y) ∉ free := fun hy =>
              ⟨mem_union_left _ (mem_union_left _ hy),
               mem_union_left _ (mem_union_right _ (mem_image_of_mem ρ hy)),
               (hnot _).mpr (mem_image_of_mem _ hy)⟩
            rcases hm with (h | h) | h
            · obtain ⟨a, b, c⟩ := h0 h; simp only [a, b, c, ↓reduceDIte, hord]; ring
            · obtain ⟨y, hy, rfl⟩ := mem_image.mp h
              obtain ⟨a, b, c⟩ := h0 hy; simp only [a, b, c, ↓reduceDIte, hord]; ring
            · simp only [(hnot x).mpr h, (hsh x h).1, (hsh x h).2, ↓reduceDIte]; ring⟩
      left_inv := fun f => sub_ext (funext fun x => by
        change (if hx : x ∈ free then f.1 x else -f.1 (ρ x) - f.1 (ρ (ρ x))) = f.1 x
        by_cases hx : x ∈ free; · simp [hx]
        rw [dif_neg hx]; linear_combination -((hS f.1).mp f.2 x))
      right_inv := fun g => funext fun ⟨x, hx⟩ => by simp [hx] }
  rw [LinearEquiv.finrank_eq e, Module.finrank_pi, Fintype.card_coe,
    card_union_of_disjoint hdf, card_union_of_disjoint hd01, hc1, hcard3]; omega
private lemma coset3p_fixed {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) :
    let _ : Fact p.Prime := ⟨hp⟩
    Fintype.card (Cos3p p) = 4 * (p + 1) ∧ (∀ x : Cos3p p, cAct x S ≠ x) ∧
    (univ.filter fun x : Cos3p p => cAct x modV = x).card = if p % 3 = 2 then 0 else 2 := by
  let _ : Fact p.Prime := ⟨hp⟩; let _ : Fact (Nat.Prime 3) := ⟨prime_three⟩
  have hS : ∀ x : Cos3p p, cAct x S ≠ x := by
    rintro ⟨_ | a, _⟩ h
    · exact absurd (congrArg Prod.fst h) (by simp [cAct, p1Act, S])
    · have h1 := congrArg Prod.fst h; dsimp [cAct] at h1
      by_cases ha : a = 0; · simp [p1Act, S, ha] at h1
      have hsq : a ^ 2 = -1 := by
        have h2 : -a⁻¹ = a := some_inj (by simpa [p1Act, S, ha] using h1)
        nth_rw 1 [sq, ← h2]; rw [neg_mul, inv_mul_cancel₀ ha]
      revert hsq; fin_cases a <;> intro hsq <;> cases hsq
  have hc := modV_coe
  have hVi : ∀ {q : ℕ} [Fact q.Prime] (u : Option (ZMod q)),
      p1Act u modV = u ↔ ∃ a : ZMod q, u = some a ∧ a ^ 2 + a + 1 = 0 := fun u => by
    have e00 := mat_at hc 0 0; have e01 := mat_at hc 0 1
    have e10 := mat_at hc 1 0; have e11 := mat_at hc 1 1
    cases u with
    | none => simp [p1Act, e10, e11]
    | some a =>
      dsimp only [p1Act]; rw [e00, e01, e10, e11]
      simp only [of_apply, cons_val_zero, cons_val_one,
        cons_val_fin_one, Int.cast_one, Int.cast_neg, Int.cast_zero, mul_one, mul_zero, zero_add]
      by_cases ha : a + 1 = 0
      · have ha1 : a = -1 := eq_neg_of_add_eq_zero_left ha; subst ha1; simp
      · rw [if_neg ha]; simp only [Option.some.injEq, exists_eq_left']
        refine ⟨fun h => ?_, fun h => by
          rw [show (-1 : ZMod _) = a * (a + 1) by linear_combination -h,
            mul_assoc, mul_inv_cancel₀ ha, mul_one]⟩
        have h2 := congrArg (· * (a + 1)) h
        simp only [mul_assoc, inv_mul_cancel₀ ha, mul_one] at h2; linear_combination -h2
  have hV3 : ∀ u : Option (ZMod 3), p1Act u modV = u ↔ u = some 1 := fun u =>
    (hVi u).trans ⟨fun ⟨a, e, ha⟩ => e.trans (by
      revert ha; fin_cases a <;> intro h <;> first | rfl | cases h),
      fun e => e ▸ ⟨1, rfl, rfl⟩⟩
  refine ⟨by simp [Cos3p, Fintype.card_prod, Fintype.card_option, ZMod.card], hS, ?_⟩
  by_cases hm2 : p % 3 = 2
  · simp only [hm2, ↓reduceIte, card_eq_zero, Finset.filter_eq_empty_iff, mem_univ,
      forall_true_left]
    rintro ⟨_, v⟩ h; obtain ⟨a, _, ha⟩ := (hVi v).mp (congrArg Prod.snd h)
    have ha3 : a ^ 3 = 1 := by linear_combination (a - 1) * ha
    let au := Units.mk0 a fun e => by simp [e] at ha
    have hau3 : au ^ 3 = 1 := u_ext (by simpa [au] using ha3)
    have haup : au ^ (p - 1) = 1 := by
      rw [← (show Fintype.card (ZMod p)ˣ = p - 1 by rw [card_units_phi, totient_prime hp])]
      exact pow_card_eq_one
    have ha1 : a = 1 := congrArg Units.val (show au = 1 by
      have : au ^ (p - 1 + 2) = 1 := by
        rw [show p - 1 + 2 = 3 * ((p + 1) / 3) by omega, pow_mul, hau3, one_pow]
      rw [pow_add, haup, one_mul] at this
      calc au = au ^ 2 * au := by rw [this, one_mul]
        _ = 1 := by simpa [pow_succ] using hau3)
    exact hp3 (((dvd_prime prime_three).mp ((zm_ndvd 3 p).mp
      (by rw [ha1] at ha; exact_mod_cast ha))).resolve_left hp.one_lt.ne')
  · simp only [hm2, ↓reduceIte]
    have hp1 : 3 ∣ p - 1 := by
      have : p % 3 ≠ 0 := fun h =>
        hp3 (((dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h)).resolve_left (by omega)).symm
      omega
    have := hp.two_le; obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    set ωu := g ^ ((p - 1) / 3); set ω : ZMod p := ωu.val
    have ho : orderOf ωu = 3 := by
      rw [orderOf_pow' g (by omega), orderOf_eq_card_of_forall_mem_zpowers hg,
        card_fintype, card_units_phi, totient_prime hp, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hp1)]
      exact Nat.div_eq_of_eq_mul_left (by omega) (by omega)
    have hω3 : ω ^ 3 = 1 := by
      have h1 : ωu ^ 3 = 1 := ho ▸ pow_orderOf_eq_one ωu
      exact (val_pow ωu 3).symm.trans (congrArg Units.val h1)
    have hω1 : ω ≠ 1 := fun e => by
      have : ωu = 1 := u_ext (show ωu.val = (1 : (ZMod p)ˣ).val from e)
      rw [this, orderOf_one] at ho; omega
    have hcyc : ω ^ 2 + ω + 1 = 0 := (mul_eq_zero.mp (show (ω - 1) * _ = 0 by
      linear_combination hω3)).resolve_left (sub_ne_zero.mpr hω1)
    rw [show (univ.filter fun x : Cos3p p => cAct x modV = x) =
        {(some 1, some ω), (some 1, some (ω ^ 2))} by
      ext ⟨u, v⟩; rw [mem_filter, mem_insert, mem_singleton]
      simp only [mem_univ, true_and, cAct, Prod.mk.injEq, hV3, hVi]
      exact ⟨fun ⟨e, a, eva, ha⟩ => (mul_eq_zero.mp (show (a - ω) * (a - ω ^ 2) = 0 by
          linear_combination ha - a * hcyc + hω3)).imp
          (fun h => ⟨e, eva.trans (congrArg some (sub_eq_zero.mp h))⟩)
          (fun h => ⟨e, eva.trans (congrArg some (sub_eq_zero.mp h))⟩),
        fun h => h.elim (fun ⟨e1, e2⟩ => ⟨e1, ω, e2, hcyc⟩) fun ⟨e1, e2⟩ =>
          ⟨e1, ω ^ 2, e2, by linear_combination (ω ^ 2 - ω + 1) * hcyc⟩⟩,
      card_pair fun h => hω1 (mul_left_cancel₀ ωu.ne_zero
        (by rw [mul_one, ← sq]; exact (some_inj (Prod.mk.inj h).2).symm))]
private lemma rk_shap {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) :
    let _ : Fact p.Prime := ⟨hp⟩
    finrank (ZMod 3) (shZ1 p) = (if p % 3 = 2 then (14 * p + 14) / 3 else (14 * p + 16) / 3) ∧
    finrank (ZMod 3) (LinearMap.range (shCob p)) = 4 * p + 3 := by
  let _ : Fact p.Prime := ⟨hp⟩; obtain ⟨hcard, hSnofix, hVfix⟩ := coset3p_fixed hp hp3
  have hS_inv : ∀ x : Cos3p p, (cPerm S) ((cPerm S) x) = x := fun x => by
      change cAct (cAct x S) S = x; rw [cAct_mul, ← sq, modS_sq, cAct_neg, cAct_1]
  have hV_ord : ∀ x : Cos3p p, (cPerm modV) ((cPerm modV) ((cPerm modV) x)) = x := fun x => by
    change cAct (cAct (cAct x modV) modV) modV = x
    rw [cAct_mul, cAct_mul, ← pow_three, modV_cube, cAct_neg, cAct_1]
  let ZS : Submodule (ZMod 3) (Cos3p p → ZMod 3) :=
    { carrier := {f | ∀ x, f x + f (cPerm S x) = 0}
      add_mem' := fun {a b} ha hb x => by
        change (a x + b x) + (a _ + b _) = 0; linear_combination ha x + hb x
      zero_mem' := fun _ => by simp
      smul_mem' := fun c {a} ha x => by
        change c * a x + c * a _ = 0; linear_combination c * ha x }
  let ZV : Submodule (ZMod 3) (Cos3p p → ZMod 3) :=
    { carrier := {f | ∀ x, f x + f (cPerm modV x) + f (cPerm modV (cPerm modV x)) = 0}
      add_mem' := fun {a b} ha hb x => by
        change (a x + b x) + (a _ + b _) + (a _ + b _) = 0; linear_combination ha x + hb x
      zero_mem' := fun _ => by simp
      smul_mem' := fun c {a} ha x => by
        change c * a x + c * a _ + c * a _ = 0; linear_combination c * ha x }
  have hfS : finrank (ZMod 3) ZS = 2 * (p + 1) := by
    rw [finrank_anti (cPerm S) hS_inv hSnofix ZS (fun _ => Iff.rfl), hcard]; omega
  have hfV := (finrank_ord3 (cPerm modV) hV_ord).2 ZV (fun _ => Iff.rfl)
  rw [hcard] at hfV; change (univ.filter fun x : Cos3p p => cAct x modV = x).card = _ at hVfix
  let eZ : shZ1 p ≃ₗ[ZMod 3] ZS × ZV :=
    { toFun := fun fv => (⟨fv.1.1, fv.2.1⟩, ⟨fv.1.2, fv.2.2⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun ab => ⟨(ab.1.1, ab.2.1), ab.1.2, ab.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hfZ : finrank (ZMod 3) (shZ1 p) =
      if p % 3 = 2 then (14 * p + 14) / 3 else (14 * p + 16) / 3 := by
    rw [LinearEquiv.finrank_eq eZ, Module.finrank_prod, hfS, hfV]
    have hVfix' : (univ.filter fun x : Cos3p p => cPerm modV x = x).card =
        if p % 3 = 2 then 0 else 2 := hVfix
    rw [hVfix']
    have hp0 : p % 3 ≠ 0 := fun h0 =>
      hp3 (((dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h0)).resolve_left (by omega)).symm
    by_cases hm : p % 3 = 2 <;> simp [hm] <;> omega
  have hker : LinearMap.ker (shCob p) =
      Submodule.span (ZMod 3) ({fun _ : Cos3p p => (1 : ZMod 3)} : Set (Cos3p p → ZMod 3)) := by
    ext h; simp only [LinearMap.mem_ker, Submodule.mem_span_singleton]; constructor
    · intro hh
      have hS : ∀ x, h (cAct x S) = h x := fun x =>
        sub_eq_zero.mp (congr_fun (congrArg (fun z : shZ1 p => z.1.1) hh) x)
      have hV : ∀ x, h (cAct x modV) = h x := fun x =>
        sub_eq_zero.mp (congr_fun (congrArg (fun z : shZ1 p => z.1.2) hh) x)
      let M : Subgroup SL2 :=
        { carrier := {g | ∀ x, h (cAct x g) = h x}
          one_mem' := fun x => by rw [cAct_1]
          mul_mem' := fun {a b} ha hb x => by rw [← cAct_mul, hb, ha]
          inv_mem' := fun {a} ha x => by
            have := ha (cAct x a⁻¹); rw [cAct_mul, inv_mul_cancel, cAct_1] at this
            exact this.symm }
      have htop : M = ⊤ := eq_top_iff.mpr (by
        rw [← sl2_gen_SV, closure_le]; rintro g (rfl | rfl)
        · exact hS
        · exact hV)
      refine ⟨h (none, none), funext fun x => ?_⟩
      obtain ⟨σ, rfl⟩ := cosetAct_trans hp hp3 x
      have hσM : σ ∈ M := by rw [htop]; trivial
      change h (none, none) * 1 = h (cAct (none, none) σ); rw [mul_one, hσM]
    · rintro ⟨c, rfl⟩
      apply sub_ext; ext x <;> simp [shCob]
  have hfker : finrank (ZMod 3) (LinearMap.ker (shCob p)) = 1 := by
    rw [hker, finrank_span_singleton]; intro h0; exact one_ne_zero (congr_fun h0 (none, none))
  have hrn := finrank_range_add_finrank_ker (shCob p); rw [hfker, Module.finrank_pi, hcard] at hrn
  exact ⟨hfZ, by omega⟩

/-- Exact count of all normal index-3 subgroups of `Γ₀(3p)` for prime `p ≠ 3`. -/
theorem card_normal_index3 {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) :
    Nat.card {H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ) //
      IsNormalIndexThree (CongruenceSubgroup.Gamma0 (3 * p)) H} =
      if p % 3 = 2 then (3 ^ ((2 * p + 5) / 3) - 1) / 2
      else (3 ^ ((2 * p + 7) / 3) - 1) / 2 := by
  let _ : Fact p.Prime := ⟨hp⟩; obtain ⟨hlin, hker, hsurj⟩ := shap_exact hp hp3
  obtain ⟨hfZ, hfB⟩ := rk_shap hp hp3; set B1 := LinearMap.range (shCob p)
  let qmap : (shZ1 p ⧸ B1) → (Gamma0 (3 * p) →* MulZ3) := Quotient.lift shEv fun a b hab => by
      have hmem : a - b ∈ B1 := (Submodule.quotientRel_def B1).mp hab
      have h0 : shEv (a + (-1 : ZMod 3) • b) = 1 :=
        (hker _).mpr (by rwa [sub_eq_add_neg, ← neg_one_smul (ZMod 3) b] at hmem)
      ext g
      have h1 : toAdd (shEv (a + (-1 : ZMod 3) • b) g) = 0 :=
        congrArg (fun f : _ →* MulZ3 => toAdd (f g)) h0
      rw [(hlin a _ (-1) g).1, (hlin b b (-1) g).2] at h1
      change toAdd (shEv a g) = toAdd (shEv b g); linear_combination h1
  have hbij : Bijective qmap := by
    refine ⟨?_, fun φ => let ⟨fv, hfv⟩ := hsurj φ; ⟨Submodule.Quotient.mk fv, hfv⟩⟩
    intro x y hxy; obtain ⟨a, rfl⟩ := mkQ_surj B1 x; obtain ⟨b, rfl⟩ := mkQ_surj B1 y
    apply (Submodule.Quotient.eq B1).mpr; rw [sub_eq_add_neg, ← neg_one_smul (ZMod 3) b, ← hker]
    ext g; change toAdd (shEv (a + (-1 : ZMod 3) • b) g) = 0
    rw [(hlin a _ (-1) g).1, (hlin b b (-1) g).2]
    have : toAdd (shEv a g) = toAdd (shEv b g) := congrArg (fun f : _ →* MulZ3 => toAdd (f g)) hxy
    linear_combination this
  set d : ℕ := if p % 3 = 2 then (2 * p + 5) / 3 else (2 * p + 7) / 3
  have hfq : finrank (ZMod 3) (shZ1 p ⧸ B1) = d := by
    have hadd := finrank_quotient_add_finrank B1; rw [hfZ, hfB] at hadd
    have hp0 : p % 3 ≠ 0 := fun h0 =>
      hp3 (((dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h0)).resolve_left (by omega)).symm
    by_cases hm : p % 3 = 2 <;> simp only [hm, ↓reduceIte, d] at hadd ⊢ <;> omega
  have hcard_char : Nat.card {φ : Gamma0 (3 * p) →* MulZ3 // True} = 3 ^ d := by
    rw [card_congr (Equiv.subtypeUnivEquiv fun _ => trivial),
      ← card_congr (Equiv.ofBijective qmap hbij), Module.natCard_eq_pow_finrank (K := ZMod 3), hfq,
      show Nat.card (ZMod 3) = 3 by rw [card_fintype]; rfl]
  have hres := card_idx3 (Gamma0 (3 * p))
    (fun _ => True) (fun _ => True) trivial (fun _ _ => trivial) (fun _ _ => Iff.rfl) hcard_char
  simp only [and_true] at hres; rw [hres]
  by_cases hm : p % 3 = 2 <;> simp [hm, d]
private lemma natCard_and_not {α : Type*} (P Q : α → Prop) (hfin : 0 < Nat.card {x // P x}) :
    Nat.card {x // P x ∧ ¬Q x} = Nat.card {x // P x} - Nat.card {x // P x ∧ Q x} := by
  have _ : Finite {x // P x} := Nat.finite_of_card_ne_zero hfin.ne'
  let _ : Fintype {x // P x} := Fintype.ofFinite _
  let _ : DecidablePred (fun a : {x // P x} => Q a.1) := Classical.decPred _
  have e : ∀ R : α → Prop, {a : {x // P x} // R a.1} ≃ {x // P x ∧ R x} := fun R =>
    ⟨fun x => ⟨x.1.1, x.1.2, x.2⟩, fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [← card_congr (e _), ← card_congr (e Q)]; simp only [card_fintype]
  exact Fintype.card_subtype_compl (fun a : {x // P x} => Q a.1)

/-- Exact count of noncongruence normal index-3 subgroups of `Γ₀(3p)`. -/
theorem card_noncongruence_normal_index3 {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) :
    Nat.card {H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ) //
      IsNormalIndexThree (CongruenceSubgroup.Gamma0 (3 * p)) H ∧
        ¬CongruenceSubgroup.IsCongruenceSubgroup H} =
      (if p % 3 = 2 then (3 ^ ((2 * p + 5) / 3) - 1) / 2 else (3 ^ ((2 * p + 7) / 3) - 1) / 2) -
      (if p % 3 = 2 then 4 else 13) := by
  have htot := card_normal_index3 hp hp3
  rw [natCard_and_not _ _ (by
    rw [htot]; have := hp.two_le
    split_ifs <;> [have := Nat.pow_le_pow_right (n := 3) (by omega) (show 3 ≤ (2 * p + 5) / 3 by
      omega);
      have := Nat.pow_le_pow_right (n :=
        3) (by omega) (show 3 ≤ (2 * p + 7) / 3 by omega)] <;> omega),
    htot, card_congruence_normal_index3 hp hp3]

/-- Existence of a noncongruence normal index-3 subgroup of `Γ₀(3p)` for every prime `p ≠ 3`. -/
theorem exists_noncongruence_normal_index3 {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) :
    ∃ H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ),
      IsNormalIndexThree (CongruenceSubgroup.Gamma0 (3 * p)) H ∧
        ¬CongruenceSubgroup.IsCongruenceSubgroup H := by
  have hc := card_noncongruence_normal_index3 hp hp3
  have hpos : 0 < Nat.card {H : Subgroup SL2 // IsNormIdx3 (Gamma0 (3 * p)) H ∧
        ¬IsCongruenceSubgroup H} := by
    rw [hc]; have hp2 := hp.two_le
    by_cases hm : p % 3 = 2
    · simp only [hm, ↓reduceIte]
      have : 3 ^ 3 ≤ 3 ^ ((2 * p + 5) / 3) := Nat.pow_le_pow_right (by omega) (by omega); omega
    · simp only [hm, ↓reduceIte]
      have hp7 : 7 ≤ p := by
        have h2 := hp.eq_two_or_odd; have h3 : p % 3 ≠ 0 := fun e =>
          hp3 (((dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero e)).resolve_left (by omega)).symm
        omega
      have : 3 ^ 7 ≤ 3 ^ ((2 * p + 7) / 3) := Nat.pow_le_pow_right (by omega) (by omega); omega
  obtain ⟨⟨x⟩, _⟩ := card_pos_iff.mp hpos; exact ⟨x.1, x.2⟩
private def orbInf (p : ℕ) : Finset (Cos3p p) := {(none, none)}
private def orb3 (p : ℕ) [Fact p.Prime] : Finset (Cos3p p) :=
  univ.image fun y : ZMod p => ((none : Option (ZMod 3)), some y)
private def orbP (p : ℕ) : Finset (Cos3p p) :=
  univ.image fun x : ZMod 3 => (some x, (none : Option (ZMod p)))
private def orb0 (p : ℕ) [Fact p.Prime] : Finset (Cos3p p) :=
  univ.filter fun z : Cos3p p => z.1.isSome ∧ z.2.isSome
private def shZ1U (p : ℕ) [Fact p.Prime] : Submodule (ZMod 3) (shZ1 p) where
  carrier := {fv |
    (∀ x : Cos3p p, cAct x modV = x → fv.1.2 x = 0) ∧
    (∑ x ∈ orbInf p, (fv.1.2 x + fv.1.1 (cAct x modV))) = 0 ∧
    (∑ x ∈ orb3 p, (fv.1.2 x + fv.1.1 (cAct x modV))) = 0 ∧
    (∑ x ∈ orbP p, (fv.1.2 x + fv.1.1 (cAct x modV))) = 0}
  add_mem' {a b} ha hb :=
    ⟨fun x hx => by change a.1.2 x + b.1.2 x = 0; rw [ha.1 x hx, hb.1 x hx, add_zero],
     by have : (∑ x ∈ orbInf p, ((a.1.2 x + b.1.2 x) + (a.1.1 (cAct x modV) +
          b.1.1 (cAct x modV)))) = (∑ x ∈ orbInf p, (a.1.2 x + a.1.1 (cAct x modV))) +
          (∑ x ∈ orbInf p, (b.1.2 x + b.1.1 (cAct x modV))) := by
          rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
        exact this.trans (by rw [ha.2.1, hb.2.1, add_zero]),
     by have : (∑ x ∈ orb3 p, ((a.1.2 x + b.1.2 x) + (a.1.1 (cAct x modV) + b.1.1 (cAct x modV)))) =
          (∑ x ∈ orb3 p, (a.1.2 x + a.1.1 (cAct x modV))) +
          (∑ x ∈ orb3 p, (b.1.2 x + b.1.1 (cAct x modV))) := by
          rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
        exact this.trans (by rw [ha.2.2.1, hb.2.2.1, add_zero]),
     by have : (∑ x ∈ orbP p, ((a.1.2 x + b.1.2 x) + (a.1.1 (cAct x modV) + b.1.1 (cAct x modV)))) =
          (∑ x ∈ orbP p, (a.1.2 x + a.1.1 (cAct x modV))) +
          (∑ x ∈ orbP p, (b.1.2 x + b.1.1 (cAct x modV))) := by
          rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
        exact this.trans (by rw [ha.2.2.2, hb.2.2.2, add_zero])⟩
  zero_mem' := ⟨fun _ _ => rfl, by simp, by simp, by simp⟩
  smul_mem' c {a} ha := ⟨fun x hx => by change c * a.1.2 x = 0; rw [ha.1 x hx, mul_zero],
     by have : (∑ x ∈ orbInf p, (c * a.1.2 x + c * a.1.1 (cAct x modV))) =
          c * ∑ x ∈ orbInf p, (a.1.2 x + a.1.1 (cAct x modV)) := by
          rw [Finset.mul_sum]; exact sum_congr rfl fun _ _ => by ring
        exact this.trans (by rw [ha.2.1, mul_zero]),
     by have : (∑ x ∈ orb3 p, (c * a.1.2 x + c * a.1.1 (cAct x modV))) =
          c * ∑ x ∈ orb3 p, (a.1.2 x + a.1.1 (cAct x modV)) := by
          rw [Finset.mul_sum]; exact sum_congr rfl fun _ _ => by ring
        exact this.trans (by rw [ha.2.2.1, mul_zero]),
     by have : (∑ x ∈ orbP p, (c * a.1.2 x + c * a.1.1 (cAct x modV))) =
          c * ∑ x ∈ orbP p, (a.1.2 x + a.1.1 (cAct x modV)) := by
          rw [Finset.mul_sum]; exact sum_congr rfl fun _ _ => by ring
        exact this.trans (by rw [ha.2.2.2, mul_zero])⟩
private lemma shap_sum0 {p : ℕ} [Fact p.Prime] {fv : shZ1 p} (hfv : fv ∈ shZ1U p) :
    (∑ x ∈ orb0 p, (fv.1.2 x + fv.1.1 (cAct x modV))) = 0 := by
  have hS : (∑ x : Cos3p p, fv.1.1 x) = 0 := (mul_eq_zero.mp (show (2 : ZMod 3) * _ = 0 by
    calc (2 : ZMod 3) * ∑ x, fv.1.1 x = (∑ x, fv.1.1 x) + ∑ x, fv.1.1 (cAct x S) := by
          have h := Equiv.sum_comp (cPerm S) fv.1.1; dsimp [cPerm] at h; rw [h]; ring
      _ = ∑ x, (fv.1.1 x + fv.1.1 (cAct x S)) := sum_add_distrib.symm
      _ = 0 := sum_eq_zero fun x _ => fv.2.1 x)).resolve_left (fun h => by cases h)
  let ρ : Equiv.Perm (Cos3p p) := cPerm modV
  obtain ⟨mins, hd01, hd02, hd12, hunion⟩ := ord3_part ρ fun x => by
    change cAct (cAct (cAct x modV) modV) modV = x
    rw [cAct_mul, cAct_mul, ← pow_three, modV_cube, cAct_neg, cAct_1]
  have hV : (∑ x : Cos3p p, fv.1.2 x) = 0 := by
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun x => ρ x = x),
      sum_eq_zero (fun x hx => hfv.1 x (by simpa [ρ, cPerm] using (mem_filter.mp hx).2)), zero_add,
        hunion,
      Finset.sum_union (disjoint_union_left.mpr ⟨hd02, hd12⟩), Finset.sum_union hd01,
      Finset.sum_image fun _ _ _ _ h => ρ.injective h,
      Finset.sum_image fun _ _ _ _ h => ρ.injective (ρ.injective h),
      ← sum_add_distrib, ← sum_add_distrib]
    exact sum_eq_zero fun x _ => fv.2.2 x
  have htot : (∑ x : Cos3p p, (fv.1.2 x + fv.1.1 (cAct x modV))) = 0 := by
    have h := (Equiv.sum_comp ρ fv.1.1).trans hS; dsimp [ρ, cPerm] at h
    rw [sum_add_distrib, hV, h, add_zero]
  have hu : (univ : Finset (Cos3p p)) = orbInf p ∪ orb3 p ∪ orbP p ∪ orb0 p := by
    ext ⟨u, v⟩; cases u <;> cases v <;> simp [orbInf, orb3, orbP, orb0]
  rw [hu, Finset.sum_union (disj_left fun ⟨u, v⟩ => by
      cases u <;> cases v <;> simp [orbInf, orb3, orbP, orb0]),
    Finset.sum_union (disj_left fun ⟨u, v⟩ => by
      cases u <;> cases v <;> simp [orbInf, orb3, orbP]),
    Finset.sum_union (disj_left fun ⟨u, v⟩ => by
      cases u <;> cases v <;> simp [orbInf, orb3]),
    hfv.2.1, hfv.2.2.1, hfv.2.2.2, zero_add, zero_add, zero_add] at htot
  exact htot
private lemma conj_trace (σ γ : SL2) : (σ * γ * σ⁻¹) 0 0 + (σ * γ * σ⁻¹) 1 1 = γ 0 0 + γ 1 1 := by
  have : Matrix.trace (σ * γ * σ⁻¹).1 = Matrix.trace γ.1 := by
    change Matrix.trace (σ.1 * γ.1 * σ⁻¹.1) = _
    rw [Matrix.trace_mul_cycle, ← SL2_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, one_mul]
  simpa only [Matrix.trace_fin_two] using this
private lemma ell_conj_V {γ : SL2} (htr : γ 0 0 + γ 1 1 = -1) :
    ∃ σ : SL2, γ = -(σ * modV * σ⁻¹) ∨ γ = σ * modV ^ 2 * σ⁻¹ := by
  obtain ⟨z0, hz0, hfix⟩ := ell_fixedPt (Or.inr (Or.inr htr)); let zH : UpperHalfPlane := ⟨z0, hz0⟩
  obtain ⟨σ, hσfd⟩ := exists_smul_mem_fd zH
  have hsm : ∀ (g : SL2) (w : UpperHalfPlane),
      ((g • w : UpperHalfPlane) : ℂ) = moebius g w.1 := fun g w => by
    rw [UpperHalfPlane.specialLinearGroup_apply]; simp [moebius]
  let δ := σ * γ * σ⁻¹
  have hδf : δ • (σ • zH) = σ • zH := by
    rw [show δ • (σ • zH) = σ • (γ • zH) by simp [δ, mul_smul],
      show γ • zH = zH from UpperHalfPlane.ext ((hsm γ zH).trans hfix)]
  have hδtr : δ 0 0 + δ 1 1 = -1 := (conj_trace σ γ).trans htr
  have hne : δ ≠ 1 ∧ δ ≠ -1 := ⟨fun h => by simp [h] at hδtr, fun h => by
    rw [h] at hδtr; norm_num [show (-1 : SL2) 0 0 = -1 from rfl,
      show (-1 : SL2) 1 1 = -1 from rfl] at hδtr⟩
  have hnotI : σ • zH ≠ UpperHalfPlane.I := fun hI => by
    rcases by simpa using stabilizer_I.mp (hI ▸ hδf) with h | h | h | h
    · exact hne.1 h
    · exact hne.2 h
    · simp [h, S] at hδtr
    · rw [h] at hδtr
      have h00 : (-S : SL2) 0 0 = 0 := by change (-S.1) 0 0 = 0; simp [coe_S]
      have h11 : (-S : SL2) 1 1 = 0 := by change (-S.1) 1 1 = 0; simp [coe_S]
      omega
  obtain ⟨τ, hfixρ⟩ : ∃ τ : SL2, (τ * γ * τ⁻¹) • UpperHalfPlane.ρ = UpperHalfPlane.ρ := by
    have hor : σ • zH = UpperHalfPlane.ρ ∨ σ • zH = (1 : ℝ) +ᵥ UpperHalfPlane.ρ := by
      by_contra h; exact (stabilizer_of_ne hσfd hδf hnotI
        (h ∘ Or.inl) (h ∘ Or.inr)).elim hne.1 hne.2
    rcases hor with h | h; · exact ⟨σ, h ▸ hδf⟩
    have hTρ : (1 : ℝ) +ᵥ UpperHalfPlane.ρ = T • UpperHalfPlane.ρ :=
      UpperHalfPlane.ext (by rw [UpperHalfPlane.coe_vadd, hsm, moeb_T]; simp [add_comm])
    exact ⟨T⁻¹ * σ, by
      rw [show T⁻¹ * σ * γ * (T⁻¹ * σ)⁻¹ = T⁻¹ * δ * T by simp [δ, mul_assoc],
        mul_smul, mul_smul, ← hTρ, ← h, hδf, h, hTρ, inv_smul_smul]⟩
  set η := τ * γ * τ⁻¹; have hηtr : η 0 0 + η 1 1 = -1 := (conj_trace τ γ).trans htr
  have hmul := (div_eq_iff (mb_den η UpperHalfPlane.ρ.2)).mp
    ((hsm η _).symm.trans (congrArg UpperHalfPlane.coe hfixρ))
  have hρ2 : (UpperHalfPlane.ρ : ℂ) ^ 2 = -(UpperHalfPlane.ρ : ℂ) - 1 := by
    have hρc : (UpperHalfPlane.ρ : ℂ) = (-1 + I * sqrt 3) / 2 := by
      simp [UpperHalfPlane.ρ, Complex.ext_iff]
    have hs3 : ((sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
      exact_mod_cast sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    rw [hρc]; linear_combination -(1 / 4 : ℂ) * hs3 + (sqrt 3 : ℂ) ^ 2 / 4 * I_sq
  have hlin : ((η 0 0 - η 1 1 + η 1 0 : ℤ) : ℂ) * UpperHalfPlane.ρ + ↑(η 0 1 + η 1 0) = 0 := by
    push_cast; linear_combination hmul + (η 1 0 : ℂ) * hρ2
  have ha : η 0 0 - η 1 1 + η 1 0 = 0 := cast_eq_zero.mp ((mul_eq_zero.mp
    (by simpa using congrArg Complex.im hlin)).resolve_right UpperHalfPlane.ρ.2.ne')
  have hb : η 0 1 + η 1 0 = 0 := cast_eq_zero.mp (by simpa [ha] using hlin); have hdet := det_eq η
  have hd : η 1 1 = -1 ∨ η 1 1 = 0 := by
    have : η 1 1 * (η 1 1 + 1) = 0 := by
      rw [show η 0 0 = -1 - η 1 1 by omega, show η 0 1 = -(2 * η 1 1 + 1) by omega,
        show η 1 0 = 2 * η 1 1 + 1 by omega] at hdet; nlinarith
    rcases mul_eq_zero.mp this with h | h <;> omega
  have hSi : S⁻¹ = -S := mul_left_cancel (a := S)
    (by rw [mul_inv_cancel, mul_neg, ← sq, modS_sq, neg_neg])
  have hc1 : (-(S⁻¹ * modV * S)).1 = !![0, 1; -1, -1] := by
    rw [hSi, modV]; ext i j; change (-((-S.1) * (T.1 * S.1) * S.1)) i j = _
    fin_cases i <;> fin_cases j <;> simp [coe_S, coe_T]
  have hc2 : (S⁻¹ * modV ^ 2 * S).1 = !![-1, -1; 1, 0] := by
    have : S⁻¹ * modV ^ 2 * S = (-(S⁻¹ * modV * S)) ^ 2 := by rw [neg_sq, sq, sq]; group
    rw [this]; change _ ^ 2 = _; rw [sq, hc1]; ext i j; fin_cases i <;> fin_cases j <;> simp
  refine ⟨τ⁻¹ * S⁻¹, ?_⟩; rcases hd with hd | hd
  · have he : η = -(S⁻¹ * modV * S) := sub_ext (by
      rw [hc1]; ext i j; fin_cases i <;> fin_cases j <;> dsimp <;> omega)
    exact Or.inl (by calc γ = τ⁻¹ * η * τ := by simp [η, mul_assoc]
      _ = _ := by rw [he]; simp [mul_assoc])
  · have he : η = S⁻¹ * modV ^ 2 * S := sub_ext (by
      rw [hc2]; ext i j; fin_cases i <;> fin_cases j <;> dsimp <;> omega)
    exact Or.inr (by calc γ = τ⁻¹ * η * τ := by simp [η, mul_assoc]
      _ = _ := by rw [he]; simp [mul_assoc])
private lemma shap_unr {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) [Fact p.Prime] (fv : shZ1 p) :
      IsUnram (Gamma0 (3 * p))
        ((shEv fv).ker.map (Gamma0 (3 * p)).subtype) ↔
      fv ∈ shZ1U p := by
  let _ : Fact (Nat.Prime 3) := ⟨prime_three⟩; let Γ := Gamma0 (3 * p)
  have hmk : ∀ (fv : shZ1 p) γ (hγ : γ ∈ Γ),
      γ ∈ (shEv fv).ker.map Γ.subtype ↔ (shapL fv γ).val (none, none) = 0 :=
    fun fv γ hγ => ⟨fun ⟨_, hg, he⟩ => he ▸ hg, fun h => ⟨⟨γ, hγ⟩, h, rfl⟩⟩
  have hTn : ∀ (n : ℕ) (x : Cos3p p), cAct x (T ^ n) =
      (x.1.map (· + (n : ZMod 3)), x.2.map (· + (n : ZMod p))) := fun n => by
    induction n with
    | zero => rintro ⟨u, v⟩; cases u <;> cases v <;> simp [cAct_1]
    | succ n ih =>
      rintro ⟨u, v⟩; rw [pow_succ, ← cAct_mul, ih]
      cases u <;> cases v <;> simp [cAct, p1Act, Nat.cast_add, add_assoc]
  have hTv : ∀ (fv : shZ1 p) (n : ℕ) x, (shapL fv (T ^ n)).val x =
      ∑ j ∈ range n, (fv.1.2 (cAct x (T ^ j)) +
        fv.1.1 (cAct (cAct x (T ^ j)) modV)) := fun fv n => by
    induction n with
    | zero => intro _; simp [map_one]; rfl
    | succ n ih =>
      intro x; rw [pow_succ, shap_mul, ih, Finset.sum_range_succ, shap_T]
  let width : Cos3p p → ℕ
    | (none, none) => 1 | (none, some _) => p | (some _, none) => 3 | (some _, some _) => 3 * p
  let orb : Cos3p p → Finset (Cos3p p)
    | (none, none) => orbInf p | (none, some _) => orb3 p
    | (some _, none) => orbP p | (some _, some _) => orb0 p
  have hc3p := cop3_prime hp hp3
  have horb : ∀ (fv : shZ1 p) (x : Cos3p p), 0 < width x ∧ (∀ n, cAct x (T ^ n) = x ↔ width x ∣ n) ∧
      (shapL fv (T ^ width x)).val x = ∑ y ∈ orb x, (fv.1.2 y + fv.1.1 (cAct y modV)) := by
    intro fv x
    have hmod_inj : ∀ {q : ℕ} [NeZero q] (i j : ℕ), i < q → j < q → (i : ZMod q) = j → i = j :=
      fun i j hi hj h => by
        rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h
    rcases x with ⟨_ | a, _ | b⟩
    · exact ⟨zero_lt_one, fun n => by simp [hTn, width],
        by rw [hTv]; simp [width, orb, orbInf, cAct_1]⟩
    · refine ⟨hp.pos, fun n => by simp [hTn, width, zm_ndvd], ?_⟩
      rw [hTv]; dsimp [width, orb]; simp only [hTn, Option.map_none, Option.map_some]
      have hb : (range p).image (fun j : ℕ => ((none : Option (ZMod 3)), some (b + j))) =
          orb3 p := by
        ext ⟨u, v⟩; simp only [mem_image, mem_range, orb3, mem_univ, true_and, Prod.mk.injEq]
        exact ⟨fun ⟨j, _, h⟩ => ⟨b + j, h⟩, fun ⟨y, h⟩ => ⟨(y - b).val, (y - b).val_lt, by
          simpa using h⟩⟩
      rw [← hb, Finset.sum_image fun i hi j hj h => hmod_inj i j (mem_range.mp hi)
        (mem_range.mp hj) (add_left_cancel (some_inj (Prod.mk.inj h).2))]
    · refine ⟨by norm_num, fun n => by simp [hTn, width, zm_ndvd], ?_⟩
      rw [hTv]; dsimp [width, orb]; simp only [hTn, Option.map_none, Option.map_some]
      have hb : (range 3).image (fun j : ℕ => (some (a + (j : ZMod 3)), (none : Option (ZMod p)))) =
          orbP p := by
        ext ⟨u, v⟩; simp only [mem_image, mem_range, orbP, mem_univ, true_and, Prod.mk.injEq]
        exact ⟨fun ⟨j, _, h⟩ => ⟨a + j, h⟩, fun ⟨y, h⟩ => ⟨(y - a).val, (y - a).val_lt, by
          simpa using h⟩⟩
      rw [← hb, Finset.sum_image fun i hi j hj h => hmod_inj i j (mem_range.mp hi)
        (mem_range.mp hj) (add_left_cancel (some_inj (Prod.mk.inj h).1))]
    · refine ⟨mul_pos (by norm_num) hp.pos, fun n => by
        simp only [hTn, width, Option.map_some, Prod.mk.injEq, Option.some.injEq, add_eq_left,
          zm_ndvd]
        exact ⟨fun ⟨h1, h2⟩ => hc3p.mul_dvd_of_dvd_of_dvd h1 h2,
          fun h => ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩⟩, ?_⟩
      rw [hTv]; dsimp [width, orb]; simp only [hTn, Option.map_some]
      have hinj : Set.InjOn (fun j : ℕ => (some (a + (j : ZMod 3)), some (b + (j : ZMod p))))
          (range (3 * p)) := fun i hi j hj h => by
        have fd : ∀ {q : ℕ}, (i : ZMod q) = j → (q : ℤ) ∣ (i : ℤ) - j := fun {q} he =>
          (zm_dvd _ q).mp (by push_cast; exact sub_eq_zero.mpr he)
        obtain ⟨t, ht⟩ := hc3p.isCoprime.mul_dvd
          (fd (add_left_cancel (some_inj (Prod.mk.inj h).1)))
          (fd (add_left_cancel (some_inj (Prod.mk.inj h).2)))
        have hi' := mem_range.mp hi; have hj' := mem_range.mp hj
        have htp : (3 : ℤ) * p * t = (i : ℤ) - j := by push_cast at ht; linarith
        have : t = 0 := by nlinarith
        rw [this, mul_zero] at htp; omega
      have hb : (range (3 * p)).image
          (fun j : ℕ => (some (a + (j : ZMod 3)), some (b + (j : ZMod p)))) = orb0 p :=
        Finset.eq_of_subset_of_card_le (fun _ hz => by
          obtain ⟨_, _, rfl⟩ := mem_image.mp hz; simp [orb0]) (by
          rw [Finset.card_image_of_injOn hinj, Finset.card_range, show orb0 p =
            (univ : Finset (ZMod 3 × ZMod p)).image fun z => (some z.1, some z.2) by
              ext ⟨u, v⟩; cases u <;> cases v <;> simp [orb0],
            card_image_of_injective _ fun _ _ h => Prod.ext
              (some_inj (Prod.mk.inj h).1) (some_inj (Prod.mk.inj h).2),
            card_univ, Fintype.card_prod, ZMod.card, ZMod.card])
      rw [← hb, Finset.sum_image hinj]
  have hstab_conj : ∀ {σ g}, cAct (cAct ((none, none) : Cos3p p) σ) g =
      cAct (none, none) σ ↔ σ * g * σ⁻¹ ∈ Γ := fun {σ g} => by
    have hs : cAct ((none, none) : Cos3p p) (σ * g * σ⁻¹) = (none, none) ↔
        σ * g * σ⁻¹ ∈ Γ := cosetAct_stab_iff hp hp3 _
    rw [← hs, ← cAct_mul, ← cAct_mul]
    exact ⟨fun h => by rw [h, cAct_mul, mul_inv_cancel, cAct_1],
      fun h => by simpa [cAct_mul, mul_assoc] using congrArg (cAct · σ) h⟩
  have hvn : ∀ g x, (shapL fv (-g)).val x = (shapL fv g).val x := fun g x => by
    rw [← neg_one_mul, shap_mul, shap_neg1, zero_add,
      show cAct x (-1) = x by simpa [cAct_1] using cAct_neg x 1]
  refine ⟨fun ⟨_, _, hpar, hell⟩ => ?_, fun hfv =>
    ⟨by rintro _ ⟨g, _, rfl⟩; exact g.2, (hmk fv (-1) (neg1_G0 _)).mpr (shap_neg1 fv _), ?_, ?_⟩⟩
  · have hcusp : ∀ x : Cos3p p, (∑ y ∈ orb x, (fv.1.2 y + fv.1.1 (cAct y modV))) = 0 := fun x => by
      obtain ⟨σ, hσ⟩ := cosetAct_trans hp hp3 x; obtain ⟨hw, hdvd, hsum⟩ := horb fv x
      have hfx : cAct (cAct ((none, none) : Cos3p p) σ) (T ^ width x) =
          cAct ((none, none) : Cos3p p) σ := hσ.symm ▸ (hdvd _).mpr dvd_rfl
      set γ := σ * T ^ width x * σ⁻¹; have hγ0 := hstab_conj.mp hfx
      have hTp := coe_T_zpow (width x : ℤ)
      have htr : γ 0 0 + γ 1 1 = 2 := by
        rw [conj_trace, ← zpow_natCast, mat_at hTp 0 0, mat_at hTp 1 1]; rfl
      have hγp : IsParabolicElem γ := ⟨fun h1 => by
          have h0 : σ⁻¹ * γ * σ = T ^ width x := by simp [γ, mul_assoc]
          have : T ^ (width x : ℤ) = 1 := by rw [zpow_natCast, ← h0, h1, mul_one, inv_mul_cancel]
          have : (width x : ℤ) = 0 := (mat_at hTp 0 1).symm.trans
            (congrArg (fun g : SL2 => g 0 1) this); omega,
        fun hm1 => by rw [hm1] at htr; change (-1 : ℤ) + -1 = 2 at htr; omega, Or.inl htr⟩
      have h0 := (hmk fv γ hγ0).mp (hpar γ hγ0 hγp)
      dsimp only [γ] at h0; rwa [shap_conj fv σ _ _ hfx, hσ, hsum] at h0
    refine ⟨fun x hfx => ?_, hcusp (none, none), hcusp (none, some 0), hcusp (some 0, none)⟩
    obtain ⟨σ, rfl⟩ := cosetAct_trans hp hp3 x; have hγ0 := hstab_conj.mp hfx
    have htr : (σ * modV * σ⁻¹) 0 0 + (σ * modV * σ⁻¹) 1 1 = 1 := by
      rw [conj_trace, mat_at modV_coe 0 0, mat_at modV_coe 1 1]; rfl
    have h0 := (hmk fv _ hγ0).mp (hell _ hγ0 (Or.inr (Or.inl htr)))
    rw [shap_conj fv σ _ _ hfx, (shap_SV fv).2] at h0; exact h0
  · have hs0 := shap_sum0 hfv
    have hcj : ∀ σ (k : ℤ), σ * T ^ k * σ⁻¹ ∈ Γ →
        (shapL fv (σ * T ^ k * σ⁻¹)).val (none, none) = 0 := fun σ k hσk => by
      set x := cAct ((none, none) : Cos3p p) σ
      have hfk := hstab_conj.mpr hσk; rw [shap_conj fv σ _ _ hfk]
      obtain ⟨_, hdvd, hsum⟩ := horb fv x
      have hw0 : (shapL fv (T ^ width x)).val x = 0 := by
        rw [hsum]; rcases x with ⟨_ | _, _ | _⟩; exacts [hfv.2.1, hfv.2.2.1, hfv.2.2.2, hs0]
      have hmw : ∀ m : ℕ, (shapL fv (T ^ (width x * m))).val x = 0 := fun m => by
        induction m with
        | zero => simp [map_one]; rfl
        | succ m ih => rw [Nat.mul_succ, pow_add, shap_mul,
            (hdvd _).mpr (dvd_mul_right _ m), ih, hw0, add_zero]
      have hfa : cAct x (T ^ k.natAbs) = x := (natAbs_eq k).elim
        (fun e => by rwa [← zpow_natCast, ← e]) fun e => by
          set m := k.natAbs; have h1 := congrArg (cAct · (T ^ (m : ℤ))) hfk
          rw [e, cAct_mul, ← zpow_add, neg_add_cancel, zpow_zero, cAct_1, zpow_natCast] at h1
          exact h1.symm
      have ha0 : (shapL fv (T ^ k.natAbs)).val x = 0 :=
        Nat.mul_div_cancel' ((hdvd _).mp hfa) ▸ hmw _
      rcases natAbs_eq k with e | e; · rwa [e, zpow_natCast]
      rw [e, zpow_neg, zpow_natCast]; have h0 := shap_mul fv (T ^ k.natAbs)⁻¹ (T ^ k.natAbs) x
      rwa [inv_mul_cancel, map_one, show cAct x (T ^ k.natAbs)⁻¹ = x by
        rwa [← zpow_natCast, ← zpow_neg, ← e], ha0, add_zero, eq_comm] at h0
    intro γ hγ hpγ; rw [hmk fv γ hγ]; obtain ⟨σ, k, _, rfl | hk⟩ := par_conj_T hpγ
    · exact hcj σ k hγ
    · rw [hk, hvn]; have h1 : (-1 : SL2) * γ ∈ Γ := Γ.mul_mem (neg1_G0 _) hγ
      rw [hk, neg_one_mul, neg_neg] at h1; exact hcj σ k h1
  · have hn1 : ∀ δ ∈ Γ, δ 0 0 + δ 1 1 = -1 → (shapL fv δ).val (none, none) = 0 := fun δ hδ htr => by
      obtain ⟨σ, rfl | rfl⟩ := ell_conj_V htr
      · have hfx := hstab_conj.mpr (by simpa using Γ.mul_mem (neg1_G0 _) hδ : σ * modV * σ⁻¹ ∈ Γ)
        rw [hvn, shap_conj fv σ _ _ hfx, (shap_SV fv).2]; exact hfv.1 _ hfx
      · have hfx2 := hstab_conj.mpr hδ
        have hfx : cAct (p := p) (cAct (none, none) σ) modV = cAct (p := p) (none, none) σ := by
          have h3 := congrArg (cAct · (modV ^ 2)) hfx2
          rw [cAct_mul, show modV ^ 2 * modV ^ 2 = modV ^ 3 * modV by group,
            modV_cube, neg_one_mul, cAct_neg] at h3
          exact h3.trans hfx2
        rw [shap_conj fv σ _ _ hfx2, sq, shap_mul, hfx, (shap_SV fv).2]
        change fv.1.2 _ + fv.1.2 _ = 0; rw [hfv.1 _ hfx, add_zero]
    intro γ hγ he; rw [hmk fv γ hγ]; rcases he with h0 | h1 | hm1
    exacts [(no_trace_zero_G0 p γ hγ h0).elim,
      hvn _ _ ▸ hn1 (-γ) (by simpa using Γ.mul_mem (neg1_G0 _) hγ)
        (by change -γ 0 0 + -γ 1 1 = -1; omega), hn1 γ hγ hm1]

/-- Exact count `(3^{2g} - 1) / 2` of unramified normal index-3 subgroups of `Γ₀(3p)`. -/
theorem card_unramified_normal_index3 {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) :
    Nat.card {H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ) //
      IsNormalIndexThree (CongruenceSubgroup.Gamma0 (3 * p)) H ∧
        IsUnramifiedSubgroup (CongruenceSubgroup.Gamma0 (3 * p)) H} =
      (3 ^ (2 * modularGenus3p p) - 1) / 2 := by
  let _ : Fact p.Prime := ⟨hp⟩; let _ : Fact (Nat.Prime 3) := ⟨prime_three⟩; let Γ := Gamma0 (3 * p)
  obtain ⟨hlin, hker, hsurj⟩ := shap_exact hp hp3; obtain ⟨hfZ, hfB⟩ := rk_shap hp hp3
  obtain ⟨_, hSnofix, hVfix⟩ := coset3p_fixed hp hp3
  have hunr1 : IsUnram Γ ((1 : Γ →* MulZ3).ker.map Γ.subtype) := by
    rw [show (1 : Γ →* MulZ3).ker.map Γ.subtype = Γ by ext; simp]
    exact ⟨le_rfl, neg1_G0 _, fun _ h _ => h, fun _ h _ => h⟩
  have hB_le : ∀ x ∈ LinearMap.range (shCob p), x ∈ shZ1U p := fun x hx =>
    (shap_unr hp hp3 x).mp (by rwa [(hker x).mpr hx])
  let fix : Finset (Cos3p p) := univ.filter fun x => cAct x modV = x
  let evFix : shZ1 p →ₗ[ZMod 3] (fix → ZMod 3) := ⟨⟨fun fv x => fv.1.2 x.1, fun _ _ => rfl⟩,
    fun _ _ => rfl⟩
  have hevFix : Surjective evFix := fun g =>
    ⟨⟨(0, fun x => if hx : x ∈ fix then g ⟨x, hx⟩ else 0), fun _ => by simp, fun x => by
      by_cases hx : x ∈ fix
      · simp only [(mem_filter.mp hx).2, hx, ↓reduceDIte]
        rw [show g ⟨x, hx⟩ + g ⟨x, hx⟩ + g ⟨x, hx⟩ = (3 : ZMod 3) * g ⟨x, hx⟩ by ring]
        exact zero_mul _
      · have hstep : ∀ {y}, y ∉ fix → cAct y modV ∉ fix := fun hn h1 => hn
          (mem_filter.mpr ⟨mem_univ _, (cPerm modV).injective (mem_filter.mp h1).2⟩)
        simp [hx, hstep hx, hstep (hstep hx)]⟩, funext fun ⟨x, hx⟩ => by simp [evFix, hx]⟩
  let Zv := LinearMap.ker evFix
  have hfZv : finrank (ZMod 3) Zv + fix.card = finrank (ZMod 3) (shZ1 p) := by
    have h := finrank_range_add_finrank_ker evFix
    rw [LinearMap.range_eq_top.mpr hevFix, finrank_top, Module.finrank_pi, Fintype.card_coe] at h
    exact (add_comm _ _).trans h
  let csum (O : Finset (Cos3p p)) : Zv →ₗ[ZMod 3] ZMod 3 :=
    { toFun := fun z => ∑ x ∈ O, (z.1.1.2 x + z.1.1.1 (cAct x modV))
      map_add' := fun a b => by
        rw [← sum_add_distrib]; refine sum_congr rfl fun x _ => ?_
        change (a.1.1.2 x + b.1.1.2 x) + (a.1.1.1 _ + b.1.1.1 _) = _; ring
      map_smul' := fun c a => by
        change _ = c * _; rw [Finset.mul_sum]; exact sum_congr rfl fun _ _ => by
          change c * _ + c * _ = _; ring }
  let evCusp : Zv →ₗ[ZMod 3] ZMod 3 × ZMod 3 × ZMod 3 :=
    LinearMap.prod (csum (orbInf p)) (LinearMap.prod (csum (orb3 p)) (csum (orbP p)))
  have hS2 : ∀ x : Cos3p p, cAct (cAct x S) S = x := fun x =>
    by rw [cAct_mul, ← sq, modS_sq, cAct_neg, cAct_1]
  have hedge : ∀ (a : Cos3p p), cAct a S ∈ orb0 p →
      ∃ z : Zv, ∀ O, (∀ x, cAct x T ∈ O ↔ x ∈ O) → Disjoint O (orb0 p) →
        csum O z = if a ∈ O then 1 else 0 := fun a ha0 => by
    let fS : Cos3p p → ZMod 3 := fun x =>
      if x = a then -1 else if x = cAct a S then 1 else 0
    refine ⟨⟨⟨(fS, 0), fun x => by
      by_cases h1 : x = a; · simp [fS, h1, hSnofix a]
      by_cases h2 : x = cAct a S; · simp [fS, h2, hS2, hSnofix a]
      simp [fS, h1, h2, show cAct x S ≠ a from fun e => h2 (e ▸ (hS2 x).symm),
        show cAct x S ≠ cAct a S from
          fun e => h1 ((cPerm S).injective e)], fun _ => by simp⟩, rfl⟩,
      fun O hT hd => ?_⟩
    have h1 : ∀ x, (0 : ZMod 3) + fS (cAct x modV) = -fS (cAct x T) := by
      intro x; rw [zero_add, show cAct x modV = cAct (cAct x T) S by
          rw [cAct_mul, modularT_eq_neg_V_S, neg_mul, cAct_neg, mul_assoc, ← sq,
            modS_sq, mul_neg_one, cAct_neg]]
      have hne := hSnofix a
      by_cases e1 : cAct x T = a; · simp [fS, e1, hne]
      by_cases e2 : cAct x T = cAct a S
      · simp [fS, e2, hS2, hne]
      · simp [fS, e1, e2, show cAct (cAct x T) S ≠ a from
          fun e => e2 (e ▸ (hS2 _).symm),
          show cAct (cAct x T) S ≠ cAct a S from
            fun e => e1 ((cPerm S).injective e)]
    change (∑ x ∈ O, ((0 : ZMod 3) + fS (cAct x modV))) = _; simp only [h1, Finset.sum_neg_distrib]
    have hbij : (∑ x ∈ O, fS (cAct x T)) = ∑ y ∈ O, fS y :=
      Finset.sum_bij (fun x _ => cAct x T) (fun x => (hT x).mpr)
        (fun _ _ _ _ h => (cPerm T).injective h)
        (fun y hy => ⟨cAct y T⁻¹, (hT _).mp (by rwa [cAct_mul, inv_mul_cancel, cAct_1]),
          by rw [cAct_mul, inv_mul_cancel, cAct_1]⟩) (fun _ _ => rfl)
    rw [hbij]
    have hnot : ∀ y ∈ O, y ≠ cAct a S := fun y hy e =>
      Finset.disjoint_left.mp hd hy (e ▸ ha0)
    by_cases ha : a ∈ O
    · rw [if_pos ha, Finset.sum_eq_single a (fun y hy ne => by simp [fS, ne, hnot y hy])
        (fun h => (h ha).elim)]; simp [fS]
    · rw [if_neg ha, sum_eq_zero fun y hy => by
        simp [fS, show y ≠ a from fun e => ha (e ▸ hy), hnot y hy], neg_zero]
  have hevCusp : Surjective evCusp := by
    have hev : ∀ (a : Cos3p p), cAct a S ∈ orb0 p → ∃ z : Zv,
        evCusp z = (if a ∈ orbInf p then 1 else 0,
          if a ∈ orb3 p then 1 else 0, if a ∈ orbP p then 1 else 0) := fun a ha =>
      let ⟨z, hz⟩ := hedge a ha
      ⟨z, Prod.ext (hz _ (fun ⟨u, v⟩ => by cases u <;> cases v <;> simp [orbInf, cAct, p1Act])
          (disj_left fun ⟨u, v⟩ => by cases u <;> cases v <;> simp [orbInf, orb0]))
        (Prod.ext (hz _ (fun ⟨u, v⟩ => by cases u <;> cases v <;> simp [orb3, cAct, p1Act])
            (disj_left fun ⟨u, v⟩ => by cases u <;> cases v <;> simp [orb3, orb0]))
          (hz _ (fun ⟨u, v⟩ => by cases u <;> cases v <;> simp [orbP, cAct, p1Act])
            (disj_left fun ⟨u, v⟩ => by cases u <;> cases v <;> simp [orbP, orb0])))⟩
    obtain ⟨z1, e1⟩ := hev (none, none) (by simp [cAct, p1Act, S, orb0])
    obtain ⟨z2, e2⟩ := hev (none, some 1) (by simp [cAct, p1Act, S, orb0])
    obtain ⟨z3, e3⟩ := hev (some 1, none) (by simp [cAct, p1Act, S, orb0])
    rintro ⟨c1, c2, c3⟩; refine ⟨c1 • z1 + c2 • z2 + c3 • z3, ?_⟩
    simp only [map_add, map_smul, e1, e2, e3, orbInf, orb3, orbP]; ext <;> simp
  have hfUnr : finrank (ZMod 3) (shZ1U p) + 3 = finrank (ZMod 3) Zv := by
    let eK : LinearMap.ker evCusp ≃ₗ[ZMod 3] shZ1U p :=
      { toFun := fun z => ⟨z.1.1, fun x hx => congr_fun z.1.2 ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩,
          congrArg Prod.fst z.2, congrArg (fun q => q.2.1) z.2, congrArg (fun q => q.2.2) z.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun u => ⟨⟨u.1, funext fun ⟨x, hx⟩ => u.2.1 x (mem_filter.mp hx).2⟩,
          Prod.ext u.2.2.1 (Prod.ext u.2.2.2.1 u.2.2.2.2)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h := finrank_range_add_finrank_ker evCusp
    rw [LinearMap.range_eq_top.mpr hevCusp, finrank_top, Module.finrank_prod, Module.finrank_prod,
      Module.finrank_self, LinearEquiv.finrank_eq eK] at h; omega
  let Bsub := Submodule.comap (shZ1U p).subtype (LinearMap.range (shCob p))
  have hfBsub : finrank (ZMod 3) Bsub = 4 * p + 3 := by
    have hmap : Submodule.map (shZ1U p).subtype Bsub = LinearMap.range (shCob p) := by
      rw [Submodule.map_comap_eq, Submodule.range_subtype]; exact inf_eq_right.mpr hB_le
    rw [← hfB, ← hmap, Submodule.finrank_map_subtype_eq]
  have hfQuot : finrank (ZMod 3) (shZ1U p ⧸ Bsub) = 2 * modularGenus3p p := by
    have hadd := finrank_quotient_add_finrank Bsub
    rw [hfBsub] at hadd; rw [hfZ, show fix.card = _ from hVfix] at hfZv
    have : p % 3 ≠ 0 := fun h =>
      hp3 (((dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h)).resolve_left (by omega)).symm
    have := hp.two_le; unfold modularGenus3p
    by_cases hm : p % 3 = 2; · simp only [hm, ↓reduceIte] at hfZv ⊢; omega
    have : 7 ≤ p := by have := hp.eq_two_or_odd; omega
    simp only [hm, ↓reduceIte] at hfZv ⊢; omega
  let Q : (Γ →* MulZ3) → Prop := fun φ => IsUnram Γ (φ.ker.map Γ.subtype)
  have hsub_eq : ∀ a b : shZ1 p, a - b ∈ LinearMap.range (shCob p) ↔
      shEv a = shEv b := fun a b => by
    rw [sub_eq_add_neg, ← neg_one_smul (ZMod 3) b, ← hker]
    refine ⟨fun h => mhom_ext fun g => toAdd.injective ?_,
      fun h => mhom_ext fun g => toAdd.injective ?_⟩
    · have e := congrArg (fun f : _ →* MulZ3 => toAdd (f g)) h
      simp only [MonoidHom.one_apply, toAdd_one] at e
      rw [(hlin a _ (-1) g).1, (hlin b b (-1) g).2] at e; linear_combination e
    · change toAdd (shEv _ g) = 0; rw [(hlin a _ (-1) g).1, (hlin b b (-1) g).2, h]; ring
  let qmap : (shZ1U p ⧸ Bsub) → {φ : Γ →* MulZ3 // Q φ} :=
    Quotient.lift (fun u => ⟨shEv u.1, (shap_unr hp hp3 u.1).mpr u.2⟩)
      fun a b h => sub_ext ((hsub_eq a.1 b.1).mp ((Submodule.quotientRel_def Bsub).mp h))
  have hbij : Bijective qmap := ⟨fun x y h => by
    obtain ⟨a, rfl⟩ := mkQ_surj Bsub x; obtain ⟨b, rfl⟩ := mkQ_surj Bsub y
    exact (Submodule.Quotient.eq Bsub).mpr ((hsub_eq a.1 b.1).mpr (congrArg Subtype.val h)),
    fun ⟨φ, hQ⟩ => let ⟨fv, he⟩ := hsurj φ
      ⟨Submodule.Quotient.mk ⟨fv, (shap_unr hp hp3 fv).mp (he ▸ hQ)⟩, sub_ext he⟩⟩
  refine card_idx3 Γ (IsUnram Γ) Q hunr1
    (fun φ hφ => by dsimp only [Q] at hφ ⊢; rwa [show φ⁻¹.ker =
      φ.ker by ext; exact inv_eq_one]) (fun _ _ => Iff.rfl) ?_
  rw [← card_congr (Equiv.ofBijective qmap hbij), Module.natCard_eq_pow_finrank (K := ZMod 3),
    hfQuot, Nat.card_zmod 3]

/-- Exact count of unramified noncongruence normal index-3 subgroups of `Γ₀(3p)`. -/
theorem card_noncongruence_unramified_normal_index3 {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) :
    Nat.card {H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ) //
      IsNormalIndexThree (CongruenceSubgroup.Gamma0 (3 * p)) H ∧
        IsUnramifiedSubgroup (CongruenceSubgroup.Gamma0 (3 * p)) H ∧
        ¬CongruenceSubgroup.IsCongruenceSubgroup H} =
      (3 ^ (2 * modularGenus3p p) - 1) / 2 - (if p % 9 = 1 then 1 else 0) := by
  let Γ := Gamma0 (3 * p); have hU := card_unramified_normal_index3 hp hp3
  by_cases hg : modularGenus3p p = 0
  · have hp9 : p % 9 ≠ 1 := fun h => by
      have := hp.two_le
      have : 1 ≤ modularGenus3p p := by unfold modularGenus3p; split_ifs <;> omega
      omega
    have he : Nat.card {H // IsNormIdx3 Γ H ∧ IsUnram Γ H} = 0 := by simpa [hg] using hU
    have _ : Finite {H // IsNormIdx3 Γ H} := Nat.finite_of_card_ne_zero (by
        rw [card_normal_index3 hp hp3]; have := hp.two_le; split_ifs
        · have : 27 ≤ 3 ^ ((2 * p + 5) / 3) :=
            (by norm_num : 27 ≤ 3 ^ 3).trans (Nat.pow_le_pow_right (by omega) (by omega))
          omega
        · have : 27 ≤ 3 ^ ((2 * p + 7) / 3) :=
            (by norm_num : 27 ≤ 3 ^ 3).trans (Nat.pow_le_pow_right (by omega) (by omega))
          omega)
    have _ : Finite {H // IsNormIdx3 Γ H ∧ IsUnram Γ H} :=
      Finite.of_injective (fun x => (⟨x.1, x.2.1⟩ : {H // IsNormIdx3 Γ H}))
        fun _ _ e => sub_ext (congrArg (fun z : {H // IsNormIdx3 Γ H} => z.1) e)
    have _ : IsEmpty {H : Subgroup SL2 // IsNormIdx3 Γ H ∧ IsUnram Γ H ∧ ¬IsCongruenceSubgroup H} :=
      ⟨fun ⟨H, hn, hu, _⟩ => by
        have : 0 < Nat.card {K // IsNormIdx3 Γ K ∧ IsUnram Γ K} := @Nat.card_pos _ ⟨⟨H, hn, hu⟩⟩ _
        omega⟩
    simp only [hg, hp9, ↓reduceIte]; exact card_of_isEmpty
  · have heq : Nat.card {H // (IsNormIdx3 Γ H ∧ IsUnram Γ H) ∧ ¬IsCongruenceSubgroup H} =
      Nat.card {H // IsNormIdx3 Γ H ∧ IsUnram Γ H ∧ ¬IsCongruenceSubgroup H} :=
      card_congr (subtypeEquivRight fun _ => and_assoc)
    have heqC : Nat.card {H // (IsNormIdx3 Γ H ∧ IsUnram Γ H) ∧ IsCongruenceSubgroup H} = _ :=
      card_congr (subtypeEquivRight fun _ => and_assoc)
    rw [← heq, natCard_and_not _ _ (by
      rw [hU]; have := Nat.pow_le_pow_right (n := 3) (by omega) (show 2 ≤ 2 * modularGenus3p p by
        omega)
      omega), hU, heqC, card_congruence_unramified_normal_index3 hp hp3]

/-- At least four unramified noncongruence normal index-3 subgroups for `p ≥ 5`. -/
theorem four_le_card_noncongruence_unramified_normal_index3 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    4 ≤ Nat.card {H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ) //
      IsNormalIndexThree (CongruenceSubgroup.Gamma0 (3 * p)) H ∧
        IsUnramifiedSubgroup (CongruenceSubgroup.Gamma0 (3 * p)) H ∧
        ¬CongruenceSubgroup.IsCongruenceSubgroup H} := by
  rw [card_noncongruence_unramified_normal_index3 hp (by omega)]
  have hp0 : p % 3 ≠ 0 := fun h0 => by have := (dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h0); omega
  by_cases hp9 : p % 9 = 1
  · have hp19 : 19 ≤ p := by have := hp.eq_two_or_odd; have := hp.two_le; omega
    have hm : p % 3 ≠ 2 := by omega
    have hg : 5 ≤ modularGenus3p p := by unfold modularGenus3p; simp only [hm, ↓reduceIte]; omega
    have hpow : 3 ^ 10 ≤ 3 ^ (2 * modularGenus3p p) := Nat.pow_le_pow_right (by omega) (by omega)
    simp only [hp9, ↓reduceIte]; omega
  · have hg : 1 ≤ modularGenus3p p := by
      unfold modularGenus3p
      by_cases hm : p % 3 = 2
      · simp only [hm, ↓reduceIte]; omega
      · have hp7 : 7 ≤ p := by omega
        simp only [hm, ↓reduceIte]; omega
    have hpow : 3 ^ 2 ≤ 3 ^ (2 * modularGenus3p p) := Nat.pow_le_pow_right (by omega) (by omega)
    simp only [hp9, ↓reduceIte]; omega

/-- Not every normal index-3 subgroup of `Γ₀(3p)` is a congruence subgroup. -/
theorem not_forall_index3_congruence :
    ¬ ∀ (p : ℕ), p.Prime → p ≠ 3 →
      ∀ H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ), H ≤ CongruenceSubgroup.Gamma0 (3 * p) →
        H.relIndex (CongruenceSubgroup.Gamma0 (3 * p)) = 3 →
        CongruenceSubgroup.IsCongruenceSubgroup H := by
  intro hall
  obtain ⟨H, ⟨hle, _, hidx⟩, hnc⟩ := exists_noncongruence_normal_index3 prime_two (by omega)
  exact hnc (hall 2 prime_two (by omega) H hle hidx)

/-- Among primes `p ≠ 3`, `X₀(3p)` has genus zero if and only if `p = 2`. -/
theorem modularGenus3p_eq_zero_iff {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) :
    modularGenus3p p = 0 ↔ p = 2 := by
  have hp2 := hp.two_le
  have hmod : p % 3 = 1 ∨ p % 3 = 2 := by
    have : ¬ 3 ∣ p := fun hd => hp3 (((dvd_prime hp).mp hd).resolve_left (by omega)).symm; omega
  have hne4 : p ≠ 4 := fun h => by
    subst h; exact absurd ((dvd_prime hp).mp (by omega : 2 ∣ 4)) (by omega)
  unfold modularGenus3p; by_cases hm : p % 3 = 2 <;> simp only [hm, ↓reduceIte] <;> omega
private noncomputable def z24 : ℂ :=
  exp (pi * I / 12)
private noncomputable def csqrt (w : ℂ) : ℂ :=
  exp (log w / 2)
private lemma zeta24_ne : z24 ≠ 0 := exp_ne_zero _
private lemma zeta24_pow_24 : z24 ^ 24 = 1 := by
  unfold z24
  rw [← exp_nat_mul, show ((24 : ℕ) : ℂ) * (pi * I / 12) =
    2 * pi * I by push_cast; ring, exp_two_pi_mul_I]
private lemma zeta24_dvd {k : ℤ} (hk : (24 : ℤ) ∣ k) : z24 ^ k = 1 := by
  obtain ⟨m, rfl⟩ := hk
  rw [zpow_mul, show z24 ^ (24 : ℤ) = z24 ^ (24 : ℕ) from rfl, zeta24_pow_24, one_zpow]
private lemma zeta24_pow_6 : z24 ^ 6 = I := by
  unfold z24
  rw [← exp_nat_mul, show ((6 : ℕ) : ℂ) * (pi * I / 12) =
    (pi / 2 : ℝ) * I by push_cast; ring, exp_mul_I]
  push_cast; simp
private lemma csqrt_sq {w : ℂ} (hw : w ≠ 0) : csqrt w ^ 2 = w := by
  unfold csqrt
  rw [← exp_nat_mul, show ((2 : ℕ) : ℂ) * (log w / 2) = log w by
    push_cast; ring, exp_log hw]
private lemma csqrt_ne (w : ℂ) : csqrt w ≠ 0 := exp_ne_zero _
private lemma csqrt_I_eq : csqrt I = z24 ^ 3 := by
  unfold csqrt z24; rw [Complex.log_I, ← exp_nat_mul]; congr 1; push_cast; ring
private lemma csqrt_quad {u : ℂ} (hu : u ∈ UHP) : 0 < (csqrt u).re ∧ 0 < (csqrt u).im := by
  have hu' : 0 < u.im := hu
  have harg_lt : u.arg < pi := lt_of_le_of_ne (Complex.arg_le_pi u)
    fun hp => ne_of_gt hu' ((Complex.arg_eq_pi_iff.mp hp).2)
  have harg_pos : 0 < u.arg := lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr (le_of_lt hu'))
    fun h0 => by
      have him := Complex.sin_arg u; rw [← h0, Real.sin_zero] at him
      have hu0 : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr fun e => ne_of_gt hu' (by rw [e, Complex.zero_im])
      have := (div_eq_zero_iff.mp him.symm).resolve_right hu0; linarith
  have hexp : csqrt u = (Real.exp (Real.log ‖u‖ / 2) : ℂ) * exp (((u.arg / 2 : ℝ) : ℂ) * I) := by
    unfold csqrt
    rw [log, add_div, exp_add, show ((Real.log ‖u‖ : ℂ) / 2) =
      ((Real.log ‖u‖ / 2 : ℝ) : ℂ) by push_cast; ring, ofReal_exp]
    congr 2; push_cast; ring
  rw [hexp, exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  have hep : 0 < Real.exp (Real.log ‖u‖ / 2) := exp_pos _
  have hc : 0 < Real.cos (u.arg / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hs : 0 < Real.sin (u.arg / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  refine ⟨?_, ?_⟩
  · rw [mul_add]; simp only [add_re, mul_re, ofReal_re, ofReal_im,
      I_re, I_im]; linarith [mul_pos hep hc]
  · rw [mul_add]; simp only [add_im, mul_im, mul_re, ofReal_re,
      ofReal_im, I_re, I_im]; linarith [mul_pos hep hs]
private lemma csqrt_mul {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : w ∈ UHP) :
    csqrt ((r : ℂ) * w) = (sqrt r : ℂ) * csqrt w := by
  have hw' : 0 < w.im := hw; have hw0 : w ≠ 0 := fun h => ne_of_gt hw' (by rw [h, Complex.zero_im])
  have hrw : (r : ℂ) * w ∈ UHP := by change 0 < ((r : ℂ) * w).im; simp [mul_pos hr hw']
  have hsq : csqrt ((r : ℂ) * w) ^ 2 = ((sqrt r : ℂ) * csqrt w) ^ 2 := by
    rw [csqrt_sq (mul_ne_zero (ofReal_ne_zero.mpr (ne_of_gt hr)) hw0), mul_pow, csqrt_sq hw0]
    congr 1; exact_mod_cast (sq_sqrt (le_of_lt hr)).symm
  refine (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_right fun h => ?_
  have h1 := (csqrt_quad hrw).1
  have h3 : 0 < ((sqrt r : ℂ) * csqrt w).re := by
    simpa using mul_pos (sqrt_pos.mpr hr) (csqrt_quad hw).1
  rw [h, neg_re] at h1; linarith
private lemma eta_add_int (k : ℤ) (z : ℂ) : eta (z + (k : ℂ)) = z24 ^ k * eta z := by
  unfold eta
  have hq : qParam 24 (z + (k : ℂ)) = z24 ^ k * qParam 24 z := by
    simp only [qParam, z24, ← exp_int_mul, ← exp_add, ofReal_ofNat]; congr 1; ring
  have hprod : ∀ n : ℕ, ModularForm.eta_q n (z + (k : ℂ)) = ModularForm.eta_q n z := fun n => by
    simp only [eta_q_eq_cexp]
    rw [show 2 * (pi : ℂ) * I * ((n : ℂ) + 1) * (z + (k : ℂ)) =
      2 * (pi : ℂ) * I * ((n : ℂ) + 1) * z +
        (((n : ℤ) + 1) * k : ℤ) * (2 * (pi : ℂ) * I) by push_cast; ring,
      exp_add, exp_int_mul, exp_two_pi_mul_I, one_zpow, mul_one]
  simp only [hq, hprod, mul_assoc]
private lemma eta_inv {z : ℂ} (hz : z ∈ UHP) : eta (-1 / z) = z24 ^ (-3 : ℤ) * csqrt z * eta z := by
  have h := ModularForm.eta_comp_eq_csqrt_I_inv hz
  have hcs : Complex.cpow z (1 / 2 : ℂ) = csqrt z := by
    have hz0 : z ≠ 0 := fun h0 => ne_of_gt (show 0 < z.im from hz) (by rw [h0, Complex.zero_im])
    simp [Complex.cpow_def_of_ne_zero hz0, csqrt, div_eq_mul_inv]
  have hcI : (Complex.cpow I (1 / 2 : ℂ))⁻¹ = z24 ^ (-3 : ℤ) := by
    have : Complex.cpow I (1 / 2 : ℂ) = csqrt I := by
      simp [Complex.cpow_def_of_ne_zero I_ne_zero, csqrt, div_eq_mul_inv]
    rw [this, csqrt_I_eq, zpow_neg]; rfl
  have h' : eta (-1 / z) = (Complex.cpow I (1 / 2 : ℂ))⁻¹ * Complex.cpow z (1 / 2 : ℂ) * eta z := by
    have h0 : eta (-1 / z) =
        (Complex.cpow I (1 / 2 : ℂ))⁻¹ * (Complex.cpow z (1 / 2 : ℂ) * eta z) := by
      simpa [Function.comp, smul_eq_mul, neg_div, one_div, Complex.sqrt] using h
    rw [h0, mul_assoc]
  rw [h', hcs, hcI]
private lemma eta_conj {z : ℂ} (hz : z ∈ UHP) : eta (-conjC z) = conjC (eta z) := by
  have hconj_exp : ∀ c : ℝ, exp ((c : ℂ) * I * (-conjC z)) =
        conjC (exp ((c : ℂ) * I * z)) := fun c => by
    rw [← Complex.exp_conj]; congr 1; simp [map_mul, conj_ofReal, conj_I]
  unfold eta
  have hq : qParam 24 (-conjC z) = conjC (qParam 24 z) := by
    simp only [qParam]
    have h1 : ∀ w : ℂ, 2 * (pi : ℂ) * I * w / ((24 : ℝ) : ℂ) =
        ((pi / 12 : ℝ) : ℂ) * I * w := fun w => by push_cast; ring
    rw [h1, h1]; exact hconj_exp (pi / 12)
  have hqn : ∀ n : ℕ, 1 - ModularForm.eta_q n (-conjC z) =
      conjC (1 - ModularForm.eta_q n z) := fun n => by
    simp only [eta_q_eq_cexp, map_sub, map_one]; congr 1
    have h1 : ∀ w : ℂ, 2 * (pi : ℂ) * I * ((n : ℂ) + 1) * w =
        ((2 * pi * ((n : ℝ) + 1) : ℝ) : ℂ) * I * w := fun w => by push_cast; ring
    rw [h1, h1]; exact hconj_exp _
  have hmp : Multipliable fun n : ℕ => 1 - ModularForm.eta_q n z := by
    have hlt : ‖exp (2 * (pi : ℂ) * I * z)‖ < 1 := by
      rw [norm_exp]
      have : (2 * (pi : ℂ) * I * z).re = -(2 * pi * z.im) := by simp
      rw [this, exp_lt_one_iff]; exact neg_lt_zero.mpr (mul_pos (mul_pos two_pos pi_pos) hz)
    simpa [eta_q_eq_pow] using multipliable_one_sub_pow hlt
  rw [hq, map_mul]; congr 1
  simp_rw [hqn]
  exact (hmp.hasProd.map (conjC) Complex.continuous_conj).tprod_eq
private def eStep (st : ℤ × ℤ × ℤ × ℤ × ℤ) (op : Option ℤ) : ℤ × ℤ × ℤ × ℤ × ℤ :=
  let (a, b, c, d, e) := st
  match op with
  | some k => (a + k * c, b + k * d, c, d, e + k)
  | none =>
    if c = 0 then (0, -1, 1, b, e - 3)
    else if 0 < a then (-c, -d, a, b, e - 3)
    else if a < 0 then (c, d, -a, -b, e + 3)
    else (1, d, 0, 1, e + 3)
private def eOps (ops : List (Option ℤ)) : ℤ × ℤ × ℤ × ℤ × ℤ :=
  ops.foldl eStep (1, 0, 0, 1, 0)
private lemma csqrt_of_sq {p q : ℂ} (hsq : p ^ 2 = q ^ 2) (hp : 0 < p.im) (hq : 0 < q.im) :
    p = q := (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_right fun h => by
  rw [h, neg_im] at hp; linarith
private lemma lin_uhp {c d : ℤ} (hc : 0 < c) {z : ℂ} (hz : z ∈ UHP) :
    (c : ℂ) * z + d ∈ UHP ∧ (c : ℂ) * z + d ≠ 0 := by
  have h : 0 < ((c : ℂ) * z + d).im := by
    simp [mul_pos (Int.cast_pos.mpr hc) (show 0 < z.im from hz)]
  exact ⟨h, fun e => h.ne' (by simp [e])⟩
private lemma eOps_ok (ops : List (Option ℤ)) :
    let (a, b, c, d, e) := eOps ops
    a * d - b * c = 1 ∧ (0 < c ∨ c = 0 ∧ a = 1 ∧ d = 1) ∧
      ∀ z ∈ UHP, eta (((a : ℂ) * z + b) / ((c : ℂ) * z + d)) =
          z24 ^ e * (if c = 0 then 1 else csqrt ((c : ℂ) * z + d)) * eta z := by
  let Inv : ℤ × ℤ × ℤ × ℤ × ℤ → Prop := fun ⟨a, b, c, d, e⟩ =>
    a * d - b * c = 1 ∧ (0 < c ∨ c = 0 ∧ a = 1 ∧ d = 1) ∧
      ∀ z ∈ UHP, eta (((a : ℂ) * z + b) / ((c : ℂ) * z + d)) =
        z24 ^ e * (if c = 0 then 1 else csqrt ((c : ℂ) * z + d)) * eta z
  suffices ∀ (l : List (Option ℤ)) s, Inv s → Inv (l.foldl eStep s) from
    this ops (1, 0, 0, 1, 0) ⟨by norm_num, Or.inr ⟨rfl, rfl, rfl⟩, fun _ _ => by simp⟩
  intro l; induction l with
  | nil => exact fun _ h => h
  | cons op _ ih =>
  rintro ⟨a, b, c, d, e⟩ ⟨hdet, hcd, heta⟩; refine ih _ ?_; cases op with
  | some k =>
    dsimp only [eStep, Inv]
    refine ⟨by linear_combination hdet, hcd.imp id fun ⟨h1, h2, h3⟩ => ⟨h1, by simp [h1, h2], h3⟩,
      fun z hz => ?_⟩
    have hd0 : (c : ℂ) * z + d ≠ 0 := by
      simpa using mb_den
        ⟨!![a, b; c, d], by simpa [det_fin_two_of] using hdet⟩ hz
    rw [show (((a + k * c : ℤ) : ℂ) * z + ↑(b + k * d)) / ((c : ℂ) * z + d) =
        ((a : ℂ) * z + b) / ((c : ℂ) * z + d) + k by push_cast; field_simp [hd0]; ring,
      eta_add_int, heta z hz, zpow_add₀ zeta24_ne]; ring
  | none =>
    have hz0 := zeta24_ne; rcases hcd with hc | ⟨rfl, rfl, rfl⟩
    · let γ : SL2 := ⟨!![a, b; c, d], by simpa [det_fin_two_of] using hdet⟩
      have hprod : ∀ {z}, z ∈ UHP → 0 < (csqrt (moebius γ z) * csqrt ((c : ℂ) * z + d)).im ∧
          (csqrt (moebius γ z) * csqrt ((c : ℂ) * z + d)) ^ 2 = (a : ℂ) * z + b := fun {z} hz => by
        have hw : 0 < (moebius γ z).im := mb_mem γ hz; obtain ⟨hcz, hd0⟩ := lin_uhp hc hz
        obtain ⟨r1, i1⟩ := csqrt_quad hw; obtain ⟨r2, i2⟩ := csqrt_quad hcz
        exact ⟨by rw [mul_im]; nlinarith, by
          rw [mul_pow, csqrt_sq fun h => hw.ne' (by simp [h]), csqrt_sq hd0]
          exact div_mcan _ hd0⟩
      have hfin : ∀ {z} (hz : z ∈ UHP) {u q : ℂ} {k : ℤ}, u = -1 / moebius γ z →
          csqrt (moebius γ z) * csqrt ((c : ℂ) * z + d) = z24 ^ k * q →
          eta u = z24 ^ (e + k - 3) * q * eta z :=
        fun {z} hz {u q k} hu hp => by
          rw [hu, eta_inv (mb_mem γ hz)]; have he := heta z hz; simp only [hc.ne', ↓reduceIte] at he
          change z24 ^ (-3 : ℤ) * csqrt (moebius γ z) *
            eta (((a : ℂ) * z + b) / ((c : ℂ) * z + d)) = _
          rw [he, show z24 ^ (-3 : ℤ) * csqrt (moebius γ z) *
              (z24 ^ e * csqrt ((c : ℂ) * z + d) * eta z) =
            z24 ^ e * z24 ^ (-3 : ℤ) *
              (csqrt (moebius γ z) * csqrt ((c : ℂ) * z + d)) * eta z by ring, hp,
            show e + k - 3 = e + k + -3 by ring, zpow_add₀ hz0, zpow_add₀ hz0]; ring
      by_cases hap : 0 < a
      · dsimp only [eStep, Inv]; rw [if_neg hc.ne', if_pos hap]
        refine ⟨by linear_combination hdet, Or.inl hap, fun z hz => ?_⟩
        obtain ⟨haz, ha0⟩ := lin_uhp hap hz; obtain ⟨hi, hs⟩ := hprod hz
        simpa [hap.ne'] using hfin hz (k := 0)
          (by dsimp [moebius, γ]; field_simp [(lin_uhp hc hz).2, ha0]; ring)
          (by
            simpa using csqrt_of_sq (hs.trans (csqrt_sq ha0).symm) hi (csqrt_quad haz).2)
      · by_cases han : a < 0
        · have hna : 0 < -a := by omega
          dsimp only [eStep, Inv]; rw [if_neg hc.ne', if_neg hap, if_pos han]
          refine ⟨by linear_combination hdet, Or.inl hna, fun z hz => ?_⟩
          obtain ⟨huz, hu0⟩ := lin_uhp (d := -b) hna hz; obtain ⟨hi, hs⟩ := hprod hz
          simpa [hna.ne', show e + 3 = e + 6 - 3 by ring] using hfin hz (k := 6)
            (by have ha0 : (a : ℂ) * z + b ≠ 0 := fun h => hu0 (by push_cast; linear_combination -h)
                have hu0'' : -((a : ℂ) * z) + -(b : ℂ) ≠ 0 :=
                  fun h => ha0 (by linear_combination -h)
                have hcd0 := (lin_uhp (d := d) hc hz).2
                dsimp [moebius, γ]; field_simp [hu0'', ha0, hcd0]
                rw [show -(z * (a : ℂ)) + -(b : ℂ) = -(z * a + b) by ring, div_neg])
            (zeta24_pow_6.symm ▸ csqrt_of_sq (hs.trans (by
                have hcs := csqrt_sq hu0; push_cast at hcs ⊢
                rw [mul_pow, I_sq,
                  show -((a : ℂ) * z) + -(b : ℂ) = -(a : ℂ) * z + -(b : ℂ) by ring, hcs]
                ring))
              hi (by have hfq := (csqrt_quad huz).1; push_cast at hfq ⊢; simpa using hfq))
        · obtain rfl : a = 0 := by omega
          obtain rfl : c = 1 := Int.eq_one_of_mul_eq_one_right hc.le (show c * (-b) = 1 by
            linear_combination hdet)
          obtain rfl : b = -1 := by linarith
          dsimp only [eStep, Inv]
          rw [if_neg one_ne_zero, if_neg (lt_irrefl 0), if_neg (lt_irrefl 0)]
          refine ⟨by ring, Or.inr ⟨rfl, rfl, rfl⟩, fun z hz => ?_⟩
          obtain ⟨hi, hs⟩ := hprod hz
          simpa [show e + 3 = e + 6 - 3 by ring] using hfin hz (k := 6) (q := 1)
            (by dsimp [moebius, γ]; push_cast; field_simp [(lin_uhp zero_lt_one hz).2]; ring)
            (by rw [mul_one]; change _ = z24 ^ (6 : ℕ); rw [zeta24_pow_6]
                exact csqrt_of_sq (hs.trans (by simp)) hi (by simp))
    · simp only [eStep, ↓reduceIte, Inv]; refine ⟨by ring, Or.inl zero_lt_one, fun z hz => ?_⟩
      have he := heta z hz; simp only [↓reduceIte, mul_one, Int.cast_one, Int.cast_zero,
        one_mul, zero_mul, zero_add, div_one] at he
      have hzb : z + (b : ℂ) ∈ UHP := by change 0 < (z + (b : ℂ)).im; simpa using hz.out
      have hn := eta_inv hzb
      simp only [Int.cast_zero, Int.cast_neg, Int.cast_one, zero_mul, zero_add, one_mul,
        one_ne_zero, ↓reduceIte]
      rw [hn, he, show e - 3 = e + -3 by ring, zpow_add₀ hz0]; ring
private lemma eta_level (r : ℕ) (hr : 0 < r) {a b c0 d e : ℤ} (hc : 0 < c0)
    (ops : List (Option ℤ)) (hops : eOps ops = (a, (r : ℤ) * b, c0, d, e))
    {z : ℂ} (hz : z ∈ UHP) :
    eta ((r : ℂ) * (((a : ℂ) * z + (b : ℂ)) / ((((r : ℤ) * c0 : ℤ) : ℂ) * z + (d : ℂ)))) =
      z24 ^ e * csqrt ((((r : ℤ) * c0 : ℤ) : ℂ) * z + (d : ℂ)) * eta ((r : ℂ) * z) := by
  have hs := eOps_ok ops; rw [hops] at hs
  have hrz : (r : ℂ) * z ∈ UHP := by
    change 0 < ((r : ℂ) * z).im; simp [mul_pos (cast_pos.mpr hr) (show 0 < z.im from hz)]
  have heq := hs.2.2 ((r : ℂ) * z) hrz; simp only [ne_of_gt hc, ↓reduceIte] at heq
  have hden : (c0 : ℂ) * ((r : ℂ) * z) + (d : ℂ) = (((r : ℤ) * c0 : ℤ) : ℂ) * z + (d : ℂ) := by
    push_cast; ring
  have harg : (r : ℂ) * (((a : ℂ) * z + (b : ℂ)) / ((((r : ℤ) * c0 : ℤ) : ℂ) * z + (d : ℂ))) =
      ((a : ℂ) * ((r : ℂ) * z) + (((r : ℤ) * b : ℤ) : ℂ)) /
        ((c0 : ℂ) * ((r : ℂ) * z) + (d : ℂ)) := by
    rw [hden]; push_cast; ring
  rw [harg, heq, hden]
private lemma farey_closure (M : ℕ) (hM : 0 < M) {f : ℂ → ℂ} (hT : ∀ z ∈ UHP, f (z + 1) = f z)
    (hconj : ∀ z ∈ UHP, f (-conjC z) = conjC (f z))
    (gens : List SL2)
    (hgens_inv : ∀ g ∈ gens, ∀ z ∈ UHP, f (moebius g z) = f z)
    (hgens_0 : ∀ g ∈ gens, g ∈ Gamma0 M)
    (hdescent : ∀ c d : ℤ, 0 < c → 2 * |d| ≤ M * c → IsCoprime ((M : ℤ) * c) d →
      ∃ g ∈ gens, |g 0 0 * c + g 1 0 / M * d| < c ∨ |g 0 0 * c - g 1 0 / M * d| < c ∨
        |g 1 1 * c - g 1 0 / M * d| < c ∨ |g 1 1 * c + g 1 0 / M * d| < c) :
    ∀ γ ∈ Gamma0 M, ∀ z ∈ UHP, f (moebius γ z) = f z := by
  let Inv : Subgroup SL2 :=
    { carrier := {g | ∀ z ∈ UHP, f (moebius g z) = f z}
      one_mem' := fun _ _ => mb_1 _ ▸ rfl
      mul_mem' := fun {a b} ha hb z hz => by rw [mb_mul a b hz, ha _ (mb_mem b hz), hb z hz]
      inv_mem' := fun {a} ha z hz => by
        simpa [← mb_mul a a⁻¹ hz, mb_1] using
          (ha _ (mb_mem a⁻¹ hz)).symm }
  have hTI : T ∈ Inv := fun z hz => (moeb_T z).symm ▸ hT z hz
  have hnI : (-1 : SL2) ∈ Inv := fun z _ => by rw [mb_neg, mb_1]
  let mir : SL2 → SL2 :=
    fun g => ⟨!![g 0 0, -g 0 1; -g 1 0, g 1 1], by rw [det_fin_two_of]; linarith [det_eq g]⟩
  have hmir : ∀ {g}, g ∈ Gamma0 M → g ∈ Inv → mir g ∈ Gamma0 M ∧ mir g ∈ Inv := fun {g} hg0 hgI =>
    ⟨by rw [Gamma0_mem] at hg0 ⊢
        change ((-g 1 0 : ℤ) : ZMod M) = 0; simp [hg0], fun z hz => by
      have hzc : -conjC z ∈ UHP := by change 0 < (-conjC z).im; simpa using hz.out
      rw [show moebius (mir g) z = -conjC (moebius g (-conjC z)) by
        simp [moebius, mir, ← neg_div]; congr 1; ring,
        hconj _ (mb_mem g hzc), hgI _ hzc, hconj z hz, Complex.conj_conj]⟩
  have hM0 : (M : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hM.ne'
  have hdvd : ∀ {g}, g ∈ Gamma0 M → (M : ℤ) ∣ g 1 0 := fun h =>
    (zm_dvd _ M).mp (Gamma0_mem.mp h)
  suffices ∀ n : ℕ, ∀ γ ∈ Gamma0 M, (γ 1 0 / M).natAbs = n → γ ∈ Inv from
    fun γ hγ => this _ γ hγ rfl
  intro n; induction n using Nat.strong_induction_on with | h n ih =>
  intro γ hγ hn; set c := γ 1 0 / (M : ℤ)
  have hce : γ 1 0 = M * c := (mul_ediv_cancel' (hdvd hγ)).symm; rcases eq_or_ne n 0 with rfl | hn0
  · have h10 : γ 1 0 = 0 := by simp [hce, Int.natAbs_eq_zero.mp hn]
    have had : γ 0 0 * γ 1 1 = 1 := by linarith [det_eq γ, show γ 0 1 * γ 1 0 = 0 by simp [h10]]
    rcases isUnit_iff.mp ⟨⟨γ 0 0, γ 1 1, had, by linarith⟩, rfl⟩ with ha | ha
    · dsimp only at ha; have hd1 : γ 1 1 = 1 := by rw [ha, one_mul] at had; exact had
      rw [show γ = T ^ γ 0 1 from sub_ext (by
        rw [coe_T_zpow]; ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hd1, h10])]
      exact Inv.zpow_mem hTI _
    · dsimp only at ha; have hd1 : γ 1 1 = -1 := by rw [ha, neg_one_mul] at had; linarith
      rw [show γ = -1 * T ^ (-γ 0 1) from sub_ext (by
        change γ.1 = (-1 : Matrix (Fin 2) (Fin 2) ℤ) * _; rw [coe_T_zpow]
        ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hd1, h10])]
      exact Inv.mul_mem hnI (Inv.zpow_mem hTI _)
  · have hc0 : c ≠ 0 := fun h => hn0 (by simp [← hn, h]); set γ1 := if 0 < c then γ else -1 * γ
    have hγ10 : γ1 ∈ Gamma0 M := by
      by_cases h : 0 < c; · simp [γ1, h, hγ]
      · dsimp only [γ1]; rw [if_neg h]; exact sg_mul _ (neg1_G0 M) hγ
    set c1 := |c|; have hc1 : 0 < c1 := abs_pos.mpr hc0
    have h10₁ : γ1 1 0 = M * c1 := by
      by_cases h : 0 < c
      · simp [γ1, h, c1, abs_of_pos h, hce]
      · simp [γ1, h, c1, abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hc0), hce]
    set Mc : ℤ := M * c1; have hMc : 0 < Mc := by positivity
    set k : ℤ := -(γ1 1 1 / Mc) - if Mc < 2 * (γ1 1 1 % Mc) then 1 else 0; set γ2 := γ1 * T ^ k
    have hT := coe_T_zpow k
    have h10₂ : γ2 1 0 = Mc := by
      change (γ1.1 * (T ^ k).1) 1 0 = Mc; rw [hT]; simp [mul_apply, sum_univ_two, h10₁]
    have hbd : 2 * |γ2 1 1| ≤ Mc := by
      have hd2 : γ2 1 1 = Mc * k + γ1 1 1 := by
        change (γ1.1 * (T ^ k).1) 1 1 = _; rw [hT]; simp [mul_apply, sum_univ_two, h10₁]
      have := mul_ediv_add_emod (γ1 1 1) Mc
      have := emod_nonneg (γ1 1 1) hMc.ne'; have := emod_lt_of_pos (γ1 1 1) hMc
      have hab : ∀ x y : ℤ, -y ≤ 2 * x ∧ 2 * x ≤ y → 2 * |x| ≤ y := fun x y ⟨l, u⟩ => by
        rcases le_total 0 x with h | h; · rwa [abs_of_nonneg h]
        · rw [abs_of_nonpos h]; linarith
      rw [hd2]; dsimp only [k]; split_ifs <;> exact hab _ _ ⟨by linarith, by linarith⟩
    have hγ20 := sg_mul _ hγ10 (sg_zpow _ (T_mem_G0 M) k)
    obtain ⟨g, hgm, hlt⟩ := hdescent c1 (γ2 1 1) hc1 hbd
      ⟨-γ2 0 1, γ2 0 0, by have hd := det_eq γ2; rw [h10₂] at hd; dsimp only [Mc] at hd; linarith⟩
    have hg0 := hgens_0 g hgm; have hgI := hgens_inv g hgm
    have hdn : ∀ {x : ℤ}, (M : ℤ) ∣ x → (-x) / M = -(x / M) := by
      rintro _ ⟨t, rfl⟩
      rw [← mul_neg, Int.mul_ediv_cancel_left _ hM0, Int.mul_ediv_cancel_left _ hM0]
    have hred : ∀ {h}, h ∈ Gamma0 M → h ∈ Inv →
        |h 0 0 * c1 + h 1 0 / M * γ2 1 1| < c1 → γ2 ∈ Inv := fun {h} hh0 hhI hl => by
      have hq : (γ2 * h) 1 0 / M = h 0 0 * c1 + h 1 0 / M * γ2 1 1 := by
        rw [show (γ2 * h) 1 0 = M * (h 0 0 * c1 + h 1 0 / M * γ2 1 1) by
          change (γ2.1 * h.1) 1 0 = _; simp only [mul_apply, sum_univ_two]
          linear_combination h 0 0 * h10₂ - γ2 1 1 * mul_ediv_cancel' (hdvd hh0),
          Int.mul_ediv_cancel_left _ hM0]
      exact by
        simpa [mul_assoc] using Inv.mul_mem (ih _ (by rw [hq, ← hn]; zify; simpa [c1] using hl)
        _ (sg_mul _ hγ20 hh0) rfl) (Inv.inv_mem hhI)
    have hgi : (g⁻¹).1 = !![g 1 1, -g 0 1; -g 1 0, g 0 0] :=
      (SL2_coe_inv g).trans (adjugate_fin_two g.1)
    have gi00 : g⁻¹ 0 0 = g 1 1 := mat_at hgi 0 0; have gi10 : g⁻¹ 1 0 = -g 1 0 := mat_at hgi 1 0
    have hγ2I : γ2 ∈ Inv := by
      rcases hlt with h | h | h | h
      · exact hred hg0 hgI h
      · exact hred (hmir hg0 hgI).1 (hmir hg0 hgI).2
          (by
            change |g 0 0 * c1 + (-g 1 0) / M * _| < _
            rwa [hdn (hdvd hg0), neg_mul, ← sub_eq_add_neg])
      · exact hred (sg_inv _ hg0) (Inv.inv_mem hgI)
          (by rwa [gi00, gi10, hdn (hdvd hg0), neg_mul, ← sub_eq_add_neg])
      · obtain ⟨m0, mI⟩ := hmir (sg_inv _ hg0) (Inv.inv_mem hgI)
        exact hred m0 mI (by
          change |g⁻¹ 0 0 * c1 + (-g⁻¹ 1 0) / M * _| < _; rwa [gi00, gi10, neg_neg])
    have hγ1I : γ1 ∈ Inv := by
      simpa [γ2, mul_assoc] using Inv.mul_mem hγ2I (Inv.inv_mem (Inv.zpow_mem hTI k))
    by_cases h : 0 < c; · simpa [γ1, h] using hγ1I
    simpa [γ1, h, ← mul_assoc] using Inv.mul_mem hnI hγ1I
private lemma eta_r_mem (r : ℕ) (hr : 0 < r) {z : ℂ} (hz : z ∈ UHP) : (r : ℂ) * z ∈ UHP := by
  change 0 < ((r : ℂ) * z).im; simp [mul_pos (cast_pos.mpr hr) (show 0 < z.im from hz)]
private lemma eta_r_ne (r : ℕ) (hr : 0 < r) {z : ℂ} (hz : z ∈ UHP) : eta ((r : ℂ) * z) ≠ 0 :=
  eta_ne_zero (eta_r_mem r hr hz)
private lemma eta_r_an (r : ℕ) (hr : 0 < r) {z : ℂ} (hz : z ∈ UHP) :
    AnalAt ℂ (fun w => eta ((r : ℂ) * w)) z := by
  refine analAt_of_diff ?_
  filter_upwards [open_uhp.mem_nhds hz] with w hw
  exact (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet
    (eta_r_mem r hr hw)).comp w (differentiableAt_id.const_mul (r : ℂ))
private lemma eta_r_T (r : ℕ) (z : ℂ) :
    eta ((r : ℂ) * (z + 1)) = z24 ^ (r : ℤ) * eta ((r : ℂ) * z) := by
  simpa [mul_add] using eta_add_int r ((r : ℂ) * z)
private lemma eta_r_conj (r : ℕ) (hr : 0 < r) {z : ℂ} (hz : z ∈ UHP) :
    eta ((r : ℂ) * -conjC z) = conjC (eta ((r : ℂ) * z)) := by
  rw [show (r : ℂ) * -conjC z = -conjC ((r : ℂ) * z) by simp, eta_conj (eta_r_mem r hr hz)]
private lemma eta_qstep {M : ℕ} {a b c0 d e1 e2 e3 e4 : ℤ} {r2 r3 : ℕ}
    (hr2 : 0 < r2) (hr3 : 0 < r3) (hM : 0 < M) (h2 : r2 * (M / r2) = M) (h3 : r3 * (M / r3) = M)
    (hc : 0 < c0) {o1 o2 o3 o4 : List (Option ℤ)}
    (ho1 : eOps o1 = (a, 1 * b, M * c0, d, e1))
    (ho2 : eOps o2 = (a, r2 * b, ↑(M / r2) * c0, d, e2))
    (ho3 : eOps o3 = (a, r3 * b, ↑(M / r3) * c0, d, e3))
    (ho4 : eOps o4 = (a, M * b, c0, d, e4)) {z : ℂ} (hz : z ∈ UHP) :
    let w := ((a : ℂ) * z + b) / ((((M : ℤ) * c0 : ℤ) : ℂ) * z + d)
    let s := csqrt ((((M : ℤ) * c0 : ℤ) : ℂ) * z + d)
    eta w = z24 ^ e1 * s * eta z ∧ eta (r2 * w) = z24 ^ e2 * s * eta (r2 * z) ∧
    eta (r3 * w) = z24 ^ e3 * s * eta (r3 * z) ∧ eta (M * w) = z24 ^ e4 * s * eta (M * z) := by
  have h2p : 0 < (M / r2 : ℕ) := Nat.pos_of_ne_zero fun h => by simp [h] at h2; omega
  have h3p : 0 < (M / r3 : ℕ) := Nat.pos_of_ne_zero fun h => by simp [h] at h3; omega
  have t1 := eta_level 1 zero_lt_one (mul_pos (natCast_pos.mpr hM) hc) o1 ho1 hz
  have t2 := eta_level r2 hr2 (mul_pos (natCast_pos.mpr h2p) hc) o2 ho2 hz
  have t3 := eta_level r3 hr3 (mul_pos (natCast_pos.mpr h3p) hc) o3 ho3 hz
  have t4 := eta_level M hM hc o4 ho4 hz
  have e2' : (r2 : ℤ) * (↑(M / r2) * c0) = (M : ℤ) * c0 := by
    rw [← mul_assoc, show (r2 : ℤ) * ↑(M / r2) = M by exact_mod_cast h2]
  have e3' : (r3 : ℤ) * (↑(M / r3) * c0) = (M : ℤ) * c0 := by
    rw [← mul_assoc, show (r3 : ℤ) * ↑(M / r3) = M by exact_mod_cast h3]
  simp only [Nat.cast_one, one_mul] at t1; exact ⟨t1, by rwa [e2'] at t2, by rwa [e3'] at t3, t4⟩
private lemma inv6_cuspUnit :
    ∀ γ ∈ Gamma0 6, ∀ z ∈ UHP, cuspUnit6 (moebius γ z) = cuspUnit6 z := by
  let g1 : SL2 := ⟨!![1, 0; 6, 1], by norm_num⟩; let g2 : SL2 := ⟨!![5, 2; 12, 5], by norm_num⟩
  have hz0 := zeta24_ne
  have hzp : ∀ {e1 e2 e3 e6 : ℤ}, (24 : ℤ) ∣ 4 * e1 + 8 * e6 - (8 * e2 + 4 * e3) →
      (z24 ^ e1) ^ 4 * (z24 ^ e6) ^ 8 / ((z24 ^ e2) ^ 8 * (z24 ^ e3) ^ 4) = 1 :=
    fun hd => by
      simp only [← zpow_natCast, ← zpow_mul, ← zpow_add₀ hz0, ← zpow_sub₀ hz0]
      exact zeta24_dvd (by convert hd using 1; ring)
  have hchk : ∀ (a b c0 d : ℤ) (o1 o2 o3 o6 : List (Option ℤ)) (e1 e2 e3 e6 : ℤ), 0 < c0 →
      eOps o1 = (a, 1 * b, (6 : ℕ) * c0, d, e1) → eOps o2 = (a, (2 : ℕ) * b, ↑(6 / 2) * c0, d, e2) →
      eOps o3 = (a, (3 : ℕ) * b, ↑(6 / 3) * c0, d, e3) → eOps o6 = (a, (6 : ℕ) * b, c0, d, e6) →
      (24 : ℤ) ∣ 4 * e1 + 8 * e6 - (8 * e2 + 4 * e3) → ∀ z ∈ UHP,
      cuspUnit6 (((a : ℂ) * z + b) / ((((6 : ℤ) * c0 : ℤ) : ℂ) * z + d)) = cuspUnit6 z := by
    intro a b c0 d o1 o2 o3 o6 e1 e2 e3 e6 hc h1 h2 h3 h6 hd z hz
    obtain ⟨t1, t2, t3, t6⟩ := eta_qstep (M := 6) (r2 := 2) (r3 := 3) (by omega) (by omega)
      (by omega) rfl rfl hc h1 h2 h3 h6 hz
    simp only [Nat.cast_ofNat] at t1 t2 t3 t6
    set w := ((a : ℂ) * z + b) / ((((6 : ℤ) * c0 : ℤ) : ℂ) * z + d)
    set s := csqrt ((((6 : ℤ) * c0 : ℤ) : ℂ) * z + d)
    change eta w ^ 4 * eta (6 * w) ^ 8 / (eta (2 * w) ^ 8 * eta (3 * w) ^ 4) = _
    rw [t1, t2, t3, t6, show (z24 ^ e1 * s * _) ^ 4 * (z24 ^ e6 * s * _) ^ 8 /
      ((z24 ^ e2 * s * _) ^ 8 * (z24 ^ e3 * s * _) ^ 4) =
      ((z24 ^ e1) ^ 4 * (z24 ^ e6) ^ 8 / ((z24 ^ e2) ^ 8 * (z24 ^ e3) ^ 4)) *
      (s ^ 12 / s ^ 12) * cuspUnit6 z by unfold cuspUnit6; ring,
      hzp hd, div_self (pow_ne_zero 12 (csqrt_ne _)), one_mul, one_mul]
  have hg1 := hchk 1 0 1 1 [none, some (-6), none] [none, some (-3), none]
    [none, some (-2), none] [some 1, none, some 1] (-6) (-3) (-2) (-1) zero_lt_one
    rfl rfl rfl rfl (by norm_num)
  have hg2 := hchk 5 2 2 5 [none, some (-2), none, some 2, none, some (-2), none]
    [some 1, none, some 6, none, some 1] [some 1, none, some (-4), none, some 1]
    [some 2, none, some (-2), none, some 2] (-2) 2 (-2) 2 (by norm_num)
    rfl rfl rfl rfl (by norm_num)
  refine farey_closure (f := cuspUnit6) 6 (by omega) (fun z _ => by
      have t1 := eta_r_T 1 z; have t2 := eta_r_T 2 z; have t3 := eta_r_T 3 z; have t6 := eta_r_T 6 z
      simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at t1 t2 t3 t6
      dsimp only [cuspUnit6]; rw [t1, t2, t3, t6]
      calc _ = ((z24 ^ (1 : ℤ)) ^ 4 * (z24 ^ (6 : ℤ)) ^ 8 /
          ((z24 ^ (2 : ℤ)) ^ 8 * (z24 ^ (3 : ℤ)) ^ 4)) * (eta z ^ 4 * eta (6 * z) ^ 8 /
            (eta (2 * z) ^ 8 * eta (3 * z) ^ 4)) := by ring
        _ = _ := by rw [hzp (by norm_num), one_mul])
    (fun z hz => by
      have c2 := eta_r_conj 2 (by omega) hz; have c3 := eta_r_conj 3 (by omega) hz
      have c6 := eta_r_conj 6 (by omega) hz; simp only [Nat.cast_ofNat] at c2 c3 c6
      change eta (-conjC z) ^ 4 * eta (6 * -conjC z) ^ 8 /
        (eta (2 * -conjC z) ^ 8 * eta (3 * -conjC z) ^ 4) = _
      rw [eta_conj hz, c2, c3, c6]; unfold cuspUnit6; simp)
    [g1, g2] (by simp only [mem_cons, not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
                 exact ⟨fun z hz => by simpa [moebius, g1] using hg1 z hz,
                   fun z hz => by simpa [moebius, g2] using hg2 z hz⟩)
    (by simp only [mem_cons, not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨(zm_dvd 6 6).mpr dvd_rfl, (zm_dvd 12 6).mpr ⟨2, rfl⟩⟩) fun c d hc hbd hcop => by
      have hne : ∀ p : ℤ, p ∣ 6 → 1 < p → |d| ≠ p * c := fun p ⟨q, hq⟩ hp h => by
        have hd : p ∣ d := (le_total 0 d).elim (fun e => ⟨c,
          by rw [abs_of_nonneg e] at h; linarith⟩)
          fun e => ⟨-c, by rw [abs_of_nonpos e] at h; linarith⟩
        rcases isUnit_iff.mp (hcop.isUnit_of_dvd' ⟨q * c, by linear_combination c * hq⟩ hd)
          with u | u <;> omega
      have hd0 : 0 < |d| := abs_pos.mpr fun e => by
        rcases isUnit_iff.mp (hcop.isUnit_of_dvd' dvd_rfl ⟨0, by simp [e]⟩) with u | u <;> omega
      have h2ne := hne 2 ⟨3, rfl⟩ (by omega); have h3ne := hne 3 ⟨2, rfl⟩ (by omega)
      by_cases hl : |d| < 2 * c
      · refine ⟨g1, by simp, ?_⟩; dsimp [g1]
        exact (le_total 0 d).elim (fun h => Or.inr (Or.inl (by
            rw [abs_of_nonneg h] at hl hd0; rw [abs_lt]; omega)))
          fun h => Or.inl (by rw [abs_of_nonpos h] at hl hd0; rw [abs_lt]; omega)
      · refine ⟨g2, by simp, ?_⟩; dsimp [g2]
        exact (le_total 0 d).elim (fun h => Or.inr (Or.inl (by
            rw [abs_of_nonneg h] at hl hbd h2ne h3ne; rw [abs_lt]; omega)))
          fun h => Or.inl (by rw [abs_of_nonpos h] at hl hbd h2ne h3ne; rw [abs_lt]; omega)
private lemma inv21 : (∀ γ ∈ Gamma0 21, ∀ z ∈ UHP, etaQuotB21 (moebius γ z) = etaQuotB21 z) ∧
    (∀ γ ∈ Gamma0 21, ∀ z ∈ UHP, etaQuotC21 (moebius γ z) = etaQuotC21 z) := by
  let g1 : SL2 := ⟨!![1, 0; 21, 1], by norm_num⟩; let g2 : SL2 := ⟨!![2, -1; 21, -10], by norm_num⟩
  let g4 : SL2 := ⟨!![4, -1; 21, -5], by norm_num⟩; let g8 : SL2 := ⟨!![8, 3; 21, 8], by norm_num⟩
  let g13 : SL2 := ⟨!![13, 4; 42, 13], by norm_num⟩; have hz0 := zeta24_ne
  have hchk : ∀ (a b c0 d : ℤ) (o1 o3 o7 o21 : List (Option ℤ)) (e1 e3 e7 e21 : ℤ), 0 < c0 →
      eOps o1 = (a, 1 * b, (21 : ℕ) * c0, d, e1) →
      eOps o3 = (a, (3 : ℕ) * b, ↑(21 / 3) * c0, d, e3) →
      eOps o7 = (a, (7 : ℕ) * b, ↑(21 / 7) * c0, d, e7) → eOps o21 = (a, (21 : ℕ) * b, c0, d, e21) →
      (24 : ℤ) ∣ e1 + e3 - (e7 + e21) → (24 : ℤ) ∣ (e3 + e7 - (e1 + e21)) * 2 →
      ∀ z ∈ UHP,
        let w := ((a : ℂ) * z + b) / ((((21 : ℤ) * c0 : ℤ) : ℂ) * z + d)
        etaQuotB21 w = etaQuotB21 z ∧ etaQuotC21 w = etaQuotC21 z := by
    intro a b c0 d o1 o3 o7 o21 e1 e3 e7 e21 hc h1 h3 h7 h21 hdB hdC z hz w
    obtain ⟨t1, t3, t7, t21⟩ := eta_qstep (M := 21) (r2 := 3) (r3 := 7) (by omega) (by omega)
      (by omega) rfl rfl hc h1 h3 h7 h21 hz
    simp only [Nat.cast_ofNat] at t1 t3 t7 t21
    have hs2 := pow_ne_zero 2 (csqrt_ne ((((21 : ℤ) * c0 : ℤ) : ℂ) * z + d)); refine ⟨?_, ?_⟩
    · change eta w * eta (3 * w) / (eta (7 * w) * eta (21 * w)) = _
      set s := csqrt ((((21 : ℤ) * c0 : ℤ) : ℂ) * z + d)
      rw [t1, t3, t7, t21, show (z24 ^ e1 * s * eta z) * (z24 ^ e3 * s * eta (3 * z)) /
          ((z24 ^ e7 * s * eta (7 * z)) * (z24 ^ e21 * s * eta (21 * z))) =
        (z24 ^ e1 * z24 ^ e3 / (z24 ^ e7 * z24 ^ e21)) *
          (s ^ 2 / s ^ 2) * etaQuotB21 z by unfold etaQuotB21; ring,
        ← zpow_add₀ hz0, ← zpow_add₀ hz0, ← zpow_sub₀ hz0, zeta24_dvd hdB,
        div_self hs2, one_mul, one_mul]
    · change (eta (3 * w) * eta (7 * w) / (eta w * eta (21 * w))) ^ 2 = _
      set s := csqrt ((((21 : ℤ) * c0 : ℤ) : ℂ) * z + d)
      rw [t1, t3, t7, t21, show ((z24 ^ e3 * s * eta (3 * z)) * (z24 ^ e7 * s * eta (7 * z)) /
          ((z24 ^ e1 * s * eta z) * (z24 ^ e21 * s * eta (21 * z)))) ^ 2 =
        (z24 ^ e3 * z24 ^ e7 / (z24 ^ e1 * z24 ^ e21)) ^ 2 *
          (s ^ 2 / s ^ 2) ^ 2 * etaQuotC21 z by unfold etaQuotC21; ring,
        ← zpow_add₀ hz0, ← zpow_add₀ hz0, ← zpow_sub₀ hz0, ← zpow_natCast, ← zpow_mul,
          show ((2 : ℕ) : ℤ) = 2 from rfl, zeta24_dvd hdC, div_self hs2, one_pow, one_mul, one_mul]
  have h1 := hchk 1 0 1 1 [none, some (-21), none] [none, some (-7), none]
    [none, some (-3), none] [some 1, none, some 1] (-21) (-7) (-3) (-1) zero_lt_one
    rfl rfl rfl rfl (by norm_num) (by norm_num)
  have h2 := hchk 2 (-1) 1 (-10) [none, some 2, none, some (-10), none]
    [some (-2), none, some (-2), none, some (-4), none] [some (-3), none, some 3, none, some 1]
    [some (-10), none, some 2] (-11) (-5) (-5) (-11) zero_lt_one
    rfl rfl rfl rfl (by norm_num) (by norm_num)
  have h4 := hchk 4 (-1) 1 (-5) [none, some 4, none, some (-5), none]
    [some (-1), none, some (-3), none, some 2, none, some 1]
    [some (-2), none, some (-3), none, some 1] [some (-5), none, some 4] (-4) (-4) (-4) (-4)
    zero_lt_one rfl rfl rfl rfl (by norm_num) (by norm_num)
  have h8 := hchk 8 3 1 8 [none, some (-3), none, some (-3), none, some (-3), none]
    [some 1, none, some (-7), none, some 1] [some 3, none, some 3, none, some 3]
    [some 8, none, some 8] (-3) (-5) 3 13 zero_lt_one rfl rfl rfl rfl (by norm_num) (by norm_num)
  have h13 := hchk 13 4 2 13 [none, some (-3), none, some 4, none, some (-3), none]
    [some 1, none, some 14, none, some 1] [some 2, none, some (-6), none, some 2]
    [some 6, none, some (-2), none, some 6] (-2) 10 (-2) 10 (by norm_num)
    rfl rfl rfl rfl (by norm_num) (by norm_num)
  have hdesc : ∀ c d : ℤ, 0 < c → 2 * |d| ≤ 21 * c → IsCoprime (21 * c) d →
      ∃ g ∈ [g1, g2, g4, g8, g13],
        |g 0 0 * c + g 1 0 / 21 * d| < c ∨ |g 0 0 * c - g 1 0 / 21 * d| < c ∨
        |g 1 1 * c - g 1 0 / 21 * d| < c ∨ |g 1 1 * c + g 1 0 / 21 * d| < c := by
    intro c d hc hbd hcop
    have hne : ∀ k : ℤ, ((3 : ℤ) ∣ k ∨ (7 : ℤ) ∣ k) → |d| ≠ k * c := by
      rintro k (⟨t, rfl⟩ | ⟨t, rfl⟩) h
      · have hd : (3 : ℤ) ∣ d := (le_total 0 d).elim (fun e => ⟨t * c, by
          rw [abs_of_nonneg e] at h; linarith⟩)
          fun e => ⟨-(t * c), by rw [abs_of_nonpos e] at h; linarith⟩
        rcases isUnit_iff.mp (hcop.isUnit_of_dvd' ⟨7 * c, by ring⟩ hd) with u | u <;> omega
      · have hd : (7 : ℤ) ∣ d := (le_total 0 d).elim (fun e => ⟨t * c, by
          rw [abs_of_nonneg e] at h; linarith⟩)
          fun e => ⟨-(t * c), by rw [abs_of_nonpos e] at h; linarith⟩
        rcases isUnit_iff.mp (hcop.isUnit_of_dvd' ⟨3 * c, by ring⟩ hd) with u | u <;> omega
    have := hne 3 (Or.inl dvd_rfl); have h6 := hne 6 (Or.inl ⟨2, rfl⟩)
    have := hne 7 (Or.inr dvd_rfl); have := hne 9 (Or.inl ⟨3, rfl⟩)
    have p1 : ∀ a : ℤ, |a * c - (|d|)| < c → |a * c + 1 * d| < c ∨ |a * c - 1 * d| < c := fun a h =>
      (le_total 0 d).elim (fun e => Or.inr (by rw [abs_of_nonneg e] at h; rwa [one_mul]))
        fun e => Or.inl (by rw [abs_of_nonpos e] at h; rw [abs_lt] at h ⊢; omega)
    have pN : ∀ a : ℤ,
      |a * c - (|d|)| < c → |-a * c - 1 * d| < c ∨ |-a * c + 1 * d| < c := fun a h =>
      (le_total 0 d).elim (fun e => Or.inr (by
          simp only [one_mul, neg_mul] at h ⊢; rw [abs_of_nonneg e] at h
          rw [abs_lt] at h ⊢; omega))
        fun e => Or.inl (by
          simp only [one_mul, neg_mul] at h ⊢; rw [abs_of_nonpos e] at h
          rw [abs_lt] at h ⊢; omega)
    have hd0 : 0 < |d| := abs_pos.mpr fun e => by
      rcases isUnit_iff.mp (hcop.isUnit_of_dvd' dvd_rfl ⟨0, by simp [e]⟩) with u | u <;> omega
    by_cases c1 : |d| < 2 * c; · exact ⟨g1, by
      simp, (p1 1 (abs_lt.mpr ⟨by omega, by omega⟩)).imp id Or.inl⟩
    by_cases c2 : |d| < 3 * c; · exact ⟨g2, by
      simp, (p1 2 (abs_lt.mpr ⟨by omega, by omega⟩)).imp id Or.inl⟩
    by_cases c3 : |d| < 5 * c; · exact ⟨g4, by
      simp, (p1 4 (abs_lt.mpr ⟨by omega, by omega⟩)).imp id Or.inl⟩
    by_cases c4 : |d| < 6 * c; · exact ⟨g4, by
      simp, Or.inr (Or.inr (pN 5 (abs_lt.mpr ⟨by omega, by omega⟩)))⟩
    by_cases c5 : |d| < 7 * c
    · refine ⟨g13, by simp, ?_⟩; change |13 * c + 2 * d| < c ∨ |13 * c - 2 * d| < c ∨ _
      exact (le_total 0 d).elim (fun e => Or.inr (Or.inl (by
        rw [abs_of_nonneg e] at *; rw [abs_lt]; omega)))
        fun e => Or.inl (by rw [abs_of_nonpos e] at *; rw [abs_lt]; omega)
    by_cases c6 : |d| < 9 * c; · exact ⟨g8, by
      simp, (p1 8 (abs_lt.mpr ⟨by omega, by omega⟩)).imp id Or.inl⟩
    exact ⟨g2, by simp, Or.inr (Or.inr (pN 10 (abs_lt.mpr ⟨by omega, by omega⟩)))⟩
  have hg0 : ∀ g ∈ [g1, g2, g4, g8, g13], g ∈ Gamma0 21 := by
    have m1 : ((21 : ℤ) : ZMod 21) = 0 := (zm_dvd 21 21).mpr dvd_rfl
    have m2 : ((42 : ℤ) : ZMod 21) = 0 := (zm_dvd 42 21).mpr ⟨2, rfl⟩
    simp only [mem_cons, not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨m1, m1, m1, m1, m2⟩
  have hT : ∀ z,
    etaQuotB21 (z + 1) = etaQuotB21 z ∧ etaQuotC21 (z + 1) = etaQuotC21 z := fun z => by
    have t1 := eta_r_T 1 z; have t3 := eta_r_T 3 z; have t7 := eta_r_T 7 z; have t21 := eta_r_T 21 z
    simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at t1 t3 t7 t21; refine ⟨?_, ?_⟩
    · dsimp only [etaQuotB21]; rw [t1, t3, t7, t21]
      calc _ = (z24 ^ (1 : ℤ) * z24 ^ (3 : ℤ) / (z24 ^ (7 : ℤ) * z24 ^ (21 : ℤ))) *
          (eta z * eta (3 * z) / (eta (7 * z) * eta (21 * z))) := by ring
        _ = _ := by rw [← zpow_add₀ hz0, ← zpow_add₀ hz0, ← zpow_sub₀ hz0,
                      zeta24_dvd (by norm_num), one_mul]
    · dsimp only [etaQuotC21]; rw [t1, t3, t7, t21]
      calc _ = (z24 ^ (3 : ℤ) * z24 ^ (7 : ℤ) / (z24 ^ (1 : ℤ) * z24 ^ (21 : ℤ))) ^ 2 *
          (eta (3 * z) * eta (7 * z) / (eta z * eta (21 * z))) ^ 2 := by ring
        _ = _ := by rw [← zpow_add₀ hz0, ← zpow_add₀ hz0, ← zpow_sub₀ hz0, ← zpow_natCast,
                      ← zpow_mul, show ((2 : ℕ) : ℤ) = 2 from rfl,
                      zeta24_dvd (by norm_num), one_mul]
  have hc37 := fun {z : ℂ} (hz : z ∈ UHP) =>
    And.intro (eta_conj hz) (And.intro (eta_r_conj 3 (by omega) hz)
      (And.intro (eta_r_conj 7 (by omega) hz) (eta_r_conj 21 (by omega) hz)))
  refine ⟨farey_closure 21 (by omega) (fun z _ => (hT z).1)
      (fun z hz => by
        obtain ⟨c1, c3, c7, c21⟩ := hc37 hz; simp only [Nat.cast_ofNat] at c3 c7 c21
        unfold etaQuotB21; rw [c1, c3, c7, c21]; simp) [g1, g2, g4, g8, g13]
      (by simp only [mem_cons, not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨fun z hz => by simpa [moebius, g1] using (h1 z hz).1,
            fun z hz => by simpa [moebius, g2] using (h2 z hz).1,
            fun z hz => by simpa [moebius, g4] using (h4 z hz).1,
            fun z hz => by simpa [moebius, g8] using (h8 z hz).1,
            fun z hz => by simpa [moebius, g13] using (h13 z hz).1⟩) hg0 hdesc,
    farey_closure 21 (by omega) (fun z _ => (hT z).2)
      (fun z hz => by
        obtain ⟨c1, c3, c7, c21⟩ := hc37 hz; simp only [Nat.cast_ofNat] at c3 c7 c21
        unfold etaQuotC21; rw [c1, c3, c7, c21]; simp) [g1, g2, g4, g8, g13]
      (by simp only [mem_cons, not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨fun z hz => by simpa [moebius, g1] using (h1 z hz).2,
            fun z hz => by simpa [moebius, g2] using (h2 z hz).2,
            fun z hz => by simpa [moebius, g4] using (h4 z hz).2,
            fun z hz => by simpa [moebius, g8] using (h8 z hz).2,
            fun z hz => by simpa [moebius, g13] using (h13 z hz).2⟩) hg0 hdesc⟩
private lemma eta_run_eq {a b c d e : ℤ} (ops : List (Option ℤ)) (hc : 0 < c)
    (hops : eOps ops = (a, b, c, d, e)) {u w : ℂ} (hu : u ∈ UHP)
    (hw : w = ((a : ℂ) * u + b) / ((c : ℂ) * u + d)) :
    eta w = z24 ^ e * csqrt ((c : ℂ) * u + d) * eta u := by
  have hs := eOps_ok ops; rw [hops] at hs; rw [hw]; simpa [hc.ne'] using hs.2.2 u hu
private lemma al_21 {z : ℂ} (hz : z ∈ UHP) :
    let w21 := -1 / ((21 : ℂ) * z); let w3 := ((-6 : ℂ) * z - 1) / ((21 : ℂ) * z + 3)
    let w7 := ((7 : ℂ) * z + 2) / ((21 : ℂ) * z + 7)
    (etaQuotB21 w21 = 7 / etaQuotB21 z ∧ etaQuotC21 w21 = etaQuotC21 z) ∧
    (etaQuotB21 w3 = etaQuotB21 z ∧ etaQuotC21 w3 = 1 / etaQuotC21 z) ∧
    (etaQuotB21 w7 = 7 / etaQuotB21 z ∧ etaQuotC21 w7 = 1 / etaQuotC21 z) := by
  intro w21 w3 w7; have hz0 : z ≠ 0 := fun h => (show 0 < z.im from hz).ne' (by simp [h])
  have hc0 := csqrt_ne z; have hz24 := zeta24_ne
  have e1 := eta_ne_zero hz; have e3 := eta_r_ne 3 (by omega) hz
  have e7 := eta_r_ne 7 (by omega) hz; have e21 := eta_r_ne 21 (by omega) hz
  simp only [Nat.cast_ofNat] at e3 e7 e21
  have hs3 : (sqrt 3 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (sqrt_pos.mpr (by norm_num)).ne'
  have hs7 : (sqrt 7 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (sqrt_pos.mpr (by norm_num)).ne'
  have hsq7 : (sqrt 7 : ℂ) ^ 2 = 7 := by exact_mod_cast sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)
  have hS : ∀ r s : ℕ, 0 < s → r * s = 21 → eta ((r : ℂ) * w21) =
      z24 ^ (-3 : ℤ) * sqrt s * csqrt z * eta ((s : ℂ) * z) := fun r s hs h => by
    have hr : (r : ℂ) ≠ 0 := cast_ne_zero.mpr fun e => by simp [e] at h
    rw [show (r : ℂ) * w21 = -1 / ((s : ℂ) * z) by
        dsimp [w21]; rw [show (21 : ℂ) = r * s by exact_mod_cast h.symm]
        field_simp [hr, (cast_ne_zero.mpr hs.ne' : (s : ℂ) ≠ 0), hz0],
      eta_inv (eta_r_mem s hs hz), show (s : ℂ) * z = ((s : ℝ) : ℂ) * z by simp,
      csqrt_mul (cast_pos.mpr hs) hz]; ring
  refine ⟨?_, ?_, ?_⟩
  · have s1 := hS 1 21 (by omega) rfl; have s3 := hS 3 7 (by omega) rfl
    have s7 := hS 7 3 (by omega) rfl; have s21 := hS 21 1 (by omega) rfl
    simp only [Nat.cast_one, one_mul, Nat.cast_ofNat, sqrt_one, ofReal_one] at s1 s3 s7 s21
    have h21 : (sqrt 21 : ℂ) = sqrt 3 * sqrt 7 := by
      exact_mod_cast sqrt_mul (by norm_num : (0 : ℝ) ≤ 3) 7
    have k0 := mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (zpow_ne_zero (-3) hz24))
      (pow_ne_zero 2 hc0)) hs3
    exact ⟨by unfold etaQuotB21; rw [s1, s3, s7, s21, h21, div_div_eq_mul_div]
              exact (congrArg₂ (· / ·) (by
                calc _ = ↑(sqrt 7) ^ 2 * (((z24 ^ (-3 : ℤ)) ^ 2 * csqrt z ^ 2 * ↑(sqrt 3)) *
                      (eta (7 * z) * eta (21 * z))) := by ring
                  _ = ((z24 ^ (-3 : ℤ)) ^ 2 * csqrt z ^ 2 * ↑(sqrt 3)) *
                      (7 * (eta (7 * z) * eta (21 * z))) := by rw [hsq7]; ring)
                (show _ = ((z24 ^ (-3 : ℤ)) ^ 2 * csqrt z ^ 2 * ↑(sqrt 3)) *
                    (eta z * eta (3 * z)) by ring)).trans
                (mul_div_mul_left _ _ k0),
           by unfold etaQuotC21; rw [s3, s7, s1, s21, h21]; congr 1
              exact (congrArg₂ (· / ·)
                (show _ = ((z24 ^ (-3 : ℤ)) ^ 2 * csqrt z ^ 2 * ↑(sqrt 3) * ↑(sqrt 7)) *
                  (eta (3 * z) * eta (7 * z)) by ring)
                (show _ = ((z24 ^ (-3 : ℤ)) ^ 2 * csqrt z ^ 2 * ↑(sqrt 3) * ↑(sqrt 7)) *
                  (eta z * eta (21 * z)) by ring)).trans
                (mul_div_mul_left _ _ (mul_ne_zero k0 hs7))⟩
  · obtain ⟨hd7, d70⟩ := lin_uhp (c := 7) (d := 1) (by omega) hz
    simp only [Int.cast_ofNat, Int.cast_one] at hd7 d70
    have d210 : (21 : ℂ) * z + 3 ≠ 0 := fun h => d70 (by linear_combination h / 3)
    have hcs : csqrt ((21 : ℂ) * z + 3) = sqrt 3 * csqrt ((7 : ℂ) * z + 1) := by
      rw [show (21 : ℂ) * z + 3 = ((3 : ℝ) : ℂ) * (7 * z + 1) by push_cast; ring,
        csqrt_mul (by norm_num : (0 : ℝ) < 3) hd7]
    have t1 := eta_run_eq [some 1, none, some 2, none, some 4, none] (by omega) rfl
      (eta_r_mem 3 (by omega) hz) (w := w3) (by dsimp [w3]; push_cast; congr 1 <;> ring)
    have t3 := eta_run_eq [none, some (-7), none, some (-1)] (by omega) rfl hz (w := 3 * w3)
      (by
        dsimp [w3]; push_cast; rw [← mul_div_assoc, div_eq_div_iff d210 (by simpa using d70)]; ring)
    have t7 := eta_run_eq [some 3, none, some (-2)] (by omega) rfl (eta_r_mem 21 (by omega) hz)
      (w := 7 * w3) (by dsimp [w3]; push_cast; rw [← mul_div_assoc]; congr 1 <;> ring)
    have t21 := eta_run_eq [some 1, none, some (-6)] (by omega) rfl (eta_r_mem 7 (by omega) hz)
      (w := 21 * w3) (by dsimp [w3]; push_cast
                         rw [← mul_div_assoc, div_eq_div_iff d210 (by simpa using d70)]; ring)
    norm_num at t1 t3 t7 t21; rw [show (7 : ℂ) * (3 * z) = 21 * z by ring] at t1
    have c7 := csqrt_ne ((7 : ℂ) * z + 1)
    have p0 := mul_ne_zero (inv_ne_zero (pow_ne_zero 2 hz24)) (mul_ne_zero hs3 c7)
    have q0 := mul_ne_zero (inv_ne_zero (pow_ne_zero 8 hz24)) c7
    exact ⟨by unfold etaQuotB21; rw [t1, t3, t7, t21, hcs,
                div_eq_div_iff (mul_ne_zero (mul_ne_zero p0 e21) (mul_ne_zero q0 e7))
                  (mul_ne_zero e7 e21)]; ring,
           by unfold etaQuotC21; rw [one_div, ← inv_pow, inv_div, t1, t3, t7, t21, hcs]; congr 1
              rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero p0 e3) (mul_ne_zero q0 e7))
                (mul_ne_zero e3 e7)]; ring⟩
  · obtain ⟨hd3, d30⟩ := lin_uhp (c := 3) (d := 1) (by omega) hz
    simp only [Int.cast_ofNat, Int.cast_one] at hd3 d30
    have d210 : (21 : ℂ) * z + 7 ≠ 0 := fun h => d30 (by linear_combination h / 7)
    have hcs : csqrt ((21 : ℂ) * z + 7) = sqrt 7 * csqrt ((3 : ℂ) * z + 1) := by
      rw [show (21 : ℂ) * z + 7 = ((7 : ℝ) : ℂ) * (3 * z + 1) by push_cast; ring,
        csqrt_mul (by norm_num : (0 : ℝ) < 7) hd3]
    have t1 := eta_run_eq [some 2, none, some (-3),
      none] (by norm_num : (0 : ℤ) < 3) rfl (eta_r_mem 7 (by omega) hz)
      (w := w7) (by dsimp [w7]; push_cast; congr 1 <;> ring)
    have t3 := eta_run_eq [some 7, none, some 1] (by omega) rfl (eta_r_mem 21 (by omega) hz)
      (w := 3 * w7) (by dsimp [w7]; push_cast; rw [← mul_div_assoc]; congr 1 <;> ring)
    have t7 := eta_run_eq [none, some (-3), none,
      some 2] (by norm_num : (0 : ℤ) < 3) rfl hz (w := 7 * w7)
      (by
        dsimp [w7]; push_cast; rw [← mul_div_assoc, div_eq_div_iff d210 (by simpa using d30)]; ring)
    have t21 := eta_run_eq [some 1, none, some 7] (by omega) rfl (eta_r_mem 3 (by omega) hz)
      (w := 21 * w7) (by dsimp [w7]; push_cast
                         rw [← mul_div_assoc, div_eq_div_iff d210 (by simpa using d30)]; ring)
    norm_num at t1 t3 t7 t21; rw [show (3 : ℂ) * (7 * z) = 21 * z by ring] at t1
    have c3 := csqrt_ne ((3 : ℂ) * z + 1)
    have p0 := mul_ne_zero (inv_ne_zero hz24) (mul_ne_zero hs7 c3)
    have q0 := mul_ne_zero (inv_ne_zero hz24) c3; have s0 := mul_ne_zero (pow_ne_zero 5 hz24) c3
    exact ⟨by unfold etaQuotB21; rw [t1, t3, t7, t21, hcs, div_div_eq_mul_div,
                div_eq_div_iff (mul_ne_zero (mul_ne_zero q0 e1) (mul_ne_zero s0 e3))
                  (mul_ne_zero e1 e3)]
              calc _ = ↑(sqrt 7) ^ 2 * (z24⁻¹ * z24 ^ 5 *
                    csqrt (3 * z + 1) ^ 2 * eta z * eta (3 * z) *
                    eta (7 * z) * eta (21 * z)) := by ring
                _ = _ := by rw [hsq7]; ring,
           by unfold etaQuotC21; rw [one_div, ← inv_pow, inv_div, t1, t3, t7, t21, hcs]; congr 1
              rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero p0 e7) (mul_ne_zero s0 e3))
                (mul_ne_zero e3 e7)]; ring⟩
private def cRep (p : ℕ) : Fin 4 → SL2
  | 0 => 1
  | 1 => S
  | 2 => lowerParabolic 3
  | 3 => lowerParabolic p
private lemma cusp_3p {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (σ : SL2) :
    ∃ (j : Fin 4) (γ : SL2) (k : ℤ), γ ∈ Gamma0 (3 * p) ∧ σ = γ * cRep p j * T ^ k := by
  let _ : Fact p.Prime := ⟨hp⟩; let _ : Fact (Nat.Prime 3) := ⟨prime_three⟩
  have hcop : IsCoprime (3 : ℤ) (p : ℤ) := (coprime_three fun hd =>
      hp3 (((dvd_prime hp).mp hd).resolve_left (by omega)).symm).isCoprime
  obtain ⟨r, s, hrs⟩ := hcop
  have hcrt : ∀ (a : ZMod 3) (b : ZMod p), ∃ k : ℤ, (k : ZMod 3) = a ∧ (k : ZMod p) = b :=
    fun a b => ⟨(a.val : ℤ) + 3 * r * ((b.val : ℤ) - (a.val : ℤ)),
      by have h30 : (3 : ZMod 3) = 0 := rfl; push_cast; simp [h30], by
      have _ : NeZero p := ⟨hp.ne_zero⟩
      have h3r : (3 : ZMod p) * (r : ZMod p) = 1 := by
        have := congrArg ((↑) : ℤ → ZMod p) hrs; push_cast at this; simpa [mul_comm] using this
      push_cast; rw [h3r]; simp⟩
  have hT_act : ∀ (k : ℤ) (x : Cos3p p),
      cAct x (T ^ k) = (x.1.map (· + (k : ZMod 3)), x.2.map (· + (k : ZMod p))) :=
    fun k ⟨u, v⟩ => by
      have hT := coe_T_zpow k; have h00 : (T ^ k) 0 0 = 1 := mat_at hT 0 0
      have h01 : (T ^ k) 0 1 = k := mat_at hT 0 1; have h10 : (T ^ k) 1 0 = 0 := mat_at hT 1 0
      have h11 : (T ^ k) 1 1 = 1 := mat_at hT 1 1
      cases u <;> cases v <;> simp [cAct, p1Act, h00, h01, h10, h11]
  have hhit : ∃ (j : Fin 4) (k : ℤ), cAct ((none, none) : Cos3p p) (cRep p j * T ^ k) =
        cAct (none, none) σ := by
    rcases hx : cAct ((none, none) : Cos3p p) σ with ⟨_ | a, _ | b⟩
    · exact ⟨0, 0, by simp [cRep, cAct_1]⟩
    · have h3ne : (3 : ZMod p) ≠ 0 := fun h0 =>
        hp3 (((dvd_prime prime_three).mp ((zm_ndvd 3 p).mp h0)).resolve_left (ne_of_gt hp.one_lt))
      obtain ⟨k, _, hkp⟩ := hcrt 0 (b - (3 : ZMod p)⁻¹); refine ⟨2, k, ?_⟩; have hc := lPar_c 3
      rw [← cAct_mul, show cAct ((none, none) : Cos3p p) (cRep p 2) =
        (none, some ((3 : ZMod p)⁻¹)) by
          simp [cRep, cAct, p1Act, mat_at hc 1 0,
            mat_at hc 1 1, h3ne, show (3 : ZMod 3) = 0 from rfl], hT_act]; simp [hkp]
    · have hpne : (p : ZMod 3) ≠ 0 := fun h0 =>
        hp3 (((dvd_prime hp).mp ((zm_ndvd p 3).mp h0)).resolve_left (by omega)).symm
      obtain ⟨k, hk3, _⟩ := hcrt (a - (p : ZMod 3)⁻¹) 0; refine ⟨3, k, ?_⟩; have hc := lPar_c p
      rw [← cAct_mul, show cAct ((none, none) : Cos3p p) (cRep p 3) =
        (some ((p : ZMod 3)⁻¹), none) by
          simp [cRep, cAct, p1Act, mat_at hc 1 0, mat_at hc 1 1, hpne], hT_act]; simp [hk3]
    · obtain ⟨k, hk3, hkp⟩ := hcrt a b; refine ⟨1, k, ?_⟩
      rw [← cAct_mul, show cAct ((none, none) : Cos3p p) (cRep p 1) =
        (some 0, some 0) by simp [cRep, cAct, p1Act, S], hT_act]
      simp [hk3, hkp]
  obtain ⟨j, k, hk⟩ := hhit; set τ := cRep p j * T ^ k
  refine ⟨j, σ * τ⁻¹, k, (cosetAct_stab_iff hp hp3 _).mp ?_, by simp [τ, mul_assoc]⟩
  rw [← cAct_mul, ← hk, cAct_mul, mul_inv_cancel, cAct_1]
private lemma strip_3p {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    {u : ℂ} (hu : u ∈ UHP) :
    ∃ (j : Fin 4) (w : ℂ) (γ : SL2), w ∈ UHP ∧ |w.re| ≤ 3 * (p : ℝ) ∧ sqrt 3 / 2 ≤ w.im ∧
      γ ∈ Gamma0 (3 * p) ∧ moebius γ u = moebius (cRep p j) w := by
  obtain ⟨g, hgfd⟩ := exists_smul_mem_fd ⟨u, hu⟩; set uH := g • (⟨u, hu⟩ : UpperHalfPlane)
  let u0 : ℂ := (uH : ℂ)
  have heq : u = moebius (g⁻¹) u0 := by
    have h1 : ((g⁻¹ • uH : UpperHalfPlane) : ℂ) = u := by simp [uH]
    rw [← h1, UpperHalfPlane.specialLinearGroup_apply]; simp [moebius, u0]
  have hre : |u0.re| ≤ 1 / 2 := hgfd.2
  have him : sqrt 3 / 2 ≤ u0.im := by
    have hns : (1 : ℝ) ≤ u0.re * u0.re + u0.im * u0.im := hgfd.1
    nlinarith [uH.2, abs_le.mp hre, sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), sqrt_nonneg 3]
  obtain ⟨j, γ, k, hγ, hmat⟩ := cusp_3p hp hp3 g⁻¹
  set m : ℤ := k % (3 * (p : ℤ)); set q : ℤ := k / (3 * (p : ℤ))
  have hkq : k = 3 * (p : ℤ) * q + m := (mul_ediv_add_emod k (3 * (p : ℤ))).symm
  have hbase : cRep p j * T ^ ((3 * p : ℕ) : ℤ) * (cRep p j)⁻¹ ∈
      Gamma0 (3 * p) := by
    have hl : ∀ t : ℕ, (3 * p : ℤ) ∣ -(t : ℤ) ^ 2 * ((3 * p : ℕ) : ℤ) :=
      fun t => ⟨-(t : ℤ) ^ 2, by push_cast; ring⟩
    have hlp : ∀ t : ℕ, lowerParabolic t * T ^ ((3 * p : ℕ) : ℤ) *
        (lowerParabolic t)⁻¹ ∈ Gamma0 (3 * p) := fun t => by
      rw [Gamma0_mem, zm_dvd]
      have he : (lowerParabolic t * T ^ ((3 * p : ℕ) : ℤ) * (lowerParabolic t)⁻¹ : SL2) 1 0 =
          -(t : ℤ) ^ 2 * ((3 * p : ℕ) : ℤ) := by
        rw [SL2_mul, SL2_mul, lPar_c, coe_T_zpow, SL2_coe_inv, lPar_c,
          adjugate_fin_two_of]; simp; ring
      exact he ▸ hl t
    fin_cases j
    · simpa [cRep] using (Gamma0 (3 * p)).zpow_mem
        (T_mem_G0 _) ((3 * p : ℕ) : ℤ)
    · change cRep p 1 * _ * (cRep p 1)⁻¹ ∈ _
      rw [show cRep p 1 * T ^ ((3 * p : ℕ) : ℤ) * (cRep p 1)⁻¹ = (lowerParabolic (3 * p))⁻¹ by
          simp [cRep, lowerParabolic, mul_inv_rev, zpow_neg, mul_assoc]]
      exact (Gamma0 (3 * p)).inv_mem (lowerPar_mem _)
    · exact hlp 3
    · exact hlp p
  have hP : cRep p j * T ^ (3 * (p : ℤ) * q) * (cRep p j)⁻¹ ∈
      Gamma0 (3 * p) := by
    have hc := (map_zpow (MulAut.conj (cRep p j)) (T ^ ((3 * p : ℕ) : ℤ)) q).symm
    simp only [MulAut.conj_apply, ← zpow_mul, Nat.cast_mul, Nat.cast_ofNat] at hc
    rw [← hc]; exact (Gamma0 (3 * p)).zpow_mem hbase q
  let γ1 := (γ * (cRep p j * T ^ (3 * (p : ℤ) * q) * (cRep p j)⁻¹))⁻¹; have hp2 := hp.two_le
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast emod_nonneg k (by positivity)
  have hm1 : (m : ℝ) ≤ 3 * (p : ℝ) - 1 := by
    exact_mod_cast Int.le_sub_one_of_lt (emod_lt_of_pos k (by positivity))
  refine ⟨j, u0 + (m : ℂ), γ1, by
    have hu0 : 0 < u0.im := uH.2; change 0 < (u0 + (m : ℂ)).im; simpa using hu0,
    abs_le.mpr ⟨by simp; linarith [(abs_le.mp hre).1], by simp; linarith [(abs_le.mp hre).2]⟩,
    by simpa using him, (Gamma0 (3 * p)).inv_mem ((Gamma0 (3 * p)).mul_mem hγ hP), ?_⟩
  have hrel : γ1 * g⁻¹ = cRep p j * T ^ m := by simp only [hmat, γ1, hkq, zpow_add]; group
  rw [heq, ← mb_mul _ _ uH.2, hrel, mb_mul _ _ uH.2, mb_Tz]
private lemma const_3p {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F UHP)
    (hinv : ∀ γ ∈ Gamma0 (3 * p), ∀ z ∈ UHP, F (moebius γ z) = F z)
    (c : Fin 4 → ℂ)
    (hlim : ∀ j : Fin 4, Tendsto (fun w => F (moebius (cRep p j) w))
      imTop (nhds (c j))) (z : ℂ) (hz : z ∈ UHP) :
    F z = c 0 := by
  have hseq : Tendsto (fun n : ℕ => ((n : ℂ) + 1) * I) atTop
      imTop := tendsto_comap_iff.mpr (by
    simpa [Function.comp_def] using tendsto_natCast_atTop_atTop.atTop_add (lim_const (x :=
      (1 : ℝ))))
  let P : ℂ → ℂ := fun w => ∏ j : Fin 4, (F w - c j)
  have hPd : DifferentiableOn ℂ P UHP := fun w hw =>
    DifferentiableWithinAt.fun_finsetProd fun j _ => (hF w hw).sub_const (c j)
  have hPl : ∀ j, Tendsto (fun w => P (moebius (cRep p j) w)) _ (nhds 0) := fun j => by
    have ht := tendsto_finsetProd (univ : Finset (Fin 4))
      fun i _ => (hlim j).sub_const (c i)
    rwa [prod_eq_zero (mem_univ j) (sub_self (c j))] at ht
  have hP0 : ∀ z0 ∈ UHP, P z0 = 0 := fun z0 hz0 => by_contra fun hne => by
    set ε := ‖P z0‖ / 2; have hε : 0 < ε := half_pos (norm_pos.mpr hne)
    have hB : ∀ j, ∃ B : ℝ, ∀ w : ℂ, B ≤ w.im → ‖P (moebius (cRep p j) w)‖ ≤ ε := fun j =>
      let ⟨B, hB⟩ := eventually_atTop.mp (eventually_comap.mp
        ((hPl j).eventually (ball_mem_nhds 0 hε)))
      ⟨B, fun w hw => (by simpa using hB w.im hw w rfl : ‖_‖ < ε).le⟩
    set B := max 1 ((univ.image fun j => (hB j).choose).max' (by simp))
    let K := Set.Icc (-(3 * (p : ℝ))) (3 * p) ×ℂ Set.Icc (sqrt 3 / 2) B
    have hKu : K ⊆ UHP := fun _ hw => lt_of_lt_of_le (by positivity) hw.2.1
    have hjm : ∀ j : Fin 4, ∃ wj ∈ K, ∀ w ∈ K,
        ‖P (moebius (cRep p j) w)‖ ≤ ‖P (moebius (cRep p j) wj)‖ := fun j =>
      (isCompact_Icc.reProdIm isCompact_Icc).exists_isMaxOn
        ⟨↑(sqrt 3 / 2) * I, ⟨by simp only [mul_re, ofReal_re, I_re, mul_zero,
                ofReal_im, I_im, mul_one, sub_self, neg_nonpos]; positivity,
           by simp only [mul_re, ofReal_re, I_re, mul_zero,
                ofReal_im, I_im, mul_one, sub_self]; positivity⟩, by simp,
          show (↑(sqrt 3 / 2) * I).im ≤ B by
            simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
            exact (show sqrt 3 / 2 ≤ 1 by
              nlinarith [sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]).trans (le_max_left _ _)⟩
        fun v hv => (ContinuousWithinAt.comp (hPd.continuousOn _ (mb_mem _ (hKu hv)))
          (mb_an _ (hKu hv)).continuousAt.continuousWithinAt
          (fun _ hx => mb_mem _ (hKu hx))).norm
    obtain ⟨j0, _, hj0⟩ := Finset.exists_max_image univ
      (fun j => ‖P (moebius (cRep p j) (hjm j).choose)‖) Finset.univ_nonempty
    set u0 := moebius (cRep p j0) (hjm j0).choose
    have hle : ∀ {u}, u ∈ UHP → ε < ‖P u‖ → ‖P u‖ ≤ ‖P u0‖ := fun {u} hu hgt => by
      obtain ⟨j, w, γ, _, hre, him, hγ, he⟩ := strip_3p hp hp3 hu
      have hPe : P u = P (moebius (cRep p j) w) := by simp only [P, ← hinv γ hγ u hu, he]
      have hwB : w.im ≤ B := le_of_not_gt fun hl => not_le_of_gt hgt (hPe ▸ (hB j).choose_spec w
        (((Finset.le_max' _ _ (mem_image_of_mem _ (mem_univ j))).trans
          (le_max_right _ _)).trans hl.le))
      exact (hPe ▸ (hjm j).choose_spec.2 w ⟨abs_le.mp hre, him, hwB⟩).trans (hj0 j (mem_univ j))
    have hPz : 0 < ‖P z0‖ := norm_pos.mpr hne
    have htop : ∀ u ∈ UHP, ‖P u‖ ≤ ‖P u0‖ := fun u hu =>
      (lt_or_ge ε ‖P u‖).elim (hle hu) fun h => h.trans (by
        have h0le : ‖P z0‖ ≤ ‖P u0‖ := hle hz0 (show ε < ‖P z0‖ by dsimp only [ε]; linarith)
        have heps : ε ≤ ‖P z0‖ := by dsimp only [ε]; linarith
        linarith)
    have hcP := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm pconn_uhp
      open_uhp hPd (mb_mem _ (hKu (hjm j0).choose_spec.1)) htop
    have hP0n : Tendsto (fun w => ‖P (moebius (cRep p 0) w)‖)
        imTop (nhds 0) := by simpa using (hPl 0).norm
    have h0 : ‖P u0‖ = 0 := lim_uniq (lim_const.congr fun n : ℕ =>
      congrArg norm (hcP (mb_mem (cRep p 0)
        (show 0 < (((n : ℂ) + 1) * I).im by
          simpa using (by positivity : (0 : ℝ) < (n : ℝ) + 1)))).symm) (hP0n.comp hseq)
    linarith [htop z0 hz0]
  have hFa : ∀ w ∈ UHP, AnalAt ℂ F w := fun w hw =>
    analAt_of_diff
      (ev_mono (open_uhp.mem_nhds hw) fun _ hv =>
        hF.differentiableAt (open_uhp.mem_nhds hv))
  obtain ⟨j0, _, hj0⟩ := prod_eq_zero_iff.mp (hP0 _ I_mem_uhp); replace hj0 := sub_eq_zero.mp hj0
  have hall : ∀ w ∈ UHP, F w = c j0 := fun w hw => by_contra fun hne => by
    have h1 := ((hFa _ I_mem_uhp).sub
      an_const).eventually_eq_zero_or_eventually_ne_zero.resolve_left
      fun hev => hne (sub_eq_zero.mp (AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (fun u hu => (hFa u hu).sub an_const) pconn_uhp I_mem_uhp hev hw))
    have h2 : ∀ᶠ u in nhdsWithin I {I}ᶜ, ∀ j, c j ≠ c j0 → F u ≠ c j :=
      eventually_all.mpr fun j => if h : c j = c j0 then ev_all fun _ h' => (h' h).elim
                else ev_mono (nhdsW_le
          ((hFa _ I_mem_uhp).continuousAt.eventually_ne (hj0 ▸ Ne.symm h)))
          fun _ hu _ => hu
    have hu0 : ∀ᶠ u in nhdsWithin I {I}ᶜ, u ∈ UHP := nhdsW_le (open_uhp.mem_nhds I_mem_uhp)
    obtain ⟨u, hu, u1, u2⟩ := (hu0.and (h1.and h2)).exists
    obtain ⟨j, _, hj⟩ := prod_eq_zero_iff.mp (hP0 u hu)
    exact (eq_or_ne (c j) (c j0)).elim (fun e => u1 (by simpa [e] using hj))
      fun ne => u2 j ne (sub_eq_zero.mp hj)
  exact (hall z hz).trans (lim_uniq (lim_const.congr fun n : ℕ =>
      (hall _ (show 0 < (((n : ℂ) + 1) * I).im by
        simpa using (by positivity : (0 : ℝ) < (n : ℝ) + 1))).symm)
    ((by simpa [cRep, mb_1] using hlim 0 : Tendsto F _ _).comp hseq))
private noncomputable def eulP (q : ℂ) : ℂ :=
  ∏' n : ℕ, (1 - q ^ (n + 1))
private lemma eta_eul {r : ℕ} (hr : 0 < r) {z : ℂ} (hz : z ∈ UHP) :
    let q := exp (2 * (pi : ℂ) * I * z)
    eta ((r : ℂ) * z) = qParam 24 ((r : ℂ) * z) * eulP (q ^ r) := by
  intro q; unfold eta eulP; congr 1; refine tprod_congr fun n => congrArg (1 - ·) ?_
  have _ := hr; have _ := hz; rw [eta_q_eq_cexp, ← exp_nat_mul, ← exp_nat_mul]
  congr 1; push_cast; ring
private lemma eul_mod4 {q : ℂ} (hq : ‖q‖ ≤ 1 / 2) :
    ‖eulP q - (1 - q - q ^ 2 + q ^ 5)‖ ≤ 64 * ‖q‖ ^ 4 := by
  have hmp := multipliable_one_sub_pow (show ‖q‖ < 1 by linarith)
  have hq4 : ‖q‖ ^ 4 ≤ 1 / 16 := (pow_le_pow_left₀ (norm_nonneg q) hq 4).trans (by norm_num)
  have hpart : ∀ N : ℕ, ‖(∏ m ∈ range N, (1 - q ^ (m + 4))) - 1‖ ≤
      4 * ‖q‖ ^ 4 * (1 - (1 / 2 : ℝ) ^ N) := fun N => by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [prod_range_succ]; set P := ∏ m ∈ range N, (1 - q ^ (m + 4))
      have hP : ‖P‖ ≤ 2 := by
        have h1 : ‖P‖ - 1 ≤ ‖P - 1‖ := by simpa using norm_sub_norm_le P 1
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) N, pow_nonneg (norm_nonneg q) 4]
      have hqm : ‖q ^ (N + 4)‖ ≤ ‖q‖ ^ 4 * (1 / 2 : ℝ) ^ N := by
        rw [norm_pow, pow_add, mul_comm]
        exact mul_le_L (pow_le_pow_left₀ (norm_nonneg q) hq N) (by positivity)
      rw [show P * (1 - q ^ (N + 4)) - 1 = P - 1 - P * q ^ (N + 4) by ring, pow_succ]
      have hst : ‖P - 1 - P * q ^ (N + 4)‖ ≤
          4 * ‖q‖ ^ 4 * (1 - (1 / 2 : ℝ) ^ N) + 2 * (‖q‖ ^ 4 * (1 / 2 : ℝ) ^ N) :=
        (norm_sub_le (P - 1) (P * q ^ (N + 4))).trans (by
          rw [norm_mul]; exact add_le_add ih (mul_le_mul hP hqm (norm_nonneg _) (by norm_num)))
      exact hst.trans_eq (by ring)
  set A := (1 - q) * (1 - q ^ 2) * (1 - q ^ 3)
  have hf : ∀ k : ℕ, ‖1 - q ^ k‖ ≤ 2 := fun k => (norm_sub_le _ _).trans (by
    rw [norm_one, norm_pow]; have : ‖q‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg q) (by linarith)
    linarith)
  have hA : ‖A‖ ≤ 8 := by
    dsimp [A]; rw [norm_mul, norm_mul]
    exact (mul_le_mul (mul_le_mul (by simpa using hf 1) (hf 2) (by positivity) (by norm_num))
      (hf 3) (by positivity) (by norm_num)).trans (by norm_num)
  have hEA : ‖eulP q - A‖ ≤ 32 * ‖q‖ ^ 4 := le_of_tendsto
      (((hmp.hasProd.tendsto_prod_nat.comp (Filter.tendsto_add_atTop_nat 3)).sub_const A).norm)
      (ev_all fun N => by
        have hsp : (∏ n ∈ range (N + 3), (1 - q ^ (n + 1))) - A =
            A * ((∏ m ∈ range N, (1 - q ^ (m + 4))) - 1) := by
          rw [add_comm N 3, Finset.prod_range_add]
          simp only [prod_range_succ, prod_range_zero, one_mul, A,
            show ∀ x : ℕ, 3 + x + 1 = x + 4 by omega]; ring
        dsimp only [comp_apply]; rw [hsp, norm_mul]
        have hp : ‖(∏ m ∈ range N, (1 - q ^ (m + 4))) - 1‖ ≤ 4 * ‖q‖ ^ 4 := (hpart N).trans (by
            nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) N, pow_nonneg (norm_nonneg q) 4])
        exact (mul_le_mul hA hp (norm_nonneg _) (by norm_num)).trans (by linarith))
  have hrem : ‖A - (1 - q - q ^ 2 + q ^ 5)‖ ≤ 2 * ‖q‖ ^ 4 := by
    rw [show A - (1 - q - q ^ 2 + q ^ 5) = (1 - q ^ 2) * q ^ 4 by dsimp [A]; ring,
      norm_mul, norm_pow]; exact mul_le_R (hf 2) (by positivity)
  have hnn : 0 ≤ ‖q‖ ^ 4 := by positivity
  linarith [norm_sub_le_norm_sub_add_norm_sub (eulP q) A (1 - q - q ^ 2 + q ^ 5)]
private lemma eul_lim : Tendsto eulP (nhds 0) (nhds 1) :=
  tendsto_nhds.mpr fun ε hε => ev_nhds_iff.mpr
    ⟨min (1 / 2) (ε / 70), by positivity, fun {q} hq => by
      rw [dist_zero_right] at hq; rw [d_norm]
      have h1 : ‖q‖ ≤ 1 / 2 := (hq.trans_le (min_le_left _ _)).le
      have hp : ∀ k : ℕ, 1 ≤ k → ‖q‖ ^ k ≤ ‖q‖ := fun k hk => by
        simpa using pow_le_pow_of_le_one (norm_nonneg q) (by linarith) hk
      have hbd := (eul_mod4 h1).trans (mul_le_L (hp 4 (by omega)) (by norm_num))
      rw [show eulP q - 1 = eulP q - (1 - q - q ^ 2 + q ^ 5) - q - q ^ 2 + q ^ 5 by ring]
      linarith [norm_add_le (eulP q - (1 - q - q ^ 2 + q ^ 5) - q - q ^ 2) (q ^ 5),
        norm_sub_le (eulP q - (1 - q - q ^ 2 + q ^ 5) - q) (q ^ 2),
        norm_sub_le (eulP q - (1 - q - q ^ 2 + q ^ 5)) q,
        hp 2 (by omega), hp 5 (by omega), norm_pow q 2, norm_pow q 5,
        hq.trans_le (min_le_right _ _)]⟩
private lemma q_lim_zero : Tendsto (fun z : ℂ => exp (2 * (pi : ℂ) * I * z)) imTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hnorm : (fun z : ℂ => ‖exp (2 * (pi : ℂ) * I * z)‖) =
      fun z : ℂ => Real.exp (-2 * pi * z.im) := by
    ext z; rw [norm_exp]; congr 1; simp
  rw [hnorm]
  have h1 : Tendsto (fun y : ℝ => Real.exp (-2 * pi * y)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      ((Filter.tendsto_neg_atTop_atBot.comp
        (Tendsto.const_mul_atTop (mul_pos two_pos pi_pos) tendsto_id)).congr
        fun y => by dsimp; ring)
  exact h1.comp Filter.tendsto_comap
private lemma BC21_q {z : ℂ} (hz : z ∈ UHP) :
    let q := exp (2 * (pi : ℂ) * I * z)
    q ≠ 0 ∧ etaQuotB21 z = q⁻¹ * (eulP q * eulP (q ^ 3) / (eulP (q ^ 7) * eulP (q ^ 21))) ∧
    etaQuotC21 z = q⁻¹ * (eulP (q ^ 3) * eulP (q ^ 7) / (eulP q * eulP (q ^ 21))) ^ 2 := by
  intro q; have hq0 : q ≠ 0 := exp_ne_zero _; have e1 := eta_eul (r := 1) (by omega) hz
  have e3 := eta_eul (r := 3) (by omega) hz; have e7 := eta_eul (r := 7) (by omega) hz
  have e21 := eta_eul (r := 21) (by omega) hz
  simp only [Nat.cast_one, one_mul, pow_one, Nat.cast_ofNat] at e1 e3 e7 e21
  have hqB : qParam 24 z * qParam 24 (3 * z) / (qParam 24 (7 * z) * qParam 24 (21 * z)) = q⁻¹ := by
    simp only [qParam, q, ← exp_add, ← exp_sub, ← exp_neg, ofReal_ofNat]; congr 1; ring
  have hqC : (qParam 24 (3 * z) * qParam 24 (7 * z) /
      (qParam 24 z * qParam 24 (21 * z))) ^ 2 = q⁻¹ := by
    simp only [qParam, q, ← exp_add, ← exp_sub, ← exp_nat_mul, ← exp_neg, ofReal_ofNat]
    congr 1; push_cast; ring
  refine ⟨hq0, ?_, ?_⟩
  · unfold etaQuotB21; rw [e1, e3, e7, e21, ← hqB]; ring
  · unfold etaQuotC21; rw [e1, e3, e7, e21, ← hqC]; ring
private lemma c21_rep {w : ℂ} (hw : w ∈ UHP) :
    (etaQuotB21 (moebius (cRep 7 1) w) = 7 / etaQuotB21 (w / 21) ∧
      etaQuotC21 (moebius (cRep 7 1) w) = etaQuotC21 (w / 21)) ∧
    (etaQuotB21 (moebius (cRep 7 2) w) = 7 / etaQuotB21 ((w - 2) / 7) ∧
      etaQuotC21 (moebius (cRep 7 2) w) = 1 / etaQuotC21 ((w - 2) / 7)) ∧
    (etaQuotB21 (moebius (cRep 7 3) w) = etaQuotB21 ((w - 2) / 3) ∧
      etaQuotC21 (moebius (cRep 7 3) w) = 1 / etaQuotC21 ((w - 2) / 3)) := by
  have hw' : 0 < w.im := hw
  have hP : ∀ n : ℕ, moebius (lowerParabolic n) w = w / ((n : ℂ) * w + 1) ∧
      (n : ℂ) * w + 1 ≠ 0 := fun n => by
    have hc := lPar_c n
    refine ⟨by dsimp [moebius]; rw [mat_at hc 0 0, mat_at hc 0 1,
      mat_at hc 1 0, mat_at hc 1 1]; simp, fun h => ?_⟩
    rcases eq_or_ne n 0 with rfl | hn; · simp at h
    have := congrArg Complex.im h; simp [hn] at this; linarith
  have hu1 : w / 21 ∈ UHP := by change 0 < (w / 21).im; simp [hw']
  have hu2 : (w - 2) / 7 ∈ UHP := by change 0 < ((w - 2) / 7).im; simp [hw']
  have hu3 : (w - 2) / 3 ∈ UHP := by change 0 < ((w - 2) / 3).im; simp [hw']
  have he1 : moebius (cRep 7 1) w = -1 / (21 * (w / 21)) := by
    rw [show cRep 7 1 = S from rfl, moeb_S, mul_dcan w (by norm_num : (21 : ℂ) ≠ 0)]
  refine ⟨by simpa only [he1] using (al_21 hu1).1,
    by have he : moebius (cRep 7 2) w = (7 * ((w - 2) / 7) + 2) / (21 * ((w - 2) / 7) + 7) := by
         change moebius (lowerParabolic 3) w = _; rw [(hP 3).1]; push_cast
         have hd3 : (3 : ℂ) * w + 1 ≠ 0 := by simpa using (hP 3).2
         rw [div_eq_div_iff hd3 (fun e => hd3 (by linear_combination e))]; ring
       simpa only [he] using (al_21 hu2).2.2, ?_⟩
  let γ0 : SL2 := ⟨!![-11, -3; -84, -23], by norm_num⟩
  have hγ0 : γ0 ∈ Gamma0 21 := (zm_dvd (-84) 21).mpr ⟨-4, by norm_num⟩
  set u := (w - 2) / 3; set v := (-6 * u - 1) / (21 * u + 3)
  have hdu : (21 : ℂ) * u + 3 ≠ 0 := fun h => by
    have := congrArg Complex.im h; simp [u] at this; linarith
  have hv : v ∈ UHP := by
    rw [show v = moebius ⟨!![-2, -1; 7, 3], by norm_num⟩ (3 * u) by
      dsimp [v, moebius]; push_cast; congr 1 <;> ring]
    exact mb_mem _ (eta_r_mem 3 (by omega) hu3)
  have hdv : (-84 : ℂ) * v - 23 ≠ 0 := fun h => (hP 7).2 (by
    have h1 : (-84 : ℂ) * (-6 * u - 1) - 23 * (21 * u + 3) = 0 := by
      dsimp only [v] at h; rw [← mul_div_assoc, sub_eq_zero, div_eq_iff hdu] at h
      linear_combination h
    dsimp only [u] at h1; push_cast; linear_combination h1)
  have heq : moebius (cRep 7 3) w = moebius γ0 v := by
    change moebius (lowerParabolic 7) w = _; rw [(hP 7).1]
    dsimp [moebius, γ0]; push_cast; rw [sub_eq_add_neg] at hdv
    have hd7 : (7 : ℂ) * w + 1 ≠ 0 := by simpa using (hP 7).2
    rw [div_eq_div_iff hd7 hdv]
    have h1 : ((-11 : ℂ) * v + -3) * (21 * u + 3) = w := by
      dsimp only [v]; rw [add_mul, mul_assoc, div_mcan _ hdu]; dsimp only [u]; ring
    have h2 : ((-84 : ℂ) * v + -23) * (21 * u + 3) = 7 * w + 1 := by
      dsimp only [v]; rw [add_mul, mul_assoc, div_mcan _ hdu]; dsimp only [u]; ring
    exact mul_right_cancel₀ hdu (by linear_combination w * h2 - (7 * w + 1) * h1)
  rw [heq, inv21.1 γ0 hγ0 v hv, inv21.2 γ0 hγ0 v hv]; exact (al_21 hu3).2.1
private lemma prime_7 : Nat.Prime 7 :=
  Nat.prime_def_lt'.mpr ⟨by omega, fun m _ _ _ => by
    rcases m with _ | _ | _ | _ | _ | _ | _ | _ <;> omega⟩
private lemma ev_imTop {α : Type*} {f g : ℂ → α} (h : ∀ w : ℂ, 0 < w.im → f w = g w) :
    f =ᶠ[imTop] g :=
  eventually_comap.mpr (eventually_atTop.mpr ⟨1, fun _ _ w hw => h w (by linarith)⟩)
private lemma BC21_ok :
    let q : ℂ → ℂ := fun w => exp (2 * (pi : ℂ) * I * w)
    (∀ w ∈ UHP, AnalAt ℂ etaQuotB21 w ∧ AnalAt ℂ etaQuotC21 w ∧
      etaQuotB21 w ≠ 0 ∧ etaQuotC21 w ≠ 0) ∧
    Tendsto (fun w => q w * etaQuotB21 w) imTop (nhds 1) ∧
    Tendsto (fun w => q w * etaQuotC21 w) imTop (nhds 1) ∧
    Tendsto (fun w => (etaQuotB21 w)⁻¹) imTop (nhds 0) ∧
    Tendsto (fun w => (etaQuotC21 w)⁻¹) imTop (nhds 0) := by
  intro q
  have he : ∀ k : ℕ, 0 < k → Tendsto (fun w => eulP (q w ^ k)) imTop (nhds 1) :=
    fun k hk => eul_lim.comp (by simpa [q, zero_pow hk.ne'] using q_lim_zero.pow k)
  have h1 : Tendsto (fun w => eulP (q w))
      imTop (nhds 1) := by simpa using he 1 zero_lt_one
  have hqB : Tendsto (fun w => q w * etaQuotB21 w)
      imTop (nhds 1) := by
    refine Tendsto.congr' (ev_imTop fun w hw => by
      obtain ⟨n, d, _⟩ := BC21_q hw
      rw [d, mul_ican n]).symm ?_
    simpa only [Pi.div_def, mul_one, div_one] using (h1.mul (he 3 (by omega))).div
      ((he 7 (by omega)).mul (he 21 (by omega))) (by norm_num)
  have hqC : Tendsto (fun w => q w * etaQuotC21 w)
      imTop (nhds 1) := by
    refine Tendsto.congr' (ev_imTop fun w hw => by
      obtain ⟨n, _, d⟩ := BC21_q hw
      rw [d, mul_ican n]).symm ?_
    simpa only [Pi.div_def, mul_one, div_one, one_pow] using
      (((he 3 (by omega)).mul (he 7 (by omega))).div
        (h1.mul (he 21 (by omega))) (by norm_num)).pow 2
  have hinv : ∀ {F : ℂ → ℂ}, Tendsto (fun w => q w * F w) imTop (nhds 1) →
      Tendsto (fun w => (F w)⁻¹) imTop (nhds 0) :=
    fun {F} hF => by
      have h0 : Tendsto (fun w => q w / (q w * F w))
          imTop (nhds 0) := by
        simpa only [Pi.div_def, zero_div] using
          (q_lim_zero : Tendsto q _ _).div hF one_ne_zero
      exact h0.congr fun w => by rw [div_mul_eq_div_div, div_self (exp_ne_zero _), one_div]
  refine ⟨fun w hw => ?_, hqB, hqC, hinv hqB, hinv hqC⟩
  have e1 : AnalAt ℂ eta w := by simpa using eta_r_an 1 zero_lt_one hw
  have n1 := eta_ne_zero hw; have n3 := eta_r_ne 3 (by omega) hw
  have n7 := eta_r_ne 7 (by omega) hw; have n21 := eta_r_ne 21 (by omega) hw
  exact ⟨(e1.mul (eta_r_an 3 (by omega) hw)).div
      ((eta_r_an 7 (by omega) hw).mul (eta_r_an 21 (by omega) hw))
      (mul_ne_zero n7 n21),
    (((eta_r_an 3 (by omega) hw).mul (eta_r_an 7 (by omega) hw)).div
      (e1.mul (eta_r_an 21 (by omega) hw)) (mul_ne_zero n1 n21)).pow 2,
    div_ne_zero (mul_ne_zero n1 n3) (mul_ne_zero n7 n21),
    pow_ne_zero 2 (div_ne_zero (mul_ne_zero n3 n7) (mul_ne_zero n1 n21))⟩

/-- Cubic `(B, C)`-relation and `Y² + X Y = X³ - 4 X - 1` on `X₀(21)`. -/
theorem weierstrass_equation_21 {z : ℂ} (hz : z ∈ upperHalfPlane) :
    etaQuotB21 z ^ 2 * etaQuotC21 z - etaQuotB21 z * etaQuotC21 z ^ 2 +
        3 * etaQuotB21 z * etaQuotC21 z - etaQuotB21 z + 7 * etaQuotC21 z = 0 ∧
      weierstrassY21 z ^ 2 + weierstrassX21 z * weierstrassY21 z =
        weierstrassX21 z ^ 3 - 4 * weierstrassX21 z - 1 := by
  let R (w : ℂ) := etaQuotB21 w ^ 2 * etaQuotC21 w - etaQuotB21 w * etaQuotC21 w ^ 2 +
    3 * etaQuotB21 w * etaQuotC21 w - etaQuotB21 w + 7 * etaQuotC21 w
  let qf (w : ℂ) := exp (2 * (pi : ℂ) * I * w); obtain ⟨hBC, _, _, hBi, hCi⟩ := BC21_ok
  have hRd : DifferentiableOn ℂ R UHP := fun w hw => by
    have b := (hBC w hw).1.differentiableAt.differentiableWithinAt (s := UHP)
    have c := (hBC w hw).2.1.differentiableAt.differentiableWithinAt (s := UHP)
    exact (((((b.pow 2).mul c).sub (b.mul (c.pow 2))).add ((b.const_mul 3).mul c)).sub b).add
      (c.const_mul 7)
  have hR0 : Tendsto R imTop (nhds 0) := by
    let App (f g : ℂ → ℂ) := ∃ M ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ),
      ∀ q : ℂ, ‖q‖ ≤ 1 / 4 → ‖g q‖ ≤ M ∧ ‖f q - g q‖ ≤ C * ‖q‖ ^ 4
    have hmul : ∀ {f1 g1 f2 g2}, App f1 g1 → App f2 g2 →
        App (fun q => f1 q * f2 q) (fun q => g1 q * g2 q) := by
      rintro f1 g1 f2 g2 ⟨M1, hM1, C1, hC1, h1⟩ ⟨M2, hM2, C2, hC2, h2⟩
      refine ⟨M1 * M2, by positivity, M1 * C2 + M2 * C1 + C1 * C2, by positivity, fun q hq => ?_⟩
      obtain ⟨b1, d1⟩ := h1 q hq; obtain ⟨b2, d2⟩ := h2 q hq
      refine ⟨(norm_mul _ _).trans_le (mul_le_mul b1 b2 (norm_nonneg _) hM1), ?_⟩
      rw [show f1 q * f2 q - g1 q * g2 q =
        g1 q * (f2 q - g2 q) + (f1 q - g1 q) * g2 q + (f1 q - g1 q) * (f2 q - g2 q) by ring]
      have t3 : ‖(f1 q - g1 q) * (f2 q - g2 q)‖ ≤ C1 * C2 * ‖q‖ ^ 4 := by
        rw [norm_mul]; refine (mul_le_mul d1 d2 (norm_nonneg _) (by positivity)).trans ?_
        rw [show C1 * ‖q‖ ^ 4 * (C2 * ‖q‖ ^ 4) = C1 * C2 * ‖q‖ ^ 4 * ‖q‖ ^ 4 by ring]
        exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg q) (by linarith))
      linarith [norm_add_le (g1 q * (f2 q - g2 q) + (f1 q - g1 q) * g2 q)
          ((f1 q - g1 q) * (f2 q - g2 q)),
        norm_add_le (g1 q * (f2 q - g2 q)) ((f1 q - g1 q) * g2 q),
        (norm_mul _ _).trans_le (mul_le_mul b1 d2 (norm_nonneg _) hM1),
        (norm_mul _ _).trans_le (mul_le_mul d1 b2 (norm_nonneg _) (by positivity))]
    have hpm : ∀ {f1 g1 f2 g2}, App f1 g1 → App f2 g2 →
        App (fun q => f1 q + f2 q) (fun q => g1 q + g2 q) ∧
        App (fun q => f1 q - f2 q) (fun q => g1 q - g2 q) := by
      rintro f1 g1 f2 g2 ⟨M1, hM1, C1, hC1, h1⟩ ⟨M2, hM2, C2, hC2, h2⟩
      exact ⟨⟨M1 + M2, by positivity, C1 + C2, by positivity, fun q hq =>
        ⟨(norm_add_le _ _).trans (add_le_add (h1 q hq).1 (h2 q hq).1), by
          rw [add_sub_add_comm]
          linarith [norm_add_le (f1 q - g1 q) (f2 q - g2 q), (h1 q hq).2, (h2 q hq).2]⟩⟩,
        ⟨M1 + M2, by positivity, C1 + C2, by positivity, fun q hq =>
        ⟨(norm_sub_le _ _).trans (add_le_add (h1 q hq).1 (h2 q hq).1), by
          rw [sub_sub_sub_comm]
          linarith [norm_sub_le (f1 q - g1 q) (f2 q - g2 q), (h1 q hq).2, (h2 q hq).2]⟩⟩⟩
    have hpw : ∀ {q : ℂ}, ‖q‖ ≤ 1 / 4 → ∀ {a b : ℕ}, a ≤ b → ‖q‖ ^ b ≤ ‖q‖ ^ a :=
      fun hq => pow_le_pow_of_le_one (norm_nonneg _) (by linarith)
    have hek : ∀ k ≥ 1, ∀ {q : ℂ}, ‖q‖ ≤ 1 / 4 →
        ‖eulP (q ^ k) - (1 - q ^ k - q ^ (2 * k))‖ ≤ 65 * ‖q‖ ^ 4 := fun k hk {q} hq => by
      have hbd := eul_mod4 (q := q ^ k) (by rw [norm_pow]; linarith [hpw hq hk, pow_one ‖q‖])
      rw [norm_pow, ← pow_mul ‖q‖, mul_comm k 4] at hbd
      rw [show eulP (q ^ k) - (1 - q ^ k - q ^ (2 * k)) =
        (eulP (q ^ k) - (1 - q ^ k - (q ^ k) ^ 2 + (q ^ k) ^ 5)) + q ^ (5 * k) by
        simp only [← pow_mul, mul_comm k]; ring]
      linarith [norm_add_le (eulP (q ^ k) - (1 - q ^ k - (q ^ k) ^ 2 + (q ^ k) ^ 5))
        (q ^ (5 * k)), norm_pow q (5 * k), hpw hq (a := 4) (b := 5 * k) (by omega),
        mul_le_L (hpw hq (a := 4) (b := 4 * k) (by omega)) (by norm_num : (0 : ℝ) ≤ 64)]
    have ha1 : App eulP (fun q => 1 - q - q ^ 2) := ⟨3, by norm_num, 65, by norm_num, fun q hq =>
      ⟨by linarith [norm_sub_le (1 - q) (q ^ 2), norm_sub_le (1 : ℂ) q, norm_one (α := ℂ),
          show ‖q ^ 2‖ ≤ 1 by rw [norm_pow]; nlinarith [norm_nonneg q]], by
            simpa using hek 1 le_rfl hq⟩⟩
    have ha3 : App (fun q => eulP (q ^ 3)) (fun q => 1 - q ^ 3) :=
      ⟨2, by norm_num, 66, by norm_num, fun q hq =>
        ⟨by linarith [norm_sub_le (1 : ℂ) (q ^ 3), norm_one (α := ℂ),
            show ‖q ^ 3‖ ≤ 1 by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) (by linarith)], by
          rw [show eulP (q ^ 3) - (1 - q ^ 3) =
            (eulP (q ^ 3) - (1 - q ^ 3 - q ^ 6)) - q ^ 6 by ring]
          linarith [hek 3 (by omega) hq, norm_pow q 6, hpw hq (a := 4) (b := 6) (by omega),
            norm_sub_le (eulP (q ^ 3) - (1 - q ^ 3 - q ^ 6)) (q ^ 6)]⟩⟩
    have har : ∀ k ≥ 4, App (fun q => eulP (q ^ k)) (fun _ => 1) := fun k hk =>
      ⟨1, by norm_num, 67, by norm_num, fun q hq => ⟨by simp, by
        rw [show eulP (q ^ k) - 1 =
          (eulP (q ^ k) - (1 - q ^ k - q ^ (2 * k))) - q ^ k - q ^ (2 * k) by ring]
        linarith [hek k (by omega) hq, norm_pow q k, norm_pow q (2 * k), hpw hq hk,
          hpw hq (a := 4) (b := 2 * k) (by omega),
          norm_sub_le (eulP (q ^ k) - (1 - q ^ k - q ^ (2 * k)) - q ^ k) (q ^ (2 * k)),
          norm_sub_le (eulP (q ^ k) - (1 - q ^ k - q ^ (2 * k))) (q ^ k)]⟩⟩
    have hbn := hmul ha1 ha3; have hbd := hmul (har 7 (by omega)) (har 21 (by omega))
    have hcn := hmul (hmul ha3 (har 7 (by omega))) (hmul ha3 (har 7 (by omega)))
    have hcd := hmul (hmul ha1 (har 21 (by omega))) (hmul ha1 (har 21 (by omega)))
    have hex : ∀ (g : ℂ → ℂ) (M : ℝ), 0 ≤ M → (∀ q, ‖q‖ ≤ 1 / 4 → ‖g q‖ ≤ M) → App g g :=
      fun g M hM hg => ⟨M, hM, 0, le_rfl, fun q hq => ⟨hg q hq, by simp⟩⟩
    obtain ⟨_, _, C, hC, hN⟩ := (hpm ((hpm ((hpm ((hpm
      (hmul (hmul (hmul hbn hbn) hcn) hcd) (hmul (hmul hbn hbd) (hmul hcn hcn))).2)
      (hmul (hex (3 * ·) 3 (by norm_num) fun q hq => by rw [norm_mul, norm_ofNat]; linarith)
        (hmul (hmul hbn hbd) (hmul hcn hcd)))).1)
      (hmul (hex (· ^ 2) 1 (by norm_num) fun q hq => by rw [norm_pow]; nlinarith [norm_nonneg q])
        (hmul (hmul hbn hbd) (hmul hcd hcd)))).2)
      (hmul (hex (fun q => 7 * q ^ 2) 7 (by norm_num) fun q hq => by
          rw [norm_mul, norm_ofNat, norm_pow]; nlinarith [norm_nonneg q])
        (hmul (hmul hbd hbd) (hmul hcn hcd)))).1
    let P16 (q : ℂ) := -3 * q + 2 * q ^ 2 + q ^ 3 + 2 * q ^ 4 + 20 * q ^ 5 - 2 * q ^ 6 -
      27 * q ^ 7 - 33 * q ^ 8 + 16 * q ^ 9 + 40 * q ^ 10 + 9 * q ^ 11 - 19 * q ^ 12 -
      13 * q ^ 13 + 2 * q ^ 14 + 4 * q ^ 15 + q ^ 16
    obtain ⟨M0, hM0⟩ := (isCompact_closedBall (0 : ℂ) (1 / 4)).exists_bound_of_continuousOn
      (show Continuous P16 by fun_prop).continuousOn
    set K := C + max M0 0
    have hlo : ∀ k > 0, ∀ᶠ w in imTop, (1 / 2 : ℝ) ≤ ‖eulP (qf w ^ k)‖ := fun k hk =>
      ((eul_lim.comp (by simpa [qf, zero_pow hk.ne'] using q_lim_zero.pow k)).eventually
        (ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 2))).mono fun w hw => by
          have h1 : ‖eulP (qf w ^ k) - 1‖ < 1 / 2 := by simpa [d_norm] using hw
          have h2 := norm_sub_norm_le (1 : ℂ) (eulP (qf w ^ k))
          rw [norm_one, norm_sub_rev] at h2; linarith
    refine squeeze_zero_norm' ?_ (by simpa using q_lim_zero.norm.const_mul (4096 * K))
    filter_upwards [q_lim_zero.norm.eventually (by
        rw [norm_zero]; exact ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 4)),
      hlo 1 zero_lt_one, hlo 7 (by omega), hlo 21 (by omega),
      eventually_comap.mpr (eventually_atTop.mpr
        ⟨1, fun _ _ w hw => show 0 < w.im by linarith⟩)] with w hqw he1 he7 he21 hwu
    set q := qf w
    have hqle : ‖q‖ ≤ 1 / 4 := (by
      simpa [q, qf, dist_eq, abs_of_nonneg (norm_nonneg _)] using hqw : _ < _).le
    obtain ⟨hqn, hBd, hCd⟩ := BC21_q hwu; simp only [pow_one] at he1
    set bd := eulP (q ^ 7) * eulP (q ^ 21)
    set cd := eulP q * eulP (q ^ 21) * (eulP q * eulP (q ^ 21))
    have hbd_l : (1 / 4 : ℝ) ≤ ‖bd‖ := by rw [norm_mul]; nlinarith
    have hcd_l : (1 / 16 : ℝ) ≤ ‖cd‖ := by
      rw [norm_mul, norm_mul]
      nlinarith [show (1 / 4 : ℝ) ≤ ‖eulP q‖ * ‖eulP (q ^ 21)‖ by nlinarith]
    have hbd_n : bd ≠ 0 := norm_pos.mp (by linarith)
    have hcd_n : cd ≠ 0 := norm_pos.mp (by linarith); set bn := eulP q * eulP (q ^ 3)
    set cn := eulP (q ^ 3) * eulP (q ^ 7) * (eulP (q ^ 3) * eulP (q ^ 7))
    have hB1 : q * bd * etaQuotB21 w = bn := by
      rw [hBd]; change q * bd * (q⁻¹ * (bn / bd)) = bn
      rw [mul_comm q bd, mul_assoc, mul_ican hqn, mul_dcan _ hbd_n]
    have hC1 : q * cd * etaQuotC21 w = cn := by
      rw [hCd, div_pow, sq, sq]; change q * cd * (q⁻¹ * (cn / cd)) = cn
      rw [mul_comm q cd, mul_assoc, mul_ican hqn, mul_dcan _ hcd_n]
    set lhs := bn * bn * cn * cd - bn * bd * (cn * cn) + 3 * q * (bn * bd * (cn * cd)) -
      q ^ 2 * (bn * bd * (cd * cd)) + 7 * q ^ 2 * (bd * bd * (cn * cd))
    have heq : q ^ 3 * (bd * bd * (cd * cd)) * R w = lhs := by
      dsimp only [R, lhs]
      linear_combination q * cd * cd * etaQuotC21 w * (q * bd * etaQuotB21 w + bn) * hB1 +
        bn * bn * cd * hC1 - q ^ 2 * bd * cd * cd * etaQuotC21 w ^ 2 * hB1 -
        bn * bd * (q * cd * etaQuotC21 w + cn) * hC1 +
        3 * q * bd * cd * (q * cd * etaQuotC21 w * hB1 + bn * hC1) -
        q ^ 2 * bd * cd * cd * hB1 + 7 * q ^ 2 * bd * bd * cd * hC1
    set a := 1 - q - q ^ 2; set b := 1 - q ^ 3
    have hr : ‖lhs - q ^ 4 * P16 q‖ ≤ C * ‖q‖ ^ 4 := by
      rw [← show (a * b) * (a * b) * (b * b) * (a * a) - (a * b) * ((b * b) * (b * b)) +
        3 * q * ((a * b) * ((b * b) * (a * a))) - q ^ 2 * ((a * b) * ((a * a) * (a * a))) +
        7 * q ^ 2 * ((b * b) * (a * a)) = q ^ 4 * P16 q by dsimp only [a, b, P16]; ring]
      simpa only [mul_one, one_mul] using (hN q hqle).2
    have hgp : ‖q ^ 4 * P16 q‖ ≤ max M0 0 * ‖q‖ ^ 4 := by
      rw [norm_mul, norm_pow, mul_comm]
      exact mul_le_R ((hM0 q (by simpa using hqle)).trans (le_max_left _ _)) (by positivity)
    have hnum : ‖q‖ ^ 3 * (‖bd * bd * (cd * cd)‖ * ‖R w‖) ≤ K * ‖q‖ ^ 4 := by
      rw [← mul_assoc, ← norm_pow, ← norm_mul, ← norm_mul, heq]
      linarith [norm_sub_norm_le lhs (q ^ 4 * P16 q)]
    have hden : (1 / 4096 : ℝ) ≤ ‖bd * bd * (cd * cd)‖ := by
      simp only [norm_mul]
      nlinarith [mul_self_nonneg (‖bd‖ - 1 / 4), mul_self_nonneg (‖cd‖ - 1 / 16)]
    have h1 : ‖q‖ ^ 3 * (‖R w‖ / 4096) ≤ ‖q‖ ^ 3 * (K * ‖q‖) := (mul_le_L
        (by calc ‖R w‖ / 4096 = (1 / 4096) * ‖R w‖ := by ring
              _ ≤ ‖bd * bd * (cd * cd)‖ * ‖R w‖ := mul_le_R hden (norm_nonneg _))
        (by positivity)).trans (by
          rw [show K * ‖q‖ ^ 4 = ‖q‖ ^ 3 * (K * ‖q‖) by ring] at hnum; exact hnum)
    linarith [le_of_mul_le_mul_left h1 (pow_pos (norm_pos.mpr hqn) 3)]
  have hRa : ∀ {b c : ℂ}, b ≠ 0 → c ≠ 0 →
      (7 / b) ^ 2 * c - 7 / b * c ^ 2 + 3 * (7 / b) * c - 7 / b + 7 * c =
        7 * b⁻¹ ^ 2 * (b ^ 2 * c - b * c ^ 2 + 3 * b * c - b + 7 * c) ∧
      b ^ 2 * (1 / c) - b * (1 / c) ^ 2 + 3 * b * (1 / c) - b + 7 * (1 / c) =
        c⁻¹ ^ 2 * (b ^ 2 * c - b * c ^ 2 + 3 * b * c - b + 7 * c) :=
    fun hb hc => ⟨by field_simp [hb]; ring, by field_simp [hc]; ring⟩
  have haff : ∀ (a : ℝ) (b : ℝ), 0 < a → Tendsto (fun w : ℂ => (w + b) / a)
      imTop imTop :=
    fun a b ha => tendsto_comap_iff.mpr (by
      rw [show (Complex.im ∘ fun w : ℂ => (w + (b : ℂ)) / (a : ℂ)) = fun w : ℂ => w.im / a by
        ext; simp]
      exact Tendsto.atTop_div_const ha Filter.tendsto_comap)
  have hRz : R z = 0 := const_3p prime_7 (by omega) hRd
    (fun γ hγ w hw => by simp only [R, inv21.1 γ hγ w hw,
      inv21.2 γ hγ w hw]) (fun _ => 0) (fun j => by
      have l1 : Tendsto (fun w => 7 * (etaQuotB21 w)⁻¹ ^ 2 * R w)
          imTop (nhds 0) := by
        simpa using ((hBi.pow 2).const_mul 7).mul hR0
      have l2 : Tendsto (fun w => 7 * (etaQuotB21 w)⁻¹ ^ 2 * (etaQuotC21 w)⁻¹ ^ 2 * R w)
          imTop (nhds 0) := by
        simpa using (((hBi.pow 2).const_mul 7).mul (hCi.pow 2)).mul hR0
      have l3 : Tendsto (fun w => (etaQuotC21 w)⁻¹ ^ 2 * R w)
          imTop (nhds 0) := by
        simpa using (hCi.pow 2).mul hR0
      fin_cases j
      · simpa [cRep, mb_1] using hR0
      · exact (l1.comp (by simpa using haff 21 0 (by norm_num))).congr' (ev_imTop fun w hw => by
          obtain ⟨_, _, b, c⟩ := hBC (w / 21) (show 0 < (w / 21).im by simp [hw])
          obtain ⟨⟨eB, eC⟩, _⟩ := c21_rep hw
          change 7 * (etaQuotB21 (w / 21))⁻¹ ^ 2 * R (w / 21) = R (moebius (cRep 7 1) w)
          dsimp only [R]; rw [eB, eC, (hRa b c).1])
      · exact (l2.comp (by simpa [sub_eq_add_neg] using haff 7 (-2) (by norm_num))).congr'
          (ev_imTop fun w hw => by
            obtain ⟨_, _, b, c⟩ := hBC ((w - 2) / 7) (show 0 < ((w - 2) / 7).im by simp [hw])
            obtain ⟨_, ⟨eB, eC⟩, _⟩ := c21_rep hw
            change 7 * (etaQuotB21 ((w - 2) / 7))⁻¹ ^ 2 * (etaQuotC21 ((w - 2) / 7))⁻¹ ^ 2 *
              R ((w - 2) / 7) = R (moebius (cRep 7 2) w)
            dsimp only [R]; rw [eB, eC, (hRa b (one_div_ne_zero c)).1, (hRa b c).2]; ring)
      · exact (l3.comp (by simpa [sub_eq_add_neg] using haff 3 (-2) (by norm_num))).congr'
          (ev_imTop fun w hw => by
            obtain ⟨_, _, b, c⟩ := hBC ((w - 2) / 3) (show 0 < ((w - 2) / 3).im by simp [hw])
            obtain ⟨_, _, eB, eC⟩ := c21_rep hw
            change (etaQuotC21 ((w - 2) / 3))⁻¹ ^ 2 * R ((w - 2) / 3) = R (moebius (cRep 7 3) w)
            dsimp only [R]; rw [eB, eC, (hRa b c).2])) z hz
  exact ⟨hRz, by unfold weierstrassX21 weierstrassY21
                 linear_combination etaQuotB21 z * (etaQuotB21 z * etaQuotC21 z - 1) * hRz⟩
private lemma im_neBot : imTop.NeBot :=
  Filter.comap_neBot fun _ hs =>
    let ⟨B, hB⟩ := Filter.mem_atTop_sets.mp hs
    ⟨((max B 1 : ℝ) : ℂ) * I, by simpa using hB (max B 1) (le_max_left B 1)⟩
private lemma an_ord0 {f : ℂ → ℂ} {z : ℂ} (hf : AnalAt ℂ f z) (h0 : f z ≠ 0) :
    meromorphicOrderAt f z = 0 :=
  (ord_int hf.meromorphicAt).mpr ⟨f, hf, h0, by simp⟩
private lemma ord_pow {f : ℂ → ℂ} {z : ℂ} (hf : MeroAt f z) (n : ℕ) :
    meromorphicOrderAt (fun w => f w ^ n) z = n • meromorphicOrderAt f z := by
  rw [show (fun w => f w ^ n) = f ^ n from rfl, meromorphicOrderAt_pow hf]
  cases meromorphicOrderAt f z with
  | top => cases n with
    | zero => simp
    | succ k =>
      have h2 : ∀ m : ℕ, (m + 1) • (⊤ : WithTop ℤ) = ⊤ := fun m => by
        induction m with
        | zero => exact one_nsmul ⊤
        | succ j ih => rw [succ_nsmul, ih]; rfl
      have h1 : (((k + 1 : ℕ) : ℤ) : WithTop ℤ) * ⊤ = ⊤ :=
        mul_top (by rw [ne_eq, coe_eq_zero]; omega)
      exact (by simpa using h1 : ((k + 1 : ℕ) : WithTop ℤ) * ⊤ = ⊤).trans (h2 k).symm
  | coe m =>
    change ((n : ℤ) : WithTop ℤ) * (m : WithTop ℤ) = n • (m : WithTop ℤ)
    rw [← coe_mul, ← coe_nsmul]; congr 1
private lemma not_zero_mem_upperHalfPlane : (0 : ℂ) ∉ UHP := by change ¬ (0 : ℝ) < (0 : ℂ).im; simp
private lemma ne_zero_uhp {z : ℂ} (hz : z ∈ UHP) : z ≠ 0 :=
  fun h => not_zero_mem_upperHalfPlane (h ▸ hz)
private lemma ramIdx_moebius {Γ : Subgroup SL2}
    {γ : SL2} (hγ : γ ∈ Γ) {u : ℂ} (hu : u ∈ UHP) :
    ramificationIndex Γ (moebius γ u) = ramificationIndex Γ u := by
  unfold ramificationIndex
  have hbij : Nat.card {g : SL2 // g ∈ Γ ∧ moebius g (moebius γ u) = moebius γ u} =
      Nat.card {g : SL2 // g ∈ Γ ∧ moebius g u = u} :=
    card_congr
      { toFun := fun x => ⟨γ⁻¹ * x.1 * γ, Γ.mul_mem (Γ.mul_mem (Γ.inv_mem hγ) x.2.1) hγ, by
          rw [mul_assoc, mb_mul _ _ hu, mb_mul _ _ hu, x.2.2,
            ← mb_mul γ⁻¹ γ hu, inv_mul_cancel, mb_1]⟩
        invFun := fun x => ⟨γ * x.1 * γ⁻¹, Γ.mul_mem (Γ.mul_mem hγ x.2.1) (Γ.inv_mem hγ), by
          rw [mul_assoc, mb_mul _ _ (mb_mem γ hu), mb_mul _ _ (mb_mem γ hu),
            ← mb_mul γ⁻¹ γ hu, inv_mul_cancel, mb_1, x.2.2]⟩
        left_inv := fun x => sub_ext (by group)
        right_inv := fun x => sub_ext (by group) }
  rw [hbij]
private lemma ord_moeb (f : ℂ → ℂ) (hf : MeroOn f UHP) (γ : SL2) {u : ℂ} (hu : u ∈ UHP) :
    meromorphicOrderAt (fun w => f (moebius γ w)) u = meromorphicOrderAt f (moebius γ u) := by
  have hfm : MeroAt f (moebius γ u) := hf _ (mb_mem γ hu)
  cases ho : meromorphicOrderAt f (moebius γ u) with
  | top =>
    exact (ord_top).mpr
      ((mb_nhd γ hu).eventually ((ord_top).mp ho))
  | coe n =>
    obtain ⟨g, hga, hgnz, hgeq⟩ := (ord_int hfm).mp ho
    let qf : ℂ → ℂ := fun w =>
      ((γ 1 0 : ℂ) * w + (γ 1 1 : ℂ))⁻¹ * ((γ 1 0 : ℂ) * u + (γ 1 1 : ℂ))⁻¹
    have hqan : AnalAt ℂ qf u := (((an_const.mul analyticAt_id).add an_const).inv
        (mb_den γ hu)).mul an_const
    have hqnz : qf u ≠ 0 := mul_ne_zero (inv_ne_zero (mb_den γ hu))
      (inv_ne_zero (mb_den γ hu))
    have hsub : ∀ w ∈ UHP, moebius γ w - moebius γ u = (w - u) * qf w := fun w hw => by
      have h1 := mb_den γ hw; have h2 := mb_den γ hu; have hd := det_cast γ
      dsimp [moebius, qf]; rw [div_sub_div _ _ h1 h2]
      have hq : (w - u) * (((γ 1 0 : ℂ) * w + (γ 1 1 : ℂ))⁻¹ * ((γ 1 0 : ℂ) * u + (γ 1 1 : ℂ))⁻¹) =
          (w - u) / (((γ 1 0 : ℂ) * w + (γ 1 1 : ℂ)) * ((γ 1 0 : ℂ) * u + (γ 1 1 : ℂ))) := by
        rw [← mul_inv, ← div_eq_mul_inv]
      rw [hq]; congr 1; linear_combination (w - u) * hd
    have hcm : MeroAt (fun w => f (moebius γ w)) u := hfm.comp_analyticAt (mb_an γ hu)
    refine (ord_int hcm).mpr
      ⟨fun w => qf w ^ n * g (moebius γ w), (hqan.zpow hqnz).mul (hga.comp (mb_an γ hu)),
        mul_ne_zero (zpow_ne_zero n hqnz) hgnz, ?_⟩
    filter_upwards [(mb_nhd γ hu).eventually hgeq, nhdsW_le (open_uhp.mem_nhds hu)] with w hfw hwu
    rw [hfw, hsub w hwu, mul_zpow, mul_assoc]

/-- Root bound `r₀ ∈ (299/100, 3)` and inflection identity on `X₀(21)`. -/
theorem torsion21_properties :
    299 / 100 < torsionX21 ∧ torsionX21 < 3 ∧ threeDivPoly21 torsionX21 = 0 ∧
      (∀ x ∈ Set.Icc (2 : ℝ) 3, threeDivPoly21 x = 0 → x = torsionX21) ∧
      5 / 2 < torsionY21 ∧ 0 < 2 * torsionY21 + torsionX21 ∧
      torsionY21 ^ 2 + torsionX21 * torsionY21 = torsionX21 ^ 3 - 4 * torsionX21 - 1 ∧
      torsionSlope21 ^ 2 + torsionSlope21 = 3 * torsionX21 ∧
      ∀ (x y : ℂ), y ^ 2 + x * y = x ^ 3 - 4 * x - 1 →
        (y - torsionY21 - torsionSlope21 * (x - torsionX21)) *
          ((y - torsionY21 - torsionSlope21 * (x - torsionX21)) +
            ↑(2 * torsionY21 + torsionX21) + ↑(2 * torsionSlope21 + 1) * (x - torsionX21)) =
          (x - torsionX21) ^ 3 := by
  have hc : Continuous threeDivPoly21 := by unfold threeDivPoly21; fun_prop
  have hmono : StrictMonoOn threeDivPoly21 (Set.Icc 2 3) :=
    strictMonoOn_of_deriv_pos (convex_Icc 2 3) hc.continuousOn fun x hx => by
      rw [interior_Icc] at hx
      have hd : HasDerivAt threeDivPoly21
          (3 * (4 * x ^ (4 - 1)) + 3 * x ^ (3 - 1) - 24 * (2 * x ^ (2 - 1)) - 12 * 1 - 0) x :=
        (((((hasDerivAt_pow 4 x).const_mul 3).add (hasDerivAt_pow 3 x)).sub
          ((hasDerivAt_pow 2 x).const_mul 24)).sub ((hasDerivAt_id x).const_mul 12)).sub
          (hasDerivAt_const x (17 : ℝ))
      rw [hd.deriv]; have h2 := hx.1; norm_num
      nlinarith [sq_nonneg (x - 2), mul_nonneg (sub_nonneg.mpr h2.le) (sq_nonneg (x - 2))]
  have h3 : 0 < threeDivPoly21 3 := by unfold threeDivPoly21; norm_num
  let S : Set ℝ := {x | 2 ≤ x ∧ x ≤ 3 ∧ 0 ≤ threeDivPoly21 x}
  have hSb : BddBelow S := ⟨2, fun _ h => h.1⟩
  have hm : torsionX21 ∈ S := ((isClosed_le cont_const continuous_id).inter
    ((isClosed_le continuous_id cont_const).inter (isClosed_le cont_const hc))).csInf_mem
    ⟨3, by change (2 : ℝ) ≤ 3; norm_num, show (3 : ℝ) ≤ 3 from le_rfl, h3.le⟩ hSb
  have hlo : 299 / 100 < torsionX21 := not_le.mp fun h => by
    have := hmono.monotoneOn ⟨hm.1, hm.2.1⟩ ⟨by norm_num, by norm_num⟩ h
    have hn : threeDivPoly21 (299 / 100) < 0 := by unfold threeDivPoly21; norm_num
    linarith [hm.2.2]
  have hpsi : threeDivPoly21 torsionX21 = 0 := le_antisymm (not_lt.mp fun hp => by
    obtain ⟨δ, hδ, hb⟩ := isOpen_iff.mp (isOpen_lt cont_const hc) _ hp
    set x1 := max (5 / 2) (torsionX21 - δ / 2)
    have hlt : x1 < torsionX21 := max_lt (by linarith) (by linarith)
    have hxS : x1 ∈ S := ⟨by linarith [le_max_left (5 / 2) (torsionX21 - δ / 2)],
      hlt.le.trans hm.2.1, (hb (by
        rw [mem_ball, dist_eq, abs_of_neg (by linarith)]
        linarith [le_max_right (5 / 2) (torsionX21 - δ / 2)])).le⟩
    exact not_le_of_gt hlt (csInf_le hSb hxS)) hm.2.2
  set r0 := torsionX21; set y0 := torsionY21; set m0 := torsionSlope21
  set Δ := r0 ^ 2 + 4 * (r0 ^ 3 - 4 * r0 - 1)
  have hΔ : 64 < Δ := by dsimp [Δ]; nlinarith [sq_nonneg (r0 - 299 / 100)]
  have hs : 8 < sqrt Δ := by
    rw [show (8 : ℝ) = sqrt (8 ^ 2) from (sqrt_sq (by norm_num)).symm]
    exact sqrt_lt_sqrt (by norm_num) (by linarith)
  have h2y : 2 * y0 + r0 = sqrt Δ := by dsimp [y0, torsionY21, r0, Δ]; ring
  have hcr : y0 ^ 2 + r0 * y0 = r0 ^ 3 - 4 * r0 - 1 := by
    have hsq : (2 * y0 + r0) ^ 2 = Δ := by rw [h2y, sq_sqrt (by linarith)]
    dsimp only [Δ] at hsq; linarith
  have hmd : m0 * (2 * y0 + r0) = 3 * r0 ^ 2 - 4 - y0 := div_mcan _ (by linarith)
  have hme : m0 ^ 2 + m0 = 3 * r0 :=
    sub_eq_zero.mp ((mul_eq_zero.mp (show _ * (2 * y0 + r0) ^ 2 = 0 by
    have hp0 : 3 * r0 ^ 4 + r0 ^ 3 - 24 * r0 ^ 2 - 12 * r0 - 17 = 0 := hpsi
    linear_combination (m0 * (2 * y0 + r0) + 3 * r0 ^ 2 - 4 + y0 + r0) * hmd -
      (12 * r0 + 1) * hcr - hp0)).resolve_right (pow_ne_zero 2 (by linarith)))
  refine ⟨hlo, hm.2.1.lt_of_ne fun e => by linarith [show threeDivPoly21 3 = 0 from e ▸ hpsi, h3],
    hpsi, fun x hx h0 => hmono.injOn hx ⟨hm.1, hm.2.1⟩ (h0.trans hpsi.symm),
    by linarith [hm.2.1], by linarith [hm.2.1], hcr, hme, fun x y hxy => ?_⟩
  push_cast; linear_combination hxy - (by
    exact_mod_cast hcr : (y0 : ℂ) ^ 2 + r0 * y0 = r0 ^ 3 - 4 * r0 - 1) -
    (x - r0) * (by exact_mod_cast hmd : (m0 : ℂ) * (2 * y0 + r0) = 3 * r0 ^ 2 - 4 - y0) -
    (x - r0) ^ 2 * (by exact_mod_cast hme : (m0 : ℂ) ^ 2 + m0 = 3 * r0)
private lemma infl21_id {z : ℂ} (hz : z ∈ UHP) : inflectionLine21 z *
      (inflectionLine21 z + ((2 * torsionY21 + torsionX21 : ℝ) : ℂ) +
        ((2 * torsionSlope21 + 1 : ℝ) : ℂ) * (weierstrassX21 z - (torsionX21 : ℂ))) =
      (weierstrassX21 z - (torsionX21 : ℂ)) ^ 3 :=
  torsion21_properties.2.2.2.2.2.2.2.2 _ _ (weierstrass_equation_21 hz).2
private lemma im_aff {a b : ℝ} (ha : 0 < a) : Tendsto (fun z : ℂ => (z + (b : ℂ)) / (a : ℂ))
      imTop imTop := by
  rw [tendsto_comap_iff]; refine tendsto_atTop.mpr fun C => ?_
  rw [eventually_comap, eventually_atTop]; refine ⟨a * C + 1, fun y hy z hz => ?_⟩
  change C ≤ ((z + (b : ℂ)) / (a : ℂ)).im
  have him : ((z + (b : ℂ)) / (a : ℂ)).im = y / a := by
    rw [div_eq_mul_inv, ← ofReal_inv, mul_im]
    simp only [add_im, ofReal_im, add_zero, ofReal_re, mul_zero, div_eq_mul_inv, hz]; ring
  rw [him, le_div_iff₀ ha]; linarith
private lemma cusp_lim_3p {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) {F : ℂ → ℂ}
    (hinv : ∀ γ ∈ Gamma0 (3 * p), ∀ z ∈ UHP, F (moebius γ z) = F z)
    {c : Fin 4 → ℂ} (hc : ∀ j, c j ≠ 0)
    (hlim : ∀ j, Tendsto (fun z : ℂ => F (moebius (cRep p j) z)) imTop (nhds (c j))) :
    HasNoCuspZerosOrPoles F := by
  intro σ; obtain ⟨j, γ, k, hγ, hmat⟩ := cusp_3p hp hp3 σ
  refine ⟨c j, hc j, Tendsto.congr' ?_ ((hlim j).comp (show Tendsto (fun z : ℂ => z + (k : ℂ))
        imTop imTop by
      simpa using im_aff (a := 1) (b := (k : ℝ)) zero_lt_one))⟩
  rw [EventuallyEq, eventually_comap, eventually_atTop]; refine ⟨1, fun y hy z hz => ?_⟩
  have hzu : z ∈ UHP := by change 0 < z.im; linarith
  have h1 : moebius σ z = moebius (γ * cRep p j * T ^ k) z := by rw [hmat]
  simp only [comp_apply]
  rw [h1, mul_assoc, mb_mul _ _ hzu, hinv γ hγ _ (mb_mem _ hzu), mb_mul _ _ hzu, mb_Tz]
private lemma growth_3p {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) {F : ℂ → ℂ}
    (hinv : ∀ γ ∈ Gamma0 (3 * p), ∀ z ∈ UHP, F (moebius γ z) = F z)
    (hbd : ∀ j : Fin 4, ∃ (B : ℝ) (m : ℕ), ∀ z : ℂ, B ≤ z.im →
      ‖F (moebius (cRep p j) z)‖ ≤ Real.exp (2 * pi * (m : ℝ) * z.im)) :
    ∀ σ : SL2, ∃ (B : ℝ) (m : ℕ), ∀ z : ℂ, B ≤ z.im →
      ‖F (moebius σ z)‖ ≤ Real.exp (2 * pi * (m : ℝ) * z.im) := by
  intro σ; obtain ⟨j, γ, k, hγ, hmat⟩ := cusp_3p hp hp3 σ; obtain ⟨B, m, hBm⟩ := hbd j
  refine ⟨max B 1, m, fun z hz => ?_⟩
  have hzu : z ∈ UHP := lt_of_lt_of_le zero_lt_one ((le_max_right B 1).trans hz)
  have h1 : moebius σ z = moebius (γ * cRep p j * T ^ k) z := by rw [hmat]
  rw [h1, mul_assoc, mb_mul _ _ hzu, hinv γ hγ _ (mb_mem _ hzu), mb_mul _ _ hzu, mb_Tz]
  have him : (z + (k : ℂ)).im = z.im := by simp
  simpa [him] using hBm (z + (k : ℂ)) (by rw [him]; exact (le_max_left B 1).trans hz)
private lemma growth_lim {g : ℂ → ℂ} {c : ℂ} (h : Tendsto g imTop (nhds c)) :
    ∃ (B : ℝ) (m : ℕ), ∀ z : ℂ, B ≤ z.im → ‖g z‖ ≤ Real.exp (2 * pi * (m : ℝ) * z.im) := by
  have hev := h.eventually (ball_mem_nhds c zero_lt_one)
  rw [eventually_comap, eventually_atTop] at hev; obtain ⟨B, hB⟩ := hev
  refine ⟨max B (max 1 (‖c‖ + 1)), 1, fun z hz => ?_⟩
  have h1 : ‖g z - c‖ < 1 := by
    simpa [mem_ball, d_norm] using hB z.im ((le_max_left _ _).trans hz) z rfl
  have h2 : ‖g z‖ ≤ ‖c‖ + 1 := by linarith [norm_sub_norm_le (g z) c]
  have h3 : ‖c‖ + 1 ≤ z.im := (le_max_right 1 _).trans ((le_max_right B _).trans hz)
  have hpi : (1 : ℝ) ≤ 2 * pi := by linarith [two_le_pi]
  have h4 : z.im ≤ 2 * pi * (1 : ℕ) * z.im := by
    push_cast; nlinarith [show (0 : ℝ) < z.im from lt_of_lt_of_le zero_lt_one
      ((le_max_left 1 _).trans ((le_max_right B _).trans hz))]
  exact h2.trans (h3.trans (h4.trans (le_trans (by linarith) (add_one_le_exp _))))
private lemma cusp6_lim :
    let q : ℂ → ℂ := fun z => exp (2 * (pi : ℂ) * I * z)
    Tendsto (fun z => cuspUnit6 z / q z) imTop (nhds 1) ∧
    Tendsto (fun z => cuspUnit6 (moebius (cRep 2 1) z))
      imTop (nhds (1 / 9)) ∧
    Tendsto (fun z => cuspUnit6 (moebius (cRep 2 2) z))
      imTop (nhds 1) ∧
    Tendsto (fun z => q ((z - 1) / 3) * cuspUnit6 (moebius (cRep 2 3) z))
      imTop (nhds (1 / 9)) := by
  intro q
  have hE : ∀ r : ℕ, 0 < r → Tendsto (fun w => eulP (q w ^ r))
      imTop (nhds 1) := fun r hr =>
    eul_lim.comp (by simpa [q, zero_pow hr.ne'] using q_lim_zero.pow r)
  have huL : ∀ a1 a6 a2 a3 : ℕ, 0 < a1 → 0 < a6 → 0 < a2 → 0 < a3 →
      Tendsto (fun w => eulP (q w ^ a1) ^ 4 * eulP (q w ^ a6) ^ 8 /
        (eulP (q w ^ a2) ^ 8 * eulP (q w ^ a3) ^ 4))
        imTop (nhds 1) := fun a1 a6 a2 a3 h1 h6 h2 h3 => by
    have ht := (((hE a1 h1).pow 4).mul ((hE a6 h6).pow 8)).div
      (((hE a2 h2).pow 8).mul ((hE a3 h3).pow 4)) (by norm_num)
    norm_num at ht; exact ht
  have huQ : ∀ {w : ℂ}, w ∈ UHP → ∀ (a1 a6 a2 a3 : ℕ) (k : ℤ), 0 < a1 → 0 < a6 → 0 < a2 → 0 < a3 →
      4 * (a1 : ℤ) + 8 * a6 - 8 * a2 - 4 * a3 = 24 * k →
      eta ((a1 : ℂ) * w) ^ 4 * eta ((a6 : ℂ) * w) ^ 8 /
        (eta ((a2 : ℂ) * w) ^ 8 * eta ((a3 : ℂ) * w) ^ 4) =
      q w ^ k * (eulP (q w ^ a1) ^ 4 * eulP (q w ^ a6) ^ 8 /
        (eulP (q w ^ a2) ^ 8 * eulP (q w ^ a3) ^ 4)) :=
          fun {w} hw a1 a6 a2 a3 k h1 h6 h2 h3 hk => by
    rw [eta_eul h1 hw, eta_eul h6 hw, eta_eul h2 hw, eta_eul h3 hw]
    have hkc : 4 * (a1 : ℂ) + 8 * a6 - 8 * a2 - 4 * a3 = 24 * k := by exact_mod_cast hk
    have hq : qParam 24 ((a1 : ℂ) * w) ^ 4 * qParam 24 ((a6 : ℂ) * w) ^ 8 /
        (qParam 24 ((a2 : ℂ) * w) ^ 8 * qParam 24 ((a3 : ℂ) * w) ^ 4) = q w ^ k := by
      simp only [qParam, q, ofReal_ofNat, ← exp_nat_mul, ← exp_add, ← exp_sub, ← exp_int_mul]
      congr 1; push_cast; linear_combination (2 * (pi : ℂ) * I * w / 24) * hkc
    rw [← hq]; ring
  have hev : ∀ {f g : ℂ → ℂ}, (∀ z : ℂ, 1 ≤ z.im → f z = g z) → f =ᶠ[imTop] g := fun h =>
    eventually_comap.mpr (eventually_atTop.mpr ⟨1, fun _ hy _ hz => h _ (hz ▸ hy)⟩)
  have hrat : ∀ (e1 e6 e2 e3 : ℤ) (r1 r6 r2 r3 : ℕ) {s : ℂ}, s ≠ 0 →
      (24 : ℤ) ∣ 4 * e1 + 8 * e6 - (8 * e2 + 4 * e3) → ∀ x1 x6 x2 x3 : ℂ,
      (z24 ^ e1 * ((sqrt r1 : ℂ) * s) * x1) ^ 4 * (z24 ^ e6 * ((sqrt r6 : ℂ) * s) * x6) ^ 8 /
        ((z24 ^ e2 * ((sqrt r2 : ℂ) * s) * x2) ^ 8 * (z24 ^ e3 * ((sqrt r3 : ℂ) * s) * x3) ^ 4) =
      ((r1 : ℂ) ^ 2 * r6 ^ 4 / (r2 ^ 4 * r3 ^ 2)) * (x1 ^ 4 * x6 ^ 8 / (x2 ^ 8 * x3 ^ 4)) := by
    intro e1 e6 e2 e3 r1 r6 r2 r3 s hs hd x1 x6 x2 x3
    have hz : (z24 ^ e1) ^ 4 * (z24 ^ e6) ^ 8 / ((z24 ^ e2) ^ 8 * (z24 ^ e3) ^ 4) = 1 := by
      simp only [← zpow_natCast, ← zpow_mul, ← zpow_add₀ zeta24_ne, ← zpow_sub₀ zeta24_ne]
      exact zeta24_dvd (by convert hd using 1; ring)
    have hsp : ∀ n : ℕ, (sqrt n : ℂ) ^ 4 = n ^ 2 ∧ (sqrt n : ℂ) ^ 8 = n ^ 4 := fun n => by
      have h2 : (sqrt n : ℂ) ^ 2 = n := by exact_mod_cast sq_sqrt n.cast_nonneg
      exact ⟨by
        rw [show 4 = 2 * 2 from rfl, pow_mul, h2], by rw [show 8 = 2 * 4 from rfl, pow_mul, h2]⟩
    calc _ = ((z24 ^ e1) ^ 4 * (z24 ^ e6) ^ 8 / ((z24 ^ e2) ^ 8 * (z24 ^ e3) ^ 4)) *
        (s ^ 12 / s ^ 12) * ((sqrt r1 : ℂ) ^ 4 * (sqrt r6 : ℂ) ^ 8 /
          ((sqrt r2 : ℂ) ^ 8 * (sqrt r3 : ℂ) ^ 4)) *
        (x1 ^ 4 * x6 ^ 8 / (x2 ^ 8 * x3 ^ 4)) := by
          simp only [mul_pow, div_eq_mul_inv, mul_inv_rev]; ring
      _ = _ := by rw [hz, div_self (pow_ne_zero 12 hs), (hsp r1).1, (hsp r6).2, (hsp r2).2,
                    (hsp r3).1, one_mul, one_mul]
  have hcert : ∀ {a b c d e : ℤ} {s m : ℕ} {w u v : ℂ} (ops : List (Option ℤ)),
      eOps ops = (a, b, c, d, e) → 0 < c → 0 < m → w ∈ UHP → u ∈ UHP →
      v = ((a : ℂ) * ((s : ℂ) * w) + b) / ((c : ℂ) * ((s : ℂ) * w) + d) →
      (c : ℂ) * ((s : ℂ) * w) + d = m * u → 0 < s →
      eta v = z24 ^ e * ((sqrt m : ℂ) * csqrt u) * eta ((s : ℂ) * w) :=
    fun {a b c d e s m w u v} ops hr hc hm hw hu hv hd hs => by
      rw [eta_run_eq ops hc hr (eta_r_mem s hs hw) hv, hd,
        show (m : ℂ) * u = ((m : ℝ) : ℂ) * u by simp, csqrt_mul (cast_pos.mpr hm) hu]
  have hP : ∀ (n : ℕ) {z : ℂ}, 0 < z.im → moebius (lowerParabolic n) z = z / ((n : ℂ) * z + 1) ∧
      (n : ℂ) * z + 1 ≠ 0 := fun n {z} hz => by
    have hc := lPar_c n
    exact ⟨by dsimp [moebius]; rw [mat_at hc 0 0, mat_at hc 0 1,
      mat_at hc 1 0, mat_at hc 1 1]; simp,
      fun h => by
        rcases eq_or_ne n 0 with rfl | hn; (· simp at h); have := congrArg Complex.im h
        simp [hn] at this; linarith⟩
  have hc9 : ∀ a1 a6 a2 a3 h1 h6 h2 h3, Tendsto (fun w => (1 / 9 : ℂ) *
      (eulP (q w ^ a1) ^ 4 * eulP (q w ^ a6) ^ 8 /
        (eulP (q w ^ a2) ^ 8 * eulP (q w ^ a3) ^ 4))) _ (nhds (1 / 9)) :=
    fun a1 a6 a2 a3 h1 h6 h2 h3 => by simpa using (huL a1 a6 a2 a3 h1 h6 h2 h3).const_mul _
  have ha6 : Tendsto (fun z : ℂ => z / 6) imTop
      imTop := by
    simpa using im_aff (a := 6) (b := 0) (by norm_num)
  refine ⟨(huL 1 6 2 3 (by omega) (by omega) (by omega) (by omega)).congr' (hev fun z hz => ?_),
    ((hc9 6 1 3 2 (by omega) (by omega) (by omega) (by omega)).comp ha6).congr' (hev fun z hz =>
      ?_),
    ((huL 2 3 1 6 (by omega) (by omega) (by omega) (by omega)).comp
      (im_aff (a := 2) (b := -1) (by norm_num))).congr' (hev fun z hz => ?_),
    ((hc9 3 2 6 1 (by omega) (by omega) (by omega) (by omega)).comp
      (im_aff (a := 3) (b := -1) (by norm_num))).congr' (hev fun z hz => ?_)⟩
  · have h := huQ (show 0 < z.im by linarith) 1 6 2 3 1 (by omega) (by omega) (by omega) (by omega)
      (by norm_num)
    simp only [Nat.cast_one, one_mul, zpow_one, Nat.cast_ofNat] at h
    unfold cuspUnit6; rw [h, mul_div_cancel_left₀ _ (exp_ne_zero _)]
  · set w := z / 6; have hw : w ∈ UHP := by change 0 < w.im; simp [w]; linarith
    have hr : ∀ r s : ℕ, 0 < s → r * s = 6 → eta ((r : ℂ) * (-1 / (6 * w))) =
        z24 ^ (-3 : ℤ) * ((sqrt s : ℂ) * csqrt w) * eta ((s : ℂ) * w) :=
      fun r s hs h => by
        rw [show (r : ℂ) * (-1 / (6 * w)) = -1 / ((s : ℂ) * w) by
          field_simp [ne_zero_uhp hw, (cast_ne_zero.mpr hs.ne' : (s : ℂ) ≠ 0)]
          linear_combination -(by exact_mod_cast h : (r : ℂ) * s = 6),
          eta_inv (eta_r_mem s hs hw), show (s : ℂ) * w = ((s : ℝ) : ℂ) * w by simp,
          csqrt_mul (cast_pos.mpr hs) hw]
    dsimp [comp_apply]
    rw [show moebius (cRep 2 1) z = -1 / (6 * w) by simp [cRep, moeb_S, w]; ring]; unfold cuspUnit6
    have hr1 := hr 1 6 (by omega) rfl; rw [Nat.cast_one, one_mul] at hr1
    have hr6 := hr 6 1 (by omega) rfl; rw [show ((6 : ℕ) : ℂ) * (-1 / (6 * w)) =
      6 * (-1 / (6 * w)) by norm_num] at hr6
    have hr2 := hr 2 3 (by omega) rfl; rw [show ((2 : ℕ) : ℂ) * (-1 / (6 * w)) =
      2 * (-1 / (6 * w)) by norm_num] at hr2
    have hr3 := hr 3 2 (by omega) rfl; rw [show ((3 : ℕ) : ℂ) * (-1 / (6 * w)) =
      3 * (-1 / (6 * w)) by norm_num] at hr3
    rw [hr1, hr6, hr2, hr3, hrat (-3) (-3) (-3) (-3) 6 1 3 2 (csqrt_ne w) (by norm_num),
      huQ hw 6 1 3 2 0 (by omega) (by omega) (by omega) (by omega) rfl]; simp [w]; norm_num
  · set w := (z + (-1 : ℝ)) / 2
    have hw : w ∈ UHP := by change 0 < w.im; simp [w]; linarith
    have hu : (3 : ℂ) * w + 2 ∈ UHP := by change 0 < ((3 : ℂ) * w + 2).im; simpa using hw.out
    have hun := ne_zero_uhp hu; have hd6 : (6 : ℂ) * w + 4 ≠ 0 := fun h => hun (by
      linear_combination h / 2)
    set v := (2 * w + 1) / (6 * w + 4)
    have hmw : moebius (cRep 2 2) z = v := by
      obtain ⟨p, d⟩ := hP 3 (by linarith); change moebius (lowerParabolic 3) z = _
      rw [p, div_eq_div_iff d hd6]; simp only [w]; push_cast; ring
    have hc2 : ∀ {a b c d e : ℤ} {s m : ℕ} {v' : ℂ} (o : List (Option ℤ)),
        eOps o = (a, b, c, d, e) → 0 < c → 0 < m → 0 < s →
        v' = ((a : ℂ) * (s * w) + b) / (c * (s * w) + d) →
          (c : ℂ) * (s * w) + d = m * ((3 : ℂ) * w + 2) →
        eta v' = z24 ^ e * (sqrt m * csqrt (3 * w + 2)) * eta (s * w) :=
      fun o hr hc hm hs hv hd => hcert o hr hc hm hw hu hv hd hs
    have t1 := hc2 (v' := v) [some 2, none, some 2, none, some 2, none,
      some 1] rfl (by omega) (m := 2) (s :=
      2) (by omega) (by omega) (by dsimp [v]; push_cast; ring) (by push_cast; ring)
    have t2 := hc2 (v' := 2 * v) [some 1, none, some 3, none,
      some 1] rfl (by omega) (m := 1) (s := 1) (by omega) (by omega) (by
      dsimp [v]; push_cast; rw [← mul_div_assoc, div_eq_div_iff hd6 (by simpa using hun)]
      ring) (by push_cast; ring)
    have t3 := hc2 (v' := 3 * v) [some 4, none,
      some 1] rfl (by omega) (m := 2) (s := 6) (by omega) (by omega) (by
      dsimp [v]; push_cast; rw [← mul_div_assoc]; ring) (by push_cast; ring)
    have t6 := hc2 (v' := 6 * v) [some 2, none,
      some 2] rfl (by omega) (m := 1) (s := 3) (by omega) (by omega) (by
      dsimp [v]; push_cast; rw [← mul_div_assoc, div_eq_div_iff hd6 (by simpa using hun)]
      ring) (by push_cast; ring)
    dsimp [comp_apply]; rw [hmw]; unfold cuspUnit6
    simp only [reduceAdd, reduceSub, reduceNeg] at t1 t6 t2 t3
    rw [t1, t6, t2, t3, hrat (-2) 1 (-1) 2 2 1 1 2 (csqrt_ne _) (by norm_num),
      huQ hw 2 3 1 6 0 (by omega) (by omega) (by omega) (by omega) rfl,
      show ((2 : ℕ) : ℂ) ^ 2 * (1 : ℕ) ^ 4 / ((1 : ℕ) ^ 4 * (2 : ℕ) ^ 2) = 1 by norm_num]
    simp only [zpow_zero, one_mul, w, ofReal_neg, ofReal_one]
  · set w := (z + (-1 : ℝ)) / 3
    have hw : w ∈ UHP := by change 0 < w.im; simp [w]; linarith
    have hu : (2 : ℂ) * w + 1 ∈ UHP := by change 0 < ((2 : ℂ) * w + 1).im; simpa using hw.out
    have hun := ne_zero_uhp hu; have hd6 : (6 : ℂ) * w + 3 ≠ 0 := fun h => hun (by
      linear_combination h / 3)
    set v := (3 * w + 1) / (6 * w + 3)
    have hmw : moebius (cRep 2 3) z = v := by
      obtain ⟨p, d⟩ := hP 2 (by linarith); change moebius (lowerParabolic 2) z = _
      rw [p, div_eq_div_iff d hd6]; simp only [w]; push_cast; ring
    have t1 := hcert [some 2, none, some 2, none,
      some 1] rfl (by omega) (m := 3) (s := 3) (by omega) hw hu (v := v) (by
      dsimp [v]; push_cast; ring) (by push_cast; ring) (by omega)
    have t2 := hcert [some 3, none,
      some 1] rfl (by omega) (m := 3) (s := 6) (by omega) hw hu (v := 2 * v) (by
      dsimp [v]; push_cast; rw [← mul_div_assoc]; ring) (by push_cast; ring) (by omega)
    have t3 := hcert [some 1, none, some 2, none,
      some 2] rfl (by omega) (m := 1) (s := 1) (by omega) hw hu (v := 3 * v) (by
      dsimp [v]; push_cast; rw [← mul_div_assoc, div_eq_div_iff hd6 (by simpa using hun)]
      ring) (by push_cast; ring) (by omega)
    have t6 := hcert [some 1, none,
      some 3] rfl (by omega) (m := 1) (s := 2) (by omega) hw hu (v := 6 * v) (by
      dsimp [v]; push_cast; rw [← mul_div_assoc, div_eq_div_iff hd6 (by simpa using hun)]
      ring) (by push_cast; ring) (by omega)
    dsimp [comp_apply]; rw [hmw, show (z - 1) / 3 = w by simp [w]; ring]; unfold cuspUnit6
    simp only [reduceAdd, reduceSub, reduceNeg] at t1 t6 t2 t3
    rw [t1, t6, t2, t3, hrat (-1) 1 1 (-1) 3 1 3 1 (csqrt_ne _) (by norm_num),
      huQ hw 3 2 6 1 (-1) (by omega) (by omega) (by omega) (by omega) rfl]
    have hqw : q w ≠ 0 := exp_ne_zero _; simp only [zpow_neg, zpow_one]; field_simp [hqw]
    simp only [w, ofReal_neg, ofReal_one]; ring
private lemma cusp21_lim :
    let q := fun z : ℂ => exp (2 * (pi : ℂ) * I * z)
    Tendsto (fun z => q z * etaQuotB21 z) imTop (nhds 1) ∧
    Tendsto (fun z => q z * etaQuotC21 z) imTop (nhds 1) ∧
    Tendsto (fun z => q z ^ 2 * weierstrassX21 z) imTop (nhds 1) ∧
    Tendsto (fun z => q z ^ 3 * weierstrassY21 z) imTop (nhds 1) ∧
    Tendsto (fun z => q z ^ 3 * inflectionLine21 z) imTop (nhds 1) ∧
    Tendsto (fun z => etaQuotC21 (moebius (cRep 7 2) z))
      imTop (nhds 0) ∧
    Tendsto (fun z => etaQuotC21 (moebius (cRep 7 3) z))
      imTop (nhds 0) ∧
    (∀ j : Fin 4, j ≠ 0 → ∃ x y : ℂ, x ∈ ({5, -1, -2} : Set ℂ) ∧ y ^ 2 + x * y = x ^ 3 - 4 * x - 1 ∧
      Tendsto (fun z => weierstrassX21 (moebius (cRep 7 j) z)) imTop (nhds x) ∧
      Tendsto (fun z => weierstrassY21 (moebius (cRep 7 j) z))
        imTop (nhds y)) := by
  intro q; obtain ⟨hBCa, hB, hC, hBi, hCi0⟩ := BC21_ok
  have hq0 : Tendsto q imTop (nhds 0) := q_lim_zero
  have hX : Tendsto (fun z => q z ^ 2 * weierstrassX21 z)
      imTop (nhds 1) := by
    simpa using ((hB.mul hC).sub ((hq0.pow 2).const_mul 2)).congr fun z =>
      show _ = q z ^ 2 * weierstrassX21 z by dsimp only [q]; unfold weierstrassX21; ring
  have hY : Tendsto (fun z => q z ^ 3 * weierstrassY21 z)
      imTop (nhds 1) := by
    simpa using (((((hB.mul hC).sub (hq0.pow 2)).mul hB).add
      (hq0.mul (hB.mul hC))).add (hq0.pow 3)).congr fun z =>
      show _ = q z ^ 3 * weierstrassY21 z by dsimp only [q]; unfold weierstrassY21; ring
  have hL : Tendsto (fun z => q z ^ 3 * inflectionLine21 z)
      imTop (nhds 1) := by
    simpa using ((hY.sub ((hq0.pow 3).const_mul (torsionY21 : ℂ))).sub
      (((hq0.mul hX).sub ((hq0.pow 3).const_mul (torsionX21 : ℂ))).const_mul
        (torsionSlope21 : ℂ))).congr fun z =>
      show _ = q z ^ 3 * inflectionLine21 z by dsimp only [q]; unfold inflectionLine21; ring
  have h7B : Tendsto (fun w => 7 / etaQuotB21 w)
      imTop (nhds 0) := by
    simpa [div_eq_mul_inv] using hBi.const_mul 7
  have hCi : Tendsto (fun w => 1 / etaQuotC21 w)
      imTop (nhds 0) := by simpa only [one_div] using hCi0
  have hBC : Tendsto (fun w => etaQuotB21 w * (1 / etaQuotC21 w))
      imTop (nhds 1) := by
    simpa only [div_one] using (hB.div hC one_ne_zero).congr fun w =>
      show _ = etaQuotB21 w * (1 / etaQuotC21 w) by
        rw [Pi.div_apply, mul_div_mul_left _ _ (exp_ne_zero _), div_eq_mul_one_div]
  have hCB : Tendsto (fun w => 7 / etaQuotB21 w * etaQuotC21 w)
      imTop (nhds 7) := by
    simpa only [div_one, mul_one] using ((hC.div hB one_ne_zero).const_mul 7).congr fun w =>
      show _ = 7 / etaQuotB21 w * etaQuotC21 w by
        rw [Pi.div_apply, mul_div_mul_left _ _ (exp_ne_zero _)]; ring
  have h7B : Tendsto (fun w => 7 / etaQuotB21 w)
      imTop (nhds 0) := by
    simpa [div_eq_mul_inv] using hBi.const_mul 7
  have hCi' : Tendsto (fun w => 1 / etaQuotC21 w)
      imTop (nhds 0) := by simpa [one_div] using hCi
  have ha : ∀ a b : ℝ, 0 < a → Tendsto (fun z : ℂ => (z + b) / a)
      imTop imTop :=
    fun a b ha => tendsto_comap_iff.mpr (by
      simpa [div_eq_inv_mul] using im_aff (a := a) (b := b) ha)
  have ha21 : Tendsto (fun z : ℂ => z / 21) imTop
      imTop := by simpa using ha 21 0 (by norm_num)
  have ha7 : Tendsto (fun z : ℂ => (z - 2) / 7) imTop
      imTop := by simpa [sub_eq_add_neg] using ha 7 (-2) (by norm_num)
  have ha3 : Tendsto (fun z : ℂ => (z - 2) / 3) imTop
      imTop := by simpa [sub_eq_add_neg] using ha 3 (-2) (by norm_num)
  have h7C : Tendsto (fun w => 7 / etaQuotB21 w * (1 / etaQuotC21 w))
      imTop (nhds 0) := by simpa using h7B.mul hCi'
  refine ⟨hB, hC, hX, hY, hL, (hCi'.comp ha7).congr' (ev_imTop fun _ hz => (c21_rep hz).2.1.2.symm),
    (hCi'.comp ha3).congr' (ev_imTop fun _ hz => (c21_rep hz).2.2.2.symm), fun j hj => ?_⟩
  fin_cases j
  · exact (hj rfl).elim
  · have x1 : Tendsto (fun w => 7 / etaQuotB21 w * etaQuotC21 w - 2)
        imTop (nhds 5) := by
      rw [show (5 : ℂ) = 7 - 2 by norm_num]; exact hCB.sub_const 2
    have y1 : Tendsto (fun w => (7 / etaQuotB21 w * etaQuotC21 w - 1) * (7 / etaQuotB21 w) +
        7 / etaQuotB21 w * etaQuotC21 w + 1) imTop (nhds 8) := by
      rw [show (8 : ℂ) = (7 - 1) * 0 + 7 + 1 by norm_num]
      exact (((hCB.sub_const 1).mul h7B).add hCB).add_const 1
    exact ⟨5, 8, Or.inl rfl, by norm_num, (x1.comp ha21).congr' (ev_imTop fun _ hz => by
        obtain ⟨⟨b, c⟩, _⟩ := c21_rep hz; dsimp [weierstrassX21]; rw [b, c]),
      (y1.comp ha21).congr' (ev_imTop fun _ hz => by
        obtain ⟨⟨b, c⟩, _⟩ := c21_rep hz; dsimp [weierstrassY21]; rw [b, c])⟩
  · have x2 : Tendsto (fun w => 7 / etaQuotB21 w * (1 / etaQuotC21 w) - 2)
        imTop (nhds (-2)) := by
      rw [show (-2 : ℂ) = 0 - 2 by norm_num]; exact h7C.sub_const 2
    have y2 : Tendsto (fun w => (7 / etaQuotB21 w * (1 / etaQuotC21 w) - 1) *
        (7 / etaQuotB21 w) + 7 / etaQuotB21 w * (1 / etaQuotC21 w) + 1)
        imTop (nhds 1) := by
      simpa using (((h7C.sub_const 1).mul h7B).add h7C).add_const 1
    exact ⟨-2, 1, Or.inr (Or.inr rfl), by norm_num, (x2.comp ha7).congr' (ev_imTop fun _ hz => by
        obtain ⟨_, ⟨b, c⟩, _⟩ := c21_rep hz; dsimp [weierstrassX21]; rw [b, c]),
      (y2.comp ha7).congr' (ev_imTop fun _ hz => by
        obtain ⟨_, ⟨b, c⟩, _⟩ := c21_rep hz; dsimp [weierstrassY21]; rw [b, c])⟩
  · have hY3 : Tendsto (fun w => (etaQuotB21 w * (1 / etaQuotC21 w) - 1) * etaQuotB21 w)
        imTop (nhds (-3)) := by
      simpa using (((hBC.const_mul (-3)).add (hBC.mul hCi')).sub (hCi'.const_mul 7)).congr'
        (ev_imTop fun w hw => show _ = (etaQuotB21 w * (1 / etaQuotC21 w) - 1) * etaQuotB21 w by
          have cn := (hBCa w hw).2.2.2; field_simp [cn]
          linear_combination -(weierstrass_equation_21 hw).1)
    have x3 : Tendsto (fun w => etaQuotB21 w * (1 / etaQuotC21 w) - 2)
        imTop (nhds (-1)) := by
      rw [show (-1 : ℂ) = 1 - 2 by norm_num]; exact hBC.sub_const 2
    have y3 : Tendsto (fun w => (etaQuotB21 w * (1 / etaQuotC21 w) - 1) * etaQuotB21 w +
        etaQuotB21 w * (1 / etaQuotC21 w) + 1) imTop (nhds (-1)) := by
      rw [show (-1 : ℂ) = -3 + 1 + 1 by norm_num]; exact (hY3.add hBC).add_const 1
    exact ⟨-1, -1, Or.inr (Or.inl rfl), by norm_num, (x3.comp ha3).congr' (ev_imTop fun _ hz => by
        obtain ⟨_, _, b, c⟩ := c21_rep hz; dsimp [weierstrassX21]; rw [b, c]),
      (y3.comp ha3).congr' (ev_imTop fun _ hz => by
        obtain ⟨_, _, b, c⟩ := c21_rep hz; dsimp [weierstrassY21]; rw [b, c])⟩
private lemma q_lift {G : ℂ → ℂ} {B : ℝ} {c : ℂ} (hG : ∀ z : ℂ, B < z.im → AnalAt ℂ G z)
    (hper : ∀ z : ℂ, B < z.im → G (z + 1) = G z)
    (hlim : Tendsto G imTop (nhds c)) :
    ∃ (Ψ : ℂ → ℂ) (B1 : ℝ), max B 1 ≤ B1 ∧ AnalAt ℂ Ψ 0 ∧ Ψ 0 = c ∧
      (∀ z : ℂ, B1 < z.im → Ψ (exp (2 * (pi : ℂ) * I * z)) = G z) ∧
      (∀ q : ℂ, 0 < ‖q‖ → ‖q‖ < Real.exp (-(2 * pi * B1)) →
        ∃ z : ℂ, B1 < z.im ∧ exp (2 * (pi : ℂ) * I * z) = q ∧
          Ψ q = G z ∧ (deriv G z = 0 → deriv Ψ q = 0)) := by
  have hper_n : ∀ n : ℕ, ∀ z : ℂ, B < z.im → G (z + (n : ℂ)) = G z := fun n => by
    induction n with
    | zero => intro z _; simp
    | succ n ih => intro z hz; push_cast; rw [← add_assoc, hper _ (by simp; linarith), ih z hz]
  have hper_z : ∀ k : ℤ, ∀ z : ℂ, B < z.im → G (z + (k : ℂ)) = G z := fun k z hz => by
    cases k with
    | ofNat n => simpa using hper_n n z hz
    | negSucc n =>
      simpa [Int.cast_negSucc, add_assoc] using (hper_n (n + 1) (z + Int.negSucc n)
        (by simp [Int.cast_negSucc]; linarith)).symm
  set B1 : ℝ := max B 1; set δ : ℝ := Real.exp (-(2 * pi * B1))
  have hpi : (2 : ℂ) * (pi : ℂ) * I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr pi_ne_zero)) I_ne_zero
  let zOf : ℂ → ℂ := fun q => log q / (2 * (pi : ℂ) * I)
  have hzOf_im : ∀ {q : ℂ}, q ≠ 0 → (zOf q).im = -Real.log ‖q‖ / (2 * pi) := fun {q} hq => by
    have : zOf q = ((log q).im / (2 * pi) : ℝ) +
        ((-Real.log ‖q‖ / (2 * pi) : ℝ) : ℂ) * I := mul_right_cancel₀ hpi (by
      have h2p : (2 * (pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr pi_ne_zero)
      dsimp [zOf]; rw [div_mcan _ hpi]
      have hre := (Complex.re_add_im (log q)).symm; rw [log_re] at hre; push_cast
      have h1 : ((log q).im : ℂ) / (2 * pi) * (2 * pi * I) = (log q).im * I := by field_simp [h2p]
      have h2 : -(Real.log ‖q‖ : ℂ) / (2 * pi) * I * (2 * pi * I) =
          -(Real.log ‖q‖ : ℂ) * I ^ 2 := by field_simp [h2p]
      linear_combination hre - h1 - h2 + (Real.log ‖q‖ : ℂ) * I_sq)
    rw [this, add_im, mul_im, I_re, I_im, mul_one, mul_zero, add_zero, ofReal_re,
      show (((log q).im / (2 * pi) : ℝ) : ℂ).im = 0 from ofReal_im _, zero_add]
  have hzOf_B : ∀ {q : ℂ}, q ≠ 0 → ‖q‖ < δ → B1 < (zOf q).im := fun {q} hq hlt => by
    rw [hzOf_im hq, lt_div_iff₀ (by positivity)]
    have := log_lt_log (norm_pos.mpr hq) hlt; rw [Real.log_exp] at this; linarith
  have hzOf_exp : ∀ {q : ℂ}, q ≠ 0 → exp (2 * (pi : ℂ) * I * zOf q) = q :=
    fun {q} hq => by dsimp [zOf]; rw [mul_dcan _ hpi, exp_log hq]
  let Ψ : ℂ → ℂ := fun q => if q = 0 then c else G (zOf q)
  have hΨ_eq : ∀ z : ℂ, B < z.im → Ψ (exp (2 * (pi : ℂ) * I * z)) = G z := by
    intro z hz; set q := exp (2 * (pi : ℂ) * I * z)
    have hq : q ≠ 0 := exp_ne_zero _; simp only [Ψ, if_neg hq]
    obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.mp (hzOf_exp hq)
    rw [show zOf q = z + (k : ℂ) from mul_left_cancel₀ hpi (by rw [mul_add]; linear_combination hk),
      hper_z k z hz]
  have hΨ_hd : ∀ {q0 : ℂ}, q0 ≠ 0 → ‖q0‖ < δ →
      HasDerivAt Ψ (deriv G (zOf q0) / (2 * (pi : ℂ) * I * q0)) q0 := fun {q0} hq0 hlt => by
    let loc : ℂ → ℂ := fun q => (log (q / q0) + log q0) / (2 * (pi : ℂ) * I)
    have hloc0 : loc q0 = zOf q0 := by simp [loc, zOf, div_self hq0]
    have hlog1 : HasDerivAt log 1 (q0 / q0) := by
      rw [div_self hq0]
      have h1s : (1 : ℂ) ∈ slitPlane := by simp
      have hsd := (Complex.hasStrictDerivAt_exp (log 1)).of_local_left_inverse
        (clog_contAt h1s) (exp_ne_zero _)
        (ev_mono (isOpen_slitPlane.mem_nhds h1s) fun u hu => exp_log (slitPlane_ne_zero hu))
      simpa [log_one, exp_zero] using hsd.hasDerivAt
    have hdv : HasDerivAt (fun q : ℂ => q / q0) (1 / q0) q0 := (hasDerivAt_id' (x :=
      q0)).div_const q0
    have hc : HasDerivAt (fun q => log (q / q0)) (1 * (1 / q0)) q0 :=
      HasDerivAt.comp (h := fun q : ℂ => q / q0) q0 hlog1 hdv
    have hdl : HasDerivAt loc (1 / (2 * (pi : ℂ) * I * q0)) q0 := by
      have h1 := (hc.add_const (log q0)).div_const (2 * (pi : ℂ) * I)
      rwa [show 1 * (1 / q0) / (2 * (pi : ℂ) * I) = 1 / (2 * (pi : ℂ) * I * q0) by
          rw [one_mul, div_div, mul_comm q0]] at h1
    have hB0 : B < (loc q0).im := hloc0 ▸ lt_of_le_of_lt (le_max_left B 1) (hzOf_B hq0 hlt)
    refine (by simpa [hloc0, div_eq_mul_inv] using
        (hG _ hB0).differentiableAt.hasDerivAt.comp q0 hdl : HasDerivAt (G ∘ loc) _
          q0).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hq0,
      hdl.continuousAt.eventually ((isOpen_lt cont_const continuous_im).mem_nhds hB0)]
      with q hq hBq
    have hexp : exp (2 * (pi : ℂ) * I * loc q) = q := by
      dsimp [loc]; rw [mul_dcan _ hpi, exp_add, exp_log (div_ne_zero hq hq0),
        exp_log hq0, div_mcan _ hq0]
    change Ψ q = G (loc q); rw [← hΨ_eq (loc q) hBq, hexp]
  have hΨ_cont : ContinuousAt Ψ 0 := continuousAt_iff.mpr fun ε hε => by
    have he := hlim.eventually (ball_mem_nhds c hε)
    rw [eventually_comap, eventually_atTop] at he; obtain ⟨M, hM⟩ := he
    refine ⟨min δ (Real.exp (-(2 * pi * max M B1))), lt_min (exp_pos _) (exp_pos _),
      fun {q} hq => ?_⟩
    simp only [dist_zero_right] at hq
    by_cases hq0 : q = 0
    · simp [Ψ, hq0, hε]
    · simp only [Ψ, if_neg hq0]; refine hM (zOf q).im ?_ _ rfl
      rw [hzOf_im hq0, le_div_iff₀ (by positivity)]
      have := log_lt_log (norm_pos.mpr hq0) (lt_of_lt_of_le hq (min_le_right _ _))
      rw [Real.log_exp] at this
      have hmb : M * (2 * pi) ≤ max M B1 * (2 * pi) := mul_le_R (le_max_left M B1) (by positivity)
      linarith
  have hΨ_an : AnalAt ℂ Ψ 0 := analAt_of_diff <| by
    have hd0 := (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      (ev_nhdsW.mpr (ev_mono (ball_mem_nhds 0 (exp_pos (-2 * pi * B1)))
        fun q hq hq0 => (hΨ_hd hq0 (by simpa using hq)).differentiableAt)) hΨ_cont).differentiableAt
    exact ev_mono (ball_mem_nhds 0 (exp_pos (-2 * pi * B1)))
      fun q hq =>
      if h : q = 0 then h ▸ hd0 else (hΨ_hd h (by simpa using hq)).differentiableAt
  exact ⟨Ψ, B1, le_rfl, hΨ_an, by simp [Ψ],
    fun z hz => hΨ_eq z (lt_of_le_of_lt (le_max_left B 1) hz),
    fun q hqp hlt => let hq := norm_pos.mp hqp
      ⟨zOf q, hzOf_B hq hlt, hzOf_exp hq, by simp [Ψ, if_neg hq],
        fun hd => by rw [(hΨ_hd hq hlt).deriv, hd, zero_div]⟩⟩
private lemma q_laurent {G : ℂ → ℂ} {B : ℝ} {c : ℂ} (hG : ∀ z : ℂ, B < z.im → AnalAt ℂ G z)
    (hper : ∀ z : ℂ, B < z.im → G (z + 1) = G z)
    (hlim : Tendsto G imTop (nhds c)) :
    ∃ c1 : ℂ, Tendsto
      (fun z : ℂ => (G z - c) / exp (2 * (pi : ℂ) * I * z))
      imTop (nhds c1) := by
  obtain ⟨Ψ, B1, _, han0, hΨ0, hΨeq, _⟩ := q_lift hG hper hlim; refine ⟨deriv Ψ 0, ?_⟩
  have hslope : Tendsto (fun q : ℂ => (Ψ q - c) / q)
      (nhdsWithin 0 {0}ᶜ) (nhds (deriv Ψ 0)) := by
    have hs := hasDerivAt_iff_tendsto_slope.mp han0.differentiableAt.hasDerivAt
    exact hs.congr fun q => by simp [slope_def_field, hΨ0]
  have hq_ne : Tendsto (fun z : ℂ => exp (2 * (pi : ℂ) * I * z))
      imTop (nhdsWithin 0 {0}ᶜ) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ q_lim_zero
      (ev_all fun _ => exp_ne_zero _)
  refine (hslope.comp hq_ne).congr' ?_; rw [EventuallyEq, eventually_comap, eventually_atTop]
  exact ⟨B1 + 1, fun y hy z hz => by simp [comp_apply, hΨeq z (by linarith)]⟩
private lemma local_inj {f : ℂ → ℂ} {w : ℂ} (hf : AnalAt ℂ f w) (hd : deriv f w ≠ 0) :
    ∃ r > (0 : ℝ), Set.InjOn f (ball w r) ∧
      ∀ z ∈ ball w r, deriv f z ≠ 0 := by
  have hpos : 0 < ‖deriv f w‖ := norm_pos.mpr hd; have hsd := hf.hasStrictDerivAt
  have ho := Asymptotics.isLittleO_iff.mp hsd.isLittleO (half_pos hpos); rw [ev_nhds_iff] at ho
  obtain ⟨r1, hr1, hbd⟩ := ho
  have hd_ev : ∀ᶠ z in nhds w, deriv f z ≠ 0 := hf.deriv.continuousAt.eventually_ne hd
  rw [ev_nhds_iff] at hd_ev; obtain ⟨r2, hr2, hdr⟩ := hd_ev
  refine ⟨min r1 r2, lt_min hr1 hr2, fun z1 hz1 z2 hz2 hfeq => ?_,
    fun z hz => hdr (ball_subset_ball (min_le_right _ _) hz)⟩
  have hp : dist (z1, z2) (w, w) < r1 :=
    max_lt (ball_subset_ball (min_le_left _ _) hz1) (ball_subset_ball (min_le_left _ _) hz2)
  have hb := hbd hp
  simp only [hfeq, sub_self, zero_sub, norm_neg, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul, norm_mul] at hb
  rw [mul_comm ‖z1 - z2‖] at hb; by_contra hne
  have hzn : 0 < ‖z1 - z2‖ := norm_pos.mpr (sub_ne_zero.mpr hne); nlinarith
private lemma root_split {f : ℂ → ℂ} {z0 : ℂ} (hf : AnalAt ℂ f z0)
    (hd0 : deriv f z0 = 0) (hne : meromorphicOrderAt (fun z => f z - f z0) z0 ≠ ⊤)
    {r : ℝ} (hr : 0 < r) :
    ∃ ε > (0 : ℝ), ∀ b : ℂ, 0 < ‖b - f z0‖ → ‖b - f z0‖ < ε →
      ∃ z1 ∈ ball z0 r, ∃ z2 ∈ ball z0 r, z1 ≠ z2 ∧ f z1 = b ∧ f z2 = b := by
  have hsub : AnalAt ℂ (fun z => f z - f z0) z0 := hf.sub an_const
  obtain ⟨m, hm⟩ : ∃ m : ℕ, meromorphicOrderAt (fun z => f z - f z0) z0 = (m : ℤ) := by
    have hnn := hsub.meromorphicOrderAt_nonneg
    lift meromorphicOrderAt (fun z => f z - f z0) z0 to ℤ using hne with k hk
    lift k to ℕ using (by exact_mod_cast (hk ▸ hnn : (0 : WithTop ℤ) ≤ k)); exact ⟨k, rfl⟩
  obtain ⟨g, hga, hgz, hfg⟩ := (ord_int hsub.meromorphicAt).mp hm
  have hfg' : ∀ᶠ z in nhds z0, f z - f z0 = (z - z0) ^ m * g z := by
    refine (ev_nhdsW.mp hfg).mono fun z hz => ?_
    by_cases h : z = z0
    · subst h; cases m with
      | zero => exact False.elim (hgz (lim_uniq hga.continuousAt.continuousWithinAt
          ((show Tendsto (fun w => f w - f z) (nhdsWithin z {z}ᶜ) (nhds 0) by
            have h : Tendsto (fun w => f w - f z) (nhdsWithin z {z}ᶜ) (nhds (f z - f z)) :=
              hsub.continuousAt.continuousWithinAt
            rwa [sub_self] at h).congr'
            (hfg.mono fun _ hw => by simpa using hw))))
      | succ n => simp [zero_pow (Nat.succ_ne_zero n)]
    · simpa [zpow_natCast] using hz h
  have hm2 : 2 ≤ m := by
    rcases m with _ | _ | _
    · exact (hgz (by simpa using hfg'.self_of_nhds.symm)).elim
    · have h1 := ((hasDerivAt_id z0).sub_const z0).mul hga.differentiableAt.hasDerivAt
      have h2 := (h1.congr_of_eventuallyEq (hfg'.mono fun z hz => by simpa using hz)).unique
        (hf.differentiableAt.hasDerivAt.sub_const (f z0))
      exact (hgz (by simpa [hd0] using h2)).elim
    · omega
  have hm_ne : (m : ℂ) ≠ 0 := cast_ne_zero.mpr ((by omega : ∀ k, 2 ≤ k → k ≠ 0) m hm2)
  have hlog : AnalAt ℂ (fun z => log (g z / g z0)) z0 := by
    have hq : AnalAt ℂ (fun z => g z / g z0) z0 := hga.div an_const hgz
    have hsl : g z0 / g z0 ∈ slitPlane := by simp [div_self hgz]
    exact AnalyticAt.comp (g := log) (f := fun z => g z / g z0)
      (clog_analytic hsl) hq
  have hca : AnalAt ℂ (fun z => exp (log (g z / g z0) / (m : ℂ))) z0 :=
    analyticAt_cexp.comp (hlog.div an_const hm_ne)
  let ψ : ℂ → ℂ := fun z => (z - z0) * exp (log (g z / g z0) / (m : ℂ))
  have hψa : AnalAt ℂ ψ z0 := (analyticAt_id.sub an_const).mul hca
  have hψd : HasDerivAt ψ 1 z0 := by
    have hd1 : HasDerivAt (fun z => z - z0) 1 z0 := by simpa using (hasDerivAt_id z0).sub_const z0
    have h := hd1.mul hca.differentiableAt.hasDerivAt
    have h1 : (1 : ℂ) = 1 * exp (log (g z0 / g z0) / (m : ℂ)) +
        (z0 - z0) * deriv (fun z => exp (log (g z / g z0) / (m : ℂ))) z0 := by
      rw [div_self hgz, log_one, zero_div, exp_zero, sub_self]; ring
    exact h1.symm ▸ h
  obtain ⟨r1, hr1, hfr1⟩ := ev_nhds_iff.mp
    ((hfg'.and (hga.continuousAt.eventually_ne hgz)).mono fun z ⟨hz,
      hgn⟩ => show f z = f z0 + g z0 * ψ z ^ m by
      simp only [ψ, mul_pow, ← exp_nat_mul, mul_dcan _ hm_ne,
        exp_log (div_ne_zero hgn hgz), eq_add_of_sub_eq' hz]; field_simp [hgz])
  obtain ⟨r2, hr2, _, _⟩ := local_inj hψa (by rw [hψd.deriv]; exact one_ne_zero)
  have hψ0 : ψ z0 = 0 := by simp [ψ]
  have hψs : HasStrictDerivAt ψ 1 z0 := by rw [← hψd.deriv]; exact hψa.hasStrictDerivAt
  obtain ⟨δ, hδ, hsurj⟩ : ∃ δ > (0 : ℝ), ball (ψ z0) δ ⊆
      ψ '' ball z0 (min r (min r1 r2)) :=
    Metric.mem_nhds_iff.mp (hψs.map_nhds_eq one_ne_zero ▸
      image_mem_map (ball_mem_nhds z0 (lt_min hr (lt_min hr1 hr2))))
  refine ⟨‖g z0‖ * δ ^ m, mul_pos (norm_pos.mpr hgz) (pow_pos hδ m), fun b hbp hblt => ?_⟩
  let u1 : ℂ := exp (log ((b - f z0) / g z0) / (m : ℂ))
  let ζ : ℂ := exp (2 * (pi : ℂ) * I / (m : ℂ))
  have hu1m : u1 ^ m = (b - f z0) / g z0 := by
    simp only [u1, ← exp_nat_mul, mul_dcan _ hm_ne, exp_log (div_ne_zero (norm_pos.mp hbp) hgz)]
  have hζm : ζ ^ m = 1 := by simp only [ζ, ← exp_nat_mul, mul_dcan _ hm_ne, exp_two_pi_mul_I]
  have hu1lt : ‖u1‖ < δ := not_le.mp fun hge => not_le.mpr hblt <| by
    have := pow_le_pow_left₀ hδ.le hge m
    rwa [← norm_pow, hu1m, norm_div, le_div_iff₀ (norm_pos.mpr hgz), mul_comm] at this
  have hζ1 : ‖ζ‖ = 1 := by
    simpa only [ζ, show 2 * (pi : ℂ) * I / (m : ℂ) = ((2 * pi / m : ℝ) : ℂ) * I
      by push_cast; ring] using Complex.norm_exp_ofReal_mul_I (2 * pi / m)
  obtain ⟨z1, hz1, hψ1⟩ := hsurj (by simpa [hψ0] using hu1lt : u1 ∈ ball (ψ z0) δ)
  obtain ⟨z2, hz2, hψ2⟩ := hsurj (by simpa [hψ0, norm_mul,
    hζ1] using hu1lt : ζ * u1 ∈ ball (ψ z0) δ)
  have hζne : ζ ≠ 1 := fun h1 => by
    obtain ⟨k, hk⟩ := exp_eq_one_iff.mp h1
    have hpi : (2 : ℂ) * (pi : ℂ) * I ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr pi_ne_zero)) I_ne_zero
    have hc : (1 : ℂ) = (k : ℂ) * (m : ℂ) := mul_left_cancel₀ hpi (by
      have h' : 2 * (pi : ℂ) * I / (m : ℂ) * (m : ℂ) =
          (k : ℂ) * (2 * (pi : ℂ) * I) * (m : ℂ) := congrArg (· * (m : ℂ)) hk
      rw [div_mcan _ hm_ne] at h'; linear_combination h')
    have hk1 : (1 : ℤ) = k * (m : ℤ) := by exact_mod_cast hc
    rcases isUnit_iff.mp ⟨⟨(m : ℤ), k, by linarith, hk1.symm⟩, rfl⟩ with h | h <;>
      (dsimp only at h; omega)
  have hfb : ∀ {z}, z ∈ ball z0 (min r (min r1 r2)) → ψ z ^ m = (b - f z0) / g z0 → f z = b :=
    fun hz hm' => by rw [hfr1 (lt_of_lt_of_le hz ((min_le_right _ _).trans (min_le_left _ _))),
      hm', mul_dcan _ hgz, add_sub_cancel]
  exact ⟨z1, ball_subset_ball (min_le_left _ _) hz1, z2, ball_subset_ball (min_le_left _ _) hz2,
    fun he => hζne (mul_right_cancel₀ (exp_ne_zero _)
      ((hψ2.symm.trans (he ▸ hψ1)).trans (one_mul u1).symm)),
    hfb hz1 (hψ1.symm ▸ hu1m), hfb hz2 (by rw [hψ2, mul_pow, hζm, one_mul, hu1m])⟩
private lemma inf_subseq {P : ℕ → Prop} (h : {n : ℕ | P n}.Infinite) :
    ∃ emb : ℕ → ℕ, StrictMono emb ∧ ∀ k, P (emb k) := by
  let emb : ℕ → ℕ := fun k => Nat.rec h.nonempty.choose (fun _ prev => (h.exists_gt prev).choose) k
  refine ⟨emb, strictMono_nat_of_lt_succ fun k => (h.exists_gt (emb k)).choose_spec.2, fun k => ?_⟩
  cases k with
  | zero => exact h.nonempty.choose_spec
  | succ n => exact (h.exists_gt (emb n)).choose_spec.1
private lemma open_map_at {f : ℂ → ℂ} {z0 : ℂ} (hf : AnalAt ℂ f z0)
    (hne : meromorphicOrderAt (fun z => f z - f z0) z0 ≠ ⊤) {r : ℝ} (hr : 0 < r) :
    ∃ ε > (0 : ℝ), ∀ {b : ℂ}, b ∈ ball (f z0) ε →
      ∃ z ∈ ball z0 r, f z = b := by
  by_cases hd : deriv f z0 = 0
  · obtain ⟨ε, hε, hsp⟩ := root_split hf hd hne hr; refine ⟨ε, hε, fun {b} hb => ?_⟩
    by_cases h : b = f z0
    · exact ⟨z0, mem_ball_self hr, h.symm⟩
    · obtain ⟨z1, hz1, _, _, _, h1, _⟩ := hsp b (norm_pos.mpr (sub_ne_zero.mpr h))
        (by rwa [mem_ball, d_norm] at hb)
      exact ⟨z1, hz1, h1⟩
  · let L : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 (deriv f z0) hd)
    have hsf : HasStrictFDerivAt f (L : ℂ →L[ℂ] ℂ) z0 := by
      have heq : (L : ℂ →L[ℂ] ℂ) = ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv f z0) :=
        ContinuousLinearMap.ext fun x => by simp [L, ContinuousLinearEquiv.unitsEquivAut]
      rw [heq]; exact hf.hasStrictDerivAt.hasStrictFDerivAt
    have hmap : map f (nhds z0) = nhds (f z0) := hsf.map_nhds_eq_of_equiv
    have himg : f '' ball z0 r ∈ nhds (f z0) := by
      rw [← hmap]; exact image_mem_map (ball_mem_nhds z0 hr)
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp himg; exact ⟨ε, hε, fun hb => hsub hb⟩
private lemma compl_preconn (S : Finset ℂ) : IsPreconnected (S : Set ℂ)ᶜ :=
  fun U V hU hV hsub ⟨x, hxS, hxU⟩ ⟨y, hyS, hyV⟩ => by
    by_cases hxy : x = y; · exact ⟨x, hxS, hxU, hxy ▸ hyV⟩
    have hd : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
    let f : ℂ → ℝ := fun z =>
      let u := (z - x) / (y - x); u.im / (u.re * (1 - u.re))
    let t : ℝ := if h : S.Nonempty then (S.image f).max' (h.image f) + 1 else 0
    let γ : ℝ → ℂ := fun s => x + ((s : ℂ) + ↑(t * s * (1 - s)) * I) * (y - x)
    have hγc : Continuous γ := by dsimp only [γ]; fun_prop
    have hγS : γ '' Set.Icc 0 1 ⊆ (S : Set ℂ)ᶜ := by
      rintro _ ⟨s, ⟨hs0, hs1⟩, rfl⟩ hmem
      rcases hs0.eq_or_lt with rfl | hs0; · exact hxS (by simpa [γ] using hmem)
      rcases hs1.eq_or_lt with rfl | hs1; · exact hyS (by simpa [γ] using hmem)
      have hu : (γ s - x) / (y - x) = (s : ℂ) + ↑(t * s * (1 - s)) * I := by
        dsimp only [γ]; rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hd]
      have hft : f (γ s) = t := by
        have hsp : s * (1 - s) ≠ 0 := mul_ne_zero hs0.ne' (sub_pos.mpr hs1).ne'
        simp only [f, hu, add_re, add_im, ofReal_re, ofReal_im,
          mul_re, mul_im, I_re, I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
        field_simp [hsp]
      have hne : S.Nonempty := ⟨γ s, hmem⟩
      have hle : f (γ s) ≤ (S.image f).max' (hne.image f) :=
        Finset.le_max' _ _ (mem_image_of_mem f hmem)
      have ht : t = (S.image f).max' (hne.image f) + 1 := dif_pos hne; linarith
    obtain ⟨w, hw, hwUV⟩ := (isPreconnected_Icc.image γ hγc.continuousOn) U V hU hV
      (hγS.trans hsub) ⟨x, ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [γ]⟩, hxU⟩
      ⟨y, ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [γ]⟩, hyV⟩
    exact ⟨w, hγS hw, hwUV⟩
private lemma sl2_proper_disc {K1 K2 : Set ℂ} (hK1 : IsCompact K1) (hK2 : IsCompact K2)
    (hu1 : K1 ⊆ UHP) (hu2 : K2 ⊆ UHP) :
    {γ : SL2 | ∃ z ∈ K1, moebius γ z ∈ K2}.Finite := by
  by_cases hne : K1.Nonempty ∧ K2.Nonempty
  · obtain ⟨z1, hz1, hmin1⟩ := hK1.exists_isMinOn hne.1 continuous_im.continuousOn
    obtain ⟨z2, hz2, hmin2⟩ := hK2.exists_isMinOn hne.2 continuous_im.continuousOn
    obtain ⟨R1, hR1⟩ := hK1.isBounded.subset_closedBall 0
    obtain ⟨R2, hR2⟩ := hK2.isBounded.subset_closedBall 0; set m : ℝ := min z1.im z2.im
    have hm : 0 < m := lt_min (hu1 hz1) (hu2 hz2); set R : ℝ := max 1 (max R1 R2)
    have hlin : ∀ {z : ℂ} (u v : ℤ) {M : ℝ}, m ≤ z.im → ‖z‖ ≤ R → 0 ≤ M →
        ‖(u : ℂ) * z + (v : ℂ)‖ ≤ M → |u| ≤ Nat.ceil (M / m) ∧ |v| ≤ Nat.ceil (M + M / m * R) := by
      intro z u v M hzi hzr _ hle
      have him : |(u : ℝ)| * z.im ≤ M := by
        simpa [abs_mul, abs_of_pos (lt_of_lt_of_le hm hzi)] using (abs_im_le_norm _).trans hle
      have hu : |(u : ℝ)| ≤ M / m := (le_div_iff₀ hm).mpr
        ((mul_le_L hzi (abs_nonneg _)).trans him)
      have h1 := norm_sub_le ((u : ℂ) * z + (v : ℂ)) ((u : ℂ) * z)
      rw [add_sub_cancel_left, norm_mul, Complex.norm_intCast, Complex.norm_intCast] at h1
      have hv := h1.trans (add_le_add hle (mul_le_mul hu hzr (norm_nonneg _) (by positivity)))
      exact ⟨by exact_mod_cast (show ((|u| : ℤ) : ℝ) ≤ (Nat.ceil (M / m) : ℤ) by
                  simpa [Int.cast_abs] using hu.trans (Nat.le_ceil _)),
             by exact_mod_cast (show ((|v| : ℤ) : ℝ) ≤ (Nat.ceil (M + M / m * R) : ℤ) by
                  simpa [Int.cast_abs] using hv.trans (Nat.le_ceil _))⟩
    set C1 : ℝ := sqrt (R / m)
    set B : ℕ := max (max (Nat.ceil (C1 / m)) (Nat.ceil (C1 + C1 / m * R)))
      (max (Nat.ceil (R * C1 / m)) (Nat.ceil (R * C1 + R * C1 / m * R)))
    let box := Finset.Icc (-(B : ℤ)) B
    refine (((Set.finite_univ : (Set.univ : Set (Fin 2 → Fin 2 → box)).Finite).image
      (fun f : Fin 2 → Fin 2 → box => fun i j => (f i j).1)).preimage
      (fun _ _ _ _ h => sub_ext (Matrix.ext fun i j => congr_fun (congr_fun h i) j))).subset ?_
    rintro (γ : SL2) ⟨z, hzK1, hgzK2⟩; have hzi : m ≤ z.im := (min_le_left _ _).trans (hmin1 hzK1)
    have hgzi : m ≤ (moebius γ z).im := (min_le_right _ _).trans (hmin2 hgzK2)
    have hzr : ‖z‖ ≤ R :=
      (by simpa using hR1 hzK1 : ‖z‖ ≤ R1).trans ((le_max_left _ _).trans (le_max_right _ _))
    have hgzr : ‖moebius γ z‖ ≤ R :=
      (by simpa using hR2 hgzK2 : _ ≤ R2).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hcd : ‖(γ 1 0 : ℂ) * z + (γ 1 1 : ℂ)‖ ≤ C1 := Real.le_sqrt_of_sq_le <| by
      have him := moeb_im γ z; rw [normSq_eq_norm_sq] at him; rw [him] at hgzi; rw [le_div_iff₀ hm]
      have h1 := (le_div_iff₀ (sq_pos_of_pos (norm_pos.mpr (mb_den γ (hu1 hzK1))))).mp hgzi
      have h2 := (Complex.im_le_norm z).trans hzr; nlinarith
    have hab : ‖(γ 0 0 : ℂ) * z + (γ 0 1 : ℂ)‖ ≤ R * C1 := by
      rw [show (γ 0 0 : ℂ) * z + (γ 0 1 : ℂ) = moebius γ z * ((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ)) from
        (div_mcan _ (mb_den γ (hu1 hzK1))).symm, norm_mul]
      exact mul_le_mul hgzr hcd (norm_nonneg _) (by positivity)
    obtain ⟨h10, h11⟩ := hlin (γ 1 0) (γ 1 1) hzi hzr (sqrt_nonneg _) hcd
    obtain ⟨h00, h01⟩ := hlin (γ 0 0) (γ 0 1) hzi hzr (by positivity) hab
    refine ⟨fun i j => ⟨γ i j, Finset.mem_Icc.mpr (abs_le.mp ?_)⟩, Set.mem_univ _, rfl⟩
    fin_cases i <;> fin_cases j
    · exact h00.trans (Int.ofNat_le.mpr ((le_max_left _ _).trans (le_max_right _ _)))
    · exact h01.trans (Int.ofNat_le.mpr ((le_max_right _ _).trans (le_max_right _ _)))
    · exact h10.trans (Int.ofNat_le.mpr ((le_max_left _ _).trans (le_max_left _ _)))
    · exact h11.trans (Int.ofNat_le.mpr ((le_max_right _ _).trans (le_max_left _ _)))
  · exact Set.finite_empty.subset fun _ ⟨z, h1, h2⟩ => hne ⟨⟨z, h1⟩, ⟨_, h2⟩⟩
private lemma cpt_3p {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) {f : ℂ → ℂ} (hf : ContinuousOn f UHP)
    (hinv : ∀ γ ∈ Gamma0 (3 * p), ∀ z ∈ UHP, f (moebius γ z) = f z)
    (h0_top : Tendsto (fun z => ‖f z‖) imTop atTop)
    (c : Fin 4 → ℂ)
    (hcusp : ∀ j : Fin 4, j ≠ 0 → Tendsto (fun z => f (moebius (cRep p j) z)) imTop (nhds (c j)) ∨
      Tendsto (fun z => ‖f (moebius (cRep p j) z)‖) imTop atTop) :
    (∀ (u : ℕ → ℂ) (a : ℂ), (∀ j : Fin 4, j ≠ 0 → a ≠ c j) →
      (∀ n, u n ∈ UHP) → Tendsto (fun n => f (u n)) atTop (nhds a) →
      ∃ (w : ℂ) (φ : ℕ → ℕ) (γ : ℕ → SL2), w ∈ UHP ∧ StrictMono φ ∧ (∀ n, γ n ∈ Gamma0 (3 * p)) ∧
        Tendsto (fun n => moebius (γ n) (u (φ n))) atTop (nhds w)) ∧
    (∀ B0 : ℝ, ∃ M > (0 : ℝ), ∀ u ∈ UHP, M < ‖f u‖ →
      ∃ (j : Fin 4) (w : ℂ) (γ : SL2), γ ∈ Gamma0 (3 * p) ∧ B0 < w.im ∧
        moebius γ u = moebius (cRep p j) w ∧ (j = 0 ∨ ¬ Tendsto (fun z => f (moebius (cRep p j) z))
          imTop (nhds (c j)))) := by
  have hcusp0 : ∀ j : Fin 4, (j ≠ 0 ∧ Tendsto (fun z => f (moebius (cRep p j) z))
        imTop (nhds (c j))) ∨
      Tendsto (fun z => ‖f (moebius (cRep p j) z)‖)
        imTop atTop := fun j =>
    if h : j = 0 then Or.inr (by subst h; simpa [cRep, mb_1] using h0_top)
    else (hcusp j h).imp (⟨h, ·⟩) id
  refine ⟨fun u a hane hu hfl => ?_, fun B0 => ?_⟩
  · have hδj : ∀ j : Fin 4, ∃ (B δ : ℝ), 0 < δ ∧ ∀ w : ℂ, B ≤ w.im →
        δ ≤ ‖f (moebius (cRep p j) w) - a‖ := fun j => by
      rcases hcusp0 j with ⟨hj, htj⟩ | htj
      · set δ := ‖c j - a‖ / 2
        have hδ : 0 < δ := half_pos (norm_pos.mpr (sub_ne_zero.mpr (hane j hj).symm))
        have he := htj.eventually (ball_mem_nhds (c j) hδ)
        rw [eventually_comap, eventually_atTop] at he; obtain ⟨B, hB⟩ := he
        refine ⟨B, δ, hδ, fun w hw => ?_⟩
        have h1 : ‖f (moebius (cRep p j) w) - c j‖ < δ := by simpa [d_norm] using hB w.im hw w rfl
        have h2 := norm_sub_norm_le (c j - a) (c j - f (moebius (cRep p j) w))
        rw [norm_sub_rev (c j) (f _), show (c j - a) - (c j - f (moebius (cRep p j) w)) =
          f (moebius (cRep p j) w) - a by ring] at h2; dsimp [δ] at h1 ⊢; linarith
      · have he := htj.eventually (mem_atTop (‖a‖ + 1))
        rw [eventually_comap, eventually_atTop] at he; obtain ⟨B, hB⟩ := he
        exact ⟨B, 1, one_pos, fun w hw => by
          linarith [hB w.im hw w rfl, norm_sub_norm_le (f (moebius (cRep p j) w)) a]⟩
    set B : ℝ := max 1 ((univ.image fun j : Fin 4 => (hδj j).choose).max' (by simp))
    set δ : ℝ := (univ.image fun j : Fin 4 => (hδj j).choose_spec.choose).min' (by simp)
    have hδp : 0 < δ := by
      obtain ⟨j, _,
        hj⟩ := mem_image.mp (min'_mem (univ.image fun j : Fin 4 => (hδj j).choose_spec.choose) (by
        simp))
      change 0 < (univ.image fun j : Fin 4 => (hδj j).choose_spec.choose).min' _; rw [← hj]
      exact (hδj j).choose_spec.choose_spec.1
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hfl.eventually (ball_mem_nhds a hδp))
    have hrep := fun n => strip_3p hp hp3 (hu n)
    obtain ⟨j0, hinf⟩ := Finite.exists_infinite_fiber (fun n : ℕ => (hrep (n + N)).choose)
    obtain ⟨emb, hemb_mono, hemb_mem⟩ := inf_subseq (infinite_coe_iff.mp hinf)
    let K : Set ℂ := Set.Icc (-(3 * (p : ℝ))) (3 * (p : ℝ)) ×ℂ Set.Icc (sqrt 3 / 2) B
    have hwK : ∀ k : ℕ, (hrep (emb k + N)).choose_spec.choose ∈ K := fun k => by
      have sp := (hrep (emb k + N)).choose_spec.choose_spec.choose_spec
      refine ⟨abs_le.mp sp.2.1, sp.2.2.1, not_lt.mp fun hgt => ?_⟩
      set j := (hrep (emb k + N)).choose
      have h1 : ‖f (u (emb k + N)) - a‖ < δ := by simpa [d_norm] using hN _ (le_add_left N _)
      rw [← hinv _ sp.2.2.2.1 _ (hu _), sp.2.2.2.2] at h1
      have h2 := (hδj j).choose_spec.choose_spec.2 _ (((Finset.le_max' _ _
        (mem_image_of_mem (fun i => (hδj i).choose) (mem_univ j))).trans
        (le_max_right _ _)).trans hgt.le)
      linarith [Finset.min'_le _ _ (mem_image_of_mem (fun i => (hδj i).choose_spec.choose)
        (mem_univ j))]
    obtain ⟨w0, hw0, ψ, hψ,
      hlim⟩ := (isCompact_Icc.reProdIm isCompact_Icc : IsCompact K).tendsto_subseq hwK
    have hw0u : w0 ∈ UHP := lt_of_lt_of_le (by positivity) hw0.2.1
    refine ⟨moebius (cRep p j0) w0, fun k => emb (ψ k) + N,
      fun k => (hrep (emb (ψ k) + N)).choose_spec.choose_spec.choose, mb_mem _ hw0u,
      fun _ _ hab => Nat.add_lt_add_right (hemb_mono (hψ hab)) N,
      fun k => (hrep (emb (ψ k) + N)).choose_spec.choose_spec.choose_spec.2.2.2.1,
      ((mb_an (cRep p j0) hw0u).continuousAt.tendsto.comp hlim).congr fun k => ?_⟩
    have hj : (hrep (emb (ψ k) + N)).choose = j0 := hemb_mem (ψ k)
    exact (congrArg (fun i => moebius (cRep p i) _) hj.symm).trans
      (hrep (emb (ψ k) + N)).choose_spec.choose_spec.choose_spec.2.2.2.2.symm
  · have hfb : ∀ j : Fin 4, ∃ (Bj Mj : ℝ), ∀ w : ℂ, Bj ≤ w.im → j ≠ 0 →
        Tendsto (fun z => f (moebius (cRep p j) z))
          imTop (nhds (c j)) →
        ‖f (moebius (cRep p j) w)‖ ≤ Mj := fun j => by
      by_cases h : j ≠ 0 ∧ Tendsto (fun z => f (moebius (cRep p j) z))
          imTop (nhds (c j))
      · have he := h.2.eventually (ball_mem_nhds (c j) one_pos)
        rw [eventually_comap, eventually_atTop] at he; obtain ⟨Bj, hBj⟩ := he
        exact ⟨Bj, ‖c j‖ + 1, fun w hw _ _ => by
          have : ‖f (moebius (cRep p j) w) - c j‖ < 1 := by simpa [d_norm] using hBj w.im hw w rfl
          linarith [norm_sub_norm_le (f (moebius (cRep p j) w)) (c j)]⟩
      · exact ⟨0, 0, fun _ _ h1 h2 => False.elim (h ⟨h1, h2⟩)⟩
    set B1 : ℝ := max (max B0 1) ((univ.image fun j : Fin 4 => (hfb j).choose).max' (by simp))
    let K : Set ℂ := Set.Icc (-(3 * (p : ℝ))) (3 * (p : ℝ)) ×ℂ Set.Icc (sqrt 3 / 2) B1
    have hKu : K ⊆ UHP := fun _ hw => lt_of_lt_of_le (by positivity) hw.2.1
    have hKm : ∀ j : Fin 4, ∃ Mj : ℝ, ∀ w ∈ K, ‖f (moebius (cRep p j) w)‖ ≤ Mj := fun j =>
      (isCompact_Icc.reProdIm isCompact_Icc).exists_bound_of_continuousOn fun w hw =>
        (hf _ (mb_mem _ (hKu hw))).comp
          (mb_an _ (hKu hw)).continuousAt.continuousWithinAt
          (fun _ hv => mb_mem _ (hKu hv))
    set M : ℝ :=
      max 1 (max ((univ.image fun j : Fin 4 => (hfb j).choose_spec.choose).max' (by simp))
      ((univ.image fun j : Fin 4 => (hKm j).choose).max' (by simp)))
    refine ⟨M, lt_of_lt_of_le one_pos (le_max_left _ _), fun u hu hgt => ?_⟩
    obtain ⟨j, w, γ, _, hre, him, hγ, heq⟩ := strip_3p hp hp3 hu; rw [← hinv γ hγ u hu, heq] at hgt
    have hwB : B1 < w.im := not_le.mp fun hle => not_le.mpr hgt
      (((hKm j).choose_spec w ⟨abs_le.mp hre, him, hle⟩).trans
        (((Finset.le_max' _ _ (mem_image_of_mem (fun i => (hKm i).choose)
          (mem_univ j))).trans (le_max_right _ _)).trans (le_max_right _ _)))
    refine ⟨j, w, γ, hγ, lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hwB, heq, ?_⟩
    exact (em (j = 0)).imp id fun hj htj => not_le.mpr hgt (((hfb j).choose_spec.choose_spec w
      (((Finset.le_max' _ _ (mem_image_of_mem (fun i => (hfb i).choose)
        (mem_univ j))).trans (le_max_right _ _)).trans hwB.le) hj htj).trans
      (((Finset.le_max' _ _ (mem_image_of_mem (fun i => (hfb i).choose_spec.choose)
        (mem_univ j))).trans (le_max_left _ _)).trans (le_max_right _ _)))

/-- Every admissible `f` on `X₀(6)` has a `Γ₀(6)`-modular cube root. -/
theorem cubeRoot_modular_on_X0_6 {f : ℂ → ℂ}
    (hmod : IsModularFunctionFor (CongruenceSubgroup.Gamma0 (3 * 2)) f)
    (hcusp : HasNoCuspZerosOrPoles f)
    (hdiv : HasTripleDegreeZeroDivisor (CongruenceSubgroup.Gamma0 (3 * 2)) f) :
    ∃ h : ℂ → ℂ, IsModularFunctionFor (CongruenceSubgroup.Gamma0 (3 * 2)) h ∧
      HasNoCuspZerosOrPoles h ∧ IsCubeRootOn h f := by
  let Γ := Gamma0 (3 * 2)
  have hneg : (-1 : SL2) ∈ Γ := by rw [Gamma0_mem]; simp
  obtain ⟨H, h, hcube, hunr, hnorm, hcases, hh_mod, hh_cusp, _⟩ :=
    exists_unramified_normal_cubeRoot_subgroup hneg (no_trace_zero_G0 2)
      hmod hcusp hdiv
  rcases hcases with rfl | hidx
  · exact ⟨h, hh_mod, hh_cusp, hcube⟩
  · exfalso
    have hall : Nat.card {K : Subgroup SL2 // IsNormIdx3 Γ K} = 13 := by
      simpa using card_normal_index3 prime_two (by omega)
    have _ : Finite {K : Subgroup SL2 //
        IsNormIdx3 Γ K} := Nat.finite_of_card_ne_zero (by rw [hall]; omega)
    have _ : Finite {K : Subgroup SL2 // IsNormIdx3 Γ K ∧ IsUnram Γ K} :=
      Finite.of_injective (fun x => (⟨x.1, x.2.1⟩ : {K // IsNormIdx3 Γ K}))
        fun _ _ hab => sub_ext (Subtype.mk.inj hab)
    have h0 : Nat.card {K : Subgroup SL2 // IsNormIdx3 Γ K ∧ IsUnram Γ K} = 0 := by
      simpa [modularGenus3p] using card_unramified_normal_index3 prime_two (by omega)
    exact (card_pos_iff.mpr ⟨⟨⟨H, ⟨hunr.1, hnorm, hidx⟩, hunr⟩⟩, inferInstance⟩).ne' h0

/-- The unit `u₆` has a noncongruence index-3 cube root and no congruence root. -/
theorem exists_cuspUnit6_noncongruence_cubeRoot :
    IsModularFunctionFor (CongruenceSubgroup.Gamma0 6) cuspUnit6 ∧
      (∃ (H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)) (h : ℂ → ℂ),
        IsNormalIndexThree (CongruenceSubgroup.Gamma0 6) H ∧
          ¬ CongruenceSubgroup.IsCongruenceSubgroup H ∧
          IsModularFunctionFor H h ∧ IsCubeRootOn h cuspUnit6) ∧
      ¬ ∃ (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)) (h : ℂ → ℂ),
        CongruenceSubgroup.IsCongruenceSubgroup Γ ∧
          IsModularFunctionFor Γ h ∧ IsCubeRootOn h cuspUnit6 := by
  let Γ := Gamma0 (3 * 2)
  have hu_an : ∀ z ∈ UHP, AnalAt ℂ cuspUnit6 z ∧ cuspUnit6 z ≠ 0 := fun z hz =>
    ⟨((((by simpa using eta_r_an 1 (by omega) hz : AnalAt ℂ eta z)).pow 4).mul
        ((eta_r_an 6 (by omega) hz).pow 8)).div
      (((eta_r_an 2 (by omega) hz).pow 8).mul ((eta_r_an 3 (by omega) hz).pow 4))
      (mul_ne_zero (pow_ne_zero 8 (eta_r_ne 2 (by omega) hz))
        (pow_ne_zero 4 (eta_r_ne 3 (by omega) hz))),
     div_ne_zero (mul_ne_zero (pow_ne_zero 4 (eta_ne_zero hz))
       (pow_ne_zero 8 (eta_r_ne 6 (by omega) hz)))
       (mul_ne_zero (pow_ne_zero 8 (eta_r_ne 2 (by omega) hz))
         (pow_ne_zero 4 (eta_r_ne 3 (by omega) hz)))⟩
  have hu_mero : MeroOn cuspUnit6 UHP := fun z hz => (hu_an z hz).1.meromorphicAt
  have hu_ord0 : ∀ z ∈ UHP, meromorphicOrderAt cuspUnit6 z = 0 := fun z hz =>
    an_ord0 (hu_an z hz).1 (hu_an z hz).2
  have hu_ne : ∀ z ∈ UHP, meromorphicOrderAt cuspUnit6 z ≠ ⊤ := fun z hz => by simp [hu_ord0 z hz]
  have hu_inv := inv6_cuspUnit; obtain ⟨hu0, hu1, hu2, hu3⟩ := cusp6_lim
  have hu_gr : ∀ σ, ∃ (B : ℝ) (m : ℕ), ∀ z : ℂ, B ≤ z.im →
      ‖cuspUnit6 (moebius σ z)‖ ≤ Real.exp (2 * pi * m * z.im) :=
    growth_3p prime_two (by omega) hu_inv fun j => by
      fin_cases j
      · simpa [cRep, mb_1] using growth_lim (c := 0)
          ((show Tendsto (fun z => cuspUnit6 z / exp (2 * (pi : ℂ) * I * z) *
            exp (2 * (pi : ℂ) * I * z)) _ (nhds 0) by
            simpa using hu0.mul q_lim_zero).congr fun _ =>
            div_mcan _ (exp_ne_zero _))
      · exact growth_lim hu1
      · exact growth_lim hu2
      · obtain ⟨B, m, hBm⟩ := growth_lim hu3; refine ⟨max B 1, m + 1, fun z hz => ?_⟩
        have h1 := mul_le_L (hBm z ((le_max_left _ _).trans hz))
          (exp_pos (2 * pi * z.im / 3)).le
        rw [norm_mul, norm_exp, show (2 * (pi : ℂ) * I * ((z - 1) / 3)).re =
          -(2 * pi * z.im / 3) by simp; ring, ← mul_assoc, ← Real.exp_add, add_neg_cancel,
          Real.exp_zero, one_mul, ← Real.exp_add] at h1
        exact h1.trans (Real.exp_le_exp.mpr (by
          push_cast; nlinarith [pi_pos, (le_max_right B 1).trans hz]))
  have hu_mod : IsModularFunctionFor (Gamma0 6) cuspUnit6 :=
    ⟨hu_mero, hu_ne, fun γ hγ _ hz => nhdsW_le
      (ev_mono (open_uhp.mem_nhds hz) (hu_inv γ hγ)), hu_gr⟩
  obtain ⟨h, hh_m, hh_ne, hh_an0, hcube⟩ := exists_meromorphic_cubeRoot hu_mero hu_ne
    fun z hz => ⟨0, by simp [hu_ord0 z hz]⟩
  have hh_an : ∀ z ∈ UHP, AnalAt ℂ h z := fun z hz => hh_an0 z hz (by
    have h3 := (ord_pow (n := 3) (hh_m z hz)).symm.trans
      ((ord_cgr (hcube z hz)).trans (hu_ord0 z hz))
    cases ho : meromorphicOrderAt h z; · exact le_top
    rename_i k; rw [ho, ← coe_nsmul, nsmul_eq_mul] at h3
    have : 3 * k = 0 := coe_inj.mp h3; exact_mod_cast (show 0 ≤ k by omega))
  have hh_pt : ∀ z ∈ UHP, h z ^ 3 = cuspUnit6 z := fun z hz =>
    lim_uniq ((hh_an z hz).continuousAt.pow 3).continuousWithinAt
      ((hu_an z hz).1.continuousAt.continuousWithinAt.congr' (hcube z hz).symm)
  have hhnz : ∀ z ∈ UHP, h z ≠ 0 := fun z hz e =>
    (hu_an z hz).2 (by simp [← hh_pt z hz, e])
  have hh_gr : ∀ σ, ∃ (B : ℝ) (m : ℕ), ∀ z : ℂ, B ≤ z.im →
      ‖h (moebius σ z)‖ ≤ Real.exp (2 * pi * m * z.im) := fun σ => by
    obtain ⟨B, m, hBm⟩ := hu_gr σ; refine ⟨max B 1, m + 1, fun z hz => not_lt.mp fun hgt => ?_⟩
    have hzu : 0 < z.im := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hz)
    refine not_le_of_gt (pow_lt_pow_left₀ hgt (exp_pos _).le (by omega : 3 ≠ 0)) ?_
    rw [← norm_pow, hh_pt _ (mb_mem σ hzu), ← Real.exp_nat_mul]
    exact (hBm z ((le_max_left _ _).trans hz)).trans (Real.exp_le_exp.mpr
      (by push_cast; nlinarith [mul_pos (mul_pos two_pos pi_pos) hzu, m.cast_nonneg (α := ℝ)]))
  have hmult : ∀ g : Γ, ∃ ζ : ℂ, ζ ^ 3 = 1 ∧ ∀ z ∈ UHP, h (moebius g.1 z) = ζ * h z := fun g => by
      obtain ⟨ζ, hζ3, hrat⟩ := cube_ratio open_uhp
        pconn_uhp hu_mero hu_ne
        (fun z hz => ((hh_an _ (mb_mem g.1 hz)).comp (mb_an g.1 hz)).meromorphicAt) hh_m
        (fun z hz => nhdsW_le (ev_mono (open_uhp.mem_nhds hz) fun w hw =>
          (hh_pt _ (mb_mem g.1 hw)).trans (hu_inv g.1 g.2 w hw)))
        hcube I_mem_uhp
      exact ⟨ζ, hζ3, fun z hz => lim_uniq ((hh_an _ (mb_mem g.1 hz)).comp
          (mb_an g.1 hz)).continuousAt.continuousWithinAt
        (((hh_an z hz).continuousAt.const_mul ζ).continuousWithinAt.congr' (hrat z hz).symm)⟩
  let ω3 : ℂ := exp (2 * pi * I / 3)
  have hω3_3 : ω3 ^ 3 = 1 := by
    rw [← exp_nat_mul, show (3 : ℕ) * (2 * (pi : ℂ) * I / 3) =
      2 * pi * I by push_cast; ring, exp_two_pi_mul_I]
  have hω3_1 : ω3 ≠ 1 := fun e => by
    obtain ⟨k, hk⟩ := exp_eq_one_iff.mp e
    have hpi : (2 : ℂ) * pi * I ≠ 0 := by simp [pi_ne_zero, I_ne_zero]
    have hc : (1 : ℂ) = 3 * (k : ℂ) := mul_left_cancel₀ hpi
      (by linear_combination (3 : ℂ) * hk)
    have : (1 : ℤ) = 3 * k := by exact_mod_cast hc
    omega
  have hcyc : ω3 ^ 2 + ω3 + 1 = 0 := (mul_eq_zero.mp (show (ω3 - 1) * _ = 0 by
    linear_combination hω3_3)).resolve_left (sub_ne_zero.mpr hω3_1)
  have h3r : ∀ {ζ : ℂ}, ζ ^ 3 = 1 → ∃ k : ZMod 3, ω3 ^ k.val = ζ := fun hζ => by
    rcases prim_mu3_eq hcyc hζ with rfl | rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, pow_one _⟩, ⟨2, rfl⟩]
  have hinj : ∀ a b : ZMod 3, ω3 ^ a.val = ω3 ^ b.val → a = b := fun a b e => by
    have hne : ∀ k : ℕ, k = 1 ∨ k = 2 → ω3 ^ k ≠ 1 := by
      rintro _ (rfl | rfl) h; exacts [hω3_1 (pow_one ω3 ▸ h),
        hω3_1 (by simpa [← pow_succ, hω3_3] using (congrArg (· * ω3) h).symm)]
    have h12 : ω3 ≠ ω3 ^ 2 := fun h => hω3_1 (mul_left_cancel₀
      (show ω3 ≠ 0 from exp_ne_zero _) (by rw [sq] at h; linear_combination -h))
    have h2 : ω3 ^ 2 ≠ 1 := fun h => hω3_1 (by linear_combination hω3_3 - ω3 * h)
    have v0 : (0 : ZMod 3).val = 0 := rfl; have v1 : (1 : ZMod 3).val = 1 := rfl
    have v2 : (2 : ZMod 3).val = 2 := rfl
    fin_cases a <;> fin_cases b
    · rfl
    · exact (hω3_1 (by
        change ω3 ^ (0 : ZMod 3).val = ω3 ^ (1 : ZMod 3).val at e
        rw [v0, v1] at e; simpa using e.symm)).elim
    · exact (h2 (by
        change ω3 ^ (0 : ZMod 3).val = ω3 ^ (2 : ZMod 3).val at e
        rw [v0, v2] at e; simpa using e.symm)).elim
    · exact (hω3_1 (by
        change ω3 ^ (1 : ZMod 3).val = ω3 ^ (0 : ZMod 3).val at e
        rw [v0, v1] at e; simpa using e)).elim
    · rfl
    · exact (h12 (by
        change ω3 ^ (1 : ZMod 3).val = ω3 ^ (2 : ZMod 3).val at e
        rw [v1, v2] at e; simpa using e)).elim
    · exact (h2 (by
        change ω3 ^ (2 : ZMod 3).val = ω3 ^ (0 : ZMod 3).val at e
        rw [v0, v2] at e; simpa using e)).elim
    · exact (h12 (by
        change ω3 ^ (2 : ZMod 3).val = ω3 ^ (1 : ZMod 3).val at e
        rw [v1, v2] at e; simpa using e.symm)).elim
    · rfl
  have hv3 : ∀ x y : ZMod 3, ω3 ^ (x + y).val = ω3 ^ x.val * ω3 ^ y.val := fun x y => by
    rw [← pow_add, show x.val + y.val = (x + y).val + 3 * ((x.val + y.val) / 3) by
      rw [ZMod.val_add]; omega, pow_add, pow_mul, hω3_3, one_pow, mul_one]
  have hI := I_mem_uhp
  let φ : Γ →* MulZ3 :=
    { toFun := fun g => ofAdd (h3r (hmult g).choose_spec.1).choose
      map_one' := toAdd.injective (hinj _ 0 (mul_right_cancel₀ (hhnz _ hI) (by
        have he := (hmult 1).choose_spec.2 _ hI
        have hr := (h3r (hmult 1).choose_spec.1).choose_spec
        change h (moebius 1 _) = _ at he; rw [mb_1, ← hr] at he; simpa using he.symm)))
      map_mul' := fun a b => toAdd.injective (hinj _ _ (by
        change ω3 ^ (h3r (hmult (a * b)).choose_spec.1).choose.val =
          ω3 ^ ((h3r (hmult a).choose_spec.1).choose + (h3r (hmult b).choose_spec.1).choose).val
        rw [hv3, (h3r (hmult (a * b)).choose_spec.1).choose_spec,
          (h3r (hmult a).choose_spec.1).choose_spec, (h3r (hmult b).choose_spec.1).choose_spec]
        exact mul_right_cancel₀ (hhnz _ hI) (by
          have e := (hmult (a * b)).choose_spec.2 _ hI; change h (moebius (a.1 * b.1) _) = _ at e
          rw [mb_mul _ _ hI, (hmult a).choose_spec.2 _ (mb_mem _ hI),
            (hmult b).choose_spec.2 _ hI] at e; linear_combination -e))) }
  have hact : ∀ (g : Γ) {z}, z ∈ UHP →
      h (moebius g.1 z) = ω3 ^ (toAdd (φ g)).val * h z := fun g {_} hz =>
    let m := hmult g
    (m.choose_spec.2 _ hz).trans (congrArg (· * h _) (h3r m.choose_spec.1).choose_spec.symm)
  have _ := im_neBot; let hev1 := @ev_imTop; have hP6 : lowerParabolic 6 ∈ Γ := lowerPar_mem 6
  have hφ6 : φ ⟨lowerParabolic 6, hP6⟩ = 1 := by
    obtain ⟨d, hd, _, hdl⟩ := cusp_cube_lim hh_m (fun z hz _ => hh_an z hz) hu_ne hcube
      S (by norm_num) hu1
    have hsh : Tendsto (fun z => ω3 ^ (toAdd
        (φ ⟨lowerParabolic 6, hP6⟩)).val * h (moebius S z)) _ (nhds d) :=
      (hdl.comp (by simpa using im_aff (a := 1) (b := -6) zero_lt_one)).congr'
      (hev1 fun z hz => by
        dsimp only [comp_apply]
        have hlp : moebius (lowerParabolic 6) (moebius S z) = moebius S (z + -6) := by
          unfold lowerParabolic
          rw [mul_assoc, mb_mul _ _ (mb_mem _ hz), mb_mul _ _ (mb_mem _ hz),
            ← mb_mul S⁻¹ _ hz, inv_mul_cancel, mb_1, mb_Tz]; push_cast; rfl
        rw [← hlp, hact ⟨lowerParabolic 6, hP6⟩ (mb_mem _ hz)])
    exact toAdd.injective (hinj _ 0 (mul_right_cancel₀ hd
      (by simpa using lim_uniq (hdl.const_mul _) hsh)))
  let g2 := lowerParabolic 2 * T ^ (3 : ℤ) * (lowerParabolic 2)⁻¹
  have hg2c : g2.1 = !![-5, 3; -12, 7] := by
    change (lowerParabolic 2).1 * (T ^ (3 : ℤ)).1 * ((lowerParabolic 2)⁻¹).1 = _
    rw [SL2_coe_inv, lPar_c, adjugate_fin_two_of,
      coe_T_zpow]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hg20 : g2 ∈ Γ := Gamma0_mem.mpr
    ((zm_dvd _ 6).mpr ⟨-2, by rw [congr_fun (congr_fun hg2c 1) 0]; norm_num⟩)
  have hφ2 : φ ⟨g2, hg20⟩ ≠ 1 := fun h1 => hω3_1 <| by
    let e : ℕ → ℂ → ℂ := fun n z => exp (2 * pi * I * ((z - 1) / n))
    have hea : ∀ n : ℕ, 0 < n → ∀ z, AnalAt ℂ (e n) z := fun n hn _ =>
      analyticAt_cexp.comp (an_const.mul
        ((analyticAt_id.sub an_const).div an_const (cast_ne_zero.mpr hn.ne')))
    let H0 := fun z => e 9 z * h (moebius (lowerParabolic 2) z)
    have hHa : ∀ z ∈ UHP, AnalAt ℂ H0 z := fun z hz =>
      (hea 9 (by omega) z).mul ((hh_an _ (mb_mem _ hz)).comp (mb_an _ hz))
    obtain ⟨d, hd, _, hdl⟩ := cusp_cube_lim (h := H0)
      (f := fun z => e 3 z * cuspUnit6 (moebius (lowerParabolic 2) z))
      (fun z hz => (hHa z hz).meromorphicAt) (fun z hz _ => hHa z hz)
      (fun z hz => by
        have han : AnalAt ℂ (fun w => e 3 w * cuspUnit6 (moebius (lowerParabolic 2) w)) z :=
          (hea 3 (by omega) z).mul ((hu_an _ (mb_mem _ hz)).1.comp (mb_an _ hz))
        rw [an_ord0 han (mul_ne_zero (exp_ne_zero _) (hu_an _ (mb_mem _ hz)).2)]
        exact WithTop.coe_ne_top)
      (fun z hz => nhdsW_le (ev_mono (open_uhp.mem_nhds hz) fun w hw => by
        dsimp [H0, e]; rw [mul_pow, ← exp_nat_mul, hh_pt _ (mb_mem _ hw)]
        congr 2; push_cast; ring)) 1 (by norm_num : (1 / 9 : ℂ) ≠ 0)
      (by simpa [mb_1, cRep, e] using hu3)
    simp only [mb_1] at hdl
    have hsh : Tendsto (fun z => ω3 * H0 z) _ (nhds d) :=
      (hdl.comp (by simpa using im_aff (a := 1) (b := 3) zero_lt_one)).congr'
      (hev1 fun z hz => by
        dsimp only [comp_apply, H0, e]
        have hr : moebius (lowerParabolic 2) (z + 3) =
            moebius g2 (moebius (lowerParabolic 2) z) := by
          simp only [g2, mul_assoc, mb_mul _ _ (mb_mem _ hz),
            ← mb_mul (lowerParabolic 2)⁻¹ _ hz, inv_mul_cancel, mb_1, mb_Tz, Int.cast_ofNat]
        rw [hr, hact ⟨g2, hg20⟩ (mb_mem _ hz), h1]
        have he9 : (2 : ℂ) * pi * I * ((z + 3 - 1) / ((9 : ℕ) : ℂ)) = 2 * pi * I / 3 +
              2 * pi * I * ((z - 1) / ((9 : ℕ) : ℂ)) := by push_cast; ring
        rw [he9, exp_add]; simp [ω3, mul_assoc])
    exact mul_right_cancel₀ hd (by simpa using lim_uniq (hdl.const_mul ω3) hsh)
  let H := φ.ker.map Γ.subtype
  have hsub : H.subgroupOf Γ = φ.ker := by ext; simp [H, mem_subgroupOf]
  have hnc : ¬ IsCongruenceSubgroup H := fun ⟨N, hN, hle⟩ => hφ2 <| by
    let δ : Γ := ⟨g2, hg20⟩ * ⟨lowerParabolic 6, hP6⟩⁻¹
    have h9 : lvl9 2 δ = 1 := toAdd.injective (by
      have e1 : toAdd (lvl9 2 ⟨g2, hg20⟩) = (0, 2) := by
        change (((g2 0 0 * g2 0 1 : ℤ) : ZMod 3), ((g2 0 0 * (g2 1 0 / 3) : ℤ) : ZMod 3)) = _
        rw [congr_fun (congr_fun hg2c 0) 0, congr_fun (congr_fun hg2c 0) 1,
          congr_fun (congr_fun hg2c 1) 0]; dsimp only [of_apply, cons_val_zero, cons_val_one,
          cons_val_fin_one]
        refine Prod.ext ((zm_dvd _ 3).mpr ⟨-5, by omega⟩) ?_
        have h18 : ((18 : ℤ) : ZMod 3) = 0 := (zm_dvd 18 3).mpr ⟨6, by omega⟩
        rw [show (-5 : ℤ) * (-12 / 3) = 18 + 2 by omega, Int.cast_add, h18, zero_add]; rfl
      have e2 : toAdd (lvl9 2 ⟨lowerParabolic 6, hP6⟩) = (0, 2) := by
        have hc := lPar_c 6
        change (((lowerParabolic 6 0 0 * _ : ℤ) : ZMod 3),
          ((_ * (lowerParabolic 6 1 0 / 3) : ℤ) : ZMod 3)) = _
        rw [mat_at hc 0 0, mat_at hc 0 1, mat_at hc 1 0]
        ext <;> dsimp <;> norm_num
      simp [δ, e1, e2])
    have hp2 : (δ.1 1 1 : ZMod 2) = 1 := by
      have hc : (δ.1 1 0 : ZMod 2) = 0 := (zm_dvd _ 2).mpr
        (dvd_trans ⟨3, rfl⟩ ((zm_dvd _ 6).mp (Gamma0_mem.mp δ.2)))
      have hd := congrArg (Int.cast : ℤ → ZMod 2) (det_eq δ.1)
      have hne : (δ.1 1 1 : ZMod 2) ≠ 0 := fun h0 => by simp [hc, h0] at hd
      revert hne; generalize (δ.1 1 1 : ZMod 2) = u; intro hne
      fin_cases u; exacts [(hne rfl).elim, rfl]
    simpa [δ, hφ6] using ch3_ker9 prime_two (by omega) φ
      (cong_9p prime_two (by omega) φ hN
        fun γ hγ hγN => by have : (⟨γ,
          hγ⟩ : Γ) ∈ H.subgroupOf Γ := hle hγN; rwa [hsub] at this) h9 hp2
  have ha : toAdd (φ ⟨g2, hg20⟩) ≠ 0 := hφ2
  have hrange : φ.range = ⊤ := (eq_top_iff' _).mpr fun y =>
    ⟨⟨g2, hg20⟩ ^ (toAdd y * (toAdd (φ ⟨g2, hg20⟩))⁻¹).val,
      toAdd.injective (by rw [zmod3_smul, mul_assoc, inv_mul_cancel₀ ha, mul_one])⟩
  refine ⟨hu_mod, ⟨H, h, ⟨by rintro _ ⟨g, _, rfl⟩; exact g.2, by rw [hsub]; exact φ.normal_ker,
      by change (H.subgroupOf Γ).index = 3; rw [hsub, index_ker, hrange, card_top,
            card_congr toAdd, Nat.card_zmod]⟩,
    hnc, ⟨hh_m, hh_ne, fun γ ⟨g, hg, e⟩ _ hz => e ▸ nhdsW_le
      (ev_mono (open_uhp.mem_nhds hz) fun w hw => by simp [hact g hw, show φ g = 1 from hg]),
      hh_gr⟩, hcube⟩, fun ⟨Γ', h', hc', hm', hcb'⟩ =>
    hnc (isCong_inter (M := 6) (by omega) hc' fun γ ⟨hγ', hγ0⟩ => ?_)⟩
  obtain ⟨ζ, hζ3, hrat⟩ := cube_ratio open_uhp
    pconn_uhp hu_mero hu_ne hm'.1 hh_m hcb' hcube I_mem_uhp
  obtain ⟨w, e1, e2, e3, hwu⟩ := ((hm'.2.2.1 γ hγ' _ I_mem_uhp).and
    (((mb_nhd γ I_mem_uhp).eventually (hrat _ (mb_mem γ I_mem_uhp))).and
    ((hrat _ I_mem_uhp).and (nhdsW_le (open_uhp.mem_nhds I_mem_uhp))))).exists
  refine ⟨⟨γ, hγ0⟩, hinj _ 0 (mul_right_cancel₀ (hhnz w hwu) ?_), rfl⟩
  have hζ0 : ζ ≠ 0 := fun h0 => by norm_num [h0] at hζ3
  exact (hact ⟨γ, hγ0⟩ hwu).symm.trans ((mul_left_cancel₀ hζ0
    ((e2.symm.trans e1).trans e3)).trans (one_mul _).symm)
private def sOrb21 (z w : ℂ) : Prop :=
  (∃ γ ∈ Gamma0 21, moebius γ z = w) ∨
    ∃ γ ∈ Gamma0 21, -1 / (21 * moebius γ z) = w
private lemma w21_mem {z : ℂ} (hz : z ∈ UHP) : -1 / (21 * z) ∈ UHP := by
  have h1 : -1 / (21 * z) = moebius S (21 * z) := by simp [moebius, S]
  rw [h1]; exact mb_mem _ (eta_r_mem 21 (by omega) hz)
private lemma w21_conj {γ : SL2} (hγ : γ ∈ Gamma0 21) :
    ∃ γ' ∈ Gamma0 21, ∀ z ∈ UHP, moebius γ (-1 / (21 * z)) = -1 / (21 * moebius γ' z) := by
  obtain ⟨k, hk⟩ := (zm_dvd _ 21).mp
    (Gamma0_mem.mp hγ)
  push_cast at hk
  let γ' : SL2 := ⟨!![γ 1 1, -k; -21 * γ 0 1, γ 0 0], by
      rw [det_fin_two_of]
      have h1 := det_eq γ; rw [hk] at h1; linarith⟩
  have hγ' : γ' ∈ Gamma0 21 := by
    rw [Gamma0_mem]; change ((-21 * γ 0 1 : ℤ) : ZMod 21) = 0; rw [zm_dvd]; exact ⟨-γ 0 1, by ring⟩
  refine ⟨γ', hγ', fun z hz => ?_⟩
  have hzn : z ≠ 0 := ne_zero_uhp hz; have hd1 := mb_den γ (w21_mem hz); have hd2 := mb_den γ' hz
  have hgn : moebius γ' z ≠ 0 := ne_zero_uhp (mb_mem γ' hz)
  have hc : (γ 1 0 : ℂ) = 21 * (k : ℂ) := by exact_mod_cast hk
  simp only [moebius, γ'] at hd1 hd2 hgn ⊢; rw [hc] at hd1 ⊢
  simp only [of_apply, cons_val_zero, cons_val_one, cons_val_fin_one,
    Int.cast_neg, Int.cast_mul, Int.cast_ofNat] at hd2 hgn ⊢
  have hgn' : (21 : ℂ) * (((γ 1 1 : ℂ) * z + -(k : ℂ)) / (-21 * (γ 0 1 : ℂ) * z +
    (γ 0 0 : ℂ))) ≠ 0 :=
    mul_ne_zero (by norm_num) hgn
  have h21z : (21 : ℂ) * z ≠ 0 := mul_ne_zero (by norm_num) hzn
  field_simp [hzn, h21z, hd1, hd2, hgn, hgn']; ring
private lemma ell21_norm_B {γ : SL2} (hγ : γ ∈ Gamma0 21) (h1 : γ ≠ 1) (hm1 : γ ≠ -1)
    {z : ℂ} (hz : z ∈ UHP) (hfix : moebius γ z = z) :
    let τ1 : ℂ := (9 + I * sqrt 3) / 42
    etaQuotC21 z = etaQuotC21 τ1 ∧ ‖etaQuotB21 z‖ ^ 2 = 7 := by
  intro τ1
  obtain ⟨δ, hδ, hδtr, hδf⟩ : ∃ δ ∈ Gamma0 21, δ 0 0 + δ 1 1 = -1 ∧ moebius δ z = z := by
    rcases (stab_pm1_or_ell hz hfix).resolve_left h1 |>.resolve_left hm1 with h0 | hp | hn
    · exact (no_trace_zero_G0 7 γ hγ h0).elim
    · exact ⟨-γ, by simpa using sg_mul _ (neg1_G0 21) hγ,
        by change -γ 0 0 + -γ 1 1 = -1; omega, by rwa [mb_neg]⟩
    · exact ⟨γ, hγ, hn, hfix⟩
  obtain ⟨σ, hconj⟩ := ell_conj_V hδtr; let ρV : ℂ := (1 + I * sqrt 3) / 2
  have hρV : ρV ∈ UHP := by change 0 < ρV.im; simp [ρV]
  have hs3 : (sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast sq_sqrt (by norm_num)
  have hVf : moebius modV ρV = ρV := by
    have hc := modV_coe; dsimp [moebius]
    rw [mat_at hc 0 0, mat_at hc 0 1, mat_at hc 1 0, mat_at hc 1 1]
    simp only [of_apply, cons_val_zero, cons_val_one, cons_val_fin_one,
      Int.cast_one, Int.cast_neg, Int.cast_zero, one_mul, add_zero]
    rw [div_eq_iff (ne_zero_uhp hρV)]; dsimp [ρV]
    linear_combination -(1 / 4 : ℂ) * I ^ 2 * hs3 - (3 / 4 : ℂ) * I_sq
  set w := moebius σ ρV; have hw := mb_mem σ hρV
  have hδw : moebius δ w = w := by
    have hc : ∀ e, moebius e ρV = ρV → moebius (σ * e * σ⁻¹) w = w := fun e he => by
      rw [mul_assoc, mb_mul _ _ hw, mb_mul _ _ hw, ← mb_mul σ⁻¹ σ hρV, inv_mul_cancel, mb_1, he]
    rcases hconj with rfl | rfl
    · rw [mb_neg]; exact hc _ hVf
    · exact hc _ (by rw [sq, mb_mul _ _ hρV, hVf, hVf])
  have hze : z = w := by
    have hs : (z - w) * ((δ 1 0 : ℂ) * (z + w) + ↑(δ 1 1 - δ 0 0)) = 0 := by
      push_cast; linear_combination (div_eq_iff (mb_den δ hw)).mp hδw -
        (div_eq_iff (mb_den δ hz)).mp hδf
    refine sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_right fun h => ?_)
    have him : (δ 1 0 : ℝ) * (z.im + w.im) = 0 := by simpa using congrArg Complex.im h
    have hc0 : δ 1 0 = 0 := cast_eq_zero.mp ((mul_eq_zero.mp him).resolve_right (add_pos hz hw).ne')
    have hd := det_eq δ; rw [hc0, mul_zero, sub_zero, show δ 0 0 = -1 - δ 1 1 by omega] at hd
    nlinarith [sq_nonneg (2 * δ 1 1 + 1)]
  set c := σ 1 0; set d := σ 1 1
  have h21 : (21 : ℤ) ∣ c ^ 2 + c * d + d ^ 2 := by
    have hd := (zm_dvd _ 21).mp (Gamma0_mem.mp hδ)
    have hi : (σ⁻¹).1 = !![σ 1 1, -σ 0 1; -σ 1 0, σ 0 0] :=
      (SL2_coe_inv σ).trans (adjugate_fin_two σ.1)
    rcases hconj with rfl | rfl
    · change (21 : ℤ) ∣ (-(σ * modV * σ⁻¹) : SL2) 1 0 at hd
      rwa [show (-(σ * modV * σ⁻¹) : SL2) 1 0 =
        -(c ^ 2 + c * d + d ^ 2) by change -((σ.1 * modV.1 * (σ⁻¹).1) 1 0) = _
                                    rw [modV_coe, hi]; simp [mul_apply, sum_univ_two, c, d]; ring,
        dvd_neg] at hd
    · rwa [show (σ * modV ^ 2 * σ⁻¹) 1 0 = c ^ 2 + c * d + d ^ 2 by
        change (σ.1 * (modV.1 * modV.1) * (σ⁻¹).1) 1 0 = _
        rw [modV_coe, hi]; simp [mul_apply, sum_univ_two, c, d]; ring] at hd
  have hm3 : (3 : ℤ) ∣ d - c := (zm_dvd _ 3).mp (sq_eq_zero_iff.mp (by
    have h0 := (zm_dvd _ 3).mpr (dvd_trans ⟨7, rfl⟩ h21)
    push_cast at h0 ⊢
    rw [show ((d : ZMod 3) - c) ^ 2 = (c ^ 2 + c * d + d ^ 2) - (3 : ZMod 3) * (c * d) by
      ring, h0, show (3 : ZMod 3) = 0 from rfl]; ring))
  have hm7 : (7 : ℤ) ∣ d - 4 * c ∨ (7 : ℤ) ∣ d + 5 * c := by
    have _ : Fact (Nat.Prime 7) := ⟨prime_7⟩; have h0 := (zm_dvd _ 7).mpr (dvd_trans ⟨3, rfl⟩ h21)
    exact (mul_eq_zero.mp (show ((d - 4 * c : ℤ) : ZMod 7) * ↑(d + 5 * c) = 0 by
      push_cast at h0 ⊢
      rw [show ((d : ZMod 7) - 4 * c) * (d + 5 * c) =
        (c ^ 2 + c * d + d ^ 2) - (7 : ZMod 7) * (3 * c ^ 2) by
        ring, h0, show (7 : ZMod 7) = 0 from rfl]; ring)).imp
      (zm_dvd _ 7).mp (zm_dvd _ 7).mp
  have hτ : τ1 ∈ UHP := by change 0 < τ1.im; simp [τ1]
  have hW : -1 / (21 * τ1) = -conjC τ1 := by
    rw [div_eq_iff (mul_ne_zero (by norm_num) (ne_zero_uhp hτ))]
    simp only [τ1, map_div₀, map_add, map_mul, conj_I, conj_ofReal, map_ofNat]
    calc (-1 : ℂ) = (-81 - 3) / 84 := by norm_num
      _ = (-81 + I ^ 2 * (sqrt 3 : ℂ) ^ 2) / 84 := by rw [I_sq, hs3]; ring
      _ = _ := by ring
  have hnτ : ‖etaQuotB21 τ1‖ ^ 2 = 7 := by
    have h1 := (al_21 hτ).1.1; rw [hW] at h1
    have hc3 := eta_r_conj 3 (by omega) hτ; have hc7 := eta_r_conj 7 (by omega) hτ
    have hc21 := eta_r_conj 21 (by omega) hτ; simp only [Nat.cast_ofNat] at hc3 hc7 hc21
    have hBc : etaQuotB21 (-conjC τ1) = conjC (etaQuotB21 τ1) := by
      unfold etaQuotB21; rw [eta_conj hτ, hc3, hc7, hc21]; simp
    have hBn : etaQuotB21 τ1 ≠ 0 := div_ne_zero
      (mul_ne_zero (eta_ne_zero hτ) (eta_r_ne 3 (by omega) hτ))
      (mul_ne_zero (eta_r_ne 7 (by omega) hτ) (eta_r_ne 21 (by omega) hτ))
    rw [← normSq_eq_norm_sq]
    have hns : ((normSq (etaQuotB21 τ1) : ℝ) : ℂ) = 7 :=
      (mul_conj (etaQuotB21 τ1)).symm.trans (by rw [← hBc, h1, mul_dcan _ hBn])
    exact_mod_cast hns
  have hgo : ∀ (α : SL2) {u}, u ∈ UHP → (21 : ℤ) ∣ (σ * α⁻¹) 1 0 → moebius α ρV = u →
      etaQuotC21 z = etaQuotC21 u ∧ etaQuotB21 z = etaQuotB21 u := fun α {u} hu hd he => by
    have h0 : σ * α⁻¹ ∈ Gamma0 21 := Gamma0_mem.mpr ((zm_dvd _ 21).mpr hd)
    have hz' : z = moebius (σ * α⁻¹) u := by
      rw [hze, ← he, ← mb_mul _ _ hρV, mul_assoc, inv_mul_cancel, mul_one]
    exact ⟨hz' ▸ inv21.2 _ h0 u hu, hz' ▸ inv21.1 _ h0 u hu⟩
  have h37 : IsCoprime (3 : ℤ) 7 := ⟨-2, 1, by norm_num⟩; rcases hm7 with h7 | h7
  · let α : SL2 := ⟨!![0, -1; 1, 4], by norm_num⟩; obtain ⟨k, hk⟩ := hm3
    obtain ⟨eC, eB⟩ := hgo α (w21_mem hτ) (by
      rw [show (σ * α⁻¹) 1 0 = -(d - 4 * c) by
        change (σ.1 * (α⁻¹).1) 1 0 = _; rw [SL2_coe_inv, adjugate_fin_two_of]
        simp [mul_apply, sum_univ_two, c, d]; ring, dvd_neg]
      exact h37.mul_dvd ⟨k - c, by linarith⟩ h7) (by
      have hd := mb_den α hρV; rw [hW]; dsimp [moebius, α] at hd ⊢
      push_cast at hd ⊢; rw [div_eq_iff hd]
      simp only [ρV, τ1, map_div₀, map_add, map_mul, conj_I, conj_ofReal, map_ofNat]
      linear_combination (1 / 84 : ℂ) * hs3 - ((sqrt 3 : ℝ) : ℂ) ^ 2 / 84 * I_sq)
    rw [eC, eB, (al_21 hτ).1.2, (al_21 hτ).1.1, norm_div, norm_ofNat,
      div_pow, hnτ]; exact ⟨rfl, by norm_num⟩
  · let α : SL2 := ⟨!![0, 1; -1, 5], by norm_num⟩; obtain ⟨k, hk⟩ := hm3
    obtain ⟨eC, eB⟩ := hgo α hτ (by
      rw [show (σ * α⁻¹) 1 0 = d + 5 * c by
        change (σ.1 * (α⁻¹).1) 1 0 = _; rw [SL2_coe_inv, adjugate_fin_two_of]
        simp [mul_apply, sum_univ_two, c, d]; ring]
      exact h37.mul_dvd ⟨k + 2 * c, by linarith⟩ h7) (by
      have hd := mb_den α hρV; dsimp [moebius, α] at hd ⊢
      push_cast at hd ⊢; rw [div_eq_iff hd]; dsimp only [ρV, τ1]
      linear_combination -(1 / 84 : ℂ) * hs3 + ((sqrt 3 : ℝ) : ℂ) ^ 2 / 84 * I_sq)
    exact ⟨eC, eB ▸ hnτ⟩
private lemma etaC21_fiber {a : ℂ} (ha0 : a ≠ 0)
    (hnb : ∀ b : ℂ, b ^ 2 * a - b * a ^ 2 + 3 * b * a - b + 7 * a = 0 → ‖b‖ ^ 2 ≠ 7) :
    (∃ z ∈ UHP, etaQuotC21 z = a) ∧ (∀ z1 ∈ UHP, ∀ z2 ∈ UHP,
      etaQuotC21 z1 = a → etaQuotC21 z2 = a → sOrb21 z1 z2) ∧
    (∀ z ∈ UHP, etaQuotC21 z = a → deriv etaQuotC21 z ≠ 0) := by
  let C := etaQuotC21; have hCa : ∀ z ∈ UHP, AnalAt ℂ C z := fun z hz => (BC21_ok.1 z hz).2.1
  have hCn : ∀ z ∈ UHP, C z ≠ 0 := fun z hz => (BC21_ok.1 z hz).2.2.2; have hCi := inv21.2
  obtain ⟨_, hqC, _, _, _, hC2, hC3, _⟩ := cusp21_lim
  have hR_symm : ∀ {z1 z2}, z1 ∈ UHP → sOrb21 z1 z2 → sOrb21 z2 z1 := by
    rintro z1 z2 hz1 (⟨γ, hγ, rfl⟩ | ⟨γ, hγ, rfl⟩)
    · exact Or.inl ⟨γ⁻¹, (Gamma0 21).inv_mem hγ, by
        rw [← mb_mul _ _ hz1, inv_mul_cancel, mb_1]⟩
    · obtain ⟨γ', hγ', hc⟩ := w21_conj ((Gamma0 21).inv_mem hγ)
      have hmn := ne_zero_uhp (mb_mem γ hz1)
      exact Or.inr ⟨γ', hγ', by
        rw [← hc _ (w21_mem (mb_mem γ hz1)),
          show -1 / (21 * (-1 / (21 * moebius γ z1))) = moebius γ z1 by field_simp [hmn],
          ← mb_mul _ _ hz1, inv_mul_cancel, mb_1]⟩
  have hR_trans : ∀ {z1 z2 z3}, z1 ∈ UHP → sOrb21 z1 z2 → sOrb21 z2 z3 → sOrb21 z1 z3 := by
    rintro z1 z2 z3 hz1 (⟨γ1, h1, rfl⟩ | ⟨γ1, h1, rfl⟩) (⟨γ2, h2, rfl⟩ | ⟨γ2, h2, rfl⟩)
    · exact Or.inl ⟨γ2 * γ1, (Gamma0 21).mul_mem h2 h1, mb_mul γ2 γ1 hz1⟩
    · exact Or.inr ⟨γ2 * γ1, (Gamma0 21).mul_mem h2 h1, by rw [mb_mul γ2 γ1 hz1]⟩
    · obtain ⟨γ', h', hc⟩ := w21_conj h2
      exact Or.inr ⟨γ' * γ1, (Gamma0 21).mul_mem h' h1, by
        rw [hc _ (mb_mem γ1 hz1), mb_mul _ _ hz1]⟩
    · obtain ⟨γ', h', hc⟩ := w21_conj h2; refine Or.inl ⟨γ' * γ1, (Gamma0 21).mul_mem h' h1, ?_⟩
      rw [hc _ (mb_mem γ1 hz1), ← mb_mul _ _ hz1]; field_simp [ne_zero_uhp (mb_mem (γ' * γ1) hz1)]
  have hR_act : ∀ {z1 z2}, z1 ∈ UHP → sOrb21 z1 z2 →
      ∃ g : ℂ → ℂ, g z1 = z2 ∧ g z1 ∈ UHP ∧
        (∀ u ∈ UHP, C (g u) = C u ∧ sOrb21 u (g u)) ∧ AnalAt ℂ g z1 := by
    rintro z1 z2 hz1 (⟨γ, hγ, rfl⟩ | ⟨γ, hγ, rfl⟩)
    · exact ⟨moebius γ, rfl, mb_mem γ hz1,
        fun u hu => ⟨hCi γ hγ u hu, Or.inl ⟨γ, hγ, rfl⟩⟩, mb_an γ hz1⟩
    · exact ⟨fun u => -1 / (21 * moebius γ u), rfl, w21_mem (mb_mem γ hz1),
        fun u hu => ⟨((al_21 (mb_mem γ hu)).1.2).trans (hCi γ hγ u hu), Or.inr ⟨γ, hγ, rfl⟩⟩,
        an_const.div (an_const.mul (mb_an γ hz1))
          (mul_ne_zero (by norm_num) (ne_zero_uhp (mb_mem γ hz1)))⟩
  have hR_C : ∀ {z1 z2}, z1 ∈ UHP → sOrb21 z1 z2 →
      C z2 = C z1 ∧ (deriv C z1 ≠ 0 → deriv C z2 ≠ 0) := fun {z1 z2} hz1 ho => by
    obtain ⟨g, rfl, hgu, hCg, hga⟩ := hR_act hz1 ho; refine ⟨(hCg z1 hz1).1, fun hd hd2 => hd ?_⟩
    simpa [hd2] using ((hCa z1 hz1).differentiableAt.hasDerivAt.congr_of_eventuallyEq
      (ev_mono (open_uhp.mem_nhds hz1) fun u hu => ((hCg u hu).1 : C (g u) = C u))).unique
      ((hCa _ hgu).differentiableAt.hasDerivAt.comp z1 hga.differentiableAt.hasDerivAt)
  have hC_ne : ∀ z ∈ UHP, ∀ b : ℂ, meromorphicOrderAt (fun w => C w - b) z ≠ ⊤ :=
    fun z hz b ht => by
      have hev := ev_nhdsW.mp (ord_top.mp ht)
      have h0 : ∀ w ∈ UHP, C w - b = 0 :=
        AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
          (fun w hw => (hCa w hw).sub an_const) pconn_uhp hz
          (hev.mono fun w hw => if e : w = z then e ▸ lim_uniq
            ((hCa z hz).sub an_const).continuousAt.continuousWithinAt
            (lim_const.congr' (EventuallyEq.symm (ord_top.mp ht))) else hw e)
      have _ := im_neBot
      exact hCn z hz ((lim_uniq (lim_const.congr' (ev_imTop fun _ hw =>
        (sub_eq_zero.mp (h0 _ (mb_mem _ hw))).symm)) hC2) ▸ sub_eq_zero.mp (h0 z hz))
  let τ1 : ℂ := (9 + I * (sqrt 3 : ℂ)) / 42; let s7 : ℂ := (sqrt 7 : ℂ)
  have hs7 : s7 ^ 2 = 7 := by dsimp only [s7]; exact_mod_cast sq_sqrt (show (0 : ℝ) ≤ 7 by norm_num)
  let pS (s : ℂ) : Polynomial ℂ :=
    pC (-s) * Polynomial.X ^ 2 + pC (3 * s + 14) * Polynomial.X - pC s
  have hpS : ∀ {s : ℂ}, s ^ 2 = 7 → pS s ≠ 0 ∧ ∀ x : ℂ, (pS s).IsRoot x ↔
      s ^ 2 * x - s * x ^ 2 + 3 * s * x - s + 7 * x = 0 := fun {s} hs =>
    ⟨fun h => (show s ≠ 0 from fun e => by simp [e] at hs)
      (neg_eq_zero.mp (by simpa [pS] using congrArg (coeff · 2) h)), fun x => by
      simp only [pS, IsRoot, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C]
      exact ⟨fun h => by linear_combination h + x * hs, fun h => by linear_combination h - x * hs⟩⟩
  have hns7 : (-s7) ^ 2 = 7 := by linear_combination hs7
  let S : Finset ℂ := insert 0 (insert (C τ1) ((pS s7).roots.toFinset ∪ (pS (-s7)).roots.toFinset))
  have hS_mem : ∀ {b : ℂ}, b ∈ (S : Set ℂ)ᶜ → b ≠ 0 ∧ b ≠ C τ1 ∧
      (∀ z ∈ UHP, C z = b → etaQuotB21 z ^ 2 ≠ 7) := fun {b} hb => by
    simp only [S, Set.mem_compl_iff, mem_coe, mem_insert, mem_union,
      Multiset.mem_toFinset, mem_roots (hpS hs7).1, mem_roots (hpS hns7).1,
      (hpS hs7).2, (hpS hns7).2] at hb
    refine ⟨fun h => hb (Or.inl h), fun h => hb (Or.inr (Or.inl h)), fun z hz hCz hsq => ?_⟩
    have hR := (weierstrass_equation_21 hz).1; rw [show etaQuotC21 z = b from hCz] at hR
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq.trans hs7.symm) with e | e
    · exact hb (Or.inr (Or.inr (Or.inl (e ▸ hR))))
    · exact hb (Or.inr (Or.inr (Or.inr (e ▸ hR))))
  have h1n : ∀ {b : ℂ} (u : ℕ → ℂ) (φ : ℕ → ℕ), StrictMono φ →
      (∀ k, u k ∈ ball b (1 / ((φ k : ℝ) + 1))) → Tendsto u atTop (nhds b) :=
    fun u φ hφ hu => tendsto_nhds.mpr fun ε hε => let ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      eventually_atTop.mpr ⟨N, fun k hk => (mem_ball.mp (hu k)).trans_le
        ((div_le_iff₀ (by positivity)).mpr (by
          nlinarith [(div_lt_iff₀ hε).mp hN,
            (cast_le.mpr (hk.trans (hφ.id_le k)) : (N : ℝ) ≤ φ k)]))⟩
  have hsep : ∀ {z1 z2}, z1 ∈ UHP → z2 ∈ UHP → C z1 ∈ (S : Set ℂ)ᶜ →
      ∃ r > (0 : ℝ), ball z1 r ⊆ UHP ∧ ball z2 r ⊆ UHP ∧
        ∀ u1 ∈ ball z1 r, ∀ u2 ∈ ball z2 r, sOrb21 u1 u2 →
          sOrb21 z1 z2 ∧ (z1 = z2 → u1 = u2) := fun {z1 z2} hz1 hz2 hzS => by
    obtain ⟨_, hneτ, hnsq⟩ := hS_mem hzS
    set r0 := min z1.im z2.im / 2; have hr0 : 0 < r0 := half_pos (lt_min hz1 hz2)
    have hcb : ∀ {z : ℂ}, 2 * r0 ≤ z.im → closedBall z r0 ⊆ UHP := fun {z} hz u hu => by
        have := (abs_le.mp ((abs_im_le_norm (u - z)).trans (by simpa [d_norm] using hu))).1
        change 0 < u.im; simp at this; linarith
    have hc1 := hcb (z := z1) (by dsimp only [r0]; linarith [min_le_left z1.im z2.im])
    have hc2 := hcb (z := z2) (by dsimp only [r0]; linarith [min_le_right z1.im z2.im])
    by_contra hall
    have hbad : ∀ n : ℕ, ∃ u1 u2, u1 ∈ ball z1 (min r0 (1 / ((n : ℝ) + 1))) ∧
        u2 ∈ ball z2 (min r0 (1 / ((n : ℝ) + 1))) ∧ sOrb21 u1 u2 ∧
        ¬ (sOrb21 z1 z2 ∧ (z1 = z2 → u1 = u2)) := fun n => by_contra fun hno =>
      hall ⟨_, lt_min hr0 (by positivity),
        (ball_subset_ball (min_le_left _ _)).trans (ball_subset_closedBall.trans hc1),
        (ball_subset_ball (min_le_left _ _)).trans (ball_subset_closedBall.trans hc2),
        fun u1 h1 u2 h2 ho => by_contra fun hn => hno ⟨u1, u2, h1, h2, ho, hn⟩⟩
    have hFin := (sl2_proper_disc (isCompact_closedBall z1 r0) (isCompact_closedBall z2 r0)
      hc1 hc2).union (sl2_proper_disc (isCompact_closedBall z1 r0)
      ((isCompact_closedBall z2 r0).image_of_continuousOn fun _ hw =>
        (cAt_c.div (cAt_c.mul continuousAt_id)
          (mul_ne_zero (by norm_num : (21 : ℂ) ≠ 0) (ne_zero_uhp (hc2 hw)))).continuousWithinAt)
      hc1 (by rintro _ ⟨_, hw, rfl⟩; exact w21_mem (hc2 hw)))
    have htag : ∀ n : ℕ, ∃ t : Bool × hFin.toFinset, t.2.1 ∈ Gamma0 21 ∧
        (if t.1 then -1 / (21 * moebius t.2.1 (hbad n).choose) else moebius t.2.1 (hbad n).choose) =
          (hbad n).choose_spec.choose := fun n => by
      obtain ⟨h1, h2, ho, _⟩ := (hbad n).choose_spec.choose_spec
      have c1 := ball_subset_closedBall (ball_subset_ball (min_le_left _ _) h1)
      have c2 := ball_subset_closedBall (ball_subset_ball (min_le_left _ _) h2)
      rcases ho with ⟨γ, hγ, he⟩ | ⟨γ, hγ, he⟩
      · exact ⟨(false, ⟨γ, hFin.mem_toFinset.mpr (Or.inl ⟨_, c1,
          show moebius γ _ ∈ _ from he.symm ▸ c2⟩)⟩), hγ, he⟩
      · exact ⟨(true, ⟨γ, hFin.mem_toFinset.mpr (Or.inr ⟨_, c1, _, c2, by
          dsimp only [Pi.div_def, Pi.mul_def, id_eq]
          rw [← he]; field_simp [ne_zero_uhp (mb_mem γ (hc1 c1))]⟩)⟩), hγ, he⟩
    obtain ⟨t, hinf⟩ := Finite.exists_infinite_fiber fun n => (htag n).choose
    obtain ⟨emb, hmono, hmem⟩ := inf_subseq (infinite_coe_iff.mp hinf)
    have htk : ∀ k, (htag (emb k)).choose = t := fun k => hmem k
    have hγ0 : t.2.1 ∈ Gamma0 21 := by have h := (htag (emb 0)).choose_spec.1; rwa [htk 0] at h
    have hek : ∀ k, (if t.1 then -1 / (21 * moebius t.2.1 (hbad (emb k)).choose)
        else moebius t.2.1 (hbad (emb k)).choose) = (hbad (emb k)).choose_spec.choose := fun k => by
      have h := (htag (emb k)).choose_spec.2; rwa [htk k] at h
    have hu1 := h1n _ emb hmono fun k =>
      ball_subset_ball (min_le_right _ _) (hbad (emb k)).choose_spec.choose_spec.1
    have hu2 := h1n _ emb hmono fun k =>
      ball_subset_ball (min_le_right _ _) (hbad (emb k)).choose_spec.choose_spec.2.1
    cases hb : t.1 with
    | false =>
      have hf : moebius t.2.1 z1 = z2 := lim_uniq
        (((mb_an t.2.1 hz1).continuousAt.tendsto.comp hu1).congr fun k => by
          simpa [hb] using hek k) hu2
      refine (hbad (emb 0)).choose_spec.choose_spec.2.2.2 ⟨Or.inl ⟨t.2.1, hγ0, hf⟩, fun e => ?_⟩
      subst e; by_cases hpm : t.2.1 = 1 ∨ t.2.1 = -1
      · rcases hpm with h | h <;> simpa [hb, h, mb_1, mb_neg] using hek 0
      · exact (hneτ (ell21_norm_B hγ0 (hpm ∘ Or.inl) (hpm ∘ Or.inr) hz1 hf).1).elim
    | true =>
      have hf : -1 / (21 * moebius t.2.1 z1) = z2 := lim_uniq
        (((cAt_c.div (cAt_c.mul (mb_an t.2.1 hz1).continuousAt)
          (mul_ne_zero (by norm_num) (ne_zero_uhp (mb_mem t.2.1 hz1)))).tendsto.comp
          hu1).congr fun k => by simpa [hb] using hek k) hu2
      refine (hbad (emb 0)).choose_spec.choose_spec.2.2.2 ⟨Or.inr ⟨t.2.1, hγ0, hf⟩, fun e => ?_⟩
      subst e; have hB : etaQuotB21 z1 = 7 / etaQuotB21 z1 := by
        conv_lhs => rw [← hf]
        rw [(al_21 (mb_mem t.2.1 hz1)).1.1, inv21.1 t.2.1 hγ0 z1 hz1]
      exact (hnsq z1 hz1 rfl (by
        rw [eq_div_iff (BC21_ok.1 z1 hz1).2.2.1] at hB; linear_combination hB)).elim
  have hC_top : Tendsto (fun z => ‖C z‖) imTop atTop := tendsto_atTop.mpr fun R => by
      filter_upwards [hqC.eventually (ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 2)),
        q_lim_zero.norm.eventually (norm_zero (E := ℂ) ▸ ball_mem_nhds 0
          (show (0 : ℝ) < 1 / (2 * (max R 0 + 1)) by positivity))] with z hz1 hz2
      set q := exp (2 * (pi : ℂ) * I * z); have hqp : 0 < ‖q‖ := norm_pos.mpr (exp_ne_zero _)
      have h2 := norm_sub_norm_le (1 : ℂ) (q * C z); rw [norm_one, norm_sub_rev, norm_mul] at h2
      have h3' : ‖q‖ < 1 / (2 * (max R 0 + 1)) := by
        simpa only [mem_ball, dist_eq, norm_zero, sub_zero, abs_of_pos hqp] using hz2
      have h3 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (max R 0 + 1))).mp h3'
      have h1 : ‖q * C z - 1‖ < 1 / 2 := by simpa [C, q, d_norm] using hz1
      linarith [lt_of_mul_lt_mul_left (show ‖q‖ * (max R 0 + 1) < ‖q‖ * ‖C z‖ by linarith) hqp.le,
        le_max_left R 0]
  have hC1_top : Tendsto (fun z => ‖C (moebius (cRep 7 1) z)‖)
      imTop atTop :=
    (hC_top.comp (tendsto_comap_iff.mpr
      (by simpa [div_eq_inv_mul] using im_aff (a := 21) (b := 0) (by norm_num)))).congr'
      (ev_imTop fun _ hz => congrArg norm (c21_rep hz).1.2.symm)
  obtain ⟨hsub, hpole⟩ := cpt_3p prime_7 (by omega)
    (fun z hz => (hCa z hz).continuousAt.continuousWithinAt) hCi hC_top (fun _ => 0)
    (fun j hj => by fin_cases j; exacts [(hj rfl).elim, Or.inr hC1_top, Or.inl hC2, Or.inl hC3])
  let U : Set ℂ := (S : Set ℂ)ᶜ; have hUo : IsOpen U := S.finite_toSet.isClosed.isOpen_compl
  let Good (b : ℂ) := (∃ z ∈ UHP, C z = b) ∧
    (∀ z1 ∈ UHP, ∀ z2 ∈ UHP, C z1 = b → C z2 = b → sOrb21 z1 z2) ∧
    (∀ z ∈ UHP, C z = b → deriv C z ≠ 0)
  have hAo : IsOpen {b ∈ U | Good b} := isOpen_iff.mpr fun b ⟨hbU, ⟨z0, hz0, hCz0⟩, hun, hder⟩ => by
    obtain ⟨r1, hr1, hinj, hdnz⟩ := local_inj (hCa z0 hz0) (hder z0 hz0 hCz0)
    obtain ⟨r2, hr2, hb_up⟩ := isOpen_iff.mp open_uhp z0 hz0; set r := min r1 r2
    obtain ⟨ε1, hε1, hsurj⟩ := open_map_at (hCa z0 hz0) (hC_ne z0 hz0 _) (lt_min hr1 hr2)
    obtain ⟨ε2, hε2, hεU⟩ := isOpen_iff.mp hUo b hbU; by_contra hno
    have hexv : ∀ n : ℕ, ∃ v ∈ UHP, C v ∈ ball b (min (min ε1 ε2) (1 / ((n : ℝ) + 1))) ∧
        ∀ u ∈ ball z0 r, C u = C v → ¬ sOrb21 u v := fun n => by_contra fun hn =>
      hno ⟨min (min ε1 ε2) (1 / ((n : ℝ) + 1)), lt_min (lt_min hε1 hε2) (by positivity),
        fun b' hb' => by
        obtain ⟨u0, hu0, hCu0⟩ := hsurj
          (hCz0.symm ▸ ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hb')
        have hu0u := hb_up (ball_subset_ball (min_le_right _ _) hu0)
        have hall : ∀ v ∈ UHP, C v = b' → sOrb21 u0 v := fun v hv hCv =>
          let ⟨u, hu, hCu, huv⟩ : ∃ u ∈ ball z0 r, C u = b' ∧ sOrb21 u v :=
            by_contra fun h' => hn ⟨v, hv, hCv.symm ▸ hb', fun u hu c ho => h' ⟨u, hu, c.trans hCv,
              ho⟩⟩
          hinj (ball_subset_ball (min_le_left _ _) hu0)
            (ball_subset_ball (min_le_left _ _) hu) (hCu0.trans hCu.symm) ▸ huv
        exact ⟨hεU (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hb'),
          ⟨u0, hu0u, hCu0⟩, fun v1 hv1 v2 hv2 c1 c2 =>
            hR_trans hv1 (hR_symm hu0u (hall v1 hv1 c1)) (hall v2 hv2 c2),
          fun v hv c => (hR_C hu0u (hall v hv c)).2
            (hdnz u0 (ball_subset_ball (min_le_left _ _) hu0))⟩⟩
    have hbl := h1n (fun n => C (hexv n).choose) id strictMono_id fun n =>
      ball_subset_ball (min_le_right _ _) (hexv n).choose_spec.2.1
    obtain ⟨w, φ, γ, hw, hφ, hγ, hwl⟩ := hsub _ b (fun _ _ => (hS_mem hbU).1)
      (fun n => (hexv n).choose_spec.1) hbl
    have hCw : C w = b := lim_uniq (((hCa w hw).continuousAt.tendsto.comp hwl).congr
      fun n => hCi _ (hγ n) _ (hexv (φ n)).choose_spec.1) (hbl.comp hφ.tendsto_atTop)
    obtain ⟨g, hgw, _, hgo, hga⟩ := hR_act hw (hun w hw z0 hz0 hCw hCz0)
    have hbn : ball z0 r ∈ nhds (g w) := by rw [hgw]; exact ball_mem_nhds z0 (lt_min hr1 hr2)
    obtain ⟨k, hk⟩ := ((hga.continuousAt.tendsto.comp hwl).eventually hbn).exists
    have hvk := (hexv (φ k)).choose_spec.1
    have hvo := hR_trans hvk (Or.inl ⟨γ k, hγ k, rfl⟩) (hgo _ (mb_mem _ hvk)).2
    exact (hexv (φ k)).choose_spec.2.2 _ hk (hR_C hvk hvo).1 (hR_symm hvk hvo)
  have hBo : IsOpen {b ∈ U | ¬ Good b} := isOpen_iff.mpr fun b ⟨hbU, hnb'⟩ => by
    obtain ⟨εU, hεU, hbεU⟩ := isOpen_iff.mp hUo b hbU
    by_cases hex : ∃ z ∈ UHP, C z = b
    · by_cases hun : ∀ z1 ∈ UHP, ∀ z2 ∈ UHP, C z1 = b → C z2 = b → sOrb21 z1 z2
      · obtain ⟨z0, hz0, hCz0, hd0⟩ : ∃ z0 ∈ UHP, C z0 = b ∧ deriv C z0 = 0 :=
          by_contra fun h => hnb' ⟨hex, hun, fun z hz hc hd => h ⟨z, hz, hc, hd⟩⟩
        obtain ⟨r, hr, hru, _, hsp⟩ := hsep hz0 hz0 (hCz0 ▸ hbU)
        obtain ⟨ε, hε, hspl⟩ := root_split (hCa z0 hz0) hd0 (hC_ne z0 hz0 _) hr
        exact ⟨min εU ε, lt_min hεU hε, fun b' hb' =>
          ⟨hbεU (ball_subset_ball (min_le_left _ _) hb'),
            if hbb : b' = b then hbb ▸ hnb' else fun ⟨_, hu', _⟩ =>
              let ⟨z1, hz1, z2, hz2, hne, c1, c2⟩ := hspl b'
                (norm_pos.mpr (sub_ne_zero.mpr (hCz0.symm ▸ hbb)))
                (by simpa [hCz0, d_norm] using
                  mem_ball.mp (ball_subset_ball (min_le_right _ _) hb'))
              hne ((hsp z1 hz1 z2 hz2 (hu' z1 (hru hz1) z2 (hru hz2) c1 c2)).2 rfl)⟩⟩
      · obtain ⟨z1, hz1, z2, hz2, c1, c2, hnr⟩ :
            ∃ z1 ∈ UHP, ∃ z2 ∈ UHP, C z1 = b ∧ C z2 = b ∧ ¬ sOrb21 z1 z2 :=
          by_contra fun h => hun fun u1 hu1 u2 hu2 d1 d2 => by_contra fun n => h ⟨u1, hu1, u2, hu2,
            d1, d2, n⟩
        obtain ⟨r, hr, hu1, hu2, hsp⟩ := hsep hz1 hz2 (c1 ▸ hbU)
        obtain ⟨ε1, hε1, hs1⟩ := open_map_at (hCa z1 hz1) (hC_ne z1 hz1 _) hr
        obtain ⟨ε2, hε2, hs2⟩ := open_map_at (hCa z2 hz2) (hC_ne z2 hz2 _) hr
        refine ⟨min εU (min ε1 ε2), lt_min hεU (lt_min hε1 hε2), fun b' hb' =>
          ⟨hbεU (ball_subset_ball (min_le_left _ _) hb'), fun ⟨_, hu', _⟩ => ?_⟩⟩
        obtain ⟨v1, hv1,
          d1⟩ := hs1 (c1.symm ▸ ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hb')
        obtain ⟨v2, hv2,
          d2⟩ := hs2 (c2.symm ▸ ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hb')
        exact hnr (hsp v1 hv1 v2 hv2 (hu' v1 (hu1 hv1) v2 (hu2 hv2) d1 d2)).1
    · by_contra hno
      have hv : ∀ n : ℕ, ∃ z ∈ UHP, C z ∈ ball b (1 / ((n : ℝ) + 1)) := fun n =>
        by_contra fun hn => hno ⟨_, lt_min hεU (by positivity), fun b' hb' =>
          ⟨hbεU (ball_subset_ball (min_le_left _ _) hb'), fun ⟨⟨z, hz, hc⟩, _⟩ =>
            hn ⟨z, hz, hc.symm ▸ ball_subset_ball (min_le_right _ _) hb'⟩⟩⟩
      have hbl := h1n (fun n => C (hv n).choose) id strictMono_id fun n => (hv n).choose_spec.2
      obtain ⟨w, φ, γ, hw, hφ, hγ, hwl⟩ := hsub _ b (fun _ _ => (hS_mem hbU).1)
        (fun n => (hv n).choose_spec.1) hbl
      exact hex ⟨w, hw, lim_uniq (((hCa w hw).continuousAt.tendsto.comp hwl).congr
        fun n => hCi _ (hγ n) _ (hv (φ n)).choose_spec.1) (hbl.comp hφ.tendsto_atTop)⟩
  have hAne : (U ∩ {b ∈ U | Good b}).Nonempty := by
    let q (z : ℂ) := exp (2 * (pi : ℂ) * I * z); have hT : T ∈ Gamma0 21 := T_mem_G0 21
    obtain ⟨Ψ, B1, hB1, hΨa, hΨ0, hΨeq, hΨpre⟩ := q_lift (G := fun z => (C z)⁻¹) (B := 1)
      (fun z hz => (hCa z (one_pos.trans hz)).inv (hCn z (one_pos.trans hz)))
      (fun z hz => congrArg Inv.inv (moeb_T z ▸ hCi _ hT z (one_pos.trans hz))) BC21_ok.2.2.2.2
    have _ := im_neBot
    have hΨd : deriv Ψ 0 = 1 := lim_uniq
      (((hasDerivAt_iff_tendsto_slope.mp hΨa.differentiableAt.hasDerivAt).comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ q_lim_zero
          (ev_all fun _ => exp_ne_zero _))).congr'
        (eventually_comap.mpr (eventually_atTop.mpr ⟨B1 + 1, fun _ _ z hz => by
          change slope Ψ 0 (q z) = (q z * C z)⁻¹
          rw [slope_def_field, hΨ0, sub_zero, sub_zero, hΨeq z (by linarith), div_eq_mul_inv,
            ← mul_inv_rev]⟩)))
      (by simpa [q, C] using hqC.inv₀ one_ne_zero : Tendsto (fun z => (q z * C z)⁻¹)
        imTop (nhds 1))
    obtain ⟨r1, hr1, hΨinj, hΨdn⟩ := local_inj hΨa (hΨd ▸ one_ne_zero)
    set r := min r1 (Real.exp (-(2 * pi * B1))); have hrp : 0 < r := lt_min hr1 (exp_pos _)
    obtain ⟨ε, hε, hΨsurj⟩ := open_map_at hΨa (fun ht => one_ne_zero (hΨd.symm.trans
      (hΨa.differentiableAt.hasDerivAt.unique ((hasDerivAt_const (0 : ℂ) (0 :
        ℂ)).congr_of_eventuallyEq
        ((ev_nhdsW.mp (ord_top.mp ht)).mono fun x hx =>
          if h : x = 0 then h ▸ hΨ0 else (sub_eq_zero.mp (hx h)).trans hΨ0))))) hrp
    set B2 := max B1 (-Real.log r / (2 * pi) + 1)
    have hB1p : 0 < B1 := one_pos.trans_le ((le_max_right _ _).trans hB1)
    obtain ⟨M, _, hMp⟩ := hpole (21 * B2)
    obtain ⟨R0, hR0⟩ := S.finite_toSet.isBounded.subset_closedBall 0
    set b : ℂ := ((max (max M (1 / ε)) (max R0 1) + 1 : ℝ) : ℂ)
    have hbn : ‖b‖ = max (max M (1 / ε)) (max R0 1) + 1 := by
      have hp : 0 < max (max M (1 / ε)) (max R0 1) + 1 :=
        by linarith [le_max_right R0 1, le_max_right (max M (1 / ε)) (max R0 1)]
      dsimp only [b]; rw [norm_real, norm_eq_abs, abs_of_pos hp]
    have hbU : b ∈ U := fun hS => by
      linarith [show ‖b‖ ≤ R0 by
        simpa using hR0 hS, hbn, le_max_left R0 1, le_max_right (max M (1 / ε)) (max R0 1)]
    obtain ⟨q0, hq0, hΨq0⟩ := hΨsurj (show b⁻¹ ∈ ball (Ψ 0) ε by
      simpa [hΨ0, norm_inv] using inv_strictAnti₀ (by positivity)
        (show 1 / ε < ‖b‖ by
          linarith [hbn, le_max_right M (1 / ε), le_max_left (max M (1 / ε)) (max R0 1)]))
    obtain ⟨z0, hz0B, hqz0, _, hdz0⟩ := hΨpre q0
      (norm_pos.mpr fun h0 => inv_ne_zero (hS_mem hbU).1 (by rw [← hΨq0, h0, hΨ0]))
      (lt_of_lt_of_le (by simpa only [mem_ball, dist_zero_right] using hq0) (min_le_right _ _))
    have hz0u : z0 ∈ UHP := hB1p.trans hz0B
    have hCz0 : C z0 = b := inv_injective (by rw [← hΨeq z0 hz0B, hqz0, hΨq0])
    have hall : ∀ z ∈ UHP, C z = b → sOrb21 z z0 := fun z hz hCz => by
      obtain ⟨w, hwB2, hzw⟩ : ∃ w : ℂ, B2 < w.im ∧ sOrb21 z w := by
        obtain ⟨j, w, γ, hγ, hwB, heq, hj⟩ := hMp z hz
          (by
            rw [hCz, hbn]; linarith [le_max_left M (1 / ε), le_max_left (max M (1 / ε)) (max R0 1)])
        have : 0 < B2 := hB1p.trans_le (le_max_left _ _); fin_cases j
        · exact ⟨w, by linarith, Or.inl ⟨γ, hγ, by simpa [cRep, mb_1] using heq⟩⟩
        · exact ⟨w / 21, by simp; linarith, Or.inr ⟨γ, hγ, by
            rw [heq]; simp [cRep, moeb_S]; field_simp [ne_zero_uhp (show 0 < w.im by linarith)]⟩⟩
        · exact (hj.resolve_left (by intro h; cases h) hC2).elim
        · exact (hj.resolve_left (by intro h; cases h) hC3).elim
      have hqw : q w ∈ ball 0 r1 := mem_ball.mpr (by
        rw [dist_zero_right, norm_exp,
          show (2 * (pi : ℂ) * I * w).re = -(2 * pi * w.im) by simp]
        have := (div_lt_iff₀ (mul_pos two_pos pi_pos)).mp
          (show -Real.log r / (2 * pi) < w.im by
            linarith [le_max_right B1 (-Real.log r / (2 * pi) + 1)])
        exact (by rw [← Real.exp_log hrp]; exact exp_lt_exp.mpr (by linarith) : _ < r).trans_le
          (min_le_left _ _))
      obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.mp
        ((hΨinj hqw (ball_subset_ball (min_le_left _ _) hq0)
          (by rw [hΨeq w ((le_max_left _ _).trans_lt hwB2), (hR_C hz hzw).1, hCz,
            hΨq0])).trans hqz0.symm)
      have hpi : (2 : ℂ) * pi * I ≠ 0 := by simp [pi_ne_zero, I_ne_zero]
      exact hR_trans hz hzw (Or.inl ⟨T ^ (-k), (Gamma0 21).zpow_mem hT (-k),
        (mb_Tz (-k) w).trans (mul_left_cancel₀ hpi
          (by rw [mul_add, Int.cast_neg]; linear_combination hk))⟩)
    exact ⟨b, hbU, hbU, ⟨z0, hz0u, hCz0⟩,
      fun z1 hz1 z2 hz2 c1 c2 => hR_trans hz1 (hall z1 hz1 c1) (hR_symm hz2 (hall z2 hz2 c2)),
      fun z hz c => (hR_C hz0u (hR_symm hz (hall z hz c))).2 fun hd0 =>
        hΨdn q0 (ball_subset_ball (min_le_left _ _) hq0)
          (hdz0 (by
            simpa [hd0] using ((hCa z0 hz0u).differentiableAt.hasDerivAt.fun_inv (hCn z0
            hz0u)).deriv))⟩
  have haU : a ∈ U := fun hS => by
    simp only [S, mem_coe, mem_insert, mem_union, Multiset.mem_toFinset,
      mem_roots (hpS hs7).1, mem_roots (hpS hns7).1, (hpS hs7).2, (hpS hns7).2] at hS
    have hn7 : ‖s7‖ ^ 2 = 7 := by simp [s7, norm_real, sq_abs]
    rcases hS with rfl | rfl | hp | hp
    · exact ha0 rfl
    · have hτu : τ1 ∈ UHP := by change 0 < τ1.im; simp [τ1]
      let γτ : SL2 := ⟨!![4, -1; 21, -5], by norm_num⟩
      have hs3 : (sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast sq_sqrt (by norm_num)
      exact hnb _ (weierstrass_equation_21 hτu).1 (ell21_norm_B (γ := γτ)
        (Gamma0_mem.mpr ((zm_dvd 21 21).mpr dvd_rfl))
        (fun h => by simpa [γτ] using mat_at (congrArg Subtype.val h) 0 0)
        (fun h => by simpa [γτ] using mat_at (congrArg Subtype.val h) 0 0) hτu (by
          have hd := mb_den γτ hτu; dsimp [moebius, γτ] at hd ⊢; push_cast at hd ⊢
          rw [div_eq_iff hd]; dsimp [τ1]
          linear_combination (1 / 84 : ℂ) * hs3 - (sqrt 3 : ℂ) ^ 2 / 84 * I_sq)).2
    · exact hnb s7 hp hn7
    · exact hnb (-s7) hp (by rwa [norm_neg])
  exact by_contra fun hng => (compl_preconn S _ _ hAo hBo
    (fun b hb => (em (Good b)).imp (⟨hb, ·⟩) (⟨hb, ·⟩)) hAne)
    ⟨a, haU, haU, hng⟩ |> fun ⟨_, _, ⟨_, h1⟩, _, h2⟩ => h2 h1
private lemma XY21_ok : (∀ z ∈ UHP, AnalAt ℂ etaQuotB21 z ∧ AnalAt ℂ etaQuotC21 z ∧
      AnalAt ℂ weierstrassX21 z ∧ AnalAt ℂ weierstrassY21 z ∧ AnalAt ℂ inflectionLine21 z) ∧
    (∀ γ ∈ Gamma0 21, ∀ z ∈ UHP, weierstrassX21 (moebius γ z) = weierstrassX21 z ∧
      weierstrassY21 (moebius γ z) = weierstrassY21 z ∧
      inflectionLine21 (moebius γ z) = inflectionLine21 z ∧
      counterexample21 (moebius γ z) = counterexample21 z) := by
  refine ⟨fun z hz => ?_, fun γ hγ z hz => ?_⟩
  · obtain ⟨hB, hC, _⟩ := BC21_ok.1 z hz
    have hX : AnalAt ℂ weierstrassX21 z := (hB.mul hC).sub an_const
    have hY : AnalAt ℂ weierstrassY21 z :=
      ((((hB.mul hC).sub an_const).mul hB).add (hB.mul hC)).add an_const
    exact ⟨hB, hC, hX, hY, (hY.sub an_const).sub (an_const.mul (hX.sub an_const))⟩
  · obtain ⟨hiB, hiC⟩ := inv21
    have hX : weierstrassX21 (moebius γ z) = weierstrassX21 z := by
      simp only [weierstrassX21, hiB γ hγ z hz, hiC γ hγ z hz]
    have hY : weierstrassY21 (moebius γ z) = weierstrassY21 z := by
      simp only [weierstrassY21, hiB γ hγ z hz, hiC γ hγ z hz]
    have hL : inflectionLine21 (moebius γ z) = inflectionLine21 z := by
      simp only [inflectionLine21, hX, hY]
    exact ⟨hX, hY, hL, by simp only [counterexample21, hX, hL]⟩
private lemma ord_neT {f g : ℂ → ℂ} {c : ℂ} (hf : ∀ z ∈ UHP, AnalAt ℂ f z) (hc : c ≠ 0)
    (hlim : Tendsto (fun z => g z * f z) imTop (nhds c))
    {z : ℂ} (hz : z ∈ UHP) : meromorphicOrderAt f z ≠ ⊤ := fun ht => hc <| by
  have hev := ev_nhdsW.mp (ord_top.mp ht)
  have h0 : ∀ w ∈ UHP, f w = 0 := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hf pconn_uhp hz (hev.mono fun u hu => if e : u = z then e ▸ lim_uniq
      (hf z hz).continuousAt.continuousWithinAt
      (lim_const.congr' ((ord_top.mp ht).mono fun _ h => h.symm)) else hu e)
  have _ := im_neBot
  exact lim_uniq hlim (lim_const.congr' (eventually_comap.mpr
    (eventually_atTop.mpr ⟨1, fun _ _ w hw => by simp [h0 w (by change 0 < w.im; linarith)]⟩)))
private lemma cex21_cusp_mod : HasNoCuspZerosOrPoles counterexample21 ∧
      IsModularFunctionFor (Gamma0 (3 * 7)) counterexample21 := by
  obtain ⟨han, hinv⟩ := XY21_ok; obtain ⟨_, _, hX0, _, hL0, _, _, hfin⟩ := cusp21_lim
  obtain ⟨hr_lo, hr_hi, _, _, _, _, _, _, hinf_id⟩ := torsion21_properties
  have hXr : Tendsto (fun z => exp (2 * pi * I * z) ^ 2 *
      (weierstrassX21 z - torsionX21)) imTop (nhds 1) :=
    (show Tendsto (fun z => _ * weierstrassX21 z - _ ^ 2 * (torsionX21 : ℂ)) _ (nhds 1) by
      simpa using hX0.sub ((q_lim_zero.pow 2).mul_const (torsionX21 : ℂ))).congr fun _ => by ring
  have hg_all : ∀ j : Fin 4, ∃ c : ℂ, c ≠ 0 ∧
      Tendsto (fun z => counterexample21 (moebius (cRep 7 j) z))
        imTop (nhds c) := fun j => by
    by_cases hj : j = 0
    · subst hj; have h0l := (hXr.pow 3).div (hL0.pow 2) (by norm_num)
      simp only [one_pow, div_one] at h0l; refine ⟨1, one_ne_zero, h0l.congr fun z => ?_⟩
      change (exp (2 * (pi : ℂ) * I * z) ^ 2 * (weierstrassX21 z - torsionX21)) ^ 3 /
        (exp (2 * (pi : ℂ) * I * z) ^ 3 * inflectionLine21 z) ^ 2 = _
      rw [show cRep 7 0 = 1 from rfl, mb_1]; unfold counterexample21
      have hqn : exp (2 * (pi : ℂ) * I * z) ≠ 0 := exp_ne_zero _; field_simp [hqn]
    · obtain ⟨x, y, hxs, hxy, hxl, hyl⟩ := hfin j hj
      have hxr : x - torsionX21 ≠ 0 := fun h => by
        have hr := congrArg Complex.re (sub_eq_zero.mp h)
        rcases hxs with rfl | rfl | rfl <;> simp at hr <;> linarith
      have hℓ : y - torsionY21 - torsionSlope21 * (x - torsionX21) ≠ 0 := fun h =>
        pow_ne_zero 3 hxr (by simpa [h] using (hinf_id x y hxy).symm)
      exact ⟨_, div_ne_zero (pow_ne_zero 3 hxr) (pow_ne_zero 2 hℓ),
        ((hxl.sub_const _).pow 3).div (((hyl.sub_const _).sub ((hxl.sub_const _).const_mul _)).pow
          2)
          (pow_ne_zero 2 hℓ)⟩
  have hcusp : HasNoCuspZerosOrPoles counterexample21 :=
    cusp_lim_3p prime_7 (by omega) (fun γ hγ z hz => (hinv γ hγ z hz).2.2.2)
      (fun j => (hg_all j).choose_spec.1) (fun j => (hg_all j).choose_spec.2)
  refine ⟨hcusp, fun z hz => (((han z hz).2.2.1.sub an_const).pow 3).meromorphicAt.div
      ((han z hz).2.2.2.2.pow 2).meromorphicAt, fun z hz => ?_,
    fun γ hγ _ hz => nhdsW_le (ev_mono (open_uhp.mem_nhds hz)
      fun w hw => (hinv γ hγ w hw).2.2.2), fun σ => growth_lim (hcusp σ).choose_spec.2⟩
  have aX : MeroAt (fun w => weierstrassX21 w - torsionX21) z :=
    ((han z hz).2.2.1.sub an_const).meromorphicAt
  have aL : MeroAt inflectionLine21 z := (han z hz).2.2.2.2.meromorphicAt
  have hd := meromorphicOrderAt_div (f := fun w => (weierstrassX21 w - torsionX21) ^ 3)
    (g := fun w => inflectionLine21 w ^ 2) (aX.pow 3) (aL.pow 2)
  change meromorphicOrderAt ((fun w => (weierstrassX21 w - torsionX21) ^ 3) /
    (fun w => inflectionLine21 w ^ 2)) z ≠ ⊤
  rw [hd, ord_pow aX, ord_pow aL]
  lift meromorphicOrderAt (fun w => weierstrassX21 w - torsionX21) z to ℤ using
    ord_neT (fun w hw => (han w hw).2.2.1.sub an_const)
      one_ne_zero hXr hz with a
  lift meromorphicOrderAt inflectionLine21 z to ℤ using
    ord_neT (fun w hw => (han w hw).2.2.2.2) one_ne_zero hL0 hz with b
  exact WithTop.coe_ne_top
private lemma simp_ord {f : ℂ → ℂ} {z : ℂ} (hf : AnalAt ℂ f z) (h0 : f z = 0) (hd : deriv f z ≠ 0) :
    meromorphicOrderAt f z = (1 : ℤ) := by
  have hne : meromorphicOrderAt f z ≠ ⊤ := fun ht => hd <| by
    have hev : f =ᶠ[nhds z] fun _ => (0 : ℂ) := (ev_nhdsW.mp (ord_top.mp ht)).mono fun w hw =>
        if e : w = z then by subst e; exact h0 else hw e
    exact hf.differentiableAt.hasDerivAt.unique ((hasDerivAt_const z (0 : ℂ)).congr_of_eventuallyEq
      hev)
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hne
  have hnn : 0 ≤ k := by exact_mod_cast (hk ▸ hf.meromorphicOrderAt_nonneg : (0 : WithTop ℤ) ≤ k)
  lift k to ℕ using hnn; obtain ⟨g, hga, hgz, hfg⟩ := (ord_int hf.meromorphicAt).mp hk.symm
  rcases k with _ | _ | m
  · have hf0 : Tendsto f (nhdsWithin z {z}ᶜ) (nhds 0) := h0 ▸ hf.continuousAt.continuousWithinAt
    exact (hgz (lim_uniq hga.continuousAt.continuousWithinAt
      (hf0.congr' (hfg.mono fun _ h => by simpa using h)))).elim
  · simpa using hk.symm
  · have h1 : HasDerivAt (fun w => (w - z) ^ (m + 2) * g w) 0 z := by
      have h := (((hasDerivAt_id z).sub_const z).pow (m + 2)).mul hga.differentiableAt.hasDerivAt
      have he : ((m + 2 : ℕ) : ℂ) * (z - z) ^ (m + 2 - 1) * 1 * g z +
          (z - z) ^ (m + 2) * deriv g z = 0 := by
        rw [sub_self, show m + 2 - 1 = m + 1 by omega,
          zero_pow (by omega : m + 1 ≠ 0), zero_pow (by omega : m + 2 ≠ 0)]; ring
      exact he ▸ h
    have hev : (fun w => (w - z) ^ (m + 2) * g w) =ᶠ[nhds z] f := (ev_nhdsW.mp hfg).mono fun w hw =>
        if e : w = z then by subst e; simp [h0, zero_pow (by omega : m + 2 ≠ 0)]
        else by
          have he : f w = (w - z) ^ ((m + 2 : ℕ) : ℤ) * g w := by push_cast; exact hw e
          rw [zpow_natCast] at he; exact he.symm
    exact (hd (h1.congr_of_eventuallyEq hev.symm).deriv).elim
private lemma cex21_divisor : HasTripleDegreeZeroDivisor (Gamma0 (3 * 7)) counterexample21 := by
  obtain ⟨hr_lo, hr_hi, _, _, hy_lo, h2y_pos, hcr, _, _⟩ := torsion21_properties
  set r0 := torsionX21; set y0 := torsionY21
  have hy_hi : y0 < 256 / 100 := by
    have : (2 * y0 + r0) ^ 2 < (811 / 100) ^ 2 := by nlinarith [sq_nonneg (r0 - 299 / 100)]
    nlinarith
  let mkB (y : ℝ) := (y - r0 - 3) / (r0 + 1)
  have hpt : ∀ y : ℝ, y ^ 2 + r0 * y = r0 ^ 3 - 4 * r0 - 1 → mkB y ≠ 0 → mkB y ^ 2 ≠ 7 →
      (7 / mkB y) ^ 2 ≠ 7 → 2 * (r0 + 2) - 3 * mkB y - 14 ≠ 0 →
      let b0 := mkB y; let c0 := (r0 + 2) / b0
      ∃ z0 ∈ UHP, etaQuotB21 z0 = b0 ∧ etaQuotC21 z0 = c0 ∧
        weierstrassX21 z0 = r0 ∧ weierstrassY21 z0 = y ∧
        (∀ z ∈ UHP, etaQuotB21 z = b0 → etaQuotC21 z = c0 →
          ∃ γ ∈ Gamma0 21, moebius γ z0 = z) ∧
        ramificationIndex (Gamma0 (3 * 7)) z0 = 1 ∧
        meromorphicOrderAt (fun w => weierstrassX21 w - r0) z0 = (1 : ℤ) := by
    intro y hy hbn hb7 hb7' hnb b0 c0; have hbc : b0 * c0 = r0 + 2 := mul_dcan _ hbn
    have hyb : (r0 + 1) * b0 + r0 + 3 = y := by dsimp [b0, mkB]; rw [mul_dcan _ (by linarith)]; ring
    have hcn : c0 ≠ 0 := div_ne_zero (by linarith) hbn
    have hbnc : (b0 : ℂ) ≠ 0 := ofReal_ne_zero.mpr hbn
    have hcnc : (c0 : ℂ) ≠ 0 := ofReal_ne_zero.mpr hcn
    have hR0 : b0 ^ 2 * c0 - b0 * c0 ^ 2 + 3 * b0 * c0 - b0 + 7 * c0 = 0 :=
      (mul_eq_zero.mp (show b0 * (b0 * c0 - 1) * _ = 0 by
        rw [show b0 * (b0 * c0 - 1) * _ = y ^ 2 + r0 * y - (r0 ^ 3 - 4 * r0 - 1) by
          rw [← hyb, show r0 = b0 * c0 - 2 by linarith]; ring]; linarith)).resolve_left
        (mul_ne_zero hbn (by linarith))
    have hR0c : (b0 : ℂ) ^ 2 * c0 - b0 * c0 ^ 2 + 3 * b0 * c0 - b0 + 7 * c0 = 0 := by
      exact_mod_cast hR0
    have hrts : ∀ b : ℂ, b ^ 2 * c0 - b * c0 ^ 2 + 3 * b * c0 - b + 7 * c0 = 0 →
        b = b0 ∨ b = 7 / (b0 : ℂ) := fun b hR => by
      have hf : (c0 : ℂ) * b0 * (b - b0) * (b - 7 / b0) = 0 := by
        rw [show (c0 : ℂ) * b0 * (b - b0) * (b - 7 / b0) = b0 * (b ^ 2 * c0 - b * c0 ^ 2 +
          3 * b * c0 - b + 7 * c0) - b * (b0 ^ 2 * c0 - b0 * c0 ^ 2 + 3 * b0 * c0 - b0 + 7 * c0) by
          field_simp [hbnc]; ring, hR, hR0c]; ring
      exact (mul_eq_zero.mp hf).imp (fun h => sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left
        (mul_ne_zero hcnc hbnc))) sub_eq_zero.mp
    obtain ⟨⟨z', hz', hCz'⟩, huniq, hder⟩ := etaC21_fiber hcnc fun b hR => by
      rcases hrts b hR with rfl | rfl
      · simpa [norm_real, sq_abs] using hb7
      · simpa [norm_div, norm_real, div_pow, sq_abs] using hb7'
    obtain ⟨z0, hz0, hBz, hCz⟩ : ∃ z0 ∈ UHP, etaQuotB21 z0 = b0 ∧ etaQuotC21 z0 = c0 := by
      rcases hrts _ (by have h := (weierstrass_equation_21 hz').1; rwa [hCz'] at h) with h | h
      · exact ⟨z', hz', h, hCz'⟩
      · exact ⟨-1 / (21 * z'), w21_mem hz', by
          rw [(al_21 hz').1.1, h]; field_simp [hbnc], by rw [(al_21 hz').1.2, hCz']⟩
    have hXz : weierstrassX21 z0 = r0 := by
      unfold weierstrassX21; rw [hBz, hCz]; exact_mod_cast (show b0 * c0 - 2 = r0 by linarith)
    have hYz : weierstrassY21 z0 = y := by
      unfold weierstrassY21; rw [hBz, hCz]
      exact_mod_cast (show (b0 * c0 - 1) * b0 + b0 * c0 + 1 = y by rw [hbc]; linarith [hyb])
    refine ⟨z0, hz0, hBz, hCz, hXz, hYz, fun z hz eb ec =>
      (huniq z0 hz0 z hz hCz ec).resolve_right fun ⟨γ, hγ, he⟩ => hb7 (by
        have h1 : (b0 : ℂ) = 7 / b0 := by
          have h2 := (al_21 (mb_mem γ hz0)).1.1
          rw [he, eb, inv21.1 γ hγ z0 hz0, hBz] at h2; exact h2
        have : (b0 : ℂ) ^ 2 = 7 := by rw [eq_div_iff hbnc] at h1; linear_combination h1
        exact_mod_cast this),
      ramIdx_one (neg1_G0 _) hz0 fun γ hγ he hf => hb7 (by
        have := (ell21_norm_B hγ (fun e => by simp [e, IsEllipticElem] at he)
          (fun e => by simp [e, IsEllipticElem] at he) hz0 hf).2
        rwa [hBz, norm_real, norm_eq_abs, sq_abs] at this),
      simp_ord ((XY21_ok.1 z0 hz0).2.2.1.sub an_const)
        (by simp [hXz]) fun hdX0 => hder z0 hz0 hCz ?_⟩
    obtain ⟨hBa, hCa, hXa, _⟩ := XY21_ok.1 z0 hz0
    have hdB := hBa.differentiableAt.hasDerivAt; have hdC := hCa.differentiableAt.hasDerivAt
    have hXd : deriv etaQuotB21 z0 * c0 + b0 * deriv etaQuotC21 z0 = 0 := by
      have hdX : HasDerivAt (fun w => weierstrassX21 w - (r0 : ℂ)) _ z0 :=
        ((hdB.mul hdC).sub_const (2 : ℂ)).sub_const (r0 : ℂ)
      rw [← hBz, ← hCz]; simpa [hdX0] using hdX.deriv.symm
    have hRd := (((((hdB.pow 2).mul hdC).sub (hdB.mul (hdC.pow 2))).add
      ((hdB.const_mul 3).mul hdC)).sub hdB |>.add (hdC.const_mul 7)).unique
      ((hasDerivAt_const z0 (0 : ℂ)).congr_of_eventuallyEq
        (ev_mono (open_uhp.mem_nhds hz0) fun _ hw => (weierstrass_equation_21 hw).1))
    simp only [Pi.pow_apply, hBz, hCz] at hRd
    have hrel : (c0 : ℂ) * (2 * b0 * c0 - 3 * b0 - 14) * deriv etaQuotC21 z0 = 0 := by
      push_cast at hRd
      linear_combination -(c0 : ℂ) * hRd - deriv etaQuotC21 z0 * hR0c +
        (2 * (b0 : ℂ) * c0 - c0 ^ 2 + 3 * c0 - 1) * hXd
    exact (mul_eq_zero.mp hrel).resolve_left (mul_ne_zero hcnc (by
      rw [show 2 * (b0 : ℂ) * c0 = 2 * ((r0 : ℂ) + 2) by
        rw [mul_assoc]; exact_mod_cast congrArg (2 * ·) hbc]
      exact_mod_cast hnb))
  have hrp : 0 < r0 + 1 := by linarith only [hr_lo]
  have hd7 : ∀ {t : ℝ}, t ≠ 0 → t ^ 2 ≠ 7 → (7 / t) ^ 2 ≠ 7 := fun ht h2 h => h2 (by
    rw [div_pow, div_eq_iff (pow_ne_zero 2 ht)] at h; linarith only [h])
  obtain ⟨hb1l, hb1u⟩ : -1 < mkB y0 ∧ mkB y0 < -4 / 5 :=
    ⟨(lt_div_iff₀ hrp).mpr (by linarith only [hy_lo]),
     (div_lt_iff₀ hrp).mpr (by linarith only [hr_lo, hy_hi])⟩
  have hb2 : mkB (-y0 - r0) < -285 / 100 :=
    (div_lt_iff₀ hrp).mpr (by linarith only [hr_lo, hr_hi, hy_lo])
  have hsq1 : mkB y0 ^ 2 ≠ 7 := by nlinarith only [hb1l, hb1u]
  have hsq2 : mkB (-y0 - r0) ^ 2 ≠ 7 := by nlinarith only [hb2]
  have hn1 : mkB y0 ≠ 0 := by linarith only [hb1u]
  have hn2 : mkB (-y0 - r0) ≠ 0 := by linarith only [hb2]
  obtain ⟨z1, hz1, _, _, hX1, hY1, hun1, hr1, hoX1⟩ := hpt y0 hcr hn1 hsq1 (hd7 hn1 hsq1)
    (by linarith only [hr_hi, hb1l])
  obtain ⟨z2, hz2, _, _, hX2, hY2, hun2, hr2, hoX2⟩ := hpt (-y0 - r0) (by linear_combination hcr)
    hn2 hsq2 (hd7 hn2 hsq2) (by linarith only [hr_lo, hb2])
  let Γ := Gamma0 (3 * 7)
  have hord_g : ∀ {z} (hz : z ∈ UHP) {a b : ℤ},
      meromorphicOrderAt (fun w => weierstrassX21 w - r0) z = a →
      meromorphicOrderAt inflectionLine21 z = b →
      meromorphicOrderAt counterexample21 z = ((3 * a - 2 * b : ℤ) : WithTop ℤ) :=
    fun {z} hz {a b} ha hb => by
    have aX : MeroAt (fun w => weierstrassX21 w - r0) _ :=
      ((XY21_ok.1 _ hz).2.2.1.sub an_const).meromorphicAt
    have aL : MeroAt inflectionLine21 _ := (XY21_ok.1 _ hz).2.2.2.2.meromorphicAt
    have hd := meromorphicOrderAt_div (f := fun w => (weierstrassX21 w - (r0 : ℂ)) ^ 3)
      (g := fun w => inflectionLine21 w ^ 2) (aX.pow 3) (aL.pow 2)
    exact (show meromorphicOrderAt ((fun w => (weierstrassX21 w - (r0 : ℂ)) ^ 3) /
        (fun w => inflectionLine21 w ^ 2)) z = _ by
      rw [hd, ord_pow aX, ord_pow aL, ha, hb]; rw [← coe_nsmul, ← coe_nsmul]
      exact_mod_cast (show (3 : ℕ) • a - (2 : ℕ) • b = 3 * a - 2 * b by simp))
  have ho1 : meromorphicOrderAt counterexample21 z1 = (-3 : ℤ) := hord_g hz1 hoX1 <| by
    let M := fun w => inflectionLine21 w + ↑(2 * y0 + r0) + ↑(2 * torsionSlope21 +
      1) * (weierstrassX21 w - r0)
    have hMa : AnalAt ℂ M z1 := ((XY21_ok.1 z1 hz1).2.2.2.2.add an_const).add
      (an_const.mul ((XY21_ok.1 z1 hz1).2.2.1.sub an_const))
    have hid := ord_cgr (x := z1) (nhdsW_le
      (ev_mono (open_uhp.mem_nhds hz1) fun _ hw => infl21_id hw))
    have hmul := meromorphicOrderAt_mul
      (XY21_ok.1 z1 hz1).2.2.2.2.meromorphicAt hMa.meromorphicAt
    change meromorphicOrderAt (inflectionLine21 * M) z1 = _ at hid
    rw [hmul, an_ord0 hMa (by
        have hne : ((2 * y0 + r0 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr h2y_pos.ne'
        dsimp only [M, inflectionLine21]; rw [hX1, hY1]; simpa [r0, y0] using hne), add_zero] at hid
    rw [hid, ord_pow (f := fun w => weierstrassX21 w - (r0 : ℂ))
        ((XY21_ok.1 z1 hz1).2.2.1.sub an_const).meromorphicAt,
      hoX1]; rfl
  have ho2 : meromorphicOrderAt counterexample21 z2 = (3 : ℤ) := hord_g hz2 hoX2
    (an_ord0 (XY21_ok.1 z2 hz2).2.2.2.2 (by
      simp only [inflectionLine21, hX2, hY2, r0, y0, sub_self, mul_zero, sub_zero]
      push_cast; rw [show -(y0 : ℂ) - r0 - y0 = -↑(2 * y0 + r0) by push_cast; ring]
      exact neg_ne_zero.mpr (by exact_mod_cast h2y_pos.ne')))
  have her : Equivalence (SameOrbit Γ) := ⟨fun x => ⟨1, Γ.one_mem, mb_1 x.1⟩,
    fun {x _} ⟨γ, hγ, h⟩ => ⟨γ⁻¹, Γ.inv_mem hγ, by rw [← h, ← mb_mul _ _ x.2, inv_mul_cancel,
      mb_1]⟩,
    fun {x _ _} ⟨γ1, h1, e1⟩ ⟨γ2, h2, e2⟩ => ⟨γ2 * γ1, Γ.mul_mem h2 h1, by
      rw [mb_mul _ _ x.2, e1, e2]⟩⟩
  have hqiff : ∀ u v : UHP, Quot.mk (SameOrbit Γ) u = Quot.mk (SameOrbit Γ) v ↔
      SameOrbit Γ u v := fun _ _ => Quotient.eq (r := ⟨SameOrbit Γ, her⟩)
  let q1 := Quot.mk (SameOrbit Γ) ⟨z1, hz1⟩; let q2 := Quot.mk (SameOrbit Γ) ⟨z2, hz2⟩
  have hqne : q1 ≠ q2 := fun h => by
    obtain ⟨γ, hγ, e⟩ := (hqiff _ _).mp h
    have hy : (y0 : ℂ) = ↑(-y0 - r0) := by
      rw [← hY1, ← hY2, ← show moebius γ z1 = z2 from e, (XY21_ok.2 γ hγ z1 hz1).2.1]
    linarith [ofReal_injective hy]
  refine ⟨Finsupp.single q2 1 + Finsupp.single q1 (-1), by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      sum_single_index rfl, sum_single_index rfl]; omega, fun ⟨z, hz⟩ => ?_⟩
  have hinv_o : ∀ {u} (hu : u ∈ UHP), SameOrbit Γ ⟨u, hu⟩ ⟨z, hz⟩ →
      meromorphicOrderAt counterexample21 z = meromorphicOrderAt counterexample21 u ∧
      ramificationIndex Γ z = ramificationIndex Γ u := fun {u} hu ⟨γ, hγ, e⟩ => by
    subst e; refine ⟨(ord_moeb _ cex21_cusp_mod.2.1 γ hu).symm.trans
      (ord_cgr (nhdsW_le (ev_mono (open_uhp.mem_nhds hu)
        fun w hw => (XY21_ok.2 γ hγ w hw).2.2.2))), ramIdx_moebius hγ hu⟩
  by_cases hXz : weierstrassX21 z = r0
  · have hbc : etaQuotB21 z * etaQuotC21 z = ↑(r0 + 2) := by
      unfold weierstrassX21 at hXz; push_cast; linear_combination hXz
    have hBf : ∀ {y : ℝ}, weierstrassY21 z = y → etaQuotB21 z = mkB y ∧
        (mkB y ≠ 0 → etaQuotC21 z = ↑((r0 + 2) / mkB y)) := fun {y} hy => by
      have eb : etaQuotB21 z = mkB y := by
        have hr1 : (r0 : ℂ) + 1 ≠ 0 := by exact_mod_cast (show r0 + 1 ≠ 0 by linarith)
        dsimp [mkB]; push_cast; rw [eq_div_iff hr1]
        unfold weierstrassY21 at hy; rw [hbc] at hy; push_cast at hy; linear_combination hy
      exact ⟨eb, fun hn => mul_left_cancel₀ (ofReal_ne_zero.mpr hn)
        (by rw [← eb, hbc, eb]; push_cast; rw [mul_dcan _ (ofReal_ne_zero.mpr hn)])⟩
    have hf : (weierstrassY21 z - y0) * (weierstrassY21 z - ↑(-y0 - r0)) = 0 := by
      have hw2 := (weierstrass_equation_21 hz).2; rw [hXz] at hw2
      push_cast; linear_combination hw2 -
        (by exact_mod_cast hcr : (y0 : ℂ) ^ 2 + r0 * y0 = r0 ^ 3 - 4 * r0 - 1)
    rcases mul_eq_zero.mp hf with h | h
    · obtain ⟨eb, ec⟩ := hBf (sub_eq_zero.mp h); have ho := hun1 z hz eb (ec (by linarith))
      have e1 : q1 = Quot.mk _ ⟨z, hz⟩ := (hqiff _ _).mpr ho
      rw [(hinv_o hz1 ho).1, ho1, (hinv_o hz1 ho).2, hr1, ← e1]; simp [hqne.symm]
    · obtain ⟨eb, ec⟩ := hBf (sub_eq_zero.mp h); have ho := hun2 z hz eb (ec (by linarith))
      have e2 : q2 = Quot.mk _ ⟨z, hz⟩ := (hqiff _ _).mpr ho
      rw [(hinv_o hz2 ho).1, ho2, (hinv_o hz2 ho).2, hr2, ← e2]; simp [hqne]
  · have hLz : inflectionLine21 z ≠ 0 := fun h0 => pow_ne_zero 3 (sub_ne_zero.mpr hXz)
      (by simpa [h0] using (infl21_id hz).symm)
    have n1 : q1 ≠ Quot.mk _ ⟨z, hz⟩ := fun h => by
      obtain ⟨γ, hγ, e⟩ := (hqiff _ _).mp h; have he : moebius γ z1 = z := e
      exact hXz (he ▸ (XY21_ok.2 γ hγ z1 hz1).1.trans hX1)
    have n2 : q2 ≠ Quot.mk _ ⟨z, hz⟩ := fun h => by
      obtain ⟨γ, hγ, e⟩ := (hqiff _ _).mp h; have he : moebius γ z2 = z := e
      exact hXz (he ▸ (XY21_ok.2 γ hγ z2 hz2).1.trans hX2)
    rw [hord_g hz (an_ord0 ((XY21_ok.1 z hz).2.2.1.sub an_const)
      (sub_ne_zero.mpr hXz)) (an_ord0 (XY21_ok.1 z hz).2.2.2.2 hLz)]
    rw [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne n2.symm,
      Finsupp.single_eq_of_ne n1.symm]; simp
private lemma clean_anal {U : Set ℂ} {g : ℂ → ℂ} {z : ℂ}
    (hU : IsOpen U) (hg : MeroOn g U) (hz : z ∈ U)
    (ho : 0 ≤ meromorphicOrderAt g z) : AnalAt ℂ (clMero g) z := by
  obtain ⟨L, hL⟩ := (tendsto_nhds_iff_meromorphicOrderAt_nonneg (hg z hz)).mpr ho
  obtain ⟨r1, hr1, han⟩ := ev_nhds_iff.mp
    (ev_nhdsW.mp (hg z hz).eventually_analyticAt)
  obtain ⟨r2, hr2, hu⟩ := isOpen_iff.mp hU z hz
  have hdiff : DifferentiableOn ℂ (clMero g) (ball z (min r1 r2)) :=
    (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (ball_mem_nhds z (lt_min hr1 hr2))).mp ⟨fun w ⟨hwb, hne⟩ => by
        have hga := han (ball_subset_ball (min_le_left _ _) hwb) hne
        exact (hga.differentiableAt.congr_of_eventuallyEq ((ev_nhdsW.mp
          (clean_evEq hU hg (hu (ball_subset_ball (min_le_right _ _) hwb)))).mono
          fun v hv => if e : v = w then e ▸ clean_lim hga.continuousAt.continuousWithinAt
            else hv e)).differentiableWithinAt,
      continuousWithinAt_compl_self.mp ((clean_lim hL ▸ hL).congr' (clean_evEq hU hg hz).symm)⟩
  exact analAt_of_diff
    (ev_mono (ball_mem_nhds z (lt_min hr1 hr2)) fun _ hw =>
      hdiff.differentiableAt (isOpen_ball.mem_nhds hw))
private lemma cex21_no_cube : ¬ ∃ h : ℂ → ℂ, IsModularFunctionFor (Gamma0 (3 * 7)) h ∧
      IsCubeRootOn h counterexample21 := by
  rintro ⟨h0, hh₀_mod, hcube0⟩; let Γ := Gamma0 (3 * 7); have hΓ21 : Gamma0 21 = Γ := rfl
  obtain ⟨han, hinv⟩ := XY21_ok; obtain ⟨_, hg_mod⟩ := cex21_cusp_mod
  obtain ⟨_, _, hX0, hY0, hL0, _, _, hfin⟩ := cusp21_lim
  let q : ℂ → ℂ := fun z => exp (2 * (pi : ℂ) * I * z)
  have hqa : ∀ z : ℂ, AnalAt ℂ q z := fun _ =>
    analyticAt_cexp.comp (an_const.mul analyticAt_id)
  have hq_per : ∀ z : ℂ, q (z + 1) = q z := fun z => by
    simp only [q, mul_add, mul_one, exp_add, exp_two_pi_mul_I]
  have hT_mem : T ∈ Γ := by rw [Gamma0_mem]; rfl
  let k_raw : ℂ → ℂ := fun z => h0 z * inflectionLine21 z / (weierstrassX21 z - (torsionX21 : ℂ))
  have hk_m : MeroOn k_raw UHP := fun z hz =>
    ((hh₀_mod.1 z hz).mul (han z hz).2.2.2.2.meromorphicAt).div
      ((han z hz).2.2.1.sub an_const).meromorphicAt
  let k : ℂ → ℂ := clMero k_raw
  have hk_ev : ∀ {z}, z ∈ UHP → k =ᶠ[nhdsWithin z {z}ᶜ] k_raw := fun hz =>
    clean_evEq open_uhp hk_m hz
  have hXnz : ∀ {z}, z ∈ UHP → ∀ᶠ w in nhdsWithin z {z}ᶜ,
      weierstrassX21 w - (torsionX21 : ℂ) ≠ 0 := fun {z} hz =>
    (ord_neTop ((han z hz).2.2.1.sub an_const).meromorphicAt).mp fun ht =>
      hg_mod.2.1 z hz (ord_top.mpr
        ((ord_top.mp ht).mono fun w hw => by
          change (weierstrassX21 w - (torsionX21 : ℂ)) ^ 3 / inflectionLine21 w ^ 2 = 0
          change weierstrassX21 w - (torsionX21 : ℂ) = 0 at hw; rw [hw]; norm_num))
  have hk_cube : IsCubeRootOn k inflectionLine21 := fun z hz => by
    filter_upwards [hk_ev hz, hcube0 z hz, hXnz hz,
      nhdsW_le (open_uhp.mem_nhds hz)] with w hkw hcw hxw hwu
    have hlw : inflectionLine21 w ≠ 0 := fun h0 => pow_ne_zero 3 hxw
      (by have := infl21_id hwu; rw [h0, zero_mul] at this; exact this.symm)
    have hhw : h0 w ≠ 0 := fun h0 => pow_ne_zero 3 hxw (by
      dsimp only [counterexample21] at hcw; rw [h0, zero_pow (by omega)] at hcw
      exact (div_eq_zero_iff.mp hcw.symm).resolve_right (pow_ne_zero 2 hlw))
    dsimp only [k, k_raw] at hkw ⊢; rw [hkw, div_pow, mul_pow, hcw]
    unfold counterexample21; field_simp [hxw, hlw, hhw]
  have hk_an : ∀ z ∈ UHP, AnalAt ℂ k z := fun z hz => by
    refine clean_anal open_uhp hk_m hz ?_; have hm : MeroAt k z := (hk_m z hz).congr (hk_ev hz).symm
    have hnn : 0 ≤ meromorphicOrderAt (fun w => k w ^ 3) z :=
      (ord_cgr (hk_cube z hz)).symm ▸ (han z hz).2.2.2.2.meromorphicOrderAt_nonneg
    rw [ord_pow hm, ord_cgr (hk_ev hz)] at hnn
    cases ho : meromorphicOrderAt k_raw z with
    | top => exact le_top
    | coe m =>
      rw [ho, ← coe_nsmul, nsmul_eq_mul] at hnn
      have hm0 : 0 ≤ 3 * m := by exact_mod_cast hnn
      exact_mod_cast (show 0 ≤ m by omega)
  have hk_inv : ∀ γ ∈ Γ, ∀ z ∈ UHP, k (moebius γ z) = k z := fun γ hγ z hz => by
    have heq : (fun w => k (moebius γ w)) =ᶠ[nhdsWithin z {z}ᶜ] k := by
      filter_upwards [(mb_nhd γ hz).eventually (hk_ev (mb_mem γ hz)),
        hk_ev hz, hh₀_mod.2.2.1 γ hγ z hz, nhdsW_le (open_uhp.mem_nhds hz)] with w h1 h2 hh0 hwu
      obtain ⟨hX, _, hL, _⟩ := hinv γ (hΓ21.symm ▸ hγ) w hwu
      dsimp only [k, k_raw] at h1 h2 ⊢; rw [h1, h2, hX, hL, hh0]
    exact lim_uniq ((hk_an _ (mb_mem γ hz)).continuousAt.comp
      (mb_an γ hz).continuousAt).continuousWithinAt
      ((hk_an z hz).continuousAt.continuousWithinAt.congr' heq.symm)
  have hL_ne : ∀ z ∈ UHP, meromorphicOrderAt inflectionLine21 z ≠ ⊤ := fun z hz ht =>
    let ⟨w, ⟨hx, hl⟩, hu⟩ := ((hXnz hz).and (ord_top.mp ht) |>.and
      (nhdsW_le (open_uhp.mem_nhds hz))).exists
    pow_ne_zero 3 hx (by have := infl21_id hu; rw [hl, zero_mul] at this; exact this.symm)
  obtain ⟨d0, hd₀_ne, _, hqk_lim⟩ := cusp_cube_lim (h := fun z => q z * k z)
    (f := fun z => q z ^ 3 * inflectionLine21 z)
    (fun z hz => ((hqa z).mul (hk_an z hz)).meromorphicAt)
    (fun z hz _ => (hqa z).mul (hk_an z hz))
    (fun z hz ht => hL_ne z hz (ord_top.mpr ((ord_top.mp ht).mono fun _ hw =>
        (mul_eq_zero.mp hw).resolve_left (pow_ne_zero 3 (exp_ne_zero _)))))
    (fun z hz => (hk_cube z hz).mono fun _ hw => by dsimp only at hw ⊢; rw [mul_pow, hw])
    1 one_ne_zero (by simpa [mb_1] using hL0)
  simp only [mb_1] at hqk_lim; let K : ℂ → ℂ := fun z => d0⁻¹ * k z
  have hK_an : ∀ z ∈ UHP, AnalAt ℂ K z := fun z hz => an_const.mul (hk_an z hz)
  have hK_inv : ∀ γ ∈ Γ, ∀ z ∈ UHP, K (moebius γ z) = K z := fun γ hγ z hz => by
    simp only [K, hk_inv γ hγ z hz]
  have hqK : Tendsto (fun z => q z * K z) imTop (nhds 1) :=
    (show Tendsto (fun z => d0⁻¹ * (q z * k z)) _ (nhds 1) by
      simpa [inv_mul_cancel₀ hd₀_ne] using hqk_lim.const_mul d0⁻¹).congr fun z => by dsimp [K]; ring
  have hK_fin : ∀ j : Fin 4, j ≠ 0 → ∃ c : ℂ, Tendsto
      (fun z => K (moebius (cRep 7 j) z)) imTop (nhds c) := by
    intro j hj; obtain ⟨x, y, hxs, hxy, hxl, hyl⟩ := hfin j hj
    have hxr : x - (torsionX21 : ℂ) ≠ 0 := fun h0 => by
      have hre := congrArg Complex.re (sub_eq_zero.mp h0)
      rcases hxs with rfl | rfl | rfl <;> simp at hre <;>
        linarith [torsion21_properties.1, torsion21_properties.2.1]
    have hℓ : y - (torsionY21 : ℂ) - (torsionSlope21 : ℂ) * (x - (torsionX21 : ℂ)) ≠ 0 := fun h0 =>
      pow_ne_zero 3 hxr (by
        have := torsion21_properties.2.2.2.2.2.2.2.2 x y hxy; rw [h0, zero_mul] at this
        exact this.symm)
    obtain ⟨d, _, _, hdl⟩ := cusp_cube_lim (fun z hz => (hk_an z hz).meromorphicAt)
      (fun z hz _ => hk_an z hz) hL_ne hk_cube (cRep 7 j) hℓ
      ((hyl.sub_const _).sub ((hxl.sub_const _).const_mul _))
    exact ⟨d0⁻¹ * d, hdl.const_mul d0⁻¹⟩
  have hpoly_of : ∀ (d : ℕ) {F : ℂ → ℂ} {c : ℂ}, (∀ z ∈ UHP, AnalAt ℂ F z) →
      (∀ γ ∈ Γ, ∀ z ∈ UHP, F (moebius γ z) = F z) →
      Tendsto (fun z => q z ^ d * F z) imTop (nhds c) →
      (∀ j : Fin 4, j ≠ 0 → ∃ cj, Tendsto (fun z => F (moebius (cRep 7 j) z)) imTop (nhds cj)) →
      ∃ P : Polynomial ℂ, P.natDegree ≤ d ∧ P.coeff d = c ∧
        ∀ z ∈ UHP, F z = P.eval (K z) := by
    intro d; induction d with
    | zero =>
      intro F c hFa hFi hF0 hFj; refine ⟨pC c, by simp, coeff_C_zero, fun z hz => ?_⟩
      let cf : Fin 4 → ℂ := fun j => if h : j = 0 then c else (hFj j h).choose
      simpa [cf] using const_3p prime_7 (by omega)
        (fun w hw => (hFa w hw).differentiableAt.differentiableWithinAt) hFi cf
        (fun j => by by_cases h : j = 0; · subst h; simpa [cf, cRep, mb_1] using hF0
                     · simpa [cf, h] using (hFj j h).choose_spec) z hz
    | succ d ih =>
      intro F c hFa hFi hF0 hFj; let G : ℂ → ℂ := fun z => F z - c * K z ^ (d + 1)
      have hGa : ∀ z ∈ UHP, AnalAt ℂ G z := fun z hz =>
        (hFa z hz).sub (an_const.mul ((hK_an z hz).pow _))
      have hGi : ∀ γ ∈ Γ, ∀ z ∈ UHP, G (moebius γ z) = G z := fun γ hγ z hz => by
        simp only [G, hFi γ hγ z hz, hK_inv γ hγ z hz]
      have hG0 : Tendsto (fun z => q z ^ (d + 1) * G z)
          imTop (nhds 0) := by
        have t := hF0.sub ((hqK.pow (d + 1)).const_mul c)
        simp only [one_pow, mul_one, sub_self] at t
        exact t.congr fun z => by dsimp only [G]; ring
      obtain ⟨c', hc'⟩ := q_laurent (G := fun z => q z ^ (d + 1) * G z) (B := 1)
        (fun z hz => ((hqa z).pow (d + 1)).mul (hGa z (lt_trans one_pos hz)))
        (fun z hz => by rw [hq_per, ← moeb_T, hGi _ hT_mem z (lt_trans one_pos hz)]) hG0
      obtain ⟨P0, hdeg0, _, hP0⟩ := ih hGa hGi
        (hc'.congr fun z => by
          have hqn : q z ≠ 0 := exp_ne_zero _; dsimp only [q] at hqn ⊢
          rw [sub_zero, pow_succ]; field_simp [hqn])
        (fun j hj => let ⟨a, ha⟩ := hFj j hj; let ⟨b, hb⟩ := hK_fin j hj
          ⟨_, ha.sub ((hb.pow _).const_mul c)⟩)
      refine ⟨P0 + pC c * Polynomial.X ^ (d + 1),
        (natDegree_add_le _ _).trans (max_le (hdeg0.trans (Nat.le_succ d))
          ((natDegree_C_mul_le _ _).trans (by simp))), ?_, fun z hz => by
          simp [eval_add, ← hP0 z hz, G]⟩
      rw [coeff_add, coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hdeg0),
        zero_add, coeff_C_mul_X_pow, if_pos rfl]
  obtain ⟨P, hP_le, hP2, hX_eq⟩ := hpoly_of 2 (fun z hz => (han z hz).2.2.1)
    (fun γ hγ z hz => (hinv γ (hΓ21.symm ▸ hγ) z hz).1) hX0
    (fun j hj => let ⟨x, _, _, _, hx, _⟩ := hfin j hj; ⟨x, hx⟩)
  obtain ⟨Q, _, _, hY_eq⟩ := hpoly_of 3 (fun z hz => (han z hz).2.2.2.1)
    (fun γ hγ z hz => (hinv γ (hΓ21.symm ▸ hγ) z hz).2.1) hY0
    (fun j hj => let ⟨_, y, _, _, _, hy⟩ := hfin j hj; ⟨y, hy⟩)
  let R : Polynomial ℂ := 2 * Q + P
  have hpoly : R ^ 2 = 4 * P ^ 3 + P ^ 2 - 16 * P - 4 := by
    let E := R ^ 2 - (4 * P ^ 3 + P ^ 2 - 16 * P - 4)
    refine sub_eq_zero.mp (by_contra fun hne => ?_)
    have hroot : ∀ z ∈ UHP, K z ∈ E.roots.toFinset := fun z hz =>
      Multiset.mem_toFinset.mpr ((mem_roots hne).mpr (by
        simp only [IsRoot, R, eval_sub, eval_add,
          eval_mul, eval_pow, eval_ofNat, ← hX_eq z hz, ← hY_eq z hz]
        linear_combination 4 * (weierstrass_equation_21 hz).2))
    set M1 : ℝ := (E.roots.toFinset.image fun x : ℂ => ‖x‖).sup'
      ⟨_, mem_image_of_mem _ (hroot I I_mem_uhp)⟩ id
    have ht0 : Tendsto (fun z => q z * K z) imTop (nhds 0) :=
      squeeze_zero_norm' (eventually_comap.mpr (eventually_atTop.mpr
        ⟨1, fun r hy z hz => by
          change z.im = r at hz; have hz' : 0 < z.im := by linarith
          rw [norm_mul]; exact mul_le_L
            (Finset.le_sup' (f := id) (mem_image_of_mem _ (hroot z hz'))) (norm_nonneg _)⟩))
        (show Tendsto (fun z => ‖q z‖ * M1) _ (nhds 0) by
          simpa [q] using q_lim_zero.norm.mul_const M1)
    have _ := im_neBot; exact one_ne_zero (lim_uniq hqK ht0)
  have hbez : IsCoprime R (12 * P ^ 2 + 2 * P - 16) := ⟨pC (31752 : ℂ)⁻¹ * (382 - 2316 * P) * R,
     pC (31752 : ℂ)⁻¹ * (-2080 - 63 * P + 772 * P ^ 2), by
      rw [mul_assoc, ← sq, hpoly, show pC (31752 : ℂ)⁻¹ * (382 - 2316 * P) *
          (4 * P ^ 3 + P ^ 2 - 16 * P - 4) + pC (31752 : ℂ)⁻¹ *
          (-2080 - 63 * P + 772 * P ^ 2) * (12 * P ^ 2 + 2 * P - 16) =
        pC (31752 : ℂ)⁻¹ * pC 31752 by rw [map_ofNat]; ring, ← map_mul]; norm_num⟩
  have hder : R ∣ derivative P := hbez.dvd_of_dvd_mul_left ⟨2 * derivative R, by
    have hd := congrArg derivative hpoly
    simp only [Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_add,
      Polynomial.derivative_mul, Polynomial.derivative_ofNat, Nat.cast_ofNat, map_ofNat] at hd
    change 2 * R ^ 1 * _ = _ at hd; linear_combination -hd⟩
  have hdP1 : (derivative P).coeff 1 = 2 := by rw [Polynomial.coeff_derivative, hP2]; norm_num
  have : R.natDegree ≤ 1 := (natDegree_le_of_dvd hder fun h => by simp [h] at hdP1).trans
    (natDegree_derivative_le P |>.trans (by omega))
  have hPd : P.natDegree = 2 := le_antisymm hP_le (le_natDegree_of_ne_zero (by simp [hP2]))
  have hd3 : (4 * P ^ 3 : Polynomial ℂ).natDegree = 6 := by
    change (pC 4 * P ^ 3).natDegree = 6
    rw [Polynomial.natDegree_C_mul (by norm_num), Polynomial.natDegree_pow, hPd]
  have hlt : (P ^ 2 - 16 * P - 4).natDegree ≤ 4 := (natDegree_sub_le _ _).trans (max_le
    ((natDegree_sub_le _ _).trans (max_le (natDegree_pow_le.trans (by omega))
      ((natDegree_C_mul_le (16 : ℂ) P).trans (by omega))))
    (by change (pC 4).natDegree ≤ 4; simp))
  have : (R ^ 2).natDegree = 6 := by
    rw [hpoly, show 4 * P ^ 3 + P ^ 2 - 16 * P - 4 = 4 * P ^ 3 + (P ^ 2 - 16 * P - 4) by ring,
      Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), hd3]
  linarith [natDegree_pow_le (p := R) (n := 2)]

/-- The function `g₂₁` on `X₀(21)` has no congruence cube root. -/
theorem counterexample21_disproof :
    IsModularFunctionFor (CongruenceSubgroup.Gamma0 (3 * 7)) counterexample21 ∧
      HasNoCuspZerosOrPoles counterexample21 ∧
      HasTripleDegreeZeroDivisor (CongruenceSubgroup.Gamma0 (3 * 7)) counterexample21 ∧
      (∃ (H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)) (h : ℂ → ℂ),
        IsNormalIndexThree (CongruenceSubgroup.Gamma0 (3 * 7)) H ∧
          IsUnramifiedSubgroup (CongruenceSubgroup.Gamma0 (3 * 7)) H ∧
          ¬ CongruenceSubgroup.IsCongruenceSubgroup H ∧
          IsModularFunctionFor H h ∧ HasNoCuspZerosOrPoles h ∧ IsCubeRootOn h counterexample21) ∧
      ¬ ∃ (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)) (h : ℂ → ℂ),
        CongruenceSubgroup.IsCongruenceSubgroup Γ ∧
          IsModularFunctionFor Γ h ∧ IsCubeRootOn h counterexample21 := by
  obtain ⟨hcusp, hmod⟩ := cex21_cusp_mod; have hdiv := cex21_divisor; have hno21 := cex21_no_cube
  have hno_cong : ¬ ∃ (Γ : Subgroup SL2) (h : ℂ → ℂ), IsCongruenceSubgroup Γ ∧
        IsModularFunctionFor Γ h ∧ IsCubeRootOn h counterexample21 := by
    intro hex
    have htri := (cubeRoot_congruence_trichotomy (p := 7) prime_7 (by omega) hmod hcusp hdiv).mp hex
    simp only [show ¬(7 % 9 = 1) by omega, ↓reduceIte] at htri; obtain ⟨h, hh_mod, _, hc⟩ := htri
    exact hno21 ⟨h, hh_mod, hc⟩
  obtain ⟨H, h, hcube, hunr, hnorm, hcases, hh_mod, hh_cusp, _⟩ :=
    exists_unramified_normal_cubeRoot_subgroup
      (by rw [Gamma0_mem]; simp)
      (no_trace_zero_G0 7) hmod hcusp hdiv
  rcases hcases with rfl | hidx
  · exact False.elim (hno21 ⟨h, hh_mod, hcube⟩)
  · exact ⟨hmod, hcusp, hdiv, ⟨H, h, ⟨hunr.1, hnorm, hidx⟩, hunr,
        fun hcong => hno_cong ⟨H, h, hcong, hh_mod, hcube⟩, hh_mod, hh_cusp, hcube⟩,
      hno_cong⟩

/-- Negative resolution of MathOverflow Question 491004. -/
theorem not_forall_cubeRoot_congruence :
    ¬ ∀ p : ℕ, p.Prime → p ≠ 3 →
      ∀ f : ℂ → ℂ, IsModularFunctionFor (CongruenceSubgroup.Gamma0 (3 * p)) f →
        HasNoCuspZerosOrPoles f → HasTripleDegreeZeroDivisor (CongruenceSubgroup.Gamma0 (3 * p)) f →
          ∃ (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)) (h : ℂ → ℂ),
            CongruenceSubgroup.IsCongruenceSubgroup Γ ∧ IsModularFunctionFor Γ h ∧
              ∀ z ∈ upperHalfPlane,
                Filter.EventuallyEq (nhdsWithin z {z}ᶜ) (fun w => (h w) ^ 3) f := by
  intro hall; obtain ⟨hmod, hcusp, hdiv, _, hno⟩ := counterexample21_disproof
  exact hno (hall 7 prime_7 (by omega) counterexample21 hmod hcusp hdiv)

end

end Mathoverflow491004

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_491004.main) :=
  Mathoverflow491004.not_forall_cubeRoot_congruence
