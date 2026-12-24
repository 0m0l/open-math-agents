import OMAStatements.S_mo_420598
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi

open scoped Manifold
open MeasureTheory OMA.S_mo_420598

namespace Mo420598

/-- Inverse coordinate map `ℂ² → ℝ⁴`, `(z₀, z₁) ↦ (Re z₀, Im z₀, Re z₁, Im z₁)`. -/
private def complexTwoToR4 (z : ComplexTwo) : Fin 4 → ℝ
  | 0 => (z 0).re
  | 1 => (z 0).im
  | 2 => (z 1).re
  | 3 => (z 1).im

/-- Continuous `ℝ`-linear equivalence `ℝ⁴ ≃L[ℝ] ℂ²` underlying `r4ToComplexTwo`. -/
private noncomputable def r4CLE : (Fin 4 → ℝ) ≃L[ℝ] ComplexTwo :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := r4ToComplexTwo
      invFun := complexTwoToR4
      left_inv := fun r => by
        ext a; fin_cases a <;> simp [r4ToComplexTwo, complexTwoToR4]
      right_inv := fun z => by
        ext j; fin_cases j <;> apply Complex.ext <;> simp [r4ToComplexTwo, complexTwoToR4]
      map_add' := fun r s => by
        ext j; fin_cases j <;> apply Complex.ext <;> simp [r4ToComplexTwo]
      map_smul' := fun c r => by
        ext j; fin_cases j <;> apply Complex.ext <;> simp [r4ToComplexTwo] }

private lemma r4CLE_apply (r : Fin 4 → ℝ) : r4CLE r = r4ToComplexTwo r := rfl
private lemma r4CLE_symm_apply (z : ComplexTwo) : r4CLE.symm z = complexTwoToR4 z := rfl

private lemma complexTwoToR4_stdRealFrame (a b : Fin 4) :
    complexTwoToR4 (stdRealFrame a) b = if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> simp [stdRealFrame, complexTwoToR4]

private lemma complexTwo_expand (v : ComplexTwo) :
    v = ∑ a : Fin 4, complexTwoToR4 v a • stdRealFrame a := by
  apply r4CLE.symm.injective
  ext b
  simp only [r4CLE_symm_apply, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp only [complexTwoToR4_stdRealFrame, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

/-- Integer lattice embedding `ℤ⁴ → ℂ²` representing `ℤ[i]² ⊂ ℂ²`. -/
private noncomputable def latVec (n : Fin 4 → ℤ) : ComplexTwo :=
  r4ToComplexTwo (fun a => (n a : ℝ))

private lemma complexTwoToR4_latVec (n : Fin 4 → ℤ) (a : Fin 4) :
    complexTwoToR4 (latVec n) a = (n a : ℝ) :=
  congrFun (r4CLE.left_inv (fun b => (n b : ℝ))) a

private lemma latVec_zero : latVec 0 = 0 := by
  change r4CLE (fun _ => ((0 : ℤ) : ℝ)) = 0
  simp only [Int.cast_zero]; exact r4CLE.map_zero

private lemma latVec_add (m n : Fin 4 → ℤ) : latVec (m + n) = latVec m + latVec n := by
  have h : (fun a : Fin 4 => ((m + n) a : ℝ)) = (fun a => (m a : ℝ)) + fun a => (n a : ℝ) := by
    ext a; simp [Int.cast_add]
  unfold latVec; rw [h]; exact r4CLE.map_add _ _

private lemma latVec_neg (n : Fin 4 → ℤ) : latVec (-n) = -latVec n := by
  have h : (fun a : Fin 4 => ((-n) a : ℝ)) = -fun a => (n a : ℝ) := by
    ext a; simp [Int.cast_neg]
  unfold latVec; rw [h]; exact r4CLE.map_neg _

private lemma latVec_eq_zero_iff (n : Fin 4 → ℤ) : latVec n = 0 ↔ n = 0 := by
  constructor
  · intro h; ext a
    have ha := complexTwoToR4_latVec n a
    rw [h, show complexTwoToR4 0 a = 0 from congrFun r4CLE.symm.map_zero a] at ha
    exact_mod_cast ha.symm
  · rintro rfl; exact latVec_zero

/-- Lattice equivalence relation `u ≈ v ↔ ∃ n ∈ ℤ⁴, v = u + latVec n`. -/
private def torusSetoid : Setoid ComplexTwo where
  r u v := ∃ n : Fin 4 → ℤ, v = u + latVec n
  iseqv :=
    { refl := fun u => ⟨0, by rw [latVec_zero, add_zero]⟩
      symm := by rintro u v ⟨n, rfl⟩; exact ⟨-n, by rw [latVec_neg, add_neg_cancel_right]⟩
      trans := by
        rintro u v w ⟨m, rfl⟩ ⟨n, rfl⟩
        exact ⟨m + n, by rw [latVec_add, add_assoc]⟩ }

/-- The compact complex 2-torus `X = (ℂ / ℤ[i])²`. -/
private def Torus2 : Type := Quotient torusSetoid

instance : TopologicalSpace Torus2 := inferInstanceAs (TopologicalSpace (Quotient torusSetoid))

private def tmk : ComplexTwo → Torus2 := Quotient.mk torusSetoid

private lemma continuous_tmk : Continuous tmk := continuous_quotient_mk'

private lemma surjective_tmk : Function.Surjective tmk := Quotient.mk_surjective

private lemma tmk_eq_iff {u v : ComplexTwo} : tmk u = tmk v ↔ ∃ n : Fin 4 → ℤ, v = u + latVec n :=
  Quotient.eq

private lemma tmk_add_latVec (u : ComplexTwo) (n : Fin 4 → ℤ) : tmk (u + latVec n) = tmk u :=
  (tmk_eq_iff.2 ⟨n, rfl⟩).symm

private lemma isOpenMap_tmk : IsOpenMap tmk := by
  intro U hU
  change IsOpen (tmk ⁻¹' (tmk '' U))
  have hpre : tmk ⁻¹' (tmk '' U) = ⋃ n : Fin 4 → ℤ, (fun u => u + latVec (-n)) ⁻¹' U := by
    ext v; simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion, tmk_eq_iff]
    constructor
    · rintro ⟨u, hu, n, rfl⟩
      exact ⟨n, by rwa [latVec_neg, add_neg_cancel_right]⟩
    · rintro ⟨n, hn⟩
      exact ⟨v + latVec (-n), hn, n, by rw [latVec_neg, neg_add_cancel_right]⟩
  rw [hpre]
  exact isOpen_iUnion fun n => hU.preimage (continuous_id.add continuous_const)

/-- Open real `ℓ^∞`-cube of radius `1 / 4` centered at `c ∈ ℂ²`. -/
private def openCube (c : ComplexTwo) : Set ComplexTwo :=
  {u : ComplexTwo | ∀ a : Fin 4, |complexTwoToR4 (u - c) a| < 1 / 4}

private lemma mem_openCube_self (c : ComplexTwo) : c ∈ openCube c := by
  intro a; rw [sub_self, show complexTwoToR4 0 a = 0 from congrFun r4CLE.symm.map_zero a]
  norm_num

private lemma isOpen_openCube (c : ComplexTwo) : IsOpen (openCube c) := by
  have heq : openCube c =
      ⋂ a : Fin 4, (fun u : ComplexTwo => |complexTwoToR4 (u - c) a|) ⁻¹' Set.Iio (1 / 4) := by
    ext u; simp [openCube]
  rw [heq]
  refine isOpen_iInter_of_finite fun a => isOpen_Iio.preimage ?_
  exact (((continuous_apply a).comp r4CLE.symm.continuous).comp
    (continuous_id.sub continuous_const)).abs

private lemma injOn_tmk_openCube (c : ComplexTwo) : Set.InjOn tmk (openCube c) := by
  intro u hu v hv huv
  obtain ⟨n, rfl⟩ := tmk_eq_iff.1 huv
  suffices hn : n = 0 by rw [hn, latVec_zero, add_zero]
  ext a
  have h1 : |(n a : ℝ)| < 1 := by
    have heq : (n a : ℝ) = complexTwoToR4 (u + latVec n - c) a - complexTwoToR4 (u - c) a := by
      have hsub : complexTwoToR4 (u + latVec n - c) a - complexTwoToR4 (u - c) a =
          complexTwoToR4 ((u + latVec n - c) - (u - c)) a :=
        (congrFun (r4CLE.symm.map_sub (u + latVec n - c) (u - c)) a).symm
      rw [hsub, show u + latVec n - c - (u - c) = latVec n by abel, complexTwoToR4_latVec]
    rw [heq]
    linarith [abs_sub (complexTwoToR4 (u + latVec n - c) a) (complexTwoToR4 (u - c) a), hu a, hv a]
  have h2 : -1 < n a ∧ n a < 1 := abs_lt.1 (by exact_mod_cast h1)
  change n a = 0; omega

instance : T2Space Torus2 := by
  refine ⟨fun x y hxy => ?_⟩
  obtain ⟨u, rfl⟩ := surjective_tmk x
  obtain ⟨v, rfl⟩ := surjective_tmk y
  let distZ : ℝ := ⨅ n : Fin 4 → ℤ, ⨆ a : Fin 4, |complexTwoToR4 (v - u) a - (n a : ℝ)|
  let rOf : ComplexTwo → Fin 4 → ℝ := complexTwoToR4
  let m0 : Fin 4 → ℤ := fun a => round (rOf (v - u) a)
  have hnot : ∀ n : Fin 4 → ℤ, ∃ a : Fin 4, rOf (v - u) a ≠ (n a : ℝ) := by
    intro n; by_contra hall; push Not at hall
    apply hxy; apply tmk_eq_iff.2; refine ⟨n, ?_⟩
    apply r4CLE.symm.injective; ext a
    change rOf v a = rOf (u + latVec n) a
    have hadd := congrFun (r4CLE.symm.map_add u (latVec n)) a
    have hsub := congrFun (r4CLE.symm.map_sub v u) a
    change rOf (u + latVec n) a = rOf u a + rOf (latVec n) a at hadd
    change rOf (v - u) a = rOf v a - rOf u a at hsub
    rw [hadd, show rOf (latVec n) a = (n a : ℝ) from complexTwoToR4_latVec n a]; linarith [hall a]
  let S : Finset (Fin 4 → ℤ) := Fintype.piFinset fun a => Finset.Icc (m0 a - 2) (m0 a + 2)
  have hpos_each : ∀ n : Fin 4 → ℤ,
      0 < ∑ a : Fin 4, |rOf (v - u) a - (n a : ℝ)| := fun n => by
    obtain ⟨a, ha⟩ := hnot n
    exact Finset.sum_pos' (fun b _ => abs_nonneg _) ⟨a, Finset.mem_univ a,
        abs_pos.2 (sub_ne_zero.2 ha)⟩
  have hm0_le : ∀ a : Fin 4, |rOf (v - u) a - (m0 a : ℝ)| ≤ 1 / 2 :=
    fun a => abs_sub_round (rOf (v - u) a)
  have hS_ne : S.Nonempty := ⟨m0, Fintype.mem_piFinset.2 fun a => Finset.mem_Icc.2 ⟨by omega,
      by omega⟩⟩
  obtain ⟨nmin, hnminS, hnmin⟩ :=
    S.exists_min_image (fun n => ∑ a : Fin 4, |rOf (v - u) a - (n a : ℝ)|) hS_ne
  let δ : ℝ := min (1 / 4) ((∑ a : Fin 4, |rOf (v - u) a - (nmin a : ℝ)|) / 10)
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos (hpos_each nmin) (by norm_num))
  have hall_bound : ∀ n : Fin 4 → ℤ, 2 * δ < ∑ a : Fin 4, |rOf (v - u) a - (n a : ℝ)| := by
    intro n
    by_cases hn : n ∈ S
    · have hle := hnmin n hn
      have h1 : δ ≤ (∑ a : Fin 4, |rOf (v - u) a - (nmin a : ℝ)|) / 10 := min_le_right _ _
      linarith [hpos_each nmin]
    · simp only [S, Fintype.mem_piFinset, Finset.mem_Icc, not_forall] at hn
      obtain ⟨a, ha⟩ := hn
      have ha3 : (3 : ℝ) ≤ |(n a : ℝ) - (m0 a : ℝ)| := by
        have : 3 ≤ |n a - m0 a| := le_abs.2 (by omega)
        exact_mod_cast this
      have hbig : (2 : ℝ) ≤ |rOf (v - u) a - (n a : ℝ)| := by
        have htri := abs_sub_le (n a : ℝ) (rOf (v - u) a) (m0 a : ℝ)
        rw [abs_sub_comm (n a : ℝ) (rOf (v - u) a)] at htri
        linarith [hm0_le a]
      have hle_sum : |rOf (v - u) a - (n a : ℝ)| ≤ ∑ b : Fin 4, |rOf (v - u) b - (n b : ℝ)| :=
        Finset.single_le_sum (f := fun b => |rOf (v - u) b - (n b : ℝ)|) (fun b _ =>
          abs_nonneg _) (Finset.mem_univ a)
      linarith [min_le_left (1 / 4) ((∑ b : Fin 4, |rOf (v - u) b - (nmin b : ℝ)|) / 10)]
  let B : ComplexTwo → Set ComplexTwo := fun c =>
    {w | ∑ a : Fin 4, |rOf (w - c) a| < δ}
  have hBopen : ∀ c, IsOpen (B c) := fun c => isOpen_lt
    (continuous_finsetSum _ fun a _ =>
      (((continuous_apply a).comp r4CLE.symm.continuous).comp
        (continuous_id.sub continuous_const)).abs) continuous_const
  have hBmem : ∀ c, c ∈ B c := fun c => by
    show ∑ a : Fin 4, |rOf (c - c) a| < δ
    simp [sub_self, show rOf 0 = 0 from r4CLE.symm.map_zero, hδ]
  refine ⟨tmk '' B u, tmk '' B v, isOpenMap_tmk _ (hBopen u), isOpenMap_tmk _ (hBopen v),
    ⟨u, hBmem u, rfl⟩, ⟨v, hBmem v, rfl⟩, Set.disjoint_left.2 ?_⟩
  rintro _ ⟨u', hu', rfl⟩ ⟨v', hv', heq⟩
  obtain ⟨n, rfl⟩ := tmk_eq_iff.1 heq.symm
  have hsum : ∑ a : Fin 4, |rOf (v - u) a - (n a : ℝ)| ≤
      ∑ a : Fin 4, |rOf (u' - u) a| + ∑ a : Fin 4, |rOf (u' + latVec n - v) a| := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    have hid : rOf (v - u) a - (n a : ℝ) = rOf (u' - u) a - rOf (u' + latVec n - v) a := by
      have h1 : rOf (u' - u) a - rOf (u' + latVec n - v) a =
          rOf ((u' - u) - (u' + latVec n - v)) a :=
        (congrFun (r4CLE.symm.map_sub (u' - u) (u' + latVec n - v)) a).symm
      have h2 : (u' - u) - (u' + latVec n - v) = (v - u) - latVec n := by abel
      have h3 := congrFun (r4CLE.symm.map_sub (v - u) (latVec n)) a
      change rOf (v - u - latVec n) a = rOf (v - u) a - rOf (latVec n) a at h3
      rw [h1, h2, h3, show rOf (latVec n) a = (n a : ℝ) from complexTwoToR4_latVec n a]
    rw [hid]; exact abs_sub _ _
  have hu'' : ∑ a : Fin 4, |rOf (u' - u) a| < δ := hu'
  have hv'' : ∑ a : Fin 4, |rOf (u' + latVec n - v) a| < δ := hv'
  linarith [hall_bound n]

instance : SecondCountableTopology Torus2 := by
  let B := TopologicalSpace.countableBasis ComplexTwo
  have hbas : TopologicalSpace.IsTopologicalBasis ((fun U => tmk '' U) '' B) := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨U, hU, rfl⟩
      exact isOpenMap_tmk U (TopologicalSpace.isOpen_of_mem_countableBasis hU)
    · intro x V hx hV
      obtain ⟨u, rfl⟩ := surjective_tmk x
      obtain ⟨U, hUB, huU, hUV⟩ :=
        (TopologicalSpace.isBasis_countableBasis ComplexTwo).exists_subset_of_mem_open
          hx (hV.preimage continuous_tmk)
      exact ⟨tmk '' U, ⟨U, hUB, rfl⟩, ⟨u, huU, rfl⟩, Set.image_subset_iff.2 hUV⟩
  exact ⟨⟨(fun U => tmk '' U) '' B,
    (TopologicalSpace.countable_countableBasis ComplexTwo).image _, hbas.eq_generateFrom⟩⟩

/-- Canonical fundamental representative of `u ∈ ℂ²` in `[0, 1)⁴`. -/
private noncomputable def fractRep (r : Fin 4 → ℝ) : Fin 4 → ℝ := fun a => Int.fract (r a)

private lemma tmk_fract (u : ComplexTwo) :
    tmk (r4ToComplexTwo (fractRep (complexTwoToR4 u))) = tmk u := by
  symm; rw [tmk_eq_iff]
  refine ⟨fun a => -⌊complexTwoToR4 u a⌋, ?_⟩
  apply r4CLE.symm.injective; ext a
  have hadd := congrFun (r4CLE.symm.map_add u (latVec fun b => -⌊complexTwoToR4 u b⌋)) a
  change complexTwoToR4 (r4ToComplexTwo (fractRep (complexTwoToR4 u))) a =
    complexTwoToR4 (u + latVec fun b => -⌊complexTwoToR4 u b⌋) a
  change complexTwoToR4 (u + latVec fun b => -⌊complexTwoToR4 u b⌋) a =
    complexTwoToR4 u a + complexTwoToR4 (latVec fun b => -⌊complexTwoToR4 u b⌋) a at hadd
  rw [hadd, complexTwoToR4_latVec,
    show complexTwoToR4 (r4ToComplexTwo (fractRep (complexTwoToR4 u))) a =
      Int.fract (complexTwoToR4 u a) from congrFun (r4CLE.left_inv _) a]
  unfold Int.fract; push_cast; ring

instance : CompactSpace Torus2 := by
  refine ⟨?_⟩
  let K : Set (Fin 4 → ℝ) := Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hcov : Set.univ ⊆ (tmk ∘ r4ToComplexTwo) '' K := by
    rintro x -
    obtain ⟨u, rfl⟩ := surjective_tmk x
    refine ⟨fractRep (complexTwoToR4 u), fun a _ =>
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, tmk_fract u⟩
  exact Set.Subset.antisymm (Set.subset_univ _) hcov ▸
    (hK.image (continuous_tmk.comp r4CLE.continuous))

instance : ConnectedSpace Torus2 where
  toNonempty := ⟨tmk 0⟩
  isPreconnected_univ := by
    rw [← Set.range_eq_univ.2 surjective_tmk, ← Set.image_univ]
    exact isPreconnected_univ.image tmk continuous_tmk.continuousOn

/-- Local holomorphic chart of `Torus2` centered at `c ∈ ℂ²`, mapping `tmk '' openCube c`
homeomorphically onto `openCube c`. -/
private noncomputable def torusChart (c : ComplexTwo) : OpenPartialHomeomorph Torus2 ComplexTwo :=
    by
  classical
  let inj := injOn_tmk_openCube c
  exact
    { toFun := fun x => if hx : x ∈ tmk '' openCube c then hx.choose else c
      invFun := tmk
      source := tmk '' openCube c
      target := openCube c
      map_source' := fun x hx => by simp only [dif_pos hx]; exact hx.choose_spec.1
      map_target' := fun u hu => ⟨u, hu, rfl⟩
      left_inv' := fun x hx => by simp only [dif_pos hx]; exact hx.choose_spec.2
      right_inv' := fun u hu => by
        have hx : tmk u ∈ tmk '' openCube c := ⟨u, hu, rfl⟩
        simp only [dif_pos hx]
        exact inj hx.choose_spec.1 hu hx.choose_spec.2
      open_source := isOpenMap_tmk _ (isOpen_openCube c)
      open_target := isOpen_openCube c
      continuousOn_toFun := by
        rw [continuousOn_iff_continuous_domRestrict, continuous_def]
        intro V hV
        refine isOpen_induced_iff.2 ⟨tmk '' (V ∩ openCube c),
          isOpenMap_tmk _ (hV.inter (isOpen_openCube c)), ?_⟩
        ext ⟨x, hx⟩
        change x ∈ tmk '' (V ∩ openCube c) ↔
          (if h : x ∈ tmk '' openCube c then h.choose else c) ∈ V
        rw [dif_pos hx]
        constructor
        · rintro ⟨u, ⟨huV, huC⟩, hux⟩
          have heq : hx.choose = u := inj hx.choose_spec.1 huC (hx.choose_spec.2.trans hux.symm)
          rwa [heq]
        · intro hmem
          exact ⟨hx.choose, ⟨hmem, hx.choose_spec.1⟩, hx.choose_spec.2⟩
      continuousOn_invFun := continuous_tmk.continuousOn }

private noncomputable def torusBase (x : Torus2) : ComplexTwo :=
  (surjective_tmk x).choose

private lemma tmk_torusBase (x : Torus2) : tmk (torusBase x) = x :=
  (surjective_tmk x).choose_spec
noncomputable instance : ChartedSpace ComplexTwo Torus2 where
  atlas := Set.range torusChart
  chartAt x := torusChart (torusBase x)
  mem_chart_source x := ⟨torusBase x, mem_openCube_self _, tmk_torusBase x⟩
  chart_mem_atlas x := ⟨torusBase x, rfl⟩

private lemma torusChart_apply_tmk (c : ComplexTwo) {u : ComplexTwo} (hu : u ∈ openCube c) :
    torusChart c (tmk u) = u :=
  (torusChart c).right_inv hu

private lemma torusChart_symm_apply (c u : ComplexTwo) : (torusChart c).symm u = tmk u := rfl

private lemma chartAt_torus_eq (x : Torus2) : chartAt ComplexTwo x = torusChart (torusBase x) := rfl

instance : IsManifold 𝓘(ℂ, ComplexTwo) (⊤ : ℕ∞) Torus2 where
  compatible := by
    rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
    change _ ∧ _
    have htrans : ∀ a b : ComplexTwo,
        ContDiffOn ℂ (⊤ : ℕ∞) (torusChart b ∘ (torusChart a).symm)
          ((torusChart a).symm ⁻¹' (torusChart b).source ∩ (torusChart a).target) := by
      intro a b u hu
      have hb : tmk u ∈ tmk '' openCube b := hu.1
      obtain ⟨w, hw, hwu⟩ := hb
      obtain ⟨n, rfl⟩ := tmk_eq_iff.1 hwu.symm
      have hnhd : (fun u' => u' + latVec n) ⁻¹' openCube b ∈ nhds u :=
        (isOpen_openCube b).preimage (continuous_id.add continuous_const) |>.mem_nhds hw
      have hcd : ContDiffAt ℂ (⊤ : ℕ∞) (fun u' : ComplexTwo => u' + latVec n) u :=
        contDiffAt_id.add contDiffAt_const
      refine hcd.contDiffWithinAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem (nhdsWithin_le_nhds hnhd) fun u' hu' => ?_)
        (by
          show torusChart b (tmk u) = u + latVec n
          rw [← tmk_add_latVec u n, torusChart_apply_tmk b hw])
      show torusChart b (tmk u') = u' + latVec n
      rw [← tmk_add_latVec u' n, torusChart_apply_tmk b hu']
    exact ⟨(htrans c₁ c₂).mono (fun _ h => ⟨h.1.2, h.1.1⟩), (htrans c₂ c₁).mono (fun _ h => ⟨h.1.2,
        h.1.1⟩)⟩

private lemma mfderiv_torusChart_symm (c : ComplexTwo) {u : ComplexTwo} (hu : u ∈ openCube c) :
    mfderiv 𝓘(ℝ, ComplexTwo) 𝓘(ℝ, ComplexTwo) (torusChart c).symm u =
      ContinuousLinearMap.id ℝ ComplexTwo := by
  let x := tmk u
  let c' := torusBase x
  have hxu : tmk c' = tmk u := tmk_torusBase x
  obtain ⟨n, hn⟩ := tmk_eq_iff.1 hxu.symm
  have hmem : u + latVec n ∈ openCube c' := by rw [← hn]; exact mem_openCube_self c'
  have hnhd : openCube c ∩ (fun u' => u' + latVec n) ⁻¹' openCube c' ∈ nhds u :=
    ((isOpen_openCube c).inter
      ((isOpen_openCube c').preimage (continuous_id.add continuous_const))).mem_nhds ⟨hu, hmem⟩
  have hhas : HasFDerivAt (fun u' : ComplexTwo => u' + latVec n)
      (ContinuousLinearMap.id ℝ ComplexTwo) u :=
    (hasFDerivAt_id u).add_const (latVec n)
  have hmd : MDifferentiableAt 𝓘(ℝ, ComplexTwo) 𝓘(ℝ, ComplexTwo) (torusChart c).symm u := by
    rw [mdifferentiableAt_iff]
    refine ⟨continuous_tmk.continuousAt, ?_⟩
    refine hhas.differentiableAt.differentiableWithinAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem (nhdsWithin_le_nhds hnhd) fun u' hu' => ?_) ?_
    · show torusChart c' (tmk u') = u' + latVec n
      rw [← tmk_add_latVec u' n, torusChart_apply_tmk c' hu'.2]
    · show torusChart c' (tmk u) = u + latVec n
      rw [← tmk_add_latVec u n, torusChart_apply_tmk c' hmem]
  have hmf : mfderiv 𝓘(ℝ, ComplexTwo) 𝓘(ℝ, ComplexTwo) (torusChart c).symm u =
      fderivWithin ℝ (torusChart c' ∘ tmk) (Set.range 𝓘(ℝ, ComplexTwo)) u := dif_pos hmd
  rw [hmf, show Set.range 𝓘(ℝ, ComplexTwo) = Set.univ from Set.range_id, fderivWithin_univ]
  refine (hhas.congr_of_eventuallyEq (Filter.eventually_of_mem hnhd fun u' hu' => ?_)).fderiv
  show torusChart c' (tmk u') = u' + latVec n
  rw [← tmk_add_latVec u' n, torusChart_apply_tmk c' hu'.2]

private lemma mfderiv_chartAt_symm (x : Torus2) {u : ComplexTwo}
    (hu : u ∈ (chartAt ComplexTwo x).target) :
    mfderiv 𝓘(ℝ, ComplexTwo) 𝓘(ℝ, ComplexTwo) (chartAt ComplexTwo x).symm u =
      ContinuousLinearMap.id ℝ ComplexTwo :=
  mfderiv_torusChart_symm (torusBase x) hu

/- Section 2: Periodic functions, forms, integration `integralForm4`, and Stokes on `Torus2` -/

/-- Lattice periodicity `F (u + latVec n) = F u` for all `n ∈ ℤ⁴`. -/
private def IsLatPeriodic {α : Type} (F : ComplexTwo → α) : Prop :=
  ∀ (u : ComplexTwo) (n : Fin 4 → ℤ), F (u + latVec n) = F u

/-- Descent of a lattice-periodic map `F : ℂ² → α` to `Torus2 → α`. -/
private def descendLat {α : Type} (F : ComplexTwo → α) (hF : IsLatPeriodic F) : Torus2 → α :=
  Quotient.lift F fun u v ⟨n, hv⟩ => by rw [hv, hF]

private lemma descendLat_tmk {α : Type} (F : ComplexTwo →
    α) (hF : IsLatPeriodic F) (u : ComplexTwo) :
    descendLat F hF (tmk u) = F u := rfl

private lemma contMDiff_descendLat (F : ComplexTwo → ℝ) (hF : IsLatPeriodic F)
    (hs : ContDiff ℝ (⊤ : ℕ∞) F) :
    ContMDiff 𝓘(ℝ, ComplexTwo) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (descendLat F hF) := by
  intro x
  rw [contMDiffAt_iff]
  have hcont : Continuous (descendLat F hF) := hs.continuous.quotient_lift _
  refine ⟨hcont.continuousAt, ?_⟩
  exact hs.contDiffAt.contDiffWithinAt.congr_of_eventuallyEq
    (Filter.eventually_of_mem (nhdsWithin_le_nhds
      ((chartAt ComplexTwo x).open_target.mem_nhds
        ((chartAt ComplexTwo x).map_source (mem_chart_source ComplexTwo x))))
      fun u _ => rfl) rfl

/-- Build a `SmoothForm Torus2 k` from a lattice-periodic smooth family of alternating forms. -/
private noncomputable def mkTorusForm {k : ℕ}
    (A : ComplexTwo → (ComplexTwo [⋀^Fin k]→ₗ[ℝ] ℝ))
    (hper : IsLatPeriodic A)
    (hs : ∀ v : Fin k → ComplexTwo, ContDiff ℝ (⊤ : ℕ∞) (fun u => A u v)) :
    SmoothForm Torus2 k where
  toFun := descendLat A hper
  smooth_in_chart x v := (hs v).contDiffOn.congr fun u hu => by
    show A u (fun j => mfderiv 𝓘(ℝ, ComplexTwo) 𝓘(ℝ, ComplexTwo)
      (chartAt ComplexTwo x).symm u (v j)) = A u v
    rw [mfderiv_chartAt_symm x hu]; rfl

private lemma chartPullback_torus_eventuallyEq {k : ℕ} (α : SmoothForm Torus2 k) (x : Torus2)
    (v : Fin k → ComplexTwo) :
    (fun u' => chartPullback α.toFun (chartAt ComplexTwo x) u' v) =ᶠ[nhds (chartAt ComplexTwo x x)]
      (fun u' => α.toFun (tmk u') v) := by
  have hmem : chartAt ComplexTwo x x ∈ (chartAt ComplexTwo x).target :=
    (chartAt ComplexTwo x).map_source (mem_chart_source ComplexTwo x)
  filter_upwards [(chartAt ComplexTwo x).open_target.mem_nhds hmem] with u' hu'
  show α.toFun (tmk u') (fun j => mfderiv 𝓘(ℝ, ComplexTwo) 𝓘(ℝ, ComplexTwo)
    (chartAt ComplexTwo x).symm u' (v j)) = α.toFun (tmk u') v
  rw [mfderiv_chartAt_symm x hu']; rfl

private lemma torusForm_smooth {k : ℕ} (α : SmoothForm Torus2 k) (v : Fin k → ComplexTwo) :
    ContDiff ℝ (⊤ : ℕ∞) (fun u => α.toFun (tmk u) v) := by
  rw [contDiff_iff_contDiffAt]; intro u
  let x := tmk u
  have hx : x ∈ (chartAt ComplexTwo x).source := mem_chart_source ComplexTwo x
  have hu0 : chartAt ComplexTwo x x ∈ (chartAt ComplexTwo x).target :=
    (chartAt ComplexTwo x).map_source hx
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun u' => chartPullback α.toFun (chartAt ComplexTwo x) u' v) (chartAt ComplexTwo x x) :=
    (α.smooth_in_chart x v).contDiffAt ((chartAt ComplexTwo x).open_target.mem_nhds hu0)
  have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun u' => α.toFun (tmk u') v) (chartAt ComplexTwo x x) :=
    h1.congr_of_eventuallyEq (chartPullback_torus_eventuallyEq α x v).symm
  obtain ⟨n, hn⟩ := tmk_eq_iff.1 ((chartAt ComplexTwo x).left_inv hx).symm
  have h2' : ContDiffAt ℝ (⊤ : ℕ∞) (fun u' => α.toFun (tmk u') v) (u + latVec n) := by
    rwa [← hn]
  have h3 : ContDiffAt ℝ (⊤ : ℕ∞) (fun u' => α.toFun (tmk (u' + latVec n)) v) u :=
    h2'.comp u (contDiffAt_id.add contDiffAt_const)
  have hfun : (fun u' => α.toFun (tmk (u' + latVec n)) v) = fun u' => α.toFun (tmk u') v :=
    funext fun u' => by rw [tmk_add_latVec]
  rwa [hfun] at h3

private lemma isExtDeriv_torus_iff {k : ℕ} (α : SmoothForm Torus2 k) (dα : SmoothForm Torus2 (k +
    1)) :
    IsExtDeriv Torus2 α dα ↔
      ∀ (u : ComplexTwo) (v : Fin (k + 1) → ComplexTwo),
        dα.toFun (tmk u) v =
          ∑ j : Fin (k + 1), (-1 : ℝ) ^ (j : ℕ) *
            fderiv ℝ (fun u' => α.toFun (tmk u') (j.removeNth v)) u (v j) := by
  constructor
  · intro hd u v
    let x := tmk u
    let u₀ := chartAt ComplexTwo x x
    have hx : x ∈ (chartAt ComplexTwo x).source := mem_chart_source ComplexTwo x
    have hu₀ : u₀ ∈ (chartAt ComplexTwo x).target := (chartAt ComplexTwo x).map_source hx
    have hspec := hd x v
    dsimp only at hspec
    have hfn : (fun j => mfderiv 𝓘(ℝ, ComplexTwo) 𝓘(ℝ, ComplexTwo)
        (chartAt ComplexTwo x).symm u₀ (v j)) = v := by
      ext j; rw [mfderiv_chartAt_symm x hu₀]; rfl
    rw [hfn] at hspec
    obtain ⟨n, hn⟩ := tmk_eq_iff.1 ((chartAt ComplexTwo x).left_inv hx).symm
    rw [show dα.toFun (tmk u) v = dα.toFun x v from rfl, hspec]
    refine Finset.sum_congr rfl fun j _ => congrArg ((_ : ℝ) * ·) ?_
    have hev := (chartPullback_torus_eventuallyEq α x (j.removeNth v)).fderiv_eq (𝕜 := ℝ)
    rw [hev]
    let g : ComplexTwo → ℝ := fun u' => α.toFun (tmk u') (j.removeNth v)
    have hgper : ∀ u', g (u' + latVec n) = g u' := fun u' => by
      change α.toFun (tmk (u' + latVec n)) _ = _; rw [tmk_add_latVec]
    have hcomp : fderiv ℝ (fun u' => g (u' + latVec n)) u = fderiv ℝ g (u + latVec n) := by
      have hd1 : HasFDerivAt g (fderiv ℝ g (u + latVec n)) (u + latVec n) :=
        ((torusForm_smooth α (j.removeNth v)).differentiable (by
          norm_num)).differentiableAt.hasFDerivAt
      exact (hd1.comp u ((hasFDerivAt_id u).add_const (latVec n))).fderiv
    have hfun : (fun u' => g (u' + latVec n)) = g := funext hgper
    rw [hfun, ← hn] at hcomp
    exact hcomp.symm ▸ rfl
  · intro hd x v
    let u₀ := chartAt ComplexTwo x x
    have hx : x ∈ (chartAt ComplexTwo x).source := mem_chart_source ComplexTwo x
    have hu₀ : u₀ ∈ (chartAt ComplexTwo x).target := (chartAt ComplexTwo x).map_source hx
    have htx : tmk u₀ = x := (chartAt ComplexTwo x).left_inv hx
    dsimp only
    have hfn : (fun j => mfderiv 𝓘(ℝ, ComplexTwo) 𝓘(ℝ, ComplexTwo)
        (chartAt ComplexTwo x).symm u₀ (v j)) = v := by
      ext j; rw [mfderiv_chartAt_symm x hu₀]; rfl
    rw [hfn, ← htx, hd u₀ v]
    refine Finset.sum_congr rfl fun j _ => congrArg ((_ : ℝ) * ·) ?_
    rw [htx]
    exact congrFun (congrArg DFunLike.coe ((chartPullback_torus_eventuallyEq α x (j.removeNth
        v)).symm.fderiv_eq (𝕜 := ℝ))) (v j)

private lemma isClosedForm_torus_iff {k : ℕ} (α : SmoothForm Torus2 k) :
    IsClosedForm Torus2 α ↔
      ∀ (u : ComplexTwo) (v : Fin (k + 1) → ComplexTwo),
        ∑ j : Fin (k + 1), (-1 : ℝ) ^ (j : ℕ) *
          fderiv ℝ (fun u' => α.toFun (tmk u') (j.removeNth v)) u (v j) = 0 := by
  let zf : SmoothForm Torus2 (k + 1) := mkTorusForm (fun _ => 0) (fun _ _ => rfl)
    (fun _ => contDiff_const)
  have hzf : ∀ x w, zf.toFun x w = 0 := fun x _ => by
    obtain ⟨u, rfl⟩ := surjective_tmk x; rfl
  have h1 : IsClosedForm Torus2 α ↔ IsExtDeriv Torus2 α zf := by
    constructor
    · intro h x v; exact (hzf x _).trans (h x v).symm
    · intro h x v; exact (h x v).symm.trans (hzf x _)
  rw [h1, isExtDeriv_torus_iff]
  constructor
  · intro h u v; exact (h u v).symm.trans (hzf (tmk u) v)
  · intro h u v; exact (hzf (tmk u) v).trans (h u v).symm

private lemma isFuncExtDeriv_torus (F : ComplexTwo → ℝ) (hF : IsLatPeriodic F)
    (df : SmoothForm Torus2 1)
    (hd : ∀ u v, df.toFun (tmk u) ![v] = fderiv ℝ F u v) :
    IsFuncExtDeriv Torus2 (descendLat F hF) df := by
  intro x v
  let u₀ := chartAt ComplexTwo x x
  have hx : x ∈ (chartAt ComplexTwo x).source := mem_chart_source ComplexTwo x
  have hu₀ : u₀ ∈ (chartAt ComplexTwo x).target := (chartAt ComplexTwo x).map_source hx
  have htx : tmk u₀ = x := (chartAt ComplexTwo x).left_inv hx
  have hmv : mfderiv 𝓘(ℝ, ComplexTwo) 𝓘(ℝ, ComplexTwo) (chartAt ComplexTwo x).symm u₀ v = v :=
    congrFun (congrArg DFunLike.coe (mfderiv_chartAt_symm x hu₀)) v
  change df.toFun x ![mfderiv 𝓘(ℝ, ComplexTwo) 𝓘(ℝ, ComplexTwo)
    (chartAt ComplexTwo x).symm u₀ v] = fderiv ℝ F u₀ v
  rw [hmv, ← htx, hd u₀ v]

/-- Fundamental domain `[0, 1)⁴ ⊂ ℝ⁴`. -/
private def unitBox4 : Set (Fin 4 → ℝ) := Set.pi Set.univ fun _ => Set.Ico (0 : ℝ) 1

private lemma measurableSet_unitBox4 : MeasurableSet unitBox4 :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

/-- Explicit 256-cell measurable chart partition of `Torus2`. -/
private noncomputable def torusGridPartition : ChartPartition Torus2 := by
  let eqv : Fin 256 ≃ (Fin 4 → Fin 4) :=
    (Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin 4 → Fin 4) = 256)).symm
  let subBox : (Fin 4 → Fin 4) → Set (Fin 4 → ℝ) := fun k =>
    Set.pi Set.univ fun a => Set.Ico ((k a : ℝ) / 4) (((k a : ℝ) + 1) / 4)
  let ctrR : (Fin 4 → Fin 4) → Fin 4 → ℝ := fun k a => ((k a : ℝ) + 1 / 2) / 4
  have hsub_cube : ∀ k, r4ToComplexTwo '' subBox k ⊆ openCube (r4ToComplexTwo (ctrR k)) := by
    rintro k _ ⟨r, hr, rfl⟩ a
    have ha := hr a (Set.mem_univ a)
    have hdif : complexTwoToR4 (r4ToComplexTwo r - r4ToComplexTwo (ctrR k)) a =
        r a - ctrR k a := by
      have h1 := congrFun (r4CLE.symm.map_sub (r4ToComplexTwo r) (r4ToComplexTwo (ctrR k))) a
      change complexTwoToR4 (r4ToComplexTwo r - r4ToComplexTwo (ctrR k)) a =
        complexTwoToR4 (r4ToComplexTwo r) a - complexTwoToR4 (r4ToComplexTwo (ctrR k)) a at h1
      rw [h1, (show complexTwoToR4 (r4ToComplexTwo r) a = r a from congrFun (r4CLE.left_inv r) a),
          (show complexTwoToR4 (r4ToComplexTwo (ctrR k)) a =
          ctrR k a from congrFun (r4CLE.left_inv (ctrR k)) a)]
    rw [hdif, abs_lt]; constructor <;> linarith [ha.1, ha.2, show ctrR k a = ((k a : ℝ) +
        1/2)/4 from rfl]
  have hbase_shift : ∀ k, ∃ n : Fin 4 → ℤ,
      torusBase (tmk (r4ToComplexTwo (ctrR k))) = r4ToComplexTwo (ctrR k) + latVec n :=
    fun k => tmk_eq_iff.1 (tmk_torusBase _).symm
  refine
    { numParts := 256
      center := fun idx => tmk (r4ToComplexTwo (ctrR (eqv idx)))
      part := fun idx => (tmk ∘ r4ToComplexTwo) '' subBox (eqv idx)
      part_subset := fun idx => by
        obtain ⟨n, hn⟩ := hbase_shift (eqv idx)
        rintro _ ⟨r, hr, rfl⟩
        refine ⟨r4ToComplexTwo r + latVec n, ?_, tmk_add_latVec _ n⟩
        intro a
        rw [hn, show r4ToComplexTwo r + latVec n - (r4ToComplexTwo (ctrR (eqv idx)) + latVec n) =
          r4ToComplexTwo r - r4ToComplexTwo (ctrR (eqv idx)) by abel]
        exact hsub_cube (eqv idx) ⟨r, hr, rfl⟩ a
      image_measurable := fun idx => by
        obtain ⟨n, hn⟩ := hbase_shift (eqv idx)
        have himg : chartAt ComplexTwo (tmk (r4ToComplexTwo (ctrR (eqv idx)))) ''
            ((tmk ∘ r4ToComplexTwo) '' subBox (eqv idx)) =
            (fun r => r4ToComplexTwo r + latVec n) '' subBox (eqv idx) := by
          ext w; simp only [Set.mem_image, Function.comp_apply]
          constructor
          · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
            refine ⟨r, hr, ?_⟩
            have hmem : r4ToComplexTwo r + latVec n ∈
                openCube (torusBase (tmk (r4ToComplexTwo (ctrR (eqv idx))))) := by
              intro a; rw [hn, show r4ToComplexTwo r + latVec n -
                (r4ToComplexTwo (ctrR (eqv idx)) + latVec n) =
                r4ToComplexTwo r - r4ToComplexTwo (ctrR (eqv idx)) by abel]
              exact hsub_cube (eqv idx) ⟨r, hr, rfl⟩ a
            rw [chartAt_torus_eq, ← tmk_add_latVec (r4ToComplexTwo r) n,
              torusChart_apply_tmk _ hmem]
          · rintro ⟨r, hr, rfl⟩
            refine ⟨tmk (r4ToComplexTwo r), ⟨r, hr, rfl⟩, ?_⟩
            have hmem : r4ToComplexTwo r + latVec n ∈
                openCube (torusBase (tmk (r4ToComplexTwo (ctrR (eqv idx))))) := by
              intro a; rw [hn, show r4ToComplexTwo r + latVec n -
                (r4ToComplexTwo (ctrR (eqv idx)) + latVec n) =
                r4ToComplexTwo r - r4ToComplexTwo (ctrR (eqv idx)) by abel]
              exact hsub_cube (eqv idx) ⟨r, hr, rfl⟩ a
            rw [chartAt_torus_eq, ← tmk_add_latVec (r4ToComplexTwo r) n,
              torusChart_apply_tmk _ hmem]
        rw [himg]
        let he : (Fin 4 → ℝ) ≃ₜ ComplexTwo :=
          r4CLE.toHomeomorph.trans (Homeomorph.addRight (latVec n))
        exact he.toMeasurableEquiv.measurableSet_image.2
          (MeasurableSet.univ_pi fun _ => measurableSet_Ico)
      pairwise_disjoint := fun i j hij => Set.disjoint_left.2 (by
        rintro _ ⟨r, hr, rfl⟩ ⟨s, hs, hrs⟩
        obtain ⟨n, hn⟩ := tmk_eq_iff.1 hrs
        have hrs_eq : r = s := by
          ext a
          have hri : r a ∈ Set.Ico (0 : ℝ) 1 := by
            have ha := hr a (Set.mem_univ a)
            have hk : (eqv i a : ℕ) < 4 := (eqv i a).2
            have hk0 : (0 : ℝ) ≤ (eqv i a : ℝ) := Nat.cast_nonneg _
            have hk3 : (eqv i a : ℝ) ≤ 3 := by exact_mod_cast Nat.le_sub_one_of_lt hk
            exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
          have hsi : s a ∈ Set.Ico (0 : ℝ) 1 := by
            have ha := hs a (Set.mem_univ a)
            have hk : (eqv j a : ℕ) < 4 := (eqv j a).2
            have hk0 : (0 : ℝ) ≤ (eqv j a : ℝ) := Nat.cast_nonneg _
            have hk3 : (eqv j a : ℝ) ≤ 3 := by exact_mod_cast Nat.le_sub_one_of_lt hk
            exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
          have hna : r a = s a + (n a : ℝ) := by
            have h0 := congrArg (fun z => complexTwoToR4 z a) hn
            have hadd := congrFun (r4CLE.symm.map_add (r4ToComplexTwo s) (latVec n)) a
            change complexTwoToR4 (r4ToComplexTwo s + latVec n) a =
              complexTwoToR4 (r4ToComplexTwo s) a + complexTwoToR4 (latVec n) a at hadd
            rw [complexTwoToR4_latVec,
              show complexTwoToR4 (r4ToComplexTwo s) a =
                s a from congrFun (r4CLE.left_inv s) a] at hadd
            have hr' : complexTwoToR4 (r4ToComplexTwo r) a = r a := congrFun (r4CLE.left_inv r) a
            linarith
          have hn0 : |(n a : ℝ)| < 1 := by rw [abs_lt]; constructor <;> linarith [hri.1, hri.2,
              hsi.1, hsi.2]
          have hnz : n a = 0 := (by have := abs_lt.1 (show |n a| < 1 by exact_mod_cast hn0); omega)
          rw [hnz] at hna; push_cast at hna; linarith
        subst hrs_eq
        apply hij; apply eqv.injective; ext a
        have hi := hr a (Set.mem_univ a); have hj := hs a (Set.mem_univ a)
        have hlt1 : ((eqv i a : ℕ) : ℝ) < ((eqv j a : ℕ) : ℝ) + 1 := by linarith [hi.1, hj.2]
        have hlt2 : ((eqv j a : ℕ) : ℝ) < ((eqv i a : ℕ) : ℝ) + 1 := by linarith [hj.1, hi.2]
        have h1 : (eqv i a : ℕ) < (eqv j a : ℕ) + 1 := by exact_mod_cast hlt1
        have h2 : (eqv j a : ℕ) < (eqv i a : ℕ) + 1 := by exact_mod_cast hlt2
        omega)
      iUnion_eq_univ := Set.eq_univ_of_forall fun x => by
        obtain ⟨u, rfl⟩ := surjective_tmk x
        let r := fractRep (complexTwoToR4 u)
        have hr : ∀ a, r a ∈ Set.Ico (0 : ℝ) 1 :=
          fun a => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
        let k : Fin 4 → Fin 4 := fun a =>
          ⟨⌊4 * r a⌋₊, by
            have h4 : 4 * r a < 4 := by linarith [(hr a).2]
            exact (Nat.floor_lt (by linarith [(hr a).1])).2 h4⟩
        refine Set.mem_iUnion.2 ⟨eqv.symm k, r, fun a _ => ?_, tmk_fract u⟩
        simp only [Equiv.apply_symm_apply, k]
        have hnn : 0 ≤ 4 * r a := by linarith [(hr a).1]
        have hle := Nat.floor_le hnn
        have hlt := Nat.lt_floor_add_one (4 * r a)
        exact ⟨by linarith, by linarith⟩ }

/-- Evaluation of `integralForm4 Torus2` as the iterated unit-cube integral over `[0, 1]⁴`
(independent of the `ChartPartition Torus2` chosen by `Classical.choice`). -/
private lemma integralForm4_torus
    (η : ∀ x : Torus2, (Fin 4 → TangentSpace 𝓘(ℂ, ComplexTwo) x) → ℝ)
    (F : (Fin 4 → ℝ) → ℝ)
    (hcont : Continuous F)
    (hper : ∀ (r : Fin 4 → ℝ) (n : Fin 4 → ℤ), F (r + fun a => (n a : ℝ)) = F r)
    (hη : ∀ r : Fin 4 → ℝ, η (tmk (r4ToComplexTwo r)) stdRealFrame = F r) :
    integralForm4 Torus2 η =
      ∫ x₀ in (0 : ℝ)..1, ∫ y₀ in (0 : ℝ)..1, ∫ x₁ in (0 : ℝ)..1, ∫ y₁ in (0 : ℝ)..1,
        F ![x₀, y₀, x₁, y₁] := by
  have hne : Nonempty (ChartPartition Torus2) := ⟨torusGridPartition⟩
  have hbd : ∃ M : ℝ, 0 ≤ M ∧ ∀ r : Fin 4 → ℝ, |F r| ≤ M := by
    let K : Set (Fin 4 → ℝ) := Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1
    have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
    obtain ⟨r₀, _, hr₀⟩ := hK.exists_isMaxOn ⟨0, fun _ _ => ⟨le_rfl,
      zero_le_one⟩⟩ hcont.abs.continuousOn
    refine ⟨|F r₀|, abs_nonneg _, fun r => ?_⟩
    have heq : F r = F (fractRep r) := by
      have : r = fractRep r + fun a => (⌊r a⌋ : ℝ) :=
        funext fun a => (Int.fract_add_floor (r a)).symm
      conv_lhs => rw [this]
      exact hper (fractRep r) (fun a => ⌊r a⌋)
    rw [heq]
    exact hr₀ fun a _ => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  obtain ⟨M, hM0, hM⟩ := hbd
  have hint_on : ∀ S : Set (Fin 4 → ℝ), volume S ≠ ⊤ → IntegrableOn F S volume := by
    intro S hS
    have : Fact (volume S < ⊤) := ⟨lt_top_iff_ne_top.2 hS⟩
    refine Measure.integrableOn_of_bounded hS hcont.aestronglyMeasurable (M := M) ?_
    exact Filter.Eventually.of_forall fun r => by simpa [Real.norm_eq_abs] using hM r
  have hvol_unit : volume unitBox4 = 1 := by
    rw [unitBox4, show (volume : Measure (Fin 4 → ℝ)) = Measure.pi (fun _ => volume) from rfl,
        Measure.pi_pi]; simp
  have hpart_eq : ∀ P : ChartPartition Torus2,
      (∑ idx : Fin P.numParts,
        ∫ u in (chartAt ComplexTwo (P.center idx)) '' P.part idx,
          η ((chartAt ComplexTwo (P.center idx)).symm u)
            (fun j => mfderiv 𝓘(ℝ, ComplexTwo) 𝓘(ℝ, ComplexTwo)
              (chartAt ComplexTwo (P.center idx)).symm u (stdRealFrame j))
          ∂stdMeasureComplexTwo) = ∫ r in unitBox4, F r ∂volume := by
    intro P
    let eOf := fun idx : Fin P.numParts => chartAt ComplexTwo (P.center idx)
    let S : Fin P.numParts → Set (Fin 4 → ℝ) := fun idx =>
      r4ToComplexTwo ⁻¹' (eOf idx '' P.part idx)
    have hSm : ∀ idx, MeasurableSet (S idx) := fun idx =>
      r4CLE.continuous.measurable (P.image_measurable idx)
    have hSfin : ∀ idx, volume (S idx) ≠ ⊤ := fun idx => by
      let cR := complexTwoToR4 (torusBase (P.center idx))
      let B : Set (Fin 4 → ℝ) := Set.pi Set.univ fun a => Set.Icc (cR a - 1) (cR a + 1)
      have hsub : S idx ⊆ B := by
        rintro r ⟨x, hx, hrx⟩ a -
        have hmem : r4ToComplexTwo r ∈ openCube (torusBase (P.center idx)) :=
          hrx ▸ (eOf idx).map_source (P.part_subset idx hx)
        have ha := hmem a
        have hdif : complexTwoToR4 (r4ToComplexTwo r - torusBase (P.center idx)) a = r a - cR a :=
            by
          have h1 := congrFun (r4CLE.symm.map_sub (r4ToComplexTwo r) (torusBase (P.center idx))) a
          change complexTwoToR4 (r4ToComplexTwo r - torusBase (P.center idx)) a =
            complexTwoToR4 (r4ToComplexTwo r) a - cR a at h1
          rw [h1, (show complexTwoToR4 (r4ToComplexTwo r) a =
              r a from congrFun (r4CLE.left_inv r) a)]
        rw [hdif, abs_lt] at ha; exact ⟨by linarith, by linarith⟩
      have hBfin : volume B < ⊤ := by
        rw [show (volume : Measure (Fin _ → ℝ)) = Measure.pi (fun _ => volume) from rfl,
            Measure.pi_pi]; simp
      exact ne_of_lt ((measure_mono hsub).trans_lt hBfin)
    have hterm : ∀ idx : Fin P.numParts,
        (∫ u in eOf idx '' P.part idx,
          η ((eOf idx).symm u)
            (fun j => mfderiv 𝓘(ℝ, ComplexTwo) 𝓘(ℝ, ComplexTwo) (eOf idx).symm u (stdRealFrame j))
          ∂stdMeasureComplexTwo) = ∫ r in S idx, F r ∂volume := by
      intro idx
      have hcongr : ∫ u in eOf idx '' P.part idx,
          η ((eOf idx).symm u)
            (fun j => mfderiv 𝓘(ℝ, ComplexTwo) 𝓘(ℝ, ComplexTwo) (eOf idx).symm u (stdRealFrame j))
          ∂stdMeasureComplexTwo =
          ∫ u in eOf idx '' P.part idx, F (complexTwoToR4 u) ∂stdMeasureComplexTwo := by
        refine setIntegral_congr_fun (P.image_measurable idx) fun u ⟨x, hx, hxu⟩ => ?_
        have hut : u ∈ (eOf idx).target := hxu ▸ (eOf idx).map_source (P.part_subset idx hx)
        have hfn : (fun j => mfderiv 𝓘(ℝ, ComplexTwo) 𝓘(ℝ, ComplexTwo)
            (eOf idx).symm u (stdRealFrame j)) = stdRealFrame := by
          ext j; exact congrFun (congrArg DFunLike.coe (mfderiv_chartAt_symm (P.center idx) hut)) _
        rw [hfn]
        change η (tmk u) stdRealFrame = F (complexTwoToR4 u)
        conv_lhs => rw [show u = r4ToComplexTwo (complexTwoToR4 u) from (r4CLE.right_inv u).symm]
        exact hη (complexTwoToR4 u)
      rw [hcongr]
      let me : (Fin 4 → ℝ) ≃ᵐ ComplexTwo := r4CLE.toHomeomorph.toMeasurableEquiv
      have hmeas : stdMeasureComplexTwo = Measure.map me volume := rfl
      have hrm : (Measure.map me volume).restrict (eOf idx '' P.part idx) =
          Measure.map me (volume.restrict (S idx)) :=
        Measure.restrict_map me.measurable (P.image_measurable idx) |> fun h => h
      rw [hmeas, hrm, integral_map_equiv me]
      refine setIntegral_congr_fun (hSm idx) fun r _ => ?_
      change F (complexTwoToR4 (r4ToComplexTwo r)) = F r
      exact congrArg F (r4CLE.left_inv r)
    rw [Finset.sum_congr rfl fun idx _ => hterm idx]
    let sh : (Fin 4 → ℤ) → (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun n r => r + fun a => (n a : ℝ)
    let D : Fin P.numParts → (Fin 4 → ℤ) → Set (Fin 4 → ℝ) := fun idx n =>
      unitBox4 ∩ sh n ⁻¹' S idx
    have hDm : ∀ idx n, MeasurableSet (D idx n) := fun idx n =>
      measurableSet_unitBox4.inter ((continuous_id.add continuous_const).measurable (hSm idx))
    have hS_decomp : ∀ idx, S idx = ⋃ n : Fin 4 → ℤ, sh (-n) ⁻¹' D idx n := by
      intro idx; ext s; simp only [Set.mem_iUnion, Set.mem_preimage, D, Set.mem_inter_iff, sh]
      constructor
      · intro hs
        let n : Fin 4 → ℤ := fun a => ⌊s a⌋
        refine ⟨n, ⟨fun a _ => ?_, ?_⟩⟩
        · change s a + ((-n) a : ℝ) ∈ _; rw [show s a + ((-n) a : ℝ) = Int.fract (s a) by simp [n,
            Int.fract, sub_eq_add_neg]]
          exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
        · convert hs using 1; ext a; simp [n]
      · rintro ⟨n, _, hs⟩
        convert hs using 1; ext a; simp
    have hS_disj : ∀ idx, Pairwise (fun m n : Fin 4 → ℤ =>
        Disjoint (sh (-m) ⁻¹' D idx m) (sh (-n) ⁻¹' D idx n)) := by
      intro idx m n hmn; refine Set.disjoint_left.2 fun s hsm hsn => hmn ?_
      ext a
      have hm := hsm.1 a (Set.mem_univ a)
      have hn := hsn.1 a (Set.mem_univ a)
      simp only [sh, Pi.add_apply, Pi.neg_apply, Int.cast_neg] at hm hn
      have h1 : |((m a - n a : ℤ) : ℝ)| < 1 := by
        push_cast; rw [abs_lt]; constructor <;> linarith [hm.1, hm.2, hn.1, hn.2]
      have h0 : m a - n a = 0 := by
        have := abs_lt.1 (show |m a - n a| < 1 by exact_mod_cast h1)
        omega
      omega
    have hS_int : ∀ idx, ∫ r in S idx, F r ∂volume = ∑' n : Fin 4 → ℤ, ∫ r in D idx n,
        F r ∂volume := by
      intro idx
      have hmeas_n : ∀ n : Fin 4 → ℤ, MeasurableSet (sh (-n) ⁻¹' D idx n) := fun n =>
        (continuous_id.add continuous_const).measurable (hDm idx n)
      have hint_u : IntegrableOn F (⋃ n, sh (-n) ⁻¹' D idx n) volume := by
        rw [← hS_decomp idx]; exact hint_on (S idx) (hSfin idx)
      conv_lhs => rw [hS_decomp idx]
      rw [integral_iUnion hmeas_n (hS_disj idx) hint_u]
      refine tsum_congr fun n => ?_
      have htran : ∫ r in (fun r => r + fun a => ((-n) a : ℝ)) ⁻¹' D idx n,
          F (r + fun a => ((-n) a : ℝ)) ∂volume = ∫ r in D idx n, F r ∂volume := by
        have hmp : MeasurePreserving (fun r : Fin 4 → ℝ => r + fun a =>
            ((-n) a : ℝ)) volume volume :=
          measurePreserving_add_right volume _
        exact hmp.setIntegral_preimage_emb (MeasurableEquiv.addRight _).measurableEmbedding F (D idx
            n)
      rw [← htran]
      refine setIntegral_congr_fun ((continuous_id.add continuous_const).measurable (hDm idx n))
        fun r _ => (hper r (-n)).symm
    simp_rw [hS_int]
    let pD : Fin P.numParts × (Fin 4 → ℤ) → Set (Fin 4 → ℝ) := fun p => D p.1 p.2
    have hpD_union : (⋃ p, pD p) = unitBox4 := by
      ext r; simp only [Set.mem_iUnion, pD, D, Set.mem_inter_iff]
      constructor
      · rintro ⟨_, hr, _⟩; exact hr
      · intro hr
        have hcov : tmk (r4ToComplexTwo r) ∈ ⋃ idx, P.part idx := P.iUnion_eq_univ ▸ Set.mem_univ _
        obtain ⟨idx, hidx⟩ := Set.mem_iUnion.1 hcov
        let u := eOf idx (tmk (r4ToComplexTwo r))
        have htu : tmk u = tmk (r4ToComplexTwo r) := (eOf idx).left_inv (P.part_subset idx hidx)
        obtain ⟨n, hn⟩ := tmk_eq_iff.1 htu.symm
        refine ⟨⟨idx, n⟩, hr, ?_⟩
        show r4ToComplexTwo (r + fun a => (n a : ℝ)) ∈ eOf idx '' P.part idx
        have heq : r4ToComplexTwo (r + fun a => (n a : ℝ)) = u := by
          rw [hn]; exact r4CLE.map_add r (fun a => (n a : ℝ))
        rw [heq]; exact ⟨tmk (r4ToComplexTwo r), hidx, rfl⟩
    have hpD_disj : Pairwise (fun p q : Fin P.numParts × (Fin 4 → ℤ) => Disjoint (pD p) (pD q)) :=
        by
      rintro ⟨i, m⟩ ⟨j, n⟩ hne
      refine Set.disjoint_left.2 fun r ⟨_, hrm⟩ ⟨_, hrn⟩ => hne ?_
      obtain ⟨x, hxi, hxm⟩ := hrm
      obtain ⟨y, hyj, hyn⟩ := hrn
      have hx_eq : x = tmk (r4ToComplexTwo r) := by
        have h1 : x = tmk (r4ToComplexTwo (sh m r)) := by
          have := (eOf i).left_inv (P.part_subset i hxi)
          rw [hxm] at this; exact this.symm
        have h2 : r4ToComplexTwo (sh m r) = r4ToComplexTwo r + latVec m :=
          r4CLE.map_add r (fun a => (m a : ℝ))
        rw [h2, tmk_add_latVec] at h1; exact h1
      have hy_eq : y = tmk (r4ToComplexTwo r) := by
        have h1 : y = tmk (r4ToComplexTwo (sh n r)) := by
          have := (eOf j).left_inv (P.part_subset j hyj)
          rw [hyn] at this; exact this.symm
        have h2 : r4ToComplexTwo (sh n r) = r4ToComplexTwo r + latVec n :=
          r4CLE.map_add r (fun a => (n a : ℝ))
        rw [h2, tmk_add_latVec] at h1; exact h1
      have hij : i = j := by
        by_contra hne_ij
        exact Set.disjoint_left.1 (P.pairwise_disjoint hne_ij) hxi (hx_eq.trans hy_eq.symm ▸ hyj)
      subst hij
      have hmn_eq : r4ToComplexTwo (sh m r) = r4ToComplexTwo (sh n r) := by
        rw [← hxm, ← hyn, hx_eq, hy_eq]
      have hsh := r4CLE.injective hmn_eq
      have hmn : m = n := by
        ext a; have := congrFun hsh a; simp only [sh, Pi.add_apply] at this
        exact_mod_cast add_left_cancel this
      rw [hmn]
    have hunit_fin : volume unitBox4 ≠ ⊤ := by rw [hvol_unit]; simp
    have hpD_int : IntegrableOn F (⋃ p, pD p) volume := by
      rw [hpD_union]; exact hint_on unitBox4 hunit_fin
    have hhas : HasSum (fun p : Fin P.numParts × (Fin 4 → ℤ) => ∫ r in pD p, F r ∂volume)
        (∫ r in ⋃ p, pD p, F r ∂volume) :=
      hasSum_integral_iUnion (fun p => hDm p.1 p.2) hpD_disj hpD_int
    rw [← hpD_union, ← hhas.tsum_eq, hhas.summable.tsum_prod, tsum_fintype]
  have hdef : integralForm4 Torus2 η = ∫ r in unitBox4, F r ∂volume := by
    classical
    unfold integralForm4
    rw [dif_pos hne]
    exact hpart_eq (Classical.choice hne)
  rw [hdef]
  have hrest : (volume : Measure (Fin 4 → ℝ)).restrict
      (Set.univ.pi fun _ : Fin 4 => Set.Ioc (0 : ℝ) 1) =
      Measure.pi (fun _ : Fin 4 => (volume : Measure ℝ).restrict (Set.Ioc 0 1)) := by
        exact show (Measure.pi fun _ => (volume : Measure ℝ)).restrict _ =
            _ from Measure.restrict_pi_pi (fun _ : Fin 4 => (volume : Measure ℝ)) (fun _ =>
            Set.Ioc (0 : ℝ) 1)
  have hIoc : ∫ r in unitBox4, F r ∂volume =
      ∫ r in (Set.univ.pi fun _ : Fin 4 => Set.Ioc (0 : ℝ) 1), F r ∂volume := by
    have h1 : (volume : Measure (Fin 4 → ℝ)).restrict unitBox4 =
        Measure.pi (fun _ : Fin 4 => (volume : Measure ℝ).restrict (Set.Ico 0 1)) := by
      rw [unitBox4, volume_pi]
      exact show (Measure.pi fun _ => (volume : Measure ℝ)).restrict _ =
          _ from Measure.restrict_pi_pi (fun _ : Fin 4 => (volume : Measure ℝ)) (fun _ =>
          Set.Ico (0 : ℝ) 1)
    have h2 : (volume : Measure ℝ).restrict (Set.Ico 0 1) =
        (volume : Measure ℝ).restrict (Set.Ioc 0 1) :=
      Measure.restrict_congr_set Ico_ae_eq_Ioc
    change (∫ r, F r ∂(volume.restrict unitBox4)) = ∫ r, F r ∂(volume.restrict _); rw [h1, hrest]
    simp_rw [h2]
  rw [hIoc]
  rw [hrest]
  let μ1 : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have : SigmaFinite μ1 := inferInstance
  have hsplit : ∀ {n : ℕ} (G : (Fin (n + 1) → ℝ) → ℝ),
      Integrable G (Measure.pi fun _ : Fin (n + 1) => μ1) →
      ∫ r, G r ∂(Measure.pi fun _ : Fin (n + 1) => μ1) =
        ∫ t in (0 : ℝ)..1, (∫ s, G (Fin.cons t s) ∂(Measure.pi fun _ : Fin n => μ1)) := by
    intro n G hG
    have hmp := MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (n + 1) => μ1) 0
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have h1 : ∫ p, G (e.symm p)
        ∂(μ1.prod (Measure.pi fun _ : Fin n => μ1)) =
        ∫ r, G r ∂(Measure.pi fun _ : Fin (n + 1) => μ1) := by
      exact hmp.symm.integral_comp e.symm.measurableEmbedding G
    rw [← h1, integral_prod (fun p =>
        G (e.symm p)) ((hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).2 hG),
      intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ =>
        integral_congr_ae (Filter.Eventually.of_forall fun s =>
          congrArg G (funext fun a => Fin.cases rfl (fun _ => rfl) a))
  have hint4 : Integrable F (Measure.pi fun _ : Fin 4 => μ1) := by
    rw [← hrest]; refine hint_on _ (by
      rw [show (volume : Measure (Fin _ → ℝ)) = Measure.pi (fun _ => volume) from rfl,
        Measure.pi_pi]; simp)
  rw [hsplit F hint4]
  refine intervalIntegral.integral_congr fun x₀ _ => ?_
  have hint3 : Integrable (fun s : Fin 3 → ℝ => F (Fin.cons x₀ s)) (Measure.pi fun _ => μ1) := by
    have : IsFiniteMeasure (Measure.pi fun _ : Fin 3 => μ1) := inferInstance
    exact Integrable.of_bound
        (hcont.comp (continuous_const.finCons continuous_id)).aestronglyMeasurable M
        (Filter.Eventually.of_forall fun s => by simpa [Real.norm_eq_abs] using hM _)
  rw [hsplit _ hint3]
  refine intervalIntegral.integral_congr fun y₀ _ => ?_
  have hint2 : Integrable (fun s : Fin 2 → ℝ => F (Fin.cons x₀ (Fin.cons y₀ s)))
      (Measure.pi fun _ => μ1) :=
    Integrable.of_bound
      (hcont.comp (continuous_const.finCons (continuous_const.finCons
        continuous_id))).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun s => by simpa [Real.norm_eq_abs] using hM _)
  rw [hsplit _ hint2]
  refine intervalIntegral.integral_congr fun x₁ _ => ?_
  have hint1 : Integrable (fun s : Fin 1 → ℝ => F (Fin.cons x₀ (Fin.cons y₀ (Fin.cons x₁ s))))
      (Measure.pi fun _ => μ1) :=
    Integrable.of_bound
      (hcont.comp (continuous_const.finCons (continuous_const.finCons
        (continuous_const.finCons continuous_id)))).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun s => by simpa [Real.norm_eq_abs] using hM _)
  rw [hsplit _ hint1]
  refine intervalIntegral.integral_congr fun y₁ _ => ?_
  have h0 : ∫ s : Fin 0 → ℝ,
      F (Fin.cons x₀ (Fin.cons y₀ (Fin.cons x₁ (Fin.cons y₁ s))))
      ∂(Measure.pi fun _ : Fin 0 => μ1) =
      F (Fin.cons x₀ (Fin.cons y₀ (Fin.cons x₁ (Fin.cons y₁ Fin.elim0)))) := by
    have hval : (Measure.pi fun _ : Fin 0 => μ1) Set.univ = 1 := by
      have hu : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ => Set.univ) := by ext; simp
      rw [hu, Measure.pi_pi]; simp
    have hset : ∀ x0 : Fin 0 → ℝ, ({x0} : Set (Fin 0 → ℝ)) = Set.univ :=
      fun x0 => Set.eq_univ_of_forall fun x => Subsingleton.elim x x0
    simp only [MeasureTheory.integral_fintype, Integrable.of_finite, Finset.univ_unique,
      Finset.sum_singleton, Measure.real, hset, hval, ENNReal.toReal_one, one_smul]
    exact congrArg (fun z : Fin 0 → ℝ =>
        F (Fin.cons x₀ (Fin.cons y₀ (Fin.cons x₁ (Fin.cons y₁ z))))) (Subsingleton.elim _ _)
  exact h0

/-- Stokes' theorem on `Torus2`: the integral of any exact `4`-form `d η` vanishes. -/
private lemma hasDerivAt_update_fin4 (r : Fin 4 → ℝ) (j : Fin 4) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Function.update r j s) (Pi.single j (1 : ℝ)) t := by
  rw [hasDerivAt_iff_hasFDerivAt, hasFDerivAt_pi']
  intro b; by_cases h : b = j
  · subst h
    have heq : ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ) =
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) b).comp
          (ContinuousLinearMap.toSpanSingleton ℝ (Pi.single b (1 : ℝ))) :=
      ContinuousLinearMap.ext fun x => by simp
    have h1 : HasFDerivAt (fun s : ℝ => s) (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)) t :=
      (hasDerivAt_id t).hasFDerivAt
    rw [heq] at h1
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => Function.update_self b s r)
  · have heq : ContinuousLinearMap.toSpanSingleton ℝ (0 : ℝ) =
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) b).comp
          (ContinuousLinearMap.toSpanSingleton ℝ (Pi.single j (1 : ℝ))) :=
      ContinuousLinearMap.ext fun x => by simp [Pi.single_eq_of_ne h]
    have hc : HasFDerivAt (fun _ : ℝ => r b) (ContinuousLinearMap.toSpanSingleton ℝ (0 : ℝ)) t :=
      (hasDerivAt_const t (r b)).hasFDerivAt
    rw [heq] at hc
    exact hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s =>
        Function.update_of_ne h s r)

private lemma stokes_torus (η : SmoothForm Torus2 3) (dη : SmoothForm Torus2 4)
    (hd : IsExtDeriv Torus2 η dη) :
    integralForm4 Torus2 (fun x v => dη.toFun x v) = 0 := by
  have hd' := (isExtDeriv_torus_iff η dη).1 hd
  let g : Fin 4 → (Fin 4 → ℝ) → ℝ := fun j r =>
    η.toFun (tmk (r4ToComplexTwo r)) (j.removeNth stdRealFrame)
  have hg_per : ∀ j (r : Fin 4 → ℝ) (a : Fin 4),
      g j (Function.update r a (r a + 1)) = g j r := fun j r a => by
    have hsh : r4ToComplexTwo (Function.update r a (r a + 1)) =
        r4ToComplexTwo r + latVec (Pi.single a 1) := by
      have : Function.update r a (r a + 1) =
          r + fun b => ((Pi.single a (1 : ℤ) : Fin 4 → ℤ) b : ℝ) := by
        ext b; by_cases h : b = a
        · subst h; simp
        · simp [Function.update_of_ne h, Pi.single_eq_of_ne h]
      rw [this]; exact r4CLE.map_add r _
    change η.toFun (tmk (r4ToComplexTwo (Function.update r a (r a + 1)))) _ = _
    rw [hsh, tmk_add_latVec]
  let dgPart : Fin 4 → (Fin 4 → ℝ) → ℝ := fun j r =>
    fderiv ℝ (fun u' => η.toFun (tmk u') (j.removeNth stdRealFrame))
      (r4ToComplexTwo r) (stdRealFrame j)
  have hdg_cont : ∀ j, Continuous (dgPart j) := fun j =>
    (((torusForm_smooth η _).fderiv_right (m := (⊤ : ℕ∞)) (by norm_num)).clm_apply
      contDiff_const).continuous.comp r4CLE.continuous
  have hpart : ∀ (j : Fin 4) (r : Fin 4 → ℝ) (t : ℝ),
      HasDerivAt (fun s : ℝ => g j (Function.update r j s))
        (dgPart j (Function.update r j t)) t := fun j r t => by
    let H : ComplexTwo → ℝ := fun u' => η.toFun (tmk u') (j.removeNth stdRealFrame)
    have hH : HasFDerivAt H (fderiv ℝ H (r4ToComplexTwo (Function.update r j t)))
        (r4ToComplexTwo (Function.update r j t)) :=
      ((torusForm_smooth η _).differentiable (by norm_num)).differentiableAt.hasFDerivAt
    have h1 : HasDerivAt (fun s : ℝ => Function.update r j s) (Pi.single j (1 : ℝ)) t :=
        hasDerivAt_update_fin4 _ _ _
    have h2 := r4CLE.hasFDerivAt.comp_hasDerivAt t h1
    have h3 : r4CLE (Pi.single j (1 : ℝ)) = stdRealFrame j := by
      apply r4CLE.symm.injective; ext b
      change complexTwoToR4 (r4ToComplexTwo (Pi.single j 1)) b =
        complexTwoToR4 (stdRealFrame j) b
      rw [show complexTwoToR4 (r4ToComplexTwo (Pi.single j 1)) b =
        (Pi.single j (1 : ℝ) : Fin 4 → ℝ) b from congrFun (r4CLE.left_inv _) b,
        complexTwoToR4_stdRealFrame]
      by_cases h : j = b
      · subst h; simp
      · simp [h]
    have h3' : (r4CLE : (Fin 4 → ℝ) →L[ℝ] ComplexTwo) (Pi.single j 1) = stdRealFrame j := h3
    rw [h3'] at h2; exact hH.comp_hasDerivAt t h2
  have hline_zero : ∀ (j : Fin 4) (r : Fin 4 → ℝ),
      ∫ s in (0 : ℝ)..1, dgPart j (Function.update r j s) = 0 := fun j r => by
    have hc : Continuous (fun s : ℝ => dgPart j (Function.update r j s)) :=
      (hdg_cont j).comp (continuous_const.update j continuous_id)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hpart j r s)
      (hc.intervalIntegrable 0 1)]
    have hper0 := hg_per j (Function.update r j 0) j
    simp only [Function.update_self, zero_add, Function.update_idem] at hper0
    exact sub_eq_zero.2 hper0
  let μ1 : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have : IsFiniteMeasure μ1 := ⟨by simp [μ1]⟩
  have hpi_int : ∀ G : (Fin 4 → ℝ) → ℝ, Continuous G →
      Integrable G (Measure.pi fun _ : Fin 4 => μ1) := fun G hG => by
    let K : Set (Fin 4 → ℝ) := Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1
    have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
    obtain ⟨r₀, _, hr₀⟩ := hK.exists_isMaxOn ⟨0, fun _ _ => ⟨le_rfl, zero_le_one⟩⟩
      hG.norm.continuousOn
    have hsub : (Set.univ.pi fun _ : Fin 4 => Set.Ioc (0 : ℝ) 1) ⊆ K :=
      fun r hr a ha => Set.Ioc_subset_Icc_self (hr a ha)
    have hrest : Measure.pi (fun _ : Fin 4 => μ1) =
        volume.restrict (Set.univ.pi fun _ : Fin 4 => Set.Ioc (0 : ℝ) 1) := by
      exact (Measure.restrict_pi_pi (fun _ => (volume : Measure ℝ)) _).symm
    rw [hrest]
    refine Measure.integrableOn_of_bounded (by
      rw [show (volume : Measure (Fin _ → ℝ)) = Measure.pi (fun _ => volume) from rfl,
        Measure.pi_pi]; simp)
      hG.aestronglyMeasurable (M := ‖G r₀‖) ?_
    exact (ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)).mono
      fun r hr => hr₀ (hsub hr)
  have hpi_eq : ∀ G : (Fin 4 → ℝ) → ℝ, Continuous G →
      (∫ x₀ in (0 : ℝ)..1, ∫ y₀ in (0 : ℝ)..1, ∫ x₁ in (0 : ℝ)..1, ∫ y₁ in (0 : ℝ)..1,
        G ![x₀, y₀, x₁, y₁]) = ∫ r, G r ∂(Measure.pi fun _ : Fin 4 => μ1) := by
    intro G hG
    have hsp : ∀ {n : ℕ} (H : (Fin (n + 1) → ℝ) → ℝ),
        Integrable H (Measure.pi fun _ : Fin (n + 1) => μ1) →
        ∫ r, H r ∂(Measure.pi fun _ : Fin (n + 1) => μ1) =
          ∫ t in (0 : ℝ)..1, ∫ s, H (Fin.cons t s) ∂(Measure.pi fun _ : Fin n => μ1) := by
      intro n H hH
      have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ1) 0
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
      rw [← hmp.symm.integral_comp e.symm.measurableEmbedding H, integral_prod (fun p =>
          H (e.symm p)) ((hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).2 hH),
        intervalIntegral.integral_of_le zero_le_one]
      refine setIntegral_congr_fun measurableSet_Ioc fun t _ =>
          integral_congr_ae (Filter.Eventually.of_forall fun s =>
            congrArg H (funext fun a => Fin.cases rfl (fun _ => rfl) a))
    have hbdd : ∀ {n : ℕ} (H : (Fin n → ℝ) → ℝ), Continuous H →
        Integrable H (Measure.pi fun _ : Fin n => μ1) := fun {n} H hH => by
      let K : Set (Fin n → ℝ) := Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1
      obtain ⟨r₀, _, hr₀⟩ := (isCompact_univ_pi fun _ => isCompact_Icc).exists_isMaxOn
        ⟨0, fun _ _ => ⟨le_rfl, zero_le_one⟩⟩ hH.norm.continuousOn
      have hrest : Measure.pi (fun _ : Fin n => μ1) =
          volume.restrict (Set.univ.pi fun _ : Fin n => Set.Ioc (0 : ℝ) 1) := by
        exact (Measure.restrict_pi_pi (fun _ => (volume : Measure ℝ)) _).symm
      rw [hrest]
      refine Measure.integrableOn_of_bounded (by
        rw [show (volume : Measure (Fin _ → ℝ)) = Measure.pi (fun _ => volume) from rfl,
          Measure.pi_pi]; simp)
        hH.aestronglyMeasurable (M := ‖H r₀‖) ?_
      exact (ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)).mono
        fun r hr => hr₀ fun a ha => Set.Ioc_subset_Icc_self (hr a ha)
    symm
    rw [hsp G (hbdd G hG)]; refine intervalIntegral.integral_congr fun x₀ _ => ?_
    rw [hsp (fun s =>
        G (Fin.cons x₀ s)) (hbdd _ (hG.comp (continuous_const.finCons continuous_id)))]
    refine intervalIntegral.integral_congr fun y₀ _ => ?_
    rw [hsp (fun s =>
        G (Fin.cons x₀ (Fin.cons y₀ s))) (hbdd _ (hG.comp (continuous_const.finCons
        (continuous_const.finCons continuous_id))))]
    refine intervalIntegral.integral_congr fun x₁ _ => ?_
    rw [hsp (fun s =>
        G (Fin.cons x₀ (Fin.cons y₀ (Fin.cons x₁ s)))) (hbdd _ (hG.comp (continuous_const.finCons
        (continuous_const.finCons (continuous_const.finCons continuous_id)))))]
    refine intervalIntegral.integral_congr fun y₁ _ => ?_
    have hval : (Measure.pi fun _ : Fin 0 => μ1) Set.univ = 1 := by
      have hu : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ => Set.univ) := by ext; simp
      rw [hu, Measure.pi_pi]; simp
    have hset : ∀ x0 : Fin 0 → ℝ, ({x0} : Set (Fin 0 → ℝ)) = Set.univ :=
      fun x0 => Set.eq_univ_of_forall fun x => Subsingleton.elim x x0
    simp only [MeasureTheory.integral_fintype, Integrable.of_finite, Finset.univ_unique,
      Finset.sum_singleton, Measure.real, hset, hval, ENNReal.toReal_one, one_smul]
    exact congrArg _ (by ext a; fin_cases a <;> rfl)
  let F : (Fin 4 → ℝ) → ℝ := fun r => ∑ j : Fin 4, (-1 : ℝ) ^ (j : ℕ) * dgPart j r
  have hFc : Continuous F := continuous_finsetSum _ fun j _ => continuous_const.mul (hdg_cont j)
  have hF_eq : ∀ r, dη.toFun (tmk (r4ToComplexTwo r)) stdRealFrame = F r :=
    fun r => hd' (r4ToComplexTwo r) stdRealFrame
  have hF_per : ∀ (r : Fin 4 → ℝ) (n : Fin 4 → ℤ), F (r + fun a => (n a : ℝ)) = F r := by
    intro r n
    rw [← hF_eq, ← hF_eq, show r4ToComplexTwo (r + fun a => (n a : ℝ)) =
      r4ToComplexTwo r + latVec n from r4CLE.map_add r _, tmk_add_latVec]
  rw [integralForm4_torus _ F hFc hF_per hF_eq, hpi_eq F hFc]
  change ∫ r, (∑ j ∈ (Finset.univ : Finset (Fin 4)), (-1 : ℝ) ^ (j : ℕ) * dgPart j r)
    ∂(Measure.pi fun _ : Fin 4 => μ1) = 0
  rw [integral_finsetSum _ fun j _ => (hpi_int _ (hdg_cont j)).const_mul _]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [integral_const_mul]
  suffices hz : ∫ r, dgPart j r ∂(Measure.pi fun _ : Fin 4 => μ1) = 0 by rw [hz, mul_zero]
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin 4 => μ1) j
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) j
  rw [← hmp.symm.integral_comp e.symm.measurableEmbedding (dgPart j),
    integral_prod_symm (fun p =>
      dgPart j (e.symm p)) ((hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).2 (hpi_int _
      (hdg_cont j)))]
  refine (integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)).trans
    (integral_zero (Fin 3 → ℝ) ℝ)
  rw [← intervalIntegral.integral_of_le zero_le_one]
  have heq : (fun s : ℝ => dgPart j (e.symm (s, q))) =
      fun s : ℝ => dgPart j (Function.update (j.insertNth 0 q) j s) := by
    ext s; congr 1; ext b
    by_cases h : b = j
    · subst h; simp [e]
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq h
      simp [e]
  rw [heq]; exact hline_zero j (j.insertNth 0 q)

/- Section 3: Exterior algebra, unitary ONB, Hodge star, and Kähler identities on `ℂ²` -/

/-- Basic real `1`-form `dx_a` (`a : Fin 4`) on `ℂ²`. -/
private lemma upd1_0 {E : Type*} [DecidableEq (Fin 1)] (a x : E) : Function.update ![a] (0 : Fin 1)
    x = ![x] := by
  ext i : 1; rw [Subsingleton.elim i 0, Function.update_self]; rfl

private lemma upd2_0 {E : Type*} [DecidableEq (Fin 2)] (a b x : E) : Function.update ![a,
    b] (0 : Fin 2) x = ![x, b] := by
  ext i : 1; fin_cases i <;> simp [Function.update]

private lemma upd2_1 {E : Type*} [DecidableEq (Fin 2)] (a b x : E) : Function.update ![a,
    b] (1 : Fin 2) x = ![a, x] := by
  ext i : 1; fin_cases i <;> simp [Function.update]

private lemma alt1_smul (γ : ComplexTwo [⋀^Fin 1]→ₗ[ℝ] ℝ) (t : ℝ) (x : ComplexTwo) :
    γ ![t • x] = t * γ ![x] := by
  simpa [upd1_0] using γ.map_update_smul ![x] 0 t x

private lemma alt1_sum {E ι : Type*} [AddCommGroup E] [Module ℝ E] (γ : E [⋀^Fin 1]→ₗ[ℝ] ℝ) (S :
    Finset ι)
    (f : ι → E) : γ ![∑ i ∈ S, f i] = ∑ i ∈ S, γ ![f i] := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa [upd1_0] using γ.map_update_smul ![0] 0 (0 : ℝ) 0
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    simpa [upd1_0] using γ.map_update_add ![f i] 0 (f i) (∑ j ∈ S, f j)

private lemma alt2_smul_left {E : Type*} [AddCommGroup E] [Module ℝ E] (γ : E [⋀^Fin 2]→ₗ[ℝ] ℝ) (t :
    ℝ) (x y : E) :
    γ ![t • x, y] = t * γ ![x, y] := by
  simpa [upd2_0] using γ.map_update_smul ![x, y] 0 t x

private lemma alt2_smul_right {E : Type*} [AddCommGroup E] [Module ℝ E] (γ : E [⋀^Fin 2]→ₗ[ℝ] ℝ) (x
    : E) (t : ℝ) (y : E) :
    γ ![x, t • y] = t * γ ![x, y] := by
  simpa [upd2_1] using γ.map_update_smul ![x, y] 1 t y

private lemma alt2_add_left {E : Type*} [AddCommGroup E] [Module ℝ E] (γ : E [⋀^Fin 2]→ₗ[ℝ] ℝ) (x₁
    x₂ y : E) :
    γ ![x₁ + x₂, y] = γ ![x₁, y] + γ ![x₂, y] := by
  simpa [upd2_0] using γ.map_update_add ![x₁, y] 0 x₁ x₂

private lemma alt2_add_right {E : Type*} [AddCommGroup E] [Module ℝ E] (γ : E [⋀^Fin 2]→ₗ[ℝ] ℝ) (x
    y₁ y₂ : E) :
    γ ![x, y₁ + y₂] = γ ![x, y₁] + γ ![x, y₂] := by
  simpa [upd2_1] using γ.map_update_add ![x, y₁] 1 y₁ y₂

private lemma alt2_sum_left {E ι : Type*} [AddCommGroup E] [Module ℝ E] (γ : E [⋀^Fin 2]→ₗ[ℝ] ℝ) (S
    : Finset ι)
    (f : ι → E) (y : E) :
    γ ![∑ i ∈ S, f i, y] = ∑ i ∈ S, γ ![f i, y] := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa [upd2_0] using γ.map_update_smul ![0, y] 0 (0 : ℝ) 0
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]; exact alt2_add_left γ _ _ y

private lemma alt2_sum_right {E ι : Type*} [AddCommGroup E] [Module ℝ E] (γ : E [⋀^Fin 2]→ₗ[ℝ] ℝ) (x
    : E)
    (S : Finset ι) (f : ι → E) :
    γ ![x, ∑ i ∈ S, f i] = ∑ i ∈ S, γ ![x, f i] := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa [upd2_1] using γ.map_update_smul ![x, 0] 1 (0 : ℝ) 0
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]; exact alt2_add_right γ x _ _

private lemma alt2_neg_right (γ : ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ) (x y : ComplexTwo) :
    γ ![x, -y] = -γ ![x, y] := by
  have := alt2_smul_right γ x (-1 : ℝ) y; simpa using this

private noncomputable def basic1 (a : Fin 4) : ComplexTwo [⋀^Fin 1]→ₗ[ℝ] ℝ where
  toFun v := complexTwoToR4 (v 0) a
  map_update_add' m i x y := by
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi; simp only [Function.update_self]
    exact congrFun (r4CLE.symm.map_add x y) a
  map_update_smul' m i c x := by
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi; simp only [Function.update_self, smul_eq_mul]
    exact congrFun (r4CLE.symm.map_smul c x) a
  map_eq_zero_of_eq' _ i j _ hij := absurd (Subsingleton.elim i j) hij

/-- Basic real `2`-form `dx_a ∧ dx_b` on `ℂ²`. -/
private lemma basic1_apply (a : Fin 4) (v : ComplexTwo) : basic1 a ![v] = complexTwoToR4 v a := rfl

private noncomputable def basic2 (a b : Fin 4) : ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ where
  toFun v :=
    complexTwoToR4 (v 0) a * complexTwoToR4 (v 1) b -
      complexTwoToR4 (v 0) b * complexTwoToR4 (v 1) a
  map_update_add' m i x y := by
    have hadd : ∀ z w c, complexTwoToR4 (z + w) c = complexTwoToR4 z c + complexTwoToR4 w c :=
      fun z w c => congrFun (r4CLE.symm.map_add z w) c
    fin_cases i <;> simp [hadd] <;> ring
  map_update_smul' m i c x := by
    have hsm : ∀ (t : ℝ) z d, complexTwoToR4 (t • z) d = t * complexTwoToR4 z d :=
      fun t z d => congrFun (r4CLE.symm.map_smul t z) d
    fin_cases i <;> simp [hsm] <;> ring
  map_eq_zero_of_eq' v i j hv hij := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · dsimp at hv; rw [hv]; ring
    · dsimp at hv; rw [hv]; ring
    · exact absurd rfl hij

/-- Wedge product `α ∧ β` of two alternating forms as an `AlternatingMap`. -/
private noncomputable def wedgeMap {p q : ℕ}
    (α : ComplexTwo [⋀^Fin p]→ₗ[ℝ] ℝ) (β : ComplexTwo [⋀^Fin q]→ₗ[ℝ] ℝ) :
    ComplexTwo [⋀^Fin (p + q)]→ₗ[ℝ] ℝ where
  toFun := wedgeEval α β
  map_update_add' v i x y := by
    simp only [wedgeEval, ← mul_add]
    congr 1; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    obtain ⟨k, hk⟩ : ∃ k, σ k = i := σ.surjective i
    have hcases : (∃ i₁ : Fin p, k = Fin.castAdd q i₁) ∨ (∃ j₁ : Fin q, k = Fin.natAdd p j₁) :=
      Fin.addCases (motive := fun t => (∃ i₁, t = Fin.castAdd q i₁) ∨ (∃ j₁, t = Fin.natAdd p j₁))
        (fun i₁ => Or.inl ⟨i₁, rfl⟩) (fun j₁ => Or.inr ⟨j₁, rfl⟩) k
    rcases hcases with ⟨i₁, rfl⟩ | ⟨j₁, rfl⟩
    · have h1 : (fun i' => Function.update v i (x + y) (σ (Fin.castAdd q i'))) =
          Function.update (fun i' => v (σ (Fin.castAdd q i'))) i₁ (x + y) := by
        ext i'; by_cases h : i' = i₁
        · subst h; simp [hk]
        · have hne : σ (Fin.castAdd q i') ≠ i := fun he =>
            h (Fin.castAdd_injective p q (σ.injective (he.trans hk.symm)))
          simp [h, hne]
      have h1x : (fun i' => Function.update v i x (σ (Fin.castAdd q i'))) =
          Function.update (fun i' => v (σ (Fin.castAdd q i'))) i₁ x := by
        ext i'; by_cases h : i' = i₁
        · subst h; simp [hk]
        · have hne : σ (Fin.castAdd q i') ≠ i := fun he =>
            h (Fin.castAdd_injective p q (σ.injective (he.trans hk.symm)))
          simp [h, hne]
      have h1y : (fun i' => Function.update v i y (σ (Fin.castAdd q i'))) =
          Function.update (fun i' => v (σ (Fin.castAdd q i'))) i₁ y := by
        ext i'; by_cases h : i' = i₁
        · subst h; simp [hk]
        · have hne : σ (Fin.castAdd q i') ≠ i := fun he =>
            h (Fin.castAdd_injective p q (σ.injective (he.trans hk.symm)))
          simp [h, hne]
      have h2 : ∀ z, (fun j' => Function.update v i z (σ (Fin.natAdd p j'))) =
          fun j' => v (σ (Fin.natAdd p j')) := fun z => by
        ext j'
        have hne : σ (Fin.natAdd p j') ≠ i := fun he =>
          (fun (q p : ℕ) (a : Fin p) (b : Fin q) (h : Fin.castAdd q a = Fin.natAdd p b) =>
            by
              have := congrArg Fin.val h; simp at this; omega)
            q p i₁ j' (σ.injective (hk.trans he.symm))
        simp [hne]
      rw [h1, h1x, h1y, h2, h2, h2, α.map_update_add]; ring
    · have h2 : ∀ z, (fun j' => Function.update v i z (σ (Fin.natAdd p j'))) =
          Function.update (fun j' => v (σ (Fin.natAdd p j'))) j₁ z := fun z => by
        ext j'; by_cases h : j' = j₁
        · subst h; simp [hk]
        · have hne : σ (Fin.natAdd p j') ≠ i := fun he =>
            h (Fin.natAdd_injective q p (σ.injective (he.trans hk.symm)))
          simp [h, hne]
      have h1 : ∀ z, (fun i' => Function.update v i z (σ (Fin.castAdd q i'))) =
          fun i' => v (σ (Fin.castAdd q i')) := fun z => by
        ext i'
        have hne : σ (Fin.castAdd q i') ≠ i := fun he =>
          (fun (q p : ℕ) (a : Fin p) (b : Fin q) (h : Fin.castAdd q a = Fin.natAdd p b) =>
            by
              have := congrArg Fin.val h; simp at this; omega)
            q p i' j₁ (σ.injective (he.trans hk.symm))
        simp [hne]
      rw [h1, h1, h1, h2, h2, h2, β.map_update_add]; ring
  map_update_smul' v i c x := by
    simp only [wedgeEval, smul_eq_mul]; rw [← mul_assoc, mul_comm c, mul_assoc]
    congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    obtain ⟨k, hk⟩ : ∃ k, σ k = i := σ.surjective i
    have hcases : (∃ i₁ : Fin p, k = Fin.castAdd q i₁) ∨ (∃ j₁ : Fin q, k = Fin.natAdd p j₁) :=
      Fin.addCases (motive := fun t => (∃ i₁, t = Fin.castAdd q i₁) ∨ (∃ j₁, t = Fin.natAdd p j₁))
        (fun i₁ => Or.inl ⟨i₁, rfl⟩) (fun j₁ => Or.inr ⟨j₁, rfl⟩) k
    rcases hcases with ⟨i₁, rfl⟩ | ⟨j₁, rfl⟩
    · have h1 : ∀ z, (fun i' => Function.update v i z (σ (Fin.castAdd q i'))) =
          Function.update (fun i' => v (σ (Fin.castAdd q i'))) i₁ z := fun z => by
        ext i'; by_cases h : i' = i₁
        · subst h; simp [hk]
        · have hne : σ (Fin.castAdd q i') ≠ i := fun he =>
            h (Fin.castAdd_injective p q (σ.injective (he.trans hk.symm)))
          simp [h, hne]
      have h2 : ∀ z, (fun j' => Function.update v i z (σ (Fin.natAdd p j'))) =
          fun j' => v (σ (Fin.natAdd p j')) := fun z => by
        ext j'
        have hne : σ (Fin.natAdd p j') ≠ i := fun he =>
          (fun (q p : ℕ) (a : Fin p) (b : Fin q) (h : Fin.castAdd q a = Fin.natAdd p b) =>
            by
              have := congrArg Fin.val h; simp at this; omega)
            q p i₁ j' (σ.injective (hk.trans he.symm))
        simp [hne]
      rw [h1, h1, h2, h2, α.map_update_smul, smul_eq_mul]; ring
    · have h2 : ∀ z, (fun j' => Function.update v i z (σ (Fin.natAdd p j'))) =
          Function.update (fun j' => v (σ (Fin.natAdd p j'))) j₁ z := fun z => by
        ext j'; by_cases h : j' = j₁
        · subst h; simp [hk]
        · have hne : σ (Fin.natAdd p j') ≠ i := fun he =>
            h (Fin.natAdd_injective q p (σ.injective (he.trans hk.symm)))
          simp [h, hne]
      have h1 : ∀ z, (fun i' => Function.update v i z (σ (Fin.castAdd q i'))) =
          fun i' => v (σ (Fin.castAdd q i')) := fun z => by
        ext i'
        have hne : σ (Fin.castAdd q i') ≠ i := fun he =>
          (fun (q p : ℕ) (a : Fin p) (b : Fin q) (h : Fin.castAdd q a = Fin.natAdd p b) =>
            by
              have := congrArg Fin.val h; simp at this; omega)
            q p i' j₁ (σ.injective (he.trans hk.symm))
        simp [hne]
      rw [h1, h1, h2, h2, β.map_update_smul, smul_eq_mul]; ring
  map_eq_zero_of_eq' v i j hv hij := by
    simp only [wedgeEval, mul_eq_zero]; right
    let τ : Equiv.Perm (Fin (p + q)) := Equiv.swap i j
    have hsum : ∑ σ : Equiv.Perm (Fin (p + q)),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          α (fun i' => v (σ (Fin.castAdd q i'))) *
          β (fun j' => v (σ (Fin.natAdd p j'))) =
        ∑ σ : Equiv.Perm (Fin (p + q)),
          ((Equiv.Perm.sign (τ * σ) : ℤ) : ℝ) *
            α (fun i' => v ((τ * σ) (Fin.castAdd q i'))) *
            β (fun j' => v ((τ * σ) (Fin.natAdd p j'))) :=
      (Equiv.sum_comp (Equiv.mulLeft τ) _).symm
    have hvτ : ∀ k, v (τ k) = v k := fun k => by
      simp only [τ, Equiv.swap_apply_def]
      split_ifs with h1 h2
      · rw [h1, hv]
      · rw [h2, hv]
      · rfl
    have hsign : ∀ σ, ((Equiv.Perm.sign (τ * σ) : ℤ) : ℝ) = -((Equiv.Perm.sign σ : ℤ) : ℝ) := by
      intro σ; rw [map_mul, Equiv.Perm.sign_swap hij]; simp
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, hvτ, hsign, neg_mul,
      Finset.sum_neg_distrib] at hsum
    linarith

/-- Any two `4`-forms coinciding on a `Fin 4` basis of `ℂ²` are equal everywhere. -/
private lemma alt4_eq_of_basis (b : Module.Basis (Fin 4) ℝ ComplexTwo)
    {α β : ComplexTwo [⋀^Fin 4]→ₗ[ℝ] ℝ} (h : α b = β b) (v : Fin 4 → ComplexTwo) :
    α v = β v := by
  have hexp : ∀ γ : ComplexTwo [⋀^Fin 4]→ₗ[ℝ] ℝ,
      γ v = (∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ i : Fin 4, b.repr (v i) (σ i)) * γ b := fun γ => by
    have hv : v = fun i => ∑ a : Fin 4, b.repr (v i) a • b a :=
      funext fun i => (b.sum_repr (v i)).symm
    have hms := γ.toMultilinearMap.map_sum_finset (fun i (a : Fin 4) =>
        b.repr (v i) a • b a) (fun _ => Finset.univ)
    change γ.toMultilinearMap v = _; conv_lhs => rw [hv]
    rw [hms, show (Fintype.piFinset fun _ : Fin 4 => (Finset.univ : Finset (Fin 4))) =
        Finset.univ by ext; simp]
    have hterm : ∀ f : Fin 4 → Fin 4,
        γ (fun i => b.repr (v i) (f i) • b (f i)) =
          (∏ i : Fin 4, b.repr (v i) (f i)) * γ (b ∘ f) := fun f => by
      simpa [Function.comp_def] using γ.toMultilinearMap.map_smul_univ (fun i =>
          b.repr (v i) (f i)) (b ∘ f)
    refine (Finset.sum_congr rfl fun f _ => hterm f).trans ?_
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun f : Fin 4 → Fin 4 =>
        Function.Bijective f))
      (fun f _ hnb => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnb
        have hni : ¬Function.Injective f := fun hi =>
          hnb ((Finite.injective_iff_bijective).1 hi)
        simp only [Function.Injective, not_forall] at hni
        obtain ⟨i, j, hij, hne⟩ := hni
        rw [γ.map_eq_zero_of_eq (b ∘ f) (by simp [hij]) hne, mul_zero])]
    rw [Finset.sum_mul]
    refine Finset.sum_bij (fun f hf => Equiv.ofBijective f (Finset.mem_filter.1 hf).2)
      (fun _ _ => Finset.mem_univ _)
      (fun f₁ _ f₂ _ heq => funext fun i => congrArg (fun σ : Equiv.Perm (Fin 4) => σ i) heq)
      (fun σ _ => ⟨σ, Finset.mem_filter.2 ⟨Finset.mem_univ _, σ.bijective⟩, by ext i; rfl⟩)
      (fun f hf => ?_)
    let σ := Equiv.ofBijective f (Finset.mem_filter.1 hf).2
    have hperm : γ (b ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℝ) * γ b := by
      have hp := γ.map_perm b σ; rw [Units.smul_def, zsmul_eq_mul] at hp; exact hp
    change (∏ i, b.repr (v i) (σ i)) * γ (b ∘ σ) = _
    rw [hperm]; ring
  rw [hexp α, hexp β, h]

/-- Any two `4`-forms on `ℂ²` coinciding on `stdRealFrame` are equal everywhere. -/
private lemma alt4_eq_of_stdRealFrame {α β : ComplexTwo [⋀^Fin 4]→ₗ[ℝ] ℝ}
    (h : α stdRealFrame = β stdRealFrame) (v : Fin 4 → ComplexTwo) : α v = β v := by
  let b : Module.Basis (Fin 4) ℝ ComplexTwo :=
    Module.Basis.ofEquivFun r4CLE.symm.toLinearEquiv
  have hb : (b : Fin 4 → ComplexTwo) = stdRealFrame := by
    ext a : 1; apply r4CLE.symm.injective; ext c
    have h1 : complexTwoToR4 (b a) c = if a = c then 1 else 0 := b.equivFun_self a c
    change complexTwoToR4 (b a) c = complexTwoToR4 (stdRealFrame a) c
    rw [h1, complexTwoToR4_stdRealFrame]
  exact alt4_eq_of_basis b (by rwa [hb]) v

private lemma sign_decomposeFin_symm' {n : ℕ} (p : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    ((Equiv.Perm.sign (Equiv.Perm.decomposeFin.symm (p, τ)) : ℤ) : ℝ) =
      (if p = 0 then 1 else -1) * ((Equiv.Perm.sign τ : ℤ) : ℝ) := by
  have hfac : Equiv.Perm.decomposeFin.symm (p, τ) =
      Equiv.swap 0 p * τ.viaFintypeEmbedding ⟨Fin.succ, Fin.succ_injective n⟩ := by
    ext i; refine Fin.cases ?_ (fun j => ?_) i
    · have h0 : (τ.viaFintypeEmbedding ⟨Fin.succ, Fin.succ_injective n⟩) 0 = 0 :=
        τ.viaFintypeEmbedding_apply_notMem_range (f := ⟨Fin.succ, Fin.succ_injective n⟩) (b :=
          0) (by rintro ⟨k, hk⟩; exact Fin.succ_ne_zero k hk)
      simp [h0]
    · have hj : (τ.viaFintypeEmbedding ⟨Fin.succ, Fin.succ_injective n⟩) j.succ = (τ j).succ :=
        Equiv.Perm.viaFintypeEmbedding_apply_image τ ⟨Fin.succ, Fin.succ_injective n⟩ j
      simp [hj]
  rw [hfac, map_mul, Units.val_mul, Int.cast_mul,
    Equiv.Perm.viaFintypeEmbedding_sign τ ⟨Fin.succ, Fin.succ_injective n⟩]
  by_cases hp : p = 0
  · subst hp; simp
  · rw [if_neg hp, Equiv.Perm.sign_swap (Ne.symm hp)]; push_cast; ring

private lemma sum_perm3 (F : Equiv.Perm (Fin 3) → ℝ) :
    ∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : ℝ) * F σ =
      ∑ p0 : Fin 3, ∑ p1 : Fin 2,
        (if p0 = 0 then (1 : ℝ) else -1) * (if p1 = 0 then (1 : ℝ) else -1) *
          F (Equiv.Perm.decomposeFin.symm (p0,
            Equiv.Perm.decomposeFin.symm (p1, Equiv.refl (Fin 1)))) := by
  have hs : ∀ {n : ℕ} (H : Equiv.Perm (Fin (n + 1)) → ℝ),
      ∑ σ : Equiv.Perm (Fin (n + 1)), H σ =
        ∑ p : Fin (n + 1), ∑ τ : Equiv.Perm (Fin n),
          H (Equiv.Perm.decomposeFin.symm (p, τ)) := fun H => by
    rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm H, Fintype.sum_prod_type]
  have hsg : ∀ {n : ℕ} (p : Fin (n + 1)) (τ : Equiv.Perm (Fin n)),
      ((Equiv.Perm.sign (Equiv.Perm.decomposeFin.symm (p, τ)) : ℤ) : ℝ) =
        (if p = 0 then 1 else -1) * ((Equiv.Perm.sign τ : ℤ) : ℝ) := fun p τ => by
    exact sign_decomposeFin_symm' p τ
  rw [hs]; refine Finset.sum_congr rfl fun p0 _ => ?_
  rw [hs]; refine Finset.sum_congr rfl fun p1 _ => ?_
  rw [Fintype.sum_unique]
  have h1 : (default : Equiv.Perm (Fin 1)) = Equiv.refl (Fin 1) := Subsingleton.elim _ _
  rw [h1, hsg, hsg]; simp

private lemma sum_perm4 (F : Equiv.Perm (Fin 4) → ℝ) :
    ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℝ) * F σ =
      ∑ p0 : Fin 4, ∑ p1 : Fin 3, ∑ p2 : Fin 2,
        (if p0 = 0 then (1 : ℝ) else -1) * (if p1 = 0 then (1 : ℝ) else -1) *
          (if p2 = 0 then (1 : ℝ) else -1) *
          F (Equiv.Perm.decomposeFin.symm (p0,
            Equiv.Perm.decomposeFin.symm (p1,
              Equiv.Perm.decomposeFin.symm (p2, Equiv.refl (Fin 1))))) := by
  have hs : ∀ {n : ℕ} (H : Equiv.Perm (Fin (n + 1)) → ℝ),
      ∑ σ : Equiv.Perm (Fin (n + 1)), H σ =
        ∑ p : Fin (n + 1), ∑ τ : Equiv.Perm (Fin n),
          H (Equiv.Perm.decomposeFin.symm (p, τ)) := fun H => by
    rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm H, Fintype.sum_prod_type]
  rw [hs]; refine Finset.sum_congr rfl fun p0 _ => ?_
  have hsg : ∀ τ : Equiv.Perm (Fin 3),
      ((Equiv.Perm.sign (Equiv.Perm.decomposeFin.symm (p0, τ)) : ℤ) : ℝ) =
        (if p0 = 0 then 1 else -1) * ((Equiv.Perm.sign τ : ℤ) : ℝ) := fun τ => by
    exact sign_decomposeFin_symm' p0 τ
  simp_rw [hsg, mul_assoc, ← Finset.mul_sum,
    sum_perm3 (fun τ => F (Equiv.Perm.decomposeFin.symm (p0, τ))), Finset.mul_sum]
  refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ => by ring

/-- Explicit 6-term Pfaffian formula for `(α ∧ β)(e₀, e₁, e₂, e₃)` of two `2`-forms. -/
private lemma dec4_0 (p : Fin 4) (τ : Equiv.Perm (Fin 3)) :
    Equiv.Perm.decomposeFin.symm (p, τ) 0 = p := Equiv.Perm.decomposeFin_symm_apply_zero p τ
private lemma dec4_1 (p : Fin 4) (τ : Equiv.Perm (Fin 3)) :
    Equiv.Perm.decomposeFin.symm (p, τ) 1 = Equiv.swap 0 p (τ 0).succ :=
  Equiv.Perm.decomposeFin_symm_apply_succ τ p 0
private lemma dec4_2 (p : Fin 4) (τ : Equiv.Perm (Fin 3)) :
    Equiv.Perm.decomposeFin.symm (p, τ) 2 = Equiv.swap 0 p (τ 1).succ :=
  Equiv.Perm.decomposeFin_symm_apply_succ τ p 1
private lemma dec4_3 (p : Fin 4) (τ : Equiv.Perm (Fin 3)) :
    Equiv.Perm.decomposeFin.symm (p, τ) 3 = Equiv.swap 0 p (τ 2).succ :=
  Equiv.Perm.decomposeFin_symm_apply_succ τ p 2
private lemma dec3_0 (p : Fin 3) (τ : Equiv.Perm (Fin 2)) :
    Equiv.Perm.decomposeFin.symm (p, τ) 0 = p := Equiv.Perm.decomposeFin_symm_apply_zero p τ
private lemma dec3_1 (p : Fin 3) (τ : Equiv.Perm (Fin 2)) :
    Equiv.Perm.decomposeFin.symm (p, τ) 1 = Equiv.swap 0 p (τ 0).succ :=
  Equiv.Perm.decomposeFin_symm_apply_succ τ p 0
private lemma dec3_2 (p : Fin 3) (τ : Equiv.Perm (Fin 2)) :
    Equiv.Perm.decomposeFin.symm (p, τ) 2 = Equiv.swap 0 p (τ 1).succ :=
  Equiv.Perm.decomposeFin_symm_apply_succ τ p 1
private lemma dec2_0 (p : Fin 2) (τ : Equiv.Perm (Fin 1)) :
    Equiv.Perm.decomposeFin.symm (p, τ) 0 = p := Equiv.Perm.decomposeFin_symm_apply_zero p τ
private lemma dec2_1 (p : Fin 2) (τ : Equiv.Perm (Fin 1)) :
    Equiv.Perm.decomposeFin.symm (p, τ) 1 = Equiv.swap 0 p (τ 0).succ :=
  Equiv.Perm.decomposeFin_symm_apply_succ τ p 0

private lemma wedgeEval_22_frame (α β : ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ) (w : Fin 4 → ComplexTwo) :
    wedgeEval α β w =
      α ![w 0, w 1] * β ![w 2, w 3] - α ![w 0, w 2] * β ![w 1, w 3] +
      α ![w 0, w 3] * β ![w 1, w 2] + α ![w 1, w 2] * β ![w 0, w 3] -
      α ![w 1, w 3] * β ![w 0, w 2] + α ![w 2, w 3] * β ![w 0, w 1] := by
  have hsk : ∀ (γ : ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ) (a b : Fin 4), b < a →
      γ ![w a, w b] = -γ ![w b, w a] := fun γ a b _ => by
    have := γ.map_swap ![w b, w a] (show (0 : Fin 2) ≠ 1 by omega)
    convert this using 2; ext i; fin_cases i <;> rfl
  unfold wedgeEval; simp_rw [mul_assoc]; rw [sum_perm4]
  have hfac : ((Nat.factorial 2 * Nat.factorial 2 : ℕ) : ℝ) = 4 := by norm_num
  have hpL : ∀ σ : Equiv.Perm (Fin 4),
      α (fun i => w (σ (Fin.castAdd 2 i))) = α ![w (σ 0), w (σ 1)] := fun σ => by
    congr 1; ext i; fin_cases i <;> rfl
  have hpR : ∀ σ : Equiv.Perm (Fin 4),
      β (fun i => w (σ (Fin.natAdd 2 i))) = β ![w (σ 2), w (σ 3)] := fun σ => by
    congr 1; ext i; fin_cases i <;> rfl
  simp_rw [hpL, hpR, hfac, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two]
  simp only [Fin.isValue, dec4_0, dec4_1, dec4_2, dec4_3, dec3_0, dec3_1, dec3_2, dec2_0, dec2_1,
    Equiv.refl_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show (2 : Fin 3).succ = (3 : Fin 4) from rfl,
    Equiv.swap_apply_def, Fin.reduceEq, ite_true, ite_false]
  simp only [Fin.isValue,
    hsk α 1 0 (by omega), hsk α 2 0 (by omega), hsk α 3 0 (by omega),
    hsk α 2 1 (by omega), hsk α 3 1 (by omega), hsk α 3 2 (by omega),
    hsk β 1 0 (by omega), hsk β 2 0 (by omega), hsk β 3 0 (by omega),
    hsk β 2 1 (by omega), hsk β 3 1 (by omega), hsk β 3 2 (by omega)]
  ring

private lemma wedgeEval_12 (γ : ComplexTwo [⋀^Fin 1]→ₗ[ℝ] ℝ) (η : ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ)
    (w : Fin 3 → ComplexTwo) :
    wedgeEval γ η w =
      γ ![w 0] * η ![w 1, w 2] - γ ![w 1] * η ![w 0, w 2] + γ ![w 2] * η ![w 0, w 1] := by
  have hsk : ∀ a b : Fin 3, b < a → η ![w a, w b] = -η ![w b, w a] := fun a b _ => by
    have := η.map_swap ![w b, w a] (show (0 : Fin 2) ≠ 1 by omega)
    convert this using 2; ext i; fin_cases i <;> rfl
  unfold wedgeEval; simp_rw [mul_assoc]; rw [sum_perm3]
  have hfac : ((Nat.factorial 1 * Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num
  have h1p : ∀ σ : Equiv.Perm (Fin 3),
      γ (fun i => w (σ (Fin.castAdd 2 i))) = γ ![w (σ 0)] := fun σ => by
    congr 1; ext i; rw [Subsingleton.elim i 0]; rfl
  have h2p : ∀ σ : Equiv.Perm (Fin 3),
      η (fun i => w (σ (Fin.natAdd 1 i))) = η ![w (σ 1), w (σ 2)] := fun σ => by
    congr 1; ext i; fin_cases i <;> rfl
  simp_rw [h1p, h2p]
  rw [hfac]; simp_rw [Fin.sum_univ_three, Fin.sum_univ_two]
  simp only [Fin.isValue, dec3_0, dec3_1, dec3_2, dec2_0, dec2_1, Equiv.refl_apply,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Equiv.swap_apply_def, Fin.reduceEq, ite_true,
      ite_false]
  simp only [Fin.isValue, hsk 1 0 (by omega), hsk 2 0 (by omega), hsk 2 1 (by omega)]
  ring

/-- Real `(1, 1)`-form on `ℂ²` from real Hermitian matrix entries `[[a, br + i bi], [br - i bi,
  d]]`. -/
private lemma basic2_apply (a b : Fin 4) (v w : ComplexTwo) :
    basic2 a b ![v, w] =
      complexTwoToR4 v a * complexTwoToR4 w b - complexTwoToR4 v b * complexTwoToR4 w a := by
  rfl

private noncomputable def hermForm (a br bi d : ℝ) : ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ :=
  a • basic2 0 1 + d • basic2 2 3 + br • (basic2 0 3 + basic2 2 1) -
    bi • (basic2 0 2 + basic2 1 3)

private lemma complexTwoToR4_I_smul (v : ComplexTwo) :
    complexTwoToR4 (Complex.I • v) 0 = -complexTwoToR4 v 1 ∧
    complexTwoToR4 (Complex.I • v) 1 = complexTwoToR4 v 0 ∧
    complexTwoToR4 (Complex.I • v) 2 = -complexTwoToR4 v 3 ∧
    complexTwoToR4 (Complex.I • v) 3 = complexTwoToR4 v 2 := by
  simp [complexTwoToR4]

private lemma hermForm_is11 (a br bi d : ℝ) (v w : ComplexTwo) :
    hermForm a br bi d ![Complex.I • v, Complex.I • w] = hermForm a br bi d ![v, w] := by
  obtain ⟨hv0, hv1, hv2, hv3⟩ := complexTwoToR4_I_smul v
  obtain ⟨hw0, hw1, hw2, hw3⟩ := complexTwoToR4_I_smul w
  simp only [hermForm, AlternatingMap.add_apply, AlternatingMap.sub_apply,
    AlternatingMap.smul_apply, smul_eq_mul, basic2_apply, hv0, hv1, hv2, hv3, hw0, hw1, hw2, hw3]
  ring

/-- Every `J`-invariant `2`-form on `ℂ²` equals `hermForm a br bi d` for explicit coefficients. -/
private lemma eq_hermForm_of_is11 (α : ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ)
    (h11 : ∀ v w : ComplexTwo, α ![Complex.I • v, Complex.I • w] = α ![v, w]) :
    α = hermForm (α ![stdRealFrame 0, stdRealFrame 1])
      (α ![stdRealFrame 0, stdRealFrame 3])
      (-α ![stdRealFrame 0, stdRealFrame 2])
      (α ![stdRealFrame 2, stdRealFrame 3]) := by
  have hI0 : Complex.I • stdRealFrame 0 = stdRealFrame 1 := by
    ext j; fin_cases j <;> simp [stdRealFrame]
  have hI1 : Complex.I • stdRealFrame 1 = -stdRealFrame 0 := by
    ext j; fin_cases j <;> simp [stdRealFrame]
  have hI2 : Complex.I • stdRealFrame 2 = stdRealFrame 3 := by
    ext j; fin_cases j <;> simp [stdRealFrame]
  have hI3 : Complex.I • stdRealFrame 3 = -stdRealFrame 2 := by
    ext j; fin_cases j <;> simp [stdRealFrame]
  have h13 : α ![stdRealFrame 1, stdRealFrame 3] = α ![stdRealFrame 0, stdRealFrame 2] := by
    rw [← hI0, ← hI2, h11]
  have h21 : α ![stdRealFrame 2, stdRealFrame 1] = α ![stdRealFrame 0, stdRealFrame 3] := by
    have := h11 (stdRealFrame 0) (stdRealFrame 3)
    rw [hI0, hI3] at this
    have hneg : α ![stdRealFrame 1, -stdRealFrame 2] = -α ![stdRealFrame 1, stdRealFrame 2] := by
      have h := α.map_update_smul ![stdRealFrame 1, stdRealFrame 2] 1 (-1 : ℝ) (stdRealFrame 2)
      simp only [upd2_1, neg_smul, one_smul, smul_eq_mul, neg_one_mul] at h; exact h
    have hsw : α ![stdRealFrame 2, stdRealFrame 1] = -α ![stdRealFrame 1, stdRealFrame 2] := by
      have := α.map_swap ![stdRealFrame 1, stdRealFrame 2] (show (0 : Fin 2) ≠ 1 by omega)
      convert this using 2; ext i; fin_cases i <;> rfl
    linarith
  have hskew : ∀ (γ : ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ) (a b : Fin 4),
      γ ![stdRealFrame b, stdRealFrame a] = -γ ![stdRealFrame a, stdRealFrame b] := by
    intro γ a b
    have := γ.map_swap ![stdRealFrame a, stdRealFrame b] (show (0 : Fin 2) ≠ 1 by omega)
    convert this using 2; ext i; fin_cases i <;> rfl
  have hdiag : ∀ (γ : ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ) (a : Fin 4),
      γ ![stdRealFrame a, stdRealFrame a] = 0 := fun γ a =>
    γ.map_eq_zero_of_eq ![stdRealFrame a, stdRealFrame a] (i := 0) (j := 1) rfl (by omega)
  have hframe : ∀ a b : Fin 4, α ![stdRealFrame a, stdRealFrame b] =
      hermForm (α ![stdRealFrame 0, stdRealFrame 1]) (α ![stdRealFrame 0, stdRealFrame 3])
        (-α ![stdRealFrame 0, stdRealFrame 2]) (α ![stdRealFrame 2, stdRealFrame 3])
        ![stdRealFrame a, stdRealFrame b] := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp [hermForm, basic2_apply, complexTwoToR4_stdRealFrame, hdiag, h13, h21]
    all_goals
      linarith [hskew α 0 1, hskew α 0 2, hskew α 0 3, hskew α 1 2, hskew α 2 1,
        hskew α 1 3, hskew α 3 1, hskew α 2 3, h13, h21]
  ext v
  let β := hermForm (α ![stdRealFrame 0, stdRealFrame 1]) (α ![stdRealFrame 0, stdRealFrame 3])
    (-α ![stdRealFrame 0, stdRealFrame 2]) (α ![stdRealFrame 2, stdRealFrame 3])
  change α v = β v
  have hbilin : ∀ (γ : ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ),
      γ v = ∑ a : Fin 4, ∑ b : Fin 4,
        complexTwoToR4 (v 0) a * complexTwoToR4 (v 1) b * γ ![stdRealFrame a, stdRealFrame b] := by
    intro γ
    have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
    rw [hv]
    conv_lhs => rw [complexTwo_expand (v 0), complexTwo_expand (v 1)]
    let lγ := γ.toMultilinearMap
    have h1 := alt2_sum_left γ Finset.univ (fun a => complexTwoToR4 (v 0) a • stdRealFrame a) (∑ b,
        complexTwoToR4 (v 1) b • stdRealFrame b)
    rw [h1]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [alt2_smul_left, alt2_sum_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [alt2_smul_right]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  rw [hbilin α, hbilin β]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hframe a b]

/-- Model Kähler `2`-form `ω_c = hermForm (1 + c) c 0 (1 + c)` for `1 + 2 c > 0`. -/
private noncomputable def omegaPt (c : ℝ) : ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ :=
  hermForm (1 + c) c 0 (1 + c)

private lemma omegaPt_pos {c : ℝ} (hc : 0 < 1 + 2 * c) (v : ComplexTwo) (hv : v ≠ 0) :
    0 < omegaPt c ![v, Complex.I • v] := by
  obtain ⟨h0, h1, h2, h3⟩ := complexTwoToR4_I_smul v
  set r0 := complexTwoToR4 v 0
  set r1 := complexTwoToR4 v 1
  set r2 := complexTwoToR4 v 2
  set r3 := complexTwoToR4 v 3
  have hne : r0 ^ 2 + r1 ^ 2 + r2 ^ 2 + r3 ^ 2 ≠ 0 := by
    intro h0s
    apply hv; apply r4CLE.symm.injective; ext a
    rw [map_zero, Pi.zero_apply]
    fin_cases a
    · change r0 = 0; nlinarith [sq_nonneg r0, sq_nonneg r1, sq_nonneg r2, sq_nonneg r3]
    · change r1 = 0; nlinarith [sq_nonneg r0, sq_nonneg r1, sq_nonneg r2, sq_nonneg r3]
    · change r2 = 0; nlinarith [sq_nonneg r0, sq_nonneg r1, sq_nonneg r2, sq_nonneg r3]
    · change r3 = 0; nlinarith [sq_nonneg r0, sq_nonneg r1, sq_nonneg r2, sq_nonneg r3]
  have hval : omegaPt c ![v, Complex.I • v] =
      ((1 + 2 * c) * ((r0 + r2) ^ 2 + (r1 + r3) ^ 2) + ((r0 - r2) ^ 2 + (r1 - r3) ^ 2)) / 2 := by
    simp only [omegaPt, hermForm, AlternatingMap.add_apply, AlternatingMap.sub_apply,
        AlternatingMap.smul_apply, smul_eq_mul, basic2_apply, h0, h1, h2, h3]
    ring
  rw [hval]
  by_cases hsum : (r0 + r2) ^ 2 + (r1 + r3) ^ 2 = 0
  · have hd : 0 < (r0 - r2) ^ 2 + (r1 - r3) ^ 2 := by
      have : (r0 - r2) ^ 2 + (r1 - r3) ^ 2 = 2 * (r0 ^ 2 + r1 ^ 2 + r2 ^ 2 + r3 ^ 2) := by
        linarith
      have hpos : 0 < r0 ^ 2 + r1 ^ 2 + r2 ^ 2 + r3 ^ 2 :=
        lt_of_le_of_ne (by positivity) (Ne.symm hne)
      linarith
    rw [hsum]; linarith
  · have hp : 0 < (r0 + r2) ^ 2 + (r1 + r3) ^ 2 :=
      lt_of_le_of_ne (by positivity) (Ne.symm hsum)
    have hnn : 0 ≤ (r0 - r2) ^ 2 + (r1 - r3) ^ 2 := by positivity
    nlinarith

/-- Explicit unitary `g_{ω_c}`-orthonormal frame for `1 + 2 c > 0`. -/
private noncomputable def unitaryONB (c : ℝ) : Fin 4 → ComplexTwo
  | 0 => (1 / Real.sqrt (2 * (1 + 2 * c))) • (stdRealFrame 0 + stdRealFrame 2)
  | 1 => (1 / Real.sqrt (2 * (1 + 2 * c))) • (stdRealFrame 1 + stdRealFrame 3)
  | 2 => (1 / Real.sqrt 2) • (stdRealFrame 0 - stdRealFrame 2)
  | 3 => (1 / Real.sqrt 2) • (stdRealFrame 1 - stdRealFrame 3)

private lemma unitaryONB_orthonormal {c : ℝ} (hc : 0 < 1 + 2 * c) (a b : Fin 4) :
    omegaPt c ![unitaryONB c a, Complex.I • unitaryONB c b] = if a = b then 1 else 0 := by
  have hs1 : (Real.sqrt (2 * (1 + 2 * c)))⁻¹ ^ 2 = (2 * (1 + 2 * c))⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by linarith)]
  have hs2 : (Real.sqrt 2)⁻¹ ^ 2 = (2 : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt (by norm_num)]
  have hc0 : 1 + 2 * c ≠ 0 := ne_of_gt hc
  have heval : ∀ v w : ComplexTwo, omegaPt c ![v, Complex.I • w] =
      (1 + c) * ((v 0).re * (w 0).re + (v 0).im * (w 0).im +
                 (v 1).re * (w 1).re + (v 1).im * (w 1).im) +
      c * ((v 0).re * (w 1).re + (v 1).im * (w 0).im +
           (v 1).re * (w 0).re + (v 0).im * (w 1).im) := fun v w => by
    simp only [omegaPt, hermForm, AlternatingMap.add_apply, AlternatingMap.sub_apply,
      AlternatingMap.smul_apply, smul_eq_mul, basic2_apply, complexTwoToR4,
      Pi.smul_apply, Complex.I_mul_re, Complex.I_mul_im]; ring
  rw [heval]
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.isValue, unitaryONB, stdRealFrame,
      Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im,
      Complex.I_re, Complex.I_im, one_div]
  · simp only [ite_true]; calc _ = 2 * (1 + 2 * c) * (Real.sqrt (2 * (1 + 2 * c)))⁻¹ ^ 2 := by ring
      _ = 1 := by rw [hs1, mul_inv_cancel₀ (by positivity)]
  · rw [if_neg (by intro h; have := congrArg Fin.val h; norm_num at this)]; ring
  · rw [if_neg (by intro h; have := congrArg Fin.val h; norm_num at this)]; ring
  · rw [if_neg (by intro h; have := congrArg Fin.val h; norm_num at this)]; ring
  · rw [if_neg (by intro h; have := congrArg Fin.val h; norm_num at this)]; ring
  · simp only [ite_true]; calc _ = 2 * (1 + 2 * c) * (Real.sqrt (2 * (1 + 2 * c)))⁻¹ ^ 2 := by ring
      _ = 1 := by rw [hs1, mul_inv_cancel₀ (by positivity)]
  · rw [if_neg (by intro h; have := congrArg Fin.val h; norm_num at this)]; ring
  · rw [if_neg (by intro h; have := congrArg Fin.val h; norm_num at this)]; ring
  · rw [if_neg (by intro h; have := congrArg Fin.val h; norm_num at this)]; ring
  · rw [if_neg (by intro h; have := congrArg Fin.val h; norm_num at this)]; ring
  · simp only [ite_true]; calc _ = 2 * (Real.sqrt 2)⁻¹ ^ 2 := by ring
      _ = 1 := by rw [hs2]; norm_num
  · rw [if_neg (by intro h; have := congrArg Fin.val h; norm_num at this)]; ring
  · rw [if_neg (by intro h; have := congrArg Fin.val h; norm_num at this)]; ring
  · rw [if_neg (by intro h; have := congrArg Fin.val h; norm_num at this)]; ring
  · rw [if_neg (by intro h; have := congrArg Fin.val h; norm_num at this)]; ring
  · simp only [ite_true]; calc _ = 2 * (Real.sqrt 2)⁻¹ ^ 2 := by ring
      _ = 1 := by rw [hs2]; norm_num

/-- Explicit 4-term formula for `(α ∧ β)(e₀, e₁, e₂, e₃)` of a `1`-form `α` and a `3`-form `β`. -/
private lemma wedgeEval_13_frame (α : ComplexTwo [⋀^Fin 1]→ₗ[ℝ] ℝ)
    (β : ComplexTwo [⋀^Fin 3]→ₗ[ℝ] ℝ) (e : Fin 4 → ComplexTwo) :
    wedgeEval α β e =
      α ![e 0] * β ![e 1, e 2, e 3] - α ![e 1] * β ![e 0, e 2, e 3] +
      α ![e 2] * β ![e 0, e 1, e 3] - α ![e 3] * β ![e 0, e 1, e 2] := by
  have h1 : ∀ σ : Equiv.Perm (Fin 4),
      α (fun i => e (σ (Fin.castAdd 3 i))) = α ![e (σ 0)] := fun σ => by
    congr 1; ext i; rw [Subsingleton.elim i 0]; rfl
  have h3 : ∀ σ : Equiv.Perm (Fin 4),
      β (fun i => e (σ (Fin.natAdd 1 i))) = β ![e (σ 1), e (σ 2), e (σ 3)] := fun σ => by
    congr 1; ext i; fin_cases i <;> rfl
  have h01 : ∀ a b d : Fin 4, b < a → β ![e a, e b, e d] = -β ![e b, e a, e d] := fun a b d _ => by
    have := β.map_swap ![e b, e a, e d] (show (0 : Fin 3) ≠ 1 by omega)
    convert this using 2; ext i; fin_cases i <;> rfl
  have h12 : ∀ a b d : Fin 4, d < b → β ![e a, e b, e d] = -β ![e a, e d, e b] := fun a b d _ => by
    have := β.map_swap ![e a, e d, e b] (show (1 : Fin 3) ≠ 2 by omega)
    convert this using 2; ext i; fin_cases i <;> rfl
  have hsort : ∀ a b d : Fin 4, a < b → b < d →
      β ![e a, e d, e b] = -β ![e a, e b, e d] ∧
      β ![e b, e a, e d] = -β ![e a, e b, e d] ∧
      β ![e b, e d, e a] = β ![e a, e b, e d] ∧
      β ![e d, e a, e b] = β ![e a, e b, e d] ∧
      β ![e d, e b, e a] = -β ![e a, e b, e d] := fun a b d hab hbd => by
    have had : a < d := hab.trans hbd
    exact ⟨h12 a d b hbd, h01 b a d hab,
      by rw [h12 b d a had, h01 b a d hab, neg_neg],
      by rw [h01 d a b had, h12 a d b hbd, neg_neg],
      by rw [h01 d b a hbd, h12 b d a had, h01 b a d hab, neg_neg]⟩
  unfold wedgeEval; simp_rw [mul_assoc]; rw [sum_perm4]
  have hfac : ((Nat.factorial 1 * Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num
  obtain ⟨s1, s2, s3, s4, s5⟩ := hsort 1 2 3 (by omega) (by omega)
  obtain ⟨t1, t2, t3, t4, t5⟩ := hsort 0 2 3 (by omega) (by omega)
  obtain ⟨u1, u2, u3, u4, u5⟩ := hsort 0 1 3 (by omega) (by omega)
  obtain ⟨w1, w2, w3, w4, w5⟩ := hsort 0 1 2 (by omega) (by omega)
  simp_rw [h1, h3, hfac, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two]
  simp only [Fin.isValue, dec4_0, dec4_1, dec4_2, dec4_3, dec3_0, dec3_1, dec3_2, dec2_0, dec2_1,
    Equiv.refl_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show (2 : Fin 3).succ = (3 : Fin 4) from rfl,
    Equiv.swap_apply_def, Fin.reduceEq, ite_true, ite_false]
  simp only [Fin.isValue,
    s1, s2, s3, s4, s5, t1, t2, t3, t4, t5, u1, u2, u3, u4, u5, w1, w2, w3, w4, w5]
  ring

/-- Orthonormal basis expansion and `IsCovectorInner` for `omegaPt c` (`k = 1, 2`). -/
private lemma isCovectorInner1_omegaPt {c : ℝ} (hc : 0 < 1 + 2 * c)
    (ω : SmoothForm Torus2 2) (x : Torus2) (hω : ω.toFun x = omegaPt c)
    (α β : ComplexTwo [⋀^Fin 1]→ₗ[ℝ] ℝ) :
    IsCovectorInner ω x α β
      (∑ a : Fin 4, α ![unitaryONB c a] * β ![unitaryONB c a]) := by
  have he₀ : IsMetricONB ω x (unitaryONB c) := fun a b => by
    simp only [kahlerMetric, hω]; exact unitaryONB_orthonormal hc a b
  have hg_symm : ∀ v w : ComplexTwo,
      kahlerMetric ω x v w = kahlerMetric ω x w v := fun v w => by
    simp only [kahlerMetric, hω]
    have h11 := hermForm_is11 (1 + c) c 0 (1 + c) w (Complex.I • v)
    rw [smul_smul, Complex.I_mul_I, neg_one_smul] at h11
    have hneg : omegaPt c ![Complex.I • w, -v] = -omegaPt c ![Complex.I • w, v] :=
        alt2_neg_right (omegaPt c) _ _
    have hsw : omegaPt c ![Complex.I • w, v] = -omegaPt c ![v, Complex.I • w] := by
      have := (omegaPt c).map_swap ![v, Complex.I • w] (show (0 : Fin 2) ≠ 1 by omega)
      convert this using 2; ext i; fin_cases i <;> rfl
    change omegaPt c ![v, Complex.I • w] = omegaPt c ![w, Complex.I • v]
    unfold omegaPt at hneg hsw ⊢; linarith
  have hg_add : ∀ u v w : ComplexTwo,
      kahlerMetric ω x (u + v) w = kahlerMetric ω x u w + kahlerMetric ω x v w := fun u v w => by
    exact alt2_add_left (ω.toFun x) u v (Complex.I • w)
  have hg_smul : ∀ (t : ℝ) u w,
      kahlerMetric ω x (t • u) w = t * kahlerMetric ω x u w := fun t u w => by
    exact alt2_smul_left (ω.toFun x) t u (Complex.I • w)
  have hg_sum : ∀ (f : Fin 4 → ComplexTwo) (w : ComplexTwo),
      kahlerMetric ω x (∑ i : Fin 4, f i) w = ∑ i : Fin 4, kahlerMetric ω x (f i) w := fun f w => by
    exact alt2_sum_left (ω.toFun x) Finset.univ f (Complex.I • w)
  have hexp : ∀ (e : Fin 4 → ComplexTwo), IsMetricONB ω x e →
      ∀ v : ComplexTwo, v = ∑ a : Fin 4, kahlerMetric ω x v (e a) • e a := by
    intro e he v
    have hli : LinearIndependent ℝ e := by
      rw [Fintype.linearIndependent_iff]; intro t ht a
      have h0 : ∑ b : Fin 4, kahlerMetric ω x (t b • e b) (e a) = 0 :=
        (hg_sum (fun b => t b • e b) (e a)).symm.trans
          ((congrArg (fun z => kahlerMetric ω x z (e a)) ht).trans (by
            have h := alt2_smul_left (ω.toFun x) (0 : ℝ) 0 (Complex.I • e a)
            rwa [zero_smul, zero_mul] at h))
      have h1 : ∑ b : Fin 4, kahlerMetric ω x (t b • e b) (e a) = t a := by
        have hs : ∀ b, kahlerMetric ω x (t b • e b) (e a) = if b = a then t b else 0 := fun b => by
          refine (hg_smul (t b) (e b) (e a)).trans ?_; rw [he]; split_ifs <;> ring
        simp [hs]
      exact h1.symm.trans h0
    have hfr : Module.finrank ℝ ComplexTwo = 4 :=
      (r4CLE.toLinearEquiv.finrank_eq).symm.trans (Module.finrank_fin_fun ℝ)
    let bas : Module.Basis (Fin 4) ℝ ComplexTwo := basisOfLinearIndependentOfCardEqFinrank hli
      (by simp [hfr])
    have hv_eq : ∑ b : Fin 4, (bas.repr v b) • e b = v := by
      simpa [bas] using bas.sum_repr v
    conv_lhs => rw [← hv_eq]
    refine Finset.sum_congr rfl fun a _ => congrArg (· • e a) ?_
    have h1 : kahlerMetric ω x v (e a) = ∑ b : Fin 4, kahlerMetric ω x (bas.repr v b • e b) (e a) :=
      (congrArg (fun z => kahlerMetric ω x z (e a)) hv_eq.symm).trans (hg_sum _ _)
    rw [h1]
    have hs : ∀ b, kahlerMetric ω x (bas.repr v b • e b) (e a) = if b =
        a then bas.repr v b else 0 :=
      fun b => (hg_smul (bas.repr v b) (e b) (e a)).trans (by rw [he]; split_ifs <;> ring)
    simp [hs]
  have hmap1 : ∀ (γ : ComplexTwo [⋀^Fin 1]→ₗ[ℝ] ℝ) (e : Fin 4 → ComplexTwo),
      IsMetricONB ω x e → ∀ v : ComplexTwo,
        γ ![v] = ∑ b : Fin 4, kahlerMetric ω x v (e b) * γ ![e b] := by
    intro γ e he v
    conv_lhs => rw [hexp e he v]
    have h1 := alt1_sum γ Finset.univ (fun b => kahlerMetric ω x v (e b) • e b)
    rw [h1]
    refine Finset.sum_congr rfl fun b _ => ?_
    simpa [upd1_0] using γ.map_update_smul ![e b] 0 (kahlerMetric ω x v (e b)) (e b)
  refine ⟨⟨unitaryONB c, he₀⟩, fun e he => ?_⟩
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_mul]
  have h1 : ∀ f : Fin 1 → ComplexTwo, α f = α ![f 0] ∧ β f = β ![f 0] := fun f => by
    have hf : f = ![f 0] := by ext i; rw [Subsingleton.elim i 0]; rfl
    exact ⟨congrArg α hf, congrArg β hf⟩
  have hlhs : ∑ idx : Fin 1 → Fin 4, α (e ∘ idx) * β (e ∘ idx) =
      ∑ a : Fin 4, α ![e a] * β ![e a] :=
    Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 4)) _ _ fun idx => by
      rw [(h1 _).1, (h1 _).2]; rfl
  refine hlhs.trans ?_
  let Q : Fin 4 → Fin 4 → ℝ := fun a b => kahlerMetric ω x (e a) (unitaryONB c b)
  have horth : ∀ b d : Fin 4, ∑ a : Fin 4, Q a b * Q a d = if b = d then 1 else 0 := by
    intro b d
    have := (hg_sum (fun a =>
        kahlerMetric ω x (unitaryONB c b) (e a) • e a) (unitaryONB c d)).symm.trans
      ((congrArg (fun z =>
        kahlerMetric ω x z (unitaryONB c d)) (hexp e he (unitaryONB c b)).symm).trans (he₀ b d))
    rw [← this]; refine Finset.sum_congr rfl fun a _ => ?_
    refine Eq.trans ?_ (hg_smul (kahlerMetric ω x (unitaryONB c b) (e a)) (e a) (unitaryONB c
        d)).symm
    simp only [Q, hg_symm (unitaryONB c b) (e a), hg_symm (e a) (unitaryONB c d)]
  have hsum1 : ∑ a : Fin 4, α ![e a] * β ![e a] =
      ∑ a : Fin 4, (∑ b : Fin 4, Q a b * α ![unitaryONB c b]) *
        (∑ d : Fin 4, Q a d * β ![unitaryONB c d]) :=
    Finset.sum_congr rfl fun a _ => by
      rw [hmap1 α (unitaryONB c) he₀ (e a), hmap1 β (unitaryONB c) he₀ (e a)]
  rw [hsum1]
  calc ∑ a : Fin 4, (∑ b : Fin 4, Q a b * α ![unitaryONB c b]) *
          (∑ d : Fin 4, Q a d * β ![unitaryONB c d])
      = ∑ b : Fin 4, ∑ d : Fin 4, (∑ a : Fin 4, Q a b * Q a d) *
          (α ![unitaryONB c b] * β ![unitaryONB c d]) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ => ?_
        exact Finset.sum_congr rfl fun a _ => by ring
    _ = ∑ b : Fin 4, α ![unitaryONB c b] * β ![unitaryONB c b] := by
        simp [horth]

private lemma isCovectorInner2_omegaPt {c : ℝ} (hc : 0 < 1 + 2 * c)
    (ω : SmoothForm Torus2 2) (x : Torus2) (hω : ω.toFun x = omegaPt c)
    (α β : ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ) :
    IsCovectorInner ω x α β
      ((1 / 2 : ℝ) * ∑ a : Fin 4, ∑ b : Fin 4,
        α ![unitaryONB c a, unitaryONB c b] * β ![unitaryONB c a, unitaryONB c b]) := by
  have he₀ : IsMetricONB ω x (unitaryONB c) := fun a b => by
    simp only [kahlerMetric, hω]; exact unitaryONB_orthonormal hc a b
  have hg_symm : ∀ v w : ComplexTwo,
      kahlerMetric ω x v w = kahlerMetric ω x w v := fun v w => by
    simp only [kahlerMetric, hω]
    have h11 := hermForm_is11 (1 + c) c 0 (1 + c) w (Complex.I • v)
    rw [smul_smul, Complex.I_mul_I, neg_one_smul] at h11
    have hneg : omegaPt c ![Complex.I • w, -v] = -omegaPt c ![Complex.I • w, v] :=
        alt2_neg_right (omegaPt c) _ _
    have hsw : omegaPt c ![Complex.I • w, v] = -omegaPt c ![v, Complex.I • w] := by
      have := (omegaPt c).map_swap ![v, Complex.I • w] (show (0 : Fin 2) ≠ 1 by omega)
      convert this using 2; ext i; fin_cases i <;> rfl
    change omegaPt c ![v, Complex.I • w] = omegaPt c ![w, Complex.I • v]
    unfold omegaPt at hneg hsw ⊢; linarith
  have hg_smul : ∀ (t : ℝ) u w,
      kahlerMetric ω x (t • u) w = t * kahlerMetric ω x u w := fun t u w => by
    exact alt2_smul_left (ω.toFun x) t u (Complex.I • w)
  have hg_sum : ∀ (f : Fin 4 → ComplexTwo) (w : ComplexTwo),
      kahlerMetric ω x (∑ i : Fin 4, f i) w = ∑ i : Fin 4, kahlerMetric ω x (f i) w := fun f w => by
    exact alt2_sum_left (ω.toFun x) Finset.univ f (Complex.I • w)
  have hexp : ∀ (e : Fin 4 → ComplexTwo), IsMetricONB ω x e →
      ∀ v : ComplexTwo, v = ∑ a : Fin 4, kahlerMetric ω x v (e a) • e a := by
    intro e he v
    have hli : LinearIndependent ℝ e := by
      rw [Fintype.linearIndependent_iff]; intro t ht a
      have h0 : ∑ b : Fin 4, kahlerMetric ω x (t b • e b) (e a) = 0 :=
        (hg_sum (fun b => t b • e b) (e a)).symm.trans
          ((congrArg (fun z => kahlerMetric ω x z (e a)) ht).trans (by
            have h := alt2_smul_left (ω.toFun x) (0 : ℝ) 0 (Complex.I • e a)
            rwa [zero_smul, zero_mul] at h))
      have h1 : ∑ b : Fin 4, kahlerMetric ω x (t b • e b) (e a) = t a := by
        have hs : ∀ b, kahlerMetric ω x (t b • e b) (e a) = if b = a then t b else 0 := fun b => by
          refine (hg_smul (t b) (e b) (e a)).trans ?_; rw [he]; split_ifs <;> ring
        simp [hs]
      exact h1.symm.trans h0
    have hfr : Module.finrank ℝ ComplexTwo = 4 :=
      (r4CLE.toLinearEquiv.finrank_eq).symm.trans (Module.finrank_fin_fun ℝ)
    let bas : Module.Basis (Fin 4) ℝ ComplexTwo :=
      basisOfLinearIndependentOfCardEqFinrank hli (by simp [hfr])
    have hv_eq : ∑ b : Fin 4, (bas.repr v b) • e b = v := by simpa [bas] using bas.sum_repr v
    conv_lhs => rw [← hv_eq]
    refine Finset.sum_congr rfl fun a _ => congrArg (· • e a) ?_
    have h1 : kahlerMetric ω x v (e a) = ∑ b : Fin 4, kahlerMetric ω x (bas.repr v b • e b) (e a) :=
      (congrArg (fun z => kahlerMetric ω x z (e a)) hv_eq.symm).trans (hg_sum _ _)
    rw [h1]
    have hs : ∀ b, kahlerMetric ω x (bas.repr v b • e b) (e a) = if b =
        a then bas.repr v b else 0 :=
      fun b => (hg_smul (bas.repr v b) (e b) (e a)).trans (by rw [he]; split_ifs <;> ring)
    simp [hs]
  refine ⟨⟨unitaryONB c, he₀⟩, fun e he => ?_⟩
  have hfac : ((Nat.factorial 2 : ℝ))⁻¹ = 1 / 2 := by norm_num
  rw [hfac]; congr 1
  have hlhs : ∑ idx : Fin 2 → Fin 4, α (e ∘ idx) * β (e ∘ idx) =
      ∑ a : Fin 4, ∑ b : Fin 4, α ![e a, e b] * β ![e a, e b] := by
    refine (Fintype.sum_equiv (piFinTwoEquiv fun _ => Fin 4)
      (fun idx : Fin 2 → Fin 4 => α (e ∘ idx) * β (e ∘ idx))
      (fun p : Fin 4 × Fin 4 => α ![e p.1, e p.2] * β ![e p.1, e p.2]) fun idx => ?_).trans
      (Fintype.sum_prod_type _)
    let e' : Fin 4 → ComplexTwo := e
    have hf : e' ∘ idx = ![e' (idx 0), e' (idx 1)] := by ext i; fin_cases i <;> rfl
    exact congrArg (fun z => α z * β z) hf
  refine hlhs.trans ?_
  let e' : Fin 4 → ComplexTwo := e
  change ∑ a : Fin 4, ∑ b : Fin 4, α ![e' a, e' b] * β ![e' a, e' b] = _
  let Q : Fin 4 → Fin 4 → ℝ := fun a p => kahlerMetric ω x (e' a) (unitaryONB c p)
  have horth : ∀ p q : Fin 4, ∑ a : Fin 4, Q a p * Q a q = if p = q then 1 else 0 := by
    intro p q
    have := (hg_sum (fun a =>
        kahlerMetric ω x (unitaryONB c p) (e' a) • e' a) (unitaryONB c q)).symm.trans
      ((congrArg (fun z =>
        kahlerMetric ω x z (unitaryONB c q)) (hexp e' he (unitaryONB c p)).symm).trans (he₀ p q))
    rw [← this]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Eq.trans ?_ (hg_smul (kahlerMetric ω x (unitaryONB c p) (e' a)) (e' a) (unitaryONB c
        q)).symm
    simp only [Q, hg_symm (unitaryONB c p) (e' a), hg_symm (e' a) (unitaryONB c q)]
  have hmap2 : ∀ (γ : ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ) (a b : Fin 4),
      γ ![e a, e b] = ∑ p : Fin 4, ∑ q : Fin 4,
        Q a p * Q b q * γ ![unitaryONB c p, unitaryONB c q] := by
    intro γ a b
    conv_lhs => rw [hexp (unitaryONB c) he₀ (e a), hexp (unitaryONB c) he₀ (e b)]
    have h1 := alt2_sum_left γ Finset.univ (fun p => Q a p • unitaryONB c p) (∑ q,
        Q b q • unitaryONB c q)
    rw [h1]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hs1 := γ.map_update_smul ![unitaryONB c p, ∑ q, Q b q • unitaryONB c q]
      0 (Q a p) (unitaryONB c p)
    simp only [upd2_0, smul_eq_mul] at hs1; rw [hs1]
    have h2 := alt2_sum_right γ (unitaryONB c p) Finset.univ (fun q => Q b q • unitaryONB c q)
    rw [h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hs2 := γ.map_update_smul ![unitaryONB c p, unitaryONB c q] 1 (Q b q) (unitaryONB c q)
    simp only [upd2_1, smul_eq_mul] at hs2
    rw [hs2]; ring
  have hstep1 : ∀ b : Fin 4,
      ∑ a : Fin 4, α ![e' a, e' b] * β ![e' a, e' b] =
        ∑ p : Fin 4, α ![unitaryONB c p, e' b] * β ![unitaryONB c p, e' b] := by
    intro b
    have h1L : ∀ (γ : ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ) (a : Fin 4),
        γ ![e' a, e' b] = ∑ p : Fin 4, Q a p * γ ![unitaryONB c p, e' b] := fun γ a => by
      conv_lhs => rw [hexp (unitaryONB c) he₀ (e' a)]
      rw [alt2_sum_left γ Finset.univ (fun p => Q a p • unitaryONB c p) (e' b)]
      exact Finset.sum_congr rfl fun p _ => alt2_smul_left γ (Q a p) (unitaryONB c p) (e' b)
    have hmul : ∀ a, α ![e' a, e' b] * β ![e' a, e' b] =
        ∑ p : Fin 4, ∑ p' : Fin 4, (Q a p * Q a p') *
          (α ![unitaryONB c p, e' b] * β ![unitaryONB c p', e' b]) := fun a => by
      rw [h1L α a, h1L β a, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p' _ => by ring
    simp_rw [hmul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    have hinner : ∀ p', ∑ a : Fin 4, (Q a p * Q a p') *
        (α ![unitaryONB c p, e' b] * β ![unitaryONB c p', e' b]) =
        (if p = p' then 1 else 0) * (α ![unitaryONB c p, e' b] * β ![unitaryONB c p', e' b]) :=
      fun p' => by rw [← Finset.sum_mul, horth p p']
    simp [hinner]
  have hstep2 : ∀ p : Fin 4,
      ∑ b : Fin 4, α ![unitaryONB c p, e' b] * β ![unitaryONB c p, e' b] =
        ∑ q : Fin 4, α ![unitaryONB c p, unitaryONB c q] *
          β ![unitaryONB c p, unitaryONB c q] := by
    intro p
    have h1R : ∀ (γ : ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ) (b : Fin 4),
        γ ![unitaryONB c p, e' b] = ∑ q : Fin 4, Q b q * γ ![unitaryONB c p, unitaryONB c q] :=
      fun γ b => by
      conv_lhs => rw [hexp (unitaryONB c) he₀ (e' b)]
      rw [alt2_sum_right γ (unitaryONB c p) Finset.univ (fun q => Q b q • unitaryONB c q)]
      exact Finset.sum_congr rfl fun q _ =>
        alt2_smul_right γ (unitaryONB c p) (Q b q) (unitaryONB c q)
    have hmul : ∀ b, α ![unitaryONB c p, e' b] * β ![unitaryONB c p, e' b] =
        ∑ q : Fin 4, ∑ q' : Fin 4, (Q b q * Q b q') *
          (α ![unitaryONB c p, unitaryONB c q] * β ![unitaryONB c p, unitaryONB c q']) :=
      fun b => by
      rw [h1R α b, h1R β b, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q' _ => by ring
    simp_rw [hmul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_comm]
    have hinner : ∀ q', ∑ b : Fin 4, (Q b q * Q b q') *
        (α ![unitaryONB c p, unitaryONB c q] * β ![unitaryONB c p, unitaryONB c q']) =
        (if q = q' then 1 else 0) *
          (α ![unitaryONB c p, unitaryONB c q] * β ![unitaryONB c p, unitaryONB c q']) :=
      fun q' => by rw [← Finset.sum_mul, horth q q']
    simp [hinner]
  rw [Finset.sum_comm]; simp_rw [hstep1]; rw [Finset.sum_comm]; simp_rw [hstep2]

private lemma alt4_eq_of_onb {c : ℝ} (hc : 0 < 1 + 2 * c)
    {α β : ComplexTwo [⋀^Fin 4]→ₗ[ℝ] ℝ}
    (h : α (unitaryONB c) = β (unitaryONB c)) (v : Fin 4 → ComplexTwo) : α v = β v := by
  have hli : LinearIndependent ℝ (unitaryONB c) := by
    rw [Fintype.linearIndependent_iff]; intro t ht a
    have h0 := congrArg (fun z => omegaPt c ![z, Complex.I • unitaryONB c a]) ht
    have hsum := alt2_sum_left (omegaPt c) Finset.univ (fun b =>
        t b • unitaryONB c b) (Complex.I • unitaryONB c a)
    have hz : omegaPt c ![0, Complex.I • unitaryONB c a] = 0 := by
      simpa [upd2_0] using (omegaPt c).map_update_smul ![0, Complex.I • unitaryONB c a] 0 (0 : ℝ) 0
    rw [hsum, hz] at h0
    have hsm : ∀ b, omegaPt c ![t b • unitaryONB c b, Complex.I • unitaryONB c a] =
        t b * (if b = a then 1 else 0) := fun b => by
      rw [← unitaryONB_orthonormal hc b a]
      simpa [upd2_0, upd2_1, upd1_0] using (omegaPt c).map_update_smul
        ![unitaryONB c b, Complex.I • unitaryONB c a] 0 (t b) (unitaryONB c b)
    simpa [hsm] using h0
  have hfr : Module.finrank ℝ ComplexTwo = 4 :=
    (r4CLE.toLinearEquiv.finrank_eq).symm.trans (Module.finrank_fin_fun ℝ)
  let bas : Module.Basis (Fin 4) ℝ ComplexTwo :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp [hfr])
  have hb : (bas : Fin 4 → ComplexTwo) = unitaryONB c := by simp [bas]
  exact alt4_eq_of_basis bas (by rwa [hb]) v

private lemma unitaryONB_I_smul (c : ℝ) :
    Complex.I • unitaryONB c 0 = unitaryONB c 1 ∧
    Complex.I • unitaryONB c 1 = -unitaryONB c 0 ∧
    Complex.I • unitaryONB c 2 = unitaryONB c 3 ∧
    Complex.I • unitaryONB c 3 = -unitaryONB c 2 := by
  have hcheck : ∀ z w : ComplexTwo, z 0 = w 0 → z 1 = w 1 → z = w := fun z w h0 h1 => by
    ext j; fin_cases j; exact h0; exact h1
  refine ⟨hcheck _ _ ?_ ?_, hcheck _ _ ?_ ?_, hcheck _ _ ?_ ?_, hcheck _ _ ?_ ?_⟩ <;>
    (simp [unitaryONB, stdRealFrame, Complex.real_smul]; ring_nf; try (rw [Complex.I_sq]); ring)

private lemma omegaPt_on_unitaryONB {c : ℝ} (hc : 0 < 1 + 2 * c) :
    let e := unitaryONB c
    omegaPt c ![e 0, e 1] = 1 ∧ omegaPt c ![e 0, e 2] = 0 ∧ omegaPt c ![e 0, e 3] = 0 ∧
    omegaPt c ![e 1, e 2] = 0 ∧ omegaPt c ![e 1, e 3] = 0 ∧ omegaPt c ![e 2, e 3] = 1 := by
  have hI0 : Complex.I • unitaryONB c 0 = unitaryONB c 1 := by
    exact (unitaryONB_I_smul c).1
  have hI1 : Complex.I • unitaryONB c 1 = -unitaryONB c 0 := by
    exact (unitaryONB_I_smul c).2.1
  have hI2 : Complex.I • unitaryONB c 2 = unitaryONB c 3 := by
    exact (unitaryONB_I_smul c).2.2.1
  have hI3 : Complex.I • unitaryONB c 3 = -unitaryONB c 2 := by
    exact (unitaryONB_I_smul c).2.2.2
  have ho := unitaryONB_orthonormal hc
  have hneg : ∀ x y, omegaPt c ![x, -y] = -omegaPt c ![x, y] := fun x y => by
    simpa [upd2_1] using (omegaPt c).map_update_smul ![x, y] 1 (-1 : ℝ) y
  refine ⟨by simpa [hI0] using ho 0 0,
    by have := ho 0 3; rw [hI3, hneg] at this; simpa using this,
    by simpa [hI2] using ho 0 2,
    by have := ho 1 3; rw [hI3, hneg] at this; simpa using this,
    by simpa [hI2] using ho 1 2,
    by simpa [hI2] using ho 2 2⟩

private lemma hodgeStar2_pointwise_of_is11 {c : ℝ} (hc : 0 < 1 + 2 * c)
    (ω : SmoothForm Torus2 2) (x : Torus2) (hω : ω.toFun x = omegaPt c)
    (β : ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ)
    (h11 : ∀ v w : ComplexTwo, β ![Complex.I • v, Complex.I • w] = β ![v, w])
    (t : ℝ)
    (ht : wedgeEval β (omegaPt c) stdRealFrame =
      t * wedgeEval (omegaPt c) (omegaPt c) stdRealFrame)
    (α : ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ) (s : ℝ)
    (hs : IsCovectorInner ω x α β s) (v : Fin 4 → ComplexTwo) :
    wedgeEval α (-β + (2 * t) • omegaPt c) v = s * kahlerVolume ω x v := by
  have hs_eq : s = (1 / 2 : ℝ) * ∑ a : Fin 4, ∑ b : Fin 4,
      α ![unitaryONB c a, unitaryONB c b] * β ![unitaryONB c a, unitaryONB c b] := by
    have h1 := hs.2 (unitaryONB c) fun a b => by
      simp only [kahlerMetric, hω]; exact unitaryONB_orthonormal hc a b
    have h2 := (isCovectorInner2_omegaPt hc ω x hω α β).2 (unitaryONB c) fun a b => by
      simp only [kahlerMetric, hω]; exact unitaryONB_orthonormal hc a b
    exact h1.symm.trans h2
  rw [hs_eq]
  simp only [kahlerVolume, hω]
  let lhs4 : ComplexTwo [⋀^Fin 4]→ₗ[ℝ] ℝ := wedgeMap α (-β + (2 * t) • omegaPt c)
  let rhs4 : ComplexTwo [⋀^Fin 4]→ₗ[ℝ] ℝ :=
    (((1 / 2 : ℝ) * ∑ a : Fin 4, ∑ b : Fin 4,
      α ![unitaryONB c a, unitaryONB c b] * β ![unitaryONB c a, unitaryONB c b]) * (1 / 2)) •
      wedgeMap (omegaPt c) (omegaPt c)
  suffices h : lhs4 (unitaryONB c) = rhs4 (unitaryONB c) by
    let v' : Fin 4 → ComplexTwo := v
    have hv : lhs4 v' = rhs4 v' := alt4_eq_of_onb hc h v'
    change lhs4 v' = _
    rw [hv]
    change _ * wedgeEval (omegaPt c) (omegaPt c) v' = _ * ((1 / 2) *
        wedgeEval (omegaPt c) (omegaPt c) v')
    ring
  let e := unitaryONB c
  obtain ⟨hw01, hw02, hw03, hw12, hw13, hw23⟩ := omegaPt_on_unitaryONB hc
  have hvol_e : wedgeEval (omegaPt c) (omegaPt c) e = 2 := by
    refine (wedgeEval_22_frame (omegaPt c) (omegaPt c) e).trans ?_
    simp [e, hw01, hw02, hw03, hw12, hw13, hw23]; norm_num
  have ht_e : wedgeEval β (omegaPt c) e = t * 2 := by
    have h4 : wedgeMap β (omegaPt c) e = (t • wedgeMap (omegaPt c) (omegaPt c)) e :=
      alt4_eq_of_stdRealFrame (by simpa [wedgeMap] using ht) e
    simpa [wedgeMap, hvol_e] using h4
  have hβ_tr : β ![e 0, e 1] + β ![e 2, e 3] = 2 * t := by
    rw [wedgeEval_22_frame] at ht_e
    simp only [e, hw01, hw02, hw03, hw12, hw13, hw23] at ht_e
    linarith
  have hI0 : Complex.I • unitaryONB c 0 = unitaryONB c 1 := (unitaryONB_I_smul c).1
  have hI2 : Complex.I • unitaryONB c 2 = unitaryONB c 3 := (unitaryONB_I_smul c).2.2.1
  have hI3 : Complex.I • unitaryONB c 3 = -unitaryONB c 2 := (unitaryONB_I_smul c).2.2.2
  have hβ13 : β ![e 1, e 3] = β ![e 0, e 2] := by dsimp only [e]; rw [← hI0, ← hI2, h11]
  have hβ12 : β ![e 1, e 2] = -β ![e 0, e 3] := by
    have := h11 (unitaryONB c 0) (unitaryONB c 3); rw [hI0, hI3] at this
    have hn : β ![e 1, -e 2] = -β ![e 1, e 2] := by
      simpa [upd2_1] using β.map_update_smul ![e 1, e 2] 1 (-1 : ℝ) (e 2)
    linarith
  have hsk : ∀ (γ : ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ) (a b : Fin 4),
      γ ![e b, e a] = -γ ![e a, e b] := fun γ a b => by
    have := γ.map_swap ![e a, e b] (show (0 : Fin 2) ≠ 1 by omega)
    convert this using 2; ext i; fin_cases i <;> rfl
  have hdg : ∀ (γ : ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ) (a : Fin 4), γ ![e a, e a] = 0 :=
    fun γ a => γ.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by omega)
  change wedgeEval α (-β + (2 * t) • omegaPt c) e =
    ((1 / 2) * ∑ a : Fin 4, ∑ b : Fin 4, α ![e a, e b] * β ![e a, e b]) * (1 / 2) *
      wedgeEval (omegaPt c) (omegaPt c) e
  rw [hvol_e, wedgeEval_22_frame]
  simp only [Fin.sum_univ_four, AlternatingMap.add_apply, AlternatingMap.neg_apply,
    AlternatingMap.smul_apply, smul_eq_mul, hdg,
    hsk α 0 1, hsk α 0 2, hsk α 0 3, hsk α 1 2, hsk α 1 3, hsk α 2 3,
    hsk β 0 1, hsk β 0 2, hsk β 0 3, hsk β 1 2, hsk β 1 3, hsk β 2 3,
    e, hw01, hw02, hw03, hw12, hw13, hw23, hβ13, hβ12]
  have ht' : t = (β ![e 0, e 1] + β ![e 2, e 3]) / 2 := by linarith
  rw [ht']; ring

/-- Complex-structure twist `(J* β)(v) = -β(i • v)` on `1`-forms (`d^c f = J*(d f)`). -/
private noncomputable def jTwist1 (β : ComplexTwo [⋀^Fin 1]→ₗ[ℝ] ℝ) : ComplexTwo [⋀^Fin 1]→ₗ[ℝ] ℝ
    where
  toFun v := -β ![Complex.I • v 0]
  map_update_add' v i x y := by
    have hi : i = 0 := Subsingleton.elim i 0; subst hi
    simp only [Function.update_self, smul_add]
    have := β.map_update_add ![Complex.I • x] 0 (Complex.I • x) (Complex.I • y)
    rw [upd1_0, upd1_0, upd1_0] at this; linarith
  map_update_smul' v i r x := by
    have hi : i = 0 := Subsingleton.elim i 0; subst hi
    simp only [Function.update_self, smul_eq_mul]
    have hcomm : Complex.I • (r • x) = r • (Complex.I • x) := by
      ext j; simp [Complex.real_smul]; ring
    rw [hcomm]
    have := β.map_update_smul ![Complex.I • x] 0 r (Complex.I • x)
    rw [upd1_0, upd1_0, smul_eq_mul] at this; linarith
  map_eq_zero_of_eq' _ i j _ hij := absurd (Subsingleton.elim i j) hij

private lemma jTwist1_apply (β : ComplexTwo [⋀^Fin 1]→ₗ[ℝ] ℝ) (v : ComplexTwo) :
    jTwist1 β ![v] = -β ![Complex.I • v] := rfl

/-- Kähler Hodge star on `1`-forms: `⋆_{ω_c} β = (J* β) ∧ ω_c`. -/
private lemma hodgeStar1_pointwise {c : ℝ} (hc : 0 < 1 + 2 * c)
    (ω : SmoothForm Torus2 2) (x : Torus2) (hω : ω.toFun x = omegaPt c)
    (β α : ComplexTwo [⋀^Fin 1]→ₗ[ℝ] ℝ) (s : ℝ)
    (hs : IsCovectorInner ω x α β s) (v : Fin 4 → ComplexTwo) :
    wedgeEval α (wedgeMap (jTwist1 β) (omegaPt c)) v = s * kahlerVolume ω x v := by
  let e := unitaryONB c
  have hs_eq : s = ∑ a : Fin 4, α ![e a] * β ![e a] := by
    have h1 := hs.2 e fun a b => by
      simp only [kahlerMetric, hω]; exact unitaryONB_orthonormal hc a b
    have h2 := (isCovectorInner1_omegaPt hc ω x hω α β).2 e fun a b => by
      simp only [kahlerMetric, hω]; exact unitaryONB_orthonormal hc a b
    exact h1.symm.trans h2
  rw [hs_eq]; simp only [kahlerVolume, hω]
  let lhs4 := wedgeMap α (wedgeMap (jTwist1 β) (omegaPt c))
  let rhs4 := ((∑ a : Fin 4, α ![e a] * β ![e a]) * (1 / 2)) • wedgeMap (omegaPt c) (omegaPt c)
  suffices h : lhs4 e = rhs4 e by
    let v' : Fin 4 → ComplexTwo := v
    have hv : lhs4 v' = rhs4 v' := alt4_eq_of_onb hc h v'
    change lhs4 v' = _
    rw [hv]
    change _ * wedgeEval (omegaPt c) (omegaPt c) v' = _ * ((1 / 2) *
        wedgeEval (omegaPt c) (omegaPt c) v')
    ring
  obtain ⟨hw01, hw02, hw03, hw12, hw13, hw23⟩ := omegaPt_on_unitaryONB hc
  have hvol_e : wedgeEval (omegaPt c) (omegaPt c) e = 2 := by
    refine (wedgeEval_22_frame (omegaPt c) (omegaPt c) e).trans ?_
    simp [e, hw01, hw02, hw03, hw12, hw13, hw23]; norm_num
  have hI0 : Complex.I • unitaryONB c 0 = unitaryONB c 1 := (unitaryONB_I_smul c).1
  have hI1 : Complex.I • unitaryONB c 1 = -unitaryONB c 0 := (unitaryONB_I_smul c).2.1
  have hI2 : Complex.I • unitaryONB c 2 = unitaryONB c 3 := (unitaryONB_I_smul c).2.2.1
  have hI3 : Complex.I • unitaryONB c 3 = -unitaryONB c 2 := (unitaryONB_I_smul c).2.2.2
  have h12 : ∀ (γ : ComplexTwo [⋀^Fin 1]→ₗ[ℝ] ℝ) (x₀ x₁ x₂ : ComplexTwo),
      wedgeMap γ (omegaPt c) ![x₀, x₁, x₂] =
        γ ![x₀] * omegaPt c ![x₁, x₂] - γ ![x₁] * omegaPt c ![x₀, x₂] +
        γ ![x₂] * omegaPt c ![x₀, x₁] :=
    fun γ x₀ x₁ x₂ => wedgeEval_12 γ (omegaPt c) ![x₀, x₁, x₂]
  have hβneg : ∀ y, β ![-y] = -β ![y] := fun y => by
    simpa [upd1_0] using β.map_update_smul ![y] 0 (-1 : ℝ) y
  change wedgeEval α (wedgeMap (jTwist1 β) (omegaPt c)) e =
    (∑ a : Fin 4, α ![e a] * β ![e a]) * (1 / 2) * wedgeEval (omegaPt c) (omegaPt c) e
  rw [hvol_e, wedgeEval_13_frame, h12, h12, h12, h12]
  dsimp only [e]
  simp only [Fin.sum_univ_four, jTwist1_apply, hI0, hI1, hI2, hI3, hβneg, hw01, hw02, hw03, hw12,
    hw13, hw23]
  ring

/- Section 5: Unified 1-parameter Kähler family `ω_ε`, potentials `t_ε`, and `OMA.disproof` -/

/-- Periodic coordinate sum `sCoord u = Re(u 0) + Re(u 1)`. -/
private def sCoord (u : ComplexTwo) : ℝ := (u 0).re + (u 1).re

/-- Smooth lattice-periodic function `sinS u = sin(2 π (Re(u 0) + Re(u 1)))`. -/
private noncomputable def sinS (u : ComplexTwo) : ℝ := Real.sin (2 * Real.pi * sCoord u)

/-- Smooth lattice-periodic function `cosS u = cos(2 π (Re(u 0) + Re(u 1)))`. -/
private noncomputable def cosS (u : ComplexTwo) : ℝ := Real.cos (2 * Real.pi * sCoord u)

/-- Second-derivative factor `gS u = -4 π² sin(2 π (Re(u 0) + Re(u 1)))`. -/
private noncomputable def gS (u : ComplexTwo) : ℝ := -(4 * Real.pi ^ 2) * sinS u

private lemma sinS_periodic : IsLatPeriodic sinS := fun u n => by
  have hs : sCoord (u + latVec n) = sCoord u + ((n 0 + n 2 : ℤ) : ℝ) := by
    simp [sCoord, latVec, r4ToComplexTwo]; ring
  simp only [sinS, hs]
  rw [show 2 * Real.pi * (sCoord u + ((n 0 + n 2 : ℤ) : ℝ)) =
    2 * Real.pi * sCoord u + (n 0 + n 2 : ℤ) * (2 * Real.pi) by ring]
  exact Real.sin_add_int_mul_two_pi _ (n 0 + n 2)

private lemma cosS_periodic : IsLatPeriodic cosS := fun u n => by
  have hs : sCoord (u + latVec n) = sCoord u + ((n 0 + n 2 : ℤ) : ℝ) := by
    simp [sCoord, latVec, r4ToComplexTwo]; ring
  simp only [cosS, hs]
  rw [show 2 * Real.pi * (sCoord u + ((n 0 + n 2 : ℤ) : ℝ)) =
    2 * Real.pi * sCoord u + (n 0 + n 2 : ℤ) * (2 * Real.pi) by ring]
  exact Real.cos_add_int_mul_two_pi _ (n 0 + n 2)

private lemma gS_periodic : IsLatPeriodic gS := fun u n => by
  simp only [gS, sinS_periodic u n]

private lemma contDiff_sCoord : ContDiff ℝ (⊤ : ℕ∞) sCoord := by
  have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun u : ComplexTwo => (u 0).re) :=
    Complex.reCLM.contDiff.comp (contDiff_apply ℝ ℂ 0)
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun u : ComplexTwo => (u 1).re) :=
    Complex.reCLM.contDiff.comp (contDiff_apply ℝ ℂ 1)
  exact h0.add h1

private lemma hasFDerivAt_sCoord (u : ComplexTwo) :
    HasFDerivAt sCoord
      ((Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) 0)) +
       (Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) 1))) u :=
  (Complex.reCLM.hasFDerivAt.comp u (hasFDerivAt_apply 0 u)).add
    (Complex.reCLM.hasFDerivAt.comp u (hasFDerivAt_apply 1 u))

private lemma contDiff_sinS : ContDiff ℝ (⊤ : ℕ∞) sinS :=
  Real.contDiff_sin.comp (contDiff_const.mul contDiff_sCoord)

private lemma contDiff_cosS : ContDiff ℝ (⊤ : ℕ∞) cosS :=
  Real.contDiff_cos.comp (contDiff_const.mul contDiff_sCoord)

private lemma contDiff_gS : ContDiff ℝ (⊤ : ℕ∞) gS :=
  contDiff_const.mul contDiff_sinS

private lemma fderiv_sinS (u v : ComplexTwo) :
    fderiv ℝ sinS u v = (2 * Real.pi * cosS u) * ((v 0).re + (v 1).re) := by
  have h1 := ((hasFDerivAt_sCoord u).const_mul (2 * Real.pi))
  have h2 : HasFDerivAt sinS _ u := (Real.hasDerivAt_sin (2 * Real.pi *
      sCoord u)).comp_hasFDerivAt u h1
  rw [h2.fderiv]; simp [cosS]; ring

private lemma fderiv_cosS (u v : ComplexTwo) :
    fderiv ℝ cosS u v = -(2 * Real.pi * sinS u) * ((v 0).re + (v 1).re) := by
  have h1 := ((hasFDerivAt_sCoord u).const_mul (2 * Real.pi))
  have h2 : HasFDerivAt cosS _ u := (Real.hasDerivAt_cos (2 * Real.pi *
      sCoord u)).comp_hasFDerivAt u h1
  rw [h2.fderiv]; simp [sinS]; ring

private lemma fderiv_gS (u v : ComplexTwo) :
    fderiv ℝ gS u v = -(8 * Real.pi ^ 3 * cosS u) * ((v 0).re + (v 1).re) := by
  have h1 := ((hasFDerivAt_sCoord u).const_mul (2 * Real.pi))
  have h2 : HasFDerivAt gS _ u :=
    ((Real.hasDerivAt_sin (2 * Real.pi * sCoord u)).comp_hasFDerivAt u h1).const_mul (-(4 *
      Real.pi ^ 2))
  rw [h2.fderiv]; simp [cosS]; ring

private lemma one_add_two_eps_gS_pos {ε : ℝ} (hε : 8 * Real.pi ^ 2 * |ε| < 1) (u : ComplexTwo) :
    0 < 1 + 2 * (ε * gS u) := by
  have hbd : |2 * (ε * gS u)| ≤ 8 * Real.pi ^ 2 * |ε| := by
    simp only [gS, abs_mul, abs_neg,
      abs_of_pos (show (0 : ℝ) < 2 by norm_num),
      abs_of_pos (show (0 : ℝ) < 4 * Real.pi ^ 2 by positivity)]
    have hsin : |sinS u| ≤ 1 := Real.abs_sin_le_one _
    have h1 : 8 * Real.pi ^ 2 * |ε| * |sinS u| ≤ 8 * Real.pi ^ 2 * |ε| * 1 :=
      mul_le_mul_of_nonneg_left hsin (by positivity)
    linarith
  linarith [(abs_le.1 hbd).1]

/-- The `1`-form `d^c(ε sinS) = 2 π ε cosS (dy₀ + dy₁)` satisfying `d(dcPotForm ε) =
  ε d d^c sinS`. -/
private noncomputable def dcPotForm (ε : ℝ) : SmoothForm Torus2 1 :=
  mkTorusForm (fun u => (2 * Real.pi * ε * cosS u) • (basic1 1 + basic1 3))
    (fun u n => by simp only [cosS_periodic u n])
    (fun v => ((contDiff_const.mul contDiff_cosS).mul contDiff_const))

/-- The exact `(1, 1)`-form `ε d d^c sinS = (ε gS) • hermForm 1 1 0 1`. -/
private noncomputable def ddcPotForm (ε : ℝ) : SmoothForm Torus2 2 :=
  mkTorusForm (fun u => (ε * gS u) • hermForm 1 1 0 1)
    (fun u n => by simp only [gS_periodic u n])
    (fun v => (contDiff_const.mul contDiff_gS).mul contDiff_const)

private lemma isExtDeriv_dcPotForm (ε : ℝ) : IsExtDeriv Torus2 (dcPotForm ε) (ddcPotForm ε) := by
  rw [isExtDeriv_torus_iff]; intro u v
  rw [Fin.sum_univ_two]; simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul,
      neg_one_mul]
  have hf : ∀ w : ComplexTwo,
      fderiv ℝ (fun u' => (2 * Real.pi * ε * cosS u') * ((w 0).im + (w 1).im)) u =
        ((w 0).im + (w 1).im) • ((2 * Real.pi * ε) • fderiv ℝ cosS u) := fun w => by
    have hc : HasFDerivAt cosS (fderiv ℝ cosS u) u :=
      (contDiff_cosS.differentiable (by norm_num)).differentiableAt.hasFDerivAt
    exact ((hc.const_mul (2 * Real.pi * ε)).mul_const ((w 0).im + (w 1).im)).fderiv
  have hrem0 : Fin.removeNth (0 : Fin 2) v 0 = v 1 := rfl
  have hrem1 : Fin.removeNth (1 : Fin 2) v 0 = v 0 := rfl
  change (ε * gS u) * (hermForm 1 1 0 1 v) =
    fderiv ℝ (fun u' => (2 * Real.pi * ε * cosS u') * ((v 1 0).im + (v 1 1).im)) u (v 0) +
      -(fderiv ℝ (fun u' => (2 * Real.pi * ε * cosS u') * ((v 0 0).im + (v 0 1).im)) u (v 1))
  rw [hf (v 1), hf (v 0)]
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  conv_lhs => rw [hv]
  simp only [smul_apply, smul_eq_mul, fderiv_cosS, gS, hermForm,
    AlternatingMap.add_apply, AlternatingMap.sub_apply, AlternatingMap.smul_apply,
    basic2_apply, complexTwoToR4]
  ring

/-- The 1-parameter Kähler form `ω_ε = ω_0 + ε d d^c sinS` on `Torus2`. -/
private noncomputable def omegaForm (ε : ℝ) : SmoothForm Torus2 2 :=
  mkTorusForm (fun u => omegaPt (ε * gS u))
    (fun u n => by simp only [gS_periodic u n])
    (fun v => by
      have heq : (fun u => omegaPt (ε * gS u) v) =
          fun u => hermForm 1 0 0 1 v + (ε * gS u) * hermForm 1 1 0 1 v := by
        ext u; simp only [omegaPt, hermForm, AlternatingMap.add_apply, AlternatingMap.sub_apply,
          AlternatingMap.smul_apply, smul_eq_mul]; ring
      rw [heq]; exact contDiff_const.add ((contDiff_const.mul contDiff_gS).mul contDiff_const))

private lemma isClosedForm_ddcPotForm (ε : ℝ) : IsClosedForm Torus2 (ddcPotForm ε) := by
  rw [isClosedForm_torus_iff]; intro u v
  rw [Fin.sum_univ_three]; simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  have hf : ∀ w : Fin 2 → ComplexTwo,
      fderiv ℝ (fun u' => (ε * gS u') * hermForm 1 1 0 1 w) u =
        (hermForm 1 1 0 1 w * ε) • fderiv ℝ gS u := fun w => by
    have hg : HasFDerivAt gS (fderiv ℝ gS u) u :=
      (contDiff_gS.differentiable (by norm_num)).differentiableAt.hasFDerivAt
    have := ((hg.const_mul ε).mul_const (hermForm 1 1 0 1 w)).fderiv
    convert this using 1; ext z; simp; ring
  change (-1 : ℝ) ^ 0 * fderiv ℝ (fun u' => (ε * gS u') *
      hermForm 1 1 0 1 (Fin.removeNth 0 v)) u (v 0) +
    (-1 : ℝ) ^ 1 * fderiv ℝ (fun u' => (ε * gS u') * hermForm 1 1 0 1 (Fin.removeNth 1 v)) u (v 1) +
    (-1 : ℝ) ^ 2 * fderiv ℝ (fun u' => (ε * gS u') * hermForm 1 1 0 1 (Fin.removeNth 2 v)) u (v 2) =
      0
  rw [hf, hf, hf]
  have hr0 : Fin.removeNth (0 : Fin 3) v = ![v 1, v 2] := by ext i; fin_cases i <;> rfl
  have hr1 : Fin.removeNth (1 : Fin 3) v = ![v 0, v 2] := by ext i; fin_cases i <;> rfl
  have hr2 : Fin.removeNth (2 : Fin 3) v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hr0, hr1, hr2]
  simp only [smul_apply, smul_eq_mul, fderiv_gS, hermForm,
    AlternatingMap.add_apply, AlternatingMap.sub_apply, AlternatingMap.smul_apply,
    basic2_apply, complexTwoToR4]
  ring

private lemma isKahlerForm_omegaForm {ε : ℝ} (hε : 8 * Real.pi ^ 2 * |ε| < 1) :
    IsKahlerForm Torus2 (omegaForm ε) := by
  refine ⟨fun x v w => ?_, ?_, fun x v hv => ?_⟩
  · obtain ⟨u, rfl⟩ := surjective_tmk x; exact hermForm_is11 _ _ _ _ v w
  · rw [isClosedForm_torus_iff]; intro u v
    have hcl := (isClosedForm_torus_iff (ddcPotForm ε)).1 (isClosedForm_ddcPotForm ε) u v
    rw [← hcl]; refine Finset.sum_congr rfl fun j _ => congrArg ((_ : ℝ) * ·) ?_
    have hfun : (fun u' => (omegaForm ε).toFun (tmk u') (j.removeNth v)) =
        fun u' => (ddcPotForm ε).toFun (tmk u') (j.removeNth v) +
          hermForm 1 0 0 1 (j.removeNth v) := by
      ext u'; show omegaPt (ε * gS u') _ = (ε * gS u') * hermForm 1 1 0 1 _ + _
      simp only [omegaPt, hermForm, AlternatingMap.add_apply, AlternatingMap.sub_apply,
          AlternatingMap.smul_apply, smul_eq_mul]; ring
    rw [hfun, fderiv_add_const]
  · obtain ⟨u, rfl⟩ := surjective_tmk x
    exact omegaPt_pos (one_add_two_eps_gS_pos hε u) v hv

private lemma sameDeRhamClass_omegaForm (ε : ℝ) :
    SameDeRhamClass Torus2 (omegaForm 0) (omegaForm ε) := by
  refine ⟨dcPotForm ε, ddcPotForm ε, isExtDeriv_dcPotForm ε, fun x => ?_⟩
  obtain ⟨u, rfl⟩ := surjective_tmk x
  ext v; let v' : Fin 2 → ComplexTwo := v
  change omegaPt (ε * gS u) v' - omegaPt (0 * gS u) v' = (ε * gS u) * hermForm 1 1 0 1 v'
  simp only [omegaPt, hermForm, AlternatingMap.add_apply, AlternatingMap.sub_apply,
      AlternatingMap.smul_apply, smul_eq_mul]; ring

/-- The 4-element orthonormal basis `α_ε` of `ℋ^{1,1}_{ω_ε}(Torus2)`. -/
private noncomputable def alphaBasis (ε : ℝ) : Fin 4 → SmoothForm Torus2 2
  | 0 => omegaForm ε
  | 1 => mkTorusForm (fun _ => hermForm 1 0 0 (-1)) (fun _ _ => rfl) (fun _ => contDiff_const)
  | 2 => mkTorusForm (fun _ => hermForm 0 0 1 0) (fun _ _ => rfl) (fun _ => contDiff_const)
  | 3 => mkTorusForm (fun u => hermForm 0 1 0 0 + (ε * gS u) • hermForm 1 1 0 1)
      (fun u n => by simp only [gS_periodic u n])
      (fun _ => contDiff_const.add ((contDiff_const.mul contDiff_gS).mul contDiff_const))

private lemma sameDeRhamClass_alphaBasis (ε : ℝ) (i : Fin 4) :
    SameDeRhamClass Torus2 (alphaBasis 0 i) (alphaBasis ε i) := by
  fin_cases i
  · exact sameDeRhamClass_omegaForm ε
  · refine ⟨dcPotForm 0, ddcPotForm 0, isExtDeriv_dcPotForm 0, fun x => ?_⟩
    obtain ⟨u, rfl⟩ := surjective_tmk x
    ext v; show hermForm 1 0 0 (-1) v - hermForm 1 0 0 (-1) v = (0 * gS u) * hermForm 1 1 0 1 v
    simp
  · refine ⟨dcPotForm 0, ddcPotForm 0, isExtDeriv_dcPotForm 0, fun x => ?_⟩
    obtain ⟨u, rfl⟩ := surjective_tmk x
    ext v; show hermForm 0 0 1 0 v - hermForm 0 0 1 0 v = (0 * gS u) * hermForm 1 1 0 1 v
    simp
  · refine ⟨dcPotForm ε, ddcPotForm ε, isExtDeriv_dcPotForm ε, fun x => ?_⟩
    obtain ⟨u, rfl⟩ := surjective_tmk x
    ext v
    show (hermForm 0 1 0 0 v + (ε * gS u) * hermForm 1 1 0 1 v) -
      (hermForm 0 1 0 0 v + (0 * gS u) * hermForm 1 1 0 1 v) = (ε * gS u) * hermForm 1 1 0 1 v
    ring

/-- The closed-form formality potential `T_ε u = ε sinS u + 4 π² ε²` for `(1, 1)` and `(2, 2)`. -/
private noncomputable def potFun (ε : ℝ) : Torus2 → ℝ :=
  descendLat (fun u => ε * sinS u + 4 * Real.pi ^ 2 * ε ^ 2)
    (fun u n => by simp only [sinS_periodic u n])

/-- The closed-form Hodge Laplacian `Δ_{ω_ε}(potFun ε) = -2 ε gS / (1 + 2 ε gS)`. -/
private noncomputable def potLap (ε : ℝ) : Torus2 → ℝ :=
  descendLat (fun u => -(2 * (ε * gS u)) / (1 + 2 * (ε * gS u)))
    (fun u n => by simp only [gS_periodic u n])

private noncomputable def potFamily (ε : ℝ) (i j : Fin 4) : Torus2 → ℝ :=
  if (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 2) then potFun ε else fun _ => 0

private noncomputable def potLapFamily (ε : ℝ) (i j : Fin 4) : Torus2 → ℝ :=
  if (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 2) then potLap ε else fun _ => 0

private lemma isHodgeLaplacian_zero {ε : ℝ} (hε : 8 * Real.pi ^ 2 * |ε| < 1) :
    IsHodgeLaplacian Torus2 (omegaForm ε) (fun _ => 0) (fun _ => 0) := by
  refine ⟨contMDiff_const, contMDiff_const,
    mkTorusForm (fun _ => 0) (fun _ _ => rfl) (fun _ => contDiff_const),
    mkTorusForm (fun _ => 0) (fun _ _ => rfl) (fun _ => contDiff_const),
    mkTorusForm (fun _ => 0) (fun _ _ => rfl) (fun _ => contDiff_const),
    ?_, ?_, ?_, fun x v => by obtain ⟨u, rfl⟩ := surjective_tmk x; simp; rfl⟩
  · exact isFuncExtDeriv_torus (fun _ => 0) (fun _ _ => rfl) _ fun u v => by simp; rfl
  · intro x α s hs v
    obtain ⟨u, rfl⟩ := surjective_tmk x
    have h0 := hodgeStar1_pointwise (one_add_two_eps_gS_pos hε u) (omegaForm ε) (tmk u) rfl
      0 α s hs v
    have hjt : jTwist1 0 = 0 := by ext w; simp [jTwist1]
    have hwm : wedgeMap (0 : ComplexTwo [⋀^Fin 1]→ₗ[ℝ] ℝ) (omegaPt (ε * gS u)) = 0 := by
      ext w; simp [wedgeMap, wedgeEval]
    rw [hjt, hwm] at h0; exact h0
  · rw [isExtDeriv_torus_iff]; intro u v
    change (0 : ℝ) = ∑ j : Fin 4, (-1 : ℝ) ^ (j : ℕ) * fderiv ℝ (fun _ : ComplexTwo =>
        (0 : ℝ)) u (v j)
    simp

private lemma isHodgeLaplacian_potFun {ε : ℝ} (hε : 8 * Real.pi ^ 2 * |ε| < 1) :
    IsHodgeLaplacian Torus2 (omegaForm ε) (potFun ε) (potLap ε) := by
  have hc_fun : ContMDiff 𝓘(ℝ, ComplexTwo) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (potFun ε) :=
    contMDiff_descendLat _ _ ((contDiff_const.mul contDiff_sinS).add contDiff_const)
  have hc_lap : ContMDiff 𝓘(ℝ, ComplexTwo) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (potLap ε) := by
    refine contMDiff_descendLat _ _ ?_
    refine ContDiff.div (contDiff_const.mul (contDiff_const.mul contDiff_gS)).neg
      (contDiff_const.add (contDiff_const.mul (contDiff_const.mul contDiff_gS))) fun u =>
      ne_of_gt (one_add_two_eps_gS_pos hε u)
  let df : SmoothForm Torus2 1 :=
    mkTorusForm (fun u => (2 * Real.pi * ε * cosS u) • (basic1 0 + basic1 2))
      (fun u n => by simp only [cosS_periodic u n])
      (fun _ => (contDiff_const.mul contDiff_cosS).mul contDiff_const)
  let sdf : SmoothForm Torus2 3 :=
    mkTorusForm (fun u => wedgeMap (jTwist1 (df.toFun (tmk u))) (omegaPt (ε * gS u)))
      (fun u n => by
        show wedgeMap (jTwist1 (df.toFun (tmk (u + latVec n)))) (omegaPt (ε * gS (u + latVec n))) =
          _
        rw [tmk_add_latVec, gS_periodic])
      (fun v => by
        have hjt : ∀ u, jTwist1 (df.toFun (tmk u)) =
            (2 * Real.pi * ε * cosS u) • (basic1 1 + basic1 3) := fun u => by
          ext w
          obtain ⟨h0, _, h2, _⟩ := complexTwoToR4_I_smul (w 0)
          change -((2 * Real.pi * ε * cosS u) *
            (complexTwoToR4 (Complex.I • w 0) 0 + complexTwoToR4 (Complex.I • w 0) 2)) =
            (2 * Real.pi * ε * cosS u) * (complexTwoToR4 (w 0) 1 + complexTwoToR4 (w 0) 3)
          rw [h0, h2]; ring
        have heq : (fun u => wedgeMap (jTwist1 (df.toFun (tmk u))) (omegaPt (ε * gS u)) v) =
            fun u => (2 * Real.pi * ε * cosS u) *
              wedgeEval (basic1 1 + basic1 3) (hermForm 1 0 0 1) v +
              ((2 * Real.pi * ε * cosS u) * (ε * gS u)) *
              wedgeEval (basic1 1 + basic1 3) (hermForm 1 1 0 1) v := by
          ext u; change wedgeEval (jTwist1 (df.toFun (tmk u))) (omegaPt (ε * gS u)) v = _
          rw [hjt u]
          have hw : ∀ z, omegaPt (ε * gS u) z =
              hermForm 1 0 0 1 z + (ε * gS u) * hermForm 1 1 0 1 z := fun z => by
            simp only [omegaPt, hermForm, AlternatingMap.add_apply, AlternatingMap.sub_apply,
                AlternatingMap.smul_apply, smul_eq_mul]; ring
          simp only [wedgeEval, AlternatingMap.smul_apply, smul_eq_mul, hw]
          simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1 <;> exact Finset.sum_congr rfl fun σ _ => by ring
        rw [heq]
        exact ((contDiff_const.mul contDiff_cosS).mul contDiff_const).add
          (((contDiff_const.mul contDiff_cosS).mul (contDiff_const.mul contDiff_gS)).mul
            contDiff_const))
  let stdVol4 : ComplexTwo [⋀^Fin 4]→ₗ[ℝ] ℝ :=
    (1 / 2 : ℝ) • wedgeMap (hermForm 1 0 0 1) (hermForm 1 0 0 1)
  let dsdf : SmoothForm Torus2 4 :=
    mkTorusForm (fun u => (2 * (ε * gS u)) • stdVol4)
      (fun u n => by simp only [gS_periodic u n])
      (fun _ => (contDiff_const.mul (contDiff_const.mul contDiff_gS)).mul contDiff_const)
  refine ⟨hc_fun, hc_lap, df, sdf, dsdf, ?_, ?_, ?_, ?_⟩
  · refine isFuncExtDeriv_torus _ _ df fun u v => ?_
    have hs : HasFDerivAt sinS (fderiv ℝ sinS u) u :=
      (contDiff_sinS.differentiable (by norm_num)).differentiableAt.hasFDerivAt
    have hfd1 : HasFDerivAt (potFun ε ∘ tmk) (ε • fderiv ℝ sinS u) u :=
      (hs.const_mul ε).add_const (4 * Real.pi ^ 2 * ε ^ 2)
    have hfdv : fderiv ℝ (potFun ε ∘ tmk) u v = ε * fderiv ℝ sinS u v := by
      rw [hfd1.fderiv]; rfl
    have hmid : ε * fderiv ℝ sinS u v = (2 * Real.pi * ε * cosS u) * ((v 0).re + (v 1).re) :=
      (congrArg (ε * ·) (fderiv_sinS u v)).trans (by ring)
    have hdfv : df.toFun (tmk u) ![v] = (2 * Real.pi * ε * cosS u) * ((v 0).re + (v 1).re) := by
      change ((2 * Real.pi * ε * cosS u) • (basic1 0 + basic1 2)) ![v] = _
      simp only [AlternatingMap.smul_apply, AlternatingMap.add_apply, smul_eq_mul]
      rfl
    exact hdfv.trans (hfdv.trans hmid).symm
  · intro x α s hs v
    obtain ⟨u, rfl⟩ := surjective_tmk x
    exact hodgeStar1_pointwise (one_add_two_eps_gS_pos hε u) (omegaForm ε) (tmk u) rfl
      (df.toFun (tmk u)) α s hs v
  · rw [isExtDeriv_torus_iff]; intro u v
    -- The extra `(ε gS u) • (basic1 1 + basic1 3) ∧ hermForm 1 1 0 1` term vanishes identically.
    have hcancel : ∀ w : Fin 3 → ComplexTwo,
        wedgeEval (basic1 1 + basic1 3) (hermForm 1 1 0 1) w = 0 := fun w => by
      rw [wedgeEval_12]
      simp [basic1, hermForm, basic2, complexTwoToR4]; ring
    have hsdf_simp : ∀ u' (w : Fin 3 → ComplexTwo),
        sdf.toFun (tmk u') w =
          (2 * Real.pi * ε * cosS u') * wedgeEval (basic1 1 + basic1 3) (hermForm 1 0 0 1) w := by
      intro u' w
      have hjt : jTwist1 (df.toFun (tmk u')) =
          (2 * Real.pi * ε * cosS u') • (basic1 1 + basic1 3) := by
        ext z; obtain ⟨h0, _, h2, _⟩ := complexTwoToR4_I_smul (z 0)
        change -((2 * Real.pi * ε * cosS u') *
          (complexTwoToR4 (Complex.I • z 0) 0 + complexTwoToR4 (Complex.I • z 0) 2)) =
          (2 * Real.pi * ε * cosS u') * (complexTwoToR4 (z 0) 1 + complexTwoToR4 (z 0) 3)
        rw [h0, h2]; ring
      change wedgeEval (jTwist1 (df.toFun (tmk u'))) (omegaPt (ε * gS u')) w = _
      rw [hjt]
      have heq : wedgeEval ((2 * Real.pi * ε * cosS u') • (basic1 1 + basic1 3))
          (omegaPt (ε * gS u')) w =
          (2 * Real.pi * ε * cosS u') * wedgeEval (basic1 1 + basic1 3) (hermForm 1 0 0 1) w +
          ((2 * Real.pi * ε * cosS u') * (ε * gS u')) *
            wedgeEval (basic1 1 + basic1 3) (hermForm 1 1 0 1) w := by
        have hw : ∀ z, omegaPt (ε * gS u') z =
            hermForm 1 0 0 1 z + (ε * gS u') * hermForm 1 1 0 1 z := fun z => by
          simp only [omegaPt, hermForm, AlternatingMap.add_apply, AlternatingMap.sub_apply,
              AlternatingMap.smul_apply, smul_eq_mul]; ring
        simp only [wedgeEval, AlternatingMap.smul_apply, smul_eq_mul, hw, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun σ _ => by ring
      rw [heq, hcancel w, mul_zero, add_zero]
    let rhsMap : ComplexTwo [⋀^Fin 4]→ₗ[ℝ] ℝ :=
      (ε * gS u) • wedgeMap (basic1 0 + basic1 2)
        (wedgeMap (basic1 1 + basic1 3) (hermForm 1 0 0 1))
    have hrhs_eq : ∑ j : Fin 4, (-1 : ℝ) ^ (j : ℕ) *
        fderiv ℝ (fun u' => sdf.toFun (tmk u') (j.removeNth v)) u (v j) = rhsMap v := by
      simp_rw [hsdf_simp]
      have hf : ∀ w, fderiv ℝ (fun u' => (2 * Real.pi * ε * cosS u') *
          wedgeEval (basic1 1 + basic1 3) (hermForm 1 0 0 1) w) u =
          (wedgeEval (basic1 1 + basic1 3) (hermForm 1 0 0 1) w * (2 * Real.pi * ε)) •
            fderiv ℝ cosS u := fun w => by
        have hc : HasFDerivAt cosS (fderiv ℝ cosS u) u :=
          (contDiff_cosS.differentiable (by norm_num)).differentiableAt.hasFDerivAt
        convert ((hc.const_mul (2 * Real.pi * ε)).mul_const _).fderiv using 1
        ext z; simp; ring
      change _ = (ε * gS u) * wedgeEval (basic1 0 + basic1 2)
        (wedgeMap (basic1 1 + basic1 3) (hermForm 1 0 0 1)) v
      rw [wedgeEval_13_frame, Fin.sum_univ_four]
      simp only [Fin.isValue, Fin.coe_ofNat_eq_mod,
        hf, smul_apply, smul_eq_mul, fderiv_cosS, gS,
        AlternatingMap.add_apply, basic1_apply, complexTwoToR4]
      change _ = ε * (-(4 * Real.pi ^ 2) * sinS u) * (
        ((v 0 0).re + (v 0 1).re) * wedgeEval (basic1 1 + basic1 3) (hermForm 1 0 0 1) ![v 1, v 2,
          v 3] -
        ((v 1 0).re + (v 1 1).re) * wedgeEval (basic1 1 + basic1 3) (hermForm 1 0 0 1) ![v 0, v 2,
          v 3] +
        ((v 2 0).re + (v 2 1).re) * wedgeEval (basic1 1 + basic1 3) (hermForm 1 0 0 1) ![v 0, v 1,
          v 3] -
        ((v 3 0).re + (v 3 1).re) * wedgeEval (basic1 1 + basic1 3) (hermForm 1 0 0 1) ![v 0, v 1,
          v 2])
      have hr0 : Fin.removeNth (0 : Fin 4) v = ![v 1, v 2, v 3] := by ext i; fin_cases i <;> rfl
      have hr1 : Fin.removeNth (1 : Fin 4) v = ![v 0, v 2, v 3] := by ext i; fin_cases i <;> rfl
      have hr2 : Fin.removeNth (2 : Fin 4) v = ![v 0, v 1, v 3] := by ext i; fin_cases i <;> rfl
      have hr3 : Fin.removeNth (3 : Fin 4) v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
      rw [hr0, hr1, hr2, hr3]; norm_num; ring
    rw [hrhs_eq]
    refine alt4_eq_of_stdRealFrame ?_ v
    change (2 * (ε * gS u)) * ((1 / 2) *
        wedgeEval (hermForm 1 0 0 1) (hermForm 1 0 0 1) stdRealFrame) =
      (ε * gS u) * wedgeEval (basic1 0 + basic1 2)
        (wedgeMap (basic1 1 + basic1 3) (hermForm 1 0 0 1)) stdRealFrame
    rw [wedgeEval_22_frame, wedgeEval_13_frame]
    have h3val : ∀ a b d : Fin 4,
        wedgeMap (basic1 1 + basic1 3) (hermForm 1 0 0 1)
          ![stdRealFrame a, stdRealFrame b, stdRealFrame d] =
        (basic1 1 + basic1 3) ![stdRealFrame a] * hermForm 1 0 0 1 ![stdRealFrame b,
          stdRealFrame d] -
        (basic1 1 + basic1 3) ![stdRealFrame b] * hermForm 1 0 0 1 ![stdRealFrame a,
          stdRealFrame d] +
        (basic1 1 + basic1 3) ![stdRealFrame d] * hermForm 1 0 0 1 ![stdRealFrame a,
          stdRealFrame b] :=
      fun a b d => wedgeEval_12 _ _ ![stdRealFrame a, stdRealFrame b, stdRealFrame d]
    rw [h3val, h3val, h3val, h3val]
    simp only [AlternatingMap.add_apply, AlternatingMap.sub_apply, AlternatingMap.smul_apply,
        smul_eq_mul, basic1_apply, hermForm, basic2_apply, complexTwoToR4_stdRealFrame, Fin.isValue,
        Fin.reduceEq, ite_true, ite_false]; ring
  · intro x v; obtain ⟨u, rfl⟩ := surjective_tmk x
    have hpos := ne_of_gt (one_add_two_eps_gS_pos hε u)
    let lhs4 : ComplexTwo [⋀^Fin 4]→ₗ[ℝ] ℝ :=
      ((-(2 * (ε * gS u)) / (1 + 2 * (ε * gS u))) * (1 / 2)) •
        wedgeMap (omegaPt (ε * gS u)) (omegaPt (ε * gS u))
    let rhs4 : ComplexTwo [⋀^Fin 4]→ₗ[ℝ] ℝ := -(dsdf.toFun (tmk u))
    suffices h : lhs4 stdRealFrame = rhs4 stdRealFrame by
      let v' : Fin 4 → ComplexTwo := v
      have hv : (( -(2 * (ε * gS u)) / (1 + 2 * (ε * gS u))) * (1 / 2)) *
          wedgeEval (omegaPt (ε * gS u)) (omegaPt (ε * gS u)) v' = -(dsdf.toFun (tmk u) v') :=
        alt4_eq_of_stdRealFrame h v'
      change (-(2 * (ε * gS u)) / (1 + 2 * (ε * gS u))) *
          ((1 / 2) * wedgeEval (omegaPt (ε * gS u)) (omegaPt (ε * gS u)) v') =
            -(dsdf.toFun (tmk u) v')
      linarith
    change (-(2 * (ε * gS u)) / (1 + 2 * (ε * gS u))) * (1 / 2) *
        wedgeEval (omegaPt (ε * gS u)) (omegaPt (ε * gS u)) stdRealFrame =
      -((2 * (ε * gS u)) * ((1 / 2) *
        wedgeEval (hermForm 1 0 0 1) (hermForm 1 0 0 1) stdRealFrame))
    have hw : wedgeEval (omegaPt (ε * gS u)) (omegaPt (ε * gS u)) stdRealFrame =
        2 * (1 + 2 * (ε * gS u)) := by
      rw [wedgeEval_22_frame]
      simp only [omegaPt, hermForm, AlternatingMap.add_apply, AlternatingMap.sub_apply,
        AlternatingMap.smul_apply, smul_eq_mul, basic2_apply, complexTwoToR4_stdRealFrame,
        Fin.isValue, Fin.reduceEq, ite_true, ite_false]; ring
    have hw0 : wedgeEval (hermForm 1 0 0 1) (hermForm 1 0 0 1) stdRealFrame = 2 := by
      rw [wedgeEval_22_frame]
      simp only [hermForm, AlternatingMap.add_apply, AlternatingMap.sub_apply,
        AlternatingMap.smul_apply, smul_eq_mul, basic2_apply, complexTwoToR4_stdRealFrame,
        Fin.isValue, Fin.reduceEq, ite_true, ite_false]; norm_num
    rw [hw, hw0]; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff hpos]; ring

/-- Smoothness and differentiation under `∫ s in 0.1, H r s` for `H : ℝ⁴ × ℝ → ℝ` of class `C^∞`. -/
private lemma integral_rescale_unit (f : ℝ → ℝ) {a b : ℝ} (h : b - a ≠ 0) :
    ∫ s in a..b, f s = (b - a) * ∫ t in (0 : ℝ)..1, f (a + t * (b - a)) := by
  have h1 := intervalIntegral.integral_comp_mul_add (a := 0) (b := 1) (d := a) f h
  have e0 : (b - a) * 0 + a = a := by ring
  have e1 : (b - a) * 1 + a = b := by ring
  rw [e0, e1, smul_eq_mul] at h1
  have h2 : ∫ s in a..b, f s = (b - a) * ∫ t in (0 : ℝ)..1, f ((b - a) * t + a) := by
    rw [h1, ← mul_assoc, mul_inv_cancel₀ h, one_mul]
  rw [h2]; congr 1
  exact intervalIntegral.integral_congr fun t _ => congrArg f (by ring)

private lemma hasFDerivAt_update_zero (m : Fin 4) (r : Fin 4 → ℝ) (s : ℝ) :
    HasFDerivAt (fun r' : Fin 4 → ℝ => Function.update r' m s)
      { toFun := fun d => Function.update d m 0
        map_add' := fun d₁ d₂ => by
          ext a; by_cases h : a = m
          · subst h; simp
          · simp [Function.update_of_ne h]
        map_smul' := fun c d => by
          ext a; by_cases h : a = m
          · subst h; change Function.update (c • d) a 0 a = c * Function.update d a 0 a; simp
          · change Function.update (c • d) m 0 a = c * Function.update d m 0 a
            simp [Function.update_of_ne h]
        cont := continuous_id.update m continuous_const } r := by
  rw [hasFDerivAt_pi']; intro a
  by_cases h : a = m
  · subst h
    have hc : HasFDerivAt (fun _ : Fin 4 → ℝ => s) (0 : (Fin 4 → ℝ) →L[ℝ] ℝ) r :=
      hasFDerivAt_const s r
    exact (hc.congr_fderiv (ContinuousLinearMap.ext fun d => by simp)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun r' => by simp)
  · have hc : HasFDerivAt (fun r' : Fin 4 → ℝ => r' a) (ContinuousLinearMap.proj a) r :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) a).hasFDerivAt
    exact (hc.congr_fderiv (ContinuousLinearMap.ext fun d =>
        by simp [Function.update_of_ne h])).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun r' => Function.update_of_ne h s r')

private lemma periodic_unit_integral (f : ℝ → ℝ) (hc : Continuous f) (hper : ∀ s, f (s + 1) = f s)
    (a : ℝ) : ∫ s in a..(a + 1), f s = ∫ s in (0 : ℝ)..1, f s := by
  have hsh : ∀ b : ℝ, ∫ s in (b + 1)..(b + 1 + 1), f s = ∫ s in b..(b + 1), f s := fun b => by
    have := intervalIntegral.integral_comp_add_right f (1 : ℝ) (a := b) (b := b + 1)
    simp_rw [hper] at this; exact this.symm
  have hint_z : ∀ k : ℤ, ∫ s in (k : ℝ)..((k : ℝ) + 1), f s = ∫ s in (0 : ℝ)..1, f s := fun k => by
    induction k using Int.induction_on with
    | zero => simp
    | succ m ih => push_cast; exact (hsh (m : ℝ)).trans ih
    | pred m ih =>
      simp only [Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one] at ih ⊢
      have ht := hsh (-(m : ℝ) - 1)
      have h1 : -(m : ℝ) - 1 + 1 = -(m : ℝ) := by ring
      have h2 : -(m : ℝ) - 1 = -(m : ℝ) + -1 := by ring
      rw [h1] at ht; convert ht.symm.trans ih using 2
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) a (⌊a⌋ + 1)) (hc.intervalIntegrable (⌊a⌋ + 1) (a + 1))
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) (⌊a⌋ : ℝ) a) (hc.intervalIntegrable a (⌊a⌋ + 1))
  have h3 := intervalIntegral.integral_comp_add_right f (1 : ℝ) (a := (⌊a⌋ : ℝ)) (b := a)
  simp_rw [hper] at h3
  linarith [hint_z ⌊a⌋]

private lemma contDiff_to_dual_fin4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    {L : E → ((Fin 4 → ℝ) →L[ℝ] ℝ)}
    (h : ∀ v : Fin 4 → ℝ, ContDiff ℝ n (fun x => L x v)) : ContDiff ℝ n L := by
  have heq : L = fun x => ∑ a : Fin 4, L x (Pi.single a 1) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) a := by
    ext x v
    have hv : v = ∑ a : Fin 4, v a • Pi.single a (1 : ℝ) := by
      ext c; simp [Pi.single_apply]
    conv_lhs => rw [hv]
    simp [map_sum, map_smul, mul_comm]
  rw [heq]
  exact ContDiff.sum fun a _ => (h (Pi.single a 1)).smul contDiff_const

private lemma contDiff_to_dual_fin4_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n :
    ℕ}
    {L : E → (((Fin 4 → ℝ) × ℝ) →L[ℝ] ℝ)}
    (h : ∀ v : (Fin 4 → ℝ) × ℝ, ContDiff ℝ n (fun x => L x v)) : ContDiff ℝ n L := by
  have heq : L = fun x =>
      (∑ a : Fin 4, L x (Pi.single a 1, 0) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) a).comp
          (ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) ℝ)) +
      L x (0, 1) • ContinuousLinearMap.snd ℝ (Fin 4 → ℝ) ℝ := by
    refine funext fun x => ContinuousLinearMap.ext fun p => ?_
    have hvt : p =
        (∑ a : Fin 4, p.1 a • ((Pi.single a (1 : ℝ), (0 : ℝ)) : (Fin 4 → ℝ) × ℝ)) +
          p.2 • ((0 : Fin 4 → ℝ), (1 : ℝ)) :=
      Prod.ext (by ext c; simp [Prod.fst_sum, Pi.single_apply]) (by simp [Prod.snd_sum])
    have h1 := congrArg (L x) hvt
    simp only [map_add, map_sum, map_smul, smul_eq_mul] at h1
    rw [h1]; simp [mul_comm]
  rw [heq]
  exact (ContDiff.sum fun a _ => (h _).smul contDiff_const).add ((h _).smul contDiff_const)

private lemma hasFDerivAt_unit_int {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace
    E]
    (G : E → ℝ → ℝ) (hG : ContDiff ℝ (⊤ : ℕ∞) (fun p : E × ℝ => G p.1 p.2)) (q : E) :
    ∃ L : E →L[ℝ] ℝ,
      HasFDerivAt (fun q' => ∫ t in (0 : ℝ)..1, G q' t) L q ∧
      ∀ dq : E, L dq = ∫ t in (0 : ℝ)..1, fderiv ℝ (fun p : E × ℝ => G p.1 p.2) (q, t) (dq, 0) := by
  have hG1 : ContDiff ℝ (1 : ℕ) (fun p : E × ℝ => G p.1 p.2) :=
    hG.of_le (WithTop.coe_le_coe.2 le_top)
  have hdG_c : Continuous (fderiv ℝ (fun p : E × ℝ => G p.1 p.2)) :=
    hG1.continuous_fderiv one_ne_zero
  have hdG : Differentiable ℝ (fun p : E × ℝ => G p.1 p.2) := hG1.differentiable one_ne_zero
  let inlL : E →L[ℝ] E × ℝ := ContinuousLinearMap.inl ℝ E ℝ
  let L : E →L[ℝ] ℝ := LinearMap.mkContinuous
    { toFun := fun dq => ∫ t in (0 : ℝ)..1, fderiv ℝ (fun p : E × ℝ => G p.1 p.2) (q, t) (dq, 0)
      map_add' := fun u v => by
        have hc : ∀ w : E, Continuous (fun t => fderiv ℝ (fun p : E × ℝ => G p.1 p.2) (q, t) (w,
            0)) :=
          fun w => (hdG_c.comp (continuous_const.prodMk continuous_id)).clm_apply continuous_const
        have hpt : ∀ t, fderiv ℝ (fun p : E × ℝ => G p.1 p.2) (q, t) (u + v, 0) =
            fderiv ℝ (fun p : E × ℝ => G p.1 p.2) (q, t) (u, 0) +
            fderiv ℝ (fun p : E × ℝ => G p.1 p.2) (q, t) (v, 0) := fun t => by
          rw [show ((u + v, (0 : ℝ)) : E × ℝ) = (u, 0) + (v, 0) by ext <;> simp, map_add]
        simp_rw [hpt]
        exact intervalIntegral.integral_add ((hc u).intervalIntegrable 0 1)
          ((hc v).intervalIntegrable 0 1)
      map_smul' := fun c u => by
        have hpt : ∀ t, fderiv ℝ (fun p : E × ℝ => G p.1 p.2) (q, t) (c • u, 0) =
            c * fderiv ℝ (fun p : E × ℝ => G p.1 p.2) (q, t) (u, 0) := fun t => by
          rw [show ((c • u, (0 : ℝ)) : E × ℝ) = c • (u, 0) by ext <;> simp, map_smul, smul_eq_mul]
        simp_rw [RingHom.id_apply, hpt, intervalIntegral.integral_const_mul, smul_eq_mul] }
    (∫ t in (0 : ℝ)..1, ‖fderiv ℝ (fun p : E × ℝ => G p.1 p.2) (q, t)‖)
    (fun dq => by
      have hc1 : Continuous (fun t => fderiv ℝ (fun p : E × ℝ => G p.1 p.2) (q, t) (dq, 0)) :=
        (hdG_c.comp (continuous_const.prodMk continuous_id)).clm_apply continuous_const
      have hc2 : Continuous (fun t => ‖fderiv ℝ (fun p : E × ℝ => G p.1 p.2) (q, t)‖ * ‖dq‖) :=
        ((hdG_c.comp (continuous_const.prodMk continuous_id)).norm).mul continuous_const
      calc ‖∫ t in (0 : ℝ)..1, fderiv ℝ (fun p : E × ℝ => G p.1 p.2) (q, t) (dq, 0)‖
          ≤ ∫ t in (0 : ℝ)..1, ‖fderiv ℝ (fun p : E × ℝ => G p.1 p.2) (q, t) (dq, 0)‖ :=
            intervalIntegral.norm_integral_le_integral_norm zero_le_one
        _ ≤ ∫ t in (0 : ℝ)..1, ‖fderiv ℝ (fun p : E × ℝ => G p.1 p.2) (q, t)‖ * ‖dq‖ :=
            intervalIntegral.integral_mono_on zero_le_one (hc1.norm.intervalIntegrable 0 1)
              (hc2.intervalIntegrable 0 1) fun t _ => by
                simpa [Prod.norm_def] using
                  (fderiv ℝ (fun p : E × ℝ => G p.1 p.2) (q, t)).le_opNorm (dq, 0)
        _ = (∫ t in (0 : ℝ)..1, ‖fderiv ℝ (fun p : E × ℝ => G p.1 p.2) (q, t)‖) * ‖dq‖ :=
            intervalIntegral.integral_mul_const _ _)
  refine ⟨L, ?_, fun _ => rfl⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  -- Uniform continuity of `fderiv G` on `closedBall q 1 × [0, 1]`:
  have hK : IsCompact (Metric.closedBall q 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    (isCompact_closedBall q 1).prod isCompact_Icc
  have huc :=
      Metric.uniformContinuousOn_iff.1 (hK.uniformContinuousOn_of_continuous hdG_c.continuousOn) ε
      hε
  obtain ⟨δ, hδ0, hδ⟩ := huc
  refine Metric.eventually_nhds_iff.2 ⟨min 1 δ, lt_min zero_lt_one hδ0, fun h hh => ?_⟩
  simp only [dist_zero_right] at hh
  have hh1 : ‖h‖ ≤ 1 := (lt_of_lt_of_le hh (min_le_left _ _)).le
  have hhδ : ‖h‖ < δ := lt_of_lt_of_le hh (min_le_right _ _)
  have hdiff : (∫ t in (0 : ℝ)..1, G (q + h) t) - (∫ t in (0 : ℝ)..1, G q t) - L h =
      ∫ t in (0 : ℝ)..1, (G (q + h) t - G q t -
        fderiv ℝ (fun p : E × ℝ => G p.1 p.2) (q, t) (h, 0)) := by
    have c1 : Continuous (fun t => G (q + h) t) :=
      hG1.continuous.comp (continuous_const.prodMk continuous_id)
    have c2 : Continuous (fun t => G q t) :=
      hG1.continuous.comp (continuous_const.prodMk continuous_id)
    have c3 : Continuous (fun t => fderiv ℝ (fun p : E × ℝ => G p.1 p.2) (q, t) (h, 0)) :=
      (hdG_c.comp (continuous_const.prodMk continuous_id)).clm_apply continuous_const
    change (∫ t in (0 : ℝ)..1, G (q + h) t) - (∫ t in (0 : ℝ)..1, G q t) -
      (∫ t in (0 : ℝ)..1, fderiv ℝ (fun p : E × ℝ => G p.1 p.2) (q, t) (h, 0)) = _
    have hs1 := (intervalIntegral.integral_sub (c1.intervalIntegrable (μ := volume) 0 1)
      (c2.intervalIntegrable (μ := volume) 0 1)).symm
    have hs2 := (intervalIntegral.integral_sub (f := fun t => G (q + h) t - G q t)
      ((c1.sub c2).intervalIntegrable (μ := volume) 0 1)
      (c3.intervalIntegrable (μ := volume) 0 1)).symm
    exact (congrArg (· - _) hs1).trans hs2
  rw [hdiff]
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖G (q + h) t - G q t - fderiv ℝ (fun p : E × ℝ => G p.1 p.2) (q, t) (h, 0)‖ ≤ ε * ‖h‖ := by
    intro t ht
    let φ : ℝ → ℝ := fun s => G (q + s • h) t -
      s * fderiv ℝ (fun p : E × ℝ => G p.1 p.2) (q, t) (h, 0)
    have hφd : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ
        ((fderiv ℝ (fun p : E × ℝ => G p.1 p.2) (q + s • h, t) -
          fderiv ℝ (fun p : E × ℝ => G p.1 p.2) (q, t)) (h, 0)) s := fun s _ => by
      have hlin1 : HasDerivAt (fun s' : ℝ => q + s' • h) h s := by
        have h0 := ((hasDerivAt_id' s).smul_const h).const_add q
        rwa [one_smul] at h0
      have hlin : HasDerivAt (fun s' : ℝ => (q + s' • h, t)) (h, (0 : ℝ)) s :=
        hlin1.prodMk (hasDerivAt_const s t)
      have h1 : HasDerivAt (fun s' : ℝ => G (q + s' • h) t)
          (fderiv ℝ (fun p : E × ℝ => G p.1 p.2) (q + s • h, t) (h, 0)) s :=
        by
          have hc : HasDerivAt
              ((fun p : E × ℝ => G p.1 p.2) ∘ fun s' : ℝ => (q + s' • h, t))
              (fderiv ℝ (fun p : E × ℝ => G p.1 p.2) (q + s • h, t) (h, 0)) s :=
            (hdG.differentiableAt (x := (q + s • h, t))).hasFDerivAt.comp_hasDerivAt s hlin
          exact hc
      let c0 : ℝ := fderiv ℝ (fun p : E × ℝ => G p.1 p.2) (q, t) (h, 0)
      have h2 : HasDerivAt (fun s' : ℝ => s' * c0) c0 s := by
        have h0 := (hasDerivAt_id' s).mul_const c0
        rwa [one_mul] at h0
      exact HasDerivAt.sub (f := fun s' => G (q + s' • h) t)
        (g := fun s' : ℝ => s' * c0) h1 h2
    have hφb : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ‖(fderiv ℝ (fun p : E × ℝ => G p.1 p.2) (q + s • h, t) -
          fderiv ℝ (fun p : E × ℝ => G p.1 p.2) (q, t)) (h, 0)‖ ≤ ε * ‖h‖ := fun s hs => by
      have hns : ‖s • h‖ ≤ ‖h‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
        exact mul_le_of_le_one_left (norm_nonneg h) hs.2
      have hmem1 : (q + s • h, t) ∈ Metric.closedBall q 1 ×ˢ Set.Icc (0 : ℝ) 1 :=
        ⟨by simp [dist_eq_norm, hns.trans hh1], ht⟩
      have hmem2 : (q, t) ∈ Metric.closedBall q 1 ×ˢ Set.Icc (0 : ℝ) 1 :=
        ⟨Metric.mem_closedBall_self zero_le_one, ht⟩
      have hd_lt : dist (q + s • h, t) (q, t) < δ := by
        rw [Prod.dist_eq]; simp [dist_eq_norm, lt_of_le_of_lt hns hhδ]
      have hop : ‖fderiv ℝ (fun p : E × ℝ => G p.1 p.2) (q + s • h, t) -
          fderiv ℝ (fun p : E × ℝ => G p.1 p.2) (q, t)‖ ≤ ε :=
        by
          have hdi := hδ (q + s • h, t) hmem1 (q, t) hmem2 hd_lt
          rw [dist_eq_norm] at hdi
          exact hdi.le
      calc ‖(fderiv ℝ (fun p : E × ℝ => G p.1 p.2) (q + s • h, t) -
              fderiv ℝ (fun p : E × ℝ => G p.1 p.2) (q, t)) (h, 0)‖
          ≤ ‖fderiv ℝ (fun p : E × ℝ => G p.1 p.2) (q + s • h, t) -
              fderiv ℝ (fun p : E × ℝ => G p.1 p.2) (q, t)‖ * ‖(h, (0 : ℝ))‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ ε * ‖h‖ := by
            have hn0 : ‖(h, (0 : ℝ))‖ = ‖h‖ := by simp [Prod.norm_def]
            rw [hn0]; exact mul_le_mul_of_nonneg_right hop (norm_nonneg h)
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs => (hφd s hs).hasDerivWithinAt) hφb (convex_Icc 0 1)
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    simp only [φ, one_smul, zero_smul, add_zero, one_mul, zero_mul, sub_zero,
      Real.norm_eq_abs, abs_one, mul_one] at hmv ⊢
    have heq_abs : |G (q + h) t - G q t - fderiv ℝ (fun p : E × ℝ => G p.1 p.2) (q, t) (h, 0)| =
        |G (q + h) t - fderiv ℝ (fun p : E × ℝ => G p.1 p.2) (q, t) (h, 0) - G q t| :=
      congrArg abs (by ring)
    exact heq_abs.trans_le hmv
  have hci : Continuous (fun t => ‖G (q + h) t - G q t -
      fderiv ℝ (fun p : E × ℝ => G p.1 p.2) (q, t) (h, 0)‖) :=
    (((hG1.continuous.comp (continuous_const.prodMk continuous_id)).sub
      (hG1.continuous.comp (continuous_const.prodMk continuous_id))).sub
      ((hdG_c.comp (continuous_const.prodMk continuous_id)).clm_apply continuous_const)).norm
  calc ‖∫ t in (0 : ℝ)..1, (G (q + h) t - G q t -
          fderiv ℝ (fun p : E × ℝ => G p.1 p.2) (q, t) (h, 0))‖
      ≤ ∫ t in (0 : ℝ)..1, ‖G (q + h) t - G q t -
          fderiv ℝ (fun p : E × ℝ => G p.1 p.2) (q, t) (h, 0)‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ _ in (0 : ℝ)..1, ε * ‖h‖ :=
        intervalIntegral.integral_mono_on zero_le_one (hci.intervalIntegrable 0 1)
          intervalIntegrable_const hpt
    _ = ε * ‖h‖ := by simp

private lemma contDiff_integral_unit_prod (H : ((Fin 4 → ℝ) × ℝ) → ℝ → ℝ)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (fun p : ((Fin 4 → ℝ) × ℝ) × ℝ => H p.1 p.2)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q : (Fin 4 → ℝ) × ℝ => ∫ t in (0 : ℝ)..1, H q t) := by
  have hgen : ∀ (n : ℕ) (G : ((Fin 4 → ℝ) × ℝ) → ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) (fun p : ((Fin 4 → ℝ) × ℝ) × ℝ => G p.1 p.2) →
      ContDiff ℝ n (fun q : (Fin 4 → ℝ) × ℝ => ∫ t in (0 : ℝ)..1, G q t) := by
    intro n; induction n with
    | zero =>
      intro G hG; exact contDiff_zero.2
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hG.continuous 0 1)
    | succ n ih =>
      intro G hG
      rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by norm_cast,
        contDiff_succ_iff_fderiv]
      refine ⟨fun q => (hasFDerivAt_unit_int G hG q).choose_spec.1.differentiableAt, by simp, ?_⟩
      refine contDiff_to_dual_fin4_prod fun dq => ?_
      have hfn : (fun q => fderiv ℝ (fun q' => ∫ t in (0 : ℝ)..1, G q' t) q dq) =
          fun q => ∫ t in (0 : ℝ)..1,
            fderiv ℝ (fun p : ((Fin 4 → ℝ) × ℝ) × ℝ => G p.1 p.2) (q, t) (dq, 0) := by
        ext q; obtain ⟨L, hL, hLdq⟩ := hasFDerivAt_unit_int G hG q
        rw [hL.fderiv, hLdq dq]
      rw [hfn]
      exact ih _ ((hG.fderiv_right (m := (⊤ : ℕ∞)) (by norm_num)).clm_apply contDiff_const)
  exact contDiff_infty.2 fun n => hgen n H hH

private lemma contDiff_integral_unit (H : (Fin 4 → ℝ) → ℝ → ℝ)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin 4 → ℝ) × ℝ => H p.1 p.2)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun r : Fin 4 → ℝ => ∫ s in (0 : ℝ)..1, H r s) ∧
    ∀ (r dr : Fin 4 → ℝ),
      fderiv ℝ (fun r' => ∫ s in (0 : ℝ)..1, H r' s) r dr =
        ∫ s in (0 : ℝ)..1, fderiv ℝ (fun r' => H r' s) r dr := by
  refine ⟨(contDiff_integral_unit_prod (fun q s => H q.1 s)
      (hH.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd))).comp
      (contDiff_id.prodMk (contDiff_const (c := (0 : ℝ)))), fun r dr => ?_⟩
  obtain ⟨L, hL, hLdr⟩ := hasFDerivAt_unit_int H hH r
  rw [hL.fderiv, hLdr dr]
  refine intervalIntegral.integral_congr fun s _ => ?_
  have hd : HasFDerivAt (fun p : (Fin 4 → ℝ) × ℝ => H p.1 p.2)
      (fderiv ℝ (fun p : (Fin 4 → ℝ) × ℝ => H p.1 p.2) (r, s)) (r, s) :=
    ((hH.of_le (WithTop.coe_le_coe.2 le_top)).differentiable
      one_ne_zero).differentiableAt.hasFDerivAt
  have hinl : HasFDerivAt (fun r' : Fin 4 → ℝ => (r', s))
      (ContinuousLinearMap.inl ℝ (Fin 4 → ℝ) ℝ) r :=
    (hasFDerivAt_id r).prodMk (hasFDerivAt_const s r)
  have hc : HasFDerivAt (fun r' => H r' s)
      ((fderiv ℝ (fun p : (Fin 4 → ℝ) × ℝ => H p.1 p.2) (r, s)).comp
        (ContinuousLinearMap.inl ℝ (Fin 4 → ℝ) ℝ)) r :=
    HasFDerivAt.comp (f := fun r' : Fin 4 → ℝ => (r', s))
      (g := fun p : (Fin 4 → ℝ) × ℝ => H p.1 p.2) r hd hinl
  rw [hc.fderiv]; rfl

/-- One-coordinate periodic Poincaré step on `Torus2`. -/
private lemma periodic_poincare_step (m : Fin 4) (γ : SmoothForm Torus2 2) (hγ : IsClosedForm Torus2
    γ)
    (hind : ∀ (r : Fin 4 → ℝ) (a : Fin 4), a < m → ∀ (s : ℝ) (v : Fin 2 → ComplexTwo),
      γ.toFun (tmk (r4ToComplexTwo (Function.update r a s))) v =
        γ.toFun (tmk (r4ToComplexTwo r)) v) :
    ∃ (γ' : SmoothForm Torus2 2) (η : SmoothForm Torus2 1) (dη : SmoothForm Torus2 2),
      IsClosedForm Torus2 γ' ∧
      IsExtDeriv Torus2 η dη ∧
      (∀ x, γ.toFun x - γ'.toFun x = dη.toFun x) ∧
      (∀ (r : Fin 4 → ℝ) (a : Fin 4), a ≤ m → ∀ (s : ℝ) (v : Fin 2 → ComplexTwo),
        γ'.toFun (tmk (r4ToComplexTwo (Function.update r a s))) v =
          γ'.toFun (tmk (r4ToComplexTwo r)) v) ∧
      (IsReal11Form Torus2 γ → IsReal11Form Torus2 γ') := by
  let gR : (Fin 4 → ℝ) → (ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ) :=
    fun r => γ.toFun (tmk (r4ToComplexTwo r))
  have hgR_cd : ∀ v, ContDiff ℝ (⊤ : ℕ∞) (fun r => gR r v) :=
    fun v => (torusForm_smooth γ v).comp r4CLE.contDiff
  have hupd_cd : ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin 4 → ℝ) × ℝ => Function.update p.1 m p.2) := by
    rw [contDiff_pi]; intro b
    by_cases h : b = m
    · subst h; simpa using contDiff_snd
    · have : (fun p : (Fin 4 → ℝ) × ℝ => Function.update p.1 m p.2 b) = fun p => p.1 b := by
        ext p; exact Function.update_of_ne h p.2 p.1
      rw [this]; exact (contDiff_apply ℝ ℝ b).comp contDiff_fst
  have hgR_per : ∀ (r : Fin 4 → ℝ) (n : Fin 4 → ℤ) v,
      gR (r + fun a => (n a : ℝ)) v = gR r v := fun r n v => by
    change γ.toFun (tmk (r4ToComplexTwo (r + fun a => (n a : ℝ)))) v = _
    rw [show r4ToComplexTwo (r + fun a => (n a : ℝ)) =
      r4ToComplexTwo r + latVec n from r4CLE.map_add r _, tmk_add_latVec]; rfl
  have h1per : ∀ (r : Fin 4 → ℝ) (s : ℝ) v,
      gR (Function.update r m (s + 1)) v = gR (Function.update r m s) v := fun r s v => by
    have : Function.update r m (s + 1) =
        Function.update r m s + fun a => ((Pi.single m (1 : ℤ) : Fin 4 → ℤ) a : ℝ) := by
      ext a; by_cases h : a = m
      · subst h; simp
      · simp [Function.update_of_ne h, Pi.single_eq_of_ne h]
    rw [this, hgR_per]
  have hcont_s : ∀ r v, Continuous (fun s : ℝ => gR (Function.update r m s) v) := fun r v =>
    (hgR_cd v).continuous.comp (continuous_const.update m continuous_id)
  let avgAlt : (Fin 4 → ℝ) → (ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ) := fun r =>
    { toFun := fun v => ∫ s in (0 : ℝ)..1, gR (Function.update r m s) v
      map_update_add' := fun v i x y => by
        simp_rw [(gR _).map_update_add]
        exact intervalIntegral.integral_add ((hcont_s r _).intervalIntegrable 0 1)
          ((hcont_s r _).intervalIntegrable 0 1)
      map_update_smul' := fun v i c x => by
        simp_rw [(gR _).map_update_smul, smul_eq_mul, intervalIntegral.integral_const_mul]
      map_eq_zero_of_eq' := fun v i j hv hij => by
        simp_rw [(gR _).map_eq_zero_of_eq v hv hij, intervalIntegral.integral_zero] }
  have havg_per : IsLatPeriodic (fun u => avgAlt (complexTwoToR4 u)) := fun u n => by
    ext v
    have hadd : ∀ s, Function.update (complexTwoToR4 (u + latVec n)) m s =
        Function.update (complexTwoToR4 u) m (s - (n m : ℝ)) + fun a => (n a : ℝ) := fun s => by
      ext a
      have ha : complexTwoToR4 (u + latVec n) a = complexTwoToR4 u a + (n a : ℝ) := by
        have h1 := congrFun (r4CLE.symm.map_add u (latVec n)) a
        change complexTwoToR4 (u + latVec n) a = complexTwoToR4 u a +
            complexTwoToR4 (latVec n) a at h1
        rwa [complexTwoToR4_latVec] at h1
      by_cases h : a = m
      · subst h; simp
      · simp [Function.update_of_ne h, ha]
    change (∫ s in (0 : ℝ)..1, gR (Function.update (complexTwoToR4 (u + latVec n)) m s) v) =
      ∫ s in (0 : ℝ)..1, gR (Function.update (complexTwoToR4 u) m s) v
    simp_rw [hadd, hgR_per]
    have hper_eq := periodic_unit_integral
      (fun s => gR (Function.update (complexTwoToR4 u) m s) v) (hcont_s _ v) (fun s => h1per _ s v)
      (-(n m : ℝ))
    rw [intervalIntegral.integral_comp_sub_right
      (fun s => gR (Function.update (complexTwoToR4 u) m s) v) (n m : ℝ)]
    have h1 : (0 : ℝ) - (n m : ℝ) = -(n m : ℝ) := by ring
    have h2 : (1 : ℝ) - (n m : ℝ) = -(n m : ℝ) + 1 := by ring
    rw [h1, h2]; exact hper_eq
  have havg_cd : ∀ v, ContDiff ℝ (⊤ : ℕ∞) (fun r => avgAlt r v) := fun v =>
    (contDiff_integral_unit (fun r s => gR (Function.update r m s) v)
      ((hgR_cd v).comp hupd_cd)).1
  let γ' : SmoothForm Torus2 2 := mkTorusForm (fun u => avgAlt (complexTwoToR4 u)) havg_per
    fun v => (havg_cd v).comp r4CLE.symm.contDiff
  -- Difference `δ r v = gR r v - avgAlt r v` has zero `m`-integral and is closed.
  let δ : (Fin 4 → ℝ) → (ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ) := fun r => gR r - avgAlt r
  have hδ_cd : ∀ v, ContDiff ℝ (⊤ : ℕ∞) (fun r => δ r v) :=
    fun v => (hgR_cd v).sub (havg_cd v)
  have hδ_int0 : ∀ r v, ∫ s in (0 : ℝ)..1, δ (Function.update r m s) v = 0 := fun r v => by
    have havg_ind : ∀ s, avgAlt (Function.update r m s) v = avgAlt r v := fun s => by
      change (∫ t in (0 : ℝ)..1, gR (Function.update (Function.update r m s) m t) v) =
          ∫ t in (0 : ℝ)..1, gR (Function.update r m t) v
      simp only [Function.update_idem]
    change (∫ s in (0 : ℝ)..1, (gR (Function.update r m s) v - avgAlt (Function.update r m s) v)) =
        0
    simp_rw [havg_ind]
    rw [intervalIntegral.integral_sub ((hcont_s r v).intervalIntegrable 0 1)
      intervalIntegrable_const, intervalIntegral.integral_const]
    simp only [sub_zero, one_smul]; exact sub_self (avgAlt r v)
  have hδ_1per : ∀ r s v, δ (Function.update r m (s + 1)) v = δ (Function.update r m s) v := by
    intro r s v
    change gR (Function.update r m (s + 1)) v - avgAlt (Function.update r m (s + 1)) v =
      gR (Function.update r m s) v - avgAlt (Function.update r m s) v
    rw [h1per]
    congr 1
    change (∫ t in (0 : ℝ)..1, gR (Function.update (Function.update r m (s + 1)) m t) v) =
      ∫ t in (0 : ℝ)..1, gR (Function.update (Function.update r m s) m t) v
    simp only [Function.update_idem]
  -- Define `η r w := ∫ s₀ in 0.1, ∫ s in s₀.(r m), δ (update r m s) ![stdRealFrame m, w 0]`.
  let em := stdRealFrame m
  have hη_cont_s : ∀ r w, Continuous (fun s => δ (Function.update r m s) ![em, w]) := fun r w =>
    (hδ_cd ![em, w]).continuous.comp (continuous_const.update m continuous_id)
  let etaR : (Fin 4 → ℝ) → (ComplexTwo [⋀^Fin 1]→ₗ[ℝ] ℝ) := fun r =>
    { toFun := fun v =>
        ∫ s₀ in (0 : ℝ)..1, (∫ s in s₀..(r m), δ (Function.update r m s) ![em, v 0])
      map_update_add' := fun v i x y => by
        have hi : i = 0 := Subsingleton.elim i 0; subst hi
        simp only [Function.update_self]
        have hadd : ∀ s, δ (Function.update r m s) ![em, x + y] =
            δ (Function.update r m s) ![em, x] + δ (Function.update r m s) ![em, y] := fun s => by
          simpa [upd2_1] using (δ (Function.update r m s)).map_update_add ![em, x] 1 x y
        simp_rw [hadd]
        have h1 : ∀ s₀, (∫ s in s₀..(r m),
            (δ (Function.update r m s) ![em, x] + δ (Function.update r m s) ![em, y])) =
            (∫ s in s₀..(r m), δ (Function.update r m s) ![em, x]) +
            (∫ s in s₀..(r m), δ (Function.update r m s) ![em, y]) := fun s₀ =>
          intervalIntegral.integral_add ((hη_cont_s r x).intervalIntegrable _ _)
            ((hη_cont_s r y).intervalIntegrable _ _)
        simp_rw [h1]
        have hc_s0 : ∀ z, Continuous (fun s₀ =>
            ∫ s in s₀..(r m), δ (Function.update r m s) ![em, z]) := fun z => by
          have hc := (intervalIntegral.continuous_primitive
            (fun a b => (hη_cont_s r z).intervalIntegrable (μ := volume) a b) (r m)).neg
          exact hc.congr fun s₀ => (intervalIntegral.integral_symm (r m) s₀).symm
        exact intervalIntegral.integral_add ((hc_s0 x).intervalIntegrable 0 1)
          ((hc_s0 y).intervalIntegrable 0 1)
      map_update_smul' := fun v i c x => by
        have hi : i = 0 := Subsingleton.elim i 0; subst hi
        simp only [Function.update_self, smul_eq_mul]
        have hsm : ∀ s, δ (Function.update r m s) ![em, c • x] =
            c * δ (Function.update r m s) ![em, x] := fun s => by
          simpa [upd2_1] using (δ (Function.update r m s)).map_update_smul ![em, x] 1 c x
        simp_rw [hsm, intervalIntegral.integral_const_mul]
      map_eq_zero_of_eq' := fun _ i j _ hij => absurd (Subsingleton.elim i j) hij }
  have heta_rescale : ∀ r w,
      etaR r ![w] = ∫ s₀ in (0 : ℝ)..1,
        (r m - s₀) * ∫ t in (0 : ℝ)..1,
          δ (Function.update r m (s₀ + t * (r m - s₀))) ![em, w] := fun r w => by
    refine intervalIntegral.integral_congr fun s₀ _ => ?_
    by_cases hrm : r m - s₀ = 0
    · have heq : r m = s₀ := sub_eq_zero.1 hrm
      simp [heq]
    · have hsub := intervalIntegral.integral_comp_mul_add
        (fun s => δ (Function.update r m s) ![em, w]) hrm (a := 0) (b := 1)
      have hsub' : ∫ t in (0 : ℝ)..1, δ (Function.update r m ((r m - s₀) * t + s₀)) ![em, w] =
          (r m - s₀)⁻¹ • ∫ x in (r m - s₀) * 0 + s₀..(r m - s₀) * 1 + s₀,
            δ (Function.update r m x) ![em, w] :=
        intervalIntegral.integral_comp_mul_add (a := 0) (b := 1) (d := s₀) (fun s =>
          δ (Function.update r m s) ![em, w]) hrm
      have h0 : (r m - s₀) * 0 + s₀ = s₀ := by ring
      have h1 : (r m - s₀) * 1 + s₀ = r m := by ring
      rw [h0, h1, smul_eq_mul] at hsub'
      have _ := hsub
      change (∫ s in s₀..r m, δ (Function.update r m s) ![em, w]) = _
      rw [show ∫ s in s₀..r m, δ (Function.update r m s) ![em, w] =
        (r m - s₀) * ∫ t in (0 : ℝ)..1, δ (Function.update r m ((r m - s₀) * t + s₀)) ![em, w] by
        rw [hsub', ← mul_assoc, mul_inv_cancel₀ hrm, one_mul]]
      congr 1; refine intervalIntegral.integral_congr fun t _ => ?_
      congr 3; ring
  have heta_cd : ∀ v, ContDiff ℝ (⊤ : ℕ∞) (fun r => etaR r v) := fun v => by
    have hinner : ContDiff ℝ (⊤ : ℕ∞) (fun p : ((Fin 4 → ℝ) × ℝ) × ℝ =>
        δ (Function.update p.1.1 m (p.1.2 + p.2 * (p.1.1 m - p.1.2))) ![em, v 0]) := by
      refine (hδ_cd ![em, v 0]).comp (hupd_cd.comp (ContDiff.prodMk
        (contDiff_fst.comp contDiff_fst) ?_))
      exact (contDiff_snd.comp contDiff_fst).add
        (contDiff_snd.mul (((contDiff_apply ℝ ℝ m).comp (contDiff_fst.comp contDiff_fst)).sub
          (contDiff_snd.comp contDiff_fst)))
    -- Apply `contDiff_integral_unit` twice via rescaling:
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun q : (Fin 4 → ℝ) × ℝ =>
        (q.1 m - q.2) * ∫ t in (0 : ℝ)..1,
          δ (Function.update q.1 m (q.2 + t * (q.1 m - q.2))) ![em, v 0]) := by
      refine (((contDiff_apply ℝ ℝ m).comp contDiff_fst).sub contDiff_snd).mul ?_
      -- Rewrite `∫ t in 0.1` using `contDiff_integral_unit` on `ℝ⁴ × ℝ`:
      exact contDiff_integral_unit_prod _ hinner
    have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun r => ∫ s₀ in (0 : ℝ)..1, (r m - s₀) * ∫ t in (0 : ℝ)..1,
        δ (Function.update r m (s₀ + t * (r m - s₀))) ![em, v 0]) :=
      (contDiff_integral_unit _ h1).1
    have hfn2 : (fun r => etaR r v) =
        fun r => ∫ s₀ in (0 : ℝ)..1, (r m - s₀) *
          ∫ t in (0 : ℝ)..1, δ (Function.update r m (s₀ + t * (r m - s₀))) ![em, v 0] := by
      ext r
      have hv : v = ![v 0] := by ext i; rw [Subsingleton.elim i 0]; rfl
      exact (congrArg (etaR r) hv).trans (heta_rescale r (v 0))
    rwa [hfn2]
  have heta_per : IsLatPeriodic (fun u => etaR (complexTwoToR4 u)) := fun u n => by
    ext v
    let r := complexTwoToR4 u
    have hrn : complexTwoToR4 (u + latVec n) = r + fun a => (n a : ℝ) := by
      ext a
      have h1 := congrFun (r4CLE.symm.map_add u (latVec n)) a
      change complexTwoToR4 (u + latVec n) a = r a + complexTwoToR4 (latVec n) a at h1
      rwa [complexTwoToR4_latVec] at h1
    change etaR (complexTwoToR4 (u + latVec n)) v = etaR r v
    rw [hrn]
    refine intervalIntegral.integral_congr fun s₀ _ => ?_
    have hδ_sh : ∀ s, δ (Function.update (r + fun a => (n a : ℝ)) m s) ![em, v 0] =
        δ (Function.update r m (s - (n m : ℝ))) ![em, v 0] := fun s => by
      have hup : Function.update (r + fun a => (n a : ℝ)) m s =
          Function.update r m (s - (n m : ℝ)) + fun a => (n a : ℝ) := by
        ext a; by_cases h : a = m
        · subst h; simp
        · simp [Function.update_of_ne h]
      have havg_sh : avgAlt (Function.update r m (s - (n m : ℝ)) + fun a => (n a : ℝ)) =
          avgAlt (Function.update r m (s - (n m : ℝ))) := by
        have := havg_per (r4ToComplexTwo (Function.update r m (s - (n m : ℝ)))) n
        have h1 : complexTwoToR4 (r4ToComplexTwo (Function.update r m (s - (n m : ℝ))) + latVec n) =
            Function.update r m (s - (n m : ℝ)) + fun a => (n a : ℝ) := by
          change r4CLE.symm (r4CLE _ + r4CLE (fun a => (n a : ℝ))) = _
          rw [← r4CLE.map_add, r4CLE.symm_apply_apply]
        have h2 : complexTwoToR4 (r4ToComplexTwo (Function.update r m (s - (n m : ℝ)))) =
            Function.update r m (s - (n m : ℝ)) := r4CLE.left_inv _
        dsimp only at this; rwa [h1, h2] at this
      change gR _ _ - avgAlt _ _ = gR _ _ - avgAlt _ _
      rw [hup, hgR_per, havg_sh]
    simp_rw [hδ_sh, sub_eq_add_neg]
    rw [intervalIntegral.integral_comp_add_right
      (fun s => δ (Function.update r m s) ![em, v 0]) (-(n m : ℝ))]
    simp only [Pi.add_apply, add_neg_cancel_right]
    have hfp : Function.Periodic (fun s => δ (Function.update r m s) ![em, v 0]) 1 :=
      fun s => hδ_1per r s ![em, v 0]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      ((hη_cont_s r (v 0)).intervalIntegrable (μ := volume) (s₀ + -(n m : ℝ)) s₀)
      ((hη_cont_s r (v 0)).intervalIntegrable (μ := volume) s₀ (r m))
    rw [← hsplit]
    suffices hz : ∫ s in (s₀ + -(n m : ℝ))..s₀, δ (Function.update r m s) ![em, v 0] = 0 by
      rw [hz, zero_add]
    have hzn : ∀ k : ℤ, ∫ s in (s₀ + (k : ℝ))..s₀,
        δ (Function.update r m s) ![em, v 0] = 0 := fun k => by
      have h1 : ∫ s in (0 : ℝ)..(1 : ℝ), δ (Function.update r m s) ![em, v 0] = 0 :=
        hδ_int0 r ![em, v 0]
      rw [intervalIntegral.integral_symm]; apply neg_eq_zero.2
      have hper1 : ∀ a : ℝ, ∫ s in a..(a + 1), δ (Function.update r m s) ![em, v 0] = 0 := by
        intro a; exact (periodic_unit_integral _ (hη_cont_s r (v 0)) hfp a).trans h1
      induction k using Int.induction_on with
      | zero => simp
      | succ k ih =>
        push_cast
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          ((hη_cont_s r (v 0)).intervalIntegrable (μ := volume) s₀ (s₀ + (k : ℝ)))
          ((hη_cont_s r (v 0)).intervalIntegrable (μ := volume) (s₀ + (k : ℝ))
            (s₀ + (k : ℝ) + 1))
        have hp := hper1 (s₀ + (k : ℝ))
        have hsum : (∫ x in s₀..(s₀ + (k : ℝ)), δ (Function.update r m x) ![em, v 0]) +
            (∫ x in (s₀ + (k : ℝ))..(s₀ + (k : ℝ) + 1), δ (Function.update r m x) ![em, v 0]) = 0 :=
          by exact (congrArg₂ (· + ·) ih hp).trans (add_zero 0)
        rw [show s₀ + ((k : ℝ) + 1) = s₀ + (k : ℝ) + 1 by ring]
        exact hadj.symm.trans hsum
      | pred k ih =>
        push_cast at ih ⊢
        have hp := hper1 (s₀ + (-(k : ℝ) - 1))
        rw [show s₀ + (-(k : ℝ) - 1) + 1 = s₀ + -(k : ℝ) by ring] at hp
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          ((hη_cont_s r (v 0)).intervalIntegrable (μ := volume) s₀ (s₀ + (-(k : ℝ) - 1)))
          ((hη_cont_s r (v 0)).intervalIntegrable (μ := volume) (s₀ + (-(k : ℝ) - 1))
            (s₀ + -(k : ℝ)))
        have h1 : (∫ x in s₀..(s₀ + (-(k : ℝ) - 1)),
            δ (Function.update r m x) ![em, v 0]) + 0 = 0 :=
          (congrArg (_ + ·) hp.symm).trans (hadj.trans ih)
        rwa [add_zero] at h1
    simpa using hzn (-n m)
  let η : SmoothForm Torus2 1 := mkTorusForm (fun u => etaR (complexTwoToR4 u)) heta_per
    fun v => (heta_cd v).comp r4CLE.symm.contDiff
  let dη : SmoothForm Torus2 2 := mkTorusForm (fun u => δ (complexTwoToR4 u))
    (fun u n => by
      ext v; show gR (complexTwoToR4 (u + latVec n)) v - avgAlt (complexTwoToR4 (u + latVec n)) v =
        _
      have hg : gR (complexTwoToR4 (u + latVec n)) v = gR (complexTwoToR4 u) v := by
        change γ.toFun (tmk (r4ToComplexTwo (complexTwoToR4 (u + latVec n)))) v =
          γ.toFun (tmk (r4ToComplexTwo (complexTwoToR4 u))) v
        have hrr : ∀ z, r4ToComplexTwo (complexTwoToR4 z) = z := r4CLE.right_inv
        rw [hrr, hrr, tmk_add_latVec]
      rw [hg, congrFun (congrArg DFunLike.coe (havg_per u n)) v]; rfl)
    fun v => (hδ_cd v).comp r4CLE.symm.contDiff
  -- Closedness of `gR`, `γ'`, and `δ` in `ℝ⁴` coordinates:
  have hpart_eq : ∀ (F : ComplexTwo → ℝ), ContDiff ℝ (⊤ : ℕ∞) F →
      ∀ (r : Fin 4 → ℝ) (a : Fin 4),
        fderiv ℝ F (r4ToComplexTwo r) (stdRealFrame a) =
          fderiv ℝ (F ∘ r4ToComplexTwo) r (Pi.single a 1) := by
    intro F hF r a
    have h1 : fderiv ℝ (F ∘ r4ToComplexTwo) r =
        (fderiv ℝ F (r4ToComplexTwo r)).comp r4CLE.toContinuousLinearMap :=
      (((hF.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp r
        r4CLE.hasFDerivAt).fderiv
    rw [h1, ContinuousLinearMap.comp_apply]
    congr 1; apply r4CLE.symm.injective; ext b
    change complexTwoToR4 (stdRealFrame a) b = complexTwoToR4 (r4ToComplexTwo (Pi.single a 1)) b
    rw [show complexTwoToR4 (r4ToComplexTwo (Pi.single a 1)) b =
      (Pi.single a (1 : ℝ) : Fin 4 → ℝ) b from congrFun (r4CLE.left_inv _) b,
      complexTwoToR4_stdRealFrame]
    by_cases h : a = b
    · subst h; simp
    · simp [h]
  have hcl_gR : ∀ (r : Fin 4 → ℝ) (v₀ v₁ v₂ : ComplexTwo),
      fderiv ℝ (fun r' => gR r' ![v₁, v₂]) r (complexTwoToR4 v₀) -
      fderiv ℝ (fun r' => gR r' ![v₀, v₂]) r (complexTwoToR4 v₁) +
      fderiv ℝ (fun r' => gR r' ![v₀, v₁]) r (complexTwoToR4 v₂) = 0 := by
    intro r v₀ v₁ v₂
    have h0 := (isClosedForm_torus_iff γ).1 hγ (r4ToComplexTwo r) ![v₀, v₁, v₂]
    rw [Fin.sum_univ_three] at h0; simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h0
    have hr0 : Fin.removeNth (0 : Fin 3) ![v₀, v₁, v₂] = ![v₁, v₂] := by ext i; fin_cases i <;> rfl
    have hr1 : Fin.removeNth (1 : Fin 3) ![v₀, v₁, v₂] = ![v₀, v₂] := by ext i; fin_cases i <;> rfl
    have hr2 : Fin.removeNth (2 : Fin 3) ![v₀, v₁, v₂] = ![v₀, v₁] := by ext i; fin_cases i <;> rfl
    rw [hr0, hr1, hr2] at h0
    have hch : ∀ w z, fderiv ℝ (fun r' => gR r' w) r (complexTwoToR4 z) =
        fderiv ℝ (fun u' => γ.toFun (tmk u') w) (r4ToComplexTwo r) z := fun w z => by
      have h1 :=
          (((torusForm_smooth γ w).differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp
        r r4CLE.hasFDerivAt).fderiv
      have h1v := congrFun (congrArg DFunLike.coe h1) (complexTwoToR4 z)
      refine h1v.trans ?_
      change fderiv ℝ (fun u' =>
          γ.toFun (tmk u') w) (r4ToComplexTwo r) (r4ToComplexTwo (complexTwoToR4 z)) = _
      rw [show r4ToComplexTwo (complexTwoToR4 z) = z from r4CLE.right_inv z]
    rw [hch, hch, hch]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0
    norm_num at h0
    linarith
  have hfderiv_avg : ∀ (r dr : Fin 4 → ℝ) v,
      fderiv ℝ (fun r' => avgAlt r' v) r dr =
        (if dr m = 0 then ∫ s in (0 : ℝ)..1,
          fderiv ℝ (fun r' => gR r' v) (Function.update r m s) dr
        else ∫ s in (0 : ℝ)..1,
          fderiv ℝ (fun r' => gR r' v) (Function.update r m s) (Function.update dr m 0)) := by
    intro r dr v
    have h1 := (contDiff_integral_unit (fun r' s => gR (Function.update r' m s) v)
      ((hgR_cd v).comp hupd_cd)).2 r dr
    have hinner : ∀ s, fderiv ℝ (fun r' => gR (Function.update r' m s) v) r dr =
        fderiv ℝ (fun r' => gR r' v) (Function.update r m s) (Function.update dr m 0) := fun s => by
      have hupd_fd := hasFDerivAt_update_zero m r s
      have hg_fd := ((hgR_cd v).differentiable (by norm_num)).differentiableAt.hasFDerivAt
        (x := Function.update r m s)
      exact congrFun (congrArg DFunLike.coe (hg_fd.comp r hupd_fd).fderiv) dr
    change fderiv ℝ (fun r' => ∫ s in (0 : ℝ)..1, gR (Function.update r' m s) v) r dr = _
    rw [h1]; simp_rw [hinner]
    split_ifs with h0
    · have : Function.update dr m 0 = dr := by
        ext a; by_cases h : a = m <;> [subst h; skip] <;> simp [Function.update_of_ne, *]
      rw [this]
    · rfl
  have hfderiv_avg' : ∀ (r dr : Fin 4 → ℝ) v,
      fderiv ℝ (fun r' => avgAlt r' v) r dr =
        ∫ s in (0 : ℝ)..1, fderiv ℝ (fun r' => gR r' v) (Function.update r m s) dr := by
    intro r dr v
    have h1 : fderiv ℝ (fun r' => avgAlt r' v) r dr =
        ∫ s in (0 : ℝ)..1,
          fderiv ℝ (fun r' => gR r' v) (Function.update r m s) (Function.update dr m 0) := by
      have := hfderiv_avg r dr v
      split_ifs at this with h0
      · have heq : Function.update dr m 0 = dr := by
          ext a; by_cases h : a = m <;> [subst h; skip] <;> simp [Function.update_of_ne, *]
        rwa [heq]
      · exact this
    rw [h1]
    have hsplit_dr : dr = Function.update dr m 0 + (dr m) • Pi.single m 1 := by
      ext a; by_cases h : a = m
      · subst h; simp
      · simp [Function.update_of_ne h, Pi.single_eq_of_ne h]
    have hzero_m : ∫ s in (0 : ℝ)..1,
        fderiv ℝ (fun r' => gR r' v) (Function.update r m s) (Pi.single m 1) = 0 := by
      have hhd : ∀ s, HasDerivAt (fun t => gR (Function.update r m t) v)
          (fderiv ℝ (fun r' => gR r' v) (Function.update r m s) (Pi.single m 1)) s := fun s => by
        have hlin : HasDerivAt (fun t : ℝ => Function.update r m t) (Pi.single m 1) s :=
            hasDerivAt_update_fin4 _ _ _
        exact (((hgR_cd v).differentiable (by
            norm_num)).differentiableAt.hasFDerivAt).comp_hasDerivAt
          s hlin
      have hc : Continuous (fun s =>
          fderiv ℝ (fun r' => gR r' v) (Function.update r m s) (Pi.single m 1)) :=
        (((hgR_cd v).fderiv_right (m := (⊤ : ℕ∞)) (by norm_num)).clm_apply
          contDiff_const).continuous.comp (continuous_const.update m continuous_id)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hhd s)
        (hc.intervalIntegrable 0 1)]
      have := h1per r 0 v; simp only [zero_add] at this; exact sub_eq_zero.2 this
    have hci : ∀ d, Continuous (fun s =>
        fderiv ℝ (fun r' => gR r' v) (Function.update r m s) d) := fun d =>
      (((hgR_cd v).fderiv_right (m := (⊤ : ℕ∞)) (by norm_num)).clm_apply
        contDiff_const).continuous.comp (continuous_const.update m continuous_id)
    conv_rhs => rw [hsplit_dr]
    simp only [map_add, map_smul, smul_eq_mul]
    rw [intervalIntegral.integral_add (f := fun s => fderiv ℝ (fun r' =>
        gR r' v) (Function.update r m s) (Function.update dr m 0))
        (g := fun s => dr m * fderiv ℝ (fun r' => gR r' v) (Function.update r m s) (Pi.single m 1))
        ((hci _).intervalIntegrable 0 1)
        ((continuous_const.mul (hci _)).intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, hzero_m, mul_zero, add_zero]
  have hγ'_closed : IsClosedForm Torus2 γ' := by
    rw [isClosedForm_torus_iff]; intro u v
    let r := complexTwoToR4 u
    have hch : ∀ w z, fderiv ℝ (fun u' => avgAlt (complexTwoToR4 u') w) u z =
        fderiv ℝ (fun r' => avgAlt r' w) r (complexTwoToR4 z) := fun w z =>
      congrFun (congrArg DFunLike.coe
        ((((havg_cd w).differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp
          u r4CLE.symm.hasFDerivAt).fderiv)) z
    rw [Fin.sum_univ_three]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
      even_two, Even.neg_pow, one_pow, one_mul, neg_one_mul]
    change fderiv ℝ (fun u' => avgAlt (complexTwoToR4 u') (Fin.removeNth 0 v)) u (v 0) +
      -(fderiv ℝ (fun u' => avgAlt (complexTwoToR4 u') (Fin.removeNth 1 v)) u (v 1)) +
      fderiv ℝ (fun u' => avgAlt (complexTwoToR4 u') (Fin.removeNth 2 v)) u (v 2) = 0
    have hr0 : Fin.removeNth (0 : Fin 3) v = ![v 1, v 2] := by ext i; fin_cases i <;> rfl
    have hr1 : Fin.removeNth (1 : Fin 3) v = ![v 0, v 2] := by ext i; fin_cases i <;> rfl
    have hr2 : Fin.removeNth (2 : Fin 3) v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
    rw [hr0, hr1, hr2, hch, hch, hch, hfderiv_avg', hfderiv_avg', hfderiv_avg']
    have hci : ∀ w d, Continuous (fun s =>
        fderiv ℝ (fun r' => gR r' w) (Function.update r m s) d) := fun w d =>
      (((hgR_cd w).fderiv_right (m := (⊤ : ℕ∞)) (by norm_num)).clm_apply
        contDiff_const).continuous.comp (continuous_const.update m continuous_id)
    have hsub := (intervalIntegral.integral_sub
      ((hci ![v 1, v 2] (complexTwoToR4 (v 0))).intervalIntegrable (μ := volume) 0 1)
      ((hci ![v 0, v 2] (complexTwoToR4 (v 1))).intervalIntegrable (μ := volume) 0 1)).symm
    have hadd := (intervalIntegral.integral_add
      (f := fun s => fderiv ℝ (fun r' => gR r' ![v 1, v 2]) (Function.update r m s)
          (complexTwoToR4 (v 0)) -
        fderiv ℝ (fun r' => gR r' ![v 0, v 2]) (Function.update r m s)
          (complexTwoToR4 (v 1)))
      (((hci ![v 1, v 2] (complexTwoToR4 (v 0))).sub
        (hci ![v 0, v 2] (complexTwoToR4 (v 1)))).intervalIntegrable (μ := volume) 0 1)
      ((hci ![v 0, v 1] (complexTwoToR4 (v 2))).intervalIntegrable (μ := volume) 0 1)).symm
    have hint0 : ∫ s in (0 : ℝ)..1,
        (fderiv ℝ (fun r' => gR r' ![v 1, v 2]) (Function.update r m s) (complexTwoToR4 (v 0)) -
         fderiv ℝ (fun r' => gR r' ![v 0, v 2]) (Function.update r m s) (complexTwoToR4 (v 1)) +
         fderiv ℝ (fun r' => gR r' ![v 0, v 1]) (Function.update r m s) (complexTwoToR4 (v 2))) =
           0 := by
      simp_rw [hcl_gR]; exact intervalIntegral.integral_zero
    linarith
  have hdη : IsExtDeriv Torus2 η dη := by
    rw [isExtDeriv_torus_iff]; intro u v
    let r := complexTwoToR4 u
    -- Partial derivative of `etaR r' ![w]` along `dr`:
    have heta_fd : ∀ (w : ComplexTwo) (a : Fin 4),
        fderiv ℝ (fun r' => etaR r' ![w]) r (Pi.single a 1) =
          if a = m then δ r ![em, w]
          else ∫ s₀ in (0 : ℝ)..1, ∫ s in s₀..(r m),
            fderiv ℝ (fun r' => δ r' ![em, w]) (Function.update r m s) (Pi.single a 1) := by
      intro w a
      by_cases ham : a = m
      · subst ham; rw [if_pos rfl]
        have hhd : HasDerivAt (fun t => etaR (Function.update r a t) ![w])
            (δ r ![em, w]) (r a) := by
          have hfn : (fun t => etaR (Function.update r a t) ![w]) =
              fun t => (∫ s₀ in (0 : ℝ)..1, ∫ s in s₀..(r a), δ (Function.update r a s) ![em, w]) +
                ∫ s in (r a)..t, δ (Function.update r a s) ![em, w] := by
            ext t
            show (∫ s₀ in (0 : ℝ)..1, ∫ s in s₀..((Function.update r a t) a),
              δ (Function.update (Function.update r a t) a s) ![em, w]) = _
            simp only [Function.update_self, Function.update_idem]
            have hadj : ∀ s₀, (∫ s in s₀..t, δ (Function.update r a s) ![em, w]) =
                (∫ s in s₀..(r a), δ (Function.update r a s) ![em, w]) +
                (∫ s in (r a)..t, δ (Function.update r a s) ![em, w]) := fun s₀ =>
              (intervalIntegral.integral_add_adjacent_intervals
                ((hη_cont_s r w).intervalIntegrable s₀ (r a))
                ((hη_cont_s r w).intervalIntegrable (r a) t)).symm
            refine (intervalIntegral.integral_congr fun s₀ _ => hadj s₀).trans ?_
            have hc0 : Continuous (fun s₀ =>
                ∫ s in s₀..(r a), δ (Function.update r a s) ![em, w]) := by
              have hc := (intervalIntegral.continuous_primitive
                (fun x y => (hη_cont_s r w).intervalIntegrable (μ := volume) x y) (r a)).neg
              exact hc.congr fun s₀ => (intervalIntegral.integral_symm (r a) s₀).symm
            rw [intervalIntegral.integral_add (hc0.intervalIntegrable 0 1)
              intervalIntegrable_const, intervalIntegral.integral_const]; simp
          rw [hfn]
          have hftc := intervalIntegral.integral_hasStrictDerivAt_right
            ((hη_cont_s r w).intervalIntegrable (r a) (r a))
            ((hη_cont_s r w).stronglyMeasurableAtFilter volume (nhds (r a)))
            (hη_cont_s r w).continuousAt
          have hca := (hftc.hasDerivAt).const_add
            (∫ s₀ in (0 : ℝ)..1, ∫ s in s₀..(r a), δ (Function.update r a s) ![em, w])
          simpa [Function.update_eq_self] using hca
        have hlin : HasDerivAt (fun t : ℝ => Function.update r a t) (Pi.single a 1) (r a) :=
            hasDerivAt_update_fin4 _ _ _
        have hch := (((heta_cd ![w]).differentiable (by norm_num)).differentiableAt
          (x := Function.update r a (r a))).hasFDerivAt.comp_hasDerivAt (r a) hlin
        simp only [Function.update_eq_self] at hch
        exact hch.unique hhd
      · rw [if_neg ham]
        -- Compute directional derivative along `t ↦ Function.update r a t` with `r m` fixed.
        have h1 : ∀ s₀ : ℝ, HasDerivAt
            (fun t : ℝ => ∫ s in s₀..(r m),
              δ (Function.update (Function.update r a t) m s) ![em, w])
            (∫ s in s₀..(r m),
              fderiv ℝ (fun r' => δ r' ![em, w]) (Function.update r m s) (Pi.single a 1))
            (r a) := fun s₀ => by
          by_cases hrm : r m - s₀ = 0
          · have heq : r m = s₀ := sub_eq_zero.1 hrm; simp [heq, hasDerivAt_const]
          · let H : (Fin 4 → ℝ) → ℝ → ℝ := fun r' τ =>
              (r m - s₀) * δ (Function.update r' m (s₀ + τ * (r m - s₀))) ![em, w]
            have hH : ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin 4 → ℝ) × ℝ => H p.1 p.2) :=
              contDiff_const.mul ((hδ_cd ![em, w]).comp (hupd_cd.comp
                ((contDiff_fst).prodMk (contDiff_const.add (contDiff_snd.mul contDiff_const)))))
            have hfd := (contDiff_integral_unit H hH).2 r (Pi.single a 1)
            have hlin : HasDerivAt (fun t : ℝ => Function.update r a t) (Pi.single a 1) (r a) :=
                hasDerivAt_update_fin4 _ _ _
            have hcomp := (((contDiff_integral_unit H hH).1.differentiable
              (by norm_num)).differentiableAt (x :=
                Function.update r a (r a))).hasFDerivAt.comp_hasDerivAt (r a) hlin
            simp only [Function.update_eq_self] at hcomp
            have heq_f : (fun t : ℝ => ∫ τ in (0 : ℝ)..1, H (Function.update r a t) τ) =
                fun t => ∫ s in s₀..(r m),
                  δ (Function.update (Function.update r a t) m s) ![em, w] := by
              ext t; simp only [H, intervalIntegral.integral_const_mul]
              exact (integral_rescale_unit (fun s =>
                  δ (Function.update (Function.update r a t) m s) ![em, w]) hrm).symm
            have heq_d : fderiv ℝ (fun r' => ∫ τ in (0 : ℝ)..1, H r' τ) r (Pi.single a 1) =
                ∫ s in s₀..(r m),
                  fderiv ℝ (fun r' => δ r' ![em, w]) (Function.update r m s) (Pi.single a 1) := by
              rw [hfd]
              have hin : ∀ τ, fderiv ℝ (fun r' => H r' τ) r (Pi.single a 1) =
                  (r m - s₀) * fderiv ℝ (fun r' => δ r' ![em, w])
                    (Function.update r m (s₀ + τ * (r m - s₀))) (Pi.single a 1) := fun τ => by
                let s := s₀ + τ * (r m - s₀)
                have hup := hasFDerivAt_update_zero m r s
                have hd := ((((hδ_cd ![em, w]).differentiable
                  (by norm_num)).differentiableAt.hasFDerivAt.comp r hup).const_mul
                  (r m - s₀)).fderiv
                refine (congrFun (congrArg DFunLike.coe hd) (Pi.single a 1)).trans ?_
                simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
                congr 2; ext b; by_cases h : b = m
                · subst h; simp [Ne.symm ham]
                · simp [Function.update_of_ne h]
              simp_rw [hin, intervalIntegral.integral_const_mul]
              exact (integral_rescale_unit (fun s => fderiv ℝ (fun r' => δ r' ![em,
                  w]) (Function.update r m s) (Pi.single a 1)) hrm).symm
            rw [← heq_f, ← heq_d]; exact hcomp
        -- Integrate `s₀ ∈ [0, 1]` using `contDiff_integral_unit`:
        let K : (Fin 4 → ℝ) → ℝ → ℝ := fun r' s₀ =>
          ∫ s in s₀..(r m), δ (Function.update r' m s) ![em, w]
        have hK : ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin 4 → ℝ) × ℝ => K p.1 p.2) := by
          have hresc : (fun p : (Fin 4 → ℝ) × ℝ => K p.1 p.2) =
              fun p => (r m - p.2) * ∫ τ in (0 : ℝ)..1,
                δ (Function.update p.1 m (p.2 + τ * (r m - p.2))) ![em, w] := by
            ext ⟨r', s₀⟩
            by_cases hrm : r m - s₀ = 0
            · simp [K, sub_eq_zero.1 hrm]
            · have hsub := intervalIntegral.integral_comp_mul_add
                (fun s => δ (Function.update r' m s) ![em, w]) hrm (a := 0) (b := 1)
              have hsub' : ∫ τ in (0 : ℝ)..1, δ (Function.update r' m ((r m - s₀) * τ + s₀)) ![em,
                  w] =
                  (r m - s₀)⁻¹ • ∫ x in (r m - s₀) * 0 + s₀..(r m - s₀) * 1 + s₀,
                    δ (Function.update r' m x) ![em, w] :=
                intervalIntegral.integral_comp_mul_add (a := 0) (b := 1) (d := s₀) (fun s =>
                  δ (Function.update r' m s) ![em, w]) hrm
              have _ := hsub
              have h0 : (r m - s₀) * 0 + s₀ = s₀ := by ring
              have h1 : (r m - s₀) * 1 + s₀ = r m := by ring
              rw [h0, h1, smul_eq_mul] at hsub'
              have heq' : ∫ x in s₀..r m, δ (Function.update r' m x) ![em, w] =
                  (r m - s₀) * ∫ τ in (0 : ℝ)..1, δ (Function.update r' m ((r m - s₀) * τ +
                    s₀)) ![em, w] := by
                rw [hsub', ← mul_assoc, mul_inv_cancel₀ hrm, one_mul]
              simp only [K, heq']; congr 1
              exact intervalIntegral.integral_congr fun τ _ => by congr 3; ring
          rw [hresc]
          refine (contDiff_const.sub contDiff_snd).mul ?_
          have hG : ContDiff ℝ (⊤ : ℕ∞) (fun p : ((Fin 4 → ℝ) × ℝ) × ℝ =>
              δ (Function.update p.1.1 m (p.1.2 + p.2 * (r m - p.1.2))) ![em, w]) :=
            (hδ_cd ![em, w]).comp (hupd_cd.comp ((contDiff_fst.comp contDiff_fst).prodMk
              ((contDiff_snd.comp contDiff_fst).add (contDiff_snd.mul
                (contDiff_const.sub (contDiff_snd.comp contDiff_fst))))))
          exact contDiff_integral_unit_prod
            (fun q τ => δ (Function.update q.1 m (q.2 + τ * (r m - q.2))) ![em, w]) hG
        have hKfd := (contDiff_integral_unit K hK).2 r (Pi.single a 1)
        have hsame : ∀ t, etaR (Function.update r a t) ![w] =
            ∫ s₀ in (0 : ℝ)..1, K (Function.update r a t) s₀ := fun t => by
          refine intervalIntegral.integral_congr fun s₀ _ => ?_
          change (∫ s in s₀..(Function.update r a t m),
              δ (Function.update (Function.update r a t) m s) ![em, w]) = _
          rw [Function.update_of_ne (Ne.symm ham)]
        have hlin : HasDerivAt (fun t : ℝ => Function.update r a t) (Pi.single a 1) (r a) :=
            hasDerivAt_update_fin4 _ _ _
        have hd1 := (((heta_cd ![w]).differentiable (by norm_num)).differentiableAt
          (x := Function.update r a (r a))).hasFDerivAt.comp_hasDerivAt (r a) hlin
        have hd2 := (((contDiff_integral_unit K hK).1.differentiable
          (by norm_num)).differentiableAt (x :=
            Function.update r a (r a))).hasFDerivAt.comp_hasDerivAt (r a) hlin
        simp only [Function.update_eq_self] at hd1 hd2
        have heq12 : fderiv ℝ (fun r' => etaR r' ![w]) r (Pi.single a 1) =
            fderiv ℝ (fun r' => ∫ s₀ in (0 : ℝ)..1, K r' s₀) r (Pi.single a 1) :=
          hd1.unique (by
            have hfn12 : ((fun r' => ∫ s in (0 : ℝ)..1, K r' s) ∘ Function.update r a) =
                ((fun r' => etaR r' ![w]) ∘ Function.update r a) :=
              funext fun t => (hsame t).symm
            rwa [hfn12] at hd2)
        rw [heq12, hKfd]
        refine intervalIntegral.integral_congr fun s₀ _ => ?_
        have hKs0 : ContDiff ℝ (⊤ : ℕ∞) (fun r' => K r' s₀) :=
          hK.comp (contDiff_id.prodMk (contDiff_const (c := s₀)))
        have hdK := ((hKs0.differentiable (by norm_num)).differentiableAt
          (x := Function.update r a (r a))).hasFDerivAt.comp_hasDerivAt (r a) hlin
        simp only [Function.update_eq_self] at hdK
        exact hdK.unique (h1 s₀)
    -- Verify on pairs `(stdRealFrame a, stdRealFrame b)` and extend by bilinearity.
    have hcl_δ : ∀ (r' : Fin 4 → ℝ) (a b : Fin 4),
        fderiv ℝ (fun q => δ q ![em, stdRealFrame b]) r' (Pi.single a 1) -
        fderiv ℝ (fun q => δ q ![em, stdRealFrame a]) r' (Pi.single b 1) =
        fderiv ℝ (fun q => δ q ![stdRealFrame a, stdRealFrame b]) r' (Pi.single m 1) := by
      intro r' a b
      have h0 : fderiv ℝ (fun q => δ q ![stdRealFrame a, stdRealFrame b]) r'
            (complexTwoToR4 em) -
          fderiv ℝ (fun q => δ q ![em, stdRealFrame b]) r' (complexTwoToR4 (stdRealFrame a)) +
          fderiv ℝ (fun q => δ q ![em, stdRealFrame a]) r' (complexTwoToR4 (stdRealFrame b)) = 0 :=
            by
        have hg0 := hcl_gR r' em (stdRealFrame a) (stdRealFrame b)
        have ha0 : fderiv ℝ (fun q => avgAlt q ![stdRealFrame a, stdRealFrame b]) r'
              (complexTwoToR4 em) -
            fderiv ℝ (fun q => avgAlt q ![em, stdRealFrame b]) r'
              (complexTwoToR4 (stdRealFrame a)) +
            fderiv ℝ (fun q => avgAlt q ![em, stdRealFrame a]) r'
              (complexTwoToR4 (stdRealFrame b)) = 0 := by
          have hci : ∀ w d, Continuous (fun s =>
              fderiv ℝ (fun q => gR q w) (Function.update r' m s) d) := fun w d =>
            (((hgR_cd w).fderiv_right (m := (⊤ : ℕ∞)) (by norm_num)).clm_apply
              contDiff_const).continuous.comp (continuous_const.update m continuous_id)
          rw [hfderiv_avg', hfderiv_avg', hfderiv_avg',
            ← intervalIntegral.integral_sub ((hci _ _).intervalIntegrable 0 1)
              ((hci _ _).intervalIntegrable 0 1),
            ← intervalIntegral.integral_add (f := fun s => fderiv ℝ (fun r' =>
              gR r' ![stdRealFrame a,
              stdRealFrame b]) (Function.update r' m s) (complexTwoToR4 em) - fderiv ℝ (fun r' =>
              gR r' ![em,
              stdRealFrame b]) (Function.update r' m s) (complexTwoToR4 (stdRealFrame a))) (((hci _
              _).sub (hci _ _)).intervalIntegrable 0 1) ((hci _ _).intervalIntegrable 0 1)]
          simp_rw [hcl_gR]; exact intervalIntegral.integral_zero
        have hfd_sub : ∀ w d, fderiv ℝ (fun q => δ q w) r' d =
            fderiv ℝ (fun q => gR q w) r' d - fderiv ℝ (fun q => avgAlt q w) r' d := fun w d => by
          have hsub := (((hgR_cd w).differentiable (by norm_num)).differentiableAt (x :=
              r')).hasFDerivAt.sub
            (((havg_cd w).differentiable (by norm_num)).differentiableAt (x := r')).hasFDerivAt
          exact congrFun (congrArg DFunLike.coe hsub.fderiv) d
        rw [hfd_sub, hfd_sub, hfd_sub]; linarith
      have hsf : ∀ d : Fin 4, complexTwoToR4 (stdRealFrame d) = Pi.single d 1 := fun d => by
        ext c; rw [complexTwoToR4_stdRealFrame]
        by_cases h : d = c <;> [subst h; skip] <;> simp [*]
      simp only [em, hsf] at h0; linarith
    have hbasis_eq : ∀ a b : Fin 4,
        fderiv ℝ (fun r' => etaR r' ![stdRealFrame b]) r (Pi.single a 1) -
        fderiv ℝ (fun r' => etaR r' ![stdRealFrame a]) r (Pi.single b 1) =
        δ r ![stdRealFrame a, stdRealFrame b] := by
      intro a b
      rw [heta_fd (stdRealFrame b) a, heta_fd (stdRealFrame a) b]
      by_cases ham : a = m
      · subst ham; rw [if_pos rfl]
        by_cases hbm : b = a
        · subst hbm; rw [if_pos rfl, sub_self]
          exact ((δ r).map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by omega)).symm
        · rw [if_neg hbm]
          have h0 : ∀ q, δ q ![em, em] = 0 := fun q =>
            (δ q).map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by omega)
          simp [em, h0]
      · rw [if_neg ham]
        by_cases hbm : b = m
        · subst hbm; rw [if_pos rfl]
          have h0 : ∀ q, δ q ![em, em] = 0 := fun q =>
            (δ q).map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by omega)
          have hsk : δ r ![stdRealFrame a, em] = -δ r ![em, stdRealFrame a] := by
            have := (δ r).map_swap ![em, stdRealFrame a] (show (0 : Fin 2) ≠ 1 by omega)
            convert this using 2; ext i; fin_cases i <;> rfl
          simp [em, h0, hsk]
        · rw [if_neg hbm]
          have hci : ∀ w d, Continuous (fun s =>
              fderiv ℝ (fun q => δ q w) (Function.update r m s) d) := fun w d =>
            (((hδ_cd w).fderiv_right (m := (⊤ : ℕ∞)) (by norm_num)).clm_apply
              contDiff_const).continuous.comp (continuous_const.update m continuous_id)
          have hftc : ∀ s₀,
              (∫ s in s₀..(r m), fderiv ℝ (fun q => δ q ![em, stdRealFrame b])
                (Function.update r m s) (Pi.single a 1)) -
              (∫ s in s₀..(r m), fderiv ℝ (fun q => δ q ![em, stdRealFrame a])
                (Function.update r m s) (Pi.single b 1)) =
              δ r ![stdRealFrame a, stdRealFrame b] -
                δ (Function.update r m s₀) ![stdRealFrame a, stdRealFrame b] := fun s₀ => by
            rw [← intervalIntegral.integral_sub ((hci _ _).intervalIntegrable _ _)
              ((hci _ _).intervalIntegrable _ _)]
            simp_rw [hcl_δ]
            have hhd : ∀ s, HasDerivAt
                (fun t => δ (Function.update r m t) ![stdRealFrame a, stdRealFrame b])
                (fderiv ℝ (fun q => δ q ![stdRealFrame a, stdRealFrame b])
                  (Function.update r m s) (Pi.single m 1)) s := fun s => by
              have hlin : HasDerivAt (fun t : ℝ => Function.update r m t) (Pi.single m 1) s :=
                  hasDerivAt_update_fin4 _ _ _
              exact (((hδ_cd _).differentiable
                (by norm_num)).differentiableAt.hasFDerivAt).comp_hasDerivAt s hlin
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hhd s)
              ((hci _ _).intervalIntegrable _ _), Function.update_eq_self]
          have hc0 : ∀ w d, Continuous (fun s₀ =>
              ∫ s in s₀..(r m), fderiv ℝ (fun q => δ q w) (Function.update r m s) d) :=
            fun w d => by
              have hc := (intervalIntegral.continuous_primitive
                (fun x y => (hci w d).intervalIntegrable (μ := volume) x y) (r m)).neg
              exact hc.congr fun s₀ => (intervalIntegral.integral_symm (r m) s₀).symm
          rw [← intervalIntegral.integral_sub ((hc0 _ _).intervalIntegrable 0 1)
            ((hc0 _ _).intervalIntegrable 0 1)]
          simp_rw [hftc]
          rw [intervalIntegral.integral_sub (f := fun _ => δ r ![stdRealFrame a, stdRealFrame b])
            (g := fun s => δ (Function.update r m s) ![stdRealFrame a, stdRealFrame b])
            intervalIntegrable_const
            (((hδ_cd _).continuous.comp
              (continuous_const.update m continuous_id)).intervalIntegrable 0 1),
            hδ_int0, sub_zero, intervalIntegral.integral_const]; simp
    -- Bilinear combination over `a, b : Fin 4`:
    rw [Fin.sum_univ_two]; simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul,
        neg_one_mul]
    have hch : ∀ w z, fderiv ℝ (fun u' => etaR (complexTwoToR4 u') ![w]) u z =
        ∑ a : Fin 4, complexTwoToR4 z a *
          fderiv ℝ (fun r' => etaR r' ![w]) r (Pi.single a 1) := fun w z => by
      have h1 := (((heta_cd ![w]).differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp
        u r4CLE.symm.hasFDerivAt).fderiv
      have hz : complexTwoToR4 z = ∑ a : Fin 4, complexTwoToR4 z a • Pi.single a 1 := by
        ext c; simp [Finset.sum_apply, Pi.single_apply]
      have h1v := congrFun (congrArg DFunLike.coe h1) z
      refine h1v.trans ?_; change fderiv ℝ (fun r' => etaR r' ![w]) r (complexTwoToR4 z) = _
      conv_lhs => rw [hz]
      simp only [map_sum, map_smul, smul_eq_mul]
    have hlin_w : ∀ a (w : ComplexTwo),
        fderiv ℝ (fun r' => etaR r' ![w]) r (Pi.single a 1) =
          ∑ b : Fin 4, complexTwoToR4 w b *
            fderiv ℝ (fun r' => etaR r' ![stdRealFrame b]) r (Pi.single a 1) := fun a w => by
      have hfn : (fun r' => etaR r' ![w]) =
          fun r' => ∑ b : Fin 4, complexTwoToR4 w b * etaR r' ![stdRealFrame b] := by
        ext r'; conv_lhs => rw [complexTwo_expand w]
        have h1 := alt1_sum (etaR r') Finset.univ (fun b => complexTwoToR4 w b • stdRealFrame b)
        rw [h1]
        exact Finset.sum_congr rfl fun b _ => by
          simpa [upd1_0] using (etaR r').map_update_smul ![stdRealFrame b] 0
            (complexTwoToR4 w b) (stdRealFrame b)
      rw [hfn]
      have hsum_hd : HasFDerivAt
          (fun r' => ∑ b : Fin 4, complexTwoToR4 w b * etaR r' ![stdRealFrame b])
          (∑ b : Fin 4, complexTwoToR4 w b •
            fderiv ℝ (fun r' => etaR r' ![stdRealFrame b]) r) r :=
        HasFDerivAt.fun_sum fun b _ =>
          (((heta_cd ![stdRealFrame b]).differentiable
            (by norm_num)).differentiableAt.hasFDerivAt).const_mul (complexTwoToR4 w b)
      rw [hsum_hd.fderiv]; simp
    have hδ_exp : δ r v = ∑ a : Fin 4, ∑ b : Fin 4,
        complexTwoToR4 (v 0) a * complexTwoToR4 (v 1) b *
          δ r ![stdRealFrame a, stdRealFrame b] := by
      have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
      rw [hv]; conv_lhs => rw [complexTwo_expand (v 0), complexTwo_expand (v 1)]
      have h1 := alt2_sum_left (δ r) Finset.univ (fun a =>
          complexTwoToR4 (v 0) a • stdRealFrame a) (∑ b, complexTwoToR4 (v 1) b • stdRealFrame b)
      rw [h1]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hs1 := (δ r).map_update_smul
        ![stdRealFrame a, ∑ b, complexTwoToR4 (v 1) b • stdRealFrame b]
        0 (complexTwoToR4 (v 0) a) (stdRealFrame a)
      simp only [upd2_0, smul_eq_mul] at hs1; rw [hs1]
      have h2 := alt2_sum_right (δ r) (stdRealFrame a) Finset.univ (fun b =>
          complexTwoToR4 (v 1) b • stdRealFrame b)
      rw [h2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hs2 := (δ r).map_update_smul ![stdRealFrame a, stdRealFrame b]
        1 (complexTwoToR4 (v 1) b) (stdRealFrame b)
      simp only [upd2_1, smul_eq_mul] at hs2
      rw [hs2]; dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    have hr0 : Fin.removeNth (0 : Fin 2) v = ![v 1] := by ext i; rw [Subsingleton.elim i 0]; rfl
    have hr1 : Fin.removeNth (1 : Fin 2) v = ![v 0] := by ext i; rw [Subsingleton.elim i 0]; rfl
    change δ r v =
      fderiv ℝ (fun u' => etaR (complexTwoToR4 u') (Fin.removeNth 0 v)) u (v 0) +
        -fderiv ℝ (fun u' => etaR (complexTwoToR4 u') (Fin.removeNth 1 v)) u (v 1)
    rw [hr0, hr1, hch, hch, hδ_exp,
      Finset.sum_congr rfl fun a _ => show complexTwoToR4 (v 0) a * fderiv ℝ (fun r' =>
        etaR r' ![v 1]) r (Pi.single a 1) =
        complexTwoToR4 (v 0) a * ∑ b : Fin 4, complexTwoToR4 (v 1) b * fderiv ℝ (fun r' =>
          etaR r' ![stdRealFrame b]) r (Pi.single a 1) by rw [hlin_w],
      Finset.sum_congr rfl fun a _ => show complexTwoToR4 (v 1) a * fderiv ℝ (fun r' =>
        etaR r' ![v 0]) r (Pi.single a 1) =
        complexTwoToR4 (v 1) a * ∑ b : Fin 4, complexTwoToR4 (v 0) b * fderiv ℝ (fun r' =>
          etaR r' ![stdRealFrame b]) r (Pi.single a 1) by rw [hlin_w]]
    simp_rw [← hbasis_eq, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    have hL : (∑ a : Fin 4, ∑ b : Fin 4, complexTwoToR4 (v 0) a *
        (complexTwoToR4 (v 1) b * fderiv ℝ (fun r' =>
          etaR r' ![stdRealFrame b]) r (Pi.single a 1))) =
      ∑ a : Fin 4, ∑ b : Fin 4, complexTwoToR4 (v 0) a * complexTwoToR4 (v 1) b *
        fderiv ℝ (fun r' => etaR r' ![stdRealFrame b]) r (Pi.single a 1) :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have hR : (∑ a : Fin 4, ∑ b : Fin 4, complexTwoToR4 (v 1) a *
        (complexTwoToR4 (v 0) b * fderiv ℝ (fun r' =>
          etaR r' ![stdRealFrame b]) r (Pi.single a 1))) =
      ∑ a : Fin 4, ∑ b : Fin 4, complexTwoToR4 (v 0) a * complexTwoToR4 (v 1) b *
        fderiv ℝ (fun r' => etaR r' ![stdRealFrame a]) r (Pi.single b 1) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
    rw [hL, hR]; ring
  refine ⟨γ', η, dη, hγ'_closed, hdη, ?_, ?_, ?_⟩
  · intro x; obtain ⟨u, rfl⟩ := surjective_tmk x; ext v
    change γ.toFun (tmk u) v - avgAlt (complexTwoToR4 u) v =
      gR (complexTwoToR4 u) v - avgAlt (complexTwoToR4 u) v
    change γ.toFun (tmk u) v - avgAlt (complexTwoToR4 u) v =
      γ.toFun (tmk (r4ToComplexTwo (complexTwoToR4 u))) v - avgAlt (complexTwoToR4 u) v
    rw [show r4ToComplexTwo (complexTwoToR4 u) = u from r4CLE.right_inv u]
  · intro r a ha s v
    have hcr : ∀ q, complexTwoToR4 (r4ToComplexTwo q) = q := r4CLE.left_inv
    change (∫ t in (0 : ℝ)..1,
        gR (Function.update (complexTwoToR4 (r4ToComplexTwo (Function.update r a s))) m t) v) =
      ∫ t in (0 : ℝ)..1, gR (Function.update (complexTwoToR4 (r4ToComplexTwo r)) m t) v
    rw [hcr, hcr]
    rcases lt_or_eq_of_le ha with hlt | rfl
    · refine intervalIntegral.integral_congr fun t _ => ?_
      rw [Function.update_comm (ne_of_lt hlt)]; exact hind _ a hlt s v
    · simp only [Function.update_idem]
  · intro h11 x v w; obtain ⟨u, rfl⟩ := surjective_tmk x
    change (∫ t in (0 : ℝ)..1, gR (Function.update (complexTwoToR4 u) m t)
        ![Complex.I • v, Complex.I • w]) =
      ∫ t in (0 : ℝ)..1, gR (Function.update (complexTwoToR4 u) m t) ![v, w]
    exact intervalIntegral.integral_congr fun t _ =>
        h11 (tmk (r4ToComplexTwo (Function.update (complexTwoToR4 u) m t))) v w

/-- Every closed smooth real `(1, 1)`-form on `Torus2` is cohomologous to a constant real
`(1, 1)`-form on `ℂ²`. -/
private lemma closed11_eq_const_add_exact (γ : SmoothForm Torus2 2)
    (h11 : IsReal11Form Torus2 γ) (hcl : IsClosedForm Torus2 γ) :
    ∃ (γ₀ : ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ) (η : SmoothForm Torus2 1) (dη : SmoothForm Torus2 2),
      (∀ v w, γ₀ ![Complex.I • v, Complex.I • w] = γ₀ ![v, w]) ∧
      IsExtDeriv Torus2 η dη ∧
      (∀ x v, γ.toFun x v - γ₀ v = dη.toFun x v) := by
  have addEx : ∀ {α₁ α₂ α₃ : SmoothForm Torus2 2}
      {η₁ η₂ : SmoothForm Torus2 1} {d₁ d₂ : SmoothForm Torus2 2},
      IsExtDeriv Torus2 η₁ d₁ → (∀ x, α₁.toFun x - α₂.toFun x = d₁.toFun x) →
      IsExtDeriv Torus2 η₂ d₂ → (∀ x, α₂.toFun x - α₃.toFun x = d₂.toFun x) →
      ∃ (η : SmoothForm Torus2 1) (dη : SmoothForm Torus2 2),
        IsExtDeriv Torus2 η dη ∧ ∀ x, α₁.toFun x - α₃.toFun x = dη.toFun x := by
    intro α₁ α₂ α₃ η₁ η₂ d₁ d₂ h1 he1 h2 he2
    let η : SmoothForm Torus2 1 := mkTorusForm
      (fun u => (η₁.toFun (tmk u) : ComplexTwo [⋀^Fin 1]→ₗ[ℝ] ℝ) + η₂.toFun (tmk u))
      (fun u n => by dsimp only; rw [tmk_add_latVec])
      (fun v => (torusForm_smooth η₁ v).add (torusForm_smooth η₂ v))
    let dη : SmoothForm Torus2 2 := mkTorusForm
      (fun u => (d₁.toFun (tmk u) : ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ) + d₂.toFun (tmk u))
      (fun u n => by dsimp only; rw [tmk_add_latVec])
      (fun v => (torusForm_smooth d₁ v).add (torusForm_smooth d₂ v))
    refine ⟨η, dη, (isExtDeriv_torus_iff η dη).2 fun u v => ?_, fun x => ?_⟩
    · have ha := (isExtDeriv_torus_iff η₁ d₁).1 h1 u v
      have hb := (isExtDeriv_torus_iff η₂ d₂).1 h2 u v
      change d₁.toFun (tmk u) v + d₂.toFun (tmk u) v = _
      rw [ha, hb, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_add]; congr 1
      have hfd := ((((torusForm_smooth η₁ (j.removeNth v)).differentiable
        (by norm_num)).differentiableAt (x := u)).hasFDerivAt.add
        (((torusForm_smooth η₂ (j.removeNth v)).differentiable
          (by norm_num)).differentiableAt (x := u)).hasFDerivAt).fderiv
      exact (congrFun (congrArg DFunLike.coe hfd) (v j)).symm
    · obtain ⟨u, rfl⟩ := surjective_tmk x; ext v
      have e1 := congrFun (congrArg DFunLike.coe (he1 (tmk u))) v
      have e2 := congrFun (congrArg DFunLike.coe (he2 (tmk u))) v
      change α₁.toFun (tmk u) v - α₃.toFun (tmk u) v = d₁.toFun (tmk u) v + d₂.toFun (tmk u) v
      simp only [AlternatingMap.sub_apply] at e1 e2; linarith
  obtain ⟨γ₁, η₀, d₀, hcl₁, hd₀, he₀, hind₁, h11₁⟩ :=
    periodic_poincare_step 0 γ hcl fun _ a ha => absurd ha (Nat.not_lt_zero a.1)
  obtain ⟨γ₂, η₁, d₁, hcl₂, hd₁, he₁, hind₂, h11₂⟩ :=
    periodic_poincare_step 1 γ₁ (hcl₁) fun r a ha => hind₁ r a (by omega)
  obtain ⟨γ₃, η₂, d₂, hcl₃, hd₂, he₂, hind₃, h11₃⟩ :=
    periodic_poincare_step 2 γ₂ (hcl₂) fun r a ha => hind₂ r a (by omega)
  obtain ⟨γ₄, η₃, d₃, _, hd₃, he₃, hind₄, h11₄⟩ :=
    periodic_poincare_step 3 γ₃ (hcl₃) fun r a ha => hind₃ r a (by omega)
  obtain ⟨η₀₁, d₀₁, hd₀₁, he₀₁⟩ := addEx hd₀ he₀ hd₁ he₁
  obtain ⟨η₀₂, d₀₂, hd₀₂, he₀₂⟩ := addEx hd₀₁ he₀₁ hd₂ he₂
  obtain ⟨η, dη, hdη, he⟩ := addEx hd₀₂ he₀₂ hd₃ he₃
  have hconst : ∀ x, γ₄.toFun x = γ₄.toFun (tmk 0) := fun x => by
    obtain ⟨u, rfl⟩ := surjective_tmk x; ext v
    let r := complexTwoToR4 u
    have hu : u = r4ToComplexTwo r := (r4CLE.right_inv u).symm
    have h0 : (0 : ComplexTwo) = r4ToComplexTwo 0 := r4CLE.map_zero.symm
    rw [hu, h0]
    have s0 := hind₄ r 0 (by omega) 0 v
    have s1 := hind₄ (Function.update r 0 0) 1 (by omega) 0 v
    have s2 := hind₄ (Function.update (Function.update r 0 0) 1 0) 2 (by omega) 0 v
    have s3 := hind₄ (Function.update (Function.update (Function.update r 0 0) 1 0) 2 0)
      3 (by omega) 0 v
    have hzero : Function.update (Function.update (Function.update (Function.update r 0 0) 1 0) 2 0)
        3 0 = 0 := by ext a; fin_cases a <;> rfl
    rw [hzero] at s3
    exact (((s0.symm.trans s1.symm).trans s2.symm).trans s3.symm)
  refine ⟨γ₄.toFun (tmk 0), η, dη, h11₄ (h11₃ (h11₂ (h11₁ h11))) (tmk 0), hdη, fun x v => ?_⟩
  have hx := congrFun (congrArg DFunLike.coe (he x)) v
  change γ.toFun x v - (γ₄.toFun x) v = dη.toFun x v at hx
  rwa [hconst x] at hx

/-- Stokes orthogonality: if `d η = dη` and `d α = 0` for `2`-form `α`, then `∫_X (dη ∧ α) = 0`. -/
private lemma integral_exact_wedge_closed (η : SmoothForm Torus2 1) (dη α : SmoothForm Torus2 2)
    (hd : IsExtDeriv Torus2 η dη) (hα : IsClosedForm Torus2 α) :
    integralForm4 Torus2 (fun x v => wedgeEval (dη.toFun x) (α.toFun x) v) = 0 := by
  let μ : SmoothForm Torus2 3 := mkTorusForm
    (fun u => wedgeMap (η.toFun (tmk u) : ComplexTwo [⋀^Fin 1]→ₗ[ℝ] ℝ) (α.toFun (tmk u)))
    (fun u n => by dsimp only; rw [tmk_add_latVec])
    (fun v => by
      exact contDiff_const.mul (ContDiff.sum fun σ _ =>
        (contDiff_const.mul (torusForm_smooth η (fun i => v (σ (Fin.castAdd 2 i))))).mul
          (torusForm_smooth α (fun j => v (σ (Fin.natAdd 1 j))))))
  let dμ : SmoothForm Torus2 4 := mkTorusForm
    (fun u => wedgeMap (dη.toFun (tmk u) : ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ) (α.toFun (tmk u)))
    (fun u n => by dsimp only; rw [tmk_add_latVec])
    (fun v => contDiff_const.mul (ContDiff.sum fun σ _ =>
      (contDiff_const.mul (torusForm_smooth dη (fun i => v (σ (Fin.castAdd 2 i))))).mul
        (torusForm_smooth α (fun j => v (σ (Fin.natAdd 2 j))))))
  suffices hleib : IsExtDeriv Torus2 μ dμ by
    have hst := stokes_torus μ dμ hleib
    refine Eq.trans (congrArg (integralForm4 Torus2) (funext fun x => funext fun v => ?_)) hst
    obtain ⟨u, rfl⟩ := surjective_tmk x; rfl
  rw [isExtDeriv_torus_iff]; intro u v
  have hd' := (isExtDeriv_torus_iff η dη).1 hd u
  have hα' := (isClosedForm_torus_iff α).1 hα u
  have h12 : ∀ u' (w : Fin 3 → ComplexTwo),
      μ.toFun (tmk u') w =
        η.toFun (tmk u') ![w 0] * α.toFun (tmk u') ![w 1, w 2] -
        η.toFun (tmk u') ![w 1] * α.toFun (tmk u') ![w 0, w 2] +
        η.toFun (tmk u') ![w 2] * α.toFun (tmk u') ![w 0, w 1] := by
    intro u' w; exact wedgeEval_12 (η.toFun (tmk u')) (α.toFun (tmk u')) w
  have hd_pair : ∀ x y : ComplexTwo,
      dη.toFun (tmk u) ![x, y] =
        fderiv ℝ (fun u' => η.toFun (tmk u') ![y]) u x -
        fderiv ℝ (fun u' => η.toFun (tmk u') ![x]) u y := fun x y => by
    have := hd' ![x, y]
    rw [Fin.sum_univ_two] at this; simp only [Fin.val_zero, Fin.val_one] at this
    have r0 : Fin.removeNth (0 : Fin 2) ![x, y] = ![y] := by ext i; rw [Subsingleton.elim i 0]; rfl
    have r1 : Fin.removeNth (1 : Fin 2) ![x, y] = ![x] := by ext i; rw [Subsingleton.elim i 0]; rfl
    have m0 : (![x, y] : Fin 2 → ComplexTwo) 0 = x := rfl
    have m1 : (![x, y] : Fin 2 → ComplexTwo) 1 = y := rfl
    rw [r0, r1, m0, m1] at this
    simp only [pow_zero, pow_one, one_mul, neg_one_mul] at this
    exact this.trans (sub_eq_add_neg _ _).symm
  have hα_tri : ∀ x y z : ComplexTwo,
      fderiv ℝ (fun u' => α.toFun (tmk u') ![y, z]) u x -
      fderiv ℝ (fun u' => α.toFun (tmk u') ![x, z]) u y +
      fderiv ℝ (fun u' => α.toFun (tmk u') ![x, y]) u z = 0 := fun x y z => by
    have := hα' ![x, y, z]
    rw [Fin.sum_univ_three] at this; simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at this
    have r0 : Fin.removeNth (0 : Fin 3) ![x, y, z] = ![y, z] := by ext i; fin_cases i <;> rfl
    have r1 : Fin.removeNth (1 : Fin 3) ![x, y, z] = ![x, z] := by ext i; fin_cases i <;> rfl
    have r2 : Fin.removeNth (2 : Fin 3) ![x, y, z] = ![x, y] := by ext i; fin_cases i <;> rfl
    have m0 : (![x, y, z] : Fin 3 → ComplexTwo) 0 = x := rfl
    have m1 : (![x, y, z] : Fin 3 → ComplexTwo) 1 = y := rfl
    have m2 : (![x, y, z] : Fin 3 → ComplexTwo) 2 = z := rfl
    rw [r0, r1, r2, m0, m1, m2] at this
    have hpow2 : (-1 : ℝ) ^ (2 : ℕ) = 1 := by norm_num
    simp only [pow_zero, pow_one, hpow2, one_mul, neg_one_mul] at this
    rwa [← sub_eq_add_neg] at this
  have hprod : ∀ (x y z d : ComplexTwo),
      fderiv ℝ (fun u' => η.toFun (tmk u') ![x] * α.toFun (tmk u') ![y, z]) u d =
        fderiv ℝ (fun u' => η.toFun (tmk u') ![x]) u d * α.toFun (tmk u) ![y, z] +
        η.toFun (tmk u) ![x] * fderiv ℝ (fun u' => α.toFun (tmk u') ![y, z]) u d := by
    intro x y z d
    have h1 :=
        ((torusForm_smooth η ![x]).differentiable (by norm_num)).differentiableAt.hasFDerivAt (x :=
        u)
    have h2 := ((torusForm_smooth α ![y,
        z]).differentiable (by norm_num)).differentiableAt.hasFDerivAt (x := u)
    have hm : HasFDerivAt (fun u' => η.toFun (tmk u') ![x] * α.toFun (tmk u') ![y, z]) _ u :=
      h1.mul h2
    have hv := congrFun (congrArg DFunLike.coe hm.fderiv) d
    refine hv.trans ?_
    change η.toFun (tmk u) ![x] * fderiv ℝ (fun u' => α.toFun (tmk u') ![y, z]) u d +
      α.toFun (tmk u) ![y, z] * fderiv ℝ (fun u' => η.toFun (tmk u') ![x]) u d = _
    ring
  have hsub_add : ∀ (x₀ x₁ x₂ d : ComplexTwo),
      fderiv ℝ (fun u' =>
        η.toFun (tmk u') ![x₀] * α.toFun (tmk u') ![x₁, x₂] -
        η.toFun (tmk u') ![x₁] * α.toFun (tmk u') ![x₀, x₂] +
        η.toFun (tmk u') ![x₂] * α.toFun (tmk u') ![x₀, x₁]) u d =
      fderiv ℝ (fun u' => η.toFun (tmk u') ![x₀] * α.toFun (tmk u') ![x₁, x₂]) u d -
      fderiv ℝ (fun u' => η.toFun (tmk u') ![x₁] * α.toFun (tmk u') ![x₀, x₂]) u d +
      fderiv ℝ (fun u' => η.toFun (tmk u') ![x₂] * α.toFun (tmk u') ![x₀, x₁]) u d := by
    intro x₀ x₁ x₂ d
    have df : ∀ a b c, DifferentiableAt ℝ
        (fun u' => η.toFun (tmk u') ![a] * α.toFun (tmk u') ![b, c]) u := fun a b c =>
      (((torusForm_smooth η ![a]).differentiable (by norm_num)).differentiableAt).mul
        (((torusForm_smooth α ![b, c]).differentiable (by norm_num)).differentiableAt)
    have hm : HasFDerivAt
        (fun u' => η.toFun (tmk u') ![x₀] * α.toFun (tmk u') ![x₁, x₂] -
          η.toFun (tmk u') ![x₁] * α.toFun (tmk u') ![x₀, x₂] +
          η.toFun (tmk u') ![x₂] * α.toFun (tmk u') ![x₀, x₁]) _ u :=
      ((df x₀ x₁ x₂).hasFDerivAt.sub (df x₁ x₀ x₂).hasFDerivAt).add (df x₂ x₀ x₁).hasFDerivAt
    exact (congrFun (congrArg DFunLike.coe hm.fderiv) d).trans
      (by simp only [add_apply, sub_apply])
  let dηu : ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ := dη.toFun (tmk u)
  let αu : ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ := α.toFun (tmk u)
  change wedgeEval dηu αu v = _
  rw [wedgeEval_22_frame dηu αu v]
  simp_rw [h12]
  rw [Fin.sum_univ_four]
  have hr0 : Fin.removeNth (0 : Fin 4) v = ![v 1, v 2, v 3] := by ext i; fin_cases i <;> rfl
  have hr1 : Fin.removeNth (1 : Fin 4) v = ![v 0, v 2, v 3] := by ext i; fin_cases i <;> rfl
  have hr2 : Fin.removeNth (2 : Fin 4) v = ![v 0, v 1, v 3] := by ext i; fin_cases i <;> rfl
  have hr3 : Fin.removeNth (3 : Fin 4) v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
  rw [hr0, hr1, hr2, hr3]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have hv3 : (-1 : ℝ) ^ ((3 : Fin 4) : ℕ) = -1 := by
    change (-1 : ℝ) ^ (3 : ℕ) = -1; norm_num
  have hdp : ∀ x y : ComplexTwo, dηu ![x, y] =
      fderiv ℝ (fun u' => η.toFun (tmk u') ![y]) u x -
      fderiv ℝ (fun u' => η.toFun (tmk u') ![x]) u y := hd_pair
  rw [hdp (v 0) (v 1), hdp (v 2) (v 3), hdp (v 0) (v 2),
    hdp (v 1) (v 3), hdp (v 0) (v 3), hdp (v 1) (v 2)]
  have hαu : ∀ x y : ComplexTwo, αu ![x, y] = α.toFun (tmk u) ![x, y] := fun _ _ => rfl
  rw [hαu (v 2) (v 3), hαu (v 0) (v 1), hαu (v 1) (v 3),
    hαu (v 0) (v 2), hαu (v 1) (v 2), hαu (v 0) (v 3)]
  simp only [hv3, hsub_add, hprod]
  linear_combination
    η.toFun (tmk u) ![v 0] * hα_tri (v 1) (v 2) (v 3) -
    η.toFun (tmk u) ![v 1] * hα_tri (v 0) (v 2) (v 3) +
    η.toFun (tmk u) ![v 2] * hα_tri (v 0) (v 1) (v 3) -
    η.toFun (tmk u) ![v 3] * hα_tri (v 0) (v 1) (v 2)

/-- Elementary trig integrals over `[0, 1]`: `∫ sin(2π(x₀+x₁)) = 0` and `∫ sin²(2π(x₀+x₁)) =
  1/2`. -/
private lemma int_sin_2pi_shift (c : ℝ) :
    ∫ t in (0 : ℝ)..1, Real.sin (2 * Real.pi * (t + c)) = 0 := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hhd : ∀ t : ℝ, HasDerivAt
      (fun s => -Real.cos (2 * Real.pi * (s + c)) / (2 * Real.pi))
      (Real.sin (2 * Real.pi * (t + c))) t := fun t => by
    have h1 : HasDerivAt (fun s => 2 * Real.pi * (s + c)) (2 * Real.pi) t := by
      simpa using ((hasDerivAt_id t).add_const c).const_mul (2 * Real.pi)
    have h2 : HasDerivAt (fun s => -Real.cos (2 * Real.pi * (s + c)) / (2 * Real.pi))
        (-(-Real.sin (2 * Real.pi * (t + c)) * (2 * Real.pi)) / (2 * Real.pi)) t :=
      (((Real.hasDerivAt_cos (2 * Real.pi * (t + c))).comp t h1).fun_neg).div_const (2 * Real.pi)
    have hd : -(-Real.sin (2 * Real.pi * (t + c)) * (2 * Real.pi)) / (2 * Real.pi) =
        Real.sin (2 * Real.pi * (t + c)) := by field_simp [hpi]
    rwa [hd] at h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hhd t)
    ((Real.continuous_sin.comp (continuous_const.mul
      (continuous_id.add continuous_const))).intervalIntegrable 0 1)]
  have hcos : Real.cos (2 * Real.pi * (1 + c)) = Real.cos (2 * Real.pi * (0 + c)) := by
    rw [show 2 * Real.pi * (1 + c) = 2 * Real.pi * (0 + c) + 2 * Real.pi by ring]
    exact Real.cos_add_two_pi _
  rw [hcos, sub_self]

private lemma int_sin_sq_2pi_shift (c : ℝ) :
    ∫ t in (0 : ℝ)..1, (Real.sin (2 * Real.pi * (t + c))) ^ 2 = 1 / 2 := by
  have hpi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
  have hhd : ∀ t : ℝ, HasDerivAt
      (fun s => s / 2 - Real.sin (4 * Real.pi * (s + c)) / (8 * Real.pi))
      ((Real.sin (2 * Real.pi * (t + c))) ^ 2) t := fun t => by
    have h1 : HasDerivAt (fun s => 4 * Real.pi * (s + c)) (4 * Real.pi) t := by
      simpa using ((hasDerivAt_id t).add_const c).const_mul (4 * Real.pi)
    have h2 : HasDerivAt (fun s => s / 2 - Real.sin (4 * Real.pi * (s + c)) / (8 * Real.pi))
        (1 / 2 - Real.cos (4 * Real.pi * (t + c)) * (4 * Real.pi) / (8 * Real.pi)) t :=
      ((hasDerivAt_id t).div_const 2).sub
        (((Real.hasDerivAt_sin (4 * Real.pi * (t + c))).comp t h1).div_const (8 * Real.pi))
    have hdb : Real.cos (4 * Real.pi * (t + c)) =
        1 - 2 * Real.sin (2 * Real.pi * (t + c)) ^ 2 := by
      rw [show 4 * Real.pi * (t + c) = 2 * (2 * Real.pi * (t + c)) by ring, Real.cos_two_mul']
      linarith [Real.sin_sq_add_cos_sq (2 * Real.pi * (t + c))]
    have hd : 1 / 2 - Real.cos (4 * Real.pi * (t + c)) * (4 * Real.pi) / (8 * Real.pi) =
        (Real.sin (2 * Real.pi * (t + c))) ^ 2 := by
      rw [hdb]; field_simp [Real.pi_ne_zero]; ring
    rwa [hd] at h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hhd t)
    (((Real.continuous_sin.comp (continuous_const.mul
      (continuous_id.add continuous_const))).pow 2).intervalIntegrable 0 1)]
  have hsin : Real.sin (4 * Real.pi * (1 + c)) = Real.sin (4 * Real.pi * (0 + c)) := by
    rw [show 4 * Real.pi * (1 + c) = 4 * Real.pi * (0 + c) + (2 : ℤ) * (2 * Real.pi) by
      push_cast; ring]
    exact Real.sin_add_int_mul_two_pi _ 2
  rw [hsin]; ring

private lemma integral_gS :
    ∫ x₀ in (0 : ℝ)..1, ∫ y₀ in (0 : ℝ)..1, ∫ x₁ in (0 : ℝ)..1, ∫ y₁ in (0 : ℝ)..1,
      gS (r4ToComplexTwo ![x₀, y₀, x₁, y₁]) = 0 := by
  have hev : ∀ x₀ y₀ x₁ y₁ : ℝ,
      gS (r4ToComplexTwo ![x₀, y₀, x₁, y₁]) =
        -(4 * Real.pi ^ 2) * Real.sin (2 * Real.pi * (x₁ + x₀)) := by
    intro x₀ y₀ x₁ y₁; simp [gS, sinS, sCoord, r4ToComplexTwo, add_comm]
  simp_rw [hev]
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul,
    intervalIntegral.integral_const_mul, int_sin_2pi_shift, mul_zero]

/-- Hodge star uniqueness: any two `2`-forms satisfying `IsHodgeStar2 Torus2 (omegaForm ε) β` agree.
  -/
private lemma hodgeStar2_unique {ε : ℝ} (hε : 8 * Real.pi ^ 2 * |ε| < 1)
    (β s₁ s₂ : SmoothForm Torus2 2)
    (h1 : IsHodgeStar2 Torus2 (omegaForm ε) β s₁)
    (h2 : IsHodgeStar2 Torus2 (omegaForm ε) β s₂) :
    ∀ x, s₁.toFun x = s₂.toFun x := by
  intro x; obtain ⟨u, rfl⟩ := surjective_tmk x
  have hc := one_add_two_eps_gS_pos hε u
  let diff : ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ := (s₁.toFun (tmk u) : ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ) -
      s₂.toFun (tmk u)
  have hpair : ∀ α : ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ,
      wedgeEval α diff stdRealFrame = 0 := fun α => by
    have hi := isCovectorInner2_omegaPt hc (omegaForm ε) (tmk u) rfl α (β.toFun (tmk u))
    have e1 := h1 (tmk u) α _ hi stdRealFrame
    have e2 := h2 (tmk u) α _ hi stdRealFrame
    have hsub : wedgeEval α diff stdRealFrame =
        wedgeEval α (s₁.toFun (tmk u)) stdRealFrame -
          wedgeEval α (s₂.toFun (tmk u)) stdRealFrame := by
      unfold wedgeEval; rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun σ _ => ?_
      let w : Fin 2 → ComplexTwo := fun j => stdRealFrame (σ (Fin.natAdd 2 j))
      have hds : diff w = s₁.toFun (tmk u) w - s₂.toFun (tmk u) w := rfl
      change _ * diff w = _ * s₁.toFun (tmk u) w - _ * s₂.toFun (tmk u) w
      rw [hds]; ring
    rw [hsub]; exact sub_eq_zero.2 (e1.trans e2.symm)
  have hpair_f : ∀ a b : Fin 4, diff ![stdRealFrame a, stdRealFrame b] = 0 := by
    have h01 := hpair (basic2 2 3); have h23 := hpair (basic2 0 1)
    have h02 := hpair (basic2 1 3); have h13 := hpair (basic2 0 2)
    have h03 := hpair (basic2 1 2); have h12 := hpair (basic2 0 3)
    rw [wedgeEval_22_frame] at h01 h23 h02 h13 h03 h12
    simp [basic2_apply, complexTwoToR4_stdRealFrame, Fin.ext_iff] at h01 h23 h02 h13 h03 h12
    have hsk : ∀ a b : Fin 4,
        diff ![stdRealFrame b, stdRealFrame a] = -diff ![stdRealFrame a, stdRealFrame b] :=
      fun a b => by
        have := diff.map_swap ![stdRealFrame a, stdRealFrame b] (show (0 : Fin 2) ≠ 1 by omega)
        convert this using 2; ext i; fin_cases i <;> rfl
    have hdg : ∀ a : Fin 4, diff ![stdRealFrame a, stdRealFrame a] = 0 :=
      fun a => diff.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by omega)
    have h10 : diff ![stdRealFrame 1, stdRealFrame 0] = 0 := by rw [hsk 0 1, h01, neg_zero]
    have h32 : diff ![stdRealFrame 3, stdRealFrame 2] = 0 := by rw [hsk 2 3, h23, neg_zero]
    have h20 : diff ![stdRealFrame 2, stdRealFrame 0] = 0 := by rw [hsk 0 2, h02, neg_zero]
    have h31 : diff ![stdRealFrame 3, stdRealFrame 1] = 0 := by rw [hsk 1 3, h13, neg_zero]
    have h30 : diff ![stdRealFrame 3, stdRealFrame 0] = 0 := by rw [hsk 0 3, h03, neg_zero]
    have h21 : diff ![stdRealFrame 2, stdRealFrame 1] = 0 := by rw [hsk 1 2, h12, neg_zero]
    intro a b; fin_cases a <;> fin_cases b <;>
      first | exact hdg _ | exact h01 | exact h10 | exact h02 | exact h20 |
        exact h03 | exact h30 | exact h12 | exact h21 | exact h13 | exact h31 |
        exact h23 | exact h32
  ext v; let v' : Fin 2 → ComplexTwo := v
  suffices hz : diff v' = 0 by exact sub_eq_zero.1 hz
  have hv : v' = ![v' 0, v' 1] := by ext i; fin_cases i <;> rfl
  rw [hv]; conv_lhs => rw [complexTwo_expand (v' 0), complexTwo_expand (v' 1)]
  have hm1 := alt2_sum_left diff Finset.univ (fun a =>
      complexTwoToR4 (v 0) a • stdRealFrame a) (∑ b, complexTwoToR4 (v 1) b • stdRealFrame b)
  rw [hm1]
  refine Finset.sum_eq_zero fun a _ => ?_
  have hs1 := diff.map_update_smul ![stdRealFrame a, ∑ b, complexTwoToR4 (v 1) b • stdRealFrame b]
    0 (complexTwoToR4 (v 0) a) (stdRealFrame a)
  simp only [upd2_0, smul_eq_mul] at hs1; rw [hs1]
  have hm2 := alt2_sum_right diff (stdRealFrame a) Finset.univ (fun b =>
      complexTwoToR4 (v 1) b • stdRealFrame b)
  rw [hm2]
  suffices h0 : (∑ b : Fin 4, diff ![stdRealFrame a, complexTwoToR4 (v 1) b • stdRealFrame b]) =
    0 by
    rw [h0, mul_zero]
  refine Finset.sum_eq_zero fun b _ => ?_
  have hs2 := diff.map_update_smul ![stdRealFrame a, stdRealFrame b]
    1 (complexTwoToR4 (v 1) b) (stdRealFrame b)
  simp only [upd2_1, smul_eq_mul] at hs2
  rw [hs2, hpair_f a b, mul_zero]

/-- Explicit Hodge star `⋆_{ω_ε}(α_ε j) = ± α_ε j` (`+` for `j = 0`, `-` for `j = 1, 2, 3`). -/
private noncomputable def starAlpha (ε : ℝ) (j : Fin 4) : SmoothForm Torus2 2 :=
  mkTorusForm (fun u => (if j = 0 then (1 : ℝ) else -1) • (alphaBasis ε j).toFun (tmk u))
    (fun u n => by dsimp only; rw [tmk_add_latVec])
    (fun v => contDiff_const.mul (torusForm_smooth (alphaBasis ε j) v))

private lemma isHodgeStar2_alphaBasis {ε : ℝ} (hε : 8 * Real.pi ^ 2 * |ε| < 1) (j : Fin 4) :
    IsHodgeStar2 Torus2 (omegaForm ε) (alphaBasis ε j) (starAlpha ε j) := by
  intro x α s hs v; obtain ⟨u, rfl⟩ := surjective_tmk x
  have hc := one_add_two_eps_gS_pos hε u
  fin_cases j
  · have h := hodgeStar2_pointwise_of_is11 hc (omegaForm ε) (tmk u) rfl
      (omegaPt (ε * gS u)) (hermForm_is11 _ _ _ _) 1 (by ring) α s hs v
    have heq : (1 : ℝ) • omegaPt (ε * gS u) = -omegaPt (ε * gS u) + (2 * 1 : ℝ) • omegaPt (ε *
        gS u) := by
      ext w; simp only [AlternatingMap.add_apply, AlternatingMap.neg_apply,
        AlternatingMap.smul_apply, smul_eq_mul]; ring
    change wedgeEval α ((1 : ℝ) • omegaPt (ε * gS u)) v = _
    rwa [heq]
  · have hprim : wedgeEval (hermForm 1 0 0 (-1)) (omegaPt (ε * gS u)) stdRealFrame = 0 := by
      rw [wedgeEval_22_frame]; simp [omegaPt, hermForm, basic2_apply, complexTwoToR4_stdRealFrame]
    have h := hodgeStar2_pointwise_of_is11 hc (omegaForm ε) (tmk u) rfl
      (hermForm 1 0 0 (-1)) (hermForm_is11 _ _ _ _) 0 (by rw [hprim, zero_mul]) α s hs v
    have heq : (-1 : ℝ) • (hermForm 1 0 0 (-1)) = -(hermForm 1 0 0 (-1)) +
        (2 * 0 : ℝ) • omegaPt (ε * gS u) := by ext w; simp
    change wedgeEval α ((-1 : ℝ) • (hermForm 1 0 0 (-1))) v = _
    rwa [heq]
  · have hprim : wedgeEval (hermForm 0 0 1 0) (omegaPt (ε * gS u)) stdRealFrame = 0 := by
      rw [wedgeEval_22_frame]; simp [omegaPt, hermForm, basic2_apply, complexTwoToR4_stdRealFrame]
    have h := hodgeStar2_pointwise_of_is11 hc (omegaForm ε) (tmk u) rfl
      (hermForm 0 0 1 0) (hermForm_is11 _ _ _ _) 0 (by rw [hprim, zero_mul]) α s hs v
    have heq : (-1 : ℝ) • (hermForm 0 0 1 0) = -(hermForm 0 0 1 0) + (2 * 0 : ℝ) • omegaPt (ε *
        gS u) := by ext w; simp
    change wedgeEval α ((-1 : ℝ) • (hermForm 0 0 1 0)) v = _
    rwa [heq]
  · let β3 := hermForm 0 1 0 0 + (ε * gS u) • hermForm 1 1 0 1
    have h11 : ∀ y z, β3 ![Complex.I • y, Complex.I • z] = β3 ![y, z] := fun y z => by
      simp only [β3, AlternatingMap.add_apply, AlternatingMap.smul_apply, hermForm_is11]
    have hprim : wedgeEval β3 (omegaPt (ε * gS u)) stdRealFrame = 0 := by
      rw [wedgeEval_22_frame]
      simp [β3, omegaPt, hermForm, basic2_apply, complexTwoToR4_stdRealFrame]; ring
    have h := hodgeStar2_pointwise_of_is11 hc (omegaForm ε) (tmk u) rfl
      β3 h11 0 (by rw [hprim, zero_mul]) α s hs v
    have heq : (-1 : ℝ) • β3 = -β3 + (2 * 0 : ℝ) • omegaPt (ε * gS u) := by ext w; simp
    change wedgeEval α ((-1 : ℝ) • β3) v = _
    rwa [heq]

private lemma isHarmonic11_alphaBasis {ε : ℝ} (hε : 8 * Real.pi ^ 2 * |ε| < 1) (j : Fin 4) :
    IsHarmonic11 Torus2 (omegaForm ε) (alphaBasis ε j) := by
  have hcl_j : IsClosedForm Torus2 (alphaBasis ε j) := by
    fin_cases j
    · exact (isKahlerForm_omegaForm hε).2.1
    · rw [isClosedForm_torus_iff]; intro u v
      refine Finset.sum_eq_zero fun i _ => ?_
      change (-1 : ℝ) ^ (i : ℕ) * fderiv ℝ (fun _ => hermForm 1 0 0 (-1) _) u (v i) = 0; simp
    · rw [isClosedForm_torus_iff]; intro u v
      refine Finset.sum_eq_zero fun i _ => ?_
      change (-1 : ℝ) ^ (i : ℕ) * fderiv ℝ (fun _ => hermForm 0 0 1 0 _) u (v i) = 0; simp
    · rw [isClosedForm_torus_iff]; intro u v
      have hcl := (isClosedForm_torus_iff (ddcPotForm ε)).1 (isClosedForm_ddcPotForm ε) u v
      rw [← hcl]; refine Finset.sum_congr rfl fun i _ => congrArg ((_ : ℝ) * ·) ?_
      have hfn : (fun u' => (alphaBasis ε (3 : Fin 4)).toFun (tmk u') (i.removeNth v)) =
          fun u' => (ddcPotForm ε).toFun (tmk u') (i.removeNth v) +
            hermForm 0 1 0 0 (i.removeNth v) := by
        ext u'; change hermForm 0 1 0 0 (i.removeNth v) + (ε * gS u') *
          hermForm 1 1 0 1 (i.removeNth v) = (ε * gS u') * hermForm 1 1 0 1 (i.removeNth v) +
          hermForm 0 1 0 0 (i.removeNth v); ring
      change fderiv ℝ (fun u' =>
          (alphaBasis ε (3 : Fin 4)).toFun (tmk u') (i.removeNth v)) u (v i) = _
      rw [hfn, fderiv_add_const]
  have h11_j : IsReal11Form Torus2 (alphaBasis ε j) := by
    intro x v w; obtain ⟨u, rfl⟩ := surjective_tmk x
    fin_cases j
    · exact hermForm_is11 _ _ _ _ v w
    · exact hermForm_is11 _ _ _ _ v w
    · exact hermForm_is11 _ _ _ _ v w
    · let v' : ComplexTwo := v; let w' : ComplexTwo := w
      change hermForm 0 1 0 0 ![Complex.I • v', Complex.I • w'] + (ε * gS u) *
          hermForm 1 1 0 1 ![Complex.I • v', Complex.I • w'] =
        hermForm 0 1 0 0 ![v', w'] + (ε * gS u) * hermForm 1 1 0 1 ![v', w']
      rw [hermForm_is11, hermForm_is11]
  refine ⟨h11_j, hcl_j, starAlpha ε j, isHodgeStar2_alphaBasis hε j, ?_⟩
  rw [isClosedForm_torus_iff]; intro u v
  let sgn : ℝ := if j = 0 then 1 else -1
  have h0 := (isClosedForm_torus_iff (alphaBasis ε j)).1 hcl_j u v
  have hsc : ∀ i : Fin 3,
      fderiv ℝ (fun u' => (starAlpha ε j).toFun (tmk u') (i.removeNth v)) u (v i) =
        sgn * fderiv ℝ (fun u' => (alphaBasis ε j).toFun (tmk u') (i.removeNth v)) u (v i) :=
    fun i => by
      have := ((((torusForm_smooth (alphaBasis ε j) (i.removeNth v)).differentiable
        (by norm_num)).differentiableAt (x := u)).hasFDerivAt.const_mul sgn).fderiv
      change fderiv ℝ (fun u' => sgn * (alphaBasis ε j).toFun (tmk u') (i.removeNth v)) u (v i) = _
      rw [this]; simp [smul_eq_mul]
  simp_rw [hsc, ← mul_assoc, mul_comm _ sgn, mul_assoc, ← Finset.mul_sum, h0, mul_zero]

private lemma integral_omega_sq {ε : ℝ} :
    integralForm4 Torus2 (fun x v => wedgeEval ((omegaForm ε).toFun x) ((omegaForm ε).toFun x) v) =
      2 := by
  let F : (Fin 4 → ℝ) → ℝ := fun r => 2 * (1 + 2 * (ε * gS (r4ToComplexTwo r)))
  have hFc : Continuous F := continuous_const.mul (continuous_const.add
    (continuous_const.mul (continuous_const.mul (contDiff_gS.continuous.comp r4CLE.continuous))))
  have hFp : ∀ (r : Fin 4 → ℝ) (n : Fin 4 → ℤ), F (r + fun a => (n a : ℝ)) = F r := fun r n => by
    dsimp only [F]; rw [show r4ToComplexTwo (r + fun a => (n a : ℝ)) =
      r4ToComplexTwo r + latVec n from r4CLE.map_add r _, gS_periodic]
  have hFeq : ∀ r, wedgeEval ((omegaForm ε).toFun (tmk (r4ToComplexTwo r)))
      ((omegaForm ε).toFun (tmk (r4ToComplexTwo r))) stdRealFrame = F r := fun r => by
    change wedgeEval (omegaPt _) (omegaPt _) stdRealFrame = F r
    rw [wedgeEval_22_frame]; simp [F, omegaPt, hermForm, basic2_apply, complexTwoToR4_stdRealFrame]
    ring
  rw [integralForm4_torus _ F hFc hFp hFeq]
  have hev : ∀ x₀ y₀ x₁ y₁ : ℝ, F ![x₀, y₀, x₁, y₁] =
      2 + (-(16 * Real.pi ^ 2 * ε)) * Real.sin (2 * Real.pi * (x₁ + x₀)) := by
    intro x₀ y₀ x₁ y₁; simp [F, gS, sinS, sCoord, r4ToComplexTwo, add_comm]; ring
  simp_rw [hev, intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]
  have hint_x1 : ∀ x₀ : ℝ,
      (∫ x₁ in (0 : ℝ)..1,
        (2 + -(16 * Real.pi ^ 2 * ε) * Real.sin (2 * Real.pi * (x₁ + x₀)))) = 2 := fun x₀ => by
    rw [intervalIntegral.integral_add (f := fun _ : ℝ => (2 : ℝ))
        (g := fun x₁ : ℝ => -(16 * Real.pi ^ 2 * ε) * Real.sin (2 * Real.pi * (x₁ + x₀)))
        intervalIntegrable_const
        ((continuous_const.mul (Real.continuous_sin.comp
          (continuous_const.mul (continuous_id.add continuous_const)))).intervalIntegrable 0 1),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      int_sin_2pi_shift, mul_zero, add_zero, smul_eq_mul]; norm_num
  simp_rw [hint_x1, intervalIntegral.integral_const, smul_eq_mul]; norm_num

private lemma alt2_finset_sum_apply {ι : Type} [DecidableEq ι] (S : Finset ι) (c : ι → ℝ)
    (f : ι → ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ) (w : Fin 2 → ComplexTwo) :
    (∑ j ∈ S, c j • f j) w = ∑ j ∈ S, c j * f j w := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hjS ih =>
    rw [Finset.sum_insert hjS, Finset.sum_insert hjS, AlternatingMap.add_apply,
      AlternatingMap.smul_apply, smul_eq_mul, ih]

private lemma integralForm4_torus_sub (F G : (Fin 4 → ℝ) →
    ℝ) (hF : Continuous F) (hG : Continuous G)
    (hFp : ∀ (r : Fin 4 → ℝ) (n : Fin 4 → ℤ), F (r + fun a => (n a : ℝ)) = F r)
    (hGp : ∀ (r : Fin 4 → ℝ) (n : Fin 4 → ℤ), G (r + fun a => (n a : ℝ)) = G r)
    (η₁ η₂ η₃ : ∀ x : Torus2, (Fin 4 → TangentSpace 𝓘(ℂ, ComplexTwo) x) → ℝ)
    (h1 : ∀ r, η₁ (tmk (r4ToComplexTwo r)) stdRealFrame = F r)
    (h2 : ∀ r, η₂ (tmk (r4ToComplexTwo r)) stdRealFrame = G r)
    (h3 : ∀ r, η₃ (tmk (r4ToComplexTwo r)) stdRealFrame = F r - G r) :
    integralForm4 Torus2 η₃ = integralForm4 Torus2 η₁ - integralForm4 Torus2 η₂ := by
  rw [integralForm4_torus η₁ F hF hFp h1, integralForm4_torus η₂ G hG hGp h2,
    integralForm4_torus η₃ _ (hF.sub hG) (fun r n => by simp [hFp, hGp]) h3]
  have hmk : Continuous (fun p : ((ℝ × ℝ) × ℝ) × ℝ =>
      (![p.1.1.1, p.1.1.2, p.1.2, p.2] : Fin 4 → ℝ)) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_fst.comp (continuous_fst.comp continuous_fst)
    · exact continuous_snd.comp (continuous_fst.comp continuous_fst)
    · exact continuous_snd.comp continuous_fst
    · exact continuous_snd
  have c1 : ∀ H : (Fin 4 → ℝ) → ℝ, Continuous H → Continuous (fun p : (ℝ × ℝ) × ℝ =>
      ∫ y₁ in (0 : ℝ)..1, H ![p.1.1, p.1.2, p.2, y₁]) := fun H hH =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : (ℝ × ℝ) × ℝ) (y₁ : ℝ) => H ![p.1.1, p.1.2, p.2, y₁]) (hH.comp hmk) 0 1
  have c2 : ∀ H : (Fin 4 → ℝ) → ℝ, Continuous H → Continuous (fun p : ℝ × ℝ =>
      ∫ x₁ in (0 : ℝ)..1, ∫ y₁ in (0 : ℝ)..1, H ![p.1, p.2, x₁, y₁]) := fun H hH =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : ℝ × ℝ) (x₁ : ℝ) => ∫ y₁ in (0 : ℝ)..1, H ![p.1, p.2, x₁, y₁])
      (c1 H hH) 0 1
  have c3 : ∀ H : (Fin 4 → ℝ) → ℝ, Continuous H → Continuous (fun x₀ : ℝ =>
      ∫ y₀ in (0 : ℝ)..1, ∫ x₁ in (0 : ℝ)..1, ∫ y₁ in (0 : ℝ)..1, H ![x₀, y₀, x₁, y₁]) :=
    fun H hH =>
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (x₀ : ℝ) (y₀ : ℝ) =>
          ∫ x₁ in (0 : ℝ)..1, ∫ y₁ in (0 : ℝ)..1, H ![x₀, y₀, x₁, y₁]) (c2 H hH) 0 1
  have hslice1 : ∀ (H : (Fin 4 → ℝ) → ℝ), Continuous H → ∀ x₀ y₀ x₁ : ℝ,
      Continuous (fun y₁ : ℝ => H ![x₀, y₀, x₁, y₁]) := fun H hH x₀ y₀ x₁ =>
    hH.comp (hmk.comp ((continuous_const : Continuous fun _ : ℝ => ((x₀, y₀), x₁)).prodMk
      continuous_id))
  have hslice2 : ∀ (H : (Fin 4 → ℝ) → ℝ), Continuous H → ∀ x₀ y₀ : ℝ,
      Continuous (fun x₁ : ℝ => ∫ y₁ in (0 : ℝ)..1, H ![x₀, y₀, x₁, y₁]) := fun H hH x₀ y₀ =>
    (c1 H hH).comp ((continuous_const : Continuous fun _ : ℝ => (x₀, y₀)).prodMk continuous_id)
  have hslice3 : ∀ (H : (Fin 4 → ℝ) → ℝ), Continuous H → ∀ x₀ : ℝ,
      Continuous (fun y₀ : ℝ => ∫ x₁ in (0 : ℝ)..1, ∫ y₁ in (0 : ℝ)..1, H ![x₀, y₀, x₁, y₁]) :=
    fun H hH x₀ =>
      (c2 H hH).comp ((continuous_const : Continuous fun _ : ℝ => x₀).prodMk continuous_id)
  have hstep1 : ∀ x₀ y₀ x₁,
      (∫ y₁ in (0 : ℝ)..1, (F - G) ![x₀, y₀, x₁, y₁]) =
      (∫ y₁ in (0 : ℝ)..1, F ![x₀, y₀, x₁, y₁]) -
      (∫ y₁ in (0 : ℝ)..1, G ![x₀, y₀, x₁, y₁]) := fun x₀ y₀ x₁ =>
    intervalIntegral.integral_sub
      ((hslice1 F hF x₀ y₀ x₁).intervalIntegrable (μ := volume) 0 1)
      ((hslice1 G hG x₀ y₀ x₁).intervalIntegrable (μ := volume) 0 1)
  have hstep2 : ∀ x₀ y₀,
      (∫ x₁ in (0 : ℝ)..1, ((∫ y₁ in (0 : ℝ)..1, F ![x₀, y₀, x₁, y₁]) -
        (∫ y₁ in (0 : ℝ)..1, G ![x₀, y₀, x₁, y₁]))) =
      (∫ x₁ in (0 : ℝ)..1, ∫ y₁ in (0 : ℝ)..1, F ![x₀, y₀, x₁, y₁]) -
      (∫ x₁ in (0 : ℝ)..1, ∫ y₁ in (0 : ℝ)..1, G ![x₀, y₀, x₁, y₁]) := fun x₀ y₀ =>
    intervalIntegral.integral_sub
      ((hslice2 F hF x₀ y₀).intervalIntegrable (μ := volume) 0 1)
      ((hslice2 G hG x₀ y₀).intervalIntegrable (μ := volume) 0 1)
  have hstep3 : ∀ x₀,
      (∫ y₀ in (0 : ℝ)..1, ((∫ x₁ in (0 : ℝ)..1, ∫ y₁ in (0 : ℝ)..1, F ![x₀, y₀, x₁, y₁]) -
        (∫ x₁ in (0 : ℝ)..1, ∫ y₁ in (0 : ℝ)..1, G ![x₀, y₀, x₁, y₁]))) =
      (∫ y₀ in (0 : ℝ)..1, ∫ x₁ in (0 : ℝ)..1, ∫ y₁ in (0 : ℝ)..1, F ![x₀, y₀, x₁, y₁]) -
      (∫ y₀ in (0 : ℝ)..1, ∫ x₁ in (0 : ℝ)..1, ∫ y₁ in (0 : ℝ)..1, G ![x₀, y₀, x₁, y₁]) :=
    fun x₀ =>
      intervalIntegral.integral_sub
        ((hslice3 F hF x₀).intervalIntegrable (μ := volume) 0 1)
        ((hslice3 G hG x₀).intervalIntegrable (μ := volume) 0 1)
  simp_rw [show ∀ x₀ y₀ x₁, (∫ y₁ in (0 : ℝ)..1, (F - G) ![x₀, y₀, x₁, y₁]) = _ from hstep1,
    hstep2, hstep3]
  exact intervalIntegral.integral_sub
    ((c3 F hF).intervalIntegrable (μ := volume) 0 1)
    ((c3 G hG).intervalIntegrable (μ := volume) 0 1)

private lemma integralForm4_torus_const_mul (c : ℝ) (F : (Fin 4 → ℝ) → ℝ) (hF : Continuous F)
    (hFp : ∀ (r : Fin 4 → ℝ) (n : Fin 4 → ℤ), F (r + fun a => (n a : ℝ)) = F r)
    (η cη : ∀ x : Torus2, (Fin 4 → TangentSpace 𝓘(ℂ, ComplexTwo) x) → ℝ)
    (h1 : ∀ r, η (tmk (r4ToComplexTwo r)) stdRealFrame = F r)
    (h2 : ∀ r, cη (tmk (r4ToComplexTwo r)) stdRealFrame = c * F r) :
    integralForm4 Torus2 cη = c * integralForm4 Torus2 η := by
  rw [integralForm4_torus cη (fun r => c * F r) (continuous_const.mul hF)
      (fun r n => congrArg (c * ·) (hFp r n)) h2,
    integralForm4_torus η F hF hFp h1]
  have s1 : ∀ x₀ y₀ x₁, (∫ y₁ in (0 : ℝ)..1, c * F ![x₀, y₀, x₁, y₁]) =
      c * ∫ y₁ in (0 : ℝ)..1, F ![x₀, y₀, x₁, y₁] := fun _ _ _ =>
    intervalIntegral.integral_const_mul c _
  have s2 : ∀ x₀ y₀, (∫ x₁ in (0 : ℝ)..1, c * ∫ y₁ in (0 : ℝ)..1, F ![x₀, y₀, x₁, y₁]) =
      c * ∫ x₁ in (0 : ℝ)..1, ∫ y₁ in (0 : ℝ)..1, F ![x₀, y₀, x₁, y₁] := fun _ _ =>
    intervalIntegral.integral_const_mul c _
  have s3 : ∀ x₀,
      (∫ y₀ in (0 : ℝ)..1, c * ∫ x₁ in (0 : ℝ)..1, ∫ y₁ in (0 : ℝ)..1, F ![x₀, y₀, x₁, y₁]) =
      c * ∫ y₀ in (0 : ℝ)..1, ∫ x₁ in (0 : ℝ)..1, ∫ y₁ in (0 : ℝ)..1, F ![x₀, y₀, x₁, y₁] :=
    fun _ => intervalIntegral.integral_const_mul c _
  simp_rw [s1, s2, s3]
  exact intervalIntegral.integral_const_mul c _

private lemma zero_of_nonneg_integral_zero_1d (G : ℝ → ℝ) (hGc : Continuous G)
    (hGnn : ∀ t, 0 ≤ G t) (hGi : (∫ t in (0 : ℝ)..1, G t) = 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, G t = 0 := by
  intro t ht
  by_contra hne
  have hpos : 0 < G t := lt_of_le_of_ne (hGnn t) (Ne.symm hne)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hGc.continuousAt (G t / 2) (half_pos hpos)
  let lo : ℝ := max 0 (t - δ / 2)
  let hi : ℝ := min 1 (t + δ / 2)
  have hlohi : lo < hi := by
    simp only [lo, hi, lt_min_iff, max_lt_iff]
    exact ⟨⟨zero_lt_one, by linarith [ht.2]⟩, ⟨by linarith [ht.1], by linarith⟩⟩
  have h0lo : 0 ≤ lo := le_max_left _ _
  have hhi1 : hi ≤ 1 := min_le_left _ _
  have hlow : ∀ s ∈ Set.Icc lo hi, G t / 2 ≤ G s := fun s hs => by
    have hs1 : t - δ / 2 ≤ s := (le_max_right 0 (t - δ / 2)).trans hs.1
    have hs2 : s ≤ t + δ / 2 := hs.2.trans (min_le_right 1 (t + δ / 2))
    have hd : dist s t < δ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    have hb := hball hd
    rw [Real.dist_eq, abs_lt] at hb
    linarith [hb.1]
  have h1 : (∫ _ in lo..hi, G t / 2) ≤ ∫ s in lo..hi, G s :=
    intervalIntegral.integral_mono_on hlohi.le intervalIntegrable_const
      (hGc.intervalIntegrable (μ := volume) lo hi) hlow
  have h2 : ∫ s in lo..hi, G s ≤ ∫ s in (0 : ℝ)..1, G s := by
    have a1 := intervalIntegral.integral_add_adjacent_intervals
      (hGc.intervalIntegrable (μ := volume) 0 lo)
      (hGc.intervalIntegrable (μ := volume) lo hi)
    have a2 := intervalIntegral.integral_add_adjacent_intervals
      (hGc.intervalIntegrable (μ := volume) 0 hi)
      (hGc.intervalIntegrable (μ := volume) hi 1)
    have p1 : 0 ≤ ∫ s in (0 : ℝ)..lo, G s :=
      intervalIntegral.integral_nonneg h0lo fun s _ => hGnn s
    have p2 : 0 ≤ ∫ s in hi..1, G s :=
      intervalIntegral.integral_nonneg hhi1 fun s _ => hGnn s
    linarith
  simp only [intervalIntegral.integral_const, smul_eq_mul] at h1
  have hgt : 0 < (hi - lo) * (G t / 2) := mul_pos (sub_pos.2 hlohi) (half_pos hpos)
  linarith

private lemma zero_of_nonneg_periodic_integral_zero (N : (Fin 4 → ℝ) → ℝ) (hNc : Continuous N)
    (hNnn : ∀ r, 0 ≤ N r)
    (hNp : ∀ (r : Fin 4 → ℝ) (n : Fin 4 → ℤ), N (r + fun a => (n a : ℝ)) = N r)
    (hNi : (∫ x₀ in (0 : ℝ)..1, ∫ y₀ in (0 : ℝ)..1, ∫ x₁ in (0 : ℝ)..1, ∫ y₁ in (0 : ℝ)..1,
      N ![x₀, y₀, x₁, y₁]) = 0) :
    ∀ r : Fin 4 → ℝ, N r = 0 := by
  have hmk : Continuous (fun p : ((ℝ × ℝ) × ℝ) × ℝ =>
      (![p.1.1.1, p.1.1.2, p.1.2, p.2] : Fin 4 → ℝ)) :=
    continuous_pi fun a => by
      fin_cases a
      · exact continuous_fst.comp (continuous_fst.comp continuous_fst)
      · exact continuous_snd.comp (continuous_fst.comp continuous_fst)
      · exact continuous_snd.comp continuous_fst
      · exact continuous_snd
  have c3 : Continuous (fun p : (ℝ × ℝ) × ℝ =>
      ∫ y₁ in (0 : ℝ)..1, N ![p.1.1, p.1.2, p.2, y₁]) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : (ℝ × ℝ) × ℝ) (y₁ : ℝ) => N ![p.1.1, p.1.2, p.2, y₁]) (hNc.comp hmk) 0 1
  have c2 : Continuous (fun p : ℝ × ℝ =>
      ∫ x₁ in (0 : ℝ)..1, ∫ y₁ in (0 : ℝ)..1, N ![p.1, p.2, x₁, y₁]) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : ℝ × ℝ) (x₁ : ℝ) => ∫ y₁ in (0 : ℝ)..1, N ![p.1, p.2, x₁, y₁]) c3 0 1
  have c1 : Continuous (fun x₀ : ℝ =>
      ∫ y₀ in (0 : ℝ)..1, ∫ x₁ in (0 : ℝ)..1, ∫ y₁ in (0 : ℝ)..1, N ![x₀, y₀, x₁, y₁]) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (x₀ : ℝ) (y₀ : ℝ) =>
        ∫ x₁ in (0 : ℝ)..1, ∫ y₁ in (0 : ℝ)..1, N ![x₀, y₀, x₁, y₁]) c2 0 1
  have hbox : ∀ r : Fin 4 → ℝ, (∀ a, r a ∈ Set.Icc (0 : ℝ) 1) → N r = 0 := fun r hr => by
    have z1 := zero_of_nonneg_integral_zero_1d _ c1
      (fun _ => intervalIntegral.integral_nonneg zero_le_one fun _ _ =>
        intervalIntegral.integral_nonneg zero_le_one fun _ _ =>
          intervalIntegral.integral_nonneg zero_le_one fun _ _ => hNnn _) hNi (r 0) (hr 0)
    have z2 := zero_of_nonneg_integral_zero_1d _
      (c2.comp ((continuous_const : Continuous fun _ : ℝ => r 0).prodMk continuous_id))
      (fun _ => intervalIntegral.integral_nonneg zero_le_one fun _ _ =>
        intervalIntegral.integral_nonneg zero_le_one fun _ _ => hNnn _) z1 (r 1) (hr 1)
    have z3 := zero_of_nonneg_integral_zero_1d _
      (c3.comp ((continuous_const : Continuous fun _ : ℝ => (r 0, r 1)).prodMk continuous_id))
      (fun _ => intervalIntegral.integral_nonneg zero_le_one fun _ _ => hNnn _) z2 (r 2) (hr 2)
    have z4 := zero_of_nonneg_integral_zero_1d _
      (hNc.comp (hmk.comp
        ((continuous_const : Continuous fun _ : ℝ => ((r 0, r 1), r 2)).prodMk continuous_id)))
      (fun _ => hNnn _) z3 (r 3) (hr 3)
    have hrv : (![r 0, r 1, r 2, r 3] : Fin 4 → ℝ) = r := by ext a; fin_cases a <;> rfl
    exact hrv ▸ z4
  intro r
  have hrf : r = fractRep r + fun a => (⌊r a⌋ : ℝ) := by
    ext a; exact (Int.fract_add_floor (r a)).symm
  calc N r = N (fractRep r + fun a => (⌊r a⌋ : ℝ)) := congrArg N hrf
    _ = N (fractRep r) := hNp (fractRep r) (fun a => ⌊r a⌋)
    _ = 0 := hbox (fractRep r) fun a => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

private lemma alphaBasis_orthonormal {ε : ℝ} (hε : 8 * Real.pi ^ 2 * |ε| < 1) :
    ∀ (i j : Fin 4) (sαj : SmoothForm Torus2 2),
      IsHodgeStar2 Torus2 (omegaForm ε) (alphaBasis ε j) sαj →
        integralForm4 Torus2 (fun x v => wedgeEval ((alphaBasis ε i).toFun x) (sαj.toFun x) v) =
          (if i = j then (1 : ℝ) else 0) *
            integralForm4 Torus2
              (fun x v => wedgeEval ((omegaForm ε).toFun x) ((omegaForm ε).toFun x) v) := by
  have horth : ∀ (i j : Fin 4) (sαj : SmoothForm Torus2 2),
      IsHodgeStar2 Torus2 (omegaForm ε) (alphaBasis ε j) sαj →
        integralForm4 Torus2 (fun x v => wedgeEval ((alphaBasis ε i).toFun x) (sαj.toFun x) v) =
          (if i = j then (1 : ℝ) else 0) *
            integralForm4 Torus2
              (fun x v => wedgeEval ((omegaForm ε).toFun x) ((omegaForm ε).toFun x) v) := by
    intro i j sαj hsj
    have huniq := hodgeStar2_unique hε (alphaBasis ε j) sαj (starAlpha ε j) hsj
      (isHodgeStar2_alphaBasis hε j)
    have hfn : (fun x v => wedgeEval ((alphaBasis ε i).toFun x) (sαj.toFun x) v) =
        fun x v => wedgeEval ((alphaBasis ε i).toFun x) ((starAlpha ε j).toFun x) v := by
      ext x v; rw [huniq x]
    rw [hfn, integral_omega_sq]
    let F : (Fin 4 → ℝ) → ℝ := fun r =>
      wedgeEval ((alphaBasis ε i).toFun (tmk (r4ToComplexTwo r)))
        ((starAlpha ε j).toFun (tmk (r4ToComplexTwo r))) stdRealFrame
    have hFc : Continuous F := by
      simp only [F, wedgeEval]
      exact continuous_const.mul (continuous_finsetSum _ fun σ _ =>
        (continuous_const.mul ((torusForm_smooth (alphaBasis ε i) _).continuous.comp
          r4CLE.continuous)).mul
          ((torusForm_smooth (starAlpha ε j) _).continuous.comp r4CLE.continuous))
    have hFp : ∀ (r : Fin 4 → ℝ) (n : Fin 4 → ℤ), F (r + fun a => (n a : ℝ)) = F r := fun r n => by
      dsimp only [F]; rw [show r4ToComplexTwo (r + fun a => (n a : ℝ)) =
        r4ToComplexTwo r + latVec n from r4CLE.map_add r _, tmk_add_latVec]
    rw [integralForm4_torus _ F hFc hFp (fun _ => rfl)]
    -- Pointwise `F r`: equals `0` for `i ≠ j`, `2` for `i = j ∈ {1, 2}`, `2(1 + 2 ε gS)` for `i = j
    -- ∈ {0, 3}`.
    have hpt : ∀ r, F r =
        if i = j then
          (if i = 0 ∨ i = 3 then 2 * (1 + 2 * (ε * gS (r4ToComplexTwo r))) else 2)
        else 0 := fun r => by
      let u := r4ToComplexTwo r
      have ha0 : ((alphaBasis ε 0).toFun (tmk u) : ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ) =
          omegaPt (ε * gS u) := rfl
      have ha1 : ((alphaBasis ε 1).toFun (tmk u) : ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ) =
          hermForm 1 0 0 (-1) := rfl
      have ha2 : ((alphaBasis ε 2).toFun (tmk u) : ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ) =
          hermForm 0 0 1 0 := rfl
      have ha3 : ((alphaBasis ε 3).toFun (tmk u) : ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ) =
          hermForm 0 1 0 0 + (ε * gS u) • hermForm 1 1 0 1 := rfl
      have hs0 : ((starAlpha ε 0).toFun (tmk u) : ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ) =
          (1 : ℝ) • omegaPt (ε * gS u) := rfl
      have hs1 : ((starAlpha ε 1).toFun (tmk u) : ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ) =
          (-1 : ℝ) • hermForm 1 0 0 (-1) := rfl
      have hs2 : ((starAlpha ε 2).toFun (tmk u) : ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ) =
          (-1 : ℝ) • hermForm 0 0 1 0 := rfl
      have hs3 : ((starAlpha ε 3).toFun (tmk u) : ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ) =
          (-1 : ℝ) • (hermForm 0 1 0 0 + (ε * gS u) • hermForm 1 1 0 1) := rfl
      refine (wedgeEval_22_frame ((alphaBasis ε i).toFun (tmk u))
        ((starAlpha ε j).toFun (tmk u)) stdRealFrame).trans ?_
      change _ = if i = j then (if i = 0 ∨ i = 3 then 2 * (1 + 2 * (ε * gS u)) else 2) else 0
      fin_cases i <;> fin_cases j <;>
        (simp [ha0, ha1, ha2, ha3, hs0, hs1, hs2, hs3,
           omegaPt, hermForm, basic2_apply, complexTwoToR4_stdRealFrame]; try ring)
    simp_rw [hpt]
    by_cases hij : i = j
    · subst hij; simp only [ite_true, one_mul]
      by_cases h03 : i = 0 ∨ i = 3
      · simp only [if_pos h03]
        have := integral_omega_sq (ε := ε)
        have hev : ∀ x₀ y₀ x₁ y₁ : ℝ,
            2 * (1 + 2 * (ε * gS (r4ToComplexTwo ![x₀, y₀, x₁, y₁]))) =
              2 + -(16 * Real.pi ^ 2 * ε) * Real.sin (2 * Real.pi * (x₁ + x₀)) := by
          intro x₀ y₀ x₁ y₁; simp [gS, sinS, sCoord, r4ToComplexTwo, add_comm]; ring
        simp_rw [hev, intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]
        have hx1 : ∀ x₀ : ℝ, (∫ x₁ in (0 : ℝ)..1,
            (2 + -(16 * Real.pi ^ 2 * ε) * Real.sin (2 * Real.pi * (x₁ + x₀)))) = 2 := fun x₀ => by
          rw [intervalIntegral.integral_add (f := fun _ : ℝ => (2 : ℝ))
              (g := fun x₁ : ℝ => -(16 * Real.pi ^ 2 * ε) * Real.sin (2 * Real.pi * (x₁ + x₀)))
              intervalIntegrable_const
              ((continuous_const.mul (Real.continuous_sin.comp
                (continuous_const.mul (continuous_id.add continuous_const)))).intervalIntegrable 0
                  1),
            intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
            int_sin_2pi_shift, mul_zero, add_zero, smul_eq_mul]; norm_num
        simp_rw [hx1, intervalIntegral.integral_const, smul_eq_mul]; norm_num
      · simp [if_neg h03]
    · simp [if_neg hij]
  exact horth

private lemma hermForm_zero_of_starAlpha_periods (ε a br bi d : ℝ)
    (hper : ∀ k : Fin 4,
      integralForm4 Torus2
        (fun x v => wedgeEval (hermForm a br bi d) ((starAlpha ε k).toFun x) v) = 0) :
    hermForm a br bi d = 0 := by
  have heval_k : ∀ (k : Fin 4) (c₀ c₁ : ℝ),
      (∀ r, wedgeEval (hermForm a br bi d)
        ((starAlpha ε k).toFun (tmk (r4ToComplexTwo r))) stdRealFrame =
        c₀ + c₁ * gS (r4ToComplexTwo r)) →
      integralForm4 Torus2
        (fun x v => wedgeEval (hermForm a br bi d) ((starAlpha ε k).toFun x) v) = c₀ := by
    intro k c₀ c₁ hpt
    rw [integralForm4_torus _ (fun r => c₀ + c₁ * gS (r4ToComplexTwo r))
      (continuous_const.add (continuous_const.mul
        (contDiff_gS.continuous.comp r4CLE.continuous)))
      (fun r n => congrArg (fun z => c₀ + c₁ * z)
        ((congrArg gS (r4CLE.map_add r _)).trans (gS_periodic (r4ToComplexTwo r) n)))
      hpt]
    have hev : ∀ x₀ y₀ x₁ y₁ : ℝ,
        c₀ + c₁ * gS (r4ToComplexTwo ![x₀, y₀, x₁, y₁]) =
          c₀ + (-(4 * Real.pi ^ 2 * c₁)) * Real.sin (2 * Real.pi * (x₁ + x₀)) := by
      intro x₀ y₀ x₁ y₁; simp [gS, sinS, sCoord, r4ToComplexTwo, add_comm]; ring
    simp_rw [hev, intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]
    have hx1 : ∀ x₀ : ℝ, (∫ x₁ in (0 : ℝ)..1,
        (c₀ + -(4 * Real.pi ^ 2 * c₁) * Real.sin (2 * Real.pi * (x₁ + x₀)))) = c₀ :=
      fun x₀ => by
        rw [intervalIntegral.integral_add (f := fun _ : ℝ => c₀)
            (g := fun x₁ : ℝ =>
              -(4 * Real.pi ^ 2 * c₁) * Real.sin (2 * Real.pi * (x₁ + x₀)))
            intervalIntegrable_const
            ((continuous_const.mul (Real.continuous_sin.comp
              (continuous_const.mul
                (continuous_id.add continuous_const)))).intervalIntegrable (μ := volume) 0 1),
          intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
          int_sin_2pi_shift, mul_zero, add_zero, smul_eq_mul]; linarith
    simp_rw [hx1, intervalIntegral.integral_const, smul_eq_mul]; linarith
  have p0 := (heval_k 0 (a + d) ((a + d - 2 * br) * ε) fun r => by
    let u := r4ToComplexTwo r
    have hs : ((starAlpha ε 0).toFun (tmk u) : ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ) =
        (1 : ℝ) • omegaPt (ε * gS u) := rfl
    refine (wedgeEval_22_frame (hermForm a br bi d)
      ((starAlpha ε 0).toFun (tmk u)) stdRealFrame).trans ?_
    rw [hs]; simp [omegaPt, hermForm, basic2_apply, complexTwoToR4_stdRealFrame]; ring).symm.trans
    (hper 0)
  have p1 := (heval_k 1 (a - d) 0 fun r => by
    let u := r4ToComplexTwo r
    have hs : ((starAlpha ε 1).toFun (tmk u) : ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ) =
        (-1 : ℝ) • hermForm 1 0 0 (-1) := rfl
    refine (wedgeEval_22_frame (hermForm a br bi d)
      ((starAlpha ε 1).toFun (tmk u)) stdRealFrame).trans ?_
    rw [hs]; simp [hermForm, basic2_apply, complexTwoToR4_stdRealFrame]; ring).symm.trans
    (hper 1)
  have p2 := (heval_k 2 (2 * bi) 0 fun r => by
    let u := r4ToComplexTwo r
    have hs : ((starAlpha ε 2).toFun (tmk u) : ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ) =
        (-1 : ℝ) • hermForm 0 0 1 0 := rfl
    refine (wedgeEval_22_frame (hermForm a br bi d)
      ((starAlpha ε 2).toFun (tmk u)) stdRealFrame).trans ?_
    rw [hs]; simp [hermForm, basic2_apply, complexTwoToR4_stdRealFrame]; ring).symm.trans
    (hper 2)
  have p3 := (heval_k 3 (2 * br) (-(a + d - 2 * br) * ε) fun r => by
    let u := r4ToComplexTwo r
    have hs : ((starAlpha ε 3).toFun (tmk u) : ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ) =
        (-1 : ℝ) • (hermForm 0 1 0 0 + (ε * gS u) • hermForm 1 1 0 1) := rfl
    refine (wedgeEval_22_frame (hermForm a br bi d)
      ((starAlpha ε 3).toFun (tmk u)) stdRealFrame).trans ?_
    rw [hs]; simp [hermForm, basic2_apply, complexTwoToR4_stdRealFrame]; ring).symm.trans
    (hper 3)
  have ha0 : a = 0 := by linarith
  have hd0 : d = 0 := by linarith
  have hbr0 : br = 0 := by linarith
  have hbi0 : bi = 0 := by linarith
  rw [ha0, hbr0, hbi0, hd0]; ext w; simp [hermForm]

private lemma fderiv_zero_of_star_closed {ε : ℝ} (hε : 8 * Real.pi ^ 2 * |ε| < 1)
    (γ sγ : SmoothForm Torus2 2) (fR : ComplexTwo → ℝ)
    (hγcl : IsClosedForm Torus2 γ) (hsγcl : IsClosedForm Torus2 sγ)
    (hfR_cd : ContDiff ℝ (⊤ : ℕ∞) fR)
    (hsγ_def : ∀ u (w : Fin 2 → ComplexTwo),
      sγ.toFun (tmk u) w = -(γ.toFun (tmk u) w) +
        (2 * fR u) * (omegaForm ε).toFun (tmk u) w) :
    ∀ u : ComplexTwo, fderiv ℝ fR u = 0 := fun u => by
  have hc := one_add_two_eps_gS_pos hε u
  let e := unitaryONB (ε * gS u)
  obtain ⟨hw01, hw02, hw03, hw12, hw13, hw23⟩ := omegaPt_on_unitaryONB hc
  have htri : ∀ x₀ x₁ x₂ : ComplexTwo,
      (fderiv ℝ fR u x₀) * omegaPt (ε * gS u) ![x₁, x₂] -
      (fderiv ℝ fR u x₁) * omegaPt (ε * gS u) ![x₀, x₂] +
      (fderiv ℝ fR u x₂) * omegaPt (ε * gS u) ![x₀, x₁] = 0 := fun x₀ x₁ x₂ => by
    let v : Fin 3 → ComplexTwo := ![x₀, x₁, x₂]
    have hs0 := (isClosedForm_torus_iff sγ).1 hsγcl u v
    have hg0 := (isClosedForm_torus_iff γ).1 hγcl u v
    have hw0 := (isClosedForm_torus_iff (omegaForm ε)).1 (isKahlerForm_omegaForm hε).2.1 u v
    have hexp : ∀ i : Fin 3,
        fderiv ℝ (fun u' => sγ.toFun (tmk u') (i.removeNth v)) u (v i) =
          -fderiv ℝ (fun u' => γ.toFun (tmk u') (i.removeNth v)) u (v i) +
          2 * fderiv ℝ fR u (v i) * omegaPt (ε * gS u) (i.removeNth v) +
          2 * fR u * fderiv ℝ (fun u' => (omegaForm ε).toFun (tmk u') (i.removeNth v)) u (v i) :=
      fun i => by
        have h1 := ((torusForm_smooth γ (i.removeNth v)).differentiable
          (by norm_num)).differentiableAt.hasFDerivAt (x := u)
        have h2 := (hfR_cd.differentiable (by norm_num)).differentiableAt.hasFDerivAt (x := u)
        have h3 := ((torusForm_smooth (omegaForm ε) (i.removeNth v)).differentiable
          (by norm_num)).differentiableAt.hasFDerivAt (x := u)
        have hfn_i : (fun u' => sγ.toFun (tmk u') (i.removeNth v)) =
            fun u' => -(γ.toFun (tmk u') (i.removeNth v)) +
              (2 * fR u') * (omegaForm ε).toFun (tmk u') (i.removeNth v) :=
          funext fun u' => hsγ_def u' (i.removeNth v)
        rw [hfn_i]
        have hm : HasFDerivAt
            (fun u' => -(γ.toFun (tmk u') (i.removeNth v)) +
              (2 * fR u') * (omegaForm ε).toFun (tmk u') (i.removeNth v)) _ u :=
          h1.neg.add ((h2.const_mul 2).mul h3)
        refine (congrFun (congrArg DFunLike.coe hm.fderiv) (v i)).trans ?_
        change -(fderiv ℝ (fun u' => γ.toFun (tmk u') (i.removeNth v)) u (v i)) +
          ((2 * fR u) *
            fderiv ℝ (fun u' => (omegaForm ε).toFun (tmk u') (i.removeNth v)) u (v i) +
          omegaPt (ε * gS u) (i.removeNth v) *
            (2 * fderiv ℝ fR u (v i))) = _
        ring
    simp_rw [hexp] at hs0
    rw [Fin.sum_univ_three] at hs0 hg0 hw0
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hs0 hg0 hw0
    have hr0 : Fin.removeNth (0 : Fin 3) v = ![x₁, x₂] := by ext i; fin_cases i <;> rfl
    have hr1 : Fin.removeNth (1 : Fin 3) v = ![x₀, x₂] := by ext i; fin_cases i <;> rfl
    have hr2 : Fin.removeNth (2 : Fin 3) v = ![x₀, x₁] := by ext i; fin_cases i <;> rfl
    have mv0 : v 0 = x₀ := rfl
    have mv1 : v 1 = x₁ := rfl
    have mv2 : v 2 = x₂ := rfl
    rw [hr0, hr1, hr2, mv0, mv1, mv2] at hs0 hg0 hw0
    have hp2 : (-1 : ℝ) ^ (2 : ℕ) = 1 := by norm_num
    simp only [pow_zero, pow_one, hp2, one_mul, neg_one_mul] at hs0 hg0 hw0
    linear_combination (1 / 2 : ℝ) * hs0 + (1 / 2 : ℝ) * hg0 - fR u * hw0
  have he0 : fderiv ℝ fR u (e 0) = 0 := by
    have := htri (e 0) (e 2) (e 3); simp [e, hw23, hw03, hw02] at this; exact this
  have he1 : fderiv ℝ fR u (e 1) = 0 := by
    have := htri (e 1) (e 2) (e 3); simp [e, hw23, hw13, hw12] at this; exact this
  have he2 : fderiv ℝ fR u (e 2) = 0 := by
    have := htri (e 0) (e 1) (e 2); simp [e, hw01, hw02, hw12] at this; exact this
  have he3 : fderiv ℝ fR u (e 3) = 0 := by
    have := htri (e 0) (e 1) (e 3); simp [e, hw01, hw03, hw13] at this; exact this
  ext z
  have hpos : Real.sqrt (2 * (1 + 2 * (ε * gS u))) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 (by linarith))
  have hs2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  let r1 : ℝ := Real.sqrt (2 * (1 + 2 * (ε * gS u)))
  let r2 : ℝ := Real.sqrt 2
  have hhalf : ∀ x : ℝ, x ≠ 0 → x / 2 * x⁻¹ = (1 / 2 : ℝ) := fun x hx => by
    rw [div_eq_mul_inv, mul_comm x, mul_assoc, mul_inv_cancel₀ hx, mul_one]; norm_num
  have hr1h := hhalf r1 hpos
  have hr2h := hhalf r2 hs2
  have he0d : e 0 = (r1⁻¹ : ℝ) • (![1, 1] : ComplexTwo) := by
    ext k; fin_cases k <;>
      simp [e, unitaryONB, stdRealFrame, Complex.real_smul, r1, Real.sqrt_mul zero_le_two, mul_comm]
  have he1d : e 1 = (r1⁻¹ : ℝ) • (![Complex.I, Complex.I] : ComplexTwo) := by
    ext k; fin_cases k <;>
      simp [e, unitaryONB, stdRealFrame, Complex.real_smul, r1, Real.sqrt_mul zero_le_two, mul_comm]
  have he2d : e 2 = (r2⁻¹ : ℝ) • (![1, -1] : ComplexTwo) := by
    ext k; fin_cases k <;> simp [e, unitaryONB, stdRealFrame, Complex.real_smul, r2]
  have he3d : e 3 = (r2⁻¹ : ℝ) • (![Complex.I, -Complex.I] : ComplexTwo) := by
    ext k; fin_cases k <;> simp [e, unitaryONB, stdRealFrame, Complex.real_smul, r2]
  have he0s : (r1 / 2) • e 0 = (1 / 2 : ℝ) • (![1, 1] : ComplexTwo) := by
    rw [he0d, smul_smul, hr1h]
  have he1s : (r1 / 2) • e 1 = (1 / 2 : ℝ) • (![Complex.I, Complex.I] : ComplexTwo) := by
    rw [he1d, smul_smul, hr1h]
  have he2s : (r2 / 2) • e 2 = (1 / 2 : ℝ) • (![1, -1] : ComplexTwo) := by
    rw [he2d, smul_smul, hr2h]
  have he3s : (r2 / 2) • e 3 = (1 / 2 : ℝ) • (![Complex.I, -Complex.I] : ComplexTwo) := by
    rw [he3d, smul_smul, hr2h]
  have hsf0 : stdRealFrame 0 = (r1 / 2) • e 0 + (r2 / 2) • e 2 := by
    rw [he0s, he2s]; ext k; fin_cases k <;>
      (simp [stdRealFrame, Complex.real_smul]; try norm_num)
  have hsf1 : stdRealFrame 1 = (r1 / 2) • e 1 + (r2 / 2) • e 3 := by
    rw [he1s, he3s]; ext k; fin_cases k <;>
      (simp [stdRealFrame, Complex.real_smul]; try ring)
  have hsf2 : stdRealFrame 2 = (r1 / 2) • e 0 - (r2 / 2) • e 2 := by
    rw [he0s, he2s]; ext k; fin_cases k <;>
      (simp [stdRealFrame, Complex.real_smul]; try norm_num)
  have hsf3 : stdRealFrame 3 = (r1 / 2) • e 1 - (r2 / 2) • e 3 := by
    rw [he1s, he3s]; ext k; fin_cases k <;>
      (simp [stdRealFrame, Complex.real_smul]; try ring)
  have hsf : ∀ a : Fin 4, fderiv ℝ fR u (stdRealFrame a) = 0 := fun a => by
    fin_cases a
    · change fderiv ℝ fR u (stdRealFrame 0) = 0; rw [hsf0]; simp [he0, he2]
    · change fderiv ℝ fR u (stdRealFrame 1) = 0; rw [hsf1]; simp [he1, he3]
    · change fderiv ℝ fR u (stdRealFrame 2) = 0; rw [hsf2]; simp [he0, he2]
    · change fderiv ℝ fR u (stdRealFrame 3) = 0; rw [hsf3]; simp [he1, he3]
  conv_lhs => rw [complexTwo_expand z]
  simp [map_sum, map_smul, hsf]

private lemma isOrthonormalHarmonic11Basis_alphaBasis {ε : ℝ} (hε : 8 * Real.pi ^ 2 * |ε| < 1) :
    IsOrthonormalHarmonic11Basis Torus2 (m := 3) (omegaForm ε) (alphaBasis ε) := by
  have horth := alphaBasis_orthonormal hε
  refine ⟨rfl, isHarmonic11_alphaBasis hε, ?_, ?_, horth⟩
  · -- Linear independence of `alphaBasis ε`: evaluate at `tmk 0` (`gS 0 = 0`).
    intro c hc
    have h0 := hc (tmk 0)
    have hg0 : gS 0 = 0 := by simp [gS, sinS, sCoord]
    have hev : ∀ a b : Fin 4,
        (∑ i : Fin 4, c i • (alphaBasis ε i).toFun (tmk 0)) ![stdRealFrame a, stdRealFrame b] = 0 :=
      fun a b => by rw [h0]; rfl
    have e01 := hev 0 1; have e23 := hev 2 3; have e02 := hev 0 2; have e03 := hev 0 3
    have hev' : ∀ a b : Fin 4,
        c 0 * (alphaBasis ε 0).toFun (tmk 0) ![stdRealFrame a, stdRealFrame b] +
        c 1 * (alphaBasis ε 1).toFun (tmk 0) ![stdRealFrame a, stdRealFrame b] +
        c 2 * (alphaBasis ε 2).toFun (tmk 0) ![stdRealFrame a, stdRealFrame b] +
        c 3 * (alphaBasis ε 3).toFun (tmk 0) ![stdRealFrame a, stdRealFrame b] = 0 := fun a b => by
      have h := hev a b; rw [Fin.sum_univ_four] at h
      simpa only [AlternatingMap.add_apply, AlternatingMap.smul_apply, smul_eq_mul] using h
    have e01 := hev' 0 1; have e23 := hev' 2 3; have e02 := hev' 0 2; have e03 := hev' 0 3
    have h0a : ∀ w : Fin 2 → ComplexTwo,
        (alphaBasis ε 0).toFun (tmk 0) w = (hermForm 1 0 0 1) w := fun w => by
      change (omegaPt (ε * gS 0)) w = (hermForm 1 0 0 1) w
      rw [hg0, mul_zero]; simp [omegaPt, hermForm]
    have h1a : ∀ w : Fin 2 → ComplexTwo,
        (alphaBasis ε 1).toFun (tmk 0) w = (hermForm 1 0 0 (-1)) w := fun _ => rfl
    have h2a : ∀ w : Fin 2 → ComplexTwo,
        (alphaBasis ε 2).toFun (tmk 0) w = (hermForm 0 0 1 0) w := fun _ => rfl
    have h3a : ∀ w : Fin 2 → ComplexTwo,
        (alphaBasis ε 3).toFun (tmk 0) w = (hermForm 0 1 0 0) w := fun w => by
      change (hermForm 0 1 0 0) w + (ε * gS 0) * (hermForm 1 1 0 1) w = (hermForm 0 1 0 0) w
      rw [hg0, mul_zero, zero_mul, add_zero]
    have hrw_e : ∀ a b : Fin 4,
        c 0 * (alphaBasis ε 0).toFun (tmk 0) ![stdRealFrame a, stdRealFrame b] +
        c 1 * (alphaBasis ε 1).toFun (tmk 0) ![stdRealFrame a, stdRealFrame b] +
        c 2 * (alphaBasis ε 2).toFun (tmk 0) ![stdRealFrame a, stdRealFrame b] +
        c 3 * (alphaBasis ε 3).toFun (tmk 0) ![stdRealFrame a, stdRealFrame b] =
        c 0 * (hermForm 1 0 0 1) ![stdRealFrame a, stdRealFrame b] +
        c 1 * (hermForm 1 0 0 (-1)) ![stdRealFrame a, stdRealFrame b] +
        c 2 * (hermForm 0 0 1 0) ![stdRealFrame a, stdRealFrame b] +
        c 3 * (hermForm 0 1 0 0) ![stdRealFrame a, stdRealFrame b] := fun a b => by
      exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
        (congrArg (c 0 * ·) (h0a _)) (congrArg (c 1 * ·) (h1a _)))
        (congrArg (c 2 * ·) (h2a _))) (congrArg (c 3 * ·) (h3a _))
    rw [hrw_e] at e01 e23 e02 e03
    simp [hermForm, basic2_apply, complexTwoToR4_stdRealFrame] at e01 e23 e02 e03
    ext i; fin_cases i
    · change c 0 = 0; linarith
    · change c 1 = 0; linarith
    · change c 2 = 0; linarith
    · change c 3 = 0; linarith
  · -- Completeness: every `β ∈ ℋ^{1,1}_{ω_ε}(Torus2)` is in `span(alphaBasis ε)`.
    intro β ⟨hβ11, hβcl, sβ, hsβ, hsβcl⟩
    let p : Fin 4 → ℝ := fun j =>
      (1 / 2 : ℝ) * integralForm4 Torus2
        (fun x v => wedgeEval (β.toFun x) ((starAlpha ε j).toFun x) v)
    refine ⟨p, ?_⟩
    -- Form `γ = β - ∑ j, p j • α_ε j`, which is also `ω_ε`-harmonic with all 4 periods zero.
    let γ : SmoothForm Torus2 2 := mkTorusForm
      (fun u => (β.toFun (tmk u) : ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ) -
        ∑ j : Fin 4, p j • ((alphaBasis ε j).toFun (tmk u) : ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ))
      (fun u n => by dsimp only; rw [tmk_add_latVec])
      (fun v => by
        have hsm : ContDiff ℝ (⊤ : ℕ∞)
            (fun u => β.toFun (tmk u) v - ∑ j : Fin 4, p j * (alphaBasis ε j).toFun (tmk u) v) :=
          (torusForm_smooth β v).sub
            (ContDiff.sum fun j _ => contDiff_const.mul (torusForm_smooth (alphaBasis ε j) v))
        have hsub_app : ∀ u,
            ((β.toFun (tmk u) : ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ) -
              ∑ j : Fin 4, p j • ((alphaBasis ε j).toFun (tmk u) : ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ)) v =
            β.toFun (tmk u) v - ∑ j : Fin 4, p j * (alphaBasis ε j).toFun (tmk u) v := fun u => by
          change β.toFun (tmk u) v -
            (∑ j : Fin 4, p j • ((alphaBasis ε j).toFun (tmk u) : ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ)) v =
              _
          rw [Fin.sum_univ_four, Fin.sum_univ_four]; rfl
        exact (funext hsub_app) ▸ hsm)
    have hγ_eval : ∀ u (w : Fin 2 → ComplexTwo),
        γ.toFun (tmk u) w = β.toFun (tmk u) w - ∑ j : Fin 4, p j *
          (alphaBasis ε j).toFun (tmk u) w :=
      fun u w => by
        change β.toFun (tmk u) w -
          (∑ j : Fin 4, p j • ((alphaBasis ε j).toFun (tmk u) : ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ)) w = _
        rw [Fin.sum_univ_four, Fin.sum_univ_four]; rfl
    have hγ11 : IsReal11Form Torus2 γ := fun x v w => by
      obtain ⟨u, rfl⟩ := surjective_tmk x
      refine (hγ_eval u ![Complex.I • v, Complex.I • w]).trans (Eq.trans ?_ (hγ_eval u ![v,
          w]).symm)
      refine congrArg₂ Sub.sub (hβ11 (tmk u) v w) ?_
      exact Finset.sum_congr rfl fun j _ =>
        congrArg (p j * ·) ((isHarmonic11_alphaBasis hε j).1 (tmk u) v w)
    have hγcl : IsClosedForm Torus2 γ := by
      rw [isClosedForm_torus_iff]; intro u v
      have hfd : ∀ i : Fin 3,
          fderiv ℝ (fun u' => γ.toFun (tmk u') (i.removeNth v)) u (v i) =
            fderiv ℝ (fun u' => β.toFun (tmk u') (i.removeNth v)) u (v i) -
            ∑ j : Fin 4, p j * fderiv ℝ
              (fun u' => (alphaBasis ε j).toFun (tmk u') (i.removeNth v)) u (v i) := fun i => by
        have hb := ((torusForm_smooth β (i.removeNth v)).differentiable
          (by norm_num)).differentiableAt.hasFDerivAt (x := u)
        have hs : HasFDerivAt (fun u' => ∑ j : Fin 4,
            p j * (alphaBasis ε j).toFun (tmk u') (i.removeNth v))
            (∑ j : Fin 4, p j • fderiv ℝ
              (fun u' => (alphaBasis ε j).toFun (tmk u') (i.removeNth v)) u) u :=
          HasFDerivAt.fun_sum fun j _ =>
            (((torusForm_smooth (alphaBasis ε j) (i.removeNth v)).differentiable
              (by norm_num)).differentiableAt.hasFDerivAt).const_mul (p j)
        simp_rw [hγ_eval]
        have hdiff : HasFDerivAt
            (fun u' => β.toFun (tmk u') (i.removeNth v) -
              ∑ j : Fin 4, p j * (alphaBasis ε j).toFun (tmk u') (i.removeNth v))
            (fderiv ℝ (fun u' => β.toFun (tmk u') (i.removeNth v)) u -
              ∑ j : Fin 4, p j •
                fderiv ℝ (fun u' => (alphaBasis ε j).toFun (tmk u') (i.removeNth v)) u) u :=
          hb.sub hs
        refine (congrFun (congrArg DFunLike.coe hdiff.fderiv) (v i)).trans ?_
        change fderiv ℝ (fun u' => β.toFun (tmk u') (i.removeNth v)) u (v i) -
          (∑ j : Fin 4, p j •
            fderiv ℝ (fun u' => (alphaBasis ε j).toFun (tmk u') (i.removeNth v)) u) (v i) = _
        refine congrArg (_ - ·) ?_
        rw [Fin.sum_univ_four, Fin.sum_univ_four]; rfl
      simp_rw [hfd, mul_sub, Finset.sum_sub_distrib,
        (isClosedForm_torus_iff β).1 hβcl u v, Finset.mul_sum]
      rw [zero_sub, neg_eq_zero, Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hcj := (isClosedForm_torus_iff (alphaBasis ε j)).1 (isHarmonic11_alphaBasis hε j).2.1 u v
      have hrw : (∑ x : Fin 3, (-1 : ℝ) ^ (x : ℕ) *
          (p j * fderiv ℝ (fun u' => (alphaBasis ε j).toFun (tmk u') (x.removeNth v)) u (v x))) =
          p j * ∑ x : Fin 3, (-1 : ℝ) ^ (x : ℕ) *
            fderiv ℝ (fun u' => (alphaBasis ε j).toFun (tmk u') (x.removeNth v)) u (v x) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
      rw [hrw, hcj, mul_zero]
    -- Explicit Hodge star `sγ` of `γ`: `sγ(u) = -γ(u) + (2 * f(u)) • ω_ε(u)` is closed.
    let fR : ComplexTwo → ℝ := fun u =>
      wedgeEval (γ.toFun (tmk u)) (omegaPt (ε * gS u)) stdRealFrame /
        (2 * (1 + 2 * (ε * gS u)))
    have hfR_cd : ContDiff ℝ (⊤ : ℕ∞) fR := by
      refine ContDiff.div ?_
        (contDiff_const.mul (contDiff_const.add
          (contDiff_const.mul (contDiff_const.mul contDiff_gS))))
        (fun u => ne_of_gt (mul_pos zero_lt_two (one_add_two_eps_gS_pos hε u)))
      simp only [wedgeEval]
      refine contDiff_const.mul (ContDiff.sum fun σ _ => (contDiff_const.mul
        (torusForm_smooth γ _)).mul ?_)
      exact torusForm_smooth (omegaForm ε) _
    have hfR_per : IsLatPeriodic fR := fun u n => by
      dsimp only [fR]; rw [tmk_add_latVec, gS_periodic]
    have hω2_std : ∀ u, wedgeEval (omegaPt (ε * gS u)) (omegaPt (ε * gS u)) stdRealFrame =
        2 * (1 + 2 * (ε * gS u)) := fun u => by
      rw [wedgeEval_22_frame]; simp [omegaPt, hermForm, basic2_apply, complexTwoToR4_stdRealFrame]
      ring
    let γLift : ComplexTwo → ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ := fun u => γ.toFun (tmk u)
    have hγLift_per : ∀ u (n : Fin 4 → ℤ), γLift (u + latVec n) = γLift u :=
      fun u n => by dsimp only [γLift]; rw [tmk_add_latVec]
    let sγ : SmoothForm Torus2 2 := mkTorusForm
      (fun u => -γLift u + (2 * fR u) • omegaPt (ε * gS u))
      (fun u n => by simp only [hγLift_per u n, hfR_per u n, gS_periodic u n])
      (fun v => (torusForm_smooth γ v).neg.add
        ((contDiff_const.mul hfR_cd).mul (torusForm_smooth (omegaForm ε) v)))
    have hsγ : IsHodgeStar2 Torus2 (omegaForm ε) γ sγ := by
      intro x α s hs v; obtain ⟨u, rfl⟩ := surjective_tmk x
      have hc := one_add_two_eps_gS_pos hε u
      refine hodgeStar2_pointwise_of_is11 hc (omegaForm ε) (tmk u) rfl
        (γ.toFun (tmk u)) (hγ11 (tmk u)) (fR u) ?_ α s hs v
      rw [hω2_std u]; simp only [fR]
      exact (div_mul_cancel₀ _ (ne_of_gt (mul_pos zero_lt_two hc))).symm
    -- Also `sβ - ∑ p j • starAlpha ε j` is a Hodge star of `γ`, hence equals `sγ`, so `sγ` is
    -- closed.
    let sγ' : SmoothForm Torus2 2 := mkTorusForm
      (fun u => (sβ.toFun (tmk u) : ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ) -
        ∑ j : Fin 4, p j • ((starAlpha ε j).toFun (tmk u) : ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ))
      (fun u n => by dsimp only; rw [tmk_add_latVec])
      (fun v => by
        have hsm : ContDiff ℝ (⊤ : ℕ∞)
            (fun u => sβ.toFun (tmk u) v -
              ∑ j : Fin 4, p j * (starAlpha ε j).toFun (tmk u) v) :=
          (torusForm_smooth sβ v).sub
            (ContDiff.sum fun j _ => contDiff_const.mul (torusForm_smooth (starAlpha ε j) v))
        have happ : ∀ u,
            ((sβ.toFun (tmk u) : ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ) -
              ∑ j : Fin 4, p j • ((starAlpha ε j).toFun (tmk u) : ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ)) v =
            sβ.toFun (tmk u) v - ∑ j : Fin 4, p j * (starAlpha ε j).toFun (tmk u) v := fun u => by
          change sβ.toFun (tmk u) v -
            (∑ j : Fin 4, p j •
              ((starAlpha ε j).toFun (tmk u) : ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ)) v = _
          rw [Fin.sum_univ_four, Fin.sum_univ_four]; rfl
        exact (funext happ) ▸ hsm)
    have hsγ'_eval : ∀ u (w : Fin 2 → ComplexTwo),
        sγ'.toFun (tmk u) w =
          sβ.toFun (tmk u) w - ∑ j : Fin 4, p j * (starAlpha ε j).toFun (tmk u) w := fun u w => by
      change sβ.toFun (tmk u) w -
        (∑ j : Fin 4, p j •
          ((starAlpha ε j).toFun (tmk u) : ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ)) w = _
      rw [Fin.sum_univ_four, Fin.sum_univ_four]; rfl
    have hsγ' : IsHodgeStar2 Torus2 (omegaForm ε) γ sγ' := by
      intro x α s hs v; obtain ⟨u, rfl⟩ := surjective_tmk x
      have hc := one_add_two_eps_gS_pos hε u
      let e := unitaryONB (ε * gS u)
      have he : IsMetricONB (omegaForm ε) (tmk u) e := fun a b =>
        unitaryONB_orthonormal hc a b
      let inn : (ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ) → ℝ := fun δ =>
        (1 / 2 : ℝ) * ∑ a : Fin 4, ∑ b : Fin 4, α ![e a, e b] * δ ![e a, e b]
      have hs_eq : s = inn (β.toFun (tmk u)) -
          ∑ j : Fin 4, p j * inn ((alphaBasis ε j).toFun (tmk u)) := by
        have h1 := (hs.2 e he).symm.trans
          ((isCovectorInner2_omegaPt hc (omegaForm ε) (tmk u) rfl α (γ.toFun (tmk u))).2 e he)
        refine h1.trans ?_
        change (1 / 2 : ℝ) * ∑ a : Fin 4, ∑ b : Fin 4,
            α ![e a, e b] * γ.toFun (tmk u) ![e a, e b] =
          (1 / 2 : ℝ) * (∑ a : Fin 4, ∑ b : Fin 4,
            α ![e a, e b] * β.toFun (tmk u) ![e a, e b]) -
          ∑ j : Fin 4, p j * ((1 / 2 : ℝ) * ∑ a : Fin 4, ∑ b : Fin 4,
            α ![e a, e b] * (alphaBasis ε j).toFun (tmk u) ![e a, e b])
        have hge : ∀ a b : Fin 4, γ.toFun (tmk u) ![e a, e b] =
            β.toFun (tmk u) ![e a, e b] -
              ∑ j : Fin 4, p j * (alphaBasis ε j).toFun (tmk u) ![e a, e b] :=
          fun a b => hγ_eval u ![e a, e b]
        simp_rw [hge, mul_sub, Finset.sum_sub_distrib, mul_sub]
        congr 1
        simp_rw [Finset.mul_sum]
        calc ∑ a : Fin 4, ∑ b : Fin 4, ∑ j : Fin 4,
              (1 / 2 : ℝ) * (α ![e a, e b] * (p j * (alphaBasis ε j).toFun (tmk u) ![e a, e b]))
            = ∑ a : Fin 4, ∑ j : Fin 4, ∑ b : Fin 4,
              (1 / 2 : ℝ) * (α ![e a, e b] * (p j * (alphaBasis ε j).toFun (tmk u) ![e a, e b])) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ j : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
              (1 / 2 : ℝ) * (α ![e a, e b] * (p j * (alphaBasis ε j).toFun (tmk u) ![e a, e b])) :=
              Finset.sum_comm
          _ = ∑ j : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
              p j * ((1 / 2 : ℝ) * (α ![e a, e b] * (alphaBasis ε j).toFun (tmk u) ![e a, e b])) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                Finset.sum_congr rfl fun _ _ => by ring
      have hb := hsβ (tmk u) α _ (isCovectorInner2_omegaPt hc _ _ rfl α _) v
      have hj := fun j => isHodgeStar2_alphaBasis hε j (tmk u) α _
        (isCovectorInner2_omegaPt hc _ _ rfl α _) v
      have hlin : wedgeEval α (sγ'.toFun (tmk u)) v =
          wedgeEval α (sβ.toFun (tmk u)) v -
            ∑ j : Fin 4, p j * wedgeEval α ((starAlpha ε j).toFun (tmk u)) v := by
        unfold wedgeEval
        have hterm : ∀ σ : Equiv.Perm (Fin (2 + 2)),
            ((Equiv.Perm.sign σ : ℤ) : ℝ) * α (fun i => v (σ (Fin.castAdd 2 i))) *
              sγ'.toFun (tmk u) (fun i => v (σ (Fin.natAdd 2 i))) =
            ((Equiv.Perm.sign σ : ℤ) : ℝ) * α (fun i => v (σ (Fin.castAdd 2 i))) *
              sβ.toFun (tmk u) (fun i => v (σ (Fin.natAdd 2 i))) -
            ∑ j : Fin 4, p j * (((Equiv.Perm.sign σ : ℤ) : ℝ) *
              α (fun i => v (σ (Fin.castAdd 2 i))) *
              (starAlpha ε j).toFun (tmk u) (fun i => v (σ (Fin.natAdd 2 i)))) := fun σ => by
          refine (congrArg (_ * ·) (hsγ'_eval u (fun i => v (σ (Fin.natAdd 2 i))))).trans ?_
          rw [mul_sub, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun j _ => by ring
        simp_rw [hterm, Finset.sum_sub_distrib, mul_sub]
        congr 1; rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun σ _ => by ring
      rw [hlin, hb, hs_eq, sub_mul, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun j _ => ?_
      rw [hj j]; exact (mul_assoc (p j) (inn ((alphaBasis ε j).toFun (tmk u)))
        (kahlerVolume (omegaForm ε) (tmk u) v)).symm
    have hsγ_eq := hodgeStar2_unique hε γ sγ sγ' hsγ hsγ'
    have hsγcl : IsClosedForm Torus2 sγ := by
      rw [isClosedForm_torus_iff]; intro u v
      have hfn : ∀ i : Fin 3, (fun u' => sγ.toFun (tmk u') (i.removeNth v)) =
          fun u' => sγ'.toFun (tmk u') (i.removeNth v) := fun i =>
        funext fun u' => by rw [hsγ_eq (tmk u')]
      simp_rw [hfn]
      have hfd : ∀ i : Fin 3,
          fderiv ℝ (fun u' => sγ'.toFun (tmk u') (i.removeNth v)) u (v i) =
            fderiv ℝ (fun u' => sβ.toFun (tmk u') (i.removeNth v)) u (v i) -
            ∑ j : Fin 4, p j * fderiv ℝ
              (fun u' => (starAlpha ε j).toFun (tmk u') (i.removeNth v)) u (v i) := fun i => by
        have hb := ((torusForm_smooth sβ (i.removeNth v)).differentiable
          (by norm_num)).differentiableAt.hasFDerivAt (x := u)
        have hs : HasFDerivAt
            (fun u' => ∑ j : Fin 4, p j * (starAlpha ε j).toFun (tmk u') (i.removeNth v))
            (∑ j : Fin 4, p j •
              fderiv ℝ (fun u' => (starAlpha ε j).toFun (tmk u') (i.removeNth v)) u) u :=
          HasFDerivAt.fun_sum fun j _ =>
            (((torusForm_smooth (starAlpha ε j) (i.removeNth v)).differentiable
              (by norm_num)).differentiableAt.hasFDerivAt).const_mul (p j)
        let w := i.removeNth v
        have hfev : (fun u' => sγ'.toFun (tmk u') w) =
            fun u' => sβ.toFun (tmk u') w -
              ∑ j : Fin 4, p j * (starAlpha ε j).toFun (tmk u') w :=
          funext fun u' => hsγ'_eval u' w
        have hdiff : HasFDerivAt
            (fun u' => sβ.toFun (tmk u') w -
              ∑ j : Fin 4, p j * (starAlpha ε j).toFun (tmk u') w)
            (fderiv ℝ (fun u' => sβ.toFun (tmk u') w) u -
              ∑ j : Fin 4, p j • fderiv ℝ (fun u' => (starAlpha ε j).toFun (tmk u') w) u) u :=
          hb.sub hs
        have h1 : fderiv ℝ (fun u' => sγ'.toFun (tmk u') w) u (v i) =
            fderiv ℝ (fun u' => sβ.toFun (tmk u') w -
              ∑ j : Fin 4, p j * (starAlpha ε j).toFun (tmk u') w) u (v i) :=
          congrArg (fun f => fderiv ℝ f u (v i)) hfev
        have h2 : fderiv ℝ (fun u' => sβ.toFun (tmk u') w -
              ∑ j : Fin 4, p j * (starAlpha ε j).toFun (tmk u') w) u (v i) =
            fderiv ℝ (fun u' => sβ.toFun (tmk u') w) u (v i) -
              (∑ j : Fin 4, p j •
                fderiv ℝ (fun u' => (starAlpha ε j).toFun (tmk u') w) u) (v i) :=
          congrFun (congrArg DFunLike.coe hdiff.fderiv) (v i)
        have h3 : (∑ j : Fin 4, p j •
              fderiv ℝ (fun u' => (starAlpha ε j).toFun (tmk u') w) u) (v i) =
            ∑ j : Fin 4, p j *
              fderiv ℝ (fun u' => (starAlpha ε j).toFun (tmk u') w) u (v i) := by
          rw [Fin.sum_univ_four, Fin.sum_univ_four]
          simp only [add_apply, smul_apply, smul_eq_mul]
        exact h1.trans (h2.trans
          (congrArg (fderiv ℝ (fun u' => sβ.toFun (tmk u') w) u (v i) - ·) h3))
      have hcl_sa : ∀ j, IsClosedForm Torus2 (starAlpha ε j) := fun j => by
        obtain ⟨_, _, s', hs', hcl'⟩ := isHarmonic11_alphaBasis hε j
        have hu' := hodgeStar2_unique hε _ (starAlpha ε j) s' (isHodgeStar2_alphaBasis hε j) hs'
        rw [isClosedForm_torus_iff]; intro u₁ v₁
        have hfe : ∀ i : Fin 3, (fun u' => (starAlpha ε j).toFun (tmk u') (i.removeNth v₁)) =
            fun u' => s'.toFun (tmk u') (i.removeNth v₁) :=
          fun i => funext fun u' => by rw [hu' (tmk u')]
        simp_rw [hfe]; exact (isClosedForm_torus_iff s').1 hcl' u₁ v₁
      simp_rw [hfd, mul_sub, Finset.sum_sub_distrib, (isClosedForm_torus_iff sβ).1 hsβcl u v,
        Finset.mul_sum]
      rw [zero_sub, neg_eq_zero, Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hrw : (∑ x : Fin 3, (-1 : ℝ) ^ (x : ℕ) *
          (p j * fderiv ℝ (fun u' => (starAlpha ε j).toFun (tmk u') (x.removeNth v)) u (v x))) =
          p j * ∑ x : Fin 3, (-1 : ℝ) ^ (x : ℕ) *
            fderiv ℝ (fun u' => (starAlpha ε j).toFun (tmk u') (x.removeNth v)) u (v x) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
      rw [hrw, (isClosedForm_torus_iff (starAlpha ε j)).1 (hcl_sa j) u v, mul_zero]
    -- Deduce `fderiv ℝ fR u = 0` for all `u` (since `2 df ∧ ω_ε = 0` and `· ∧ ω_ε` is injective).
    have hfR_deriv0 : ∀ u : ComplexTwo, fderiv ℝ fR u = 0 :=
      fderiv_zero_of_star_closed hε γ sγ fR hγcl hsγcl hfR_cd fun _ _ => rfl
    have hfR_const : ∀ u, fR u = fR 0 := fun u =>
      is_const_of_fderiv_eq_zero (hfR_cd.differentiable (by norm_num)) hfR_deriv0 u 0
    -- All 4 period integrals `∫ γ ∧ starAlpha ε k = 0`.
    have hint_lin := integralForm4_torus_sub
    have hwp : ∀ (ξ ζ : SmoothForm Torus2 2) (r : Fin 4 → ℝ) (n : Fin 4 → ℤ),
        wedgeEval (ξ.toFun (tmk (r4ToComplexTwo (r + fun a => (n a : ℝ)))))
          (ζ.toFun (tmk (r4ToComplexTwo (r + fun a => (n a : ℝ))))) stdRealFrame =
        wedgeEval (ξ.toFun (tmk (r4ToComplexTwo r)))
          (ζ.toFun (tmk (r4ToComplexTwo r))) stdRealFrame := fun ξ ζ r n => by
      have hru : tmk (r4ToComplexTwo (r + fun a => (n a : ℝ))) = tmk (r4ToComplexTwo r) := by
        rw [show r4ToComplexTwo (r + fun a => (n a : ℝ)) =
          r4ToComplexTwo r + latVec n from r4CLE.map_add r _, tmk_add_latVec]
      exact congrArg (fun x => wedgeEval (ξ.toFun x) (ζ.toFun x) stdRealFrame) hru
    have hwc : ∀ (ξ ζ : SmoothForm Torus2 2),
        Continuous (fun r : Fin 4 → ℝ =>
          wedgeEval (ξ.toFun (tmk (r4ToComplexTwo r)))
            (ζ.toFun (tmk (r4ToComplexTwo r))) stdRealFrame) := fun ξ ζ => by
      simp only [wedgeEval]
      exact continuous_const.mul (continuous_finsetSum _ fun σ _ =>
        (continuous_const.mul ((torusForm_smooth ξ _).continuous.comp r4CLE.continuous)).mul
          ((torusForm_smooth ζ _).continuous.comp r4CLE.continuous))
    have hγ_per0 : ∀ k : Fin 4,
        integralForm4 Torus2
          (fun x v => wedgeEval (γ.toFun x) ((starAlpha ε k).toFun x) v) = 0 := fun k => by
      let partF : Finset (Fin 4) → SmoothForm Torus2 2 := fun S => mkTorusForm
        (fun u => ∑ j ∈ S, p j • ((alphaBasis ε j).toFun (tmk u) : ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ))
        (fun u n => by dsimp only; rw [tmk_add_latVec])
        (fun v => by
          have hsm : ContDiff ℝ (⊤ : ℕ∞)
              (fun u => ∑ j ∈ S, p j * (alphaBasis ε j).toFun (tmk u) v) :=
            ContDiff.sum fun j _ => contDiff_const.mul (torusForm_smooth (alphaBasis ε j) v)
          have heq : (fun u =>
              (∑ j ∈ S, p j • ((alphaBasis ε j).toFun (tmk u) : ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ)) v) =
              fun u => ∑ j ∈ S, p j * (alphaBasis ε j).toFun (tmk u) v :=
            funext fun u => alt2_finset_sum_apply S p
              (fun j => (alphaBasis ε j).toFun (tmk u)) v
          exact heq ▸ hsm)
      let sumForm : SmoothForm Torus2 2 := partF Finset.univ
      have hsub := hint_lin _ _ (hwc β (starAlpha ε k)) (hwc sumForm (starAlpha ε k))
        (hwp β (starAlpha ε k)) (hwp sumForm (starAlpha ε k))
        (fun x v => wedgeEval (β.toFun x) ((starAlpha ε k).toFun x) v)
        (fun x v => wedgeEval (sumForm.toFun x) ((starAlpha ε k).toFun x) v)
        (fun x v => wedgeEval (γ.toFun x) ((starAlpha ε k).toFun x) v)
        (fun _ => rfl) (fun _ => rfl)
        (fun r => by
          let u := r4ToComplexTwo r
          have hsf_ev : ∀ w : Fin 2 → ComplexTwo,
              sumForm.toFun (tmk u) w = ∑ j : Fin 4, p j * (alphaBasis ε j).toFun (tmk u) w :=
            fun w => alt2_finset_sum_apply Finset.univ p
              (fun j => (alphaBasis ε j).toFun (tmk u)) w
          unfold wedgeEval; rw [← mul_sub, ← Finset.sum_sub_distrib]
          congr 1; refine Finset.sum_congr rfl fun σ _ => ?_
          let w : Fin 2 → ComplexTwo := fun i => stdRealFrame (σ (Fin.castAdd 2 i))
          have hg_w : γ.toFun (tmk u) w = β.toFun (tmk u) w - sumForm.toFun (tmk u) w :=
            (hγ_eval u w).trans (congrArg (β.toFun (tmk u) w - ·) (hsf_ev w).symm)
          change _ * γ.toFun (tmk u) w * _ =
            _ * β.toFun (tmk u) w * _ - _ * sumForm.toFun (tmk u) w * _
          rw [hg_w]; ring)
      have hsum_val : integralForm4 Torus2
          (fun x v => wedgeEval (sumForm.toFun x) ((starAlpha ε k).toFun x) v) = 2 * p k := by
        have hsc : ∀ (c : ℝ) (ξ : SmoothForm Torus2 2),
            integralForm4 Torus2
              (fun x v => c * wedgeEval (ξ.toFun x) ((starAlpha ε k).toFun x) v) =
            c * integralForm4 Torus2
              (fun x v => wedgeEval (ξ.toFun x) ((starAlpha ε k).toFun x) v) := fun c ξ => by
          exact integralForm4_torus_const_mul c _ (hwc ξ (starAlpha ε k))
            (hwp ξ (starAlpha ε k)) _ _ (fun _ => rfl) (fun _ => rfl)
        have hpair : ∀ j : Fin 4,
            integralForm4 Torus2
              (fun x v => wedgeEval ((alphaBasis ε j).toFun x) ((starAlpha ε k).toFun x) v) =
              if j = k then 2 else 0 := fun j => by
          rw [horth j k (starAlpha ε k) (isHodgeStar2_alphaBasis hε k), integral_omega_sq]
          split_ifs <;> ring
        -- Split `sumForm = partF Finset.univ` into its 4 summands using `hint_lin`:
        have hfin : ∀ S : Finset (Fin 4),
            integralForm4 Torus2
              (fun x v => wedgeEval ((partF S).toFun x) ((starAlpha ε k).toFun x) v) =
            ∑ j ∈ S, p j * (if j = k then 2 else 0) := fun S => by
          induction S using Finset.induction_on with
          | empty =>
            rw [Finset.sum_empty]
            rw [integralForm4_torus _ (fun _ => 0) continuous_const (fun _ _ => rfl)
              (fun r => by
                let u := r4ToComplexTwo r
                have hz : ∀ w : Fin 2 → ComplexTwo, (partF ∅).toFun (tmk u) w = 0 := fun _ => rfl
                unfold wedgeEval
                refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun σ _ => ?_)
                change _ * (partF ∅).toFun (tmk u) _ * _ = 0
                rw [hz]; ring)]
            simp
          | insert j S hjS ih =>
            have hstep := hint_lin _ _ (hwc (partF (insert j S)) (starAlpha ε k))
              (hwc (partF S) (starAlpha ε k))
              (hwp (partF (insert j S)) (starAlpha ε k))
              (hwp (partF S) (starAlpha ε k))
              (fun x v => wedgeEval ((partF (insert j S)).toFun x) ((starAlpha ε k).toFun x) v)
              (fun x v => wedgeEval ((partF S).toFun x) ((starAlpha ε k).toFun x) v)
              (fun x v => p j * wedgeEval ((alphaBasis ε j).toFun x) ((starAlpha ε k).toFun x) v)
              (fun _ => rfl) (fun _ => rfl)
              (fun r => by
                let u := r4ToComplexTwo r
                have hins : ∀ w : Fin 2 → ComplexTwo,
                    (partF (insert j S)).toFun (tmk u) w - (partF S).toFun (tmk u) w =
                      p j * (alphaBasis ε j).toFun (tmk u) w := fun w => by
                  have h1 := alt2_finset_sum_apply (insert j S) p
                    (fun l => (alphaBasis ε l).toFun (tmk u)) w
                  have h2 := alt2_finset_sum_apply S p
                    (fun l => (alphaBasis ε l).toFun (tmk u)) w
                  let g : Fin 4 → ℝ := fun l =>
                    p l * ((alphaBasis ε l).toFun (tmk u) : ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ) w
                  have h1' : (partF (insert j S)).toFun (tmk u) w = ∑ l ∈ insert j S, g l := h1
                  have h2' : (partF S).toFun (tmk u) w = ∑ l ∈ S, g l := h2
                  rw [h1', h2', Finset.sum_insert hjS, add_sub_cancel_right]
                unfold wedgeEval; rw [← mul_sub, ← Finset.sum_sub_distrib, ← mul_assoc,
                  mul_comm (p j), mul_assoc, Finset.mul_sum]
                congr 1; refine Finset.sum_congr rfl fun σ _ => ?_
                let w : Fin 2 → ComplexTwo := fun i => stdRealFrame (σ (Fin.castAdd 2 i))
                let z : Fin 2 → ComplexTwo := fun i => stdRealFrame (σ (Fin.natAdd 2 i))
                have hw := hins w
                have hmul : ((Equiv.Perm.sign σ : ℤ) : ℝ) * (partF (insert j S)).toFun (tmk u) w *
                    (starAlpha ε k).toFun (tmk u) z -
                  ((Equiv.Perm.sign σ : ℤ) : ℝ) * (partF S).toFun (tmk u) w *
                    (starAlpha ε k).toFun (tmk u) z =
                  ((Equiv.Perm.sign σ : ℤ) : ℝ) *
                    ((partF (insert j S)).toFun (tmk u) w - (partF S).toFun (tmk u) w) *
                    (starAlpha ε k).toFun (tmk u) z := by ring
                exact (hmul.trans (by rw [hw]; ring)).symm)
            rw [hsc, hpair j, ih] at hstep
            rw [Finset.sum_insert hjS]; linarith
        have hfu := hfin Finset.univ
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hfu
        exact hfu.trans (mul_comm _ _)
      rw [hsub, hsum_val]; dsimp only [p]; ring
    have hfR_zero : ∀ u, fR u = 0 := fun u => by
      rw [hfR_const u]
      have h0 := hγ_per0 0
      have hfn : ∀ r, wedgeEval (γ.toFun (tmk (r4ToComplexTwo r)))
          ((starAlpha ε 0).toFun (tmk (r4ToComplexTwo r))) stdRealFrame =
          fR 0 * wedgeEval ((omegaForm ε).toFun (tmk (r4ToComplexTwo r)))
            ((omegaForm ε).toFun (tmk (r4ToComplexTwo r))) stdRealFrame := fun r => by
        let u := r4ToComplexTwo r
        have h1 : ((starAlpha ε 0).toFun (tmk u) : ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ) =
            omegaPt (ε * gS u) := by
          ext w; change (1 : ℝ) * (omegaPt (ε * gS u)) w = (omegaPt (ε * gS u)) w; exact one_mul _
        have hwe : wedgeEval (γ.toFun (tmk u)) ((starAlpha ε 0).toFun (tmk u)) stdRealFrame =
            wedgeEval (γ.toFun (tmk u)) (omegaPt (ε * gS u)) stdRealFrame :=
          congrArg (fun z => wedgeEval (γ.toFun (tmk u)) z stdRealFrame) h1
        rw [hwe, ← hfR_const u]
        change wedgeEval (γ.toFun (tmk u)) (omegaPt (ε * gS u)) stdRealFrame =
          fR u * wedgeEval (omegaPt (ε * gS u)) (omegaPt (ε * gS u)) stdRealFrame
        rw [hω2_std u]
        exact (div_mul_cancel₀ _ (ne_of_gt (mul_pos zero_lt_two
          (one_add_two_eps_gS_pos hε u)))).symm
      have hmul0 := integralForm4_torus_const_mul (fR 0) _ (hwc (omegaForm ε) (omegaForm ε))
        (hwp (omegaForm ε) (omegaForm ε))
        (fun x v => wedgeEval ((omegaForm ε).toFun x) ((omegaForm ε).toFun x) v)
        (fun x v => wedgeEval (γ.toFun x) ((starAlpha ε 0).toFun x) v)
        (fun _ => rfl) hfn
      rw [h0, integral_omega_sq (ε := ε)] at hmul0
      linarith
    -- Decompose `γ = γ₀ + d η` with constant `(1, 1)`-form `γ₀`; show `γ₀ = 0`, then `γ = 0`.
    obtain ⟨γ₀, η, dη, hγ₀11, hdη, hγ_dec⟩ := closed11_eq_const_add_exact γ hγ11 hγcl
    have hγ₀_zero : γ₀ = 0 := by
      rw [eq_hermForm_of_is11 γ₀ hγ₀11]
      set a := γ₀ ![stdRealFrame 0, stdRealFrame 1]
      set br := γ₀ ![stdRealFrame 0, stdRealFrame 3]
      set bi := -γ₀ ![stdRealFrame 0, stdRealFrame 2]
      set d := γ₀ ![stdRealFrame 2, stdRealFrame 3]
      let γ₀F : SmoothForm Torus2 2 := mkTorusForm (fun _ => hermForm a br bi d)
        (fun _ _ => rfl) (fun _ => contDiff_const)
      have hper_γ₀ : ∀ k : Fin 4,
          integralForm4 Torus2
            (fun x v => wedgeEval (γ₀F.toFun x) ((starAlpha ε k).toFun x) v) = 0 := fun k => by
        have hcl_sa : IsClosedForm Torus2 (starAlpha ε k) := by
          obtain ⟨_, _, s', hs', hcl'⟩ := isHarmonic11_alphaBasis hε k
          have hu' := hodgeStar2_unique hε _ (starAlpha ε k) s' (isHodgeStar2_alphaBasis hε k) hs'
          rw [isClosedForm_torus_iff]; intro u₁ v₁
          have hfe : ∀ i : Fin 3, (fun u' => (starAlpha ε k).toFun (tmk u') (i.removeNth v₁)) =
              fun u' => s'.toFun (tmk u') (i.removeNth v₁) :=
            fun i => funext fun u' => by rw [hu' (tmk u')]
          simp_rw [hfe]; exact (isClosedForm_torus_iff s').1 hcl' u₁ v₁
        have hex0 := integral_exact_wedge_closed η dη (starAlpha ε k) hdη hcl_sa
        have hsub := hint_lin _ _ (hwc γ (starAlpha ε k)) (hwc γ₀F (starAlpha ε k))
          (hwp γ (starAlpha ε k)) (hwp γ₀F (starAlpha ε k))
          (fun x v => wedgeEval (γ.toFun x) ((starAlpha ε k).toFun x) v)
          (fun x v => wedgeEval (γ₀F.toFun x) ((starAlpha ε k).toFun x) v)
          (fun x v => wedgeEval (dη.toFun x) ((starAlpha ε k).toFun x) v)
          (fun _ => rfl) (fun _ => rfl)
          (fun r => by
            let u := r4ToComplexTwo r
            have hde : ∀ w : Fin 2 → ComplexTwo,
                dη.toFun (tmk u) w = γ.toFun (tmk u) w - γ₀F.toFun (tmk u) w := fun w => by
              have hdec : γ.toFun (tmk u) w - γ₀ w = dη.toFun (tmk u) w := hγ_dec (tmk u) w
              have hg0w : γ₀ w = γ₀F.toFun (tmk u) w :=
                congrArg (fun z : ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ => z w)
                  (eq_hermForm_of_is11 γ₀ hγ₀11)
              linarith
            unfold wedgeEval; rw [← mul_sub, ← Finset.sum_sub_distrib]
            congr 1; refine Finset.sum_congr rfl fun σ _ => ?_
            let w : Fin 2 → ComplexTwo := fun i => stdRealFrame (σ (Fin.castAdd 2 i))
            exact (congrArg (fun t => _ * t * _) (hde w)).trans (by ring))
        linarith [hγ_per0 k]
      exact hermForm_zero_of_starAlpha_periods ε a br bi d fun k => by
        have hk := hper_γ₀ k
        have hfn : (fun (x : Torus2) (v : Fin 4 → TangentSpace 𝓘(ℂ, ComplexTwo) x) =>
            wedgeEval (γ₀F.toFun x) ((starAlpha ε k).toFun x) v) =
            fun x v => wedgeEval (hermForm a br bi d) ((starAlpha ε k).toFun x) v := by
          ext x v; obtain ⟨u, rfl⟩ := surjective_tmk x; rfl
        rwa [hfn] at hk
    -- Now `γ = dη` and `sγ = -γ`, so `∫ ⟨γ, γ⟩ vol_ε = ∫ γ ∧ sγ = -∫ dη ∧ γ = 0`, hence `γ = 0`.
    have hnorm0 : integralForm4 Torus2 (fun x v => wedgeEval (γ.toFun x) (sγ.toFun x) v) = 0 := by
      have hex := integral_exact_wedge_closed η dη sγ hdη hsγcl
      have heq : ∀ x, dη.toFun x = γ.toFun x := fun x => by
        obtain ⟨u, rfl⟩ := surjective_tmk x
        ext w
        have hd : γ.toFun (tmk u) w - γ₀ w = dη.toFun (tmk u) w := hγ_dec (tmk u) w
        have hz : γ₀ w = 0 := by rw [hγ₀_zero]; rfl
        linarith
      simpa only [heq] using hex
    let N : (Fin 4 → ℝ) → ℝ := fun r =>
      let u := r4ToComplexTwo r
      let e := unitaryONB (ε * gS u)
      ((1 / 2 : ℝ) * ∑ a : Fin 4, ∑ b : Fin 4, (γ.toFun (tmk u) ![e a, e b]) ^ 2) *
        (1 + 2 * (ε * gS u))
    have hN_eq : ∀ r, wedgeEval (γ.toFun (tmk (r4ToComplexTwo r)))
        (sγ.toFun (tmk (r4ToComplexTwo r))) stdRealFrame = N r := fun r => by
      let u := r4ToComplexTwo r
      have hc := one_add_two_eps_gS_pos hε u
      have := hsγ (tmk u) (γ.toFun (tmk u)) _
        (isCovectorInner2_omegaPt hc (omegaForm ε) (tmk u) rfl _ _) stdRealFrame
      rw [this]; unfold kahlerVolume
      change ((1 / 2 : ℝ) * ∑ a : Fin 4, ∑ b : Fin 4,
          γ.toFun (tmk u) ![unitaryONB (ε * gS u) a, unitaryONB (ε * gS u) b] *
          γ.toFun (tmk u) ![unitaryONB (ε * gS u) a, unitaryONB (ε * gS u) b]) *
        ((1 / 2 : ℝ) * wedgeEval (omegaPt (ε * gS u)) (omegaPt (ε * gS u)) stdRealFrame) = N r
      rw [hω2_std u]; dsimp only [N, u]; simp only [sq]; ring
    have hNc : Continuous N := (funext hN_eq) ▸ hwc γ sγ
    have hN_nn : ∀ r, 0 ≤ N r := fun r =>
      mul_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ =>
        Finset.sum_nonneg fun b _ => sq_nonneg _))
        (one_add_two_eps_gS_pos hε _).le
    rw [integralForm4_torus _ N hNc (fun r n => by
      rw [← hN_eq, ← hN_eq, show r4ToComplexTwo (r + fun a => (n a : ℝ)) =
        r4ToComplexTwo r + latVec n from r4CLE.map_add r _, tmk_add_latVec]) hN_eq] at hnorm0
    have hNp : ∀ (r : Fin 4 → ℝ) (n : Fin 4 → ℤ), N (r + fun a => (n a : ℝ)) = N r :=
      fun r n => by rw [← hN_eq, ← hN_eq]; exact hwp γ sγ r n
    have hN_zero : ∀ r : Fin 4 → ℝ, N r = 0 :=
      zero_of_nonneg_periodic_integral_zero N hNc hN_nn hNp hnorm0
    intro x; obtain ⟨u, rfl⟩ := surjective_tmk x
    suffices hγ0 : (γ.toFun (tmk u) : ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ) = 0 by
      ext w
      have h1 := (congrArg (fun z : ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ => z w) hγ0).symm.trans
        (hγ_eval u w)
      have h2 : β.toFun (tmk u) w = ∑ j : Fin 4, p j * (alphaBasis ε j).toFun (tmk u) w :=
        sub_eq_zero.1 h1.symm
      exact h2.trans (alt2_finset_sum_apply Finset.univ p
        (fun j => (alphaBasis ε j).toFun (tmk u)) w).symm
    have hNu := hN_zero (complexTwoToR4 u)
    dsimp only [N] at hNu
    rw [show r4ToComplexTwo (complexTwoToR4 u) = u from r4CLE.right_inv u] at hNu
    have hc := one_add_two_eps_gS_pos hε u
    have hsum0 : ∑ a : Fin 4, ∑ b : Fin 4,
        (γ.toFun (tmk u) ![unitaryONB (ε * gS u) a, unitaryONB (ε * gS u) b]) ^ 2 = 0 := by
      have := (mul_eq_zero.1 hNu).resolve_right (ne_of_gt hc)
      linarith
    have hent : ∀ a b : Fin 4,
        γ.toFun (tmk u) ![unitaryONB (ε * gS u) a, unitaryONB (ε * gS u) b] = 0 := fun a b => by
      have h1 : ∑ b' : Fin 4,
          (γ.toFun (tmk u) ![unitaryONB (ε * gS u) a, unitaryONB (ε * gS u) b']) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => sq_nonneg _).1 hsum0 a (Finset.mem_univ a)
      exact sq_eq_zero_iff.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
        sq_nonneg _).1 h1 b (Finset.mem_univ b))
    -- Since `unitaryONB (ε * gS u)` spans `ComplexTwo`, `γ.toFun (tmk u) = 0`.
    have hspan : ∀ z : ComplexTwo, ∃ t : Fin 4 → ℝ,
        z = ∑ a : Fin 4, t a • unitaryONB (ε * gS u) a := fun z => by
      have hli : LinearIndependent ℝ (unitaryONB (ε * gS u)) := by
        rw [Fintype.linearIndependent_iff]; intro t ht a
        have h0 := congrArg (fun w => omegaPt (ε * gS u)
          ![w, Complex.I • unitaryONB (ε * gS u) a]) ht
        have hm := alt2_sum_left (omegaPt (ε * gS u)) Finset.univ
          (fun b => t b • unitaryONB (ε * gS u) b) (Complex.I • unitaryONB (ε * gS u) a)
        have hz : omegaPt (ε * gS u) ![0, Complex.I • unitaryONB (ε * gS u) a] = 0 := by
          have h := alt2_smul_left (omegaPt (ε * gS u)) (0 : ℝ) 0
            (Complex.I • unitaryONB (ε * gS u) a)
          rwa [zero_smul, zero_mul] at h
        rw [hm, hz] at h0
        have hsm : ∀ b, omegaPt (ε * gS u)
            ![t b • unitaryONB (ε * gS u) b, Complex.I • unitaryONB (ε * gS u) a] =
            t b * (if b = a then 1 else 0) := fun b => by
          rw [← unitaryONB_orthonormal hc b a]
          simpa [upd2_0, upd2_1, upd1_0] using (omegaPt (ε * gS u)).map_update_smul
            ![unitaryONB (ε * gS u) b, Complex.I • unitaryONB (ε * gS u) a]
            0 (t b) (unitaryONB (ε * gS u) b)
        simpa [hsm] using h0
      have hfr : Module.finrank ℝ ComplexTwo = 4 :=
        (r4CLE.toLinearEquiv.finrank_eq).symm.trans (Module.finrank_fin_fun ℝ)
      let bas : Module.Basis (Fin 4) ℝ ComplexTwo :=
        basisOfLinearIndependentOfCardEqFinrank hli (by simp [hfr])
      exact ⟨fun a => bas.repr z a, by simpa [bas] using (bas.sum_repr z).symm⟩
    ext v
    obtain ⟨t0, ht0⟩ := hspan (v 0)
    obtain ⟨t1, ht1⟩ := hspan (v 1)
    let γu : ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ := γ.toFun (tmk u)
    let v' : Fin 2 → ComplexTwo := v
    change γu v' = 0
    have hv : v' = ![v' 0, v' 1] := by ext i; fin_cases i <;> rfl
    have ht0' : v' 0 = ∑ a : Fin 4, t0 a • unitaryONB (ε * gS u) a := ht0
    have ht1' : v' 1 = ∑ b : Fin 4, t1 b • unitaryONB (ε * gS u) b := ht1
    rw [hv, ht0', ht1', alt2_sum_left γu Finset.univ
      (fun a => t0 a • unitaryONB (ε * gS u) a) (∑ b, t1 b • unitaryONB (ε * gS u) b)]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [alt2_smul_left γu (t0 a) (unitaryONB (ε * gS u) a) _,
      alt2_sum_right γu (unitaryONB (ε * gS u) a) Finset.univ
        (fun b => t1 b • unitaryONB (ε * gS u) b)]
    suffices hz : ∑ b : Fin 4, γu ![unitaryONB (ε * gS u) a, t1 b • unitaryONB (ε * gS u) b] = 0 by
      rw [hz, mul_zero]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [alt2_smul_right γu (unitaryONB (ε * gS u) a) (t1 b) (unitaryONB (ε * gS u) b)]
    have heab : γu ![unitaryONB (ε * gS u) a, unitaryONB (ε * gS u) b] = 0 := hent a b
    rw [heab, mul_zero]

/-- Verification of `IsFormalityPotentials` and `C_{1111}(ω_ε) = 24 π² ε²`, refuting `main`. -/
private lemma isFormalityPotentials_potFamily {ε : ℝ} (hε : 8 * Real.pi ^ 2 * |ε| < 1) :
    IsFormalityPotentials Torus2 (omegaForm ε) (alphaBasis ε)
      (potFamily ε) (potLapFamily ε) := by
  refine ⟨fun i j => ?_, fun i j => ?_, fun i j sαj hsj x v => ?_, fun i j => ?_⟩
  · simp only [potFamily]; by_cases h : (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 2)
    · have h' : (j = 1 ∧ i = 1) ∨ (j = 2 ∧ i = 2) := by tauto
      rw [if_pos h, if_pos h']
    · have h' : ¬((j = 1 ∧ i = 1) ∨ (j = 2 ∧ i = 2)) := by tauto
      rw [if_neg h, if_neg h']
  · simp only [potFamily, potLapFamily]
    split_ifs
    · exact isHodgeLaplacian_potFun hε
    · exact isHodgeLaplacian_zero hε
  · have huniq := hodgeStar2_unique hε (alphaBasis ε j) sαj (starAlpha ε j) hsj
      (isHodgeStar2_alphaBasis hε j)
    rw [huniq x]
    obtain ⟨u, rfl⟩ := surjective_tmk x
    have hpos := ne_of_gt (one_add_two_eps_gS_pos hε u)
    let lhs4 := wedgeMap ((alphaBasis ε i).toFun (tmk u)) ((starAlpha ε j).toFun (tmk u))
    let rhs4 := (((if i = j then (1 : ℝ) else 0) + potLapFamily ε i j (tmk u)) •
      wedgeMap ((omegaForm ε).toFun (tmk u)) ((omegaForm ε).toFun (tmk u)))
    suffices h : lhs4 stdRealFrame = rhs4 stdRealFrame by
      exact alt4_eq_of_stdRealFrame h v
    change wedgeEval ((alphaBasis ε i).toFun (tmk u)) ((starAlpha ε j).toFun (tmk u))
        stdRealFrame =
      ((if i = j then (1 : ℝ) else 0) + potLapFamily ε i j (tmk u)) *
        wedgeEval ((omegaForm ε).toFun (tmk u)) ((omegaForm ε).toFun (tmk u)) stdRealFrame
    have ha0 : ((alphaBasis ε 0).toFun (tmk u) : ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ) =
        omegaPt (ε * gS u) := rfl
    have ha1 : ((alphaBasis ε 1).toFun (tmk u) : ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ) =
        hermForm 1 0 0 (-1) := rfl
    have ha2 : ((alphaBasis ε 2).toFun (tmk u) : ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ) =
        hermForm 0 0 1 0 := rfl
    have ha3 : ((alphaBasis ε 3).toFun (tmk u) : ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ) =
        hermForm 0 1 0 0 + (ε * gS u) • hermForm 1 1 0 1 := rfl
    have hs0 : ((starAlpha ε 0).toFun (tmk u) : ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ) =
        (1 : ℝ) • omegaPt (ε * gS u) := rfl
    have hs1 : ((starAlpha ε 1).toFun (tmk u) : ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ) =
        (-1 : ℝ) • hermForm 1 0 0 (-1) := rfl
    have hs2 : ((starAlpha ε 2).toFun (tmk u) : ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ) =
        (-1 : ℝ) • hermForm 0 0 1 0 := rfl
    have hs3 : ((starAlpha ε 3).toFun (tmk u) : ComplexTwo [⋀^Fin 2]→ₗ[ℝ] ℝ) =
        (-1 : ℝ) • (hermForm 0 1 0 0 + (ε * gS u) • hermForm 1 1 0 1) := rfl
    have hw : wedgeEval ((omegaForm ε).toFun (tmk u)) ((omegaForm ε).toFun (tmk u))
        stdRealFrame = 2 * (1 + 2 * (ε * gS u)) := by
      refine (wedgeEval_22_frame (omegaPt (ε * gS u)) (omegaPt (ε * gS u)) stdRealFrame).trans ?_
      simp [omegaPt, hermForm, basic2_apply, complexTwoToR4_stdRealFrame]; ring
    have hlhs := wedgeEval_22_frame ((alphaBasis ε i).toFun (tmk u))
      ((starAlpha ε j).toFun (tmk u)) stdRealFrame
    refine hlhs.trans (Eq.trans ?_ (congrArg (_ * ·) hw.symm))
    have hcancel : (1 + potLap ε (tmk u)) * (2 * (1 + 2 * (ε * gS u))) = 2 := by
      change (1 + -(2 * (ε * gS u)) / (1 + 2 * (ε * gS u))) * (2 * (1 + 2 * (ε * gS u))) = 2
      have h1 : 1 + -(2 * (ε * gS u)) / (1 + 2 * (ε * gS u)) = (1 + 2 * (ε * gS u))⁻¹ := by
        rw [one_add_div hpos]; ring_nf
      rw [h1, show 2 * (1 + 2 * (ε * gS u)) = (1 + 2 * (ε * gS u)) * 2 by ring,
        inv_mul_cancel_left₀ hpos]
    let W : ℝ := 2 * (1 + 2 * (ε * gS u))
    have hcase : ∀ a b : Fin 4,
        ((if a = b then (1 : ℝ) else 0) + potLapFamily ε a b (tmk u)) * W =
        if a = b then (if a = 0 ∨ a = 3 then W else 2) else 0 := by
      have aux : ∀ (P : ℝ) (hP : (1 + P) * W = 2) (a b : Fin 4),
          ((if a = b then (1 : ℝ) else 0) +
            (if (a = 1 ∧ b = 1) ∨ (a = 2 ∧ b = 2) then P else 0)) * W =
          if a = b then (if a = 0 ∨ a = 3 then W else 2) else 0 := by
        intro P hP a b
        by_cases hab : a = b
        · subst hab
          fin_cases a
          · simp
          · simpa using hP
          · simpa using hP
          · simp
        · have hne1 : ¬ ((a = 1 ∧ b = 1) ∨ (a = 2 ∧ b = 2)) := by
            rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact hab rfl
          simp [hab, hne1]
      intro a b; dsimp only [potLapFamily]
      rw [apply_ite (fun f : Torus2 → ℝ => f (tmk u))]
      exact aux (potLap ε (tmk u)) hcancel a b
    refine Eq.trans ?_ (hcase i j).symm
    change _ = if i = j then (if i = 0 ∨ i = 3 then 2 * (1 + 2 * (ε * gS u)) else 2) else 0
    by_cases hij : i = j
    · subst hij
      fin_cases i <;>
        (simp [ha0, ha1, ha2, ha3, hs0, hs1, hs2, hs3,
           omegaPt, hermForm, basic2_apply, complexTwoToR4_stdRealFrame]; try ring)
    · rw [if_neg hij]
      fin_cases i <;> fin_cases j <;>
        (first | exact (hij rfl).elim |
          (simp [ha0, ha1, ha2, ha3, hs0, hs1, hs2, hs3,
             omegaPt, hermForm, basic2_apply, complexTwoToR4_stdRealFrame]; try ring))
  · simp only [potFamily]
    split_ifs
    · let F : (Fin 4 → ℝ) → ℝ := fun r =>
        let u := r4ToComplexTwo r
        (ε * sinS u + 4 * Real.pi ^ 2 * ε ^ 2) * (2 * (1 + 2 * (ε * gS u)))
      have hFc : Continuous F :=
        ((continuous_const.mul (contDiff_sinS.continuous.comp r4CLE.continuous)).add
          continuous_const).mul (continuous_const.mul (continuous_const.add
          (continuous_const.mul (continuous_const.mul
            (contDiff_gS.continuous.comp r4CLE.continuous)))))
      have hFp : ∀ (r : Fin 4 → ℝ) (n : Fin 4 → ℤ), F (r + fun a => (n a : ℝ)) = F r :=
        fun r n => by
          dsimp only [F]
          rw [show r4ToComplexTwo (r + fun a => (n a : ℝ)) =
            r4ToComplexTwo r + latVec n from r4CLE.map_add r _, sinS_periodic, gS_periodic]
      have hFeq : ∀ r, potFun ε (tmk (r4ToComplexTwo r)) *
          wedgeEval ((omegaForm ε).toFun (tmk (r4ToComplexTwo r)))
            ((omegaForm ε).toFun (tmk (r4ToComplexTwo r))) stdRealFrame = F r := fun r => by
        change (ε * sinS _ + 4 * Real.pi ^ 2 * ε ^ 2) *
          wedgeEval (omegaPt _) (omegaPt _) stdRealFrame = F r
        dsimp only [F]; congr 1
        rw [wedgeEval_22_frame]
        simp [omegaPt, hermForm, basic2_apply, complexTwoToR4_stdRealFrame]; ring
      rw [integralForm4_torus _ F hFc hFp hFeq]
      have hev : ∀ x₀ y₀ x₁ y₁ : ℝ, F ![x₀, y₀, x₁, y₁] =
          8 * Real.pi ^ 2 * ε ^ 2 +
          (2 * ε - 64 * Real.pi ^ 4 * ε ^ 3) * Real.sin (2 * Real.pi * (x₁ + x₀)) +
          (-(16 * Real.pi ^ 2 * ε ^ 2)) * (Real.sin (2 * Real.pi * (x₁ + x₀))) ^ 2 := by
        intro x₀ y₀ x₁ y₁; simp [F, gS, sinS, sCoord, r4ToComplexTwo, add_comm]; ring
      simp_rw [hev, intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]
      have hx1 : ∀ x₀ : ℝ, (∫ x₁ in (0 : ℝ)..1,
          (8 * Real.pi ^ 2 * ε ^ 2 +
           (2 * ε - 64 * Real.pi ^ 4 * ε ^ 3) * Real.sin (2 * Real.pi * (x₁ + x₀)) +
           -(16 * Real.pi ^ 2 * ε ^ 2) * Real.sin (2 * Real.pi * (x₁ + x₀)) ^ 2)) = 0 :=
        fun x₀ => by
          have cs : Continuous (fun x₁ : ℝ => Real.sin (2 * Real.pi * (x₁ + x₀))) :=
            Real.continuous_sin.comp (continuous_const.mul (continuous_id.add continuous_const))
          rw [intervalIntegral.integral_add (f := fun x₁ => 8 * Real.pi ^ 2 * ε ^ 2 + (2 * ε - 64 *
              Real.pi ^ 4 * ε ^ 3) * Real.sin (2 * Real.pi * (x₁ + x₀)))
              (g := fun x₁ => -(16 * Real.pi ^ 2 * ε ^ 2) * Real.sin (2 * Real.pi * (x₁ + x₀)) ^ 2)
              ((continuous_const.add (continuous_const.mul cs)).intervalIntegrable 0 1)
              ((continuous_const.mul (cs.pow 2)).intervalIntegrable 0 1),
            intervalIntegral.integral_add (f := fun _ => 8 * Real.pi ^ 2 * ε ^ 2)
              (g := fun x₁ => (2 * ε - 64 * Real.pi ^ 4 * ε ^ 3) * Real.sin (2 * Real.pi * (x₁ +
                x₀)))
              intervalIntegrable_const
              ((continuous_const.mul cs).intervalIntegrable 0 1),
            intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const_mul, int_sin_2pi_shift, int_sin_sq_2pi_shift,
            smul_eq_mul]
          ring
      simp_rw [hx1, intervalIntegral.integral_zero]
    · rw [integralForm4_torus _ (fun _ => 0) continuous_const (fun _ _ => rfl)
        (fun _ => by simp)]
      simp

private lemma formalityConst_1111 {ε : ℝ} (hε : 8 * Real.pi ^ 2 * |ε| < 1) :
    formalityConst Torus2 (omegaForm ε) (potFamily ε) (potLapFamily ε) 1 1 1 1 =
      24 * Real.pi ^ 2 * ε ^ 2 := by
  let F : (Fin 4 → ℝ) → ℝ := fun r =>
    let u := r4ToComplexTwo r
    3 * (ε * sinS u + 4 * Real.pi ^ 2 * ε ^ 2) * (-(4 * (ε * gS u)))
  have hFc : Continuous F :=
    (continuous_const.mul ((continuous_const.mul
      (contDiff_sinS.continuous.comp r4CLE.continuous)).add continuous_const)).mul
      (continuous_const.mul (continuous_const.mul
        (contDiff_gS.continuous.comp r4CLE.continuous))).neg
  have hFp : ∀ (r : Fin 4 → ℝ) (n : Fin 4 → ℤ), F (r + fun a => (n a : ℝ)) = F r := fun r n => by
    dsimp only [F]; rw [show r4ToComplexTwo (r + fun a => (n a : ℝ)) =
      r4ToComplexTwo r + latVec n from r4CLE.map_add r _, sinS_periodic, gS_periodic]
  have hFeq : ∀ r,
      (let x := tmk (r4ToComplexTwo r)
       (potFamily ε 1 1 x * potLapFamily ε 1 1 x +
        potFamily ε 1 1 x * potLapFamily ε 1 1 x +
        potFamily ε 1 1 x * potLapFamily ε 1 1 x) *
        wedgeEval ((omegaForm ε).toFun x) ((omegaForm ε).toFun x) stdRealFrame) = F r := fun r => by
    have hpos := ne_of_gt (one_add_two_eps_gS_pos hε (r4ToComplexTwo r))
    have hw : wedgeEval ((omegaForm ε).toFun (tmk (r4ToComplexTwo r)))
        ((omegaForm ε).toFun (tmk (r4ToComplexTwo r))) stdRealFrame =
        2 * (1 + 2 * (ε * gS (r4ToComplexTwo r))) := by
      change wedgeEval (omegaPt _) (omegaPt _) stdRealFrame = _
      rw [wedgeEval_22_frame]; simp [omegaPt, hermForm, basic2_apply, complexTwoToR4_stdRealFrame]
      ring
    simp only [potFamily, potLapFamily, Fin.isValue, and_self, true_or, ite_true, hw]
    let u := r4ToComplexTwo r
    let a := ε * sinS u + 4 * Real.pi ^ 2 * ε ^ 2
    let d := 1 + 2 * (ε * gS u)
    change (a * (-(2 * (ε * gS u)) / d) + a * (-(2 * (ε * gS u)) / d) +
      a * (-(2 * (ε * gS u)) / d)) * (2 * d) = 3 * a * -(4 * (ε * gS u))
    have h1 : (a * (-(2 * (ε * gS u)) / d) + a * (-(2 * (ε * gS u)) / d) +
        a * (-(2 * (ε * gS u)) / d)) * (2 * d) =
        (3 * a * -(4 * (ε * gS u))) * (d⁻¹ * d) := by
      simp only [div_eq_mul_inv]; ring
    rw [h1, inv_mul_cancel₀ hpos, mul_one]
  unfold formalityConst
  rw [integralForm4_torus _ F hFc hFp hFeq]
  have hev : ∀ x₀ y₀ x₁ y₁ : ℝ, F ![x₀, y₀, x₁, y₁] =
      (192 * Real.pi ^ 4 * ε ^ 3) * Real.sin (2 * Real.pi * (x₁ + x₀)) +
      (48 * Real.pi ^ 2 * ε ^ 2) * (Real.sin (2 * Real.pi * (x₁ + x₀))) ^ 2 := by
    intro x₀ y₀ x₁ y₁; simp [F, gS, sinS, sCoord, r4ToComplexTwo, add_comm]; ring
  simp_rw [hev, intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]
  have hx1 : ∀ x₀ : ℝ, (∫ x₁ in (0 : ℝ)..1,
      (192 * Real.pi ^ 4 * ε ^ 3 * Real.sin (2 * Real.pi * (x₁ + x₀)) +
       48 * Real.pi ^ 2 * ε ^ 2 * Real.sin (2 * Real.pi * (x₁ + x₀)) ^ 2)) =
      24 * Real.pi ^ 2 * ε ^ 2 := fun x₀ => by
    have cs : Continuous (fun x₁ : ℝ => Real.sin (2 * Real.pi * (x₁ + x₀))) :=
      Real.continuous_sin.comp (continuous_const.mul (continuous_id.add continuous_const))
    rw [intervalIntegral.integral_add
        (f := fun x₁ => 192 * Real.pi ^ 4 * ε ^ 3 * Real.sin (2 * Real.pi * (x₁ + x₀)))
        (g := fun x₁ => 48 * Real.pi ^ 2 * ε ^ 2 * Real.sin (2 * Real.pi * (x₁ + x₀)) ^ 2)
        ((continuous_const.mul cs).intervalIntegrable 0 1)
        ((continuous_const.mul (cs.pow 2)).intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      int_sin_2pi_shift, int_sin_sq_2pi_shift]
    ring
  simp_rw [hx1, intervalIntegral.integral_const, smul_eq_mul]; ring

private theorem disproof_main : ¬ (type_of% @OMA.S_mo_420598.main) := by
  intro hmain
  have h0 : 8 * Real.pi ^ 2 * |(0 : ℝ)| < 1 := by simp
  let ε : ℝ := 1 / 200
  have hε : 8 * Real.pi ^ 2 * |ε| < 1 := by
    have hpi : Real.pi ≤ 4 := Real.pi_le_four
    have hpi0 : 0 < Real.pi := Real.pi_pos
    have habs : |ε| = 1 / 200 := by norm_num [ε]
    rw [habs]; nlinarith [sq_nonneg (4 - Real.pi)]
  have heq := hmain Torus2 3 (omegaForm 0) (omegaForm ε) (alphaBasis 0) (alphaBasis ε)
    (potFamily 0) (potLapFamily 0) (potFamily ε) (potLapFamily ε)
    (isKahlerForm_omegaForm h0) (isKahlerForm_omegaForm hε)
    (sameDeRhamClass_omegaForm ε)
    (isOrthonormalHarmonic11Basis_alphaBasis h0)
    (isOrthonormalHarmonic11Basis_alphaBasis hε)
    (sameDeRhamClass_alphaBasis ε)
    (isFormalityPotentials_potFamily h0)
    (isFormalityPotentials_potFamily hε) 1 1 1 1
  rw [formalityConst_1111 h0, formalityConst_1111 hε] at heq
  have hpos : (0 : ℝ) < 24 * Real.pi ^ 2 * ε ^ 2 := by
    have : 0 < Real.pi := Real.pi_pos
    have : (0 : ℝ) < ε := by norm_num [ε]
    positivity
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at heq
  linarith

end Mo420598

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_420598.main) :=
  Mo420598.disproof_main
