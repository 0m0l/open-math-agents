import OMAStatements.S_mo_134379
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Data.ZMod.Basic

/-!
# Disproof of MathOverflow 134379: Fibrations of orthogonal G-spectra and fixed points

We refute the biconditional for the cyclic group `G = C₂` of order `2` by constructing an explicit
morphism `f : X → Y` of orthogonal `C₂`-spectra concentrated at level `1`:
* `X₁` is the disjoint union of a basepoint and the unit sphere `S(ℓ²(ℕ, ℝ))` equipped with the
  free antipodal `C₂`-action (shown weakly contractible via a two-stage Kakutani right-shift
  homotopy and radial cube-collar contraction), and `X_d = *` for `d ≠ 1`.
* `Y₁ = Bool` with trivial `C₂`-action, `Y_d = *` for `d ≠ 1`, and `f₁` sends the basepoint to
  `false` and `S(ℓ²(ℕ, ℝ))` to `true`.

Every subgroup `H ≤ C₂` is either `⊥` or `⊤`:
* For `H = ⊥`, `Φ^⊥(f)` is canonically represented by the underlying morphism of orthogonal
  spectra, which is a stable fibration (targets are discrete; at level `0` connectedness of `S¹`
  forces `Ω X₁ = *`; at level `1` the comparison map is weakly equivalent to `f₁`; higher levels
  are trivial).
* For `H = ⊤`, embedding any `1`-dimensional `C₂`-representation `V` into `V ⊕ σ` (where `σ` is the
  `1`-dimensional sign representation, keeping `C₂`-fixed points while moving to level `2`) shows
  that both `Φ^⊤(X)` and `Φ^⊤(Y)` are universally trivial, so `Φ^⊤(f)` is the identity on the zero
  spectrum and hence a stable fibration.
* Yet `f` is not a genuine `C₂`-stable fibration: at the `1`-dimensional trivial representation
  `V = W = ℝ` and `H = ⊤`, freeness of the antipodal action gives `X(V)^⊤ = {*}`, whereas
  `Y(V)^⊤ ×_{(Ω^W Y(V ⊕ W))^⊤} (Ω^W X(V ⊕ W))^⊤ ≅ Bool` has two path components.
-/

namespace MO134379

open OMA.S_mo_134379

local instance instPointedCGWHTopo (P : PointedCGWH) : TopologicalSpace P.carrier := P.topo

/-! ### Section 1: Compactly generated weakly Hausdorff helpers -/

lemma isWeaklyHausdorff_of_t2 {X : Type} [TopologicalSpace X] [T2Space X] :
    IsWeaklyHausdorff X := by
  intro K _ _ _ g hg
  exact (isCompact_range hg).isClosed

lemma nat_cocompact_eq_atTop : Filter.cocompact ℕ = Filter.atTop := by
  refine le_antisymm ?_ ?_
  · intro s hs
    obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.mp hs
    refine Filter.mem_cocompact.mpr ⟨Finset.Iio N, (Finset.Iio N).finite_toSet.isCompact, ?_⟩
    intro n hn
    apply hN n
    by_contra hlt
    exact hn (Finset.mem_coe.mpr (Finset.mem_Iio.mpr (lt_of_not_ge hlt)))
  · intro s hs
    obtain ⟨K, hK, hKs⟩ := Filter.mem_cocompact.mp hs
    obtain ⟨M, hM⟩ := hK.bddAbove
    refine Filter.mem_atTop_sets.mpr ⟨M + 1, fun n hn => hKs fun hnK => ?_⟩
    have hle : n ≤ M := hM hnK
    omega

lemma isCompactlyGenerated_of_sequential {X : Type} [TopologicalSpace X] [SequentialSpace X] :
    IsCompactlyGenerated X := by
  intro s hs
  apply IsSeqClosed.isClosed
  intro u x hu hlim
  let g : OnePoint ℕ → X := fun z => Option.casesOn z x u
  have hg : Continuous g := by
    rw [OnePoint.continuous_iff]
    refine ⟨?_, continuous_bot⟩
    rw [Filter.coclosedCompact_eq_cocompact, nat_cocompact_eq_atTop]
    exact hlim
  have hcl : IsClosed (g ⁻¹' s) := hs (OnePoint ℕ) inferInstance inferInstance g hg
  have htend : Filter.Tendsto (fun n : ℕ => (n : OnePoint ℕ)) Filter.atTop
      (nhds (OnePoint.infty : OnePoint ℕ)) := by
    have h0 := OnePoint.tendsto_coe_infty (X := ℕ)
    rwa [Filter.coclosedCompact_eq_cocompact, nat_cocompact_eq_atTop] at h0
  exact hcl.mem_of_tendsto htend (Filter.Eventually.of_forall hu)

lemma cComp {A B C : Type} {tA : TopologicalSpace A} {tB : TopologicalSpace B}
    {tC : TopologicalSpace C} {f : A → B} {g : B → C}
    (hf : @Continuous A B tA tB f) (hg : @Continuous B C tB tC g) :
    @Continuous A C tA tC (g ∘ f) := by
  rw [@continuous_def A C tA tC]
  intro U hU
  exact hf.isOpen_preimage (g ⁻¹' U) (hg.isOpen_preimage U hU)

lemma cPUnit {Y : Type} {tY : TopologicalSpace Y} (f : PUnit → Y) :
    @Continuous PUnit Y inferInstance tY f := by
  rw [@continuous_def PUnit Y inferInstance tY]
  intro _ _
  exact isOpen_discrete _

lemma kTopology_le (X : Type) (t : TopologicalSpace X) : kTopology X t ≤ t := by
  refine iSup_le fun K => iSup_le fun tK => iSup_le fun _ => iSup_le fun _ =>
    iSup_le fun g => iSup_le fun hg => ?_
  rw [TopologicalSpace.le_def]
  intro U hU
  exact hg.isOpen_preimage U hU

lemma continuous_of_kTopology {X Y : Type} {tX : TopologicalSpace X} {tY : TopologicalSpace Y}
    {f : X → Y} (hf : @Continuous X Y tX tY f) :
    @Continuous X Y (kTopology X tX) tY f := by
  rw [@continuous_def X Y (kTopology X tX) tY]
  intro U hU
  exact kTopology_le X tX _ (hf.isOpen_preimage U hU)

lemma le_kTopology_coinduced {K Y : Type} {tK : TopologicalSpace K} {tY : TopologicalSpace Y}
    (hcomp : @CompactSpace K tK) (ht2 : @T2Space K tK) {h : K → Y}
    (hh : @Continuous K Y tK tY h) :
    @TopologicalSpace.coinduced K Y h tK ≤ kTopology Y tY :=
  le_iSup_of_le K (le_iSup_of_le tK (le_iSup_of_le hcomp
    (le_iSup_of_le ht2 (le_iSup_of_le h (le_iSup_of_le hh le_rfl)))))

lemma continuous_kTopology_map {X Y : Type} {tX : TopologicalSpace X} {tY : TopologicalSpace Y}
    {f : X → Y} (hf : @Continuous X Y tX tY f) :
    @Continuous X Y (kTopology X tX) (kTopology Y tY) f := by
  rw [@continuous_def X Y (kTopology X tX) (kTopology Y tY)]
  intro U hU
  rw [isOpen_iSup_iff]; intro K; rw [isOpen_iSup_iff]; intro tK
  rw [isOpen_iSup_iff]; intro hcomp; rw [isOpen_iSup_iff]; intro ht2
  rw [isOpen_iSup_iff]; intro g; rw [isOpen_iSup_iff]; intro hg
  have hfg : @Continuous K Y tK tY (f ∘ g) := cComp hg hf
  exact le_kTopology_coinduced hcomp ht2 hfg U hU

lemma continuous_kProd_slice {A Z : Type} {tA : TopologicalSpace A} {tZ : TopologicalSpace Z}
    (hZ : @IsCompactlyGenerated Z tZ) (a₀ : A) :
    @Continuous Z (A × Z) tZ (kProdTopology A Z tA tZ) (fun z => (a₀, z)) := by
  rw [@continuous_iff_isClosed Z (A × Z) tZ (kProdTopology A Z tA tZ)]
  intro s hs
  apply hZ
  intro K tK hcomp ht2 g hg
  let φ : K → A × Z := fun y => (a₀, g y)
  have hφ : @Continuous K (A × Z) tK (@instTopologicalSpaceProd A Z tA tZ) φ :=
    @Continuous.prodMk A Z K tA tZ tK (fun _ => a₀) g (@continuous_const K A tK tA a₀) hg
  have hφk : @Continuous K (A × Z) tK (kProdTopology A Z tA tZ) φ := by
    rw [@continuous_def K (A × Z) tK (kProdTopology A Z tA tZ)]
    intro U hU
    exact le_kTopology_coinduced hcomp ht2 hφ U hU
  exact @IsClosed.preimage K (A × Z) tK (kProdTopology A Z tA tZ) φ hφk s hs

lemma eq_of_continuous_discrete {A B : Type} [TopologicalSpace A] [PreconnectedSpace A]
    [TopologicalSpace B] [DiscreteTopology B] {f : A → B} (hf : Continuous f) (a₁ a₂ : A) :
    f a₁ = f a₂ := by
  have hcl : IsClopen (f ⁻¹' ({f a₁} : Set B)) := (isClopen_discrete (s := {f a₁})).preimage hf
  exact (Set.eq_univ_iff_forall.mp (hcl.eq_univ ⟨a₁, rfl⟩) a₂).symm

def unitCGWH : PointedCGWH where
  carrier := PUnit
  topo := inferInstance
  base := PUnit.unit
  weaklyHausdorff := isWeaklyHausdorff_of_t2
  compactlyGenerated := isCompactlyGenerated_of_sequential

def boolCGWH : PointedCGWH where
  carrier := Bool
  topo := inferInstance
  base := false
  weaklyHausdorff := isWeaklyHausdorff_of_t2
  compactlyGenerated := isCompactlyGenerated_of_sequential

/-! ### Section 2: Contractible free `C₂`-sphere in `ℓ²(ℕ, ℝ)` -/

abbrev L2 : Type := lp (fun _ : ℕ => ℝ) 2

abbrev SInf : Type := Metric.sphere (0 : L2) 1

abbrev OptSInf : Type := Unit ⊕ SInf

noncomputable def optSInfCGWH : PointedCGWH where
  carrier := OptSInf
  topo := inferInstance
  base := Sum.inl ()
  weaklyHausdorff := isWeaklyHausdorff_of_t2
  compactlyGenerated := isCompactlyGenerated_of_sequential

noncomputable def e0 : SInf :=
  ⟨lp.single 2 0 (1 : ℝ), by simp⟩

def shiftRaw (v : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => v n

lemma memℓp_shift (v : L2) : Memℓp (shiftRaw v) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  have hv : Summable (fun n : ℕ => ‖(v : ℕ → ℝ) n‖ ^ (2 : ENNReal).toReal) :=
    (lp.memℓp v).summable (by norm_num)
  rw [← summable_nat_add_iff 1]
  simpa [shiftRaw] using hv

noncomputable def shiftL2 : L2 →ₗᵢ[ℝ] L2 where
  toFun v := ⟨shiftRaw v, memℓp_shift v⟩
  map_add' u v := by
    apply Subtype.ext
    funext n
    cases n
    · change (0 : ℝ) = 0 + 0
      simp
    · rfl
  map_smul' c v := by
    apply Subtype.ext
    funext n
    cases n
    · change (0 : ℝ) = c * 0
      simp
    · rfl
  norm_map' v := by
    have hpos : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    rw [lp.norm_eq_tsum_rpow hpos, lp.norm_eq_tsum_rpow hpos]
    congr 1
    have hsh : Summable (fun n : ℕ => ‖shiftRaw v n‖ ^ (2 : ENNReal).toReal) :=
      (memℓp_shift v).summable hpos
    change (∑' n : ℕ, ‖shiftRaw v n‖ ^ (2 : ENNReal).toReal) =
      ∑' n : ℕ, ‖(v : ℕ → ℝ) n‖ ^ (2 : ENNReal).toReal
    rw [hsh.tsum_eq_zero_add]
    simp [shiftRaw]

noncomputable def negSInf (v : SInf) : SInf :=
  ⟨-v.1, by simp⟩

lemma continuous_negSInf : Continuous negSInf :=
  (continuous_neg.comp continuous_subtype_val).subtype_mk _

lemma negSInf_negSInf (v : SInf) : negSInf (negSInf v) = v := by
  ext
  simp [negSInf]

lemma sinf_norm (v : SInf) : ‖(v.1 : L2)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp v.2

lemma sinf_ne_zero (v : SInf) : (v.1 : L2) ≠ 0 := by
  intro h
  have hnorm := sinf_norm v
  simp [h] at hnorm

lemma negSInf_ne_self (v : SInf) : negSInf v ≠ v := by
  intro h
  have hv : -(v.1 : L2) = v.1 := congrArg Subtype.val h
  have h2 : (2 : ℝ) • (v.1 : L2) = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_neg_eq.mpr hv
  exact sinf_ne_zero v ((smul_eq_zero.mp h2).resolve_left (by norm_num))

noncomputable def normalizeL2 (w : L2) (hw : w ≠ 0) : SInf :=
  ⟨‖w‖⁻¹ • w, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]⟩

lemma seg1_ne_zero (t : unitInterval) (v : SInf) :
    ((1 : ℝ) - t.1) • v.1 + t.1 • shiftL2 v.1 ≠ 0 := by
  intro h
  rcases eq_or_lt_of_le t.2.2 with ht1 | ht1
  · have hs : shiftL2 v.1 = 0 := by simpa [ht1] using h
    exact sinf_ne_zero v (shiftL2.injective (hs.trans (map_zero shiftL2).symm))
  · have h1t : (1 : ℝ) - t.1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt ht1)
    have hcoord : ∀ n : ℕ, (v.1 : ℕ → ℝ) n = 0 := by
      intro n
      induction n with
      | zero =>
        have h0 : ((1 : ℝ) - t.1) * (v.1 : ℕ → ℝ) 0 + t.1 * 0 = 0 :=
          congrFun (congrArg Subtype.val h) 0
        rw [mul_zero, add_zero] at h0
        exact (mul_eq_zero.mp h0).resolve_left h1t
      | succ k ih =>
        have hk : ((1 : ℝ) - t.1) * (v.1 : ℕ → ℝ) (k + 1) + t.1 * (v.1 : ℕ → ℝ) k = 0 :=
          congrFun (congrArg Subtype.val h) (k + 1)
        rw [ih, mul_zero, add_zero] at hk
        exact (mul_eq_zero.mp hk).resolve_left h1t
    exact sinf_ne_zero v (Subtype.ext (funext hcoord))

lemma seg2_ne_zero (t : unitInterval) (v : SInf) :
    ((1 : ℝ) - t.1) • shiftL2 v.1 + t.1 • e0.1 ≠ 0 := by
  intro h
  rcases eq_or_lt_of_le t.2.1 with ht0 | ht0
  · have hs : shiftL2 v.1 = 0 := by simpa [← ht0] using h
    exact sinf_ne_zero v (shiftL2.injective (hs.trans (map_zero shiftL2).symm))
  · have h0 : ((1 : ℝ) - t.1) * 0 + t.1 * (lp.single 2 0 (1 : ℝ) : ℕ → ℝ) 0 = 0 :=
      congrFun (congrArg Subtype.val h) 0
    have h1 : (lp.single 2 0 (1 : ℝ) : ℕ → ℝ) 0 = 1 := by simp
    rw [h1] at h0
    linarith

noncomputable def contract1 (p : unitInterval × SInf) : SInf :=
  normalizeL2 (((1 : ℝ) - p.1.1) • p.2.1 + p.1.1 • shiftL2 p.2.1) (seg1_ne_zero p.1 p.2)

noncomputable def contract2 (p : unitInterval × SInf) : SInf :=
  normalizeL2 (((1 : ℝ) - p.1.1) • shiftL2 p.2.1 + p.1.1 • e0.1) (seg2_ne_zero p.1 p.2)

lemma continuous_contract1 : Continuous contract1 := by
  have hseg : Continuous (fun p : unitInterval × SInf =>
      ((1 : ℝ) - p.1.1) • p.2.1 + p.1.1 • shiftL2 p.2.1) := by
    refine ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp continuous_snd)).add ?_
    exact (continuous_subtype_val.comp continuous_fst).smul
      (shiftL2.continuous.comp (continuous_subtype_val.comp continuous_snd))
  refine Continuous.subtype_mk ?_ _
  refine (Continuous.inv₀ hseg.norm ?_).smul hseg
  intro p
  exact norm_ne_zero_iff.mpr (seg1_ne_zero p.1 p.2)

lemma continuous_contract2 : Continuous contract2 := by
  have hseg : Continuous (fun p : unitInterval × SInf =>
      ((1 : ℝ) - p.1.1) • shiftL2 p.2.1 + p.1.1 • e0.1) := by
    refine ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (shiftL2.continuous.comp (continuous_subtype_val.comp continuous_snd))).add ?_
    exact (continuous_subtype_val.comp continuous_fst).smul continuous_const
  refine Continuous.subtype_mk ?_ _
  refine (Continuous.inv₀ hseg.norm ?_).smul hseg
  intro p
  exact norm_ne_zero_iff.mpr (seg2_ne_zero p.1 p.2)

noncomputable def contractSInf (p : unitInterval × SInf) : SInf :=
  if p.1.1 ≤ (1 / 2 : ℝ) then
    contract1 (Set.projIcc 0 1 zero_le_one (2 * p.1.1), p.2)
  else
    contract2 (Set.projIcc 0 1 zero_le_one (2 * p.1.1 - 1), p.2)

lemma continuous_contractSInf : Continuous contractSInf := by
  refine Continuous.if_le ?_ ?_ (continuous_subtype_val.comp continuous_fst) continuous_const ?_
  · exact continuous_contract1.comp
      ((continuous_projIcc.comp (continuous_const.mul
        (continuous_subtype_val.comp continuous_fst))).prodMk continuous_snd)
  · exact continuous_contract2.comp
      ((continuous_projIcc.comp ((continuous_const.mul
        (continuous_subtype_val.comp continuous_fst)).sub continuous_const)).prodMk continuous_snd)
  · intro p hp
    have h1 : Set.projIcc (0 : ℝ) 1 zero_le_one (2 * p.1.1) = 1 := by
      ext; simp [hp]
    have h0 : Set.projIcc (0 : ℝ) 1 zero_le_one (2 * p.1.1 - 1) = 0 := by
      ext; simp [hp]
    rw [h1, h0]
    ext
    simp [contract1, contract2, normalizeL2]

lemma contractSInf_zero (v : SInf) : contractSInf (0, v) = v := by
  unfold contractSInf
  have hle : ((0 : unitInterval) : ℝ) ≤ 1 / 2 := by norm_num
  rw [if_pos hle]
  have h0 : Set.projIcc (0 : ℝ) 1 zero_le_one (2 * ((0 : unitInterval) : ℝ)) = 0 := by
    ext; simp
  rw [h0]
  apply Subtype.ext
  simp [contract1, normalizeL2, sinf_norm v]

lemma contractSInf_one (v : SInf) : contractSInf (1, v) = e0 := by
  unfold contractSInf
  have hle : ¬ (((1 : unitInterval) : ℝ) ≤ 1 / 2) := by norm_num
  rw [if_neg hle]
  have h1 : Set.projIcc (0 : ℝ) 1 zero_le_one (2 * ((1 : unitInterval) : ℝ) - 1) = 1 := by
    ext; simp only [Set.coe_projIcc, Set.Icc.coe_one]; norm_num
  rw [h1]
  apply Subtype.ext
  simp [contract2, normalizeL2, sinf_norm e0]

lemma joined_sinf (u v : SInf) : Joined u v := by
  have h1 : Joined u e0 :=
    ⟨{ toContinuousMap := ⟨fun t => contractSInf (t, u),
          continuous_contractSInf.comp (continuous_id.prodMk continuous_const)⟩
       source' := contractSInf_zero u
       target' := contractSInf_one u }⟩
  have h2 : Joined v e0 :=
    ⟨{ toContinuousMap := ⟨fun t => contractSInf (t, v),
          continuous_contractSInf.comp (continuous_id.prodMk continuous_const)⟩
       source' := contractSInf_zero v
       target' := contractSInf_one v }⟩
  exact h1.trans h2.symm

/-! ### Cube-collar contraction proving `πₙ(SInf, v)` is trivial for `n ≥ 1` -/

noncomputable def cubeRad {n : ℕ} (hn : 1 ≤ n) (y : Fin n → unitInterval) : ℝ :=
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n => |(y i : ℝ) - 1 / 2|)

lemma continuous_cubeRad {n : ℕ} (hn : 1 ≤ n) : Continuous (cubeRad hn) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ => ?_
  exact ((continuous_subtype_val.comp (continuous_apply i)).sub continuous_const).abs

lemma cubeRad_eq_half_of_mem_boundary {n : ℕ} (hn : 1 ≤ n) {y : Fin n → unitInterval}
    (hy : y ∈ Cube.boundary (Fin n)) : cubeRad hn y = 1 / 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ => abs_le.mpr ?_
    exact ⟨by linarith [(y i).2.1], by linarith [(y i).2.2]⟩
  · obtain ⟨i, hi | hi⟩ := hy
    · refine le_trans ?_
        (Finset.le_sup' (fun j : Fin n => |(y j : ℝ) - 1 / 2|) (Finset.mem_univ i))
      rw [hi]; norm_num
    · refine le_trans ?_
        (Finset.le_sup' (fun j : Fin n => |(y j : ℝ) - 1 / 2|) (Finset.mem_univ i))
      rw [hi]; norm_num

noncomputable def collarScale (t u : unitInterval) : unitInterval :=
  Set.projIcc 0 1 zero_le_one (1 / 2 + (1 + t.1) * (u.1 - 1 / 2))

lemma continuous_collarScale : Continuous (fun p : unitInterval × unitInterval =>
    collarScale p.1 p.2) :=
  continuous_projIcc.comp (continuous_const.add
    ((continuous_const.add (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_subtype_val.comp continuous_snd).sub continuous_const)))

lemma collarScale_zero (u : unitInterval) : collarScale 0 u = u := by
  ext
  simp only [collarScale, Set.coe_projIcc, Set.Icc.coe_zero]
  have heq : (1 / 2 : ℝ) + (1 + 0) * (u.1 - 1 / 2) = u.1 := by ring
  rw [heq, min_eq_right u.2.2, max_eq_right u.2.1]

lemma collarScale_boundary {n : ℕ} (t : unitInterval) {y : Fin n → unitInterval}
    (hy : y ∈ Cube.boundary (Fin n)) :
    (fun i => collarScale t (y i)) ∈ Cube.boundary (Fin n) := by
  obtain ⟨i, hi | hi⟩ := hy
  · refine ⟨i, Or.inl ?_⟩
    ext
    simp only [collarScale, Set.coe_projIcc, hi, Set.Icc.coe_zero, max_eq_left_iff]
    exact min_le_of_right_le (by linarith [t.2.1])
  · refine ⟨i, Or.inr ?_⟩
    ext
    simp only [collarScale, Set.coe_projIcc, hi, Set.Icc.coe_one]
    have hge : (1 : ℝ) ≤ 1 / 2 + (1 + t.1) * (1 - 1 / 2) := by linarith [t.2.1]
    rw [min_eq_left hge, max_eq_right zero_le_one]

lemma collarScale_one_boundary {n : ℕ} (hn : 1 ≤ n) {y : Fin n → unitInterval}
    (hy : (1 / 4 : ℝ) ≤ cubeRad hn y) :
    (fun i => collarScale 1 (y i)) ∈ Cube.boundary (Fin n) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun j : Fin n => |(y j : ℝ) - 1 / 2|)
  have hge : (1 / 4 : ℝ) ≤ |(y i : ℝ) - 1 / 2| := by
    have hrad : cubeRad hn y = |(y i : ℝ) - 1 / 2| := hi
    rwa [hrad] at hy
  rcases le_total ((y i : ℝ) - 1 / 2) 0 with hneg | hpos
  · rw [abs_of_nonpos hneg] at hge
    refine ⟨i, Or.inl ?_⟩
    ext
    simp only [collarScale, Set.coe_projIcc, Set.Icc.coe_one, Set.Icc.coe_zero, max_eq_left_iff]
    exact min_le_of_right_le (by linarith)
  · rw [abs_of_nonneg hpos] at hge
    refine ⟨i, Or.inr ?_⟩
    ext
    simp only [collarScale, Set.coe_projIcc, Set.Icc.coe_one]
    have h1 : (1 : ℝ) ≤ 1 / 2 + (1 + 1) * ((y i : ℝ) - 1 / 2) := by linarith
    rw [min_eq_left h1, max_eq_right zero_le_one]

lemma subsingleton_pi_sinf (v : SInf) {n : ℕ} (hn : 1 ≤ n) :
    Subsingleton (HomotopyGroup.Pi n SInf v) := by
  let sParam : unitInterval → (Fin n → unitInterval) → unitInterval := fun t y =>
    Set.projIcc 0 1 zero_le_one (t.1 * min 1 (2 - 4 * cubeRad hn y))
  have hs_cont : Continuous (fun p : unitInterval × (Fin n → unitInterval) =>
      sParam p.1 p.2) :=
    continuous_projIcc.comp ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_const.min (continuous_const.sub
        (continuous_const.mul ((continuous_cubeRad hn).comp continuous_snd)))))
  have toStd : ∀ l : GenLoop (Fin n) SInf v,
      ∃ std : C(Fin n → unitInterval, SInf),
        (∀ y, std y = contractSInf (sParam 1 y, v)) ∧
          Nonempty (l.1.HomotopyRel std (Cube.boundary (Fin n))) := by
    intro l
    let l1 : C(Fin n → unitInterval, SInf) :=
      ⟨fun y => l.1 (fun i => collarScale 1 (y i)),
        l.1.continuous.comp (continuous_pi fun i =>
          continuous_collarScale.comp (continuous_const.prodMk (continuous_apply i)))⟩
    have hH1 : l.1.HomotopyRel l1 (Cube.boundary (Fin n)) :=
      { toContinuousMap := ⟨fun p => l.1 (fun i => collarScale p.1 (p.2 i)),
          l.1.continuous.comp (continuous_pi fun i =>
            continuous_collarScale.comp
              (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)))⟩
        map_zero_left := fun y => by simp [collarScale_zero]
        map_one_left := fun _ => rfl
        prop' := fun t y hy => (l.2 _ (collarScale_boundary t hy)).trans (l.2 y hy).symm }
    let std : C(Fin n → unitInterval, SInf) :=
      ⟨fun y => contractSInf (sParam 1 y, l1 y),
        continuous_contractSInf.comp
          ((hs_cont.comp (continuous_const.prodMk continuous_id)).prodMk l1.continuous)⟩
    have hH2 : l1.HomotopyRel std (Cube.boundary (Fin n)) :=
      { toContinuousMap := ⟨fun p => contractSInf (sParam p.1 p.2, l1 p.2),
          continuous_contractSInf.comp (hs_cont.prodMk (l1.continuous.comp continuous_snd))⟩
        map_zero_left := fun y => by
          change contractSInf (sParam 0 y, l1 y) = l1 y
          have hs0 : sParam 0 y = 0 := by ext; simp [sParam]
          rw [hs0, contractSInf_zero]
        map_one_left := fun _ => rfl
        prop' := fun t y hy => by
          change contractSInf (sParam t y, l1 y) = l1 y
          have hr : cubeRad hn y = 1 / 2 := cubeRad_eq_half_of_mem_boundary hn hy
          have hs0 : sParam t y = 0 := by
            ext
            simp only [sParam, hr, Set.coe_projIcc, Set.Icc.coe_zero]
            have hz : (2 : ℝ) - 4 * (1 / 2) = 0 := by norm_num
            rw [hz, min_eq_right zero_le_one, mul_zero, min_eq_right zero_le_one, max_self]
          rw [hs0, contractSInf_zero] }
    refine ⟨std, fun y => ?_, ⟨hH1.trans hH2⟩⟩
    rcases le_total (cubeRad hn y) (1 / 4 : ℝ) with hle | hge
    · have hmin : min (1 : ℝ) (2 - 4 * cubeRad hn y) = 1 := min_eq_left (by linarith)
      have hs1 : sParam 1 y = 1 := by ext; simp [sParam, hmin]
      simp [std, hs1, contractSInf_one]
    · have hl1 : l1 y = v := l.2 _ (collarScale_one_boundary hn hge)
      simp [std, hl1]
  refine ⟨Quotient.ind₂ fun l₁ l₂ => Quotient.sound ?_⟩
  obtain ⟨std₁, hstd₁, ⟨H₁⟩⟩ := toStd l₁
  obtain ⟨std₂, hstd₂, ⟨H₂⟩⟩ := toStd l₂
  have heq : std₁ = std₂ := ContinuousMap.ext fun y => (hstd₁ y).trans (hstd₂ y).symm
  rw [heq] at H₁
  exact ⟨H₁.trans H₂.symm⟩

lemma subsingleton_pi_of_clopen_singleton {X : Type} [TopologicalSpace X] {x : X}
    (hcl : IsClopen ({x} : Set X)) (n : ℕ) (hn : 1 ≤ n) :
    Subsingleton (HomotopyGroup.Pi n X x) := by
  refine ⟨Quotient.ind₂ fun l₁ l₂ => Quotient.sound ?_⟩
  have hconst : ∀ l : GenLoop (Fin n) X x, ∀ y, l.1 y = x := by
    intro l y
    have hpre : IsClopen (l.1 ⁻¹' ({x} : Set X)) := hcl.preimage l.1.continuous
    let y₀ : Fin n → unitInterval := fun _ => 0
    have hy₀ : y₀ ∈ Cube.boundary (Fin n) := ⟨⟨0, hn⟩, Or.inl rfl⟩
    have hmem : y₀ ∈ l.1 ⁻¹' ({x} : Set X) := l.2 y₀ hy₀
    have huniv : l.1 ⁻¹' ({x} : Set X) = Set.univ := IsClopen.eq_univ hpre ⟨y₀, hmem⟩
    exact Set.eq_univ_iff_forall.mp huniv y
  have heq : l₁.1 = l₂.1 := ContinuousMap.ext fun y => (hconst l₁ y).trans (hconst l₂ y).symm
  exact ⟨heq ▸ ContinuousMap.HomotopyRel.refl l₁.1 (Cube.boundary (Fin n))⟩

def collapse : OptSInf → Bool
  | Sum.inl () => false
  | Sum.inr _ => true

lemma continuous_collapse : Continuous collapse :=
  continuous_sum_dom.mpr ⟨continuous_const, continuous_const⟩

lemma isClopen_inl_optSInf : IsClopen ({(Sum.inl () : OptSInf)} : Set OptSInf) := by
  have heq : ({(Sum.inl () : OptSInf)} : Set OptSInf) = Set.range Sum.inl := by
    ext z; cases z <;> simp
  rw [heq]
  refine ⟨?_, isOpen_range_inl⟩
  rw [← isOpen_compl_iff]
  have hc : (Set.range (Sum.inl : Unit → OptSInf))ᶜ = Set.range Sum.inr := by
    ext z; cases z <;> simp
  rw [hc]
  exact isOpen_range_inr

lemma isClopen_range_inr_optSInf : IsClopen (Set.range (Sum.inr : SInf → OptSInf)) := by
  refine ⟨?_, isOpen_range_inr⟩
  rw [← isOpen_compl_iff]
  have hc : (Set.range (Sum.inr : SInf → OptSInf))ᶜ = Set.range Sum.inl := by
    ext z; cases z <;> simp
  rw [hc]
  exact isOpen_range_inl

lemma isWeakHomotopyEquiv_collapse : IsWeakHomotopyEquiv collapse := by
  refine ⟨continuous_collapse, ⟨?_, ?_⟩, ?_⟩
  · refine Quotient.ind₂ fun a b hab => ?_
    have hfb : collapse a = collapse b := by
      obtain ⟨γ⟩ := Quotient.exact hab
      exact eq_of_continuous_discrete (f := fun t : unitInterval => γ t)
        γ.continuous 0 1 |> fun h => (congrArg id γ.source).symm.trans (h.trans γ.target)
    cases a with
    | inl u =>
      cases b with
      | inl w => cases u; cases w; rfl
      | inr v => simp [collapse] at hfb
    | inr u =>
      cases b with
      | inl w => simp [collapse] at hfb
      | inr v => exact Quotient.sound ((joined_sinf u v).map continuous_inr)
  · refine Quotient.ind fun b => ?_
    cases b
    · exact ⟨Quotient.mk (pathSetoid OptSInf) (Sum.inl ()), rfl⟩
    · exact ⟨Quotient.mk (pathSetoid OptSInf) (Sum.inr e0), rfl⟩
  · intro x n hn
    have hB : Subsingleton (HomotopyGroup.Pi n Bool (collapse x)) :=
      subsingleton_pi_of_clopen_singleton (isClopen_discrete (s := {collapse x})) n hn
    have hO : Subsingleton (HomotopyGroup.Pi n OptSInf x) := by
      cases x with
      | inl u =>
        cases u
        exact subsingleton_pi_of_clopen_singleton isClopen_inl_optSInf n hn
      | inr v =>
        refine ⟨Quotient.ind₂ fun l₁ l₂ => ?_⟩
        have liftLoop : ∀ l : GenLoop (Fin n) OptSInf (Sum.inr v),
            ∃ l' : GenLoop (Fin n) SInf v,
              l.1 = (⟨Sum.inr, continuous_inr⟩ : C(SInf, OptSInf)).comp l'.1 := by
          intro l
          have hy₀ : (fun _ : Fin n => (0 : unitInterval)) ∈ Cube.boundary (Fin n) :=
            ⟨⟨0, hn⟩, Or.inl rfl⟩
          have huniv : l.1 ⁻¹' Set.range (Sum.inr : SInf → OptSInf) = Set.univ :=
            IsClopen.eq_univ (isClopen_range_inr_optSInf.preimage l.1.continuous)
              ⟨fun _ => 0, ⟨v, (l.2 _ hy₀).symm⟩⟩
          let fn : (Fin n → unitInterval) → SInf := fun y =>
            match h : l.1 y with
            | Sum.inr w => w
            | Sum.inl _ => by
              exfalso
              obtain ⟨w, hw⟩ := Set.eq_univ_iff_forall.mp huniv y
              simp [h] at hw
          have hfn_eq : ∀ y, Sum.inr (fn y) = l.1 y := by
            intro y
            dsimp only [fn]
            split
            · next w hw => exact hw.symm
            · contradiction
          have hfn_cont : Continuous fn := by
            rw [continuous_def]
            intro U hU
            have hpre : fn ⁻¹' U = l.1 ⁻¹' ((Sum.inr : SInf → OptSInf) '' U) := by
              ext y
              refine ⟨fun hy => ⟨fn y, hy, hfn_eq y⟩, fun ⟨w, hw, hwy⟩ => ?_⟩
              have hwf : fn y = w := (Sum.inr_injective (hwy.trans (hfn_eq y).symm)).symm
              change fn y ∈ U
              rwa [hwf]
            rw [hpre]
            exact (isOpenMap_inr U hU).preimage l.1.continuous
          refine ⟨⟨⟨fn, hfn_cont⟩,
            fun y hy => Sum.inr_injective ((hfn_eq y).trans (l.2 y hy))⟩, ?_⟩
          ext y
          exact (hfn_eq y).symm
        obtain ⟨l₁', hl₁'⟩ := liftLoop l₁
        obtain ⟨l₂', hl₂'⟩ := liftLoop l₂
        have hsub : Subsingleton (HomotopyGroup.Pi n SInf v) := subsingleton_pi_sinf v hn
        have heq' : (Quotient.mk' l₁' : HomotopyGroup.Pi n SInf v) = Quotient.mk' l₂' :=
          @Subsingleton.elim _ hsub _ _
        obtain ⟨H⟩ := Quotient.exact heq'
        refine Quotient.sound ⟨?_⟩
        have H' := H.compContinuousMap (⟨Sum.inr, continuous_inr⟩ : C(SInf, OptSInf))
        rw [← hl₁', ← hl₂'] at H'
        exact H'
    exact ⟨fun _ _ _ => @Subsingleton.elim _ hO _ _,
      fun _ => ⟨Quotient.mk' GenLoop.const, @Subsingleton.elim _ hB _ _⟩⟩

lemma isWeakHomotopyEquiv_of_subsingleton {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [Subsingleton X] [Subsingleton Y] [Nonempty X] {f : X → Y} (hf : Continuous f) :
    IsWeakHomotopyEquiv f := by
  refine ⟨hf, ⟨fun a b _ => ?_, Quotient.ind fun y => ?_⟩, fun x n hn => ?_⟩
  · exact Quotient.ind₂
      (fun u v => congrArg (Quotient.mk (pathSetoid X)) (Subsingleton.elim u v)) a b
  · obtain ⟨x₀⟩ := ‹Nonempty X›
    exact ⟨Quotient.mk (pathSetoid X) x₀,
      congrArg (Quotient.mk (pathSetoid Y)) (Subsingleton.elim (f x₀) y)⟩
  · have hX : Subsingleton (HomotopyGroup.Pi n X x) :=
      subsingleton_pi_of_clopen_singleton
        ⟨by convert isClosed_univ; exact Set.eq_univ_of_forall fun z => Subsingleton.elim z x,
         by convert isOpen_univ; exact Set.eq_univ_of_forall fun z => Subsingleton.elim z x⟩ n hn
    have hY : Subsingleton (HomotopyGroup.Pi n Y (f x)) :=
      subsingleton_pi_of_clopen_singleton
        ⟨by convert isClosed_univ; exact Set.eq_univ_of_forall fun z => Subsingleton.elim z (f x),
         by convert isOpen_univ; exact Set.eq_univ_of_forall fun z => Subsingleton.elim z (f x)⟩
        n hn
    exact ⟨fun _ _ _ => @Subsingleton.elim _ hX _ _,
      fun _ => ⟨Quotient.mk' GenLoop.const, @Subsingleton.elim _ hY _ _⟩⟩

lemma isWeakHomotopyEquiv_comp_homeomorph {X Y Z : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {f : X → Y} (hf : IsWeakHomotopyEquiv f)
    (e : Y ≃ₜ Z) : IsWeakHomotopyEquiv (e ∘ f) := by
  obtain ⟨hfc, h0, hn⟩ := hf
  have hec : Continuous (e ∘ f) := e.continuous.comp hfc
  have he0 : Function.Bijective (piZeroMap ⟨e, e.continuous⟩) := by
    refine ⟨fun a b h => ?_, fun c => ?_⟩
    · have hmap : piZeroMap ⟨e.symm, e.symm.continuous⟩ (piZeroMap ⟨e, e.continuous⟩ a) =
          piZeroMap ⟨e.symm, e.symm.continuous⟩ (piZeroMap ⟨e, e.continuous⟩ b) :=
        congrArg _ h
      have hinv : ∀ q : ZerothHomotopy Y,
          piZeroMap ⟨e.symm, e.symm.continuous⟩ (piZeroMap ⟨e, e.continuous⟩ q) = q :=
        fun q => Quotient.inductionOn q fun y =>
          congrArg (Quotient.mk (pathSetoid Y)) (e.symm_apply_apply y)
      rwa [hinv, hinv] at hmap
    · refine ⟨piZeroMap ⟨e.symm, e.symm.continuous⟩ c, ?_⟩
      exact Quotient.inductionOn c fun z =>
        congrArg (Quotient.mk (pathSetoid Z)) (e.apply_symm_apply z)
  refine ⟨hec, ?_, fun x n h1 => ?_⟩
  · have hcomp : piZeroMap ⟨e ∘ f, hec⟩ = piZeroMap ⟨e, e.continuous⟩ ∘ piZeroMap ⟨f, hfc⟩ := by
      funext q
      exact Quotient.inductionOn q fun _ => rfl
    rw [hcomp]
    exact he0.comp h0
  · have hen : Function.Bijective (piMap n ⟨e, e.continuous⟩ (f x)) := by
      refine ⟨fun a b h => ?_, fun c => ?_⟩
      · revert h
        refine Quotient.inductionOn₂ a b fun l₁ l₂ hl => ?_
        obtain ⟨H⟩ := Quotient.exact hl
        refine Quotient.sound ⟨?_⟩
        have H' := H.compContinuousMap ⟨e.symm, e.symm.continuous⟩
        have h1' : (⟨e.symm, e.symm.continuous⟩ : C(Z, Y)).comp
            ((⟨e, e.continuous⟩ : C(Y, Z)).comp l₁.1) = l₁.1 :=
          ContinuousMap.ext fun y => e.symm_apply_apply (l₁.1 y)
        have h2' : (⟨e.symm, e.symm.continuous⟩ : C(Z, Y)).comp
            ((⟨e, e.continuous⟩ : C(Y, Z)).comp l₂.1) = l₂.1 :=
          ContinuousMap.ext fun y => e.symm_apply_apply (l₂.1 y)
        exact h1' ▸ h2' ▸ H'
      · refine Quotient.inductionOn c fun l => ?_
        let l' : GenLoop (Fin n) Y (f x) :=
          ⟨(⟨e.symm, e.symm.continuous⟩ : C(Z, Y)).comp l.1,
            fun y hy => (congrArg e.symm (l.2 y hy)).trans (e.symm_apply_apply (f x))⟩
        refine ⟨Quotient.mk' l', Quotient.sound ⟨?_⟩⟩
        have heq : (⟨e, e.continuous⟩ : C(Y, Z)).comp l'.1 = l.1 :=
          ContinuousMap.ext fun y => e.apply_symm_apply (l.1 y)
        exact heq ▸ ContinuousMap.HomotopyRel.refl l.1 (Cube.boundary (Fin n))
    have hcomp : piMap n ⟨e ∘ f, hec⟩ x =
        piMap n ⟨e, e.continuous⟩ (f x) ∘ piMap n ⟨f, hfc⟩ x := by
      funext q
      exact Quotient.inductionOn q fun _ => rfl
    rw [hcomp]
    exact hen.comp (hn x n h1)

lemma isSerreFibration_of_discrete {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    [DiscreteTopology B] {p : E → B} (hp : Continuous p) : IsSerreFibration p := by
  refine ⟨hp, fun k g h hg hh h0 =>
    ⟨fun xt => g xt.1, hg.comp continuous_fst, fun _ => rfl, ?_⟩⟩
  intro ⟨x, t⟩
  have hxt : Continuous (fun s : unitInterval => h (x, s)) :=
    hh.comp (continuous_const.prodMk continuous_id)
  have hconst : h (x, t) = h (x, 0) := eq_of_continuous_discrete hxt t 0
  rw [hconst, h0 x]

/-! ### Section 3: Indexing spaces `J(ℝ^d, ℝ^e)` and `S¹` connectedness -/

lemma not_jPoint_of_lt {d e : ℕ} (h : e < d) (p : JPoint (Euc d) e) : False := by
  have hle : Module.finrank ℝ (Euc d) ≤ Module.finrank ℝ (Euc e) :=
    LinearMap.finrank_le_finrank_of_injective p.1.1.injective
  simp [finrank_euclideanSpace] at hle
  omega

lemma finite_jPoint_one : Finite (JPoint (Euc 1) 1) := by
  let b0 : Euc 1 := EuclideanSpace.single 0 (1 : ℝ)
  have hb0 : ‖b0‖ = 1 := by simp [b0]
  let toSign : JPoint (Euc 1) 1 → ({1, -1} : Set ℝ) := fun p =>
    ⟨(p.1.1 b0).ofLp 0, by
      have hn : ‖p.1.1 b0‖ = 1 := (p.1.1.norm_map b0).trans hb0
      have hsq : ((p.1.1 b0).ofLp 0) ^ 2 = 1 := by
        have hinner : inner ℝ (p.1.1 b0) (p.1.1 b0) = 1 := by
          rw [real_inner_self_eq_norm_sq, hn, one_pow]
        have hcoord : ((p.1.1 b0).ofLp 0) * ((p.1.1 b0).ofLp 0) = 1 := by
          rw [PiLp.inner_apply, Fin.sum_univ_one] at hinner
          change ((p.1.1 b0).ofLp 0) * ((p.1.1 b0).ofLp 0) = 1 at hinner
          exact hinner
        rwa [sq]
      exact sq_eq_one_iff.mp hsq⟩
  have hinj : Function.Injective toSign := by
    intro p q hpq
    have hc : (p.1.1 b0).ofLp 0 = (q.1.1 b0).ofLp 0 := congrArg Subtype.val hpq
    have hvec : ∀ (r : JPoint (Euc 1) 1) (v : Euc 1),
        r.1.1 v = (v.ofLp 0) • r.1.1 b0 := by
      intro r v
      have hv : v = (v.ofLp 0) • b0 := by
        ext i; fin_cases i; simp [b0]
      conv_lhs => rw [hv]
      exact r.1.1.map_smul (v.ofLp 0) b0
    have h1 : p.1.1 = q.1.1 := by
      ext v i
      fin_cases i
      rw [hvec p v, hvec q v]
      simp [hc]
    have hzero : ∀ r : JPoint (Euc 1) 1, r.1.2 = 0 := by
      intro r
      have horth := r.2 b0
      have hne : (r.1.1 b0).ofLp 0 ≠ 0 := by
        rcases (toSign r).2 with h | h
        · change (r.1.1 b0).ofLp 0 = 1 at h; linarith
        · simp only [Set.mem_singleton_iff] at h
          change (r.1.1 b0).ofLp 0 = -1 at h; linarith
      have hmul : (r.1.2.ofLp 0) * ((r.1.1 b0).ofLp 0) = 0 := by
        simpa [PiLp.inner_apply] using horth
      ext i
      fin_cases i
      exact (mul_eq_zero.mp hmul).resolve_right hne
    exact Subtype.ext (Prod.ext h1 ((hzero p).trans (hzero q).symm))
  exact Finite.of_injective toSign hinj

lemma continuous_onePoint_collapse_act {Z : Type} [TopologicalSpace Z] (b : Z) :
    @Continuous (JSpace (Euc 1) 1 × Z) Z
      (kProdTopology (JSpace (Euc 1) 1) Z inferInstance inferInstance) inferInstance
      (fun p => Option.casesOn p.1 b (fun _ => p.2)) := by
  apply continuous_of_kTopology
  have : Finite (JPoint (Euc 1) 1) := finite_jPoint_one
  have : CompactSpace (JPoint (Euc 1) 1) := Finite.compactSpace
  have hopen_infty : IsOpen ({(OnePoint.infty : JSpace (Euc 1) 1)} : Set (JSpace (Euc 1) 1)) := by
    rw [OnePoint.isOpen_iff_of_mem (Set.mem_singleton OnePoint.infty)]
    have hcompl : (((↑) : JPoint (Euc 1) 1 → JSpace (Euc 1) 1) ⁻¹' {OnePoint.infty})ᶜ =
        Set.univ := by
      ext p; simp
    rw [hcompl]
    exact ⟨isClosed_univ, isCompact_univ⟩
  have hopen_some : IsOpen (Set.range ((↑) : JPoint (Euc 1) 1 → JSpace (Euc 1) 1)) :=
    OnePoint.isOpen_range_coe
  rw [continuous_def]
  intro U hU
  by_cases hb : b ∈ U
  · have hpre : (fun p : JSpace (Euc 1) 1 × Z => Option.casesOn p.1 b (fun _ => p.2)) ⁻¹' U =
        ({(OnePoint.infty : JSpace (Euc 1) 1)} ×ˢ Set.univ) ∪
          (Set.range ((↑) : JPoint (Euc 1) 1 → JSpace (Euc 1) 1) ×ˢ U) := by
      ext ⟨j, z⟩
      cases j with
      | none => exact iff_of_true hb (Or.inl ⟨rfl, trivial⟩)
      | some p =>
        exact ⟨fun hz => Or.inr ⟨⟨p, rfl⟩, hz⟩,
          fun h => h.elim (fun h1 => absurd h1.1 (OnePoint.coe_ne_infty p)) (fun h2 => h2.2)⟩
    rw [hpre]
    exact (hopen_infty.prod isOpen_univ).union (hopen_some.prod hU)
  · have hpre : (fun p : JSpace (Euc 1) 1 × Z => Option.casesOn p.1 b (fun _ => p.2)) ⁻¹' U =
        Set.range ((↑) : JPoint (Euc 1) 1 → JSpace (Euc 1) 1) ×ˢ U := by
      ext ⟨j, z⟩
      cases j with
      | none =>
        exact iff_of_false hb (fun h => by obtain ⟨p, hp⟩ := h.1; exact OnePoint.coe_ne_infty p hp)
      | some p => exact ⟨fun hz => ⟨⟨p, rfl⟩, hz⟩, fun h => h.2⟩
    rw [hpre]
    exact hopen_some.prod hU

lemma connectedSpace_sphere1 : ConnectedSpace (OnePoint (Euc 1)) := by
  refine @ConnectedSpace.mk (OnePoint (Euc 1)) inferInstance ⟨?_⟩ ⟨OnePoint.infty⟩
  have hconn : IsPreconnected (Set.range ((↑) : Euc 1 → OnePoint (Euc 1))) :=
    isPreconnected_range OnePoint.continuous_coe
  have hdense : DenseRange ((↑) : Euc 1 → OnePoint (Euc 1)) :=
    OnePoint.denseRange_coe
  have hcl := hconn.closure
  rwa [hdense.closure_eq] at hcl

lemma subsingleton_pointedLoop_of_clopen {Z : Type} [TopologicalSpace Z] {b : Z}
    (hb : IsClopen ({b} : Set Z)) : Subsingleton (PointedLoop Z inferInstance b) := by
  have : ConnectedSpace (OnePoint (Euc 1)) := connectedSpace_sphere1
  refine ⟨fun φ ψ => Subtype.ext (ContinuousMap.ext fun z => ?_)⟩
  have hconst : ∀ η : PointedLoop Z inferInstance b, η.1 z = b := by
    intro η
    have huniv : η.1 ⁻¹' ({b} : Set Z) = Set.univ :=
      IsClopen.eq_univ (hb.preimage η.1.continuous) ⟨OnePoint.infty, η.2⟩
    exact Set.eq_univ_iff_forall.mp huniv z
  exact (hconst φ).trans (hconst ψ).symm

/-! ### Section 4: Concentrated level-`1` orthogonal `C₂`-spectra and `counterHom` -/

abbrev G2 : Type := Multiplicative (ZMod 2)

def g2Gen : G2 := Multiplicative.ofAdd (1 : ZMod 2)

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma g2_cases (g : G2) : g = 1 ∨ g = g2Gen := by
  rcases zmod2_cases (Multiplicative.toAdd g) with h0 | h1
  · exact Or.inl (Multiplicative.toAdd.injective h0)
  · exact Or.inr (Multiplicative.toAdd.injective h1)

lemma g2Gen_ne_one : g2Gen ≠ 1 := by
  intro h
  have h10 : (1 : ZMod 2) = 0 := congrArg Multiplicative.toAdd h
  exact one_ne_zero h10

lemma g2Gen_mul_self : g2Gen * g2Gen = 1 :=
  Multiplicative.toAdd.injective (show (1 : ZMod 2) + 1 = 0 from rfl)

lemma g2_subgroup_cases (H : Subgroup G2) : H = ⊥ ∨ H = ⊤ := by
  by_cases h : g2Gen ∈ H
  · refine Or.inr (eq_top_iff.mpr fun g _ => ?_)
    rcases g2_cases g with rfl | rfl
    · exact H.one_mem
    · exact h
  · refine Or.inl (eq_bot_iff.mpr fun g hg => ?_)
    rcases g2_cases g with rfl | rfl
    · rfl
    · exact (h hg).elim

def level1Space (P : PointedCGWH) : ℕ → PointedCGWH
  | 0 => unitCGWH
  | 1 => P
  | _ + 2 => unitCGWH

def level1Act (P : PointedCGWH) :
    ∀ {d e : ℕ}, JSpace (Euc d) e → (level1Space P d).carrier → (level1Space P e).carrier
  | 1, 1, j, x => Option.casesOn j P.base (fun _ => x)
  | 1, 0, _, _ => PUnit.unit
  | 1, _ + 2, _, _ => PUnit.unit
  | 0, e, _, _ => (level1Space P e).base
  | _ + 2, e, _, _ => (level1Space P e).base

lemma subsingleton_level1Space (P : PointedCGWH) {d : ℕ} (hd : d ≠ 1) :
    Subsingleton (level1Space P d).carrier := by
  match d with
  | 0 => exact (inferInstance : Subsingleton PUnit)
  | 1 => exact (hd rfl).elim
  | _ + 2 => exact (inferInstance : Subsingleton PUnit)

lemma continuous_level1_const (P : PointedCGWH) (d e : ℕ) :
    @Continuous (JSpace (Euc d) e × (level1Space P d).carrier) (level1Space P e).carrier
      (kProdTopology (JSpace (Euc d) e) (level1Space P d).carrier
        inferInstance (level1Space P d).topo)
      (level1Space P e).topo (fun _ => (level1Space P e).base) :=
  @continuous_const _ _
    (kProdTopology (JSpace (Euc d) e) (level1Space P d).carrier
      inferInstance (level1Space P d).topo)
    (level1Space P e).topo (level1Space P e).base

noncomputable def level1OrthSpectrum (P : PointedCGWH) : OrthSpectrum where
  space := level1Space P
  act := level1Act P
  continuous_act d e := by
    match d, e with
    | 1, 1 => exact @continuous_onePoint_collapse_act P.carrier P.topo P.base
    | 1, 0 => exact continuous_level1_const P 1 0
    | 1, m + 2 => exact continuous_level1_const P 1 (m + 2)
    | 0, e => exact continuous_level1_const P 0 e
    | m + 2, e => exact continuous_level1_const P (m + 2) e
  act_infty d e x := by
    match d, e with
    | 1, 1 => rfl
    | 1, 0 => rfl
    | 1, _ + 2 => rfl
    | 0, _ => rfl
    | _ + 2, _ => rfl
  act_base d e j := by
    match d, e with
    | 1, 1 => cases j <;> rfl
    | 1, 0 => rfl
    | 1, _ + 2 => rfl
    | 0, _ => rfl
    | _ + 2, _ => rfl
  act_id d x := by
    match d with
    | 1 => rfl
    | 0 => cases x; rfl
    | _ + 2 => cases x; rfl
  act_comp {d e k} p q x := by
    match d, e, k with
    | 1, 1, 1 => rfl
    | 1, 0, 1 => exact (not_jPoint_of_lt (by omega) q).elim
    | 1, _ + 2, 1 => exact (not_jPoint_of_lt (by omega) p).elim
    | 0, 1, 1 => rfl
    | 0, 0, 1 => rfl
    | 0, _ + 2, 1 => rfl
    | _ + 2, _, 1 => exact (not_jPoint_of_lt (by omega) (jCompGen p q)).elim
    | _, _, 0 => rfl
    | _, _, _ + 2 => rfl

noncomputable def optSInfGAct (g : G2) : OptSInf → OptSInf :=
  if g = 1 then id else Sum.map id negSInf

lemma continuous_optSInfGAct (g : G2) : Continuous (optSInfGAct g) := by
  unfold optSInfGAct
  split_ifs
  · exact continuous_id
  · exact continuous_id.sumMap continuous_negSInf

lemma optSInfGAct_mul (g₁ g₂ : G2) (x : OptSInf) :
    optSInfGAct (g₁ * g₂) x = optSInfGAct g₁ (optSInfGAct g₂ x) := by
  rcases g2_cases g₁ with rfl | rfl <;> rcases g2_cases g₂ with rfl | rfl
  · simp [optSInfGAct]
  · simp [optSInfGAct, g2Gen_ne_one]
  · simp [optSInfGAct, g2Gen_ne_one]
  · rw [g2Gen_mul_self]
    cases x with
    | inl _ => simp [optSInfGAct, g2Gen_ne_one]
    | inr _ => simp [optSInfGAct, g2Gen_ne_one, negSInf_negSInf]

lemma optSInfGAct_base (g : G2) : optSInfGAct g (Sum.inl ()) = Sum.inl () := by
  unfold optSInfGAct
  split_ifs <;> rfl

noncomputable def specYGAct :
    ∀ (d : ℕ), G2 → (level1Space optSInfCGWH d).carrier → (level1Space optSInfCGWH d).carrier
  | 0, _ => id
  | 1, g => optSInfGAct g
  | _ + 2, _ => id

noncomputable def specY : OrthGSpectrum G2 where
  toOrthSpectrum := level1OrthSpectrum optSInfCGWH
  gAct := specYGAct
  continuous_gAct d g := by
    match d with
    | 0 => exact continuous_id
    | 1 => exact continuous_optSInfGAct g
    | _ + 2 => exact continuous_id
  gAct_one d x := by
    match d with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => rfl
  gAct_mul d g₁ g₂ x := by
    match d with
    | 0 => rfl
    | 1 => exact optSInfGAct_mul g₁ g₂ x
    | _ + 2 => rfl
  gAct_base d g := by
    match d with
    | 0 => rfl
    | 1 => exact optSInfGAct_base g
    | _ + 2 => rfl
  gAct_act {d e} g j x := by
    match d, e with
    | 1, 1 => cases j with
      | none => exact optSInfGAct_base g
      | some _ => rfl
    | 0, 1 => exact optSInfGAct_base g
    | _ + 2, 1 => exact optSInfGAct_base g
    | _, 0 => rfl
    | _, _ + 2 => rfl

noncomputable def specB : OrthGSpectrum G2 where
  toOrthSpectrum := level1OrthSpectrum boolCGWH
  gAct _ _ := id
  continuous_gAct d _ := @continuous_id _ (level1Space boolCGWH d).topo
  gAct_one _ _ := rfl
  gAct_mul _ _ _ _ := rfl
  gAct_base _ _ := rfl
  gAct_act _ _ _ := rfl

def counterApp :
    ∀ d : ℕ, (level1Space optSInfCGWH d).carrier → (level1Space boolCGWH d).carrier
  | 0 => fun _ => PUnit.unit
  | 1 => collapse
  | _ + 2 => fun _ => PUnit.unit

noncomputable def counterHom : OrthGSpectrumHom specY specB where
  app := counterApp
  continuous_app d := by
    match d with
    | 0 => exact continuous_const
    | 1 => exact continuous_collapse
    | _ + 2 => exact continuous_const
  map_base d := by
    match d with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => rfl
  map_act {d e} j x := by
    match d, e with
    | 1, 1 => cases j <;> rfl
    | 0, 1 => rfl
    | _ + 2, 1 => rfl
    | _, 0 => rfl
    | _, _ + 2 => rfl
  map_gAct d g x := by
    match d with
    | 0 => rfl
    | 1 =>
      change collapse (optSInfGAct g x) = collapse x
      unfold optSInfGAct
      split_ifs
      · rfl
      · cases x <;> rfl
    | _ + 2 => rfl

def zeroSpec : OrthSpectrum where
  space _ := unitCGWH
  act _ _ := PUnit.unit
  continuous_act d e :=
    @continuous_const _ PUnit
      (kProdTopology (JSpace (Euc d) e) PUnit inferInstance inferInstance)
      inferInstance PUnit.unit
  act_infty _ _ _ := rfl
  act_base _ _ _ := rfl
  act_id _ _ := rfl
  act_comp _ _ _ := rfl

def zeroIdHom : OrthSpectrumHom zeroSpec zeroSpec where
  app _ := id
  continuous_app _ := continuous_id
  map_base _ := rfl
  map_act _ _ := rfl

/-! ### Section 5: Geometric fixed points and stable fibrations for all `H ≤ C₂` -/

noncomputable def trivRep (H : Type) [Group H] (d : ℕ) : OrthRep H where
  dim := d
  rho :=
    { toFun := fun _ => LinearIsometryEquiv.refl ℝ (Euc d)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }

noncomputable def botFixedIncl (V : OrthRep (⊥ : Subgroup G2)) :
    Euc V.dim →ₗᵢ[ℝ] fixedSubmodule V where
  toFun v := ⟨v, fun h => by
    have h1 : h = 1 := Subsingleton.elim h 1
    rw [h1, map_one]; rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

noncomputable def jUnfixBot {V : OrthRep (⊥ : Subgroup G2)} {k : ℕ} :
    JSpace (fixedSubmodule V) k → JSpace (Euc V.dim) k
  | none => OnePoint.infty
  | some p => some ⟨(p.1.1.comp (botFixedIncl V), p.1.2), fun v => p.2 (botFixedIncl V v)⟩

lemma tendsto_coclosedCompact_of_homeomorph {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (h : A ≃ₜ B) : Filter.Tendsto h (Filter.coclosedCompact A) (Filter.coclosedCompact B) := by
  rw [Filter.hasBasis_coclosedCompact.tendsto_right_iff]
  rintro K ⟨hKcl, hKcp⟩
  refine Filter.hasBasis_coclosedCompact.mem_iff.mpr
    ⟨h ⁻¹' K, ⟨hKcl.preimage h.continuous, ?_⟩, fun _ ha => ha⟩
  have heq : h ⁻¹' K = h.symm '' K := by
    ext a
    exact ⟨fun ha => ⟨h a, ha, h.symm_apply_apply a⟩,
      fun ⟨b, hb, hab⟩ => by change h a ∈ K; rw [← hab, h.apply_symm_apply b]; exact hb⟩
  rw [heq]
  exact hKcp.image h.symm.continuous

lemma continuous_jUnfixBot (V : OrthRep (⊥ : Subgroup G2)) (k : ℕ) :
    Continuous (jUnfixBot (V := V) (k := k)) := by
  let e : fixedSubmodule V ≃ₗᵢ[ℝ] Euc V.dim :=
    { toFun := Subtype.val
      invFun := botFixedIncl V
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      norm_map' := fun _ => rfl }
  let clmEquiv : (fixedSubmodule V →L[ℝ] Euc k) ≃L[ℝ] (Euc V.dim →L[ℝ] Euc k) :=
    e.toContinuousLinearEquiv.arrowCongr (ContinuousLinearEquiv.refl ℝ (Euc k))
  let ptHomeo : JPoint (fixedSubmodule V) k ≃ₜ JPoint (Euc V.dim) k :=
    { toFun := fun p => ⟨(p.1.1.comp (botFixedIncl V), p.1.2), fun v => p.2 (botFixedIncl V v)⟩
      invFun := fun q => ⟨(q.1.1.comp (fixedSubmodule V).subtypeₗᵢ, q.1.2), fun v => q.2 v.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by
        let t1 := linIsoTopology (fixedSubmodule V) k
        let t2 := linIsoTopology (Euc V.dim) k
        let tp1 := @instTopologicalSpaceProd _ (Euc k) t1 inferInstance
        let tp2 := @instTopologicalSpaceProd _ (Euc k) t2 inferInstance
        have hval : @Continuous (JPoint (fixedSubmodule V) k) _ inferInstance tp1 Subtype.val :=
          continuous_subtype_val
        have hdom1 : @Continuous (fixedSubmodule V →ₗᵢ[ℝ] Euc k)
            (fixedSubmodule V →L[ℝ] Euc k) t1 inferInstance
            LinearIsometry.toContinuousLinearMap :=
          continuous_induced_dom
        have hfst0 : @Continuous (JPoint (fixedSubmodule V) k) _ inferInstance t1
            (fun p => p.1.1) :=
          cComp hval (@continuous_fst _ _ t1 inferInstance)
        have hfst : @Continuous (JPoint (fixedSubmodule V) k) _ inferInstance t2
            (fun p => p.1.1.comp (botFixedIncl V)) := by
          rw [@continuous_def _ _ inferInstance t2]
          rintro _ ⟨W, hW, rfl⟩
          exact (cComp (cComp hfst0 hdom1) clmEquiv.continuous).isOpen_preimage W hW
        have hsnd : @Continuous (JPoint (fixedSubmodule V) k) (Euc k) inferInstance inferInstance
            (fun p => p.1.2) :=
          cComp hval (@continuous_snd _ _ t1 inferInstance)
        have hpr := @Continuous.prodMk _ (Euc k) (JPoint (fixedSubmodule V) k)
          t2 inferInstance inferInstance _ _ hfst hsnd
        exact continuous_def.mpr fun _ ⟨W, hW, hWU⟩ => hWU ▸ hpr.isOpen_preimage W hW
      continuous_invFun := by
        let t1 := linIsoTopology (fixedSubmodule V) k
        let t2 := linIsoTopology (Euc V.dim) k
        let tp1 := @instTopologicalSpaceProd _ (Euc k) t1 inferInstance
        let tp2 := @instTopologicalSpaceProd _ (Euc k) t2 inferInstance
        have hval : @Continuous (JPoint (Euc V.dim) k) _ inferInstance tp2 Subtype.val :=
          continuous_subtype_val
        have hdom2 : @Continuous (Euc V.dim →ₗᵢ[ℝ] Euc k)
            (Euc V.dim →L[ℝ] Euc k) t2 inferInstance
            LinearIsometry.toContinuousLinearMap :=
          continuous_induced_dom
        have hfst0 : @Continuous (JPoint (Euc V.dim) k) _ inferInstance t2
            (fun q => q.1.1) :=
          cComp hval (@continuous_fst _ _ t2 inferInstance)
        have hfst : @Continuous (JPoint (Euc V.dim) k) _ inferInstance t1
            (fun q => q.1.1.comp (fixedSubmodule V).subtypeₗᵢ) := by
          rw [@continuous_def _ _ inferInstance t1]
          rintro _ ⟨W, hW, rfl⟩
          exact (cComp (cComp hfst0 hdom2) clmEquiv.symm.continuous).isOpen_preimage W hW
        have hsnd : @Continuous (JPoint (Euc V.dim) k) (Euc k) inferInstance inferInstance
            (fun q => q.1.2) :=
          cComp hval (@continuous_snd _ _ t2 inferInstance)
        have hpr := @Continuous.prodMk _ (Euc k) (JPoint (Euc V.dim) k)
          t1 inferInstance inferInstance _ _ hfst hsnd
        exact continuous_def.mpr fun _ ⟨W, hW, hWU⟩ => hWU ▸ hpr.isOpen_preimage W hW }
  rw [OnePoint.continuous_iff]
  refine ⟨?_, OnePoint.continuous_coe.comp ptHomeo.continuous⟩
  exact (OnePoint.tendsto_coe_infty (X := JPoint (Euc V.dim) k)).comp
    (tendsto_coclosedCompact_of_homeomorph ptHomeo)

noncomputable def botCocone (X : OrthGSpectrum G2) :
    GeomFixedCocone X ⊥ X.toOrthSpectrum where
  iota V k p := X.act (jUnfixBot p.1) p.2.1
  continuous_iota V k := by
    let tRF : TopologicalSpace (restrictFixed X V) :=
      instTopologicalSpaceEvalFixed (restrictGSpectrum X ⊥) V ⊤
    have hsub : @Continuous (restrictFixed X V) (X.space V.dim).carrier
        tRF (X.space V.dim).topo Subtype.val :=
      continuous_induced_dom
    let A1 := JSpace (fixedSubmodule V) k
    let A2 := JSpace (Euc V.dim) k
    let tP1 := @instTopologicalSpaceProd A1 (restrictFixed X V) inferInstance tRF
    have hpm : @Continuous (A1 × restrictFixed X V) (A2 × (X.space V.dim).carrier) tP1
        (@instTopologicalSpaceProd A2 (X.space V.dim).carrier inferInstance (X.space V.dim).topo)
        (Prod.map jUnfixBot Subtype.val) :=
      @Continuous.prodMk A2 (X.space V.dim).carrier _ inferInstance (X.space V.dim).topo tP1 _ _
        (cComp (@continuous_fst A1 _ inferInstance tRF) (continuous_jUnfixBot V k))
        (cComp (@continuous_snd A1 _ inferInstance tRF) hsub)
    have hmap : @Continuous (A1 × restrictFixed X V) (A2 × (X.space V.dim).carrier)
        (kProdTopology A1 _ inferInstance tRF)
        (kProdTopology A2 _ inferInstance (X.space V.dim).topo)
        (Prod.map jUnfixBot Subtype.val) :=
      continuous_kTopology_map hpm
    exact cComp hmap (X.continuous_act V.dim k)
  iota_infty V k x := X.act_infty V.dim k x.1
  iota_base V k j := X.act_base V.dim k (jUnfixBot j)
  iota_act V {k l} j j' x := by
    cases j with
    | none =>
      exact (X.act_infty k l _).trans (X.act_infty V.dim l x.1).symm
    | some p =>
      cases j' with
      | none =>
        exact ((congrArg (X.act (some p)) (X.act_infty V.dim k x.1)).trans
          (X.act_base k l (some p))).trans (X.act_infty V.dim l x.1).symm
      | some q =>
        exact X.act_comp p ⟨(q.1.1.comp (botFixedIncl V), q.1.2), _⟩ x.1
  iota_glue {V W} k β _ w hw_orth _ p x :=
    X.act_comp ⟨(p.1.1.comp (botFixedIncl W), p.1.2), _⟩ ⟨(β, w), hw_orth⟩ x.1

lemma isGeomFixedCocone_bot (X : OrthGSpectrum G2) : IsGeomFixedCocone (botCocone X) := by
  intro Q d
  let jIdBot : ∀ k : ℕ, JPoint (fixedSubmodule (trivRep (⊥ : Subgroup G2) k)) k := fun k =>
    ⟨((fixedSubmodule (trivRep (⊥ : Subgroup G2) k)).subtypeₗᵢ, 0), fun v => inner_zero_right v.1⟩
  let toFix : ∀ k : ℕ, (X.space k).carrier →
      restrictFixed X (trivRep (⊥ : Subgroup G2) k) := fun k x =>
    ⟨x, fun h => by
      have hh1 : h.1.1 = (1 : G2) := congrArg Subtype.val (Subsingleton.elim h.1 1)
      change X.act (some (jId k)) (X.gAct k h.1.1 x) = x
      rw [hh1, X.gAct_one k x]
      exact X.act_id k x⟩
  let u : OrthSpectrumHom X.toOrthSpectrum Q :=
    { app := fun k x => d.iota (trivRep (⊥ : Subgroup G2) k) k (some (jIdBot k), toFix k x)
      continuous_app := fun k => by
        let A := JSpace (fixedSubmodule (trivRep (⊥ : Subgroup G2) k)) k
        let tRF : TopologicalSpace (restrictFixed X (trivRep (⊥ : Subgroup G2) k)) :=
          instTopologicalSpaceEvalFixed (restrictGSpectrum X ⊥) (trivRep (⊥ : Subgroup G2) k) ⊤
        have hslice : @Continuous (X.space k).carrier (A × (X.space k).carrier)
            (X.space k).topo (kProdTopology A (X.space k).carrier inferInstance (X.space k).topo)
            (fun x => (some (jIdBot k), x)) :=
          continuous_kProd_slice (X.space k).compactlyGenerated (some (jIdBot k))
        have hfix : @Continuous (X.space k).carrier (restrictFixed X (trivRep (⊥ : Subgroup G2) k))
            (X.space k).topo tRF (toFix k) :=
          @Continuous.subtype_mk _ _ (X.space k).topo (X.space k).topo _ id
            (@continuous_id _ (X.space k).topo) _
        have hpm : @Continuous (A × (X.space k).carrier)
            (A × restrictFixed X (trivRep (⊥ : Subgroup G2) k))
            (@instTopologicalSpaceProd A (X.space k).carrier inferInstance (X.space k).topo)
            (@instTopologicalSpaceProd A _ inferInstance tRF)
            (Prod.map id (toFix k)) :=
          @Continuous.prodMk _ _ _ inferInstance tRF
            (@instTopologicalSpaceProd A (X.space k).carrier inferInstance (X.space k).topo)
            _ _ (@continuous_fst A (X.space k).carrier inferInstance (X.space k).topo)
            (cComp (@continuous_snd A (X.space k).carrier inferInstance (X.space k).topo) hfix)
        have hprod : @Continuous (A × (X.space k).carrier)
            (A × restrictFixed X (trivRep (⊥ : Subgroup G2) k))
            (kProdTopology A (X.space k).carrier inferInstance (X.space k).topo)
            (kProdTopology A (restrictFixed X (trivRep (⊥ : Subgroup G2) k)) inferInstance tRF)
            (Prod.map id (toFix k)) :=
          continuous_kTopology_map hpm
        have h12 := cComp hslice hprod
        exact cComp h12 (d.continuous_iota (trivRep (⊥ : Subgroup G2) k) k)
      map_base := fun k => d.iota_base (trivRep (⊥ : Subgroup G2) k) k (some (jIdBot k))
      map_act := fun {k l} j x => by
        cases j with
        | none =>
          change d.iota (trivRep (⊥ : Subgroup G2) l) l
              (some (jIdBot l), toFix l (X.act OnePoint.infty x)) =
            Q.act OnePoint.infty (d.iota (trivRep (⊥ : Subgroup G2) k) k
              (some (jIdBot k), toFix k x))
          rw [X.act_infty k l x, Q.act_infty k l _]
          exact d.iota_base (trivRep (⊥ : Subgroup G2) l) l (some (jIdBot l))
        | some q =>
          have hgl := d.iota_glue (V := trivRep (⊥ : Subgroup G2) k)
            (W := trivRep (⊥ : Subgroup G2) l) l q.1.1 (fun _ _ => rfl) q.1.2 q.2
            (fun _ => rfl) (jIdBot l) (toFix k x)
          have hact := d.iota_act (trivRep (⊥ : Subgroup G2) k) (some q) (some (jIdBot k))
            (toFix k x)
          refine hgl.trans (Eq.trans ?_ hact.symm)
          have hjp : jCompFixed (jIdBot l) q.1.1 (fun _ _ => rfl) q.1.2 q.2 (fun _ => rfl) =
              jCompGen q (jIdBot k) := by
            refine Subtype.ext (Prod.ext rfl ?_)
            change (0 : Euc l) + q.1.2 = q.1.2 + q.1.1 0
            simp
          rw [hjp]
          rfl }
  refine ⟨u, ?_, ?_⟩
  · intro V k ⟨j, x⟩
    cases j with
    | none =>
      change u.app k (X.act OnePoint.infty x.1) = d.iota V k (OnePoint.infty, x)
      rw [X.act_infty V.dim k x.1, u.map_base k, d.iota_infty V k x]
    | some p =>
      have hgl := d.iota_glue (V := V) (W := trivRep (⊥ : Subgroup G2) k) k
        (p.1.1.comp (botFixedIncl V))
        (fun h v => by
          have hh : h = 1 := Subsingleton.elim h 1
          rw [hh, map_one]; rfl)
        p.1.2 (fun v => p.2 (botFixedIncl V v)) (fun _ => rfl) (jIdBot k) x
      refine hgl.trans ?_
      have hjp : jCompFixed (jIdBot k) (p.1.1.comp (botFixedIncl V))
          (fun h v => by have hh : h = 1 := Subsingleton.elim h 1; rw [hh, map_one]; rfl)
          p.1.2 (fun v => p.2 (botFixedIncl V v)) (fun _ => rfl) = p :=
        Subtype.ext (Prod.ext rfl (zero_add p.1.2))
      rw [hjp]
  · intro u' hu'
    cases u' with
    | mk app' hc' hb' ha' =>
      congr
      funext k x
      have h := hu' (trivRep (⊥ : Subgroup G2) k) k (some (jIdBot k), toFix k x)
      have hid : (botCocone X).iota (trivRep (⊥ : Subgroup G2) k) k
          (some (jIdBot k), toFix k x) = x := X.act_id k x
      change app' k x = d.iota (trivRep (⊥ : Subgroup G2) k) k (some (jIdBot k), toFix k x)
      change app' k ((botCocone X).iota (trivRep (⊥ : Subgroup G2) k) k
        (some (jIdBot k), toFix k x)) =
        d.iota (trivRep (⊥ : Subgroup G2) k) k (some (jIdBot k), toFix k x) at h
      rwa [hid] at h

lemma representsGeomFixedMap_bot :
    RepresentsGeomFixedMap counterHom ⊥ counterHom.toOrthSpectrumHom :=
  ⟨botCocone specY, botCocone specB, isGeomFixedCocone_bot specY, isGeomFixedCocone_bot specB,
    fun _ _ j x => counterHom.map_act (jUnfixBot j) x.1⟩

noncomputable def signRepTop : OrthRep (⊤ : Subgroup G2) where
  dim := 1
  rho :=
    { toFun := fun h =>
        if h.1 = 1 then LinearIsometryEquiv.refl ℝ (Euc 1)
        else LinearIsometryEquiv.neg ℝ (E := Euc 1)
      map_one' := rfl
      map_mul' := fun h₁ h₂ => by
        rcases g2_cases h₁.1 with hh1 | hh1 <;> rcases g2_cases h₂.1 with hh2 | hh2
        · simp [hh1, hh2]
        · simp [hh1, hh2, g2Gen_ne_one]
        · simp [hh1, hh2, g2Gen_ne_one]
        · ext v i
          simp [hh1, hh2, g2Gen_mul_self, g2Gen_ne_one] }

def topCocone (X : OrthGSpectrum G2) : GeomFixedCocone X ⊤ zeroSpec where
  iota _ _ _ := PUnit.unit
  continuous_iota V k :=
    @continuous_const _ PUnit
      (kProdTopology (JSpace (fixedSubmodule V) k) (restrictFixed X V) inferInstance
        (instTopologicalSpaceEvalFixed (restrictGSpectrum X ⊤) V ⊤))
      inferInstance PUnit.unit
  iota_infty _ _ _ := rfl
  iota_base _ _ _ := rfl
  iota_act _ := fun _ _ _ => rfl
  iota_glue _ _ _ _ _ _ _ _ := rfl

lemma isGeomFixedCocone_top_level1 (X : OrthGSpectrum G2)
    (hsub : ∀ d : ℕ, d ≠ 1 → Subsingleton (X.space d).carrier) :
    IsGeomFixedCocone (topCocone X) := by
  intro Q d
  let u : OrthSpectrumHom zeroSpec Q :=
    { app := fun k _ => (Q.space k).base
      continuous_app := fun k => @continuous_const _ _ inferInstance (Q.space k).topo _
      map_base := fun _ => rfl
      map_act := fun {k l} j _ => (Q.act_base k l j).symm }
  refine ⟨u, ?_, ?_⟩
  · intro V k ⟨j, x⟩
    change (Q.space k).base = d.iota V k (j, x)
    symm
    cases j with
    | none => exact d.iota_infty V k x
    | some p =>
      by_cases hdim : V.dim = 1
      · let W : OrthRep (⊤ : Subgroup G2) := V.sum signRepTop
        let β : Euc V.dim →ₗᵢ[ℝ] Euc W.dim := eucInl V.dim 1
        have hWrho : ∀ (h : (⊤ : Subgroup G2)) (w : Euc W.dim),
            (eucSplit V.dim 1).symm (W.rho h w) =
              WithLp.toLp 2 (V.rho h ((eucSplit V.dim 1).symm w).ofLp.1,
                signRepTop.rho h ((eucSplit V.dim 1).symm w).ofLp.2) := by
          intro h w
          exact (eucSplit V.dim 1).symm_apply_apply
            (prodL2Congr (V.rho h) (signRepTop.rho h) ((eucSplit V.dim 1).symm w))
        have hβ : ∀ (h : (⊤ : Subgroup G2)) (v : Euc V.dim),
            β (V.rho h v) = W.rho h (β v) := by
          intro h v
          apply (eucSplit V.dim 1).symm.injective
          rw [hWrho]
          have hβv : (eucSplit V.dim 1).symm (β v) = WithLp.toLp 2 (v, 0) :=
            (eucSplit V.dim 1).symm_apply_apply _
          have hβhv : (eucSplit V.dim 1).symm (β (V.rho h v)) = WithLp.toLp 2 (V.rho h v, 0) :=
            (eucSplit V.dim 1).symm_apply_apply _
          rw [hβv, hβhv]
          exact congrArg (WithLp.toLp 2) (Prod.ext rfl (map_zero (signRepTop.rho h)).symm)
        let projFix : fixedSubmodule W →ₗᵢ[ℝ] fixedSubmodule V :=
          { toFun := fun u =>
              ⟨((eucSplit V.dim 1).symm u.1).ofLp.1, fun h => by
                have hu := congrArg (eucSplit V.dim 1).symm (u.2 h)
                rw [hWrho] at hu
                exact congrArg (fun z : WithLp 2 (Euc V.dim × Euc 1) => z.ofLp.1) hu⟩
            map_add' := fun u₁ u₂ => Subtype.ext
              (congrArg (fun z : WithLp 2 (Euc V.dim × Euc 1) => z.ofLp.1)
                ((eucSplit V.dim 1).symm.map_add u₁.1 u₂.1))
            map_smul' := fun c u => Subtype.ext
              (congrArg (fun z : WithLp 2 (Euc V.dim × Euc 1) => z.ofLp.1)
                ((eucSplit V.dim 1).symm.map_smul c u.1))
            norm_map' := fun u => by
              have hu := congrArg (eucSplit V.dim 1).symm (u.2 ⟨g2Gen, trivial⟩)
              rw [hWrho] at hu
              have h2 : (signRepTop.rho ⟨g2Gen, trivial⟩)
                  ((eucSplit V.dim 1).symm u.1).ofLp.2 =
                  ((eucSplit V.dim 1).symm u.1).ofLp.2 :=
                congrArg (fun z : WithLp 2 (Euc V.dim × Euc 1) => z.ofLp.2) hu
              have hsign : signRepTop.rho ⟨g2Gen, trivial⟩ =
                  LinearIsometryEquiv.neg ℝ (E := Euc 1) := by
                change (if g2Gen = 1 then LinearIsometryEquiv.refl ℝ (Euc 1)
                  else LinearIsometryEquiv.neg ℝ (E := Euc 1)) = _
                exact if_neg g2Gen_ne_one
              rw [hsign] at h2
              have hneg : -((eucSplit V.dim 1).symm u.1).ofLp.2 =
                  ((eucSplit V.dim 1).symm u.1).ofLp.2 := h2
              have hz : ((eucSplit V.dim 1).symm u.1).ofLp.2 = 0 := by
                have h2z : (2 : ℝ) • ((eucSplit V.dim 1).symm u.1).ofLp.2 = 0 := by
                  rw [two_smul]
                  exact add_eq_zero_iff_neg_eq.mpr hneg
                exact (smul_eq_zero.mp h2z).resolve_left (by norm_num)
              let z := (eucSplit V.dim 1).symm u.1
              have hnorm : ‖z.ofLp.1‖ = ‖z‖ := by
                rw [norm_eq_sqrt_real_inner z.ofLp.1, norm_eq_sqrt_real_inner z,
                  WithLp.prod_inner_apply, hz, inner_zero_right, add_zero]
              exact hnorm.trans ((eucSplit V.dim 1).symm.norm_map u.1) }
        let p' : JPoint (fixedSubmodule W) k :=
          ⟨(p.1.1.comp projFix, p.1.2), fun u => p.2 (projFix u)⟩
        have hcomp : jCompFixed p' β hβ 0 (fun v => inner_zero_right (β v))
            (fun h => map_zero (W.rho h)) = p := by
          refine Subtype.ext (Prod.ext ?_ ?_)
          · ext v i
            have hpv : projFix (restrictFixedLinIso β hβ v) = v := by
              apply Subtype.ext
              change ((eucSplit V.dim 1).symm (eucSplit V.dim 1 (WithLp.toLp 2 (v.1, 0)))).ofLp.1
                = v.1
              rw [(eucSplit V.dim 1).symm_apply_apply]
            exact congrArg (fun y => (p.1.1 y).ofLp i) hpv
          · change p.1.2 + p.1.1 (projFix 0) = p.1.2
            simp
        have hgl := d.iota_glue k β hβ 0 (fun v => inner_zero_right (β v))
          (fun h => map_zero (W.rho h)) p' x
        rw [← hcomp, ← hgl]
        have hW2 : W.dim ≠ 1 := by change V.dim + 1 ≠ 1; omega
        have hsubW : Subsingleton (X.space W.dim).carrier := hsub W.dim hW2
        have hbase : actOnRestrictFixed X β hβ 0 (fun v => inner_zero_right (β v))
            (fun h => map_zero (W.rho h)) x = restrictBase X W :=
          Subtype.ext (@Subsingleton.elim _ hsubW _ _)
        rw [hbase]
        exact d.iota_base W k (some p')
      · have hsubV : Subsingleton (X.space V.dim).carrier := hsub V.dim hdim
        have hbase : x = restrictBase X V := Subtype.ext (@Subsingleton.elim _ hsubV _ _)
        rw [hbase]
        exact d.iota_base V k (some p)
  · intro u' _
    cases u' with
    | mk app' hc' hb' ha' =>
      congr
      funext k x
      cases x
      exact hb' k

lemma representsGeomFixedMap_top : RepresentsGeomFixedMap counterHom ⊤ zeroIdHom :=
  ⟨topCocone specY, topCocone specB,
    isGeomFixedCocone_top_level1 specY fun _ hd => subsingleton_level1Space optSInfCGWH hd,
    isGeomFixedCocone_top_level1 specB fun _ hd => subsingleton_level1Space boolCGWH hd,
    fun _ _ _ _ => rfl⟩

lemma isStableFibration_zeroIdHom : IsStableFibration zeroIdHom := by
  refine ⟨fun n => @isSerreFibration_of_discrete PUnit PUnit inferInstance inferInstance
    inferInstance id continuous_id, fun n => ?_⟩
  refine ⟨fun _ => continuous_const, ?_⟩
  have hL : Subsingleton (PointedLoop PUnit inferInstance PUnit.unit) :=
    ⟨fun _ _ => Subtype.ext (ContinuousMap.ext fun _ => rfl)⟩
  have hP : Subsingleton (LevelAdjointPullback zeroIdHom n) :=
    ⟨fun a b => Subtype.ext (Prod.ext rfl (@Subsingleton.elim _ hL a.1.2 b.1.2))⟩
  let tP := instTopologicalSpaceLevelAdjointPullback zeroIdHom n
  exact @isWeakHomotopyEquiv_of_subsingleton PUnit (LevelAdjointPullback zeroIdHom n)
    inferInstance tP inferInstance hP inferInstance _
    (@cPUnit (LevelAdjointPullback zeroIdHom n) tP _)

lemma isStableFibration_counterHom_bot : IsStableFibration counterHom.toOrthSpectrumHom := by
  refine ⟨fun n => ?_, fun n => ?_⟩
  · match n with
    | 0 =>
      exact @isSerreFibration_of_discrete PUnit PUnit inferInstance inferInstance
        inferInstance _ continuous_const
    | 1 =>
      exact @isSerreFibration_of_discrete OptSInf Bool inferInstance inferInstance
        inferInstance collapse continuous_collapse
    | _ + 2 =>
      exact @isSerreFibration_of_discrete PUnit PUnit inferInstance inferInstance
        inferInstance _ continuous_const
  · match n with
    | 0 =>
      refine ⟨fun _ => continuous_const, ?_⟩
      have hL : Subsingleton (PointedLoop OptSInf inferInstance (Sum.inl ())) :=
        subsingleton_pointedLoop_of_clopen isClopen_inl_optSInf
      have hP : Subsingleton (LevelAdjointPullback counterHom.toOrthSpectrumHom 0) :=
        ⟨fun a b => Subtype.ext (Prod.ext rfl (@Subsingleton.elim _ hL a.1.2 b.1.2))⟩
      let tP := instTopologicalSpaceLevelAdjointPullback counterHom.toOrthSpectrumHom 0
      exact @isWeakHomotopyEquiv_of_subsingleton PUnit
        (LevelAdjointPullback counterHom.toOrthSpectrumHom 0)
        inferInstance tP inferInstance hP inferInstance _
        (@cPUnit _ tP _)
    | 1 =>
      refine ⟨fun _ => continuous_const, ?_⟩
      let ptLoop : PointedLoop PUnit inferInstance PUnit.unit :=
        ⟨⟨fun _ => PUnit.unit, continuous_const⟩, rfl⟩
      have hL : Subsingleton (PointedLoop PUnit inferInstance PUnit.unit) :=
        ⟨fun _ _ => Subtype.ext (ContinuousMap.ext fun _ => rfl)⟩
      let e : Bool ≃ₜ LevelAdjointPullback counterHom.toOrthSpectrumHom 1 :=
        { toFun := fun b => ⟨(b, ptLoop), fun _ => rfl⟩
          invFun := fun p => p.1.1
          left_inv := fun _ => rfl
          right_inv := fun p => Subtype.ext (Prod.ext rfl (@Subsingleton.elim _ hL _ _))
          continuous_toFun := Continuous.subtype_mk (continuous_id.prodMk continuous_const) _
          continuous_invFun := continuous_fst.comp continuous_subtype_val }
      exact @isWeakHomotopyEquiv_comp_homeomorph OptSInf Bool
        (LevelAdjointPullback counterHom.toOrthSpectrumHom 1)
        inferInstance inferInstance
        (instTopologicalSpaceLevelAdjointPullback counterHom.toOrthSpectrumHom 1)
        collapse isWeakHomotopyEquiv_collapse e
    | m + 2 =>
      refine ⟨fun _ => continuous_const, ?_⟩
      have hL : Subsingleton (PointedLoop PUnit inferInstance PUnit.unit) :=
        ⟨fun _ _ => Subtype.ext (ContinuousMap.ext fun _ => rfl)⟩
      have hP : Subsingleton (LevelAdjointPullback counterHom.toOrthSpectrumHom (m + 2)) :=
        ⟨fun a b => Subtype.ext (Prod.ext rfl (@Subsingleton.elim _ hL a.1.2 b.1.2))⟩
      let tP := instTopologicalSpaceLevelAdjointPullback counterHom.toOrthSpectrumHom (m + 2)
      exact @isWeakHomotopyEquiv_of_subsingleton PUnit
        (LevelAdjointPullback counterHom.toOrthSpectrumHom (m + 2))
        inferInstance tP inferInstance hP inferInstance _
        (@cPUnit _ tP _)

/-! ### Section 6: Failure of `IsGStableFibration counterHom` -/

lemma not_isGStableFibration_counterHom : ¬ IsGStableFibration counterHom := by
  intro hf
  let V : OrthRep G2 := trivRep G2 1
  obtain ⟨_, _, _, hbij0, _⟩ := hf.2 V V ⊤
  let constLoop : equivOmega specY V V ⊤ :=
    ⟨⟨fun _ => PUnit.unit, continuous_const⟩, ⟨rfl, fun _ _ => rfl⟩⟩
  let bTrue : evalFixed specB V ⊤ := ⟨true, fun _ => rfl⟩
  let qTrue : GAdjointPullback counterHom V V ⊤ := ⟨(bTrue, constLoop), fun _ => rfl⟩
  obtain ⟨q, hq⟩ := hbij0.2 (Quotient.mk (pathSetoid (GAdjointPullback counterHom V V ⊤)) qTrue)
  revert hq
  refine Quotient.inductionOn q fun x hx => ?_
  have hx_inl : (x.1 : OptSInf) = Sum.inl () := by
    cases hval : (x.1 : OptSInf) with
    | inl u => cases u; rfl
    | inr v =>
      exfalso
      have hfix : evalAct specY V g2Gen x.1 = x.1 := x.2 ⟨g2Gen, trivial⟩
      have heval : (evalAct specY V g2Gen x.1 : OptSInf) = Sum.inr (negSInf v) := by
        change optSInfGAct g2Gen x.1 = Sum.inr (negSInf v)
        rw [hval]
        simp [optSInfGAct, g2Gen_ne_one]
      rw [hfix, hval] at heval
      exact negSInf_ne_self v (Sum.inr_injective heval.symm)
  obtain ⟨γ⟩ := Quotient.exact hx
  let proj : GAdjointPullback counterHom V V ⊤ → Bool := fun p => p.1.1.1
  have hproj : Continuous proj := by
    let tF := instTopologicalSpaceEvalFixed specB V ⊤
    let tO := instTopologicalSpaceEquivOmega specY V V ⊤
    let tProd := @instTopologicalSpaceProd (evalFixed specB V ⊤) (equivOmega specY V V ⊤) tF tO
    have h1 : @Continuous (GAdjointPullback counterHom V V ⊤) _ inferInstance tProd Subtype.val :=
      continuous_subtype_val
    have h2 : @Continuous _ (evalFixed specB V ⊤) tProd tF Prod.fst :=
      @continuous_fst _ _ tF tO
    have h3 : @Continuous (evalFixed specB V ⊤) Bool tF inferInstance Subtype.val :=
      continuous_induced_dom
    exact cComp (cComp h1 h2) h3
  have hconst : proj (γ 0) = proj (γ 1) :=
    eq_of_continuous_discrete (hproj.comp γ.continuous) 0 1
  have h0 : proj (γ 0) = false := by
    rw [γ.source]
    change collapse x.1 = false
    rw [hx_inl]
    rfl
  have h1 : proj (γ 1) = true := by
    rw [γ.target]
  exact Bool.false_ne_true (h0.symm.trans (hconst.trans h1))

end MO134379

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_134379.main) := by
  intro hmain
  apply MO134379.not_isGStableFibration_counterHom
  rw [hmain MO134379.G2 MO134379.specY MO134379.specB MO134379.counterHom]
  intro H
  rcases MO134379.g2_subgroup_cases H with rfl | rfl
  · exact ⟨MO134379.specY.toOrthSpectrum, MO134379.specB.toOrthSpectrum,
      MO134379.counterHom.toOrthSpectrumHom, MO134379.representsGeomFixedMap_bot,
      MO134379.isStableFibration_counterHom_bot⟩
  · exact ⟨MO134379.zeroSpec, MO134379.zeroSpec, MO134379.zeroIdHom,
      MO134379.representsGeomFixedMap_top, MO134379.isStableFibration_zeroIdHom⟩
