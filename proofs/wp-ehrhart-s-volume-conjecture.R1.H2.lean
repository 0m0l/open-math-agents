import OMAReductions.R_wp_ehrhart_s_volume_conjecture_R1

/- The mathematical argument is adapted from Initio Intelligence,
   A Lean-verified finite-torus proof of Ehrhart’s sharp volume bound,
   https://initiointelligence.com/papers/ehrhart_finite_torus_lean.pdf. -/

noncomputable section

namespace EhrhartR1

open Set MeasureTheory Filter
open scoped Pointwise Topology ENNReal BigOperators

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Lat (n : ℕ) := Fin n → ℤ

def latticeCast (n : ℕ) : Lat n →+ Vec n where
  toFun z i := z i
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp

@[simp] theorem latticeCast_apply {n : ℕ} (z : Lat n) (i : Fin n) :
    latticeCast n z i = (z i : ℝ) := rfl

structure Body (n : ℕ) where
  carrier : Set (Vec n)
  convex : Convex ℝ carrier
  compact : IsCompact carrier
  origin : 0 ∈ interior carrier
  uniqueLat : ∀ z : Lat n, latticeCast n z ∈ interior carrier → z = 0
  firstMoment : (∫ x in carrier, x) = 0

theorem Body.positive {n : ℕ} (B : Body n) : 0 < (volume B.carrier).toReal :=
  ENNReal.toReal_pos
    ((isOpen_interior.measure_pos volume ⟨0, B.origin⟩).trans_le
      (measure_mono interior_subset)).ne'
    B.compact.measure_lt_top.ne

theorem h2_of_sharpPi
    (sharp : ∀ {n : ℕ}, 0 < n → ∀ B : Body n,
      (volume B.carrier).toReal ≤ ((n : ℝ) + 1) ^ n / (n.factorial : ℝ)) :
    OMA.R_wp_ehrhart_s_volume_conjecture_R1.H2 := by
  open OMA.S_wp_ehrhart_s_volume_conjecture in
  intro n S hn _ hlat hcenter
  let K := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] Vec n :=
    PiLp.continuousLinearEquiv 2 ℝ _
  let P := e '' K
  have hK : IsCompact K := S.finite_toSet.isCompact_convexHull ℝ
  have hzero : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior K ∩ integerLattice n := by
    rw [hlat]
    exact Set.mem_singleton 0
  have hint : e '' interior K = interior P := e.toHomeomorph.image_interior K
  have hvol : volume P = volume K := by
    have mp : MeasurePreserving e := PiLp.volume_preserving_ofLp (Fin n)
    rw [← mp.measure_preimage
      ((hK.image e.continuous).isClosed.measurableSet.nullMeasurableSet :
        NullMeasurableSet P volume)]
    exact congrArg volume (e.injective.preimage_image K)
  have hmoment : (∫ x in K, x) = 0 := by
    have hp : 0 < (volume K).toReal :=
      ENNReal.toReal_pos
        ((isOpen_interior.measure_pos volume ⟨0, hzero.1⟩).trans_le
          (measure_mono interior_subset)).ne' hK.measure_lt_top.ne
    exact (smul_eq_zero.mp hcenter).resolve_left (inv_ne_zero hp.ne')
  let B : Body n :=
    { carrier := P
      convex := (convex_convexHull ℝ _).linear_image e.toLinearEquiv.toLinearMap
      compact := hK.image e.continuous
      origin := by
        rw [← hint]
        exact ⟨0, hzero.1, e.map_zero⟩
      uniqueLat := by
        intro z hz
        rw [← hint] at hz
        rcases hz with ⟨x, hx, he⟩
        have hxi : x ∈ integerLattice n := fun i =>
          ⟨z i, congrFun he i⟩
        have hx0 : x = 0 := Set.mem_singleton_iff.mp (hlat ▸ ⟨hx, hxi⟩)
        subst hx0
        ext i
        have hi : (z i : ℝ) = 0 := by
          simpa only [map_zero, Pi.zero_apply, latticeCast_apply] using (congrFun he i).symm
        exact_mod_cast hi
      firstMoment := by
        have mp : MeasurePreserving e := PiLp.volume_preserving_ofLp (Fin n)
        change (∫ y in e '' K, y) = 0
        rw [mp.setIntegral_image_emb e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
          (fun x => x) K, e.integral_comp_comm (fun x => x), hmoment, map_zero] }
  have hb := sharp (by omega : 0 < n) B
  change (volume P).toReal ≤ _ at hb
  rw [hvol] at hb
  apply (ENNReal.toReal_le_toReal hK.measure_lt_top.ne ENNReal.ofReal_ne_top).mp
  rwa [ENNReal.toReal_ofReal (by positivity)]

end EhrhartR1

namespace EhrhartR1

open Set MeasureTheory Filter
open scoped Pointwise Topology ENNReal BigOperators

theorem latticeCast_injective (n : ℕ) : Function.Injective (latticeCast n) := by
  intro x y h
  funext i
  simpa only [latticeCast_apply, Int.cast_inj] using congrFun h i

def samplePoint {n : ℕ} (k : ℕ) (z : Lat n) : Vec n :=
  (k : ℝ)⁻¹ • latticeCast n z

def grid {n : ℕ} (B : Body n) (k : ℕ) : Set (Vec n) :=
  interior B.carrier ∩ (k : ℝ)⁻¹ • (↑(Submodule.span ℤ (range (Pi.basisFun ℝ (Fin n)))) : Set (Vec n))

def sampleSet {n : ℕ} (B : Body n) (k : ℕ) : Set (Lex (Lat n)) :=
  {z | 0 < k ∧ samplePoint k (ofLex z) ∈ interior B.carrier}

theorem grid_finite {n k : ℕ} (B : Body n) (hk : 0 < k) : (grid B k).Finite := by
  have hkn : (k : ℝ) ≠ 0 := by positivity
  unfold grid
  rw [← Submodule.coe_pointwise_smul, ZSpan.smul _ (inv_ne_zero hkn)]
  exact ZSpan.setFinite_inter _ (B.compact.isBounded.subset interior_subset)

def sampleEquiv {n k : ℕ} (B : Body n) (hk : 0 < k) :
    sampleSet B k ≃ grid B k := by
  letI : NeZero k := ⟨hk.ne'⟩
  have hkn : (k : ℝ) ≠ 0 := by positivity
  let e : sampleSet B k → grid B k := fun z =>
    ⟨samplePoint k (ofLex z.val), z.prop.2,
      BoxIntegral.unitPartition.mem_smul_span_iff.mpr (fun i =>
        ⟨(ofLex z.val) i, by simp [samplePoint, Pi.smul_apply, smul_eq_mul, hkn]⟩)⟩
  refine Equiv.ofBijective e ⟨?_, ?_⟩
  · intro x y h
    apply Subtype.ext
    apply ofLex.injective
    apply latticeCast_injective n
    have he : samplePoint k (ofLex x.val) = samplePoint k (ofLex y.val) :=
      congrArg Subtype.val h
    simpa [samplePoint, smul_smul, hkn] using congrArg ((k : ℝ) • ·) he
  · intro x
    have h := BoxIntegral.unitPartition.mem_smul_span_iff.mp x.prop.2
    choose z hz using h
    have he : samplePoint k z = x.val := by
      funext i
      change (k : ℝ)⁻¹ * (z i : ℝ) = x.val i
      rw [show (z i : ℝ) = (k : ℝ) * x.val i from hz i]
      simp [hkn]
    exact ⟨⟨toLex z, hk, he ▸ x.prop.1⟩, Subtype.ext he⟩

theorem sampleSet_finite {n : ℕ} (B : Body n) (k : ℕ) : (sampleSet B k).Finite := by
  by_cases hk : 0 < k
  · let : Finite (grid B k) := (grid_finite B hk).to_subtype
    let : Finite (sampleSet B k) := Finite.of_injective _ (sampleEquiv B hk).injective
    exact Set.toFinite _
  · simp [sampleSet, hk]

def samples {n : ℕ} (B : Body n) (k : ℕ) : Finset (Lex (Lat n)) :=
  (sampleSet_finite B k).toFinset

def count {n : ℕ} (B : Body n) (k : ℕ) : ℕ := (samples B k).card

def enumerate {n : ℕ} (B : Body n) (k : ℕ) :
    Fin (count B k) ≃o sampleSet B k :=
  (samples B k).orderIsoOfFin rfl |>.trans
    (OrderIso.setCongr _ _ (sampleSet_finite B k).coe_toFinset)

def exponent {n : ℕ} (B : Body n) (k : ℕ) (j : Fin (count B k)) : Lat n :=
  ofLex (enumerate B k j).val

theorem exponent_strictMono {n : ℕ} (B : Body n) (k : ℕ) :
    StrictMono (fun j => toLex (exponent B k j)) :=
  fun _ _ h => (enumerate B k).strictMono h

theorem exponent_mem {n : ℕ} (B : Body n) (k : ℕ) (j : Fin (count B k)) :
    samplePoint k (exponent B k j) ∈ interior B.carrier := (enumerate B k j).prop.2

theorem count_pos {n k : ℕ} (B : Body n) (hk : 0 < k) : 0 < count B k := by
  apply Finset.card_pos.mpr
  refine ⟨toLex 0, (sampleSet_finite B k).mem_toFinset.mpr ⟨hk, ?_⟩⟩
  simpa [samplePoint] using B.origin

theorem tendsto_sampleSum {n : ℕ} (B : Body n) {f : Vec n → ℝ} (hf : Continuous f) :
    Tendsto (fun k : ℕ =>
      (∑ j : Fin (count B k), f (samplePoint k (exponent B k j))) / (k : ℝ) ^ n)
      atTop (𝓝 (∫ x in B.carrier, f x)) := by
  have hfront := B.convex.addHaar_frontier (volume : Measure (Vec n))
  rw [← setIntegral_congr_set (interior_ae_eq_of_null_frontier hfront)]
  refine (tendsto_tsum_div_pow_atTop_integral (interior B.carrier) f hf
    (B.compact.isBounded.subset interior_subset) isOpen_interior.measurableSet
    (B.convex.interior.addHaar_frontier _)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  let : Fintype (grid B k) := (grid_finite B hk).fintype
  let e : Fin (count B k) ≃ grid B k := (enumerate B k).toEquiv.trans (sampleEquiv B hk)
  simp only [Fintype.card_fin]
  congr 1
  change (∑' x : grid B k, f x.val) = _
  exact (tsum_fintype (f ∘ Subtype.val)).trans (e.sum_comp (f ∘ Subtype.val)).symm

theorem tendsto_count {n : ℕ} (B : Body n) :
    Tendsto (fun k : ℕ => (count B k : ℝ) / (k : ℝ) ^ n)
      atTop (𝓝 (volume B.carrier).toReal) := by
  simpa [setIntegral_const, Measure.real_def] using
    tendsto_sampleSum B (f := fun _ => 1) continuous_const

def scale {n : ℕ} (B : Body n) (k : ℕ) : ℕ := k * count B k

def average {n : ℕ} (B : Body n) (k : ℕ) : Vec n :=
  (count B k : ℝ)⁻¹ • ∑ j : Fin (count B k), samplePoint k (exponent B k j)

theorem tendsto_average {n : ℕ} (B : Body n) :
    Tendsto (average B) atTop (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have h := tendsto_sampleSum B (f := fun x => x i) (continuous_apply i)
  have he : (∫ x in B.carrier, x i) = 0 := by
    let pr : Vec n →L[ℝ] ℝ := ContinuousLinearMap.proj i
    change (∫ x in B.carrier, pr x) = 0
    calc
      _ = pr (∫ x in B.carrier, x) :=
        pr.integral_comp_comm (φ := fun x => x)
          (continuous_id.continuousOn.integrableOn_compact B.compact)
      _ = 0 := by rw [B.firstMoment, map_zero]
  rw [he] at h
  have hratio := h.div (tendsto_count B) B.positive.ne'
  rw [zero_div] at hratio
  refine hratio.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  have hkn : (k : ℝ) ≠ 0 := by positivity
  simp only [Pi.div_apply, average, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  rw [div_div_div_cancel_right₀ (pow_ne_zero n hkn) _ _, div_eq_inv_mul]

theorem radialExclusion {n : ℕ} (B : Body n) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k in atTop, ∀ (z : Lat n) (t : ℝ), z ≠ 0 → 1 + δ ≤ t →
      average B k + t • latticeCast n z ∉ B.carrier := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 B.origin
  filter_upwards [(tendsto_average B).eventually
    (Metric.ball_mem_nhds 0 (mul_pos hδ hρ))] with k hk
  rw [dist_zero_right] at hk
  intro z t hz ht hyp
  have ht1 : 1 < t := by linarith
  have hsub : 0 < t - 1 := sub_pos.mpr ht1
  let q := (-(t - 1)⁻¹) • average B k
  have hq : q ∈ interior B.carrier := hball (by
    rw [Metric.mem_ball, dist_zero_right, show q = _ from rfl, norm_smul, norm_neg,
      Real.norm_of_nonneg (inv_nonneg.mpr hsub.le), ← div_eq_inv_mul, div_lt_iff₀ hsub]
    exact hk.trans_le (by
      rw [mul_comm δ]
      exact mul_le_mul_of_nonneg_left (show δ ≤ t - 1 by linarith) hρ.le))
  have H := B.convex.combo_interior_self_mem_interior hq hyp
    (sub_pos.mpr (inv_lt_one_of_one_lt₀ ht1)) (inv_nonneg.mpr (by linarith : 0 ≤ t))
    (sub_add_cancel 1 t⁻¹)
  have he :
      (1 - t⁻¹) • q + t⁻¹ • (average B k + t • latticeCast n z) = latticeCast n z := by
    funext i
    simp only [q, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  exact hz (B.uniqueLat z (he ▸ H))

end EhrhartR1

namespace EhrhartR1

open scoped BigOperators
open Module

section Terminal

variable {F : Type*} [Field F]

def insertZero (m : ℕ) : (Fin m → F) →ₗ[F] (Fin (m + 1) → F) where
  toFun := @Fin.cons m (fun _ => F) 0
  map_add' x y := by funext i; exact Fin.cases (by simp) (fun j => by simp) i
  map_smul' r x := by funext i; exact Fin.cases (by simp) (fun j => by simp) i

def firstCoord {m : ℕ} (W : Submodule F (Fin (m + 1) → F)) : W →ₗ[F] F :=
  (LinearMap.proj 0).comp W.subtype

def tailKernelEquiv {m : ℕ} (W : Submodule F (Fin (m + 1) → F)) :
    W.comap (insertZero m) ≃ₗ[F] (firstCoord W).ker := by
  let f : W.comap (insertZero m) →ₗ[F] (firstCoord W).ker :=
    { toFun := fun x => ⟨⟨insertZero m x.val, x.prop⟩, by
        change (@Fin.cons m (fun _ => F) 0 x.val) 0 = 0
        simp⟩
      map_add' := fun x y => Subtype.ext (Subtype.ext ((insertZero m).map_add x.val y.val))
      map_smul' := fun a x => Subtype.ext (Subtype.ext ((insertZero m).map_smul a x.val)) }
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · intro x y e
    apply Subtype.ext
    funext i
    have he := congrArg (fun z : (firstCoord W).ker => z.val.val i.succ) e
    change Fin.cons (α := fun _ => F) 0 x.val i.succ =
      Fin.cons (α := fun _ => F) 0 y.val i.succ at he
    simpa only [Fin.cons_succ] using he
  · intro y
    let g : Fin m → F := fun i => y.val.val i.succ
    have h : insertZero m g = y.val.val := by
      funext i
      refine Fin.cases ?_ (fun _ => rfl) i
      have h0 : y.val.val 0 = 0 := LinearMap.mem_ker.mp y.prop
      exact h0.symm
    have hg : g ∈ W.comap (insertZero m) := by
      change insertZero m g ∈ W
      rw [h]
      exact y.val.prop
    exact ⟨⟨g, hg⟩, Subtype.ext (Subtype.ext h)⟩

theorem cutoff_sum (M d : ℕ) (hd : d ≤ M) :
    (∑ r ∈ Finset.range M, if r + 1 ≤ d then 1 else 0) = d := by
  classical
  have hfilter : (Finset.range M).filter (fun r => r + 1 ≤ d) = Finset.range d := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [← Finset.sum_filter, hfilter]
  simp

/-- Terminal rows adapted to a decreasing chain of subspaces. Only the total
    depth is needed, so there is no need to separately prove they form a basis. -/
theorem exists_terminal (N M : ℕ) (W : ℕ → Submodule F (Fin N → F))
    (hW : Antitone W) (h0 : W 0 = ⊤) :
    ∃ (c : Fin N → Fin N → F) (d : Fin N → ℕ),
      (∀ i, c i ∈ W (d i)) ∧ (∀ i, c i i = 1) ∧
      (∀ i j, j < i → c i j = 0) ∧
      (∑ r ∈ Finset.range M, finrank F (W (r + 1))) ≤ ∑ i, d i := by
  classical
  induction N with
  | zero =>
    refine ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, ?_⟩
    have hbot (r : ℕ) : W r = ⊥ := by
      ext x
      have hx : x = 0 := funext fun i => i.elim0
      rw [hx]
      exact ⟨fun _ => Submodule.zero_mem _, fun _ => Submodule.zero_mem _⟩
    simp [hbot]
  | succ m ih =>
    let T : ℕ → Submodule F (Fin m → F) := fun r => (W r).comap (insertZero m)
    have hT : Antitone T := fun _ _ h => Submodule.comap_mono (hW h)
    have hT0 : T 0 = ⊤ := by simp [T, h0]
    obtain ⟨c, d, hc, hd, hz, hsum⟩ := ih T hT hT0
    let P : ℕ → Prop := fun r => ∃ x ∈ W r, x 0 ≠ 0
    have hP0 : P 0 := ⟨fun _ => 1, by simp [h0], one_ne_zero⟩
    let l := Nat.findGreatest P M
    have hlM : l ≤ M := Nat.findGreatest_le _
    obtain ⟨v, hv, hv0⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le M) hP0
    let w := (v 0)⁻¹ • v
    have hw : w ∈ W l := (W l).smul_mem _ hv
    have hw0 : w 0 = 1 := by simp [w, hv0]
    refine ⟨Fin.cons w (fun i => insertZero m (c i)), Fin.cons l d, ?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [Fin.cons_zero] using hw
      · simpa only [Fin.cons_succ] using
          (show insertZero m (c j) ∈ W (d j) from hc j)
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [Fin.cons_zero] using hw0
      · simpa [insertZero] using hd j
    · intro i j hij
      refine Fin.cases (fun h => (Fin.not_lt_zero j h).elim) (fun i' h => ?_) i hij
      refine Fin.cases (fun _ => by simp [insertZero]) (fun j' h' => ?_) j h
      simpa [insertZero] using hz i' j' ((Fin.succ_lt_succ_iff).mp h')
    · rw [Fin.sum_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
      have hr (r : ℕ) (hrM : r < M) :
          finrank F (W (r + 1)) ≤ finrank F (T (r + 1)) + (if r + 1 ≤ l then 1 else 0) := by
        let L := firstCoord (W (r + 1))
        have he := L.finrank_range_add_finrank_ker
        rw [← (tailKernelEquiv (W (r + 1))).finrank_eq] at he
        change finrank F L.range + finrank F (T (r + 1)) = _ at he
        have hb : finrank F L.range ≤ if r + 1 ≤ l then 1 else 0 := by
          split_ifs with hrl
          · simpa using (Submodule.finrank_le L.range)
          · have hL : L = 0 := by
              ext x
              change x.val 0 = 0
              by_contra hne
              exact hrl (Nat.le_findGreatest (P := P) (by omega) ⟨x.val, x.prop, hne⟩)
            rw [hL, LinearMap.range_zero, finrank_bot]
        omega
      calc
        _ ≤ ∑ r ∈ Finset.range M,
            (finrank F (T (r + 1)) + (if r + 1 ≤ l then 1 else 0)) :=
          Finset.sum_le_sum (fun r hrM => hr r (Finset.mem_range.mp hrM))
        _ = (∑ r ∈ Finset.range M, finrank F (T (r + 1))) + l := by
          rw [Finset.sum_add_distrib, cutoff_sum M l hlM]
        _ ≤ l + ∑ i, d i := by omega

end Terminal

end EhrhartR1

namespace EhrhartR1

open Set Module
open scoped BigOperators

abbrev Torus (n p : ℕ) := Fin n → ZMod p
abbrev TorusRing (n p : ℕ) := AddMonoidAlgebra (ZMod p) (Torus n p)

def reduceLat (n p : ℕ) : (Fin n → ℤ) →+ Torus n p where
  toFun a i := a i
  map_zero' := by ext i; simp
  map_add' a b := by ext i; simp

theorem prod_single_addMonoidAlgebra {G R ι : Type*} [AddCommMonoid G] [CommSemiring R]
    (s : Finset ι) (g : ι → G) (c : ι → R) :
    (∏ i ∈ s, AddMonoidAlgebra.single (g i) (c i)) =
      AddMonoidAlgebra.single (∑ i ∈ s, g i) (∏ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddMonoidAlgebra.one_def]
  | @insert i s hi ih => simp [hi, ih, AddMonoidAlgebra.single_mul_single]

section Torus

open MvPolynomial

variable {n p : ℕ}

def unitCoordinate (i : Fin n) : TorusRing n p :=
  AddMonoidAlgebra.single (Pi.single i 1) 1 - 1

def evaluateTorus (n p : ℕ) : MvPolynomial (Fin n) (ZMod p) →ₐ[ZMod p] TorusRing n p :=
  aeval unitCoordinate

def torusIdeal (n p : ℕ) : Ideal (TorusRing n p) :=
  (idealOfVars (Fin n) (ZMod p)).map (evaluateTorus n p).toRingHom

theorem unitCoordinate_pow [Fact p.Prime] (i : Fin n) :
    (unitCoordinate (p := p) i) ^ p = 0 := by
  let : CharP (TorusRing n p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (TorusRing n p)).injective p
  have hp : p • (Pi.single i 1 : Torus n p) = 0 := by
    ext j
    simp [nsmul_eq_mul]
  rw [unitCoordinate, sub_pow_char, AddMonoidAlgebra.single_pow, hp, one_pow, one_pow,
    ← AddMonoidAlgebra.one_def, sub_self]

theorem torusIdeal_nilpotent [Fact p.Prime] :
    (torusIdeal n p) ^ (n * (p - 1) + 1) = ⊥ := by
  rw [torusIdeal, ← Ideal.map_pow, pow_idealOfVars_eq_span, Ideal.map_span,
    eq_bot_iff, Ideal.span_le]
  rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
  change a.degree = n * (p - 1) + 1 at ha
  have hlarge : ∃ i, p ≤ a i := by
    by_contra! hh
    have hsum : (∑ i : Fin n, a i) ≤ n * (p - 1) :=
      (Finset.sum_le_sum (fun i _ => Nat.le_pred_of_lt (hh i))).trans_eq (by simp)
    rw [Finsupp.degree_eq_sum] at ha
    omega
  obtain ⟨i, hi⟩ := hlarge
  have hpos : 0 < p := (Fact.out : Nat.Prime p).pos
  have him : i ∈ a.support := Finsupp.mem_support_iff.mpr (by omega)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hi
  have hpow : (unitCoordinate (p := p) i) ^ (a i) = 0 := by
    rw [hd, pow_add, unitCoordinate_pow, zero_mul]
  change _ ∈ (⊥ : Ideal (TorusRing n p))
  rw [Ideal.mem_bot]
  change aeval unitCoordinate (monomial a (1 : ZMod p)) = 0
  rw [aeval_monomial, Finsupp.prod, Finset.prod_eq_zero him hpow, mul_zero]

def polynomialLift (x : Torus n p) : MvPolynomial (Fin n) (ZMod p) :=
  ∏ i, (X i + 1) ^ (x i).val

theorem eval_polynomialLift [Fact p.Prime] (x : Torus n p) :
    evaluateTorus n p (polynomialLift x) = AddMonoidAlgebra.single x 1 := by
  have hsum : ∑ i : Fin n, (x i).val • (Pi.single i 1 : Torus n p) = x := by
    ext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp [nsmul_eq_mul]
    · intro i _ hij
      simp [Pi.single_eq_of_ne (Ne.symm hij)]
    · simp
  rw [polynomialLift, map_prod]
  simp only [map_pow, map_add, map_one, evaluateTorus, aeval_X, unitCoordinate, sub_add_cancel,
    AddMonoidAlgebra.single_pow, one_pow]
  rw [prod_single_addMonoidAlgebra, hsum, Finset.prod_const_one]

def linearRows {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {N : ℕ} (f : Fin N → V) : (Fin N → F) →ₗ[F] V :=
  ∑ i : Fin N, (LinearMap.proj i).smulRight (f i)

theorem linearRows_apply {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {N : ℕ} (f : Fin N → V) (c : Fin N → F) :
    linearRows f c = ∑ i, c i • f i := by
  simp [linearRows, LinearMap.sum_apply]

variable [Fact p.Prime]

def torusRows {N : ℕ} (a : Fin N → Torus n p) : (Fin N → ZMod p) →ₗ[ZMod p] TorusRing n p :=
  linearRows (fun i => AddMonoidAlgebra.single (a i) 1)

def polynomialRows {N : ℕ} (a : Fin N → Torus n p) :
    (Fin N → ZMod p) →ₗ[ZMod p] MvPolynomial (Fin n) (ZMod p) :=
  linearRows (fun i => polynomialLift (a i))

theorem eval_polynomialRows {N : ℕ} (a : Fin N → Torus n p) (c : Fin N → ZMod p) :
    evaluateTorus n p (polynomialRows a c) = torusRows a c := by
  simp only [polynomialRows, torusRows, linearRows_apply, map_sum, map_smul,
    eval_polynomialLift]

def level {N : ℕ} (a : Fin N → Torus n p) (r : ℕ) : Submodule (ZMod p) (Fin N → ZMod p) :=
  ((torusIdeal n p ^ r).restrictScalars (ZMod p)).comap (torusRows a)

theorem level_antitone {N : ℕ} (a : Fin N → Torus n p) : Antitone (level a) :=
  fun _ _ h => Submodule.comap_mono (Submodule.restrictScalars_mono _ (Ideal.pow_le_pow_right h))

theorem level_zero {N : ℕ} (a : Fin N → Torus n p) : level a 0 = ⊤ := by
  simp [level]

abbrev Jet (n r : ℕ) := Σ j : Fin r, Sym (Fin n) j.val

def jetPower {r : ℕ} (i : Jet n r) : Fin n →₀ ℕ := (i.2.val).toFinsupp

theorem jetPower_covers {r : ℕ} (d : Fin n →₀ ℕ) (hd : d.degree < r) :
    ∃ i : Jet n r, jetPower i = d := by
  refine ⟨⟨⟨d.degree, hd⟩, ⟨d.toMultiset, by simp [Finsupp.degree_apply, Finsupp.sum]⟩⟩, ?_⟩
  exact Finsupp.toMultiset_toFinsupp d

theorem jetCard (n r : ℕ) : Fintype.card (Jet n (r + 1)) = (n + r).choose n := by
  simp only [Jet, Fintype.card_sigma, Sym.card_sym_eq_multichoose, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range, Nat.sum_range_multichoose, add_comm]

def jetMap {N : ℕ} (a : Fin N → Torus n p) (r : ℕ) :
    (Fin N → ZMod p) →ₗ[ZMod p] (Jet n r → ZMod p) :=
  LinearMap.pi (fun i => (lcoeff (ZMod p) (jetPower i)).comp (polynomialRows a))

theorem ker_jetMap_le {N : ℕ} (a : Fin N → Torus n p) (r : ℕ) :
    (jetMap a r).ker ≤ level a r := by
  intro c hc
  have hpol : polynomialRows a c ∈ idealOfVars (Fin n) (ZMod p) ^ r := by
    apply (mem_pow_idealOfVars_iff' _ _).mpr
    intro d hd
    obtain ⟨i, hi⟩ := jetPower_covers d hd
    have hz := congrFun (LinearMap.mem_ker.mp hc) i
    change (polynomialRows a c).coeff (jetPower i) = 0 at hz
    rwa [hi] at hz
  change torusRows a c ∈ torusIdeal n p ^ r
  rw [← eval_polynomialRows, torusIdeal, ← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ hpol

theorem le_dim_add_jets {N : ℕ} (a : Fin N → Torus n p) (r : ℕ) :
    N ≤ finrank (ZMod p) (level a (r + 1)) + (n + r).choose n := by
  let j := jetMap a (r + 1)
  have hdim := j.finrank_range_add_finrank_ker
  have hr := Submodule.finrank_le j.range
  change finrank (ZMod p) j.range ≤ finrank (ZMod p) (Jet n (r + 1) → ZMod p) at hr
  rw [Module.finrank_fintype_fun_eq_card, jetCard] at hr
  have hk : finrank (ZMod p) j.ker ≤ finrank (ZMod p) (level a (r + 1)) :=
    Submodule.finrank_mono (ker_jetMap_le a (r + 1))
  simp at hdim
  omega

theorem sum_jet_bound {N : ℕ} (a : Fin N → Torus n p) (M : ℕ) :
    M * N ≤ (∑ r ∈ Finset.range M, finrank (ZMod p) (level a (r + 1))) +
      (n + M).choose (n + 1) := by
  have hj : (∑ r ∈ Finset.range M, (n + r).choose n) = (n + M).choose (n + 1) := by
    cases M with
    | zero => rw [Finset.range_zero, Finset.sum_empty, add_zero,
        Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)]
    | succ m =>
      rw [show n + m.succ = m + n + 1 by omega]
      exact (Finset.sum_congr rfl (fun i _ => by rw [add_comm n i])).trans
        (Nat.sum_range_add_choose m n)
  calc
    M * N = ∑ _ ∈ Finset.range M, N := by simp
    _ ≤ ∑ r ∈ Finset.range M, (finrank (ZMod p) (level a (r + 1)) + (n + r).choose n) :=
      Finset.sum_le_sum (fun r _ => le_dim_add_jets a r)
    _ = _ := by rw [Finset.sum_add_distrib, hj]

end Torus

end EhrhartR1

namespace EhrhartR1

open Module
open scoped BigOperators

def lexAdd (n : ℕ) : Lat n →+ Lex (Lat n) :=
  { toFun := toLex, map_zero' := rfl, map_add' := fun _ _ => rfl }

theorem sum_choices_ne {n N : ℕ} {a : Fin N → Lat n}
    (ha : StrictMono (fun i => toLex (a i))) {f : Fin N → Fin N}
    (hle : ∀ i, i ≤ f i) (hf : f ≠ id) :
    (∑ i, a (f i)) ≠ ∑ i, a i := by
  have hlt : ∃ i, i < f i := by
    by_contra! H
    exact hf (funext fun i => (H i).antisymm (hle i))
  obtain ⟨j, hj⟩ := hlt
  have hh : (∑ i, lexAdd n (a i)) < ∑ i, lexAdd n (a (f i)) :=
    Finset.sum_lt_sum (fun i _ => ha.monotone (hle i)) ⟨j, Finset.mem_univ _, ha hj⟩
  rw [← map_sum, ← map_sum] at hh
  intro h
  rw [h] at hh
  exact (lt_irrefl _ hh)

theorem protected_product {n p N : ℕ} [Fact p.Prime]
    (a : Fin N → Lat n) (ha : StrictMono (fun i => toLex (a i)))
    (c : Fin N → Fin N → ZMod p) (hc : ∀ i, c i i = 1)
    (hz : ∀ i j, j < i → c i j = 0)
    (hwrap : ∀ f : Fin N → Fin N, reduceLat n p (∑ i, a (f i)) = reduceLat n p (∑ i, a i) →
      (∑ i, a (f i)) = ∑ i, a i) :
    (∏ i, torusRows (reduceLat n p ∘ a) (c i)) ≠ 0 := by
  classical
  let E := reduceLat n p
  let base := E (∑ i, a i)
  have hcoeff : (∏ i, torusRows (E ∘ a) (c i)).coeff base = 1 := by
    simp only [torusRows, linearRows_apply, Function.comp_apply, AddMonoidAlgebra.smul_single',
      mul_one]
    rw [Fintype.prod_sum]
    simp_rw [prod_single_addMonoidAlgebra, ← map_sum]
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single id]
    · simp [base, hc]
    · intro f _ hf
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with h
      · by_cases hbad : ∃ i, f i < i
        · obtain ⟨i, hi⟩ := hbad
          exact Finset.prod_eq_zero (Finset.mem_univ _) (hz _ _ hi)
        · push Not at hbad
          exact (sum_choices_ne ha hbad hf (hwrap f h)).elim
      · rfl
    · simp
  intro h
  change (∏ i, torusRows (E ∘ a) (c i)) = 0 at h
  rw [h] at hcoeff
  exact zero_ne_one hcoeff

theorem finite_obstruction {n p N : ℕ} [Fact p.Prime]
    (a : Fin N → Lat n) (ha : StrictMono (fun i => toLex (a i))) (M : ℕ)
    (hwrap : ∀ f : Fin N → Fin N, reduceLat n p (∑ i, a (f i)) = reduceLat n p (∑ i, a i) →
      (∑ i, a (f i)) = ∑ i, a i) :
    M * N ≤ (n + M).choose (n + 1) + n * (p - 1) := by
  let b := reduceLat n p ∘ a
  obtain ⟨c, d, hlevel, hone, htri, hdim⟩ :=
    exists_terminal N M (level b) (level_antitone b) (level_zero b)
  have hmem : (∏ i, torusRows b (c i)) ∈ (torusIdeal n p) ^ (∑ i, d i) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Ideal.prod_mem_prod (fun i _ => hlevel i)
  have hdepth : (∑ i, d i) ≤ n * (p - 1) := by
    by_contra! hbad
    have he : (∏ i, torusRows b (c i)) ∈ (⊥ : Ideal (TorusRing n p)) := by
      rw [← torusIdeal_nilpotent]
      exact (Ideal.pow_le_pow_right hbad) hmem
    exact protected_product a ha c hone htri hwrap (Ideal.mem_bot.mp he)
  have hb := sum_jet_bound b M
  omega

theorem wrap_difference {n p : ℕ} {a b : Lat n} (h : reduceLat n p a = reduceLat n p b) :
    ∃ z : Lat n, a - b = p • z := by
  have hz : reduceLat n p (a - b) = 0 := by rw [map_sub, h, sub_self]
  have hdiv (i : Fin n) : (p : ℤ) ∣ (a - b) i :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun hz i)
  choose z hze using hdiv
  refine ⟨z, funext fun i => ?_⟩
  simpa [nsmul_eq_mul] using hze i

theorem geometric_noWrap {n k p : ℕ} (B : Body n) (hk : 0 < k) {δ : ℝ}
    (hrad : ∀ (z : Lat n) (t : ℝ), z ≠ 0 → 1 + δ ≤ t →
      average B k + t • latticeCast n z ∉ B.carrier)
    (hplarge : 1 + δ ≤ (p : ℝ) / (scale B k : ℝ))
    (f : Fin (count B k) → Fin (count B k))
    (h : reduceLat n p (∑ i, exponent B k (f i)) = reduceLat n p (∑ i, exponent B k i)) :
    (∑ i, exponent B k (f i)) = ∑ i, exponent B k i := by
  obtain ⟨z, hz⟩ := wrap_difference h
  by_contra hne
  have hz0 : z ≠ 0 := by
    intro he
    simp [he, sub_eq_zero] at hz
    exact hne hz
  have hf (g : Fin (count B k) → Fin (count B k)) :
      (count B k : ℝ)⁻¹ • (∑ i, samplePoint k (exponent B k (g i))) =
        (scale B k : ℝ)⁻¹ • latticeCast n (∑ i, exponent B k (g i)) := by
    simp only [samplePoint, ← Finset.smul_sum, ← map_sum, smul_smul, scale, Nat.cast_mul,
      mul_inv_rev]
  have hsum : (∑ i, exponent B k (f i)) = (∑ i, exponent B k i) + p • z := by
    rw [add_comm]
    exact sub_eq_iff_eq_add.mp hz
  have havg :
      (count B k : ℝ)⁻¹ • (∑ i, samplePoint k (exponent B k (f i))) =
        average B k + ((p : ℝ) / (scale B k : ℝ)) • latticeCast n z := by
    rw [hf, show average B k =
        (count B k : ℝ)⁻¹ • (∑ i, samplePoint k (exponent B k (id i))) from rfl,
      hf id, hsum, map_add, smul_add, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      div_eq_inv_mul]
    rfl
  have hN : (count B k : ℝ) ≠ 0 := by exact_mod_cast (count_pos B hk).ne'
  have hmem : (count B k : ℝ)⁻¹ • (∑ i, samplePoint k (exponent B k (f i))) ∈ B.carrier := by
    rw [Finset.smul_sum]
    apply B.convex.sum_mem (fun _ _ => by positivity)
    · simp [hN]
    · exact fun i _ => interior_subset (exponent_mem B k (f i))
  exact hrad z _ hz0 hplarge (havg ▸ hmem)

end EhrhartR1

namespace EhrhartR1

open MeasureTheory Filter
open scoped BigOperators Topology

theorem tendsto_affine_div (a b : ℝ) :
    Tendsto (fun k : ℕ => (a * (k : ℝ) + b) / (k : ℝ)) atTop (𝓝 a) := by
  have hInv := tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop)
  have h : Tendsto (fun k : ℕ => a + b * (k : ℝ)⁻¹) atTop (𝓝 (a + b * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul hInv)
  rw [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  have hkn : (k : ℝ) ≠ 0 := by positivity
  field_simp

theorem tendsto_ascFactorial (a b m : ℕ) :
    Tendsto (fun k : ℕ => ((a * k + b).ascFactorial m : ℝ) / (k : ℝ) ^ m)
      atTop (𝓝 ((a : ℝ) ^ m)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := (tendsto_affine_div (a : ℝ) ((b : ℝ) + m)).mul ih
    rw [← pow_succ'] at h
    refine h.congr' (Eventually.of_forall fun k => ?_)
    simp only [Nat.ascFactorial_succ, Nat.cast_mul, Nat.cast_add, pow_succ']
    rw [div_mul_div_comm, add_assoc]

def sharpBound (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ n / (n.factorial : ℝ)

theorem tendsto_choose (n : ℕ) :
    Tendsto (fun k : ℕ => ((n + (n + 1) * k).choose (n + 1) : ℝ) / (k : ℝ) ^ (n + 1))
      atTop (𝓝 (sharpBound n)) := by
  have h := (tendsto_ascFactorial (n + 1) 0 (n + 1)).div_const ((n + 1).factorial : ℝ)
  have hconstant : ((n + 1 : ℕ) : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ) = sharpBound n := by
    simp only [sharpBound, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ']
    have h₁ : (n : ℝ) + 1 ≠ 0 := by positivity
    have h₂ : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  rw [hconstant] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  let M := (n + 1) * k
  have hpos : 0 < M := Nat.mul_pos (Nat.succ_pos _) hk
  have hM1 : M - 1 + 1 = M := by omega
  have hM2 : M - 1 + (n + 1) = n + M := by omega
  have hf := Nat.ascFactorial_eq_factorial_mul_choose (M - 1) (n + 1)
  rw [hM1, hM2] at hf
  have hf' : (M.ascFactorial (n + 1) : ℝ) =
      ((n + 1).factorial : ℝ) * ((n + M).choose (n + 1) : ℝ) := by exact_mod_cast hf
  change (M.ascFactorial (n + 1) : ℝ) / (k : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ) =
    ((n + M).choose (n + 1) : ℝ) / (k : ℝ) ^ (n + 1)
  rw [hf', div_div, mul_comm ((k : ℝ) ^ (n + 1))]
  have hn : (k : ℝ) ^ (n + 1) ≠ 0 := by positivity
  have hfac : ((n + 1).factorial : ℝ) ≠ 0 := by positivity
  field_simp

theorem tendsto_scale {n : ℕ} (B : Body n) :
    Tendsto (fun k : ℕ => (scale B k : ℝ) / (k : ℝ) ^ (n + 1))
      atTop (𝓝 (volume B.carrier).toReal) := by
  refine (tendsto_count B).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  have hkn : (k : ℝ) ≠ 0 := by positivity
  simp only [scale, Nat.cast_mul, pow_succ']
  rw [mul_div_mul_left _ _ hkn]

theorem tendsto_succScale {n : ℕ} (B : Body n) :
    Tendsto (fun k : ℕ => (scale B (k + 1) : ℝ) / (k : ℝ) ^ (n + 1))
      atTop (𝓝 (volume B.carrier).toReal) := by
  have hshift := (tendsto_add_atTop_iff_nat 1).2 (tendsto_scale B)
  have h := hshift.mul ((tendsto_affine_div 1 1).pow (n + 1))
  simp only [one_pow, mul_one, one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  have hk1 : ((k : ℝ) + 1) ^ (n + 1) ≠ 0 := by positivity
  simp only [Nat.cast_add, Nat.cast_one, div_pow]
  rw [div_mul_div_comm, mul_comm (scale B (k + 1) : ℝ), mul_div_mul_left _ _ hk1]

theorem prime_cross {n : ℕ} (B : Body n) {l : ℝ} (hl : 1 ≤ l) (K : ℕ) :
    ∃ k p : ℕ, K ≤ k ∧ p.Prime ∧
      l * (scale B k : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ l * (scale B (k + 1) : ℝ) := by
  classical
  let U := (Finset.range (K + 1)).sup (scale B)
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (⌈l * (U : ℝ)⌉₊ + 1)
  have hpU : l * (U : ℝ) < p :=
    (Nat.le_ceil _).trans_lt (by exact_mod_cast (show ⌈l * (U : ℝ)⌉₊ < p by omega))
  have hsmall (i : ℕ) (hi : i ≤ K) : l * (scale B i : ℝ) < p := by
    have hiU : scale B i ≤ U := Finset.le_sup (Finset.mem_range.mpr (by omega))
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hiU) (by positivity)).trans_lt hpU
  have hP : ∃ j : ℕ, (p : ℝ) ≤ l * (scale B j : ℝ) := by
    refine ⟨p, ?_⟩
    have hscale : p ≤ scale B p := Nat.le_mul_of_pos_right _ (count_pos B hprime.pos)
    exact (Nat.cast_le.mpr hscale).trans (le_mul_of_one_le_left (by positivity) hl)
  let j := Nat.find hP
  have hj : (p : ℝ) ≤ l * (scale B j : ℝ) := Nat.find_spec hP
  have hK : K < j := lt_of_not_ge (fun h => (hsmall j h).not_ge hj)
  let k := j - 1
  have hk : k < j := by omega
  have hj' : j = k + 1 := by omega
  have hklow : l * (scale B k : ℝ) < p := lt_of_not_ge (Nat.find_min hP hk)
  refine ⟨k, p, by omega, hprime, hklow, ?_⟩
  rwa [hj'] at hj

end EhrhartR1

namespace EhrhartR1

open MeasureTheory Filter
open scoped BigOperators Topology

theorem body_volume_le {n : ℕ} (hn : 0 < n) (B : Body n) :
    (volume B.carrier).toReal ≤ sharpBound n := by
  by_contra! hw
  let V := (volume B.carrier).toReal
  have hv : 0 < V := B.positive
  have hn' : 0 < (n : ℝ) := by positivity
  let δ := (V - sharpBound n) / (2 * ((n : ℝ) * V))
  have hw' : sharpBound n < V := hw
  have hδ : 0 < δ := div_pos (sub_pos.mpr hw') (by positivity)
  have hl : 1 ≤ 1 + δ := by linarith
  have hgap : sharpBound n + ((n : ℝ) * (1 + δ)) * V < ((n : ℝ) + 1) * V := by
    have he : δ * (2 * ((n : ℝ) * V)) = V - sharpBound n :=
      div_mul_cancel₀ _ (by positivity)
    nlinarith only [he, hw']
  have hright := (tendsto_choose n).add
    ((tendsto_succScale B).const_mul ((n : ℝ) * (1 + δ)))
  have hleft := (tendsto_scale B).const_mul ((n : ℝ) + 1)
  have evt := hright.eventually_lt hleft hgap
  have hevt := (eventually_ge_atTop (1 : ℕ)).and ((radialExclusion B hδ).and evt)
  obtain ⟨K, hK⟩ := eventually_atTop.mp hevt
  obtain ⟨k, p, hKk, hp, hlow, hhigh⟩ := prime_cross B hl K
  obtain ⟨hk1, hrad, hineq⟩ := hK k hKk
  have hk : 0 < k := by omega
  have hkn : 0 < (k : ℝ) := by positivity
  have hpLarge : 1 + δ ≤ (p : ℝ) / (scale B k : ℝ) :=
    (le_div_iff₀ (by exact_mod_cast Nat.mul_pos hk (count_pos B hk))).mpr hlow.le
  let : Fact p.Prime := ⟨hp⟩
  let M := (n + 1) * k
  have hnat := finite_obstruction (exponent B k) (exponent_strictMono B k) M
    (geometric_noWrap B hk hrad hpLarge)
  have hf : (n + 1) * scale B k ≤ (n + M).choose (n + 1) + n * p := by
    rw [scale, ← mul_assoc]
    exact hnat.trans (Nat.add_le_add_left (Nat.mul_le_mul_left n (Nat.sub_le p 1)) _)
  have hfR : ((n : ℝ) + 1) * (scale B k : ℝ) ≤
      ((n + M).choose (n + 1) : ℝ) + (n : ℝ) * (p : ℝ) := by exact_mod_cast hf
  have hterm : (n : ℝ) * (p : ℝ) ≤ ((n : ℝ) * (1 + δ)) * (scale B (k + 1) : ℝ) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hhigh hn'.le
  have hfR' := hfR.trans (add_le_add (le_refl ((n + M).choose (n + 1) : ℝ)) hterm)
  have hfdiv := div_le_div_of_nonneg_right hfR' (pow_nonneg hkn.le (n + 1))
  rw [add_div, mul_div_assoc, mul_div_assoc] at hfdiv
  exact (not_lt_of_ge hfdiv) hineq

end EhrhartR1

theorem OMA.solution : OMA.R_wp_ehrhart_s_volume_conjecture_R1.H2 := by
  exact EhrhartR1.h2_of_sharpPi (fun hn B => EhrhartR1.body_volume_le hn B)
