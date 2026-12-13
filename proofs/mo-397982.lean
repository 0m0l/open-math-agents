import OMAStatements.S_mo_397982

namespace OMA.S_mo_397982

open Filter Set Function BoundedContinuousFunction
open scoped Topology BigOperators

section CompactificationFacts

variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]

local instance : CompleteSpace (Slow G) := slowComplete G

omit [DiscreteTopology G] in
private theorem continuous_eval (f : Slow G) : Continuous (fun x : Bar G => x f) :=
  (WeakDual.eval_continuous f).comp continuous_subtype_val

private theorem continuous_onBar (s : G) : Continuous (onBar G s) := by
  apply Continuous.subtype_mk
  exact WeakDual.continuous_of_continuous_eval fun f => continuous_eval (leftPull G s f)

private theorem onBar_point (s t : G) : onBar G s (point G t) = point G (s * t) := by
  apply WeakDual.CharacterSpace.ext
  intro f
  rfl

private theorem onBar_inv (s : G) (x : Bar G) : onBar G s⁻¹ (onBar G s x) = x := by
  apply WeakDual.CharacterSpace.ext
  intro f
  change x (leftPull G s (leftPull G s⁻¹ f)) = x f
  congr 1
  apply Subtype.ext
  ext t
  change (f : Bounded G) (s⁻¹ * (s * t)) = (f : Bounded G) t
  simp

omit [DiscreteTopology G] in
private theorem vanishing_slow (f : Bounded G) (hf : Tendsto f cofinite (𝓝 0)) :
    f ∈ Slow G := by
  intro t
  simpa only [zero_sub, neg_zero, sub_zero, Function.comp_def, Equiv.coe_mulRight] using
    hf.sub (hf.comp (Equiv.mulRight t).injective.tendsto_cofinite)

private noncomputable def atom (t : G) : Slow G := by
  classical
  let f : Bounded G :=
    ⟨⟨fun u => if u = t then 1 else 0, continuous_of_discreteTopology⟩, ⟨1, by
      intro u v
      change dist (if u = t then (1 : ℂ) else 0) (if v = t then (1 : ℂ) else 0) ≤ 1
      by_cases hu : u = t <;> by_cases hv : v = t <;> simp [hu, hv, dist_eq_norm]⟩⟩
  have hf : Tendsto f cofinite (𝓝 0) := Tendsto.congr' (f₁ := fun _ : G => (0 : ℂ))
    (by filter_upwards [eventually_cofinite_ne t] with u hu
        change (0 : ℂ) = if u = t then 1 else 0
        simp [hu]) tendsto_const_nhds
  exact ⟨f, vanishing_slow f hf⟩

private theorem atom_apply (t u : G) [Decidable (u = t)] :
    (atom t : Bounded G) u = if u = t then 1 else 0 := by
  by_cases h : u = t <;> simp [atom, h]

private theorem atom_vanishes (t : G) :
    Tendsto (fun u => (atom t : Bounded G) u) cofinite (𝓝 0) := by
  classical
  apply Tendsto.congr' (f₁ := fun _ : G => (0 : ℂ)) _ tendsto_const_nhds
  filter_upwards [eventually_cofinite_ne t] with u hu
  simp [atom_apply, hu]

private theorem atom_detect (t : G) (x : Bar G) : x (atom t) ≠ 0 ↔ x = point G t := by
  classical
  constructor
  · intro hx
    have hmul (f : Slow G) : atom t * f = (f : Bounded G) t • atom t := by
      apply Subtype.ext
      ext u
      by_cases hu : u = t <;> simp [atom_apply, hu, mul_comm]
    apply WeakDual.CharacterSpace.ext
    intro f
    change x f = (f : Bounded G) t
    apply mul_left_cancel₀ hx
    rw [← map_mul, hmul, map_smul, smul_eq_mul, mul_comm]
  · rintro rfl
    change (atom t : Bounded G) t ≠ 0
    simp [atom_apply]

private theorem point_injective : Injective (point G) := by
  classical
  intro t u h
  have ht : point G t (atom t) ≠ 0 := (atom_detect t _).2 rfl
  rw [h] at ht
  change (atom t : Bounded G) u ≠ 0 at ht
  by_contra hne
  simp [atom_apply, Ne.symm hne] at ht

private theorem open_point (t : G) : IsOpen ({point G t} : Set (Bar G)) := by
  have h : {point G t} = {x : Bar G | x (atom t) ≠ 0} := by
    ext x
    exact (atom_detect t x).symm
  rw [h]
  exact (isClosed_eq (continuous_eval (atom t)) continuous_const).isOpen_compl

omit [DiscreteTopology G] in
private theorem boundary_closed : IsClosed (boundarySet G) := by
  change IsClosed {x : Bar G | ∀ f : Slow G, _ → x f = 0}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun f => isClosed_iInter fun _ =>
    isClosed_eq (continuous_eval f) continuous_const

private theorem boundary_compl : (boundarySet G)ᶜ = range (point G) := by
  classical
  ext x
  constructor
  · intro hx
    by_contra hr
    apply hx
    intro f hf
    have ha (t : G) : x (atom t) = 0 := by
      by_contra h
      exact hr ⟨t, ((atom_detect t x).1 h).symm⟩
    by_contra hfx
    let η := ‖x f‖ / 2
    have hη : 0 < η := half_pos (norm_pos_iff.mpr hfx)
    have hsmall : ∀ᶠ t : G in cofinite, ‖(f : Bounded G) t‖ < η := by
      simpa [dist_zero_right] using Metric.tendsto_nhds.mp hf η hη
    let K : Finset G := (mem_cofinite.mp hsmall).toFinset
    let q : Slow G := ∑ t ∈ K, (f : Bounded G) t • atom t
    have hq (u : G) : (q : Bounded G) u = if u ∈ K then (f : Bounded G) u else 0 := by
      have hsum : (q : Bounded G) u = ∑ t ∈ K, (f : Bounded G) t * (atom t : Bounded G) u := by
        change (fun a : Slow G => (a : Bounded G) u) (∑ t ∈ K, _) = _
        exact map_sum (WeakDual.CharacterSpace.toAlgHom (point G u)) _ _
      rw [hsum]
      simp [atom_apply, mul_ite]
    have hn : ‖f - q‖ ≤ η := by
      change ‖((f - q : Slow G) : Bounded G)‖ ≤ η
      refine (BoundedContinuousFunction.norm_le hη.le).2 fun u => ?_
      change ‖(f : Bounded G) u - (q : Bounded G) u‖ ≤ η
      rw [hq]
      split_ifs with hu
      · simpa using hη.le
      · have hu' : ‖(f : Bounded G) u‖ < η := by
          by_contra hu'
          exact hu ((Set.Finite.mem_toFinset _).2 hu')
        simpa using hu'.le
    have hχ : x q = 0 := by
      simp [q, map_sum, map_smul, ha]
    have hnorm := AlgHom.norm_apply_le_self_mul_norm_one (WeakDual.CharacterSpace.toAlgHom x) (f - q)
    have h1 : ‖(1 : Slow G)‖ = 1 := by
      change ‖(1 : Bounded G)‖ = 1
      exact norm_one
    change ‖x (f - q)‖ ≤ ‖f - q‖ * ‖(1 : Slow G)‖ at hnorm
    rw [map_sub, hχ, sub_zero, h1, mul_one] at hnorm
    exact (not_lt_of_ge (hnorm.trans hn)) (half_lt_self (norm_pos_iff.mpr hfx))
  · rintro ⟨t, rfl⟩ hx
    exact (atom_detect t _).2 rfl (hx (atom t) (atom_vanishes t))

private noncomputable def orbitDirac (x : Bar G) : Prob G := by
  classical
  exact if h : x ∈ range (point G) then dirac h.choose else dirac 1

private theorem orbitDirac_point (t : G) : orbitDirac (point G t) = dirac t := by
  classical
  unfold orbitDirac
  rw [dif_pos (mem_range_self t)]
  congr 1
  apply point_injective
  exact (mem_range_self t).choose_spec

private theorem finite_bad {S : Set (Bar G)} (hS : IsClosed S) (h : S ⊆ range (point G)) :
    S.Finite := by
  refine hS.isCompact.finite (isDiscrete_iff_forall_mem_exists_isOpen.mpr fun x hx => ?_)
  obtain ⟨t, rfl⟩ := h hx
  exact ⟨_, open_point t, inter_eq_left.mpr (singleton_subset_iff.mpr hx)⟩

end CompactificationFacts

section ProbabilityFacts

variable {G : Type*}

private theorem prob_convex : Convex ℝ (probabilitySet G) := by
  intro p hp q hq a b ha hb hab
  change (∀ t, 0 ≤ p t) ∧ HasSum (fun t => p t) 1 at hp
  change (∀ t, 0 ≤ q t) ∧ HasSum (fun t => q t) 1 at hq
  constructor
  · intro t
    change 0 ≤ a * p t + b * q t
    exact add_nonneg (mul_nonneg ha (hp.1 t)) (mul_nonneg hb (hq.1 t))
  · change HasSum (fun t => a * p t + b * q t) 1
    simpa only [mul_one, hab] using (hp.2.mul_left a).add (hq.2.mul_left b)

private theorem prob_norm (p : Prob G) : ‖p.val‖ = 1 := by
  have hp : (∀ t, 0 ≤ (p.val : L1 G) t) ∧ HasSum (fun t => (p.val : L1 G) t) 1 := p.property
  rw [lp.norm_eq_tsum_rpow (by simp : 0 < ENNReal.toReal 1)]
  simp only [ENNReal.toReal_one, Real.rpow_one, div_self one_ne_zero,
    Real.norm_of_nonneg (hp.1 _)]
  exact hp.2.tsum_eq

private theorem dirac_coeff (t u : G) [Decidable (u = t)] :
    (dirac t).val u = if u = t then 1 else 0 := by
  classical
  by_cases h : u = t
  · subst u
    rw [if_pos rfl]
    exact lp.single_apply_self (E := fun _ : G => ℝ) 1 t 1
  · rw [if_neg h]
    exact lp.single_apply_ne (E := fun _ : G => ℝ) 1 t 1 h

private theorem dirac_translate [Group G] (s t : G) :
    onL1 s (dirac t).val = (dirac (s * t)).val := by
  classical
  apply lp.ext
  funext u
  change (dirac t).val (s⁻¹ * u) = (dirac (s * t)).val u
  rw [dirac_coeff, dirac_coeff]
  have h : s⁻¹ * u = t ↔ u = s * t := by
    constructor
    · intro h
      simpa [mul_assoc] using congrArg (s * ·) h
    · rintro rfl
      simp
  simp [h]

private theorem dirac_separation {a b : G} (h : a ≠ b) :
    1 ≤ dist (dirac a) (dirac b) := by
  classical
  change 1 ≤ dist (dirac a).val (dirac b).val
  rw [dist_eq_norm]
  have hn := lp.norm_apply_le_norm (one_ne_zero : (1 : ENNReal) ≠ 0)
    ((dirac a).val - (dirac b).val) a
  change ‖(dirac a).val a - (dirac b).val a‖ ≤ _ at hn
  simpa [dirac_coeff, h] using hn

private theorem dirac_injective : Injective (dirac (G := G)) := by
  intro a b h
  by_contra hab
  have hd := dirac_separation hab
  rw [h, dist_self] at hd
  norm_num at hd

end ProbabilityFacts

section QuotientModel

variable {G : Type*} [Group G] [TopologicalSpace G]

end QuotientModel

/-- Approximate a boundary map by a whole-space map with values in the same convex set. -/
private theorem approximate_extension {X E : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Set X} (hB : IsClosed B)
    {S : Set E} (hS : Convex ℝ S) (p₀ : S) (μ : C(B, S)) {η : ℝ} (hη : 0 < η) :
    ∃ m : C(X, S), ∀ x : B, dist (m x.val).val (μ x).val < η := by
  classical
  let μ₀ : B → E := fun x => (μ x).val
  have hμ : Continuous μ₀ := continuous_subtype_val.comp μ.continuous
  have ho (x : B) : IsOpen (μ₀ ⁻¹' Metric.ball (μ₀ x) η) := Metric.isOpen_ball.preimage hμ
  choose U hUo hU using fun x => isOpen_induced_iff.mp (ho x)
  let V : Option B → Set X := fun i => i.elim Bᶜ U
  have hVo : ∀ i, IsOpen (V i) := by
    intro i
    cases i with
    | none => exact hB.isOpen_compl
    | some x => exact hUo x
  have hV : (univ : Set X) ⊆ ⋃ i, V i := by
    intro x _
    by_cases hx : x ∈ B
    · let z : B := ⟨x, hx⟩
      apply mem_iUnion.mpr
      refine ⟨some z, ?_⟩
      change z ∈ Subtype.val ⁻¹' U z
      rw [hU z]
      exact Metric.mem_ball_self hη
    · exact mem_iUnion.mpr ⟨none, hx⟩
  obtain ⟨P, hP⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ V hVo hV
  let p : Option B → S := fun i => i.elim p₀ μ
  let m : X → E := fun x => ∑ᶠ i, P i x • (p i).val
  have hm (x : X) : m x = ∑ i ∈ P.finsupport x, P i x • (p i).val :=
    (P.sum_finsupport_smul_eq_finsum (x₀ := x) (fun i _ => (p i).val)).symm
  have hmS (x : X) : m x ∈ S := by
    rw [hm]
    exact hS.sum_mem (fun i _ => P.nonneg i x) (P.sum_finsupport (mem_univ x))
      (fun i _ => (p i).property)
  refine ⟨⟨fun x => ⟨m x, hmS x⟩, ?_⟩, ?_⟩
  · exact Continuous.subtype_mk (P.continuous_finsum_smul fun _ _ _ => continuousAt_const) _
  · intro x
    change m x.val ∈ Metric.ball (μ₀ x) η
    rw [hm]
    apply (convex_ball _ _).sum_mem (fun i _ => P.nonneg i x.val)
      (P.sum_finsupport (mem_univ x.val))
    intro i hi
    have hVi : x.val ∈ V i :=
      hP i (subset_closure ((P.mem_finsupport x.val).1 hi))
    cases i with
    | none => exact (hVi x.property).elim
    | some z =>
      have hx : x ∈ Subtype.val ⁻¹' U z := hVi
      rw [hU z] at hx
      exact Metric.mem_ball.mpr (by rw [dist_comm]; exact Metric.mem_ball.mp hx)

section Patching

variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]

local instance : CompleteSpace (Slow G) := slowComplete G

omit [TopologicalSpace G] [DiscreteTopology G] in
private theorem defect_bound (s : G) (p q : Prob G) : ‖onL1 s p.val - q.val‖ ≤ 2 := by
  calc
    _ ≤ ‖onL1 s p.val‖ + ‖q.val‖ := norm_sub_le _ _
    _ = 2 := by rw [(onL1 s).norm_map, prob_norm, prob_norm]; norm_num

private theorem translated_orbitDirac (s : G) {x : Bar G} (hx : x ∈ range (point G)) :
    onL1 s (orbitDirac x).val = (orbitDirac (onBar G s x)).val := by
  obtain ⟨t, rfl⟩ := hx
  rw [onBar_point, orbitDirac_point, orbitDirac_point, dirac_translate]

/-- Replace a probability map by the Dirac map on finitely many isolated orbit points. -/
private noncomputable def patchOn (m : C(Bar G, Prob G)) (K : Finset (Bar G))
    (hK : ∀ x ∈ K, x ∈ range (point G)) : C(Bar G, Prob G) := by
  classical
  let q : Bar G → Prob G := fun x => if x ∈ K then orbitDirac x else m x
  refine ⟨q, continuous_iff_continuousAt.mpr fun x => ?_⟩
  by_cases hx : x ∈ K
  · obtain ⟨t, rfl⟩ := hK x hx
    apply (continuousAt_const (y := q (point G t))).congr
    filter_upwards [(open_point t).mem_nhds (mem_singleton (point G t))] with y hy
    rw [mem_singleton_iff.mp hy]
  · apply (m.continuousAt x).congr
    filter_upwards [K.finite_toSet.isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact (if_neg hy).symm

private theorem patchOn_of_mem (m : C(Bar G, Prob G)) (K : Finset (Bar G)) (hK)
    (x : Bar G) (hx : x ∈ K) : patchOn m K hK x = orbitDirac x := by
  simp only [patchOn, ContinuousMap.coe_mk, hx, if_true]

private theorem patchOn_of_not_mem (m : C(Bar G, Prob G)) (K : Finset (Bar G)) (hK)
    (x : Bar G) (hx : x ∉ K) : patchOn m K hK x = m x := by
  simp only [patchOn, ContinuousMap.coe_mk, hx, if_false]

private theorem finite_patch (m : C(Bar G, Prob G)) (F : Finset G)
    {ε : ℝ} (hε : 0 < ε) (K₀ : Finset (Bar G))
    (hK₀ : ∀ x ∈ K₀, x ∈ range (point G))
    (hsmall : ∀ s ∈ F, ∀ x : Bar G, x ∉ K₀ →
      ‖onL1 s (m x).val - (m (onBar G s x)).val‖ ≤ ε / 2) :
    ∃ q : C(Bar G, Prob G), ∀ s ∈ F, ∀ x : Bar G,
      ‖onL1 s (q x).val - (q (onBar G s x)).val‖ < ε := by
  classical
  obtain ⟨N : ℕ, hN⟩ := exists_nat_gt (8 / ε)
  have hNr : 0 < (N : ℝ) := (div_pos (by norm_num) hε).trans hN
  let V := F ∪ F.image Inv.inv
  let grow (K : Finset (Bar G)) := K ∪ V.biUnion (fun s => K.image (onBar G s))
  let K (i : ℕ) : Finset (Bar G) := Nat.rec K₀ (fun _ A => grow A) i
  have hstep (i : ℕ) : K i ⊆ K (i + 1) := Finset.subset_union_left
  have hmono : Monotone K := monotone_nat_of_le_succ hstep
  have hreach (i : ℕ) (s : G) (hs : s ∈ V) (x : Bar G) (hx : x ∈ K i) :
      onBar G s x ∈ K (i + 1) :=
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_image_of_mem _ hx⟩)
  have hK (i : ℕ) : ∀ x ∈ K i, x ∈ range (point G) := by
    induction i with
    | zero => exact hK₀
    | succ i hi =>
      intro x hx
      rcases Finset.mem_union.mp hx with h | h
      · exact hi x h
      · obtain ⟨s, _, hs⟩ := Finset.mem_biUnion.mp h
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hs
        obtain ⟨t, rfl⟩ := hi y hy
        exact ⟨s * t, (onBar_point s t).symm⟩
  let f (i : ℕ) : C(Bar G, Prob G) := patchOn m (K i) (hK i)
  let Q (x : Bar G) : L1 G := (N : ℝ)⁻¹ • ∑ i ∈ Finset.range N, (f i x).val
  have hQ (x : Bar G) : Q x ∈ probabilitySet G := by
    unfold Q
    rw [Finset.smul_sum]
    apply prob_convex.sum_mem (fun _ _ => inv_nonneg.mpr hNr.le) _ (fun i _ => (f i x).property)
    simp [Finset.sum_const, nsmul_eq_mul, hNr.ne']
  refine ⟨⟨fun x => ⟨Q x, hQ x⟩, ?_⟩, ?_⟩
  · have hsum : Continuous (fun x : Bar G => ∑ i ∈ Finset.range N, (f i x).val) :=
      continuous_finsetSum _ fun i _ => continuous_subtype_val.comp (f i).continuous
    have hcont : Continuous Q := (continuous_const : Continuous fun _ : Bar G => (N : ℝ)⁻¹).smul hsum
    exact hcont.subtype_mk _
  intro s hs x
  let y := onBar G s x
  let b (i : ℕ) (z : Bar G) : ℝ := ({w : Bar G | w ∈ K i}).indicator (fun _ => 1) z
  let a (i : ℕ) : ℝ := b i x + b i y
  have hb₁ (i : ℕ) (z : Bar G) (hz : z ∈ K i) : b i z = 1 :=
    Set.indicator_of_mem (s := {w : Bar G | w ∈ K i}) hz _
  have hb₀ (i : ℕ) (z : Bar G) (hz : z ∉ K i) : b i z = 0 :=
    Set.indicator_of_notMem (s := {w : Bar G | w ∈ K i}) hz _
  have hb (i : ℕ) (z : Bar G) : b i z ∈ Icc (0 : ℝ) 1 := by
    rcases Classical.em (z ∈ K i) with hz | hz
    · rw [hb₁ i z hz]; exact right_mem_Icc.mpr zero_le_one
    · rw [hb₀ i z hz]; exact left_mem_Icc.mpr zero_le_one
  have hbi (i : ℕ) (z : Bar G) : b i z ≤ b (i + 1) z := by
    rcases Classical.em (z ∈ K i) with hz | hz
    · rw [hb₁ i z hz, hb₁ (i + 1) z (hstep i hz)]
    · rw [hb₀ i z hz]
      exact (hb (i + 1) z).1
  have ha (i : ℕ) : a i ≤ a (i + 1) := add_le_add (hbi i x) (hbi i y)
  have hax : 0 ≤ a 0 := add_nonneg (hb 0 x).1 (hb 0 y).1
  have haN : a N ≤ 2 := by
    have h := add_le_add (hb N x).2 (hb N y).2
    norm_num at h
    exact h
  have hxy (i : ℕ) (hx : x ∈ K i) : y ∈ K (i + 1) :=
    hreach i s (Finset.mem_union_left _ hs) x hx
  have hyx (i : ℕ) (hy : y ∈ K i) : x ∈ K (i + 1) := by
    have h := hreach i s⁻¹ (Finset.mem_union_right _ (Finset.mem_image_of_mem Inv.inv hs)) y hy
    simpa only [y, onBar_inv] using h
  have hi (i : ℕ) : ‖onL1 s (f i x).val - (f i y).val‖ ≤
      ε / 2 + 2 * (a (i + 1) - a i) := by
    change ‖onL1 s (patchOn m (K i) (hK i) x).val - (patchOn m (K i) (hK i) y).val‖ ≤ _
    rcases Classical.em (x ∈ K i) with hx | hx <;> rcases Classical.em (y ∈ K i) with hy | hy
    · rw [patchOn_of_mem _ _ _ _ hx, patchOn_of_mem _ _ _ _ hy,
        translated_orbitDirac s (hK i x hx), sub_self, norm_zero]
      linarith [ha i]
    · have hdiff : a (i + 1) - a i = 1 := by
        simp only [a, hb₁ i x hx, hb₀ i y hy, hb₁ (i + 1) x (hstep i hx),
          hb₁ (i + 1) y (hxy i hx)]
        norm_num
      rw [patchOn_of_mem _ _ _ _ hx, patchOn_of_not_mem _ _ _ _ hy, hdiff]
      linarith [defect_bound s (orbitDirac x) (m y)]
    · have hdiff : a (i + 1) - a i = 1 := by
        simp only [a, hb₀ i x hx, hb₁ i y hy, hb₁ (i + 1) x (hyx i hy),
          hb₁ (i + 1) y (hstep i hy)]
        norm_num
      rw [patchOn_of_not_mem _ _ _ _ hx, patchOn_of_mem _ _ _ _ hy, hdiff]
      linarith [defect_bound s (m x) (orbitDirac y)]
    · rw [patchOn_of_not_mem _ _ _ _ hx, patchOn_of_not_mem _ _ _ _ hy]
      have hx₀ : x ∉ K₀ := fun h => hx ((hmono (Nat.zero_le i)) h)
      linarith [hsmall s hs x hx₀, ha i]
  have hsum : (∑ i ∈ Finset.range N, ‖onL1 s (f i x).val - (f i y).val‖) ≤
      (N : ℝ) * (ε / 2) + 4 := by
    calc
      _ ≤ ∑ i ∈ Finset.range N, (ε / 2 + 2 * (a (i + 1) - a i)) :=
        Finset.sum_le_sum fun i _ => hi i
      _ = (N : ℝ) * (ε / 2) + 2 * (a N - a 0) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_range_sub]
        simp [nsmul_eq_mul]
      _ ≤ _ := by linarith
  change ‖onL1 s (Q x) - Q y‖ < ε
  unfold Q
  rw [map_smul, map_sum, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hNr)]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans hsum)
    (inv_nonneg.mpr hNr.le))
  rw [← div_eq_inv_mul]
  apply (div_lt_iff₀ hNr).mpr
  have hNε := (div_lt_iff₀ hε).mp hN
  nlinarith

end Patching

section Equivalence

variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]

local instance : CompleteSpace (Slow G) := slowComplete G

private theorem amenable_restrict (h : Amenable (onBar G)) : Amenable (onBoundary G) := by
  intro F ε hε
  obtain ⟨μ, hμ⟩ := h F ε hε
  exact ⟨⟨fun x => μ x.val, μ.continuous.comp continuous_subtype_val⟩,
    fun s hs x => hμ s hs x.val⟩

set_option maxHeartbeats 800000 in
private theorem amenable_extend (h : Amenable (onBoundary G)) : Amenable (onBar G) := by
  classical
  intro F ε hε
  have hη : 0 < ε / 8 := by positivity
  obtain ⟨μ, hμ⟩ := h F (ε / 8) hη
  obtain ⟨m, hm⟩ := approximate_extension (boundary_closed (G := G)) prob_convex (dirac 1) μ hη
  have hboundary (s : G) (hs : s ∈ F) (x : Boundary G) :
      ‖onL1 s (m x.val).val - (m (onBar G s x.val)).val‖ < ε / 2 := by
    let y := onBoundary G s x
    let a := onL1 s (m x.val).val
    let b := onL1 s (μ x).val
    let c := (μ y).val
    let d := (m y.val).val
    rw [← dist_eq_norm]
    change dist a d < ε / 2
    have hab : dist a b < ε / 8 := by
      change dist (onL1 s (m x.val).val) (onL1 s (μ x).val) < ε / 8
      rw [(onL1 s).isometry.dist_eq]
      exact hm x
    have hbc : dist b c < ε / 8 := by
      rw [dist_eq_norm]
      exact hμ s hs x
    have hcd : dist c d < ε / 8 := by
      rw [dist_comm c d]
      exact hm y
    linarith only [hab, hbc, hcd, hε, dist_triangle4 a b c d]
  let E (s : G) := {x : Bar G | ε / 2 ≤ ‖onL1 s (m x).val - (m (onBar G s x)).val‖}
  let S := ⋃ s ∈ F, E s
  have hS : IsClosed S := by
    apply isClosed_biUnion_finset
    intro s _
    have hm₀ : Continuous (fun x => (m x).val) := continuous_subtype_val.comp m.continuous
    exact isClosed_le continuous_const
      (((onL1 s).continuous.comp hm₀).sub (hm₀.comp (continuous_onBar s))).norm
  have hSr : S ⊆ range (point G) := by
    rw [← boundary_compl]
    intro x hx hx'
    obtain ⟨s, hs⟩ := mem_iUnion.mp hx
    obtain ⟨hsF, hxs⟩ := mem_iUnion.mp hs
    exact (not_le_of_gt (hboundary s hsF ⟨x, hx'⟩)) hxs
  have hfin := finite_bad hS hSr
  refine finite_patch m F hε hfin.toFinset
    (fun x hx => hSr ((Set.Finite.mem_toFinset _).mp hx)) ?_
  intro s hs x hx
  apply le_of_not_gt
  intro hbad
  apply hx
  apply (Set.Finite.mem_toFinset _).mpr
  exact mem_iUnion.mpr ⟨s, mem_iUnion.mpr ⟨hs, hbad.le⟩⟩

private theorem literal_paste (μ : C(Boundary G, Prob G)) :
    (∃ v : C(Bar G, Prob G), (∀ t : G, v (point G t) = dirac t) ∧
      (∀ x : Boundary G, v x.val = μ x)) ↔ Finite G := by
  classical
  constructor
  · rintro ⟨v, hv, _⟩
    have hr : range (dirac (G := G)) ⊆ range v := by
      rintro _ ⟨t, rfl⟩
      exact ⟨point G t, hv t⟩
    have hb := (isCompact_range v.continuous).totallyBounded.subset hr
    obtain ⟨T, hTr, hT, hcov⟩ := Metric.finite_approx_of_totallyBounded hb 1 zero_lt_one
    apply (finite_range_iff dirac_injective).mp (hT.subset ?_)
    rintro _ ⟨t, rfl⟩
    obtain ⟨p, hp⟩ := mem_iUnion.mp (hcov (mem_range_self t))
    obtain ⟨hpT, hpB⟩ := mem_iUnion.mp hp
    obtain ⟨u, rfl⟩ := hTr hpT
    by_cases htu : t = u
    · simpa [htu] using hpT
    · exact ((not_lt_of_ge (dirac_separation htu)) hpB).elim
  · intro hG
    let _ : Finite G := hG
    have hB (x : Bar G) : x ∉ boundarySet G := by
      intro hx
      have hzero := hx 1 (by
        change Tendsto (fun t : G => ((1 : Slow G) : Bounded G) t) cofinite (𝓝 0)
        rw [cofinite_eq_bot]
        exact tendsto_bot)
      exact one_ne_zero ((map_one x).symm.trans hzero)
    have : DiscreteTopology (Bar G) := discreteTopology_iff_isOpen_singleton.mpr fun x => by
      have hx : x ∈ range (point G) := boundary_compl (G := G) ▸ hB x
      obtain ⟨t, rfl⟩ := hx
      exact open_point t
    exact ⟨⟨orbitDirac, continuous_of_discreteTopology⟩, orbitDirac_point,
      fun x => (hB x.val x.property).elim⟩

end Equivalence

end OMA.S_mo_397982

theorem OMA.solution : type_of% @OMA.S_mo_397982.main := by
  intro G _ _ _ _
  exact ⟨⟨OMA.S_mo_397982.amenable_extend, OMA.S_mo_397982.amenable_restrict⟩,
    OMA.S_mo_397982.literal_paste⟩
