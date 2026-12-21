import OMAStatements.S_mo_377373

open OMA.S_mo_377373
open Filter Topology
open scoped ZeroAtInfty CStarAlgebra

namespace OMA.P_mo_377373

noncomputable section

abbrev A := C(OnePoint ℕ, ℂ)
abbrev B := C₀(ℕ, ℂ)
abbrev D := BoundedContinuousFunction ℕ ℂ

lemma vanishes (b : B) : Tendsto b atTop (𝓝 0) := by
  simpa [cocompact_eq_cofinite, Nat.cofinite_eq_atTop] using zero_at_infty b

def times (f : D) (b : B) : B where
  toFun k := f k * b k
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
    apply squeeze_zero_norm (fun k => ?_) (by simpa using (vanishes b).norm.const_mul ‖f‖)
    exact (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (f.norm_coe_le_norm k) (norm_nonneg _))

@[simp] lemma times_apply (f : D) (b : B) (k : ℕ) : times f b k = f k * b k := rfl

def act (f : D) : B →L[ℂ] B :=
  ({ toFun := times f
     map_add' := fun b c => ZeroAtInftyContinuousMap.ext fun k => by
       simp [mul_add]
     map_smul' := fun c b => ZeroAtInftyContinuousMap.ext fun k => by
       simp [smul_eq_mul, mul_left_comm] } : B →ₗ[ℂ] B).mkContinuous ‖f‖ fun b => by
    change ‖(times f b).toBCF‖ ≤ ‖f‖ * ‖b‖
    exact norm_mul_le f b.toBCF

@[simp] lemma act_apply (f : D) (b : B) (k : ℕ) : act f b k = f k * b k := rfl

/-- A bounded sequence acts on sequences vanishing at infinity by multiplication. -/
def diagonal (f : D) : Mult B where
  fst := act f
  snd := act f
  central b c := ZeroAtInftyContinuousMap.ext fun k => by
    change (f k * b k) * c k = b k * (f k * c k)
    ring

@[simp] lemma diagonal_fst (f : D) (b : B) (k : ℕ) :
    (diagonal f).fst b k = f k * b k := rfl

@[simp] lemma diagonal_snd (f : D) (b : B) (k : ℕ) :
    (diagonal f).snd b k = f k * b k := rfl

lemma diagonal_ext (x y : Mult B) (hl : ∀ b k, x.fst b k = y.fst b k)
    (hr : ∀ b k, x.snd b k = y.snd b k) : x = y :=
  DoubleCentralizer.ext ℂ B x y <| Prod.ext
    (ContinuousLinearMap.ext fun b => ZeroAtInftyContinuousMap.ext (hl b))
    (ContinuousLinearMap.ext fun b => ZeroAtInftyContinuousMap.ext (hr b))

def diagonalHom : D →⋆ₐ[ℂ] Mult B where
  toFun := diagonal
  map_one' := by
    apply diagonal_ext
    · intro b k; simp
    · intro b k; simp
  map_mul' f g := by
    apply diagonal_ext <;> intro b k <;>
      simp [DoubleCentralizer.mul_fst, DoubleCentralizer.mul_snd,
        BoundedContinuousFunction.mul_apply, mul_assoc, mul_left_comm]
  map_zero' := by
    apply diagonal_ext
    · intro b k; simp
    · intro b k; simp
  map_add' f g := by
    apply diagonal_ext
    · intro b k; simp [add_mul]
    · intro b k; simp [add_mul]
  commutes' c := by
    apply diagonal_ext
    · intro b k
      simp [BoundedContinuousFunction.algebraMap_apply, smul_eq_mul]
    · intro b k
      simp [BoundedContinuousFunction.algebraMap_apply, smul_eq_mul]
  map_star' f := by
    apply diagonal_ext <;> intro b k <;>
      simp [BoundedContinuousFunction.star_apply, ZeroAtInftyContinuousMap.star_apply,
        star_mul, mul_comm]

def restrictSeq (a : A) : D :=
  (BoundedContinuousFunction.mkOfCompact a).compContinuous ⟨_, OnePoint.continuous_coe⟩

@[simp] lemma restrictSeq_apply (a : A) (k : ℕ) : restrictSeq a k = a (k : OnePoint ℕ) := rfl

def restrictHom : A →⋆ₐ[ℂ] D where
  toFun := restrictSeq
  map_one' := BoundedContinuousFunction.ext fun _ => rfl
  map_mul' _ _ := BoundedContinuousFunction.ext fun _ => rfl
  map_zero' := BoundedContinuousFunction.ext fun _ => rfl
  map_add' _ _ := BoundedContinuousFunction.ext fun _ => rfl
  commutes' _ := BoundedContinuousFunction.ext fun _ => rfl
  map_star' _ := BoundedContinuousFunction.ext fun _ => rfl

lemma snd_one (m : Mult A) : m.snd 1 = m.fst 1 := by
  simpa using m.central 1 1

lemma fst_apply (m : Mult A) (a : A) : m.fst a = m.fst 1 * a := by
  simpa [snd_one] using (m.central 1 a).symm

def atUnit : Mult A →⋆ₐ[ℂ] A where
  toFun m := m.fst 1
  map_one' := rfl
  map_mul' m n := fst_apply m (n.fst 1)
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' c := by
    change (algebraMap ℂ (Mult A) c).fst 1 = algebraMap ℂ A c
    rw [DoubleCentralizer.algebraMap_fst]
    simp [Algebra.algebraMap_eq_smul_one]
  map_star' m := by
    show (star m).fst 1 = star (m.fst 1)
    rw [DoubleCentralizer.star_fst, star_one, snd_one]

def phi : Mult A →⋆ₐ[ℂ] Mult B :=
  diagonalHom.comp (restrictHom.comp atUnit)

lemma phi_apply (m : Mult A) : phi m = diagonal (restrictSeq (m.fst 1)) := rfl

lemma strict_phi : IsStrict phi := by
  have hRest : Continuous (fun a : A => restrictSeq a) := map_continuous restrictHom
  have hDiag : Continuous diagonal := map_continuous diagonalHom
  refine ⟨map_continuous phi, fun r => ?_⟩
  have hFst : Continuous (fun x : Mult B => x.fst) := by
    change Continuous (Prod.fst ∘ DoubleCentralizer.toProdMulOpposite (𝕜 := ℂ) (A := B))
    exact continuous_fst.comp
      (DoubleCentralizer.isUniformEmbedding_toProdMulOpposite (𝕜 := ℂ) (A := B)).isEmbedding.continuous
  have hAct : Continuous (actions B ∘ diagonal) := by
    apply continuous_pi
    intro b
    have hb : Continuous (fun f : D => (diagonal f).fst b) :=
      (ContinuousLinearMap.apply ℂ B b).continuous.comp (hFst.comp hDiag)
    exact hb.prodMk hb
  let _ : TopologicalSpace (Mult A) := strictTopology A
  have hActions : @Continuous (Mult A) (A → A × A) (strictTopology A) inferInstance
      (actions A) := continuous_induced_dom
  have hEval : @Continuous (Mult A) A (strictTopology A) inferInstance
      (fun m => m.fst 1) := by
    have hPair : Continuous (fun p : A → A × A => (p 1).1) :=
      continuous_fst.comp (continuous_apply (1 : A))
    exact hPair.comp hActions
  have h : @Continuous (Mult A) (Mult B) (strictTopology A) (strictTopology B) phi := by
    apply continuous_induced_rng.mpr
    exact hAct.comp (hRest.comp hEval)
  let _ : TopologicalSpace (Mult B) := strictTopology B
  exact h.continuousOn

lemma sigmaA : SigmaUnital A := by
  refine ⟨fun _ => 1, fun _ => ⟨by
    exact (ContinuousMap.norm_le _ zero_le_one).mpr fun _ => by simp,
    ⟨1, by simp⟩⟩, fun a => ?_⟩
  simpa only [one_mul, mul_one] using
    And.intro (tendsto_const_nhds (x := a) (f := atTop (α := ℕ)))
      (tendsto_const_nhds (x := a) (f := atTop (α := ℕ)))

def alternating (k : ℕ) : ℂ := if k % 2 = 0 then 0 else 1

def seq : D :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete alternating 1 fun k => by
    unfold alternating
    split <;> simp

def truncate (n : ℕ) : A :=
  OnePoint.continuousMapMkNat (fun k => if k < n then alternating k else 0) 0
    (tendsto_const_nhds.congr' <| (eventually_ge_atTop n).mono fun _ hk =>
      (if_neg (not_lt.mpr hk)).symm)

lemma truncate_apply (n k : ℕ) :
    truncate n (k : OnePoint ℕ) = if k < n then alternating k else 0 := rfl

/-- After multiplication by a sequence vanishing at infinity, truncation converges uniformly. -/
lemma truncate_mul_tendsto (b : B) :
    Tendsto (fun n => act (restrictSeq (truncate n)) b) atTop (𝓝 (act seq b)) := by
  rw [ZeroAtInftyContinuousMap.tendsto_iff_tendstoUniformly, Metric.tendstoUniformly_iff]
  intro ε hε
  have htail := (Metric.tendsto_nhds.mp (vanishes b)) ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp htail
  filter_upwards [eventually_ge_atTop N] with n hn k
  change dist (alternating k * b k)
    ((if k < n then alternating k else 0) * b k) < ε
  by_cases hk : k < n
  · simpa [hk] using hε
  · have hkN := hN k (hn.trans (not_lt.mp hk))
    simp only [hk, if_false, zero_mul, dist_zero_right] at *
    unfold alternating
    split
    · simpa using hε
    · simpa using hkN

lemma diagonal_limit :
    Tendsto (fun n => diagonal (restrictSeq (truncate n))) atTop
      (@nhds (Mult B) (strictTopology B) (diagonal seq)) := by
  rw [strictTopology, nhds_induced, Filter.tendsto_comap_iff]
  apply tendsto_pi_nhds.mpr
  intro b
  exact (truncate_mul_tendsto b).prodMk_nhds (truncate_mul_tendsto b)

def point (j : ℕ) : B where
  toFun k := if k = j then 1 else 0
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
    exact tendsto_const_nhds.congr' <| (eventually_gt_atTop j).mono fun k hk =>
      (if_neg (ne_of_gt hk)).symm

lemma diagonal_seq_not_mem : diagonal seq ∉ Set.range phi := by
  rintro ⟨m, hm⟩
  let a : A := m.fst 1
  have ha (k : ℕ) : a (k : OnePoint ℕ) = alternating k := by
    have h := congrArg (fun x : Mult B => x.fst (point k) k) hm
    simpa [phi_apply, a, point, seq] using h
  let L := a OnePoint.infty
  have h : Tendsto alternating atTop (𝓝 L) := by
    have ht := (OnePoint.continuous_iff_from_nat a).mp a.continuous
    exact ht.congr ha
  have he : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 2 * n; omega) tendsto_id
  have ho : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 2 * n + 1; omega) tendsto_id
  have hzero : Tendsto (alternating ∘ fun n => 2 * n) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr fun n => ?_
    have hn : (2 * n) % 2 = 0 := by omega
    simp [alternating, hn]
  have hOne : Tendsto (alternating ∘ fun n => 2 * n + 1) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr fun n => ?_
    simp [alternating]
  have hL0 := tendsto_nhds_unique (h.comp he) hzero
  have hL1 := tendsto_nhds_unique (h.comp ho) hOne
  exact zero_ne_one (hL0.symm.trans hL1)

lemma range_not_closed : ¬ @IsClosed (Mult B) (strictTopology B) (Set.range phi) := by
  intro hc
  apply diagonal_seq_not_mem
  let _ : TopologicalSpace (Mult B) := strictTopology B
  refine hc.mem_of_tendsto diagonal_limit (Eventually.of_forall fun n => ?_)
  refine ⟨DoubleCentralizer.coe ℂ (truncate n), ?_⟩
  rw [phi_apply, DoubleCentralizer.coe_fst]
  change diagonal (restrictSeq (truncate n * 1)) = _
  rw [mul_one]

end

end OMA.P_mo_377373

open OMA.P_mo_377373

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_377373.main) := by
  intro h
  exact range_not_closed (h A B sigmaA phi strict_phi)
