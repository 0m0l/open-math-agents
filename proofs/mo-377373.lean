import OMAStatements.S_mo_377373

open OMA.S_mo_377373
open Filter Topology
open scoped ZeroAtInfty CStarAlgebra

namespace OMA.P_mo_377373

noncomputable section

abbrev A := C(OnePoint ℕ, ℂ)
abbrev B := C₀(ℕ, ℂ)
abbrev D := BoundedContinuousFunction ℕ ℂ

def times (f : D) (b : B) : B where
  toFun k := f k * b k
  zero_at_infty' := isBoundedUnder_le_mul_tendsto_zero
    (isBoundedUnder_of ⟨_, f.norm_coe_le_norm⟩) b.zero_at_infty'

def act (f : D) : B →L[ℂ] B :=
  LinearMap.mkContinuous
    { toFun := times f
      map_add' := fun _ _ => by ext; exact mul_add ..
      map_smul' := fun _ _ => by ext; exact mul_left_comm .. }
    ‖f‖ fun b => norm_mul_le f b.toBCF

def diagonal (f : D) : Mult B where
  fst := act f
  snd := act f
  central b c := by
    ext k
    change (f k * b k) * c k = b k * (f k * c k)
    ring

lemma diagonal_ext (x y : Mult B) (hl : ∀ b k, x.fst b k = y.fst b k)
    (hr : ∀ b k, x.snd b k = y.snd b k) : x = y :=
  DoubleCentralizer.ext ℂ B x y <| Prod.ext
    (ContinuousLinearMap.ext fun b => ZeroAtInftyContinuousMap.ext (hl b))
    (ContinuousLinearMap.ext fun b => ZeroAtInftyContinuousMap.ext (hr b))

def res (a : A) : D :=
  (BoundedContinuousFunction.mkOfCompact a).compContinuous ⟨_, OnePoint.continuous_coe⟩

lemma snd_one (m : Mult A) : m.snd 1 = m.fst 1 := by
  simpa using m.central 1 1

lemma fst_apply (m : Mult A) (a : A) : m.fst a = m.fst 1 * a := by
  simpa [snd_one] using (m.central 1 a).symm

def phi : Mult A →⋆ₐ[ℂ] Mult B where
  toFun m := diagonal (res (m.fst 1))
  map_one' := by
    apply diagonal_ext <;> intro b k <;> exact one_mul _
  map_mul' m n := by
    rw [show (m * n).fst 1 = m.fst 1 * n.fst 1 from fst_apply m (n.fst 1)]
    apply diagonal_ext <;> intro b k
    · exact mul_assoc ..
    · exact (congrArg (· * b k) (mul_comm ..)).trans (mul_assoc ..)
  map_zero' := by
    apply diagonal_ext <;> intro b k <;> exact zero_mul _
  map_add' _ _ := by
    apply diagonal_ext <;> intro b k <;> exact add_mul ..
  commutes' c := by
    apply diagonal_ext <;> intro b k <;>
      exact congrArg (· * b k) (mul_one c)
  map_star' m := by
    have h : (star m).fst 1 = star (m.fst 1) := by
      rw [DoubleCentralizer.star_fst, star_one, snd_one]
    rw [h]
    apply diagonal_ext <;> intro b k
    · change star (m.fst 1 k) * b k = star (m.fst 1 k * star (b k))
      simp [mul_comm]
    · change star (m.fst 1 k) * b k = star (m.fst 1 k * star (b k))
      simp [mul_comm]

lemma strict_phi : IsStrict phi := by
  refine ⟨map_continuous phi, fun r => ?_⟩
  let _ := strictTopology A
  let _ := strictTopology B
  have h : @Continuous (Mult A) A (strictTopology A) _ fun m => m.fst 1 := by
    have h1 : Continuous fun p : A → A × A => (p 1).1 := by fun_prop
    exact h1.comp (continuous_induced_dom (f := actions A))
  refine (continuous_induced_rng.mpr (continuous_pi fun b => ?_)).continuousOn
  have hb : Continuous fun m : Mult A => act (res (m.fst 1)) b :=
    ZeroAtInftyContinuousMap.isometry_toBCF.isEmbedding.continuous_iff.mpr
      ((((BoundedContinuousFunction.continuous_compContinuous _).comp
        (ContinuousMap.isometryEquivBoundedOfCompact _ _).continuous).comp h).mul
          (continuous_const (y := b.toBCF)))
  exact hb.prodMk hb

def seq : D :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun k => (-1) ^ k) 1 fun k => by
    simp

def truncate (n : ℕ) : A :=
  OnePoint.continuousMapMkNat (fun k => if k < n then (-1) ^ k else 0) 0
    (tendsto_const_nhds.congr' <| (eventually_ge_atTop n).mono fun _ hk =>
      (if_neg hk.not_gt).symm)

lemma truncate_mul_tendsto (b : B) :
    Tendsto (fun n => act (res (truncate n)) b) atTop (𝓝 (act seq b)) := by
  rw [ZeroAtInftyContinuousMap.tendsto_iff_tendstoUniformly, Metric.tendstoUniformly_iff]
  intro ε hε
  have h := b.zero_at_infty'
  rw [cocompact_eq_cofinite, Nat.cofinite_eq_atTop] at h
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp h) ε hε)
  filter_upwards [eventually_ge_atTop N] with n hn k
  change dist ((-1) ^ k * b k) ((if k < n then (-1) ^ k else 0) * b k) < ε
  split
  · simpa
  · simpa using hN k (by omega)

lemma range_not_closed : ¬ @IsClosed (Mult B) (strictTopology B) (Set.range phi) := by
  intro hc
  let _ := strictTopology B
  have hlim : Tendsto (fun n => diagonal (res (truncate n))) atTop (@nhds _ (strictTopology B) (diagonal seq)) := by
    rw [strictTopology, nhds_induced, tendsto_comap_iff]
    refine tendsto_pi_nhds.mpr fun b => ?_
    exact (truncate_mul_tendsto b).prodMk_nhds (truncate_mul_tendsto b)
  obtain ⟨m, hm⟩ := hc.mem_of_tendsto hlim (Eventually.of_forall fun n =>
    ⟨DoubleCentralizer.coe ℂ (truncate n),
      congrArg (fun a => diagonal (res a)) (mul_one (truncate n))⟩)
  have ha (k : ℕ) : m.fst 1 (k : OnePoint ℕ) = (-1) ^ k := by
    let p : B := ⟨⟨Pi.single k 1, continuous_of_discreteTopology⟩, by
      rw [cocompact_eq_cofinite]
      exact tendsto_const_nhds.congr' <| (Set.finite_singleton k).eventually_cofinite_notMem.mono
        fun j hj => (Pi.single_eq_of_ne (M := fun _ => ℂ) hj 1).symm⟩
    have h : m.fst 1 (k : OnePoint ℕ) * p k = (-1) ^ k * p k :=
      congrArg (fun x : Mult B => x.fst p k) hm
    simpa [p] using h
  have h := ((OnePoint.continuous_iff_from_nat _).mp (m.fst 1).continuous).congr ha
  have h0 := tendsto_nhds_unique (h.comp (tendsto_add_atTop_nat 1))
    (h.neg.congr fun k => by simp [pow_succ])
  have h1 := tendsto_nhds_unique h.norm (by simp : Tendsto (fun k => ‖(-1 : ℂ) ^ k‖) atTop (𝓝 1))
  rw [self_eq_neg.mp h0] at h1
  simp at h1

end

end OMA.P_mo_377373

open OMA.P_mo_377373

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_377373.main) := by
  intro h
  exact range_not_closed (h A B ⟨fun _ => 1, fun _ =>
    ⟨(ContinuousMap.norm_le _ zero_le_one).mpr fun _ => by simp, 1, by simp⟩,
    fun a => by simp⟩ phi strict_phi)
