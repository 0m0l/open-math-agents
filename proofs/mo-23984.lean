import OMAStatements.S_mo_23984
import Mathlib

-- Problem: mo-23984
-- Upstream: https://mathoverflow.net/questions/23984
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_23984
open OMA.S_mo_23984 Filter Topology
variable {G : Type} [Group G]

omit [Group G] in
lemma d (x y : G) [DecidableEq G] : delta y x = if x = y then 1 else 0 := by
  by_cases h : x = y
  · subst x
    simp [delta]
  · simp [delta, h]

omit [Group G] in
lemma entry (T : Operator G) (f : H G) (x : G) :
    T f x = ∑' y, f y * T (delta y) x := by
  classical
  let L := (lp.evalCLM ℂ (fun _ : G => ℂ) 2 x).comp T
  have h := ((lp.hasSum_single (by norm_num) f).map L L.continuous).tsum_eq
  change L f = _
  rw [← h]
  apply tsum_congr
  intro y
  change L (lp.single 2 y (f y)) = _
  have e : lp.single 2 y (f y) = f y • delta y := by
    unfold delta
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  rw [e, map_smul]
  rfl

omit [Group G] in
lemma uniqueOp {T U : Operator G} (h : ∀ x y, T (delta y) x = U (delta y) x) : T = U := by
  apply ContinuousLinearMap.ext
  intro f
  apply lp.ext
  funext x
  rw [entry T, entry U]
  simp only [h]

lemma vn (T : Operator G) :
    T ∈ groupVN G ↔ ∀ x y : G, T (delta y) x = T (delta 1) (x * y⁻¹) := by
  classical
  constructor
  · intro ht x y
    let R : Operator G := reindex (Equiv.mulRight y⁻¹)
    have hr : R ∈ Set.centralizer (Set.range (leftRegular (G := G))) := by
      rw [Set.mem_centralizer_iff]
      rintro _ ⟨g,rfl⟩
      apply ContinuousLinearMap.ext
      intro f
      apply lp.ext
      funext z
      change f (g⁻¹ * z * y⁻¹) = f (g⁻¹ * (z * y⁻¹))
      rw [mul_assoc]
    have e : R (delta 1) = delta y := by
      apply lp.ext
      funext z
      change delta 1 (z * y⁻¹) = _
      simp [d, mul_inv_eq_one]
    rw [← e]
    change (T * R) (delta 1) x = _
    rw [← Set.mem_centralizer_iff.mp ht R hr]
    rfl
  · intro ht
    apply Set.mem_centralizer_iff.mpr
    intro U hu
    have hu' (x y : G) : U (delta y) x = U (delta 1) (y⁻¹ * x) := by
      have e : leftRegular y (delta 1) = delta y := by
        apply lp.ext
        funext z
        change delta 1 (y⁻¹ * z) = _
        simp [d, inv_mul_eq_one, eq_comm]
      rw [← e]
      change (U * leftRegular y) (delta 1) x = _
      rw [← Set.mem_centralizer_iff.mp hu _ ⟨y,rfl⟩]
      rfl
    apply uniqueOp
    intro x y
    change U (T (delta y)) x = T (U (delta y)) x
    rw [entry U, entry T (U (delta y))]
    let e : G ≃ G := (Equiv.divLeft x).trans (Equiv.mulRight y)
    rw [← e.tsum_eq (fun z => T (delta y) z * U (delta z) x)]
    apply tsum_congr
    intro z
    change T (delta y) (x / z * y) * U (delta (x / z * y)) x = _
    rw [ht _ y, hu' x (x / z * y), hu' z y, ht x z, mul_comm]
    simp [div_eq_mul_inv, mul_assoc]

open scoped ENNReal
lemma hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num

omit [Group G] in
lemma sectionLe (f : H G) (s : Finset G) :
    ∑ i ∈ s, ‖f i‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  simpa using lp.sum_rpow_le_norm_rpow hp f s

variable {a : G → ℂ} {C : ℝ}

lemma convSum (h : finiteBound a C) (f : H G) (x : G) :
    Summable (fun y => f y * a (x * y⁻¹)) := by
  classical
  have ha : Summable (fun y => ‖a y‖ ^ 2) := by
    apply summable_of_sum_le (c := C ^ 2) (fun i => sq_nonneg _)
    intro s
    simpa using h s {1} (fun _ => 1)
  have hf : Summable (fun y => ‖f y‖ ^ 2) :=
    summable_of_sum_le (fun i => sq_nonneg _) (sectionLe f)
  apply Summable.of_norm
  refine (hf.add ((Equiv.divLeft x).summable_iff.mpr ha)).of_nonneg_of_le
    (fun _ => norm_nonneg _) ?_
  intro y
  change ‖f y * a (x * y⁻¹)‖ ≤ ‖f y‖ ^ 2 + ‖a (x / y)‖ ^ 2
  rw [norm_mul, div_eq_mul_inv]
  nlinarith [sq_nonneg (‖f y‖ - ‖a (x * y⁻¹)‖)]

lemma build (h : finiteBound a C) (hc : 0 ≤ C) :
    ∃ T : Operator G, ‖T‖ ≤ C ∧ ∀ x y, T (delta y) x = a (x * y⁻¹) := by
  classical
  let F (f : H G) (x : G) := ∑' y, f y * a (x * y⁻¹)
  have bound (f : H G) (R : Finset G) :
      ∑ x ∈ R, ‖F f x‖ ^ (2 : ℝ≥0∞).toReal ≤ (C * ‖f‖) ^ (2 : ℝ≥0∞).toReal := by
    norm_num
    have lim : Tendsto (fun S : Finset G =>
        ∑ x ∈ R, ‖∑ y ∈ S, f y * a (x * y⁻¹)‖ ^ 2) atTop
        (𝓝 (∑ x ∈ R, ‖F f x‖ ^ 2)) :=
      tendsto_finsetSum R fun x _ => (convSum h f x).hasSum.norm.pow 2
    apply le_of_tendsto lim
    filter_upwards with S
    rw [mul_pow]
    exact (h R S f).trans (mul_le_mul_of_nonneg_left (sectionLe f S) (sq_nonneg _))
  have mem (f : H G) : Memℓp (F f) 2 :=
    (memℓp_gen_iff'' hp).mpr ⟨_, by positivity, bound f⟩
  let L : H G →ₗ[ℂ] H G :=
    { toFun := fun f => ⟨F f, mem f⟩
      map_add' := by
        intro f g
        apply lp.ext
        funext x
        change F (f + g) x = F f x + F g x
        simp only [F, lp.coeFn_add, Pi.add_apply, add_mul]
        exact (convSum h f x).tsum_add (convSum h g x)
      map_smul' := by
        intro c f
        apply lp.ext
        funext x
        change F (c • f) x = c * F f x
        simp only [F, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left] }
  have le (f : H G) : ‖L f‖ ≤ C * ‖f‖ :=
    lp.norm_le_of_forall_sum_le hp (by positivity) (bound f)
  refine ⟨L.mkContinuous C le, ContinuousLinearMap.opNorm_le_bound _ hc le, ?_⟩
  intro x y
  change F (delta y) x = _
  simp [F, d, ite_mul]

lemma test (T : Operator G) (ht : ‖T‖ ≤ C)
    (e : ∀ x y, T (delta y) x = a (x * y⁻¹)) : finiteBound a C := by
  classical
  intro R S c
  let f : H G := ∑ y ∈ S, lp.single 2 y (c y)
  have val (x : G) : T f x = ∑ y ∈ S, c y * a (x * y⁻¹) := by
    let L := (lp.evalCLM ℂ (fun _ : G => ℂ) 2 x).comp T
    change L (∑ y ∈ S, lp.single 2 y (c y)) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro y _
    have eq : lp.single 2 y (c y) = c y • delta y := by
      unfold delta
      rw [← lp.single_smul, smul_eq_mul, mul_one]
    rw [eq, map_smul, ← e x y]
    rfl
  have nf : ‖f‖ ^ 2 = ∑ y ∈ S, ‖c y‖ ^ 2 := by
    simpa [f] using lp.norm_sum_single hp c S
  simp only [← val, ← nf, ← mul_pow]
  exact (sectionLe (T f) R).trans (pow_le_pow_left₀ (norm_nonneg _)
    ((T.le_opNorm f).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))) 2)

end OMA.Aux_mo_23984

open OMA.S_mo_23984 OMA.Aux_mo_23984

theorem OMA.solution : type_of% @OMA.S_mo_23984.main := by
  intro G inst
  refine ⟨vn, ?_⟩
  intro a C hc
  constructor
  · intro h
    obtain ⟨T, ht, e⟩ := build h hc
    refine ⟨T, ⟨(vn T).mpr ?_, ht, e⟩, ?_⟩
    · intro x y
      rw [e, e, inv_one, mul_one]
    · intro U hu
      exact uniqueOp fun x y => (hu.2.2 x y).trans (e x y).symm
  · rintro ⟨T, ⟨_, ht, e⟩, _⟩
    exact test T ht e
