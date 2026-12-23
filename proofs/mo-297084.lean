import OMAStatements.S_mo_297084

/-!
# Maximum number of integer points in a bounded polytope

A coordinate maximum is attained at an extreme point of its maximizing face.
The active rows there contain a square nonsingular system. Cramer's rule
bounds the coordinates and also supplies a small integer recession direction
by applying the argument to the homogeneous system in the unit box.
The lower bound uses a chain with successive intervals [H*x, 2*H*x].
-/

open Set Filter Matrix
open scoped Topology

namespace LatticePolytope

variable {ι : Type*} [Fintype ι] {n : ℕ}

private def row (A : ι → Fin n → ℤ) (r : ι) (x : Fin n → ℝ) : ℝ :=
  ∑ i, (A r i : ℝ) * x i

private def region (A : ι → Fin n → ℤ) (b : ι → ℤ) : Set (Fin n → ℝ) :=
  {x | ∀ r, row A r x ≤ b r}

omit [Fintype ι] in
private theorem row_add_smul (A : ι → Fin n → ℤ) (r : ι)
    (x v : Fin n → ℝ) (t : ℝ) :
    row A r (x + t • v) = row A r x + t * row A r v := by
  simp only [row, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

omit [Fintype ι] in
private theorem region_closed (A : ι → Fin n → ℤ) (b : ι → ℤ) :
    IsClosed (region A b) := by
  have h : region A b = ⋂ r, {x | row A r x ≤ b r} := by
    ext x
    simp [region]
  rw [h]
  exact isClosed_iInter fun r => isClosed_le (by unfold row; fun_prop) continuous_const

omit [Fintype ι] in
private theorem region_compact (A : ι → Fin n → ℤ) (b : ι → ℤ) (R : ℝ)
    (hR : ∀ x ∈ region A b, ∀ i, |x i| ≤ R) :
    IsCompact (region A b) := by
  refine (isCompact_univ_pi fun _ : Fin n => isCompact_Icc (a := -R) (b := R)).of_isClosed_subset
    (region_closed A b) ?_
  intro x hx
  exact mem_pi.mpr fun i _ => abs_le.mp (hR x hx i)

private theorem active_kernel (A : ι → Fin n → ℤ) (b : ι → ℤ)
    (c : (Fin n → ℝ) →ₗ[ℝ] ℝ) (t : ℝ) (x : Fin n → ℝ)
    (hx : x ∈ extremePoints ℝ ((region A b) ∩ {z | c z = t}))
    (hmax : ∀ z ∈ region A b, c z ≤ t)
    (v : Fin n → ℝ) (hv : ∀ r, row A r x = b r → row A r v = 0) :
    v = 0 := by
  have he := (mem_extremePoints_iff_left.mp hx).2
  obtain ⟨hxf, hcx⟩ := (mem_extremePoints_iff_left.mp hx).1
  change c x = t at hcx
  have hnear : ∀ᶠ d : ℝ in 𝓝 0, x + d • v ∈ region A b := by
    apply eventually_all.mpr
    intro r
    by_cases hr : row A r x = b r
    · exact .of_forall fun d => by rw [row_add_smul, hv r hr, mul_zero, add_zero, hr]
    · have hlt : row A r x < b r := lt_of_le_of_ne (hxf r) hr
      have hcont : Continuous (fun d : ℝ => row A r x + d * row A r v) := by fun_prop
      have hz : row A r x + 0 * row A r v < b r := by simpa using hlt
      filter_upwards [hcont.continuousAt.eventually_lt continuousAt_const hz] with d hd
      exact (row_add_smul A r x v d).trans_le hd.le
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  let d := δ / 2
  have hd : 0 < d := half_pos hδ
  have hp : x + d • v ∈ region A b :=
    hnear d (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hd, abs_of_pos hδ, d] using half_lt_self hδ)
  have hm : x + (-d) • v ∈ region A b :=
    hnear (-d) (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hd, abs_of_pos hδ, d] using half_lt_self hδ)
  have hp' := hmax _ hp
  have hm' := hmax _ hm
  rw [map_add, map_smul, hcx, smul_eq_mul] at hp' hm'
  have hzero : d * c v = 0 := by linarith
  let _ := invertibleOfNonzero (two_ne_zero : (2 : ℝ) ≠ 0)
  have heq : x + d • v = x := he _ ⟨hp, by simp [hcx, hzero]⟩ _
    ⟨hm, by simp [hcx, hzero]⟩ (by simpa only [neg_smul, ← sub_eq_add_neg] using
      (mem_openSegment_add_sub (𝕜 := ℝ) x (d • v)))
  have hsv : d • v = 0 := by
    have hh : x + d • v = x + 0 := by simpa using heq
    exact add_left_cancel hh
  exact (smul_eq_zero.mp hsv).resolve_left hd.ne'


private theorem maximizing_vertex (A : ι → Fin n → ℤ) (b : ι → ℤ)
    (c : (Fin n → ℝ) →ₗ[ℝ] ℝ) (hc : Continuous c) (hcpt : IsCompact (region A b))
    (x₀ : Fin n → ℝ) (hx₀ : x₀ ∈ region A b) :
    ∃ x ∈ region A b, c x₀ ≤ c x ∧
      ∀ v : Fin n → ℝ, (∀ r, row A r x = b r → row A r v = 0) → v = 0 := by
  obtain ⟨y, hy, hmax⟩ := hcpt.exists_isMaxOn ⟨x₀, hx₀⟩ hc.continuousOn
  let face := region A b ∩ {z | c z = c y}
  have hf : IsCompact face := hcpt.inter_right (isClosed_eq hc continuous_const)
  obtain ⟨x, hx⟩ := hf.extremePoints_nonempty ⟨y, hy, rfl⟩
  obtain ⟨hxr, hxcy⟩ := (mem_extremePoints_iff_left.mp hx).1
  refine ⟨x, hxr, ?_, active_kernel A b c (c y) x hx (fun z hz => hmax hz)⟩
  rw [show c x = c y from hxcy]
  exact hmax hx₀

private theorem integral_vertex (A : ι → Fin n → ℤ) (b : ι → ℤ)
    (x : Fin n → ℝ)
    (hk : ∀ v : Fin n → ℝ, (∀ r, row A r x = b r → row A r v = 0) → v = 0)
    (H : ℕ) (hA : ∀ r i, |A r i| ≤ (H : ℤ)) (hb : ∀ r, |b r| ≤ (H : ℤ)) :
    ∃ (d : ℕ) (w : Fin n → ℤ), 0 < d ∧ ∀ i,
      (w i : ℝ) = (d : ℝ) * x i ∧ |w i| ≤ (n.factorial : ℤ) * (H : ℤ)^n := by
  classical
  let active := {r : ι // row A r x = b r}
  let M : Matrix active (Fin n) ℝ := fun r i => A r i
  have hker : LinearMap.ker M.mulVecLin = ⊥ := Matrix.ker_mulVecLin_eq_bot_iff.mpr (by
    intro v hv
    apply hk v
    intro r hr
    exact congrFun hv (⟨r, hr⟩ : active))
  have hrank : M.rank = n := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp hker)]
    simp
  obtain ⟨κ, r, hr, hspan, hli⟩ := exists_linearIndependent' ℝ M.row
  let _ : Finite κ := Finite.of_injective r hr
  let _ : Fintype κ := Fintype.ofFinite κ
  have hc : Fintype.card κ = n := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hli, Set.finrank, hspan,
      ← Matrix.rank_eq_finrank_span_row]
    exact hrank
  let e := (Fintype.equivFinOfCardEq hc).symm
  let B : Matrix (Fin n) (Fin n) ℤ := fun k i => A (r (e k)) i
  let v : Fin n → ℤ := fun k => b (r (e k))
  let BR := B.map (Int.castRingHom ℝ)
  have hu : IsUnit BR := by
    apply Matrix.vecMul_injective_iff_isUnit.mp
    apply Matrix.vecMul_injective_iff.mpr
    exact hli.comp e e.injective
  have hdetR : BR.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det BR).mp hu).ne_zero
  have hdCast : BR.det = (B.det : ℝ) := (Int.castRingHom ℝ).map_det B |>.symm
  have hdet : B.det ≠ 0 := by exact_mod_cast (hdCast ▸ hdetR)
  have hBx : BR *ᵥ x = fun i => (v i : ℝ) := by
    funext i
    exact (r (e i)).property
  have hcramer : ∀ i, (((B.updateCol i v).det : ℤ) : ℝ) = (B.det : ℝ) * x i := by
    intro i
    have hc' : BR.cramer (fun j => (v j : ℝ)) = BR.det • x :=
      Matrix.mulVec_injective_of_det_ne_zero hdetR (by
        rw [Matrix.mulVec_cramer, Matrix.mulVec_smul, hBx])
    have hei := congrFun hc' i
    rw [Matrix.cramer_apply, hdCast] at hei
    rw [Int.cast_det]
    have hh : (B.updateCol i v).map (fun z : ℤ => (z : ℝ)) =
        BR.updateCol i (fun j => (v j : ℝ)) := by
      ext j k
      by_cases h : k = i
      · subst k
        simp
      · rw [Matrix.updateCol_ne h, Matrix.map_apply, Matrix.updateCol_ne h]
        rfl
    rw [hh]
    exact hei
  have hcoeff (i : Fin n) : |(B.updateCol i v).det| ≤ (n.factorial : ℤ) * (H : ℤ)^n := by
    have hh : ∀ j k, |B.updateCol i v j k| ≤ (H : ℤ) := by
      intro j k
      by_cases h : k = i
      · simpa [Matrix.updateCol_apply, h, v] using hb (r (e j))
      · rw [Matrix.updateCol_ne h]
        exact hA (r (e j)) k
    simpa [AbsoluteValue.abs, nsmul_eq_mul] using
      (Matrix.det_le (A := B.updateCol i v) (abv := AbsoluteValue.abs) hh)
  refine ⟨B.det.natAbs, fun i => if 0 ≤ B.det then (B.updateCol i v).det else -(B.updateCol i v).det,
    Int.natAbs_pos.mpr hdet, ?_⟩
  intro i
  by_cases hs : 0 ≤ B.det
  · constructor
    · simp only [if_pos hs]
      rw [hcramer, ← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonneg hs]
    · simpa [hs] using hcoeff i
  · constructor
    · simp only [if_neg hs, Int.cast_neg]
      rw [hcramer, ← Int.cast_natCast, Int.natCast_natAbs, abs_of_neg (lt_of_not_ge hs), Int.cast_neg]
      ring
    · simpa [hs] using hcoeff i

omit [Fintype ι] in
private theorem row_smul (A : ι → Fin n → ℤ) (r : ι) (t : ℝ) (x : Fin n → ℝ) :
    row A r (t • x) = t * row A r x := by
  simpa [row] using row_add_smul A r 0 x t

private theorem bounded_of_no_direction (A : ι → Fin n → ℤ) (b : ι → ℤ)
    (h : ∀ v : Fin n → ℝ, (∀ r, row A r v ≤ 0) → v = 0) :
    ∃ R : ℝ, ∀ x ∈ region A b, ∀ i, |x i| ≤ R := by
  let f : (Fin n → ℝ) → ℝ := fun x => ∑ r, max 0 (row A r x)
  let S : Set (Fin n → ℝ) := Metric.sphere 0 1
  have hf : Continuous f := by unfold f row; fun_prop
  by_cases hS : S.Nonempty
  · obtain ⟨y, hy, hmin⟩ := (isCompact_sphere (0 : Fin n → ℝ) 1).exists_isMinOn hS hf.continuousOn
    have hy' : ‖y‖ = 1 := by simpa [S, Metric.mem_sphere, dist_zero_right] using hy
    have hfy : 0 < f y := by
      by_contra! hn
      have hyz : y = 0 := h y fun r => by
        have hl : max 0 (row A r y) ≤ f y :=
          Finset.single_le_sum (fun r _ => le_max_left 0 (row A r y)) (Finset.mem_univ r)
        exact (le_max_right _ _).trans (hl.trans hn)
      simp [hyz] at hy'
    let cap : ℝ := ∑ r, max 0 (b r : ℝ)
    have hcap : 0 ≤ cap := Finset.sum_nonneg fun _ _ => le_max_left _ _
    refine ⟨cap / f y, fun x hx i => ?_⟩
    by_cases hzero : x = 0
    · simpa [hzero] using div_nonneg hcap hfy.le
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hzero
    have hu : ‖x‖⁻¹ • x ∈ S := by
      simp [S, norm_smul, inv_mul_cancel₀ hxpos.ne']
    have hn : f y ≤ f (‖x‖⁻¹ • x) := hmin hu
    have hscale : f (‖x‖⁻¹ • x) = ‖x‖⁻¹ * f x := by
      dsimp [f]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      rw [row_smul, mul_max_of_nonneg _ _ (inv_nonneg.mpr hxpos.le), mul_zero]
    rw [hscale, ← div_eq_inv_mul, le_div_iff₀ hxpos] at hn
    have hxcap : f x ≤ cap := Finset.sum_le_sum fun r _ => max_le_max_left _ (hx r)
    apply (show |x i| ≤ ‖x‖ by simpa [Real.norm_eq_abs] using (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mp le_rfl i).trans
    exact (le_div_iff₀ hfy).mpr (by simpa [mul_comm] using hn.trans hxcap)
  · refine ⟨0, fun x _ i => ?_⟩
    have hzero : x = 0 := by
      by_contra hn
      have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hn
      apply hS
      exact ⟨‖x‖⁻¹ • x, by
        simp [S, norm_smul, inv_mul_cancel₀ hxpos.ne']⟩
    simp [hzero]

omit [Fintype ι] in
private theorem no_direction_of_feasible_bounded (A : ι → Fin n → ℤ) (b : ι → ℤ)
    (R : ℝ) (hR : ∀ x ∈ region A b, ∀ i, |x i| ≤ R) (x : Fin n → ℝ)
    (hx : x ∈ region A b) (v : Fin n → ℝ) (hv : ∀ r, row A r v ≤ 0) : v = 0 := by
  by_contra hn
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! H
    exact hn (funext H)
  let t := (|x i| + |R| + 1) / |v i|
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hxt : x + t • v ∈ region A b := by
    intro r
    rw [row_add_smul]
    have hnon := mul_nonpos_of_nonneg_of_nonpos ht (hv r)
    exact (add_le_of_nonpos_right hnon).trans (hx r)
  have he := hR _ hxt i
  change |x i + t * v i| ≤ R at he
  have ha : |t * v i| ≤ |x i + t * v i| + |x i| := by
    simpa [abs_neg] using (abs_add_le (x i + t * v i) (-x i))
  rw [abs_mul, abs_of_nonneg ht] at ha
  have heq : t * |v i| = |x i| + |R| + 1 :=
    div_mul_cancel₀ _ (abs_ne_zero.mpr hi)
  linarith [le_abs_self R]


private theorem real_coordinate_bound (A : ι → Fin n → ℤ) (b : ι → ℤ) (H : ℕ)
    (hA : ∀ r i, |A r i| ≤ (H : ℤ)) (hb : ∀ r, |b r| ≤ (H : ℤ))
    (R : ℝ) (hR : ∀ x ∈ region A b, ∀ i, |x i| ≤ R)
    (x : Fin n → ℝ) (hx : x ∈ region A b) (i : Fin n) :
    |x i| ≤ (n.factorial : ℝ) * (H : ℝ)^n := by
  let c : (Fin n → ℝ) →ₗ[ℝ] ℝ := if 0 ≤ x i then LinearMap.proj i else -LinearMap.proj i
  have hc : Continuous c := by
    unfold c
    split
    · exact continuous_apply i
    · exact (continuous_apply i).neg
  have hcx : c x = |x i| := by
    unfold c
    split <;> simp_all [abs_of_nonneg, abs_of_neg, lt_of_not_ge]
  obtain ⟨y, _, hy, hker⟩ := maximizing_vertex A b c hc (region_compact A b R hR) x hx
  obtain ⟨d, w, hd, hw⟩ := integral_vertex A b y hker H hA hb
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨hwy, hbound⟩ := hw i
  have hcast : |(w i : ℝ)| ≤ (n.factorial : ℝ) * (H : ℝ)^n := by exact_mod_cast hbound
  rw [hwy, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ d)] at hcast
  have hya : c y ≤ |y i| := by
    unfold c
    split
    · exact le_abs_self _
    · exact neg_le_abs _
  exact hcx ▸ hy.trans (hya.trans (by nlinarith [abs_nonneg (y i)]))

private theorem finite_recession_witness
    (A : ι → Fin n → ℤ) (H : ℕ) (hA : ∀ r i, |A r i| ≤ (H : ℤ))
    (v : Fin n → ℝ) (hv : ∀ r, row A r v ≤ 0) (hn : v ≠ 0) :
    ∃ w : Fin n → ℤ, w ≠ 0 ∧
      (∀ r, ∑ i, A r i*w i ≤ 0) ∧ ∀ i, |w i| ≤ (((4*(n*H+1))^n : ℕ) : ℤ) := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! hh
    exact hn (funext hh)
  by_cases hzero : H = 0
  · subst H
    refine ⟨Pi.single i 1, ?_, ?_, ?_⟩
    · intro hz
      have := congrFun hz i
      simp at this
    · intro j
      have ha (k) : A j k = 0 := abs_nonpos_iff.mp (by simpa using hA j k)
      simp [ha]
    · intro j
      have hb : (1 : ℤ) ≤ ((((4*(n*0+1))^n : ℕ)) : ℤ) := by
        exact_mod_cast (show 0 < (4*(n*0+1))^n by positivity)
      by_cases hj : j = i
      · subst j; simpa using hb
      · simp [hj]
  have hpos : 0 < H := Nat.pos_of_ne_zero hzero
  let B : ι ⊕ (Bool × Fin n) → Fin n → ℤ :=
    Sum.elim A (fun r => Pi.single r.2 (if r.1 then 1 else -1))
  let b : ι ⊕ (Bool × Fin n) → ℤ := Sum.elim (fun _ => 0) (fun _ => 1)
  have hrow (x : Fin n → ℝ) (s : Bool) (j : Fin n) :
      row B (.inr (s,j)) x = if s then x j else -x j := by
    cases s <;> simp [B, row, Pi.single_apply, apply_ite (fun z : ℤ => (z : ℝ)), ite_mul]
  have hin (x : Fin n → ℝ) (j : ι) : row B (.inl j) x = row A j x := rfl
  have hC : ∀ x ∈ region B b, ∀ j, |x j| ≤ 1 := by
    intro x hx j
    have hl := hx (.inr (false,j))
    have hu := hx (.inr (true,j))
    simp only [hrow, Bool.false_eq_true, ↓reduceIte, b, Sum.elim_inr, Int.cast_one] at hl hu
    exact abs_le.mpr ⟨by linarith, hu⟩
  let s := ‖v‖⁻¹
  have hs : 0 < s := inv_pos.mpr (norm_pos_iff.mpr hn)
  let u := s • v
  have huNorm : ‖u‖ = 1 := by
    simp [u, s, norm_smul, norm_ne_zero_iff.mpr hn]
  have hu : u ∈ region B b := by
    intro r
    cases r with
    | inl j =>
      rw [hin, show b (.inl j) = 0 from rfl, Int.cast_zero]
      change row A j (s • v) ≤ (0:ℝ)
      rw [row_smul]
      exact mul_nonpos_of_nonneg_of_nonpos hs.le (hv j)
    | inr r =>
      obtain ⟨s,j⟩ := r
      have hp := (pi_norm_le_iff_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1)).mp huNorm.le j
      rw [Real.norm_eq_abs] at hp
      rw [hrow]
      cases s
      · simpa [b] using (neg_le_abs (u j)).trans hp
      · simpa [b] using (le_abs_self (u j)).trans hp
  let c : (Fin n → ℝ) →ₗ[ℝ] ℝ := if 0 < u i then LinearMap.proj i else -LinearMap.proj i
  have hc : Continuous c := by
    unfold c
    split
    · exact continuous_apply i
    · exact (continuous_apply i).neg
  have hcu : 0 < c u := by
    have hun : u i ≠ 0 := mul_ne_zero hs.ne' hi
    unfold c
    split
    · assumption
    · change 0 < -u i
      exact neg_pos.mpr ((le_of_not_gt (by assumption : ¬ 0 < u i)).lt_of_ne hun)
  obtain ⟨x, hx, hcx, hk⟩ := maximizing_vertex _ _ c hc (region_compact B b 1 hC) u hu
  have hB : ∀ r j, |B r j| ≤ (H : ℤ) := by
    intro r j
    cases r with
    | inl r => exact hA r j
    | inr r =>
      obtain ⟨s,k⟩ := r
      have h₁ : (1 : ℤ) ≤ H := by exact_mod_cast hpos
      cases s <;> by_cases hkj : j = k <;> simp [B, hkj, h₁]
  have hb : ∀ r, |b r| ≤ (H : ℤ) := by
    intro r
    have h₁ : (1 : ℤ) ≤ H := by exact_mod_cast hpos
    cases r <;> simp [b, h₁]
  obtain ⟨d, w, hd, hw⟩ := integral_vertex B b x hk H hB hb
  have hdp : 0 < (d : ℝ) := by exact_mod_cast hd
  refine ⟨w, ?_, ?_, ?_⟩
  · intro hwz
    have hxz : x = 0 := by
      funext j
      have hej := (hw j).1
      rw [hwz, Pi.zero_apply, Int.cast_zero] at hej
      exact (mul_eq_zero.mp hej.symm).resolve_left hdp.ne'
    rw [hxz, map_zero] at hcx
    exact hcu.not_ge hcx
  · intro r
    have hxr : row A r x ≤ (0:ℝ) := by
      simpa only [hin, show b (.inl r) = 0 from rfl, Int.cast_zero] using hx (.inl r)
    have he : (∑ j, (A r j : ℝ) * (w j : ℝ)) = (d : ℝ) * row A r x := by
      change row A r (fun j => (w j : ℝ)) = (d : ℝ) * row A r x
      have hh : (fun j => (w j : ℝ)) = (d : ℝ) • x := funext fun j => (hw j).1
      rw [hh, row_smul]
    exact_mod_cast (he.trans_le (mul_nonpos_of_nonneg_of_nonpos hdp.le hxr))
  · intro j
    apply (hw j).2.trans
    have hcap : n.factorial * H^n ≤ (4*(n*H+1))^n := by
      calc
        _ ≤ n^n * H^n := Nat.mul_le_mul_right _ (Nat.factorial_le_pow _)
        _ = (n*H)^n := (mul_pow _ _ _).symm
        _ ≤ _ := Nat.pow_le_pow_left (by omega) n
    exact_mod_cast hcap

end LatticePolytope

namespace OMA.S_mo_297084
open Finset

private theorem mem_interval_iff (R : ℕ) (x : ℤ) : x ∈ interval R ↔ |x| ≤ R := by
  rw [abs_le]
  constructor
  · intro hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    have hi' := mem_range.mp hi
    omega
  · intro hx
    apply mem_image.mpr
    refine ⟨(x + R).toNat, mem_range.mpr ?_, ?_⟩ <;> omega

private theorem mem_cube_iff {n R : ℕ} {x : Fin n → ℤ} :
    x ∈ cube n R ↔ ∀ i, |x i| ≤ (R : ℤ) := by
  simp [cube, Fintype.mem_piFinset, mem_interval_iff]

private theorem card_cube (n R : ℕ) : (cube n R).card = (2*R+1)^n := by
  have h : (interval R).card = 2*R+1 := by
    unfold interval
    have hinj : Function.Injective (fun i : ℕ => (i : ℤ)-R) := by
      intro i j hij
      change (i : ℤ) - R = (j : ℤ) - R at hij
      omega
    rw [card_image_of_injective _ hinj, card_range]
  simp [cube, Fintype.card_piFinset, h]

private theorem score_upper (m n H : ℕ) (A : Fin m → Fin n → ℤ) :
    score H A ≤ (2*((H+1)*(n*H+2)^n)+1)^n := by
  unfold score
  split
  · rw [← card_cube n ((H+1)*(n*H+2)^n)]
    exact card_filter_le _ _
  · exact Nat.zero_le _

private theorem box_estimate (n H : ℕ) (hH : 0 < H) :
    2*((H+1)*(n*H+2)^n)+1 ≤ 5*(n+2)^n*H^(n+1) := by
  have h₁ : H+1 ≤ 2*H := by omega
  have h₂ : n*H+2 ≤ (n+2)*H := by
    rw [Nat.add_mul]
    omega
  have h₃ : (H+1)*(n*H+2)^n ≤ 2*((n+2)^n*H^(n+1)) := by
    calc
      _ ≤ (2*H)*((n+2)*H)^n :=
        Nat.mul_le_mul h₁ (Nat.pow_le_pow_left h₂ n)
      _ = _ := by rw [mul_pow, pow_succ]; ac_rfl
  have hp : 0 < (n+2)^n*H^(n+1) := by positivity
  calc
    _ ≤ 5*((n+2)^n*H^(n+1)) := by omega
    _ = _ := by ac_rfl

theorem exactMax_growth (m n d : ℕ) :
    exactMax m n (2^d) ≤ (5*(n+2)^n)^n*2^(d*(n+1)*n) := by
  unfold exactMax
  apply Finset.sup_le
  intro A _
  refine (score_upper _ _ _ _).trans ?_
  calc
    _ ≤ (5*(n+2)^n*(2^d)^(n+1))^n := Nat.pow_le_pow_left
      (box_estimate n (2^d) (by positivity)) _
    _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_assoc]

open Set

private def chainRows (n H : ℕ) (r : Bool × Fin (n+1)) : Fin (n+1) → ℤ :=
  Fin.cases
    (if r.1 then Pi.single 0 1 else Pi.single 0 (-1))
    (fun i => if r.1 then Pi.single i.succ 1 + Pi.single i.castSucc (-2 * (H : ℤ))
      else Pi.single i.succ (-1) + Pi.single i.castSucc (H : ℤ))
    r.2

private def chainRhs (n H : ℕ) (r : Bool × Fin (n+1)) : ℤ :=
  Fin.cases (if r.1 then 2 * (H : ℤ) else -(H : ℤ)) (fun _ => 0) r.2

private theorem rows_height (n H : ℕ) (hH : 0 < H) :
    (∀ r i, |chainRows n H r i| ≤ 2*(H:ℤ)) ∧ ∀ r, |chainRhs n H r| ≤ 2*(H:ℤ) := by
  have hh : (1 : ℤ) ≤ H := by exact_mod_cast hH
  constructor
  · rintro ⟨s, k⟩ j
    cases k using Fin.cases with
    | zero =>
      cases s <;> by_cases hj : j = 0 <;> simp [chainRows, hj] <;> omega
    | succ i =>
      have hi : i.succ ≠ i.castSucc := by
        intro he
        have h := congrArg Fin.val he
        simp at h
      cases s <;> by_cases hs : j = i.succ <;> by_cases hc : j = i.castSucc
      all_goals simp_all [chainRows, Pi.add_apply, abs_of_nonneg]
      all_goals omega
  · rintro ⟨s, k⟩
    cases k using Fin.cases <;> cases s <;> simp [chainRhs, abs_of_nonneg]
    all_goals omega

private theorem chain_int {n H : ℕ} {x : Fin (n+1) → ℤ} :
    x ∈ points (chainRows n H) (chainRhs n H) ↔
      (H : ℤ) ≤ x 0 ∧ x 0 ≤ 2*(H:ℤ) ∧
      ∀ i : Fin n, (H:ℤ)*x i.castSucc ≤ x i.succ ∧ x i.succ ≤ 2*(H:ℤ)*x i.castSucc := by
  have hsingle (j : Fin (n+1)) (a : ℤ) :
      ∑ k, (Pi.single j a : Fin (n+1) → ℤ) k * x k = a * x j := by
    classical
    simp [Pi.single_apply, ite_mul]
  have hzero (s : Bool) :
      (∑ k, chainRows n H (s, 0) k * x k) =
        (if s then x 0 else -x 0) := by
    cases s <;> simp [chainRows, hsingle]
  have hnext (s : Bool) (i : Fin n) :
      (∑ k, chainRows n H (s, i.succ) k * x k) =
        (if s then x i.succ - 2*(H:ℤ)*x i.castSucc
          else -x i.succ + (H:ℤ)*x i.castSucc) := by
    cases s <;> simp [chainRows, add_mul, Finset.sum_add_distrib, hsingle]
    all_goals ring
  constructor
  · intro hx
    have h0 := hx (false, 0)
    have h1 := hx (true, 0)
    rw [hzero] at h0 h1
    simp [chainRhs] at h0 h1
    refine ⟨by omega, h1, fun i => ?_⟩
    have h2 := hx (false, i.succ)
    have h3 := hx (true, i.succ)
    rw [hnext] at h2 h3
    simp [chainRhs] at h2 h3
    omega
  · rintro ⟨h0, h1, h⟩ ⟨s, k⟩
    cases k using Fin.cases with
    | zero =>
      change (∑ j, chainRows n H (s, 0) j * x j) ≤ _
      rw [hzero]
      cases s <;> simp [chainRhs] <;> omega
    | succ i =>
      change (∑ j, chainRows n H (s, i.succ) j * x j) ≤ _
      rw [hnext]
      obtain ⟨hl, hu⟩ := h i
      cases s <;> simp [chainRhs] <;> omega

private theorem chain_real {n H : ℕ} {x : Fin (n+1) → ℝ} :
    x ∈ realPoints (chainRows n H) (chainRhs n H) →
      (H : ℝ) ≤ x 0 ∧ x 0 ≤ 2*(H:ℝ) ∧
      ∀ i : Fin n, (H:ℝ)*x i.castSucc ≤ x i.succ ∧ x i.succ ≤ 2*(H:ℝ)*x i.castSucc := by
  have hsingle (j : Fin (n+1)) (a : ℤ) :
      ∑ k, ((Pi.single j a : Fin (n+1) → ℤ) k : ℝ) * x k = (a : ℝ) * x j := by
    classical
    simp [Pi.single_apply, ite_mul, apply_ite (fun z : ℤ => (z : ℝ))]
  intro hx
  have h0 := hx (false, 0)
  have h1 := hx (true, 0)
  simp [chainRows, chainRhs, hsingle] at h0 h1
  refine ⟨by linarith, h1, fun i => ?_⟩
  have h2 := hx (false, i.succ)
  have h3 := hx (true, i.succ)
  simp [chainRows, chainRhs, add_mul, Finset.sum_add_distrib, hsingle] at h2 h3
  constructor <;> linarith

private theorem chain_bounded {n H : ℕ} {x : Fin (n+1) → ℝ}
    (hH : 0 < H) (hx : x ∈ realPoints (chainRows n H) (chainRhs n H)) :
    ∀ i, 0 ≤ x i ∧ x i ≤ (2*(H:ℝ))^(i.val+1) := by
  have hHp : (1 : ℝ) ≤ H := by exact_mod_cast hH
  obtain ⟨h0, h1, h⟩ := chain_real hx
  intro i
  induction i using Fin.induction with
  | zero => exact ⟨by linarith, by simpa using h1⟩
  | succ i ih =>
    obtain ⟨hl, hu⟩ := h i
    refine ⟨(mul_nonneg (by positivity) ih.1).trans hl, hu.trans ?_⟩
    rw [Fin.val_succ, pow_succ']
    exact mul_le_mul_of_nonneg_left ih.2 (by positivity)

private theorem chain_uniform_bound {n H : ℕ} (hH : 0 < H) :
    ∃ R : ℝ, ∀ x ∈ realPoints (chainRows n H) (chainRhs n H), ∀ j, |x j| ≤ R := by
  refine ⟨(2*(H:ℝ))^(n+1), fun x hx i => ?_⟩
  obtain ⟨hn, hb⟩ := chain_bounded hH hx i
  have hHp : (1 : ℝ) ≤ H := by exact_mod_cast hH
  rw [abs_of_nonneg hn]
  exact hb.trans (pow_le_pow_right₀ (by linarith) (by have := i.isLt; omega))

private def coordinates (H : ℕ) (d : ℕ → ℤ) : ℕ → ℤ
  | 0 => (H : ℤ) + d 0
  | k+1 => (H : ℤ) * coordinates H d k + d (k+1)

private theorem digit_coordinates (n H : ℕ) (hH : 0 < H) :
    ∏ i : Fin (n+1), H^(i.val+1) ≤ (points (chainRows n H) (chainRhs n H)).ncard := by
  let D := ∀ i : Fin (n+1), Fin (H^(i.val+1))
  let digit (u : D) (k : ℕ) : ℤ := if hk : k < n+1 then (u ⟨k,hk⟩).val else 0
  let f (u : D) (i : Fin (n+1)) := coordinates H (digit u) i.val
  have hd (u : D) (i : Fin (n+1)) :
      0 ≤ digit u i.val ∧ digit u i.val < (H : ℤ)^(i.val+1) := by
    simp only [digit, dif_pos i.isLt, Nat.cast_nonneg, true_and, ← Nat.cast_pow]
    exact_mod_cast (u i).isLt
  have hb (u : D) (i : Fin (n+1)) : (H : ℤ)^(i.val+1) ≤ f u i := by
    induction i using Fin.induction with
    | zero =>
      simpa [f, coordinates] using (hd u 0).1
    | succ i ih =>
      change (H : ℤ)^(i.val+1+1) ≤ (H : ℤ) * f u i.castSucc + digit u i.succ.val
      rw [pow_succ, mul_comm ((H : ℤ)^(i.val+1))]
      exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans
        (le_add_of_nonneg_right (hd u i.succ).1)
  have hm (u : D) : f u ∈ points (chainRows n H) (chainRhs n H) := by
    apply chain_int.mpr
    refine ⟨by simpa using hb u 0, ?_, fun i => ?_⟩
    · have hu := (hd u 0).2
      simp at hu
      change (H : ℤ) + digit u 0 ≤ 2*(H:ℤ)
      omega
    · have hrec : f u i.succ = (H : ℤ)*f u i.castSucc + digit u i.succ.val := rfl
      have hc := hb u i.castSucc
      have hd₀ := (hd u i.succ).1
      have hd₁ := (hd u i.succ).2
      have hm := mul_le_mul_of_nonneg_left hc (show (0 : ℤ) ≤ H by positivity)
      rw [← pow_succ'] at hm
      change (H : ℤ)^(i.val+1+1) ≤ _ at hm
      change digit u i.succ.val < (H : ℤ)^(i.val+1+1) at hd₁
      rw [hrec]
      constructor <;> nlinarith
  have hinj : Function.Injective f := by
    intro u v huv
    funext i
    apply Fin.ext
    have hz (j : Fin (n+1)) : f u j = f v j := congrFun huv j
    cases i using Fin.cases with
    | zero =>
      have hv := hz 0
      change (H : ℤ) + digit u 0 = (H : ℤ) + digit v 0 at hv
      have hh : digit u 0 = digit v 0 := by omega
      simpa [digit] using hh
    | succ i =>
      have hs := hz i.succ
      change (H : ℤ)*f u i.castSucc + digit u i.succ.val =
        (H : ℤ)*f v i.castSucc + digit v i.succ.val at hs
      rw [hz i.castSucc] at hs
      have hh : digit u i.succ.val = digit v i.succ.val := by omega
      simpa only [digit, dif_pos i.succ.isLt, Int.ofNat_inj] using hh
  classical
  let images := (Finset.univ : Finset D).image f
  have hcard : images.card = ∏ i : Fin (n+1), H^(i.val+1) := by
    simp [images, Finset.card_image_of_injective _ hinj, D, Fintype.card_pi]
  have hsubset : (images : Set (Fin (n+1) → ℤ)) ⊆ points (chainRows n H) (chainRhs n H) := by
    intro x hx
    obtain ⟨u, _, rfl⟩ := mem_image.mp hx
    exact hm u
  have hf : (points (chainRows n H) (chainRhs n H)).Finite := by
    let bound := (2*(H:ℤ))^(n+1)
    refine (Fintype.piFinset (fun _ : Fin (n+1) => Finset.Icc (-bound) bound)).finite_toSet.subset ?_
    intro x hx
    have hxR : (fun i => (x i : ℝ)) ∈ realPoints (chainRows n H) (chainRhs n H) := by
      intro r
      change (∑ i, (chainRows n H r i : ℝ) * (x i : ℝ)) ≤ (chainRhs n H r : ℝ)
      exact_mod_cast (hx r)
    apply Fintype.mem_piFinset.mpr
    intro j
    apply Finset.mem_Icc.mpr
    dsimp [bound]
    obtain ⟨hn, hle⟩ := chain_bounded hH hxR j
    have hHp : (1 : ℝ) ≤ H := by exact_mod_cast hH
    refine ⟨by exact_mod_cast (show -(2*(H:ℝ))^(n+1) ≤ (x j : ℝ) from
      (neg_nonpos.mpr (by positivity)).trans hn), ?_⟩
    exact_mod_cast (hle.trans (pow_le_pow_right₀ (by linarith) (by have := j.isLt; omega)))
  simpa [hcard] using Set.ncard_le_ncard hsubset hf


end OMA.S_mo_297084

open Set Finset

namespace OMA.S_mo_297084

open LatticePolytope

private theorem enlarge_rhs (m n H : ℕ) (A : Fin m → Fin n → ℤ) (b : Fin m → ℤ)
    (hb : ∀ r, |b r| ≤ (H : ℤ)) :
    points A b ⊆ points A (fun _ => (H : ℤ)) := by
  exact fun _ hx r => (hx r).trans ((le_abs_self (b r)).trans (hb r))

private theorem no_integer_direction (m n H : ℕ) (A : Fin m → Fin n → ℤ)
    (h : ∀ v : Fin n → ℝ, (∀ r, row A r v ≤ 0) → v = 0) :
    directions A ((4*(n*H+1))^n) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨_, hne, hlin⟩ := mem_filter.mp hx
  have hh : (fun j => (x j : ℝ)) = 0 := h _ (fun r => by
    have hr := hlin r
    change (∑ j, (A r j : ℝ) * (x j : ℝ)) ≤ 0
    exact_mod_cast hr)
  apply hne
  funext j
  have hj : (x j : ℝ) = 0 := by simpa only [Pi.zero_apply] using congrFun hh j
  change x j = 0
  exact_mod_cast hj

private theorem no_real_direction (m n H : ℕ) (A : Fin m → Fin n → ℤ)
    (hA : ∀ r i, |A r i| ≤ (H : ℤ)) (he : directions A ((4*(n*H+1))^n) = ∅) :
    ∀ v : Fin n → ℝ, (∀ r, row A r v ≤ 0) → v = 0 := by
  intro v hv
  by_contra hn
  obtain ⟨w, hw, hlin, hbound⟩ := finite_recession_witness A H hA v hv hn
  have hm : w ∈ directions A ((4*(n*H+1))^n) :=
    mem_filter.mpr ⟨mem_cube_iff.mpr hbound, hw, hlin⟩
  rw [he] at hm
  exact notMem_empty _ hm

private theorem bounded_points_filter (m n H : ℕ) (A : Fin m → Fin n → ℤ)
    (hA : ∀ r i, |A r i| ≤ (H : ℤ)) (he : directions A ((4*(n*H+1))^n) = ∅) :
    ∃ R : ℝ, (∀ x ∈ realPoints A (fun _ => (H : ℤ)), ∀ j, |x j| ≤ R) ∧
      points A (fun _ => (H : ℤ)) =
        ↑((cube n ((H+1)*(n*H+2)^n)).filter fun x => ∀ r, ∑ i, A r i*x i ≤ (H : ℤ)) := by
  obtain ⟨R, hR⟩ := bounded_of_no_direction A (fun _ => (H : ℤ)) (no_real_direction m n H A hA he)
  refine ⟨R, hR, ?_⟩
  ext x
  rw [mem_coe, mem_filter]
  constructor
  · intro hx
    refine ⟨mem_cube_iff.mpr fun j => ?_, hx⟩
    have hxR : (fun j => (x j : ℝ)) ∈ region A (fun _ => (H : ℤ)) := by
      intro r
      change (∑ i, (A r i : ℝ) * (x i : ℝ)) ≤ (H : ℝ)
      exact_mod_cast (hx r)
    have hABS := real_coordinate_bound A (fun _ => (H : ℤ)) H hA
      (fun _ => abs_of_nonneg (by positivity : (0 : ℤ) ≤ H) |>.le) R hR _ hxR j
    have cap : n.factorial * H^n ≤ (H+1)*(n*H+2)^n := by
      calc
        _ ≤ n^n * H^n := Nat.mul_le_mul_right _ (Nat.factorial_le_pow _)
        _ = (n*H)^n := (mul_pow _ _ _).symm
        _ ≤ 1*(n*H+2)^n := by simpa using Nat.pow_le_pow_left (show n*H ≤ n*H+2 by omega) n
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    have capR : (n.factorial : ℝ) * (H : ℝ)^n ≤ (((H+1)*(n*H+2)^n : ℕ) : ℝ) := by
      exact_mod_cast cap
    have hh : |(x j : ℝ)| ≤ (((H+1)*(n*H+2)^n : ℕ) : ℝ) := hABS.trans capR
    exact_mod_cast hh
  · exact fun h => h.2

private theorem score_of_bounded (m n H : ℕ) (A : Fin m → Fin n → ℤ)
    (hA : ∀ r i, |A r i| ≤ (H : ℤ)) (he : directions A ((4*(n*H+1))^n) = ∅) :
    (∃ R : ℝ, ∀ x ∈ realPoints A (fun _ => (H : ℤ)), ∀ j, |x j| ≤ R) ∧
    (points A (fun _ => (H : ℤ))).Finite ∧
      (points A (fun _ => (H : ℤ))).ncard = score H A := by
  obtain ⟨R, hR, hf⟩ := bounded_points_filter m n H A hA he
  refine ⟨⟨R, hR⟩, ?_, ?_⟩
  · rw [hf]
    exact Finset.finite_toSet _
  · rw [hf, ncard_coe_finset, score, if_pos he]

private theorem exact_upper :
    ∀ (m n H : ℕ) (A : Fin m → Fin n → ℤ) (b : Fin m → ℤ),
      (∀ r i, |A r i| ≤ H) → (∀ r, |b r| ≤ H) →
      (∃ R : ℝ, ∀ x ∈ realPoints A b, ∀ j, |x j| ≤ R) →
      (points A b).ncard ≤ exactMax m n H := by
  intro m n H A b hA hb ⟨R, hR⟩
  by_cases hn : (points A b).Nonempty
  · obtain ⟨x, hx⟩ := hn
    have hxR : (fun j => (x j : ℝ)) ∈ region A b := by
      intro r
      change (∑ i, (A r i : ℝ) * (x i : ℝ)) ≤ (b r : ℝ)
      exact_mod_cast (hx r)
    have noDir := no_direction_of_feasible_bounded A b R hR _ hxR
    have he := no_integer_direction m n H A noDir
    obtain ⟨_, hfinite, hscore⟩ := score_of_bounded m n H A hA he
    calc
      _ ≤ (points A (fun _ => (H : ℤ))).ncard := ncard_le_ncard (enlarge_rhs m n H A b hb) hfinite
      _ = score H A := hscore
      _ ≤ exactMax m n H := le_sup (f := score H) (Fintype.mem_piFinset.mpr fun r => mem_cube_iff.mpr (hA r))
  · have he : points A b = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
    simp [he]

private theorem exact_attained : ∀ m n H : ℕ, 0 < exactMax m n H →
      ∃ A : Fin m → Fin n → ℤ, (∀ r i, |A r i| ≤ H) ∧
      (∃ R : ℝ, ∀ x ∈ realPoints A (fun _ => (H:ℤ)), ∀ j, |x j| ≤ R) ∧
      (points A (fun _ => (H:ℤ))).ncard = exactMax m n H := by
  intro m n H hp
  let s := Fintype.piFinset (fun _ : Fin m => cube n H)
  have hs : s.Nonempty := by
    refine ⟨0, Fintype.mem_piFinset.mpr ?_⟩
    intro r
    simp [mem_cube_iff]
  obtain ⟨A, hm, hv⟩ := exists_mem_eq_sup s hs (score H)
  change exactMax m n H = score H A at hv
  have hA : ∀ r i, |A r i| ≤ (H : ℤ) :=
    fun r => mem_cube_iff.mp (Fintype.mem_piFinset.mp hm r)
  have he : directions A ((4*(n*H+1))^n) = ∅ := by
    by_contra hn
    rw [hv, score, if_neg hn] at hp
    omega
  obtain ⟨hB, _, hC⟩ := score_of_bounded m n H A hA he
  exact ⟨A, hA, hB, hC.trans hv.symm⟩

private theorem exact_lower : ∀ n H : ℕ, 0 < H →
      ∃ (A : Bool × Fin (n+1) → Fin (n+1) → ℤ) (b : Bool × Fin (n+1) → ℤ),
        (∀ r i, |A r i| ≤ 2*(H:ℤ)) ∧ (∀ r, |b r| ≤ 2*(H:ℤ)) ∧
        (∃ R : ℝ, ∀ x ∈ realPoints A b, ∀ j, |x j| ≤ R) ∧
        ∏ i : Fin (n+1), H^(i.val+1) ≤ (points A b).ncard := by
  intro n H hH
  exact ⟨chainRows n H, chainRhs n H, (rows_height n H hH).1, (rows_height n H hH).2,
    chain_uniform_bound hH, digit_coordinates n H hH⟩

end OMA.S_mo_297084

theorem OMA.solution : type_of% @OMA.S_mo_297084.main := by
  exact ⟨OMA.S_mo_297084.exact_upper, OMA.S_mo_297084.exact_attained,
    OMA.S_mo_297084.exactMax_growth, OMA.S_mo_297084.exact_lower⟩
