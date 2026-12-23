import OMAStatements.S_mo_270821

open OMA.S_mo_270821
open Polynomial

namespace OMA.P_mo_270821

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [IsAlgClosed K]

noncomputable def G (r : ℝ) (p : K[X]) := p.gaussNorm (NormedField.toAbsoluteValue K) r

lemma coeff_le (p : K[X]) {r : ℝ} (hr : 0 ≤ r) (i : ℕ) :
    ‖p.coeff i‖ * r ^ i ≤ G r p := p.le_gaussNorm (NormedField.toAbsoluteValue K) hr i

lemma attain (p : K[X]) (r : ℝ) : ∃ i, G r p = ‖p.coeff i‖ * r ^ i :=
  p.exists_eq_gaussNorm (NormedField.toAbsoluteValue K) r

lemma gmul {r : ℝ} (hr : 0 < r) (p q : K[X]) :
    G r (p*q) = G r p * G r q :=
  gaussNorm_mul (v := NormedField.toAbsoluteValue K) IsUltrametricDist.isNonarchimedean_norm hr p q

lemma glinear {r : ℝ} (hr : 0 < r) (x : K) :
    G r (X - C x) = max r ‖x‖ := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := attain (X - C x) r
    rw [hi, coeff_sub, coeff_X, coeff_C]
    rcases i with _ | i
    · simp [le_max_iff]
    rcases i with _ | i
    · simp [le_max_iff]
    · simp [le_max_iff, hr.le]
  · apply max_le
    · have h := coeff_le (X - C x) hr.le 1
      rw [coeff_sub, coeff_X, coeff_C] at h
      simpa using h
    · have h := coeff_le (X - C x) hr.le 0
      rw [coeff_sub, coeff_X, coeff_C] at h
      simpa using h

lemma gprod {r : ℝ} (hr : 0 < r) (s : Multiset K) :
    G r (s.map (fun x => X - C x)).prod = (s.map (fun x => max r ‖x‖)).prod := by
  induction s using Multiset.induction_on with
  | empty =>
    change G r (1 : K[X]) = 1
    rw [← C_1]
    unfold G
    rw [gaussNorm_C]
    exact norm_one
  | cons x s ih => simp [gmul hr, glinear hr, ih]

lemma groots {r : ℝ} (hr : 0 < r) (p : K[X]) :
    G r p = ‖p.leadingCoeff‖ * (p.roots.map (fun x => max r ‖x‖)).prod := by
  conv_lhs => rw [(IsAlgClosed.splits p).eq_prod_roots]
  rw [gmul hr, gprod hr]
  simp [G, NormedField.toAbsoluteValue]

lemma eroots (p : K[X]) (z : K) :
    ‖p.eval z‖ = ‖p.leadingCoeff‖ * (p.roots.map (fun x => ‖z-x‖)).prod := by
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots, norm_mul]
  congr 1
  generalize p.roots = s
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih => simp [norm_mul, ih]

lemma factor_bound {r : ℝ} {z x : K} (hz : ‖z‖ ≤ r) :
    ‖z-x‖ ≤ max r ‖x‖ := by
  simpa [dist_eq_norm] using (dist_triangle_max z 0 x).trans
    (max_le_max (by simpa [dist_eq_norm] using hz) (le_refl (dist 0 x)))

lemma factor_lt {r : ℝ} {z x : K} (hz : ‖z‖ ≤ r) :
    ‖z-x‖ < max r ‖x‖ ↔ ‖z-x‖ < r := by
  by_cases hx : ‖x‖ ≤ r
  · rw [max_eq_left hx]
  · have e : ‖z-x‖ = ‖x‖ := by
      have h := IsUltrametricDist.dist_eq_max_of_dist_ne_dist z 0 x
        (by simp [dist_eq_norm]; exact ne_of_lt (hz.trans_lt (lt_of_not_ge hx)))
      simpa [dist_eq_norm, max_eq_right (hz.trans (le_of_lt (lt_of_not_ge hx)))] using h
    rw [e, max_eq_right (le_of_lt (lt_of_not_ge hx))]
    simp [hx, not_lt_of_ge (le_of_lt (lt_of_not_ge hx))]

lemma multiset_compare {α : Type*} (s : Multiset α) (f g : α → ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f x) (hg : ∀ x ∈ s, 0 < g x) (h : ∀ x ∈ s, f x ≤ g x) :
    (s.map f).prod ≤ (s.map g).prod ∧
      ((s.map f).prod < (s.map g).prod ↔ ∃ x ∈ s, f x < g x) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    have hx := hf x (by simp)
    have gx := hg x (by simp)
    have hle := h x (by simp)
    have hh := ih (fun y hy => hf y (by simp [hy]))
      (fun y hy => hg y (by simp [hy])) (fun y hy => h y (by simp [hy]))
    have hpos : 0 < (s.map g).prod := Multiset.prod_pos (by
      intro y hy
      obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hy
      exact hg z (by simp [hz]))
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.mem_cons, exists_eq_or_imp]
    constructor
    · exact mul_le_mul hle hh.1 (Multiset.prod_map_nonneg (fun y hy => hf y (by simp [hy]))) gx.le
    · rw [← hh.2]
      constructor
      · intro ht
        by_contra! hn
        have e₁ : f x = g x := le_antisymm hle hn.1
        have e₂ : (s.map f).prod = (s.map g).prod := le_antisymm hh.1 hn.2
        rw [e₁,e₂] at ht
        exact (lt_irrefl _ ht)
      · rintro (ht | ht)
        · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hh.1 hx)
            (mul_lt_mul_of_pos_right ht hpos)
        · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle
            (Multiset.prod_map_nonneg (fun y hy => hf y (by simp [hy]))))
            (mul_lt_mul_of_pos_left ht gx)

lemma eval_bound {r : ℝ} (hr : 0 < r) (p : K[X]) {z : K} (hz : ‖z‖ ≤ r) :
    ‖p.eval z‖ ≤ G r p ∧
      (p ≠ 0 → (‖p.eval z‖ < G r p ↔ ∃ x ∈ p.roots, ‖z-x‖ < r)) := by
  rw [eroots, groots hr]
  have h := multiset_compare p.roots (fun x => ‖z-x‖) (fun x => max r ‖x‖)
    (fun _ _ => norm_nonneg _) (fun _ _ => hr.trans_le (le_max_left ..))
    (fun _ _ => factor_bound hz)
  refine ⟨mul_le_mul_of_nonneg_left h.1 (norm_nonneg _), fun hp => ?_⟩
  rw [mul_lt_mul_iff_right₀ (norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hp)), h.2]
  simp only [factor_lt hz]

lemma enlarge {r : ℝ} (s : Multiset K) (h : ∀ x ∈ s, r < ‖x‖) :
    ∃ t, r < t ∧ ∀ x ∈ s, t ≤ ‖x‖ := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨r+1, by linarith, by simp⟩
  | cons x s ih =>
    obtain ⟨t, ht, hst⟩ := ih (fun y hy => h y (by simp [hy]))
    exact ⟨min t ‖x‖, lt_min ht (h x (by simp)), by
      intro y hy
      rcases Multiset.mem_cons.mp hy with rfl | hy
      · exact min_le_right .. 
      · exact (min_le_left ..).trans (hst y hy)⟩

lemma root_inside {r : ℝ} (hr : 0 < r) (p : K[X]) (i : ℕ) (hi : 0 < i)
    (hR : 0 < G r p) (he : G r p = ‖p.coeff i‖ * r^i) :
    ∃ x ∈ p.roots, ‖x‖ ≤ r := by
  by_contra! hn
  obtain ⟨t, ht, hall⟩ := enlarge p.roots hn
  have eq : G t p = G r p := by
    rw [groots (hr.trans ht), groots hr]
    congr 2
    apply Multiset.map_congr rfl
    intro x hx
    rw [max_eq_right (hall x hx), max_eq_right (hn x hx).le]
  have hc : 0 < ‖p.coeff i‖ := by
    by_contra! h
    have e : ‖p.coeff i‖ = 0 := le_antisymm h (norm_nonneg _)
    simp [he, e] at hR
  have hh := coeff_le p (hr.trans ht).le i
  have hpow : r^i < t^i := pow_lt_pow_left₀ ht hr.le (Nat.ne_of_gt hi)
  rw [eq, he] at hh
  exact (not_lt_of_ge hh) (mul_lt_mul_of_pos_left hpow hc)

end OMA.P_mo_270821

open OMA.P_mo_270821

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_270821.main := by
  classical
  intro K _ _ _ _ a r hr φ
  by_cases h0 : r = 0
  · subst r
    refine ⟨φ.eval a, 0, le_rfl, by simp, fun B hB => ⟨{a}, by simp, by simp, by simp [Metric.ball_zero]⟩⟩
  by_cases hd : φ.natDegree = 0
  · have e := eq_C_of_natDegree_eq_zero hd
    refine ⟨φ.eval a, 0, le_rfl, ?_, fun B hB => ⟨∅, by simp, by simp [hd], ?_⟩⟩
    · rw [e]
      simp only [eval_C, Metric.closedBall_zero]
      exact Set.Nonempty.image_const ⟨a, Metric.mem_closedBall_self hr⟩ _
    · simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, Set.diff_empty, Metric.ball_zero]
      rw [e]
      simp only [eval_C, Metric.closedBall_zero]
      exact Set.Nonempty.image_const ⟨a, Metric.mem_closedBall_self hr⟩ _
  have hp : 0 < r := lt_of_le_of_ne hr (Ne.symm h0)
  let b := φ.eval a
  let P := φ.comp (X + C a)
  let Q := fun y : K => P - C y
  let R := G r (Q b)
  have deg (y : K) : (Q y).natDegree = φ.natDegree := by
    simp [Q, P, natDegree_sub_C, natDegree_comp, natDegree_X_add_C]
  have nz (y : K) : Q y ≠ 0 := by
    intro h
    exact hd (by simpa [h] using (deg y).symm)
  have hR : 0 < R := by
    have h := coeff_le (Q b) hr (Q b).natDegree
    exact lt_of_lt_of_le (mul_pos (norm_pos_iff.mpr (by simp [coeff_natDegree, nz])) (pow_pos hp _)) h
  obtain ⟨i, hi⟩ := attain (Q b) r
  have hcoeff0 : (Q b).coeff 0 = 0 := by
    simp [Q, P, b, coeff_zero_eq_eval_zero, eval_comp]
  have hip : 0 < i := by
    by_contra! h
    have e : i = 0 := by omega
    subst i
    simp [hcoeff0] at hi
    exact hR.ne' hi
  have same (y : K) (j : ℕ) (hj : j ≠ 0) : (Q y).coeff j = (Q b).coeff j := by
    simp [Q, coeff_sub, coeff_C, hj]
  have ev (y z : K) : (Q y).eval z = φ.eval (z+a) - y := by simp [Q, P, eval_comp]
  have gn (y : K) (hy : ‖y-b‖ ≤ R) : G r (Q y) = R := by
    apply le_antisymm
    · obtain ⟨j, hj⟩ := attain (Q y) r
      rw [hj]
      by_cases h : j = 0
      · subst j
        simpa [coeff_zero_eq_eval_zero, ev, norm_sub_rev, b] using hy
      · rw [same y j h]
        exact coeff_le (Q b) hr j
    · rw [show R = ‖(Q b).coeff i‖ * r^i from hi, ← same y i hip.ne']
      exact coeff_le (Q y) hr i
  have surj (y : K) (hy : ‖y-b‖ ≤ R) :
      ∃ z, ‖z‖ ≤ r ∧ φ.eval (z+a) = y := by
    obtain ⟨z, hz, hz'⟩ := root_inside hp (Q y) i hip (by rwa [gn y hy])
      (by rw [gn y hy, same y i hip.ne']; exact hi)
    refine ⟨z, hz', ?_⟩
    have e := (mem_roots (nz y)).mp hz
    simpa [IsRoot, ev, sub_eq_zero] using e
  have bound (x : K) (hx : ‖x-a‖ ≤ r) : ‖φ.eval x-b‖ ≤ R := by
    have h := (eval_bound hp (Q b) hx).1
    simpa [ev] using h
  have image : φ.eval '' Metric.closedBall a r = Metric.closedBall b R := by
    ext y
    simp only [Set.mem_image, Metric.mem_closedBall, dist_eq_norm]
    exact ⟨fun ⟨x,hx,e⟩ => e ▸ bound x hx, fun hy => by
      obtain ⟨z,hz,hz'⟩ := surj y hy
      exact ⟨z+a, by simpa using hz, hz'⟩⟩
  refine ⟨b, R, hR.le, image, fun B hB => ?_⟩
  let A := B.biUnion fun y => (((Q y).roots.toFinset.filter fun z => ‖z‖ ≤ r).image fun z => z+a)
  have memA (x : K) : x ∈ A ↔ ∃ y ∈ B, ∃ z ∈ (Q y).roots, ‖z‖ ≤ r ∧ z+a = x := by
    simp only [A, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Multiset.mem_toFinset, and_assoc]
  have hA : (↑A : Set K) ⊆ Metric.closedBall a r := by
    intro x hx
    obtain ⟨y,hy,z,hz,hz',rfl⟩ := (memA x).mp hx
    simpa [Metric.mem_closedBall, dist_eq_norm] using hz'
  refine ⟨A,hA, ?_, ?_⟩
  · intro _ h
    obtain ⟨y,hy⟩ := h
    have hy' : ‖y-b‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hB (show y ∈ (↑B : Set K) from hy)
    obtain ⟨z,hz,he⟩ := root_inside hp (Q y) i hip (by rwa [gn y hy'])
      (by rw [gn y hy', same y i hip.ne']; exact hi)
    exact ⟨z+a, (memA _).mpr ⟨y,hy,z,hz,he,rfl⟩⟩
  have pre (x : K) (hx : x ∈ Metric.closedBall a r) :
      (x ∈ ⋃ z ∈ A, Metric.ball z r) ↔ φ.eval x ∈ ⋃ y ∈ B, Metric.ball y R := by
    have hxn : ‖x-a‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    simp only [Set.mem_iUnion, Metric.mem_ball, dist_eq_norm]
    constructor
    · rintro ⟨w,hw,hwx⟩
      obtain ⟨y,hy,z,hz,hzr,rfl⟩ := (memA w).mp hw
      have hy' : ‖y-b‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hB (show y ∈ (↑B : Set K) from hy)
      have hh := (eval_bound hp (Q y) hxn).2 (nz y)
      rw [gn y hy'] at hh
      refine ⟨y,hy, ?_⟩
      simpa [ev] using hh.mpr ⟨z,hz,by convert hwx using 1 <;> congr 1 <;> ring⟩
    · rintro ⟨y,hy,hyx⟩
      have hy' : ‖y-b‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hB (show y ∈ (↑B : Set K) from hy)
      have hh := (eval_bound hp (Q y) hxn).2 (nz y)
      rw [gn y hy'] at hh
      obtain ⟨z,hz,hzx⟩ := hh.mp (by simpa [ev] using hyx)
      have hzr : ‖z‖ ≤ r := by
        have h := IsUltrametricDist.norm_add_le_max (x-a) (z-(x-a))
        rw [show x-a+(z-(x-a)) = z by ring, norm_sub_rev z] at h
        exact h.trans (max_le hxn hzx.le)
      exact ⟨z+a, (memA _).mpr ⟨y,hy,z,hz,hzr,rfl⟩, by convert hzx using 1 <;> congr 1 <;> ring⟩
  ext y
  constructor
  · rintro ⟨x,⟨hx,hn⟩,rfl⟩
    exact ⟨by rw [← image]; exact ⟨x,hx,rfl⟩, fun h => hn ((pre x hx).mpr h)⟩
  · rintro ⟨hy,hn⟩
    rw [← image] at hy
    obtain ⟨x,hx,rfl⟩ := hy
    exact ⟨x,⟨hx,fun h => hn ((pre x hx).mp h)⟩,rfl⟩
