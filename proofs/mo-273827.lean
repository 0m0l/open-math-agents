import OMAStatements.S_mo_273827
import Mathlib

namespace OMA.S_mo_273827.Aux

open OMA.S_mo_273827

private lemma den_pos_of_sq_le_one (t x : ℝ) (hx : x ^ 2 ≤ 1) :
    0 < Real.cosh t + Real.sinh t * x := by
  have h1 : Real.cosh t ^ 2 - Real.sinh t ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq t
  have hch : 0 < Real.cosh t := Real.cosh_pos t
  have hsq_lt : (Real.sinh t * x) ^ 2 < Real.cosh t ^ 2 := by
    have : Real.sinh t ^ 2 * x ^ 2 ≤ Real.sinh t ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left hx (sq_nonneg _)
    nlinarith
  by_contra hle
  push Not at hle
  nlinarith

private lemma boost_group (s t : ℝ) (x y : Mink 2) :
    boost 0 x = x ∧
    boost (s + t) x = boost s (boost t x) ∧
    minkForm 2 (boost t x) (boost t y) = minkForm 2 x y ∧
    (inH 2 x → inH 2 (boost t x)) ∧
    (inLight 2 x → inLight 2 (boost t x)) ∧
    (0 < x.1 → boostDisk t (proj 2 x) = proj 2 (boost t x)) := by
  have h0 : boost 0 x = x := by
    refine Prod.ext (by simp [boost]) ?_
    funext i; fin_cases i <;> simp [boost]
  have hadd : boost (s + t) x = boost s (boost t x) := by
    refine Prod.ext ?_ ?_
    · simp only [boost, Real.cosh_add, Real.sinh_add, Matrix.cons_val_zero]; ring
    · funext i; fin_cases i
      · simp only [boost, Real.cosh_add, Real.sinh_add, Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero]; ring
      · simp [boost, Fin.isValue, Fin.mk_one, Matrix.cons_val_one]
  have hform : ∀ u v : Mink 2, minkForm 2 (boost t u) (boost t v) = minkForm 2 u v := fun u v => by
    simp only [minkForm, boost, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 := Real.cosh_sq_sub_sinh_sq t
    linear_combination (u.2 0 * v.2 0 - u.1 * v.1) * h1
  have htime : ∀ z : Mink 2, minkForm 2 z z ≤ 0 → 0 < z.1 → 0 < (boost t z).1 := by
    intro z hmf hz1
    simp only [minkForm, Fin.sum_univ_two] at hmf
    have hsq : (z.2 0 / z.1) ^ 2 ≤ 1 := by
      have : z.2 0 ^ 2 ≤ z.1 ^ 2 := by nlinarith [sq_nonneg (z.2 1)]
      rw [div_pow, div_le_one (sq_pos_of_pos hz1)]; exact this
    have hp := den_pos_of_sq_le_one t (z.2 0 / z.1) hsq
    have heq : (boost t z).1 = z.1 * (Real.cosh t + Real.sinh t * (z.2 0 / z.1)) := by
      simp only [boost]; field_simp [hz1.ne']
    rw [heq]; exact mul_pos hz1 hp
  refine ⟨h0, hadd, hform x y,
    fun ⟨hm, h1⟩ => ⟨by rw [hform x x]; exact hm, htime x hm.le h1⟩,
    fun ⟨hm, h1⟩ => ⟨by rw [hform x x]; exact hm, htime x hm.le h1⟩,
    fun h1 => ?_⟩
  funext i; fin_cases i
  · simp only [boostDisk, proj, boost, Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero]
    field_simp [h1.ne']
  · simp only [boostDisk, proj, boost, Fin.isValue, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp [h1.ne']

private lemma proj_part (n : ℕ) :
    (∀ x : Mink n, inH n x → proj n x ∈ kleinDisk n) ∧
    (∀ u ∈ kleinDisk n, ∃ x : Mink n, inH n x ∧ proj n x = u) ∧
    (∀ x : Mink n, inLight n x → proj n x ∈ idealSphere n) ∧
    (∀ u ∈ idealSphere n, ∃ x : Mink n, inLight n x ∧ proj n x = u) ∧
    (∀ x y : Mink n, 0 < x.1 → 0 < y.1 →
      (proj n x = proj n y ↔ ∃ c : ℝ, 0 < c ∧ y = (c * x.1, c • x.2))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x ⟨hm, h1⟩
    simp only [minkForm] at hm
    simp only [kleinDisk, Set.mem_ofPred_eq, proj, div_pow, ← Finset.sum_div]
    rw [div_lt_one (sq_pos_of_pos h1)]
    have : ∑ i : Fin n, x.2 i ^ 2 < x.1 ^ 2 := by
      simp_rw [sq] at hm ⊢; linarith
    exact this
  · intro u hu
    refine ⟨(1, u), ⟨?_, zero_lt_one⟩, funext fun i => by simp [proj]⟩
    simp only [kleinDisk, Set.mem_ofPred_eq] at hu
    simp only [minkForm, one_mul]
    simp_rw [← sq]; linarith
  · intro x ⟨hm, h1⟩
    simp only [minkForm] at hm
    simp only [idealSphere, Set.mem_ofPred_eq, proj, div_pow, ← Finset.sum_div]
    rw [div_eq_one_iff_eq (sq_pos_of_pos h1).ne']
    simp_rw [sq] at hm ⊢; linarith
  · intro u hu
    refine ⟨(1, u), ⟨?_, zero_lt_one⟩, funext fun i => by simp [proj]⟩
    simp only [idealSphere, Set.mem_ofPred_eq] at hu
    simp only [minkForm, one_mul]
    simp_rw [← sq]; linarith
  · intro x y hx hy
    constructor
    · intro heq
      refine ⟨y.1 / x.1, div_pos hy hx, Prod.ext ?_ ?_⟩
      · field_simp [hx.ne']
      · funext i
        have hi := congrFun heq i
        simp only [proj] at hi
        change y.2 i = (y.1 / x.1) * x.2 i
        have : x.2 i * y.1 = y.2 i * x.1 := (div_eq_div_iff hx.ne' hy.ne').mp hi
        field_simp [hx.ne']; linarith
    · rintro ⟨c, hc, rfl⟩
      funext i; simp only [proj, Pi.smul_apply, smul_eq_mul]
      field_simp [hc.ne', hx.ne']

private lemma boost_free_on_disk (k : ℤ) (u : Fin 2 → ℝ) (hu : u ∈ kleinDisk 2)
    (hfix : boostDisk (k : ℝ) u = u) : k = 0 := by
  have hsq : u 0 ^ 2 < 1 := by
    simp only [kleinDisk, Set.mem_ofPred_eq, Fin.sum_univ_two] at hu
    nlinarith [sq_nonneg (u 1)]
  have hden := den_pos_of_sq_le_one (k : ℝ) (u 0) hsq.le
  have h0 := congrFun hfix 0
  simp only [boostDisk, Matrix.cons_val_zero] at h0
  have hm := (div_eq_iff hden.ne').mp h0
  have hsinh : Real.sinh (k : ℝ) * (1 - u 0 ^ 2) = 0 := by linarith
  have hs0 : Real.sinh (k : ℝ) = 0 := (mul_eq_zero.mp hsinh).resolve_right (by linarith)
  have hk0 : (k : ℝ) = 0 := Real.sinh_eq_zero.mp hs0
  exact_mod_cast hk0

private lemma boost_zero_eq (t : ℝ) : boostDisk t 0 = ![Real.tanh t, 0] := by
  funext i; fin_cases i
  · simp [boostDisk, Real.tanh_eq_sinh_div_cosh]
  · simp [boostDisk]

private lemma limit_set_eq :
    closure {u : Fin 2 → ℝ | ∃ k : ℤ, u = boostDisk (k : ℝ) 0} ∩ idealSphere 2 = limitPts := by
  ext u
  constructor
  · rintro ⟨hu_cl, hu_sph⟩
    have h1 : u 1 = 0 := by
      by_contra hne
      have hopen : IsOpen {v : Fin 2 → ℝ | v 1 ≠ 0} :=
        isOpen_ne.preimage (continuous_apply 1)
      have hmem : u ∈ {v : Fin 2 → ℝ | v 1 ≠ 0} := hne
      obtain ⟨w, hw_open, k, rfl⟩ := mem_closure_iff.mp hu_cl _ hopen hmem
      simp only [Set.mem_ofPred_eq, boost_zero_eq, Matrix.cons_val_one, Matrix.cons_val_zero] at hw_open
      exact hw_open rfl
    simp only [idealSphere, Set.mem_ofPred_eq, Fin.sum_univ_two, h1] at hu_sph
    have h0sq : u 0 ^ 2 = 1 := by linarith
    have h0 : u 0 = 1 ∨ u 0 = -1 := sq_eq_one_iff.mp h0sq
    simp only [limitPts, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases h0 with h | h
    · left; funext i; fin_cases i <;> simp [h, h1]
    · right; funext i; fin_cases i <;> simp [h, h1]
  · intro hu
    simp only [limitPts, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    have htanh_pos : Filter.Tendsto (fun n : ℕ => Real.tanh (n : ℝ)) Filter.atTop (nhds 1) := by
      have heq : ∀ n : ℕ, Real.tanh (n : ℝ) = (1 - Real.exp (-2 * (n : ℝ))) / (1 + Real.exp (-2 * (n : ℝ))) := by
        intro n
        rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
        have he : Real.exp (n : ℝ) ≠ 0 := (Real.exp_pos _).ne'
        have hneg : Real.exp (-(n : ℝ)) = Real.exp (-2 * (n : ℝ)) * Real.exp (n : ℝ) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hneg]; field_simp [he]
      simp_rw [heq]
      have hexp0 : Filter.Tendsto (fun n : ℕ => Real.exp (-2 * (n : ℝ))) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_natCast_atTop_atTop)
      have hnum : Filter.Tendsto (fun n : ℕ => 1 - Real.exp (-2 * (n : ℝ))) Filter.atTop (nhds 1) := by
        simpa using tendsto_const_nhds.sub hexp0
      have hden : Filter.Tendsto (fun n : ℕ => 1 + Real.exp (-2 * (n : ℝ))) Filter.atTop (nhds 1) := by
        simpa using tendsto_const_nhds.add hexp0
      have hdiv := hnum.div hden one_ne_zero
      rw [div_one] at hdiv
      exact hdiv
    rcases hu with rfl | rfl
    · refine ⟨?_, by simp [idealSphere, Fin.sum_univ_two]⟩
      have hseq : Filter.Tendsto (fun n : ℕ => boostDisk ((n : ℤ) : ℝ) 0) Filter.atTop (nhds ![1, 0]) := by
        rw [tendsto_pi_nhds]
        intro i; fin_cases i
        · simpa [boost_zero_eq] using htanh_pos
        · simpa [boost_zero_eq] using (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop (nhds 0))
      exact mem_closure_of_tendsto hseq (Filter.Eventually.of_forall fun n => ⟨(n : ℤ), rfl⟩)
    · refine ⟨?_, by simp [idealSphere, Fin.sum_univ_two]⟩
      have hseq : Filter.Tendsto (fun n : ℕ => boostDisk ((-(n : ℤ)) : ℝ) 0) Filter.atTop (nhds ![-1, 0]) := by
        rw [tendsto_pi_nhds]
        intro i; fin_cases i
        · simpa [boost_zero_eq, Real.tanh_neg] using htanh_pos.neg
        · convert (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop (nhds 0)) using 1
          · ext n; simp [boost_zero_eq]
          · simp
      exact mem_closure_of_tendsto hseq (Filter.Eventually.of_forall fun n => ⟨-(n : ℤ), by push_cast; rfl⟩)

private lemma ord_iff (u : idealSphere 2) : u.1 ∉ limitPts ↔ u.1 1 ≠ 0 := by
  simp only [limitPts, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hnot h1
    have hs := u.2
    simp only [idealSphere, Set.mem_ofPred_eq, Fin.sum_univ_two, h1] at hs
    rcases sq_eq_one_iff.mp (by linarith : u.1 0 ^ 2 = 1) with h0 | h0
    · exact hnot (Or.inl (funext fun i => by fin_cases i <;> simp [h0, h1]))
    · exact hnot (Or.inr (funext fun i => by fin_cases i <;> simp [h0, h1]))
  · rintro hne (h | h)
    · exact hne (by simpa using congrFun h 1)
    · exact hne (by simpa using congrFun h 1)

private noncomputable def rapidity (u : ordSet) : ℝ :=
  (1 / 2 : ℝ) * Real.log ((1 + u.1.1 0) / (1 - u.1.1 0))

private lemma u0_abs_lt_one (u : ordSet) : -1 < u.1.1 0 ∧ u.1.1 0 < 1 := by
  have h1 : u.1.1 1 ≠ 0 := (ord_iff u.1).mp u.2
  have hs := u.1.2
  simp only [idealSphere, Set.mem_ofPred_eq, Fin.sum_univ_two] at hs
  have hsq : u.1.1 0 ^ 2 < 1 := by nlinarith [sq_pos_of_ne_zero h1]
  exact ⟨by nlinarith, by nlinarith⟩

private lemma rapidity_boost (t : ℝ) (u : ordSet) (v : ordSet)
    (hv : v.1.1 = boostDisk t u.1.1) : rapidity v = rapidity u + t := by
  have ⟨hm1, h1⟩ := u0_abs_lt_one u
  have hp1 : 0 < 1 + u.1.1 0 := by linarith
  have hp2 : 0 < 1 - u.1.1 0 := by linarith
  have hden := den_pos_of_sq_le_one t (u.1.1 0) (by nlinarith)
  have hv0 : v.1.1 0 = (Real.sinh t + Real.cosh t * u.1.1 0) / (Real.cosh t + Real.sinh t * u.1.1 0) := by
    simpa [boostDisk] using congrFun hv 0
  have hratio : (1 + v.1.1 0) / (1 - v.1.1 0) = Real.exp (2 * t) * ((1 + u.1.1 0) / (1 - u.1.1 0)) := by
    rw [hv0]
    have hsum1 : Real.cosh t + Real.sinh t = Real.exp t := Real.cosh_add_sinh t
    have hsub1 : Real.cosh t - Real.sinh t = Real.exp (-t) := Real.cosh_sub_sinh t
    have hnum : 1 + (Real.sinh t + Real.cosh t * u.1.1 0) / (Real.cosh t + Real.sinh t * u.1.1 0) =
        Real.exp t * (1 + u.1.1 0) / (Real.cosh t + Real.sinh t * u.1.1 0) := by
      have : (Real.cosh t + Real.sinh t * u.1.1 0) + (Real.sinh t + Real.cosh t * u.1.1 0) = Real.exp t * (1 + u.1.1 0) := by rw [← hsum1]; ring
      field_simp [hden.ne']; linarith
    have hden' : 1 - (Real.sinh t + Real.cosh t * u.1.1 0) / (Real.cosh t + Real.sinh t * u.1.1 0) =
        Real.exp (-t) * (1 - u.1.1 0) / (Real.cosh t + Real.sinh t * u.1.1 0) := by
      field_simp [hden.ne']; rw [← hsub1]; ring
    rw [hnum, hden']
    have hexp_ne : Real.exp (-t) ≠ 0 := (Real.exp_pos _).ne'
    have hexp2 : Real.exp t / Real.exp (-t) = Real.exp (2 * t) := by
      rw [← Real.exp_sub]; congr 1; ring
    calc (Real.exp t * (1 + u.1.1 0) / (Real.cosh t + Real.sinh t * u.1.1 0)) /
          (Real.exp (-t) * (1 - u.1.1 0) / (Real.cosh t + Real.sinh t * u.1.1 0))
        = (Real.exp t / Real.exp (-t)) * ((1 + u.1.1 0) / (1 - u.1.1 0)) := by
          field_simp [hden.ne', hp2.ne', hexp_ne]; exact div_self (by linarith [hden])
      _ = Real.exp (2 * t) * ((1 + u.1.1 0) / (1 - u.1.1 0)) := by rw [hexp2]
  unfold rapidity
  rw [hratio, Real.log_mul (Real.exp_pos _).ne' (div_pos hp1 hp2).ne', Real.log_exp]
  ring

private lemma boost_from_rapidity (t : ℝ) (u : ordSet) (v : ordSet)
    (hsgn : (0 < u.1.1 1) ↔ (0 < v.1.1 1))
    (hrap : rapidity v = rapidity u + t) :
    v.1.1 = boostDisk t u.1.1 := by
  have ⟨hm1, h1⟩ := u0_abs_lt_one u
  have ⟨vm1, v1⟩ := u0_abs_lt_one v
  have hp1 : 0 < 1 + u.1.1 0 := by linarith
  have hp2 : 0 < 1 - u.1.1 0 := by linarith
  have hvp1 : 0 < 1 + v.1.1 0 := by linarith
  have hvp2 : 0 < 1 - v.1.1 0 := by linarith
  have hden := den_pos_of_sq_le_one t (u.1.1 0) (by nlinarith)
  let w : Fin 2 → ℝ := boostDisk t u.1.1
  have hw_sph : w ∈ idealSphere 2 := by
    have hs := u.1.2
    simp only [idealSphere, Set.mem_ofPred_eq, Fin.sum_univ_two] at hs ⊢
    simp only [w, boostDisk, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hch := Real.cosh_sq_sub_sinh_sq t
    field_simp [hden.ne']
    nlinarith
  have hw_ord : w ∉ limitPts := by
    rw [ord_iff ⟨w, hw_sph⟩]
    simp only [w, boostDisk, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact div_ne_zero ((ord_iff u.1).mp u.2) hden.ne'
  have hw_rap : rapidity ⟨⟨w, hw_sph⟩, hw_ord⟩ = rapidity v := by
    rw [rapidity_boost t u ⟨⟨w, hw_sph⟩, hw_ord⟩ rfl, hrap]
  have hlog_eq : Real.log ((1 + w 0) / (1 - w 0)) = Real.log ((1 + v.1.1 0) / (1 - v.1.1 0)) := by
    unfold rapidity at hw_rap; linarith
  have ⟨wm1, w1⟩ := u0_abs_lt_one ⟨⟨w, hw_sph⟩, hw_ord⟩
  have hratio_eq : (1 + w 0) / (1 - w 0) = (1 + v.1.1 0) / (1 - v.1.1 0) :=
    Real.log_injOn_pos (Set.mem_Ioi.mpr (div_pos (by linarith) (by linarith))) (Set.mem_Ioi.mpr (div_pos hvp1 hvp2)) hlog_eq
  have h0_eq : v.1.1 0 = w 0 := by
    have := (div_eq_div_iff (by linarith : 1 - w 0 ≠ 0) hvp2.ne').mp hratio_eq
    linarith
  have h1_sq : v.1.1 1 ^ 2 = w 1 ^ 2 := by
    have hv_s := v.1.2; have hw_s := hw_sph
    simp only [idealSphere, Set.mem_ofPred_eq, Fin.sum_univ_two] at hv_s hw_s
    rw [h0_eq] at hv_s; linarith
  have hw1_sgn : 0 < u.1.1 1 ↔ 0 < w 1 := by
    simp only [w, boostDisk, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact (div_pos_iff_of_pos_right hden).symm
  have h1_eq : v.1.1 1 = w 1 := by
    have hvne : v.1.1 1 ≠ 0 := (ord_iff v.1).mp v.2
    have hwne : w 1 ≠ 0 := (ord_iff ⟨w, hw_sph⟩).mp hw_ord
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1_sq with h | h
    · exact h
    · exfalso
      have hs : 0 < v.1.1 1 ↔ 0 < w 1 := hsgn.symm.trans hw1_sgn
      have hpos : 0 < v.1.1 1 ∨ v.1.1 1 < 0 := lt_or_gt_of_ne hvne |>.symm
      rcases hpos with hp | hn
      · have := hs.mp hp; linarith
      · have hnw : ¬0 < w 1 := fun hpw => absurd (hs.mpr hpw) (not_lt.mpr hn.le)
        have : w 1 < 0 := lt_of_le_of_ne (not_lt.mp hnw) hwne
        linarith
  funext i; fin_cases i
  · exact h0_eq
  · exact h1_eq

private lemma cyl_homeo : Nonempty (cylBoundary ≃ₜ Bool × AddCircle (1 : ℝ)) := by
  let toFun0 : ordSet → Bool × AddCircle (1 : ℝ) :=
    fun u => (decide (0 < u.1.1 1), (rapidity u : AddCircle (1 : ℝ)))
  have hcont0 : Continuous toFun0 := by
    refine Continuous.prodMk ?_ ?_
    · rw [continuous_discrete_rng]
      intro b
      cases b
      · have hset : (fun u : ordSet => decide (0 < u.1.1 1)) ⁻¹' {false} =
            {u : ordSet | u.1.1 1 < 0} := by
          ext u; simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_false_iff_not,
            not_lt, Set.mem_ofPred_eq]
          exact ⟨fun h => lt_of_le_of_ne h ((ord_iff u.1).mp u.2), le_of_lt⟩
        rw [hset]
        exact isOpen_lt ((continuous_apply 1 : Continuous fun p : Fin 2 → ℝ => p 1).comp (continuous_subtype_val.comp continuous_subtype_val)) continuous_const
      · have hset : (fun u : ordSet => decide (0 < u.1.1 1)) ⁻¹' {true} =
            {u : ordSet | 0 < u.1.1 1} := by
          ext u; simp
        rw [hset]
        exact isOpen_lt continuous_const ((continuous_apply 1 : Continuous fun p : Fin 2 → ℝ => p 1).comp (continuous_subtype_val.comp continuous_subtype_val))
    · have hrap_cont : Continuous rapidity := by
        unfold rapidity
        have h0c : Continuous (fun u : ordSet => u.1.1 0) :=
          (continuous_apply 0).comp (continuous_subtype_val.comp continuous_subtype_val)
        have hdiv : Continuous (fun u : ordSet => (1 + u.1.1 0) / (1 - u.1.1 0)) :=
          (continuous_const.add h0c).div (continuous_const.sub h0c) fun u => by
            have := (u0_abs_lt_one u).2; linarith
        exact continuous_const.mul (hdiv.log fun u => by
          have ⟨hm, h1⟩ := u0_abs_lt_one u
          exact (div_pos (by linarith) (by linarith)).ne')
      exact (QuotientAddGroup.continuous_mk : Continuous (fun r : ℝ => (r : AddCircle (1 : ℝ)))).comp hrap_cont
  have hwd : ∀ u v : ordSet, ordSetoid.r u v → toFun0 u = toFun0 v := by
    rintro u v ⟨k, hk⟩
    have hden := den_pos_of_sq_le_one (k : ℝ) (u.1.1 0) (by
      have ⟨hm, h1⟩ := u0_abs_lt_one u; nlinarith)
    have hsgn : 0 < u.1.1 1 ↔ 0 < v.1.1 1 := by
      have hv1 : v.1.1 1 = u.1.1 1 / (Real.cosh (k : ℝ) + Real.sinh (k : ℝ) * u.1.1 0) := by
        simpa [boostDisk] using congrFun hk 1
      rw [hv1, div_pos_iff_of_pos_right hden]
    refine Prod.ext (by simp [toFun0, hsgn]) ?_
    change ((rapidity u : ℝ) : AddCircle (1 : ℝ)) = ((rapidity v : ℝ) : AddCircle (1 : ℝ))
    rw [rapidity_boost (k : ℝ) u v hk]
    symm
    rw [QuotientAddGroup.eq_iff_sub_mem]
    simp only [AddSubgroup.mem_zmultiples_iff]
    exact ⟨k, by simp⟩
  let toCyl : cylBoundary → Bool × AddCircle (1 : ℝ) := Quotient.lift toFun0 hwd
  have hcont_to : Continuous toCyl := hcont0.quotient_lift hwd
  let invBase : Bool × ℝ → ordSet := fun ⟨b, t⟩ =>
    let u0 := Real.tanh t
    let u1 := if b then (Real.cosh t)⁻¹ else -(Real.cosh t)⁻¹
    ⟨⟨![u0, u1], by
      simp only [idealSphere, Set.mem_ofPred_eq, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, u0, u1]
      have hch := Real.cosh_pos t
      have h1 := Real.cosh_sq_sub_sinh_sq t
      rw [Real.tanh_eq_sinh_div_cosh]
      have hsq1 : Real.sinh t ^ 2 + 1 = Real.cosh t ^ 2 := by linarith
      have hs : (Real.sinh t / Real.cosh t) ^ 2 + ((Real.cosh t)⁻¹) ^ 2 = 1 := by
        rw [div_pow, inv_pow, ← one_div, ← add_div, hsq1, div_self (pow_ne_zero 2 hch.ne')]
      cases b <;> simpa using hs⟩,
     by
       rw [ord_iff ⟨![u0, u1], by
         simp only [idealSphere, Set.mem_ofPred_eq, Fin.sum_univ_two, Matrix.cons_val_zero,
           Matrix.cons_val_one, u0, u1]
         have hch := Real.cosh_pos t
         have h1 := Real.cosh_sq_sub_sinh_sq t
         rw [Real.tanh_eq_sinh_div_cosh]
         have hsq1 : Real.sinh t ^ 2 + 1 = Real.cosh t ^ 2 := by linarith
         have hs : (Real.sinh t / Real.cosh t) ^ 2 + ((Real.cosh t)⁻¹) ^ 2 = 1 := by
           rw [div_pow, inv_pow, ← one_div, ← add_div, hsq1, div_self (pow_ne_zero 2 hch.ne')]
         cases b <;> simpa using hs⟩]
       simp only [Matrix.cons_val_one, Matrix.cons_val_zero, u1]
       cases b <;> simp [(Real.cosh_pos t).ne']⟩
  have hrap_inv : ∀ b t, rapidity (invBase (b, t)) = t := by
    intro b t
    unfold rapidity invBase
    simp only [Matrix.cons_val_zero]
    rw [Real.tanh_eq_sinh_div_cosh]
    have hch := Real.cosh_pos t
    have hsum1 := Real.cosh_add_sinh t
    have hsub1 := Real.cosh_sub_sinh t
    have hrat : (1 + Real.sinh t / Real.cosh t) / (1 - Real.sinh t / Real.cosh t) = Real.exp (2 * t) := by
      have h1 : 1 + Real.sinh t / Real.cosh t = Real.exp t / Real.cosh t := by
        field_simp [hch.ne']; rw [← hsum1]
      have h2 : 1 - Real.sinh t / Real.cosh t = Real.exp (-t) / Real.cosh t := by
        field_simp [hch.ne']; rw [← hsub1]
      rw [h1, h2]
      field_simp [hch.ne', (Real.exp_pos (-t)).ne']
      rw [← Real.exp_add]; congr 1; ring
    rw [hrat, Real.log_exp]; ring
  have hinv_cont_base : Continuous (fun p : Bool × ℝ => Quotient.mk ordSetoid (invBase p)) := by
    rw [continuous_prod_of_discrete_left]
    intro b
    refine continuous_quot_mk.comp (Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _)
    rw [continuous_pi_iff]
    intro i; fin_cases i
    · change Continuous (fun t : ℝ => Real.tanh t)
      simp_rw [Real.tanh_eq_sinh_div_cosh]
      exact Real.continuous_sinh.div Real.continuous_cosh fun t => (Real.cosh_pos t).ne'
    · change Continuous (fun t : ℝ => if b then (Real.cosh t)⁻¹ else -(Real.cosh t)⁻¹)
      have hinv : Continuous (fun t : ℝ => (Real.cosh t)⁻¹) :=
        Real.continuous_cosh.inv₀ fun t => (Real.cosh_pos t).ne'
      cases b
      · exact hinv.neg
      · simpa using hinv
  have hinv_wd : ∀ (b : Bool) (t1 t2 : ℝ),
      (t1 : AddCircle (1 : ℝ)) = (t2 : AddCircle (1 : ℝ)) →
      Quotient.mk ordSetoid (invBase (b, t1)) = Quotient.mk ordSetoid (invBase (b, t2)) := by
    intro b t1 t2 ht
    rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff] at ht
    obtain ⟨k, hk⟩ := ht
    have hdiff : t2 = t1 + ((-k : ℤ) : ℝ) := by
      simp only [zsmul_eq_mul, mul_one, Int.cast_neg] at hk ⊢; linarith
    apply Quotient.sound
    refine ⟨-k, boost_from_rapidity ((-k : ℤ) : ℝ) (invBase (b, t1)) (invBase (b, t2)) ?_ ?_⟩
    · simp only [invBase, Matrix.cons_val_one, Matrix.cons_val_zero]
      cases b <;> simp [Real.cosh_pos, (Real.cosh_pos _).le, not_lt.mpr (Real.cosh_pos _).le]
    · rw [hrap_inv, hrap_inv, hdiff]
  let fromCyl : Bool × AddCircle (1 : ℝ) → cylBoundary := fun ⟨b, θ⟩ =>
    Quotient.liftOn' θ (fun t => Quotient.mk ordSetoid (invBase (b, t)))
      fun t1 t2 h => hinv_wd b t1 t2 (Quotient.sound h)
  have hcont_from : Continuous fromCyl := by
    rw [continuous_prod_of_discrete_left]
    intro b
    exact (hinv_cont_base.comp (continuous_const.prodMk continuous_id)).quotient_lift _
  refine ⟨{ toFun := toCyl
            invFun := fromCyl
            left_inv := fun q => Quotient.inductionOn q fun u => by
              change Quotient.mk ordSetoid (invBase (decide (0 < u.1.1 1), rapidity u)) = Quotient.mk ordSetoid u
              apply Quotient.sound
              refine ⟨0, ?_⟩
              have h0 := boost_from_rapidity 0 (invBase (decide (0 < u.1.1 1), rapidity u)) u ?_ ?_
              · simpa [boostDisk] using h0
              · simp only [invBase, Matrix.cons_val_one, Matrix.cons_val_zero]
                by_cases hp : 0 < u.1.1 1
                · simp [hp, Real.cosh_pos]
                · have hn : u.1.1 1 < 0 := lt_of_le_of_ne (not_lt.mp hp) ((ord_iff u.1).mp u.2)
                  simp [hp, (Real.cosh_pos _).le, not_lt.mpr hn.le]
              · rw [hrap_inv, add_zero]
            right_inv := fun ⟨b, θ⟩ => Quotient.inductionOn' θ fun t => by
              change (decide (0 < (invBase (b, t)).1.1 1), (rapidity (invBase (b, t)) : AddCircle (1 : ℝ))) = (b, (t : AddCircle (1 : ℝ)))
              refine Prod.ext ?_ (by rw [hrap_inv])
              simp only [invBase, Matrix.cons_val_one, Matrix.cons_val_zero]
              cases b <;> simp [Real.cosh_pos, (Real.cosh_pos _).le, not_lt.mpr (Real.cosh_pos _).le]
            continuous_toFun := hcont_to
            continuous_invFun := hcont_from }⟩

private lemma sphere2_connected : ConnectedSpace (idealSphere 2) := by
  have hne : Nonempty (idealSphere 2) := ⟨⟨![1, 0], by simp [idealSphere, Fin.sum_univ_two]⟩⟩
  let γ : ℝ → idealSphere 2 := fun θ =>
    ⟨![Real.cos θ, Real.sin θ], by
      simp [idealSphere, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]⟩
  have hγ_cont : Continuous γ := by
    refine Continuous.subtype_mk ?_ _
    rw [continuous_pi_iff]
    intro i; fin_cases i
    · exact Real.continuous_cos
    · exact Real.continuous_sin
  have hsurj : Function.Surjective γ := by
    intro ⟨u, hu⟩
    simp only [idealSphere, Set.mem_ofPred_eq, Fin.sum_univ_two] at hu
    let z : ℂ := ⟨u 0, u 1⟩
    have hz : ‖z‖ = 1 := by
      have hsq : ‖z‖ ^ 2 = 1 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simpa [z, sq] using hu
      nlinarith [norm_nonneg z]
    refine ⟨z.arg, Subtype.ext (funext fun i => ?_)⟩
    fin_cases i
    · change Real.cos z.arg = u 0
      rw [Complex.cos_arg (by intro h0; simp [h0] at hz), hz, div_one]
    · change Real.sin z.arg = u 1
      rw [Complex.sin_arg, hz, div_one]
  exact hsurj.connectedSpace hγ_cont

end OMA.S_mo_273827.Aux

open OMA.S_mo_273827 OMA.S_mo_273827.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_273827.main := by
  obtain ⟨hhomeo⟩ := cyl_homeo
  have hnot_conn : ¬ ConnectedSpace cylBoundary := by
    intro hc
    haveI : ConnectedSpace (Bool × AddCircle (1 : ℝ)) := hhomeo.surjective.connectedSpace hhomeo.continuous
    haveI : ConnectedSpace Bool := (Prod.fst_surjective (α := Bool) (β := AddCircle (1 : ℝ))).connectedSpace continuous_fst
    exact absurd (isPreconnected_univ (α := Bool)) (by
      intro hpre
      have := hpre {true} {false} (isOpen_discrete _) (isOpen_discrete _)
        (fun b _ => by cases b <;> simp)
        ⟨true, trivial, rfl⟩ ⟨false, trivial, rfl⟩
      rcases this with ⟨b, _, h1, h2⟩
      simp at h1 h2; exact absurd (h1.symm.trans h2) (by decide))
  refine ⟨fun n _ => proj_part n, boost_group, boost_free_on_disk, limit_set_eq, ord_iff,
    ⟨hhomeo⟩, sphere2_connected, hnot_conn, ?_, ?_⟩
  · rintro ⟨e⟩
    haveI : ConnectedSpace (idealSphere 2) := sphere2_connected
    exact hnot_conn (e.symm.surjective.connectedSpace e.symm.continuous)
  · intro n
    refine ⟨{ toFun := Quotient.lift id (fun a b h => h)
              invFun := Quotient.mk ⊥
              left_inv := fun q => Quotient.inductionOn q fun _ => rfl
              right_inv := fun _ => rfl
              continuous_toFun := continuous_id.quotient_lift _
              continuous_invFun := continuous_quot_mk }⟩
