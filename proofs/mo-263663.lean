import OMAStatements.S_mo_263663
import Mathlib

open MeasureTheory OMA.S_mo_263663

private lemma normSq_pos {n : ℕ} {p : Fin (n + 1) → ℝ} (hp : p ≠ 0) : 0 < normSq n p := by
  have hex : ∃ j : Fin (n + 1), p j ≠ 0 := by
    by_contra h; push Not at h; exact hp (funext h)
  rcases hex with ⟨j, hj⟩
  exact Finset.sum_pos' (fun i _ => mul_self_nonneg _) ⟨j, Finset.mem_univ j, mul_self_pos.mpr hj⟩

private lemma vecNorm_pos {n : ℕ} {p : Fin (n + 1) → ℝ} (hp : p ≠ 0) : 0 < vecNorm n p :=
  Real.sqrt_pos.mpr (normSq_pos hp)

private lemma vecNorm_sq {n : ℕ} (p : Fin (n + 1) → ℝ) : vecNorm n p ^ 2 = normSq n p :=
  Real.sq_sqrt (by unfold normSq dot; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

private lemma geo_invariants {n : ℕ} (t : ℝ) {q p : Fin (n + 1) → ℝ}
    (hqp : inTSphere n q p) (hp : p ≠ 0) :
    inTSphere n (geoQ n t q p) (geoP n t q p) ∧ vecNorm n (geoP n t q p) = vecNorm n p := by
  set r := vecNorm n p
  have hr : 0 < r := vecNorm_pos hp
  have hr_ne : r ≠ 0 := hr.ne'
  have hrsq : normSq n p = r ^ 2 := (vecNorm_sq p).symm
  have hqq : normSq n q = 1 := hqp.1
  have hqpd : dot n q p = 0 := hqp.2
  have hpq : dot n p q = 0 := by
    rw [dot, ← hqpd, dot]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hq' : normSq n (geoQ n t q p) = 1 := by
    simp only [normSq, dot, geoQ]
    have hexp : ∀ j : Fin (n + 1),
        (Real.cos t * q j + Real.sin t * (p j / r)) * (Real.cos t * q j + Real.sin t * (p j / r)) =
        Real.cos t ^ 2 * (q j * q j) + (2 * Real.cos t * Real.sin t / r) * (q j * p j) +
        (Real.sin t ^ 2 / r ^ 2) * (p j * p j) := fun j => by field_simp [hr_ne]; ring
    rw [Finset.sum_congr rfl fun j _ => hexp j]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    change Real.cos t ^ 2 * normSq n q + (2 * Real.cos t * Real.sin t / r) * dot n q p +
        (Real.sin t ^ 2 / r ^ 2) * normSq n p = 1
    rw [hqq, hqpd, hrsq]; field_simp [hr_ne]
    nlinarith [Real.sin_sq_add_cos_sq t]
  have hd' : dot n (geoQ n t q p) (geoP n t q p) = 0 := by
    simp only [dot, geoQ, geoP]
    have hexp : ∀ j : Fin (n + 1),
        (Real.cos t * q j + Real.sin t * (p j / r)) * (-r * Real.sin t * q j + Real.cos t * p j) =
        (-r * Real.cos t * Real.sin t) * (q j * q j) +
        (Real.cos t ^ 2 - Real.sin t ^ 2) * (q j * p j) +
        (Real.sin t * Real.cos t / r) * (p j * p j) := fun j => by field_simp [hr_ne]; ring
    rw [Finset.sum_congr rfl fun j _ => hexp j]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    change (-r * Real.cos t * Real.sin t) * normSq n q +
        (Real.cos t ^ 2 - Real.sin t ^ 2) * dot n q p +
        (Real.sin t * Real.cos t / r) * normSq n p = 0
    rw [hqq, hqpd, hrsq]; field_simp [hr_ne]; ring
  have hpsq : normSq n (geoP n t q p) = r ^ 2 := by
    simp only [normSq, dot, geoP]
    have hexp : ∀ j : Fin (n + 1),
        (-r * Real.sin t * q j + Real.cos t * p j) * (-r * Real.sin t * q j + Real.cos t * p j) =
        (r ^ 2 * Real.sin t ^ 2) * (q j * q j) +
        (-2 * r * Real.sin t * Real.cos t) * (q j * p j) +
        Real.cos t ^ 2 * (p j * p j) := fun j => by ring
    rw [Finset.sum_congr rfl fun j _ => hexp j]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    change (r ^ 2 * Real.sin t ^ 2) * normSq n q +
        (-2 * r * Real.sin t * Real.cos t) * dot n q p +
        Real.cos t ^ 2 * normSq n p = r ^ 2
    rw [hqq, hqpd, hrsq]
    nlinarith [Real.sin_sq_add_cos_sq t]
  exact ⟨⟨hq', hd'⟩, by rw [vecNorm, hpsq, Real.sqrt_sq hr.le]⟩

private lemma hasDerivAt_dot_zero {n : ℕ} (u v : ℝ → Fin (n + 1) → ℝ) (s : ℝ)
    (hu : ∀ j, DifferentiableAt ℝ (fun t => u t j) s)
    (hv : ∀ j, DifferentiableAt ℝ (fun t => v t j) s)
    (hc : ∀ t, dot n (u t) (v t) = dot n (u s) (v s)) :
    (∑ j : Fin (n + 1), deriv (fun t => u t j) s * v s j) +
    (∑ j : Fin (n + 1), u s j * deriv (fun t => v t j) s) = 0 := by
  have hsum : HasDerivAt (fun t => dot n (u t) (v t))
      (∑ j : Fin (n + 1), (deriv (fun t => u t j) s * v s j + u s j * deriv (fun t => v t j) s)) s :=
    HasDerivAt.fun_sum fun j _ => (hu j).hasDerivAt.mul (hv j).hasDerivAt
  have h0 : HasDerivAt (fun t => dot n (u t) (v t)) 0 s := by
    have : (fun t => dot n (u t) (v t)) = fun _ => dot n (u s) (v s) := funext hc
    rw [this]; exact hasDerivAt_const s _
  have heq := hsum.unique h0
  rwa [Finset.sum_add_distrib] at heq

private lemma hasDerivAt_vecNorm {n : ℕ} (p : ℝ → Fin (n + 1) → ℝ) (s : ℝ)
    (hp : p s ≠ 0) (hd : ∀ j, DifferentiableAt ℝ (fun t => p t j) s) :
    HasDerivAt (fun t => vecNorm n (p t))
      ((∑ j : Fin (n + 1), p s j * deriv (fun t => p t j) s) / vecNorm n (p s)) s := by
  have hns : HasDerivAt (fun t => normSq n (p t))
      (2 * ∑ j : Fin (n + 1), p s j * deriv (fun t => p t j) s) s := by
    have h := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) => (hd j).hasDerivAt.mul (hd j).hasDerivAt
    exact h.congr_deriv (by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring)
  have hsq := hns.sqrt (normSq_pos hp).ne'
  exact hsq.congr_deriv (by simp only [vecNorm]; ring)

theorem OMA.solution : type_of% @OMA.S_mo_263663.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Normalized cogeodesic flow
    intro n s t q p hqp hp
    have hinv := geo_invariants t hqp hp
    have hr_pos : 0 < vecNorm n p := vecNorm_pos hp
    have hr_ne : vecNorm n p ≠ 0 := hr_pos.ne'
    have hgrpQ : geoQ n s (geoQ n t q p) (geoP n t q p) = geoQ n (s + t) q p := by
      ext j; simp only [geoQ, geoP, hinv.2, Real.cos_add, Real.sin_add]
      field_simp [hr_ne]; ring
    have hgrpP : geoP n s (geoQ n t q p) (geoP n t q p) = geoP n (s + t) q p := by
      ext j; simp only [geoQ, geoP, hinv.2, Real.cos_add, Real.sin_add]
      field_simp [hr_ne]; ring
    refine ⟨hinv.1, hinv.2, ?_, ?_, hgrpQ, hgrpP, ?_, ?_, ?_, ?_, ?_⟩
    · ext j; simp [geoQ]
    · ext j; simp [geoP]
    · intro j; constructor
      · rw [hinv.2]
        have h := ((Real.hasDerivAt_cos t).mul_const (q j)).add
          ((Real.hasDerivAt_sin t).mul_const (p j / vecNorm n p))
        exact h.congr_deriv (by simp only [geoP]; field_simp [hr_ne])
      · rw [hinv.2]
        have h := ((Real.hasDerivAt_sin t).const_mul (-vecNorm n p) |>.mul_const (q j)).add
          ((Real.hasDerivAt_cos t).mul_const (p j))
        exact h.congr_deriv (by simp only [geoQ]; field_simp [hr_ne]; ring)
    · ext j; simp [geoQ, Real.cos_pi, Real.sin_pi]
    · ext j; simp [geoP, Real.cos_pi, Real.sin_pi]
    · ext j; simp [geoQ, Real.cos_two_pi, Real.sin_two_pi]
    · ext j; simp [geoP, Real.cos_two_pi, Real.sin_two_pi]
  · -- (2) Exact Liouville 1-form transformation
    intro n q p θ s hqp hps hdq hdp hdθ
    set r := vecNorm n (p s)
    have hr_pos : 0 < r := vecNorm_pos hps
    have hr_ne : r ≠ 0 := hr_pos.ne'
    have hqq_d : ∑ j : Fin (n + 1), q s j * deriv (fun u => q u j) s = 0 := by
      have h := hasDerivAt_dot_zero q q s hdq hdq (fun u => by change normSq n (q u) = normSq n (q s); rw [(hqp u).1, (hqp s).1])
      have hcomm : (∑ j : Fin (n + 1), deriv (fun u => q u j) s * q s j) =
          ∑ j : Fin (n + 1), q s j * deriv (fun u => q u j) s :=
        Finset.sum_congr rfl fun j _ => mul_comm _ _
      linarith
    have hqp_d : (∑ j : Fin (n + 1), deriv (fun u => q u j) s * p s j) +
        (∑ j : Fin (n + 1), q s j * deriv (fun u => p u j) s) = 0 :=
      hasDerivAt_dot_zero q p s hdq hdp (fun u => by rw [(hqp u).2, (hqp s).2])
    have hr_hd := hasDerivAt_vecNorm p s hps hdp
    have hu_hd : ∀ j : Fin (n + 1), HasDerivAt (fun u => p u j / vecNorm n (p u))
        ((deriv (fun u => p u j) s * r - p s j * deriv (fun u => vecNorm n (p u)) s) / r ^ 2) s := by
      intro j
      have h := (hdp j).hasDerivAt.div hr_hd hr_ne
      rwa [← hr_hd.deriv] at h
    have hqt_d : ∀ j : Fin (n + 1), deriv (fun u => geoQ n (θ u) (q u) (p u) j) s =
        deriv θ s * (-Real.sin (θ s) * q s j + Real.cos (θ s) * (p s j / r)) +
        Real.cos (θ s) * deriv (fun u => q u j) s +
        Real.sin (θ s) * ((deriv (fun u => p u j) s * r - p s j * deriv (fun u => vecNorm n (p u)) s) / r ^ 2) := by
      intro j
      have h1 := ((Real.hasDerivAt_cos (θ s)).comp s hdθ.hasDerivAt).mul (hdq j).hasDerivAt
      have h2 := ((Real.hasDerivAt_sin (θ s)).comp s hdθ.hasDerivAt).mul (hu_hd j)
      exact ((h1.add h2).congr_deriv (by simp only [Function.comp_apply]; ring)).deriv
    have hpp_d : ∑ j : Fin (n + 1), p s j * ((deriv (fun u => p u j) s * r - p s j * deriv (fun u => vecNorm n (p u)) s) / r ^ 2) = 0 := by
      have hsum : (∑ j : Fin (n + 1), p s j * deriv (fun u => p u j) s) = r * deriv (fun u => vecNorm n (p u)) s := by
        rw [hr_hd.deriv]; change _ = r * (_ / r); field_simp [hr_ne]
      have hexp : ∀ j : Fin (n + 1),
          p s j * ((deriv (fun u => p u j) s * r - p s j * deriv (fun u => vecNorm n (p u)) s) / r ^ 2) =
          r⁻¹ * (p s j * deriv (fun u => p u j) s) - (deriv (fun u => vecNorm n (p u)) s / r ^ 2) * (p s j * p s j) := by
        intro j; field_simp [hr_ne]
      simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
      change r⁻¹ * (r * deriv (fun u => vecNorm n (p u)) s) -
          (deriv (fun u => vecNorm n (p u)) s / r ^ 2) * normSq n (p s) = 0
      rw [← vecNorm_sq (p s)]; change _ - _ * r ^ 2 = 0; field_simp [hr_ne]; ring
    have hqu_d : ∑ j : Fin (n + 1), q s j * ((deriv (fun u => p u j) s * r - p s j * deriv (fun u => vecNorm n (p u)) s) / r ^ 2) =
        -(∑ j : Fin (n + 1), p s j * deriv (fun u => q u j) s) / r := by
      have hexp : ∀ j : Fin (n + 1),
          q s j * ((deriv (fun u => p u j) s * r - p s j * deriv (fun u => vecNorm n (p u)) s) / r ^ 2) =
          r⁻¹ * (q s j * deriv (fun u => p u j) s) - (deriv (fun u => vecNorm n (p u)) s / r ^ 2) * (q s j * p s j) := by
        intro j; field_simp [hr_ne]
      simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum]
      change r⁻¹ * (∑ j : Fin (n + 1), q s j * deriv (fun u => p u j) s) -
          (deriv (fun u => vecNorm n (p u)) s / r ^ 2) * dot n (q s) (p s) = _
      rw [(hqp s).2, mul_zero, sub_zero]
      have hswap : (∑ j : Fin (n + 1), q s j * deriv (fun u => p u j) s) =
          -(∑ j : Fin (n + 1), p s j * deriv (fun u => q u j) s) := by
        have hcomm : (∑ j : Fin (n + 1), deriv (fun u => q u j) s * p s j) =
            ∑ j : Fin (n + 1), p s j * deriv (fun u => q u j) s :=
          Finset.sum_congr rfl fun j _ => mul_comm _ _
        linarith
      rw [hswap]; field_simp [hr_ne]
    simp only [dot]
    simp_rw [hqt_d, geoP]
    set A := ∑ j : Fin (n + 1), p s j * deriv (fun u => q u j) s
    set c := Real.cos (θ s)
    set sn := Real.sin (θ s)
    have htrig : sn ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq (θ s)
    have hexp : ∀ j : Fin (n + 1),
        (-r * sn * q s j + c * p s j) *
          (deriv θ s * (-sn * q s j + c * (p s j / r)) + c * deriv (fun u => q u j) s +
            sn * ((deriv (fun u => p u j) s * r - p s j * deriv (fun u => vecNorm n (p u)) s) / r ^ 2)) =
        (r * deriv θ s * sn ^ 2) * (q s j * q s j) +
        (deriv θ s * (-2 * sn * c)) * (q s j * p s j) +
        (deriv θ s * c ^ 2 / r) * (p s j * p s j) +
        (-r * sn * c) * (q s j * deriv (fun u => q u j) s) +
        (c ^ 2) * (p s j * deriv (fun u => q u j) s) +
        (-r * sn ^ 2) * (q s j * ((deriv (fun u => p u j) s * r - p s j * deriv (fun u => vecNorm n (p u)) s) / r ^ 2)) +
        (c * sn) * (p s j * ((deriv (fun u => p u j) s * r - p s j * deriv (fun u => vecNorm n (p u)) s) / r ^ 2)) := by
      intro j; field_simp [hr_ne]; ring
    rw [Finset.sum_congr rfl fun j _ => hexp j]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    change (r * deriv θ s * sn ^ 2) * normSq n (q s) +
        (deriv θ s * (-2 * sn * c)) * dot n (q s) (p s) +
        (deriv θ s * c ^ 2 / r) * normSq n (p s) +
        (-r * sn * c) * (∑ j : Fin (n + 1), q s j * deriv (fun u => q u j) s) +
        c ^ 2 * A +
        (-r * sn ^ 2) * (∑ j : Fin (n + 1), q s j * ((deriv (fun u => p u j) s * r - p s j * deriv (fun u => vecNorm n (p u)) s) / r ^ 2)) +
        c * sn * (∑ j : Fin (n + 1), p s j * ((deriv (fun u => p u j) s * r - p s j * deriv (fun u => vecNorm n (p u)) s) / r ^ 2)) =
        A + r * deriv θ s
    rw [(hqp s).1, (hqp s).2, ← vecNorm_sq (p s), hqq_d, hqu_d, hpp_d]
    change (r * deriv θ s * sn ^ 2) * 1 + _ * 0 + (deriv θ s * c ^ 2 / r) * r ^ 2 +
        _ * 0 + c ^ 2 * A + (-r * sn ^ 2) * (-A / r) + _ * 0 = A + r * deriv θ s
    field_simp [hr_ne]
    linear_combination (A + r * deriv θ s) * htrig
  · -- (3) Exactness of radial Dehn twist
    intro n g q p s hg hqp hps hdq hdp
    have hr_hd := hasDerivAt_vecNorm p s hps hdp
    have hg_d : DifferentiableAt ℝ g (vecNorm n (p s)) := (hg.differentiable (by norm_num)).differentiableAt
    have hθ_hd : HasDerivAt (fun u => g (vecNorm n (p u)))
        (deriv g (vecNorm n (p s)) * deriv (fun u => vecNorm n (p u)) s) s := by
      have h := hg_d.hasDerivAt.comp s hr_hd
      rwa [← hr_hd.deriv] at h
    have hL : dot n (geoP n (g (vecNorm n (p s))) (q s) (p s))
        (fun j => deriv (fun u => geoQ n (g (vecNorm n (p u))) (q u) (p u) j) s) =
        dot n (p s) (fun j => deriv (fun u => q u j) s) +
        vecNorm n (p s) * (deriv g (vecNorm n (p s)) * deriv (fun u => vecNorm n (p u)) s) := by
      set θ : ℝ → ℝ := fun u => g (vecNorm n (p u))
      have hpos : 0 < vecNorm n (p s) := vecNorm_pos hps
      have hr_ne : vecNorm n (p s) ≠ 0 := hpos.ne'
      have hqq_d : ∑ j : Fin (n + 1), q s j * deriv (fun u => q u j) s = 0 := by
        have h := hasDerivAt_dot_zero q q s hdq hdq (fun u => by change normSq n (q u) = normSq n (q s); rw [(hqp u).1, (hqp s).1])
        have hcomm : (∑ j : Fin (n + 1), deriv (fun u => q u j) s * q s j) =
            ∑ j : Fin (n + 1), q s j * deriv (fun u => q u j) s :=
          Finset.sum_congr rfl fun j _ => mul_comm _ _
        linarith
      have hqp_d : (∑ j : Fin (n + 1), deriv (fun u => q u j) s * p s j) +
          (∑ j : Fin (n + 1), q s j * deriv (fun u => p u j) s) = 0 :=
        hasDerivAt_dot_zero q p s hdq hdp (fun u => by rw [(hqp u).2, (hqp s).2])
      have hu_hd : ∀ j : Fin (n + 1), HasDerivAt (fun u => p u j / vecNorm n (p u))
          ((deriv (fun u => p u j) s * vecNorm n (p s) - p s j * deriv (fun u => vecNorm n (p u)) s) / vecNorm n (p s) ^ 2) s := by
        intro j; have h := (hdp j).hasDerivAt.div hr_hd hr_ne; rwa [← hr_hd.deriv] at h
      have hqt_d : ∀ j : Fin (n + 1), deriv (fun u => geoQ n (θ u) (q u) (p u) j) s =
          deriv θ s * (-Real.sin (θ s) * q s j + Real.cos (θ s) * (p s j / vecNorm n (p s))) +
          Real.cos (θ s) * deriv (fun u => q u j) s +
          Real.sin (θ s) * ((deriv (fun u => p u j) s * vecNorm n (p s) - p s j * deriv (fun u => vecNorm n (p u)) s) / vecNorm n (p s) ^ 2) := by
        intro j
        have h1 := ((Real.hasDerivAt_cos (θ s)).comp s hθ_hd.differentiableAt.hasDerivAt).mul (hdq j).hasDerivAt
        have h2 := ((Real.hasDerivAt_sin (θ s)).comp s hθ_hd.differentiableAt.hasDerivAt).mul (hu_hd j)
        exact ((h1.add h2).congr_deriv (by simp only [Function.comp_apply]; ring)).deriv
      have hpp_d : ∑ j : Fin (n + 1), p s j * ((deriv (fun u => p u j) s * vecNorm n (p s) - p s j * deriv (fun u => vecNorm n (p u)) s) / vecNorm n (p s) ^ 2) = 0 := by
        have hsum : (∑ j : Fin (n + 1), p s j * deriv (fun u => p u j) s) = vecNorm n (p s) * deriv (fun u => vecNorm n (p u)) s := by
          rw [hr_hd.deriv]; field_simp [hr_ne]
        have hexp : ∀ j : Fin (n + 1),
            p s j * ((deriv (fun u => p u j) s * vecNorm n (p s) - p s j * deriv (fun u => vecNorm n (p u)) s) / vecNorm n (p s) ^ 2) =
            (vecNorm n (p s))⁻¹ * (p s j * deriv (fun u => p u j) s) -
              (deriv (fun u => vecNorm n (p u)) s / vecNorm n (p s) ^ 2) * (p s j * p s j) := fun j => by field_simp [hr_ne]
        simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
        change (vecNorm n (p s))⁻¹ * (vecNorm n (p s) * deriv (fun u => vecNorm n (p u)) s) -
            (deriv (fun u => vecNorm n (p u)) s / vecNorm n (p s) ^ 2) * normSq n (p s) = 0
        rw [← vecNorm_sq (p s)]; field_simp [hr_ne]; ring
      have hqu_d : ∑ j : Fin (n + 1), q s j * ((deriv (fun u => p u j) s * vecNorm n (p s) - p s j * deriv (fun u => vecNorm n (p u)) s) / vecNorm n (p s) ^ 2) =
          -(∑ j : Fin (n + 1), p s j * deriv (fun u => q u j) s) / vecNorm n (p s) := by
        have hexp : ∀ j : Fin (n + 1),
            q s j * ((deriv (fun u => p u j) s * vecNorm n (p s) - p s j * deriv (fun u => vecNorm n (p u)) s) / vecNorm n (p s) ^ 2) =
            (vecNorm n (p s))⁻¹ * (q s j * deriv (fun u => p u j) s) -
              (deriv (fun u => vecNorm n (p u)) s / vecNorm n (p s) ^ 2) * (q s j * p s j) := fun j => by field_simp [hr_ne]
        simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum]
        change (vecNorm n (p s))⁻¹ * (∑ j : Fin (n + 1), q s j * deriv (fun u => p u j) s) -
            (deriv (fun u => vecNorm n (p u)) s / vecNorm n (p s) ^ 2) * dot n (q s) (p s) = _
        rw [(hqp s).2, mul_zero, sub_zero]
        have hswap : (∑ j : Fin (n + 1), q s j * deriv (fun u => p u j) s) =
            -(∑ j : Fin (n + 1), p s j * deriv (fun u => q u j) s) := by
          have hcomm : (∑ j : Fin (n + 1), deriv (fun u => q u j) s * p s j) =
              ∑ j : Fin (n + 1), p s j * deriv (fun u => q u j) s :=
            Finset.sum_congr rfl fun j _ => mul_comm _ _
          linarith
        rw [hswap]; field_simp [hr_ne]
      change (∑ j : Fin (n + 1), geoP n (θ s) (q s) (p s) j * deriv (fun u => geoQ n (θ u) (q u) (p u) j) s) =
        dot n (p s) (fun j => deriv (fun u => q u j) s) +
        vecNorm n (p s) * (deriv g (vecNorm n (p s)) * deriv (fun u => vecNorm n (p u)) s)
      simp_rw [hqt_d, geoP]
      set r := vecNorm n (p s)
      set A := ∑ j : Fin (n + 1), p s j * deriv (fun u => q u j) s
      set c := Real.cos (θ s)
      set sn := Real.sin (θ s)
      have htrig : sn ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq (θ s)
      have hexp : ∀ j : Fin (n + 1),
          (-r * sn * q s j + c * p s j) *
            (deriv θ s * (-sn * q s j + c * (p s j / r)) + c * deriv (fun u => q u j) s +
              sn * ((deriv (fun u => p u j) s * r - p s j * deriv (fun u => vecNorm n (p u)) s) / r ^ 2)) =
          (r * deriv θ s * sn ^ 2) * (q s j * q s j) +
          (deriv θ s * (-2 * sn * c)) * (q s j * p s j) +
          (deriv θ s * c ^ 2 / r) * (p s j * p s j) +
          (-r * sn * c) * (q s j * deriv (fun u => q u j) s) +
          (c ^ 2) * (p s j * deriv (fun u => q u j) s) +
          (-r * sn ^ 2) * (q s j * ((deriv (fun u => p u j) s * r - p s j * deriv (fun u => vecNorm n (p u)) s) / r ^ 2)) +
          (c * sn) * (p s j * ((deriv (fun u => p u j) s * r - p s j * deriv (fun u => vecNorm n (p u)) s) / r ^ 2)) := by
        intro j; field_simp [hr_ne]; ring
      rw [Finset.sum_congr rfl fun j _ => hexp j]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      change (r * deriv θ s * sn ^ 2) * normSq n (q s) +
          (deriv θ s * (-2 * sn * c)) * dot n (q s) (p s) +
          (deriv θ s * c ^ 2 / r) * normSq n (p s) +
          (-r * sn * c) * (∑ j : Fin (n + 1), q s j * deriv (fun u => q u j) s) +
          c ^ 2 * A +
          (-r * sn ^ 2) * (∑ j : Fin (n + 1), q s j * ((deriv (fun u => p u j) s * r - p s j * deriv (fun u => vecNorm n (p u)) s) / r ^ 2)) +
          c * sn * (∑ j : Fin (n + 1), p s j * ((deriv (fun u => p u j) s * r - p s j * deriv (fun u => vecNorm n (p u)) s) / r ^ 2)) =
          A + r * (deriv g r * deriv (fun u => vecNorm n (p u)) s)
      rw [(hqp s).1, (hqp s).2, ← vecNorm_sq (p s), hqq_d, hqu_d, hpp_d, hθ_hd.deriv]
      change (r * _ * sn ^ 2) * 1 + _ * 0 + (_ * c ^ 2 / r) * r ^ 2 +
          _ * 0 + c ^ 2 * A + (-r * sn ^ 2) * (-A / r) + _ * 0 = _
      field_simp [hr_ne]
      linear_combination (A + r * (deriv g r * deriv (fun u => vecNorm n (p u)) s)) * htrig
    have hF_hd : HasDerivAt (twistPrim g) (vecNorm n (p s) * deriv g (vecNorm n (p s))) (vecNorm n (p s)) := by
      have hcont : Continuous (fun u : ℝ => u * deriv g u) :=
        continuous_id.mul (hg.continuous_deriv (by norm_num))
      exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 _)
        (hcont.stronglyMeasurableAtFilter volume (nhds _)) hcont.continuousAt
    have hcomp : HasDerivAt (fun u => twistPrim g (vecNorm n (p u)))
        (vecNorm n (p s) * deriv g (vecNorm n (p s)) * deriv (fun t => vecNorm n (p t)) s) s := by
      have hc := HasDerivAt.comp s hF_hd hr_hd
      exact hc.congr_deriv (by rw [← hr_hd.deriv])
    rw [hL, hcomp.deriv]; ring
  · -- (4) Dehn twist properties
    intro n g q p R δ hRpos hg0 hsupp hqp
    have hzero_in : inTSphere n (-q) 0 := ⟨by
      simp only [normSq, dot, Pi.neg_apply, neg_mul_neg]; exact hqp.1,
      by simp [dot]⟩
    refine ⟨?_, by simp [dehnTwist], ?_, ?_, ?_, ?_⟩
    · by_cases hp0 : p = 0
      · subst hp0; simpa [dehnTwist] using hzero_in
      · simpa [dehnTwist, hp0] using (geo_invariants (g (vecNorm n p)) hqp hp0).1
    · intro hR
      by_cases hp0 : p = 0
      · subst hp0
        have hv : vecNorm n (0 : Fin (n + 1) → ℝ) = 0 := by simp [vecNorm, normSq, dot]
        rw [hv] at hR; linarith
      · simp only [dehnTwist, hp0, ↓reduceIte, hsupp _ hR]
        exact Prod.ext (by ext j; simp [geoQ]) (by ext j; simp [geoP])
    · by_cases hp0 : p = 0
      · subst hp0; simp [dehnTwist]
      · have hinv := geo_invariants (g (vecNorm n p)) hqp hp0
        have hp'_ne : geoP n (g (vecNorm n p)) q p ≠ 0 := by
          intro h0; have := hinv.2; rw [h0, show vecNorm n 0 = 0 by simp [vecNorm, normSq, dot]] at this
          exact (vecNorm_pos hp0).ne' this.symm
        simp only [dehnTwist, hp0, ↓reduceIte, hp'_ne, hinv.2]
        have hr_ne := (vecNorm_pos hp0).ne'
        ext j
        · simp only [geoQ, geoP, hinv.2, Real.cos_neg, Real.sin_neg]
          field_simp [hr_ne]
          have ht := Real.sin_sq_add_cos_sq (g (vecNorm n p))
          linear_combination q j * vecNorm n p * ht
        · simp only [geoQ, geoP, hinv.2, Real.cos_neg, Real.sin_neg]
          field_simp [hr_ne]
          have ht := Real.sin_sq_add_cos_sq (g (vecNorm n p))
          linear_combination p j * ht
    · by_cases hp0 : p = 0
      · subst hp0; simp [dehnTwist]
      · have hinv := geo_invariants (g (vecNorm n p)) hqp hp0
        have hp'_ne : geoP n (g (vecNorm n p)) q p ≠ 0 := by
          intro h0; have := hinv.2; rw [h0, show vecNorm n 0 = 0 by simp [vecNorm, normSq, dot]] at this
          exact (vecNorm_pos hp0).ne' this.symm
        simp only [dehnTwist, hp0, ↓reduceIte, hp'_ne, hinv.2]
        have hr_ne := (vecNorm_pos hp0).ne'
        ext j
        · simp only [geoQ, geoP, hinv.2, show 2 * g (vecNorm n p) = g (vecNorm n p) + g (vecNorm n p) by ring,
            Real.cos_add, Real.sin_add]
          field_simp [hr_ne]; ring
        · simp only [geoQ, geoP, hinv.2, show 2 * g (vecNorm n p) = g (vecNorm n p) + g (vecNorm n p) by ring,
            Real.cos_add, Real.sin_add]
          field_simp [hr_ne]; ring
    · intro hconst hlt
      by_cases hp0 : p = 0
      · subst hp0; simp [dehnTwist]
      · have hgpi : g (vecNorm n p) = Real.pi := hconst _ (Real.sqrt_nonneg _) hlt
        simp only [dehnTwist, hp0, ↓reduceIte, hgpi]
        ext j <;> simp [geoQ, geoP, Real.cos_pi, Real.sin_pi]
  · -- (5) det(-I_{n+1}) = (-1)^{n+1}
    intro n
    rw [show -(1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = (-1 : ℝ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) by simp,
      Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  · -- (6) A_1 Picard-Lefschetz reflection
    intro n α v hα
    have hdot_ref : dot n (plRefl n α v) α = -dot n v α := by
      simp only [dot, plRefl, sub_mul, Finset.sum_sub_distrib]
      have : (∑ j : Fin (n + 1), (2 * ∑ i : Fin (n + 1), v i * α i) * α j * α j) =
          (2 * ∑ i : Fin (n + 1), v i * α i) * normSq n α := by
        conv_rhs => rw [normSq, dot, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [this, hα]; ring
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · ext j; simp only [plRefl, hdot_ref]; ring
    · change (∑ j : Fin (n + 1), (v j - 2 * dot n v α * α j) * (v j - 2 * dot n v α * α j)) = normSq n v
      have hexp : ∀ j : Fin (n + 1),
          (v j - 2 * dot n v α * α j) * (v j - 2 * dot n v α * α j) =
          v j * v j - 4 * dot n v α * (v j * α j) + (4 * dot n v α ^ 2) * (α j * α j) := fun j => by ring
      rw [Finset.sum_congr rfl fun j _ => hexp j]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      change normSq n v - 4 * dot n v α * dot n v α + (4 * dot n v α ^ 2) * normSq n α = normSq n v
      rw [hα]; ring
    · ext j; simp only [plRefl, Pi.neg_apply]
      have : dot n α α = 1 := hα
      rw [this]; ring
    · intro hd; ext j; simp [plRefl, hd]
    · -- det(I - 2 α α^T) = 1 - 2 α^T α = -1 by Sylvester's determinant identity
      let U : Matrix (Fin (n + 1)) (Fin 1) ℝ := Matrix.of fun i _ => -2 * α i
      let V : Matrix (Fin 1) (Fin (n + 1)) ℝ := Matrix.of fun _ j => α j
      have hUV : plReflMat n α = 1 + U * V := by
        ext i j; simp [plReflMat, U, V, Matrix.mul_apply]; ring
      have hdet1 : Matrix.det (Matrix.fromBlocks (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) U (-V) (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
          Matrix.det (1 + U * V) := by
        have hmul : Matrix.fromBlocks (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) U (-V) (1 : Matrix (Fin 1) (Fin 1) ℝ) *
            Matrix.fromBlocks 1 0 V 1 = Matrix.fromBlocks (1 + U * V) U 0 1 := by
          simp [Matrix.fromBlocks_multiply]
        have hd := congrArg Matrix.det hmul
        rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁,
          Matrix.det_one, Matrix.det_one, mul_one, mul_one, mul_one] at hd
        exact hd
      have hdet2 : Matrix.det (Matrix.fromBlocks (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) U (-V) (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
          Matrix.det (1 + V * U) := by
        have hmul : Matrix.fromBlocks (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) U (-V) (1 : Matrix (Fin 1) (Fin 1) ℝ) *
            Matrix.fromBlocks 1 (-U) 0 1 = Matrix.fromBlocks 1 0 (-V) (1 + V * U) := by
          simp [Matrix.fromBlocks_multiply, add_comm]
        have hd := congrArg Matrix.det hmul
        rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂,
          Matrix.det_one, Matrix.det_one, mul_one, mul_one, one_mul] at hd
        exact hd
      rw [hUV, ← hdet1, hdet2, Matrix.det_fin_one]
      change 1 + ∑ i : Fin (n + 1), α i * (-2 * α i) = -1
      have : (∑ i : Fin (n + 1), α i * (-2 * α i)) = -2 * normSq n α := by
        rw [normSq, dot, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [this, hα]; ring
