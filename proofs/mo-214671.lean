import OMAStatements.S_mo_214671

open OMA.S_mo_214671 MvPolynomial MeasureTheory
open scoped unitInterval

namespace Counter

noncomputable def base (n : ℕ) : MvPolynomial (Fin 2) ℤ :=
  ∏ i : Fin (n + 1), (X 0 - C ((i.val : ℤ) + 2))

noncomputable def poly (n m : ℕ) := (X 0) ^ m * base n

lemma ev {K : Type} [Field K] (n m : ℕ) (x y : K) :
    (poly n m).eval₂ (Int.castRingHom K) ![x, y] =
      x ^ m * ∏ i : Fin (n + 1), (x - (i.val + 2 : K)) := by
  simp [poly, base, eval₂_mul, eval₂_sub]

lemma lower (n : ℕ) (t : unitInterval) :
    1 ≤ ‖∏ i : Fin (n + 1), (circlePoint t - (i.val + 2 : ℂ))‖ := by
  rw [norm_prod]
  apply Finset.one_le_prod
  intro i _
  rw [norm_sub_rev]
  apply le_trans _ (norm_sub_norm_le _ _)
  rw [show ‖circlePoint t‖ = 1 from Complex.norm_exp_ofReal_mul_I _,
    show (i.val + 2 : ℂ) = ((i.val + 2 : ℝ) : ℂ) by norm_cast,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) i.val]

lemma logs (n m : ℕ) :
    logValue (poly n m) = fun t =>
      Real.log ‖∏ i : Fin (n + 1), (circlePoint t.1 - (i.val + 2 : ℂ))‖ := by
  funext t
  unfold logValue
  rw [ev, norm_mul, norm_pow, show ‖circlePoint t.1‖ = 1 from
    Complex.norm_exp_ofReal_mul_I _, one_pow, one_mul]

lemma components (n m : ℕ) :
    ∃ p : Fin (n + 1) → ℝ × ℝ, (∀ i, p i ∈ torusZeros (poly n m)) ∧
      Function.Injective (fun i => connectedComponentIn (torusZeros (poly n m)) (p i)) := by
  let r : Fin (n + 1) → ℝ := fun i => i.val + 2
  let p := fun i => (r i, (1 : ℝ))
  have hp (i) : p i ∈ torusZeros (poly n m) := by
    refine ⟨by dsimp [p, r]; positivity, one_ne_zero, ?_⟩
    rw [ev, Finset.prod_eq_zero (Finset.mem_univ i) (by simp [p, r]), mul_zero]
  refine ⟨p, hp, ?_⟩
  intro i j h
  dsimp only at h
  have maps : Set.MapsTo Prod.fst (connectedComponentIn (torusZeros (poly n m)) (p i))
      (Set.range r) := by
    intro q hq
    obtain ⟨hx, _, hz⟩ := connectedComponentIn_subset _ _ hq
    rw [ev] at hz
    obtain ⟨k, _, hk⟩ := Finset.prod_eq_zero_iff.mp
      ((mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hx))
    exact ⟨k, (sub_eq_zero.mp hk).symm⟩
  have eq : r i = r j := isPreconnected_connectedComponentIn.constant_of_mapsTo
    (Set.finite_range r).isDiscrete continuous_fst.continuousOn maps
    (mem_connectedComponentIn (hp i)) (show p j ∈ connectedComponentIn (torusZeros (poly n m)) (p i) by
      rw [h]; exact mem_connectedComponentIn (hp j))
  apply Fin.ext
  exact_mod_cast add_right_cancel eq

end Counter

open Counter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_214671.main) := by
  rintro ⟨ε, n, he, bound⟩
  let A := ∫ t, logValue (poly n 0) t
  have ha : 0 ≤ A := by
    apply integral_nonneg
    intro t
    rw [logs]
    exact Real.log_nonneg (lower n t.1)
  obtain ⟨m, hm⟩ := exists_nat_gt (A / ε)
  have mp : 0 < (m : ℝ) := lt_of_le_of_lt (div_nonneg ha he.le) hm
  have hb : base n ≠ 0 := by
    intro h
    have e := ev n 0 (circlePoint 0) 0
    simp [poly, h] at e
    have l := lower n 0
    rw [← e, norm_zero] at l
    exact one_pos.not_ge l
  have deg : m ≤ (poly n m).totalDegree := by
    unfold poly
    rw [totalDegree_mul_of_isDomain (pow_ne_zero _ (X_ne_zero 0)) hb, totalDegree_X_pow]
    omega
  have dr : (m : ℝ) ≤ ((poly n m).totalDegree : ℝ) := by exact_mod_cast deg
  have dp := mp.trans_le dr
  have hi : Integrable (logValue (poly n m)) := by
    rw [logs]
    rw [← integrableOn_univ]
    apply ContinuousOn.integrableOn_compact isCompact_univ
    apply Continuous.continuousOn
    apply Continuous.log
    · unfold circlePoint
      fun_prop
    · intro t
      exact ne_of_gt (lt_of_lt_of_le zero_lt_one (lower n t.1))
  have val : normalizedMahler (poly n m) = A / (poly n m).totalDegree := by
    unfold normalizedMahler A
    rw [logs, logs]
  obtain ⟨p, hp, inj⟩ := components n m
  refine bound (poly n m) (by exact_mod_cast dp) hi ?_ ?_ p hp inj
  · rw [val]
    exact div_nonneg ha dp.le
  · rw [val, div_lt_iff₀ dp, mul_comm]
    exact ((div_lt_iff₀ he).mp hm).trans_le (mul_le_mul_of_nonneg_right dr he.le)
