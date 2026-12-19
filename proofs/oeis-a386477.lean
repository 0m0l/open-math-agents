import OMAStatements.S_oeis_a386477

namespace OMA.P_oeis_a386477

open OMA.S_oeis_a386477

section LowerBound

private noncomputable def pt (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![Real.cos θ, Real.sin θ]

private lemma norm_pt (θ : ℝ) : ‖pt θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [pt, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]

private lemma pt_add_two_pi (θ : ℝ) : pt (θ + 2 * Real.pi) = pt θ := by
  ext i
  fin_cases i <;> simp [pt, Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma pt_add_int_two_pi (θ : ℝ) (k : ℤ) :
    pt (θ + k * (2 * Real.pi)) = pt θ := by
  ext i
  fin_cases i
  · change Real.cos (θ + k * (2 * Real.pi)) = Real.cos θ
    exact Real.cos_add_int_mul_two_pi θ k
  · change Real.sin (θ + k * (2 * Real.pi)) = Real.sin θ
    exact Real.sin_add_int_mul_two_pi θ k

private lemma inner_pt (θ₁ θ₂ : ℝ) :
    inner ℝ (pt θ₁) (pt θ₂) = Real.cos (θ₁ - θ₂) := by
  rw [PiLp.inner_apply]
  simp [pt, Fin.sum_univ_two, Real.cos_sub, mul_comm]

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
  rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
    Real.cos_pi_sub, Real.cos_pi_div_three]

private lemma sin_two_pi_div_three : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
    Real.sin_pi_sub, Real.sin_pi_div_three]

private lemma cos_four_pi_div_three : Real.cos (4 * Real.pi / 3) = -(1 / 2 : ℝ) := by
  rw [show (4 * Real.pi / 3 : ℝ) = Real.pi + Real.pi / 3 by ring,
    Real.cos_add, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_three]
  ring

private lemma sin_four_pi_div_three : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
  rw [show (4 * Real.pi / 3 : ℝ) = Real.pi + Real.pi / 3 by ring,
    Real.sin_add, Real.cos_pi, Real.sin_pi, Real.sin_pi_div_three]
  ring

private lemma pt_add_third_zero (θ : ℝ) :
    pt θ + pt (θ + 2 * Real.pi / 3) + pt (θ + 4 * Real.pi / 3) = 0 := by
  ext i
  fin_cases i
  · change Real.cos θ + Real.cos (θ + 2 * Real.pi / 3) + Real.cos (θ + 4 * Real.pi / 3) = 0
    rw [Real.cos_add, cos_two_pi_div_three, sin_two_pi_div_three,
      Real.cos_add, cos_four_pi_div_three, sin_four_pi_div_three]
    ring
  · change Real.sin θ + Real.sin (θ + 2 * Real.pi / 3) + Real.sin (θ + 4 * Real.pi / 3) = 0
    rw [Real.sin_add, cos_two_pi_div_three, sin_two_pi_div_three,
      Real.sin_add, cos_four_pi_div_three, sin_four_pi_div_three]
    ring

private lemma sum_sq_inner_pt (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (inner ℝ x (pt θ)) ^ 2 + (inner ℝ x (pt (θ + 2 * Real.pi / 3))) ^ 2 +
      (inner ℝ x (pt (θ + 4 * Real.pi / 3))) ^ 2 = (3 / 2 : ℝ) * ‖x‖ ^ 2 := by
  have hx : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]
  rw [hx]
  have hi : ∀ φ : ℝ, inner ℝ x (pt φ) = Real.cos φ * x 0 + Real.sin φ * x 1 := by
    intro φ
    rw [PiLp.inner_apply]
    simp [pt, Fin.sum_univ_two]
  rw [hi, hi, hi, Real.cos_add, Real.sin_add, Real.cos_add, Real.sin_add,
    cos_two_pi_div_three, sin_two_pi_div_three,
    cos_four_pi_div_three, sin_four_pi_div_three]
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  calc
    (Real.cos θ * x 0 + Real.sin θ * x 1) ^ 2 +
        ((Real.cos θ * -(1 / 2) - Real.sin θ * (Real.sqrt 3 / 2)) * x 0 +
          (Real.sin θ * -(1 / 2) + Real.cos θ * (Real.sqrt 3 / 2)) * x 1) ^ 2 +
        ((Real.cos θ * -(1 / 2) - Real.sin θ * -(Real.sqrt 3 / 2)) * x 0 +
          (Real.sin θ * -(1 / 2) + Real.cos θ * -(Real.sqrt 3 / 2)) * x 1) ^ 2
      = (3 / 2 : ℝ) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (x 0 ^ 2 + x 1 ^ 2) +
          (1 / 2 : ℝ) * (Real.sqrt 3 ^ 2 - 3) * (Real.sin θ * x 0 - Real.cos θ * x 1) ^ 2 := by
        ring
    _ = 3 / 2 * (x 0 ^ 2 + x 1 ^ 2) := by rw [hcs, hsq3]; ring

private noncomputable def optHex (n : ℕ) (i : Fin n) : Hexagram where
  center := 0
  radius := 1
  radius_pos := zero_lt_one
  angle := (i : ℝ) * (Real.pi / (3 * n))

private noncomputable def triNorm (n : ℕ) (m : Fin (2 * n)) (k : Fin 3) :
    EuclideanSpace ℝ (Fin 2) :=
  pt (((m : ℝ) + ((2 * k.1 + 1 : ℕ) : ℝ) * n) * (Real.pi / (3 * n)))

private noncomputable def triMax (n : ℕ) (m : Fin (2 * n))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  max (inner ℝ x (triNorm n m 0) - 1 / 2)
    (max (inner ℝ x (triNorm n m 1) - 1 / 2) (inner ℝ x (triNorm n m 2) - 1 / 2))

private lemma continuous_triMax (n : ℕ) (m : Fin (2 * n)) :
    Continuous (triMax n m) := by
  unfold triMax
  fun_prop

private lemma triNorm_sum_zero {n : ℕ} (m : Fin (2 * n)) :
    triNorm n m 0 + triNorm n m 1 + triNorm n m 2 = 0 := by
  have hn : n ≠ 0 := fun h => by subst h; exact m.elim0
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h0 : triNorm n m 0 = pt (((m : ℝ) + n) * (Real.pi / (3 * n))) := by simp [triNorm]
  have h1 : triNorm n m 1 = pt (((m : ℝ) + n) * (Real.pi / (3 * n)) + 2 * Real.pi / 3) := by
    simp only [triNorm, Fin.val_one]; congr 1; field_simp; ring
  have h2 : triNorm n m 2 = pt (((m : ℝ) + n) * (Real.pi / (3 * n)) + 4 * Real.pi / 3) := by
    simp only [triNorm, Fin.val_two]; congr 1; field_simp; ring
  rw [h0, h1, h2]
  exact pt_add_third_zero _

private lemma triNorm_sum_sq {n : ℕ} (m : Fin (2 * n)) (x : EuclideanSpace ℝ (Fin 2)) :
    (inner ℝ x (triNorm n m 0)) ^ 2 + (inner ℝ x (triNorm n m 1)) ^ 2 +
      (inner ℝ x (triNorm n m 2)) ^ 2 = (3 / 2 : ℝ) * ‖x‖ ^ 2 := by
  have hn : n ≠ 0 := fun h => by subst h; exact m.elim0
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have e0 : triNorm n m 0 = pt (((m : ℝ) + n) * (Real.pi / (3 * n))) := by simp [triNorm]
  have e1 : triNorm n m 1 = pt (((m : ℝ) + n) * (Real.pi / (3 * n)) + 2 * Real.pi / 3) := by
    simp only [triNorm, Fin.val_one]; congr 1; field_simp; ring
  have e2 : triNorm n m 2 = pt (((m : ℝ) + n) * (Real.pi / (3 * n)) + 4 * Real.pi / 3) := by
    simp only [triNorm, Fin.val_two]; congr 1; field_simp; ring
  rw [e0, e1, e2]
  exact sum_sq_inner_pt _ x

private lemma norm_lt_one_of_triMax_neg {n : ℕ} (m : Fin (2 * n))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : triMax n m x < 0) :
    ‖x‖ < 1 := by
  have h0 : inner ℝ x (triNorm n m 0) < 1 / 2 := by
    have := lt_of_le_of_lt (le_max_left _ _) hx; linarith
  have h1 : inner ℝ x (triNorm n m 1) < 1 / 2 := by
    have := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hx; linarith
  have h2 : inner ℝ x (triNorm n m 2) < 1 / 2 := by
    have := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hx; linarith
  have hsum : inner ℝ x (triNorm n m 0) + inner ℝ x (triNorm n m 1) +
      inner ℝ x (triNorm n m 2) = 0 := by
    rw [← inner_add_right, ← inner_add_right, triNorm_sum_zero, inner_zero_right]
  have hsq := triNorm_sum_sq m x
  have hsq_lt : (inner ℝ x (triNorm n m 0)) ^ 2 + (inner ℝ x (triNorm n m 1)) ^ 2 +
      (inner ℝ x (triNorm n m 2)) ^ 2 < 3 / 2 := by
    nlinarith [sq_nonneg (inner ℝ x (triNorm n m 0) - 1 / 2),
      sq_nonneg (inner ℝ x (triNorm n m 1) - 1 / 2),
      sq_nonneg (inner ℝ x (triNorm n m 2) - 1 / 2)]
  have hnorm_sq : ‖x‖ ^ 2 < 1 := by linarith
  nlinarith [norm_nonneg x]

private lemma norm_le_one_of_triMax_nonpos {n : ℕ} (m : Fin (2 * n))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : triMax n m x ≤ 0) :
    ‖x‖ ≤ 1 := by
  have h0 : inner ℝ x (triNorm n m 0) ≤ 1 / 2 := by
    have := le_trans (le_max_left _ _) hx; linarith
  have h1 : inner ℝ x (triNorm n m 1) ≤ 1 / 2 := by
    have := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx; linarith
  have h2 : inner ℝ x (triNorm n m 2) ≤ 1 / 2 := by
    have := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx; linarith
  have hsum : inner ℝ x (triNorm n m 0) + inner ℝ x (triNorm n m 1) +
      inner ℝ x (triNorm n m 2) = 0 := by
    rw [← inner_add_right, ← inner_add_right, triNorm_sum_zero, inner_zero_right]
  have hsq := triNorm_sum_sq m x
  have hsq_le : (inner ℝ x (triNorm n m 0)) ^ 2 + (inner ℝ x (triNorm n m 1)) ^ 2 +
      (inner ℝ x (triNorm n m 2)) ^ 2 ≤ 3 / 2 := by
    nlinarith [sq_nonneg (inner ℝ x (triNorm n m 0) - 1 / 2),
      sq_nonneg (inner ℝ x (triNorm n m 1) - 1 / 2),
      sq_nonneg (inner ℝ x (triNorm n m 2) - 1 / 2)]
  have hnorm_sq : ‖x‖ ^ 2 ≤ 1 := by linarith
  nlinarith [norm_nonneg x]

private lemma not_two_ge_half_of_norm_lt_one {n : ℕ} (m : Fin (2 * n))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ < 1) {a b : Fin 3} (hab : a ≠ b)
    (ha : 1 / 2 ≤ inner ℝ x (triNorm n m a)) (hb : 1 / 2 ≤ inner ℝ x (triNorm n m b)) :
    False := by
  have hsum : inner ℝ x (triNorm n m 0) + inner ℝ x (triNorm n m 1) +
      inner ℝ x (triNorm n m 2) = 0 := by
    rw [← inner_add_right, ← inner_add_right, triNorm_sum_zero, inner_zero_right]
  have hsq := triNorm_sum_sq m x
  have hsq_lt : (inner ℝ x (triNorm n m 0)) ^ 2 + (inner ℝ x (triNorm n m 1)) ^ 2 +
      (inner ℝ x (triNorm n m 2)) ^ 2 < 3 / 2 := by
    have : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
    linarith
  have key : ∀ u v w : ℝ, u + v + w = 0 → 1 / 2 ≤ u → 1 / 2 ≤ v →
      3 / 2 ≤ u ^ 2 + v ^ 2 + w ^ 2 := by
    intro u v w huv hu hv
    have hw : w = -(u + v) := by linarith
    rw [hw]
    nlinarith [sq_nonneg (u - 1 / 2), sq_nonneg (v - 1 / 2)]
  fin_cases a <;> fin_cases b
  · exact absurd rfl hab
  · dsimp only at ha hb; linarith [key (inner ℝ x (triNorm n m 0)) (inner ℝ x (triNorm n m 1))
      (inner ℝ x (triNorm n m 2)) hsum ha hb]
  · dsimp only at ha hb; linarith [key (inner ℝ x (triNorm n m 0)) (inner ℝ x (triNorm n m 2))
      (inner ℝ x (triNorm n m 1)) (by linarith) ha hb]
  · dsimp only at ha hb; linarith [key (inner ℝ x (triNorm n m 1)) (inner ℝ x (triNorm n m 0))
      (inner ℝ x (triNorm n m 2)) (by linarith) ha hb]
  · exact absurd rfl hab
  · dsimp only at ha hb; linarith [key (inner ℝ x (triNorm n m 1)) (inner ℝ x (triNorm n m 2))
      (inner ℝ x (triNorm n m 0)) (by linarith) ha hb]
  · dsimp only at ha hb; linarith [key (inner ℝ x (triNorm n m 2)) (inner ℝ x (triNorm n m 0))
      (inner ℝ x (triNorm n m 1)) (by linarith) ha hb]
  · dsimp only at ha hb; linarith [key (inner ℝ x (triNorm n m 2)) (inner ℝ x (triNorm n m 1))
      (inner ℝ x (triNorm n m 0)) (by linarith) ha hb]
  · exact absurd rfl hab

private lemma triMax_eq_zero_iff {n : ℕ} (hn : 0 < n) (m : Fin (2 * n))
    (x : EuclideanSpace ℝ (Fin 2)) :
    triMax n m x = 0 ↔
      ∃ k : Fin 3,
        x ∈ segment ℝ
          (pt (((m : ℝ) + ((2 * k.1 : ℕ) : ℝ) * n) * (Real.pi / (3 * n))))
          (pt (((m : ℝ) + ((2 * (k.1 + 1) : ℕ) : ℝ) * n) * (Real.pi / (3 * n)))) := by
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  constructor
  · intro hz
    have hle0 : inner ℝ x (triNorm n m 0) ≤ 1 / 2 := by
      have := le_trans (le_max_left _ _) hz.le; linarith
    have hle1 : inner ℝ x (triNorm n m 1) ≤ 1 / 2 := by
      have := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hz.le; linarith
    have hle2 : inner ℝ x (triNorm n m 2) ≤ 1 / 2 := by
      have := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hz.le; linarith
    have heq_cases : inner ℝ x (triNorm n m 0) = 1 / 2 ∨
        inner ℝ x (triNorm n m 1) = 1 / 2 ∨ inner ℝ x (triNorm n m 2) = 1 / 2 := by
      unfold triMax at hz
      rcases max_eq_iff.mp hz with ⟨h, _⟩ | ⟨h, _⟩
      · left; linarith
      · rcases max_eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
        · right; left; linarith
        · right; right; linarith
    have seg_of_eq : ∀ (α : ℝ),
        inner ℝ x (pt (α + Real.pi / 3)) = 1 / 2 →
        inner ℝ x (pt (α + Real.pi)) ≤ 1 / 2 →
        inner ℝ x (pt (α + 5 * Real.pi / 3)) ≤ 1 / 2 →
        x ∈ segment ℝ (pt α) (pt (α + 2 * Real.pi / 3)) := by
      intro α e0 e1 e2
      rw [segment_eq_image]
      let u := pt (α + Real.pi / 3)
      let w := pt (α + 5 * Real.pi / 6)
      have huw : inner ℝ u w = 0 := by
        rw [inner_pt, show α + Real.pi / 3 - (α + 5 * Real.pi / 6) = -(Real.pi / 2) by ring,
          Real.cos_neg, Real.cos_pi_div_two]
      have hxu : inner ℝ x u = 1 / 2 := e0
      have hc23 : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := cos_two_pi_div_three
      have hs23 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := sin_two_pi_div_three
      have hcos_pi2 : ∀ θ : ℝ, Real.cos (θ + Real.pi / 2) = -Real.sin θ := fun θ => by
        rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
      have hsin_pi2 : ∀ θ : ℝ, Real.sin (θ + Real.pi / 2) = Real.cos θ := fun θ => by
        rw [Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
      have hu1 : pt (α + Real.pi) = -(1 / 2 : ℝ) • u + (Real.sqrt 3 / 2) • w := by
        have ha1 : α + Real.pi = (α + Real.pi / 3) + 2 * Real.pi / 3 := by ring
        have ha2 : α + 5 * Real.pi / 6 = (α + Real.pi / 3) + Real.pi / 2 := by ring
        have hc1 : Real.cos ((α + Real.pi / 3) + 2 * Real.pi / 3) =
            -(1 / 2 : ℝ) * Real.cos (α + Real.pi / 3) +
              (Real.sqrt 3 / 2) * Real.cos ((α + Real.pi / 3) + Real.pi / 2) := by
          rw [Real.cos_add, hcos_pi2, hc23, hs23]; ring
        have hs1 : Real.sin ((α + Real.pi / 3) + 2 * Real.pi / 3) =
            -(1 / 2 : ℝ) * Real.sin (α + Real.pi / 3) +
              (Real.sqrt 3 / 2) * Real.sin ((α + Real.pi / 3) + Real.pi / 2) := by
          rw [Real.sin_add, hsin_pi2, hc23, hs23]; ring
        ext i; fin_cases i
        · change Real.cos (α + Real.pi) =
              -(1 / 2 : ℝ) * Real.cos (α + Real.pi / 3) +
                (Real.sqrt 3 / 2) * Real.cos (α + 5 * Real.pi / 6)
          rw [ha1, ha2, hc1]
        · change Real.sin (α + Real.pi) =
              -(1 / 2 : ℝ) * Real.sin (α + Real.pi / 3) +
                (Real.sqrt 3 / 2) * Real.sin (α + 5 * Real.pi / 6)
          rw [ha1, ha2, hs1]
      have hu2 : pt (α + 5 * Real.pi / 3) = -(1 / 2 : ℝ) • u - (Real.sqrt 3 / 2) • w := by
        have hz' := pt_add_third_zero (α + Real.pi / 3)
        have hsum_eq : u + pt (α + Real.pi) + pt (α + 5 * Real.pi / 3) = 0 := by
          convert hz' using 2 <;> congr 1 <;> ring
        have : pt (α + 5 * Real.pi / 3) = -(u + pt (α + Real.pi)) :=
          eq_neg_of_add_eq_zero_right hsum_eq
        rw [this, hu1]
        ext i; simp; ring
      have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hxw_le : inner ℝ x w ≤ Real.sqrt 3 / 2 := by
        rw [hu1, inner_add_right, inner_smul_right, inner_smul_right, hxu] at e1
        have hmul : Real.sqrt 3 * inner ℝ x w ≤ 3 / 2 := by linarith
        by_contra hlt
        push_neg at hlt
        have := mul_lt_mul_of_pos_left hlt hpos
        linarith
      have hxw_ge : -(Real.sqrt 3 / 2) ≤ inner ℝ x w := by
        rw [hu2, inner_sub_right, inner_smul_right, inner_smul_right, hxu] at e2
        have hmul : -(3 / 2 : ℝ) ≤ Real.sqrt 3 * inner ℝ x w := by linarith
        by_contra hlt
        push_neg at hlt
        have := mul_lt_mul_of_pos_left hlt hpos
        linarith
      have hx_decomp : x = (1 / 2 : ℝ) • u + inner ℝ x w • w := by
        have huw_norm : ‖u‖ = 1 ∧ ‖w‖ = 1 := ⟨norm_pt _, norm_pt _⟩
        have hsq_diff : ‖x - ((1 / 2 : ℝ) • u + inner ℝ x w • w)‖ ^ 2 = 0 := by
          rw [norm_sub_sq_real]
          have h1 : inner ℝ x ((1 / 2 : ℝ) • u + inner ℝ x w • w) =
              (1 / 2) ^ 2 + (inner ℝ x w) ^ 2 := by
            rw [inner_add_right, inner_smul_right, inner_smul_right, hxu]; ring
          have h2 : ‖(1 / 2 : ℝ) • u + inner ℝ x w • w‖ ^ 2 =
              (1 / 2) ^ 2 + (inner ℝ x w) ^ 2 := by
            rw [norm_add_sq_real, norm_smul, norm_smul, huw_norm.1, huw_norm.2,
              inner_smul_left, inner_smul_right, huw]
            simp [Real.norm_eq_abs, sq_abs]
          have h3 : ‖x‖ ^ 2 = (1 / 2) ^ 2 + (inner ℝ x w) ^ 2 := by
            have hs := sum_sq_inner_pt (α + Real.pi / 3) x
            have ha1 : α + Real.pi / 3 + 2 * Real.pi / 3 = α + Real.pi := by ring
            have ha2 : α + Real.pi / 3 + 4 * Real.pi / 3 = α + 5 * Real.pi / 3 := by ring
            rw [ha1, ha2] at hs
            have hiu0 : inner ℝ x u = 1 / 2 := hxu
            have hiu1 : inner ℝ x (pt (α + Real.pi)) =
                -(1 / 4 : ℝ) + (Real.sqrt 3 / 2) * inner ℝ x w := by
              rw [hu1, inner_add_right, inner_smul_right, inner_smul_right, hxu]; ring
            have hiu2 : inner ℝ x (pt (α + 5 * Real.pi / 3)) =
                -(1 / 4 : ℝ) - (Real.sqrt 3 / 2) * inner ℝ x w := by
              rw [hu2, inner_sub_right, inner_smul_right, inner_smul_right, hxu]; ring
            change (inner ℝ x u) ^ 2 + (inner ℝ x (pt (α + Real.pi))) ^ 2 +
              (inner ℝ x (pt (α + 5 * Real.pi / 3))) ^ 2 = (3 / 2 : ℝ) * ‖x‖ ^ 2 at hs
            rw [hiu0, hiu1, hiu2] at hs
            nlinarith
          linarith
        exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq_diff))
      let t : ℝ := 1 / 2 + inner ℝ x w / Real.sqrt 3
      refine ⟨t, ⟨?_, ?_⟩, ?_⟩
      · have hdiv : -(1 / 2 : ℝ) ≤ inner ℝ x w / Real.sqrt 3 := by
          rw [le_div_iff₀ hpos]; nlinarith
        dsimp only [t]; linarith
      · have hdiv : inner ℝ x w / Real.sqrt 3 ≤ 1 / 2 := by
          rw [div_le_iff₀ hpos]; nlinarith
        dsimp only [t]; linarith
      · nth_rw 1 [hx_decomp]
        have hcos0 : Real.cos α =
            (1 / 2 : ℝ) * Real.cos (α + Real.pi / 3) +
              (Real.sqrt 3 / 2) * Real.sin (α + Real.pi / 3) := by
          rw [show α = (α + Real.pi / 3) - Real.pi / 3 by ring, Real.cos_sub,
            Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
        have hsin0 : Real.sin α =
            (1 / 2 : ℝ) * Real.sin (α + Real.pi / 3) -
              (Real.sqrt 3 / 2) * Real.cos (α + Real.pi / 3) := by
          rw [show α = (α + Real.pi / 3) - Real.pi / 3 by ring, Real.sin_sub,
            Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
        have hcos2 : Real.cos (α + 2 * Real.pi / 3) =
            (1 / 2 : ℝ) * Real.cos (α + Real.pi / 3) -
              (Real.sqrt 3 / 2) * Real.sin (α + Real.pi / 3) := by
          rw [show α + 2 * Real.pi / 3 = (α + Real.pi / 3) + Real.pi / 3 by ring, Real.cos_add,
            Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
        have hsin2 : Real.sin (α + 2 * Real.pi / 3) =
            (1 / 2 : ℝ) * Real.sin (α + Real.pi / 3) +
              (Real.sqrt 3 / 2) * Real.cos (α + Real.pi / 3) := by
          rw [show α + 2 * Real.pi / 3 = (α + Real.pi / 3) + Real.pi / 3 by ring, Real.sin_add,
            Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
        have hcosw : Real.cos (α + 5 * Real.pi / 6) = -Real.sin (α + Real.pi / 3) := by
          rw [show α + 5 * Real.pi / 6 = (α + Real.pi / 3) + Real.pi / 2 by ring, hcos_pi2]
        have hsinw : Real.sin (α + 5 * Real.pi / 6) = Real.cos (α + Real.pi / 3) := by
          rw [show α + 5 * Real.pi / 6 = (α + Real.pi / 3) + Real.pi / 2 by ring, hsin_pi2]
        ext i; fin_cases i
        · change (1 - t) * Real.cos α + t * Real.cos (α + 2 * Real.pi / 3) =
              (1 / 2 : ℝ) * Real.cos (α + Real.pi / 3) +
                inner ℝ x w * Real.cos (α + 5 * Real.pi / 6)
          rw [hcos0, hcos2, hcosw]
          dsimp only [t]; field_simp [hpos.ne']; ring_nf; try (rw [hsq3]; ring)
        · change (1 - t) * Real.sin α + t * Real.sin (α + 2 * Real.pi / 3) =
              (1 / 2 : ℝ) * Real.sin (α + Real.pi / 3) +
                inner ℝ x w * Real.sin (α + 5 * Real.pi / 6)
          rw [hsin0, hsin2, hsinw]
          dsimp only [t]; field_simp [hpos.ne']; ring_nf; try (rw [hsq3]; ring)
    rcases heq_cases with e0 | e1 | e2
    · refine ⟨0, ?_⟩
      have hseg := seg_of_eq ((m : ℝ) * (Real.pi / (3 * n)))
        (by convert e0 using 2; simp [triNorm]; apply congrArg pt; field_simp; try ring)
        (by convert hle1 using 2; simp [triNorm]; apply congrArg pt; field_simp; try ring)
        (by convert hle2 using 2; simp [triNorm]; apply congrArg pt; field_simp; try ring)
      convert hseg using 2 <;> apply congrArg pt <;> (try simp) <;> (try (field_simp; try ring))
    · refine ⟨1, ?_⟩
      have he1' : inner ℝ x (pt (((m : ℝ) + 2 * n) * (Real.pi / (3 * n)) + Real.pi / 3)) = 1 / 2 := by
        convert e1 using 2; simp [triNorm]; apply congrArg pt; field_simp; ring
      have he2' : inner ℝ x (pt (((m : ℝ) + 2 * n) * (Real.pi / (3 * n)) + Real.pi)) ≤ 1 / 2 := by
        convert hle2 using 2; simp [triNorm]; apply congrArg pt; field_simp; ring
      have he0' : inner ℝ x (pt (((m : ℝ) + 2 * n) * (Real.pi / (3 * n)) + 5 * Real.pi / 3)) ≤ 1 / 2 := by
        rw [show ((m : ℝ) + 2 * n) * (Real.pi / (3 * n)) + 5 * Real.pi / 3 =
            ((m : ℝ) + n) * (Real.pi / (3 * n)) + 2 * Real.pi by field_simp; ring, pt_add_two_pi]
        convert hle0 using 2; simp [triNorm]
      have hseg := seg_of_eq (((m : ℝ) + 2 * n) * (Real.pi / (3 * n))) he1' he2' he0'
      convert hseg using 2 <;> apply congrArg pt <;> (try simp) <;> (try (field_simp; try ring))
    · refine ⟨2, ?_⟩
      have he2' : inner ℝ x (pt (((m : ℝ) + 4 * n) * (Real.pi / (3 * n)) + Real.pi / 3)) = 1 / 2 := by
        convert e2 using 2; simp [triNorm]; apply congrArg pt; field_simp; ring
      have he0' : inner ℝ x (pt (((m : ℝ) + 4 * n) * (Real.pi / (3 * n)) + Real.pi)) ≤ 1 / 2 := by
        rw [show ((m : ℝ) + 4 * n) * (Real.pi / (3 * n)) + Real.pi =
            ((m : ℝ) + n) * (Real.pi / (3 * n)) + 2 * Real.pi by field_simp; ring, pt_add_two_pi]
        convert hle0 using 2; simp [triNorm]
      have he1' : inner ℝ x (pt (((m : ℝ) + 4 * n) * (Real.pi / (3 * n)) + 5 * Real.pi / 3)) ≤ 1 / 2 := by
        rw [show ((m : ℝ) + 4 * n) * (Real.pi / (3 * n)) + 5 * Real.pi / 3 =
            ((m : ℝ) + 3 * n) * (Real.pi / (3 * n)) + 2 * Real.pi by field_simp; ring, pt_add_two_pi]
        convert hle1 using 2; simp [triNorm]
      have hseg := seg_of_eq (((m : ℝ) + 4 * n) * (Real.pi / (3 * n))) he2' he0' he1'
      convert hseg using 2 <;> apply congrArg pt <;> (try simp) <;> (try (field_simp; try ring))
  · rintro ⟨k, hk⟩
    rw [segment_eq_image] at hk
    obtain ⟨t, ht, rfl⟩ := hk
    have hlin : ∀ (u p q : EuclideanSpace ℝ (Fin 2)),
        inner ℝ ((1 - t) • p + t • q) u = (1 - t) * inner ℝ p u + t * inner ℝ q u := by
      intro u p q
      rw [inner_add_left, inner_smul_left, inner_smul_left]
      simp
    have hval : ∀ a b : ℕ, inner ℝ (pt (((m : ℝ) + (a : ℝ) * n) * (Real.pi / (3 * n))))
        (pt (((m : ℝ) + (b : ℝ) * n) * (Real.pi / (3 * n)))) =
        Real.cos (((a : ℝ) - b) * (Real.pi / 3)) := by
      intro a b
      rw [inner_pt]
      congr 1; field_simp; ring
    have hc1 : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
    have hcm1 : Real.cos (-(Real.pi / 3)) = 1 / 2 := by rw [Real.cos_neg, Real.cos_pi_div_three]
    have hc3 : Real.cos Real.pi = -1 := Real.cos_pi
    have hcm3 : Real.cos (-Real.pi) = -1 := by rw [Real.cos_neg, Real.cos_pi]
    have hc5 : Real.cos (5 * Real.pi / 3) = 1 / 2 := by
      rw [show (5 * Real.pi / 3 : ℝ) = 2 * Real.pi - Real.pi / 3 by ring,
        Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi, Real.cos_pi_div_three]; ring
    have hcm5 : Real.cos (-(5 * Real.pi / 3)) = 1 / 2 := by rw [Real.cos_neg, hc5]
    have hc3' : Real.cos (3 * (Real.pi / 3)) = -1 := by
      rw [show 3 * (Real.pi / 3) = Real.pi by ring, hc3]
    have hc5' : Real.cos (5 * (Real.pi / 3)) = 1 / 2 := by
      rw [show 5 * (Real.pi / 3) = 5 * Real.pi / 3 by ring, hc5]
    fin_cases k
    · change triMax n m ((1 - t) • pt (((m : ℝ) + ((2 * 0 : ℕ) : ℝ) * n) * (Real.pi / (3 * n))) +
          t • pt (((m : ℝ) + ((2 * (0 + 1) : ℕ) : ℝ) * n) * (Real.pi / (3 * n)))) = 0
      rw [show ((m : ℝ) + ((2 * 0 : ℕ) : ℝ) * n) = (m : ℝ) by norm_num,
        show ((m : ℝ) + ((2 * (0 + 1) : ℕ) : ℝ) * n) = (m : ℝ) + 2 * n by norm_num]
      have i0 : inner ℝ ((1 - t) • pt ((m : ℝ) * (Real.pi / (3 * n))) +
          t • pt (((m : ℝ) + 2 * n) * (Real.pi / (3 * n)))) (triNorm n m 0) = 1 / 2 := by
        rw [hlin]
        have h00 : inner ℝ (pt ((m : ℝ) * (Real.pi / (3 * n)))) (triNorm n m 0) = 1 / 2 := by
          simpa [triNorm] using (hval 0 1).trans (by norm_num [hcm1])
        have h01 : inner ℝ (pt (((m : ℝ) + 2 * n) * (Real.pi / (3 * n)))) (triNorm n m 0) = 1 / 2 := by
          simpa [triNorm] using (hval 2 1).trans (by norm_num [hc1])
        rw [h00, h01]; ring
      have i1 : inner ℝ ((1 - t) • pt ((m : ℝ) * (Real.pi / (3 * n))) +
          t • pt (((m : ℝ) + 2 * n) * (Real.pi / (3 * n)))) (triNorm n m 1) ≤ 1 / 2 := by
        rw [hlin]
        have h10 : inner ℝ (pt ((m : ℝ) * (Real.pi / (3 * n)))) (triNorm n m 1) = -1 := by
          simpa [triNorm] using (hval 0 3).trans (by norm_num [hcm3, hc3'])
        have h11 : inner ℝ (pt (((m : ℝ) + 2 * n) * (Real.pi / (3 * n)))) (triNorm n m 1) = 1 / 2 := by
          simpa [triNorm] using (hval 2 3).trans (by norm_num [hcm1])
        rw [h10, h11]; linarith [ht.1, ht.2]
      have i2 : inner ℝ ((1 - t) • pt ((m : ℝ) * (Real.pi / (3 * n))) +
          t • pt (((m : ℝ) + 2 * n) * (Real.pi / (3 * n)))) (triNorm n m 2) ≤ 1 / 2 := by
        rw [hlin]
        have h20 : inner ℝ (pt ((m : ℝ) * (Real.pi / (3 * n)))) (triNorm n m 2) = 1 / 2 := by
          simpa [triNorm] using (hval 0 5).trans (by norm_num [hcm5, hc5'])
        have h21 : inner ℝ (pt (((m : ℝ) + 2 * n) * (Real.pi / (3 * n)))) (triNorm n m 2) = -1 := by
          simpa [triNorm] using (hval 2 5).trans (by norm_num [hcm3, hc3'])
        rw [h20, h21]; linarith [ht.1, ht.2]
      unfold triMax
      rw [i0, sub_self, max_eq_left (max_le (sub_nonpos.mpr i1) (sub_nonpos.mpr i2))]
    · change triMax n m ((1 - t) • pt (((m : ℝ) + ((2 * 1 : ℕ) : ℝ) * n) * (Real.pi / (3 * n))) +
          t • pt (((m : ℝ) + ((2 * (1 + 1) : ℕ) : ℝ) * n) * (Real.pi / (3 * n)))) = 0
      rw [show ((m : ℝ) + ((2 * 1 : ℕ) : ℝ) * n) = (m : ℝ) + 2 * n by norm_num,
        show ((m : ℝ) + ((2 * (1 + 1) : ℕ) : ℝ) * n) = (m : ℝ) + 4 * n by norm_num]
      have i0 : inner ℝ ((1 - t) • pt (((m : ℝ) + 2 * n) * (Real.pi / (3 * n))) +
          t • pt (((m : ℝ) + 4 * n) * (Real.pi / (3 * n)))) (triNorm n m 0) ≤ 1 / 2 := by
        rw [hlin]
        have h00 : inner ℝ (pt (((m : ℝ) + 2 * n) * (Real.pi / (3 * n)))) (triNorm n m 0) = 1 / 2 := by
          simpa [triNorm] using (hval 2 1).trans (by norm_num [hc1])
        have h01 : inner ℝ (pt (((m : ℝ) + 4 * n) * (Real.pi / (3 * n)))) (triNorm n m 0) = -1 := by
          simpa [triNorm] using (hval 4 1).trans (by norm_num [hc3'])
        rw [h00, h01]; linarith [ht.1, ht.2]
      have i1 : inner ℝ ((1 - t) • pt (((m : ℝ) + 2 * n) * (Real.pi / (3 * n))) +
          t • pt (((m : ℝ) + 4 * n) * (Real.pi / (3 * n)))) (triNorm n m 1) = 1 / 2 := by
        rw [hlin]
        have h10 : inner ℝ (pt (((m : ℝ) + 2 * n) * (Real.pi / (3 * n)))) (triNorm n m 1) = 1 / 2 := by
          simpa [triNorm] using (hval 2 3).trans (by norm_num [hcm1])
        have h11 : inner ℝ (pt (((m : ℝ) + 4 * n) * (Real.pi / (3 * n)))) (triNorm n m 1) = 1 / 2 := by
          simpa [triNorm] using (hval 4 3).trans (by norm_num [hc1])
        rw [h10, h11]; ring
      have i2 : inner ℝ ((1 - t) • pt (((m : ℝ) + 2 * n) * (Real.pi / (3 * n))) +
          t • pt (((m : ℝ) + 4 * n) * (Real.pi / (3 * n)))) (triNorm n m 2) ≤ 1 / 2 := by
        rw [hlin]
        have h20 : inner ℝ (pt (((m : ℝ) + 2 * n) * (Real.pi / (3 * n)))) (triNorm n m 2) = -1 := by
          simpa [triNorm] using (hval 2 5).trans (by norm_num [hcm3, hc3'])
        have h21 : inner ℝ (pt (((m : ℝ) + 4 * n) * (Real.pi / (3 * n)))) (triNorm n m 2) = 1 / 2 := by
          simpa [triNorm] using (hval 4 5).trans (by norm_num [hcm1])
        rw [h20, h21]; linarith [ht.1, ht.2]
      unfold triMax
      rw [i1, sub_self, max_eq_left (sub_nonpos.mpr i2), max_eq_right (sub_nonpos.mpr i0)]
    · change triMax n m ((1 - t) • pt (((m : ℝ) + ((2 * 2 : ℕ) : ℝ) * n) * (Real.pi / (3 * n))) +
          t • pt (((m : ℝ) + ((2 * (2 + 1) : ℕ) : ℝ) * n) * (Real.pi / (3 * n)))) = 0
      rw [show ((m : ℝ) + ((2 * 2 : ℕ) : ℝ) * n) = (m : ℝ) + 4 * n by norm_num,
        show ((m : ℝ) + ((2 * (2 + 1) : ℕ) : ℝ) * n) = (m : ℝ) + 6 * n by norm_num]
      have i0 : inner ℝ ((1 - t) • pt (((m : ℝ) + 4 * n) * (Real.pi / (3 * n))) +
          t • pt (((m : ℝ) + 6 * n) * (Real.pi / (3 * n)))) (triNorm n m 0) ≤ 1 / 2 := by
        rw [hlin]
        have h00 : inner ℝ (pt (((m : ℝ) + 4 * n) * (Real.pi / (3 * n)))) (triNorm n m 0) = -1 := by
          simpa [triNorm] using (hval 4 1).trans (by norm_num [hc3'])
        have h01 : inner ℝ (pt (((m : ℝ) + 6 * n) * (Real.pi / (3 * n)))) (triNorm n m 0) = 1 / 2 := by
          simpa [triNorm] using (hval 6 1).trans (by norm_num [hc5'])
        rw [h00, h01]; linarith [ht.1, ht.2]
      have i1 : inner ℝ ((1 - t) • pt (((m : ℝ) + 4 * n) * (Real.pi / (3 * n))) +
          t • pt (((m : ℝ) + 6 * n) * (Real.pi / (3 * n)))) (triNorm n m 1) ≤ 1 / 2 := by
        rw [hlin]
        have h10 : inner ℝ (pt (((m : ℝ) + 4 * n) * (Real.pi / (3 * n)))) (triNorm n m 1) = 1 / 2 := by
          simpa [triNorm] using (hval 4 3).trans (by norm_num [hc1])
        have h11 : inner ℝ (pt (((m : ℝ) + 6 * n) * (Real.pi / (3 * n)))) (triNorm n m 1) = -1 := by
          simpa [triNorm] using (hval 6 3).trans (by norm_num [hc3'])
        rw [h10, h11]; linarith [ht.1, ht.2]
      have i2 : inner ℝ ((1 - t) • pt (((m : ℝ) + 4 * n) * (Real.pi / (3 * n))) +
          t • pt (((m : ℝ) + 6 * n) * (Real.pi / (3 * n)))) (triNorm n m 2) = 1 / 2 := by
        rw [hlin]
        have h20 : inner ℝ (pt (((m : ℝ) + 4 * n) * (Real.pi / (3 * n)))) (triNorm n m 2) = 1 / 2 := by
          simpa [triNorm] using (hval 4 5).trans (by norm_num [hcm1])
        have h21 : inner ℝ (pt (((m : ℝ) + 6 * n) * (Real.pi / (3 * n)))) (triNorm n m 2) = 1 / 2 := by
          simpa [triNorm] using (hval 6 5).trans (by norm_num [hc1])
        rw [h20, h21]; ring
      unfold triMax
      rw [i2, sub_self, max_eq_right (sub_nonpos.mpr i1), max_eq_right (sub_nonpos.mpr i0)]

private lemma mem_union_optHex_iff {n : ℕ} (hn : 0 < n) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ (⋃ i : Fin n, (optHex n i).toSet) ↔ ∃ m : Fin (2 * n), triMax n m x = 0 := by
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hv : ∀ (i : Fin n) (j : Fin 6),
      (optHex n i).vertex j = pt (((i : ℝ) + (j : ℝ) * n) * (Real.pi / (3 * n))) := by
    intro i j
    ext idx
    fin_cases idx
    · change 0 + 1 * Real.cos ((i : ℝ) * (Real.pi / (3 * n)) + (j : ℝ) * (Real.pi / 3)) =
          Real.cos (((i : ℝ) + (j : ℝ) * n) * (Real.pi / (3 * n)))
      rw [zero_add, one_mul]; congr 1; field_simp; try ring
    · change 0 + 1 * Real.sin ((i : ℝ) * (Real.pi / (3 * n)) + (j : ℝ) * (Real.pi / 3)) =
          Real.sin (((i : ℝ) + (j : ℝ) * n) * (Real.pi / (3 * n)))
      rw [zero_add, one_mul]; congr 1; field_simp; try ring
  have hpt_pi : ∀ {a b : ℝ}, a = b →
      pt (a * (Real.pi / (3 * n))) = pt (b * (Real.pi / (3 * n))) := fun h => by rw [h]
  have hpt_pi_per : ∀ {a b : ℝ}, a = b + 6 * n →
      pt (a * (Real.pi / (3 * n))) = pt (b * (Real.pi / (3 * n))) := fun h => by
    rw [h, add_mul, show (6 * (n : ℝ)) * (Real.pi / (3 * n)) = 2 * Real.pi by field_simp; ring,
      pt_add_two_pi]
  have hpt_pi_per_sym : ∀ {a b : ℝ}, b = a + 6 * n →
      pt (a * (Real.pi / (3 * n))) = pt (b * (Real.pi / (3 * n))) := fun h => by
    rw [h, add_mul, show (6 * (n : ℝ)) * (Real.pi / (3 * n)) = 2 * Real.pi by field_simp; ring,
      pt_add_two_pi]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, hx⟩
    simp only [Hexagram.toSet, Set.mem_union] at hx
    rcases hx with ((((hx | hx) | hx) | hx) | hx) | hx
    · refine ⟨⟨i.1, by omega⟩, (triMax_eq_zero_iff hn _ x).mpr ⟨0, ?_⟩⟩
      rw [hv, hv] at hx
      convert hx using 2 <;> apply hpt_pi <;> (simp; try ring)
    · refine ⟨⟨i.1, by omega⟩, (triMax_eq_zero_iff hn _ x).mpr ⟨1, ?_⟩⟩
      rw [hv, hv] at hx
      convert hx using 2 <;> apply hpt_pi <;> (simp; try ring)
    · refine ⟨⟨i.1, by omega⟩, (triMax_eq_zero_iff hn _ x).mpr ⟨2, ?_⟩⟩
      rw [hv, hv] at hx
      convert hx using 2
      · apply hpt_pi; simp; try ring
      · apply hpt_pi_per; simp; try ring
    · refine ⟨⟨i.1 + n, by omega⟩, (triMax_eq_zero_iff hn _ x).mpr ⟨0, ?_⟩⟩
      rw [hv, hv] at hx
      convert hx using 2 <;> apply hpt_pi <;> (simp; try ring)
    · refine ⟨⟨i.1 + n, by omega⟩, (triMax_eq_zero_iff hn _ x).mpr ⟨1, ?_⟩⟩
      rw [hv, hv] at hx
      convert hx using 2 <;> apply hpt_pi <;> (simp; try ring)
    · refine ⟨⟨i.1 + n, by omega⟩, (triMax_eq_zero_iff hn _ x).mpr ⟨2, ?_⟩⟩
      rw [hv, hv] at hx
      convert hx using 2
      · apply hpt_pi; simp; try ring
      · apply hpt_pi_per; simp; try ring
  · rintro ⟨m, hm⟩
    obtain ⟨k, hk⟩ := (triMax_eq_zero_iff hn m x).mp hm
    simp only [Set.mem_iUnion]
    by_cases hm_lt : m.1 < n
    · refine ⟨⟨m.1, hm_lt⟩, ?_⟩
      simp only [Hexagram.toSet, Set.mem_union]
      fin_cases k
      · left; left; left; left; left; rw [hv, hv]
        convert hk using 2 <;> apply hpt_pi <;> (simp; try ring)
      · left; left; left; left; right; rw [hv, hv]
        convert hk using 2 <;> apply hpt_pi <;> (simp; try ring)
      · left; left; left; right; rw [hv, hv]
        convert hk using 2
        · apply hpt_pi; simp; try ring
        · apply hpt_pi_per_sym; simp; try ring
    · have hge : n ≤ m.1 := by omega
      refine ⟨⟨m.1 - n, by omega⟩, ?_⟩
      simp only [Hexagram.toSet, Set.mem_union]
      have hcast : ((m.1 - n : ℕ) : ℝ) + n = (m : ℝ) := by
        rw [← Nat.cast_add, Nat.sub_add_cancel hge]
      fin_cases k
      · left; left; right; rw [hv, hv]
        convert hk using 2 <;> apply hpt_pi <;> simp <;> linarith [hcast]
      · left; right; rw [hv, hv]
        convert hk using 2 <;> apply hpt_pi <;> simp <;> linarith [hcast]
      · right; rw [hv, hv]
        convert hk using 2
        · apply hpt_pi; simp; linarith [hcast]
        · apply hpt_pi_per_sym; simp; linarith [hcast]

private def mkZMod {n : ℕ} (m : Fin (2 * n)) (k : Fin 3) : ZMod (6 * n) :=
  ((m.1 + (2 * k.1 + 1) * n : ℕ) : ZMod (6 * n))

private lemma mkZMod_bijective {n : ℕ} (hn : 0 < n) :
    Function.Bijective (fun p : Fin (2 * n) × Fin 3 => mkZMod p.1 p.2) := by
  haveI : NeZero (6 * n) := ⟨by omega⟩
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp [Fintype.card_prod, ZMod.card]; ring⟩
  rintro ⟨m₁, ⟨k₁, hk₁⟩⟩ ⟨m₂, ⟨k₂, hk₂⟩⟩ h
  have hval := congrArg ZMod.val h
  simp only [mkZMod, ZMod.val_natCast] at hval
  interval_cases k₁ <;> interval_cases k₂
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
    have hm : m₁.1 = m₂.1 := by omega
    exact Prod.ext (Fin.ext hm) rfl
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
    omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hval
    by_cases hlt2 : m₂.1 + 5 * n < 6 * n
    · have hm2 : (m₂.1 + (2 * 2 + 1) * n) % (6 * n) = m₂.1 + 5 * n := by
        rw [show m₂.1 + (2 * 2 + 1) * n = m₂.1 + 5 * n by ring, Nat.mod_eq_of_lt hlt2]
      rw [hm2] at hval; omega
    · have hm2 : (m₂.1 + (2 * 2 + 1) * n) % (6 * n) = m₂.1 + 5 * n - 6 * n := by
        rw [show m₂.1 + (2 * 2 + 1) * n = m₂.1 + 5 * n by ring,
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hm2] at hval; omega
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
    omega
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
    have hm : m₁.1 = m₂.1 := by omega
    exact Prod.ext (Fin.ext hm) rfl
  · rw [Nat.mod_eq_of_lt (by omega)] at hval
    by_cases hlt2 : m₂.1 + 5 * n < 6 * n
    · have hm2 : (m₂.1 + (2 * 2 + 1) * n) % (6 * n) = m₂.1 + 5 * n := by
        rw [show m₂.1 + (2 * 2 + 1) * n = m₂.1 + 5 * n by ring, Nat.mod_eq_of_lt hlt2]
      rw [hm2] at hval; omega
    · have hm2 : (m₂.1 + (2 * 2 + 1) * n) % (6 * n) = m₂.1 + 5 * n - 6 * n := by
        rw [show m₂.1 + (2 * 2 + 1) * n = m₂.1 + 5 * n by ring,
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hm2] at hval; omega
  · nth_rw 2 [Nat.mod_eq_of_lt (by omega)] at hval
    by_cases hlt1 : m₁.1 + 5 * n < 6 * n
    · have hm1 : (m₁.1 + (2 * 2 + 1) * n) % (6 * n) = m₁.1 + 5 * n := by
        rw [show m₁.1 + (2 * 2 + 1) * n = m₁.1 + 5 * n by ring, Nat.mod_eq_of_lt hlt1]
      rw [hm1] at hval; omega
    · have hm1 : (m₁.1 + (2 * 2 + 1) * n) % (6 * n) = m₁.1 + 5 * n - 6 * n := by
        rw [show m₁.1 + (2 * 2 + 1) * n = m₁.1 + 5 * n by ring,
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hm1] at hval; omega
  · nth_rw 2 [Nat.mod_eq_of_lt (by omega)] at hval
    by_cases hlt1 : m₁.1 + 5 * n < 6 * n
    · have hm1 : (m₁.1 + (2 * 2 + 1) * n) % (6 * n) = m₁.1 + 5 * n := by
        rw [show m₁.1 + (2 * 2 + 1) * n = m₁.1 + 5 * n by ring, Nat.mod_eq_of_lt hlt1]
      rw [hm1] at hval; omega
    · have hm1 : (m₁.1 + (2 * 2 + 1) * n) % (6 * n) = m₁.1 + 5 * n - 6 * n := by
        rw [show m₁.1 + (2 * 2 + 1) * n = m₁.1 + 5 * n by ring,
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hm1] at hval; omega
  · have hm : m₁.1 = m₂.1 := by
      have hm1 : (m₁.1 + (2 * 2 + 1) * n) % (6 * n) =
          if m₁.1 + 5 * n < 6 * n then m₁.1 + 5 * n else m₁.1 + 5 * n - 6 * n := by
        rw [show m₁.1 + (2 * 2 + 1) * n = m₁.1 + 5 * n by ring]
        split_ifs with hlt1
        · exact Nat.mod_eq_of_lt hlt1
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have hm2 : (m₂.1 + (2 * 2 + 1) * n) % (6 * n) =
          if m₂.1 + 5 * n < 6 * n then m₂.1 + 5 * n else m₂.1 + 5 * n - 6 * n := by
        rw [show m₂.1 + (2 * 2 + 1) * n = m₂.1 + 5 * n by ring]
        split_ifs with hlt2
        · exact Nat.mod_eq_of_lt hlt2
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hm1, hm2] at hval
      split_ifs at hval <;> omega
    exact Prod.ext (Fin.ext hm) rfl

private def arcElt {n : ℕ} (s : ZMod (6 * n)) (d : ℕ) : ZMod (6 * n) :=
  if d = 0 then s
  else if d % 2 = 1 then s + (((d + 1) / 2 : ℕ) : ZMod (6 * n))
  else s - ((d / 2 : ℕ) : ZMod (6 * n))

private lemma arcElt_injOn {n : ℕ} (hn : 0 < n) (s : ZMod (6 * n)) :
    ∀ {d₁ d₂ : ℕ}, d₁ < 6 * n → d₂ < 6 * n → arcElt s d₁ = arcElt s d₂ → d₁ = d₂ := by
  haveI : NeZero (6 * n) := ⟨by omega⟩
  intro d₁ d₂ hd₁ hd₂ h
  have hsub : arcElt s d₁ - s = arcElt s d₂ - s := congrArg (· - s) h
  have hval : ∀ d : ℕ, d < 6 * n →
      (arcElt s d - s).val =
        if d = 0 then 0
        else if d % 2 = 1 then (d + 1) / 2
        else 6 * n - d / 2 := by
    intro d hd
    unfold arcElt
    split_ifs with h0 h1
    · simp [h0]
    · rw [add_sub_cancel_left, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    · rw [sub_sub_cancel_left]
      have hne0 : ((d / 2 : ℕ) : ZMod (6 * n)) ≠ 0 := by
        intro hz
        have hv := congrArg ZMod.val hz
        rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
        omega
      rw [ZMod.neg_val, if_neg hne0, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hv := congrArg ZMod.val hsub
  rw [hval d₁ hd₁, hval d₂ hd₂] at hv
  split_ifs at hv <;> omega

private lemma triNorm_eq_pt_val {n : ℕ} (hn : 0 < n) (m : Fin (2 * n)) (k : Fin 3) :
    triNorm n m k = pt (((mkZMod m k).val : ℝ) * (Real.pi / (3 * n))) := by
  have hne_zmod : NeZero (6 * n) := ⟨by omega⟩
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [triNorm, mkZMod, ZMod.val_natCast]
  let q : ℕ := (m.1 + (2 * k.1 + 1) * n) / (6 * n)
  let r : ℕ := (m.1 + (2 * k.1 + 1) * n) % (6 * n)
  have hdm : 6 * n * q + r = m.1 + (2 * k.1 + 1) * n := Nat.div_add_mod _ _
  have hdmR : (6 * (n : ℝ)) * (q : ℝ) + (r : ℝ) = (m.1 : ℝ) + ((2 * k.1 + 1 : ℕ) : ℝ) * (n : ℝ) := by
    exact_mod_cast hdm
  have hnat : ((m : ℝ) + ((2 * k.1 + 1 : ℕ) : ℝ) * (n : ℝ)) =
      (r : ℝ) + (q : ℤ) * (6 * (n : ℝ)) := by
    have : (q : ℤ) * (6 * (n : ℝ)) = (6 * (n : ℝ)) * (q : ℝ) := by push_cast; ring
    linarith
  rw [hnat, add_mul, show ((q : ℤ) * (6 * (n : ℝ))) * (Real.pi / (3 * (n : ℝ))) =
      (q : ℤ) * (2 * Real.pi) by field_simp; ring]
  exact pt_add_int_two_pi _ _

private lemma lower_bound_zero :
    ∃ hs : Fin 0 → Hexagram, a 0 ≤ regions hs := by
  refine ⟨Fin.elim0, ?_⟩
  simp only [a, ↓reduceIte, regions]
  have hcomp : ((⋃ i : Fin 0, (Fin.elim0 i : Hexagram).toSet)ᶜ :
      Set (EuclideanSpace ℝ (Fin 2))) = Set.univ := by
    ext x; simp
  rw [hcomp]
  have hsub : Subsingleton (ConnectedComponents ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 2)))) :=
    ⟨fun x y => by
      obtain ⟨x', rfl⟩ := ConnectedComponents.surjective_coe x
      obtain ⟨y', rfl⟩ := ConnectedComponents.surjective_coe y
      let f : ℝ → ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 2))) :=
        fun t => ⟨(1 - t) • (x' : EuclideanSpace ℝ (Fin 2)) + t • (y' : EuclideanSpace ℝ (Fin 2)), Set.mem_univ _⟩
      have hpc : IsPreconnected (f '' Set.Icc (0 : ℝ) 1) :=
        isPreconnected_Icc.image f (by fun_prop)
      have hx_mem : x' ∈ f '' Set.Icc (0 : ℝ) 1 :=
        ⟨0, ⟨le_rfl, zero_le_one⟩, by ext; simp [f]⟩
      have hy_mem : y' ∈ f '' Set.Icc (0 : ℝ) 1 :=
        ⟨1, ⟨zero_le_one, le_rfl⟩, by ext; simp [f]⟩
      have hsub_cc : f '' Set.Icc (0 : ℝ) 1 ⊆ connectedComponent x' :=
        hpc.subset_connectedComponent hx_mem
      exact ConnectedComponents.coe_eq_coe.mpr (connectedComponent_eq (hsub_cc hy_mem))⟩
  have hne : Nonempty (ConnectedComponents ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 2)))) :=
    ⟨ConnectedComponents.mk ⟨0, Set.mem_univ _⟩⟩
  rw [Nat.card_eq_one_iff_unique.mpr ⟨hsub, hne⟩]

private lemma lower_bound_pos {n : ℕ} (hn : 0 < n)
    (hfin : Finite (ConnectedComponents ↥((⋃ i : Fin n, (optHex n i).toSet)ᶜ))) :
    a n ≤ regions (optHex n) := by
  haveI : NeZero (6 * n) := ⟨by omega⟩
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hn0 : n ≠ 0 := hn.ne'
  let compl := (⋃ i : Fin n, (optHex n i).toSet)ᶜ
  let B : Set ↥compl := { x | ∃ m : Fin (2 * n), triMax n m x.1 < 0 }
  have hB_open : IsOpen B := by
    have hEq : B = ⋃ m : Fin (2 * n), { x : ↥compl | triMax n m x.1 < 0 } := by
      ext x; simp [B]
    rw [hEq]
    refine isOpen_iUnion fun m => ?_
    exact (continuous_triMax n m |>.comp continuous_subtype_val).isOpen_preimage _ isOpen_Iio
  have hne_zero : ∀ (x : ↥compl) (m : Fin (2 * n)), triMax n m x.1 ≠ 0 := by
    intro x m hm
    exact x.2 ((mem_union_optHex_iff hn x.1).mpr ⟨m, hm⟩)
  have hBc_open : IsOpen Bᶜ := by
    have hEq : Bᶜ = ⋂ m : Fin (2 * n), { x : ↥compl | 0 < triMax n m x.1 } := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, B, not_exists, not_lt, Set.mem_iInter]
      constructor
      · intro h m
        exact lt_of_le_of_ne (h m) (hne_zero x m).symm
      · intro h m
        exact (h m).le
    rw [hEq]
    refine isOpen_iInter_of_finite fun m => ?_
    exact (continuous_triMax n m |>.comp continuous_subtype_val).isOpen_preimage _ isOpen_Ioi
  let SigTy := Option (Fin (2 * n) → Fin 3 → Bool)
  letI : TopologicalSpace SigTy := ⊥
  letI : DiscreteTopology SigTy := ⟨rfl⟩
  let sig : ↥compl → SigTy :=
    fun x =>
      if h : ∃ m : Fin (2 * n), triMax n m x.1 < 0 then
        some (fun m k => decide (1 / 2 < inner ℝ x.1 (triNorm n m k)))
      else none
  have hsig_cont : Continuous sig := by
    rw [continuous_discrete_rng]
    intro v
    rcases v with _ | f
    · have hpre : sig ⁻¹' {none} = Bᶜ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, sig, B, Set.mem_compl_iff,
          Set.mem_ofPred_eq]
        split_ifs with h <;> simp [h]
      rw [hpre]
      exact hBc_open
    · have hpre : sig ⁻¹' {some f} =
          B ∩ ⋂ (m : Fin (2 * n)) (k : Fin 3),
            { x : ↥compl | if f m k then 1 / 2 < inner ℝ x.1 (triNorm n m k)
              else inner ℝ x.1 (triNorm n m k) < 1 / 2 } := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, sig, Set.mem_inter_iff, B,
          Set.mem_ofPred_eq, Set.mem_iInter]
        split_ifs with hx
        · obtain ⟨m₀, hm₀⟩ := hx
          have hnorm : ‖x.1‖ < 1 := norm_lt_one_of_triMax_neg m₀ hm₀
          have hne_half : ∀ m k, inner ℝ x.1 (triNorm n m k) ≠ 1 / 2 := by
            intro m k heq
            have hother : ∀ k' ≠ k, inner ℝ x.1 (triNorm n m k') < 1 / 2 := by
              intro k' hk'
              by_contra hge
              push Not at hge
              exact not_two_ge_half_of_norm_lt_one m hnorm hk'.symm heq.ge hge
            have hmax0 : triMax n m x.1 = 0 := by
              unfold triMax
              rcases k with ⟨k, hk⟩
              interval_cases k
              · have h1 := (hother 1 (fun h => absurd (congrArg Fin.val h) (by simp))).le
                have h2 := (hother 2 (fun h => absurd (congrArg Fin.val h) (by simp))).le
                have h0' : inner ℝ x.1 (triNorm n m 0) = 1 / 2 := heq
                linarith [le_max_left (inner ℝ x.1 (triNorm n m 0) - 1 / 2)
                  (max (inner ℝ x.1 (triNorm n m 1) - 1 / 2) (inner ℝ x.1 (triNorm n m 2) - 1 / 2)),
                  max_le (show inner ℝ x.1 (triNorm n m 0) - 1 / 2 ≤ 0 by linarith)
                    (max_le (show inner ℝ x.1 (triNorm n m 1) - 1 / 2 ≤ 0 by linarith)
                      (show inner ℝ x.1 (triNorm n m 2) - 1 / 2 ≤ 0 by linarith))]
              · have h0 := (hother 0 (fun h => absurd (congrArg Fin.val h) (by simp))).le
                have h2 := (hother 2 (fun h => absurd (congrArg Fin.val h) (by simp))).le
                have h1' : inner ℝ x.1 (triNorm n m 1) = 1 / 2 := heq
                linarith [le_trans (le_max_left _ _) (le_max_right (inner ℝ x.1 (triNorm n m 0) - 1 / 2)
                  (max (inner ℝ x.1 (triNorm n m 1) - 1 / 2) (inner ℝ x.1 (triNorm n m 2) - 1 / 2))),
                  max_le (show inner ℝ x.1 (triNorm n m 0) - 1 / 2 ≤ 0 by linarith)
                    (max_le (show inner ℝ x.1 (triNorm n m 1) - 1 / 2 ≤ 0 by linarith)
                      (show inner ℝ x.1 (triNorm n m 2) - 1 / 2 ≤ 0 by linarith))]
              · have h0 := (hother 0 (fun h => absurd (congrArg Fin.val h) (by simp))).le
                have h1 := (hother 1 (fun h => absurd (congrArg Fin.val h) (by simp))).le
                have h2' : inner ℝ x.1 (triNorm n m 2) = 1 / 2 := heq
                linarith [le_trans (le_max_right _ _) (le_max_right (inner ℝ x.1 (triNorm n m 0) - 1 / 2)
                  (max (inner ℝ x.1 (triNorm n m 1) - 1 / 2) (inner ℝ x.1 (triNorm n m 2) - 1 / 2))),
                  max_le (show inner ℝ x.1 (triNorm n m 0) - 1 / 2 ≤ 0 by linarith)
                    (max_le (show inner ℝ x.1 (triNorm n m 1) - 1 / 2 ≤ 0 by linarith)
                      (show inner ℝ x.1 (triNorm n m 2) - 1 / 2 ≤ 0 by linarith))]
            exact hne_zero x m hmax0
          constructor
          · intro hfun
            injection hfun with hfun'
            refine ⟨⟨m₀, hm₀⟩, fun m k => ?_⟩
            have hmk := congrFun (congrFun hfun' m) k
            cases hf : f m k <;> simp only [hf] at hmk ⊢
            · simp only [decide_eq_false_iff_not, not_lt] at hmk
              exact lt_of_le_of_ne hmk (hne_half m k)
            · simpa using hmk
          · rintro ⟨_, hcond⟩
            congr 1
            ext m k
            have hmk := hcond m k
            cases hf : f m k <;> simp only [hf] at hmk ⊢
            · simp only [Bool.false_eq_true, ↓reduceIte] at hmk
              simpa [one_div] using hmk.le
            · simp only [↓reduceIte] at hmk
              simpa [one_div] using hmk
        · simp [hx]
      rw [hpre]
      refine hB_open.inter (isOpen_iInter_of_finite fun m => isOpen_iInter_of_finite fun k => ?_)
      have hcont_inn : Continuous (fun x : ↥compl => inner ℝ x.1 (triNorm n m k)) :=
        Continuous.inner continuous_subtype_val continuous_const
      cases hf : f m k <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact hcont_inn.isOpen_preimage _ isOpen_Iio
      · exact hcont_inn.isOpen_preimage _ isOpen_Ioi
  let sigCC : ConnectedComponents ↥compl → SigTy := hsig_cont.connectedComponentsLift
  let cCos (d : ℕ) : ℝ := Real.cos ((2 * d + 1 : ℝ) * Real.pi / (12 * n))
  have hcCos_pos : ∀ d : ℕ, d < 6 * n → 0 < (2 * d + 1 : ℝ) * Real.pi / (12 * n) ∧
      (2 * d + 1 : ℝ) * Real.pi / (12 * n) < Real.pi := by
    intro d hd
    have h12 : (0 : ℝ) < 12 * n := by positivity
    constructor
    · positivity
    · rw [div_lt_iff₀ h12]
      have hle : (2 * d + 1 : ℝ) < 12 * n := by exact_mod_cast (by omega : 2 * d + 1 < 12 * n)
      nlinarith [Real.pi_pos]
  have hcCos_strictAnti : ∀ {d₁ d₂ : ℕ}, d₁ < d₂ → d₂ < 6 * n → cCos d₂ < cCos d₁ := by
    intro d₁ d₂ h12 hd₂
    have ha1 := hcCos_pos d₁ (lt_trans h12 hd₂)
    have ha2 := hcCos_pos d₂ hd₂
    apply Real.strictAntiOn_cos ⟨ha1.1.le, ha1.2.le⟩ ⟨ha2.1.le, ha2.2.le⟩
    have h12n : (0 : ℝ) < 12 * n := by positivity
    rw [div_lt_div_iff₀ h12n h12n]
    have hlt : (2 * d₁ + 1 : ℝ) < 2 * d₂ + 1 := by exact_mod_cast (by omega : 2 * d₁ + 1 < 2 * d₂ + 1)
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hlt Real.pi_pos) h12n
  have hcCos_gt_half : ∀ d : ℕ, d < 2 * n → 1 / 2 < cCos d := by
    intro d hd
    rw [← Real.cos_pi_div_three]
    have ha := hcCos_pos d (by omega)
    apply Real.strictAntiOn_cos ⟨ha.1.le, ha.2.le⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩
    have h12n : (0 : ℝ) < 12 * n := by positivity
    rw [show Real.pi / 3 = (4 * n : ℝ) * Real.pi / (12 * n) by field_simp; ring]
    rw [div_lt_div_iff₀ h12n h12n]
    have hlt : (2 * d + 1 : ℝ) < 4 * n := by exact_mod_cast (by omega : 2 * d + 1 < 4 * n)
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hlt Real.pi_pos) h12n
  have hcCos_pos_val : ∀ d : ℕ, d < 2 * n → 0 < cCos d :=
    fun d hd => lt_trans (by norm_num) (hcCos_gt_half d hd)
  let Idx := Option (Option (ZMod (6 * n) × Fin (2 * n - 1)))
  have hcard_idx : Fintype.card Idx = a n := by
    simp only [Idx, Fintype.card_option, Fintype.card_prod, ZMod.card, Fintype.card_fin,
      a, hn0, ↓reduceIte]
    have hle : 1 ≤ 2 * n := by omega
    have h3n : 3 * n ≤ 6 * n ^ 2 := by nlinarith
    zify [hle, h3n]
    ring
  let mkPt (idx : Idx) : EuclideanSpace ℝ (Fin 2) :=
    match idx with
    | none => (2 : ℝ) • pt 0
    | some none => 0
    | some (some (s, t)) =>
        (1 / (cCos t.1 + cCos (t.1 + 1))) • pt ((4 * s.val + 1 : ℝ) * Real.pi / (12 * n))
  have hcos_arc : ∀ (s : ZMod (6 * n)) (d : ℕ) (m : Fin (2 * n)) (k : Fin 3),
      d < 6 * n → arcElt s d = mkZMod m k →
      inner ℝ (pt ((4 * s.val + 1 : ℝ) * Real.pi / (12 * n))) (triNorm n m k) = cCos d := by
    intro s d m k hd hdj
    rw [triNorm_eq_pt_val hn m k, inner_pt, ← hdj]
    have hmod_ang : ∃ q : ℤ,
        ((4 * s.val + 1 : ℝ) - 4 * ((arcElt s d).val : ℝ)) * Real.pi / (12 * n) =
          (if d % 2 = 0 then ((2 * d + 1 : ℝ) * Real.pi / (12 * n))
           else -((2 * d + 1 : ℝ) * Real.pi / (12 * n))) + q * (2 * Real.pi) := by
      by_cases h0 : d = 0
      · subst h0
        simp only [arcElt, ↓reduceIte, Nat.zero_mod, Nat.cast_zero, mul_zero, zero_add]
        refine ⟨0, ?_⟩; simp
      · by_cases h1 : d % 2 = 1
        · have hev : d % 2 ≠ 0 := by omega
          simp only [arcElt, if_neg h0, if_pos h1, if_neg hev]
          have hval_add : (s + (((d + 1) / 2 : ℕ) : ZMod (6 * n))).val =
              (s.val + (d + 1) / 2) % (6 * n) := by
            rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
          rw [hval_add]
          let q : ℕ := (s.val + (d + 1) / 2) / (6 * n)
          let r : ℕ := (s.val + (d + 1) / 2) % (6 * n)
          have hdm : 6 * n * q + r = s.val + (d + 1) / 2 := Nat.div_add_mod _ _
          have hdmR : (6 * (n : ℝ)) * (q : ℝ) + (r : ℝ) =
              (s.val : ℝ) + ((d + 1) / 2 : ℕ) := by exact_mod_cast hdm
          have hcast : (r : ℝ) = (s.val : ℝ) + ((d + 1) / 2 : ℕ) - (6 * (n : ℝ)) * (q : ℝ) := by
            linarith
          have hdnat : 2 * d + 1 + 1 = 4 * ((d + 1) / 2) := by omega
          have hdnatR : (2 * (d : ℝ) + 1) + 1 = 4 * (((d + 1) / 2 : ℕ) : ℝ) := by
            exact_mod_cast hdnat
          have hd2 : (2 * (d : ℝ) + 1) = 4 * (((d + 1) / 2 : ℕ) : ℝ) - 1 := by linarith
          refine ⟨(q : ℤ), ?_⟩
          rw [hcast, hd2]
          push_cast; field_simp; ring
        · have hev : d % 2 = 0 := by omega
          simp only [arcElt, if_neg h0, if_neg h1, if_pos hev]
          have ha_lt : d / 2 < 6 * n := by omega
          have hpos_d : 0 < d := Nat.pos_of_ne_zero h0
          have hval_sub : (s - ((d / 2 : ℕ) : ZMod (6 * n))).val =
              (s.val + (6 * n - d / 2)) % (6 * n) := by
            have hne0 : ((d / 2 : ℕ) : ZMod (6 * n)) ≠ 0 := by
              intro hz; have hv := congrArg ZMod.val hz
              rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt ha_lt] at hv; omega
            rw [sub_eq_add_neg, ZMod.val_add, ZMod.neg_val, if_neg hne0,
              ZMod.val_natCast, Nat.mod_eq_of_lt ha_lt]
          rw [hval_sub]
          let q : ℕ := (s.val + (6 * n - d / 2)) / (6 * n)
          let r : ℕ := (s.val + (6 * n - d / 2)) % (6 * n)
          have hdm : 6 * n * q + r = s.val + (6 * n - d / 2) := Nat.div_add_mod _ _
          have hdmR : (6 * (n : ℝ)) * (q : ℝ) + (r : ℝ) =
              (s.val : ℝ) + (6 * (n : ℝ) - ((d / 2 : ℕ) : ℝ)) := by
            have hdm' : 6 * n * q + r + d / 2 = s.val + 6 * n := by omega
            have hdmR' : (6 * (n : ℝ)) * (q : ℝ) + (r : ℝ) + ((d / 2 : ℕ) : ℝ) =
                (s.val : ℝ) + 6 * (n : ℝ) := by exact_mod_cast hdm'
            linarith
          have hcast : (r : ℝ) =
              (s.val : ℝ) + (6 * (n : ℝ) - ((d / 2 : ℕ) : ℝ)) - (6 * (n : ℝ)) * (q : ℝ) := by
            linarith
          have hd2 : (2 * (d : ℝ) + 1) = 4 * ((d / 2 : ℕ) : ℝ) + 1 := by
            exact_mod_cast (by omega : 2 * d + 1 = 4 * (d / 2) + 1)
          refine ⟨(q : ℤ) - 1, ?_⟩
          rw [hcast, hd2]
          push_cast; field_simp; ring
    obtain ⟨q, hq⟩ := hmod_ang
    rw [show (4 * (s.val : ℝ) + 1) * Real.pi / (12 * n) -
        ((arcElt s d).val : ℝ) * (Real.pi / (3 * n)) =
        ((4 * (s.val : ℝ) + 1) - 4 * ((arcElt s d).val : ℝ)) * Real.pi / (12 * n) by
        field_simp; ring, hq, Real.cos_add_int_mul_two_pi]
    by_cases hev : d % 2 = 0 <;> simp [hev, cCos, Real.cos_neg]
  have hmk_inner : ∀ (s : ZMod (6 * n)) (t : Fin (2 * n - 1)) (m : Fin (2 * n)) (k : Fin 3),
      ∃ d < 6 * n, arcElt s d = mkZMod m k ∧
        inner ℝ (mkPt (some (some (s, t)))) (triNorm n m k) =
          cCos d / (cCos t.1 + cCos (t.1 + 1)) := by
    intro s t m k
    have hinj : Function.Injective (fun d : Fin (6 * n) => arcElt s d.1) :=
      fun d₁ d₂ h => Fin.ext (arcElt_injOn hn s d₁.2 d₂.2 h)
    have hbij := (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨hinj, by simp [ZMod.card]⟩
    obtain ⟨d, hd⟩ := hbij.2 (mkZMod m k)
    refine ⟨d.1, d.2, hd, ?_⟩
    simp only [mkPt, inner_smul_left, starRingEnd_apply, star_trivial,
      hcos_arc s d.1 m k d.2 hd]
    ring
  have hmk_in : ∀ idx : Idx, mkPt idx ∈ compl := by
    intro idx
    rw [Set.mem_compl_iff, mem_union_optHex_iff hn]
    rintro ⟨m, hm⟩
    rcases idx with _ | (_ | ⟨s, t⟩)
    · have hle := norm_le_one_of_triMax_nonpos m hm.le
      have h2 : ‖(2 : ℝ) • pt 0‖ = 2 := by
        rw [norm_smul, norm_pt, Real.norm_of_nonneg (by norm_num)]; norm_num
      change ‖(2 : ℝ) • pt 0‖ ≤ 1 at hle
      linarith
    · have h0 : triMax n m 0 = -(1 / 2 : ℝ) := by simp [triMax]
      change triMax n m 0 = 0 at hm
      linarith
    · have hne_half : ∀ k : Fin 3,
          inner ℝ (mkPt (some (some (s, t)))) (triNorm n m k) ≠ 1 / 2 := by
        intro k
        obtain ⟨d, hd, _, hval⟩ := hmk_inner s t m k
        rw [hval]
        have hp1 : 0 < cCos t.1 := hcCos_pos_val t.1 (by omega)
        have hp2 : 0 < cCos (t.1 + 1) := hcCos_pos_val (t.1 + 1) (by omega)
        have hpos_sum : 0 < cCos t.1 + cCos (t.1 + 1) := by linarith
        have hlt_c : cCos (t.1 + 1) < cCos t.1 :=
          hcCos_strictAnti (Nat.lt_succ_self t.1) (by omega)
        intro heq
        have heq2 : 2 * cCos d = cCos t.1 + cCos (t.1 + 1) := by
          field_simp [hpos_sum.ne'] at heq; linarith
        by_cases hdt : d ≤ t.1
        · have hle : cCos t.1 ≤ cCos d := by
            rcases eq_or_lt_of_le hdt with rfl | hlt
            · exact le_rfl
            · exact (hcCos_strictAnti hlt (by omega)).le
          linarith
        · have hge : t.1 + 1 ≤ d := by omega
          have hle : cCos d ≤ cCos (t.1 + 1) := by
            rcases eq_or_lt_of_le hge with rfl | hlt
            · exact le_rfl
            · exact (hcCos_strictAnti hlt hd).le
          linarith
      unfold triMax at hm
      rcases max_eq_iff.mp hm with ⟨h0, _⟩ | ⟨h12, _⟩
      · exact hne_half 0 (by linarith)
      · rcases max_eq_iff.mp h12 with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact hne_half 1 (by linarith)
        · exact hne_half 2 (by linarith)
  -- Show mkPt (some (some (s, t))) ∈ B and compute its exact sig
  have hmk_sig_gt : ∀ (s : ZMod (6 * n)) (t : Fin (2 * n - 1)) (m : Fin (2 * n)) (k : Fin 3),
      (1 / 2 < inner ℝ (mkPt (some (some (s, t)))) (triNorm n m k)) ↔
        ∃ d < t.1 + 1, arcElt s d = mkZMod m k := by
    intro s t m k
    obtain ⟨d, hd, hdj, hval⟩ := hmk_inner s t m k
    rw [hval]
    have hp1 : 0 < cCos t.1 := hcCos_pos_val t.1 (by omega)
    have hp2 : 0 < cCos (t.1 + 1) := hcCos_pos_val (t.1 + 1) (by omega)
    have hpos_sum : 0 < cCos t.1 + cCos (t.1 + 1) := by linarith
    have hlt_c : cCos (t.1 + 1) < cCos t.1 :=
      hcCos_strictAnti (Nat.lt_succ_self t.1) (by omega)
    rw [lt_div_iff₀ hpos_sum]
    constructor
    · intro hgt
      refine ⟨d, ?_, hdj⟩
      by_contra hge
      push_neg at hge
      have hle : cCos d ≤ cCos (t.1 + 1) := by
        rcases eq_or_lt_of_le hge with rfl | hlt
        · exact le_rfl
        · exact (hcCos_strictAnti hlt hd).le
      linarith
    · rintro ⟨d', hd', hd'j⟩
      have heq : d' = d := arcElt_injOn hn s (by omega) hd (hd'j.trans hdj.symm)
      subst heq
      have hle : cCos t.1 ≤ cCos d' := by
        rcases eq_or_lt_of_le (show d' ≤ t.1 by omega) with rfl | hlt
        · exact le_rfl
        · exact (hcCos_strictAnti hlt (by omega)).le
      linarith
  have hmk_B : ∀ (s : ZMod (6 * n)) (t : Fin (2 * n - 1)),
      ⟨mkPt (some (some (s, t))), hmk_in (some (some (s, t)))⟩ ∈ B := by
    intro s t
    let bad : Finset (Fin (2 * n)) :=
      Finset.univ.filter fun m => ∃ k : Fin 3, 1 / 2 < inner ℝ (mkPt (some (some (s, t)))) (triNorm n m k)
    have hbad_card : bad.card ≤ t.1 + 1 := by
      have hsub : bad ⊆ (Finset.range (t.1 + 1)).image
          (fun d => (Function.surjInv (mkZMod_bijective hn).2 (arcElt s d)).1) := by
        intro m hm
        simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hm
        obtain ⟨k, hk⟩ := hm
        obtain ⟨d, hd, hdj⟩ := (hmk_sig_gt s t m k).mp hk
        simp only [Finset.mem_image, Finset.mem_range]
        refine ⟨d, hd, ?_⟩
        rw [hdj]
        have hmk : (fun p : Fin (2 * n) × Fin 3 => mkZMod p.1 p.2)
            (Function.surjInv (mkZMod_bijective hn).2 (mkZMod m k)) =
            (fun p : Fin (2 * n) × Fin 3 => mkZMod p.1 p.2) (m, k) :=
          Function.surjInv_eq (mkZMod_bijective hn).2 (mkZMod m k)
        exact congrArg Prod.fst ((mkZMod_bijective hn).1 hmk)
      calc
        bad.card ≤ ((Finset.range (t.1 + 1)).image
            (fun d => (Function.surjInv (mkZMod_bijective hn).2 (arcElt s d)).1)).card :=
          Finset.card_le_card hsub
        _ ≤ (Finset.range (t.1 + 1)).card := Finset.card_image_le
        _ = t.1 + 1 := Finset.card_range _
    have hex_good : ∃ m : Fin (2 * n), m ∉ bad := by
      by_contra hnone
      push Not at hnone
      have huniv : bad = Finset.univ := Finset.eq_univ_iff_forall.mpr hnone
      have hlt : bad.card < (Finset.univ : Finset (Fin (2 * n))).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        omega
      rw [huniv] at hlt
      exact lt_irrefl _ hlt
    obtain ⟨m, hm_not⟩ := hex_good
    refine ⟨m, ?_⟩
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_lt] at hm_not
    have hlt_all : ∀ k : Fin 3, inner ℝ (mkPt (some (some (s, t)))) (triNorm n m k) < 1 / 2 := by
      intro k
      refine lt_of_le_of_ne (hm_not k) ?_
      intro heq
      have hzero : triMax n m (mkPt (some (some (s, t)))) = 0 := by
        unfold triMax
        have h0 := hm_not 0
        have h1 := hm_not 1
        have h2 := hm_not 2
        rcases k with ⟨k, hk⟩
        interval_cases k
        · have h0' : inner ℝ (mkPt (some (some (s, t)))) (triNorm n m 0) = 1 / 2 := heq
          linarith [le_max_left (inner ℝ (mkPt (some (some (s, t)))) (triNorm n m 0) - 1 / 2)
            (max (inner ℝ (mkPt (some (some (s, t)))) (triNorm n m 1) - 1 / 2)
              (inner ℝ (mkPt (some (some (s, t)))) (triNorm n m 2) - 1 / 2)),
            max_le (show inner ℝ (mkPt (some (some (s, t)))) (triNorm n m 0) - 1 / 2 ≤ 0 by linarith)
              (max_le (show inner ℝ (mkPt (some (some (s, t)))) (triNorm n m 1) - 1 / 2 ≤ 0 by linarith)
                (show inner ℝ (mkPt (some (some (s, t)))) (triNorm n m 2) - 1 / 2 ≤ 0 by linarith))]
        · have h1' : inner ℝ (mkPt (some (some (s, t)))) (triNorm n m 1) = 1 / 2 := heq
          linarith [le_trans (le_max_left _ _) (le_max_right
            (inner ℝ (mkPt (some (some (s, t)))) (triNorm n m 0) - 1 / 2)
            (max (inner ℝ (mkPt (some (some (s, t)))) (triNorm n m 1) - 1 / 2)
              (inner ℝ (mkPt (some (some (s, t)))) (triNorm n m 2) - 1 / 2))),
            max_le (show inner ℝ (mkPt (some (some (s, t)))) (triNorm n m 0) - 1 / 2 ≤ 0 by linarith)
              (max_le (show inner ℝ (mkPt (some (some (s, t)))) (triNorm n m 1) - 1 / 2 ≤ 0 by linarith)
                (show inner ℝ (mkPt (some (some (s, t)))) (triNorm n m 2) - 1 / 2 ≤ 0 by linarith))]
        · have h2' : inner ℝ (mkPt (some (some (s, t)))) (triNorm n m 2) = 1 / 2 := heq
          linarith [le_trans (le_max_right _ _) (le_max_right
            (inner ℝ (mkPt (some (some (s, t)))) (triNorm n m 0) - 1 / 2)
            (max (inner ℝ (mkPt (some (some (s, t)))) (triNorm n m 1) - 1 / 2)
              (inner ℝ (mkPt (some (some (s, t)))) (triNorm n m 2) - 1 / 2))),
            max_le (show inner ℝ (mkPt (some (some (s, t)))) (triNorm n m 0) - 1 / 2 ≤ 0 by linarith)
              (max_le (show inner ℝ (mkPt (some (some (s, t)))) (triNorm n m 1) - 1 / 2 ≤ 0 by linarith)
                (show inner ℝ (mkPt (some (some (s, t)))) (triNorm n m 2) - 1 / 2 ≤ 0 by linarith))]
      exact hne_zero ⟨mkPt (some (some (s, t))), hmk_in (some (some (s, t)))⟩ m hzero
    unfold triMax
    exact max_lt (sub_neg.mpr (hlt_all 0)) (max_lt (sub_neg.mpr (hlt_all 1)) (sub_neg.mpr (hlt_all 2)))
  have hsig_none : sig ⟨mkPt none, hmk_in none⟩ = none := by
    have hnotB : ¬ ∃ m : Fin (2 * n), triMax n m (mkPt none) < 0 := by
      rintro ⟨m, hm⟩
      have hlt := norm_lt_one_of_triMax_neg m hm
      have h2 : ‖(2 : ℝ) • pt 0‖ = 2 := by
        rw [norm_smul, norm_pt, Real.norm_of_nonneg (by norm_num)]; norm_num
      change ‖(2 : ℝ) • pt 0‖ < 1 at hlt
      linarith
    simp [sig, hnotB]
  have hsig_zero : sig ⟨mkPt (some none), hmk_in (some none)⟩ = some (fun _ _ => false) := by
    have hB0 : ∃ m : Fin (2 * n), triMax n m (mkPt (some none)) < 0 := by
      refine ⟨⟨0, by omega⟩, ?_⟩
      simp [mkPt, triMax]
    dsimp only [sig]
    rw [dif_pos hB0]
    congr 1
    ext m k
    simp [mkPt]
  have hsig_st : ∀ (s : ZMod (6 * n)) (t : Fin (2 * n - 1)),
      sig ⟨mkPt (some (some (s, t))), hmk_in (some (some (s, t)))⟩ =
        some (fun m k => decide (1 / 2 < inner ℝ (mkPt (some (some (s, t)))) (triNorm n m k))) := by
    intro s t
    have hBst : ∃ m, triMax n m (mkPt (some (some (s, t)))) < 0 := hmk_B s t
    dsimp only [sig]
    rw [dif_pos hBst]
  let arcSet (s : ZMod (6 * n)) (t : Fin (2 * n - 1)) : Finset (ZMod (6 * n)) :=
    (Finset.range (t.1 + 1)).image (arcElt s)
  have harc_card : ∀ s t, (arcSet s t).card = t.1 + 1 := by
    intro s t
    dsimp only [arcSet]
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range _
    · intro d₁ hd₁ d₂ hd₂ heq
      simp only [Finset.coe_range, Set.mem_Iio] at hd₁ hd₂
      exact arcElt_injOn hn s (by omega) (by omega) heq
  have harc_left_in : ∀ (s : ZMod (6 * n)) (t : Fin (2 * n - 1)),
      s - ((t.1 / 2 : ℕ) : ZMod (6 * n)) ∈ arcSet s t := by
    intro s t
    simp only [arcSet, Finset.mem_image, Finset.mem_range]
    refine ⟨2 * (t.1 / 2), by omega, ?_⟩
    by_cases h0 : t.1 / 2 = 0
    · simp [h0, arcElt]
    · have hne0 : 2 * (t.1 / 2) ≠ 0 := by omega
      have hne1 : (2 * (t.1 / 2)) % 2 ≠ 1 := by omega
      dsimp only [arcElt]
      rw [if_neg hne0, if_neg hne1, Nat.mul_div_right _ (by decide : 0 < 2)]
  have harc_left_pred_not : ∀ (s : ZMod (6 * n)) (t : Fin (2 * n - 1)),
      (s - ((t.1 / 2 : ℕ) : ZMod (6 * n))) - 1 ∉ arcSet s t := by
    intro s t hmem
    simp only [arcSet, Finset.mem_image, Finset.mem_range] at hmem
    obtain ⟨d, hd, hdeq⟩ := hmem
    have hnext : arcElt s (2 * (t.1 / 2 + 1)) =
        (s - ((t.1 / 2 : ℕ) : ZMod (6 * n))) - 1 := by
      have hne0 : 2 * (t.1 / 2 + 1) ≠ 0 := by omega
      have hne1 : (2 * (t.1 / 2 + 1)) % 2 ≠ 1 := by omega
      simp only [arcElt, if_neg hne0, if_neg hne1, Nat.mul_div_right _ (by decide : 0 < 2)]
      push_cast
      ring
    have heq : d = 2 * (t.1 / 2 + 1) :=
      arcElt_injOn hn s (by omega) (by omega) (hdeq.trans hnext.symm)
    omega
  have harc_pred_in_of_ne : ∀ (s : ZMod (6 * n)) (t : Fin (2 * n - 1)) {x : ZMod (6 * n)},
      x ∈ arcSet s t → x ≠ s - ((t.1 / 2 : ℕ) : ZMod (6 * n)) → x - 1 ∈ arcSet s t := by
    intro s t x hx hxne
    simp only [arcSet, Finset.mem_image, Finset.mem_range] at hx ⊢
    obtain ⟨d, hd, rfl⟩ := hx
    by_cases h0 : d = 0
    · subst h0
      have htge : 2 ≤ t.1 := by
        by_contra hlt
        have hq0 : t.1 / 2 = 0 := by omega
        apply hxne
        simp [arcElt, hq0]
      refine ⟨2, by omega, ?_⟩
      simp [arcElt]
    · by_cases h1 : d % 2 = 1
      · by_cases hd1 : d = 1
        · subst hd1
          refine ⟨0, by omega, ?_⟩
          simp [arcElt]
        · refine ⟨d - 2, by omega, ?_⟩
          have hne0' : d - 2 ≠ 0 := by omega
          have h1' : (d - 2) % 2 = 1 := by omega
          simp only [arcElt, if_neg h0, if_pos h1, if_neg hne0', if_pos h1']
          have hdcast : (((d + 1) / 2 : ℕ) : ZMod (6 * n)) - 1 =
              (((d - 2 + 1) / 2 : ℕ) : ZMod (6 * n)) := by
            have hnat : (d + 1) / 2 = (d - 2 + 1) / 2 + 1 := by omega
            rw [hnat]; push_cast; ring
          rw [add_sub_assoc, hdcast]
      · have hq_lt : d / 2 < t.1 / 2 := by
          have hle : d / 2 ≤ t.1 / 2 := by omega
          refine lt_of_le_of_ne hle ?_
          intro heq
          apply hxne
          simp only [arcElt, if_neg h0, if_neg h1, heq]
        refine ⟨d + 2, by omega, ?_⟩
        have hne0' : d + 2 ≠ 0 := by omega
        have hne1' : (d + 2) % 2 ≠ 1 := by omega
        simp only [arcElt, if_neg h0, if_neg h1, if_neg hne0', if_neg hne1']
        have hnat : (d + 2) / 2 = d / 2 + 1 := by omega
        rw [hnat]; push_cast; ring
  have hsig_inj : Function.Injective (fun idx : Idx => sigCC (ConnectedComponents.mk ⟨mkPt idx, hmk_in idx⟩)) := by
    intro idx₁ idx₂ hcc
    have hsig_eq : sig ⟨mkPt idx₁, hmk_in idx₁⟩ = sig ⟨mkPt idx₂, hmk_in idx₂⟩ := hcc
    rcases idx₁ with _ | (_ | ⟨s₁, t₁⟩) <;> rcases idx₂ with _ | (_ | ⟨s₂, t₂⟩)
    · rfl
    · rw [hsig_none, hsig_zero] at hsig_eq; cases hsig_eq
    · rw [hsig_none, hsig_st] at hsig_eq; cases hsig_eq
    · rw [hsig_zero, hsig_none] at hsig_eq; cases hsig_eq
    · rfl
    · rw [hsig_zero, hsig_st] at hsig_eq
      injection hsig_eq with hfun
      obtain ⟨⟨m, k⟩, hmk⟩ := (mkZMod_bijective hn).2 s₂
      have ht : 1 / 2 < inner ℝ (mkPt (some (some (s₂, t₂)))) (triNorm n m k) :=
        (hmk_sig_gt s₂ t₂ m k).mpr ⟨0, by omega, hmk.symm⟩
      have hfalse : decide (1 / 2 < inner ℝ (mkPt (some (some (s₂, t₂)))) (triNorm n m k)) = false :=
        (congrFun (congrFun hfun m) k).symm
      simp only [decide_eq_false_iff_not, not_lt] at hfalse
      linarith
    · rw [hsig_st, hsig_none] at hsig_eq; cases hsig_eq
    · rw [hsig_st, hsig_zero] at hsig_eq
      injection hsig_eq with hfun
      obtain ⟨⟨m, k⟩, hmk⟩ := (mkZMod_bijective hn).2 s₁
      have ht : 1 / 2 < inner ℝ (mkPt (some (some (s₁, t₁)))) (triNorm n m k) :=
        (hmk_sig_gt s₁ t₁ m k).mpr ⟨0, by omega, hmk.symm⟩
      have hfalse : decide (1 / 2 < inner ℝ (mkPt (some (some (s₁, t₁)))) (triNorm n m k)) = false :=
        congrFun (congrFun hfun m) k
      simp only [decide_eq_false_iff_not, not_lt] at hfalse
      linarith
    · rw [hsig_st, hsig_st] at hsig_eq
      injection hsig_eq with hfun
      have harc_eq : arcSet s₁ t₁ = arcSet s₂ t₂ := by
        ext z
        obtain ⟨⟨m, k⟩, hmk⟩ := (mkZMod_bijective hn).2 z
        dsimp only at hmk
        have hbool := congrFun (congrFun hfun m) k
        simp only [decide_eq_decide] at hbool
        rw [hmk_sig_gt s₁ t₁ m k, hmk_sig_gt s₂ t₂ m k] at hbool
        simp only [arcSet, Finset.mem_image, Finset.mem_range]
        rw [← hmk]
        exact hbool
      have ht_val : t₁.1 = t₂.1 := by
        have hc := congrArg Finset.card harc_eq
        rw [harc_card, harc_card] at hc
        omega
      have ht : t₁ = t₂ := Fin.ext ht_val
      subst ht
      have ha1_in : s₁ - ((t₁.1 / 2 : ℕ) : ZMod (6 * n)) ∈ arcSet s₂ t₁ :=
        harc_eq ▸ harc_left_in s₁ t₁
      have ha1_pred : (s₁ - ((t₁.1 / 2 : ℕ) : ZMod (6 * n))) - 1 ∉ arcSet s₂ t₁ :=
        harc_eq ▸ harc_left_pred_not s₁ t₁
      have ha_eq : s₁ - ((t₁.1 / 2 : ℕ) : ZMod (6 * n)) =
          s₂ - ((t₁.1 / 2 : ℕ) : ZMod (6 * n)) := by
        by_contra hne_a
        exact ha1_pred (harc_pred_in_of_ne s₂ t₁ ha1_in hne_a)
      have hs : s₁ = s₂ := sub_left_inj.mp ha_eq
      subst hs
      rfl
  let mkCC : Idx → ConnectedComponents ↥compl := fun idx => ConnectedComponents.mk ⟨mkPt idx, hmk_in idx⟩
  have hidx_inj : Function.Injective mkCC :=
    fun idx₁ idx₂ h => hsig_inj (congrArg sigCC h)
  have hle_card : Fintype.card Idx ≤ Nat.card (ConnectedComponents ↥compl) := by
    simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective mkCC hidx_inj
  rw [hcard_idx] at hle_card
  exact hle_card

lemma lower_bound (n : ℕ)
    (hfin : ∀ hs : Fin n → Hexagram, Finite (ConnectedComponents ↥((⋃ i : Fin n, (hs i).toSet)ᶜ))) :
    ∃ hs : Fin n → Hexagram, a n ≤ regions hs := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact lower_bound_zero
  · exact ⟨optHex n, lower_bound_pos hn (hfin (optHex n))⟩

end LowerBound

section UpperBound

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def rot90 (v : E2) : E2 :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-(v 1), v 0]

private lemma inner_rot90 (v : E2) : inner ℝ v (rot90 v) = 0 := by
  rw [PiLp.inner_apply]
  simp [rot90, Fin.sum_univ_two]
  ring

private lemma inner_rot90_self (v : E2) : inner ℝ (rot90 v) v = 0 := by
  rw [real_inner_comm, inner_rot90]

private lemma norm_rot90 (v : E2) : ‖rot90 v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp [rot90, Fin.sum_univ_two]
  ring_nf

private lemma decomp_rot90 {u : E2} (hu : ‖u‖ = 1) (w : E2) :
    w = inner ℝ w u • u + inner ℝ w (rot90 u) • rot90 u := by
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hu
    rw [EuclideanSpace.norm_sq_eq, one_pow] at h
    simpa [Fin.sum_univ_two] using h
  have hwu : inner ℝ w u = w 0 * u 0 + w 1 * u 1 := by
    rw [PiLp.inner_apply]; simp [Fin.sum_univ_two]; ring
  have hwn : inner ℝ w (rot90 u) = -(w 0 * u 1) + w 1 * u 0 := by
    rw [PiLp.inner_apply]; simp [rot90, Fin.sum_univ_two]; ring
  ext i; fin_cases i
  · change w 0 = inner ℝ w u * u 0 + inner ℝ w (rot90 u) * (-(u 1))
    rw [hwu, hwn]
    have hcalc : (w 0 * u 0 + w 1 * u 1) * u 0 + (-(w 0 * u 1) + w 1 * u 0) * (-u 1) =
        w 0 * (u 0 ^ 2 + u 1 ^ 2) := by ring
    rw [hcalc, hu_sq, mul_one]
  · change w 1 = inner ℝ w u * u 1 + inner ℝ w (rot90 u) * u 0
    rw [hwu, hwn]
    have hcalc : (w 0 * u 0 + w 1 * u 1) * u 1 + (-(w 0 * u 1) + w 1 * u 0) * u 0 =
        w 1 * (u 0 ^ 2 + u 1 ^ 2) := by ring
    rw [hcalc, hu_sq, mul_one]

private lemma norm_sq_decomp_rot90 {u : E2} (hu : ‖u‖ = 1) (w : E2) :
    ‖w‖ ^ 2 = (inner ℝ w u) ^ 2 + (inner ℝ w (rot90 u)) ^ 2 := by
  nth_rw 1 [decomp_rot90 hu w]
  rw [norm_add_sq_real, norm_smul, norm_smul, hu, norm_rot90, hu,
    real_inner_smul_left, real_inner_smul_right, inner_rot90, Real.norm_eq_abs, Real.norm_eq_abs]
  simp [sq_abs]

private lemma joinedIn_segment {U : Set E2} {p q : E2} (hseg : segment ℝ p q ⊆ U) :
    JoinedIn U p q := by
  refine ⟨⟨⟨fun t => (1 - (t : ℝ)) • p + (t : ℝ) • q, by fun_prop⟩, by simp, by simp⟩, fun t => ?_⟩
  exact hseg (segment_eq_image ℝ p q ▸ ⟨t.1, t.2, rfl⟩)

private lemma cc_mk_eq_of_joinedIn {U : Set E2} {p q : E2} (hp : p ∈ U) (hq : q ∈ U)
    (h : JoinedIn U p q) :
    (ConnectedComponents.mk ⟨p, hp⟩ : ConnectedComponents ↥U) = ConnectedComponents.mk ⟨q, hq⟩ := by
  obtain ⟨γ, hγ⟩ := h
  let γ' : Path (⟨p, hp⟩ : ↥U) ⟨q, hq⟩ :=
    ⟨⟨fun t => ⟨γ t, hγ t⟩, γ.continuous.subtype_mk _⟩, Subtype.ext γ.source, Subtype.ext γ.target⟩
  let g : ℝ → unitInterval :=
    fun t => ⟨max 0 (min 1 t), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hpc : IsPreconnected ((fun t => γ' (g t)) '' Set.Icc (0 : ℝ) 1) :=
    isPreconnected_Icc.image (fun t => γ' (g t))
      ((γ'.continuous.comp (by fun_prop : Continuous g)).continuousOn)
  have h0 : g 0 = 0 := Subtype.ext (by norm_num [g])
  have h1 : g 1 = 1 := Subtype.ext (by norm_num [g])
  have hsub : (fun t => γ' (g t)) '' Set.Icc (0 : ℝ) 1 ⊆ connectedComponent (⟨p, hp⟩ : ↥U) :=
    hpc.subset_connectedComponent ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [h0, γ'.source]⟩
  exact ConnectedComponents.coe_eq_coe.mpr
    (connectedComponent_eq (hsub ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [h1, γ'.target]⟩))

private lemma joinedIn_of_cc_mk_eq {U : Set E2} (hU : IsOpen U) {p q : E2}
    (hp : p ∈ U) (hq : q ∈ U)
    (h : (ConnectedComponents.mk ⟨p, hp⟩ : ConnectedComponents ↥U) = ConnectedComponents.mk ⟨q, hq⟩) :
    JoinedIn U p q := by
  have hcc : (⟨q, hq⟩ : ↥U) ∈ connectedComponent (⟨p, hp⟩ : ↥U) := by
    have heq := ConnectedComponents.coe_eq_coe.mp h
    rw [heq]
    exact mem_connectedComponent
  have hq_in : q ∈ connectedComponentIn U p := by
    rw [connectedComponentIn_eq_image hp]
    exact ⟨⟨q, hq⟩, hcc, rfl⟩
  have hconn : IsConnected (connectedComponentIn U p) :=
    isConnected_connectedComponentIn_iff.mpr hp
  have hopen : IsOpen (connectedComponentIn U p) := hU.connectedComponentIn
  have hpc : IsPathConnected (connectedComponentIn U p) :=
    hopen.isConnected_iff_isPathConnected.mp hconn
  exact (hpc.joinedIn p (mem_connectedComponentIn hp) q hq_in).mono (connectedComponentIn_subset U p)

private noncomputable def ccLiftSub {A B : Set E2} (hAB : A ⊆ B) :
    ConnectedComponents ↥A → ConnectedComponents ↥B :=
  (ConnectedComponents.continuous_coe.comp (continuous_subtype_val.subtype_mk (fun x : ↥A => hAB x.2))).connectedComponentsLift

private lemma openSegment_iff_segment_ne {c d x : E2} (hcd : c ≠ d) :
    x ∈ openSegment ℝ c d ↔ x ∈ segment ℝ c d ∧ x ≠ c ∧ x ≠ d := by
  rw [openSegment_eq_image, segment_eq_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩, ?_, ?_⟩
    · intro h
      dsimp only at h
      have h0 : t • (d - c) = 0 := by
        have h1 : (1 - t) • c + t • d - c = t • (d - c) := by module
        rw [← h1, h, sub_self]
      rcases smul_eq_zero.mp h0 with ht0 | hdc
      · linarith [ht.1]
      · exact hcd (sub_eq_zero.mp hdc).symm
    · intro h
      dsimp only at h
      have h0 : (1 - t) • (c - d) = 0 := by
        have h1 : (1 - t) • c + t • d - d = (1 - t) • (c - d) := by module
        rw [← h1, h, sub_self]
      rcases smul_eq_zero.mp h0 with ht1 | hcd'
      · linarith [ht.2]
      · exact hcd (sub_eq_zero.mp hcd')
  · rintro ⟨⟨t, ht, rfl⟩, hxc, hxd⟩
    refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, rfl⟩
    · intro h0; subst h0; apply hxc; simp
    · intro h1; subst h1; apply hxd; simp

private lemma ball_diff_singleton_joinedIn {c : E2} {r : ℝ} {p q : E2}
    (hp : p ∈ Metric.ball c r) (hq : q ∈ Metric.ball c r) (hpc : p ≠ c) (hqc : q ≠ c) :
    JoinedIn (Metric.ball c r \ {c}) p q := by
  by_cases hnot : c ∉ segment ℝ p q
  · refine joinedIn_segment fun z hz => ⟨(convex_ball c r).segment_subset hp hq hz, ?_⟩
    intro hzc; exact hnot (hzc ▸ hz)
  · push Not at hnot
    let u : E2 := (1 / ‖p - c‖) • (p - c)
    have hpc_norm : ‖p - c‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hpc)
    have hu : ‖u‖ = 1 := by
      simp [u, norm_smul, Real.norm_eq_abs, abs_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hpc)),
        inv_mul_cancel₀ hpc_norm]
    let n : E2 := rot90 u
    have hn_norm : ‖n‖ = 1 := (norm_rot90 u).trans hu
    have hr_pos : 0 < r := lt_of_le_of_lt dist_nonneg (Metric.mem_ball.mp hp)
    let w : E2 := c + (r / 2) • n
    have hw_ball : w ∈ Metric.ball c r := by
      rw [Metric.mem_ball, dist_eq_norm]
      simp [w, norm_smul, hn_norm, Real.norm_eq_abs, abs_of_pos hr_pos]
      linarith
    have hw_ne : w ≠ c := by
      intro hwc
      have h0 : (r / 2) • n = 0 := by simpa [w] using hwc
      have hnorm0 := congrArg norm h0
      simp [norm_smul, hn_norm, Real.norm_eq_abs, abs_of_pos hr_pos] at hnorm0
      linarith
    have hseg_avoid : ∀ {a : E2}, a ∈ Metric.ball c r → a ≠ c → inner ℝ (a - c) n = 0 →
        c ∉ segment ℝ a w := by
      intro a _ ha_ne han hmem
      rw [segment_eq_image] at hmem
      obtain ⟨t, ht, htc⟩ := hmem
      dsimp only at htc
      have hi : inner ℝ ((1 - t) • a + t • w - c) n = 0 := by rw [htc, sub_self, inner_zero_left]
      have hcomb : (1 - t) • a + t • w - c = (1 - t) • (a - c) + t • ((r / 2) • n) := by
        simp [w]; module
      rw [hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
        han, mul_zero, zero_add, real_inner_self_eq_norm_sq, hn_norm] at hi
      have ht0 : t = 0 := by nlinarith [hr_pos]
      subst ht0
      simp only [sub_zero, one_smul, zero_smul, add_zero] at htc
      exact ha_ne htc
    have hpn : inner ℝ (p - c) n = 0 := by
      have hp_eq : p - c = ‖p - c‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hpc_norm]
      rw [hp_eq, real_inner_smul_left, inner_rot90, mul_zero]
    have hqn : inner ℝ (q - c) n = 0 := by
      rw [segment_eq_image] at hnot
      obtain ⟨s, hs, hsc⟩ := hnot
      dsimp only at hsc
      by_cases hs0 : s = 0
      · subst hs0; simp at hsc; exact absurd hsc hpc
      · by_cases hs1 : s = 1
        · subst hs1; simp at hsc; exact absurd hsc hqc
        · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
          have hi : inner ℝ ((1 - s) • p + s • q - c) n = 0 := by
            rw [hsc, sub_self, inner_zero_left]
          have hcomb : (1 - s) • p + s • q - c = (1 - s) • (p - c) + s • (q - c) := by module
          rw [hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left, hpn, mul_zero, zero_add] at hi
          exact (mul_eq_zero.mp hi).resolve_left hs_pos.ne'
    have hpw : JoinedIn (Metric.ball c r \ {c}) p w := by
      refine joinedIn_segment fun z hz => ⟨(convex_ball c r).segment_subset hp hw_ball hz, ?_⟩
      intro hzc; exact hseg_avoid hp hpc hpn (hzc ▸ hz)
    have hwq : JoinedIn (Metric.ball c r \ {c}) w q := by
      refine JoinedIn.symm (joinedIn_segment fun z hz => ⟨(convex_ball c r).segment_subset hq hw_ball hz, ?_⟩)
      intro hzc; exact hseg_avoid hq hqc hqn (hzc ▸ hz)
    exact hpw.trans hwq

private lemma isCompact_seg (a b : E2) : IsCompact (segment ℝ a b) := by
  rw [segment_eq_image]
  exact isCompact_Icc.image (by fun_prop)

private lemma card_cc_diff_singleton {U : Set E2} (hU : IsOpen U) (c : E2)
    (hfin : Finite (ConnectedComponents ↥U)) :
    Finite (ConnectedComponents ↥(U \ {c})) ∧
      Nat.card (ConnectedComponents ↥(U \ {c})) ≤ Nat.card (ConnectedComponents ↥U) := by
  by_cases hc : c ∉ U
  · have hEq : U \ {c} = U := by ext x; exact ⟨fun h => h.1, fun hx => ⟨hx, fun h => hc (h ▸ hx)⟩⟩
    rw [hEq]
    exact ⟨hfin, le_rfl⟩
  · push Not at hc
    obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hU c hc
    have hU' : IsOpen (U \ {c}) := hU.sdiff isClosed_singleton
    let f : ConnectedComponents ↥(U \ {c}) → ConnectedComponents ↥U := ccLiftSub Set.diff_subset
    have hf_inj : Function.Injective f := by
      intro cc₁ cc₂ hfcc
      obtain ⟨⟨x, hx⟩, rfl⟩ := ConnectedComponents.surjective_coe cc₁
      obtain ⟨⟨y, hy⟩, rfl⟩ := ConnectedComponents.surjective_coe cc₂
      have hxy : JoinedIn U x y := joinedIn_of_cc_mk_eq hU hx.1 hy.1 hfcc
      obtain ⟨γ, hγ⟩ := hxy
      let g : ℝ → E2 := fun t => γ (Set.projIcc 0 1 zero_le_one t)
      have hg_cont : Continuous g := γ.continuous.comp continuous_projIcc
      have hg_in : ∀ t, g t ∈ U := fun t => hγ _
      have hg0 : g 0 = x := by simp [g]
      have hg1 : g 1 = y := by simp [g]
      let R : ℝ := r / 2
      have hR_pos : 0 < R := by positivity
      have hcb_sub : Metric.closedBall c R ⊆ Metric.ball c r :=
        Metric.closedBall_subset_ball (by dsimp only [R]; linarith)
      let T : Set ℝ := Set.Icc 0 1 ∩ g ⁻¹' Metric.closedBall c R
      by_cases hT_empty : T = ∅
      · refine cc_mk_eq_of_joinedIn hx hy ?_
        refine ⟨γ, fun t => ⟨hγ t, ?_⟩⟩
        intro htc
        have htT : (t : ℝ) ∈ T := by
          refine ⟨t.2, ?_⟩
          have : g t = γ t := by simp [g, Set.projIcc_of_mem zero_le_one t.2]
          rw [Set.mem_preimage, this, htc]
          exact Metric.mem_closedBall_self hR_pos.le
        rw [hT_empty] at htT
        exact htT
      · have hT_ne : T.Nonempty := Set.nonempty_iff_ne_empty.mpr hT_empty
        have hT_closed : IsClosed T :=
          isClosed_Icc.inter (Metric.isClosed_closedBall.preimage hg_cont)
        have hT_bddL : BddBelow T := ⟨0, fun _ ht => ht.1.1⟩
        have hT_bddU : BddAbove T := ⟨1, fun _ ht => ht.1.2⟩
        let t₁ : ℝ := sInf T
        let t₂ : ℝ := sSup T
        have ht₁_mem : t₁ ∈ T := hT_closed.csInf_mem hT_ne hT_bddL
        have ht₂_mem : t₂ ∈ T := hT_closed.csSup_mem hT_ne hT_bddU
        have ht₁_ne : g t₁ ≠ c := by
          by_cases h0 : t₁ = 0
          · rw [h0, hg0]; exact hx.2
          · intro hc1
            have h0_lt : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1.1 (Ne.symm h0)
            have hcont_at : ContinuousAt (fun t => dist (g t) c) t₁ :=
              (hg_cont.continuousAt.dist continuousAt_const)
            obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont_at R hR_pos
            have hm_pos : 0 < min (δ / 2) (t₁ / 2) := lt_min (by positivity) (by positivity)
            let t' := max 0 (t₁ - min (δ / 2) (t₁ / 2))
            have ht'_lt : t' < t₁ := max_lt h0_lt (by linarith)
            have ht'_Icc : t' ∈ Set.Icc 0 1 :=
              ⟨le_max_left _ _, max_le zero_le_one (by linarith [ht₁_mem.1.2])⟩
            have ht'_dist : dist t' t₁ < δ := by
              rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht'_lt)]
              have : t₁ - t' ≤ min (δ / 2) (t₁ / 2) := by
                have := le_max_right (0 : ℝ) (t₁ - min (δ / 2) (t₁ / 2))
                linarith
              linarith [min_le_left (δ / 2) (t₁ / 2)]
            have hdt' : dist (g t') c < R := by
              have h1 := hδ ht'_dist
              rw [hc1, dist_self, Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at h1
              exact h1
            have ht'_T : t' ∈ T := ⟨ht'_Icc, hdt'.le⟩
            exact not_lt_of_ge (csInf_le hT_bddL ht'_T) ht'_lt
        have ht₂_ne : g t₂ ≠ c := by
          by_cases h1 : t₂ = 1
          · rw [h1, hg1]; exact hy.2
          · intro hc2
            have hlt_1 : t₂ < 1 := lt_of_le_of_ne ht₂_mem.1.2 h1
            have hcont_at : ContinuousAt (fun t => dist (g t) c) t₂ :=
              (hg_cont.continuousAt.dist continuousAt_const)
            obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont_at R hR_pos
            have hm_pos : 0 < min (δ / 2) ((1 - t₂) / 2) := lt_min (by positivity) (by linarith)
            let t' := min 1 (t₂ + min (δ / 2) ((1 - t₂) / 2))
            have hlt_t' : t₂ < t' := lt_min hlt_1 (by linarith)
            have ht'_Icc : t' ∈ Set.Icc 0 1 :=
              ⟨le_trans ht₂_mem.1.1 hlt_t'.le, min_le_left _ _⟩
            have ht'_dist : dist t' t₂ < δ := by
              rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hlt_t')]
              have : t' - t₂ ≤ min (δ / 2) ((1 - t₂) / 2) := by
                have := min_le_right (1 : ℝ) (t₂ + min (δ / 2) ((1 - t₂) / 2))
                linarith
              linarith [min_le_left (δ / 2) ((1 - t₂) / 2)]
            have hdt' : dist (g t') c < R := by
              have h1' := hδ ht'_dist
              rw [hc2, dist_self, Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at h1'
              exact h1'
            have ht'_T : t' ∈ T := ⟨ht'_Icc, hdt'.le⟩
            exact not_lt_of_ge (le_csSup hT_bddU ht'_T) hlt_t'
        have hx_t1 : JoinedIn (U \ {c}) x (g t₁) := by
          refine ⟨⟨⟨fun t => g ((t : ℝ) * t₁), by fun_prop⟩, by simp [hg0], by simp⟩, fun t => ?_⟩
          refine ⟨hg_in _, ?_⟩
          intro heqc
          change g ((t : ℝ) * t₁) = c at heqc
          by_cases ht1_eq : (t : ℝ) = 1
          · rw [ht1_eq, one_mul] at heqc; exact ht₁_ne heqc
          · have ht_lt : (t : ℝ) * t₁ < t₁ := by
              have h0_lt : 0 < t₁ := by
                by_contra hle
                have h0 : t₁ = 0 := le_antisymm (by linarith) ht₁_mem.1.1
                rw [h0, mul_zero] at heqc
                exact hx.2 (hg0 ▸ heqc)
              have ht_lt1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 ht1_eq
              nlinarith
            have hmemT : (t : ℝ) * t₁ ∈ T := by
              refine ⟨⟨mul_nonneg t.2.1 ht₁_mem.1.1, mul_le_one₀ t.2.2 ht₁_mem.1.1 ht₁_mem.1.2⟩, ?_⟩
              rw [Set.mem_preimage, heqc]
              exact Metric.mem_closedBall_self hR_pos.le
            exact not_lt_of_ge (csInf_le hT_bddL hmemT) ht_lt
        have ht2_y : JoinedIn (U \ {c}) (g t₂) y := by
          refine ⟨⟨⟨fun t => g ((1 - (t : ℝ)) * t₂ + (t : ℝ) * 1), by fun_prop⟩, by simp, by simp [hg1]⟩, fun t => ?_⟩
          refine ⟨hg_in _, ?_⟩
          intro heqc
          change g ((1 - (t : ℝ)) * t₂ + (t : ℝ) * 1) = c at heqc
          by_cases ht0_eq : (t : ℝ) = 0
          · rw [ht0_eq] at heqc; simp at heqc; exact ht₂_ne heqc
          · have ht_gt : t₂ < (1 - (t : ℝ)) * t₂ + (t : ℝ) * 1 := by
              have hlt1 : t₂ < 1 := by
                by_contra hle
                have h1 : t₂ = 1 := le_antisymm ht₂_mem.1.2 (by linarith)
                rw [h1] at heqc; simp at heqc; exact hy.2 (hg1 ▸ heqc)
              have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0_eq)
              nlinarith
            have hmemT : (1 - (t : ℝ)) * t₂ + (t : ℝ) * 1 ∈ T := by
              refine ⟨⟨by nlinarith [t.2.1, t.2.2, ht₂_mem.1.1], by nlinarith [t.2.1, t.2.2, ht₂_mem.1.2]⟩, ?_⟩
              rw [Set.mem_preimage, heqc]
              exact Metric.mem_closedBall_self hR_pos.le
            exact not_lt_of_ge (le_csSup hT_bddU hmemT) ht_gt
        have ht1_t2 : JoinedIn (U \ {c}) (g t₁) (g t₂) := by
          refine (ball_diff_singleton_joinedIn (hcb_sub ht₁_mem.2) (hcb_sub ht₂_mem.2) ht₁_ne ht₂_ne).mono ?_
          intro z hz
          exact ⟨hball hz.1, hz.2⟩
        exact cc_mk_eq_of_joinedIn hx hy ((hx_t1.trans ht1_t2).trans ht2_y)
    exact ⟨Finite.of_injective f hf_inj, Nat.card_le_card_of_injective f hf_inj⟩

private noncomputable def segDir (c d : E2) : E2 := (1 / ‖d - c‖) • (d - c)

private lemma norm_segDir {c d : E2} (hcd : c ≠ d) : ‖segDir c d‖ = 1 := by
  have hpos : 0 < ‖d - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hcd.symm)
  simp [segDir, norm_smul, Real.norm_eq_abs, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']

private lemma inner_segment_rot90 {c d y z : E2} (hcd : c ≠ d)
    (hy : y ∈ segment ℝ c d) (hz : z ∈ segment ℝ c d) :
    inner ℝ (z - y) (rot90 (segDir c d)) = 0 := by
  rw [segment_eq_image] at hy hz
  obtain ⟨s, _, rfl⟩ := hy
  obtain ⟨t, _, rfl⟩ := hz
  have hcomb : ((1 - t) • c + t • d) - ((1 - s) • c + s • d) = (t - s) • (d - c) := by module
  have hpos : 0 < ‖d - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hcd.symm)
  have hdc : d - c = ‖d - c‖ • segDir c d := by
    simp [segDir, smul_smul, mul_inv_cancel₀ hpos.ne']
  rw [hcomb, hdc, smul_smul, real_inner_smul_left, inner_rot90, mul_zero]

private lemma inner_segment_dir_nonneg {c d z : E2} (hcd : c ≠ d) (hz : z ∈ segment ℝ c d) :
    0 ≤ inner ℝ (z - c) (segDir c d) := by
  rw [segment_eq_image] at hz
  obtain ⟨t, ht, rfl⟩ := hz
  have hcomb : (1 - t) • c + t • d - c = t • (d - c) := by module
  have hpos : 0 < ‖d - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hcd.symm)
  have hdc : d - c = ‖d - c‖ • segDir c d := by
    simp [segDir, smul_smul, mul_inv_cancel₀ hpos.ne']
  rw [hcomb, hdc, smul_smul, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_segDir hcd]
  nlinarith [ht.1]

private lemma mem_segment_of_ball_inner_zero {c d y z : E2} (hcd : c ≠ d)
    {t₀ r : ℝ} (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1) (hy : y = (1 - t₀) • c + t₀ • d)
    (hr1 : r ≤ t₀ * ‖d - c‖) (hr2 : r ≤ (1 - t₀) * ‖d - c‖)
    (hz : z ∈ Metric.ball y r) (hzn : inner ℝ (z - y) (rot90 (segDir c d)) = 0) :
    z ∈ segment ℝ c d := by
  have hpos : 0 < ‖d - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hcd.symm)
  let u := segDir c d
  have hu : ‖u‖ = 1 := norm_segDir hcd
  have hzy : z - y = inner ℝ (z - y) u • u := by
    have hdec := decomp_rot90 hu (z - y)
    rw [hzn, zero_smul, add_zero] at hdec
    exact hdec
  let α := inner ℝ (z - y) u
  have hα_abs : |α| < r := by
    have hlt : ‖z - y‖ < r := Metric.mem_ball.mp hz
    have hnorm : ‖z - y‖ = |α| := by
      rw [hzy, norm_smul, hu, mul_one, Real.norm_eq_abs]
    linarith
  have hα1 : |α| ≤ t₀ * ‖d - c‖ := le_trans hα_abs.le hr1
  have hα2 : |α| ≤ (1 - t₀) * ‖d - c‖ := le_trans hα_abs.le hr2
  have hz_eq : z = (1 - (t₀ + α / ‖d - c‖)) • c + (t₀ + α / ‖d - c‖) • d := by
    have h1 : z = y + α • u := eq_add_of_sub_eq' hzy
    rw [h1, hy]
    simp only [u, segDir, smul_smul]
    have : α * (1 / ‖d - c‖) = α / ‖d - c‖ := by ring
    rw [this]
    module
  rw [segment_eq_image]
  refine ⟨t₀ + α / ‖d - c‖, ⟨?_, ?_⟩, hz_eq.symm⟩
  · have hdiv : -(t₀) ≤ α / ‖d - c‖ := by
      rw [le_div_iff₀ hpos]
      linarith [neg_le_of_abs_le hα1]
    linarith
  · have hdiv : α / ‖d - c‖ ≤ 1 - t₀ := by
      rw [div_le_iff₀ hpos]
      linarith [le_of_abs_le hα2]
    linarith

private lemma joinedIn_signed_normal_to_mid {U : Set E2} (hU : IsOpen U) {c d : E2} (hcd : c ≠ d)
    (hopenSeg : openSegment ℝ c d ⊆ U)
    {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀)
    (hball_mid : Metric.ball ((1 / 2 : ℝ) • c + (1 / 2 : ℝ) • d) (2 * δ₀) ⊆ U)
    {t₀ r : ℝ} (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1) {y z : E2} (hy : y = (1 - t₀) • c + t₀ • d)
    (hr_pos : 0 < r) (hball_y : Metric.ball y r ⊆ U) (hz : z ∈ Metric.ball y r)
    {σ : ℝ} (hσ_sq : σ ^ 2 = 1) (hσ_pos : 0 < σ * inner ℝ (z - y) (rot90 (segDir c d))) :
    JoinedIn (U \ segment ℝ c d) z
      (((1 / 2 : ℝ) • c + (1 / 2 : ℝ) • d) + (σ * δ₀) • rot90 (segDir c d)) := by
  let u := segDir c d
  let n := rot90 u
  have hu : ‖u‖ = 1 := norm_segDir hcd
  have hn_norm : ‖n‖ = 1 := (norm_rot90 u).trans hu
  let mid : E2 := (1 / 2 : ℝ) • c + (1 / 2 : ℝ) • d
  have hy_mem : y ∈ openSegment ℝ c d := by
    rw [openSegment_eq_image]
    exact ⟨t₀, ht₀, hy.symm⟩
  have hmid_mem : mid ∈ openSegment ℝ c d := by
    rw [openSegment_eq_image]
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    simp [mid]; module
  have hseg_ym : segment ℝ y mid ⊆ U :=
    ((convex_openSegment c d).segment_subset hy_mem hmid_mem).trans hopenSeg
  obtain ⟨ε, hε_pos, hthick⟩ := (isCompact_seg y mid).exists_thickening_subset_open hU hseg_ym
  let η : ℝ := min (min (r / 2) (ε / 2)) δ₀
  have hη_pos : 0 < η := lt_min (lt_min (by positivity) (by positivity)) hδ₀_pos
  have hη_r : η < r := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (by linarith)
  have hη_ε : η < ε := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (by linarith)
  have hη_δ : η ≤ δ₀ := min_le_right _ _
  have hσ_abs : |σ| = 1 := sq_eq_one_iff.mp hσ_sq |>.elim (fun h => by simp [h]) (fun h => by simp [h])
  have hσn_norm : ‖(σ * η) • n‖ = η := by
    rw [norm_smul, hn_norm, mul_one, Real.norm_eq_abs, abs_mul, hσ_abs, one_mul, abs_of_pos hη_pos]
  have hyη_ball : y + (σ * η) • n ∈ Metric.ball y r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hσn_norm]; exact hη_r
  have hmidη_ball : mid + (σ * η) • n ∈ Metric.ball mid (2 * δ₀) := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hσn_norm]; linarith
  have hmidδ_ball : mid + (σ * δ₀) • n ∈ Metric.ball mid (2 * δ₀) := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hn_norm, mul_one,
      Real.norm_eq_abs, abs_mul, hσ_abs, one_mul, abs_of_pos hδ₀_pos]
    linarith
  have hy_seg : y ∈ segment ℝ c d := openSegment_subset_segment ℝ c d hy_mem
  have hmid_seg : mid ∈ segment ℝ c d := openSegment_subset_segment ℝ c d hmid_mem
  have h1 : JoinedIn (U \ segment ℝ c d) z (y + (σ * η) • n) := by
    refine joinedIn_segment fun w hw => ⟨hball_y ((convex_ball y r).segment_subset hz hyη_ball hw), ?_⟩
    intro hw_seg
    rw [segment_eq_image] at hw
    obtain ⟨s, hs, rfl⟩ := hw
    have hw_zero : inner ℝ (((1 - s) • z + s • (y + (σ * η) • n)) - y) n = 0 :=
      inner_segment_rot90 hcd hy_seg hw_seg
    have hcomb : (1 - s) • z + s • (y + (σ * η) • n) - y =
        (1 - s) • (z - y) + (s * σ * η) • n := by module
    rw [hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn_norm] at hw_zero
    have hmul : σ * ((1 - s) * inner ℝ (z - y) n + s * σ * η * 1 ^ 2) = 0 := by rw [hw_zero, mul_zero]
    have hmul' : (1 - s) * (σ * inner ℝ (z - y) n) + s * η * σ ^ 2 = 0 := by linarith
    rw [hσ_sq, mul_one] at hmul'
    by_cases hs0 : s = 0
    · subst hs0; linarith
    · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
      have ht1 : 0 ≤ (1 - s) * (σ * inner ℝ (z - y) n) := mul_nonneg (by linarith [hs.2]) hσ_pos.le
      have ht2 : 0 < s * η := mul_pos hs_pos hη_pos
      linarith
  have h2 : JoinedIn (U \ segment ℝ c d) (y + (σ * η) • n) (mid + (σ * η) • n) := by
    refine joinedIn_segment fun w hw => ⟨?_, ?_⟩
    · rw [segment_eq_image] at hw
      obtain ⟨s, hs, rfl⟩ := hw
      have hw_eq : (1 - s) • (y + (σ * η) • n) + s • (mid + (σ * η) • n) =
          ((1 - s) • y + s • mid) + (σ * η) • n := by module
      dsimp only
      rw [hw_eq]
      refine hthick (Metric.mem_thickening_iff.mpr ⟨(1 - s) • y + s • mid, ?_, ?_⟩)
      · rw [segment_eq_image]; exact ⟨s, hs, rfl⟩
      · rw [dist_eq_norm, add_sub_cancel_left, hσn_norm]; exact hη_ε
    · intro hw_seg
      rw [segment_eq_image] at hw
      obtain ⟨s, hs, rfl⟩ := hw
      have hw_zero : inner ℝ (((1 - s) • (y + (σ * η) • n) + s • (mid + (σ * η) • n)) - mid) n = 0 :=
        inner_segment_rot90 hcd hmid_seg hw_seg
      have hcomb : (1 - s) • (y + (σ * η) • n) + s • (mid + (σ * η) • n) - mid =
          (1 - s) • (y - mid) + (σ * η) • n := by module
      rw [hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        inner_segment_rot90 hcd hmid_seg hy_seg, mul_zero, zero_add,
        real_inner_self_eq_norm_sq, hn_norm] at hw_zero
      have hmul : σ * (σ * η * 1 ^ 2) = 0 := by rw [hw_zero, mul_zero]
      have hmul' : η * σ ^ 2 = 0 := by linarith
      rw [hσ_sq, mul_one] at hmul'
      linarith
  have h3 : JoinedIn (U \ segment ℝ c d) (mid + (σ * η) • n) (mid + (σ * δ₀) • n) := by
    refine joinedIn_segment fun w hw =>
      ⟨hball_mid ((convex_ball mid (2 * δ₀)).segment_subset hmidη_ball hmidδ_ball hw), ?_⟩
    intro hw_seg
    rw [segment_eq_image] at hw
    obtain ⟨s, hs, rfl⟩ := hw
    have hw_zero : inner ℝ (((1 - s) • (mid + (σ * η) • n) + s • (mid + (σ * δ₀) • n)) - mid) n = 0 :=
      inner_segment_rot90 hcd hmid_seg hw_seg
    have hcomb : (1 - s) • (mid + (σ * η) • n) + s • (mid + (σ * δ₀) • n) - mid =
        (σ * ((1 - s) * η + s * δ₀)) • n := by module
    rw [hcomb, real_inner_smul_left, real_inner_self_eq_norm_sq, hn_norm] at hw_zero
    have hmul : σ * (σ * ((1 - s) * η + s * δ₀) * 1 ^ 2) = 0 := by rw [hw_zero, mul_zero]
    have hmul' : ((1 - s) * η + s * δ₀) * σ ^ 2 = 0 := by linarith
    rw [hσ_sq, mul_one] at hmul'
    have hpos_comb : 0 < (1 - s) * η + s * δ₀ := by nlinarith [hs.1, hs.2, hη_pos, hδ₀_pos, hη_δ]
    linarith
  exact (h1.trans h2).trans h3

private lemma joinedIn_around_endpoint {U : Set E2} (hU : IsOpen U) {c d : E2} (hcd : c ≠ d)
    (hc : c ∈ U) (hopenSeg : openSegment ℝ c d ⊆ U)
    {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀)
    (hball_mid : Metric.ball ((1 / 2 : ℝ) • c + (1 / 2 : ℝ) • d) (2 * δ₀) ⊆ U) :
    JoinedIn (U \ segment ℝ c d)
      (((1 / 2 : ℝ) • c + (1 / 2 : ℝ) • d) + δ₀ • rot90 (segDir c d))
      (((1 / 2 : ℝ) • c + (1 / 2 : ℝ) • d) - δ₀ • rot90 (segDir c d)) := by
  let u := segDir c d
  let n := rot90 u
  have hu : ‖u‖ = 1 := norm_segDir hcd
  have hn_norm : ‖n‖ = 1 := (norm_rot90 u).trans hu
  let mid : E2 := (1 / 2 : ℝ) • c + (1 / 2 : ℝ) • d
  have hmid_mem : mid ∈ openSegment ℝ c d := by
    rw [openSegment_eq_image]
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    simp [mid]; module
  have hseg_cmid : segment ℝ c mid ⊆ U := by
    intro w hw
    rw [segment_eq_image] at hw
    obtain ⟨t, ht, rfl⟩ := hw
    by_cases ht0 : t = 0
    · subst ht0; simp [hc]
    · apply hopenSeg
      rw [openSegment_eq_image]
      have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      refine ⟨t / 2, ⟨by positivity, by linarith [ht.2]⟩, ?_⟩
      simp only [mid]; module
  obtain ⟨r, hr_pos, hball_c⟩ := Metric.isOpen_iff.mp hU c hc
  obtain ⟨ε, hε_pos, hthick⟩ := (isCompact_seg c mid).exists_thickening_subset_open hU hseg_cmid
  let η : ℝ := min (min (r / 2) (ε / 2)) δ₀
  have hη_pos : 0 < η := lt_min (lt_min (by positivity) (by positivity)) hδ₀_pos
  have hη_r : η < r := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (by linarith)
  have hη_ε : η < ε := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (by linarith)
  have hη_δ : η ≤ δ₀ := min_le_right _ _
  have hc_seg : c ∈ segment ℝ c d := left_mem_segment ℝ c d
  have hmid_seg : mid ∈ segment ℝ c d := openSegment_subset_segment ℝ c d hmid_mem
  have hleg1 : ∀ σ : ℝ, σ ^ 2 = 1 →
      JoinedIn (U \ segment ℝ c d) (mid + (σ * δ₀) • n) (c + (σ * η) • n) := by
    intro σ hσ_sq
    have hσ_abs : |σ| = 1 := sq_eq_one_iff.mp hσ_sq |>.elim (fun h => by simp [h]) (fun h => by simp [h])
    have hσn_norm : ‖(σ * η) • n‖ = η := by
      rw [norm_smul, hn_norm, mul_one, Real.norm_eq_abs, abs_mul, hσ_abs, one_mul, abs_of_pos hη_pos]
    have hmidη : mid + (σ * η) • n ∈ Metric.ball mid (2 * δ₀) := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hσn_norm]; linarith
    have hmidδ : mid + (σ * δ₀) • n ∈ Metric.ball mid (2 * δ₀) := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hn_norm, mul_one,
        Real.norm_eq_abs, abs_mul, hσ_abs, one_mul, abs_of_pos hδ₀_pos]
      linarith
    have ha : JoinedIn (U \ segment ℝ c d) (mid + (σ * δ₀) • n) (mid + (σ * η) • n) := by
      refine joinedIn_segment fun w hw =>
        ⟨hball_mid ((convex_ball mid (2 * δ₀)).segment_subset hmidδ hmidη hw), ?_⟩
      intro hw_seg
      rw [segment_eq_image] at hw
      obtain ⟨s, hs, rfl⟩ := hw
      have hw_zero := inner_segment_rot90 hcd hmid_seg hw_seg
      have hcomb : (1 - s) • (mid + (σ * δ₀) • n) + s • (mid + (σ * η) • n) - mid =
          (σ * ((1 - s) * δ₀ + s * η)) • n := by module
      rw [hcomb, real_inner_smul_left, real_inner_self_eq_norm_sq, hn_norm] at hw_zero
      have hmul : σ * (σ * ((1 - s) * δ₀ + s * η) * 1 ^ 2) = 0 := by rw [hw_zero, mul_zero]
      have hmul' : ((1 - s) * δ₀ + s * η) * σ ^ 2 = 0 := by linarith
      rw [hσ_sq, mul_one] at hmul'
      have : 0 < (1 - s) * δ₀ + s * η := by nlinarith [hs.1, hs.2, hη_pos, hδ₀_pos]
      linarith
    have hb : JoinedIn (U \ segment ℝ c d) (mid + (σ * η) • n) (c + (σ * η) • n) := by
      refine joinedIn_segment fun w hw => ⟨?_, ?_⟩
      · rw [segment_eq_image] at hw
        obtain ⟨s, hs, rfl⟩ := hw
        have hw_eq : (1 - s) • (mid + (σ * η) • n) + s • (c + (σ * η) • n) =
            ((1 - s) • mid + s • c) + (σ * η) • n := by module
        dsimp only
        rw [hw_eq]
        refine hthick (Metric.mem_thickening_iff.mpr ⟨(1 - s) • mid + s • c, ?_, ?_⟩)
        · rw [segment_eq_image]
          exact ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, by module⟩
        · rw [dist_eq_norm, add_sub_cancel_left, hσn_norm]; exact hη_ε
      · intro hw_seg
        rw [segment_eq_image] at hw
        obtain ⟨s, hs, rfl⟩ := hw
        have hw_zero := inner_segment_rot90 hcd hmid_seg hw_seg
        have hcomb : (1 - s) • (mid + (σ * η) • n) + s • (c + (σ * η) • n) - mid =
            s • (c - mid) + (σ * η) • n := by module
        rw [hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          inner_segment_rot90 hcd hmid_seg hc_seg, mul_zero, zero_add,
          real_inner_self_eq_norm_sq, hn_norm] at hw_zero
        have hmul : σ * (σ * η * 1 ^ 2) = 0 := by rw [hw_zero, mul_zero]
        have hmul' : η * σ ^ 2 = 0 := by linarith
        rw [hσ_sq, mul_one] at hmul'
        linarith
    exact ha.trans hb
  have hleg2 : ∀ σ : ℝ, σ ^ 2 = 1 →
      JoinedIn (U \ segment ℝ c d) (c + (σ * η) • n) (c - η • u) := by
    intro σ hσ_sq
    have hσ_abs : |σ| = 1 := sq_eq_one_iff.mp hσ_sq |>.elim (fun h => by simp [h]) (fun h => by simp [h])
    have hc1 : c + (σ * η) • n ∈ Metric.ball c r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hn_norm, mul_one,
        Real.norm_eq_abs, abs_mul, hσ_abs, one_mul, abs_of_pos hη_pos]
      exact hη_r
    have hc2 : c - η • u ∈ Metric.ball c r := by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hu, mul_one,
        Real.norm_eq_abs, abs_of_pos hη_pos]
      exact hη_r
    refine joinedIn_segment fun w hw => ⟨hball_c ((convex_ball c r).segment_subset hc1 hc2 hw), ?_⟩
    intro hw_seg
    rw [segment_eq_image] at hw
    obtain ⟨s, hs, rfl⟩ := hw
    have hw_zero := inner_segment_rot90 hcd hc_seg hw_seg
    have hcomb : (1 - s) • (c + (σ * η) • n) + s • (c - η • u) - c =
        ((1 - s) * σ * η) • n - (s * η) • u := by module
    rw [hcomb, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hn_norm, inner_rot90, mul_zero, sub_zero] at hw_zero
    have hs1 : s = 1 := by
      by_contra hs_ne
      have h1s : 0 < 1 - s := lt_of_le_of_ne (by linarith [hs.2]) (sub_ne_zero.mpr (Ne.symm hs_ne)).symm
      have hmul : σ * ((1 - s) * σ * η * 1 ^ 2) = 0 := by rw [hw_zero, mul_zero]
      have hmul' : (1 - s) * η * σ ^ 2 = 0 := by linarith
      rw [hσ_sq, mul_one] at hmul'
      have : 0 < (1 - s) * η := mul_pos h1s hη_pos
      linarith
    subst hs1
    simp only [sub_self, zero_smul, one_smul, zero_add] at hw_seg
    have hge : 0 ≤ inner ℝ ((c - η • u) - c) u := inner_segment_dir_nonneg hcd hw_seg
    have hlt : inner ℝ ((c - η • u) - c) u = -η := by
      rw [sub_sub_cancel_left, inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu]
      ring
    linarith
  have jp := (hleg1 1 (by norm_num)).trans (hleg2 1 (by norm_num))
  have jn := ((hleg1 (-1) (by norm_num)).trans (hleg2 (-1) (by norm_num))).symm
  rw [one_mul] at jp
  rw [neg_one_mul, neg_smul, ← sub_eq_add_neg] at jn
  exact jp.trans jn

private lemma openSeg_reps {U : Set E2} (hU : IsOpen U) {c d : E2} (hcd : c ≠ d)
    (hc_out : c ∉ U) (hd_out : d ∉ U) (hopenSeg : openSegment ℝ c d ⊆ U)
    {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀)
    (hball_mid : Metric.ball ((1 / 2 : ℝ) • c + (1 / 2 : ℝ) • d) (2 * δ₀) ⊆ U)
    {x : E2} (hx : x ∈ U \ segment ℝ c d)
    (hx_mid : JoinedIn U x ((1 / 2 : ℝ) • c + (1 / 2 : ℝ) • d)) :
    JoinedIn (U \ segment ℝ c d) x
        (((1 / 2 : ℝ) • c + (1 / 2 : ℝ) • d) + δ₀ • rot90 (segDir c d)) ∨
      JoinedIn (U \ segment ℝ c d) x
        (((1 / 2 : ℝ) • c + (1 / 2 : ℝ) • d) - δ₀ • rot90 (segDir c d)) := by
  let mid : E2 := (1 / 2 : ℝ) • c + (1 / 2 : ℝ) • d
  let n : E2 := rot90 (segDir c d)
  obtain ⟨γ, hγ⟩ := hx_mid
  let g : ℝ → E2 := fun s => γ (Set.projIcc 0 1 zero_le_one s)
  have hg_cont : Continuous g := γ.continuous.comp continuous_projIcc
  have hg_in : ∀ s, g s ∈ U := fun s => hγ _
  have hg0 : g 0 = x := by simp [g]
  have hg1 : g 1 = mid := by simp [g, mid]
  let K : Set E2 := segment ℝ c d
  let T : Set ℝ := Set.Icc 0 1 ∩ g ⁻¹' K
  have hmid_K : mid ∈ K := openSegment_subset_segment ℝ c d
    (openSegment_eq_image ℝ c d ▸ ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by simp [mid]; module⟩)
  have hT_ne : T.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, show g 1 ∈ K by rw [hg1]; exact hmid_K⟩
  have hT_closed : IsClosed T := isClosed_Icc.inter ((isCompact_seg c d).isClosed.preimage hg_cont)
  have hT_bdd : BddBelow T := ⟨0, fun _ ht => ht.1.1⟩
  let s₀ : ℝ := sInf T
  have hs₀_mem : s₀ ∈ T := hT_closed.csInf_mem hT_ne hT_bdd
  have hs₀_pos : 0 < s₀ := by
    refine lt_of_le_of_ne hs₀_mem.1.1 ?_
    intro h0
    have hxK : x ∈ K := by rw [← hg0, h0]; exact hs₀_mem.2
    exact hx.2 hxK
  let y : E2 := g s₀
  have hy_U : y ∈ U := hg_in s₀
  have hy_K : y ∈ K := hs₀_mem.2
  have hy_open : y ∈ openSegment ℝ c d := by
    rcases eq_or_ne y c with hyc_eq | hyc
    · exact absurd (hyc_eq ▸ hy_U) hc_out
    · rcases eq_or_ne y d with hyd_eq | hyd
      · exact absurd (hyd_eq ▸ hy_U) hd_out
      · exact (openSegment_iff_segment_ne hcd).mpr ⟨hy_K, hyc, hyd⟩
  rw [openSegment_eq_image] at hy_open
  obtain ⟨t₀, ht₀, hy_eq⟩ := hy_open
  obtain ⟨r₀, hr₀_pos, hball_y0⟩ := Metric.isOpen_iff.mp hU y hy_U
  have hnorm_dc : 0 < ‖d - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hcd.symm)
  let r : ℝ := min r₀ (min (t₀ * ‖d - c‖) ((1 - t₀) * ‖d - c‖))
  have hr_pos : 0 < r := lt_min hr₀_pos (lt_min (mul_pos ht₀.1 hnorm_dc) (mul_pos (by linarith [ht₀.2]) hnorm_dc))
  have hball_y : Metric.ball y r ⊆ U :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hball_y0
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt r hr_pos
  have hm_pos : 0 < min (δ / 2) (s₀ / 2) := lt_min (by positivity) (by positivity)
  let s₁ : ℝ := max 0 (s₀ - min (δ / 2) (s₀ / 2))
  have hs₁_nonneg : 0 ≤ s₁ := le_max_left _ _
  have hs₁_lt : s₁ < s₀ := max_lt hs₀_pos (by linarith)
  have hs₁_le1 : s₁ ≤ 1 := le_trans hs₁_lt.le hs₀_mem.1.2
  have hs₁_dist : dist s₁ s₀ < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs₁_lt)]
    have : s₀ - s₁ ≤ min (δ / 2) (s₀ / 2) := by
      have := le_max_right (0 : ℝ) (s₀ - min (δ / 2) (s₀ / 2))
      linarith
    linarith [min_le_left (δ / 2) (s₀ / 2)]
  have hgs₁_ball : g s₁ ∈ Metric.ball y r := Metric.mem_ball.mpr (hδ hs₁_dist)
  have hx_s1 : JoinedIn (U \ K) x (g s₁) := by
    refine ⟨⟨⟨fun t => g ((t : ℝ) * s₁), by fun_prop⟩, by simp [hg0], by simp⟩, fun t => ?_⟩
    refine ⟨hg_in _, ?_⟩
    intro hmemK
    change g ((t : ℝ) * s₁) ∈ K at hmemK
    have ht_lt : (t : ℝ) * s₁ < s₀ := lt_of_le_of_lt (mul_le_of_le_one_left hs₁_nonneg t.2.2) hs₁_lt
    have hmemT : (t : ℝ) * s₁ ∈ T := ⟨⟨mul_nonneg t.2.1 hs₁_nonneg,
      le_trans (mul_le_of_le_one_left hs₁_nonneg t.2.2) hs₁_le1⟩, hmemK⟩
    exact not_lt_of_ge (csInf_le hT_bdd hmemT) ht_lt
  have hgs₁_notK : g s₁ ∉ K := by
    intro hmemK
    have hmemT : s₁ ∈ T := ⟨⟨hs₁_nonneg, hs₁_le1⟩, hmemK⟩
    exact not_lt_of_ge (csInf_le hT_bdd hmemT) hs₁_lt
  have hinner_ne : inner ℝ (g s₁ - y) n ≠ 0 := by
    intro hz
    exact hgs₁_notK (mem_segment_of_ball_inner_zero hcd ht₀ hy_eq.symm
      (le_trans (min_le_right _ _) (min_le_left _ _))
      (le_trans (min_le_right _ _) (min_le_right _ _)) hgs₁_ball hz)
  rcases lt_or_gt_of_ne hinner_ne with hneg | hpos
  · right
    have h1 := joinedIn_signed_normal_to_mid hU hcd hopenSeg hδ₀_pos hball_mid ht₀ hy_eq.symm
      hr_pos hball_y hgs₁_ball (σ := -1) (by norm_num) (by linarith)
    simpa [mid, n, neg_one_mul, neg_smul, sub_eq_add_neg] using hx_s1.trans h1
  · left
    have h1 := joinedIn_signed_normal_to_mid hU hcd hopenSeg hδ₀_pos hball_mid ht₀ hy_eq.symm
      hr_pos hball_y hgs₁_ball (σ := 1) (by norm_num) (by linarith)
    simpa [mid, n, one_mul] using hx_s1.trans h1

private lemma card_cc_diff_openSegment {U : Set E2} (hU : IsOpen U) {c d : E2} (hcd : c ≠ d)
    (hc_out : c ∉ U) (hd_out : d ∉ U) (hopenSeg : openSegment ℝ c d ⊆ U)
    (hfin : Finite (ConnectedComponents ↥U)) :
    Finite (ConnectedComponents ↥(U \ openSegment ℝ c d)) ∧
      Nat.card (ConnectedComponents ↥(U \ openSegment ℝ c d)) ≤
        Nat.card (ConnectedComponents ↥U) + 1 := by
  have hEq : U \ openSegment ℝ c d = U \ segment ℝ c d := by
    ext x
    constructor
    · rintro ⟨hxU, hx_not⟩
      refine ⟨hxU, fun hx_seg => hx_not ?_⟩
      rcases eq_or_ne x c with rfl | hxc
      · exact absurd hxU hc_out
      · rcases eq_or_ne x d with rfl | hxd
        · exact absurd hxU hd_out
        · exact (openSegment_iff_segment_ne hcd).mpr ⟨hx_seg, hxc, hxd⟩
    · rintro ⟨hxU, hx_not⟩
      exact ⟨hxU, fun hx_op => hx_not (openSegment_subset_segment ℝ c d hx_op)⟩
  rw [hEq]
  let U' := U \ segment ℝ c d
  have hU' : IsOpen U' := hU.sdiff (isCompact_seg c d).isClosed
  let mid : E2 := (1 / 2 : ℝ) • c + (1 / 2 : ℝ) • d
  let n : E2 := rot90 (segDir c d)
  have hmid_open : mid ∈ openSegment ℝ c d := by
    rw [openSegment_eq_image]
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    simp [mid]; module
  have hmid_U : mid ∈ U := hopenSeg hmid_open
  obtain ⟨r₀, hr₀_pos, hball_r₀⟩ := Metric.isOpen_iff.mp hU mid hmid_U
  let δ₀ : ℝ := r₀ / 4
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hball_mid : Metric.ball mid (2 * δ₀) ⊆ U :=
    (Metric.ball_subset_ball (by dsimp only [δ₀]; linarith)).trans hball_r₀
  have hq_mem : ∀ σ : ℝ, σ ^ 2 = 1 → mid + (σ * δ₀) • n ∈ U' := by
    intro σ hσ_sq
    have hσ_abs : |σ| = 1 := sq_eq_one_iff.mp hσ_sq |>.elim (fun h => by simp [h]) (fun h => by simp [h])
    have hn_norm : ‖n‖ = 1 := (norm_rot90 _).trans (norm_segDir hcd)
    refine ⟨hball_mid ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hn_norm, mul_one,
        Real.norm_eq_abs, abs_mul, hσ_abs, one_mul, abs_of_pos hδ₀_pos]
      dsimp only [δ₀]; linarith
    · intro hseg
      have hmid_seg : mid ∈ segment ℝ c d := openSegment_subset_segment ℝ c d hmid_open
      have hz := inner_segment_rot90 hcd hmid_seg hseg
      rw [add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn_norm] at hz
      have hmul : σ * (σ * δ₀ * 1 ^ 2) = 0 := by rw [hz, mul_zero]
      have hmul' : δ₀ * σ ^ 2 = 0 := by linarith
      rw [hσ_sq, mul_one] at hmul'
      linarith
  let qPos : ↥U' := ⟨mid + δ₀ • n, by simpa using hq_mem 1 (by norm_num)⟩
  let qNeg : ↥U' := ⟨mid - δ₀ • n, by simpa [sub_eq_add_neg] using hq_mem (-1) (by norm_num)⟩
  classical
  let f : ConnectedComponents ↥U' → ConnectedComponents ↥U := ccLiftSub Set.sdiff_subset
  let ccMid : ConnectedComponents ↥U := ConnectedComponents.mk ⟨mid, hmid_U⟩
  let embed : ConnectedComponents ↥U' → ConnectedComponents ↥U ⊕ Unit :=
    fun cc => if f cc ≠ ccMid then Sum.inl (f cc)
      else if cc = ConnectedComponents.mk qPos then Sum.inl ccMid
      else Sum.inr ()
  have hf_eq_of_ne : ∀ cc₁ cc₂ : ConnectedComponents ↥U',
      f cc₁ = f cc₂ → f cc₁ ≠ ccMid → cc₁ = cc₂ := by
    intro cc₁ cc₂ hfeq hfne
    obtain ⟨⟨x, hx⟩, rfl⟩ := ConnectedComponents.surjective_coe cc₁
    obtain ⟨⟨y, hy⟩, rfl⟩ := ConnectedComponents.surjective_coe cc₂
    have hxy : JoinedIn U x y := joinedIn_of_cc_mk_eq hU hx.1 hy.1 hfeq
    obtain ⟨γ, hγ⟩ := hxy
    refine cc_mk_eq_of_joinedIn hx hy ⟨γ, fun t => ⟨hγ t, fun ht_seg => ?_⟩⟩
    have ht_open : γ t ∈ openSegment ℝ c d := by
      rcases eq_or_ne (γ t) c with heqc | hnc
      · exact absurd (heqc ▸ hγ t) hc_out
      · rcases eq_or_ne (γ t) d with heqd | hnd
        · exact absurd (heqd ▸ hγ t) hd_out
        · exact (openSegment_iff_segment_ne hcd).mpr ⟨ht_seg, hnc, hnd⟩
    have hγt_mid : JoinedIn U (γ t) mid :=
      joinedIn_segment (((convex_openSegment c d).segment_subset ht_open hmid_open).trans hopenSeg)
    have hx_γt : JoinedIn U x (γ t) :=
      ⟨⟨⟨fun s => γ ⟨(s : ℝ) * t, mul_nonneg s.2.1 t.2.1, mul_le_one₀ s.2.2 t.2.1 t.2.2⟩,
        by fun_prop⟩, by simp, by simp⟩, fun s => hγ _⟩
    exact hfne (cc_mk_eq_of_joinedIn hx.1 hmid_U (hx_γt.trans hγt_mid))
  have hmid_dichot : ∀ cc : ConnectedComponents ↥U', f cc = ccMid →
      cc = ConnectedComponents.mk qPos ∨ cc = ConnectedComponents.mk qNeg := by
    intro cc hfc
    obtain ⟨⟨x, hx⟩, rfl⟩ := ConnectedComponents.surjective_coe cc
    have hx_mid : JoinedIn U x mid := joinedIn_of_cc_mk_eq hU hx.1 hmid_U hfc
    rcases openSeg_reps hU hcd hc_out hd_out hopenSeg hδ₀_pos hball_mid hx hx_mid with h1 | h2
    · left; exact cc_mk_eq_of_joinedIn hx qPos.2 h1
    · right; exact cc_mk_eq_of_joinedIn hx qNeg.2 h2
  have hembed_inj : Function.Injective embed := by
    intro c₁ c₂ heq
    dsimp only [embed] at heq
    by_cases h1 : f c₁ ≠ ccMid <;> by_cases h2 : f c₂ ≠ ccMid
    · rw [if_pos h1, if_pos h2] at heq
      injection heq with hfeq
      exact hf_eq_of_ne c₁ c₂ hfeq h1
    · rw [if_pos h1] at heq
      rw [if_neg h2] at heq
      split_ifs at heq with hpos2
      injection heq with hfc
      exact absurd hfc h1
    · rw [if_neg h1, if_pos h2] at heq
      split_ifs at heq with hpos1
      injection heq with hfc
      exact absurd hfc.symm h2
    · rw [if_neg h1, if_neg h2] at heq
      push Not at h1 h2
      by_cases hpos1 : c₁ = ConnectedComponents.mk qPos <;>
        by_cases hpos2 : c₂ = ConnectedComponents.mk qPos
      · exact hpos1.trans hpos2.symm
      · rw [if_pos hpos1, if_neg hpos2] at heq; cases heq
      · rw [if_neg hpos1, if_pos hpos2] at heq; cases heq
      · rcases hmid_dichot c₁ h1 with hq1 | hq1
        · exact absurd hq1 hpos1
        · rcases hmid_dichot c₂ h2 with hq2 | hq2
          · exact absurd hq2 hpos2
          · exact hq1.trans hq2.symm
  have hfin_sum : Finite (ConnectedComponents ↥U ⊕ Unit) := inferInstance
  have hfin_U' : Finite (ConnectedComponents ↥U') := Finite.of_injective embed hembed_inj
  have hcard : Nat.card (ConnectedComponents ↥U') ≤ Nat.card (ConnectedComponents ↥U ⊕ Unit) :=
    Nat.card_le_card_of_injective embed hembed_inj
  have hcard_sum : Nat.card (ConnectedComponents ↥U ⊕ Unit) =
      Nat.card (ConnectedComponents ↥U) + 1 := by
    rw [Nat.card_sum, show Nat.card Unit = 1 from Nat.card_unique]
  exact ⟨hfin_U', hcard.trans_eq hcard_sum⟩

private lemma card_cc_diff_ico {U : Set E2} (hU : IsOpen U) {c d : E2} (hcd : c ≠ d)
    (hc : c ∈ U) (hd_out : d ∉ U) (hopenSeg : openSegment ℝ c d ⊆ U)
    (hfin : Finite (ConnectedComponents ↥U)) :
    Finite (ConnectedComponents ↥(U \ segment ℝ c d)) ∧
      Nat.card (ConnectedComponents ↥(U \ segment ℝ c d)) ≤
        Nat.card (ConnectedComponents ↥U) := by
  let U1 := U \ {c}
  have hU1 : IsOpen U1 := hU.sdiff isClosed_singleton
  have h1 := card_cc_diff_singleton hU c hfin
  have hU1_open : openSegment ℝ c d ⊆ U1 := by
    intro x hx
    refine ⟨hopenSeg hx, ?_⟩
    intro heqc
    exact ((openSegment_iff_segment_ne hcd).mp (heqc ▸ hx)).2.1 rfl
  have hc1_out : c ∉ U1 := fun h => h.2 rfl
  have hd1_out : d ∉ U1 := fun h => hd_out h.1
  have h2 := card_cc_diff_openSegment hU1 hcd hc1_out hd1_out hU1_open h1.1
  have hEq : U \ segment ℝ c d = U1 \ openSegment ℝ c d := by
    ext x
    constructor
    · rintro ⟨hxU, hx_seg⟩
      refine ⟨⟨hxU, fun hxc => hx_seg (hxc ▸ left_mem_segment ℝ c d)⟩,
        fun hx_op => hx_seg (openSegment_subset_segment ℝ c d hx_op)⟩
    · rintro ⟨⟨hxU, hxc⟩, hx_op⟩
      refine ⟨hxU, fun hx_seg => ?_⟩
      rcases eq_or_ne x c with rfl | hne_c
      · exact hxc rfl
      · rcases eq_or_ne x d with rfl | hne_d
        · exact hd_out hxU
        · exact hx_op ((openSegment_iff_segment_ne hcd).mpr ⟨hx_seg, hne_c, hne_d⟩)
  rw [hEq]
  refine ⟨h2.1, ?_⟩
  let mid : E2 := (1 / 2 : ℝ) • c + (1 / 2 : ℝ) • d
  let n : E2 := rot90 (segDir c d)
  have hmid_open : mid ∈ openSegment ℝ c d := by
    rw [openSegment_eq_image]
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    simp [mid]; module
  have hmid_U : mid ∈ U := hopenSeg hmid_open
  obtain ⟨r₀, hr₀_pos, hball_r₀⟩ := Metric.isOpen_iff.mp hU mid hmid_U
  have hnorm_dc : 0 < ‖d - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hcd.symm)
  let δ₀ : ℝ := min (r₀ / 4) (‖d - c‖ / 8)
  have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (by positivity)
  have hball_mid : Metric.ball mid (2 * δ₀) ⊆ U :=
    (Metric.ball_subset_ball (by dsimp only [δ₀]; linarith [min_le_left (r₀ / 4) (‖d - c‖ / 8)])).trans hball_r₀
  have hball_mid_U1 : Metric.ball mid (2 * δ₀) ⊆ U1 := by
    intro z hz
    refine ⟨hball_mid hz, ?_⟩
    intro hzc
    rw [Metric.mem_ball, hzc, dist_eq_norm] at hz
    have hcm : c - mid = -(1 / 2 : ℝ) • (d - c) := by simp [mid]; module
    have hnorm_cm : ‖c - mid‖ = ‖d - c‖ / 2 := by
      rw [hcm, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      ring
    dsimp only [δ₀] at hz
    linarith [min_le_right (r₀ / 4) (‖d - c‖ / 8)]
  have haround := joinedIn_around_endpoint hU hcd hc hopenSeg hδ₀_pos hball_mid
  let U' := U \ segment ℝ c d
  have hq_mem : ∀ σ : ℝ, σ ^ 2 = 1 → mid + (σ * δ₀) • n ∈ U' := by
    intro σ hσ_sq
    have hσ_abs : |σ| = 1 := sq_eq_one_iff.mp hσ_sq |>.elim (fun h => by simp [h]) (fun h => by simp [h])
    have hn_norm : ‖n‖ = 1 := (norm_rot90 _).trans (norm_segDir hcd)
    refine ⟨hball_mid ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hn_norm, mul_one,
        Real.norm_eq_abs, abs_mul, hσ_abs, one_mul, abs_of_pos hδ₀_pos]
      dsimp only [δ₀]; linarith [min_le_left (r₀ / 4) (‖d - c‖ / 8)]
    · intro hseg
      have hmid_seg : mid ∈ segment ℝ c d := openSegment_subset_segment ℝ c d hmid_open
      have hz := inner_segment_rot90 hcd hmid_seg hseg
      rw [add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn_norm] at hz
      have hmul : σ * (σ * δ₀ * 1 ^ 2) = 0 := by rw [hz, mul_zero]
      have hmul' : δ₀ * σ ^ 2 = 0 := by linarith
      rw [hσ_sq, mul_one] at hmul'
      linarith
  have hqPos_U' : mid + δ₀ • n ∈ U' := by simpa using hq_mem 1 (by norm_num)
  have hqNeg_U' : mid - δ₀ • n ∈ U' := by simpa [sub_eq_add_neg] using hq_mem (-1) (by norm_num)
  have hEq_seg : U1 \ openSegment ℝ c d = U1 \ segment ℝ c d := by
    ext x
    constructor
    · rintro ⟨hx1, hx_op⟩
      refine ⟨hx1, fun hx_seg => hx_op ?_⟩
      rcases eq_or_ne x c with rfl | hnc
      · exact absurd rfl hx1.2
      · rcases eq_or_ne x d with rfl | hnd
        · exact absurd hx1.1 hd_out
        · exact (openSegment_iff_segment_ne hcd).mpr ⟨hx_seg, hnc, hnd⟩
    · rintro ⟨hx1, hx_seg⟩
      exact ⟨hx1, fun hx_op => hx_seg (openSegment_subset_segment ℝ c d hx_op)⟩
  let f : ConnectedComponents ↥(U1 \ openSegment ℝ c d) → ConnectedComponents ↥U1 :=
    ccLiftSub Set.sdiff_subset
  have hU1_seg_eq : U1 \ segment ℝ c d = U' := by rw [← hEq_seg, ← hEq]
  have hf_inj : Function.Injective f := by
    intro cc₁ cc₂ hfeq
    obtain ⟨⟨x, hx⟩, rfl⟩ := ConnectedComponents.surjective_coe cc₁
    obtain ⟨⟨y, hy⟩, rfl⟩ := ConnectedComponents.surjective_coe cc₂
    have hxy : JoinedIn U1 x y := joinedIn_of_cc_mk_eq hU1 hx.1 hy.1 hfeq
    have hxU' : x ∈ U' := by dsimp only [U']; rw [hEq]; exact hx
    have hyU' : y ∈ U' := by dsimp only [U']; rw [hEq]; exact hy
    have hmid_U1 : mid ∈ U1 := hU1_open hmid_open
    let ccMid : ConnectedComponents ↥U1 := ConnectedComponents.mk ⟨mid, hmid_U1⟩
    by_cases hxm : (ConnectedComponents.mk ⟨x, hx.1⟩ : ConnectedComponents ↥U1) = ccMid
    · have hym : (ConnectedComponents.mk ⟨y, hy.1⟩ : ConnectedComponents ↥U1) = ccMid :=
        hfeq.symm.trans hxm
      have hx_mid : JoinedIn U1 x mid := joinedIn_of_cc_mk_eq hU1 hx.1 hmid_U1 hxm
      have hy_mid : JoinedIn U1 y mid := joinedIn_of_cc_mk_eq hU1 hy.1 hmid_U1 hym
      have hrep : ∀ {z : E2}, z ∈ U' → JoinedIn U1 z mid → JoinedIn U' z (mid + δ₀ • n) := by
        intro z hzU' hz_mid
        have hz1 : z ∈ U1 \ segment ℝ c d := hU1_seg_eq.symm ▸ hzU'
        rcases openSeg_reps hU1 hcd hc1_out hd1_out hU1_open hδ₀_pos hball_mid_U1 hz1 hz_mid with
            hpos | hneg
        · exact hpos.mono fun _ hw => hU1_seg_eq ▸ hw
        · exact (hneg.mono fun _ hw => hU1_seg_eq ▸ hw).trans haround.symm
      have hxz := hrep hxU' hx_mid
      have hyz := hrep hyU' hy_mid
      refine cc_mk_eq_of_joinedIn hx hy ?_
      exact (hxz.trans hyz.symm).mono fun _ hw => hEq ▸ hw
    · obtain ⟨γ, hγ⟩ := hxy
      refine cc_mk_eq_of_joinedIn hx hy ⟨γ, fun t => ⟨hγ t, fun ht_op => hxm ?_⟩⟩
      have hγt_mid : JoinedIn U1 (γ t) mid :=
        joinedIn_segment (((convex_openSegment c d).segment_subset ht_op hmid_open).trans hU1_open)
      have hx_γt : JoinedIn U1 x (γ t) :=
        ⟨⟨⟨fun s => γ ⟨(s : ℝ) * t, mul_nonneg s.2.1 t.2.1, mul_le_one₀ s.2.2 t.2.1 t.2.2⟩,
          by fun_prop⟩, by simp, by simp⟩, fun s => hγ _⟩
      exact cc_mk_eq_of_joinedIn hx.1 hmid_U1 (hx_γt.trans hγt_mid)
  haveI : Finite (ConnectedComponents ↥U1) := h1.1
  exact (Nat.card_le_card_of_injective f hf_inj).trans h1.2

private lemma card_cc_diff_segment {U : Set E2} (hU : IsOpen U) {c d : E2} (hcd : c ≠ d)
    (hseg : segment ℝ c d ⊆ U) (hfin : Finite (ConnectedComponents ↥U)) :
    Finite (ConnectedComponents ↥(U \ segment ℝ c d)) ∧
      Nat.card (ConnectedComponents ↥(U \ segment ℝ c d)) ≤
        Nat.card (ConnectedComponents ↥U) := by
  let U1 := U \ {d}
  have hU1 : IsOpen U1 := hU.sdiff isClosed_singleton
  have h1 := card_cc_diff_singleton hU d hfin
  have hc1 : c ∈ U1 := ⟨hseg (left_mem_segment ℝ c d), hcd⟩
  have hd1_out : d ∉ U1 := fun h => h.2 rfl
  have hopen1 : openSegment ℝ c d ⊆ U1 := by
    intro x hx
    refine ⟨hseg (openSegment_subset_segment ℝ c d hx), ?_⟩
    exact ((openSegment_iff_segment_ne hcd).mp hx).2.2
  have h2 := card_cc_diff_ico hU1 hcd hc1 hd1_out hopen1 h1.1
  have hEq : U \ segment ℝ c d = U1 \ segment ℝ c d := by
    ext x
    constructor
    · rintro ⟨hxU, hx_seg⟩
      exact ⟨⟨hxU, fun hxd => hx_seg (hxd ▸ right_mem_segment ℝ c d)⟩, hx_seg⟩
    · rintro ⟨⟨hxU, _⟩, hx_seg⟩
      exact ⟨hxU, hx_seg⟩
  rw [hEq]
  exact ⟨h2.1, h2.2.trans h1.2⟩

private noncomputable def triVert (c : E2) (R φ : ℝ) (e : Fin 3) : E2 :=
  c + R • pt (φ + (e.1 : ℝ) * (2 * Real.pi / 3))

private noncomputable def triEdge (c : E2) (R φ : ℝ) (e : Fin 3) : Set E2 :=
  segment ℝ (triVert c R φ e) (triVert c R φ (e + 1))

private noncomputable def triSet (c : E2) (R φ : ℝ) : Set E2 :=
  ⋃ e : Fin 3, triEdge c R φ e

private lemma isCompact_triSet (c : E2) (R φ : ℝ) : IsCompact (triSet c R φ) := by
  refine isCompact_iUnion fun e => isCompact_seg _ _

private lemma triVert_ne_succ (c : E2) {R : ℝ} (hR : 0 < R) (φ : ℝ) (e : Fin 3) :
    triVert c R φ e ≠ triVert c R φ (e + 1) := by
  intro heq
  have hsub : triVert c R φ (e + 1) - triVert c R φ e = 0 := by rw [heq, sub_self]
  have hnorm : ‖triVert c R φ (e + 1) - triVert c R φ e‖ ^ 2 = 0 := by rw [hsub, norm_zero, zero_pow two_ne_zero]
  have hdiff : ∀ θ : ℝ, ‖pt (θ + 2 * Real.pi / 3) - pt θ‖ ^ 2 = 3 := by
    intro θ
    rw [norm_sub_sq_real, norm_pt, norm_pt, inner_pt,
      show θ + 2 * Real.pi / 3 - θ = 2 * Real.pi / 3 by ring, cos_two_pi_div_three]
    ring
  rcases e with ⟨e, he⟩
  interval_cases e
  · change ‖triVert c R φ 1 - triVert c R φ 0‖ ^ 2 = 0 at hnorm
    have hpt_diff : triVert c R φ 1 - triVert c R φ 0 =
        R • (pt (φ + 2 * Real.pi / 3) - pt φ) := by
      simp [triVert, smul_sub]
    rw [hpt_diff, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hdiff] at hnorm
    nlinarith
  · change ‖triVert c R φ 2 - triVert c R φ 1‖ ^ 2 = 0 at hnorm
    have hpt_diff : triVert c R φ 2 - triVert c R φ 1 =
        R • (pt (φ + 2 * Real.pi / 3 + 2 * Real.pi / 3) - pt (φ + 2 * Real.pi / 3)) := by
      simp only [triVert, Fin.val_two, Fin.val_one]
      have ha : φ + ((2 : ℕ) : ℝ) * (2 * Real.pi / 3) = φ + 2 * Real.pi / 3 + 2 * Real.pi / 3 := by
        push_cast; ring
      have hb : φ + ((1 : ℕ) : ℝ) * (2 * Real.pi / 3) = φ + 2 * Real.pi / 3 := by
        push_cast; ring
      rw [ha, hb]; module
    rw [hpt_diff, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hdiff] at hnorm
    nlinarith
  · change ‖triVert c R φ 0 - triVert c R φ 2‖ ^ 2 = 0 at hnorm
    have hpt_diff : triVert c R φ 0 - triVert c R φ 2 =
        R • (pt (φ + 4 * Real.pi / 3 + 2 * Real.pi / 3) - pt (φ + 4 * Real.pi / 3)) := by
      simp only [triVert, Fin.val_zero, Fin.val_two, Nat.cast_zero, zero_mul, add_zero]
      have ha : φ + 4 * Real.pi / 3 + 2 * Real.pi / 3 = φ + 2 * Real.pi := by ring
      have hb : φ + ((2 : ℕ) : ℝ) * (2 * Real.pi / 3) = φ + 4 * Real.pi / 3 := by
        push_cast; ring
      rw [ha, hb, pt_add_two_pi]; module
    rw [hpt_diff, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hdiff] at hnorm
    nlinarith

private lemma hexagram_toSet_eq (h : Hexagram) :
    h.toSet = triSet h.center h.radius h.angle ∪
      triSet h.center h.radius (h.angle + Real.pi / 3) := by
  have hv0 : h.vertex 0 = triVert h.center h.radius h.angle 0 := by
    simp [Hexagram.vertex, triVert, pt]
  have hv2 : h.vertex 2 = triVert h.center h.radius h.angle 1 := by
    simp only [Hexagram.vertex, triVert, pt, Fin.val_two, Fin.val_one]
    congr 2; ext i; fin_cases i <;> simp <;> ring_nf
  have hv4 : h.vertex 4 = triVert h.center h.radius h.angle 2 := by
    simp only [Hexagram.vertex, triVert, pt]
    congr 2; ext i; fin_cases i <;> simp <;> ring_nf
  have hv1 : h.vertex 1 = triVert h.center h.radius (h.angle + Real.pi / 3) 0 := by
    simp only [Hexagram.vertex, triVert, pt, Fin.val_one, Fin.val_zero]
    congr 2; ext i; fin_cases i <;> simp <;> ring_nf
  have hv3 : h.vertex 3 = triVert h.center h.radius (h.angle + Real.pi / 3) 1 := by
    simp only [Hexagram.vertex, triVert, pt]
    congr 2; ext i; fin_cases i <;> simp <;> ring_nf
  have hv5 : h.vertex 5 = triVert h.center h.radius (h.angle + Real.pi / 3) 2 := by
    simp only [Hexagram.vertex, triVert, pt]
    congr 2; ext i; fin_cases i <;> simp <;> ring_nf
  have hex3 : ∀ P : Fin 3 → Prop, (∃ i : Fin 3, P i) ↔ P 0 ∨ P 1 ∨ P 2 := fun P =>
    ⟨fun ⟨i, hi⟩ => by fin_cases i <;> tauto, by rintro (h0 | h1 | h2); exacts [⟨0, h0⟩, ⟨1, h1⟩, ⟨2, h2⟩]⟩
  ext x
  simp only [Hexagram.toSet, triSet, triEdge, Set.mem_union, Set.mem_iUnion, hex3, Fin.reduceAdd]
  rw [hv0, hv2, hv4, hv1, hv3, hv5]
  tauto

private noncomputable def rotNeg (φ : ℝ) (v : E2) : E2 :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm
    ![Real.cos φ * v 0 + Real.sin φ * v 1, -Real.sin φ * v 0 + Real.cos φ * v 1]

private lemma rotNeg_add (φ : ℝ) (u v : E2) :
    rotNeg φ (u + v) = rotNeg φ u + rotNeg φ v := by
  ext i; fin_cases i
  · change Real.cos φ * (u 0 + v 0) + Real.sin φ * (u 1 + v 1) =
        (Real.cos φ * u 0 + Real.sin φ * u 1) + (Real.cos φ * v 0 + Real.sin φ * v 1)
    ring
  · change -Real.sin φ * (u 0 + v 0) + Real.cos φ * (u 1 + v 1) =
        (-Real.sin φ * u 0 + Real.cos φ * u 1) + (-Real.sin φ * v 0 + Real.cos φ * v 1)
    ring

private lemma rotNeg_smul (φ r : ℝ) (v : E2) :
    rotNeg φ (r • v) = r • rotNeg φ v := by
  ext i; fin_cases i
  · change Real.cos φ * (r * v 0) + Real.sin φ * (r * v 1) =
        r * (Real.cos φ * v 0 + Real.sin φ * v 1)
    ring
  · change -Real.sin φ * (r * v 0) + Real.cos φ * (r * v 1) =
        r * (-Real.sin φ * v 0 + Real.cos φ * v 1)
    ring

private lemma rotNeg_pt (φ θ : ℝ) : rotNeg φ (pt (φ + θ)) = pt θ := by
  ext i; fin_cases i
  · change Real.cos φ * Real.cos (φ + θ) + Real.sin φ * Real.sin (φ + θ) = Real.cos θ
    rw [← Real.cos_sub, show φ - (φ + θ) = -θ by ring, Real.cos_neg]
  · change -Real.sin φ * Real.cos (φ + θ) + Real.cos φ * Real.sin (φ + θ) = Real.sin θ
    rw [show -Real.sin φ * Real.cos (φ + θ) + Real.cos φ * Real.sin (φ + θ) =
      Real.sin (φ + θ) * Real.cos φ - Real.cos (φ + θ) * Real.sin φ by ring,
      ← Real.sin_sub]; ring_nf

private lemma inner_rotNeg_pt (φ θ : ℝ) (v : E2) :
    inner ℝ (rotNeg φ v) (pt θ) = inner ℝ v (pt (φ + θ)) := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp [Fin.sum_univ_two, rotNeg, pt, Real.cos_add, Real.sin_add]
  ring

private lemma rotNeg_inj (φ : ℝ) : Function.Injective (rotNeg φ) := by
  intro u v h
  have hc := congrArg (fun w => w 0) h
  have hs := congrArg (fun w => w 1) h
  change Real.cos φ * u 0 + Real.sin φ * u 1 = Real.cos φ * v 0 + Real.sin φ * v 1 at hc
  change -Real.sin φ * u 0 + Real.cos φ * u 1 = -Real.sin φ * v 0 + Real.cos φ * v 1 at hs
  have hcs := Real.cos_sq_add_sin_sq φ
  have hdiff_c : Real.cos φ * (u 0 - v 0) + Real.sin φ * (u 1 - v 1) = 0 := by linarith
  have hdiff_s : -Real.sin φ * (u 0 - v 0) + Real.cos φ * (u 1 - v 1) = 0 := by linarith
  ext i; fin_cases i
  · change u 0 = v 0
    have h0 : u 0 - v 0 = 0 := by
      linear_combination Real.cos φ * hdiff_c - Real.sin φ * hdiff_s - (u 0 - v 0) * hcs
    linarith
  · change u 1 = v 1
    have h1 : u 1 - v 1 = 0 := by
      linear_combination Real.sin φ * hdiff_c + Real.cos φ * hdiff_s - (u 1 - v 1) * hcs
    linarith

private noncomputable def triNormGen (φ : ℝ) (k : Fin 3) : E2 :=
  pt (φ + (2 * (k.1 : ℝ) + 1) * (Real.pi / 3))

private noncomputable def triMaxGen (c : E2) (R φ : ℝ) (x : E2) : ℝ :=
  max (inner ℝ (x - c) (triNormGen φ 0) - R / 2)
    (max (inner ℝ (x - c) (triNormGen φ 1) - R / 2)
         (inner ℝ (x - c) (triNormGen φ 2) - R / 2))

private lemma triMaxGen_eq_zero_iff (c : E2) {R : ℝ} (hR : 0 < R) (φ : ℝ) (x : E2) :
    triMaxGen c R φ x = 0 ↔ x ∈ triSet c R φ := by
  let y : E2 := (1 / R) • rotNeg φ (x - c)
  have htri : ∀ k : Fin 3, triNorm (1) (0 : Fin (2 * 1)) k =
      pt ((2 * (k.1 : ℝ) + 1) * (Real.pi / 3)) := by
    intro k
    simp [triNorm]
  have hi : ∀ k : Fin 3,
      inner ℝ (x - c) (triNormGen φ k) - R / 2 =
        R * (inner ℝ y (triNorm 1 0 k) - 1 / 2) := by
    intro k
    simp only [y, real_inner_smul_left, htri, inner_rotNeg_pt, triNormGen]
    field_simp
  have hmax : triMaxGen c R φ x = R * triMax 1 0 y := by
    unfold triMaxGen triMax
    rw [hi 0, hi 1, hi 2, ← mul_max_of_nonneg _ _ hR.le, ← mul_max_of_nonneg _ _ hR.le]
  rw [hmax, mul_eq_zero, or_iff_right hR.ne', triMax_eq_zero_iff Nat.one_pos 0 y]
  have hy_seg : ∀ (k : Fin 3),
      (y ∈ segment ℝ
          (pt ((((0 : Fin (2 * 1)) : ℝ) + ((2 * k.1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) * (Real.pi / (3 * ((1 : ℕ) : ℝ)))))
          (pt ((((0 : Fin (2 * 1)) : ℝ) + ((2 * (k.1 + 1) : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) * (Real.pi / (3 * ((1 : ℕ) : ℝ)))))) ↔
        x ∈ triEdge c R φ k := by
    intro k
    have hpt1 : pt ((((0 : Fin (2 * 1)) : ℝ) + ((2 * k.1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) *
          (Real.pi / (3 * ((1 : ℕ) : ℝ)))) =
        pt ((k.1 : ℝ) * (2 * Real.pi / 3)) := by
      congr 1; simp; ring
    have hpt2 : pt ((((0 : Fin (2 * 1)) : ℝ) + ((2 * (k.1 + 1) : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) *
          (Real.pi / (3 * ((1 : ℕ) : ℝ)))) =
        pt (((k + 1 : Fin 3).1 : ℝ) * (2 * Real.pi / 3)) := by
      rcases k with ⟨k, hk_lt⟩
      interval_cases k
      · simp only [Fin.val_zero, Nat.cast_zero, zero_add, Nat.cast_one, mul_one]
        have h1 : (⟨0, hk_lt⟩ + 1 : Fin 3).1 = 1 := rfl
        rw [h1]; congr 1; norm_num; ring
      · simp only [Fin.val_zero, Nat.cast_zero, zero_add, Nat.cast_one, mul_one]
        have h1 : (⟨1, hk_lt⟩ + 1 : Fin 3).1 = 2 := rfl
        rw [h1]; congr 1; norm_num; ring
      · simp only [Fin.val_zero, Nat.cast_zero, zero_add, Nat.cast_one, mul_one]
        have h1 : (⟨2, hk_lt⟩ + 1 : Fin 3).1 = 0 := rfl
        rw [h1, show ((2 * (2 + 1) : ℕ) : ℝ) * (Real.pi / 3) = 0 + 2 * Real.pi by
            norm_num; ring, pt_add_two_pi]
        congr 1; ring
    dsimp only [triEdge]
    rw [hpt1, hpt2, segment_eq_image, segment_eq_image]
    constructor
    · rintro ⟨t, ht, hteq⟩
      refine ⟨t, ht, ?_⟩
      suffices hsub : (1 - t) • triVert c R φ k + t • triVert c R φ (k + 1) - c = x - c from
        sub_left_inj.mp hsub
      apply rotNeg_inj φ
      have hscale : rotNeg φ (x - c) = R • y := by
        simp [y, smul_smul, mul_inv_cancel₀ hR.ne']
      rw [hscale, ← hteq]
      simp only [triVert]
      have hcomb : (1 - t) • (c + R • pt (φ + (k.1 : ℝ) * (2 * Real.pi / 3))) +
          t • (c + R • pt (φ + ((k + 1 : Fin 3).1 : ℝ) * (2 * Real.pi / 3))) - c =
          R • ((1 - t) • pt (φ + (k.1 : ℝ) * (2 * Real.pi / 3)) +
               t • pt (φ + ((k + 1 : Fin 3).1 : ℝ) * (2 * Real.pi / 3))) := by
        module
      rw [hcomb, rotNeg_smul, rotNeg_add, rotNeg_smul, rotNeg_smul, rotNeg_pt, rotNeg_pt]
    · rintro ⟨t, ht, hteq⟩
      refine ⟨t, ht, ?_⟩
      dsimp only [y]
      rw [← hteq]
      simp only [y, triVert]
      have hcomb : (1 - t) • (c + R • pt (φ + (k.1 : ℝ) * (2 * Real.pi / 3))) +
          t • (c + R • pt (φ + ((k + 1 : Fin 3).1 : ℝ) * (2 * Real.pi / 3))) - c =
          R • ((1 - t) • pt (φ + (k.1 : ℝ) * (2 * Real.pi / 3)) +
               t • pt (φ + ((k + 1 : Fin 3).1 : ℝ) * (2 * Real.pi / 3))) := by
        module
      rw [hcomb, rotNeg_smul, rotNeg_add, rotNeg_smul, rotNeg_smul, rotNeg_pt, rotNeg_pt,
        smul_smul, one_div_mul_cancel hR.ne', one_smul]
  simp only [triSet, Set.mem_iUnion]
  exact exists_congr hy_seg

private def iccUnion (L : List (ℝ × ℝ)) : Set ℝ :=
  ⋃ p ∈ L, Set.Icc p.1 p.2

private lemma segment_eq_Icc_real {α β : ℝ} (h : α ≤ β) : segment ℝ α β = Set.Icc α β := by
  ext t
  rw [segment_eq_image]
  constructor
  · rintro ⟨s, hs, rfl⟩
    simp only [smul_eq_mul, Set.mem_Icc]
    constructor <;> nlinarith [hs.1, hs.2]
  · intro ht
    rcases eq_or_lt_of_le h with rfl | hlt
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      simp; linarith [ht.1, ht.2]
    · refine ⟨(t - α) / (β - α), ⟨div_nonneg (by linarith [ht.1]) (by linarith), ?_⟩, ?_⟩
      · rw [div_le_one (by linarith)]; linarith [ht.2]
      · simp only [smul_eq_mul]
        field_simp [sub_ne_zero.mpr hlt.ne']
        ring

private lemma closed_convex_Icc_subset {S : Set ℝ} (hS_cl : IsClosed S) (hS_cv : Convex ℝ S)
    (hS_sub : S ⊆ Set.Icc (0 : ℝ) 1) :
    S = ∅ ∨ ∃ α β : ℝ, 0 ≤ α ∧ α ≤ β ∧ β ≤ 1 ∧ S = Set.Icc α β := by
  by_cases hne : S.Nonempty
  · right
    let α := sInf S
    let β := sSup S
    have hbL : BddBelow S := ⟨0, fun _ hx => (hS_sub hx).1⟩
    have hbU : BddAbove S := ⟨1, fun _ hx => (hS_sub hx).2⟩
    have hα : α ∈ S := hS_cl.csInf_mem hne hbL
    have hβ : β ∈ S := hS_cl.csSup_mem hne hbU
    have hαβ : α ≤ β := csInf_le hbL hβ
    refine ⟨α, β, (hS_sub hα).1, hαβ, (hS_sub hβ).2, ?_⟩
    ext t
    constructor
    · intro ht; exact ⟨csInf_le hbL ht, le_csSup hbU ht⟩
    · intro ht
      rw [← segment_eq_Icc_real hαβ] at ht
      exact hS_cv.segment_subset hα hβ ht
  · left; exact Set.not_nonempty_iff_eq_empty.mp hne

private lemma seg_inter_intervals (a b c d : E2) :
    ∃ L : List (ℝ × ℝ), L.length ≤ 1 ∧
      (∀ p ∈ L, 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ((1 - t) • a + t • b ∈ segment ℝ c d ↔ t ∈ iccUnion L)) := by
  let γ : ℝ → E2 := fun t => (1 - t) • a + t • b
  let S : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ γ ⁻¹' segment ℝ c d
  have hS_cl : IsClosed S :=
    isClosed_Icc.inter ((isCompact_seg c d).isClosed.preimage (by fun_prop))
  have hS_cv : Convex ℝ S := by
    intro t₁ ht₁ t₂ ht₂ u v hu hv huv
    refine ⟨(convex_Icc (0 : ℝ) 1) ht₁.1 ht₂.1 hu hv huv, ?_⟩
    have hγ : γ (u * t₁ + v * t₂) = u • γ t₁ + v • γ t₂ := by
      simp only [γ]
      have h1 : 1 - (u * t₁ + v * t₂) = u * (1 - t₁) + v * (1 - t₂) := by linarith
      rw [h1]
      module
    change γ (u • t₁ + v • t₂) ∈ segment ℝ c d
    rw [smul_eq_mul, smul_eq_mul, hγ]
    exact (convex_segment c d) ht₁.2 ht₂.2 hu hv huv
  rcases closed_convex_Icc_subset hS_cl hS_cv Set.inter_subset_left with hE | ⟨α, β, hα, hαβ, hβ, hEq⟩
  · refine ⟨[], by simp, by simp, ?_⟩
    intro t ht
    simp only [iccUnion, List.not_mem_nil, Set.iUnion_of_empty, Set.iUnion_empty, Set.mem_empty_iff_false,
      iff_false]
    intro hmem
    have : t ∈ S := ⟨ht, hmem⟩
    rw [hE] at this
    exact this
  · refine ⟨[(α, β)], by simp, by simp [hα, hαβ, hβ], ?_⟩
    intro t ht
    have h1 : (t ∈ Set.Icc (0 : ℝ) 1 ∧ γ t ∈ segment ℝ c d) ↔ t ∈ Set.Icc α β := by
      rw [← hEq]; rfl
    simpa [iccUnion, ht] using h1

private lemma tri_inter_intervals (a b c : E2) {R : ℝ} (hR : 0 < R) (φ : ℝ) :
    ∃ L : List (ℝ × ℝ), L.length ≤ 2 ∧
      (∀ p ∈ L, 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ((1 - t) • a + t • b ∈ triSet c R φ ↔ t ∈ iccUnion L)) := by
  classical
  let γ : ℝ → E2 := fun t => (1 - t) • a + t • b
  let l (k : Fin 3) (t : ℝ) : ℝ := inner ℝ (γ t - c) (triNormGen φ k) - R / 2
  have hl_aff : ∀ (k : Fin 3) (t₁ t₂ u v : ℝ), u + v = 1 →
      l k (u * t₁ + v * t₂) = u * l k t₁ + v * l k t₂ := by
    intro k t₁ t₂ u v huv
    have hγ : γ (u * t₁ + v * t₂) - c = u • (γ t₁ - c) + v • (γ t₂ - c) := by
      simp only [γ]
      have h1 : 1 - (u * t₁ + v * t₂) = u * (1 - t₁) + v * (1 - t₂) := by linarith
      rw [h1]
      calc
        (u * (1 - t₁) + v * (1 - t₂)) • a + (u * t₁ + v * t₂) • b - c =
            (u * (1 - t₁) + v * (1 - t₂)) • a + (u * t₁ + v * t₂) • b - (u + v) • c := by
          rw [huv, one_smul]
        _ = u • ((1 - t₁) • a + t₁ • b - c) + v • ((1 - t₂) • a + t₂ • b - c) := by module
    simp only [l, hγ, inner_add_left, real_inner_smul_left]
    have hR2 : u * (R / 2) + v * (R / 2) = R / 2 := by rw [← add_mul, huv, one_mul]
    linarith
  let S_le : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ {t | triMaxGen c R φ (γ t) ≤ 0}
  have hcont_tri : Continuous (fun t => triMaxGen c R φ (γ t)) := by
    unfold triMaxGen; fun_prop
  have hS_cl : IsClosed S_le := isClosed_Icc.inter (isClosed_Iic.preimage hcont_tri)
  have hS_cv : Convex ℝ S_le := by
    intro t₁ ht₁ t₂ ht₂ u v hu hv huv
    refine ⟨(convex_Icc (0 : ℝ) 1) ht₁.1 ht₂.1 hu hv huv, ?_⟩
    have hm1 := ht₁.2
    have hm2 := ht₂.2
    simp only [Set.mem_ofPred_eq, triMaxGen] at hm1 hm2 ⊢
    change max (l 0 (u * t₁ + v * t₂)) (max (l 1 (u * t₁ + v * t₂)) (l 2 (u * t₁ + v * t₂))) ≤ 0
    have hl0 : l 0 (u * t₁ + v * t₂) ≤ 0 := by
      rw [hl_aff 0 t₁ t₂ u v huv]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hu (le_trans (le_max_left _ _) hm1))
        (mul_nonpos_of_nonneg_of_nonpos hv (le_trans (le_max_left _ _) hm2))
    have hl1 : l 1 (u * t₁ + v * t₂) ≤ 0 := by
      rw [hl_aff 1 t₁ t₂ u v huv]
      exact add_nonpos
        (mul_nonpos_of_nonneg_of_nonpos hu (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm1))
        (mul_nonpos_of_nonneg_of_nonpos hv (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm2))
    have hl2 : l 2 (u * t₁ + v * t₂) ≤ 0 := by
      rw [hl_aff 2 t₁ t₂ u v huv]
      exact add_nonpos
        (mul_nonpos_of_nonneg_of_nonpos hu (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm1))
        (mul_nonpos_of_nonneg_of_nonpos hv (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm2))
    exact max_le hl0 (max_le hl1 hl2)
  rcases closed_convex_Icc_subset hS_cl hS_cv Set.inter_subset_left with hE | ⟨α, β, hα, hαβ, hβ, hEq⟩
  · refine ⟨[], by simp, by simp, ?_⟩
    intro t ht
    simp only [iccUnion, List.not_mem_nil, Set.iUnion_of_empty, Set.iUnion_empty, Set.mem_empty_iff_false,
      iff_false]
    intro hmem
    rw [← triMaxGen_eq_zero_iff c hR φ] at hmem
    have : t ∈ S_le := ⟨ht, hmem.le⟩
    rw [hE] at this
    exact this
  · by_cases hex : ∃ t₀ ∈ Set.Ioo α β, triMaxGen c R φ (γ t₀) = 0
    · obtain ⟨t₀, ht₀, hM0⟩ := hex
      have hα_le : triMaxGen c R φ (γ α) ≤ 0 := (show α ∈ S_le from hEq ▸ ⟨le_rfl, hαβ⟩).2
      have hβ_le : triMaxGen c R φ (γ β) ≤ 0 := (show β ∈ S_le from hEq ▸ ⟨hαβ, le_rfl⟩).2
      have hα_lt_β : α < β := lt_trans ht₀.1 ht₀.2
      let s : ℝ := (t₀ - α) / (β - α)
      have hs0 : 0 < s := div_pos (by linarith [ht₀.1]) (by linarith)
      have hs1 : s < 1 := (div_lt_one (by linarith)).mpr (by linarith [ht₀.2])
      have ht₀_eq : t₀ = (1 - s) * α + s * β := by
        dsimp only [s]; field_simp [(sub_ne_zero.mpr hα_lt_β.ne')]; ring
      have hM_all : ∀ t ∈ Set.Icc α β, triMaxGen c R φ (γ t) = 0 := by
        have hk_zero : ∃ k : Fin 3, ∀ t ∈ Set.Icc α β, l k t = 0 := by
          have hk0 : ∃ k : Fin 3, l k t₀ = 0 := by
            change max (l 0 t₀) (max (l 1 t₀) (l 2 t₀)) = 0 at hM0
            rcases max_eq_iff.mp hM0 with ⟨h, _⟩ | ⟨h, _⟩
            · exact ⟨0, h⟩
            · rcases max_eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
              · exact ⟨1, h'⟩
              · exact ⟨2, h'⟩
          obtain ⟨k, hk⟩ := hk0
          have hkα : l k α ≤ 0 := by
            rcases k with ⟨k, hk_lt⟩; interval_cases k
            · exact le_trans (le_max_left _ _) hα_le
            · exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hα_le
            · exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hα_le
          have hkβ : l k β ≤ 0 := by
            rcases k with ⟨k, hk_lt⟩; interval_cases k
            · exact le_trans (le_max_left _ _) hβ_le
            · exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ_le
            · exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ_le
          have hlin0 : (1 - s) * l k α + s * l k β = 0 := by
            rw [← hl_aff k α β (1 - s) s (by ring), ← ht₀_eq, hk]
          have hkα0 : l k α = 0 := by nlinarith [hs0, hs1, hkα, hkβ]
          have hkβ0 : l k β = 0 := by nlinarith [hs0, hs1, hkα, hkβ]
          refine ⟨k, fun t ht => ?_⟩
          let u : ℝ := (t - α) / (β - α)
          have ht_eq : t = (1 - u) * α + u * β := by
            dsimp only [u]; field_simp [(sub_ne_zero.mpr hα_lt_β.ne')]; ring
          rw [ht_eq, hl_aff k α β (1 - u) u (by ring), hkα0, hkβ0]
          ring
        obtain ⟨k, hk⟩ := hk_zero
        intro t ht
        have hle : triMaxGen c R φ (γ t) ≤ 0 := (show t ∈ S_le from hEq ▸ ht).2
        have hge : 0 ≤ triMaxGen c R φ (γ t) := by
          rw [← hk t ht]
          rcases k with ⟨k, hk_lt⟩; interval_cases k
          · exact le_max_left _ _
          · exact le_trans (le_max_left _ _) (le_max_right _ _)
          · exact le_trans (le_max_right _ _) (le_max_right _ _)
        exact le_antisymm hle hge
      refine ⟨[(α, β)], by simp, by simp [hα, hαβ, hβ], ?_⟩
      intro t ht
      rw [← triMaxGen_eq_zero_iff c hR φ]
      simp only [iccUnion, List.mem_singleton, Set.iUnion_iUnion_eq_left]
      constructor
      · intro hm0
        have : t ∈ S_le := ⟨ht, hm0.le⟩
        rwa [hEq] at this
      · intro htαβ
        exact hM_all t htαβ
    · let L := (if γ α ∈ triSet c R φ then [(α, α)] else []) ++
          (if γ β ∈ triSet c R φ ∧ β ≠ α then [(β, β)] else [])
      refine ⟨L, ?_, ?_, ?_⟩
      · dsimp only [L]
        rw [List.length_append]
        split_ifs <;> simp <;> try omega
      · intro p hp
        dsimp only [L] at hp
        rw [List.mem_append] at hp
        rcases hp with hp | hp <;> split_ifs at hp <;> simp only [List.mem_singleton, List.not_mem_nil] at hp
        · rw [hp]; exact ⟨hα, le_rfl, le_trans hαβ hβ⟩
        · rw [hp]; exact ⟨le_trans hα hαβ, le_rfl, hβ⟩
      · intro t ht
        constructor
        · intro hmt
          change γ t ∈ triSet c R φ at hmt
          have hmem_S : t ∈ S_le := ⟨ht, ((triMaxGen_eq_zero_iff c hR φ (γ t)).mpr hmt).le⟩
          have htαβ : t ∈ Set.Icc α β := hEq ▸ hmem_S
          have hcases : t = α ∨ t = β := by
            rcases eq_or_lt_of_le htαβ.1 with rfl | hlt1
            · left; rfl
            · rcases eq_or_lt_of_le htαβ.2 with rfl | hlt2
              · right; rfl
              · exact absurd ⟨t, ⟨hlt1, hlt2⟩, (triMaxGen_eq_zero_iff c hR φ (γ t)).mpr hmt⟩ hex
          dsimp only [iccUnion, L]
          simp only [Set.mem_iUnion, List.mem_append, Set.mem_Icc]
          rcases hcases with rfl | rfl
          · refine ⟨(t, t), Or.inl ?_, le_rfl, le_rfl⟩
            rw [if_pos hmt]; simp
          · by_cases hba : t = α
            · refine ⟨(α, α), Or.inl ?_, hba.ge, hba.le⟩
              rw [if_pos (hba ▸ hmt)]; simp
            · refine ⟨(t, t), Or.inr ?_, le_rfl, le_rfl⟩
              rw [if_pos ⟨hmt, hba⟩]; simp
        · intro htL
          dsimp only [iccUnion, L] at htL
          simp only [Set.mem_iUnion, List.mem_append, Set.mem_Icc] at htL
          obtain ⟨p, hp, hp1, hp2⟩ := htL
          rcases hp with hp | hp <;> split_ifs at hp with hc
          · simp only [List.mem_singleton] at hp; subst hp
            have : t = α := le_antisymm hp2 hp1
            rwa [this]
          · simp at hp
          · simp only [List.mem_singleton] at hp; subst hp
            have : t = β := le_antisymm hp2 hp1
            rw [this]; exact hc.1
          · simp at hp

private noncomputable def insertIval (x : ℝ × ℝ) : List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => [x]
  | y :: ys => if x.1 ≤ y.1 then x :: y :: ys else y :: insertIval x ys

private noncomputable def sortIvals : List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => []
  | x :: xs => insertIval x (sortIvals xs)

private lemma insertIval_length (x : ℝ × ℝ) (xs : List (ℝ × ℝ)) :
    (insertIval x xs).length = xs.length + 1 := by
  induction xs with
  | nil => simp [insertIval]
  | cons y ys ih =>
      unfold insertIval
      split_ifs <;> simp [ih]

private lemma sortIvals_length (L : List (ℝ × ℝ)) : (sortIvals L).length = L.length := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp [sortIvals, insertIval_length, ih]

private lemma mem_insertIval (x z : ℝ × ℝ) (xs : List (ℝ × ℝ)) :
    z ∈ insertIval x xs ↔ z = x ∨ z ∈ xs := by
  induction xs with
  | nil => simp [insertIval]
  | cons y ys ih =>
      unfold insertIval
      split_ifs
      · simp [or_left_comm, or_assoc]
      · simp [ih, or_left_comm, or_assoc]

private lemma mem_sortIvals (z : ℝ × ℝ) (L : List (ℝ × ℝ)) :
    z ∈ sortIvals L ↔ z ∈ L := by
  induction L with
  | nil => simp [sortIvals]
  | cons x xs ih => simp [sortIvals, mem_insertIval, ih]

private lemma pairwise_insertIval (x : ℝ × ℝ) (xs : List (ℝ × ℝ))
    (hxs : xs.Pairwise (fun a b => a.1 ≤ b.1)) :
    (insertIval x xs).Pairwise (fun a b => a.1 ≤ b.1) := by
  induction xs with
  | nil => simp [insertIval]
  | cons y ys ih =>
      unfold insertIval
      rw [List.pairwise_cons] at hxs
      by_cases hxy : x.1 ≤ y.1
      · rw [if_pos hxy, List.pairwise_cons]
        refine ⟨fun z hz => ?_, List.pairwise_cons.mpr hxs⟩
        rcases List.mem_cons.mp hz with rfl | hzy
        · exact hxy
        · exact hxy.trans (hxs.1 z hzy)
      · rw [if_neg hxy, List.pairwise_cons]
        refine ⟨fun z hz => ?_, ih hxs.2⟩
        rcases (mem_insertIval x z ys).mp hz with rfl | hzy
        · exact (not_le.mp hxy).le
        · exact hxs.1 z hzy

private lemma pairwise_sortIvals (L : List (ℝ × ℝ)) :
    (sortIvals L).Pairwise (fun a b => a.1 ≤ b.1) := by
  induction L with
  | nil => simp [sortIvals]
  | cons x xs ih => exact pairwise_insertIval x _ ih

private noncomputable def mergeSorted : List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => []
  | [x] => [x]
  | x :: y :: xs =>
      if y.1 ≤ x.2 then mergeSorted ((x.1, max x.2 y.2) :: xs)
      else x :: mergeSorted (y :: xs)
termination_by L => L.length
decreasing_by all_goals simp_wf

private lemma iccUnion_cons (x : ℝ × ℝ) (xs : List (ℝ × ℝ)) :
    iccUnion (x :: xs) = Set.Icc x.1 x.2 ∪ iccUnion xs := by
  ext t
  simp [iccUnion]

private lemma mergeSorted_props : ∀ (N : ℕ) (L : List (ℝ × ℝ)),
    L.length ≤ N →
    (∀ p ∈ L, 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1) →
    L.Pairwise (fun a b => a.1 ≤ b.1) →
    (mergeSorted L).length ≤ L.length ∧
      (∀ p ∈ mergeSorted L, 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1) ∧
      (∀ w ∈ mergeSorted L, ∃ z ∈ L, w.1 = z.1) ∧
      (mergeSorted L).Pairwise (fun a b => a.2 < b.1) ∧
      iccUnion (mergeSorted L) = iccUnion L := by
  intro N
  induction N with
  | zero =>
      intro L hlen _ _
      have hnil : L = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
      subst hnil
      simp [mergeSorted]
  | succ N ih =>
      intro L hlen hbdd hpw
      rcases L with _ | ⟨x, _ | ⟨y, xs⟩⟩
      · simp [mergeSorted]
      · have h1 : mergeSorted [x] = [x] := by simp [mergeSorted]
        rw [h1]
        exact ⟨le_rfl, hbdd, fun w hw => ⟨w, hw, rfl⟩, by simp, rfl⟩
      · have hx := hbdd x (by simp)
        have hy := hbdd y (by simp)
        rw [List.pairwise_cons] at hpw
        have hxy1 : x.1 ≤ y.1 := hpw.1 y (by simp)
        by_cases hov : y.1 ≤ x.2
        · let x' : ℝ × ℝ := (x.1, max x.2 y.2)
          have hlen' : (x' :: xs).length ≤ N := by simp at hlen ⊢; omega
          have hbdd' : ∀ p ∈ x' :: xs, 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1 := by
            intro p hp
            rcases List.mem_cons.mp hp with rfl | hpx
            · exact ⟨hx.1, le_trans hx.2.1 (le_max_left _ _), max_le hx.2.2 hy.2.2⟩
            · exact hbdd p (by simp [hpx])
          have hpw' : (x' :: xs).Pairwise (fun a b => a.1 ≤ b.1) := by
            rw [List.pairwise_cons]
            have hpw_y := (List.pairwise_cons.mp hpw.2)
            refine ⟨fun z hz => hpw.1 z (by simp [hz]), hpw_y.2⟩
          obtain ⟨il, ib, im, ip, iu⟩ := ih (x' :: xs) hlen' hbdd' hpw'
          have hEq : mergeSorted (x :: y :: xs) = mergeSorted (x' :: xs) := by
            simp [mergeSorted, hov, x']
          rw [hEq]
          refine ⟨il.trans (by simp), ib, ?_, ip, ?_⟩
          · intro w hw
            obtain ⟨z, hz, hwz⟩ := im w hw
            rcases List.mem_cons.mp hz with rfl | hzx
            · exact ⟨x, by simp, hwz⟩
            · exact ⟨z, by simp [hzx], hwz⟩
          · rw [iu, iccUnion_cons, iccUnion_cons, iccUnion_cons, ← Set.union_assoc]
            congr 1
            ext t
            simp only [Set.mem_union, Set.mem_Icc, x']
            constructor
            · rintro ⟨ht1, ht2⟩
              rcases le_max_iff.mp ht2 with ht2a | ht2b
              · left; exact ⟨ht1, ht2a⟩
              · by_cases htx2 : t ≤ x.2
                · left; exact ⟨ht1, htx2⟩
                · right; exact ⟨by linarith, ht2b⟩
            · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
              · exact ⟨h1, le_trans h2 (le_max_left _ _)⟩
              · exact ⟨hxy1.trans h1, le_trans h2 (le_max_right _ _)⟩
        · have hlen' : (y :: xs).length ≤ N := by simp at hlen ⊢; omega
          have hbdd' : ∀ p ∈ y :: xs, 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1 :=
            fun p hp => hbdd p (by simp [hp])
          obtain ⟨il, ib, im, ip, iu⟩ := ih (y :: xs) hlen' hbdd' hpw.2
          have hEq : mergeSorted (x :: y :: xs) = x :: mergeSorted (y :: xs) := by
            simp [mergeSorted, hov]
          rw [hEq]
          have hgap : x.2 < y.1 := lt_of_not_ge hov
          refine ⟨by simp; omega, ?_, ?_, ?_, ?_⟩
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hpm
            · exact hx
            · exact ib p hpm
          · intro w hw
            rcases List.mem_cons.mp hw with rfl | hwm
            · exact ⟨w, by simp, rfl⟩
            · obtain ⟨z, hz, hwz⟩ := im w hwm
              exact ⟨z, by simp [hz], hwz⟩
          · rw [List.pairwise_cons]
            refine ⟨fun w hw => ?_, ip⟩
            obtain ⟨z, hz, hwz⟩ := im w hw
            rw [hwz]
            rcases List.mem_cons.mp hz with rfl | hzx
            · exact hgap
            · exact lt_of_lt_of_le hgap ((List.pairwise_cons.mp hpw.2).1 z hzx)
          · rw [iccUnion_cons, iu]
            exact (iccUnion_cons x (y :: xs)).symm

private lemma normalizeIvals (L : List (ℝ × ℝ))
    (hL : ∀ p ∈ L, 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1) :
    ∃ M : List (ℝ × ℝ), M.length ≤ L.length ∧
      (∀ p ∈ M, 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1) ∧
      M.Pairwise (fun a b => a.2 < b.1) ∧
      iccUnion M = iccUnion L := by
  let S := sortIvals L
  have hS_bdd : ∀ p ∈ S, 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1 :=
    fun p hp => hL p ((mem_sortIvals p L).mp hp)
  obtain ⟨hl, hb, _, hp, hu⟩ := mergeSorted_props S.length S le_rfl hS_bdd (pairwise_sortIvals L)
  refine ⟨mergeSorted S, hl.trans_eq (sortIvals_length L), hb, hp, ?_⟩
  rw [hu]
  ext t
  simp [iccUnion, S, mem_sortIvals]

private lemma affine_inj {a b : E2} (hab : a ≠ b) :
    Function.Injective (fun t : ℝ => (1 - t) • a + t • b) := by
  intro t₁ t₂ heq
  have hsub : (t₁ - t₂) • (b - a) = 0 := by
    have h1 : ((1 - t₁) • a + t₁ • b) - ((1 - t₂) • a + t₂ • b) = (t₁ - t₂) • (b - a) := by module
    dsimp only at heq
    rw [← h1, heq, sub_self]
  rcases smul_eq_zero.mp hsub with ht | hba
  · exact sub_eq_zero.mp ht
  · exact absurd (sub_eq_zero.mp hba).symm hab

private lemma affine_reparam (s u θ : ℝ) (va vb : E2) :
    (1 - θ) • ((1 - s) • va + s • vb) + θ • ((1 - u) • va + u • vb) =
      (1 - ((1 - θ) * s + θ * u)) • va + ((1 - θ) * s + θ * u) • vb := by
  module

private lemma remove_tail_from_out {a b : E2} (hab : a ≠ b) (M : List (ℝ × ℝ))
    (U : Set E2) (hU : IsOpen U) (hfin : Finite (ConnectedComponents ↥U))
    (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hs_out : (1 - s) • a + s • b ∉ U)
    (hM_bdd : ∀ p ∈ M, s < p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1)
    (hM_pw : M.Pairwise (fun p q => p.2 < q.1))
    (hU_iff : ∀ t ∈ Set.Ioc s 1, ((1 - t) • a + t • b ∉ U ↔ t ∈ iccUnion M)) :
    Finite (ConnectedComponents ↥(U \ ((fun t => (1 - t) • a + t • b) '' Set.Ioc s 1))) ∧
      Nat.card (ConnectedComponents ↥(U \ ((fun t => (1 - t) • a + t • b) '' Set.Ioc s 1))) ≤
        Nat.card (ConnectedComponents ↥U) + M.length := by
  let γ : ℝ → E2 := fun t => (1 - t) • a + t • b
  induction M generalizing U s with
  | nil =>
      rcases eq_or_lt_of_le hs1 with rfl | hslt1
      · have hIoc : Set.Ioc (1 : ℝ) 1 = ∅ := Set.Ioc_self _
        have hEq : U \ (γ '' Set.Ioc (1 : ℝ) 1) = U := by simp [hIoc]
        change Finite (ConnectedComponents ↥(U \ (γ '' Set.Ioc 1 1))) ∧
          Nat.card (ConnectedComponents ↥(U \ (γ '' Set.Ioc 1 1))) ≤
            Nat.card (ConnectedComponents ↥U) + ([] : List (ℝ × ℝ)).length
        rw [hEq]
        exact ⟨hfin, le_rfl⟩
      · have h1_in : (1 : ℝ) ∈ Set.Ioc s 1 := ⟨hslt1, le_rfl⟩
        have hγ1_in : γ 1 ∈ U := by
          by_contra hnot
          have hmem := (hU_iff 1 h1_in).mp hnot
          simp [iccUnion] at hmem
        have hne : γ 1 ≠ γ s := fun heq => hslt1.ne' (affine_inj hab heq)
        have hopenSeg : openSegment ℝ (γ 1) (γ s) ⊆ U := by
          intro x hx
          rw [openSegment_eq_image] at hx
          obtain ⟨θ, hθ, rfl⟩ := hx
          have hrep : (1 - θ) • γ 1 + θ • γ s = γ ((1 - θ) * 1 + θ * s) := by
            dsimp only [γ]; exact affine_reparam 1 s θ a b
          dsimp only; rw [hrep]
          have ht_mem : (1 - θ) * 1 + θ * s ∈ Set.Ioc s 1 := by
            constructor <;> nlinarith [hθ.1, hθ.2, hslt1]
          by_contra hnot
          have hmem := (hU_iff _ ht_mem).mp hnot
          simp [iccUnion] at hmem
        have hEq : U \ (γ '' Set.Ioc s 1) = U \ segment ℝ (γ 1) (γ s) := by
          ext x
          simp only [Set.mem_diff, Set.mem_image, Set.mem_Ioc, not_exists, not_and]
          constructor
          · rintro ⟨hxU, hxnot⟩
            refine ⟨hxU, fun hseg => ?_⟩
            rw [segment_eq_image] at hseg
            obtain ⟨θ, hθ, rfl⟩ := hseg
            have hrep : (1 - θ) • γ 1 + θ • γ s = γ ((1 - θ) * 1 + θ * s) := by
              dsimp only [γ]; exact affine_reparam 1 s θ a b
            dsimp only at hxU
            rw [hrep] at hxU
            by_cases hθ1 : θ = 1
            · subst hθ1; simp only [sub_self, zero_mul, one_mul, zero_add] at hxU; exact hs_out hxU
            · have ht_lt1 : θ < 1 := lt_of_le_of_ne hθ.2 hθ1
              have ht_mem : s < (1 - θ) * 1 + θ * s ∧ (1 - θ) * 1 + θ * s ≤ 1 := by
                constructor <;> nlinarith [hθ.1, hslt1]
              exact hxnot _ ht_mem hrep.symm
          · rintro ⟨hxU, hxnot⟩
            refine ⟨hxU, fun t ht htx => hxnot ?_⟩
            rw [segment_eq_image]
            refine ⟨(1 - t) / (1 - s), ⟨div_nonneg (by linarith [ht.2]) (by linarith), ?_⟩, ?_⟩
            · rw [div_le_one (by linarith)]; linarith [ht.1]
            · dsimp only [γ]
              rw [affine_reparam, show (1 - (1 - t) / (1 - s)) * 1 + (1 - t) / (1 - s) * s = t by
                field_simp [sub_ne_zero.mpr hslt1.ne']; ring]
              exact htx
        change Finite (ConnectedComponents ↥(U \ (γ '' Set.Ioc s 1))) ∧
          Nat.card (ConnectedComponents ↥(U \ (γ '' Set.Ioc s 1))) ≤
            Nat.card (ConnectedComponents ↥U) + ([] : List (ℝ × ℝ)).length
        rw [hEq]
        exact card_cc_diff_ico hU hne hγ1_in hs_out hopenSeg hfin
  | cons p Ms ih =>
      obtain ⟨u, v⟩ := p
      have hsu : s < u := (hM_bdd (u, v) (by simp)).1
      have huv : u ≤ v := (hM_bdd (u, v) (by simp)).2.1
      have hv1 : v ≤ 1 := (hM_bdd (u, v) (by simp)).2.2
      have hu1 : u ≤ 1 := huv.trans hv1
      have hne_su : γ s ≠ γ u := fun h => hsu.ne (affine_inj hab h)
      have hu_out : γ u ∉ U := (hU_iff u ⟨hsu, hu1⟩).mpr (by simp [iccUnion, huv])
      have hv_out : γ v ∉ U := (hU_iff v ⟨lt_of_lt_of_le hsu huv, hv1⟩).mpr (by simp [iccUnion, huv])
      have hopenSeg : openSegment ℝ (γ s) (γ u) ⊆ U := by
        intro x hx
        rw [openSegment_eq_image] at hx
        obtain ⟨θ, hθ, rfl⟩ := hx
        have hrep : (1 - θ) • γ s + θ • γ u = γ ((1 - θ) * s + θ * u) := by
          dsimp only [γ]; exact affine_reparam s u θ a b
        dsimp only; rw [hrep]
        have ht_mem : (1 - θ) * s + θ * u ∈ Set.Ioc s 1 := by
          constructor <;> nlinarith [hθ.1, hθ.2, hsu, hu1]
        have ht_lt_u : (1 - θ) * s + θ * u < u := by nlinarith [hθ.2, hsu]
        by_contra hnot
        have hmem := (hU_iff _ ht_mem).mp hnot
        simp only [iccUnion, List.mem_cons, Set.mem_iUnion, Set.mem_Icc] at hmem
        obtain ⟨q, hq, hq1, hq2⟩ := hmem
        rcases hq with rfl | hqMs
        · linarith
        · have hvq : v < q.1 := (List.pairwise_cons.mp hM_pw).1 q hqMs
          linarith
      let U1 := U \ openSegment ℝ (γ s) (γ u)
      have hU1 : IsOpen U1 := by
        have hEq_seg : U \ openSegment ℝ (γ s) (γ u) = U \ segment ℝ (γ s) (γ u) := by
          ext x
          constructor
          · rintro ⟨hxU, hxop⟩
            refine ⟨hxU, fun hxseg => hxop ?_⟩
            rcases eq_or_ne x (γ s) with rfl | h1
            · exact absurd hxU hs_out
            · rcases eq_or_ne x (γ u) with rfl | h2
              · exact absurd hxU hu_out
              · exact (openSegment_iff_segment_ne hne_su).mpr ⟨hxseg, h1, h2⟩
          · rintro ⟨hxU, hxseg⟩
            exact ⟨hxU, fun hxop => hxseg (openSegment_subset_segment ℝ (γ s) (γ u) hxop)⟩
        dsimp only [U1]; rw [hEq_seg]
        exact hU.sdiff (isCompact_seg _ _).isClosed
      have h1 := card_cc_diff_openSegment hU hne_su hs_out hu_out hopenSeg hfin
      have hv_out1 : γ v ∉ U1 := fun h => hv_out h.1
      have hMs_bdd : ∀ q ∈ Ms, v < q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ 1 := by
        intro q hq
        have hq_b := hM_bdd q (by simp [hq])
        exact ⟨(List.pairwise_cons.mp hM_pw).1 q hq, hq_b.2⟩
      have hMs_pw : Ms.Pairwise (fun p q => p.2 < q.1) := (List.pairwise_cons.mp hM_pw).2
      have hU1_iff : ∀ t ∈ Set.Ioc v 1, (γ t ∉ U1 ↔ t ∈ iccUnion Ms) := by
        intro t ht
        have hts : s < t := lt_trans (lt_of_lt_of_le hsu huv) ht.1
        have htu : t ∉ Set.Icc u v := fun h => absurd ht.1 (not_lt.mpr h.2)
        have hnot_op : γ t ∉ openSegment ℝ (γ s) (γ u) := by
          intro hop
          rw [openSegment_eq_image] at hop
          obtain ⟨θ, hθ, hteq⟩ := hop
          dsimp only [γ] at hteq
          rw [affine_reparam] at hteq
          have heq := affine_inj hab hteq
          have : (1 - θ) * s + θ * u < u := by nlinarith [hθ.2, hsu]
          linarith [ht.1, huv]
        have hU1_t : γ t ∈ U1 ↔ γ t ∈ U := ⟨fun h => h.1, fun h => ⟨h, hnot_op⟩⟩
        rw [not_congr hU1_t, hU_iff t ⟨hts, ht.2⟩]
        simp only [iccUnion, List.mem_cons, Set.mem_iUnion, Set.mem_Icc]
        constructor
        · rintro ⟨q, rfl | hq, hq1, hq2⟩
          · exact absurd ⟨hq1, hq2⟩ htu
          · exact ⟨q, hq, hq1, hq2⟩
        · rintro ⟨q, hq, hq1, hq2⟩
          exact ⟨q, Or.inr hq, hq1, hq2⟩
      have h2 := ih U1 hU1 h1.1 v (le_trans hs0 (lt_of_lt_of_le hsu huv).le) hv1
        hv_out1 hMs_bdd hMs_pw hU1_iff
      have hEq_final : U \ (γ '' Set.Ioc s 1) = U1 \ (γ '' Set.Ioc v 1) := by
        ext x
        simp only [Set.mem_diff, U1, Set.mem_image, Set.mem_Ioc, not_exists, not_and]
        constructor
        · rintro ⟨hxU, hxnot⟩
          refine ⟨⟨hxU, fun hop => ?_⟩, fun t ht htx => hxnot t ⟨lt_trans (lt_of_lt_of_le hsu huv) ht.1, ht.2⟩ htx⟩
          rw [openSegment_eq_image] at hop
          obtain ⟨θ, hθ, htx⟩ := hop
          dsimp only [γ] at htx
          rw [affine_reparam] at htx
          exact hxnot _ ⟨by nlinarith [hθ.1, hsu], by nlinarith [hθ.1, hθ.2, hsu, hu1]⟩ htx
        · rintro ⟨⟨hxU, hxop⟩, hxnot⟩
          refine ⟨hxU, fun t ht htx => ?_⟩
          by_cases htu : t < u
          · exact hxop (by
              rw [openSegment_eq_image]
              refine ⟨(t - s) / (u - s), ⟨div_pos (by linarith [ht.1]) (by linarith), ?_⟩, ?_⟩
              · rw [div_lt_one (by linarith)]; linarith
              · dsimp only [γ]
                rw [affine_reparam, show (1 - (t - s) / (u - s)) * s + (t - s) / (u - s) * u = t by
                  field_simp [sub_ne_zero.mpr hsu.ne']; ring]
                exact htx)
          · by_cases htv : t ≤ v
            · have hmem : t ∈ iccUnion ((u, v) :: Ms) := by
                simp only [iccUnion, List.mem_cons, Set.mem_iUnion, Set.mem_Icc]
                exact ⟨(u, v), Or.inl rfl, le_of_not_gt htu, htv⟩
              have hnotU := (hU_iff t ht).mpr hmem
              dsimp only [γ] at htx
              rw [htx] at hnotU
              exact hnotU hxU
            · exact hxnot t ⟨lt_of_not_ge htv, ht.2⟩ htx
      change Finite (ConnectedComponents ↥(U \ (γ '' Set.Ioc s 1))) ∧
        Nat.card (ConnectedComponents ↥(U \ (γ '' Set.Ioc s 1))) ≤
          Nat.card (ConnectedComponents ↥U) + ((u, v) :: Ms).length
      rw [hEq_final]
      refine ⟨h2.1, ?_⟩
      have h1' : Nat.card (ConnectedComponents ↥U1) ≤ Nat.card (ConnectedComponents ↥U) + 1 := h1.2
      have h2' : Nat.card (ConnectedComponents ↥(U1 \ (γ '' Set.Ioc v 1))) ≤
          Nat.card (ConnectedComponents ↥U1) + Ms.length := h2.2
      calc Nat.card (ConnectedComponents ↥(U1 \ (γ '' Set.Ioc v 1)))
          ≤ Nat.card (ConnectedComponents ↥U1) + Ms.length := h2'
        _ ≤ (Nat.card (ConnectedComponents ↥U) + 1) + Ms.length := Nat.add_le_add_right h1' _
        _ = Nat.card (ConnectedComponents ↥U) + ((u, v) :: Ms).length := by
            simp only [List.length_cons]; omega

private lemma card_cc_diff_seg_intervals {U : Set E2} (hU : IsOpen U) {a b : E2} (hab : a ≠ b)
    (hfin : Finite (ConnectedComponents ↥U)) (N : ℕ) (L : List (ℝ × ℝ))
    (hL_len : L.length ≤ N)
    (hL_bdd : ∀ p ∈ L, 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1)
    (hU_iff : ∀ t ∈ Set.Icc (0 : ℝ) 1, ((1 - t) • a + t • b ∉ U ↔ t ∈ iccUnion L)) :
    Finite (ConnectedComponents ↥(U \ segment ℝ a b)) ∧
      Nat.card (ConnectedComponents ↥(U \ segment ℝ a b)) ≤
        Nat.card (ConnectedComponents ↥U) + (N - 1) := by
  let γ : ℝ → E2 := fun t => (1 - t) • a + t • b
  obtain ⟨M, hM_len, hM_bdd, hM_pw, hM_u⟩ := normalizeIvals L hL_bdd
  have hU_M : ∀ t ∈ Set.Icc (0 : ℝ) 1, (γ t ∉ U ↔ t ∈ iccUnion M) := by
    intro t ht
    rw [hM_u]
    exact hU_iff t ht
  rcases M with _ | ⟨⟨u₀, v₀⟩, Ms⟩
  · have hseg : segment ℝ a b ⊆ U := by
      intro x hx
      rw [segment_eq_image] at hx
      obtain ⟨t, ht, rfl⟩ := hx
      by_contra hnot
      have hmem := (hU_M t ht).mp hnot
      simp [iccUnion] at hmem
    have h := card_cc_diff_segment hU hab hseg hfin
    exact ⟨h.1, h.2.trans (Nat.le_add_right _ _)⟩
  · have hu₀0 : 0 ≤ u₀ := (hM_bdd (u₀, v₀) (by simp)).1
    have huv₀ : u₀ ≤ v₀ := (hM_bdd (u₀, v₀) (by simp)).2.1
    have hv₀1 : v₀ ≤ 1 := (hM_bdd (u₀, v₀) (by simp)).2.2
    have hu₀1 : u₀ ≤ 1 := huv₀.trans hv₀1
    have hMs_len : Ms.length ≤ N - 1 := by
      simp only [List.length_cons] at hM_len
      omega
    have hv₀_out : γ v₀ ∉ U :=
      (hU_M v₀ ⟨le_trans hu₀0 huv₀, hv₀1⟩).mpr (by simp [iccUnion, huv₀])
    have hMs_bdd : ∀ q ∈ Ms, v₀ < q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ 1 := by
      intro q hq
      have hq_b := hM_bdd q (by simp [hq])
      exact ⟨(List.pairwise_cons.mp hM_pw).1 q hq, hq_b.2⟩
    have hMs_pw : Ms.Pairwise (fun p q => p.2 < q.1) := (List.pairwise_cons.mp hM_pw).2
    rcases eq_or_lt_of_le hu₀0 with hu₀_zero | hu₀_pos
    · subst hu₀_zero
      have hU_iff' : ∀ t ∈ Set.Ioc v₀ 1, (γ t ∉ U ↔ t ∈ iccUnion Ms) := by
        intro t ht
        rw [hU_M t ⟨le_trans huv₀ ht.1.le, ht.2⟩]
        simp only [iccUnion, List.mem_cons, Set.mem_iUnion, Set.mem_Icc]
        constructor
        · rintro ⟨q, rfl | hq, hq1, hq2⟩
          · linarith [ht.1]
          · exact ⟨q, hq, hq1, hq2⟩
        · rintro ⟨q, hq, hq1, hq2⟩
          exact ⟨q, Or.inr hq, hq1, hq2⟩
      have hEq : U \ segment ℝ a b = U \ (γ '' Set.Ioc v₀ 1) := by
        ext x
        simp only [Set.mem_diff, segment_eq_image, Set.mem_image, Set.mem_Icc, Set.mem_Ioc,
          not_exists, not_and]
        constructor
        · rintro ⟨hxU, hxnot⟩
          exact ⟨hxU, fun t ht htx => hxnot t ⟨le_trans huv₀ ht.1.le, ht.2⟩ htx⟩
        · rintro ⟨hxU, hxnot⟩
          refine ⟨hxU, fun t ht htx => ?_⟩
          by_cases htv : t ≤ v₀
          · have hnotU := (hU_M t ht).mpr (by simp [iccUnion, ht.1, htv])
            dsimp only [γ] at hnotU
            rw [htx] at hnotU
            exact hnotU hxU
          · exact hxnot t ⟨lt_of_not_ge htv, ht.2⟩ htx
      rw [hEq]
      have h := remove_tail_from_out hab Ms U hU hfin v₀ huv₀ hv₀1 hv₀_out hMs_bdd hMs_pw hU_iff'
      exact ⟨h.1, h.2.trans (Nat.add_le_add_left hMs_len _)⟩
    · have hγ0_in : γ 0 ∈ U := by
        by_contra hnot
        have hmem := (hU_M 0 ⟨le_rfl, zero_le_one⟩).mp hnot
        simp only [iccUnion, List.mem_cons, Set.mem_iUnion, Set.mem_Icc] at hmem
        obtain ⟨q, rfl | hq, hq1, _⟩ := hmem
        · linarith
        · have hvq : v₀ < q.1 := (List.pairwise_cons.mp hM_pw).1 q hq
          linarith
      have hγu_out : γ u₀ ∉ U := (hU_M u₀ ⟨hu₀_pos.le, hu₀1⟩).mpr (by simp [iccUnion, huv₀])
      have hne_0u : γ 0 ≠ γ u₀ := fun h => hu₀_pos.ne (affine_inj hab h)
      have hopenSeg : openSegment ℝ (γ 0) (γ u₀) ⊆ U := by
        intro x hx
        rw [openSegment_eq_image] at hx
        obtain ⟨θ, hθ, rfl⟩ := hx
        dsimp only [γ]
        rw [affine_reparam]
        have ht_mem : (1 - θ) * 0 + θ * u₀ ∈ Set.Icc (0 : ℝ) 1 := by
          constructor <;> nlinarith [hθ.1, hθ.2, hu₀_pos, hu₀1]
        have ht_ltu : (1 - θ) * 0 + θ * u₀ < u₀ := by nlinarith [hθ.2, hu₀_pos]
        by_contra hnot
        have hmem := (hU_M _ ht_mem).mp hnot
        simp only [iccUnion, List.mem_cons, Set.mem_iUnion, Set.mem_Icc] at hmem
        obtain ⟨q, rfl | hq, hq1, _⟩ := hmem
        · linarith
        · have hvq : v₀ < q.1 := (List.pairwise_cons.mp hM_pw).1 q hq
          linarith
      let U1 := U \ segment ℝ (γ 0) (γ u₀)
      have hU1 : IsOpen U1 := hU.sdiff (isCompact_seg _ _).isClosed
      have h1 := card_cc_diff_ico hU hne_0u hγ0_in hγu_out hopenSeg hfin
      have hv_out1 : γ v₀ ∉ U1 := fun h => hv₀_out h.1
      have hU1_iff : ∀ t ∈ Set.Ioc v₀ 1, (γ t ∉ U1 ↔ t ∈ iccUnion Ms) := by
        intro t ht
        have hnot_seg : γ t ∉ segment ℝ (γ 0) (γ u₀) := by
          intro hseg
          rw [segment_eq_image] at hseg
          obtain ⟨θ, hθ, hteq⟩ := hseg
          dsimp only [γ] at hteq
          rw [affine_reparam] at hteq
          have heq := affine_inj hab hteq
          have : (1 - θ) * 0 + θ * u₀ ≤ u₀ := by nlinarith [hθ.2, hu₀_pos]
          linarith [ht.1, huv₀]
        have hU1_t : γ t ∈ U1 ↔ γ t ∈ U := ⟨fun h => h.1, fun h => ⟨h, hnot_seg⟩⟩
        rw [not_congr hU1_t, hU_M t ⟨le_trans (le_trans hu₀_pos.le huv₀) ht.1.le, ht.2⟩]
        simp only [iccUnion, List.mem_cons, Set.mem_iUnion, Set.mem_Icc]
        constructor
        · rintro ⟨q, rfl | hq, hq1, hq2⟩
          · linarith [ht.1]
          · exact ⟨q, hq, hq1, hq2⟩
        · rintro ⟨q, hq, hq1, hq2⟩
          exact ⟨q, Or.inr hq, hq1, hq2⟩
      have hEq : U \ segment ℝ a b = U1 \ (γ '' Set.Ioc v₀ 1) := by
        ext x
        simp only [Set.mem_diff, U1, segment_eq_image, Set.mem_image, Set.mem_Icc, Set.mem_Ioc,
          not_exists, not_and]
        constructor
        · rintro ⟨hxU, hxnot⟩
          refine ⟨⟨hxU, fun θ hθ htx => ?_⟩, fun t ht htx => hxnot t ⟨le_trans (le_trans hu₀_pos.le huv₀) ht.1.le, ht.2⟩ htx⟩
          dsimp only [γ] at htx
          rw [affine_reparam] at htx
          exact hxnot ((1 - θ) * 0 + θ * u₀) ⟨by nlinarith [hθ.1, hu₀_pos], by nlinarith [hθ.1, hθ.2, hu₀_pos, hu₀1]⟩ htx
        · rintro ⟨⟨hxU, hxseg⟩, hxnot⟩
          refine ⟨hxU, fun t ht htx => ?_⟩
          by_cases htu : t ≤ u₀
          · exact hxseg (t / u₀) ⟨div_nonneg ht.1 hu₀_pos.le, (div_le_one hu₀_pos).mpr htu⟩ (by
              dsimp only [γ]
              rw [affine_reparam, show (1 - t / u₀) * 0 + t / u₀ * u₀ = t by
                field_simp [hu₀_pos.ne']; ring]
              exact htx)
          · by_cases htv : t ≤ v₀
            · have hnotU := (hU_M t ht).mpr (by simp [iccUnion, (not_le.mp htu).le, htv])
              dsimp only [γ] at hnotU
              rw [htx] at hnotU
              exact hnotU hxU
            · exact hxnot t ⟨lt_of_not_ge htv, ht.2⟩ htx
      rw [hEq]
      have h2 := remove_tail_from_out hab Ms U1 hU1 h1.1 v₀ (le_trans hu₀_pos.le huv₀) hv₀1
        hv_out1 hMs_bdd hMs_pw hU1_iff
      have h1' := h1.2
      have h2' := h2.2
      dsimp only [U1] at h2'
      exact ⟨h2.1, h2'.trans (by omega)⟩

private lemma tris_inter_intervals (a b : E2) (ts : List (E2 × ℝ × ℝ))
    (hts : ∀ p ∈ ts, 0 < p.2.1) :
    ∃ L : List (ℝ × ℝ), L.length ≤ 2 * ts.length ∧
      (∀ p ∈ L, 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        ((1 - t) • a + t • b ∈ (⋃ p ∈ ts, triSet p.1 p.2.1 p.2.2) ↔ t ∈ iccUnion L)) := by
  induction ts with
  | nil =>
      refine ⟨[], by simp, by simp, ?_⟩
      intro t _
      simp [iccUnion]
  | cons p ps ih =>
      obtain ⟨L1, h1len, h1bdd, h1iff⟩ := tri_inter_intervals a b p.1 (hts p (by simp)) p.2.2
      obtain ⟨L2, h2len, h2bdd, h2iff⟩ := ih (fun q hq => hts q (by simp [hq]))
      refine ⟨L1 ++ L2, ?_, ?_, ?_⟩
      · simp only [List.length_append, List.length_cons]
        omega
      · intro q hq
        rcases List.mem_append.mp hq with h | h
        · exact h1bdd q h
        · exact h2bdd q h
      · intro t ht
        have hmem_u : ((1 - t) • a + t • b ∈ ⋃ q ∈ p :: ps, triSet q.1 q.2.1 q.2.2) ↔
            ((1 - t) • a + t • b ∈ triSet p.1 p.2.1 p.2.2) ∨
              ((1 - t) • a + t • b ∈ ⋃ q ∈ ps, triSet q.1 q.2.1 q.2.2) := by
          simp
        rw [hmem_u, h1iff t ht, h2iff t ht]
        simp only [iccUnion, List.mem_append, Set.mem_iUnion, Set.mem_Icc]
        constructor
        · rintro (⟨p, hp, h1, h2⟩ | ⟨p, hp, h1, h2⟩)
          · exact ⟨p, Or.inl hp, h1, h2⟩
          · exact ⟨p, Or.inr hp, h1, h2⟩
        · rintro ⟨p, hp | hp, h1, h2⟩
          · exact Or.inl ⟨p, hp, h1, h2⟩
          · exact Or.inr ⟨p, hp, h1, h2⟩

private def triBound (k : ℕ) : ℕ :=
  if k = 0 then 1 else 2 + 3 * (k - 1) * k

private lemma add_tri_cc (c : E2) {R : ℝ} (hR : 0 < R) (φ : ℝ) (ts : List (E2 × ℝ × ℝ))
    (hts : ∀ p ∈ ts, 0 < p.2.1)
    (hprev : Finite (ConnectedComponents ↥((⋃ p ∈ ts, triSet p.1 p.2.1 p.2.2)ᶜ)) ∧
      Nat.card (ConnectedComponents ↥((⋃ p ∈ ts, triSet p.1 p.2.1 p.2.2)ᶜ)) ≤ triBound ts.length) :
    Finite (ConnectedComponents ↥((⋃ p ∈ (c, R, φ) :: ts, triSet p.1 p.2.1 p.2.2)ᶜ)) ∧
      Nat.card (ConnectedComponents ↥((⋃ p ∈ (c, R, φ) :: ts, triSet p.1 p.2.1 p.2.2)ᶜ)) ≤
        triBound (ts.length + 1) := by
  let K0 : Set E2 := ⋃ p ∈ ts, triSet p.1 p.2.1 p.2.2
  have hK0_closed : IsClosed K0 := by
    dsimp only [K0]
    clear hts hprev
    induction ts with
    | nil => simp
    | cons q qs ih =>
        have h_eq : (⋃ p ∈ q :: qs, triSet p.1 p.2.1 p.2.2) =
            triSet q.1 q.2.1 q.2.2 ∪ ⋃ p ∈ qs, triSet p.1 p.2.1 p.2.2 := by
          ext y; simp
        rw [h_eq]
        exact (isCompact_triSet q.1 q.2.1 q.2.2).isClosed.union ih
  let U0 : Set E2 := K0ᶜ
  have hU0 : IsOpen U0 := hK0_closed.isOpen_compl
  let e0 := triEdge c R φ 0
  let e1 := triEdge c R φ 1
  let e2 := triEdge c R φ 2
  let U1 : Set E2 := U0 \ e0
  let U2 : Set E2 := U1 \ e1
  let U3 : Set E2 := U2 \ e2
  have hU1 : IsOpen U1 := hU0.sdiff (isCompact_seg _ _).isClosed
  have hU2 : IsOpen U2 := hU1.sdiff (isCompact_seg _ _).isClosed
  obtain ⟨L0, hL0_len, hL0_bdd, hL0_iff⟩ :=
    tris_inter_intervals (triVert c R φ 0) (triVert c R φ 1) ts hts
  have hc0 : Finite (ConnectedComponents ↥U1) ∧
      Nat.card (ConnectedComponents ↥U1) ≤ Nat.card (ConnectedComponents ↥U0) + (2 * ts.length - 1) := by
    apply card_cc_diff_seg_intervals hU0 (triVert_ne_succ c hR φ 0) hprev.1 (2 * ts.length) L0 hL0_len hL0_bdd
    intro t ht
    rw [← hL0_iff t ht]
    simp [U0, K0]
  obtain ⟨L1t, hL1t_len, hL1t_bdd, hL1t_iff⟩ :=
    tris_inter_intervals (triVert c R φ 1) (triVert c R φ 2) ts hts
  obtain ⟨L1e, hL1e_len, hL1e_bdd, hL1e_iff⟩ :=
    seg_inter_intervals (triVert c R φ 1) (triVert c R φ 2) (triVert c R φ 0) (triVert c R φ 1)
  have hc1 : Finite (ConnectedComponents ↥U2) ∧
      Nat.card (ConnectedComponents ↥U2) ≤ Nat.card (ConnectedComponents ↥U1) + (2 * ts.length) := by
    have h := card_cc_diff_seg_intervals hU1
      (show triVert c R φ 1 ≠ triVert c R φ 2 from triVert_ne_succ c hR φ 1) hc0.1 (2 * ts.length + 1)
      (L1t ++ L1e) (by simp only [List.length_append]; omega)
      (fun p hp => (List.mem_append.mp hp).elim (hL1t_bdd p) (hL1e_bdd p))
      (fun t ht => by
        have hmem : ((1 - t) • triVert c R φ 1 + t • triVert c R φ 2 ∉ U1) ↔
            ((1 - t) • triVert c R φ 1 + t • triVert c R φ 2 ∈ K0) ∨
              ((1 - t) • triVert c R φ 1 + t • triVert c R φ 2 ∈ e0) := by
          simp only [U1, U0, Set.mem_diff, Set.mem_compl_iff, not_and, not_not]; tauto
        dsimp only [e0, triEdge] at hmem
        rw [show (0 + 1 : Fin 3) = 1 from rfl] at hmem
        rw [hmem, hL1t_iff t ht, hL1e_iff t ht]
        simp only [iccUnion, List.mem_append, Set.mem_iUnion, Set.mem_Icc]
        constructor
        · rintro (⟨p, hp, h1, h2⟩ | ⟨p, hp, h1, h2⟩)
          · exact ⟨p, Or.inl hp, h1, h2⟩
          · exact ⟨p, Or.inr hp, h1, h2⟩
        · rintro ⟨p, hp | hp, h1, h2⟩
          · exact Or.inl ⟨p, hp, h1, h2⟩
          · exact Or.inr ⟨p, hp, h1, h2⟩)
    rw [show U2 = U1 \ segment ℝ (triVert c R φ 1) (triVert c R φ 2) from rfl]
    exact ⟨h.1, h.2.trans (Nat.add_le_add_left (by omega) _)⟩
  obtain ⟨L2t, hL2t_len, hL2t_bdd, hL2t_iff⟩ :=
    tris_inter_intervals (triVert c R φ 2) (triVert c R φ 0) ts hts
  obtain ⟨L2e0, hL2e0_len, hL2e0_bdd, hL2e0_iff⟩ :=
    seg_inter_intervals (triVert c R φ 2) (triVert c R φ 0) (triVert c R φ 0) (triVert c R φ 1)
  obtain ⟨L2e1, hL2e1_len, hL2e1_bdd, hL2e1_iff⟩ :=
    seg_inter_intervals (triVert c R φ 2) (triVert c R φ 0) (triVert c R φ 1) (triVert c R φ 2)
  have hc2 : Finite (ConnectedComponents ↥U3) ∧
      Nat.card (ConnectedComponents ↥U3) ≤ Nat.card (ConnectedComponents ↥U2) + (2 * ts.length + 1) := by
    have h := card_cc_diff_seg_intervals hU2
      (show triVert c R φ 2 ≠ triVert c R φ 0 from triVert_ne_succ c hR φ 2) hc1.1 (2 * ts.length + 2)
      (L2t ++ (L2e0 ++ L2e1)) (by simp only [List.length_append]; omega)
      (fun p hp => (List.mem_append.mp hp).elim (hL2t_bdd p)
        (fun hp' => (List.mem_append.mp hp').elim (hL2e0_bdd p) (hL2e1_bdd p)))
      (fun t ht => by
        have hmem : ((1 - t) • triVert c R φ 2 + t • triVert c R φ 0 ∉ U2) ↔
            ((1 - t) • triVert c R φ 2 + t • triVert c R φ 0 ∈ K0) ∨
              ((1 - t) • triVert c R φ 2 + t • triVert c R φ 0 ∈ e0) ∨
              ((1 - t) • triVert c R φ 2 + t • triVert c R φ 0 ∈ e1) := by
          simp only [U2, U1, U0, Set.mem_diff, Set.mem_compl_iff, not_and, not_not]
          tauto
        dsimp only [e0, e1, triEdge] at hmem
        rw [show (0 + 1 : Fin 3) = 1 from rfl, show (1 + 1 : Fin 3) = 2 from rfl] at hmem
        rw [hmem, hL2t_iff t ht, hL2e0_iff t ht, hL2e1_iff t ht]
        simp only [iccUnion, List.mem_append, Set.mem_iUnion, Set.mem_Icc]
        constructor
        · rintro (⟨p, hp, h1, h2⟩ | ⟨p, hp, h1, h2⟩ | ⟨p, hp, h1, h2⟩)
          · exact ⟨p, Or.inl hp, h1, h2⟩
          · exact ⟨p, Or.inr (Or.inl hp), h1, h2⟩
          · exact ⟨p, Or.inr (Or.inr hp), h1, h2⟩
        · rintro ⟨p, hp | hp | hp, h1, h2⟩
          · exact Or.inl ⟨p, hp, h1, h2⟩
          · exact Or.inr (Or.inl ⟨p, hp, h1, h2⟩)
          · exact Or.inr (Or.inr ⟨p, hp, h1, h2⟩))
    rw [show U3 = U2 \ segment ℝ (triVert c R φ 2) (triVert c R φ 0) from rfl]
    exact ⟨h.1, h.2.trans (Nat.add_le_add_left (by omega) _)⟩
  have hEq_U3 : U3 = (⋃ p ∈ (c, R, φ) :: ts, triSet p.1 p.2.1 p.2.2)ᶜ := by
    ext x
    have hex3 : ∀ P : Fin 3 → Prop, (∃ i : Fin 3, P i) ↔ P 0 ∨ P 1 ∨ P 2 := fun P =>
      ⟨fun ⟨i, hi⟩ => by fin_cases i <;> tauto, by rintro (h0 | h1 | h2); exacts [⟨0, h0⟩, ⟨1, h1⟩, ⟨2, h2⟩]⟩
    have htri_c : x ∈ triSet c R φ ↔ x ∈ e0 ∨ x ∈ e1 ∨ x ∈ e2 := by
      simp only [triSet, Set.mem_iUnion, hex3]; rfl
    have hU_mem : x ∈ (⋃ p ∈ (c, R, φ) :: ts, triSet p.1 p.2.1 p.2.2) ↔ x ∈ triSet c R φ ∨ x ∈ K0 := by
      simp [K0]
    simp only [U3, U2, U1, U0, Set.mem_diff, Set.mem_compl_iff, hU_mem, htri_c]
    tauto
  rw [← hEq_U3]
  refine ⟨hc2.1, ?_⟩
  have hc0' := hc0.2
  have hc1' := hc1.2
  have hc2' := hc2.2
  dsimp only [U0, K0] at hc0'
  have hp2 := hprev.2
  have hbound : triBound ts.length + (2 * ts.length - 1) + 2 * ts.length + (2 * ts.length + 1) =
      triBound (ts.length + 1) := by
    cases hk : ts.length with
    | zero => simp [triBound]
    | succ m =>
        simp only [triBound, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have hsub : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
        rw [hsub]
        ring
  omega

private lemma list_tri_cc (ts : List (E2 × ℝ × ℝ)) (hts : ∀ p ∈ ts, 0 < p.2.1) :
    Finite (ConnectedComponents ↥((⋃ p ∈ ts, triSet p.1 p.2.1 p.2.2)ᶜ)) ∧
      Nat.card (ConnectedComponents ↥((⋃ p ∈ ts, triSet p.1 p.2.1 p.2.2)ᶜ)) ≤
        triBound ts.length := by
  induction ts with
  | nil =>
      have hEq : (⋃ p ∈ ([] : List (E2 × ℝ × ℝ)), triSet p.1 p.2.1 p.2.2)ᶜ = Set.univ := by
        ext x; simp
      rw [hEq]
      have hsub : Subsingleton (ConnectedComponents ↥(Set.univ : Set E2)) :=
        ⟨fun x y => by
          obtain ⟨x', rfl⟩ := ConnectedComponents.surjective_coe x
          obtain ⟨y', rfl⟩ := ConnectedComponents.surjective_coe y
          let f : ℝ → ↥(Set.univ : Set E2) := fun t => ⟨(1 - t) • (x' : E2) + t • (y' : E2), Set.mem_univ _⟩
          have hpc : IsPreconnected (f '' Set.Icc (0 : ℝ) 1) :=
            isPreconnected_Icc.image f (by fun_prop)
          have hx_mem : x' ∈ f '' Set.Icc (0 : ℝ) 1 :=
            ⟨0, ⟨le_rfl, zero_le_one⟩, by ext; simp [f]⟩
          have hy_mem : y' ∈ f '' Set.Icc (0 : ℝ) 1 :=
            ⟨1, ⟨zero_le_one, le_rfl⟩, by ext; simp [f]⟩
          have hsub_cc : f '' Set.Icc (0 : ℝ) 1 ⊆ connectedComponent x' :=
            hpc.subset_connectedComponent hx_mem
          exact ConnectedComponents.coe_eq_coe.mpr (connectedComponent_eq (hsub_cc hy_mem))⟩
      have hne : Nonempty (ConnectedComponents ↥(Set.univ : Set E2)) :=
        ⟨ConnectedComponents.mk ⟨0, Set.mem_univ _⟩⟩
      refine ⟨Finite.of_subsingleton, ?_⟩
      rw [Nat.card_eq_one_iff_unique.mpr ⟨hsub, hne⟩]
      simp [triBound]
  | cons p ps ih =>
      exact add_tri_cc p.1 (hts p (by simp)) p.2.2 ps (fun q hq => hts q (by simp [hq]))
        (ih (fun q hq => hts q (by simp [hq])))

private noncomputable def hexToTris : List Hexagram → List (E2 × ℝ × ℝ)
  | [] => []
  | h :: hs => (h.center, h.radius, h.angle) ::
      (h.center, h.radius, h.angle + Real.pi / 3) :: hexToTris hs

private lemma hexToTris_length (L : List Hexagram) :
    (hexToTris L).length = 2 * L.length := by
  induction L with
  | nil => simp [hexToTris]
  | cons h hs ih => simp [hexToTris, ih]; omega

private lemma hexToTris_pos (L : List Hexagram) :
    ∀ p ∈ hexToTris L, 0 < p.2.1 := by
  induction L with
  | nil => simp [hexToTris]
  | cons h hs ih =>
      intro p hp
      simp only [hexToTris, List.mem_cons] at hp
      rcases hp with rfl | rfl | hps
      · exact h.radius_pos
      · exact h.radius_pos
      · exact ih p hps

private lemma hexToTris_union (L : List Hexagram) :
    (⋃ h ∈ L, h.toSet) = ⋃ p ∈ hexToTris L, triSet p.1 p.2.1 p.2.2 := by
  induction L with
  | nil => simp [hexToTris]
  | cons h hs ih =>
      ext x
      simp only [Set.mem_iUnion, List.mem_cons, hexToTris]
      constructor
      · rintro ⟨h', rfl | hh', hx⟩
        · rw [hexagram_toSet_eq] at hx
          rcases hx with hx1 | hx2
          · exact ⟨(h'.center, h'.radius, h'.angle), Or.inl rfl, hx1⟩
          · exact ⟨(h'.center, h'.radius, h'.angle + Real.pi / 3), Or.inr (Or.inl rfl), hx2⟩
        · have hx' : x ∈ ⋃ p ∈ hexToTris hs, triSet p.1 p.2.1 p.2.2 := by
            rw [← ih]; exact Set.mem_iUnion.mpr ⟨h', Set.mem_iUnion.mpr ⟨hh', hx⟩⟩
          simp only [Set.mem_iUnion] at hx'
          obtain ⟨p, hp, hxp⟩ := hx'
          exact ⟨p, Or.inr (Or.inr hp), hxp⟩
      · rintro ⟨p, rfl | rfl | hp, hxp⟩
        · exact ⟨h, Or.inl rfl, by rw [hexagram_toSet_eq]; left; exact hxp⟩
        · exact ⟨h, Or.inl rfl, by rw [hexagram_toSet_eq]; right; exact hxp⟩
        · have hx' : x ∈ ⋃ h' ∈ hs, h'.toSet := by
            rw [ih]; exact Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨hp, hxp⟩⟩
          simp only [Set.mem_iUnion] at hx'
          obtain ⟨h', hh', hx''⟩ := hx'
          exact ⟨h', Or.inr hh', hx''⟩

lemma upper_bound (n : ℕ) (hs : Fin n → Hexagram) :
    Finite (ConnectedComponents ↥((⋃ i : Fin n, (hs i).toSet)ᶜ)) ∧ regions hs ≤ a n := by
  let ts := hexToTris (List.ofFn hs)
  have hEq : (⋃ i : Fin n, (hs i).toSet) = ⋃ p ∈ ts, triSet p.1 p.2.1 p.2.2 := by
    rw [← hexToTris_union]
    ext x
    simp [List.mem_ofFn]
  have hts_len : ts.length = 2 * n := by
    simp [ts, hexToTris_length, List.length_ofFn]
  have hcc := list_tri_cc ts (hexToTris_pos _)
  have hbound : triBound (2 * n) = a n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [triBound, a]
    · have hne0 : 2 * n ≠ 0 := by omega
      have hne_n : n ≠ 0 := hn.ne'
      simp only [triBound, a, hne0, hne_n, ↓reduceIte]
      have h1 : 3 * n ≤ 6 * n ^ 2 := by nlinarith
      zify [show 1 ≤ 2 * n by omega, h1]
      ring
  rw [hEq]
  refine ⟨hcc.1, ?_⟩
  rw [regions, hEq, ← hbound, ← hts_len]
  exact hcc.2

end UpperBound

end OMA.P_oeis_a386477

theorem OMA.solution : type_of% @OMA.S_oeis_a386477.main := by
  intro n
  refine ⟨fun hs => (OMA.P_oeis_a386477.upper_bound n hs).2, ?_⟩
  obtain ⟨hs, hge⟩ := OMA.P_oeis_a386477.lower_bound n
    (fun hs => (OMA.P_oeis_a386477.upper_bound n hs).1)
  exact ⟨hs, le_antisymm (OMA.P_oeis_a386477.upper_bound n hs).2 hge⟩
