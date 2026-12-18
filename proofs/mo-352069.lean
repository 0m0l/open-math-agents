import OMAStatements.S_mo_352069

namespace OMA.K352069

open Finset

/-- Rademacher sign indexed by a subset. -/
noncomputable def sg {κ : Type*} [DecidableEq κ] (t : Finset κ) (j : κ) : ℝ := if j ∈ t then 1 else -1

lemma sg_sq {κ : Type*} [DecidableEq κ] (t : Finset κ) (j : κ) : sg t j ^ 2 = 1 := by
  unfold sg; split_ifs <;> norm_num

lemma khin {κ : Type*} [DecidableEq κ] (a : κ → ℝ) (A : Finset κ) :
    (∑ t ∈ A.powerset, (∑ j ∈ A, sg t j * a j) ^ 2 = 2 ^ A.card * ∑ j ∈ A, a j ^ 2) ∧
    (∑ t ∈ A.powerset, (∑ j ∈ A, sg t j * a j) ^ 4 ≤ 3 * 2 ^ A.card * (∑ j ∈ A, a j ^ 2) ^ 2) := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert c A hc ih =>
    obtain ⟨ih2, ih4⟩ := ih
    have e1 : ∀ t ∈ A.powerset, ∑ j ∈ insert c A, sg t j * a j = -a c + ∑ j ∈ A, sg t j * a j := by
      intro t ht
      rw [sum_insert hc]
      have : c ∉ t := fun h => hc (mem_powerset.1 ht h)
      simp [sg, this]
    have e2 : ∀ t ∈ A.powerset, ∑ j ∈ insert c A, sg (insert c t) j * a j
        = a c + ∑ j ∈ A, sg t j * a j := by
      intro t ht
      rw [sum_insert hc]
      congr 1
      · simp [sg]
      · apply sum_congr rfl
        intro j hj
        have : j ≠ c := fun h => hc (h ▸ hj)
        simp [sg, this]
    have q2 : ∑ t ∈ (insert c A).powerset, (∑ j ∈ insert c A, sg t j * a j) ^ 2
        = ∑ t ∈ A.powerset, (2 * (∑ j ∈ A, sg t j * a j) ^ 2 + 2 * a c ^ 2) := by
      rw [sum_powerset_insert hc, ← sum_add_distrib]
      apply sum_congr rfl; intro t ht; rw [e1 t ht, e2 t ht]; ring
    have q4 : ∑ t ∈ (insert c A).powerset, (∑ j ∈ insert c A, sg t j * a j) ^ 4
        = ∑ t ∈ A.powerset, (2 * (∑ j ∈ A, sg t j * a j) ^ 4
            + 12 * a c ^ 2 * (∑ j ∈ A, sg t j * a j) ^ 2 + 2 * a c ^ 4) := by
      rw [sum_powerset_insert hc, ← sum_add_distrib]
      apply sum_congr rfl; intro t ht; rw [e1 t ht, e2 t ht]; ring
    rw [q2, q4, sum_add_distrib, sum_add_distrib, sum_add_distrib,
      ← mul_sum, ← mul_sum, ← mul_sum, sum_const, sum_const, card_powerset, ih2,
      card_insert_of_notMem hc, sum_insert hc]
    simp only [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    try rw [← Finset.mul_sum, ih2]
    have hP : 0 ≤ ∑ j ∈ A, a j ^ 2 := sum_nonneg (fun j _ => sq_nonneg _)
    have hpow : (0:ℝ) < 2 ^ A.card := by positivity
    constructor
    · ring
    · rw [pow_succ (2:ℝ) A.card]
      nlinarith [ih4, mul_nonneg hpow.le (mul_nonneg (sq_nonneg (a c)) hP),
        mul_nonneg hpow.le (pow_two_nonneg (a c ^ 2))]

lemma mink {ι N : Type*} [Fintype ι] [Fintype N] (c : ι → N → ℝ) :
    √(∑ k, (∑ i, c i k) ^ 2) ≤ ∑ i, √(∑ k, c i k ^ 2) := by
  let w : ι → EuclideanSpace ℝ N := fun i => WithLp.toLp 2 (c i)
  have h := norm_sum_le (Finset.univ : Finset ι) w
  have e1 : ‖∑ i, w i‖ = √(∑ k, (∑ i, c i k) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    congr 1; apply sum_congr rfl; intro k _
    simp [w, WithLp.ofLp_sum]
  have e2 : ∀ i, ‖w i‖ = √(∑ k, c i k ^ 2) := by
    intro i; rw [EuclideanSpace.norm_eq]
    congr 1; apply sum_congr rfl; intro k _
    rw [Real.norm_eq_abs, sq_abs]
  rw [e1] at h; simpa [e2] using h

lemma quartic (s x : ℝ) (hs : 0 ≤ s) : 3 * s ^ 2 * x ^ 2 - x ^ 4 ≤ 2 * s ^ 3 * |x| := by
  have ht := abs_nonneg x
  have h2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  have h4 : x ^ 4 = |x| ^ 4 := by rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, h2]
  rw [h2, h4]
  nlinarith [mul_nonneg (mul_nonneg ht (sq_nonneg (|x| - s))) (by positivity : 0 ≤ |x| + 2 * s)]

/-- L1 Khintchine lower bound. -/
lemma khinL1 {κ : Type*} [Fintype κ] [DecidableEq κ] (b : κ → ℝ) :
    (2 ^ Fintype.card κ : ℝ) * √(∑ j, b j ^ 2) ≤
      √3 * ∑ t ∈ (univ : Finset κ).powerset, |∑ j, sg t j * b j| := by
  obtain ⟨h2, h4⟩ := khin b (univ : Finset κ)
  set P := ∑ j, b j ^ 2 with hP
  have hP0 : 0 ≤ P := sum_nonneg (fun j _ => sq_nonneg _)
  set f := fun t : Finset κ => ∑ j, sg t j * b j
  set F1 := ∑ t ∈ (univ : Finset κ).powerset, |f t|
  have hF1 : 0 ≤ F1 := sum_nonneg (fun t _ => abs_nonneg _)
  rcases hP0.eq_or_lt with h0 | hpos
  · rw [← h0]; simp; positivity
  set s := √(3 * P)
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs2 : s ^ 2 = 3 * P := Real.sq_sqrt (by positivity)
  have key : ∑ t ∈ (univ : Finset κ).powerset, (3 * s ^ 2 * f t ^ 2 - f t ^ 4) ≤ 2 * s ^ 3 * F1 := by
    rw [mul_sum]; exact sum_le_sum (fun t _ => quartic s (f t) hs.le)
  rw [sum_sub_distrib, ← mul_sum] at key
  rw [card_univ] at h2 h4
  have hm : (0:ℝ) < 2 ^ Fintype.card κ := by positivity
  -- 3 s^2 2^m P - 3 2^m P^2 ≤ 2 s^3 F1, so 6 2^m P^2 ≤ 6 P s F1, so 2^m P ≤ s F1
  have k2 : (2:ℝ) ^ Fintype.card κ * P ≤ s * F1 := by
    have : 3 * s ^ 2 * (2 ^ Fintype.card κ * P) - 3 * 2 ^ Fintype.card κ * P ^ 2 ≤ 2 * s ^ 3 * F1 := by
      have := h4; rw [← h2]; linarith
    have hs3 : s ^ 3 = 3 * P * s := by rw [pow_succ, hs2]
    rw [hs2, hs3] at this
    have h6 : P * (2 ^ Fintype.card κ * P) ≤ P * (s * F1) := by nlinarith
    exact le_of_mul_le_mul_left h6 hpos
  -- now 2^m √P ≤ √3 F1 : square
  have hsq : s = √3 * √P := Real.sqrt_mul (by norm_num) P
  have hsP : √P * √P = P := Real.mul_self_sqrt hP0
  have hsqP : 0 < √P := Real.sqrt_pos.2 hpos
  rw [hsq] at k2
  nlinarith

lemma piLp_sum_apply {N κ : Type*} [Fintype N] (p : ENNReal) (t : Finset κ)
    [DecidableEq κ] (v : κ → PiLp p (fun _ : N => ℝ)) (A : Finset κ) (k : N) :
    (∑ j ∈ A, sg t j • v j) k = ∑ j ∈ A, sg t j * v j k := by
  simp [WithLp.ofLp_sum]

lemma norm1_eq {N : Type*} [Fintype N] (x : PiLp 1 (fun _ : N => ℝ)) : ‖x‖ = ∑ k, |x k| := by
  rw [PiLp.norm_eq_of_L1]; simp

lemma norm4_sq {N : Type*} [Fintype N] (x : PiLp 4 (fun _ : N => ℝ)) :
    ‖x‖ ^ 2 = √(∑ k, x k ^ 4) := by
  have h4 : (0:ℝ) < (4 : ENNReal).toReal := by norm_num
  rw [PiLp.norm_eq_sum h4]
  have e : ∀ k, ‖x k‖ ^ (4 : ENNReal).toReal = x k ^ 4 := by
    intro k
    rw [show (4 : ENNReal).toReal = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs,
      show (4:ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
  simp only [e]
  have hS : 0 ≤ ∑ k, x k ^ 4 := sum_nonneg (fun k _ => by positivity)
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hS]
  norm_num

lemma blockW {N ι κ : Type*} [Fintype N] [Fintype ι] [Fintype κ] [DecidableEq κ]
    (u : ι → PiLp 1 (fun _ : N => ℝ)) (v : κ → PiLp 1 (fun _ : N => ℝ))
    (h : ∀ k, ∑ i, (u i k) ^ 2 ≤ ∑ j, (v j k) ^ 2) :
    (2 : ℝ) ^ Fintype.card κ * ∑ i, ‖u i‖ ^ 2 ≤
      3 * ∑ t ∈ (univ : Finset κ).powerset, ‖∑ j, sg t j • v j‖ ^ 2 := by
  set m := Fintype.card κ
  have hm : (0:ℝ) < 2 ^ m := by positivity
  -- step 1
  have s1 : ∑ i, ‖u i‖ ^ 2 ≤ (∑ k, √(∑ j, (v j k) ^ 2)) ^ 2 := by
    have hM := mink (fun k i => |u i k|)
    simp only [sq_abs] at hM
    have e : ∑ i, ‖u i‖ ^ 2 = (√(∑ i, (∑ k, |u i k|) ^ 2)) ^ 2 := by
      rw [Real.sq_sqrt (sum_nonneg (fun i _ => sq_nonneg _))]
      simp [norm1_eq]
    rw [e]
    refine pow_le_pow_left₀ (Real.sqrt_nonneg _) (hM.trans ?_) 2
    exact sum_le_sum (fun k _ => Real.sqrt_le_sqrt (h k))
  -- step 3
  have s3 : (2:ℝ) ^ m * ∑ k, √(∑ j, (v j k) ^ 2) ≤
      √3 * ∑ t ∈ (univ : Finset κ).powerset, ‖∑ j, sg t j • v j‖ := by
    rw [mul_sum]
    calc ∑ k, (2:ℝ) ^ m * √(∑ j, (v j k) ^ 2)
        ≤ ∑ k, √3 * ∑ t ∈ (univ : Finset κ).powerset, |∑ j, sg t j * v j k| :=
          sum_le_sum (fun k _ => khinL1 (fun j => v j k))
      _ = √3 * ∑ t ∈ (univ : Finset κ).powerset, ‖∑ j, sg t j • v j‖ := by
          rw [← mul_sum, sum_comm]
          congr 1; apply sum_congr rfl; intro t _
          rw [norm1_eq]; simp only [piLp_sum_apply]
  have s4 : (∑ t ∈ (univ : Finset κ).powerset, ‖∑ j, sg t j • v j‖) ^ 2 ≤
      2 ^ m * ∑ t ∈ (univ : Finset κ).powerset, ‖∑ j, sg t j • v j‖ ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset κ).powerset)
      (f := fun t => ‖∑ j, sg t j • v j‖)
    simpa [card_powerset, card_univ, m] using this
  have hA : 0 ≤ ∑ k, √(∑ j, (v j k) ^ 2) := sum_nonneg (fun _ _ => Real.sqrt_nonneg _)
  have s3' : ((2:ℝ) ^ m * ∑ k, √(∑ j, (v j k) ^ 2)) ^ 2 ≤
      3 * (∑ t ∈ (univ : Finset κ).powerset, ‖∑ j, sg t j • v j‖) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) s3 2
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at this
    rwa [mul_pow]
  have : (2:ℝ) ^ m * ((2:ℝ) ^ m * ∑ i, ‖u i‖ ^ 2) ≤
      (2:ℝ) ^ m * (3 * ∑ t ∈ (univ : Finset κ).powerset, ‖∑ j, sg t j • v j‖ ^ 2) := by
    calc (2:ℝ) ^ m * ((2:ℝ) ^ m * ∑ i, ‖u i‖ ^ 2) ≤ (2:ℝ) ^ m * ((2:ℝ) ^ m *
          (∑ k, √(∑ j, (v j k) ^ 2)) ^ 2) := by gcongr
      _ = ((2:ℝ) ^ m * ∑ k, √(∑ j, (v j k) ^ 2)) ^ 2 := by ring
      _ ≤ _ := s3'
      _ ≤ _ := by nlinarith [s4]
  exact le_of_mul_le_mul_left this hm

lemma blockZ {N κ : Type*} [Fintype N] [Fintype κ] [DecidableEq κ]
    (v : κ → PiLp 4 (fun _ : N => ℝ)) :
    ∑ t ∈ (univ : Finset κ).powerset, ‖∑ j, sg t j • v j‖ ^ 2 ≤
      √3 * 2 ^ Fintype.card κ * ∑ j, ‖v j‖ ^ 2 := by
  set m := Fintype.card κ
  set G := fun t : Finset κ => ∑ k, (∑ j, sg t j * v j k) ^ 4
  have hG : ∀ t, 0 ≤ G t := fun t => sum_nonneg (fun k _ => by positivity)
  have e1 : ∀ t, ‖∑ j, sg t j • v j‖ ^ 2 = √(G t) := by
    intro t; rw [norm4_sq]; simp [G, WithLp.ofLp_sum]
  simp only [e1]
  -- Cauchy-Schwarz
  have cs : ∑ t ∈ (univ : Finset κ).powerset, √(G t) ≤
      √(2 ^ m) * √(∑ t ∈ (univ : Finset κ).powerset, G t) := by
    have := Real.sum_sqrt_mul_sqrt_le (univ : Finset κ).powerset (f := fun _ => (1:ℝ)) (g := G)
      (fun _ => zero_le_one) hG
    simpa [card_powerset, card_univ, m] using this
  have sG : ∑ t ∈ (univ : Finset κ).powerset, G t ≤ 3 * 2 ^ m * ∑ k, (∑ j, v j k ^ 2) ^ 2 := by
    simp only [G]
    rw [sum_comm, mul_sum]
    apply sum_le_sum; intro k _
    have := (khin (fun j => v j k) (univ : Finset κ)).2
    simpa [card_univ, m] using this
  have mk := mink (fun j k => v j k ^ 2)
  have e2 : ∀ j, √(∑ k, (v j k ^ 2) ^ 2) = ‖v j‖ ^ 2 := by
    intro j; rw [norm4_sq]; congr 1; apply sum_congr rfl; intro k _; ring
  simp only [e2] at mk
  have hQ : 0 ≤ ∑ k, (∑ j, v j k ^ 2) ^ 2 := sum_nonneg (fun _ _ => sq_nonneg _)
  calc ∑ t ∈ (univ : Finset κ).powerset, √(G t)
      ≤ √(2 ^ m) * √(∑ t ∈ (univ : Finset κ).powerset, G t) := cs
    _ ≤ √(2 ^ m) * √(3 * 2 ^ m * ∑ k, (∑ j, v j k ^ 2) ^ 2) := by gcongr
    _ = √3 * 2 ^ m * √(∑ k, (∑ j, v j k ^ 2) ^ 2) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
      have : √((2:ℝ) ^ m) * √(2 ^ m) = 2 ^ m := Real.mul_self_sqrt (by positivity)
      linear_combination √3 * √(∑ k, (∑ j, v j k ^ 2) ^ 2) * this
    _ ≤ √3 * 2 ^ m * ∑ j, ‖v j‖ ^ 2 := by gcongr

open OMA.S_mo_352069 in
lemma hasSum_sq {α : Type*} {E : α → Type*} [∀ i, NormedAddCommGroup (E i)] (z : lp E 2) :
    HasSum (fun i => ‖z i‖ ^ 2) (‖z‖ ^ 2) := by
  have hp : (0:ℝ) < (2:ENNReal).toReal := by norm_num
  have h1 := lp.norm_rpow_eq_tsum hp z
  have h2 := (lp.memℓp z).summable hp
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 h2
  rw [h1]; exact h2.hasSum

lemma lp_sum_apply {α κ : Type*} {E : α → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℝ (E i)] [DecidableEq κ] (t : Finset κ)
    (v : κ → lp E 2) (A : Finset κ) (n : α) :
    (∑ j ∈ A, sg t j • v j) n = ∑ j ∈ A, sg t j • v j n := by
  rw [lp.coeFn_sum]; simp [Finset.sum_apply, lp.coeFn_smul]

instance fact4 : Fact (1 ≤ (4 : ENNReal)) := ⟨by norm_num⟩

open OMA.S_mo_352069 in
lemma LW {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (u : ι → Xp2 1) (v : κ → Xp2 1)
    (h : ∀ n k, ∑ i, (u i n k) ^ 2 ≤ ∑ j, (v j n k) ^ 2) :
    (2 : ℝ) ^ Fintype.card κ * ∑ i, ‖u i‖ ^ 2 ≤
      3 * ∑ t ∈ (univ : Finset κ).powerset, ‖∑ j, sg t j • v j‖ ^ 2 := by
  have hL : HasSum (fun n => (2 : ℝ) ^ Fintype.card κ * ∑ i, ‖u i n‖ ^ 2)
      ((2 : ℝ) ^ Fintype.card κ * ∑ i, ‖u i‖ ^ 2) :=
    (hasSum_sum (fun i _ => hasSum_sq (u i))).mul_left _
  have hR : HasSum (fun n => 3 * ∑ t ∈ (univ : Finset κ).powerset, ‖∑ j, sg t j • v j n‖ ^ 2)
      (3 * ∑ t ∈ (univ : Finset κ).powerset, ‖∑ j, sg t j • v j‖ ^ 2) := by
    refine (hasSum_sum (fun t _ => ?_)).mul_left _
    have := hasSum_sq (∑ j, sg t j • v j)
    simpa only [lp_sum_apply] using this
  refine hasSum_le (fun n => ?_) hL hR
  exact blockW (fun i => u i n) (fun j => v j n) (h n)

open OMA.S_mo_352069 in
lemma LZ {κ : Type*} [Fintype κ] [DecidableEq κ] (v : κ → Xp2 4) :
    ∑ t ∈ (univ : Finset κ).powerset, ‖∑ j, sg t j • v j‖ ^ 2 ≤
      √3 * 2 ^ Fintype.card κ * ∑ j, ‖v j‖ ^ 2 := by
  have hL : HasSum (fun n => ∑ t ∈ (univ : Finset κ).powerset, ‖∑ j, sg t j • v j n‖ ^ 2)
      (∑ t ∈ (univ : Finset κ).powerset, ‖∑ j, sg t j • v j‖ ^ 2) := by
    refine hasSum_sum (fun t _ => ?_)
    have := hasSum_sq (∑ j, sg t j • v j)
    simpa only [lp_sum_apply] using this
  have hR : HasSum (fun n => √3 * 2 ^ Fintype.card κ * ∑ j, ‖v j n‖ ^ 2)
      (√3 * 2 ^ Fintype.card κ * ∑ j, ‖v j‖ ^ 2) :=
    (hasSum_sum (fun j _ => hasSum_sq (v j))).mul_left _
  refine hasSum_le (fun n => ?_) hL hR
  exact blockZ (fun j => v j n)

open OMA.S_mo_352069 in
noncomputable def coordF (p : ENNReal) [Fact (1 ≤ p)] (n : ℕ) (k : Fin (n + 1)) : Xp2 p →L[ℝ] ℝ :=
  (PiLp.proj (𝕜 := ℝ) p (fun _ : Fin (n + 1) => ℝ) k).comp (lp.evalCLM ℝ (E := fun n : ℕ => PiLp p (fun _ : Fin (n + 1) => ℝ)) 2 n)

open OMA.S_mo_352069 in
lemma coordF_apply (p : ENNReal) [Fact (1 ≤ p)] (n : ℕ) (k : Fin (n + 1)) (z : Xp2 p) :
    coordF p n k z = z n k := rfl

open OMA.S_mo_352069 in
lemma kwap {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (S : Y →L[ℝ] Xp2 4) (c : ℝ) (hc : 0 < c) (hS : ∀ y, c * ‖y‖ ≤ ‖S y‖)
    (T : Y →L[ℝ] Xp2 1) (d : ℝ) (hd : 0 < d) (hT : ∀ y, d * ‖y‖ ≤ ‖T y‖)
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (x : ι → Y) (y : κ → Y)
    (hdom : ∀ f : Y →L[ℝ] ℝ, ∑ i, (f (x i)) ^ 2 ≤ ∑ j, (f (y j)) ^ 2) :
    c ^ 2 * d ^ 2 * ∑ i, ‖x i‖ ^ 2 ≤ 3 * √3 * ‖T‖ ^ 2 * ‖S‖ ^ 2 * ∑ j, ‖y j‖ ^ 2 := by
  set m := Fintype.card κ
  have hm : (0:ℝ) < 2 ^ m := by positivity
  set P := (univ : Finset κ).powerset
  set w := fun t : Finset κ => ∑ j, sg t j • y j
  have a1 : d ^ 2 * ∑ i, ‖x i‖ ^ 2 ≤ ∑ i, ‖T (x i)‖ ^ 2 := by
    rw [mul_sum]; apply sum_le_sum; intro i _
    have := hT (x i); rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) this 2
  have a2 : (2:ℝ) ^ m * ∑ i, ‖T (x i)‖ ^ 2 ≤ 3 * ∑ t ∈ P, ‖∑ j, sg t j • T (y j)‖ ^ 2 :=
    LW (fun i => T (x i)) (fun j => T (y j)) (fun n k => hdom ((coordF 1 n k).comp T))
  have eT : ∀ t, ∑ j, sg t j • T (y j) = T (w t) := by intro t; simp [w, map_sum, map_smul]
  have eS : ∀ t, ∑ j, sg t j • S (y j) = S (w t) := by intro t; simp [w, map_sum, map_smul]
  have a3 : ∀ t, c ^ 2 * ‖T (w t)‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖S (w t)‖ ^ 2 := by
    intro t
    have h1 : ‖T (w t)‖ ≤ ‖T‖ * ‖w t‖ := T.le_opNorm _
    have h2 := hS (w t)
    have : c * ‖T (w t)‖ ≤ ‖T‖ * ‖S (w t)‖ := by
      calc c * ‖T (w t)‖ ≤ c * (‖T‖ * ‖w t‖) := by gcongr
        _ = ‖T‖ * (c * ‖w t‖) := by ring
        _ ≤ ‖T‖ * ‖S (w t)‖ := by gcongr
    have := pow_le_pow_left₀ (by positivity) this 2
    rwa [mul_pow, mul_pow] at this
  have a4 : ∑ t ∈ P, ‖S (w t)‖ ^ 2 ≤ √3 * 2 ^ m * ∑ j, ‖S (y j)‖ ^ 2 := by
    have := LZ (fun j => S (y j)); simpa only [eS] using this
  have a5 : ∑ j, ‖S (y j)‖ ^ 2 ≤ ‖S‖ ^ 2 * ∑ j, ‖y j‖ ^ 2 := by
    rw [mul_sum]; apply sum_le_sum; intro j _
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (S.le_opNorm _) 2
  simp only [eT] at a2
  have a3' : c ^ 2 * ∑ t ∈ P, ‖T (w t)‖ ^ 2 ≤ ‖T‖ ^ 2 * ∑ t ∈ P, ‖S (w t)‖ ^ 2 := by
    rw [mul_sum, mul_sum]; exact sum_le_sum (fun t _ => a3 t)
  have hs3 : 0 ≤ √3 := Real.sqrt_nonneg _
  have hc2 : 0 ≤ c ^ 2 := by positivity
  have hT2 : 0 ≤ ‖T‖ ^ 2 := by positivity
  have : (2:ℝ) ^ m * (c ^ 2 * d ^ 2 * ∑ i, ‖x i‖ ^ 2) ≤
      (2:ℝ) ^ m * (3 * √3 * ‖T‖ ^ 2 * ‖S‖ ^ 2 * ∑ j, ‖y j‖ ^ 2) := by
    calc (2:ℝ) ^ m * (c ^ 2 * d ^ 2 * ∑ i, ‖x i‖ ^ 2)
        = c ^ 2 * (2 ^ m * (d ^ 2 * ∑ i, ‖x i‖ ^ 2)) := by ring
      _ ≤ c ^ 2 * (2 ^ m * ∑ i, ‖T (x i)‖ ^ 2) := by gcongr
      _ ≤ c ^ 2 * (3 * ∑ t ∈ P, ‖T (w t)‖ ^ 2) := by gcongr
      _ = 3 * (c ^ 2 * ∑ t ∈ P, ‖T (w t)‖ ^ 2) := by ring
      _ ≤ 3 * (‖T‖ ^ 2 * ∑ t ∈ P, ‖S (w t)‖ ^ 2) := by gcongr
      _ ≤ 3 * (‖T‖ ^ 2 * (√3 * 2 ^ m * ∑ j, ‖S (y j)‖ ^ 2)) := by gcongr
      _ ≤ 3 * (‖T‖ ^ 2 * (√3 * 2 ^ m * (‖S‖ ^ 2 * ∑ j, ‖y j‖ ^ 2))) := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_left this hm

section HB
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def Fq (lx ly : List Y) : (Y →L[ℝ] ℝ) → ℝ :=
  fun f => (ly.map fun y => f y ^ 2).sum - (lx.map fun x => f x ^ 2).sum

def cost (K : ℝ) (lx ly : List Y) : ℝ :=
  K * (ly.map fun y => ‖y‖ ^ 2).sum - (lx.map fun x => ‖x‖ ^ 2).sum

def KwH (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] (K : ℝ) : Prop :=
  ∀ lx ly : List Y, (∀ f : Y →L[ℝ] ℝ, (lx.map fun x => f x ^ 2).sum ≤ (ly.map fun y => f y ^ 2).sum) →
    (lx.map fun x => ‖x‖ ^ 2).sum ≤ K * (ly.map fun y => ‖y‖ ^ 2).sum

lemma Fq_append (lx ly lx' ly' : List Y) :
    Fq (lx ++ lx') (ly ++ ly') = Fq lx ly + Fq lx' ly' := by
  funext f; simp only [Fq, List.map_append, List.sum_append, Pi.add_apply]; ring

omit [NormedSpace ℝ Y] in
lemma cost_append (K : ℝ) (lx ly lx' ly' : List Y) :
    cost K (lx ++ lx') (ly ++ ly') = cost K lx ly + cost K lx' ly' := by
  simp only [cost, List.map_append, List.sum_append]; ring

lemma Fq_swap (lx ly : List Y) : Fq ly lx = -Fq lx ly := by
  funext f; simp only [Fq, Pi.neg_apply]; ring

lemma sum_scale_f (c : ℝ) (hc : 0 ≤ c) (l : List Y) (f : Y →L[ℝ] ℝ) :
    ((l.map (fun x => √c • x)).map fun x => f x ^ 2).sum = c * (l.map fun x => f x ^ 2).sum := by
  rw [List.map_map, ← List.sum_map_mul_left]
  congr 1; apply List.map_congr_left; intro x _
  simp [map_smul, mul_pow, Real.sq_sqrt hc]

lemma sum_scale_n (c : ℝ) (hc : 0 ≤ c) (l : List Y) :
    ((l.map (fun x => √c • x)).map fun x => ‖x‖ ^ 2).sum = c * (l.map fun x => ‖x‖ ^ 2).sum := by
  rw [List.map_map, ← List.sum_map_mul_left]
  congr 1; apply List.map_congr_left; intro x _
  simp [norm_smul, mul_pow, Real.sq_sqrt hc]

lemma Fq_scale (c : ℝ) (hc : 0 ≤ c) (lx ly : List Y) :
    Fq (lx.map (fun x => √c • x)) (ly.map (fun x => √c • x)) = c • Fq lx ly := by
  funext f; simp only [Fq, sum_scale_f c hc, Pi.smul_apply, smul_eq_mul]; ring

lemma cost_scale (K c : ℝ) (hc : 0 ≤ c) (lx ly : List Y) :
    cost K (lx.map (fun x => √c • x)) (ly.map (fun x => √c • x)) = c * cost K lx ly := by
  simp only [cost, sum_scale_n c hc]; ring

variable (Y) in
def Vq : Submodule ℝ ((Y →L[ℝ] ℝ) → ℝ) where
  carrier := {g | ∃ lx ly, g = Fq lx ly}
  add_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨a', b', rfl⟩
    exact ⟨a ++ a', b ++ b', (Fq_append a b a' b').symm⟩
  zero_mem' := ⟨[], [], by funext f; simp [Fq]⟩
  smul_mem' := by
    rintro c _ ⟨a, b, rfl⟩
    rcases le_or_gt 0 c with hc | hc
    · exact ⟨a.map (fun x => √c • x), b.map (fun x => √c • x), (Fq_scale c hc a b).symm⟩
    · refine ⟨b.map (fun x => √(-c) • x), a.map (fun x => √(-c) • x), ?_⟩
      rw [Fq_scale (-c) (by linarith) b a, Fq_swap]
      simp

noncomputable def Nq (K : ℝ) (v : Vq Y) : ℝ :=
  sInf {r | ∃ lx ly, (v : (Y →L[ℝ] ℝ) → ℝ) ≤ Fq lx ly ∧ r = cost K lx ly}

lemma lower (K : ℝ) (hK : KwH Y K) (a b lx ly : List Y) (h : Fq a b ≤ Fq lx ly) :
    -cost K b a ≤ cost K lx ly := by
  have := hK (lx ++ b) (ly ++ a) (by
    intro f; have := h f; simp only [Fq] at this
    simp only [List.map_append, List.sum_append]; linarith)
  simp only [List.map_append, List.sum_append] at this
  simp only [cost]; linarith

lemma Nq_bdd (K : ℝ) (hK : KwH Y K) (v : Vq Y) :
    BddBelow {r | ∃ lx ly, (v : (Y →L[ℝ] ℝ) → ℝ) ≤ Fq lx ly ∧ r = cost K lx ly} := by
  obtain ⟨a, b, hv⟩ := v.2
  refine ⟨-cost K b a, ?_⟩
  rintro r ⟨lx, ly, h, rfl⟩
  exact lower K hK a b lx ly (hv ▸ h)

lemma Nq_ne (K : ℝ) (v : Vq Y) :
    {r | ∃ lx ly, (v : (Y →L[ℝ] ℝ) → ℝ) ≤ Fq lx ly ∧ r = cost K lx ly}.Nonempty := by
  obtain ⟨a, b, hv⟩ := v.2
  exact ⟨_, a, b, hv.le, rfl⟩

lemma Nq_le (K : ℝ) (hK : KwH Y K) (v : Vq Y) (lx ly : List Y)
    (h : (v : (Y →L[ℝ] ℝ) → ℝ) ≤ Fq lx ly) : Nq K v ≤ cost K lx ly :=
  csInf_le (Nq_bdd K hK v) ⟨lx, ly, h, rfl⟩

lemma le_Nq (K : ℝ) (v : Vq Y) (b : ℝ)
    (h : ∀ lx ly, (v : (Y →L[ℝ] ℝ) → ℝ) ≤ Fq lx ly → b ≤ cost K lx ly) : b ≤ Nq K v :=
  le_csInf (Nq_ne K v) (by rintro r ⟨lx, ly, h', rfl⟩; exact h lx ly h')

lemma Nq_smul_le (K : ℝ) (hK : KwH Y K) (c : ℝ) (hc : 0 < c) (v : Vq Y) :
    Nq K (c • v) ≤ c * Nq K v := by
  have : Nq K (c • v) / c ≤ Nq K v := by
    apply le_Nq; intro lx ly h
    rw [div_le_iff₀ hc, mul_comm, ← cost_scale K c hc.le]
    apply Nq_le K hK
    rw [Fq_scale c hc.le]
    intro f
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (h f) hc.le
  rwa [div_le_iff₀ hc, mul_comm] at this

lemma Nq_smul (K : ℝ) (hK : KwH Y K) (c : ℝ) (hc : 0 < c) (v : Vq Y) :
    Nq K (c • v) = c * Nq K v := by
  apply le_antisymm (Nq_smul_le K hK c hc v)
  have h := Nq_smul_le K hK c⁻¹ (inv_pos.2 hc) (c • v)
  rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at h
  have := mul_le_mul_of_nonneg_left h hc.le
  rwa [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at this

lemma Nq_add (K : ℝ) (hK : KwH Y K) (u v : Vq Y) : Nq K (u + v) ≤ Nq K u + Nq K v := by
  have : Nq K (u + v) - Nq K u ≤ Nq K v := by
    apply le_Nq; intro lx' ly' h'
    have : Nq K (u + v) - cost K lx' ly' ≤ Nq K u := by
      apply le_Nq; intro lx ly h
      have := Nq_le K hK (u + v) (lx ++ lx') (ly ++ ly') (by
        rw [Fq_append]; intro f
        simp only [Submodule.coe_add, Pi.add_apply]; exact add_le_add (h f) (h' f))
      rw [cost_append] at this; linarith
    linarith
  linarith

end HB

section Form
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def psi (x y : Y) : (Y →L[ℝ] ℝ) → ℝ := fun f => f x * f y

lemma psi_mem (x y : Y) : psi x y ∈ Vq Y :=
  ⟨[(1/2:ℝ) • (x - y)], [(1/2:ℝ) • (x + y)], by
    funext f; simp only [psi, Fq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      map_smul, map_sub, map_add, smul_eq_mul]; ring⟩

noncomputable def psiV : Y →ₗ[ℝ] Y →ₗ[ℝ] Vq Y :=
  LinearMap.mk₂ ℝ (fun x y => ⟨psi x y, psi_mem x y⟩)
    (fun x x' y => by ext f; simp [psi]; ring)
    (fun c x y => by ext f; simp [psi]; ring)
    (fun x y y' => by ext f; simp [psi]; ring)
    (fun c x y => by ext f; simp [psi]; ring)

lemma exists_form (K : ℝ) (hK : KwH Y K) :
    ∃ β : Y →ₗ[ℝ] Y →ₗ[ℝ] ℝ, (∀ x y, β x y = β y x) ∧ (∀ x, ‖x‖ ^ 2 ≤ β x x) ∧
      (∀ x, β x x ≤ K * ‖x‖ ^ 2) := by
  have h0 : ∀ x : (⊥ : Submodule ℝ (Vq Y)),
      (0 : (⊥ : Submodule ℝ (Vq Y)) →ₗ[ℝ] ℝ) x ≤ Nq K (x : Vq Y) := by
    intro x
    have hx : (x : Vq Y) = 0 := (Submodule.mem_bot ℝ).1 x.2
    rw [hx, LinearMap.zero_apply]
    apply le_Nq; intro lx ly h
    have := lower K hK [] [] lx ly (by
      intro f; have := h f; simp only [Fq, List.map_nil, List.sum_nil, sub_zero] at this ⊢
      simpa using this)
    simpa [cost] using this
  obtain ⟨L, -, hL⟩ := exists_extension_of_le_sublinear
    (⟨⊥, 0⟩ : Vq Y →ₗ.[ℝ] ℝ) (Nq K) (fun c hc v => Nq_smul K hK c hc v) (Nq_add K hK) h0
  refine ⟨psiV.compr₂ L, ?_, ?_, ?_⟩
  · intro x y
    simp only [LinearMap.compr₂_apply]
    congr 1; ext f; simp [psiV, psi, mul_comm]
  · intro x
    simp only [LinearMap.compr₂_apply]
    have h1 := hL (-(psiV x x))
    have h2 := Nq_le K hK (-(psiV x x)) [x] [] (by
      intro f; simp [psiV, psi, Fq]; nlinarith)
    simp only [map_neg] at h1
    have : cost K [x] ([] : List Y) = -‖x‖ ^ 2 := by simp [cost]
    linarith
  · intro x
    simp only [LinearMap.compr₂_apply]
    have h1 := hL (psiV x x)
    have h2 := Nq_le K hK (psiV x x) [] [x] (by
      intro f; simp [psiV, psi, Fq]; nlinarith)
    have : cost K ([] : List Y) [x] = K * ‖x‖ ^ 2 := by simp [cost]
    linarith

end Form

section Hil
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

structure GF (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  β : Y →ₗ[ℝ] Y →ₗ[ℝ] ℝ
  K : ℝ
  symm : ∀ x y, β x y = β y x
  lo : ∀ x, ‖x‖ ^ 2 ≤ β x x
  hi : ∀ x, β x x ≤ K * ‖x‖ ^ 2

def Hs (_G : GF Y) : Type _ := Y

instance (G : GF Y) : AddCommGroup (Hs G) := inferInstanceAs (AddCommGroup Y)
instance (G : GF Y) : Module ℝ (Hs G) := inferInstanceAs (Module ℝ Y)

def toHs (G : GF Y) : Y ≃ₗ[ℝ] Hs G := LinearEquiv.refl ℝ Y

noncomputable def coreG (G : GF Y) : InnerProductSpace.Core ℝ (Hs G) where
  inner x y := G.β ((toHs G).symm x) ((toHs G).symm y)
  conj_inner_symm x y := by simp only [conj_trivial]; exact G.symm _ _
  re_inner_nonneg x := by
    simp only [RCLike.re_to_real]; exact le_trans (sq_nonneg _) (G.lo _)
  add_left x y z := by simp only [map_add, LinearMap.add_apply]
  smul_left x y r := by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, conj_trivial]
  definite x h := by
    have := G.lo ((toHs G).symm x)
    have h' : G.β ((toHs G).symm x) ((toHs G).symm x) = 0 := h
    rw [h'] at this
    have : ‖(toHs G).symm x‖ = 0 := by nlinarith [norm_nonneg ((toHs G).symm x)]
    have := norm_eq_zero.1 this
    simpa using congrArg (toHs G) this

noncomputable instance (G : GF Y) : NormedAddCommGroup (Hs G) := (coreG G).toNormedAddCommGroup
noncomputable instance (G : GF Y) : InnerProductSpace ℝ (Hs G) :=
  InnerProductSpace.ofCore (coreG G).toCore

lemma norm_toHs_sq (G : GF Y) (x : Y) : ‖toHs G x‖ ^ 2 = G.β x x := by
  rw [← real_inner_self_eq_norm_sq]; rfl

noncomputable def toHsL (G : GF Y) : Y ≃L[ℝ] Hs G :=
  (toHs G).toContinuousLinearEquivOfBounds (√G.K) 1
    (fun x => by
      have h := norm_toHs_sq G x
      have : ‖toHs G x‖ = √(G.β x x) := by rw [← h, Real.sqrt_sq (norm_nonneg _)]
      rw [this, ← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_mul' _ (sq_nonneg _)]
      exact Real.sqrt_le_sqrt (G.hi x))
    (fun z => by
      have h := norm_toHs_sq G ((toHs G).symm z)
      simp only [LinearEquiv.apply_symm_apply] at h
      have := G.lo ((toHs G).symm z)
      rw [← h] at this
      rw [one_mul]; exact pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.1 this)

end Hil

open OMA.S_mo_352069 in
lemma hilb {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (G : GF Y)
    (hinf : ¬ FiniteDimensional ℝ Y) (S : Y →L[ℝ] Xp2 4) (c : ℝ) (hc : 0 < c)
    (hS : ∀ y, c * ‖y‖ ≤ ‖S y‖) : Nonempty (Y ≃L[ℝ] lp (fun _ : ℕ => ℝ) 2) := by
  set E := toHsL G
  have hE : ∀ x, ‖x‖ ≤ ‖E x‖ := by
    intro x
    have h1 := norm_toHs_sq G x
    have h2 := G.lo x
    have : ‖x‖ ^ 2 ≤ ‖E x‖ ^ 2 := by rw [show E x = toHs G x from rfl, h1]; exact h2
    exact pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.1 this
  have : CompleteSpace (Hs G) := by
    have hanti : AntilipschitzWith 1 E :=
      E.toContinuousLinearMap.antilipschitz_of_bound (fun x => by simpa using hE x)
    have he : IsUniformEmbedding E.toEquiv :=
      hanti.isUniformEmbedding E.toContinuousLinearMap.uniformContinuous
    exact (completeSpace_congr he).1 inferInstance
  obtain ⟨w, b, hb⟩ := exists_hilbertBasis ℝ (Hs G)
  set Φ : Hs G →L[ℝ] Xp2 4 := S.comp E.symm.toContinuousLinearMap
  let r : (Σ n : ℕ, Fin (n + 1)) → Hs G := fun p =>
    (InnerProductSpace.toDual ℝ (Hs G)).symm ((coordF 4 p.1 p.2).comp Φ)
  have hr : ∀ p x, inner ℝ (r p) x = Φ x p.1 p.2 := by
    intro p x; simp only [r, InnerProductSpace.toDual_symm_apply]; rfl
  have hcount : Countable w := by
    have hsub : (Set.univ : Set w) ⊆ ⋃ p : (Σ n : ℕ, Fin (n + 1)),
        Function.support (fun i : w => ‖inner ℝ (b i) (r p)‖ ^ 2) := by
      intro i _
      have hbi : b i ≠ 0 := b.orthonormal.ne_zero i
      have hΦ : Φ (b i) ≠ 0 := by
        intro h0
        have := hS (E.symm (b i))
        rw [show S (E.symm (b i)) = Φ (b i) from rfl, h0, norm_zero] at this
        have h3 : ‖E.symm (b i)‖ = 0 := by
          nlinarith [norm_nonneg (E.symm (b i))]
        apply hbi
        have := norm_eq_zero.1 h3
        simpa using congrArg E this
      have : ∃ n k, Φ (b i) n k ≠ 0 := by
        by_contra hcon
        simp only [not_exists, not_not] at hcon
        apply hΦ
        apply lp.ext; funext n
        apply PiLp.ext; intro k
        simpa using hcon n k
      obtain ⟨n, k, hnk⟩ := this
      refine Set.mem_iUnion.2 ⟨⟨n, k⟩, ?_⟩
      simp only [Function.mem_support]
      rw [real_inner_comm, hr]
      simpa using hnk
    have hc : (⋃ p : (Σ n : ℕ, Fin (n + 1)),
        Function.support (fun i : w => ‖inner ℝ (b i) (r p)‖ ^ 2)).Countable :=
      Set.countable_iUnion (fun p => (b.orthonormal.inner_products_summable (x := r p)).countable_support)
    exact Set.countable_univ_iff.1 (hc.mono hsub)
  have hinfw : Infinite w := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have hfd : FiniteDimensional ℝ (Submodule.span ℝ (Set.range b)) :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_range b)
    have hcl := Submodule.closed_of_finiteDimensional (Submodule.span ℝ (Set.range b))
    have htop : Submodule.span ℝ (Set.range b) = ⊤ := by
      rw [← b.dense_span, hcl.submodule_topologicalClosure_eq]
    have : FiniteDimensional ℝ (Hs G) := by
      rw [htop] at hfd
      exact LinearEquiv.finiteDimensional Submodule.topEquiv
    exact hinf (LinearEquiv.finiteDimensional (toHs G).symm)
  obtain ⟨hden⟩ := nonempty_denumerable w
  let σ : w ≃ ℕ := Denumerable.eqv w
  have hv : Orthonormal ℝ (b ∘ σ.symm) := b.orthonormal.comp _ σ.symm.injective
  have hsp : ⊤ ≤ (Submodule.span ℝ (Set.range (b ∘ σ.symm))).topologicalClosure := by
    rw [σ.symm.surjective.range_comp, b.dense_span]
  let b' := HilbertBasis.mk hv hsp
  exact ⟨E.trans b'.repr.toContinuousLinearEquiv⟩

end OMA.K352069

theorem OMA.solution : type_of% @OMA.S_mo_352069.main := by
  intro Y _ _ _ hinf hemb
  obtain ⟨S, c, hc, hS⟩ := @hemb 4 OMA.K352069.fact4 (by norm_num)
  obtain ⟨T, d, hd, hT⟩ := @hemb 1 inferInstance (by norm_num)
  set K := 3 * √3 * ‖T‖ ^ 2 * ‖S‖ ^ 2 / (c ^ 2 * d ^ 2)
  have hK : OMA.K352069.KwH Y K := by
    intro lx ly hdom
    have := OMA.K352069.kwap S c hc hS T d hd hT (fun i : Fin lx.length => lx[i.1])
      (fun j : Fin ly.length => ly[j.1]) (fun f => by
        rw [Fin.sum_univ_fun_getElem lx (fun x => f x ^ 2),
          Fin.sum_univ_fun_getElem ly (fun x => f x ^ 2)]
        exact hdom f)
    rw [Fin.sum_univ_fun_getElem lx (fun x => ‖x‖ ^ 2),
      Fin.sum_univ_fun_getElem ly (fun x => ‖x‖ ^ 2)] at this
    have hcd : 0 < c ^ 2 * d ^ 2 := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ hcd]
    linarith
  obtain ⟨β, hsymm, hlo, hhi⟩ := OMA.K352069.exists_form K hK
  exact OMA.K352069.hilb ⟨β, K, hsymm, hlo, hhi⟩ hinf S c hc hS
