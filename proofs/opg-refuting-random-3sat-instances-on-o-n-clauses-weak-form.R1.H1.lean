import OMAReductions.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R1

open OMA.S_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form

namespace OMA.H1Proof

private lemma factorial_two_mul_ge (k : ℕ) : 2 ^ k * k.factorial ≤ (2 * k).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, pow_succ]
    have h1 : 2 * (k + 1) ≤ (2 * k + 2) * (2 * k + 1) := by nlinarith
    calc
      2 ^ k * 2 * ((k + 1) * k.factorial) = 2 * (k + 1) * (2 ^ k * k.factorial) := by ring
      _ ≤ (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := Nat.mul_le_mul h1 ih
      _ = (2 * k + 1 + 1) * ((2 * k + 1) * (2 * k).factorial) := by ring

private lemma centralBinom_le (r : ℕ) (hr : 1 ≤ r) :
    (Nat.choose (2 * r) r : ℝ) ≤ (1 / 2 : ℝ) * (4 : ℝ) ^ r := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ r hr ih =>
    have hnat : Nat.choose (2 * (r + 1)) (r + 1) ≤ 4 * Nat.choose (2 * r) r := by
      have h1 : Nat.choose (2 * (r + 1)) (r + 1) * (r + 1).factorial * (r + 1).factorial =
          (2 * (r + 1)).factorial := by
        have h := Nat.choose_mul_factorial_mul_factorial (show r + 1 ≤ 2 * (r + 1) by omega)
        rwa [show 2 * (r + 1) - (r + 1) = r + 1 by omega] at h
      have h2 : Nat.choose (2 * r) r * r.factorial * r.factorial = (2 * r).factorial := by
        have h := Nat.choose_mul_factorial_mul_factorial (show r ≤ 2 * r by omega)
        rwa [show 2 * r - r = r by omega] at h
      have h3 : (2 * (r + 1)).factorial = (2 * r + 2) * (2 * r + 1) * (2 * r).factorial := by
        rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
        ring
      have h4 : (r + 1).factorial * (r + 1).factorial =
          (r + 1) * (r + 1) * (r.factorial * r.factorial) := by
        rw [Nat.factorial_succ]; ring
      have h5 : Nat.choose (2 * (r + 1)) (r + 1) * ((r + 1) * (r + 1)) *
            (r.factorial * r.factorial) =
          (2 * r + 2) * (2 * r + 1) * Nat.choose (2 * r) r * (r.factorial * r.factorial) := by
        calc
          Nat.choose (2 * (r + 1)) (r + 1) * ((r + 1) * (r + 1)) * (r.factorial * r.factorial)
            = Nat.choose (2 * (r + 1)) (r + 1) * (r + 1).factorial * (r + 1).factorial := by
              rw [mul_assoc _ (r + 1).factorial, h4]; ring
          _ = (2 * (r + 1)).factorial := h1
          _ = (2 * r + 2) * (2 * r + 1) * (2 * r).factorial := h3
          _ = (2 * r + 2) * (2 * r + 1) * (Nat.choose (2 * r) r * r.factorial * r.factorial) := by
              rw [h2]
          _ = (2 * r + 2) * (2 * r + 1) * Nat.choose (2 * r) r * (r.factorial * r.factorial) := by
              ring
      have hfac_pos : 0 < r.factorial * r.factorial :=
        mul_pos (Nat.factorial_pos r) (Nat.factorial_pos r)
      have h6 : Nat.choose (2 * (r + 1)) (r + 1) * ((r + 1) * (r + 1)) =
          (2 * r + 2) * (2 * r + 1) * Nat.choose (2 * r) r :=
        Nat.eq_of_mul_eq_mul_right hfac_pos h5
      have h7 : (2 * r + 2) * (2 * r + 1) ≤ 4 * ((r + 1) * (r + 1)) := by nlinarith
      have h8 : Nat.choose (2 * (r + 1)) (r + 1) * ((r + 1) * (r + 1)) ≤
          4 * Nat.choose (2 * r) r * ((r + 1) * (r + 1)) := by
        calc
          Nat.choose (2 * (r + 1)) (r + 1) * ((r + 1) * (r + 1))
            = (2 * r + 2) * (2 * r + 1) * Nat.choose (2 * r) r := h6
          _ ≤ 4 * ((r + 1) * (r + 1)) * Nat.choose (2 * r) r := Nat.mul_le_mul_right _ h7
          _ = 4 * Nat.choose (2 * r) r * ((r + 1) * (r + 1)) := by ring
      exact Nat.le_of_mul_le_mul_right h8 (by positivity)
    have hr_real : (Nat.choose (2 * (r + 1)) (r + 1) : ℝ) ≤ 4 * (Nat.choose (2 * r) r : ℝ) := by
      exact_mod_cast hnat
    calc
      (Nat.choose (2 * (r + 1)) (r + 1) : ℝ) ≤ 4 * (Nat.choose (2 * r) r : ℝ) := hr_real
      _ ≤ 4 * ((1 / 2 : ℝ) * (4 : ℝ) ^ r) := by linarith
      _ = (1 / 2 : ℝ) * (4 : ℝ) ^ (r + 1) := by rw [pow_succ]; ring

private def radSum (n : ℕ) (x : Fin n → Bool) : ℝ :=
  ∑ i : Fin n, if x i then (1 : ℝ) else -1

private lemma add_pow_add_sub_pow (S : ℝ) (r : ℕ) :
    (S + 1) ^ (2 * r) + (S - 1) ^ (2 * r) =
      2 * ∑ j ∈ Finset.range (r + 1), (Nat.choose (2 * r) (2 * j) : ℝ) * S ^ (2 * j) := by
  have h1 : (S + 1) ^ (2 * r) =
      ∑ t ∈ Finset.range (2 * r + 1), S ^ t * 1 ^ (2 * r - t) * (Nat.choose (2 * r) t : ℝ) :=
    add_pow S 1 (2 * r)
  have h2 : (S - 1) ^ (2 * r) =
      ∑ t ∈ Finset.range (2 * r + 1), S ^ t * (-1 : ℝ) ^ (2 * r - t) * (Nat.choose (2 * r) t : ℝ) := by
    rw [sub_eq_add_neg]; exact add_pow S (-1) (2 * r)
  rw [h1, h2, ← Finset.sum_add_distrib]
  have hterm : ∀ t ∈ Finset.range (2 * r + 1),
      S ^ t * 1 ^ (2 * r - t) * (Nat.choose (2 * r) t : ℝ) +
        S ^ t * (-1 : ℝ) ^ (2 * r - t) * (Nat.choose (2 * r) t : ℝ) =
      if Even t then 2 * ((Nat.choose (2 * r) t : ℝ) * S ^ t) else 0 := by
    intro t ht
    rw [one_pow, mul_one]
    have hpow : (-1 : ℝ) ^ (2 * r - t) = (-1 : ℝ) ^ t := by
      have ht_le : t ≤ 2 * r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      rcases Nat.even_or_odd t with hev | hod
      · have hev2 : Even (2 * r - t) := (Nat.even_sub ht_le).mpr (iff_of_true ⟨r, by omega⟩ hev)
        rw [hev.neg_one_pow, hev2.neg_one_pow]
      · have hod2 : Odd (2 * r - t) := by
          obtain ⟨k, hk⟩ := hod
          have hk2 : 2 * k + 1 ≤ 2 * r := by omega
          exact ⟨r - k - 1, by omega⟩
        rw [hod.neg_one_pow, hod2.neg_one_pow]
    rw [hpow]
    rcases Nat.even_or_odd t with hev | hod
    · rw [if_pos hev, hev.neg_one_pow]; ring
    · rw [if_neg (Nat.not_even_iff_odd.mpr hod), hod.neg_one_pow]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.mul_sum]
  symm
  refine Finset.sum_nbij (fun j => 2 * j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, ⟨j, by omega⟩⟩
  · intro j₁ _ j₂ _ h; dsimp only at h; omega
  · intro t ht
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ht
    obtain ⟨j, rfl⟩ := ht.2
    exact ⟨j, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), two_mul j⟩
  · intro j _
    rfl

private lemma radSum_moment_le (n : ℕ) : ∀ r : ℕ,
    ∑ x : Fin n → Bool, radSum n x ^ (2 * r) ≤
      (2 : ℝ) ^ n * ((2 * r).factorial : ℝ) / ((2 : ℝ) ^ r * (r.factorial : ℝ)) * (n : ℝ) ^ r := by
  induction n with
  | zero =>
    intro r
    rcases r with _ | r
    · simp [radSum]
    · simp [radSum]
  | succ n ih =>
    intro r
    let e : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) :=
      { toFun := fun x => (x 0, Fin.tail x)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun x => by
          ext i
          refine Fin.cases rfl (fun j => rfl) i
        right_inv := fun ⟨_, _⟩ => Prod.ext rfl rfl }
    have hsplit : ∑ x : Fin (n + 1) → Bool, radSum (n + 1) x ^ (2 * r) =
        ∑ p : Bool × (Fin n → Bool), radSum (n + 1) (e.symm p) ^ (2 * r) := by
      exact Fintype.sum_equiv e _ (fun p => radSum (n + 1) (e.symm p) ^ (2 * r))
        (fun x => by simp)
    have hrad : ∀ (b : Bool) (x : Fin n → Bool),
        radSum (n + 1) (e.symm (b, x)) = radSum n x + if b then 1 else -1 := by
      intro b x
      unfold radSum
      rw [Fin.sum_univ_succ]
      have h0 : e.symm (b, x) 0 = b := rfl
      have hs : ∀ i : Fin n, e.symm (b, x) i.succ = x i := fun _ => rfl
      simp_rw [h0, hs]
      ring
    rw [hsplit, Fintype.sum_prod_type]
    have hbool : ∑ b : Bool, ∑ x : Fin n → Bool, radSum (n + 1) (e.symm (b, x)) ^ (2 * r) =
        ∑ x : Fin n → Bool, ((radSum n x + 1) ^ (2 * r) + (radSum n x - 1) ^ (2 * r)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      simp [hrad, sub_eq_add_neg, add_comm]
    rw [hbool]
    simp_rw [add_pow_add_sub_pow, ← Finset.mul_sum, Finset.sum_comm (s := Finset.univ)]
    have hbound_j : ∀ j ∈ Finset.range (r + 1),
        (Nat.choose (2 * r) (2 * j) : ℝ) * ∑ x : Fin n → Bool, radSum n x ^ (2 * j) ≤
          (2 : ℝ) ^ n * ((2 * r).factorial : ℝ) / ((2 : ℝ) ^ r * (r.factorial : ℝ)) *
            ((Nat.choose r j : ℝ) * (n : ℝ) ^ j) := by
      intro j hj
      have hj_le : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hih := ih j
      have hchoose_pos : (0 : ℝ) ≤ Nat.choose (2 * r) (2 * j) := Nat.cast_nonneg _
      have h1 := mul_le_mul_of_nonneg_left hih hchoose_pos
      have h2r : (Nat.choose (2 * r) (2 * j) : ℝ) * ((2 * j).factorial : ℝ) *
          ((2 * (r - j)).factorial : ℝ) = ((2 * r).factorial : ℝ) := by
        exact_mod_cast (by
          rw [show 2 * (r - j) = 2 * r - 2 * j by omega]
          exact Nat.choose_mul_factorial_mul_factorial (by omega))
      have hrj : (Nat.choose r j : ℝ) * (j.factorial : ℝ) * ((r - j).factorial : ℝ) =
          (r.factorial : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj_le
      have hfac2 : (2 : ℝ) ^ (r - j) * ((r - j).factorial : ℝ) ≤
          ((2 * (r - j)).factorial : ℝ) := by
        exact_mod_cast factorial_two_mul_ge (r - j)
      have hpos_den : 0 < (2 : ℝ) ^ r * (r.factorial : ℝ) * ((2 * (r - j)).factorial : ℝ) := by
        positivity
      have hcoeff : (Nat.choose (2 * r) (2 * j) : ℝ) * ((2 * j).factorial : ℝ) /
            ((2 : ℝ) ^ j * (j.factorial : ℝ)) ≤
          ((2 * r).factorial : ℝ) / ((2 : ℝ) ^ r * (r.factorial : ℝ)) * (Nat.choose r j : ℝ) := by
        have hlhs : (Nat.choose (2 * r) (2 * j) : ℝ) * ((2 * j).factorial : ℝ) /
              ((2 : ℝ) ^ j * (j.factorial : ℝ)) =
            ((2 * r).factorial : ℝ) / (((2 * (r - j)).factorial : ℝ) * (2 : ℝ) ^ j * (j.factorial : ℝ)) := by
          have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j * (j.factorial : ℝ) := by positivity
          have h2rj_pos : (0 : ℝ) < ((2 * (r - j)).factorial : ℝ) := by positivity
          field_simp
          linarith [h2r]
        have hrhs : ((2 * r).factorial : ℝ) / ((2 : ℝ) ^ r * (r.factorial : ℝ)) * (Nat.choose r j : ℝ) =
            ((2 * r).factorial : ℝ) / ((2 : ℝ) ^ (r - j) * ((r - j).factorial : ℝ) * (2 : ℝ) ^ j * (j.factorial : ℝ)) := by
          have hpowr : (2 : ℝ) ^ r = (2 : ℝ) ^ (r - j) * (2 : ℝ) ^ j := by
            rw [← pow_add, Nat.sub_add_cancel hj_le]
          rw [hpowr, ← hrj]
          have hpos_j : (0 : ℝ) < (j.factorial : ℝ) := by positivity
          have hpos_rj : (0 : ℝ) < ((r - j).factorial : ℝ) := by positivity
          have hpos_2rj : (0 : ℝ) < (2 : ℝ) ^ (r - j) := by positivity
          have hpos_2j : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
          have hch_ne : (Nat.choose r j : ℝ) ≠ 0 := by
            exact_mod_cast (Nat.choose_pos hj_le).ne'
          field_simp
        rw [hlhs, hrhs]
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        have hpos_mul : (0 : ℝ) ≤ (2 : ℝ) ^ j * (j.factorial : ℝ) := by positivity
        calc
          (2 : ℝ) ^ (r - j) * ((r - j).factorial : ℝ) * (2 : ℝ) ^ j * (j.factorial : ℝ)
            = (2 : ℝ) ^ (r - j) * ((r - j).factorial : ℝ) * ((2 : ℝ) ^ j * (j.factorial : ℝ)) := by ring
          _ ≤ ((2 * (r - j)).factorial : ℝ) * ((2 : ℝ) ^ j * (j.factorial : ℝ)) :=
              mul_le_mul_of_nonneg_right hfac2 hpos_mul
          _ = ((2 * (r - j)).factorial : ℝ) * (2 : ℝ) ^ j * (j.factorial : ℝ) := by ring
      calc
        (Nat.choose (2 * r) (2 * j) : ℝ) * ∑ x : Fin n → Bool, radSum n x ^ (2 * j)
          ≤ (Nat.choose (2 * r) (2 * j) : ℝ) *
              ((2 : ℝ) ^ n * ((2 * j).factorial : ℝ) / ((2 : ℝ) ^ j * (j.factorial : ℝ)) * (n : ℝ) ^ j) := h1
        _ = (2 : ℝ) ^ n * ((Nat.choose (2 * r) (2 * j) : ℝ) * ((2 * j).factorial : ℝ) /
              ((2 : ℝ) ^ j * (j.factorial : ℝ))) * (n : ℝ) ^ j := by ring
        _ ≤ (2 : ℝ) ^ n * (((2 * r).factorial : ℝ) / ((2 : ℝ) ^ r * (r.factorial : ℝ)) *
              (Nat.choose r j : ℝ)) * (n : ℝ) ^ j := by
            have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
            have hnj_nn : (0 : ℝ) ≤ (n : ℝ) ^ j := by positivity
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoeff hpow_nn) hnj_nn
        _ = (2 : ℝ) ^ n * ((2 * r).factorial : ℝ) / ((2 : ℝ) ^ r * (r.factorial : ℝ)) *
              ((Nat.choose r j : ℝ) * (n : ℝ) ^ j) := by ring
    simp_rw [← Finset.mul_sum]
    calc
      2 * ∑ j ∈ Finset.range (r + 1),
          (Nat.choose (2 * r) (2 * j) : ℝ) * ∑ x : Fin n → Bool, radSum n x ^ (2 * j)
        ≤ 2 * ∑ j ∈ Finset.range (r + 1),
            (2 : ℝ) ^ n * ((2 * r).factorial : ℝ) / ((2 : ℝ) ^ r * (r.factorial : ℝ)) *
              ((Nat.choose r j : ℝ) * (n : ℝ) ^ j) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j hj => hbound_j j hj)) (by norm_num)
      _ = (2 : ℝ) ^ (n + 1) * ((2 * r).factorial : ℝ) / ((2 : ℝ) ^ r * (r.factorial : ℝ)) *
            ∑ j ∈ Finset.range (r + 1), (n : ℝ) ^ j * 1 ^ (r - j) * (Nat.choose r j : ℝ) := by
          rw [← Finset.mul_sum, pow_succ]
          have : ∑ j ∈ Finset.range (r + 1), (Nat.choose r j : ℝ) * (n : ℝ) ^ j =
              ∑ j ∈ Finset.range (r + 1), (n : ℝ) ^ j * 1 ^ (r - j) * (Nat.choose r j : ℝ) := by
            refine Finset.sum_congr rfl (fun j _ => by rw [one_pow, mul_one, mul_comm])
          rw [this]; ring
      _ = (2 : ℝ) ^ (n + 1) * ((2 * r).factorial : ℝ) / ((2 : ℝ) ^ r * (r.factorial : ℝ)) *
            ((n : ℝ) + 1) ^ r := by rw [← add_pow (n : ℝ) 1 r]
      _ = (2 : ℝ) ^ (n + 1) * ((2 * r).factorial : ℝ) / ((2 : ℝ) ^ r * (r.factorial : ℝ)) *
            ((n + 1 : ℕ) : ℝ) ^ r := by push_cast; rfl

private lemma exp_radSum_bound (n : ℕ) (hn : 1 ≤ n) :
    ∑ x : Fin n → Bool, Real.exp ((7 / 24 : ℝ) * radSum n x ^ 2 / n) ≤
      (2 : ℝ) ^ n * (17 / 10 : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hexp : ∀ x : Fin n → Bool,
      Real.exp ((7 / 24 : ℝ) * radSum n x ^ 2 / n) =
        ∑' r : ℕ, ((7 / 24 : ℝ) * radSum n x ^ 2 / n) ^ r / (r.factorial : ℝ) := by
    intro x
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  simp_rw [hexp]
  rw [← Summable.tsum_finsetSum (fun x _ => Real.summable_pow_div_factorial _)]
  have hterm : ∀ r : ℕ,
      (∑ x : Fin n → Bool, ((7 / 24 : ℝ) * radSum n x ^ 2 / n) ^ r / (r.factorial : ℝ)) ≤
        (2 : ℝ) ^ n * ((Nat.choose (2 * r) r : ℝ) * (7 / 48 : ℝ) ^ r) := by
    intro r
    have hfactor : ∑ x : Fin n → Bool, ((7 / 24 : ℝ) * radSum n x ^ 2 / n) ^ r / (r.factorial : ℝ) =
        (7 / 24 / (n : ℝ)) ^ r / (r.factorial : ℝ) * ∑ x : Fin n → Bool, radSum n x ^ (2 * r) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [div_pow, mul_pow, div_pow, div_pow, ← pow_mul, mul_comm 2 r, pow_mul,
        show (7 / 24 : ℝ) ^ r = (7 : ℝ) ^ r * (24 : ℝ)⁻¹ ^ r by rw [div_eq_mul_inv, mul_pow],
        div_eq_mul_inv ((7 : ℝ) ^ r) ((24 : ℝ) ^ r), inv_pow]
      ring
    rw [hfactor]
    have hmom := radSum_moment_le n r
    have h1 : (7 / 24 / (n : ℝ)) ^ r / (r.factorial : ℝ) * ∑ x : Fin n → Bool, radSum n x ^ (2 * r) ≤
        (7 / 24 / (n : ℝ)) ^ r / (r.factorial : ℝ) *
          ((2 : ℝ) ^ n * ((2 * r).factorial : ℝ) / ((2 : ℝ) ^ r * (r.factorial : ℝ)) * (n : ℝ) ^ r) :=
      mul_le_mul_of_nonneg_left hmom (by positivity)
    have hchoose : ((2 * r).factorial : ℝ) / ((r.factorial : ℝ) * (r.factorial : ℝ)) =
        (Nat.choose (2 * r) r : ℝ) := by
      have hnat : Nat.choose (2 * r) r * r.factorial * r.factorial = (2 * r).factorial := by
        have h := Nat.choose_mul_factorial_mul_factorial (show r ≤ 2 * r by omega)
        rwa [show 2 * r - r = r by omega] at h
      have hr_pos : (0 : ℝ) < r.factorial := Nat.cast_pos.mpr (Nat.factorial_pos r)
      have hreal : (Nat.choose (2 * r) r : ℝ) * r.factorial * r.factorial = (2 * r).factorial := by
        exact_mod_cast hnat
      field_simp
      linarith
    calc
      (7 / 24 / (n : ℝ)) ^ r / (r.factorial : ℝ) * ∑ x : Fin n → Bool, radSum n x ^ (2 * r)
        ≤ (7 / 24 / (n : ℝ)) ^ r / (r.factorial : ℝ) *
            ((2 : ℝ) ^ n * ((2 * r).factorial : ℝ) / ((2 : ℝ) ^ r * (r.factorial : ℝ)) * (n : ℝ) ^ r) := h1
      _ = (2 : ℝ) ^ n * (((2 * r).factorial : ℝ) / ((r.factorial : ℝ) * (r.factorial : ℝ)) *
            ((7 / 24 : ℝ) / 2) ^ r) := by
          have h7 : ((7 / 24 : ℝ) / 2) ^ r = (7 : ℝ) ^ r / ((24 : ℝ) ^ r * (2 : ℝ) ^ r) := by
            rw [div_pow, div_pow]; ring
          rw [h7, div_pow, div_pow]
          have hnr : (0 : ℝ) < (n : ℝ) ^ r := pow_pos hn_pos r
          have hfr : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
          have h2r : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
          field_simp
      _ = (2 : ℝ) ^ n * ((Nat.choose (2 * r) r : ℝ) * (7 / 48 : ℝ) ^ r) := by
          rw [hchoose]; norm_num
  have hsum_major : Summable (fun r : ℕ => (1 / 2 : ℝ) * (7 / 12 : ℝ) ^ r) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hsum_geom : Summable (fun r : ℕ => (7 / 12 : ℝ) ^ r) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsum_bin : Summable (fun r : ℕ => (Nat.choose (2 * r) r : ℝ) * (7 / 48 : ℝ) ^ r) := by
    refine Summable.of_nonneg_of_le (fun r => by positivity) (fun r => ?_) hsum_geom
    rcases r with _ | r
    · norm_num
    · have hc := centralBinom_le (r + 1) (by omega)
      calc
        (Nat.choose (2 * (r + 1)) (r + 1) : ℝ) * (7 / 48 : ℝ) ^ (r + 1)
          ≤ ((1 / 2 : ℝ) * (4 : ℝ) ^ (r + 1)) * (7 / 48 : ℝ) ^ (r + 1) :=
            mul_le_mul_of_nonneg_right hc (by positivity)
        _ = (1 / 2 : ℝ) * (7 / 12 : ℝ) ^ (r + 1) := by
            rw [mul_assoc, ← mul_pow]; norm_num
        _ ≤ (7 / 12 : ℝ) ^ (r + 1) := by linarith [show (0 : ℝ) ≤ (7 / 12 : ℝ) ^ (r + 1) by positivity]
  have hsum_lhs : Summable (fun r : ℕ =>
      ∑ x : Fin n → Bool, ((7 / 24 : ℝ) * radSum n x ^ 2 / n) ^ r / (r.factorial : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun r => Finset.sum_nonneg (fun x _ => by positivity))
      hterm (hsum_bin.mul_left _)
  have htsum_le := Summable.tsum_le_tsum hterm hsum_lhs (hsum_bin.mul_left _)
  rw [tsum_mul_left] at htsum_le
  have hbin_bound : ∑' r : ℕ, (Nat.choose (2 * r) r : ℝ) * (7 / 48 : ℝ) ^ r ≤ 17 / 10 := by
    rw [hsum_bin.tsum_eq_zero_add]
    have hshift : Summable (fun r : ℕ => (Nat.choose (2 * (r + 1)) (r + 1) : ℝ) * (7 / 48 : ℝ) ^ (r + 1)) :=
      (summable_nat_add_iff 1).mpr hsum_bin
    have hgeom_shift : Summable (fun r : ℕ => (1 / 2 : ℝ) * (7 / 12 : ℝ) ^ (r + 1)) :=
      (summable_nat_add_iff 1).mpr hsum_major
    have hle_shift : ∑' r : ℕ, (Nat.choose (2 * (r + 1)) (r + 1) : ℝ) * (7 / 48 : ℝ) ^ (r + 1) ≤
        ∑' r : ℕ, (1 / 2 : ℝ) * (7 / 12 : ℝ) ^ (r + 1) := by
      refine Summable.tsum_le_tsum (fun r => ?_) hshift hgeom_shift
      have hc := centralBinom_le (r + 1) (by omega)
      calc
        (Nat.choose (2 * (r + 1)) (r + 1) : ℝ) * (7 / 48 : ℝ) ^ (r + 1)
          ≤ ((1 / 2 : ℝ) * (4 : ℝ) ^ (r + 1)) * (7 / 48 : ℝ) ^ (r + 1) :=
            mul_le_mul_of_nonneg_right hc (by positivity)
        _ = (1 / 2 : ℝ) * (7 / 12 : ℝ) ^ (r + 1) := by
            rw [mul_assoc, ← mul_pow]; norm_num
    have hgeom_val : ∑' r : ℕ, (1 / 2 : ℝ) * (7 / 12 : ℝ) ^ (r + 1) = 7 / 10 := by
      have hpow : (fun r : ℕ => (1 / 2 : ℝ) * (7 / 12 : ℝ) ^ (r + 1)) =
          (fun r : ℕ => ((1 / 2 : ℝ) * (7 / 12 : ℝ)) * (7 / 12 : ℝ) ^ r) := by
        ext r; rw [pow_succ]; ring
      rw [hpow, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    simp only [mul_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one]
    linarith
  exact le_trans htsum_le (mul_le_mul_of_nonneg_left hbin_bound (by positivity))

private def IsNAE {n : ℕ} (c : Fin 3 → Fin n × Bool) (a : Fin n → Bool) : Prop :=
  (∃ k : Fin 3, a (c k).1 = (c k).2) ∧ (∃ k : Fin 3, a (c k).1 ≠ (c k).2)

private instance {n : ℕ} (c : Fin 3 → Fin n × Bool) (a : Fin n → Bool) :
    Decidable (IsNAE c a) :=
  inferInstanceAs (Decidable ((∃ k : Fin 3, a (c k).1 = (c k).2) ∧
    (∃ k : Fin 3, a (c k).1 ≠ (c k).2)))

private lemma card_filter_forall {m : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (P : α → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun f : Fin m → α => ∀ j, P (f j))).card =
      (Finset.univ.filter P).card ^ m := by
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  have e : {f : Fin m → α // f ∈ Finset.univ.filter (fun f : Fin m → α => ∀ j, P (f j))} ≃
      (Fin m → {a : α // a ∈ Finset.univ.filter P}) :=
    { toFun := fun ⟨f, hf⟩ j => ⟨f j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hf).2 j⟩⟩
      invFun := fun g => ⟨fun j => (g j).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun j => (Finset.mem_filter.mp (g j).2).2⟩⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]

private lemma card_isNAE_one {n : ℕ} (a : Fin n → Bool) :
    (Finset.univ.filter (fun c : Fin 3 → Fin n × Bool => IsNAE c a)).card = 6 * n ^ 3 := by
  let e : (Fin 3 → Fin n × Bool) ≃ (Fin 3 → Fin n) × (Fin 3 → Bool) :=
    { toFun := fun c => (fun k => (c k).1, fun k => decide (a (c k).1 = (c k).2))
      invFun := fun ⟨v, b⟩ k => (v k, if b k then a (v k) else !(a (v k)))
      left_inv := fun c => by
        ext k
        · rfl
        · dsimp
          by_cases h : a (c k).1 = (c k).2
          · simp [h]
          · have hdec : decide (a (c k).1 = (c k).2) = false := decide_eq_false h
            simp only [hdec]
            dsimp
            exact (Bool.eq_not.mpr (Ne.symm h)).symm
      right_inv := fun ⟨v, b⟩ => by
        ext k
        · rfl
        · cases h : b k <;> simp [h] }
  have hpred : ∀ c : Fin 3 → Fin n × Bool,
      IsNAE c a ↔ ((∃ k, (e c).2 k = true) ∧ (∃ k, (e c).2 k = false)) := by
    intro c
    simp [IsNAE, e]
  have hcard : (Finset.univ.filter (fun c : Fin 3 → Fin n × Bool => IsNAE c a)).card =
      (Finset.univ.filter (fun p : (Fin 3 → Fin n) × (Fin 3 → Bool) =>
        (∃ k, p.2 k = true) ∧ (∃ k, p.2 k = false))).card := by
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    refine Fintype.card_congr (Equiv.subtypeEquiv e fun c => ?_)
    simp [hpred]
  rw [hcard]
  have hprod : (Finset.univ.filter (fun p : (Fin 3 → Fin n) × (Fin 3 → Bool) =>
        (∃ k, p.2 k = true) ∧ (∃ k, p.2 k = false))) =
      Finset.univ ×ˢ (Finset.univ.filter (fun b : Fin 3 → Bool =>
        (∃ k, b k = true) ∧ (∃ k, b k = false))) := by
    ext ⟨v, b⟩
    simp
  rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin]
  have h6 : (Finset.univ.filter (fun b : Fin 3 → Bool =>
      (∃ k, b k = true) ∧ (∃ k, b k = false))).card = 6 := by decide
  rw [h6, mul_comm]

private lemma card_isNAE_two {n : ℕ} (a b : Fin n → Bool) :
    let k := (Finset.univ.filter (fun v : Fin n => a v = b v)).card
    (Finset.univ.filter (fun c : Fin 3 → Fin n × Bool => IsNAE c a ∧ IsNAE c b)).card =
      4 * n ^ 3 + 2 * k ^ 3 + 2 * (n - k) ^ 3 := by
  intro k
  let S := (Finset.univ : Finset (Fin 3 → Fin n × Bool))
  let AT := S.filter (fun c => ∀ j, a (c j).1 = (c j).2)
  let AF := S.filter (fun c => ∀ j, a (c j).1 ≠ (c j).2)
  let BT := S.filter (fun c => ∀ j, b (c j).1 = (c j).2)
  let BF := S.filter (fun c => ∀ j, b (c j).1 ≠ (c j).2)
  have hS : S.card = 8 * n ^ 3 := by
    simp [S, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    ring
  have hcomp : S.filter (fun c => IsNAE c a ∧ IsNAE c b) = S \ ((AT ∪ AF) ∪ (BT ∪ BF)) := by
    rw [Finset.ext_iff]
    intro c
    simp only [S, AT, AF, BT, BF, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union,
      Finset.mem_univ, true_and]
    dsimp only [IsNAE]
    constructor
    · rintro ⟨⟨⟨k1, hk1⟩, ⟨k2, hk2⟩⟩, ⟨⟨k3, hk3⟩, ⟨k4, hk4⟩⟩⟩
      rintro ((h | h) | (h | h))
      · exact hk2 (h k2)
      · exact h k1 hk1
      · exact hk4 (h k4)
      · exact h k3 hk3
    · intro h
      have hna1 : ¬ ∀ j, a (c j).1 = (c j).2 := fun hh => h (Or.inl (Or.inl hh))
      have hna2 : ¬ ∀ j, a (c j).1 ≠ (c j).2 := fun hh => h (Or.inl (Or.inr hh))
      have hnb1 : ¬ ∀ j, b (c j).1 = (c j).2 := fun hh => h (Or.inr (Or.inl hh))
      have hnb2 : ¬ ∀ j, b (c j).1 ≠ (c j).2 := fun hh => h (Or.inr (Or.inr hh))
      push Not at hna1 hna2 hnb1 hnb2
      exact ⟨⟨hna2, hna1⟩, ⟨hnb2, hnb1⟩⟩
  have hAT : AT.card = n ^ 3 := by
    have := card_filter_forall (m := 3) (fun l : Fin n × Bool => a l.1 = l.2)
    have hl : (Finset.univ.filter (fun l : Fin n × Bool => a l.1 = l.2)).card = n := by
      rw [← Fintype.card_coe]
      have e : {l : Fin n × Bool // l ∈ Finset.univ.filter (fun l : Fin n × Bool => a l.1 = l.2)} ≃
          Fin n :=
        { toFun := fun ⟨l, _⟩ => l.1
          invFun := fun v => ⟨(v, a v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
          left_inv := fun ⟨⟨v, s⟩, h⟩ => by
            have := (Finset.mem_filter.mp h).2; ext <;> simp [this]
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr e, Fintype.card_fin]
    simpa [AT, S, hl] using this
  have hAF : AF.card = n ^ 3 := by
    have := card_filter_forall (m := 3) (fun l : Fin n × Bool => a l.1 ≠ l.2)
    have hl : (Finset.univ.filter (fun l : Fin n × Bool => a l.1 ≠ l.2)).card = n := by
      rw [← Fintype.card_coe]
      have e : {l : Fin n × Bool // l ∈ Finset.univ.filter (fun l : Fin n × Bool => a l.1 ≠ l.2)} ≃
          Fin n :=
        { toFun := fun ⟨l, _⟩ => l.1
          invFun := fun v => ⟨(v, !a v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
          left_inv := fun ⟨⟨v, s⟩, h⟩ => by
            have hv : a v ≠ s := (Finset.mem_filter.mp h).2
            ext
            · rfl
            · dsimp; cases ha : a v <;> cases hs : s <;> simp [ha, hs] at hv ⊢
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr e, Fintype.card_fin]
    simpa [AF, S, hl] using this
  have hBT : BT.card = n ^ 3 := by
    have := card_filter_forall (m := 3) (fun l : Fin n × Bool => b l.1 = l.2)
    have hl : (Finset.univ.filter (fun l : Fin n × Bool => b l.1 = l.2)).card = n := by
      rw [← Fintype.card_coe]
      have e : {l : Fin n × Bool // l ∈ Finset.univ.filter (fun l : Fin n × Bool => b l.1 = l.2)} ≃
          Fin n :=
        { toFun := fun ⟨l, _⟩ => l.1
          invFun := fun v => ⟨(v, b v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
          left_inv := fun ⟨⟨v, s⟩, h⟩ => by
            have := (Finset.mem_filter.mp h).2; ext <;> simp [this]
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr e, Fintype.card_fin]
    simpa [BT, S, hl] using this
  have hBF : BF.card = n ^ 3 := by
    have := card_filter_forall (m := 3) (fun l : Fin n × Bool => b l.1 ≠ l.2)
    have hl : (Finset.univ.filter (fun l : Fin n × Bool => b l.1 ≠ l.2)).card = n := by
      rw [← Fintype.card_coe]
      have e : {l : Fin n × Bool // l ∈ Finset.univ.filter (fun l : Fin n × Bool => b l.1 ≠ l.2)} ≃
          Fin n :=
        { toFun := fun ⟨l, _⟩ => l.1
          invFun := fun v => ⟨(v, !b v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
          left_inv := fun ⟨⟨v, s⟩, h⟩ => by
            have hv : b v ≠ s := (Finset.mem_filter.mp h).2
            ext
            · rfl
            · dsimp; cases hb : b v <;> cases hs : s <;> simp [hb, hs] at hv ⊢
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr e, Fintype.card_fin]
    simpa [BF, S, hl] using this
  have hdisjA : Disjoint AT AF := by
    rw [Finset.disjoint_left]
    intro c h1 h2
    exact (Finset.mem_filter.mp h2).2 0 ((Finset.mem_filter.mp h1).2 0)
  have hdisjB : Disjoint BT BF := by
    rw [Finset.disjoint_left]
    intro c h1 h2
    exact (Finset.mem_filter.mp h2).2 0 ((Finset.mem_filter.mp h1).2 0)
  have hATBT : (AT ∩ BT).card = k ^ 3 := by
    have heq : AT ∩ BT = S.filter (fun c => ∀ j, a (c j).1 = (c j).2 ∧ b (c j).1 = (c j).2) := by
      ext c; simp only [AT, BT, S, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨h1, h2⟩ j => ⟨h1 j, h2 j⟩, fun h => ⟨fun j => (h j).1, fun j => (h j).2⟩⟩
    dsimp only [S] at heq
    rw [heq, card_filter_forall (P := fun l : Fin n × Bool => a l.1 = l.2 ∧ b l.1 = l.2)]
    congr 1
    dsimp only [k]
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun ⟨l, hl⟩ => ⟨l.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := (Finset.mem_filter.mp hl).2; exact this.1.trans this.2.symm⟩⟩
        invFun := fun ⟨v, hv⟩ => ⟨(v, a v), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨rfl, (Finset.mem_filter.mp hv).2.symm⟩⟩⟩
        left_inv := fun ⟨⟨v, s⟩, hl⟩ => by
          have := (Finset.mem_filter.mp hl).2.1; ext <;> simp [this]
        right_inv := fun ⟨_, _⟩ => rfl }
  have hAFBF : (AF ∩ BF).card = k ^ 3 := by
    have heq : AF ∩ BF = S.filter (fun c => ∀ j, a (c j).1 ≠ (c j).2 ∧ b (c j).1 ≠ (c j).2) := by
      ext c; simp only [AF, BF, S, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨h1, h2⟩ j => ⟨h1 j, h2 j⟩, fun h => ⟨fun j => (h j).1, fun j => (h j).2⟩⟩
    dsimp only [S] at heq
    rw [heq, card_filter_forall (P := fun l : Fin n × Bool => a l.1 ≠ l.2 ∧ b l.1 ≠ l.2)]
    congr 1
    dsimp only [k]
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun ⟨l, hl⟩ => ⟨l.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := (Finset.mem_filter.mp hl).2
          cases ha : a l.1 <;> cases hb : b l.1 <;> cases hs : l.2 <;> simp_all⟩⟩
        invFun := fun ⟨v, hv⟩ => ⟨(v, !a v), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨by simp, by rw [(Finset.mem_filter.mp hv).2]; simp⟩⟩⟩
        left_inv := fun ⟨⟨v, s⟩, hl⟩ => by
          have hv : a v ≠ s := (Finset.mem_filter.mp hl).2.1
          ext
          · rfl
          · dsimp; cases ha : a v <;> cases hs : s <;> simp [ha, hs] at hv ⊢
        right_inv := fun ⟨_, _⟩ => rfl }
  have hnk : (Finset.univ.filter (fun v : Fin n => a v ≠ b v)).card = n - k := by
    have := Finset.card_filter_add_card_filter_not (fun v : Fin n => a v = b v) (s := Finset.univ)
    simp only [Finset.card_univ, Fintype.card_fin] at this
    change k + (Finset.univ.filter (fun v : Fin n => a v ≠ b v)).card = n at this
    omega
  have hATBF : (AT ∩ BF).card = (n - k) ^ 3 := by
    have heq : AT ∩ BF = S.filter (fun c => ∀ j, a (c j).1 = (c j).2 ∧ b (c j).1 ≠ (c j).2) := by
      ext c; simp only [AT, BF, S, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨h1, h2⟩ j => ⟨h1 j, h2 j⟩, fun h => ⟨fun j => (h j).1, fun j => (h j).2⟩⟩
    dsimp only [S] at heq
    rw [heq, card_filter_forall (P := fun l : Fin n × Bool => a l.1 = l.2 ∧ b l.1 ≠ l.2), ← hnk]
    congr 1
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun ⟨l, hl⟩ => ⟨l.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := (Finset.mem_filter.mp hl).2
          intro h; exact this.2 (h ▸ this.1)⟩⟩
        invFun := fun ⟨v, hv⟩ => ⟨(v, a v), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨rfl, fun h => (Finset.mem_filter.mp hv).2 h.symm⟩⟩⟩
        left_inv := fun ⟨⟨v, s⟩, hl⟩ => by
          have := (Finset.mem_filter.mp hl).2.1; ext <;> simp [this]
        right_inv := fun ⟨_, _⟩ => rfl }
  have hAFBT : (AF ∩ BT).card = (n - k) ^ 3 := by
    have heq : AF ∩ BT = S.filter (fun c => ∀ j, a (c j).1 ≠ (c j).2 ∧ b (c j).1 = (c j).2) := by
      ext c; simp only [AF, BT, S, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨h1, h2⟩ j => ⟨h1 j, h2 j⟩, fun h => ⟨fun j => (h j).1, fun j => (h j).2⟩⟩
    dsimp only [S] at heq
    rw [heq, card_filter_forall (P := fun l : Fin n × Bool => a l.1 ≠ l.2 ∧ b l.1 = l.2), ← hnk]
    congr 1
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun ⟨l, hl⟩ => ⟨l.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := (Finset.mem_filter.mp hl).2
          intro h; exact this.1 (h ▸ this.2)⟩⟩
        invFun := fun ⟨v, hv⟩ => ⟨(v, b v), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨fun h => (Finset.mem_filter.mp hv).2 h, rfl⟩⟩⟩
        left_inv := fun ⟨⟨v, s⟩, hl⟩ => by
          have := (Finset.mem_filter.mp hl).2.2; ext <;> simp [this]
        right_inv := fun ⟨_, _⟩ => rfl }
  have hinter : ((AT ∪ AF) ∩ (BT ∪ BF)).card = 2 * k ^ 3 + 2 * (n - k) ^ 3 := by
    have hdist : (AT ∪ AF) ∩ (BT ∪ BF) = (AT ∩ BT) ∪ (AT ∩ BF) ∪ (AF ∩ BT) ∪ (AF ∩ BF) := by
      ext x; simp only [Finset.mem_inter, Finset.mem_union]; tauto
    rw [hdist]
    have d1 : Disjoint (AT ∩ BT) (AT ∩ BF) :=
      Finset.disjoint_of_subset_right Finset.inter_subset_right
        (Finset.disjoint_of_subset_left Finset.inter_subset_right hdisjB)
    have d2 : Disjoint ((AT ∩ BT) ∪ (AT ∩ BF)) (AF ∩ BT) := by
      rw [Finset.disjoint_union_left]
      exact ⟨Finset.disjoint_of_subset_left Finset.inter_subset_left
        (Finset.disjoint_of_subset_right Finset.inter_subset_left hdisjA),
        Finset.disjoint_of_subset_left Finset.inter_subset_left
          (Finset.disjoint_of_subset_right Finset.inter_subset_left hdisjA)⟩
    have d3 : Disjoint ((AT ∩ BT) ∪ (AT ∩ BF) ∪ (AF ∩ BT)) (AF ∩ BF) := by
      rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · exact Finset.disjoint_of_subset_left Finset.inter_subset_left
          (Finset.disjoint_of_subset_right Finset.inter_subset_left hdisjA)
      · exact Finset.disjoint_of_subset_left Finset.inter_subset_left
          (Finset.disjoint_of_subset_right Finset.inter_subset_left hdisjA)
      · exact Finset.disjoint_of_subset_left Finset.inter_subset_right
          (Finset.disjoint_of_subset_right Finset.inter_subset_right hdisjB)
    rw [Finset.card_union_of_disjoint d3, Finset.card_union_of_disjoint d2,
      Finset.card_union_of_disjoint d1, hATBT, hATBF, hAFBT, hAFBF]
    ring
  have hunion : ((AT ∪ AF) ∪ (BT ∪ BF)).card = 4 * n ^ 3 - (2 * k ^ 3 + 2 * (n - k) ^ 3) := by
    have hcard_u := Finset.card_union_add_card_inter (AT ∪ AF) (BT ∪ BF)
    rw [Finset.card_union_of_disjoint hdisjA, Finset.card_union_of_disjoint hdisjB,
      hAT, hAF, hBT, hBF, hinter] at hcard_u
    omega
  have hsub : (AT ∪ AF) ∪ (BT ∪ BF) ⊆ S := Finset.subset_univ _
  rw [hcomp, Finset.card_sdiff_of_subset hsub, hS, hunion]
  have hle_sum : 2 * k ^ 3 + 2 * (n - k) ^ 3 ≤ 4 * n ^ 3 := by
    have hk_le : k ≤ n := by
      calc k ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
        _ = n := Fintype.card_fin n
    have h1 : k ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hk_le 3
    have h2 : (n - k) ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left (Nat.sub_le n k) 3
    omega
  omega

private lemma nae_sat_majority (n m : ℕ) (hn : 1 ≤ n) (hm : (m : ℝ) ≤ (7 / 8 : ℝ) * n) :
    ((1 / 2 : ℝ) * (Fintype.card (Fin m → Fin 3 → Fin n × Bool) : ℝ)) <
      ((Finset.univ.filter (fun I : Fin m → Fin 3 → Fin n × Bool =>
        ∃ a : Fin n → Bool, numSat I a = m)).card : ℝ) := by
  let Inst := Fin m → Fin 3 → Fin n × Bool
  let Z : Inst → ℕ := fun I => (Finset.univ.filter (fun a : Fin n → Bool => ∀ j, IsNAE (I j) a)).card
  let S : Finset Inst := Finset.univ.filter (fun I => 0 < Z I)
  have hS_sub : S ⊆ Finset.univ.filter (fun I : Inst => ∃ a : Fin n → Bool, numSat I a = m) := by
    intro I hI
    rw [Finset.mem_filter] at hI ⊢
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hI.2
    refine ⟨Finset.mem_univ _, a, ?_⟩
    have ha' := (Finset.mem_filter.mp ha).2
    unfold numSat
    have hfilt : (Finset.univ.filter (fun j : Fin m => ∃ k : Fin 3, a (I j k).1 = (I j k).2)) =
        Finset.univ := by
      rw [Finset.filter_eq_self]
      intro j _
      exact (ha' j).1
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
  have hsum1 : ∑ I : Inst, (Z I : ℝ) = (2 : ℝ) ^ n * (6 * (n : ℝ) ^ 3) ^ m := by
    have hnat : ∑ I : Inst, Z I = ∑ a : Fin n → Bool,
        (Finset.univ.filter (fun I : Inst => ∀ j, IsNAE (I j) a)).card := by
      simp_rw [Z, Finset.card_filter]
      rw [Finset.sum_comm]
    have hterm : ∀ a : Fin n → Bool,
        (Finset.univ.filter (fun I : Inst => ∀ j, IsNAE (I j) a)).card = (6 * n ^ 3) ^ m := by
      intro a
      rw [card_filter_forall (P := fun c : Fin 3 → Fin n × Bool => IsNAE c a), card_isNAE_one]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, smul_eq_mul] at hnat
    have hnat_real : ∑ I : Inst, (Z I : ℝ) = ((2 ^ n * (6 * n ^ 3) ^ m : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [hnat_real]
    push_cast; rfl
  have hsum2 : ∑ I : Inst, (Z I : ℝ) ^ 2 = (2 : ℝ) ^ n * ∑ x : Fin n → Bool,
      (4 * (n : ℝ) ^ 3 + 2 * ((Finset.univ.filter (fun i : Fin n => x i = true)).card : ℝ) ^ 3 +
        2 * ((n - (Finset.univ.filter (fun i : Fin n => x i = true)).card : ℕ) : ℝ) ^ 3) ^ m := by
    have hnat : ∑ I : Inst, Z I ^ 2 = ∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
        (Finset.univ.filter (fun c : Fin 3 → Fin n × Bool => IsNAE c a ∧ IsNAE c b)).card ^ m := by
      have hsq : ∀ I : Inst, Z I ^ 2 = (Finset.univ.filter (fun p : (Fin n → Bool) × (Fin n → Bool) =>
          ∀ j, IsNAE (I j) p.1 ∧ IsNAE (I j) p.2)).card := by
        intro I
        dsimp only [Z]
        rw [sq, ← Finset.card_product]
        congr 1
        ext ⟨a, b⟩
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨h1, h2⟩ j => ⟨h1 j, h2 j⟩, fun h => ⟨fun j => (h j).1, fun j => (h j).2⟩⟩
      simp_rw [hsq, Finset.card_filter]
      rw [Finset.sum_comm]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
      dsimp only
      rw [← Finset.card_filter,
        card_filter_forall (P := fun c : Fin 3 → Fin n × Bool => IsNAE c a ∧ IsNAE c b),
        Finset.card_filter]
    have hnat_real : ∑ I : Inst, (Z I : ℝ) ^ 2 = ∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
        ((Finset.univ.filter (fun c : Fin 3 → Fin n × Bool => IsNAE c a ∧ IsNAE c b)).card : ℝ) ^ m := by
      exact_mod_cast hnat
    rw [hnat_real]
    have hinner : ∀ a : Fin n → Bool,
        (∑ b : Fin n → Bool,
          ((Finset.univ.filter (fun c : Fin 3 → Fin n × Bool => IsNAE c a ∧ IsNAE c b)).card : ℝ) ^ m) =
        ∑ x : Fin n → Bool,
          (4 * (n : ℝ) ^ 3 + 2 * ((Finset.univ.filter (fun i : Fin n => x i = true)).card : ℝ) ^ 3 +
            2 * ((n - (Finset.univ.filter (fun i : Fin n => x i = true)).card : ℕ) : ℝ) ^ 3) ^ m := by
      intro a
      let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
        { toFun := fun b i => decide (a i = b i)
          invFun := fun x i => if x i then a i else !a i
          left_inv := fun b => by
            ext i; cases ha : a i <;> cases hb : b i <;> simp [ha, hb]
          right_inv := fun x => by
            ext i; cases h : x i <;> simp [h] }
      refine Fintype.sum_equiv e _ _ (fun b => ?_)
      rw [card_isNAE_two]
      have hk : (Finset.univ.filter (fun v : Fin n => a v = b v)).card =
          (Finset.univ.filter (fun i : Fin n => e b i = true)).card := by
        congr 1; ext i; simp [e]
      rw [hk]
      push_cast; rfl
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul]
    push_cast; rfl
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcard_inst : (Fintype.card Inst : ℝ) = (8 * (n : ℝ) ^ 3) ^ m := by
    simp [Inst, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    ring
  have hratio : (∑ I : Inst, (Z I : ℝ) ^ 2) * (Fintype.card Inst : ℝ) ≤
      (4 : ℝ) ^ n * (36 * (n : ℝ) ^ 6) ^ m * (17 / 10 : ℝ) := by
    rw [hsum2, hcard_inst]
    have hmul_sum :
        ((2 : ℝ) ^ n * ∑ x : Fin n → Bool,
          (4 * (n : ℝ) ^ 3 + 2 * ((Finset.univ.filter (fun i : Fin n => x i = true)).card : ℝ) ^ 3 +
            2 * ((n - (Finset.univ.filter (fun i : Fin n => x i = true)).card : ℕ) : ℝ) ^ 3) ^ m) *
          (8 * (n : ℝ) ^ 3) ^ m =
        (2 : ℝ) ^ n * ∑ x : Fin n → Bool,
          ((4 * (n : ℝ) ^ 3 + 2 * ((Finset.univ.filter (fun i : Fin n => x i = true)).card : ℝ) ^ 3 +
            2 * ((n - (Finset.univ.filter (fun i : Fin n => x i = true)).card : ℕ) : ℝ) ^ 3) *
            (8 * (n : ℝ) ^ 3)) ^ m := by
      rw [mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl (fun x _ => by rw [← mul_pow])
    rw [hmul_sum]
    have hterm_le : ∀ x : Fin n → Bool,
        ((4 * (n : ℝ) ^ 3 + 2 * ((Finset.univ.filter (fun i : Fin n => x i = true)).card : ℝ) ^ 3 +
          2 * ((n - (Finset.univ.filter (fun i : Fin n => x i = true)).card : ℕ) : ℝ) ^ 3) *
          (8 * (n : ℝ) ^ 3)) ^ m ≤
        (36 * (n : ℝ) ^ 6) ^ m * Real.exp ((7 / 24 : ℝ) * radSum n x ^ 2 / n) := by
      intro x
      let k := (Finset.univ.filter (fun i : Fin n => x i = true)).card
      have hk_le : k ≤ n := by
        calc k ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
          _ = n := Fintype.card_fin n
      have hnk_cast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hk_le
      have hrad_k : radSum n x = 2 * (k : ℝ) - (n : ℝ) := by
        unfold radSum
        have hsum_split := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
          (fun i => x i = true) (fun i => if x i then (1 : ℝ) else -1)
        have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => x i = true),
            (if x i then (1 : ℝ) else -1) = (k : ℝ) := by
          have : ∑ i ∈ Finset.univ.filter (fun i : Fin n => x i = true),
              (if x i then (1 : ℝ) else -1) =
              ∑ _i ∈ Finset.univ.filter (fun i : Fin n => x i = true), (1 : ℝ) :=
            Finset.sum_congr rfl (fun i hi => by simp [(Finset.mem_filter.mp hi).2])
          rw [this, Finset.sum_const, nsmul_eq_mul, mul_one]
        have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ x i = true),
            (if x i then (1 : ℝ) else -1) = -((n - k : ℕ) : ℝ) := by
          have hcard2 : (Finset.univ.filter (fun i : Fin n => ¬ x i = true)).card = n - k := by
            have hc := Finset.card_filter_add_card_filter_not (fun i : Fin n => x i = true)
              (s := Finset.univ)
            simp only [Finset.card_univ, Fintype.card_fin] at hc
            change k + (Finset.univ.filter (fun i : Fin n => ¬ x i = true)).card = n at hc
            omega
          have : ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ x i = true),
              (if x i then (1 : ℝ) else -1) =
              ∑ _i ∈ Finset.univ.filter (fun i : Fin n => ¬ x i = true), (-1 : ℝ) :=
            Finset.sum_congr rfl (fun i hi => by
              have hi' := (Finset.mem_filter.mp hi).2
              simp [hi'])
          rw [this, Finset.sum_const, hcard2, nsmul_eq_mul, mul_neg_one]
        linarith [hnk_cast]
      have hid : (4 * (n : ℝ) ^ 3 + 2 * (k : ℝ) ^ 3 + 2 * ((n - k : ℕ) : ℝ) ^ 3) * (8 * (n : ℝ) ^ 3) =
          (36 * (n : ℝ) ^ 6) * (1 + radSum n x ^ 2 / (3 * (n : ℝ) ^ 2)) := by
        rw [hnk_cast, hrad_k]
        field_simp
        ring
      change ((4 * (n : ℝ) ^ 3 + 2 * (k : ℝ) ^ 3 + 2 * ((n - k : ℕ) : ℝ) ^ 3) * (8 * (n : ℝ) ^ 3)) ^ m ≤ _
      rw [hid, mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h1p : 1 + radSum n x ^ 2 / (3 * (n : ℝ) ^ 2) ≤
          Real.exp (radSum n x ^ 2 / (3 * (n : ℝ) ^ 2)) := by
        linarith [Real.add_one_le_exp (radSum n x ^ 2 / (3 * (n : ℝ) ^ 2))]
      have hpow_exp : (1 + radSum n x ^ 2 / (3 * (n : ℝ) ^ 2)) ^ m ≤
          Real.exp ((m : ℝ) * (radSum n x ^ 2 / (3 * (n : ℝ) ^ 2))) := by
        calc
          (1 + radSum n x ^ 2 / (3 * (n : ℝ) ^ 2)) ^ m
            ≤ (Real.exp (radSum n x ^ 2 / (3 * (n : ℝ) ^ 2))) ^ m :=
              pow_le_pow_left₀ (by positivity) h1p m
          _ = Real.exp ((m : ℝ) * (radSum n x ^ 2 / (3 * (n : ℝ) ^ 2))) := by
              rw [← Real.exp_nat_mul]
      refine le_trans hpow_exp (Real.exp_le_exp.mpr ?_)
      have hdiv : (m : ℝ) * (radSum n x ^ 2 / (3 * (n : ℝ) ^ 2)) ≤
          ((7 / 8 : ℝ) * n) * (radSum n x ^ 2 / (3 * (n : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_right hm (by positivity)
      have heq : ((7 / 8 : ℝ) * n) * (radSum n x ^ 2 / (3 * (n : ℝ) ^ 2)) =
          (7 / 24 : ℝ) * radSum n x ^ 2 / n := by
        field_simp; ring
      linarith
    calc
      (2 : ℝ) ^ n * ∑ x : Fin n → Bool,
          ((4 * (n : ℝ) ^ 3 + 2 * ((Finset.univ.filter (fun i : Fin n => x i = true)).card : ℝ) ^ 3 +
            2 * ((n - (Finset.univ.filter (fun i : Fin n => x i = true)).card : ℕ) : ℝ) ^ 3) *
            (8 * (n : ℝ) ^ 3)) ^ m
        ≤ (2 : ℝ) ^ n * ∑ x : Fin n → Bool,
            (36 * (n : ℝ) ^ 6) ^ m * Real.exp ((7 / 24 : ℝ) * radSum n x ^ 2 / n) := by
          gcongr with x
          exact hterm_le x
      _ = (2 : ℝ) ^ n * (36 * (n : ℝ) ^ 6) ^ m *
            ∑ x : Fin n → Bool, Real.exp ((7 / 24 : ℝ) * radSum n x ^ 2 / n) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ (2 : ℝ) ^ n * (36 * (n : ℝ) ^ 6) ^ m * ((2 : ℝ) ^ n * (17 / 10 : ℝ)) :=
          mul_le_mul_of_nonneg_left (exp_radSum_bound n hn) (by positivity)
      _ = (4 : ℝ) ^ n * (36 * (n : ℝ) ^ 6) ^ m * (17 / 10 : ℝ) := by
          rw [show (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n by rw [← mul_pow]; norm_num]
          ring
  have hcs : (∑ I : Inst, (Z I : ℝ)) ^ 2 ≤ (∑ I : Inst, (Z I : ℝ) ^ 2) * (S.card : ℝ) := by
    have hsum_S : ∑ I : Inst, (Z I : ℝ) = ∑ I ∈ S, (Z I : ℝ) := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      intro I _ hI
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hI
      simp [hI]
    rw [hsum_S]
    have hcs0 := Finset.sum_mul_sq_le_sq_mul_sq S (fun I => (Z I : ℝ)) (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at hcs0
    have hsub_sum : ∑ I ∈ S, (Z I : ℝ) ^ 2 ≤ ∑ I : Inst, (Z I : ℝ) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun _ _ _ => by positivity)
    exact le_trans hcs0 (mul_le_mul_of_nonneg_right hsub_sum (Nat.cast_nonneg _))
  have hsum1_sq : (∑ I : Inst, (Z I : ℝ)) ^ 2 = (4 : ℝ) ^ n * (36 * (n : ℝ) ^ 6) ^ m := by
    rw [hsum1, mul_pow,
      show ((2 : ℝ) ^ n) ^ 2 = (4 : ℝ) ^ n by rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num,
      show ((6 * (n : ℝ) ^ 3) ^ m) ^ 2 = (36 * (n : ℝ) ^ 6) ^ m by
        rw [← pow_mul, mul_comm m 2, pow_mul, mul_pow]
        norm_num [← pow_mul]]
  have hpos_rhs : (0 : ℝ) < (4 : ℝ) ^ n * (36 * (n : ℝ) ^ 6) ^ m := by positivity
  have hstrict : (∑ I : Inst, (Z I : ℝ) ^ 2) * (Fintype.card Inst : ℝ) < 2 * (∑ I : Inst, (Z I : ℝ)) ^ 2 := by
    rw [hsum1_sq]
    linarith [hratio]
  have hZ2_pos : 0 < ∑ I : Inst, (Z I : ℝ) ^ 2 := by
    by_contra hle
    push Not at hle
    have h0 : ∑ I : Inst, (Z I : ℝ) ^ 2 = 0 :=
      le_antisymm hle (Finset.sum_nonneg (fun _ _ => by positivity))
    rw [h0, zero_mul] at hcs
    linarith [hsum1_sq, hpos_rhs]
  have hS_gt : (1 / 2 : ℝ) * (Fintype.card Inst : ℝ) < (S.card : ℝ) := by
    have hmul_lt : (∑ I : Inst, (Z I : ℝ) ^ 2) * ((1 / 2 : ℝ) * (Fintype.card Inst : ℝ)) <
        (∑ I : Inst, (Z I : ℝ) ^ 2) * (S.card : ℝ) := by
      calc
        (∑ I : Inst, (Z I : ℝ) ^ 2) * ((1 / 2 : ℝ) * (Fintype.card Inst : ℝ))
          = ((∑ I : Inst, (Z I : ℝ) ^ 2) * (Fintype.card Inst : ℝ)) / 2 := by ring
        _ < (∑ I : Inst, (Z I : ℝ)) ^ 2 := by linarith
        _ ≤ (∑ I : Inst, (Z I : ℝ) ^ 2) * (S.card : ℝ) := hcs
    exact lt_of_mul_lt_mul_left hmul_lt (le_of_lt hZ2_pos)
  have hcard_le : (S.card : ℝ) ≤
      ((Finset.univ.filter (fun I : Inst => ∃ a : Fin n → Bool, numSat I a = m)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hS_sub
  exact lt_of_lt_of_le hS_gt hcard_le

end OMA.H1Proof

theorem OMA.solution : OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R1.H1 := by
  intro ε Δ hε hε_half hΔ hΔ_le ⟨f, _, hsound, hprob⟩
  rw [Filter.eventually_atTop] at hprob
  obtain ⟨N, hN⟩ := hprob
  let n := max N 1
  have hn1 : 1 ≤ n := le_max_right N 1
  have hnN : N ≤ n := le_max_left N 1
  have hprob_n := hN n hnN
  let m := ⌊Δ * n⌋.toNat
  have hm_real : (m : ℝ) ≤ (7 / 8 : ℝ) * n := by
    have hm_q : (m : ℚ) ≤ Δ * n := by
      have hfloor_nonneg : 0 ≤ ⌊Δ * n⌋ :=
        Int.floor_nonneg.mpr (mul_nonneg (le_of_lt hΔ) (Nat.cast_nonneg n))
      have htoNat : (m : ℤ) = ⌊Δ * n⌋ := Int.toNat_of_nonneg hfloor_nonneg
      have hq : ((m : ℤ) : ℚ) ≤ Δ * n := by rw [htoNat]; exact Int.floor_le (Δ * n)
      exact_mod_cast hq
    have hm_q2 : (m : ℚ) ≤ (7 / 8 : ℚ) * n := by
      calc (m : ℚ) ≤ Δ * n := hm_q
        _ ≤ (7 / 8 : ℚ) * n := mul_le_mul_of_nonneg_right hΔ_le (Nat.cast_nonneg n)
    have hm_r2 : ((m : ℚ) : ℝ) ≤ (((7 / 8 : ℚ) * (n : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hm_q2
    simpa using hm_r2
  have hmaj := OMA.H1Proof.nae_sat_majority n m hn1 hm_real
  let A := Finset.univ.filter (fun I : Fin m → Fin 3 → Fin n × Bool =>
    ∃ a : Fin n → Bool, numSat I a = m)
  let B := Finset.univ.filter (fun I : Fin m → Fin 3 → Fin n × Bool =>
    f (encInst I) = true)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro I hIA hIB
    obtain ⟨a, ha⟩ := (Finset.mem_filter.mp hIA).2
    have hsat : ∃ a' : Fin n → Bool, (1 - ε) * (m : ℚ) ≤ numSat I a' := by
      refine ⟨a, ?_⟩
      rw [ha]
      have hm_nn : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
      nlinarith
    have hfalse := hsound n I hsat
    have htrue := (Finset.mem_filter.mp hIB).2
    simp [hfalse] at htrue
  have hsum_card : A.card + B.card ≤ Fintype.card (Fin m → Fin 3 → Fin n × Bool) := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_univ _
  have hsum_real : (A.card : ℝ) + (B.card : ℝ) ≤ (Fintype.card (Fin m → Fin 3 → Fin n × Bool) : ℝ) := by
    exact_mod_cast hsum_card
  have hprob_real : (1 / 2 : ℝ) * (Fintype.card (Fin m → Fin 3 → Fin n × Bool) : ℝ) ≤ (B.card : ℝ) := by
    have hq : (((1 / 2 : ℚ) * (Fintype.card (Fin m → Fin 3 → Fin n × Bool) : ℚ) : ℚ) : ℝ) ≤
        ((B.card : ℚ) : ℝ) := Rat.cast_le.mpr hprob_n
    simpa using hq
  linarith
