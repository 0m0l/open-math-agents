import OMAReductions.R_mo_29233_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.R_mo_29233_R1_H2_R1_H2_R1.Aux

private lemma sum_range_add_one (t : ℕ) :
    2 * ∑ m ∈ Finset.range t, ((m : ℝ) + 1) = (t : ℝ) * ((t : ℝ) + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private lemma sum_Ico_add_one (n : ℕ) (hn : 1 ≤ n) :
    2 * ∑ m ∈ Finset.Ico 1 n, ((m : ℝ) + 1) = (n : ℝ) * ((n : ℝ) + 1) - 2 := by
  have hsplit : Finset.range n = insert 0 (Finset.Ico 1 n) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have h0 : (0 : ℕ) ∉ Finset.Ico 1 n := by simp
  have hsum := sum_range_add_one n
  rw [hsplit, Finset.sum_insert h0] at hsum
  simp only [Nat.cast_zero, zero_add] at hsum
  linarith

private lemma conjunct1 (n : ℕ) (hn : 1 ≤ n) (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    r ^ 3 * (∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 * r ^ k) ≤
      2 * (∑ k ∈ Finset.Icc 1 n, r ^ k) ^ 3 := by
  by_cases hn1 : n = 1
  · subst hn1
    have hIcc : Finset.Icc (1 : ℕ) 1 = {1} := by decide
    rw [hIcc]
    simp only [Finset.sum_singleton, Nat.cast_one, one_pow, one_mul, pow_one]
    have hpos : 0 ≤ r ^ 3 := pow_nonneg hr0.le 3
    nlinarith
  have hn2 : 2 ≤ n := by omega
  let T : ℝ := ∑ j ∈ Finset.range n, r ^ j
  have hS : ∑ k ∈ Finset.Icc 1 n, r ^ k = r * T := by
    rw [Finset.mul_sum]
    refine Finset.sum_nbij' (fun k => k - 1) (fun j => j + 1) ?_ ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc] at hk; simp only [Finset.mem_range]; omega
    · intro j hj; simp only [Finset.mem_range] at hj; simp only [Finset.mem_Icc]; omega
    · intro k hk; simp only [Finset.mem_Icc] at hk; omega
    · intro j _; omega
    · intro k hk; simp only [Finset.mem_Icc] at hk
      rw [← pow_succ', Nat.sub_add_cancel hk.1]
  have hT_nonneg : 0 ≤ T :=
    Finset.sum_nonneg (fun _ _ => pow_nonneg hr0.le _)
  have hpow3 : 2 * (∑ k ∈ Finset.Icc 1 n, r ^ k) ^ 3 = r ^ 3 * (2 * T ^ 3) := by
    rw [hS]; ring
  rw [hpow3]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr0.le 3)
  let A : ℝ := ∑ m ∈ Finset.range n, ((m : ℝ) + 1) * r ^ m
  have hA_le_T2 : A ≤ T ^ 2 := by
    let S1 := (Finset.range n).sigma (fun m => Finset.range (m + 1))
    let f : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun p => (p.2, p.1 - p.2)
    have hA_eq : A = ∑ p ∈ S1, r ^ p.2 * r ^ (p.1 - p.2) := by
      change ∑ m ∈ Finset.range n, ((m : ℝ) + 1) * r ^ m = _
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hterm : ∑ i ∈ Finset.range (m + 1), r ^ i * r ^ (m - i) =
          ∑ _i ∈ Finset.range (m + 1), r ^ m := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ hi)]
      rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast; rfl
    have hinj : Set.InjOn f (S1 : Set (Σ _ : ℕ, ℕ)) := by
      intro p hp q hq hpq
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, S1] at hp hq
      have h2 : p.2 = q.2 := congrArg Prod.fst hpq
      have hdiff : p.1 - p.2 = q.1 - q.2 := congrArg Prod.snd hpq
      have h1 : p.1 = q.1 := by omega
      cases p; cases q; dsimp at h1 h2; subst h1; subst h2; rfl
    have hsub : S1.image f ⊆ Finset.range n ×ˢ Finset.range n := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_range, S1] at hp
      simp only [Finset.mem_product, Finset.mem_range, f]
      omega
    calc A
        = ∑ p ∈ S1, r ^ p.2 * r ^ (p.1 - p.2) := hA_eq
      _ = ∑ q ∈ S1.image f, r ^ q.1 * r ^ q.2 := by
          symm; exact Finset.sum_image (f := fun q : ℕ × ℕ => r ^ q.1 * r ^ q.2) hinj
      _ ≤ ∑ q ∈ Finset.range n ×ˢ Finset.range n, r ^ q.1 * r ^ q.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun _ _ _ => mul_nonneg (pow_nonneg hr0.le _) (pow_nonneg hr0.le _))
      _ = T ^ 2 := by
          rw [sq]; change _ = (∑ x ∈ Finset.range n, r ^ x) * (∑ y ∈ Finset.range n, r ^ y)
          rw [Finset.sum_mul_sum, ← Finset.sum_product']
  let M : ℕ → Finset ℕ := fun k => if k < n then Finset.range (k + 1) else Finset.Ico 1 n
  let S2 := (Finset.Icc 1 n).sigma M
  let f : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun p => (p.2, p.1 - p.2)
  have hsum_le : ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 * r ^ k ≤
      2 * ∑ p ∈ S2, ((p.2 : ℝ) + 1) * r ^ p.2 * r ^ (p.1 - p.2) := by
    rw [Finset.sum_sigma, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    have hcoeff : (k : ℝ) ^ 2 ≤ 2 * ∑ m ∈ M k, ((m : ℝ) + 1) := by
      dsimp only [M]
      by_cases hkn : k < n
      · rw [if_pos hkn, sum_range_add_one (k + 1)]
        push_cast
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        nlinarith
      · have hkeq : k = n := by omega
        subst hkeq
        rw [if_neg hkn, sum_Ico_add_one k hn]
        have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hn2
        nlinarith
    have hinner : ∑ m ∈ M k, ((m : ℝ) + 1) * r ^ m * r ^ (k - m) =
        (∑ m ∈ M k, ((m : ℝ) + 1)) * r ^ k := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmk : m ≤ k := by
        dsimp only [M] at hm
        by_cases hkn : k < n
        · rw [if_pos hkn, Finset.mem_range] at hm; omega
        · rw [if_neg hkn, Finset.mem_Ico] at hm; omega
      rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hmk]
    rw [hinner, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hcoeff (pow_nonneg hr0.le k)
  have hinj2 : Set.InjOn f (S2 : Set (Σ _ : ℕ, ℕ)) := by
    intro p hp q hq hpq
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, S2, M] at hp hq
    have hpm : p.2 ≤ p.1 := by
      by_cases h : p.1 < n
      · have := hp.2; rw [if_pos h, Finset.mem_range] at this; omega
      · have := hp.2; rw [if_neg h, Finset.mem_Ico] at this; omega
    have hqm : q.2 ≤ q.1 := by
      by_cases h : q.1 < n
      · have := hq.2; rw [if_pos h, Finset.mem_range] at this; omega
      · have := hq.2; rw [if_neg h, Finset.mem_Ico] at this; omega
    have h2 : p.2 = q.2 := congrArg Prod.fst hpq
    have hdiff : p.1 - p.2 = q.1 - q.2 := congrArg Prod.snd hpq
    have h1 : p.1 = q.1 := by omega
    cases p; cases q; dsimp at h1 h2; subst h1; subst h2; rfl
  have hsub2 : S2.image f ⊆ Finset.range n ×ˢ Finset.range n := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_Icc, S2, M] at hp
    simp only [Finset.mem_product, Finset.mem_range, f]
    by_cases h : p.1 < n
    · have := hp.2; rw [if_pos h, Finset.mem_range] at this; omega
    · have := hp.2; rw [if_neg h, Finset.mem_Ico] at this; omega
  calc ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 * r ^ k
      ≤ 2 * ∑ p ∈ S2, ((p.2 : ℝ) + 1) * r ^ p.2 * r ^ (p.1 - p.2) := hsum_le
    _ = 2 * ∑ q ∈ S2.image f, ((q.1 : ℝ) + 1) * r ^ q.1 * r ^ q.2 := by
        congr 1; symm
        exact Finset.sum_image (f := fun q : ℕ × ℕ => ((q.1 : ℝ) + 1) * r ^ q.1 * r ^ q.2) hinj2
    _ ≤ 2 * ∑ q ∈ Finset.range n ×ˢ Finset.range n, ((q.1 : ℝ) + 1) * r ^ q.1 * r ^ q.2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun q _ _ => by positivity)
    _ = 2 * (A * T) := by
        congr 1
        change _ = (∑ x ∈ Finset.range n, ((x : ℝ) + 1) * r ^ x) * (∑ y ∈ Finset.range n, r ^ y)
        rw [Finset.sum_mul_sum, ← Finset.sum_product']
    _ ≤ 2 * (T ^ 2 * T) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact mul_le_mul_of_nonneg_right hA_le_T2 hT_nonneg
    _ = 2 * T ^ 3 := by ring

private lemma sinh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.sinh x := by
  rw [Real.sinh_eq]
  have h : Real.exp (-x) < Real.exp x := Real.exp_lt_exp.mpr (by linarith)
  linarith

private lemma sinh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.sinh x := by
  rw [Real.sinh_eq]
  have h : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
  linarith

private lemma sinh_two_mul_eq (x : ℝ) :
    Real.sinh (2 * x) = 2 * Real.sinh x * Real.cosh x := by
  rw [Real.sinh_eq, Real.sinh_eq, Real.cosh_eq]
  have h1 : Real.exp (2 * x) = Real.exp x * Real.exp x := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-(2 * x)) = Real.exp (-x) * Real.exp (-x) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h1, h2]; ring

private lemma cosh_two_mul_eq (x : ℝ) :
    Real.cosh (2 * x) = 2 * Real.cosh x ^ 2 - 1 := by
  rw [Real.cosh_eq, Real.cosh_eq]
  have h1 : Real.exp (2 * x) = Real.exp x * Real.exp x := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-(2 * x)) = Real.exp (-x) * Real.exp (-x) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [h1, h2]
  linear_combination -h3

private lemma cosh_three_mul_eq (x : ℝ) :
    Real.cosh (3 * x) = 4 * Real.cosh x ^ 3 - 3 * Real.cosh x := by
  rw [Real.cosh_eq, Real.cosh_eq]
  have h1 : Real.exp (3 * x) = Real.exp x ^ 3 := by
    rw [← Real.exp_nat_mul]; simp
  have h2 : Real.exp (-(3 * x)) = Real.exp (-x) ^ 3 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h3 : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [h1, h2]
  linear_combination -3 * (Real.exp x + Real.exp (-x)) * h3 / 2

private lemma sinh_add_mul_sinh_sub (u y : ℝ) :
    Real.sinh (u + y) * Real.sinh (u - y) = Real.sinh u ^ 2 - Real.sinh y ^ 2 := by
  rw [Real.sinh_eq, Real.sinh_eq, Real.sinh_eq, Real.sinh_eq]
  have h1 : Real.exp (u + y) = Real.exp u * Real.exp y := Real.exp_add u y
  have h2 : Real.exp (-(u + y)) = Real.exp (-u) * Real.exp (-y) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : Real.exp (u - y) = Real.exp u * Real.exp (-y) := by
    rw [← Real.exp_add]; congr 1
  have h4 : Real.exp (-(u - y)) = Real.exp (-u) * Real.exp y := by
    rw [← Real.exp_add]; congr 1; ring
  have hu : Real.exp u * Real.exp (-u) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hy : Real.exp y * Real.exp (-y) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [h1, h2, h3, h4]
  linear_combination ((Real.exp u ^ 2 + Real.exp (-u) ^ 2 - 2) * hy - (Real.exp y ^ 2 + Real.exp (-y) ^ 2 - 2) * hu) / 4

private lemma nonpos_of_hasDerivAt_nonpos {f f' : ℝ → ℝ}
    (hf : ∀ x : ℝ, HasDerivAt f (f' x) x)
    (hf0 : f 0 = 0)
    (hf' : ∀ x : ℝ, 0 ≤ x → f' x ≤ 0) :
    ∀ x : ℝ, 0 ≤ x → f x ≤ 0 := by
  intro x hx
  have hanti : AntitoneOn f (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun z _ => (hf z).continuousAt.continuousWithinAt)
      (fun z _ => (hf z).differentiableAt.differentiableWithinAt)
      (fun z hz => by rw [(hf z).deriv]; exact hf' z (interior_subset hz))
  have := hanti (show (0 : ℝ) ∈ Set.Ici 0 by simp) hx hx
  simpa [hf0] using this

private lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ}
    (hf : ∀ x : ℝ, HasDerivAt f (f' x) x)
    (hf0 : f 0 = 0)
    (hf' : ∀ x : ℝ, 0 ≤ x → 0 ≤ f' x) :
    ∀ x : ℝ, 0 ≤ x → 0 ≤ f x := by
  intro x hx
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun z _ => (hf z).continuousAt.continuousWithinAt)
      (fun z _ => (hf z).differentiableAt.differentiableWithinAt)
      (fun z hz => by rw [(hf z).deriv]; exact hf' z (interior_subset hz))
  have := hmono (show (0 : ℝ) ∈ Set.Ici 0 by simp) hx hx
  simpa [hf0] using this

private lemma three_sinh_sub_nonpos {z : ℝ} (hz : 0 ≤ z) :
    3 * Real.sinh z - z * Real.cosh z - 2 * z ≤ 0 := by
  have hpp : ∀ t : ℝ, 0 ≤ t → Real.sinh t - t * Real.cosh t ≤ 0 := by
    refine nonpos_of_hasDerivAt_nonpos
      (f := fun t => Real.sinh t - t * Real.cosh t)
      (f' := fun t => -t * Real.sinh t) ?_ (by simp) ?_
    · intro t
      refine ((Real.hasDerivAt_sinh t).sub ((hasDerivAt_id t).mul (Real.hasDerivAt_cosh t))).congr_deriv ?_
      simp
    · intro t ht
      have hs : 0 ≤ Real.sinh t := sinh_nonneg_of_nonneg ht
      nlinarith
  have hp : ∀ t : ℝ, 0 ≤ t → 2 * Real.cosh t - t * Real.sinh t - 2 ≤ 0 := by
    refine nonpos_of_hasDerivAt_nonpos
      (f := fun t => 2 * Real.cosh t - t * Real.sinh t - 2)
      (f' := fun t => Real.sinh t - t * Real.cosh t) ?_ (by simp) hpp
    intro t
    refine ((((Real.hasDerivAt_cosh t).const_mul 2).sub
      ((hasDerivAt_id t).mul (Real.hasDerivAt_sinh t))).sub_const 2).congr_deriv ?_
    simp; ring
  exact nonpos_of_hasDerivAt_nonpos
    (f := fun t => 3 * Real.sinh t - t * Real.cosh t - 2 * t)
    (f' := fun t => 2 * Real.cosh t - t * Real.sinh t - 2)
    (fun t => by
      refine ((((Real.hasDerivAt_sinh t).const_mul 3).sub
        ((hasDerivAt_id t).mul (Real.hasDerivAt_cosh t))).sub ((hasDerivAt_id t).const_mul 2)).congr_deriv ?_
      simp; ring)
    (by simp) hp z hz

private lemma three_w_sub_tanh_nonneg {w : ℝ} (hw : 0 ≤ w) :
    0 ≤ 3 * w - 3 * (Real.sinh w / Real.cosh w) - (Real.sinh w / Real.cosh w) ^ 3 := by
  let th : ℝ → ℝ := fun t => Real.sinh t / Real.cosh t
  have hth : ∀ t : ℝ, HasDerivAt th (1 / Real.cosh t ^ 2) t := by
    intro t
    have hc : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
    have h := (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) hc
    refine h.congr_deriv ?_
    have hcs := Real.cosh_sq_sub_sinh_sq t
    field_simp [hc]
    linarith [hcs]
  refine nonneg_of_hasDerivAt_nonneg
    (f := fun t => 3 * t - 3 * th t - th t ^ 3)
    (f' := fun t => 3 * th t ^ 4) ?_ (by simp [th]) (fun t _ => by positivity) w hw
  intro t
  have hc : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  have h := (((hasDerivAt_id t).const_mul 3).sub ((hth t).const_mul 3)).sub ((hth t).pow 3)
  refine h.congr_deriv ?_
  simp only [th, Nat.cast_ofNat, Nat.reduceSub]
  have hcs2 : Real.cosh t ^ 2 = Real.sinh t ^ 2 + 1 := by linarith [Real.cosh_sq_sub_sinh_sq t]
  field_simp [hc]
  rw [hcs2]
  ring

private lemma phi_deriv_at {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun t => (t * Real.cosh t - Real.sinh t) / Real.sinh t ^ 3)
      ((3 * Real.sinh (2 * z) - 2 * z * (Real.cosh (2 * z) + 2)) / (2 * Real.sinh z ^ 4)) z := by
  have hs : Real.sinh z ≠ 0 := (sinh_pos_of_pos hz).ne'
  have hnum : HasDerivAt (fun t => t * Real.cosh t - Real.sinh t) (z * Real.sinh z) z := by
    have h := ((hasDerivAt_id z).mul (Real.hasDerivAt_cosh z)).sub (Real.hasDerivAt_sinh z)
    refine h.congr_deriv ?_; simp
  have hden : HasDerivAt (fun t => Real.sinh t ^ 3) (3 * Real.sinh z ^ 2 * Real.cosh z) z := by
    have h := (Real.hasDerivAt_sinh z).pow 3
    refine h.congr_deriv ?_; norm_num
  have h := hnum.div hden (pow_ne_zero 3 hs)
  refine h.congr_deriv ?_
  rw [Real.sinh_two_mul, Real.cosh_two_mul]
  have hcs := Real.cosh_sq_sub_sinh_sq z
  rw [div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero 3 hs)) (mul_ne_zero (by norm_num) (pow_ne_zero 4 hs))]
  linear_combination -4 * z * Real.sinh z ^ 6 * hcs

private lemma phi_ge_at_right {y w : ℝ} (hy : 0 < y) (hyw : y ≤ w) :
    (w * Real.cosh w - Real.sinh w) / Real.sinh w ^ 3 ≤
      (y * Real.cosh y - Real.sinh y) / Real.sinh y ^ 3 := by
  let phi : ℝ → ℝ := fun t => (t * Real.cosh t - Real.sinh t) / Real.sinh t ^ 3
  have hanti : AntitoneOn phi (Set.Icc y w) :=
    antitoneOn_of_deriv_nonpos (convex_Icc y w)
      (fun z hz => (phi_deriv_at (lt_of_lt_of_le hy hz.1)).continuousAt.continuousWithinAt)
      (fun z hz => (phi_deriv_at (lt_of_lt_of_le hy (interior_subset hz).1)).differentiableAt.differentiableWithinAt)
      (fun z hz => by
        have hzpos : 0 < z := lt_of_lt_of_le hy (interior_subset hz).1
        rw [(phi_deriv_at hzpos).deriv]
        have hnum : 3 * Real.sinh (2 * z) - 2 * z * (Real.cosh (2 * z) + 2) ≤ 0 := by
          have := three_sinh_sub_nonpos (show 0 ≤ 2 * z by linarith)
          linarith
        have hden : 0 < 2 * Real.sinh z ^ 4 := by
          have := sinh_pos_of_pos hzpos; positivity
        exact div_nonpos_of_nonpos_of_nonneg hnum hden.le)
  exact hanti ⟨le_rfl, hyw⟩ ⟨hyw, le_rfl⟩ hyw

private lemma three_cosh_sq_phi_ge_one {w : ℝ} (hw : 0 < w) :
    1 ≤ 3 * Real.cosh w ^ 2 * ((w * Real.cosh w - Real.sinh w) / Real.sinh w ^ 3) := by
  have hs : 0 < Real.sinh w := sinh_pos_of_pos hw
  have hc : 0 < Real.cosh w := Real.cosh_pos w
  have hf := three_w_sub_tanh_nonneg hw.le
  have hcs := Real.cosh_sq_sub_sinh_sq w
  have hdiff :
      3 * Real.cosh w ^ 2 * ((w * Real.cosh w - Real.sinh w) / Real.sinh w ^ 3) - 1 =
      (Real.cosh w ^ 3 / Real.sinh w ^ 3) *
        (3 * w - 3 * (Real.sinh w / Real.cosh w) - (Real.sinh w / Real.cosh w) ^ 3) := by
    field_simp [hs.ne', hc.ne']
  have hprod : 0 ≤ (Real.cosh w ^ 3 / Real.sinh w ^ 3) *
      (3 * w - 3 * (Real.sinh w / Real.cosh w) - (Real.sinh w / Real.cosh w) ^ 3) :=
    mul_nonneg (by positivity) hf
  linarith

private lemma rhs_ge_b2 {u y : ℝ} (hy : 0 < y) (hyu : y ≤ u / 2) :
    (2 * Real.cosh u + 1) / 3 * (u ^ 2 - y ^ 2) * Real.sinh y ^ 2 ≤
      (Real.sinh u ^ 2 - Real.sinh y ^ 2) * y ^ 2 := by
  let w : ℝ := u / 2
  let h : ℝ → ℝ := fun t =>
    3 * Real.sinh u ^ 2 * (t / Real.sinh t) ^ 2 +
      2 * (Real.cosh u - 1) * t ^ 2 - (2 * Real.cosh u + 1) * u ^ 2
  have hderiv : ∀ z : ℝ, 0 < z → HasDerivAt h
      (2 * z * (2 * (Real.cosh u - 1) -
        3 * Real.sinh u ^ 2 * ((z * Real.cosh z - Real.sinh z) / Real.sinh z ^ 3))) z := by
    intro z hz
    have hs : Real.sinh z ≠ 0 := (sinh_pos_of_pos hz).ne'
    have hq : HasDerivAt (fun t => t / Real.sinh t)
        ((Real.sinh z - z * Real.cosh z) / Real.sinh z ^ 2) z := by
      have hh := (hasDerivAt_id z).div (Real.hasDerivAt_sinh z) hs
      refine hh.congr_deriv ?_; simp
    have hq2 := (hq.pow 2).const_mul (3 * Real.sinh u ^ 2)
    have ht2 := ((hasDerivAt_id z).pow 2).const_mul (2 * (Real.cosh u - 1))
    have hh := (hq2.add ht2).sub_const ((2 * Real.cosh u + 1) * u ^ 2)
    refine hh.congr_deriv ?_
    simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
    field_simp [hs]; ring
  have hanti : AntitoneOn h (Set.Icc y w) :=
    antitoneOn_of_deriv_nonpos (convex_Icc y w)
      (fun z hz => (hderiv z (lt_of_lt_of_le hy hz.1)).continuousAt.continuousWithinAt)
      (fun z hz => (hderiv z (lt_of_lt_of_le hy (interior_subset hz).1)).differentiableAt.differentiableWithinAt)
      (fun z hz => by
        have hzm := interior_subset hz
        have hzpos : 0 < z := lt_of_lt_of_le hy hzm.1
        rw [(hderiv z hzpos).deriv]
        have hphi_le := phi_ge_at_right hzpos hzm.2
        have h1 := three_cosh_sq_phi_ge_one (lt_of_lt_of_le hzpos hzm.2)
        have hu2w : u = 2 * w := by dsimp [w]; ring
        have hsu : Real.sinh u = 2 * Real.sinh w * Real.cosh w := by
          rw [hu2w]; exact sinh_two_mul_eq w
        have hcu : 2 * (Real.cosh u - 1) = 4 * Real.sinh w ^ 2 := by
          rw [hu2w, cosh_two_mul_eq w]
          have := Real.cosh_sq_sub_sinh_sq w; linarith
        have hsw : 0 ≤ Real.sinh w ^ 2 := sq_nonneg _
        have hbracket : 2 * (Real.cosh u - 1) -
            3 * Real.sinh u ^ 2 * ((z * Real.cosh z - Real.sinh z) / Real.sinh z ^ 3) ≤ 0 := by
          have hstep : 3 * Real.sinh u ^ 2 * ((w * Real.cosh w - Real.sinh w) / Real.sinh w ^ 3) ≤
              3 * Real.sinh u ^ 2 * ((z * Real.cosh z - Real.sinh z) / Real.sinh z ^ 3) :=
            mul_le_mul_of_nonneg_left hphi_le (by positivity)
          have hstep2 : 2 * (Real.cosh u - 1) ≤
              3 * Real.sinh u ^ 2 * ((w * Real.cosh w - Real.sinh w) / Real.sinh w ^ 3) := by
            rw [hcu, hsu]
            have hmul : 4 * Real.sinh w ^ 2 * 1 ≤
                4 * Real.sinh w ^ 2 * (3 * Real.cosh w ^ 2 *
                  ((w * Real.cosh w - Real.sinh w) / Real.sinh w ^ 3)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
            have hL : 4 * Real.sinh w ^ 2 = 4 * Real.sinh w ^ 2 * 1 := by ring
            have hR : 4 * Real.sinh w ^ 2 * (3 * Real.cosh w ^ 2 *
                ((w * Real.cosh w - Real.sinh w) / Real.sinh w ^ 3)) =
                3 * (2 * Real.sinh w * Real.cosh w) ^ 2 *
                ((w * Real.cosh w - Real.sinh w) / Real.sinh w ^ 3) := by ring
            rw [hL, ← hR]
            exact hmul
          linarith
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith) hbracket)
  have hge : h w ≤ h y := hanti ⟨le_rfl, hyu⟩ ⟨hyu, le_rfl⟩ hyu
  have hhw : h w = 0 := by
    dsimp only [h]
    have hsw : Real.sinh w ≠ 0 := (sinh_pos_of_pos (lt_of_lt_of_le hy hyu)).ne'
    have hu2w : u = 2 * w := by dsimp [w]; ring
    rw [hu2w, sinh_two_mul_eq w, cosh_two_mul_eq w]
    have hcs := Real.cosh_sq_sub_sinh_sq w
    field_simp [hsw]
    ring
  have hhy : 0 ≤ h y := by linarith
  have hsy : Real.sinh y ≠ 0 := (sinh_pos_of_pos hy).ne'
  have hrel : 3 * ((Real.sinh u ^ 2 - Real.sinh y ^ 2) * y ^ 2 -
      (2 * Real.cosh u + 1) / 3 * (u ^ 2 - y ^ 2) * Real.sinh y ^ 2) =
      h y * Real.sinh y ^ 2 := by
    dsimp only [h]; field_simp [hsy]; ring
  have hprod : 0 ≤ h y * Real.sinh y ^ 2 := mul_nonneg hhy (sq_nonneg _)
  linarith

private lemma cosh_ge_one (x : ℝ) : 1 ≤ Real.cosh x := by
  rw [Real.cosh_eq]
  have h : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hprod : 0 ≤ Real.exp x * (Real.exp x + Real.exp (-x) - 2) := by
    have heq : Real.exp x * (Real.exp x + Real.exp (-x) - 2) = (Real.exp x - 1) ^ 2 := by
      linear_combination h
    rw [heq]
    exact sq_nonneg _
  have hnonneg : 0 ≤ Real.exp x + Real.exp (-x) - 2 :=
    nonneg_of_mul_nonneg_right hprod (Real.exp_pos x)
  linarith

private lemma lhs_le_b2 (x : ℝ) :
    Real.cosh x * Real.cosh (3 * x) / Real.cosh (2 * x) ≤
      (2 * Real.cosh (3 * x) + 1) / 3 := by
  have hc2 : 0 < Real.cosh (2 * x) := Real.cosh_pos (2 * x)
  rw [div_le_div_iff₀ hc2 (by norm_num : (0 : ℝ) < 3)]
  have hdiff :
      (2 * Real.cosh (3 * x) + 1) * Real.cosh (2 * x) - 3 * Real.cosh x * Real.cosh (3 * x) =
      (Real.cosh x - 1) ^ 2 *
        (16 * Real.cosh x ^ 3 + 20 * Real.cosh x ^ 2 + 4 * Real.cosh x - 1) := by
    rw [cosh_two_mul_eq x, cosh_three_mul_eq x]
    ring
  have hc1 : 0 ≤ Real.cosh x - 1 := sub_nonneg.mpr (cosh_ge_one x)
  have hpoly : 0 ≤ 16 * Real.cosh x ^ 3 + 20 * Real.cosh x ^ 2 + 4 * Real.cosh x - 1 := by
    have hrew : 16 * Real.cosh x ^ 3 + 20 * Real.cosh x ^ 2 + 4 * Real.cosh x - 1 =
        16 * (Real.cosh x - 1) ^ 3 + 68 * (Real.cosh x - 1) ^ 2 + 92 * (Real.cosh x - 1) + 39 := by
      ring
    rw [hrew]
    positivity
  have hnonneg : 0 ≤ (Real.cosh x - 1) ^ 2 *
      (16 * Real.cosh x ^ 3 + 20 * Real.cosh x ^ 2 + 4 * Real.cosh x - 1) :=
    mul_nonneg (sq_nonneg _) hpoly
  linarith

private lemma conjunct2 (r b : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (hb : 2 ≤ b) :
    ((1 + r ^ (b / 3)) * (1 + r ^ b)) / (2 * (r ^ (b / 3) + r ^ b)) ≤
      ((1 - r ^ (b + 1)) * (1 - r ^ (b - 1))) / (r ^ (b - 1) * (b ^ 2 - 1) * (1 - r) ^ 2) := by
  let t : ℝ := -Real.log r
  have ht : 0 < t := by
    dsimp only [t]
    have := Real.log_neg hr0 hr1
    linarith
  let y : ℝ := t / 2
  let u : ℝ := b * y
  let x : ℝ := u / 3
  have hy : 0 < y := by dsimp [y]; linarith
  have hyu : y ≤ u / 2 := by dsimp [u]; nlinarith
  have hrpow : ∀ a : ℝ, r ^ a = Real.exp (-(a * t)) := by
    intro a
    rw [Real.rpow_def_of_pos hr0]
    congr 1; dsimp [t]; ring
  have hrexp : r = Real.exp (-(2 * y)) := by
    have := hrpow 1
    rw [Real.rpow_one] at this
    rw [this]; congr 1; dsimp [y]; ring
  have hlhs : ((1 + r ^ (b / 3)) * (1 + r ^ b)) / (2 * (r ^ (b / 3) + r ^ b)) =
      Real.cosh x * Real.cosh (3 * x) / Real.cosh (2 * x) := by
    rw [hrpow (b / 3), hrpow b]
    have h1 : 1 + Real.exp (-(b / 3 * t)) = 2 * Real.exp (-x) * Real.cosh x := by
      rw [Real.cosh_eq]
      have ha : Real.exp (-x) * Real.exp x = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hb1 : Real.exp (-x) * Real.exp (-x) = Real.exp (-(b / 3 * t)) := by
        rw [← Real.exp_add]; congr 1; dsimp [x, u, y]; ring
      rw [← ha, ← hb1]; ring
    have h2 : 1 + Real.exp (-(b * t)) = 2 * Real.exp (-(3 * x)) * Real.cosh (3 * x) := by
      rw [Real.cosh_eq]
      have ha : Real.exp (-(3 * x)) * Real.exp (3 * x) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hb1 : Real.exp (-(3 * x)) * Real.exp (-(3 * x)) = Real.exp (-(b * t)) := by
        rw [← Real.exp_add]; congr 1; dsimp [x, u, y]; ring
      rw [← ha, ← hb1]; ring
    have h3 : Real.exp (-(b / 3 * t)) + Real.exp (-(b * t)) =
        2 * Real.exp (-(4 * x)) * Real.cosh (2 * x) := by
      rw [Real.cosh_eq]
      have ha : Real.exp (-(4 * x)) * Real.exp (2 * x) = Real.exp (-(b / 3 * t)) := by
        rw [← Real.exp_add]; congr 1; dsimp [x, u, y]; ring
      have hb1 : Real.exp (-(4 * x)) * Real.exp (-(2 * x)) = Real.exp (-(b * t)) := by
        rw [← Real.exp_add]; congr 1; dsimp [x, u, y]; ring
      rw [← ha, ← hb1]; ring
    rw [h1, h2, h3]
    have he4 : Real.exp (-x) * Real.exp (-(3 * x)) = Real.exp (-(4 * x)) := by
      rw [← Real.exp_add]; congr 1; ring
    have he_ne : Real.exp (-(4 * x)) ≠ 0 := (Real.exp_pos _).ne'
    have hc2_ne : Real.cosh (2 * x) ≠ 0 := (Real.cosh_pos _).ne'
    field_simp [he_ne, hc2_ne]
    rw [← Real.exp_add]; congr 1; ring
  have hrhs : ((1 - r ^ (b + 1)) * (1 - r ^ (b - 1))) / (r ^ (b - 1) * (b ^ 2 - 1) * (1 - r) ^ 2) =
      (Real.sinh u ^ 2 - Real.sinh y ^ 2) / ((b ^ 2 - 1) * Real.sinh y ^ 2) := by
    rw [hrpow (b + 1), hrpow (b - 1), hrexp]
    have h1 : 1 - Real.exp (-((b + 1) * t)) =
        2 * Real.exp (-(u + y)) * Real.sinh (u + y) := by
      rw [Real.sinh_eq]
      have ha : Real.exp (-(u + y)) * Real.exp (u + y) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hb1 : Real.exp (-(u + y)) * Real.exp (-(u + y)) = Real.exp (-((b + 1) * t)) := by
        rw [← Real.exp_add]; congr 1; dsimp [u, y]; ring
      rw [← hb1, ← ha]; ring
    have h2 : 1 - Real.exp (-((b - 1) * t)) =
        2 * Real.exp (-(u - y)) * Real.sinh (u - y) := by
      rw [Real.sinh_eq]
      have ha : Real.exp (-(u - y)) * Real.exp (u - y) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hb1 : Real.exp (-(u - y)) * Real.exp (-(u - y)) = Real.exp (-((b - 1) * t)) := by
        rw [← Real.exp_add]; congr 1; dsimp [u, y]; ring
      rw [← hb1, ← ha]; ring
    have h3 : 1 - Real.exp (-(2 * y)) = 2 * Real.exp (-y) * Real.sinh y := by
      rw [Real.sinh_eq]
      have ha : Real.exp (-y) * Real.exp y = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hb1 : Real.exp (-y) * Real.exp (-y) = Real.exp (-(2 * y)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [← ha, ← hb1]; ring
    have hr_bm1 : Real.exp (-((b - 1) * t)) = Real.exp (-(2 * (u - y))) := by
      congr 1; dsimp [u, y]; ring
    rw [h1, h2, h3, hr_bm1]
    have he_num : Real.exp (-(u + y)) * Real.exp (-(u - y)) = Real.exp (-(2 * u)) := by
      rw [← Real.exp_add]; congr 1; ring
    have he_den : Real.exp (-(2 * (u - y))) * Real.exp (-y) ^ 2 = Real.exp (-(2 * u)) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have he_eq : Real.exp (-(u + y)) * Real.exp (-(u - y)) =
        Real.exp (-(2 * (u - y))) * Real.exp (-y) ^ 2 := he_num.trans he_den.symm
    have hsy_ne : Real.sinh y ≠ 0 := (sinh_pos_of_pos hy).ne'
    have hb2_ne : b ^ 2 - 1 ≠ 0 := by nlinarith
    have he1 : Real.exp (-(2 * (u - y))) ≠ 0 := (Real.exp_pos _).ne'
    have he2 : Real.exp (-y) ≠ 0 := (Real.exp_pos _).ne'
    rw [← sinh_add_mul_sinh_sub u y]
    field_simp [hsy_ne, hb2_ne, he1, he2]
    linear_combination Real.sinh (u + y) * Real.sinh (u - y) * he_eq
  rw [hlhs, hrhs]
  have hmid : (2 * Real.cosh (3 * x) + 1) / 3 ≤
      (Real.sinh u ^ 2 - Real.sinh y ^ 2) / ((b ^ 2 - 1) * Real.sinh y ^ 2) := by
    have h3x : 3 * x = u := by dsimp [x]; ring
    rw [h3x]
    have hsy_pos : 0 < Real.sinh y := sinh_pos_of_pos hy
    have hden_pos : 0 < (b ^ 2 - 1) * Real.sinh y ^ 2 := by
      have : 0 < b ^ 2 - 1 := by nlinarith
      positivity
    rw [le_div_iff₀ hden_pos]
    have hkey := rhs_ge_b2 hy hyu
    have hby : u ^ 2 - y ^ 2 = (b ^ 2 - 1) * y ^ 2 := by dsimp [u]; ring
    rw [hby] at hkey
    have hy2 : 0 < y ^ 2 := sq_pos_of_pos hy
    have heq_lhs :
        ((2 * Real.cosh u + 1) / 3 * ((b ^ 2 - 1) * Real.sinh y ^ 2)) * y ^ 2 =
        (2 * Real.cosh u + 1) / 3 * ((b ^ 2 - 1) * y ^ 2) * Real.sinh y ^ 2 := by ring
    have hkey' : ((2 * Real.cosh u + 1) / 3 * ((b ^ 2 - 1) * Real.sinh y ^ 2)) * y ^ 2 ≤
        (Real.sinh u ^ 2 - Real.sinh y ^ 2) * y ^ 2 := by
      rw [heq_lhs]; exact hkey
    exact le_of_mul_le_mul_right hkey' hy2
  exact le_trans (lhs_le_b2 x) hmid

end OMA.R_mo_29233_R1_H2_R1_H2_R1.Aux

theorem OMA.solution : OMA.R_mo_29233_R1_H2_R1_H2_R1.H1 := by
  refine ⟨?_, ?_⟩
  · intro n hn r hr0 hr1
    simpa [pow_zero, one_mul] using
      OMA.R_mo_29233_R1_H2_R1_H2_R1.Aux.conjunct1 n hn r hr0 hr1
  · intro r b hr0 hr1 hb
    exact OMA.R_mo_29233_R1_H2_R1_H2_R1.Aux.conjunct2 r b hr0 hr1 hb
