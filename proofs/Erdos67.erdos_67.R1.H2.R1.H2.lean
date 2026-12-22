import OMAReductions.R_Erdos67_erdos_67_R1_H2_R1
-- Derived from the merged proof of Erdos67.erdos_67.R1.H2.

/-! Proof of `OMA.R_Erdos67_erdos_67_R1.H2` (Tao 2016, Section 4). -/

namespace E67H2
open Finset (Icc Ico Ioc mem_Icc mem_Ico mem_Ioc mem_range mem_filter sum_le_sum sum_congr sum_nonneg sum_add_distrib sum_sub_distrib sum_const mul_sum sum_mul sum_filter sum_union card_le_card sum_eq_zero sum_comm sum_insert mem_insert mem_union sum_map sum_div prod_congr prod_le_prod disjoint_left sum_le_sum_of_subset_of_nonneg sum_mul_sq_le_sq_mul_sq single_le_sum Icc_eq_empty sum_empty sum_image sum_nbij sum_attach mem_attach card_le_univ mem_univ add_sum_erase ne_of_mem_erase filter_subset sum_eq_single prod_eq_one sum_filter_add_sum_filter_not card_le_one image_subset_iff)

section
open Filter Finset Complex Real MeasureTheory
open scoped BigOperators Topology
lemma abel_sum_decreasing_weight {N : ℕ} (hN : 1 ≤ N) {c : ℕ → ℂ} {w : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hw_nn : ∀ n, 1 ≤ n → n ≤ N → 0 ≤ w n)
    (hw_anti : ∀ n, 1 ≤ n → n + 1 ≤ N → w (n + 1) ≤ w n)
    (hpart : ∀ m, 1 ≤ m → m ≤ N → ‖∑ n ∈ Icc 1 m, c n‖ ≤ B) :
    ‖∑ n ∈ Icc 1 N, c n * (w n : ℂ)‖ ≤ w 1 * B := by
  let S : ℕ → ℂ := fun m => ∑ n ∈ Icc 1 m, c n
  have habel : ∑ n ∈ Icc 1 N, c n * (w n : ℂ) =
      S N * (w N : ℂ) + ∑ m ∈ Icc 1 (N - 1), S m * ((w m - w (m + 1) : ℝ) : ℂ) := by
    clear hw_nn hw_anti hpart
    induction N, hN using Nat.le_induction with
    | base => simp [S]
    | succ M hM ih =>
      have h1 : Icc 1 (M + 1) = insert (M + 1) (Icc 1 M) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      have h2 : Icc 1 (M + 1 - 1) = insert M (Icc 1 (M - 1)) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      rw [h1, sum_insert (by simp), ih, h2, sum_insert (by simp; omega)]
      have hSM : S (M + 1) = S M + c (M + 1) := by
        dsimp [S]; rw [h1, sum_insert (by simp), add_comm]
      rw [hSM]
      push_cast
      ring
  rw [habel]
  have htele : w N + ∑ m ∈ Icc 1 (N - 1), (w m - w (m + 1)) = w 1 := by
    clear hw_nn hw_anti hpart habel
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ M hM ih =>
      have h2 : Icc 1 (M + 1 - 1) = insert M (Icc 1 (M - 1)) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      rw [h2, sum_insert (by simp; omega)]
      linarith
  calc ‖S N * (w N : ℂ) + ∑ m ∈ Icc 1 (N - 1), S m * ((w m - w (m + 1) : ℝ) : ℂ)‖
      ≤ ‖S N * (w N : ℂ)‖ + ‖∑ m ∈ Icc 1 (N - 1), S m * ((w m - w (m + 1) : ℝ) : ℂ)‖ :=
        norm_add_le _ _
    _ ≤ ‖S N‖ * w N + ∑ m ∈ Icc 1 (N - 1), ‖S m * ((w m - w (m + 1) : ℝ) : ℂ)‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_nn N hN le_rfl)]
        gcongr; exact norm_sum_le _ _
    _ ≤ B * w N + ∑ m ∈ Icc 1 (N - 1), B * (w m - w (m + 1)) := by
        have h1 : ‖S N‖ * w N ≤ B * w N :=
          mul_le_mul_of_nonneg_right (hpart N hN le_rfl) (hw_nn N hN le_rfl)
        have h2 : ∑ m ∈ Icc 1 (N - 1), ‖S m * ((w m - w (m + 1) : ℝ) : ℂ)‖ ≤
            ∑ m ∈ Icc 1 (N - 1), B * (w m - w (m + 1)) := by
          refine sum_le_sum fun m hm => ?_
          rw [mem_Icc] at hm
          have hdiff : 0 ≤ w m - w (m + 1) := sub_nonneg.mpr (hw_anti m hm.1 (by omega))
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hdiff]
          exact mul_le_mul_of_nonneg_right (hpart m hm.1 (by omega)) hdiff
        linarith
    _ = B * (w N + ∑ m ∈ Icc 1 (N - 1), (w m - w (m + 1))) := by
        rw [← mul_sum]; ring
    _ = w 1 * B := by rw [htele, mul_comm]
lemma dirichlet_norm_eq_one_of_isUnit {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {x : ZMod q} (hx : IsUnit x) : ‖χ x‖ = 1 := by
  obtain ⟨u, rfl⟩ := hx
  have hord : u ^ Fintype.card (ZMod q)ˣ = 1 := pow_card_eq_one
  have h1 : χ (u : ZMod q) ^ Fintype.card (ZMod q)ˣ = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, hord, Units.val_one, map_one]
  have h2 : ‖χ (u : ZMod q)‖ ^ Fintype.card (ZMod q)ˣ = 1 := by
    rw [← norm_pow, h1, norm_one]
  have hpos : 0 < Fintype.card (ZMod q)ˣ := Fintype.card_pos
  have hnn : 0 ≤ ‖χ (u : ZMod q)‖ := norm_nonneg _
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : ‖χ (u : ZMod q)‖ ^ Fintype.card (ZMod q)ˣ < 1 ^ Fintype.card (ZMod q)ˣ :=
      pow_lt_pow_left₀ hlt hnn hpos.ne'
    rw [one_pow] at this; linarith
  · have : (1 : ℝ) ^ Fintype.card (ZMod q)ˣ < ‖χ (u : ZMod q)‖ ^ Fintype.card (ZMod q)ˣ :=
      pow_lt_pow_left₀ hgt (by norm_num) hpos.ne'
    rw [one_pow] at this; linarith
lemma dirichlet_norm_le_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (x : ZMod q) :
    ‖χ x‖ ≤ 1 := by
  by_cases hu : IsUnit x
  · exact (dirichlet_norm_eq_one_of_isUnit χ hu).le
  · rw [MulChar.map_nonunit _ hu, norm_zero]; norm_num
lemma harmonic_sum_le_log_add_one (N : ℕ) :
    ∑ n ∈ Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ Real.log (max 1 (N : ℝ)) + 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    cases N with
    | zero => simp
    | succ M =>
      have hIcc : Icc 1 (M + 2) = insert (M + 2) (Icc 1 (M + 1)) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, sum_insert (by simp)]
      have h1 : max (1 : ℝ) ((M + 1 : ℕ) : ℝ) = ((M + 1 : ℕ) : ℝ) :=
        max_eq_right (by exact_mod_cast (by omega : 1 ≤ M + 1))
      have h2 : max (1 : ℝ) ((M + 2 : ℕ) : ℝ) = ((M + 2 : ℕ) : ℝ) :=
        max_eq_right (by exact_mod_cast (by omega : 1 ≤ M + 2))
      rw [h1] at ih
      rw [h2]
      have hlog_step : (1 : ℝ) / ((M + 2 : ℕ) : ℝ) ≤
          Real.log ((M + 2 : ℕ) : ℝ) - Real.log ((M + 1 : ℕ) : ℝ) := by
        have hpos1 : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
        have hpos2 : (0 : ℝ) < ((M + 2 : ℕ) : ℝ) := by positivity
        rw [← Real.log_div hpos2.ne' hpos1.ne']
        have hdiv : ((M + 1 : ℕ) : ℝ) / ((M + 2 : ℕ) : ℝ) = 1 - 1 / ((M + 2 : ℕ) : ℝ) := by
          have hc : ((M + 2 : ℕ) : ℝ) = ((M + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
          field_simp [hpos2.ne']; linarith
        have hlog_le := Real.log_le_sub_one_of_pos (div_pos hpos1 hpos2)
        have hneg : Real.log (((M + 2 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) =
            -Real.log (((M + 1 : ℕ) : ℝ) / ((M + 2 : ℕ) : ℝ)) := by
          rw [← Real.log_inv, inv_div]
        rw [hneg]
        linarith [hdiv, hlog_le]
      linarith
end

section
open Filter Finset Complex Real MeasureTheory
open scoped BigOperators Topology
private lemma sum_union_le_add {α : Type*} [DecidableEq α] {s t : Finset α} {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s ∩ t, f x := sum_nonneg fun x _ => hf x
  linarith
private lemma sum_biUnion_le_sum {α β : Type*} [DecidableEq β] {s : Finset α} {t : α → Finset β}
    {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, sum_insert ha]
    exact (sum_union_le_add hf).trans (add_le_add le_rfl ih)
lemma theta_dyadic_card_le {j : ℕ} (hj : 1 ≤ j) :
    (((Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card : ℝ) ≤
      (4 : ℝ) * (2 : ℝ) ^ j / (j : ℝ) := by
  have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have htheta_ub := Chebyshev.theta_le_log4_mul_x (x := ((2 ^ (j + 1) : ℕ) : ℝ)) (Nat.cast_nonneg _)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have htheta_lb : (((Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card : ℝ) *
      ((j : ℝ) * Real.log 2) ≤ Chebyshev.theta ((2 ^ (j + 1) : ℕ) : ℝ) := by
    unfold Chebyshev.theta
    have hsub : (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime ⊆
        (Finset.Iic ⌊((2 ^ (j + 1) : ℕ) : ℝ)⌋₊).filter Nat.Prime := by
      intro p hp
      simp only [mem_filter, mem_Ioc, Finset.mem_Iic, Nat.floor_natCast] at hp ⊢
      exact ⟨hp.1.2, hp.2⟩
    have hle1 : ∑ p ∈ (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, Real.log (p : ℝ) ≤
        ∑ p ∈ (Finset.Iic ⌊((2 ^ (j + 1) : ℕ) : ℝ)⌋₊).filter Nat.Prime, Real.log (p : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
        Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_le)
    have hle2 : (((Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card : ℝ) * ((j : ℝ) * Real.log 2) ≤
        ∑ p ∈ (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, Real.log (p : ℝ) := by
      calc (((Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card : ℝ) * ((j : ℝ) * Real.log 2)
          = ∑ _p ∈ (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, ((j : ℝ) * Real.log 2) := by simp
        _ ≤ ∑ p ∈ (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, Real.log (p : ℝ) := by
            refine sum_le_sum fun p hp => ?_
            have hp_gt : ((2 ^ j : ℕ) : ℝ) < (p : ℝ) := by
              exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).1
            have hlog_pow : (j : ℝ) * Real.log 2 = Real.log ((2 ^ j : ℕ) : ℝ) := by
              push_cast; rw [Real.log_pow]
            rw [hlog_pow]
            exact Real.log_le_log (by positivity) hp_gt.le
    exact hle2.trans hle1
  have hcomb : (((Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card : ℝ) * ((j : ℝ) * Real.log 2) ≤
      (2 * Real.log 2) * (2 * (2 : ℝ) ^ j) := by
    have hcast : ((2 ^ (j + 1) : ℕ) : ℝ) = 2 * (2 : ℝ) ^ j := by
      rw [pow_succ]; push_cast; ring
    rw [hlog4, hcast] at htheta_ub
    rw [hcast] at htheta_lb
    linarith
  rw [le_div_iff₀ hjpos]
  nlinarith [hlog2_pos]
lemma sum_inv_primes_le {X : ℕ} (hX : 3 ≤ X) :
    ∑ p ∈ (Icc 1 X).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      20 * Real.log (Real.log (X : ℝ)) + 20 := by
  let J : ℕ := Nat.clog 2 X
  have hX_le : X ≤ 2 ^ J := Nat.le_pow_clog (by norm_num) X
  have hJ1 : 1 ≤ J := by
    have : 1 ≤ Nat.clog 2 2 := by decide
    exact this.trans (Nat.clog_mono_right 2 (by omega))
  have hsub : (Icc 1 X).filter Nat.Prime ⊆
      ({2} : Finset ℕ) ∪ (Ico 1 J).biUnion (fun j => (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime) := by
    intro p hp
    simp only [mem_filter, mem_Icc, mem_union, Finset.mem_singleton,
      Finset.mem_biUnion, mem_Ico, mem_Ioc] at hp ⊢
    by_cases hp2 : p = 2
    · exact Or.inl hp2
    · right
      have hp3 : 3 ≤ p := by have := hp.2.two_le; omega
      let j := Nat.clog 2 p - 1
      have hclog_ge2 : 2 ≤ Nat.clog 2 p := by
        have : 2 ≤ Nat.clog 2 3 := by decide
        exact this.trans (Nat.clog_mono_right 2 hp3)
      have hj1 : 1 ≤ j := by omega
      have hjJ : j < J := by
        have : Nat.clog 2 p ≤ J := Nat.clog_mono_right 2 hp.1.2
        omega
      refine ⟨j, ⟨hj1, hjJ⟩, ⟨?_, ?_⟩, hp.2⟩
      · exact Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
      · have heq : j + 1 = Nat.clog 2 p := by omega
        rw [heq]; exact Nat.le_pow_clog (by norm_num) p
  have hsum_le : ∑ p ∈ (Icc 1 X).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      1 / 2 + ∑ j ∈ Ico 1 J,
        ∑ p ∈ (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    calc ∑ p ∈ (Icc 1 X).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ ({2} : Finset ℕ) ∪ (Ico 1 J).biUnion
            (fun j => (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime), (1 : ℝ) / (p : ℝ) :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ (∑ p ∈ ({2} : Finset ℕ), (1 : ℝ) / (p : ℝ)) +
          ∑ p ∈ (Ico 1 J).biUnion
            (fun j => (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime), (1 : ℝ) / (p : ℝ) :=
          sum_union_le_add (fun _ => by positivity)
      _ ≤ 1 / 2 + ∑ j ∈ Ico 1 J,
            ∑ p ∈ (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
          simp only [Finset.sum_singleton, Nat.cast_ofNat]
          gcongr
          exact sum_biUnion_le_sum (fun _ => by positivity)
  have hblock : ∀ j ∈ Ico 1 J,
      ∑ p ∈ (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤ 4 / (j : ℝ) := by
    intro j hj
    rw [mem_Ico] at hj
    have h2j : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    calc ∑ p ∈ (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
        ≤ ∑ _p ∈ (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (1 : ℝ) / ((2 : ℝ) ^ j) := by
          refine sum_le_sum fun p hp => ?_
          have hp_gt : (2 : ℝ) ^ j < (p : ℝ) := by
            exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).1
          exact one_div_le_one_div_of_le h2j hp_gt.le
      _ = (((Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card : ℝ) / ((2 : ℝ) ^ j) := by
          simp [div_eq_mul_inv]
      _ ≤ ((4 : ℝ) * (2 : ℝ) ^ j / (j : ℝ)) / ((2 : ℝ) ^ j) :=
          div_le_div_of_nonneg_right (theta_dyadic_card_le hj.1) h2j.le
      _ = 4 / (j : ℝ) := by field_simp [h2j.ne']
  have hharm : ∑ j ∈ Ico 1 J, (4 : ℝ) / (j : ℝ) ≤ 4 * (Real.log (max 1 ((J : ℝ))) + 1) := by
    have hsubI : Ico 1 J ⊆ Icc 1 J := fun j hj => by
      simp only [mem_Ico, mem_Icc] at hj ⊢; omega
    calc ∑ j ∈ Ico 1 J, (4 : ℝ) / (j : ℝ)
        ≤ ∑ j ∈ Icc 1 J, (4 : ℝ) / (j : ℝ) :=
          sum_le_sum_of_subset_of_nonneg hsubI (fun _ _ _ => by positivity)
      _ = 4 * ∑ j ∈ Icc 1 J, (1 : ℝ) / (j : ℝ) := by
          rw [mul_sum]; refine sum_congr rfl fun j _ => by ring
      _ ≤ 4 * (Real.log (max 1 (J : ℝ)) + 1) :=
          mul_le_mul_of_nonneg_left (harmonic_sum_le_log_add_one J) (by norm_num)
  have hlogX_ge1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by
    have h3 : Real.exp 1 ≤ (X : ℝ) := by
      have he := Real.exp_one_lt_d9
      have hX3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
      linarith
    have := Real.log_le_log (Real.exp_pos 1) h3
    rwa [Real.log_exp] at this
  have hJ_le : (J : ℝ) ≤ 4 * Real.log (X : ℝ) := by
    have h2 : 2 ^ (J - 1) < X := Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
    have h2R : (2 : ℝ) ^ (J - 1) < (X : ℝ) := by exact_mod_cast h2
    have hlog := Real.log_lt_log (by positivity) h2R
    rw [Real.log_pow] at hlog
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hJsub : ((J - 1 : ℕ) : ℝ) = (J : ℝ) - 1 := by rw [Nat.cast_sub hJ1, Nat.cast_one]
    rw [hJsub] at hlog
    nlinarith
  have hmaxJ : max 1 (J : ℝ) = (J : ℝ) := max_eq_right (by exact_mod_cast hJ1)
  have hlogJ : Real.log (max 1 (J : ℝ)) ≤ Real.log 4 + Real.log (Real.log (X : ℝ)) := by
    rw [hmaxJ]
    calc Real.log (J : ℝ) ≤ Real.log (4 * Real.log (X : ℝ)) :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < J)) hJ_le
      _ = Real.log 4 + Real.log (Real.log (X : ℝ)) := Real.log_mul (by norm_num) (by linarith)
  have hlog4 : Real.log 4 ≤ 2 := by
    have h1 : (4 : ℝ) ≤ Real.exp 2 := by
      have := Real.add_one_le_exp (1 : ℝ)
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos (1 : ℝ)]
    have := Real.log_le_log (by norm_num) h1
    rwa [Real.log_exp] at this
  have hloglog_nn : 0 ≤ Real.log (Real.log (X : ℝ)) := Real.log_nonneg hlogX_ge1
  have hsum_blk : ∑ j ∈ Ico 1 J,
      ∑ p ∈ (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      ∑ j ∈ Ico 1 J, (4 : ℝ) / (j : ℝ) := sum_le_sum hblock
  linarith
lemma summable_primes_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-σ)) := by
  have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) := by
    simpa [Real.rpow_neg (Nat.cast_nonneg _)] using (Real.summable_nat_rpow_inv.mpr hσ)
  exact h1.comp_injective Subtype.val_injective
lemma tsum_primes_gt_rpow_le {Y : ℕ} (hY : 3 ≤ Y) :
    ∑' p : Nat.Primes,
      (if (p : ℕ) ≤ Y then (0 : ℝ) else ((p : ℕ) : ℝ) ^ (-(1 + 1 / Real.log (Y : ℝ)))) ≤ 20 := by
  have hlogY_ge1 : (1 : ℝ) ≤ Real.log (Y : ℝ) := by
    have h3 : Real.exp 1 ≤ (Y : ℝ) := by
      have := Real.exp_one_lt_d9
      have : (3 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
      linarith
    have := Real.log_le_log (Real.exp_pos 1) h3
    rwa [Real.log_exp] at this
  have hlogY_pos : 0 < Real.log (Y : ℝ) := by linarith
  let σ : ℝ := 1 + 1 / Real.log (Y : ℝ)
  have hσ : 1 < σ := by dsimp [σ]; linarith [show (0 : ℝ) < 1 / Real.log (Y : ℝ) by positivity]
  have hfin : ∀ F : Finset Nat.Primes,
      ∑ p ∈ F, (if (p : ℕ) ≤ Y then (0 : ℝ) else ((p : ℕ) : ℝ) ^ (-σ)) ≤ 20 := by
    intro F
    let M : ℕ := F.sup (fun p => (p : ℕ)) + 1
    let K : ℕ := Nat.clog 2 M + 1
    have hK_pow : ∀ p ∈ F, (p : ℕ) ≤ 2 ^ K * Y := by
      intro p hp
      have h1 : (p : ℕ) ≤ M := Nat.le_succ_of_le (Finset.le_sup (f := fun p : Nat.Primes => (p : ℕ)) hp)
      have h2 : M ≤ 2 ^ (Nat.clog 2 M) := Nat.le_pow_clog (by norm_num) M
      have h3 : 2 ^ (Nat.clog 2 M) ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) (by omega)
      nlinarith
    have hle_nat : ∑ p ∈ F, (if (p : ℕ) ≤ Y then (0 : ℝ) else ((p : ℕ) : ℝ) ^ (-σ)) ≤
        ∑ p ∈ (Ioc Y (2 ^ K * Y)).filter Nat.Prime, (p : ℝ) ^ (-σ) := by
      rw [← Finset.sum_filter_not_add_sum_filter F (fun p : Nat.Primes => (p : ℕ) ≤ Y)]
      have hzero : ∑ p ∈ F.filter (fun p : Nat.Primes => (p : ℕ) ≤ Y),
          (if (p : ℕ) ≤ Y then (0 : ℝ) else ((p : ℕ) : ℝ) ^ (-σ)) = 0 :=
        sum_eq_zero fun p hp => if_pos (mem_filter.mp hp).2
      rw [hzero, add_zero]
      have hrew : ∑ p ∈ F.filter (fun p : Nat.Primes => ¬ (p : ℕ) ≤ Y),
          (if (p : ℕ) ≤ Y then (0 : ℝ) else ((p : ℕ) : ℝ) ^ (-σ)) =
          ∑ p ∈ F.filter (fun p : Nat.Primes => ¬ (p : ℕ) ≤ Y), ((p : ℕ) : ℝ) ^ (-σ) :=
        sum_congr rfl fun p hp => if_neg (mem_filter.mp hp).2
      rw [hrew]
      have himg : ∑ p ∈ F.filter (fun p : Nat.Primes => ¬ (p : ℕ) ≤ Y), ((p : ℕ) : ℝ) ^ (-σ) =
          ∑ n ∈ (F.filter (fun p : Nat.Primes => ¬ (p : ℕ) ≤ Y)).image (fun p : Nat.Primes => (p : ℕ)),
            (n : ℝ) ^ (-σ) := by
        symm
        exact sum_image (f := fun n : ℕ => (n : ℝ) ^ (-σ))
          (fun _ _ _ _ h => Subtype.ext h)
      rw [himg]
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨p, hp, rfl⟩
      rw [mem_filter] at hp
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, hK_pow p hp.1⟩, p.prop⟩
    have hpart : (Ioc Y (2 ^ K * Y)).filter Nat.Prime ⊆
        (Finset.range K).biUnion (fun j => (Ioc (2 ^ j * Y) (2 ^ (j + 1) * Y)).filter Nat.Prime) := by
      intro p hp
      simp only [mem_filter, mem_Ioc, Finset.mem_biUnion, mem_range] at hp ⊢
      let q0 := (p - 1) / Y
      have hq0_ge1 : 1 ≤ q0 := by dsimp [q0]; rw [Nat.le_div_iff_mul_le (by omega)]; omega
      let j := Nat.log 2 q0
      have hj_pow : 2 ^ j ≤ q0 := Nat.pow_log_le_self 2 (by omega)
      have hj_lt : q0 < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) q0
      have hj_lt_K : j < K := by
        by_contra hge; push Not at hge
        have h1 : 2 ^ K ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hge
        have h2 : 2 ^ K * Y ≤ q0 * Y := Nat.mul_le_mul_right Y (h1.trans hj_pow)
        have h3 : q0 * Y ≤ p - 1 := Nat.div_mul_le_self (p - 1) Y
        omega
      refine ⟨j, hj_lt_K, ⟨?_, ?_⟩, hp.2⟩
      · have h1 : 2 ^ j * Y ≤ q0 * Y := Nat.mul_le_mul_right Y hj_pow
        have h2 : q0 * Y ≤ p - 1 := Nat.div_mul_le_self (p - 1) Y
        omega
      · have h1 : p - 1 < (q0 + 1) * Y := by
          have := Nat.lt_mul_div_succ (p - 1) (by omega : 0 < Y); rw [mul_comm] at this; exact this
        have h2 : (q0 + 1) * Y ≤ 2 ^ (j + 1) * Y := Nat.mul_le_mul_right Y (by omega)
        omega
    have hblk : ∀ j ∈ Finset.range K,
        ∑ p ∈ (Ioc (2 ^ j * Y) (2 ^ (j + 1) * Y)).filter Nat.Prime, (p : ℝ) ^ (-σ) ≤
          (4 / (Real.exp 1 * Real.log (Y : ℝ))) * (2 ^ (-(1 / Real.log (Y : ℝ)))) ^ j := by
      intro j _
      have h2jY_pos : (0 : ℝ) < (2 : ℝ) ^ j * (Y : ℝ) := by positivity
      have htheta := Chebyshev.theta_le_log4_mul_x (x := ((2 ^ (j + 1) * Y : ℕ) : ℝ)) (Nat.cast_nonneg _)
      have hcard_le : (((Ioc (2 ^ j * Y) (2 ^ (j + 1) * Y)).filter Nat.Prime).card : ℝ) ≤
          (4 * (2 : ℝ) ^ j * (Y : ℝ)) / Real.log (Y : ℝ) := by
        have hlb : (((Ioc (2 ^ j * Y) (2 ^ (j + 1) * Y)).filter Nat.Prime).card : ℝ) * Real.log (Y : ℝ) ≤
            Chebyshev.theta ((2 ^ (j + 1) * Y : ℕ) : ℝ) := by
          unfold Chebyshev.theta
          have hsub : (Ioc (2 ^ j * Y) (2 ^ (j + 1) * Y)).filter Nat.Prime ⊆
              (Finset.Iic ⌊((2 ^ (j + 1) * Y : ℕ) : ℝ)⌋₊).filter Nat.Prime := by
            intro p hp
            simp only [mem_filter, mem_Ioc, Finset.mem_Iic, Nat.floor_natCast] at hp ⊢
            exact ⟨hp.1.2, hp.2⟩
          calc (((Ioc (2 ^ j * Y) (2 ^ (j + 1) * Y)).filter Nat.Prime).card : ℝ) * Real.log (Y : ℝ)
              = ∑ _p ∈ (Ioc (2 ^ j * Y) (2 ^ (j + 1) * Y)).filter Nat.Prime, Real.log (Y : ℝ) := by simp
            _ ≤ ∑ p ∈ (Ioc (2 ^ j * Y) (2 ^ (j + 1) * Y)).filter Nat.Prime, Real.log (p : ℝ) := by
                refine sum_le_sum fun p hp => ?_
                have hp_gt : (Y : ℝ) < (p : ℝ) := by
                  have h1 : Y ≤ 2 ^ j * Y := Nat.le_mul_of_pos_left Y (by positivity)
                  have h2 : 2 ^ j * Y < p := (mem_Ioc.mp (mem_filter.mp hp).1).1
                  exact_mod_cast (by omega : Y < p)
                exact Real.log_le_log (by positivity) hp_gt.le
            _ ≤ ∑ p ∈ (Finset.Iic ⌊((2 ^ (j + 1) * Y : ℕ) : ℝ)⌋₊).filter Nat.Prime, Real.log (p : ℝ) :=
                sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
                  Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_le)
        have hlog4_le2 : Real.log 4 ≤ 2 := by
          have h1 : (4 : ℝ) ≤ Real.exp 2 := by
            have := Real.add_one_le_exp (1 : ℝ)
            rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
            nlinarith [Real.exp_pos (1 : ℝ)]
          have := Real.log_le_log (by norm_num) h1
          rwa [Real.log_exp] at this
        have hcast : ((2 ^ (j + 1) * Y : ℕ) : ℝ) = 2 * (2 : ℝ) ^ j * (Y : ℝ) := by
          rw [pow_succ]; push_cast; ring
        rw [hcast] at htheta hlb
        rw [le_div_iff₀ hlogY_pos]
        nlinarith [hlb, htheta, hlog4_le2]
      have hterm_le : ∀ p ∈ (Ioc (2 ^ j * Y) (2 ^ (j + 1) * Y)).filter Nat.Prime,
          (p : ℝ) ^ (-σ) ≤ ((2 : ℝ) ^ j * (Y : ℝ)) ^ (-σ) := by
        intro p hp
        have hp_gt : (2 : ℝ) ^ j * (Y : ℝ) < (p : ℝ) := by
          exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).1
        exact Real.rpow_le_rpow_of_nonpos h2jY_pos hp_gt.le (by linarith)
      have hpow_simp : ((2 : ℝ) ^ j * (Y : ℝ)) ^ (-σ) =
          (1 / ((2 : ℝ) ^ j * (Y : ℝ))) * (1 / Real.exp 1) * (2 ^ (-(1 / Real.log (Y : ℝ)))) ^ j := by
        dsimp [σ]
        rw [show -(1 + 1 / Real.log (Y : ℝ)) = -1 + (-(1 / Real.log (Y : ℝ))) by ring,
          Real.rpow_add h2jY_pos, Real.rpow_neg_one, Real.mul_rpow (by positivity) (by positivity)]
        have hY_exp : (Y : ℝ) ^ (-(1 / Real.log (Y : ℝ))) = 1 / Real.exp 1 := by
          rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (Y : ℝ))]
          have : Real.log (Y : ℝ) * -(1 / Real.log (Y : ℝ)) = -1 := by field_simp [hlogY_pos.ne']
          rw [this, Real.exp_neg, one_div]
        have h2_pow : ((2 : ℝ) ^ j) ^ (-(1 / Real.log (Y : ℝ))) = (2 ^ (-(1 / Real.log (Y : ℝ)))) ^ j := by
          rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_natCast (2 ^ (-(1 / Real.log (Y : ℝ)))) j,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          congr 1; ring
        rw [hY_exp, h2_pow, one_div]; ring
      calc ∑ p ∈ (Ioc (2 ^ j * Y) (2 ^ (j + 1) * Y)).filter Nat.Prime, (p : ℝ) ^ (-σ)
          ≤ ∑ _p ∈ (Ioc (2 ^ j * Y) (2 ^ (j + 1) * Y)).filter Nat.Prime, ((2 : ℝ) ^ j * (Y : ℝ)) ^ (-σ) :=
            sum_le_sum hterm_le
        _ = (((Ioc (2 ^ j * Y) (2 ^ (j + 1) * Y)).filter Nat.Prime).card : ℝ) *
              ((2 : ℝ) ^ j * (Y : ℝ)) ^ (-σ) := by simp
        _ ≤ ((4 * (2 : ℝ) ^ j * (Y : ℝ)) / Real.log (Y : ℝ)) *
              ((1 / ((2 : ℝ) ^ j * (Y : ℝ))) * (1 / Real.exp 1) * (2 ^ (-(1 / Real.log (Y : ℝ)))) ^ j) := by
            rw [hpow_simp]; exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = (4 / (Real.exp 1 * Real.log (Y : ℝ))) * (2 ^ (-(1 / Real.log (Y : ℝ)))) ^ j := by
            field_simp [h2jY_pos.ne', hlogY_pos.ne', (Real.exp_pos 1).ne']
    let r : ℝ := 2 ^ (-(1 / Real.log (Y : ℝ)))
    have hr_lt1 : r < 1 := by
      dsimp [r]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr (by positivity))
    have hr_nn : 0 ≤ r := by dsimp [r]; positivity
    have h1_sub_r : (1 / 4 : ℝ) / Real.log (Y : ℝ) ≤ 1 - r := by
      let u : ℝ := Real.log 2 / Real.log (Y : ℝ)
      have hu_pos : 0 < u := div_pos (Real.log_pos (by norm_num)) hlogY_pos
      have hu_le1 : u ≤ 1 := by
        dsimp [u]; rw [div_le_one hlogY_pos]; linarith [Real.log_two_lt_d9]
      have hr_eq : r = Real.exp (-u) := by
        dsimp [r, u]; rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
      have hexp_le : Real.exp (-u) ≤ 1 / (1 + u) := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp u])
      have h1u : u / 2 ≤ 1 - 1 / (1 + u) := by
        have h1 : 1 - 1 / (1 + u) = u / (1 + u) := by field_simp [(by linarith : 1 + u ≠ 0)]; ring
        rw [h1]; exact div_le_div_of_nonneg_left hu_pos.le (by linarith) (by linarith)
      have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hu_ge : (1 / 2 : ℝ) / Real.log (Y : ℝ) ≤ u :=
        div_le_div_of_nonneg_right hlog2_ge hlogY_pos.le
      have hdiv2 : (1 / 4 : ℝ) / Real.log (Y : ℝ) = ((1 / 2 : ℝ) / Real.log (Y : ℝ)) / 2 := by ring
      rw [hr_eq]; linarith
    have hgeom : ∑ j ∈ Finset.range K, r ^ j ≤ 1 / (1 - r) := by
      rw [geom_sum_eq hr_lt1.ne]
      have heq : (r ^ K - 1) / (r - 1) = (1 - r ^ K) / (1 - r) := by
        have hne : 1 - r ≠ 0 := by linarith
        field_simp [hne, (by linarith : r - 1 ≠ 0)]; ring
      rw [heq]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_nn K]) (by linarith)
    calc ∑ p ∈ F, (if (p : ℕ) ≤ Y then (0 : ℝ) else ((p : ℕ) : ℝ) ^ (-σ))
        ≤ ∑ p ∈ (Ioc Y (2 ^ K * Y)).filter Nat.Prime, (p : ℝ) ^ (-σ) := hle_nat
      _ ≤ ∑ p ∈ (Finset.range K).biUnion
            (fun j => (Ioc (2 ^ j * Y) (2 ^ (j + 1) * Y)).filter Nat.Prime), (p : ℝ) ^ (-σ) :=
          sum_le_sum_of_subset_of_nonneg hpart (fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ ≤ ∑ j ∈ Finset.range K,
            ∑ p ∈ (Ioc (2 ^ j * Y) (2 ^ (j + 1) * Y)).filter Nat.Prime, (p : ℝ) ^ (-σ) :=
          sum_biUnion_le_sum (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ ≤ ∑ j ∈ Finset.range K, (4 / (Real.exp 1 * Real.log (Y : ℝ))) * r ^ j :=
          sum_le_sum hblk
      _ = (4 / (Real.exp 1 * Real.log (Y : ℝ))) * ∑ j ∈ Finset.range K, r ^ j := (mul_sum _ _ _).symm
      _ ≤ (4 / (Real.exp 1 * Real.log (Y : ℝ))) * (1 / (1 - r)) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ ≤ (4 / (Real.exp 1 * Real.log (Y : ℝ))) * (1 / ((1 / 4 : ℝ) / Real.log (Y : ℝ))) :=
          mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) h1_sub_r) (by positivity)
      _ = 16 / Real.exp 1 := by field_simp [hlogY_pos.ne', (Real.exp_pos 1).ne']; ring
      _ ≤ 20 := by
          have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          rw [div_le_iff₀ (Real.exp_pos 1)]; linarith
  exact Real.tsum_le_of_sum_le (fun p => by split_ifs <;> positivity) hfin
lemma norm_inv_one_sub_ge_exp {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    Real.exp (w.re - ‖w‖ ^ 2) ≤ ‖(1 - w)⁻¹‖ := by
  have h1w_ne : 1 - w ≠ 0 := by
    intro h
    have : w = 1 := (sub_eq_zero.mp h).symm
    rw [this, norm_one] at hw; linarith
  have hsq : ‖1 - w‖ ^ 2 = 1 - 2 * w.re + ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub, neg_mul,
      mul_neg, neg_neg]
    ring
  have hexp_ge : ‖1 - w‖ ^ 2 ≤ Real.exp (-2 * w.re + ‖w‖ ^ 2) := by
    rw [hsq]; linarith [Real.add_one_le_exp (-2 * w.re + ‖w‖ ^ 2)]
  have hnorm_le : ‖1 - w‖ ≤ Real.exp (-w.re + ‖w‖ ^ 2 / 2) := by
    have h1 := Real.sqrt_le_sqrt hexp_ge
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_eq_rpow, ← Real.exp_mul] at h1
    convert h1 using 2; ring
  have hnorm_le2 : ‖1 - w‖ ≤ Real.exp (-(w.re - ‖w‖ ^ 2)) :=
    hnorm_le.trans (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖w‖]))
  rw [norm_inv]
  have hinv_eq : Real.exp (w.re - ‖w‖ ^ 2) = (Real.exp (-(w.re - ‖w‖ ^ 2)))⁻¹ := by
    rw [Real.exp_neg, inv_inv]
  rw [hinv_eq]
  exact inv_anti₀ (norm_pos_iff.mpr h1w_ne) hnorm_le2
lemma norm_inv_one_sub_le_exp {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖(1 - w)⁻¹‖ ≤ Real.exp (w.re + 2 * ‖w‖ ^ 2) := by
  have hre_le : w.re ≤ 1 / 2 := (Complex.re_le_norm w).trans hw
  have hre_ge : -(1 / 2 : ℝ) ≤ w.re := by linarith [(abs_le.mp ((Complex.abs_re_le_norm w).trans hw)).1]
  have h1_sub_re_pos : 0 < 1 - w.re := by linarith
  have hpoly : (1 : ℝ) ≤ (1 + w.re + 2 * w.re ^ 2) * (1 - w.re) := by
    have : (1 + w.re + 2 * w.re ^ 2) * (1 - w.re) - 1 = w.re ^ 2 * (1 - 2 * w.re) := by ring
    nlinarith [sq_nonneg w.re]
  have hexp_ge : 1 ≤ Real.exp (w.re + 2 * w.re ^ 2) * (1 - w.re) := by
    have h1 := Real.add_one_le_exp (w.re + 2 * w.re ^ 2); nlinarith
  have h1w_ge : Real.exp (-(w.re + 2 * ‖w‖ ^ 2)) ≤ ‖1 - w‖ := by
    have hre_sq : w.re ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [← sq_abs w.re]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm w) 2
    have h1 : Real.exp (-(w.re + 2 * ‖w‖ ^ 2)) ≤ Real.exp (-(w.re + 2 * w.re ^ 2)) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-(w.re + 2 * w.re ^ 2)) ≤ 1 - w.re := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) h1_sub_re_pos,
        inv_le_iff_one_le_mul₀' h1_sub_re_pos]
      linarith
    have h3 : 1 - w.re ≤ ‖1 - w‖ := by
      have : (1 - w).re = 1 - w.re := by simp
      rw [← this]; exact Complex.re_le_norm _
    exact h1.trans (h2.trans h3)
  rw [norm_inv]
  have := inv_anti₀ (Real.exp_pos _) h1w_ge
  rwa [Real.exp_neg, inv_inv] at this
lemma tsum_primes_inv_sq_le_two :
    ∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-2 : ℝ) ≤ 2 := by
  refine Real.tsum_le_of_sum_le (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) fun F => ?_
  let M : ℕ := F.sup (fun p => (p : ℕ)) + 2
  have himg : ∑ p ∈ F, ((p : ℕ) : ℝ) ^ (-2 : ℝ) =
      ∑ n ∈ F.image (fun p : Nat.Primes => (p : ℕ)), (n : ℝ) ^ (-2 : ℝ) := by
    symm
    exact sum_image (f := fun n : ℕ => (n : ℝ) ^ (-2 : ℝ))
      (fun _ _ _ _ h => Subtype.ext h)
  rw [himg]
  have hsub : F.image (fun p : Nat.Primes => (p : ℕ)) ⊆ Icc 2 M := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨p, hp, rfl⟩
    exact mem_Icc.mpr ⟨p.prop.two_le, le_trans (Finset.le_sup (f := fun p : Nat.Primes => (p : ℕ)) hp) (by omega)⟩
  calc ∑ n ∈ F.image (fun p : Nat.Primes => (p : ℕ)), (n : ℝ) ^ (-2 : ℝ)
      ≤ ∑ n ∈ Icc 2 M, (n : ℝ) ^ (-2 : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ ≤ ∑ n ∈ Icc 2 M, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := by
        refine sum_le_sum fun n hn => ?_
        rw [mem_Icc] at hn
        have hn1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
        have hn2 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hpow : (n : ℝ) ^ (-2 : ℝ) = 1 / (n : ℝ) ^ 2 := by
          rw [Real.rpow_neg hn2.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
        rw [hpow]
        have hdiff : 1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ) = 1 / (((n - 1 : ℕ) : ℝ) * (n : ℝ)) := by
          have hs : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
          field_simp [hn1.ne', hn2.ne']; linarith
        rw [hdiff]
        exact one_div_le_one_div_of_le (by positivity)
          (by nlinarith [show ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) by exact_mod_cast Nat.sub_le n 1])
    _ = 1 - 1 / (M : ℝ) := by
        have htele : ∀ K : ℕ, 2 ≤ K →
            ∑ n ∈ Icc 2 K, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) = 1 - 1 / (K : ℝ) := by
          intro K hK
          induction K, hK using Nat.le_induction with
          | base => simp
          | succ m hm ih =>
            have hIcc : Icc 2 (m + 1) = insert (m + 1) (Icc 2 m) := by
              ext k; simp only [mem_Icc, mem_insert]; omega
            rw [hIcc, sum_insert (by simp), ih]
            simp only [Nat.add_sub_cancel]; ring
        exact htele M (by omega)
    _ ≤ 2 := by linarith [show (0 : ℝ) ≤ 1 / (M : ℝ) by positivity]
lemma euler_norm_bounds {f : ℕ →*₀ ℂ} {σ : ℝ} (hσ : 1 < σ)
    (hbd : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ (n : ℝ) ^ (-σ)) :
    Real.exp ((∑' p : Nat.Primes, (f p).re) - 2) ≤ ‖∑' n : ℕ, f n‖ ∧
    ‖∑' n : ℕ, f n‖ ≤ Real.exp ((∑' p : Nat.Primes, (f p).re) + 4) := by
  have hsum_f : Summable (fun n => ‖f n‖) := by
    have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) := by
      simpa [Real.rpow_neg (Nat.cast_nonneg _)] using (Real.summable_nat_rpow_inv.mpr hσ)
    refine h1.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp [map_zero, Real.zero_rpow (by linarith : -σ ≠ 0)]
    · exact hbd n (by omega)
  have heuler := EulerProduct.eulerProduct_completely_multiplicative hsum_f
  have hfp_half : ∀ p : Nat.Primes, ‖f p‖ ≤ 1 / 2 := by
    intro p
    have hp2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.prop.two_le
    calc ‖f p‖ ≤ ((p : ℕ) : ℝ) ^ (-σ) := hbd p p.prop.one_le
      _ ≤ (2 : ℝ) ^ (-σ) := Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
      _ ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 / 2 := by rw [Real.rpow_neg_one, one_div]
  have hprod_bounds : ∀ N : ℕ,
      Real.exp ((∑ p ∈ N.primesBelow, (f p).re) - 2) ≤ ‖∏ p ∈ N.primesBelow, (1 - f p)⁻¹‖ ∧
      ‖∏ p ∈ N.primesBelow, (1 - f p)⁻¹‖ ≤ Real.exp ((∑ p ∈ N.primesBelow, (f p).re) + 4) := by
    intro N
    rw [norm_prod]
    have hsq_le2 : ∑ p ∈ N.primesBelow, ‖f p‖ ^ 2 ≤ 2 := by
      have hsub : ∑ p ∈ N.primesBelow, ‖f p‖ ^ 2 ≤ ∑ p ∈ N.primesBelow, ((p : ℕ) : ℝ) ^ (-2 : ℝ) := by
        refine sum_le_sum fun p hp => ?_
        have hp_p := Nat.prime_of_mem_primesBelow hp
        have h1 : ‖f p‖ ≤ (p : ℝ) ^ (-1 : ℝ) :=
          (hbd p hp_p.one_le).trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp_p.one_le) (by linarith))
        have h2 : ((p : ℝ) ^ (-1 : ℝ)) ^ 2 = (p : ℝ) ^ (-2 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
        rw [← h2]; exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hlift : ∑ p ∈ N.primesBelow, ((p : ℕ) : ℝ) ^ (-2 : ℝ) ≤
          ∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-2 : ℝ) := by
        let S : Finset Nat.Primes := N.primesBelow.attach.map
          ⟨fun p => ⟨p.1, Nat.prime_of_mem_primesBelow p.2⟩,
           fun _ _ h => Subtype.ext (by injection h)⟩
        have heqS : ∑ p ∈ S, ((p : ℕ) : ℝ) ^ (-2 : ℝ) = ∑ p ∈ N.primesBelow, ((p : ℕ) : ℝ) ^ (-2 : ℝ) := by
          rw [sum_map]
          exact sum_attach N.primesBelow (fun p => ((p : ℕ) : ℝ) ^ (-2 : ℝ))
        rw [← heqS]
        exact Summable.sum_le_tsum S (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) (summable_primes_rpow (by norm_num))
      exact hsub.trans (hlift.trans tsum_primes_inv_sq_le_two)
    constructor
    · calc Real.exp ((∑ p ∈ N.primesBelow, (f p).re) - 2)
          ≤ Real.exp (∑ p ∈ N.primesBelow, ((f p).re - ‖f p‖ ^ 2)) := by
            rw [sum_sub_distrib]; exact Real.exp_le_exp.mpr (by linarith)
        _ = ∏ p ∈ N.primesBelow, Real.exp ((f p).re - ‖f p‖ ^ 2) := Real.exp_sum _ _
        _ ≤ ∏ p ∈ N.primesBelow, ‖(1 - f p)⁻¹‖ :=
            prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun p hp =>
              norm_inv_one_sub_ge_exp (hfp_half ⟨p, Nat.prime_of_mem_primesBelow hp⟩)
    · calc ∏ p ∈ N.primesBelow, ‖(1 - f p)⁻¹‖
          ≤ ∏ p ∈ N.primesBelow, Real.exp ((f p).re + 2 * ‖f p‖ ^ 2) :=
            prod_le_prod (fun _ _ => norm_nonneg _) fun p hp =>
              norm_inv_one_sub_le_exp (hfp_half ⟨p, Nat.prime_of_mem_primesBelow hp⟩)
        _ = Real.exp (∑ p ∈ N.primesBelow, ((f p).re + 2 * ‖f p‖ ^ 2)) := (Real.exp_sum _ _).symm
        _ ≤ Real.exp ((∑ p ∈ N.primesBelow, (f p).re) + 4) := by
            rw [sum_add_distrib, ← mul_sum]
            exact Real.exp_le_exp.mpr (by linarith)
  have htend_re : Tendsto (fun N : ℕ => ∑ p ∈ N.primesBelow, (f p).re) atTop
      (𝓝 (∑' p : Nat.Primes, (f p).re)) := by
    have hsum_nat : Summable (fun n : ℕ => if n.Prime then (f n).re else 0) := by
      have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) := by
        simpa [Real.rpow_neg (Nat.cast_nonneg _)] using (Real.summable_nat_rpow_inv.mpr hσ)
      refine h1.of_norm_bounded fun n => ?_
      by_cases hn : n.Prime
      · rw [if_pos hn, Real.norm_eq_abs]; exact (Complex.abs_re_le_norm _).trans (hbd n hn.one_le)
      · rw [if_neg hn, norm_zero]; exact Real.rpow_nonneg (Nat.cast_nonneg _) _
    have htsum_eq : ∑' p : Nat.Primes, (f p).re = ∑' n : ℕ, if n.Prime then (f n).re else 0 := by
      have hsub := tsum_subtype_eq_of_support_subset
        (f := fun n : ℕ => if n.Prime then (f n).re else 0)
        (s := {n : ℕ | n.Prime}) (fun n hn => by
          simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hn
          exact hn.1)
      rw [← hsub]
      refine tsum_congr fun p => (if_pos p.prop).symm
    rw [htsum_eq]
    have ht := hsum_nat.hasSum.tendsto_sum_nat
    refine ht.congr fun N => ?_
    rw [← sum_filter]; rfl
  have htend_norm := heuler.norm
  constructor
  · exact le_of_tendsto_of_tendsto
      (Real.continuous_exp.continuousAt.tendsto.comp (htend_re.sub (tendsto_const_nhds (x := (2 : ℝ)))))
      htend_norm (Eventually.of_forall fun N => (hprod_bounds N).1)
  · exact le_of_tendsto_of_tendsto htend_norm
      (Real.continuous_exp.continuousAt.tendsto.comp (htend_re.add (tendsto_const_nhds (x := (4 : ℝ)))))
      (Eventually.of_forall fun N => (hprod_bounds N).2)
lemma tsum_primes_rpow_ge {σ : ℝ} (hσ : 1 < σ) :
    Real.log (1 / (σ - 1)) - 4 ≤ ∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-σ) := by
  let f : ℕ →*₀ ℂ :=
    { toFun := fun n => if n = 0 then 0 else (((n : ℝ) ^ (-σ) : ℝ) : ℂ)
      map_zero' := by simp
      map_one' := by simp
      map_mul' := fun a b => by
        by_cases ha : a = 0
        · simp [ha]
        by_cases hb : b = 0
        · simp [hb]
        rw [if_neg (mul_ne_zero ha hb), if_neg ha, if_neg hb]
        rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b), Complex.ofReal_mul] }
  have hbd : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ (n : ℝ) ^ (-σ) := by
    intro n hn
    dsimp [f]; rw [if_neg (by omega), Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  have hup := (euler_norm_bounds hσ hbd).2
  have hre : (fun p : Nat.Primes => (f p).re) = fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-σ) := by
    ext p; dsimp [f]; rw [if_neg p.prop.ne_zero, Complex.ofReal_re]
  rw [hre] at hup
  have hzeta_ge : 1 / (σ - 1) ≤ ‖∑' n : ℕ, f n‖ := by
    have hsum_R : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)) := by
      have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) := by
        simpa [Real.rpow_neg (Nat.cast_nonneg _)] using (Real.summable_nat_rpow_inv.mpr hσ)
      refine h1.congr fun n => ?_
      by_cases hn : n = 0
      · subst hn; simp [Real.zero_rpow (by linarith : -σ ≠ 0)]
      · rw [if_neg hn]
    have hcast_eq : ∑' n : ℕ, f n = ((∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun n => ?_
      dsimp [f]; split_ifs <;> simp
    rw [hcast_eq, Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg fun n => by split_ifs <;> positivity)]
    have hpart : ∀ N : ℕ, (1 - ((N + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) ≤
        ∑ n ∈ Finset.range (N + 1), if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ) := by
      intro N
      have h1 : ∑ n ∈ Finset.range (N + 1), (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)) =
          ∑ n ∈ Icc 1 N, (n : ℝ) ^ (-σ) := by
        rw [Finset.sum_range_succ', if_pos rfl, add_zero]
        refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
        · intro k hk; rw [mem_range] at hk; rw [mem_Icc]; omega
        · intro k1 _ k2 _ h; omega
        · intro n hn; rw [mem_Icc] at hn; exact ⟨n - 1, mem_range.mpr (by omega), by omega⟩
        · intro k _; rw [if_neg (by omega)]
      rw [h1]
      have hstep : ∀ n ∈ Icc 1 N,
          (((n : ℝ) ^ (1 - σ) - ((n + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1)) ≤ (n : ℝ) ^ (-σ) := by
        intro n hn
        rw [mem_Icc] at hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hderiv : ∀ x ∈ Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ),
            HasDerivAt (fun t : ℝ => -(t ^ (1 - σ)) / (σ - 1)) (x ^ (-σ)) x := by
          intro x hx
          have hx_pos : 0 < x := by
            rw [Set.uIcc_of_le (by push_cast; linarith)] at hx
            exact lt_of_lt_of_le hn_pos hx.1
          have h1' := (Real.hasDerivAt_rpow_const (p := 1 - σ) (Or.inl hx_pos.ne')).neg.div_const (σ - 1)
          have hval : -((1 - σ) * x ^ (1 - σ - 1)) / (σ - 1) = x ^ (-σ) := by
            rw [show 1 - σ - 1 = -σ by ring]
            have hne : σ - 1 ≠ 0 := by linarith
            field_simp [hne]; ring
          exact hval ▸ h1'
        have hint_c : IntervalIntegrable (fun x : ℝ => x ^ (-σ)) volume (n : ℝ) ((n + 1 : ℕ) : ℝ) := by
          refine ContinuousOn.intervalIntegrable ?_
          intro x hx
          rw [Set.uIcc_of_le (by push_cast; linarith)] at hx
          exact (Real.continuousAt_rpow_const x (-σ) (Or.inl (lt_of_lt_of_le hn_pos hx.1).ne')).continuousWithinAt
        have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_c
        have hle_int : ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), x ^ (-σ) ≤
            ∫ _x in (n : ℝ)..((n + 1 : ℕ) : ℝ), (n : ℝ) ^ (-σ) :=
          intervalIntegral.integral_mono_on (by push_cast; linarith) hint_c intervalIntegrable_const
            fun x hx => Real.rpow_le_rpow_of_nonpos hn_pos hx.1 (by linarith)
        rw [intervalIntegral.integral_const, smul_eq_mul] at hle_int
        have hlen : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
        rw [hlen, one_mul, hint_eq] at hle_int
        have hlhs : -(((n + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) - -((n : ℝ) ^ (1 - σ)) / (σ - 1) =
            ((n : ℝ) ^ (1 - σ) - ((n + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) := by ring
        linarith
      have htele : ∀ K : ℕ, ∑ n ∈ Icc 1 K, (((n : ℝ) ^ (1 - σ) - ((n + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1)) =
          (1 - ((K + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) := by
        intro K
        induction K with
        | zero => simp
        | succ m ih =>
          have hIcc : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
            ext k; simp only [mem_Icc, mem_insert]; omega
          rw [hIcc, sum_insert (by simp), ih]
          ring
      calc (1 - ((N + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1)
          = ∑ n ∈ Icc 1 N, (((n : ℝ) ^ (1 - σ) - ((n + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1)) := (htele N).symm
        _ ≤ ∑ n ∈ Icc 1 N, (n : ℝ) ^ (-σ) := sum_le_sum hstep
    have ht1 : Tendsto (fun N : ℕ => (1 - ((N + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1))
        atTop (𝓝 (1 / (σ - 1))) := by
      have h0 : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) ^ (1 - σ)) atTop (𝓝 0) := by
        have htop : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
        exact (tendsto_rpow_neg_atTop (by linarith : 0 < σ - 1)).comp htop |>.congr fun N => by
          simp [show -(σ - 1) = 1 - σ by ring]
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).div_const (σ - 1)
    have ht2 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ))
        atTop (𝓝 (∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ))) :=
      hsum_R.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    exact le_of_tendsto_of_tendsto ht1 ht2 (Eventually.of_forall hpart)
  have hlog_le := Real.log_le_log (by positivity : 0 < 1 / (σ - 1)) (hzeta_ge.trans hup)
  rw [Real.log_exp] at hlog_le
  linarith
lemma euler_ratio_norm_le {f₁ f₂ : ℕ →*₀ ℂ} {σ : ℝ} (hσ : 1 < σ)
    (hbd₁ : ∀ n : ℕ, 1 ≤ n → ‖f₁ n‖ ≤ (n : ℝ) ^ (-σ))
    (hbd₂ : ∀ n : ℕ, 1 ≤ n → ‖f₂ n‖ ≤ (n : ℝ) ^ (-σ)) :
    ‖∑' n : ℕ, f₁ n‖ ≤
      ‖∑' n : ℕ, f₂ n‖ * Real.exp (∑' p : Nat.Primes, 2 * ‖f₁ p - f₂ p‖) := by
  have hsum1 : Summable (fun n => ‖f₁ n‖) := by
    have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) := by
      simpa [Real.rpow_neg (Nat.cast_nonneg _)] using (Real.summable_nat_rpow_inv.mpr hσ)
    refine h1.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp [map_zero, Real.zero_rpow (by linarith : -σ ≠ 0)]
    · exact hbd₁ n (by omega)
  have hsum2 : Summable (fun n => ‖f₂ n‖) := by
    have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) := by
      simpa [Real.rpow_neg (Nat.cast_nonneg _)] using (Real.summable_nat_rpow_inv.mpr hσ)
    refine h1.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp [map_zero, Real.zero_rpow (by linarith : -σ ≠ 0)]
    · exact hbd₂ n (by omega)
  have he1 := EulerProduct.eulerProduct_completely_multiplicative hsum1
  have he2 := EulerProduct.eulerProduct_completely_multiplicative hsum2
  have hsum_diff : Summable (fun p : Nat.Primes => 2 * ‖f₁ p - f₂ p‖) := by
    refine ((summable_primes_rpow hσ).mul_left 4).of_nonneg_of_le (fun _ => by positivity) fun p => ?_
    have htri : ‖f₁ p - f₂ p‖ ≤ ‖f₁ p‖ + ‖f₂ p‖ := norm_sub_le _ _
    have h1 := hbd₁ p p.prop.one_le
    have h2 := hbd₂ p p.prop.one_le
    linarith
  have hfin : ∀ N : ℕ,
      ‖∏ p ∈ N.primesBelow, (1 - f₁ p)⁻¹‖ ≤
        ‖∏ p ∈ N.primesBelow, (1 - f₂ p)⁻¹‖ *
          Real.exp (∑' p : Nat.Primes, 2 * ‖f₁ p - f₂ p‖) := by
    intro N
    have hfp1 : ∀ p ∈ N.primesBelow, ‖f₁ p‖ ≤ 1 / 2 := by
      intro p hp
      have hp_p := Nat.prime_of_mem_primesBelow hp
      calc ‖f₁ p‖ ≤ (p : ℝ) ^ (-σ) := hbd₁ p hp_p.one_le
        _ ≤ (2 : ℝ) ^ (-σ) := Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hp_p.two_le) (by linarith)
        _ ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 1 / 2 := by rw [Real.rpow_neg_one, one_div]
    have hne1 : ∀ p ∈ N.primesBelow, 1 - f₁ p ≠ 0 := by
      intro p hp h
      have h1 : f₁ p = 1 := (sub_eq_zero.mp h).symm
      have hfp := hfp1 p hp
      rw [h1, norm_one] at hfp; linarith
    have hne2 : ∀ p ∈ N.primesBelow, 1 - f₂ p ≠ 0 := by
      intro p hp h
      have hp_p := Nat.prime_of_mem_primesBelow hp
      have h2eq : f₂ p = 1 := (sub_eq_zero.mp h).symm
      have h1 : ‖f₂ p‖ ≤ 1 / 2 := by
        calc ‖f₂ p‖ ≤ (p : ℝ) ^ (-σ) := hbd₂ p hp_p.one_le
          _ ≤ (2 : ℝ) ^ (-σ) := Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hp_p.two_le) (by linarith)
          _ ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 1 / 2 := by rw [Real.rpow_neg_one, one_div]
      rw [h2eq, norm_one] at h1; linarith
    have hfactor : ∏ p ∈ N.primesBelow, (1 - f₁ p)⁻¹ =
        (∏ p ∈ N.primesBelow, (1 - f₂ p)⁻¹) * ∏ p ∈ N.primesBelow, ((1 - f₂ p) * (1 - f₁ p)⁻¹) := by
      rw [← Finset.prod_mul_distrib]
      refine prod_congr rfl fun p hp => ?_
      rw [← mul_assoc, inv_mul_cancel₀ (hne2 p hp), one_mul]
    rw [hfactor, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [norm_prod]
    have hstep : ∀ p ∈ N.primesBelow, ‖(1 - f₂ p) * (1 - f₁ p)⁻¹‖ ≤ Real.exp (2 * ‖f₁ p - f₂ p‖) := by
      intro p hp
      have hid : (1 - f₂ p) * (1 - f₁ p)⁻¹ = 1 + (f₁ p - f₂ p) * (1 - f₁ p)⁻¹ := by
        field_simp [hne1 p hp]; ring
      rw [hid]
      have h1_sub : 1 / 2 ≤ ‖1 - f₁ p‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) (f₁ p)
        rw [norm_one] at htri
        linarith [hfp1 p hp]
      have hinv : ‖(1 - f₁ p)⁻¹‖ ≤ 2 := by
        rw [norm_inv]
        have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) h1_sub
        linarith
      calc ‖1 + (f₁ p - f₂ p) * (1 - f₁ p)⁻¹‖
          ≤ ‖(1 : ℂ)‖ + ‖(f₁ p - f₂ p) * (1 - f₁ p)⁻¹‖ := norm_add_le _ _
        _ = 1 + ‖f₁ p - f₂ p‖ * ‖(1 - f₁ p)⁻¹‖ := by rw [norm_one, norm_mul]
        _ ≤ 1 + ‖f₁ p - f₂ p‖ * 2 := by gcongr
        _ = 2 * ‖f₁ p - f₂ p‖ + 1 := by ring
        _ ≤ Real.exp (2 * ‖f₁ p - f₂ p‖) := Real.add_one_le_exp _
    calc ∏ p ∈ N.primesBelow, ‖(1 - f₂ p) * (1 - f₁ p)⁻¹‖
        ≤ ∏ p ∈ N.primesBelow, Real.exp (2 * ‖f₁ p - f₂ p‖) :=
          prod_le_prod (fun _ _ => norm_nonneg _) hstep
      _ = Real.exp (∑ p ∈ N.primesBelow, 2 * ‖f₁ p - f₂ p‖) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (∑' p : Nat.Primes, 2 * ‖f₁ p - f₂ p‖) := by
          apply Real.exp_le_exp.mpr
          let S : Finset Nat.Primes := N.primesBelow.attach.map
            ⟨fun p => ⟨p.1, Nat.prime_of_mem_primesBelow p.2⟩,
             fun _ _ h => Subtype.ext (by injection h)⟩
          have heqS : ∑ p ∈ S, 2 * ‖f₁ p - f₂ p‖ = ∑ p ∈ N.primesBelow, 2 * ‖f₁ p - f₂ p‖ := by
            rw [sum_map]
            exact sum_attach N.primesBelow (fun p => 2 * ‖f₁ p - f₂ p‖)
          rw [← heqS]
          exact Summable.sum_le_tsum S (fun _ _ => by positivity) hsum_diff
  exact le_of_tendsto_of_tendsto he1.norm (he2.norm.mul_const _) (Eventually.of_forall hfin)
end

section
open Filter Finset Complex Real Classical
open scoped BigOperators
end

section
open scoped BigOperators Topology
open Filter MeasureTheory
open Classical
lemma tsum_nat_rpow_neg_le {σ : ℝ} (hσ : 1 < σ) :
    ∑' n : ℕ, (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)) ≤ 1 + 1 / (σ - 1) := by
  have hsum : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)) := by
    have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) := by
      simpa [Real.rpow_neg (Nat.cast_nonneg _)] using (Real.summable_nat_rpow_inv.mpr hσ)
    exact h1.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => by split_ifs <;> [positivity; exact le_rfl])
  have hstep : ∀ k : ℕ, 2 ≤ k →
      (k : ℝ) ^ (-σ) ≤ (((k - 1 : ℕ) : ℝ) ^ (1 - σ) - (k : ℝ) ^ (1 - σ)) / (σ - 1) := by
    intro k hk
    have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
    have hk_eq : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (show k = (k - 1) + 1 by omega)
    have hlt : ((k - 1 : ℕ) : ℝ) < (k : ℝ) := by linarith
    have hcont : ContinuousOn (fun x : ℝ => x ^ (1 - σ)) (Set.Icc ((k - 1 : ℕ) : ℝ) (k : ℝ)) :=
      fun x hx => (Real.continuousAt_rpow_const x (1 - σ) (Or.inl (lt_of_lt_of_le hk1_pos hx.1).ne')).continuousWithinAt
    have hdiff : ∀ x ∈ Set.Ioo ((k - 1 : ℕ) : ℝ) (k : ℝ),
        HasDerivAt (fun t : ℝ => t ^ (1 - σ)) ((1 - σ) * x ^ (-σ)) x := by
      intro x hx
      have hxpos : 0 < x := lt_of_lt_of_le hk1_pos hx.1.le
      have h := Real.hasDerivAt_rpow_const (p := 1 - σ) (Or.inl hxpos.ne')
      convert h using 1; ring
    obtain ⟨c, ⟨hc1, hc2⟩, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => x ^ (1 - σ))
      (fun x => (1 - σ) * x ^ (-σ)) hlt hcont hdiff
    have hden : (k : ℝ) - ((k - 1 : ℕ) : ℝ) = 1 := by linarith
    rw [hden, div_one] at hslope
    have hge : (k : ℝ) ^ (-σ) ≤ c ^ (-σ) :=
      Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hk1_pos hc1.le) hc2.le (by linarith)
    rw [le_div_iff₀ (by linarith : 0 < σ - 1)]
    nlinarith
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1), (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)) ≤
      1 + 1 / (σ - 1) := by
    intro N
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp; positivity
    have hsplit : ∑ n ∈ Finset.range (N + 1), (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)) =
        1 + ∑ k ∈ Icc 2 N, (k : ℝ) ^ (-σ) := by
      have h1 : Finset.range (N + 1) = insert 0 (insert 1 (Icc 2 N)) := by
        ext k; simp only [mem_range, mem_insert, mem_Icc]; omega
      rw [h1, sum_insert (by simp), sum_insert (by simp)]
      simp only [↓reduceIte, one_ne_zero, Nat.cast_one, Real.one_rpow, zero_add]
      congr 1
      refine sum_congr rfl fun k hk => ?_
      have hk0 : k ≠ 0 := by have := (mem_Icc.mp hk).1; omega
      simp [hk0]
    rw [hsplit]
    have htele_sum : ∑ k ∈ Icc 2 N, (k : ℝ) ^ (-σ) ≤ 1 / (σ - 1) := by
      by_cases hN2 : N < 2
      · have hemp : Icc 2 N = ∅ := Icc_eq_empty (by omega)
        rw [hemp, sum_empty]; positivity
      push Not at hN2
      calc ∑ k ∈ Icc 2 N, (k : ℝ) ^ (-σ)
          ≤ ∑ k ∈ Icc 2 N, (((k - 1 : ℕ) : ℝ) ^ (1 - σ) - (k : ℝ) ^ (1 - σ)) / (σ - 1) :=
            sum_le_sum fun k hk => hstep k (mem_Icc.mp hk).1
        _ = (∑ k ∈ Icc 2 N, (((k - 1 : ℕ) : ℝ) ^ (1 - σ) - (k : ℝ) ^ (1 - σ))) / (σ - 1) := by
            rw [sum_div]
        _ = (1 - (N : ℝ) ^ (1 - σ)) / (σ - 1) := by
            congr 1
            have htel : ∀ M : ℕ, 2 ≤ M →
                ∑ k ∈ Icc 2 M, (((k - 1 : ℕ) : ℝ) ^ (1 - σ) - (k : ℝ) ^ (1 - σ)) =
                  1 - (M : ℝ) ^ (1 - σ) := by
              intro M hM
              induction M, hM using Nat.le_induction with
              | base => simp
              | succ m hm ih =>
                have hIcc : Icc 2 (m + 1) = insert (m + 1) (Icc 2 m) := by
                  ext j; simp only [mem_Icc, mem_insert]; omega
                rw [hIcc, sum_insert (by simp), ih]
                simp only [Nat.add_sub_cancel]; ring
            exact htel N hN2
        _ ≤ 1 / (σ - 1) := by
            apply div_le_div_of_nonneg_right _ (by linarith)
            linarith [Real.rpow_nonneg (Nat.cast_nonneg N) (1 - σ)]
    linarith
  have ht := hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  exact le_of_tendsto ht (Eventually.of_forall hpart)
lemma nonprincipal_dirichletL_le {r : ℕ} [NeZero r] (ψ : DirichletCharacter ℂ r) (hψ : ψ ≠ 1)
    {σ : ℝ} (hσ : 1 < σ) :
    ‖∑' n : ℕ, if n = 0 then (0 : ℂ) else ψ (n : ZMod r) * Complex.ofReal ((n : ℝ) ^ (-σ))‖ ≤ (r : ℝ) := by
  have hrpos : 0 < r := NeZero.pos r
  have hsum_zmod : ∑ x : ZMod r, ψ x = 0 := by
    have hex : ∃ u : (ZMod r)ˣ, ψ (u : ZMod r) ≠ 1 := by
      by_contra hall; push Not at hall
      apply hψ; ext u
      rw [hall u, MulChar.one_apply u.isUnit]
    rcases hex with ⟨u, hu⟩
    let mulU : ZMod r ≃ ZMod r :=
      ⟨fun x => (u : ZMod r) * x, fun x => ((u⁻¹ : (ZMod r)ˣ) : ZMod r) * x,
       fun x => by simp [← mul_assoc], fun x => by simp [← mul_assoc]⟩
    have hmul : ψ (u : ZMod r) * ∑ x : ZMod r, ψ x = ∑ x : ZMod r, ψ x := by
      rw [mul_sum]
      calc ∑ x : ZMod r, ψ (u : ZMod r) * ψ x
          = ∑ x : ZMod r, ψ ((u : ZMod r) * x) := sum_congr rfl fun x _ => (map_mul ψ _ _).symm
        _ = ∑ x : ZMod r, ψ x := Fintype.sum_equiv mulU _ _ fun _ => rfl
    have hzero : (ψ (u : ZMod r) - 1) * ∑ x : ZMod r, ψ x = 0 := by linear_combination hmul
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hu)
  have hsum_block : ∀ a : ℕ, ∑ m ∈ Icc 1 r, ψ ((a + m : ℕ) : ZMod r) = 0 := by
    intro a
    let e : Fin r ≃ ZMod r := ZMod.finEquiv r
    have hbij : ∑ m ∈ Icc 1 r, ψ ((a + m : ℕ) : ZMod r) = ∑ x : ZMod r, ψ ((a : ZMod r) + x) := by
      calc ∑ m ∈ Icc 1 r, ψ ((a + m : ℕ) : ZMod r)
          = ∑ m ∈ Finset.range r, ψ ((a : ZMod r) + ((m + 1 : ℕ) : ZMod r)) := by
            refine sum_nbij (fun m => m - 1) ?_ ?_ ?_ ?_
            · intro m hm; simp only [mem_Icc] at hm; simp only [mem_range]; omega
            · intro m₁ hm₁ m₂ hm₂ h; simp only [Finset.mem_coe, mem_Icc] at hm₁ hm₂; dsimp at h; omega
            · intro m hm; simp only [Finset.mem_coe, mem_range] at hm
              exact ⟨m + 1, Finset.mem_coe.mpr (mem_Icc.mpr ⟨by omega, by omega⟩), rfl⟩
            · intro m hm; simp only [mem_Icc] at hm
              have : m - 1 + 1 = m := by omega
              rw [this, Nat.cast_add]
        _ = ∑ i : Fin r, ψ ((a : ZMod r) + ((i.1 + 1 : ℕ) : ZMod r)) :=
            (Fin.sum_univ_eq_sum_range _ r).symm
        _ = ∑ x : ZMod r, ψ ((a : ZMod r) + (x + 1)) := by
            let eFin : Fin r ≃ ZMod r :=
              ⟨fun i => (i.1 : ZMod r), fun x => ⟨x.val, x.val_lt⟩,
               fun i => Fin.ext (ZMod.val_natCast_of_lt i.2),
               fun x => ZMod.natCast_zmod_val x⟩
            refine Fintype.sum_equiv eFin _ _ fun i => ?_
            simp only [Nat.cast_add, Nat.cast_one, eFin, Equiv.coe_fn_mk]
        _ = ∑ x : ZMod r, ψ ((a : ZMod r) + x) :=
            Fintype.sum_equiv (Equiv.addRight (1 : ZMod r)) _ _ fun _ => rfl
    rw [hbij]
    have hshift : ∑ x : ZMod r, ψ ((a : ZMod r) + x) = ∑ x : ZMod r, ψ x :=
      Fintype.sum_equiv (Equiv.addLeft (a : ZMod r)) _ _ fun _ => rfl
    rw [hshift, hsum_zmod]
  have hpart_bd : ∀ M : ℕ, ‖∑ n ∈ Icc 1 M, ψ (n : ZMod r)‖ ≤ (r : ℝ) := by
    intro M
    have hdiv : ∀ q' t : ℕ, t < r →
        ∑ n ∈ Icc 1 (q' * r + t), ψ (n : ZMod r) =
          ∑ m ∈ Icc 1 t, ψ ((q' * r + m : ℕ) : ZMod r) := by
      intro q' t _
      induction q' with
      | zero => simp
      | succ k ih =>
        have hsplit : Icc 1 ((k + 1) * r + t) =
            Icc 1 (k * r + t) ∪ (Icc 1 r).map (addLeftEmbedding (k * r + t)) := by
          ext j; simp only [mem_Icc, mem_union, Finset.mem_map, addLeftEmbedding_apply]
          constructor
          · intro ⟨hj1, hj2⟩
            by_cases hle : j ≤ k * r + t
            · exact Or.inl ⟨hj1, hle⟩
            · exact Or.inr ⟨j - (k * r + t), ⟨by omega, Nat.sub_le_iff_le_add.mpr (by nlinarith)⟩, by omega⟩
          · rintro (⟨h1, h2⟩ | ⟨m, ⟨hm1, hm2⟩, rfl⟩)
            · exact ⟨h1, by nlinarith⟩
            · exact ⟨by omega, by nlinarith⟩
        have hdisj : Disjoint (Icc 1 (k * r + t)) ((Icc 1 r).map (addLeftEmbedding (k * r + t))) := by
          rw [disjoint_left]; intro j hj1 hj2
          simp only [mem_Icc, Finset.mem_map, addLeftEmbedding_apply] at hj1 hj2
          rcases hj2 with ⟨m, ⟨hm1, _⟩, rfl⟩; omega
        rw [hsplit, sum_union hdisj, sum_map, ih]
        simp only [addLeftEmbedding_apply]
        rw [hsum_block (k * r + t), add_zero]
        refine sum_congr rfl fun m _ => ?_
        congr 1; push_cast; simp [ZMod.natCast_self]
    have hM := hdiv (M / r) (M % r) (Nat.mod_lt M hrpos)
    have hMeq : M / r * r + M % r = M := by linarith [Nat.div_add_mod M r]
    rw [hMeq] at hM
    rw [hM]
    calc ‖∑ m ∈ Icc 1 (M % r), ψ ((M / r * r + m : ℕ) : ZMod r)‖
        ≤ ∑ m ∈ Icc 1 (M % r), ‖ψ ((M / r * r + m : ℕ) : ZMod r)‖ := norm_sum_le _ _
      _ ≤ ∑ _m ∈ Icc 1 (M % r), (1 : ℝ) := sum_le_sum fun _ _ => dirichlet_norm_le_one ψ _
      _ = ((M % r : ℕ) : ℝ) := by simp
      _ ≤ (r : ℝ) := by exact_mod_cast (Nat.mod_lt M hrpos).le
  have habel : ∀ N : ℕ, 1 ≤ N →
      ‖∑ n ∈ Icc 1 N, ψ (n : ZMod r) * Complex.ofReal ((n : ℝ) ^ (-σ))‖ ≤ (r : ℝ) := by
    intro N hN
    have h1 := abel_sum_decreasing_weight hN (Nat.cast_nonneg r)
      (c := fun n => ψ (n : ZMod r)) (w := fun n => (n : ℝ) ^ (-σ))
      (fun n _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (fun n hn _ => Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hn) (by exact_mod_cast Nat.le_succ n) (by linarith))
      (fun k _ _ => hpart_bd k)
    simpa using h1
  have hsum : Summable (fun n : ℕ => if n = 0 then (0 : ℂ) else ψ (n : ZMod r) * Complex.ofReal ((n : ℝ) ^ (-σ))) := by
    have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) := by
      simpa [Real.rpow_neg (Nat.cast_nonneg _)] using (Real.summable_nat_rpow_inv.mpr hσ)
    refine Summable.of_norm_bounded (g := fun n : ℕ => (n : ℝ) ^ (-σ)) h1 fun n => ?_
    split_ifs with hn
    · simp; positivity
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
      exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) (dirichlet_norm_le_one ψ _)
  have ht := (hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).norm
  refine le_of_tendsto ht (eventually_atTop.mpr ⟨1, fun N hN => ?_⟩)
  have heq : ∑ n ∈ Finset.range (N + 1), (if n = 0 then (0 : ℂ) else ψ (n : ZMod r) * Complex.ofReal ((n : ℝ) ^ (-σ))) =
      ∑ n ∈ Icc 1 N, ψ (n : ZMod r) * Complex.ofReal ((n : ℝ) ^ (-σ)) := by
    have h1 : Finset.range (N + 1) = insert 0 (Icc 1 N) := by
      ext k; simp only [mem_range, mem_insert, mem_Icc]; omega
    rw [h1, sum_insert (by simp)]
    simp only [↓reduceIte, zero_add]
    refine sum_congr rfl fun k hk => ?_
    have hk0 : k ≠ 0 := by have := (mem_Icc.mp hk).1; omega
    simp [hk0]
  dsimp only [Function.comp_apply]
  rw [heq]
  exact habel N hN
lemma L0_norm_bounds {q₀ : ℕ} [NeZero q₀] {Q : ℝ} (hQ : 1 ≤ Q) (hq0Q : (q₀ : ℝ) ≤ Q)
    {X : ℕ} (hX100 : 100 ≤ X)
    {h : ℕ →*₀ ℂ} (hh_norm : ∀ n, 1 ≤ n → ‖h n‖ = 1)
    (hh_dist : ∑ p ∈ (Icc 1 X).filter Nat.Prime, (1 - (h p).re) / (p : ℝ) ≤ 2 * Q) :
    let s₀ : ℝ := 1 + 1 / Real.log (X : ℝ)
    let f₀ : ℕ →*₀ ℂ := {
      toFun := fun n => if n = 0 then 0 else if Nat.Coprime n q₀ then h n * Complex.ofReal ((n : ℝ) ^ (-s₀)) else 0
      map_zero' := by simp
      map_one' := by simp
      map_mul' := fun m n => by
        by_cases hm : m = 0
        · subst hm; simp
        by_cases hn : n = 0
        · subst hn; simp
        have hmn : m * n ≠ 0 := mul_ne_zero hm hn
        simp only [hm, hn, hmn, ↓reduceIte, Nat.coprime_mul_iff_left]
        by_cases hcm : Nat.Coprime m q₀ <;> by_cases hcn : Nat.Coprime n q₀
        · rw [if_pos ⟨hcm, hcn⟩, if_pos hcm, if_pos hcn, map_mul, Nat.cast_mul,
            Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n), Complex.ofReal_mul]
          ring
        · rw [if_neg (fun h => hcn h.2), if_pos hcm, if_neg hcn, mul_zero]
        · rw [if_neg (fun h => hcm h.1), if_neg hcm, zero_mul]
        · rw [if_neg (fun h => hcm h.1), if_neg hcm, zero_mul] }
    Real.exp (-(3 * Q + 47)) * Real.log (X : ℝ) ≤ ‖∑' n : ℕ, f₀ n‖ ∧
    ‖∑' n : ℕ, f₀ n‖ ≤ 2 * Real.log (X : ℝ) := by
  intro s₀ f₀
  have hlogX_gt1 : 1 < Real.log (X : ℝ) := by
    have hX100R : (100 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX100
    have h1 : Real.exp 1 < (X : ℝ) := by linarith [Real.exp_one_lt_d9]
    exact (Real.lt_log_iff_exp_lt (by exact_mod_cast (show 0 < X by omega))).mpr h1
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  have hs0 : 1 < s₀ := by simp only [s₀]; linarith [show 0 < 1 / Real.log (X : ℝ) by positivity]
  have hf0_bd : ∀ n : ℕ, 1 ≤ n → ‖f₀ n‖ ≤ (n : ℝ) ^ (-s₀) := by
    intro n hn
    have hn0 : n ≠ 0 := by omega
    simp only [f₀, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, hn0, ↓reduceIte]
    split_ifs
    · rw [norm_mul, hh_norm n hn, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    · simp; positivity
  constructor
  · have heul := (euler_norm_bounds hs0 hf0_bd).1
    have hsp := tsum_primes_rpow_ge hs0
    have hs0_sub : 1 / (s₀ - 1) = Real.log (X : ℝ) := by
      simp only [s₀, add_sub_cancel_left, one_div_one_div]
    rw [hs0_sub] at hsp
    have hsum_pr : Summable (fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-s₀)) := summable_primes_rpow hs0
    have hsum_re : Summable (fun p : Nat.Primes => (f₀ p).re) := by
      refine Summable.of_norm_bounded (g := fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-s₀)) hsum_pr fun p => ?_
      exact (Complex.abs_re_le_norm (f₀ p)).trans (hf0_bd p p.prop.one_le)
    have hdiff_le : (∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-s₀)) - ∑' p : Nat.Primes, (f₀ p).re ≤
        3 * Q + 40 := by
      rw [← hsum_pr.tsum_sub hsum_re]
      have hterm_le : ∀ p : Nat.Primes,
          ((p : ℕ) : ℝ) ^ (-s₀) - (f₀ p).re ≤
            (if (p : ℕ) ≤ X then (1 - (h p).re) / ((p : ℕ) : ℝ) +
              (if (p : ℕ) ∣ q₀ then (1 : ℝ) else 0) else 0) +
            (if X < (p : ℕ) then 2 * ((p : ℕ) : ℝ) ^ (-s₀) else 0) := by
        intro p
        have hpp : (p : ℕ).Prime := p.prop
        have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast hpp.pos
        have hrpow_le : ((p : ℕ) : ℝ) ^ (-s₀) ≤ 1 / ((p : ℕ) : ℝ) := by
          rw [one_div, ← Real.rpow_neg_one]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hpp.one_le) (by linarith)
        have hre_bd : |(f₀ p).re| ≤ ((p : ℕ) : ℝ) ^ (-s₀) :=
          (Complex.abs_re_le_norm _).trans (hf0_bd p hpp.one_le)
        by_cases hleX : (p : ℕ) ≤ X
        · have hnotlt : ¬ X < (p : ℕ) := Nat.not_lt.mpr hleX
          simp only [f₀, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, hpp.ne_zero, ↓reduceIte, hleX, hnotlt, add_zero]
          by_cases hcop : Nat.Coprime (p : ℕ) q₀
          · have hnd : ¬ (p : ℕ) ∣ q₀ := (hpp.coprime_iff_not_dvd).mp hcop
            rw [if_pos hcop, if_neg hnd, add_zero]
            have hre_eq : (h p * Complex.ofReal (((p : ℕ) : ℝ) ^ (-s₀))).re = (h p).re * ((p : ℕ) : ℝ) ^ (-s₀) := by
              rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
            rw [hre_eq]
            have h1_sub_nn : 0 ≤ 1 - (h p).re := by
              have := (Complex.abs_re_le_norm (h p)).trans_eq (hh_norm p hpp.one_le)
              linarith [(abs_le.mp this).2]
            calc ((p : ℕ) : ℝ) ^ (-s₀) - (h p).re * ((p : ℕ) : ℝ) ^ (-s₀)
                = (1 - (h p).re) * ((p : ℕ) : ℝ) ^ (-s₀) := by ring
              _ ≤ (1 - (h p).re) * (1 / ((p : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hrpow_le h1_sub_nn
              _ = (1 - (h p).re) / ((p : ℕ) : ℝ) := by ring
          · have hdvd : (p : ℕ) ∣ q₀ := by
              by_contra hnd; exact hcop ((hpp.coprime_iff_not_dvd).mpr hnd)
            rw [if_neg hcop, if_pos hdvd, Complex.zero_re, sub_zero]
            have h1_sub_nn : 0 ≤ (1 - (h p).re) / ((p : ℕ) : ℝ) := by
              apply div_nonneg _ hp_pos.le
              have := (Complex.abs_re_le_norm (h p)).trans_eq (hh_norm p hpp.one_le)
              linarith [(abs_le.mp this).2]
            have hrpow1 : ((p : ℕ) : ℝ) ^ (-s₀) ≤ 1 :=
              hrpow_le.trans ((div_le_one hp_pos).mpr (by exact_mod_cast hpp.one_le))
            linarith
        · have hltX : X < (p : ℕ) := Nat.lt_of_not_ge hleX
          simp only [hleX, hltX, ↓reduceIte, zero_add]
          linarith [(abs_le.mp hre_bd).1]
      have hsum_fin1 : Summable (fun p : Nat.Primes =>
          if (p : ℕ) ≤ X then (1 - (h p).re) / ((p : ℕ) : ℝ) +
            (if (p : ℕ) ∣ q₀ then (1 : ℝ) else 0) else 0) := by
        apply summable_of_ne_finset_zero (s := ((Icc 1 X).filter Nat.Prime).attach.map
          ⟨fun p => ⟨p.1, (mem_filter.mp p.2).2⟩, fun _ _ h => Subtype.ext (by injection h)⟩)
        intro p hp
        by_contra hne
        have hleX : (p : ℕ) ≤ X := by by_contra hgt; simp [hgt] at hne
        apply hp
        simp only [Finset.mem_map, mem_attach, true_and, Function.Embedding.coeFn_mk]
        exact ⟨⟨p.1, mem_filter.mpr ⟨mem_Icc.mpr ⟨p.prop.one_le, hleX⟩, p.prop⟩⟩, rfl⟩
      have hsum_tail2 : Summable (fun p : Nat.Primes =>
          if X < (p : ℕ) then 2 * ((p : ℕ) : ℝ) ^ (-s₀) else 0) :=
        (hsum_pr.mul_left 2).of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
          (fun _ => by split_ifs <;> [exact le_rfl; positivity])
      calc ∑' p : Nat.Primes, (((p : ℕ) : ℝ) ^ (-s₀) - (f₀ p).re)
          ≤ ∑' p : Nat.Primes,
              ((if (p : ℕ) ≤ X then (1 - (h p).re) / ((p : ℕ) : ℝ) +
                (if (p : ℕ) ∣ q₀ then (1 : ℝ) else 0) else 0) +
              (if X < (p : ℕ) then 2 * ((p : ℕ) : ℝ) ^ (-s₀) else 0)) :=
            Summable.tsum_le_tsum hterm_le (hsum_pr.sub hsum_re) (hsum_fin1.add hsum_tail2)
        _ = (∑' p : Nat.Primes, if (p : ℕ) ≤ X then (1 - (h p).re) / ((p : ℕ) : ℝ) +
              (if (p : ℕ) ∣ q₀ then (1 : ℝ) else 0) else 0) +
            (∑' p : Nat.Primes, if X < (p : ℕ) then 2 * ((p : ℕ) : ℝ) ^ (-s₀) else 0) :=
            hsum_fin1.tsum_add hsum_tail2
        _ ≤ (2 * Q + Q) + 40 := by
            have h1 : (∑' p : Nat.Primes, if (p : ℕ) ≤ X then (1 - (h p).re) / ((p : ℕ) : ℝ) +
                (if (p : ℕ) ∣ q₀ then (1 : ℝ) else 0) else 0) ≤ 2 * Q + Q := by
              let S : Finset Nat.Primes := ((Icc 1 X).filter Nat.Prime).attach.map
                ⟨fun p => ⟨p.1, (mem_filter.mp p.2).2⟩, fun _ _ h => Subtype.ext (by injection h)⟩
              rw [tsum_eq_sum (s := S) (fun p hp => by
                by_cases hleX : (p : ℕ) ≤ X
                · exfalso; apply hp
                  simp only [S, Finset.mem_map, mem_attach, true_and, Function.Embedding.coeFn_mk]
                  exact ⟨⟨p.1, mem_filter.mpr ⟨mem_Icc.mpr ⟨p.prop.one_le, hleX⟩, p.prop⟩⟩, rfl⟩
                · simp [hleX])]
              have hsimp : ∑ p ∈ S,
                  (if (p : ℕ) ≤ X then (1 - (h p).re) / ((p : ℕ) : ℝ) +
                    (if (p : ℕ) ∣ q₀ then (1 : ℝ) else 0) else 0) =
                  ∑ p ∈ (Icc 1 X).filter Nat.Prime,
                    ((1 - (h p).re) / (p : ℝ) + (if p ∣ q₀ then (1 : ℝ) else 0)) := by
                refine sum_nbij (fun p => (p : ℕ)) ?_ ?_ ?_ ?_
                · intro p hp
                  simp only [S, Finset.mem_map, mem_attach, true_and] at hp
                  rcases hp with ⟨q, hq⟩; rw [← hq]; exact q.2
                · intro p₁ _ p₂ _ h; exact Subtype.ext h
                · intro p hp
                  refine ⟨⟨p, (mem_filter.mp hp).2⟩, ?_, rfl⟩
                  exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨⟨p, hp⟩, mem_attach _ _, rfl⟩)
                · intro p hp
                  simp only [S, Finset.mem_map, mem_attach, true_and] at hp
                  rcases hp with ⟨q, hq⟩
                  have hleX : (p : ℕ) ≤ X := by
                    rw [← hq]; exact (mem_Icc.mp (mem_filter.mp q.2).1).2
                  simp [hleX]
              rw [hsimp, sum_add_distrib]
              have hq0_sum : ∑ p ∈ (Icc 1 X).filter Nat.Prime, (if p ∣ q₀ then (1 : ℝ) else 0) ≤ Q := by
                rw [← sum_filter]
                have hsub : ((Icc 1 X).filter Nat.Prime).filter (fun p => p ∣ q₀) ⊆ Icc 1 q₀ := by
                  intro p hp
                  have hpp : p.Prime := (mem_filter.mp (mem_filter.mp hp).1).2
                  have hpd : p ∣ q₀ := (mem_filter.mp hp).2
                  exact mem_Icc.mpr ⟨hpp.one_le, Nat.le_of_dvd (NeZero.pos q₀) hpd⟩
                calc ∑ _p ∈ ((Icc 1 X).filter Nat.Prime).filter (fun p => p ∣ q₀), (1 : ℝ)
                    ≤ ∑ _p ∈ Icc 1 q₀, (1 : ℝ) :=
                      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => zero_le_one
                  _ = (q₀ : ℝ) := by simp
                  _ ≤ Q := hq0Q
              linarith
            have h2 : (∑' p : Nat.Primes, if X < (p : ℕ) then 2 * ((p : ℕ) : ℝ) ^ (-s₀) else 0) ≤ 40 := by
              have hfac : (∑' p : Nat.Primes, if X < (p : ℕ) then 2 * ((p : ℕ) : ℝ) ^ (-s₀) else 0) =
                  2 * ∑' p : Nat.Primes, if X < (p : ℕ) then ((p : ℕ) : ℝ) ^ (-s₀) else 0 := by
                rw [← tsum_mul_left]; congr 1; ext p; split_ifs <;> ring
              rw [hfac]
              have htail := tsum_primes_gt_rpow_le (show 3 ≤ X by omega)
              have htail_eq : (∑' p : Nat.Primes, if X < (p : ℕ) then ((p : ℕ) : ℝ) ^ (-s₀) else 0) =
                  ∑' p : Nat.Primes, if (p : ℕ) ≤ X then (0 : ℝ) else ((p : ℕ) : ℝ) ^ (-(1 + 1 / Real.log (X : ℝ))) := by
                congr 1; ext p; by_cases hle : (p : ℕ) ≤ X
                · simp [hle, show ¬ X < (p : ℕ) by omega]
                · simp [hle, show X < (p : ℕ) by omega, s₀]
              rw [htail_eq]; linarith
            linarith
        _ = 3 * Q + 40 := by ring
    have hexp_eq : Real.exp (-(3 * Q + 47)) * Real.log (X : ℝ) =
        Real.exp (Real.log (Real.log (X : ℝ)) - (3 * Q + 47)) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hlogX_pos, mul_comm]
    rw [hexp_eq]
    exact (Real.exp_le_exp.mpr (by linarith)).trans heul
  · have hsum_R : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-s₀)) := by
      have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-s₀)) := by
        simpa [Real.rpow_neg (Nat.cast_nonneg _)] using (Real.summable_nat_rpow_inv.mpr hs0)
      exact h1.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => by split_ifs <;> [positivity; exact le_rfl])
    have hsum_f0 : Summable (fun n : ℕ => ‖f₀ n‖) := by
      refine hsum_R.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
      by_cases hn0 : n = 0
      · subst hn0; simp [map_zero]
      · simp only [hn0, ↓reduceIte]; exact hf0_bd n (by omega)
    calc ‖∑' n : ℕ, f₀ n‖
        ≤ ∑' n : ℕ, ‖f₀ n‖ := norm_tsum_le_tsum_norm hsum_f0
      _ ≤ ∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-s₀) :=
          Summable.tsum_le_tsum (fun n => by
            by_cases hn0 : n = 0
            · subst hn0; simp [map_zero]
            · simp only [hn0, ↓reduceIte]; exact hf0_bd n (by omega)) hsum_f0 hsum_R
      _ ≤ 1 + 1 / (s₀ - 1) := tsum_nat_rpow_neg_le hs0
      _ = 1 + Real.log (X : ℝ) := by simp only [s₀, add_sub_cancel_left, one_div_one_div]
      _ ≤ 2 * Real.log (X : ℝ) := by linarith
lemma equidist_h_coprime_ap {q₀ M b : ℕ} [NeZero q₀] [NeZero M]
    (hcop_eq : ∀ n : ℕ, Nat.Coprime n M ↔ Nat.Coprime n q₀)
    (hb_cop : Nat.Coprime b q₀)
    {Q : ℝ} (hQ : 1 ≤ Q) {X : ℕ} (hX100 : 100 ≤ X)
    {h : ℕ →*₀ ℂ} (hh_norm : ∀ n, 1 ≤ n → ‖h n‖ = 1)
    (hh_dist : ∑ p ∈ (Icc 1 X).filter Nat.Prime, (1 - (h p).re) / (p : ℝ) ≤ 2 * Q) :
    let s₀ : ℝ := 1 + 1 / Real.log (X : ℝ)
    let L₀ : ℂ := ∑' n : ℕ, if n = 0 then (0 : ℂ) else
      if Nat.Coprime n q₀ then h n * Complex.ofReal ((n : ℝ) ^ (-s₀)) else 0
    ‖(∑' n : ℕ, if 1 ≤ n ∧ n % M = b % M then h n * Complex.ofReal ((n : ℝ) ^ (-s₀)) else 0) -
      (1 / (M.totient : ℝ) : ℂ) * L₀‖ ≤
      (M : ℝ) * Real.exp (640 * Q + 100) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) := by
  intro s₀ L₀
  have hlogX_gt1 : 1 < Real.log (X : ℝ) := by
    have hX100R : (100 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX100
    have h1 : Real.exp 1 < (X : ℝ) := by linarith [Real.exp_one_lt_d9]
    exact (Real.lt_log_iff_exp_lt (by exact_mod_cast (show 0 < X by omega))).mpr h1
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  have hs0 : 1 < s₀ := by simp only [s₀]; linarith [show 0 < 1 / Real.log (X : ℝ) by positivity]
  have hloglog_nn : 0 ≤ Real.log (Real.log (X : ℝ)) := Real.log_nonneg hlogX_gt1.le
  have hMpos : 0 < M := NeZero.pos M
  have hphi_pos : (0 : ℝ) < (M.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hMpos
  have hb_unit : IsUnit (b : ZMod M) := (ZMod.isUnit_iff_coprime b M).mpr ((hcop_eq b).mpr hb_cop)
  have hsum_char_term : ∀ ψ : DirichletCharacter ℂ M,
      Summable (fun n : ℕ => if n = 0 then (0 : ℂ) else ψ (n : ZMod M) * h n * Complex.ofReal ((n : ℝ) ^ (-s₀))) := by
    intro ψ
    have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-s₀)) := by
      simpa [Real.rpow_neg (Nat.cast_nonneg _)] using (Real.summable_nat_rpow_inv.mpr hs0)
    refine Summable.of_norm_bounded (g := fun n : ℕ => (n : ℝ) ^ (-s₀)) h1 fun n => ?_
    split_ifs with hn
    · simp; positivity
    · rw [norm_mul, norm_mul, hh_norm n (by omega), mul_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
      exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) (dirichlet_norm_le_one ψ _)
  have horth : (M.totient : ℂ) *
      (∑' n : ℕ, if 1 ≤ n ∧ n % M = b % M then h n * Complex.ofReal ((n : ℝ) ^ (-s₀)) else 0) =
      ∑ ψ : DirichletCharacter ℂ M, ψ ((b : ZMod M)⁻¹) *
        ∑' n : ℕ, if n = 0 then (0 : ℂ) else ψ (n : ZMod M) * h n * Complex.ofReal ((n : ℝ) ^ (-s₀)) := by
    have hswap : ∑ ψ : DirichletCharacter ℂ M, ψ ((b : ZMod M)⁻¹) *
          ∑' n : ℕ, (if n = 0 then (0 : ℂ) else ψ (n : ZMod M) * h n * Complex.ofReal ((n : ℝ) ^ (-s₀))) =
        ∑' n : ℕ, ∑ ψ : DirichletCharacter ℂ M,
          ψ ((b : ZMod M)⁻¹) * (if n = 0 then (0 : ℂ) else ψ (n : ZMod M) * h n * Complex.ofReal ((n : ℝ) ^ (-s₀))) := by
      trans ∑ ψ : DirichletCharacter ℂ M,
          ∑' n : ℕ, ψ ((b : ZMod M)⁻¹) * (if n = 0 then (0 : ℂ) else ψ (n : ZMod M) * h n * Complex.ofReal ((n : ℝ) ^ (-s₀)))
      · refine sum_congr rfl fun ψ _ => (tsum_mul_left).symm
      · exact (Summable.tsum_finsetSum fun ψ _ => (hsum_char_term ψ).mul_left _).symm
    rw [hswap, ← tsum_mul_left]
    congr 1; ext n
    by_cases hn0 : n = 0
    · subst hn0; simp
    · have hn1 : 1 ≤ n := by omega
      simp only [hn0, hn1, true_and, ↓reduceIte]
      have hfactor : ∑ ψ : DirichletCharacter ℂ M, ψ ((b : ZMod M)⁻¹) * (ψ (n : ZMod M) * h n * Complex.ofReal ((n : ℝ) ^ (-s₀))) =
          (∑ ψ : DirichletCharacter ℂ M, ψ ((b : ZMod M)⁻¹) * ψ (n : ZMod M)) *
            (h n * Complex.ofReal ((n : ℝ) ^ (-s₀))) := by
        rw [sum_mul]
        refine sum_congr rfl fun ψ _ => by ring
      rw [hfactor, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hb_unit (n : ZMod M)]
      have hmod_iff : ((b : ZMod M) = (n : ZMod M)) ↔ n % M = b % M := by
        rw [eq_comm, ZMod.natCast_eq_natCast_iff']
      split_ifs with h1 h2 h3
      · rfl
      · exact absurd (hmod_iff.mpr h1) h2
      · exact absurd (hmod_iff.mp h3) h1
      · simp
  have h1_term : (1 : DirichletCharacter ℂ M) ((b : ZMod M)⁻¹) *
      ∑' n : ℕ, (if n = 0 then (0 : ℂ) else (1 : DirichletCharacter ℂ M) (n : ZMod M) * h n * Complex.ofReal ((n : ℝ) ^ (-s₀))) =
      L₀ := by
    have hb_inv_unit : IsUnit ((b : ZMod M)⁻¹) := by
      exact isUnit_iff_exists_inv.mpr ⟨(b : ZMod M), ZMod.inv_mul_of_unit _ hb_unit⟩
    rw [MulChar.one_apply hb_inv_unit, one_mul]
    congr 1; ext n
    by_cases hn0 : n = 0
    · simp [hn0]
    · simp only [hn0, ↓reduceIte]
      by_cases hcop : Nat.Coprime n q₀
      · have hunit : IsUnit (n : ZMod M) := (ZMod.isUnit_iff_coprime n M).mpr ((hcop_eq n).mpr hcop)
        rw [if_pos hcop, MulChar.one_apply hunit, one_mul]
      · have hnu : ¬ IsUnit (n : ZMod M) := fun hu => hcop ((hcop_eq n).mp ((ZMod.isUnit_iff_coprime n M).mp hu))
        rw [if_neg hcop, MulChar.map_nonunit _ hnu, zero_mul, zero_mul]
  have hprime_diff_sum : ∑' p : Nat.Primes, 2 * ‖h p - 1‖ * ((p : ℕ) : ℝ) ^ (-s₀) ≤
      (1 / 4 : ℝ) * Real.log (Real.log (X : ℝ)) + (640 * Q + 100) := by
    have hsum_pr : Summable (fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-s₀)) := summable_primes_rpow hs0
    have hsum_lhs : Summable (fun p : Nat.Primes => 2 * ‖h p - 1‖ * ((p : ℕ) : ℝ) ^ (-s₀)) := by
      refine (hsum_pr.mul_left 4).of_nonneg_of_le (fun _ => by positivity) fun p => ?_
      have hbd : ‖h p - 1‖ ≤ 2 := by
        calc ‖h p - 1‖ ≤ ‖h p‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = 2 := by rw [hh_norm p p.prop.one_le, norm_one]; norm_num
      have : 2 * ‖h p - 1‖ ≤ 4 := by linarith
      exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hsum_leX : Summable (fun p : Nat.Primes =>
        if (p : ℕ) ≤ X then 2 * ‖h p - 1‖ * ((p : ℕ) : ℝ) ^ (-s₀) else 0) := by
      exact hsum_lhs.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
        (fun _ => by split_ifs <;> [exact le_rfl; positivity])
    have hsum_gtX : Summable (fun p : Nat.Primes =>
        if X < (p : ℕ) then 2 * ‖h p - 1‖ * ((p : ℕ) : ℝ) ^ (-s₀) else 0) := by
      exact hsum_lhs.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
        (fun _ => by split_ifs <;> [exact le_rfl; positivity])
    have hsplit : (∑' p : Nat.Primes, 2 * ‖h p - 1‖ * ((p : ℕ) : ℝ) ^ (-s₀)) =
        (∑' p : Nat.Primes, if (p : ℕ) ≤ X then 2 * ‖h p - 1‖ * ((p : ℕ) : ℝ) ^ (-s₀) else 0) +
        (∑' p : Nat.Primes, if X < (p : ℕ) then 2 * ‖h p - 1‖ * ((p : ℕ) : ℝ) ^ (-s₀) else 0) := by
      rw [← hsum_leX.tsum_add hsum_gtX]
      congr 1; ext p
      by_cases hle : (p : ℕ) ≤ X
      · have hnl : ¬ X < (p : ℕ) := Nat.not_lt.mpr hle
        simp [hle, hnl]
      · have hlt : X < (p : ℕ) := Nat.lt_of_not_ge hle
        simp [hle, hlt]
    rw [hsplit]
    have hhead : (∑' p : Nat.Primes, if (p : ℕ) ≤ X then 2 * ‖h p - 1‖ * ((p : ℕ) : ℝ) ^ (-s₀) else 0) ≤
        (1 / 4 : ℝ) * Real.log (Real.log (X : ℝ)) + (640 * Q + 20) := by
      let S : Finset Nat.Primes := ((Icc 1 X).filter Nat.Prime).attach.map
        ⟨fun p => ⟨p.1, (mem_filter.mp p.2).2⟩, fun _ _ h => Subtype.ext (by injection h)⟩
      rw [tsum_eq_sum (s := S) (fun p hp => by
        by_cases hleX : (p : ℕ) ≤ X
        · exfalso; apply hp
          simp only [S, Finset.mem_map, mem_attach, true_and]
          exact ⟨⟨p.1, mem_filter.mpr ⟨mem_Icc.mpr ⟨p.prop.one_le, hleX⟩, p.prop⟩⟩, rfl⟩
        · simp [hleX])]
      have hsimp : ∑ p ∈ S, (if (p : ℕ) ≤ X then 2 * ‖h p - 1‖ * ((p : ℕ) : ℝ) ^ (-s₀) else 0) =
          ∑ p ∈ (Icc 1 X).filter Nat.Prime, 2 * ‖h p - 1‖ * (p : ℝ) ^ (-s₀) := by
        refine sum_nbij (fun p => (p : ℕ)) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [S, Finset.mem_map, mem_attach, true_and] at hp
          rcases hp with ⟨q, hq⟩; rw [← hq]; exact q.2
        · intro p₁ _ p₂ _ h; exact Subtype.ext h
        · intro p hp
          refine ⟨⟨p, (mem_filter.mp hp).2⟩, ?_, rfl⟩
          exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨⟨p, hp⟩, mem_attach _ _, rfl⟩)
        · intro p hp
          simp only [S, Finset.mem_map, mem_attach, true_and] at hp
          rcases hp with ⟨q, hq⟩
          have hleX : (p : ℕ) ≤ X := by
            rw [← hq]; exact (mem_Icc.mp (mem_filter.mp q.2).1).2
          simp [hleX]
      rw [hsimp]
      let u : ℝ := ∑ p ∈ (Icc 1 X).filter Nat.Prime, 2 * ‖h p - 1‖ * (p : ℝ) ^ (-s₀)
      have hu_nn : 0 ≤ u := sum_nonneg fun _ _ => by positivity
      have hu_le : u ≤ ∑ p ∈ (Icc 1 X).filter Nat.Prime,
          (2 * ‖h p - 1‖ / Real.sqrt (p : ℝ)) * (1 / Real.sqrt (p : ℝ)) := by
        refine sum_le_sum fun p hp => ?_
        have hpp : p.Prime := (mem_filter.mp hp).2
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
        have hrpow_le : (p : ℝ) ^ (-s₀) ≤ 1 / (p : ℝ) := by
          rw [one_div, ← Real.rpow_neg_one]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hpp.one_le) (by linarith)
        have hmul_sq : (2 * ‖h p - 1‖ / Real.sqrt (p : ℝ)) * (1 / Real.sqrt (p : ℝ)) =
            2 * ‖h p - 1‖ * (1 / (p : ℝ)) := by
          rw [div_mul_div_comm, mul_one, Real.mul_self_sqrt hp_pos.le]; ring
        rw [hmul_sq]
        exact mul_le_mul_of_nonneg_left hrpow_le (by positivity)
      have hcs : u ^ 2 ≤
          (∑ p ∈ (Icc 1 X).filter Nat.Prime, (2 * ‖h p - 1‖ / Real.sqrt (p : ℝ)) ^ 2) *
          (∑ p ∈ (Icc 1 X).filter Nat.Prime, (1 / Real.sqrt (p : ℝ)) ^ 2) :=
        (pow_le_pow_left₀ hu_nn hu_le 2).trans (sum_mul_sq_le_sq_mul_sq _ _ _)
      have hfac1 : ∑ p ∈ (Icc 1 X).filter Nat.Prime, (2 * ‖h p - 1‖ / Real.sqrt (p : ℝ)) ^ 2 ≤ 16 * Q := by
        calc ∑ p ∈ (Icc 1 X).filter Nat.Prime, (2 * ‖h p - 1‖ / Real.sqrt (p : ℝ)) ^ 2
            = 8 * ∑ p ∈ (Icc 1 X).filter Nat.Prime, (1 - (h p).re) / (p : ℝ) := by
              rw [mul_sum]
              refine sum_congr rfl fun p hp => ?_
              have hpp : p.Prime := (mem_filter.mp hp).2
              have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
              have hsq : ‖h p - 1‖ ^ 2 = 2 * (1 - (h p).re) := by
                have h1 : ‖h p - 1‖ ^ 2 = ‖h p‖ ^ 2 + ‖(1 : ℂ)‖ ^ 2 - 2 * (h p).re := by
                  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
                    Complex.normSq_apply, Complex.normSq_apply]
                  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
                  ring
                rw [h1, hh_norm p hpp.one_le, norm_one]; ring
              rw [div_pow, mul_pow, Real.sq_sqrt hp_pos.le, hsq]; ring
          _ ≤ 8 * (2 * Q) := by linarith
          _ = 16 * Q := by ring
      have hfac2 : ∑ p ∈ (Icc 1 X).filter Nat.Prime, (1 / Real.sqrt (p : ℝ)) ^ 2 ≤
          20 * Real.log (Real.log (X : ℝ)) + 20 := by
        have heq : ∑ p ∈ (Icc 1 X).filter Nat.Prime, (1 / Real.sqrt (p : ℝ)) ^ 2 =
            ∑ p ∈ (Icc 1 X).filter Nat.Prime, 1 / (p : ℝ) := by
          refine sum_congr rfl fun p hp => ?_
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.pos
          rw [div_pow, one_pow, Real.sq_sqrt hp_pos.le]
        rw [heq]
        exact sum_inv_primes_le (by omega)
      have hu_sq : u ^ 2 ≤ (16 * Q) * (20 * Real.log (Real.log (X : ℝ)) + 20) :=
        hcs.trans (mul_le_mul hfac1 hfac2 (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
      nlinarith
    have htail : (∑' p : Nat.Primes, if X < (p : ℕ) then 2 * ‖h p - 1‖ * ((p : ℕ) : ℝ) ^ (-s₀) else 0) ≤ 80 := by
      have hle : ∑' p : Nat.Primes, (if X < (p : ℕ) then 2 * ‖h p - 1‖ * ((p : ℕ) : ℝ) ^ (-s₀) else 0) ≤
          4 * ∑' p : Nat.Primes, if X < (p : ℕ) then ((p : ℕ) : ℝ) ^ (-s₀) else 0 := by
        rw [← tsum_mul_left]
        refine Summable.tsum_le_tsum (fun p => ?_) hsum_gtX
          ((hsum_pr.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
            (fun _ => by split_ifs <;> [exact le_rfl; positivity])).mul_left 4)
        split_ifs
        · have hbd : ‖h p - 1‖ ≤ 2 := by
            calc ‖h p - 1‖ ≤ ‖h p‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
              _ = 2 := by rw [hh_norm p p.prop.one_le, norm_one]; norm_num
          exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        · simp
      have htail_eq : (∑' p : Nat.Primes, if X < (p : ℕ) then ((p : ℕ) : ℝ) ^ (-s₀) else 0) =
          ∑' p : Nat.Primes, if (p : ℕ) ≤ X then (0 : ℝ) else ((p : ℕ) : ℝ) ^ (-(1 + 1 / Real.log (X : ℝ))) := by
        congr 1; ext p; by_cases hle : (p : ℕ) ≤ X
        · have hnl : ¬ X < (p : ℕ) := Nat.not_lt.mpr hle
          simp [hle, hnl]
        · have hlt : X < (p : ℕ) := Nat.lt_of_not_ge hle
          simp [hle, hlt, s₀]
      rw [htail_eq] at hle
      linarith [tsum_primes_gt_rpow_le (show 3 ≤ X by omega)]
    linarith
  have hnonprinc : ∀ ψ : DirichletCharacter ℂ M, ψ ≠ 1 →
      ‖∑' n : ℕ, if n = 0 then (0 : ℂ) else ψ (n : ZMod M) * h n * Complex.ofReal ((n : ℝ) ^ (-s₀))‖ ≤
        (M : ℝ) * Real.exp (640 * Q + 100) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) := by
    intro ψ hψ
    let f₁ : ℕ →*₀ ℂ := {
      toFun := fun n => if n = 0 then 0 else ψ (n : ZMod M) * h n * Complex.ofReal ((n : ℝ) ^ (-s₀))
      map_zero' := by simp
      map_one' := by simp
      map_mul' := fun m n => by
        by_cases hm : m = 0
        · subst hm; simp
        by_cases hn : n = 0
        · subst hn; simp
        have hmn : m * n ≠ 0 := mul_ne_zero hm hn
        simp only [hm, hn, hmn, ↓reduceIte, Nat.cast_mul, map_mul]
        rw [Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]; push_cast; ring }
    let f₂ : ℕ →*₀ ℂ := {
      toFun := fun n => if n = 0 then 0 else ψ (n : ZMod M) * Complex.ofReal ((n : ℝ) ^ (-s₀))
      map_zero' := by simp
      map_one' := by simp
      map_mul' := fun m n => by
        by_cases hm : m = 0
        · subst hm; simp
        by_cases hn : n = 0
        · subst hn; simp
        have hmn : m * n ≠ 0 := mul_ne_zero hm hn
        simp only [hm, hn, hmn, ↓reduceIte, Nat.cast_mul, map_mul]
        rw [Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]; push_cast; ring }
    have hbd₁ : ∀ n, 1 ≤ n → ‖f₁ n‖ ≤ (n : ℝ) ^ (-s₀) := by
      intro n hn
      simp only [f₁, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, show n ≠ 0 by omega, ↓reduceIte]
      rw [norm_mul, norm_mul, hh_norm n hn, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
      exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) (dirichlet_norm_le_one ψ _)
    have hbd₂ : ∀ n, 1 ≤ n → ‖f₂ n‖ ≤ (n : ℝ) ^ (-s₀) := by
      intro n hn
      simp only [f₂, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, show n ≠ 0 by omega, ↓reduceIte]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
      exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) (dirichlet_norm_le_one ψ _)
    have hrat := euler_ratio_norm_le hs0 hbd₁ hbd₂
    have hL2 : ‖∑' n : ℕ, f₂ n‖ ≤ (M : ℝ) := nonprincipal_dirichletL_le ψ hψ hs0
    have hdiff_le : ∑' p : Nat.Primes, 2 * ‖f₁ p - f₂ p‖ ≤
        ∑' p : Nat.Primes, 2 * ‖h p - 1‖ * ((p : ℕ) : ℝ) ^ (-s₀) := by
      have hsum_pr : Summable (fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-s₀)) := summable_primes_rpow hs0
      have hsum_R : Summable (fun p : Nat.Primes => 2 * ‖h p - 1‖ * ((p : ℕ) : ℝ) ^ (-s₀)) := by
        refine (hsum_pr.mul_left 4).of_nonneg_of_le (fun _ => by positivity) fun p => ?_
        have hbd : ‖h p - 1‖ ≤ 2 := by
          calc ‖h p - 1‖ ≤ ‖h p‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
            _ = 2 := by rw [hh_norm p p.prop.one_le, norm_one]; norm_num
        exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      have hpw : ∀ p : Nat.Primes, 2 * ‖f₁ p - f₂ p‖ ≤ 2 * ‖h p - 1‖ * ((p : ℕ) : ℝ) ^ (-s₀) := by
        intro p
        simp only [f₁, f₂, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, p.prop.ne_zero, ↓reduceIte]
        have heq : ψ ((p : ℕ) : ZMod M) * h p * Complex.ofReal (((p : ℕ) : ℝ) ^ (-s₀)) -
            ψ ((p : ℕ) : ZMod M) * Complex.ofReal (((p : ℕ) : ℝ) ^ (-s₀)) =
            ψ ((p : ℕ) : ZMod M) * ((h p - 1) * Complex.ofReal (((p : ℕ) : ℝ) ^ (-s₀))) := by ring
        rw [heq, norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
        have h1 : ‖ψ ((p : ℕ) : ZMod M)‖ * (‖h p - 1‖ * ((p : ℕ) : ℝ) ^ (-s₀)) ≤
            1 * (‖h p - 1‖ * ((p : ℕ) : ℝ) ^ (-s₀)) :=
          mul_le_mul_of_nonneg_right (dirichlet_norm_le_one ψ _) (by positivity)
        linarith
      exact Summable.tsum_le_tsum hpw
        (hsum_R.of_nonneg_of_le (fun _ => by positivity) hpw) hsum_R
    have hexp_bd : Real.exp (∑' p : Nat.Primes, 2 * ‖f₁ p - f₂ p‖) ≤
        Real.exp (640 * Q + 100) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) := by
      calc Real.exp (∑' p : Nat.Primes, 2 * ‖f₁ p - f₂ p‖)
          ≤ Real.exp ((1 / 4 : ℝ) * Real.log (Real.log (X : ℝ)) + (640 * Q + 100)) :=
            Real.exp_le_exp.mpr (hdiff_le.trans hprime_diff_sum)
        _ = Real.exp (640 * Q + 100) * Real.exp ((1 / 4 : ℝ) * Real.log (Real.log (X : ℝ))) := by
            rw [Real.exp_add, mul_comm]
        _ = Real.exp (640 * Q + 100) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) := by
            congr 1; rw [Real.rpow_def_of_pos hlogX_pos, mul_comm]
    calc ‖∑' n : ℕ, f₁ n‖
        ≤ ‖∑' n : ℕ, f₂ n‖ * Real.exp (∑' p : Nat.Primes, 2 * ‖f₁ p - f₂ p‖) := hrat
      _ ≤ (M : ℝ) * (Real.exp (640 * Q + 100) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ)) :=
          mul_le_mul hL2 hexp_bd (Real.exp_pos _).le (Nat.cast_nonneg M)
      _ = (M : ℝ) * Real.exp (640 * Q + 100) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) := by ring
  have hsub : (M.totient : ℂ) *
      ((∑' n : ℕ, if 1 ≤ n ∧ n % M = b % M then h n * Complex.ofReal ((n : ℝ) ^ (-s₀)) else 0) -
        (1 / (M.totient : ℝ) : ℂ) * L₀) =
      ∑ ψ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ M), ψ ((b : ZMod M)⁻¹) *
        ∑' n : ℕ, if n = 0 then (0 : ℂ) else ψ (n : ZMod M) * h n * Complex.ofReal ((n : ℝ) ^ (-s₀)) := by
    have hphi_ne : (M.totient : ℂ) ≠ 0 := by exact_mod_cast hphi_pos.ne'
    have hmul_sub : (M.totient : ℂ) *
        ((∑' n : ℕ, if 1 ≤ n ∧ n % M = b % M then h n * Complex.ofReal ((n : ℝ) ^ (-s₀)) else 0) -
          (1 / (M.totient : ℝ) : ℂ) * L₀) =
        (M.totient : ℂ) * (∑' n : ℕ, if 1 ≤ n ∧ n % M = b % M then h n * Complex.ofReal ((n : ℝ) ^ (-s₀)) else 0) - L₀ := by
      have : (M.totient : ℂ) * ((1 / (M.totient : ℝ) : ℂ) * L₀) = L₀ := by
        simp only [one_div, Complex.ofReal_inv, Complex.ofReal_natCast]
        rw [← mul_assoc, mul_inv_cancel₀ hphi_ne, one_mul]
      rw [mul_sub, this]
    rw [hmul_sub, horth, ← add_sum_erase _ _ (mem_univ (1 : DirichletCharacter ℂ M)), h1_term]
    ring
  have hnorm_sub : (M.totient : ℝ) *
      ‖(∑' n : ℕ, if 1 ≤ n ∧ n % M = b % M then h n * Complex.ofReal ((n : ℝ) ^ (-s₀)) else 0) -
        (1 / (M.totient : ℝ) : ℂ) * L₀‖ ≤
      (M.totient : ℝ) * ((M : ℝ) * Real.exp (640 * Q + 100) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ)) := by
    have hlhs : (M.totient : ℝ) *
        ‖(∑' n : ℕ, if 1 ≤ n ∧ n % M = b % M then h n * Complex.ofReal ((n : ℝ) ^ (-s₀)) else 0) -
          (1 / (M.totient : ℝ) : ℂ) * L₀‖ =
        ‖(M.totient : ℂ) *
          ((∑' n : ℕ, if 1 ≤ n ∧ n % M = b % M then h n * Complex.ofReal ((n : ℝ) ^ (-s₀)) else 0) -
            (1 / (M.totient : ℝ) : ℂ) * L₀)‖ := by
      rw [norm_mul, Complex.norm_natCast]
    rw [hlhs, hsub]
    calc ‖∑ ψ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ M), ψ ((b : ZMod M)⁻¹) *
            ∑' n : ℕ, if n = 0 then (0 : ℂ) else ψ (n : ZMod M) * h n * Complex.ofReal ((n : ℝ) ^ (-s₀))‖
        ≤ ∑ ψ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ M),
            ‖ψ ((b : ZMod M)⁻¹) *
              ∑' n : ℕ, if n = 0 then (0 : ℂ) else ψ (n : ZMod M) * h n * Complex.ofReal ((n : ℝ) ^ (-s₀))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _ψ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ M),
            ((M : ℝ) * Real.exp (640 * Q + 100) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ)) := by
          refine sum_le_sum fun ψ hψ => ?_
          rw [norm_mul]
          calc ‖ψ ((b : ZMod M)⁻¹)‖ * _
              ≤ 1 * ((M : ℝ) * Real.exp (640 * Q + 100) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ)) :=
                mul_le_mul (dirichlet_norm_le_one ψ _) (hnonprinc ψ (ne_of_mem_erase hψ))
                  (norm_nonneg _) zero_le_one
            _ = _ := one_mul _
      _ = ((Finset.univ.erase (1 : DirichletCharacter ℂ M)).card : ℝ) *
            ((M : ℝ) * Real.exp (640 * Q + 100) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (M.totient : ℝ) * ((M : ℝ) * Real.exp (640 * Q + 100) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have hcard : (Finset.univ.erase (1 : DirichletCharacter ℂ M)).card ≤ Fintype.card (DirichletCharacter ℂ M) :=
            card_le_univ _
          have htot : Fintype.card (DirichletCharacter ℂ M) ≤ M.totient := by
            have h1 := DirichletCharacter.sum_char_inv_mul_char_eq ℂ (isUnit_one : IsUnit (1 : ZMod M)) 1
            have hinv1 : (1 : ZMod M)⁻¹ = 1 := by
              simpa using ZMod.inv_mul_of_unit (1 : ZMod M) isUnit_one
            rw [hinv1] at h1
            simp only [map_one, mul_one, sum_const, Finset.card_univ, nsmul_eq_mul,
              ↓reduceIte] at h1
            exact ((Nat.cast_inj (R := ℂ)).mp h1).le
          exact_mod_cast hcard.trans htot
  exact le_of_mul_le_mul_left hnorm_sub hphi_pos
end
end E67H2

/- The step from two lemmas of the merged proof: the equidistribution of a 1-pretentious
multiplicative function in coprime residue classes, and the size of its Euler sum. -/

namespace E67Derive
open Filter Finset
open scoped BigOperators Topology Classical

noncomputable def L0 (h : ℕ →*₀ ℂ) (s : ℝ) (q₀ : ℕ) : ℂ :=
  ∑' n : ℕ, if n = 0 then (0 : ℂ) else
    if Nat.Coprime n q₀ then h n * Complex.ofReal ((n : ℝ) ^ (-s)) else 0

noncomputable def AP (h : ℕ →*₀ ℂ) (s : ℝ) (M b : ℕ) : ℂ :=
  ∑' n : ℕ, if 1 ≤ n ∧ n % M = b % M then h n * Complex.ofReal ((n : ℝ) ^ (-s)) else 0

noncomputable def Fg (N g : ℕ) (s : ℝ) : ℝ :=
  (g : ℝ) ^ (-s) * (∏ p ∈ (N / g).primeFactors, (1 - (p : ℝ) ^ (-s))) / ((N / g).totient : ℝ)

lemma rpow_neg_nonneg' (n : ℕ) (s : ℝ) : 0 ≤ (n : ℝ) ^ (-s) :=
  Real.rpow_nonneg (Nat.cast_nonneg _) _

lemma norm_term_le {h : ℕ →*₀ ℂ} (hn : ∀ n, ‖h n‖ ≤ 1) (s : ℝ) (n : ℕ) :
    ‖h n * Complex.ofReal ((n : ℝ) ^ (-s))‖ ≤ (n : ℝ) ^ (-s) := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (rpow_neg_nonneg' n s)]
  exact mul_le_of_le_one_left (rpow_neg_nonneg' n s) (hn n)

lemma summ_of_le {f : ℕ → ℂ} {s : ℝ} (hs : 1 < s) (hf : ∀ n, ‖f n‖ ≤ (n : ℝ) ^ (-s)) :
    Summable f := by
  have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-s)) := by
    simpa [Real.rpow_neg (Nat.cast_nonneg _)] using (Real.summable_nat_rpow_inv.mpr hs)
  exact Summable.of_norm_bounded (g := fun n : ℕ => (n : ℝ) ^ (-s)) h1 hf

lemma h_eq_one_of_primes {h : ℕ →*₀ ℂ} {q : ℕ} (hq1 : ∀ p, p.Prime → p ∣ q → h p = 1) :
    ∀ n, n ≠ 0 → (∀ p, p.Prime → p ∣ n → p ∣ q) → h n = 1 := by
  intro n
  induction n using Nat.recOnMul with
  | zero => intro h0; exact absurd rfl h0
  | one => intro _ _; exact map_one h
  | prime p hp => intro _ hd; exact hq1 p hp (hd p hp dvd_rfl)
  | mul a b ha hb =>
    intro hab hd
    have ha0 : a ≠ 0 := left_ne_zero_of_mul hab
    have hb0 : b ≠ 0 := right_ne_zero_of_mul hab
    rw [map_mul, ha ha0 (fun p hp hpa => hd p hp (dvd_mul_of_dvd_left hpa b)),
      hb hb0 (fun p hp hpb => hd p hp (dvd_mul_of_dvd_right hpb a)), one_mul]

lemma L0_mul_prime_dvd {h : ℕ →*₀ ℂ} {s : ℝ} {p q₀ : ℕ} (hd : p ∣ q₀) :
    L0 h s (p * q₀) = L0 h s q₀ := by
  unfold L0
  refine tsum_congr fun n => ?_
  have hc : Nat.Coprime n (p * q₀) ↔ Nat.Coprime n q₀ := by
    rw [Nat.coprime_mul_iff_right]
    exact ⟨And.right, fun hq => ⟨Nat.Coprime.coprime_dvd_right hd hq, hq⟩⟩
  by_cases hn : n = 0
  · simp [hn]
  · by_cases hq : Nat.Coprime n q₀
    · rw [if_neg hn, if_neg hn, if_pos (hc.mpr hq), if_pos hq]
    · rw [if_neg hn, if_neg hn, if_neg (fun h' => hq (hc.mp h')), if_neg hq]

lemma L0_mul_prime_ndvd {h : ℕ →*₀ ℂ} (hn1 : ∀ n, ‖h n‖ ≤ 1) {s : ℝ} (hs : 1 < s)
    {p q₀ : ℕ} (hp : p.Prime) (hp1 : h p = 1) (hd : ¬ p ∣ q₀) :
    L0 h s (p * q₀) = (1 - Complex.ofReal ((p : ℝ) ^ (-s))) * L0 h s q₀ := by
  let A : ℕ → ℂ := fun n => if n = 0 then (0 : ℂ) else
    if Nat.Coprime n q₀ then h n * Complex.ofReal ((n : ℝ) ^ (-s)) else 0
  let B : ℕ → ℂ := fun n => if n = 0 then (0 : ℂ) else
    if Nat.Coprime n (p * q₀) then h n * Complex.ofReal ((n : ℝ) ^ (-s)) else 0
  let D : ℕ → ℂ := fun n => if n = 0 then (0 : ℂ) else
    if Nat.Coprime n q₀ ∧ p ∣ n then h n * Complex.ofReal ((n : ℝ) ^ (-s)) else 0
  have bound : ∀ (c : Prop) [Decidable c] (n : ℕ),
      ‖(if n = 0 then (0 : ℂ) else if c then h n * Complex.ofReal ((n : ℝ) ^ (-s)) else 0)‖ ≤
        (n : ℝ) ^ (-s) := by
    intro c _ n
    split_ifs
    · simpa using rpow_neg_nonneg' n s
    · exact norm_term_le hn1 s n
    · simpa using rpow_neg_nonneg' n s
  have hB : Summable B := summ_of_le hs (fun n => bound _ n)
  have hD : Summable D := summ_of_le hs (fun n => bound _ n)
  have hsplit : ∀ n, A n = B n + D n := by
    intro n
    simp only [A, B, D]
    by_cases hn : n = 0
    · simp [hn]
    rw [if_neg hn, if_neg hn, if_neg hn]
    by_cases hq : Nat.Coprime n q₀
    · by_cases hpn : p ∣ n
      · have hnc : ¬ Nat.Coprime n (p * q₀) := by
          intro hc
          have := Nat.Coprime.coprime_dvd_right (dvd_mul_right p q₀) hc
          exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.symm this) hpn)
        rw [if_pos hq, if_neg hnc, if_pos ⟨hq, hpn⟩, zero_add]
      · have hc : Nat.Coprime n (p * q₀) :=
          Nat.coprime_mul_iff_right.mpr ⟨(Nat.Prime.coprime_iff_not_dvd hp).mpr hpn |>.symm, hq⟩
        rw [if_pos hq, if_pos hc, if_neg (fun h' => hpn h'.2), add_zero]
    · have hnc : ¬ Nat.Coprime n (p * q₀) := fun hc => hq (Nat.coprime_mul_iff_right.mp hc).2
      rw [if_neg hq, if_neg hnc, if_neg (fun h' => hq h'.1), add_zero]
  have hsum : L0 h s q₀ = L0 h s (p * q₀) + ∑' n, D n := by
    change ∑' n, A n = ∑' n, B n + ∑' n, D n
    rw [← Summable.tsum_add hB hD]
    exact tsum_congr hsplit
  have hcopp : Nat.Coprime p q₀ := (Nat.Prime.coprime_iff_not_dvd hp).mpr hd
  have hDsum : ∑' n, D n = Complex.ofReal ((p : ℝ) ^ (-s)) * L0 h s q₀ := by
    rw [← (mul_right_injective₀ hp.ne_zero).tsum_eq]
    · unfold L0
      rw [← tsum_mul_left]
      refine tsum_congr fun m => ?_
      simp only [D]
      by_cases hm : m = 0
      · simp [hm]
      have hpm : p * m ≠ 0 := mul_ne_zero hp.ne_zero hm
      rw [if_neg hpm, if_neg hm]
      have hc : (Nat.Coprime (p * m) q₀ ∧ p ∣ p * m) ↔ Nat.Coprime m q₀ := by
        rw [Nat.coprime_mul_iff_left]
        exact ⟨fun h' => h'.1.2, fun h' => ⟨⟨hcopp, h'⟩, dvd_mul_right p m⟩⟩
      by_cases hq : Nat.Coprime m q₀
      · rw [if_pos (hc.mpr hq), if_pos hq, map_mul, hp1, one_mul, Nat.cast_mul,
          Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), Complex.ofReal_mul]
        ring
      · rw [if_neg (fun h' => hq (hc.mp h')), if_neg hq, mul_zero]
    · intro n hn
      rw [Function.mem_support] at hn
      simp only [D] at hn
      by_cases hn0 : n = 0
      · exact absurd (by simp [hn0]) hn
      rw [if_neg hn0] at hn
      by_cases hc : Nat.Coprime n q₀ ∧ p ∣ n
      · obtain ⟨m, rfl⟩ := hc.2
        exact ⟨m, rfl⟩
      · exact absurd (by rw [if_neg hc]) hn
  rw [hDsum] at hsum
  rw [sub_mul, one_mul]
  exact eq_sub_of_add_eq hsum.symm

lemma L0_euler {h : ℕ →*₀ ℂ} (hn1 : ∀ n, ‖h n‖ ≤ 1) {s : ℝ} (hs : 1 < s) :
    ∀ M : ℕ, 0 < M → (∀ p, p.Prime → p ∣ M → h p = 1) →
      L0 h s M = Complex.ofReal (∏ p ∈ M.primeFactors, (1 - (p : ℝ) ^ (-s))) * L0 h s 1 := by
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
  intro hM hpM
  by_cases hM1 : M = 1
  · subst hM1
    simp
  have hpr : M.minFac.Prime := Nat.minFac_prime hM1
  have hp1 : h M.minFac = 1 := hpM _ hpr (Nat.minFac_dvd M)
  obtain ⟨M', hM'⟩ := Nat.minFac_dvd M
  generalize M.minFac = p at hpr hp1 hM'
  subst hM'
  have hM'pos : 0 < M' := by
    rcases Nat.eq_zero_or_pos M' with h0 | h0
    · rw [h0, mul_zero] at hM; omega
    · exact h0
  have hlt : M' < p * M' := by
    have := hpr.two_le
    nlinarith
  have ih' := ih M' hlt hM'pos (fun r hr hrd => hpM r hr (Dvd.dvd.mul_left hrd p))
  by_cases hd : p ∣ M'
  · rw [L0_mul_prime_dvd hd, ih', Nat.primeFactors_mul hpr.ne_zero hM'pos.ne', hpr.primeFactors]
    congr 3
    exact (Finset.union_eq_right.mpr (Finset.singleton_subset_iff.mpr
      (Nat.mem_primeFactors.mpr ⟨hpr, hd, hM'pos.ne'⟩))).symm
  · rw [L0_mul_prime_ndvd hn1 hs hpr hp1 hd, ih', Nat.primeFactors_mul hpr.ne_zero hM'pos.ne',
      hpr.primeFactors, ← Finset.insert_eq,
      Finset.prod_insert (fun h' => hd (Nat.dvd_of_mem_primeFactors h'))]
    push_cast
    ring

lemma AP_scale {h : ℕ →*₀ ℂ} {s : ℝ} {g M b' : ℕ} (hg : 0 < g) (hgh : h g = 1) :
    AP h s (g * M) (g * b') = Complex.ofReal ((g : ℝ) ^ (-s)) * AP h s M b' := by
  unfold AP
  rw [← tsum_mul_left, ← (mul_right_injective₀ hg.ne').tsum_eq]
  · refine tsum_congr fun m => ?_
    have hc : (1 ≤ g * m ∧ (g * m) % (g * M) = (g * b') % (g * M)) ↔
        (1 ≤ m ∧ m % M = b' % M) := by
      rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, Nat.eq_of_mul_eq_mul_left hg h2⟩
        rcases Nat.eq_zero_or_pos m with h0 | h0
        · rw [h0, mul_zero] at h1; omega
        · exact h0
      · rintro ⟨h1, h2⟩
        exact ⟨Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hg.ne' (by omega)), by rw [h2]⟩
    by_cases hm : 1 ≤ m ∧ m % M = b' % M
    · rw [if_pos (hc.mpr hm), if_pos hm, map_mul, hgh, one_mul, Nat.cast_mul,
        Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), Complex.ofReal_mul]
      ring
    · rw [if_neg (fun h' => hm (hc.mp h')), if_neg hm, mul_zero]
  · intro n hn
    rw [Function.mem_support] at hn
    by_cases hc : 1 ≤ n ∧ n % (g * M) = (g * b') % (g * M)
    · have hdiv : g ∣ n := by
        have e := Nat.mod_add_div n (g * M)
        rw [hc.2, Nat.mul_mod_mul_left] at e
        rw [← e]
        exact Nat.dvd_add (Nat.dvd_mul_right _ _) (Dvd.dvd.mul_right (Nat.dvd_mul_right _ _) _)
      obtain ⟨m, rfl⟩ := hdiv
      exact ⟨m, rfl⟩
    · exact absurd (by rw [if_neg hc]) hn

lemma decomp (N b : ℕ) (hN : 0 < N) :
    ∃ g M b' : ℕ, 0 < g ∧ 0 < M ∧ N = g * M ∧ b = g * b' ∧ Nat.Coprime b' M := by
  have hg : 0 < Nat.gcd b N := Nat.gcd_pos_of_pos_right b hN
  refine ⟨Nat.gcd b N, N / Nat.gcd b N, b / Nat.gcd b N, hg, ?_, ?_, ?_,
    Nat.coprime_div_gcd_div_gcd hg⟩
  · exact Nat.div_pos (Nat.le_of_dvd hN (Nat.gcd_dvd_right b N)) hg
  · exact (Nat.mul_div_cancel' (Nat.gcd_dvd_right b N)).symm
  · exact (Nat.mul_div_cancel' (Nat.gcd_dvd_left b N)).symm

lemma Fg_one {N g : ℕ} (hN : 0 < N) (hg : g ∣ N) : Fg N g 1 = 1 / (N : ℝ) := by
  have hgpos : 0 < g := Nat.pos_of_dvd_of_pos hg hN
  obtain ⟨M, rfl⟩ := hg
  have hMpos : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h0 | h0
    · rw [h0, mul_zero] at hN; omega
    · exact h0
  have hdiv : g * M / g = M := Nat.mul_div_cancel_left M hgpos
  unfold Fg
  rw [hdiv]
  have htot : (M.totient : ℝ) = M * ∏ p ∈ M.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have e := congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors M)
    push_cast at e
    exact e
  have hP : ∏ p ∈ M.primeFactors, (1 - (p : ℝ)⁻¹) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    exact ne_of_gt (by linarith)
  have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hgpos.ne'
  have hMR : (M : ℝ) ≠ 0 := by exact_mod_cast hMpos.ne'
  simp only [Real.rpow_neg_one]
  set P := ∏ p ∈ M.primeFactors, (1 - (p : ℝ)⁻¹) with hPdef
  rw [htot, Nat.cast_mul]
  field_simp

lemma Fg_cont (N g : ℕ) (hg : 0 < g) : Continuous (Fg N g) := by
  have hc : ∀ a : ℕ, 0 < a → Continuous (fun s : ℝ => (a : ℝ) ^ (-s)) := fun a ha =>
    continuous_const.rpow continuous_neg (fun _ => Or.inl (by exact_mod_cast ha.ne'))
  unfold Fg
  exact ((hc g hg).mul (continuous_finsetProd _ fun p hp =>
    continuous_const.sub (hc p (Nat.pos_of_mem_primeFactors hp)))).div_const _

lemma s_tendsto : Tendsto (fun X : ℕ => 1 + 1 / Real.log (X : ℝ)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h2 := h1.inv_tendsto_atTop
  have h3 : Tendsto (fun X : ℕ => 1 + (Real.log (X : ℝ))⁻¹) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add h2
  simpa [one_div] using h3

lemma eventually_cond (N : ℕ) (hN : 0 < N) (K c : ℝ) (hc : 0 < c) :
    ∀ᶠ X : ℕ in atTop, 100 ≤ X ∧ K * Real.log (X : ℝ) ^ (1 / 4 : ℝ) ≤ c * Real.log (X : ℝ) ∧
      ∀ g ∈ N.divisors, |Fg N g (1 + 1 / Real.log (X : ℝ)) - 1 / (N : ℝ)| ≤ c := by
  refine (eventually_ge_atTop 100).and (Filter.Eventually.and ?_ ?_)
  · have hL : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have h34 : Tendsto (fun X : ℕ => Real.log (X : ℝ) ^ (3 / 4 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp hL
    filter_upwards [h34.eventually_ge_atTop (K / c), hL.eventually_ge_atTop 1] with X hX hX1
    have hpos : 0 < Real.log (X : ℝ) := by linarith
    have hsplit : Real.log (X : ℝ) =
        Real.log (X : ℝ) ^ (1 / 4 : ℝ) * Real.log (X : ℝ) ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add hpos]
      norm_num
    have h14 : 0 ≤ Real.log (X : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg hpos.le _
    rw [div_le_iff₀ hc] at hX
    calc K * Real.log (X : ℝ) ^ (1 / 4 : ℝ)
        ≤ (Real.log (X : ℝ) ^ (3 / 4 : ℝ) * c) * Real.log (X : ℝ) ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right hX h14
      _ = c * (Real.log (X : ℝ) ^ (1 / 4 : ℝ) * Real.log (X : ℝ) ^ (3 / 4 : ℝ)) := by ring
      _ = c * Real.log (X : ℝ) := by rw [← hsplit]
  · rw [Filter.eventually_all_finset]
    intro g hg
    have hgN : g ∣ N := Nat.dvd_of_mem_divisors hg
    have hgpos : 0 < g := Nat.pos_of_dvd_of_pos hgN hN
    have ht : Tendsto (fun X : ℕ => Fg N g (1 + 1 / Real.log (X : ℝ))) atTop
        (𝓝 (1 / (N : ℝ))) := by
      rw [← Fg_one hN hgN]
      exact ((Fg_cont N g hgpos).tendsto 1).comp s_tendsto
    filter_upwards [(Metric.tendsto_nhds.mp ht) c hc] with X hX
    rw [Real.dist_eq] at hX
    exact hX.le

theorem derive_H2 : OMA.R_Erdos67_erdos_67_R1_H2_R1.H2 := by
  intro Q hQ
  refine ⟨Real.exp (-(3 * Q + 47)), Real.exp_pos _, ?_⟩
  intro q k hq hqQ hk η hη
  have hNpos : 0 < q ^ k := pow_pos hq k
  have hNR : (0 : ℝ) < ((q ^ k : ℕ) : ℝ) := by exact_mod_cast hNpos
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp
    (eventually_cond (q ^ k) hNpos (((q ^ k : ℕ) : ℝ) * Real.exp (640 * Q + 100))
      (η / (4 * ((q ^ k : ℕ) : ℝ))) (by positivity))
  refine ⟨max X₁ 3, le_max_right _ _, ?_⟩
  intro X hX h h0 hmul hnorm hq1 hdist
  obtain ⟨hX100, hKL, hFg⟩ := hX₁ X (le_of_max_le_left hX)
  have h1 : h 1 = 1 := by
    have e := hmul 1 1
    simp only [mul_one] at e
    have hne : h 1 ≠ 0 := by
      intro hz
      have := hnorm 1 le_rfl
      rw [hz, norm_zero] at this
      exact zero_ne_one this
    exact mul_left_cancel₀ hne (e.symm.trans (mul_one _).symm)
  let hh : ℕ →*₀ ℂ :=
    { toFun := h, map_zero' := h0, map_one' := h1, map_mul' := hmul }
  have hhn : ∀ n, ‖hh n‖ ≤ 1 := by
    intro n
    rcases Nat.eq_zero_or_pos n with hn | hn
    · change ‖h n‖ ≤ 1
      rw [hn, h0, norm_zero]
      exact zero_le_one
    · exact (hnorm n hn).le
  have hlogX : 1 < Real.log (X : ℝ) := by
    have hX100R : (100 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX100
    have e1 : Real.exp 1 < (X : ℝ) := by linarith [Real.exp_one_lt_d9]
    exact (Real.lt_log_iff_exp_lt (by linarith)).mpr e1
  have hlogpos : 0 < Real.log (X : ℝ) := by linarith
  set s : ℝ := 1 + 1 / Real.log (X : ℝ) with hs_def
  have hs : 1 < s := by
    have : 0 < 1 / Real.log (X : ℝ) := by positivity
    linarith
  have hdist2 : ∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime, (1 - (hh p).re) / (p : ℝ) ≤ 2 * Q :=
    le_trans hdist (by linarith)
  have hL0 := E67H2.L0_norm_bounds (q₀ := 1) hQ (by exact_mod_cast hQ) hX100 (h := hh)
    hnorm hdist2
  obtain ⟨hSlo, hShi⟩ := hL0
  have hSlo' : Real.exp (-(3 * Q + 47)) * Real.log (X : ℝ) ≤ ‖L0 hh s 1‖ := hSlo
  have hShi' : ‖L0 hh s 1‖ ≤ 2 * Real.log (X : ℝ) := hShi
  refine ⟨L0 hh s 1, hSlo', ?_⟩
  intro b
  obtain ⟨g, M, b', hgpos, hMpos, hNgM, rfl, hcop⟩ := decomp (q ^ k) b hNpos
  -- the shifted sum is the arithmetic-progression sum
  have hT : (∑' n : ℕ, if (n + 1) % (q ^ k) = (g * b') % (q ^ k) then
      h (n + 1) / Complex.ofReal (((n + 1 : ℕ) : ℝ) ^ s) else 0) = AP hh s (q ^ k) (g * b') := by
    unfold AP
    have hsupp : Function.support (fun n : ℕ => if 1 ≤ n ∧ n % (q ^ k) = (g * b') % (q ^ k) then
        hh n * Complex.ofReal ((n : ℝ) ^ (-s)) else 0) ⊆ Set.range (fun n : ℕ => n + 1) := by
      intro n hn
      rw [Function.mem_support] at hn
      by_cases hc : 1 ≤ n ∧ n % (q ^ k) = (g * b') % (q ^ k)
      · exact ⟨n - 1, show n - 1 + 1 = n by omega⟩
      · exact absurd (by rw [if_neg hc]) hn
    rw [← (add_left_injective 1).tsum_eq hsupp]
    refine tsum_congr fun n => ?_
    have hc : (1 ≤ n + 1 ∧ (n + 1) % (q ^ k) = (g * b') % (q ^ k)) ↔
        (n + 1) % (q ^ k) = (g * b') % (q ^ k) := ⟨And.right, fun h' => ⟨by omega, h'⟩⟩
    by_cases hn : (n + 1) % (q ^ k) = (g * b') % (q ^ k)
    · rw [if_pos hn, if_pos (hc.mpr hn), Real.rpow_neg (Nat.cast_nonneg _),
        Complex.ofReal_inv, div_eq_mul_inv]
      rfl
    · rw [if_neg hn, if_neg (fun h' => hn (hc.mp h'))]
  rw [hT]
  have hgN : g ∣ q ^ k := ⟨M, hNgM⟩
  have hprimes : ∀ r, r.Prime → r ∣ q ^ k → hh r = 1 :=
    fun r hr hrd => hq1 r hr (hr.dvd_of_dvd_pow hrd)
  have hhg : hh g = 1 := h_eq_one_of_primes (q := q ^ k) hprimes g hgpos.ne'
    (fun r _ hrd => hrd.trans hgN)
  have hAP : AP hh s (q ^ k) (g * b') = Complex.ofReal ((g : ℝ) ^ (-s)) * AP hh s M b' := by
    rw [hNgM]
    exact AP_scale hgpos hhg
  rw [hAP]
  have : NeZero M := ⟨hMpos.ne'⟩
  have hE : ‖AP hh s M b' - (1 / (M.totient : ℝ) : ℂ) * L0 hh s M‖ ≤
      (M : ℝ) * Real.exp (640 * Q + 100) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) :=
    E67H2.equidist_h_coprime_ap (q₀ := M) (M := M) (b := b') (fun _ => Iff.rfl) hcop hQ hX100
      (h := hh) hnorm hdist2
  have hEul : L0 hh s M = Complex.ofReal (∏ p ∈ M.primeFactors, (1 - (p : ℝ) ^ (-s))) *
      L0 hh s 1 :=
    L0_euler hhn hs M hMpos (fun r hr hrd => hprimes r hr (hrd.trans ⟨g, by rw [hNgM]; ring⟩))
  have hNg : q ^ k / g = M := by rw [hNgM]; exact Nat.mul_div_cancel_left M hgpos
  have hFgv : Fg (q ^ k) g s = (g : ℝ) ^ (-s) * (∏ p ∈ M.primeFactors, (1 - (p : ℝ) ^ (-s))) /
      (M.totient : ℝ) := by
    unfold Fg
    rw [hNg]
  have hFgb := hFg g (Nat.mem_divisors.mpr ⟨hgN, hNpos.ne'⟩)
  rw [hFgv] at hFgb
  set G : ℝ := (g : ℝ) ^ (-s) with hG
  set E : ℝ := ∏ p ∈ M.primeFactors, (1 - (p : ℝ) ^ (-s)) with hEdef
  set S : ℂ := L0 hh s 1 with hSdef
  set A' : ℂ := AP hh s M b' with hA'
  have hkey : Complex.ofReal G * A' - S / (((q ^ k : ℕ) : ℝ) : ℂ) =
      Complex.ofReal G * (A' - (1 / (M.totient : ℝ) : ℂ) * L0 hh s M) +
        Complex.ofReal (G * E / (M.totient : ℝ) - 1 / ((q ^ k : ℕ) : ℝ)) * S := by
    rw [hEul]
    push_cast
    ring
  have hG0 : 0 ≤ G := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hG1 : G ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hgpos)
    (by linarith)
  have hMN : (M : ℝ) ≤ ((q ^ k : ℕ) : ℝ) := by
    rw [hNgM]
    exact_mod_cast Nat.le_mul_of_pos_left M hgpos
  have hC0 : 0 ≤ Real.exp (640 * Q + 100) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) := by positivity
  have hE' : ‖A' - (1 / (M.totient : ℝ) : ℂ) * L0 hh s M‖ ≤
      ((q ^ k : ℕ) : ℝ) * Real.exp (640 * Q + 100) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) := by
    refine hE.trans ?_
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right hMN hC0
  have hcast : (((q ^ k : ℕ) : ℝ) : ℂ) = ((q ^ k : ℕ) : ℂ) := Complex.ofReal_natCast _
  rw [← hcast, hkey]
  calc ‖Complex.ofReal G * (A' - (1 / (M.totient : ℝ) : ℂ) * L0 hh s M) +
        Complex.ofReal (G * E / (M.totient : ℝ) - 1 / ((q ^ k : ℕ) : ℝ)) * S‖
      ≤ ‖Complex.ofReal G * (A' - (1 / (M.totient : ℝ) : ℂ) * L0 hh s M)‖ +
        ‖Complex.ofReal (G * E / (M.totient : ℝ) - 1 / ((q ^ k : ℕ) : ℝ)) * S‖ := norm_add_le _ _
    _ = G * ‖A' - (1 / (M.totient : ℝ) : ℂ) * L0 hh s M‖ +
        |G * E / (M.totient : ℝ) - 1 / ((q ^ k : ℕ) : ℝ)| * ‖S‖ := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hG0,
        Real.norm_eq_abs]
    _ ≤ 1 * (((q ^ k : ℕ) : ℝ) * Real.exp (640 * Q + 100) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ)) +
        (η / (4 * ((q ^ k : ℕ) : ℝ))) * (2 * Real.log (X : ℝ)) := by
      apply add_le_add
      · exact mul_le_mul hG1 hE' (norm_nonneg _) zero_le_one
      · exact mul_le_mul hFgb hShi' (norm_nonneg _) (by positivity)
    _ ≤ η * Real.log (X : ℝ) / ((q ^ k : ℕ) : ℝ) := by
      have e : η / (4 * ((q ^ k : ℕ) : ℝ)) * Real.log (X : ℝ) =
          (η * Real.log (X : ℝ) / ((q ^ k : ℕ) : ℝ)) / 4 := by
        field_simp
      have hpos : 0 ≤ η * Real.log (X : ℝ) / ((q ^ k : ℕ) : ℝ) := by positivity
      nlinarith [hKL, e, hpos]

end E67Derive

theorem OMA.solution : OMA.R_Erdos67_erdos_67_R1_H2_R1.H2 := E67Derive.derive_H2
