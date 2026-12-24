import OMAStatements.S_mo_401032
import Mathlib

/-!
Bound the sum of logarithmic losses by counting multiples in Euler's product.
Use the exponential tangent inequality at the proposed lower bound.
Concavity controls the diameter of each floor power fiber.
-/

open Finset Real OMA.S_mo_401032 in
theorem OMA.solution : type_of% @OMA.S_mo_401032.main := by
  have loss (M : ℕ) :
      ∑ m ∈ Icc 1 M, (log M - log m.totient) ≤ 3 * (M : ℝ) := by
    have base (n : ℕ) : ∑ m ∈ Icc 1 n, (log n - log m) ≤ (n : ℝ) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [sum_Icc_succ_top (by omega), sub_self, add_zero]
        by_cases hn : n = 0
        · simp [hn]
        have h := Real.log_le_sub_one_of_pos (show 0 < ((n+1 : ℕ) : ℝ) / n by positivity)
        rw [log_div (by positivity) (by positivity)] at h
        have hn' : 0 < (n : ℝ) := by positivity
        have hh := mul_le_mul_of_nonneg_left h hn'.le
        rw [mul_sub, mul_sub, mul_div_cancel₀ _ hn'.ne'] at hh
        simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, Nat.card_Icc,
          Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at ih hh ⊢
        linarith
    have tel (n : ℕ) (hn : 1 ≤ n) :
        ∑ p ∈ Icc 2 n, (1 / ((p : ℝ) - 1) - 1 / p) = 1 - 1 / (n : ℝ) := by
      induction n, hn using Nat.le_induction with
      | base => simp
      | succ n hn ih =>
        rw [sum_Icc_succ_top (by omega), ih, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
        ring
    by_cases hM : M = 0
    · simp [hM]
    let w (p : ℕ) := 1 / ((p : ℝ) - 1)
    have cost : ∑ m ∈ Icc 1 M, ∑ p ∈ m.primeFactors, w p ≤ (M : ℝ) := by
      calc
        _ ≤ ∑ m ∈ Icc 1 M, ∑ p ∈ Icc 2 M, if p ∣ m then w p else 0 := by
          apply sum_le_sum
          intro m hm
          rw [← sum_filter]
          apply sum_le_sum_of_subset_of_nonneg
          · intro p hp
            obtain ⟨h,d,_⟩ := Nat.mem_primeFactors.mp hp
            exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h.two_le, le_trans
              (Nat.le_of_dvd (mem_Icc.mp hm).1 d) (mem_Icc.mp hm).2⟩, d⟩
          · intro p hp _
            have h : (2 : ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).1
            exact div_nonneg zero_le_one (by linarith)
        _ ≤ ∑ p ∈ Icc 2 M, (M : ℝ) * (1 / ((p : ℝ) - 1) - 1 / p) := by
          rw [sum_comm]
          apply sum_le_sum
          intro p hp
          have hp' : (2 : ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp hp).1
          have pp : (0 : ℝ) < p := by linarith
          have pm : 0 < (p : ℝ) - 1 := by linarith
          have e : ((Icc 1 M).filter fun m => p ∣ m) =
              ((range M.succ).filter fun m => m ≠ 0 ∧ p ∣ m) := by
            ext m
            simp only [mem_filter, mem_Icc, mem_range]
            omega
          rw [← sum_filter, e, sum_const, Nat.card_multiples', nsmul_eq_mul]
          have h : ((M / p : ℕ) : ℝ) ≤ M / (p : ℝ) :=
            (le_div_iff₀ pp).mpr (by exact_mod_cast Nat.div_mul_le_self M p)
          refine (mul_le_mul_of_nonneg_right h (show 0 ≤ w p by unfold w; positivity)).trans_eq ?_
          unfold w
          field_simp
          ring
        _ ≤ _ := by
          rw [← mul_sum, tel M (by omega)]
          exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))
    have step (m : ℕ) (hm : m ∈ Icc 1 M) :
        log m - log m.totient ≤ ∑ p ∈ m.primeFactors, w p := by
      have pos : 0 < m := (mem_Icc.mp hm).1
      have ht := Nat.totient_pos.mpr pos
      have e := congrArg (fun x : ℕ => log (x : ℝ)) (Nat.totient_mul_prod_primeFactors m)
      have a (p : ℕ) (hp : p ∈ m.primeFactors) : 1 < p :=
        (Nat.mem_primeFactors.mp hp).1.one_lt
      have b (p : ℕ) (hp : p ∈ m.primeFactors) : (p : ℝ) ≠ 0 := by
        have := a p hp
        positivity
      have c (p : ℕ) (hp : p ∈ m.primeFactors) : ((p-1 : ℕ) : ℝ) ≠ 0 := by
        have := a p hp
        exact_mod_cast (show p - 1 ≠ 0 by omega)
      simp only [Nat.cast_mul, Nat.cast_prod] at e
      rw [log_mul (by positivity) (prod_ne_zero_iff.mpr b),
        log_mul (by positivity) (prod_ne_zero_iff.mpr c), log_prod b, log_prod c] at e
      have h : ∑ p ∈ m.primeFactors, (log p - log ((p-1 : ℕ) : ℝ)) ≤
          ∑ p ∈ m.primeFactors, w p := by
        apply sum_le_sum
        intro p hp
        have ha := a p hp
        have pp : (1 : ℝ) < p := by exact_mod_cast ha
        have pm : 0 < (p : ℝ) - 1 := by linarith
        rw [Nat.cast_sub ha.le, Nat.cast_one, ← log_div (by positivity) pm.ne']
        refine (log_le_sub_one_of_pos (by positivity)).trans_eq ?_
        unfold w
        field_simp
        ring
      rw [sum_sub_distrib] at h
      linarith
    have H := sum_le_sum step
    rw [sum_sub_distrib] at H ⊢
    have B := base M
    rw [sum_sub_distrib] at B
    linarith
  have avg {N M : ℕ} {A : ℝ} {u : ℕ → ℕ} (h : Sample N M A u) :
      ∑ i ∈ Icc 1 N, (log M - log (u i).totient) ≤ 3 * A * N := by
    obtain ⟨hm,ha,hu,hc⟩ := h
    rw [← sum_fiberwise_of_maps_to' hu (fun m => log M - log m.totient)]
    calc
      _ ≤ ∑ m ∈ Icc 1 M, A * N / M * (log M - log m.totient) := by
        apply sum_le_sum
        intro m h
        rw [sum_const, nsmul_eq_mul]
        have ht := Nat.totient_pos.mpr (show 0 < m from (mem_Icc.mp h).1)
        exact mul_le_mul_of_nonneg_right (hc m h) (sub_nonneg.mpr
          (Real.log_le_log (by positivity) (by exact_mod_cast (Nat.totient_le m).trans (mem_Icc.mp h).2)))
      _ ≤ _ := by
        rw [← mul_sum]
        refine (mul_le_mul_of_nonneg_left (loss M) (by positivity : 0 ≤ A * N / M)).trans_eq ?_
        field_simp
  have gen : ∀ (N M K : ℕ) (A B : ℝ) (u v : ℕ → ℕ), 1 ≤ N →
      Sample N M A u → Sample N K B v →
      (N : ℝ) * M * K * exp (-3 * (A+B)) ≤ joint N u v ∧ joint N u v ≤ (N : ℝ) * M * K := by
    intro N M K A B u v _ hu hv
    have hm := hu.1
    have hk := hv.1
    let C := (M : ℝ) * K * exp (-3 * (A+B))
    constructor
    · have h : ∑ i ∈ Icc 1 N, C * (1 + 3 * (A+B) -
          (log M - log (u i).totient) - (log K - log (v i).totient)) ≤ joint N u v := by
        apply sum_le_sum
        intro i hi
        have pu := Nat.totient_pos.mpr (show 0 < u i from (mem_Icc.mp (hu.2.2.1 i hi)).1)
        have pv := Nat.totient_pos.mpr (show 0 < v i from (mem_Icc.mp (hv.2.2.1 i hi)).1)
        have cp : 0 < C := by unfold C; positivity
        rw [mul_comm, ← le_div_iff₀ cp]
        refine le_trans ?_ (show 1 + log (((u i).totient : ℝ) * (v i).totient / C) ≤ _ by linarith [log_le_sub_one_of_pos (show 0 < ((u i).totient : ℝ) * (v i).totient / C by positivity)])
        unfold C
        rw [log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),
          log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_exp]
        linarith
      rw [← mul_sum, sum_sub_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
        Nat.card_Icc, Nat.add_sub_cancel] at h
      refine le_trans ?_ h
      rw [show (N : ℝ) * M * K * exp (-3 * (A+B)) = C * N by unfold C; ring]
      exact mul_le_mul_of_nonneg_left (by nlinarith [avg hu, avg hv]) (by unfold C; positivity)
    · calc
        _ ≤ ∑ _i ∈ Icc 1 N, (M : ℝ) * K := by
          apply sum_le_sum
          intro i hi
          exact mul_le_mul (by exact_mod_cast (Nat.totient_le _).trans (mem_Icc.mp (hu.2.2.1 i hi)).2)
            (by exact_mod_cast (Nat.totient_le _).trans (mem_Icc.mp (hv.2.2.1 i hi)).2)
            (by positivity) (by positivity)
        _ = _ := by simp [Nat.card_Icc, mul_assoc]
  refine ⟨gen, ?_⟩
  intro a b ha ha' hb hb' N hN
  have n1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have samp (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1) :
      Sample N (floorPower r N) (2/r) (floorPower r) ∧
      (N : ℝ)^r ≤ 2 * floorPower r N := by
    have low (i : ℕ) (hi : 1 ≤ i) : 1 ≤ floorPower r i :=
      (Nat.one_le_floor_iff _).mpr (one_le_rpow (by exact_mod_cast hi) hr.le)
    have hM := low N hN
    have hM' : (1 : ℝ) ≤ floorPower r N := by exact_mod_cast hM
    have upper : (floorPower r N : ℝ) ≤ (N : ℝ)^r := Nat.floor_le (by positivity)
    refine ⟨⟨hM, by positivity, ?_, ?_⟩, by
      have hh : (N : ℝ)^r < floorPower r N + (1 : ℝ) := Nat.lt_floor_add_one _
      linarith⟩
    · intro i hi
      obtain ⟨il,iu⟩ := mem_Icc.mp hi
      exact mem_Icc.mpr ⟨low i il, Nat.floor_mono (rpow_le_rpow (by positivity)
        (by exact_mod_cast iu) hr.le)⟩
    intro m _
    let S := (Icc 1 N).filter fun i => floorPower r i = m
    change (S.card : ℝ) ≤ _
    by_cases h : S.Nonempty
    · let i := S.min' h
      let j := S.max' h
      obtain ⟨hi,ei⟩ := mem_filter.mp (show i ∈ S from min'_mem S h)
      obtain ⟨hj,ej⟩ := mem_filter.mp (show j ∈ S from max'_mem S h)
      have ij : i ≤ j := min'_le S j (max'_mem S h)
      have ip : 0 < i := (mem_Icc.mp hi).1
      have jp : 0 < (j : ℝ) := by exact_mod_cast ip.trans_le ij
      have jn : (j : ℝ) ≤ N := by exact_mod_cast (mem_Icc.mp hj).2
      have gap : (j : ℝ)^r - (i : ℝ)^r ≤ 1 := by
        have h1 : (j : ℝ)^r < floorPower r j + (1 : ℝ) := Nat.lt_floor_add_one _
        have h2 : (floorPower r i : ℝ) ≤ (i : ℝ)^r := Nat.floor_le (by positivity)
        rw [ei] at h2
        rw [ej] at h1
        linarith
      have tangent := rpow_one_add_le_one_add_mul_self
        (show -1 ≤ (i : ℝ) / j - 1 by linarith [show (0 : ℝ) ≤ i / (j : ℝ) by positivity]) hr.le hr'
      rw [show 1 + ((i : ℝ) / j - 1) = i / (j : ℝ) by ring, div_rpow (by positivity) jp.le, div_le_iff₀ (by positivity)] at tangent
      have bound : ((j : ℝ) - i) * (r * (j : ℝ)^r) ≤ j := by
        field_simp at tangent
        nlinarith [mul_le_mul_of_nonneg_right gap jp.le]
      have ratio : (j : ℝ)^(r-1) ≥ (N : ℝ)^(r-1) :=
        Real.rpow_le_rpow_of_nonpos jp jn (by linarith)
      rw [rpow_sub jp, rpow_sub (by positivity), rpow_one, rpow_one] at ratio
      have diff : (j : ℝ) - i ≤ (1/r) * N / floorPower r N := by
        rw [ge_iff_le, div_le_div_iff₀ (by positivity) jp] at ratio
        have ji : (i : ℝ) ≤ j := by exact_mod_cast ij
        have q := mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_right upper jp.le).trans ratio)
          (mul_nonneg (sub_nonneg.mpr ji) hr.le)
        field_simp
        apply le_of_mul_le_mul_right _ jp
        nlinarith [mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg (α := ℝ) N)]
      have one : 1 ≤ (1/r) * N / floorPower r N := by
        have le := Real.rpow_le_rpow_of_exponent_le n1 hr'
        rw [rpow_one] at le
        rw [le_div_iff₀ (by positivity), one_mul, one_div, inv_mul_eq_div, le_div_iff₀ hr]
        exact (mul_le_of_le_one_right (by positivity) hr').trans (upper.trans le)
      have cc : S.card ≤ (Icc i j).card :=
        card_le_card fun x hx => mem_Icc.mpr ⟨min'_le S x hx, le_max' S x hx⟩
      rw [Nat.card_Icc] at cc
      have cr : (S.card : ℝ) ≤ ((j + 1 - i : ℕ) : ℝ) := by exact_mod_cast cc
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at cr
      rw [show 2/r * N / floorPower r N = 1/r * N / floorPower r N +
        1/r * N / floorPower r N by ring]
      linarith
    · rw [not_nonempty_iff_eq_empty.mp h, card_empty, Nat.cast_zero]
      positivity
  obtain ⟨sa,la⟩ := samp a ha ha'
  obtain ⟨sb,lb⟩ := samp b hb hb'
  obtain ⟨l,u⟩ := gen _ _ _ _ _ _ _ hN sa sb
  rw [rpow_add (by positivity), rpow_add (by positivity), rpow_one]
  constructor
  · rw [show -6 * (1/a + 1/b) = -3 * (2/a + 2/b) by ring]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le) l
    have hh := mul_le_mul la lb (by positivity) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) N)]
  · exact u.trans (mul_le_mul (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity))
      (by positivity)) (Nat.floor_le (by positivity)) (by positivity) (by positivity))
