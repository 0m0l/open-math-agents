import OMAReductions.R_Erdos396_erdos_396_R2_H2_R5_H2_R1_H1_R2_H1_R1
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic

/-! Proof of Erdos396.erdos_396.R2.H2.R5.H2.R1.H1.R2.H1.R1.H2
-- Credit: @longvvy
-/

open Finset
open scoped Classical

private lemma sum_Icc_le_sq (m : ℕ) : ∑ j ∈ Finset.Icc 1 m, j ≤ m ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    nlinarith

private lemma sq_mul_seven_pow_le_nine_pow_succ (m : ℕ) :
    m ^ 2 * 7 ^ m ≤ 9 ^ (m + 1) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rcases lt_or_ge m 8 with hm | hm
    · interval_cases m <;> norm_num
    · have hstep : 9 * m ^ 2 ≥ 7 * (m + 1) ^ 2 := by nlinarith
      calc
        (m + 1) ^ 2 * 7 ^ (m + 1)
            = (7 * (m + 1) ^ 2) * 7 ^ m := by rw [pow_succ]; ring
        _ ≤ (9 * m ^ 2) * 7 ^ m := Nat.mul_le_mul_right _ hstep
        _ = 9 * (m ^ 2 * 7 ^ m) := by ring
        _ ≤ 9 * 9 ^ (m + 1) := Nat.mul_le_mul_left 9 ih
        _ = 9 ^ (m + 2) := (pow_succ' 9 (m + 1)).symm

private def digitCarries (p s y : ℕ) : ℕ :=
  ((Finset.range s).filter (fun i => p ≤ 2 * ((y / p ^ i) % p))).card

private lemma digitCarries_le (p s y : ℕ) : digitCarries p s y ≤ s := by
  unfold digitCarries
  exact (Finset.card_filter_le _ _).trans (by simp)

private lemma digitCarries_succ {p s d y : ℕ} (hp : p.Prime) (hd : d < p) (hy : y < p ^ s) :
    digitCarries p (s + 1) (d * p ^ s + y) =
      digitCarries p s y + (if p ≤ 2 * d then 1 else 0) := by
  unfold digitCarries
  have htop : (d * p ^ s + y) / p ^ s % p = d := by
    have hps : 0 < p ^ s := pow_pos hp.pos s
    rw [add_comm, Nat.add_mul_div_right y d hps, Nat.div_eq_of_lt hy, zero_add]
    exact Nat.mod_eq_of_lt hd
  have hlt : ∀ i ∈ Finset.range s,
      ((d * p ^ s + y) / p ^ i % p) = ((y / p ^ i) % p) := by
    intro i hi
    have his : i < s := Finset.mem_range.mp hi
    have hpi : 0 < p ^ i := pow_pos hp.pos i
    have hps_eq : p ^ s = p ^ (s - i) * p ^ i := by
      rw [← pow_add, show s - i + i = s by omega]
    have hdiv : (d * p ^ s + y) / p ^ i = d * p ^ (s - i) + y / p ^ i := by
      rw [hps_eq, ← mul_assoc, add_comm, Nat.add_mul_div_right _ _ hpi, add_comm]
    have hp_dvd : p ∣ d * p ^ (s - i) := by
      refine dvd_mul_of_dvd_right ?_ d
      exact dvd_pow_self p (by omega)
    rw [hdiv]
    obtain ⟨t, ht⟩ := hp_dvd
    rw [ht, Nat.mul_add_mod]
  have hfilt : (Finset.range s).filter (fun i => p ≤ 2 * ((d * p ^ s + y) / p ^ i % p)) =
      (Finset.range s).filter (fun i => p ≤ 2 * (y / p ^ i % p)) := by
    refine Finset.filter_congr fun i hi => ?_
    rw [hlt i hi]
  rw [Finset.range_add_one, Finset.filter_insert, htop]
  split_ifs with hcond
  · have hns : s ∉ (Finset.range s).filter (fun i => p ≤ 2 * ((d * p ^ s + y) / p ^ i % p)) := by
      simp
    rw [Finset.card_insert_of_notMem hns, hfilt]
  · simp [hfilt]

private lemma weight_sum_bound {p : ℕ} (hp : p.Prime) (s : ℕ) :
    3 ^ s * (∑ y ∈ Finset.range (p ^ s), 3 ^ (s - digitCarries p s y)) ≤ (7 * p) ^ s := by
  induction s with
  | zero => simp [digitCarries]
  | succ s ih =>
    have hsplit :
        ∑ y ∈ Finset.range (p ^ (s + 1)), 3 ^ (s + 1 - digitCarries p (s + 1) y) =
          ∑ x ∈ Finset.range p ×ˢ Finset.range (p ^ s),
            3 ^ (s + 1 - digitCarries p (s + 1) (x.1 * p ^ s + x.2)) := by
      refine (Finset.sum_bij (fun x _ => x.1 * p ^ s + x.2) ?_ ?_ ?_ ?_).symm
      · intro ⟨d, y⟩ hx
        simp only [Finset.mem_product, Finset.mem_range] at hx ⊢
        rw [pow_succ']
        nlinarith
      · intro ⟨d₁, y₁⟩ hx₁ ⟨d₂, y₂⟩ hx₂ heq
        simp only [Finset.mem_product, Finset.mem_range] at hx₁ hx₂
        have hps : 0 < p ^ s := pow_pos hp.pos s
        have h1 : (d₁ * p ^ s + y₁) / p ^ s = d₁ := by
          rw [add_comm, Nat.add_mul_div_right _ _ hps, Nat.div_eq_of_lt hx₁.2, zero_add]
        have h2 : (d₂ * p ^ s + y₂) / p ^ s = d₂ := by
          rw [add_comm, Nat.add_mul_div_right _ _ hps, Nat.div_eq_of_lt hx₂.2, zero_add]
        have hd : d₁ = d₂ := by rw [← h1, ← h2, heq]
        subst hd
        have hy : y₁ = y₂ := Nat.add_left_cancel heq
        exact Prod.ext rfl hy
      · intro y hy
        have hy' : y < p * p ^ s := by simpa [pow_succ'] using Finset.mem_range.mp hy
        have hps : 0 < p ^ s := pow_pos hp.pos s
        refine ⟨(y / p ^ s, y % p ^ s), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
        · exact Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by rwa [mul_comm]))
        · exact Finset.mem_range.mpr (Nat.mod_lt y hps)
        · dsimp
          rw [mul_comm, Nat.div_add_mod]
      · intro _ _
        rfl
    have hfactor :
        ∑ x ∈ Finset.range p ×ˢ Finset.range (p ^ s),
            3 ^ (s + 1 - digitCarries p (s + 1) (x.1 * p ^ s + x.2)) =
          (∑ d ∈ Finset.range p, (if p ≤ 2 * d then 1 else 3)) *
            ∑ y ∈ Finset.range (p ^ s), 3 ^ (s - digitCarries p s y) := by
      rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hd' := Finset.mem_range.mp hd
      have hy' := Finset.mem_range.mp hy
      have hle := digitCarries_le p s y
      rw [digitCarries_succ hp hd' hy']
      split_ifs with hc
      · have : s + 1 - (digitCarries p s y + 1) = s - digitCarries p s y := by omega
        rw [this, one_mul]
      · have : s + 1 - (digitCarries p s y + 0) = (s - digitCarries p s y) + 1 := by omega
        rw [this, pow_succ']
    have hcoeff : 3 * (∑ d ∈ Finset.range p, (if p ≤ 2 * d then 1 else 3)) ≤ 7 * p := by
      let A := ((Finset.range p).filter (fun d => ¬ p ≤ 2 * d)).card
      let B := ((Finset.range p).filter (fun d => p ≤ 2 * d)).card
      have hAB : B + A = p := by
        simpa [A, B, Finset.card_range] using
          (Finset.range p).card_filter_add_card_filter_not (fun d => p ≤ 2 * d)
      have hsum_AB : ∑ d ∈ Finset.range p, (if p ≤ 2 * d then 1 else 3) = B + 3 * A := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
          mul_one, mul_comm A 3]
      rw [hsum_AB]
      rcases eq_or_ne p 2 with rfl | hp2
      · decide
      · have hp3 : 3 ≤ p := by
          have := hp.two_le
          omega
        have hA : A ≤ (p + 1) / 2 := by
          have hsub : (Finset.range p).filter (fun d => ¬ p ≤ 2 * d) ⊆ Finset.range ((p + 1) / 2) := by
            intro d hd
            have := (Finset.mem_filter.mp hd).2
            exact Finset.mem_range.mpr (by omega)
          exact (Finset.card_le_card hsub).trans (by simp)
        omega
    calc
      3 ^ (s + 1) * (∑ y ∈ Finset.range (p ^ (s + 1)), 3 ^ (s + 1 - digitCarries p (s + 1) y))
          = (3 * (∑ d ∈ Finset.range p, (if p ≤ 2 * d then 1 else 3))) *
              (3 ^ s * ∑ y ∈ Finset.range (p ^ s), 3 ^ (s - digitCarries p s y)) := by
            rw [hsplit, hfactor, pow_succ']
            ring
      _ ≤ (7 * p) * (7 * p) ^ s := Nat.mul_le_mul hcoeff ih
      _ = (7 * p) ^ (s + 1) := (pow_succ' (7 * p) s).symm

private lemma digitCarries_filter_zero_card {p s : ℕ} (hp : p.Prime) :
    ((Finset.range (p ^ s)).filter (fun y => digitCarries p s y = 0)).card * 9 ^ s ≤
      7 ^ s * p ^ s := by
  let G := (Finset.range (p ^ s)).filter (fun y => digitCarries p s y = 0)
  have hG : G.card * 3 ^ s ≤ ∑ y ∈ Finset.range (p ^ s), 3 ^ (s - digitCarries p s y) := by
    calc
      G.card * 3 ^ s = ∑ _ ∈ G, 3 ^ s := by rw [Finset.sum_const, smul_eq_mul]
      _ = ∑ y ∈ G, 3 ^ (s - digitCarries p s y) := by
        refine Finset.sum_congr rfl fun y hy => ?_
        rw [(Finset.mem_filter.mp hy).2, Nat.sub_zero]
      _ ≤ ∑ y ∈ Finset.range (p ^ s), 3 ^ (s - digitCarries p s y) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  calc
    G.card * 9 ^ s = 3 ^ s * (G.card * 3 ^ s) := by
      rw [show (9 : ℕ) = 3 * 3 by norm_num, mul_pow]
      ring
    _ ≤ 3 ^ s * (∑ y ∈ Finset.range (p ^ s), 3 ^ (s - digitCarries p s y)) :=
      Nat.mul_le_mul_left _ hG
    _ ≤ (7 * p) ^ s := weight_sum_bound hp s
    _ = 7 ^ s * p ^ s := mul_pow 7 p s

private lemma carry_at_digit {m p t : ℕ} (_hp : p.Prime)
    (ht : p ≤ 2 * ((m / p ^ t) % p)) :
    p ^ (t + 1) ≤ 2 * (m % p ^ (t + 1)) := by
  have hdecomp : m % p ^ (t + 1) = (m / p ^ t % p) * p ^ t + m % p ^ t := by
    rw [pow_succ', mul_comm, Nat.mod_mul, add_comm, mul_comm]
  calc
    p ^ (t + 1) = p * p ^ t := pow_succ' p t
    _ ≤ 2 * (m / p ^ t % p) * p ^ t := Nat.mul_le_mul_right (p ^ t) ht
    _ = 2 * ((m / p ^ t % p) * p ^ t) := by ring
    _ ≤ 2 * ((m / p ^ t % p) * p ^ t + m % p ^ t) := by
        rw [mul_add]; exact Nat.le_add_right _ _
    _ = 2 * (m % p ^ (t + 1)) := by rw [hdecomp]

private lemma prime_recip_log_sq_sum_bound {u N : ℕ} (hu : 1 ≤ u) :
    ∑ p ∈ (Finset.Icc 1 N).filter (fun p => p.Prime ∧ p ^ u ≤ N),
      (1 : ℚ) / ((p : ℚ) * (Nat.log p N : ℚ) ^ 2) ≤
      64 / (u : ℚ) ^ 2 := by
  set P := (Finset.Icc 1 N).filter (fun p => p.Prime ∧ p ^ u ≤ N)
  set L := Nat.log 2 N
  by_cases hLN : L < u
  · have hP : P = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      have hp' := (Finset.mem_filter.mp hp).2
      have h2p : 2 ^ u ≤ N := (Nat.pow_le_pow_left hp'.1.two_le u).trans hp'.2
      have huL : u ≤ L := Nat.le_log_of_pow_le (by norm_num) h2p
      omega
    rw [hP, Finset.sum_empty]
    positivity
  have huL : u ≤ L := Nat.le_of_not_lt hLN
  have hLpos : 1 ≤ L := le_trans hu huL
  have hN0 : N ≠ 0 := by
    intro h
    simp [L, h] at hLpos
  let S : ℕ → Finset ℕ := fun j => P.filter (fun p => Nat.log 2 p = j)
  have hP_eq : P = (Finset.Icc 1 (L / u)).biUnion S := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_Icc, S, Finset.mem_filter]
    constructor
    · intro hp
      have hp' := (Finset.mem_filter.mp hp).2
      have hj1 : 1 ≤ Nat.log 2 p := Nat.log_pos (by norm_num) hp'.1.two_le
      have h2p : 2 ^ Nat.log 2 p ≤ p := Nat.pow_log_le_self 2 hp'.1.ne_zero
      have hpow : 2 ^ (Nat.log 2 p * u) ≤ N := by
        rw [pow_mul]
        exact (Nat.pow_le_pow_left h2p u).trans hp'.2
      have hju : Nat.log 2 p * u ≤ L := Nat.le_log_of_pow_le (by norm_num) hpow
      exact ⟨Nat.log 2 p, ⟨hj1, (Nat.le_div_iff_mul_le hu).mpr hju⟩, hp, rfl⟩
    · rintro ⟨_, _, hp, _⟩
      exact hp
  have hdisj : Set.PairwiseDisjoint ↑(Finset.Icc 1 (L / u)) S := by
    intro j₁ _ j₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    exact hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)
  have hcard (j : ℕ) (_hj : j ∈ Finset.Icc 1 (L / u)) :
      j * (S j).card ≤ 4 * 2 ^ j := by
    have hsub : S j ⊆ (Finset.range (2 ^ (j + 1) + 1)).filter Nat.Prime := by
      intro p hp
      have hpP := (Finset.mem_filter.mp hp).1
      have hlog : Nat.log 2 p = j := (Finset.mem_filter.mp hp).2
      have hprime : p.Prime := (Finset.mem_filter.mp hpP).2.1
      have hlt : p < 2 ^ (j + 1) := by
        simpa [hlog] using Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) p
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hprime⟩
    have hprod_le : ∏ _ ∈ S j, (2 ^ j : ℕ) ≤ ∏ p ∈ S j, p := by
      refine Finset.prod_le_prod' fun p hp => ?_
      have hpP := (Finset.mem_filter.mp hp).1
      have hlog : Nat.log 2 p = j := (Finset.mem_filter.mp hp).2
      have hprime : p.Prime := (Finset.mem_filter.mp hpP).2.1
      simpa [hlog] using Nat.pow_log_le_self 2 hprime.ne_zero
    have hprod_prim : ∏ p ∈ S j, p ≤ primorial (2 ^ (j + 1)) := by
      refine Finset.prod_le_prod_of_subset_of_one_le' hsub fun p hp _ => ?_
      exact (Finset.mem_filter.mp hp).2.one_le
    have hprim_four : primorial (2 ^ (j + 1)) ≤ 4 ^ (2 ^ (j + 1)) :=
      primorial_le_four_pow _
    have hfour_pow : (4 : ℕ) ^ (2 ^ (j + 1)) = 2 ^ (4 * 2 ^ j) := by
      rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul, pow_succ']
      congr 1
      ring
    have hpow_le : 2 ^ (j * (S j).card) ≤ 2 ^ (4 * 2 ^ j) := by
      calc
        2 ^ (j * (S j).card) = (2 ^ j) ^ (S j).card := by rw [pow_mul]
        _ = ∏ _ ∈ S j, (2 ^ j : ℕ) := by rw [Finset.prod_const]
        _ ≤ ∏ p ∈ S j, p := hprod_le
        _ ≤ primorial (2 ^ (j + 1)) := hprod_prim
        _ ≤ 4 ^ (2 ^ (j + 1)) := hprim_four
        _ = 2 ^ (4 * 2 ^ j) := hfour_pow
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow_le
  have hlog_bound (j : ℕ) (hj : j ∈ Finset.Icc 1 (L / u)) (p : ℕ) (hp : p ∈ S j) :
      2 ^ j * L ^ 2 ≤ 16 * j ^ 2 * (p * (Nat.log p N) ^ 2) := by
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hpP := (Finset.mem_filter.mp hp).1
    have hlog2 : Nat.log 2 p = j := (Finset.mem_filter.mp hp).2
    have hprime : p.Prime := (Finset.mem_filter.mp hpP).2.1
    have hpu : p ^ u ≤ N := (Finset.mem_filter.mp hpP).2.2
    have hk_ge_u : u ≤ Nat.log p N := Nat.le_log_of_pow_le hprime.one_lt hpu
    have hk1 : 1 ≤ Nat.log p N := le_trans hu hk_ge_u
    have hN_lt : N < p ^ (Nat.log p N + 1) := Nat.lt_pow_succ_log_self hprime.one_lt N
    have hp_lt : p < 2 ^ (j + 1) := by
      simpa [hlog2] using Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) p
    have hpow_lt : p ^ (Nat.log p N + 1) < (2 ^ (j + 1)) ^ (Nat.log p N + 1) :=
      Nat.pow_lt_pow_left hp_lt (Nat.succ_ne_zero _)
    have h2L : 2 ^ L ≤ N := Nat.pow_log_le_self 2 hN0
    have h2L_lt : 2 ^ L < 2 ^ ((j + 1) * (Nat.log p N + 1)) := by
      calc
        2 ^ L ≤ N := h2L
        _ < p ^ (Nat.log p N + 1) := hN_lt
        _ < (2 ^ (j + 1)) ^ (Nat.log p N + 1) := hpow_lt
        _ = 2 ^ ((j + 1) * (Nat.log p N + 1)) := by rw [← pow_mul]
    have hL_lt : L < (j + 1) * (Nat.log p N + 1) :=
      (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2L_lt
    have hL_le : L ≤ 4 * j * Nat.log p N := by nlinarith
    have hL2_le : L ^ 2 ≤ 16 * j ^ 2 * (Nat.log p N) ^ 2 := by nlinarith
    have h2jp : 2 ^ j ≤ p := by
      simpa [hlog2] using Nat.pow_log_le_self 2 hprime.ne_zero
    calc
      2 ^ j * L ^ 2 ≤ p * (16 * j ^ 2 * (Nat.log p N) ^ 2) :=
        Nat.mul_le_mul h2jp hL2_le
      _ = 16 * j ^ 2 * (p * (Nat.log p N) ^ 2) := by ring
  have hL_pos_Q : (0 : ℚ) < (L : ℚ) := by exact_mod_cast hLpos
  have hu_pos_Q : (0 : ℚ) < (u : ℚ) := by exact_mod_cast hu
  have hper_j (j : ℕ) (hj : j ∈ Finset.Icc 1 (L / u)) :
      ∑ p ∈ S j, (1 : ℚ) / ((p : ℚ) * (Nat.log p N : ℚ) ^ 2) ≤
        (64 / (L : ℚ) ^ 2) * (j : ℚ) := by
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hj_pos_Q : (0 : ℚ) < (j : ℚ) := by exact_mod_cast hj1
    have h2j_pos_Q : (0 : ℚ) < (2 : ℚ) ^ j := by positivity
    have hterm (p : ℕ) (hp : p ∈ S j) :
        (1 : ℚ) / ((p : ℚ) * (Nat.log p N : ℚ) ^ 2) ≤
          (16 * (j : ℚ) ^ 2) / ((2 : ℚ) ^ j * (L : ℚ) ^ 2) := by
      have hpP := (Finset.mem_filter.mp hp).1
      have hprime : p.Prime := (Finset.mem_filter.mp hpP).2.1
      have hpu : p ^ u ≤ N := (Finset.mem_filter.mp hpP).2.2
      have hk1 : 1 ≤ Nat.log p N := le_trans hu (Nat.le_log_of_pow_le hprime.one_lt hpu)
      have hden_pos_N : 0 < p * (Nat.log p N) ^ 2 :=
        Nat.mul_pos hprime.pos (pow_pos hk1 2)
      have hden_pos_Q : (0 : ℚ) < (p : ℚ) * (Nat.log p N : ℚ) ^ 2 := by
        exact_mod_cast hden_pos_N
      have hlog_Q : (2 : ℚ) ^ j * (L : ℚ) ^ 2 ≤
          16 * (j : ℚ) ^ 2 * ((p : ℚ) * (Nat.log p N : ℚ) ^ 2) := by
        exact_mod_cast hlog_bound j hj p hp
      rw [div_le_div_iff₀ hden_pos_Q (by positivity)]
      linarith
    calc
      ∑ p ∈ S j, (1 : ℚ) / ((p : ℚ) * (Nat.log p N : ℚ) ^ 2)
          ≤ ∑ _ ∈ S j, (16 * (j : ℚ) ^ 2) / ((2 : ℚ) ^ j * (L : ℚ) ^ 2) :=
        Finset.sum_le_sum hterm
      _ = ((S j).card : ℚ) * ((16 * (j : ℚ) ^ 2) / ((2 : ℚ) ^ j * (L : ℚ) ^ 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (64 / (L : ℚ) ^ 2) * (j : ℚ) := by
        have hcard_Q : (j : ℚ) * ((S j).card : ℚ) ≤ 4 * (2 : ℚ) ^ j := by
          exact_mod_cast hcard j hj
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        have h1 : 16 * ((S j).card : ℚ) * (j : ℚ) ≤ 64 * (2 : ℚ) ^ j := by linarith
        calc
          ((S j).card : ℚ) * (16 * (j : ℚ) ^ 2)
              = (16 * ((S j).card : ℚ) * (j : ℚ)) * (j : ℚ) := by ring
          _ ≤ (64 * (2 : ℚ) ^ j) * (j : ℚ) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = (64 / (L : ℚ) ^ 2) * (j : ℚ) * ((2 : ℚ) ^ j * (L : ℚ) ^ 2) := by
            field_simp
  have hsum_j :
      ∑ j ∈ Finset.Icc 1 (L / u),
          ∑ p ∈ S j, (1 : ℚ) / ((p : ℚ) * (Nat.log p N : ℚ) ^ 2) ≤
        (64 / (L : ℚ) ^ 2) * ((L / u : ℕ) : ℚ) ^ 2 := by
    calc
      ∑ j ∈ Finset.Icc 1 (L / u),
          ∑ p ∈ S j, (1 : ℚ) / ((p : ℚ) * (Nat.log p N : ℚ) ^ 2)
          ≤ ∑ j ∈ Finset.Icc 1 (L / u), (64 / (L : ℚ) ^ 2) * (j : ℚ) :=
        Finset.sum_le_sum hper_j
      _ = (64 / (L : ℚ) ^ 2) * ∑ j ∈ Finset.Icc 1 (L / u), (j : ℚ) := by
        rw [Finset.mul_sum]
      _ ≤ (64 / (L : ℚ) ^ 2) * ((L / u : ℕ) : ℚ) ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        simpa [Nat.cast_sum] using (Nat.cast_le (α := ℚ)).mpr (sum_Icc_le_sq (L / u))
  have hdiv_sq : ((L / u : ℕ) : ℚ) ^ 2 ≤ (L : ℚ) ^ 2 / (u : ℚ) ^ 2 := by
    have hmul : ((L / u : ℕ) : ℚ) * (u : ℚ) ≤ (L : ℚ) := by
      exact_mod_cast Nat.div_mul_le_self L u
    rw [le_div_iff₀ (by positivity)]
    nlinarith [show (0 : ℚ) ≤ ((L / u : ℕ) : ℚ) * (u : ℚ) by positivity]
  calc
    ∑ p ∈ P, (1 : ℚ) / ((p : ℚ) * (Nat.log p N : ℚ) ^ 2)
        = ∑ j ∈ Finset.Icc 1 (L / u),
            ∑ p ∈ S j, (1 : ℚ) / ((p : ℚ) * (Nat.log p N : ℚ) ^ 2) := by
      rw [hP_eq, Finset.sum_biUnion hdisj]
    _ ≤ (64 / (L : ℚ) ^ 2) * ((L / u : ℕ) : ℚ) ^ 2 := hsum_j
    _ ≤ (64 / (L : ℚ) ^ 2) * ((L : ℚ) ^ 2 / (u : ℚ) ^ 2) :=
      mul_le_mul_of_nonneg_left hdiv_sq (by positivity)
    _ = 64 / (u : ℚ) ^ 2 := by field_simp

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R2_H2_R5_H2_R1_H1_R2_H1_R1.H2 := by
  classical
  intro M C hC
  by_cases hM0 : M = 0
  · subst hM0
    exact ⟨1, 1, fun s T _ _ => by simp⟩
  have hM : 1 ≤ M := Nat.pos_of_ne_zero hM0
  set d := 2560 * M * C + 10
  have hd : 1 ≤ d := by omega
  refine ⟨d, 1, fun s T _ _ => ?_⟩
  set N := M * T
  let B := (Finset.range N).filter fun x =>
    ∃ p q : ℕ, p.Prime ∧ (2 ^ s) ^ 2 < p ∧ p ^ d ≤ N ∧ x = p * q ∧
      ∀ j : ℕ, 2 * (q % p ^ j) < p ^ j
  change B.card ≤ T / C
  set P := (Finset.Icc 1 N).filter (fun p => p.Prime ∧ p ^ d ≤ N)
  let B_p : ℕ → Finset ℕ := fun p =>
    (Finset.range N).filter (fun x => p ∣ x ∧ ∀ j : ℕ, 2 * ((x / p) % p ^ j) < p ^ j)
  have hB_sub : B ⊆ P.biUnion B_p := by
    intro x hx
    obtain ⟨hxN, p, q, hp, _, hpd, rfl, hcar⟩ := Finset.mem_filter.mp hx
    have hp_le_N : p ≤ N := le_trans (Nat.le_self_pow (by omega) p) hpd
    have hpP : p ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_le, hp_le_N⟩, hp, hpd⟩
    have hdiv : p ∣ p * q := ⟨q, rfl⟩
    have hq_eq : (p * q) / p = q := Nat.mul_div_right q hp.pos
    refine Finset.mem_biUnion.mpr ⟨p, hpP, Finset.mem_filter.mpr ⟨hxN, hdiv, ?_⟩⟩
    simpa [hq_eq] using hcar
  have hBp_bound (p : ℕ) (hpP : p ∈ P) :
      (B_p p).card * 9 ^ (Nat.log p N - 1) * p ≤ 2 * N * 7 ^ (Nat.log p N - 1) := by
    have hp_prime : p.Prime := (Finset.mem_filter.mp hpP).2.1
    have hpd_N : p ^ d ≤ N := (Finset.mem_filter.mp hpP).2.2
    have hL_ge_d : d ≤ Nat.log p N := Nat.le_log_of_pow_le hp_prime.one_lt hpd_N
    set L := Nat.log p N
    set m := L - 1
    have hmL : m + 1 = L := by omega
    let G := (Finset.range (p ^ m)).filter (fun y => digitCarries p m y = 0)
    let Q := Finset.range ((N / p) / p ^ m + 1)
    let f : ℕ → ℕ × ℕ := fun x => ((x / p) / p ^ m, (x / p) % p ^ m)
    have hf_inj : Set.InjOn f (B_p p : Set ℕ) := by
      intro x₁ hx₁ x₂ hx₂ heq
      have h1 : p ∣ x₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hx₁)).2.1
      have h2 : p ∣ x₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp hx₂)).2.1
      have heq1 : (x₁ / p) / p ^ m = (x₂ / p) / p ^ m := congrArg Prod.fst heq
      have heq2 : (x₁ / p) % p ^ m = (x₂ / p) % p ^ m := congrArg Prod.snd heq
      have hq : x₁ / p = x₂ / p := by
        calc
          x₁ / p = p ^ m * ((x₁ / p) / p ^ m) + (x₁ / p) % p ^ m := (Nat.div_add_mod _ _).symm
          _ = p ^ m * ((x₂ / p) / p ^ m) + (x₂ / p) % p ^ m := by rw [heq1, heq2]
          _ = x₂ / p := Nat.div_add_mod _ _
      calc
        x₁ = p * (x₁ / p) := (Nat.mul_div_cancel' h1).symm
        _ = p * (x₂ / p) := by rw [hq]
        _ = x₂ := Nat.mul_div_cancel' h2
    have hf_mem : ∀ x ∈ (B_p p : Set ℕ), f x ∈ ((Q ×ˢ G : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      intro x hx
      have hxf := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
      have hxN : x < N := Finset.mem_range.mp hxf.1
      have hdvd : p ∣ x := hxf.2.1
      have hcar : ∀ j : ℕ, 2 * ((x / p) % p ^ j) < p ^ j := hxf.2.2
      set q := x / p
      have hpq : q * p = x := by rw [mul_comm]; exact Nat.mul_div_cancel' hdvd
      have hqp_lt_N : q * p < N := by omega
      have hq_le_Np : q ≤ N / p := (Nat.le_div_iff_mul_le hp_prime.pos).mpr (le_of_lt hqp_lt_N)
      have hfst : q / p ^ m ∈ Q :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hq_le_Np))
      have hpm_pos : 0 < p ^ m := pow_pos hp_prime.pos m
      have hsnd_range : q % p ^ m ∈ Finset.range (p ^ m) :=
        Finset.mem_range.mpr (Nat.mod_lt q hpm_pos)
      have hcar0 : digitCarries p m (q % p ^ m) = 0 := by
        unfold digitCarries
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro t ht
        have htm : t < m := Finset.mem_range.mp ht
        intro hcarry
        have hy_digit : (q % p ^ m / p ^ t) % p = (q / p ^ t) % p := by
          have hpm_eq : p ^ m = p ^ (m - t) * p ^ t := by
            rw [← pow_add, show m - t + t = m by omega]
          have hpt_pos : 0 < p ^ t := pow_pos hp_prime.pos t
          have hdiv_t : q / p ^ t = p ^ (m - t) * (q / p ^ m) + (q % p ^ m) / p ^ t := by
            calc
              q / p ^ t = (p ^ m * (q / p ^ m) + q % p ^ m) / p ^ t := by
                rw [Nat.div_add_mod]
              _ = (q % p ^ m + (p ^ (m - t) * (q / p ^ m)) * p ^ t) / p ^ t := by
                rw [hpm_eq]; ring_nf
              _ = (q % p ^ m) / p ^ t + p ^ (m - t) * (q / p ^ m) :=
                Nat.add_mul_div_right _ _ hpt_pos
              _ = p ^ (m - t) * (q / p ^ m) + (q % p ^ m) / p ^ t := add_comm _ _
          have hp_dvd_pow : p ∣ p ^ (m - t) * (q / p ^ m) :=
            dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
          obtain ⟨r, hr⟩ := hp_dvd_pow
          rw [hdiv_t, hr, Nat.mul_add_mod]
        have hcarry_q : p ≤ 2 * ((q / p ^ t) % p) := by
          rw [← hy_digit]; exact hcarry
        have hbig : p ^ (t + 1) ≤ 2 * (q % p ^ (t + 1)) :=
          carry_at_digit hp_prime hcarry_q
        have hsmall := hcar (t + 1)
        omega
      exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hfst, Finset.mem_filter.mpr ⟨hsnd_range, hcar0⟩⟩)
    have hcard_le : (B_p p).card ≤ Q.card * G.card := by
      simpa [Q, G, Finset.card_product] using Finset.card_le_card_of_injOn f hf_mem hf_inj
    have hQ_card : Q.card = (N / p) / p ^ m + 1 := Finset.card_range _
    have hN_ne0 : N ≠ 0 := by
      have hpd_pos : 0 < p ^ d := pow_pos hp_prime.pos d
      omega
    have hpL_le_N : p ^ L ≤ N := Nat.pow_log_le_self p hN_ne0
    have hpm1_le_N : p ^ m * p ≤ N := by
      calc
        p ^ m * p = p ^ (m + 1) := (pow_succ p m).symm
        _ = p ^ L := by rw [hmL]
        _ ≤ N := hpL_le_N
    have hpm_le_Np : p ^ m ≤ N / p := (Nat.le_div_iff_mul_le hp_prime.pos).mpr hpm1_le_N
    have hdiv_pos : 1 ≤ (N / p) / p ^ m := Nat.div_pos hpm_le_Np (pow_pos hp_prime.pos m)
    have hQ_le : Q.card ≤ 2 * ((N / p) / p ^ m) := by omega
    have hG_bound : G.card * 9 ^ m ≤ 7 ^ m * p ^ m := digitCarries_filter_zero_card hp_prime
    have hdiv_mul_pm : (N / p) / p ^ m * p ^ m ≤ N / p := Nat.div_mul_le_self (N / p) (p ^ m)
    have hdiv_mul_p : (N / p) * p ≤ N := Nat.div_mul_le_self N p
    calc
      (B_p p).card * 9 ^ m * p
          ≤ (Q.card * G.card) * 9 ^ m * p :=
            Nat.mul_le_mul_right p (Nat.mul_le_mul_right (9 ^ m) hcard_le)
      _ ≤ (2 * ((N / p) / p ^ m) * G.card) * 9 ^ m * p :=
            Nat.mul_le_mul_right p (Nat.mul_le_mul_right (9 ^ m) (Nat.mul_le_mul_right _ hQ_le))
      _ = 2 * ((N / p) / p ^ m) * (G.card * 9 ^ m) * p := by ring
      _ ≤ 2 * ((N / p) / p ^ m) * (7 ^ m * p ^ m) * p :=
            Nat.mul_le_mul_right p (Nat.mul_le_mul_left _ hG_bound)
      _ = 2 * (((N / p) / p ^ m * p ^ m) * p) * 7 ^ m := by ring
      _ ≤ 2 * ((N / p) * p) * 7 ^ m :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right p hdiv_mul_pm))
      _ ≤ 2 * N * 7 ^ m :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hdiv_mul_p)
  have hBp_Q (p : ℕ) (hpP : p ∈ P) :
      ((B_p p).card : ℚ) ≤
        40 * (N : ℚ) * ((1 : ℚ) / ((p : ℚ) * (Nat.log p N : ℚ) ^ 2)) := by
    have hp_prime : p.Prime := (Finset.mem_filter.mp hpP).2.1
    have hpd_N : p ^ d ≤ N := (Finset.mem_filter.mp hpP).2.2
    have hL_ge_d : d ≤ Nat.log p N := Nat.le_log_of_pow_le hp_prime.one_lt hpd_N
    set L := Nat.log p N
    set m := L - 1
    have hmL : m + 1 = L := by omega
    have hL2_mul : L ^ 2 * 7 ^ m ≤ 20 * 9 ^ m := by
      have hsq : L ^ 2 ≤ 2 * m ^ 2 + 2 := by
        rw [← hmL]
        zify
        nlinarith [sq_nonneg ((m : ℤ) - 1)]
      have hm7 := sq_mul_seven_pow_le_nine_pow_succ m
      have h79 : 7 ^ m ≤ 9 ^ m := Nat.pow_le_pow_left (by norm_num) m
      calc
        L ^ 2 * 7 ^ m ≤ (2 * m ^ 2 + 2) * 7 ^ m := Nat.mul_le_mul_right _ hsq
        _ = 2 * (m ^ 2 * 7 ^ m) + 2 * 7 ^ m := by ring
        _ ≤ 2 * 9 ^ (m + 1) + 2 * 9 ^ m :=
          Nat.add_le_add (Nat.mul_le_mul_left 2 hm7) (Nat.mul_le_mul_left 2 h79)
        _ = 20 * 9 ^ m := by rw [pow_succ']; ring
    have hmul9 : (B_p p).card * (p * L ^ 2) * 9 ^ m ≤ (40 * N) * 9 ^ m := by
      calc
        (B_p p).card * (p * L ^ 2) * 9 ^ m
            = ((B_p p).card * 9 ^ m * p) * L ^ 2 := by ring
        _ ≤ (2 * N * 7 ^ m) * L ^ 2 := Nat.mul_le_mul_right _ (hBp_bound p hpP)
        _ = 2 * N * (L ^ 2 * 7 ^ m) := by ring
        _ ≤ 2 * N * (20 * 9 ^ m) := Nat.mul_le_mul_left _ hL2_mul
        _ = (40 * N) * 9 ^ m := by ring
    have hnat : (B_p p).card * (p * L ^ 2) ≤ 40 * N :=
      Nat.le_of_mul_le_mul_right hmul9 (pow_pos (by norm_num : 0 < 9) m)
    have hL1 : 1 ≤ L := le_trans hd hL_ge_d
    have hden_pos : (0 : ℚ) < (p : ℚ) * (L : ℚ) ^ 2 := by
      have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp_prime.pos
      have hL_pos : (0 : ℚ) < (L : ℚ) := by exact_mod_cast hL1
      positivity
    have hq : ((B_p p).card : ℚ) * ((p : ℚ) * (L : ℚ) ^ 2) ≤ 40 * (N : ℚ) := by
      exact_mod_cast hnat
    rw [← le_div_iff₀ hden_pos] at hq
    simpa [div_eq_mul_inv, mul_assoc] using hq
  have hB_card_le : (B.card : ℚ) ≤ ∑ p ∈ P, ((B_p p).card : ℚ) := by
    have hN_card : B.card ≤ ∑ p ∈ P, (B_p p).card :=
      (Finset.card_le_card hB_sub).trans Finset.card_biUnion_le
    exact_mod_cast hN_card
  have hB_Q : (B.card : ℚ) ≤ 40 * (N : ℚ) * (64 / (d : ℚ) ^ 2) := by
    have hsum1 : ∑ p ∈ P, ((B_p p).card : ℚ) ≤
        ∑ p ∈ P, 40 * (N : ℚ) * ((1 : ℚ) / ((p : ℚ) * (Nat.log p N : ℚ) ^ 2)) :=
      Finset.sum_le_sum fun p hp => hBp_Q p hp
    have hsum2 : ∑ p ∈ P, 40 * (N : ℚ) * ((1 : ℚ) / ((p : ℚ) * (Nat.log p N : ℚ) ^ 2)) =
        40 * (N : ℚ) * ∑ p ∈ P, (1 : ℚ) / ((p : ℚ) * (Nat.log p N : ℚ) ^ 2) := by
      rw [Finset.mul_sum]
    have hprime_sum := prime_recip_log_sq_sum_bound (N := N) hd
    calc
      (B.card : ℚ) ≤ ∑ p ∈ P, ((B_p p).card : ℚ) := hB_card_le
      _ ≤ 40 * (N : ℚ) * ∑ p ∈ P, (1 : ℚ) / ((p : ℚ) * (Nat.log p N : ℚ) ^ 2) :=
        hsum1.trans_eq hsum2
      _ ≤ 40 * (N : ℚ) * (64 / (d : ℚ) ^ 2) :=
        mul_le_mul_of_nonneg_left hprime_sum (by positivity)
  have hCB : B.card * C ≤ T := by
    have hcoeff_le : 2560 * M * C ≤ d ^ 2 := by
      have h1 : 2560 * M * C ≤ d := by omega
      have h2 : d ≤ d ^ 2 := Nat.le_self_pow (by norm_num) d
      exact h1.trans h2
    have hQ : ((B.card * C : ℕ) : ℚ) ≤ (T : ℚ) := by
      have hcoeff_Q : (2560 : ℚ) * (M : ℚ) * (C : ℚ) ≤ (d : ℚ) ^ 2 := by
        exact_mod_cast hcoeff_le
      have hd_pos : (0 : ℚ) < (d : ℚ) ^ 2 := by positivity
      calc
        ((B.card * C : ℕ) : ℚ) = (C : ℚ) * (B.card : ℚ) := by push_cast; ring
        _ ≤ (C : ℚ) * (40 * ((M * T : ℕ) : ℚ) * (64 / (d : ℚ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hB_Q (by positivity)
        _ = (2560 * (M : ℚ) * (C : ℚ) / (d : ℚ) ^ 2) * (T : ℚ) := by push_cast; ring
        _ ≤ 1 * (T : ℚ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [div_le_one hd_pos]
          exact hcoeff_Q
        _ = (T : ℚ) := one_mul _
    exact_mod_cast hQ
  exact (Nat.le_div_iff_mul_le hC).mpr hCB
