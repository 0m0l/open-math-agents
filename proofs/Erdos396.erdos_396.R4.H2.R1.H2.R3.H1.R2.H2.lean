import OMAReductions.R_Erdos396_erdos_396_R4_H2_R1_H2_R3_H1_R2
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic

/-! Proof of Erdos396.erdos_396.R4.H2.R1.H2.R3.H1.R2.H2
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
    OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R3_H1_R2.H2 := by
  classical
  intro k D
  by_cases hD0 : D = 0
  · subst hD0
    exact ⟨1, 0, fun N _ B _ => by simp⟩
  have hD : 1 ≤ D := Nat.pos_of_ne_zero hD0
  set c₀ := Nat.log 2 (2 * D) + 1
  have hc₀2 : 2 ≤ c₀ := by
    have h1 : 1 ≤ Nat.log 2 (2 * D) := Nat.log_pos (by norm_num) (by omega)
    omega
  have h2D_lt_pow : 2 * D < 2 ^ c₀ := by
    simpa [c₀] using Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (2 * D)
  set K := 18 + 2 * (c₀ + 1) ^ 2
  set u := 768 * D * K * (k + 1) + c₀ + 10
  have hu : 1 ≤ u := by omega
  have huc : c₀ + 2 ≤ u := by omega
  refine ⟨u, 0, fun N _ B hB => ?_⟩
  let B_lo := B.filter (fun n => 2 * D * n < N)
  let B_hi := B.filter (fun n => N ≤ 2 * D * n)
  have hB_split : B.card = B_lo.card + B_hi.card := by
    have := B.card_filter_add_card_filter_not (fun n => 2 * D * n < N)
    simpa [B_lo, B_hi, not_lt] using this.symm
  have hlo_bound : 2 * D * B_lo.card ≤ N := by
    by_cases hN0 : N = 0
    · subst hN0
      have hlo_empty : B_lo = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro n hn
        have := (Finset.mem_filter.mp hn).2
        omega
      simp [hlo_empty]
    · have hsub : B_lo ⊆ Finset.Icc 1 ((N - 1) / (2 * D)) := by
        intro n hn
        obtain ⟨hnB, hlt⟩ := Finset.mem_filter.mp hn
        have hkn : k < n := (hB n hnB).2.1
        have hle : n * (2 * D) ≤ N - 1 := by rw [mul_comm]; omega
        exact Finset.mem_Icc.mpr ⟨by omega, (Nat.le_div_iff_mul_le (by omega)).mpr hle⟩
      have hcard_lo : B_lo.card ≤ (N - 1) / (2 * D) := by
        simpa using Finset.card_le_card hsub
      have hmul : 2 * D * B_lo.card ≤ 2 * D * ((N - 1) / (2 * D)) :=
        Nat.mul_le_mul_left _ hcard_lo
      have hdiv : 2 * D * ((N - 1) / (2 * D)) ≤ N - 1 := by
        rw [mul_comm]
        exact Nat.div_mul_le_self (N - 1) (2 * D)
      omega
  set P := (Finset.Icc 1 N).filter (fun p => p.Prime ∧ p ^ u ≤ N)
  let B_pi : ℕ → ℕ → Finset ℕ := fun p i =>
    B_hi.filter (fun n => 2 * k < p ∧ p ^ u ≤ n ∧ p ∣ n - i ∧
      ¬ ∃ j, 2 ≤ j ∧ j ≤ Nat.log p (2 * n) ∧ p ^ j ≤ 2 * (n % p ^ j))
  have hBhi_sub : B_hi ⊆ P.biUnion fun p => (Finset.range (k + 1)).biUnion fun i => B_pi p i := by
    intro n hn
    obtain ⟨hnB, _⟩ := Finset.mem_filter.mp hn
    obtain ⟨hnN, _, p, hp, hpk, hpu, i, hik, hdvd, hmiss⟩ := hB n hnB
    have hp_le_N : p ≤ N := by
      have hp_le_pu : p ≤ p ^ u := Nat.le_self_pow (by omega) p
      omega
    have hpu_N : p ^ u ≤ N := le_trans hpu (le_of_lt hnN)
    have hpP : p ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_le, hp_le_N⟩, hp, hpu_N⟩
    have hno_miss : ¬ ∃ j, 2 ≤ j ∧ j ≤ Nat.log p (2 * n) ∧ p ^ j ≤ 2 * (n % p ^ j) := by
      rintro ⟨j, hj2, hjlog, hbig⟩
      have := hmiss j hj2 hjlog
      omega
    exact Finset.mem_biUnion.mpr ⟨p, hpP, Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega),
      Finset.mem_filter.mpr ⟨hn, hpk, hpu, hdvd, hno_miss⟩⟩⟩
  have hBpi_bound (p : ℕ) (hpP : p ∈ P) (i : ℕ) (hi : i ∈ Finset.range (k + 1)) :
      (B_pi p i).card * 9 ^ (Nat.log p N - (c₀ + 1)) * p ≤
        6 * N * 7 ^ (Nat.log p N - (c₀ + 1)) := by
    have hpIcc := (Finset.mem_filter.mp hpP).1
    have hp_prime : p.Prime := (Finset.mem_filter.mp hpP).2.1
    have hpu_N : p ^ u ≤ N := (Finset.mem_filter.mp hpP).2.2
    have hL_ge_u : u ≤ Nat.log p N := Nat.le_log_of_pow_le hp_prime.one_lt hpu_N
    set L := Nat.log p N
    set s := L - c₀
    set m := L - (c₀ + 1)
    have hm1 : 1 ≤ m := by omega
    have hms : m + 1 = s := by omega
    have hsL : c₀ + s = L := by omega
    have hmL : m + (c₀ + 1) = L := by omega
    let G := (Finset.range (p ^ m)).filter (fun y => digitCarries p m y = 0)
    let Q := Finset.range ((N / p) / p ^ m + 1)
    let f : ℕ → ℕ × ℕ := fun n => (((n - i) / p) / p ^ m, ((n - i) / p) % p ^ m)
    have hf_inj : Set.InjOn f (B_pi p i : Set ℕ) := by
      intro n₁ hn₁ n₂ hn₂ heq
      have hn₁f := Finset.mem_filter.mp (Finset.mem_coe.mp hn₁)
      have hn₂f := Finset.mem_filter.mp (Finset.mem_coe.mp hn₂)
      have hn₁B := (Finset.mem_filter.mp hn₁f.1).1
      have hn₂B := (Finset.mem_filter.mp hn₂f.1).1
      have hkn₁ : k < n₁ := (hB n₁ hn₁B).2.1
      have hkn₂ : k < n₂ := (hB n₂ hn₂B).2.1
      have hik' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hd₁ : p ∣ n₁ - i := hn₁f.2.2.2.1
      have hd₂ : p ∣ n₂ - i := hn₂f.2.2.2.1
      have heq1 : ((n₁ - i) / p) / p ^ m = ((n₂ - i) / p) / p ^ m := congrArg Prod.fst heq
      have heq2 : ((n₁ - i) / p) % p ^ m = ((n₂ - i) / p) % p ^ m := congrArg Prod.snd heq
      have hb : (n₁ - i) / p = (n₂ - i) / p := by
        calc
          (n₁ - i) / p = p ^ m * (((n₁ - i) / p) / p ^ m) + ((n₁ - i) / p) % p ^ m :=
            (Nat.div_add_mod _ _).symm
          _ = p ^ m * (((n₂ - i) / p) / p ^ m) + ((n₂ - i) / p) % p ^ m := by
            rw [heq1, heq2]
          _ = (n₂ - i) / p := Nat.div_add_mod _ _
      have hsub : n₁ - i = n₂ - i := by
        calc
          n₁ - i = p * ((n₁ - i) / p) := (Nat.mul_div_cancel' hd₁).symm
          _ = p * ((n₂ - i) / p) := by rw [hb]
          _ = n₂ - i := Nat.mul_div_cancel' hd₂
      omega
    have hf_mem : ∀ n ∈ (B_pi p i : Set ℕ), f n ∈ ((Q ×ˢ G : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      intro n hn
      have hnf := Finset.mem_filter.mp (Finset.mem_coe.mp hn)
      have hnhi := hnf.1
      have hnB := (Finset.mem_filter.mp hnhi).1
      have hN_le : N ≤ 2 * D * n := (Finset.mem_filter.mp hnhi).2
      have hnN : n < N := (hB n hnB).1
      have hkn : k < n := (hB n hnB).2.1
      have hpk : 2 * k < p := hnf.2.1
      have hdvd : p ∣ n - i := hnf.2.2.2.1
      have hno_miss := hnf.2.2.2.2
      have hmiss : ∀ j ≥ 2, j ≤ Nat.log p (2 * n) → 2 * (n % p ^ j) < p ^ j := by
        intro j hj2 hjlog
        by_contra! hbig
        exact hno_miss ⟨j, hj2, hjlog, hbig⟩
      have hik' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hip : i < p := by omega
      set b := (n - i) / p
      have hnb : n = p * b + i := by
        have hm : p * b = n - i := Nat.mul_div_cancel' hdvd
        omega
      have hbp_lt_N : b * p < N := by nlinarith
      have hb_le_Np : b ≤ N / p := (Nat.le_div_iff_mul_le hp_prime.pos).mpr (le_of_lt hbp_lt_N)
      have hfst : b / p ^ m ∈ Q := by
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hb_le_Np))
      have hpm_pos : 0 < p ^ m := pow_pos hp_prime.pos m
      have hsnd_range : b % p ^ m ∈ Finset.range (p ^ m) :=
        Finset.mem_range.mpr (Nat.mod_lt b hpm_pos)
      have h2D_le_pc : 2 * D ≤ p ^ c₀ := by
        have h1 : 2 ^ c₀ ≤ p ^ c₀ := Nat.pow_le_pow_left hp_prime.two_le c₀
        omega
      have hpL_le_N : p ^ L ≤ N := by
        have hN_pos : N ≠ 0 := by omega
        exact Nat.pow_log_le_self p hN_pos
      have hps_le_n : p ^ s ≤ n := by
        have hmul : 2 * D * p ^ s ≤ 2 * D * n := by
          calc
            2 * D * p ^ s ≤ p ^ c₀ * p ^ s := Nat.mul_le_mul_right _ h2D_le_pc
            _ = p ^ L := by rw [← pow_add, hsL]
            _ ≤ N := hpL_le_N
            _ ≤ 2 * D * n := hN_le
        exact Nat.le_of_mul_le_mul_left hmul (by omega)
      have hs_le_log : s ≤ Nat.log p (2 * n) := by
        refine Nat.le_log_of_pow_le hp_prime.one_lt ?_
        omega
      have hcar0 : digitCarries p m (b % p ^ m) = 0 := by
        unfold digitCarries
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro t ht
        have htm : t < m := Finset.mem_range.mp ht
        intro hcarry
        have hy_digit : (b % p ^ m / p ^ t) % p = (b / p ^ t) % p := by
          have hpm_eq : p ^ m = p ^ (m - t) * p ^ t := by
            rw [← pow_add, show m - t + t = m by omega]
          have hpt_pos : 0 < p ^ t := pow_pos hp_prime.pos t
          have hdiv_t : b / p ^ t = p ^ (m - t) * (b / p ^ m) + (b % p ^ m) / p ^ t := by
            calc
              b / p ^ t = (p ^ m * (b / p ^ m) + b % p ^ m) / p ^ t := by
                rw [Nat.div_add_mod]
              _ = (b % p ^ m + (p ^ (m - t) * (b / p ^ m)) * p ^ t) / p ^ t := by
                rw [hpm_eq]; ring_nf
              _ = (b % p ^ m) / p ^ t + p ^ (m - t) * (b / p ^ m) :=
                Nat.add_mul_div_right _ _ hpt_pos
              _ = p ^ (m - t) * (b / p ^ m) + (b % p ^ m) / p ^ t := add_comm _ _
          have hp_dvd_pow : p ∣ p ^ (m - t) * (b / p ^ m) :=
            dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
          obtain ⟨q, hq⟩ := hp_dvd_pow
          rw [hdiv_t, hq, Nat.mul_add_mod]
        have hn_digit : b / p ^ t = n / p ^ (t + 1) := by
          have hdiv_p : n / p = b := by
            rw [hnb, add_comm, mul_comm p b, Nat.add_mul_div_right _ _ hp_prime.pos,
              Nat.div_eq_of_lt hip, zero_add]
          rw [pow_succ', ← Nat.div_div_eq_div_mul, hdiv_p]
        have hcarry_n : p ≤ 2 * ((n / p ^ (t + 1)) % p) := by
          rw [← hn_digit, ← hy_digit]
          exact hcarry
        have hbig : p ^ (t + 2) ≤ 2 * (n % p ^ (t + 2)) :=
          carry_at_digit hp_prime hcarry_n
        have hsmall : 2 * (n % p ^ (t + 2)) < p ^ (t + 2) :=
          hmiss (t + 2) (by omega) (by omega)
        omega
      exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hfst, Finset.mem_filter.mpr ⟨hsnd_range, hcar0⟩⟩)
    have hcard_le : (B_pi p i).card ≤ Q.card * G.card := by
      simpa [Q, G, Finset.card_product] using Finset.card_le_card_of_injOn f hf_mem hf_inj
    have hQ_card : Q.card = (N / p) / p ^ m + 1 := Finset.card_range _
    have hN_ne0 : N ≠ 0 := by
      have hpu_pos : 0 < p ^ u := pow_pos hp_prime.pos u
      omega
    have hpL_le_N : p ^ L ≤ N := Nat.pow_log_le_self p hN_ne0
    have hpm1_le_N : p ^ m * p ≤ N := by
      calc
        p ^ m * p = p ^ (m + 1) := (pow_succ p m).symm
        _ = p ^ s := by rw [hms]
        _ ≤ p ^ L := Nat.pow_le_pow_right hp_prime.pos (by omega)
        _ ≤ N := hpL_le_N
    have hpm_le_Np : p ^ m ≤ N / p := (Nat.le_div_iff_mul_le hp_prime.pos).mpr hpm1_le_N
    have hdiv_pos : 1 ≤ (N / p) / p ^ m := Nat.div_pos hpm_le_Np (pow_pos hp_prime.pos m)
    have hQ_le : Q.card ≤ 2 * ((N / p) / p ^ m) := by omega
    have hG_bound : G.card * 9 ^ m ≤ 7 ^ m * p ^ m := digitCarries_filter_zero_card hp_prime
    have hdiv_mul_pm : (N / p) / p ^ m * p ^ m ≤ N / p := Nat.div_mul_le_self (N / p) (p ^ m)
    have hdiv_mul_p : (N / p) * p ≤ N := Nat.div_mul_le_self N p
    calc
      (B_pi p i).card * 9 ^ m * p
          ≤ (Q.card * G.card) * 9 ^ m * p := by
            exact Nat.mul_le_mul_right p (Nat.mul_le_mul_right (9 ^ m) hcard_le)
      _ ≤ (2 * ((N / p) / p ^ m) * G.card) * 9 ^ m * p := by
            exact Nat.mul_le_mul_right p (Nat.mul_le_mul_right (9 ^ m) (Nat.mul_le_mul_right _ hQ_le))
      _ = 2 * ((N / p) / p ^ m) * (G.card * 9 ^ m) * p := by ring
      _ ≤ 2 * ((N / p) / p ^ m) * (7 ^ m * p ^ m) * p := by
            exact Nat.mul_le_mul_right p (Nat.mul_le_mul_left _ hG_bound)
      _ = 2 * (((N / p) / p ^ m * p ^ m) * p) * 7 ^ m := by ring
      _ ≤ 2 * ((N / p) * p) * 7 ^ m := by
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right p hdiv_mul_pm))
      _ ≤ 2 * N * 7 ^ m := by
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hdiv_mul_p)
      _ ≤ 6 * N * 7 ^ m := by
            exact Nat.mul_le_mul_right _ (by omega)
  have hBpi_Q (p : ℕ) (hpP : p ∈ P) (i : ℕ) (hi : i ∈ Finset.range (k + 1)) :
      ((B_pi p i).card : ℚ) ≤
        6 * (K : ℚ) * (N : ℚ) * ((1 : ℚ) / ((p : ℚ) * (Nat.log p N : ℚ) ^ 2)) := by
    have hp_prime : p.Prime := (Finset.mem_filter.mp hpP).2.1
    have hpu_N : p ^ u ≤ N := (Finset.mem_filter.mp hpP).2.2
    have hL_ge_u : u ≤ Nat.log p N := Nat.le_log_of_pow_le hp_prime.one_lt hpu_N
    set L := Nat.log p N
    set m := L - (c₀ + 1)
    have hmL : m + (c₀ + 1) = L := by omega
    have hL2_mul : L ^ 2 * 7 ^ m ≤ K * 9 ^ m := by
      have hsq : L ^ 2 ≤ 2 * m ^ 2 + 2 * (c₀ + 1) ^ 2 := by
        rw [← hmL]
        zify
        nlinarith [sq_nonneg ((m : ℤ) - (c₀ + 1))]
      have hm7 := sq_mul_seven_pow_le_nine_pow_succ m
      have h79 : 7 ^ m ≤ 9 ^ m := Nat.pow_le_pow_left (by norm_num) m
      calc
        L ^ 2 * 7 ^ m ≤ (2 * m ^ 2 + 2 * (c₀ + 1) ^ 2) * 7 ^ m :=
          Nat.mul_le_mul_right _ hsq
        _ = 2 * (m ^ 2 * 7 ^ m) + 2 * (c₀ + 1) ^ 2 * 7 ^ m := by ring
        _ ≤ 2 * 9 ^ (m + 1) + 2 * (c₀ + 1) ^ 2 * 9 ^ m :=
          Nat.add_le_add (Nat.mul_le_mul_left 2 hm7) (Nat.mul_le_mul_left _ h79)
        _ = (18 + 2 * (c₀ + 1) ^ 2) * 9 ^ m := by rw [pow_succ']; ring
        _ = K * 9 ^ m := rfl
    have hmul9 : (B_pi p i).card * (p * L ^ 2) * 9 ^ m ≤ (6 * K * N) * 9 ^ m := by
      calc
        (B_pi p i).card * (p * L ^ 2) * 9 ^ m
            = ((B_pi p i).card * 9 ^ m * p) * L ^ 2 := by ring
        _ ≤ (6 * N * 7 ^ m) * L ^ 2 := Nat.mul_le_mul_right _ (hBpi_bound p hpP i hi)
        _ = 6 * N * (L ^ 2 * 7 ^ m) := by ring
        _ ≤ 6 * N * (K * 9 ^ m) := Nat.mul_le_mul_left _ hL2_mul
        _ = (6 * K * N) * 9 ^ m := by ring
    have hnat : (B_pi p i).card * (p * L ^ 2) ≤ 6 * K * N :=
      Nat.le_of_mul_le_mul_right hmul9 (pow_pos (by norm_num : 0 < 9) m)
    have hL1 : 1 ≤ L := le_trans hu hL_ge_u
    have hden_pos : (0 : ℚ) < (p : ℚ) * (L : ℚ) ^ 2 := by
      have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp_prime.pos
      have hL_pos : (0 : ℚ) < (L : ℚ) := by exact_mod_cast hL1
      positivity
    have hq : ((B_pi p i).card : ℚ) * ((p : ℚ) * (L : ℚ) ^ 2) ≤ 6 * (K : ℚ) * (N : ℚ) := by
      exact_mod_cast hnat
    rw [← le_div_iff₀ hden_pos] at hq
    simpa [div_eq_mul_inv, mul_assoc] using hq
  have hBhi_card_le : (B_hi.card : ℚ) ≤
      ∑ p ∈ P, ∑ i ∈ Finset.range (k + 1), ((B_pi p i).card : ℚ) := by
    have hN_card : B_hi.card ≤ ∑ p ∈ P, ∑ i ∈ Finset.range (k + 1), (B_pi p i).card := by
      calc
        B_hi.card ≤ (P.biUnion fun p => (Finset.range (k + 1)).biUnion fun i => B_pi p i).card :=
          Finset.card_le_card hBhi_sub
        _ ≤ ∑ p ∈ P, ((Finset.range (k + 1)).biUnion fun i => B_pi p i).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ p ∈ P, ∑ i ∈ Finset.range (k + 1), (B_pi p i).card :=
          Finset.sum_le_sum fun p _ => Finset.card_biUnion_le
    exact_mod_cast hN_card
  have hBhi_Q : (B_hi.card : ℚ) ≤
      6 * (K : ℚ) * ((k + 1 : ℕ) : ℚ) * (N : ℚ) * (64 / (u : ℚ) ^ 2) := by
    have hsum1 : ∑ p ∈ P, ∑ i ∈ Finset.range (k + 1), ((B_pi p i).card : ℚ) ≤
        ∑ p ∈ P, ∑ _i ∈ Finset.range (k + 1),
          6 * (K : ℚ) * (N : ℚ) * ((1 : ℚ) / ((p : ℚ) * (Nat.log p N : ℚ) ^ 2)) :=
      Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun i hi => hBpi_Q p hp i hi
    have hsum2 : ∑ p ∈ P, ∑ _i ∈ Finset.range (k + 1),
          6 * (K : ℚ) * (N : ℚ) * ((1 : ℚ) / ((p : ℚ) * (Nat.log p N : ℚ) ^ 2)) =
        6 * (K : ℚ) * ((k + 1 : ℕ) : ℚ) * (N : ℚ) *
          ∑ p ∈ P, (1 : ℚ) / ((p : ℚ) * (Nat.log p N : ℚ) ^ 2) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      calc
        ∑ p ∈ P, ((k + 1 : ℕ) : ℚ) * (6 * (K : ℚ) * (N : ℚ) *
            ((1 : ℚ) / ((p : ℚ) * (Nat.log p N : ℚ) ^ 2)))
            = ∑ p ∈ P, (6 * (K : ℚ) * ((k + 1 : ℕ) : ℚ) * (N : ℚ)) *
                ((1 : ℚ) / ((p : ℚ) * (Nat.log p N : ℚ) ^ 2)) := by
              refine Finset.sum_congr rfl fun p _ => by ring
        _ = 6 * (K : ℚ) * ((k + 1 : ℕ) : ℚ) * (N : ℚ) *
              ∑ p ∈ P, (1 : ℚ) / ((p : ℚ) * (Nat.log p N : ℚ) ^ 2) := by
            rw [Finset.mul_sum]
    have hprime_sum := prime_recip_log_sq_sum_bound (N := N) hu
    calc
      (B_hi.card : ℚ) ≤ ∑ p ∈ P, ∑ i ∈ Finset.range (k + 1), ((B_pi p i).card : ℚ) := hBhi_card_le
      _ ≤ 6 * (K : ℚ) * ((k + 1 : ℕ) : ℚ) * (N : ℚ) *
            ∑ p ∈ P, (1 : ℚ) / ((p : ℚ) * (Nat.log p N : ℚ) ^ 2) := hsum1.trans_eq hsum2
      _ ≤ 6 * (K : ℚ) * ((k + 1 : ℕ) : ℚ) * (N : ℚ) * (64 / (u : ℚ) ^ 2) :=
        mul_le_mul_of_nonneg_left hprime_sum (by positivity)
  have hhi_bound : 2 * D * B_hi.card ≤ N := by
    have hcoeff_le : 768 * D * K * (k + 1) ≤ u ^ 2 := by
      have h1 : 768 * D * K * (k + 1) ≤ u := by omega
      have h2 : u ≤ u ^ 2 := Nat.le_self_pow (by norm_num) u
      exact h1.trans h2
    have hQ : ((2 * D * B_hi.card : ℕ) : ℚ) ≤ (N : ℚ) := by
      have hcoeff_Q : (768 : ℚ) * (D : ℚ) * (K : ℚ) * ((k + 1 : ℕ) : ℚ) ≤ (u : ℚ) ^ 2 := by
        exact_mod_cast hcoeff_le
      have hu_pos : (0 : ℚ) < (u : ℚ) ^ 2 := by positivity
      calc
        ((2 * D * B_hi.card : ℕ) : ℚ) = 2 * (D : ℚ) * (B_hi.card : ℚ) := by push_cast; ring
        _ ≤ 2 * (D : ℚ) * (6 * (K : ℚ) * ((k + 1 : ℕ) : ℚ) * (N : ℚ) * (64 / (u : ℚ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hBhi_Q (by positivity)
        _ = (768 * (D : ℚ) * (K : ℚ) * ((k + 1 : ℕ) : ℚ) / (u : ℚ) ^ 2) * (N : ℚ) := by ring
        _ ≤ 1 * (N : ℚ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [div_le_one hu_pos]
          exact hcoeff_Q
        _ = (N : ℚ) := one_mul _
    exact_mod_cast hQ
  have h2DB : 2 * (D * B.card) = 2 * D * B_lo.card + 2 * D * B_hi.card := by
    rw [hB_split]; ring
  omega
