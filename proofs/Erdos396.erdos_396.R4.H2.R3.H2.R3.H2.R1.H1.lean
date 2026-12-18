import OMAReductions.R_Erdos396_erdos_396_R4_H2_R3_H2_R3_H2_R1
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

/-! Proof of Erdos396.erdos_396.R4.H2.R3.H2.R3.H2.R1.H1
-- Credit: @longvvy
-/

open Finset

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

private lemma digitCarries_filter_card {p s r : ℕ} (hp : p.Prime) (hrs : r ≤ s) :
    ((Finset.range (p ^ s)).filter (fun y => digitCarries p s y < r)).card * 9 ^ s ≤
      3 ^ r * 7 ^ s * p ^ s := by
  let G := (Finset.range (p ^ s)).filter (fun y => digitCarries p s y < r)
  have hG : G.card * 3 ^ (s - r) ≤ ∑ y ∈ Finset.range (p ^ s), 3 ^ (s - digitCarries p s y) := by
    calc
      G.card * 3 ^ (s - r) = ∑ _ ∈ G, 3 ^ (s - r) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ y ∈ G, 3 ^ (s - digitCarries p s y) := by
        refine Finset.sum_le_sum fun y hy => ?_
        have hyr : digitCarries p s y < r := (Finset.mem_filter.mp hy).2
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ ∑ y ∈ Finset.range (p ^ s), 3 ^ (s - digitCarries p s y) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have h1 : G.card * 3 ^ (s - r) * 3 ^ s ≤ (7 * p) ^ s := by
    calc
      G.card * 3 ^ (s - r) * 3 ^ s
          = 3 ^ s * (G.card * 3 ^ (s - r)) := by ring
      _ ≤ 3 ^ s * (∑ y ∈ Finset.range (p ^ s), 3 ^ (s - digitCarries p s y)) :=
          Nat.mul_le_mul_left _ hG
      _ ≤ (7 * p) ^ s := weight_sum_bound hp s
  have h2 : G.card * 9 ^ s = 3 ^ r * (G.card * 3 ^ (s - r) * 3 ^ s) := by
    have hpow : 3 ^ r * 3 ^ (s - r) = 3 ^ s := by
      rw [← pow_add, show r + (s - r) = s by omega]
    calc
      G.card * 9 ^ s = G.card * (3 ^ s * 3 ^ s) := by
        rw [show (9 : ℕ) = 3 * 3 by norm_num, mul_pow]
      _ = G.card * ((3 ^ r * 3 ^ (s - r)) * 3 ^ s) := by rw [hpow]
      _ = 3 ^ r * (G.card * 3 ^ (s - r) * 3 ^ s) := by ring
  calc
    G.card * 9 ^ s = 3 ^ r * (G.card * 3 ^ (s - r) * 3 ^ s) := h2
    _ ≤ 3 ^ r * (7 * p) ^ s := Nat.mul_le_mul_left _ h1
    _ = 3 ^ r * 7 ^ s * p ^ s := by rw [mul_pow]; ring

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

private lemma two_pow_ge_sq {q : ℕ} (hq : 17 ≤ q) : (12 * q + 11) ^ 2 ≤ 2 ^ (q - 1) := by
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ q hq ih =>
    have hpow : 2 ^ (q + 1 - 1) = 2 * 2 ^ (q - 1) := by
      rw [show q + 1 - 1 = (q - 1) + 1 by omega, pow_succ']
    rw [hpow]
    nlinarith

private lemma tail_decay {q : ℕ} (hq : 17 ≤ q) :
    2 * q * (12 * q + 11) ^ 2 * (27 * 7 ^ 11) ^ q ≤ (9 ^ 12) ^ q := by
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ q hq ih =>
    have hstep : 2 * (q + 1) * (12 * (q + 1) + 11) ^ 2 * (27 * 7 ^ 11) ≤
        2 * (2 * q * (12 * q + 11) ^ 2) * (27 * 7 ^ 11) := by
      nlinarith
    have h9 : 2 * (27 * 7 ^ 11) ≤ 9 ^ 12 := by norm_num
    calc
      2 * (q + 1) * (12 * (q + 1) + 11) ^ 2 * (27 * 7 ^ 11) ^ (q + 1)
          = (2 * (q + 1) * (12 * (q + 1) + 11) ^ 2 * (27 * 7 ^ 11)) * (27 * 7 ^ 11) ^ q := by
            rw [pow_succ']; ring
      _ ≤ (2 * (2 * q * (12 * q + 11) ^ 2) * (27 * 7 ^ 11)) * (27 * 7 ^ 11) ^ q :=
            Nat.mul_le_mul_right _ hstep
      _ = (2 * (27 * 7 ^ 11)) * (2 * q * (12 * q + 11) ^ 2 * (27 * 7 ^ 11) ^ q) := by ring
      _ ≤ 9 ^ 12 * (9 ^ 12) ^ q := Nat.mul_le_mul h9 ih
      _ = (9 ^ 12) ^ (q + 1) := (pow_succ' (9 ^ 12) q).symm

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R4_H2_R3_H2_R3_H2_R1.H1 := by
  refine ⟨41616, fun N p hp hpN => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  set k := Nat.log p N
  have hk1 : 1 ≤ k := Nat.log_pos hp.one_lt hpN
  have hp_pos : 0 < p := hp.pos
  have hk_pos : 0 < k := hk1
  have hden_pos : 0 < p * k ^ 2 := Nat.mul_pos hp_pos (pow_pos hk_pos 2)
  let F := (Finset.Icc 1 N).filter (fun m => m.centralBinom.factorization p < m.factorization p)
  change F.card ≤ 41616 * N / (p * k ^ 2)
  have hF_dvd_p : F.card ≤ N / p := by
    have hinj : Set.InjOn (fun m => m / p) (F : Set ℕ) := by
      intro m₁ hm₁ m₂ hm₂ heq
      have hm1F := Finset.mem_coe.mp hm₁
      have hm2F := Finset.mem_coe.mp hm₂
      have hm1_pos : 0 < m₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm1F).1).1
      have hm2_pos : 0 < m₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm2F).1).1
      have hdvd1 : p ∣ m₁ :=
        hp.dvd_iff_one_le_factorization hm1_pos.ne' |>.mpr
          (Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_filter.mp hm1F).2))
      have hdvd2 : p ∣ m₂ :=
        hp.dvd_iff_one_le_factorization hm2_pos.ne' |>.mpr
          (Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_filter.mp hm2F).2))
      dsimp at heq
      calc
        m₁ = (m₁ / p) * p := (Nat.div_mul_cancel hdvd1).symm
        _ = (m₂ / p) * p := by rw [heq]
        _ = m₂ := Nat.div_mul_cancel hdvd2
    have hmap : ∀ m ∈ (F : Set ℕ), m / p ∈ ((Finset.Icc 1 (N / p)) : Set ℕ) := by
      intro m hm
      have hmF := Finset.mem_coe.mp hm
      have hm_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hmF).1
      have hm_pos : 0 < m := hm_icc.1
      have hdvd : p ∣ m :=
        hp.dvd_iff_one_le_factorization hm_pos.ne' |>.mpr
          (Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_filter.mp hmF).2))
      have hq_pos : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hm_pos hdvd) hp_pos
      have hq_le : m / p ≤ N / p := Nat.div_le_div_right hm_icc.2
      exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hq_pos, hq_le⟩)
    have hle := Finset.card_le_card_of_injOn (fun m => m / p) hmap hinj
    simpa using hle
  by_cases hk204 : k < 204
  · refine (Nat.le_div_iff_mul_le hden_pos).mpr ?_
    have hk2 : k ^ 2 ≤ 41616 := by nlinarith
    calc
      F.card * (p * k ^ 2) ≤ (N / p) * (p * k ^ 2) := Nat.mul_le_mul_right _ hF_dvd_p
      _ = ((N / p) * p) * k ^ 2 := by ring
      _ ≤ N * 41616 := Nat.mul_le_mul (Nat.div_mul_le_self N p) hk2
      _ = 41616 * N := mul_comm N 41616
  have hk_ge : 204 ≤ k := Nat.le_of_not_lt hk204
  set q := k / 12
  have hq17 : 17 ≤ q := by omega
  have hk_rem : k = 12 * q + k % 12 := (Nat.div_add_mod k 12).symm
  have hk_le_q : k ≤ 12 * q + 11 := by omega
  let A := F.filter (fun m => q ≤ m.factorization p)
  let B := F.filter (fun m => m.factorization p < q)
  have hF_split : F.card = A.card + B.card := by
    have h := (F.card_filter_add_card_filter_not (fun m => q ≤ m.factorization p)).symm
    have hB_eq : F.filter (fun m => ¬ q ≤ m.factorization p) = B := by
      ext m
      simp [B]
    rwa [hB_eq] at h
  have hA_bound : A.card * (p * k ^ 2) ≤ N := by
    have hApq : A.card ≤ N / p ^ q := by
      have hinj : Set.InjOn (fun m => m / p ^ q) (A : Set ℕ) := by
        intro m₁ hm₁ m₂ hm₂ heq
        have hm1A := Finset.mem_coe.mp hm₁
        have hm2A := Finset.mem_coe.mp hm₂
        have hm1F := (Finset.mem_filter.mp hm1A).1
        have hm2F := (Finset.mem_filter.mp hm2A).1
        have hm1_pos : 0 < m₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm1F).1).1
        have hm2_pos : 0 < m₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm2F).1).1
        have hd1 : p ^ q ∣ m₁ :=
          (hp.pow_dvd_iff_le_factorization hm1_pos.ne').mpr (Finset.mem_filter.mp hm1A).2
        have hd2 : p ^ q ∣ m₂ :=
          (hp.pow_dvd_iff_le_factorization hm2_pos.ne').mpr (Finset.mem_filter.mp hm2A).2
        dsimp at heq
        calc
          m₁ = (m₁ / p ^ q) * p ^ q := (Nat.div_mul_cancel hd1).symm
          _ = (m₂ / p ^ q) * p ^ q := by rw [heq]
          _ = m₂ := Nat.div_mul_cancel hd2
      have hmap : ∀ m ∈ (A : Set ℕ), m / p ^ q ∈ ((Finset.Icc 1 (N / p ^ q)) : Set ℕ) := by
        intro m hm
        have hmA := Finset.mem_coe.mp hm
        have hmF := (Finset.mem_filter.mp hmA).1
        have hm_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hmF).1
        have hm_pos : 0 < m := hm_icc.1
        have hd : p ^ q ∣ m :=
          (hp.pow_dvd_iff_le_factorization hm_pos.ne').mpr (Finset.mem_filter.mp hmA).2
        have hqp : 0 < m / p ^ q := Nat.div_pos (Nat.le_of_dvd hm_pos hd) (pow_pos hp_pos q)
        exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hqp, Nat.div_le_div_right hm_icc.2⟩)
      simpa using Finset.card_le_card_of_injOn (fun m => m / p ^ q) hmap hinj
    have hpq_ge : p * k ^ 2 ≤ p ^ q := by
      have hk2_le : k ^ 2 ≤ 2 ^ (q - 1) := by
        have := two_pow_ge_sq hq17
        nlinarith
      have h2p : 2 ^ (q - 1) ≤ p ^ (q - 1) := Nat.pow_le_pow_left hp.two_le (q - 1)
      have hpow_q : p ^ q = p * p ^ (q - 1) := by
        conv_lhs => rw [show q = (q - 1) + 1 by omega, pow_succ]
        ring
      calc
        p * k ^ 2 ≤ p * 2 ^ (q - 1) := Nat.mul_le_mul_left p hk2_le
        _ ≤ p * p ^ (q - 1) := Nat.mul_le_mul_left p h2p
        _ = p ^ q := hpow_q.symm
    calc
      A.card * (p * k ^ 2) ≤ (N / p ^ q) * p ^ q := Nat.mul_le_mul hApq hpq_ge
      _ ≤ N := Nat.div_mul_le_self N (p ^ q)
  have hB_bound : B.card * (p * k ^ 2) ≤ N := by
    let Br := fun r : ℕ => B.filter (fun m => m.factorization p = r)
    have hB_part : B = (Finset.Ico 1 q).biUnion Br := by
      ext m
      rw [Finset.mem_biUnion]
      constructor
      · intro hm
        have hmF := (Finset.mem_filter.mp hm).1
        have hlt := (Finset.mem_filter.mp hmF).2
        have hr_lt := (Finset.mem_filter.mp hm).2
        have hr_pos : 1 ≤ m.factorization p := by omega
        exact ⟨m.factorization p, Finset.mem_Ico.mpr ⟨hr_pos, hr_lt⟩,
          Finset.mem_filter.mpr ⟨hm, rfl⟩⟩
      · rintro ⟨_, _, hm⟩
        exact (Finset.mem_filter.mp hm).1
    have hB_disj : Set.PairwiseDisjoint ↑(Finset.Ico 1 q) Br := by
      intro r₁ _ r₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro m hm₁ hm₂
      exact hne ((Finset.mem_filter.mp hm₁).2.symm.trans (Finset.mem_filter.mp hm₂).2)
    have hB_card : B.card = ∑ r ∈ Finset.Ico 1 q, (Br r).card := by
      rw [hB_part, Finset.card_biUnion hB_disj]
    have hBr_bound : ∀ r ∈ Finset.Ico 1 q,
        (Br r).card * (p * 9 ^ k) ≤ 2 * (27 * 7 ^ 11) ^ q * 9 ^ (k % 12) * N := by
      intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
      have hrq : r < q := (Finset.mem_Ico.mp hr).2
      have hrs : r ≤ k - r := by omega
      set s := k - r
      set Q := N / p ^ k
      have hQ_pos : 1 ≤ Q := by
        have hpkN : p ^ k ≤ N := Nat.pow_log_le_self p (by omega)
        exact Nat.div_pos hpkN (pow_pos hp_pos k)
      let G := (Finset.range (p ^ s)).filter (fun y => digitCarries p s y < r)
      have hBr_le_G : (Br r).card ≤ (Q + 1) * G.card := by
        let f : ℕ → ℕ × ℕ := fun m => ((m / p ^ r) / p ^ s, (m / p ^ r) % p ^ s)
        have hinj : Set.InjOn f ((Br r) : Set ℕ) := by
          intro m₁ hm₁ m₂ hm₂ heq
          have hm1B := (Finset.mem_filter.mp (Finset.mem_coe.mp hm₁)).1
          have hm2B := (Finset.mem_filter.mp (Finset.mem_coe.mp hm₂)).1
          have hm1F := (Finset.mem_filter.mp hm1B).1
          have hm2F := (Finset.mem_filter.mp hm2B).1
          have hm1_pos : 0 < m₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm1F).1).1
          have hm2_pos : 0 < m₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm2F).1).1
          have hd1 : p ^ r ∣ m₁ :=
            (hp.pow_dvd_iff_le_factorization hm1_pos.ne').mpr
              (le_of_eq (Finset.mem_filter.mp (Finset.mem_coe.mp hm₁)).2.symm)
          have hd2 : p ^ r ∣ m₂ :=
            (hp.pow_dvd_iff_le_factorization hm2_pos.ne').mpr
              (le_of_eq (Finset.mem_filter.mp (Finset.mem_coe.mp hm₂)).2.symm)
          have hq_eq : m₁ / p ^ r = m₂ / p ^ r := by
            have h1 := Nat.div_add_mod (m₁ / p ^ r) (p ^ s)
            have h2 := Nat.div_add_mod (m₂ / p ^ r) (p ^ s)
            have hc1 : (m₁ / p ^ r) / p ^ s = (m₂ / p ^ r) / p ^ s := congrArg Prod.fst heq
            have hc2 : (m₁ / p ^ r) % p ^ s = (m₂ / p ^ r) % p ^ s := congrArg Prod.snd heq
            rw [← h1, ← h2, hc1, hc2]
          calc
            m₁ = (m₁ / p ^ r) * p ^ r := (Nat.div_mul_cancel hd1).symm
            _ = (m₂ / p ^ r) * p ^ r := by rw [hq_eq]
            _ = m₂ := Nat.div_mul_cancel hd2
        have hmap : ∀ m ∈ ((Br r) : Set ℕ),
            f m ∈ ((((Finset.range (Q + 1)) ×ˢ G : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) := by
          intro m hm
          have hmBr := Finset.mem_coe.mp hm
          have hr_eq : m.factorization p = r := (Finset.mem_filter.mp hmBr).2
          have hmB := (Finset.mem_filter.mp hmBr).1
          have hmF := (Finset.mem_filter.mp hmB).1
          have hm_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hmF).1
          have hm_pos : 0 < m := hm_icc.1
          have hm_le_N : m ≤ N := hm_icc.2
          have hcent_lt : m.centralBinom.factorization p < r := by
            simpa [hr_eq] using (Finset.mem_filter.mp hmF).2
          have hc_lt : (m / p ^ r) / p ^ s < Q + 1 := by
            have hdiv : (m / p ^ r) / p ^ s = m / p ^ k := by
              rw [Nat.div_div_eq_div_mul, ← pow_add, show r + s = k by omega]
            rw [hdiv]
            exact Nat.lt_succ_of_le (Nat.div_le_div_right hm_le_N)
          have hy_lt : (m / p ^ r) % p ^ s < p ^ s := Nat.mod_lt _ (pow_pos hp_pos s)
          have hy_carries : digitCarries p s ((m / p ^ r) % p ^ s) < r := by
            have hlog_lt : Nat.log p (m + m) < k + 2 := by
              by_contra! hle
              have hpow_le : p ^ (k + 2) ≤ m + m := Nat.pow_le_of_le_log (by omega) hle
              have hN_lt : N < p ^ (k + 1) := Nat.lt_pow_succ_log_self hp.one_lt N
              have h2N : m + m < p ^ (k + 2) := by
                calc
                  m + m ≤ 2 * N := by omega
                  _ < 2 * p ^ (k + 1) := by omega
                  _ ≤ p * p ^ (k + 1) := Nat.mul_le_mul_right _ hp.two_le
                  _ = p ^ (k + 2) := (pow_succ' p (k + 1)).symm
              omega
            have hkum : m.centralBinom.factorization p =
                ((Finset.Ico 1 (k + 2)).filter (fun j => p ^ j ≤ 2 * (m % p ^ j))).card := by
              rw [Nat.factorization_def _ hp, Nat.centralBinom_eq_two_mul_choose, two_mul,
                padicValNat_choose' hlog_lt]
              congr 1
              ext j
              simp [two_mul]
            have hinj_i : Set.InjOn (fun i => r + i + 1)
                (((Finset.range s).filter (fun i => p ≤ 2 * (((m / p ^ r) % p ^ s) / p ^ i % p))) :
                  Set ℕ) := by
              intro i₁ _ i₂ _ h
              dsimp at h
              omega
            have hmap_i : ∀ i ∈ (((Finset.range s).filter (fun i =>
                p ≤ 2 * (((m / p ^ r) % p ^ s) / p ^ i % p))) : Set ℕ),
                r + i + 1 ∈ (((Finset.Ico 1 (k + 2)).filter
                  (fun j => p ^ j ≤ 2 * (m % p ^ j))) : Set ℕ) := by
              intro i hi
              have hi' := Finset.mem_filter.mp (Finset.mem_coe.mp hi)
              have his : i < s := Finset.mem_range.mp hi'.1
              have hdig : ((m / p ^ r) % p ^ s) / p ^ i % p = (m / p ^ (r + i)) % p := by
                have hps_eq : p ^ s = p ^ (s - i) * p ^ i := by
                  rw [← pow_add, show s - i + i = s by omega]
                have hpi_pos : 0 < p ^ i := pow_pos hp_pos i
                have h1 : ((m / p ^ r) % p ^ s) / p ^ i = ((m / p ^ r) / p ^ i) % p ^ (s - i) := by
                  rw [hps_eq, mul_comm (p ^ (s - i)) (p ^ i), Nat.mod_mul_right_div_self]
                have h2 : (m / p ^ r) / p ^ i = m / p ^ (r + i) := by
                  rw [Nat.div_div_eq_div_mul, ← pow_add]
                have hp_dvd : p ∣ p ^ (s - i) := dvd_pow_self p (by omega)
                rw [h1, h2, Nat.mod_mod_of_dvd _ hp_dvd]
              have hcond : p ≤ 2 * ((m / p ^ (r + i)) % p) := by
                simpa [hdig] using hi'.2
              have hcarry := carry_at_digit hp hcond
              exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
                ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hcarry⟩)
            have hcard_le := Finset.card_le_card_of_injOn (fun i => r + i + 1) hmap_i hinj_i
            have hle_cent : digitCarries p s ((m / p ^ r) % p ^ s) ≤
                m.centralBinom.factorization p := by
              simpa [digitCarries, hkum] using hcard_le
            exact lt_of_le_of_lt hle_cent hcent_lt
          refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hc_lt,
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hy_lt, hy_carries⟩⟩)
        have hle := Finset.card_le_card_of_injOn f hmap hinj
        simpa [Finset.card_product] using hle
      have hG_bound := digitCarries_filter_card hp hrs
      have h9k : 9 ^ k = 9 ^ r * 9 ^ s := by
        rw [← pow_add, show r + s = k by omega]
      have h27 : 3 ^ r * 7 ^ s * 9 ^ r ≤ 27 ^ q * 7 ^ (11 * q + k % 12) := by
        have h9r : 3 ^ r * 9 ^ r = 27 ^ r := by
          rw [← mul_pow]
          norm_num
        have hr_pow : 27 ^ r * 7 ^ s ≤ 27 ^ q * 7 ^ (11 * q + k % 12) := by
          have h27_eq : 27 ^ q = 27 ^ r * 27 ^ (q - r) := by
            rw [← pow_add, show r + (q - r) = q by omega]
          have hs_eq : s = (q - r) + (11 * q + k % 12) := by omega
          have h7_le_27 : 7 ^ (q - r) ≤ 27 ^ (q - r) := Nat.pow_le_pow_left (by norm_num) _
          calc
            27 ^ r * 7 ^ s = 27 ^ r * (7 ^ (q - r) * 7 ^ (11 * q + k % 12)) := by
              rw [hs_eq, pow_add]
            _ ≤ 27 ^ r * (27 ^ (q - r) * 7 ^ (11 * q + k % 12)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h7_le_27)
            _ = 27 ^ q * 7 ^ (11 * q + k % 12) := by
              rw [← mul_assoc, ← h27_eq]
        calc
          3 ^ r * 7 ^ s * 9 ^ r = (3 ^ r * 9 ^ r) * 7 ^ s := by ring
          _ = 27 ^ r * 7 ^ s := by rw [h9r]
          _ ≤ 27 ^ q * 7 ^ (11 * q + k % 12) := hr_pow
      have h7_le_9 : 7 ^ (k % 12) ≤ 9 ^ (k % 12) := Nat.pow_le_pow_left (by norm_num) _
      have hQ_mul : (Q + 1) * (p * p ^ s) ≤ 2 * N := by
        have hQ2 : Q + 1 ≤ 2 * Q := by omega
        have hpr_ge : p ≤ p ^ r := Nat.le_self_pow (by omega) p
        have hps_le : p * p ^ s ≤ p ^ k := by
          have hpk : p ^ k = p ^ r * p ^ s := by
            rw [← pow_add, show r + s = k by omega]
          rw [hpk]
          exact Nat.mul_le_mul_right _ hpr_ge
        calc
          (Q + 1) * (p * p ^ s) ≤ (2 * Q) * p ^ k := Nat.mul_le_mul hQ2 hps_le
          _ = 2 * ((N / p ^ k) * p ^ k) := by ring
          _ ≤ 2 * N := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self N (p ^ k))
      calc
        (Br r).card * (p * 9 ^ k)
            ≤ ((Q + 1) * G.card) * (p * (9 ^ r * 9 ^ s)) := by
              rw [← h9k]
              exact Nat.mul_le_mul_right _ hBr_le_G
        _ = (Q + 1) * p * ((G.card * 9 ^ s) * 9 ^ r) := by ring
        _ ≤ (Q + 1) * p * ((3 ^ r * 7 ^ s * p ^ s) * 9 ^ r) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hG_bound)
        _ = (Q + 1) * (p * p ^ s) * (3 ^ r * 7 ^ s * 9 ^ r) := by ring
        _ ≤ (2 * N) * (27 ^ q * 7 ^ (11 * q + k % 12)) := Nat.mul_le_mul hQ_mul h27
        _ = 2 * (27 ^ q * (7 ^ (11 * q) * 7 ^ (k % 12))) * N := by
              rw [pow_add]; ring
        _ ≤ 2 * (27 ^ q * (7 ^ (11 * q) * 9 ^ (k % 12))) * N := by
              gcongr
        _ = 2 * (27 * 7 ^ 11) ^ q * 9 ^ (k % 12) * N := by
              rw [mul_pow, ← pow_mul]; ring
    have hsum_Br :
        B.card * (p * 9 ^ k) ≤ q * (2 * (27 * 7 ^ 11) ^ q * 9 ^ (k % 12) * N) := by
      rw [hB_card, Finset.sum_mul]
      calc
        ∑ r ∈ Finset.Ico 1 q, (Br r).card * (p * 9 ^ k)
            ≤ ∑ _ ∈ Finset.Ico 1 q, 2 * (27 * 7 ^ 11) ^ q * 9 ^ (k % 12) * N :=
          Finset.sum_le_sum hBr_bound
        _ = (Finset.Ico 1 q).card * (2 * (27 * 7 ^ 11) ^ q * 9 ^ (k % 12) * N) := by
          rw [Finset.sum_const, smul_eq_mul]
        _ ≤ q * (2 * (27 * 7 ^ 11) ^ q * 9 ^ (k % 12) * N) := by
          refine Nat.mul_le_mul_right _ ?_
          simp only [Nat.card_Ico]
          omega
    have h9k_eq : 9 ^ k = (9 ^ 12) ^ q * 9 ^ (k % 12) := by
      conv_lhs => rw [hk_rem, pow_add, pow_mul]
    have hdecay := tail_decay hq17
    have hB_9k : B.card * (p * k ^ 2) * 9 ^ k ≤ N * 9 ^ k := by
      calc
        B.card * (p * k ^ 2) * 9 ^ k
            = k ^ 2 * (B.card * (p * 9 ^ k)) := by ring
        _ ≤ k ^ 2 * (q * (2 * (27 * 7 ^ 11) ^ q * 9 ^ (k % 12) * N)) :=
            Nat.mul_le_mul_left _ hsum_Br
        _ ≤ (12 * q + 11) ^ 2 * (q * (2 * (27 * 7 ^ 11) ^ q * 9 ^ (k % 12) * N)) := by
            gcongr
        _ = (2 * q * (12 * q + 11) ^ 2 * (27 * 7 ^ 11) ^ q) * (9 ^ (k % 12) * N) := by ring
        _ ≤ (9 ^ 12) ^ q * (9 ^ (k % 12) * N) := Nat.mul_le_mul_right _ hdecay
        _ = N * 9 ^ k := by rw [h9k_eq]; ring
    exact Nat.le_of_mul_le_mul_right hB_9k (pow_pos (by norm_num : 0 < 9) k)
  refine (Nat.le_div_iff_mul_le hden_pos).mpr ?_
  calc
    F.card * (p * k ^ 2) = A.card * (p * k ^ 2) + B.card * (p * k ^ 2) := by
      rw [hF_split, add_mul]
    _ ≤ N + N := Nat.add_le_add hA_bound hB_bound
    _ ≤ 41616 * N := by omega
