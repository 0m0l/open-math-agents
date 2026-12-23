import OMAReductions.R_Erdos396_erdos_396_R10_H2_R2_H3_R1_H2_R2
import Mathlib.Tactic

/-! Proof of Erdos396.erdos_396.R10.H2.R2.H3.R1.H2.R2.H2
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

private lemma mul_seven_pow_le_nine_pow (M A : ℕ) :
    M * 7 ^ (4 * M + A) ≤ 9 ^ (4 * M + A) := by
  have h4 : (2 * 7 ^ 4) ^ M ≤ (9 ^ 4) ^ M :=
    Nat.pow_le_pow_left (by norm_num) M
  have h2M : M ≤ 2 ^ M := (Nat.lt_two_pow_self (n := M)).le
  have h1 : M * 7 ^ (4 * M) ≤ 9 ^ (4 * M) := by
    calc
      M * 7 ^ (4 * M) ≤ 2 ^ M * (7 ^ 4) ^ M := by
        rw [pow_mul]; exact Nat.mul_le_mul_right _ h2M
      _ = (2 * 7 ^ 4) ^ M := (mul_pow 2 (7 ^ 4) M).symm
      _ ≤ (9 ^ 4) ^ M := h4
      _ = 9 ^ (4 * M) := (pow_mul 9 4 M).symm
  have h79 : 7 ^ A ≤ 9 ^ A := Nat.pow_le_pow_left (by norm_num) A
  calc
    M * 7 ^ (4 * M + A) = (M * 7 ^ (4 * M)) * 7 ^ A := by rw [pow_add]; ring
    _ ≤ 9 ^ (4 * M) * 9 ^ A := Nat.mul_le_mul h1 h79
    _ = 9 ^ (4 * M + A) := (pow_add 9 (4 * M) A).symm

private lemma sum_Ioc_inv_sq_le {D : ℕ} (hD : 1 ≤ D) (K : ℕ) :
    ∑ q ∈ Finset.Ioc D K, ((1 : ℚ) / (q : ℚ) ^ 2) ≤
      (1 : ℚ) / (D : ℚ) - (1 : ℚ) / ((max D K : ℕ) : ℚ) := by
  induction K with
  | zero =>
    have hD0 : max D 0 = D := Nat.max_eq_left (Nat.zero_le D)
    rw [hD0]
    simp
  | succ K ih =>
    by_cases hKD : K + 1 ≤ D
    · have hempty : Finset.Ioc D (K + 1) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro q hq
        have := Finset.mem_Ioc.mp hq
        omega
      have hmax : max D (K + 1) = D := Nat.max_eq_left hKD
      simp [hempty, hmax]
    · have hDK : D ≤ K := by omega
      have hmaxK : max D K = K := Nat.max_eq_right hDK
      have hmaxK1 : max D (K + 1) = K + 1 := Nat.max_eq_right (by omega)
      have hK_pos : (0 : ℚ) < (K : ℚ) := by exact_mod_cast (by omega : 0 < K)
      have hK1_pos : (0 : ℚ) < ((K + 1 : ℕ) : ℚ) := by positivity
      have hins : Finset.Ioc D (K + 1) = insert (K + 1) (Finset.Ioc D K) := by
        ext q
        simp only [Finset.mem_Ioc, Finset.mem_insert]
        omega
      have hnot : K + 1 ∉ Finset.Ioc D K := by simp
      rw [hins, Finset.sum_insert hnot, hmaxK1]
      rw [hmaxK] at ih
      have hstep : (1 : ℚ) / ((K + 1 : ℕ) : ℚ) ^ 2 ≤
          (1 : ℚ) / (K : ℚ) - (1 : ℚ) / ((K + 1 : ℕ) : ℚ) := by
        push_cast
        rw [div_sub_div _ _ hK_pos.ne' (by positivity),
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R10_H2_R2_H3_R1_H2_R2.H2 := by
  classical
  intro k d
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨0, fun X _ => by simp⟩
  have hd : 1 ≤ d := Nat.pos_of_ne_zero hd0
  set D := 3 * d * (k + 1)
  have hD : 1 ≤ D := Nat.mul_pos (Nat.mul_pos (by norm_num) hd) (Nat.succ_pos k)
  set R := 6 * d * (k + 1) * (D + 1) + 2
  have hR2 : 2 ≤ R := by omega
  set M := 12 * (D + 1) * d * 3 ^ (R + 1)
  set s := 4 * M + R
  refine ⟨6 * d * D ^ (s + 1) + 1, fun X hX => ?_⟩
  have hDs_le_X : D ^ (s + 1) ≤ X := by
    have hmul : D ^ (s + 1) ≤ 6 * d * D ^ (s + 1) := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  let Bad := (Finset.range X).filter (fun n =>
    ∃ i ≤ k, ∃ p ≤ n, p.Prime ∧ 2 * k + 2 < p ∧
      2 ≤ (n - i).factorization p ∧
      ((Finset.Icc 2 (2 * n)).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card <
        (n - i).factorization p)
  change d * Bad.card ≤ X
  let S1 := (Finset.range X).filter (fun n =>
    ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ D < p ∧ i < n ∧ p ^ 2 ∣ n - i)
  let S2 := (Finset.range X).filter (fun n =>
    ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ p ≤ D ∧ i < n ∧ p ^ R ∣ n - i)
  let S3 := (Finset.range X).filter (fun n =>
    ∃ p : ℕ, p.Prime ∧ p ≤ D ∧
      ((Finset.Icc 2 (2 * n)).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card < R)
  have hBad_sub : Bad ⊆ S1 ∪ S2 ∪ S3 := by
    intro n hn
    have hnX : n ∈ Finset.range X := (Finset.mem_filter.mp hn).1
    obtain ⟨i, hik, p, _, hp, _, h2, hlt⟩ := (Finset.mem_filter.mp hn).2
    have hni0 : n - i ≠ 0 := by
      intro h0
      rw [h0] at h2
      simp at h2
    have hin : i < n := by omega
    have hpow_dvd : ∀ e : ℕ, e ≤ (n - i).factorization p → p ^ e ∣ n - i :=
      fun e he => (hp.pow_dvd_iff_le_factorization hni0).mpr he
    by_cases hDp : D < p
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hnX, i, hik, p, hp, hDp, hin, hpow_dvd 2 h2⟩))
    · have hpD : p ≤ D := Nat.le_of_not_lt hDp
      by_cases hR : R ≤ (n - i).factorization p
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hnX, i, hik, p, hp, hpD, hin, hpow_dvd R hR⟩))
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnX, p, hp, hpD, ?_⟩)
        omega
  have hdiv_card : ∀ (i q : ℕ), 1 ≤ q →
      ((Finset.range X).filter (fun n => i < n ∧ q ∣ n - i)).card ≤ X / q := by
    intro i q hq
    let E := (Finset.range X).filter (fun n => i < n ∧ q ∣ n - i)
    have hinj : Set.InjOn (fun n => (n - i) / q) (E : Set ℕ) := by
      intro n₁ hn₁ n₂ hn₂ heq
      have hE1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hn₁)).2
      have hE2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hn₂)).2
      have hm1 : (n₁ - i) / q * q = n₁ - i := Nat.div_mul_cancel hE1.2
      have hm2 : (n₂ - i) / q * q = n₂ - i := Nat.div_mul_cancel hE2.2
      dsimp at heq
      have heq' : n₁ - i = n₂ - i := by rw [← hm1, ← hm2, heq]
      omega
    have hmap : ∀ n ∈ (E : Set ℕ), (n - i) / q ∈ ((Finset.Icc 1 (X / q)) : Set ℕ) := by
      intro n hn
      have hnE := Finset.mem_filter.mp (Finset.mem_coe.mp hn)
      have hnX : n < X := Finset.mem_range.mp hnE.1
      have hin : i < n := hnE.2.1
      have hdvd : q ∣ n - i := hnE.2.2
      have hpos : 0 < (n - i) / q := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hq
      have hle : (n - i) / q ≤ X / q := Nat.div_le_div_right (by omega)
      exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hpos, hle⟩)
    simpa [E] using Finset.card_le_card_of_injOn (fun n => (n - i) / q) hmap hinj
  have hS1_bound : 3 * d * S1.card ≤ X := by
    have hS1_sub : S1 ⊆ (Finset.range (k + 1)).biUnion fun i =>
        (Finset.Ioc D X).biUnion fun q =>
          (Finset.range X).filter (fun n => i < n ∧ q ^ 2 ∣ n - i) := by
      intro n hn
      have hnX : n < X := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
      obtain ⟨i, hik, p, _, hDp, hin, hp2⟩ := (Finset.mem_filter.mp hn).2
      have hp_le : p ≤ X := by
        have h1 : p ≤ p ^ 2 := Nat.le_self_pow (by norm_num) p
        have h2 : p ^ 2 ≤ n - i := Nat.le_of_dvd (by omega) hp2
        omega
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega),
        Finset.mem_biUnion.mpr ⟨p, Finset.mem_Ioc.mpr ⟨hDp, hp_le⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hnX, hin, hp2⟩⟩⟩
    have hS1_Q : (S1.card : ℚ) ≤ ((k + 1 : ℕ) : ℚ) * ((X : ℚ) / (D : ℚ)) := by
      have hcardN : S1.card ≤ ∑ _ ∈ Finset.range (k + 1), ∑ q ∈ Finset.Ioc D X, X / q ^ 2 := by
        calc
          S1.card ≤ ((Finset.range (k + 1)).biUnion fun i =>
              (Finset.Ioc D X).biUnion fun q =>
                (Finset.range X).filter (fun n => i < n ∧ q ^ 2 ∣ n - i)).card :=
              Finset.card_le_card hS1_sub
          _ ≤ ∑ i ∈ Finset.range (k + 1), ((Finset.Ioc D X).biUnion fun q =>
              (Finset.range X).filter (fun n => i < n ∧ q ^ 2 ∣ n - i)).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ i ∈ Finset.range (k + 1), ∑ q ∈ Finset.Ioc D X,
              ((Finset.range X).filter (fun n => i < n ∧ q ^ 2 ∣ n - i)).card :=
              Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
          _ ≤ ∑ _ ∈ Finset.range (k + 1), ∑ q ∈ Finset.Ioc D X, X / q ^ 2 := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun q hq => ?_
              have hq_pos : 0 < q := Nat.lt_trans hD (Finset.mem_Ioc.mp hq).1
              exact hdiv_card i (q ^ 2) (pow_pos hq_pos 2)
      have hcard_Q : (S1.card : ℚ) ≤
          ∑ _ ∈ Finset.range (k + 1), ∑ q ∈ Finset.Ioc D X, ((X : ℚ) / (q : ℚ) ^ 2) := by
        have h1 : (S1.card : ℚ) ≤
            ((∑ _ ∈ Finset.range (k + 1), ∑ q ∈ Finset.Ioc D X, X / q ^ 2 : ℕ) : ℚ) := by
          exact_mod_cast hcardN
        refine h1.trans ?_
        rw [Nat.cast_sum]
        refine Finset.sum_le_sum fun _ _ => ?_
        rw [Nat.cast_sum]
        refine Finset.sum_le_sum fun q hq => ?_
        have hq0 : (0 : ℚ) < (q : ℚ) ^ 2 := by
          have : 0 < q := Nat.lt_trans hD (Finset.mem_Ioc.mp hq).1
          positivity
        rw [le_div_iff₀ hq0]
        exact_mod_cast Nat.div_mul_le_self X (q ^ 2)
      have hsum_q : ∑ q ∈ Finset.Ioc D X, ((X : ℚ) / (q : ℚ) ^ 2) ≤ (X : ℚ) / (D : ℚ) := by
        calc
          ∑ q ∈ Finset.Ioc D X, ((X : ℚ) / (q : ℚ) ^ 2)
              = (X : ℚ) * ∑ q ∈ Finset.Ioc D X, ((1 : ℚ) / (q : ℚ) ^ 2) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ (X : ℚ) * ((1 : ℚ) / (D : ℚ) - (1 : ℚ) / ((max D X : ℕ) : ℚ)) :=
              mul_le_mul_of_nonneg_left (sum_Ioc_inv_sq_le hD X) (by positivity)
          _ ≤ (X : ℚ) * ((1 : ℚ) / (D : ℚ)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hnonneg : (0 : ℚ) ≤ (1 : ℚ) / ((max D X : ℕ) : ℚ) := by positivity
              linarith
          _ = (X : ℚ) / (D : ℚ) := by ring
      calc
        (S1.card : ℚ) ≤ ∑ _ ∈ Finset.range (k + 1), ∑ q ∈ Finset.Ioc D X, ((X : ℚ) / (q : ℚ) ^ 2) :=
            hcard_Q
        _ ≤ ∑ _ ∈ Finset.range (k + 1), ((X : ℚ) / (D : ℚ)) := Finset.sum_le_sum fun _ _ => hsum_q
        _ = ((k + 1 : ℕ) : ℚ) * ((X : ℚ) / (D : ℚ)) := by simp [Finset.sum_const]
    have hQ : ((3 * d * S1.card : ℕ) : ℚ) ≤ (X : ℚ) := by
      have hD_pos : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hD
      calc
        ((3 * d * S1.card : ℕ) : ℚ) = 3 * (d : ℚ) * (S1.card : ℚ) := by push_cast; ring
        _ ≤ 3 * (d : ℚ) * (((k + 1 : ℕ) : ℚ) * ((X : ℚ) / (D : ℚ))) :=
            mul_le_mul_of_nonneg_left hS1_Q (by positivity)
        _ = (3 * (d : ℚ) * ((k + 1 : ℕ) : ℚ) / (D : ℚ)) * (X : ℚ) := by ring
        _ = 1 * (X : ℚ) := by
            congr 1
            have hDeq : (D : ℚ) = 3 * (d : ℚ) * ((k + 1 : ℕ) : ℚ) := by push_cast [D]; ring
            rw [hDeq, div_self (by positivity)]
        _ = (X : ℚ) := one_mul _
    exact_mod_cast hQ
  have hS2_bound : 3 * d * S2.card ≤ X := by
    have hS2_sub : S2 ⊆ (Finset.range (k + 1)).biUnion fun i =>
        ((Finset.range (D + 1)).filter Nat.Prime).biUnion fun p =>
          (Finset.range X).filter (fun n => i < n ∧ p ^ R ∣ n - i) := by
      intro n hn
      have hnX : n < X := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
      obtain ⟨i, hik, p, hp, hpD, hin, hpR⟩ := (Finset.mem_filter.mp hn).2
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega),
        Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hnX, hin, hpR⟩⟩⟩
    have hR_pow : ∀ p : ℕ, p.Prime → 6 * d * (k + 1) * (D + 1) ≤ p ^ R := by
      intro p hp
      have h1 : 6 * d * (k + 1) * (D + 1) ≤ R := by omega
      have h2 : R ≤ 2 ^ R := (Nat.lt_two_pow_self (n := R)).le
      exact h1.trans (h2.trans (Nat.pow_le_pow_left hp.two_le R))
    have hterm : ∀ i ∈ Finset.range (k + 1), ∀ p ∈ (Finset.range (D + 1)).filter Nat.Prime,
        ((Finset.range X).filter (fun n => i < n ∧ p ^ R ∣ n - i)).card *
          (6 * d * (k + 1) * (D + 1)) ≤ X := by
      intro i _ p hpMem
      have hp : p.Prime := (Finset.mem_filter.mp hpMem).2
      have h1 := hdiv_card i (p ^ R) (pow_pos hp.pos R)
      have h2 := hR_pow p hp
      calc
        ((Finset.range X).filter (fun n => i < n ∧ p ^ R ∣ n - i)).card *
            (6 * d * (k + 1) * (D + 1))
            ≤ (X / p ^ R) * p ^ R := Nat.mul_le_mul h1 h2
        _ ≤ X := Nat.div_mul_le_self X (p ^ R)
    have hS2_mul : S2.card * (6 * d * (k + 1) * (D + 1)) ≤ (k + 1) * (D + 1) * X := by
      calc
        S2.card * (6 * d * (k + 1) * (D + 1))
            ≤ ((Finset.range (k + 1)).biUnion fun i =>
                ((Finset.range (D + 1)).filter Nat.Prime).biUnion fun p =>
                  (Finset.range X).filter (fun n => i < n ∧ p ^ R ∣ n - i)).card *
                (6 * d * (k + 1) * (D + 1)) := Nat.mul_le_mul_right _ (Finset.card_le_card hS2_sub)
        _ ≤ (∑ i ∈ Finset.range (k + 1),
              ∑ p ∈ (Finset.range (D + 1)).filter Nat.Prime,
                ((Finset.range X).filter (fun n => i < n ∧ p ^ R ∣ n - i)).card) *
              (6 * d * (k + 1) * (D + 1)) := by
              refine Nat.mul_le_mul_right _ ?_
              refine Finset.card_biUnion_le.trans ?_
              exact Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
        _ = ∑ i ∈ Finset.range (k + 1),
              ∑ p ∈ (Finset.range (D + 1)).filter Nat.Prime,
                ((Finset.range X).filter (fun n => i < n ∧ p ^ R ∣ n - i)).card *
                  (6 * d * (k + 1) * (D + 1)) := by simp [Finset.sum_mul]
        _ ≤ ∑ _ ∈ Finset.range (k + 1),
              ∑ _ ∈ (Finset.range (D + 1)).filter Nat.Prime, X :=
              Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun p hp => hterm i hi p hp
        _ ≤ (k + 1) * (D + 1) * X := by
              simp only [Finset.sum_const, smul_eq_mul, Finset.card_range]
              have hP : ((Finset.range (D + 1)).filter Nat.Prime).card ≤ D + 1 :=
                (Finset.card_filter_le _ _).trans (by simp)
              calc
                (k + 1) * (((Finset.range (D + 1)).filter Nat.Prime).card * X)
                    ≤ (k + 1) * ((D + 1) * X) :=
                      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hP)
                _ = (k + 1) * (D + 1) * X := by ring
    have h6 : (3 * d * S2.card) * (2 * (k + 1) * (D + 1)) ≤ X * (2 * (k + 1) * (D + 1)) := by
      calc
        (3 * d * S2.card) * (2 * (k + 1) * (D + 1)) = S2.card * (6 * d * (k + 1) * (D + 1)) := by ring
        _ ≤ (k + 1) * (D + 1) * X := hS2_mul
        _ ≤ 2 * ((k + 1) * (D + 1) * X) := Nat.le_mul_of_pos_left _ (by norm_num)
        _ = X * (2 * (k + 1) * (D + 1)) := by ring
    exact Nat.le_of_mul_le_mul_right h6 (by positivity)
  have hS3_bound : 3 * d * S3.card ≤ X := by
    let S3Lo := S3.filter (fun n => n < D ^ (s + 1))
    let S3Hi := S3.filter (fun n => D ^ (s + 1) ≤ n)
    have hS3_split : S3.card = S3Lo.card + S3Hi.card := by
      have h := (S3.card_filter_add_card_filter_not (fun n => n < D ^ (s + 1))).symm
      have hHi : S3.filter (fun n => ¬ n < D ^ (s + 1)) = S3Hi := by ext n; simp [S3Hi]
      rwa [hHi] at h
    have hLo : 6 * d * S3Lo.card ≤ X := by
      have hsub : S3Lo ⊆ Finset.range (D ^ (s + 1)) := fun n hn =>
        Finset.mem_range.mpr (Finset.mem_filter.mp hn).2
      have hle : S3Lo.card ≤ D ^ (s + 1) := (Finset.card_le_card hsub).trans (by simp)
      calc
        6 * d * S3Lo.card ≤ 6 * d * D ^ (s + 1) := Nat.mul_le_mul_left _ hle
        _ ≤ X := by omega
    let Ep := fun p : ℕ =>
      (Finset.Ico (D ^ (s + 1)) X).filter (fun n => digitCarries p (s + 1) (n % p ^ (s + 1)) < R + 1)
    have hS3Hi_sub : S3Hi ⊆ ((Finset.range (D + 1)).filter Nat.Prime).biUnion Ep := by
      intro n hn
      have hnS3 := (Finset.mem_filter.mp hn).1
      have hnDs : D ^ (s + 1) ≤ n := (Finset.mem_filter.mp hn).2
      have hnX : n < X := Finset.mem_range.mp (Finset.mem_filter.mp hnS3).1
      obtain ⟨p, hp, hpD, hcarries⟩ := (Finset.mem_filter.mp hnS3).2
      have hps_le : p ^ (s + 1) ≤ n :=
        (Nat.pow_le_pow_left hpD (s + 1)).trans hnDs
      have hs1_le_n : s + 1 ≤ n :=
        (Nat.lt_two_pow_self (n := s + 1)).le.trans
          ((Nat.pow_le_pow_left hp.two_le (s + 1)).trans hps_le)
      have hinj : Set.InjOn (fun i => i + 1)
          (((Finset.Ico 1 (s + 1)).filter
            (fun i => p ≤ 2 * ((n % p ^ (s + 1)) / p ^ i % p))) : Set ℕ) := by
        intro i₁ _ i₂ _ h; dsimp at h; omega
      have hmap : ∀ i ∈ (((Finset.Ico 1 (s + 1)).filter
          (fun i => p ≤ 2 * ((n % p ^ (s + 1)) / p ^ i % p))) : Set ℕ),
          i + 1 ∈ (((Finset.Icc 2 (2 * n)).filter
            (fun j => p ^ j ≤ 2 * (n % p ^ j))) : Set ℕ) := by
        intro i hi
        have hi' := Finset.mem_filter.mp (Finset.mem_coe.mp hi)
        have hi_ico := Finset.mem_Ico.mp hi'.1
        have his : i < s + 1 := hi_ico.2
        have hdig : (n % p ^ (s + 1)) / p ^ i % p = n / p ^ i % p := by
          have hps_eq : p ^ (s + 1) = p ^ (s + 1 - i) * p ^ i := by
            rw [← pow_add, show s + 1 - i + i = s + 1 by omega]
          have h1 : (n % p ^ (s + 1)) / p ^ i = (n / p ^ i) % p ^ (s + 1 - i) := by
            rw [hps_eq, mul_comm (p ^ (s + 1 - i)) (p ^ i), Nat.mod_mul_right_div_self]
          have hp_dvd : p ∣ p ^ (s + 1 - i) := dvd_pow_self p (by omega)
          rw [h1, Nat.mod_mod_of_dvd _ hp_dvd]
        have hcond : p ≤ 2 * (n / p ^ i % p) := by simpa [hdig] using hi'.2
        have hcarry := carry_at_digit hp hcond
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hcarry⟩)
      have hIco_le : ((Finset.Ico 1 (s + 1)).filter
          (fun i => p ≤ 2 * ((n % p ^ (s + 1)) / p ^ i % p))).card < R :=
        lt_of_le_of_lt (Finset.card_le_card_of_injOn (fun i => i + 1) hmap hinj) hcarries
      have hdc_lt : digitCarries p (s + 1) (n % p ^ (s + 1)) < R + 1 := by
        unfold digitCarries
        have hsplit_r : Finset.range (s + 1) = insert 0 (Finset.Ico 1 (s + 1)) := by
          ext i
          simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
          omega
        have hcard_le : ((Finset.range (s + 1)).filter
            (fun i => p ≤ 2 * ((n % p ^ (s + 1)) / p ^ i % p))).card ≤
            1 + ((Finset.Ico 1 (s + 1)).filter
              (fun i => p ≤ 2 * ((n % p ^ (s + 1)) / p ^ i % p))).card := by
          rw [hsplit_r, Finset.filter_insert]
          split_ifs
          · exact (Finset.card_insert_le _ _).trans (by omega)
          · omega
        omega
      exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hnDs, hnX⟩, hdc_lt⟩⟩
    have hEp_bound : ∀ p ∈ (Finset.range (D + 1)).filter Nat.Prime,
        (Ep p).card * 9 ^ (s + 1) ≤ 2 * X * 3 ^ (R + 1) * 7 ^ (s + 1) := by
      intro p hpMem
      have hp : p.Prime := (Finset.mem_filter.mp hpMem).2
      have hpD : p ≤ D := by
        have := Finset.mem_range.mp (Finset.mem_filter.mp hpMem).1
        omega
      have hps_pos : 0 < p ^ (s + 1) := pow_pos hp.pos (s + 1)
      let G := (Finset.range (p ^ (s + 1))).filter
        (fun y => digitCarries p (s + 1) y < R + 1)
      let f : ℕ → ℕ × ℕ := fun n => (n / p ^ (s + 1), n % p ^ (s + 1))
      have hinj : Set.InjOn f ((Ep p) : Set ℕ) := by
        intro n₁ _ n₂ _ heq
        have hc1 : n₁ / p ^ (s + 1) = n₂ / p ^ (s + 1) := congrArg Prod.fst heq
        have hc2 : n₁ % p ^ (s + 1) = n₂ % p ^ (s + 1) := congrArg Prod.snd heq
        have hm1 := Nat.div_add_mod n₁ (p ^ (s + 1))
        have hm2 := Nat.div_add_mod n₂ (p ^ (s + 1))
        rw [← hm1, ← hm2, hc1, hc2]
      have hmap : ∀ n ∈ ((Ep p) : Set ℕ),
          f n ∈ (((Finset.range (X / p ^ (s + 1) + 1)) ×ˢ G : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
        intro n hn
        have hnEp := Finset.mem_coe.mp hn
        have hn_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hnEp).1
        have hlt_R := (Finset.mem_filter.mp hnEp).2
        have hc_lt : n / p ^ (s + 1) < X / p ^ (s + 1) + 1 :=
          Nat.lt_succ_of_le (Nat.div_le_div_right hn_ico.2.le)
        have hy_lt : n % p ^ (s + 1) < p ^ (s + 1) := Nat.mod_lt _ hps_pos
        exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hc_lt,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hy_lt, hlt_R⟩⟩)
      have hcard_le : (Ep p).card ≤ (X / p ^ (s + 1) + 1) * G.card := by
        simpa [Finset.card_product] using Finset.card_le_card_of_injOn f hmap hinj
      have hG_bound := digitCarries_filter_card hp (by omega : R + 1 ≤ s + 1)
      have hps_le_X : p ^ (s + 1) ≤ X := (Nat.pow_le_pow_left hpD (s + 1)).trans hDs_le_X
      have hX_mul : (X / p ^ (s + 1) + 1) * p ^ (s + 1) ≤ 2 * X := by
        calc
          (X / p ^ (s + 1) + 1) * p ^ (s + 1) = (X / p ^ (s + 1)) * p ^ (s + 1) + p ^ (s + 1) := by
            ring
          _ ≤ X + p ^ (s + 1) := Nat.add_le_add_right (Nat.div_mul_le_self X (p ^ (s + 1))) _
          _ ≤ 2 * X := by omega
      calc
        (Ep p).card * 9 ^ (s + 1) ≤ ((X / p ^ (s + 1) + 1) * G.card) * 9 ^ (s + 1) :=
          Nat.mul_le_mul_right _ hcard_le
        _ = (X / p ^ (s + 1) + 1) * (G.card * 9 ^ (s + 1)) := by ring
        _ ≤ (X / p ^ (s + 1) + 1) * (3 ^ (R + 1) * 7 ^ (s + 1) * p ^ (s + 1)) :=
          Nat.mul_le_mul_left _ hG_bound
        _ = ((X / p ^ (s + 1) + 1) * p ^ (s + 1)) * 3 ^ (R + 1) * 7 ^ (s + 1) := by ring
        _ ≤ (2 * X) * 3 ^ (R + 1) * 7 ^ (s + 1) := by gcongr
        _ = 2 * X * 3 ^ (R + 1) * 7 ^ (s + 1) := by ring
    have hHi : 6 * d * S3Hi.card ≤ X := by
      have h9 : (6 * d * S3Hi.card) * 9 ^ (s + 1) ≤ X * 9 ^ (s + 1) := by
        calc
          (6 * d * S3Hi.card) * 9 ^ (s + 1) = 6 * d * (S3Hi.card * 9 ^ (s + 1)) := by ring
          _ ≤ 6 * d * ((((Finset.range (D + 1)).filter Nat.Prime).biUnion Ep).card * 9 ^ (s + 1)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Finset.card_le_card hS3Hi_sub))
          _ ≤ 6 * d * ((∑ p ∈ (Finset.range (D + 1)).filter Nat.Prime, (Ep p).card) * 9 ^ (s + 1)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ Finset.card_biUnion_le)
          _ = 6 * d * ∑ p ∈ (Finset.range (D + 1)).filter Nat.Prime, (Ep p).card * 9 ^ (s + 1) := by
              simp [Finset.sum_mul]
          _ ≤ 6 * d * ∑ _ ∈ (Finset.range (D + 1)).filter Nat.Prime,
                (2 * X * 3 ^ (R + 1) * 7 ^ (s + 1)) :=
              Nat.mul_le_mul_left _ (Finset.sum_le_sum fun p hp => hEp_bound p hp)
          _ ≤ 6 * d * ((D + 1) * (2 * X * 3 ^ (R + 1) * 7 ^ (s + 1))) := by
              simp only [Finset.sum_const, smul_eq_mul]
              have hP : ((Finset.range (D + 1)).filter Nat.Prime).card ≤ D + 1 :=
                (Finset.card_filter_le _ _).trans (by simp)
              exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hP)
          _ = (M * 7 ^ (4 * M + (R + 1))) * X := by dsimp only [M, s]; ring
          _ ≤ 9 ^ (4 * M + (R + 1)) * X :=
              Nat.mul_le_mul_right X (mul_seven_pow_le_nine_pow M (R + 1))
          _ = X * 9 ^ (s + 1) := by dsimp only [s]; rw [mul_comm, show 4 * M + (R + 1) = 4 * M + R + 1 by omega]
      exact Nat.le_of_mul_le_mul_right h9 (pow_pos (by norm_num : 0 < 9) (s + 1))
    have h6S3 : 6 * d * S3.card ≤ 2 * X := by
      calc
        6 * d * S3.card = 6 * d * S3Lo.card + 6 * d * S3Hi.card := by
          rw [hS3_split, mul_add]
        _ ≤ X + X := Nat.add_le_add hLo hHi
        _ = 2 * X := by ring
    have h2S3 : 2 * (3 * d * S3.card) ≤ 2 * X := by
      calc
        2 * (3 * d * S3.card) = 6 * d * S3.card := by ring
        _ ≤ 2 * X := h6S3
    exact Nat.le_of_mul_le_mul_left h2S3 (by norm_num)
  have hBad_card : Bad.card ≤ S1.card + S2.card + S3.card := by
    refine (Finset.card_le_card hBad_sub).trans ?_
    exact (Finset.card_union_le (S1 ∪ S2) S3).trans (Nat.add_le_add_right (Finset.card_union_le S1 S2) _)
  have h3d : 3 * (d * Bad.card) ≤ 3 * X := by
    calc
      3 * (d * Bad.card) = 3 * d * Bad.card := by ring
      _ ≤ 3 * d * (S1.card + S2.card + S3.card) :=
        Nat.mul_le_mul_left _ hBad_card
      _ = 3 * d * S1.card + 3 * d * S2.card + 3 * d * S3.card := by ring
      _ ≤ X + X + X := Nat.add_le_add (Nat.add_le_add hS1_bound hS2_bound) hS3_bound
      _ = 3 * X := by ring
  exact Nat.le_of_mul_le_mul_left h3d (by norm_num)
