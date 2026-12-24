import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
# Cofactors in `3 || b` with `6 ≤ ω(m)`: prime upper bounds for `ω = 6, 7`, Euler exclusions, and `p1 = 29` gap

Reduction of `OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3`:
For odd `m` with `6 ≤ m.primeFactors.card`, all prime factors `≥ 29`, `841` if `29 ∣ m`, and `26 * (σ(m^2) - m^2) = m^2 - 1`:
1. Proves the universal Euler obstruction `¬ q ∣ σ(m^2)` for any prime `q > 3` with
   `(3 : ZMod q) ^ ((q - 1) / 2) ≠ 1`.
2. Proves universally (for all `6 ≤ ω(m)`) that `29 ∣ m → ∀ q, q.Prime → q ∣ m → q = 29 ∨ 379 ≤ q`.
3. Forces finite smallest-prime bounds:
   - for `ω(m) = 6`, `∃ p, p.Prime ∧ p ∣ m ∧ p ≤ 139`
     (`26 * (149 * 151 * 157 * 163 * 167 * 173) < 27 * (148 * 150 * 156 * 162 * 166 * 172)`),
     and `29 ∣ m → ∃ q, q.Prime ∧ q ∣ m ∧ q ≠ 29 ∧ q ≤ 1873`,
   - for `ω(m) = 7`, `∃ p, p.Prime ∧ p ∣ m ∧ p ≤ 167`
     (`26 * (173 * 179 * 181 * 191 * 193 * 197 * 199) < 27 * (172 * 178 * 180 * 190 * 192 * 196 * 198)`).
4. Splits into `H1` (`ω(m) = 6`), `H2` (`ω(m) = 7`), and `H3` (`8 ≤ ω(m)`).
-/

namespace OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1

open ArithmeticFunction

private lemma self_le_sigma_one {n : ℕ} (hn : n ≠ 0) : n ≤ sigma 1 n := by
  rw [ArithmeticFunction.sigma_apply]
  simp only [pow_one]
  exact Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_rfl, hn⟩)

private lemma prime_pow_sigma_lt {p e : ℕ} (hp : p.Prime) (_he : 1 ≤ e) :
    (p - 1) * sigma 1 (p ^ (2 * e)) < p * p ^ (2 * e) := by
  rw [sigma_one_apply_prime_pow hp]
  have hge : 1 ≤ p := hp.one_le
  have hsum : (p - 1) * ∑ i ∈ Finset.range (2 * e + 1), p ^ i = p ^ (2 * e + 1) - 1 := by
    have hmul : (p - 1) * ∑ i ∈ Finset.range (2 * e + 1), p ^ i + 1 = p ^ (2 * e + 1) := by
      induction (2 * e + 1) with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, mul_add, add_assoc, add_comm ((p - 1) * p ^ k) 1, ← add_assoc, ih]
        have hk1 : 1 ≤ p ^ k := Nat.one_le_pow k p hge
        have hk2 : 1 ≤ p ^ (k + 1) := Nat.one_le_pow (k + 1) p hge
        zify [hge, hk1, hk2]
        rw [pow_succ]
        ring
    omega
  rw [hsum, pow_succ']
  have hpos : 0 < p * p ^ (2 * e) := Nat.mul_pos hp.pos (pow_pos hp.pos _)
  omega

private lemma prod_primeFactors_sigma_lt : ∀ n : ℕ, 1 < n →
    (∏ p ∈ n.primeFactors, (p - 1)) * sigma 1 (n ^ 2) <
      (∏ p ∈ n.primeFactors, p) * n ^ 2
  | n, hn => by
    let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime hn.ne'
    have hpd : p ∣ n := Nat.minFac_dvd n
    have hn0 : n ≠ 0 := by omega
    let a := n.factorization p
    have ha1 : 1 ≤ a := (hp.dvd_iff_one_le_factorization hn0).mp hpd
    let m := n / p ^ a
    have hn_eq : n = p ^ a * m := (Nat.mul_div_cancel' (Nat.ordProj_dvd n p)).symm
    have hpnd_m : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hn0
    have hm0 : m ≠ 0 := fun hm0 => by rw [hm0, mul_zero] at hn_eq; exact hn0 hn_eq
    have _hm_lt : m < n := by
      dsimp [m]
      exact Nat.div_lt_self (Nat.pos_of_ne_zero hn0) (lt_of_lt_of_le hp.one_lt (Nat.le_self_pow (by omega) p))
    by_cases hm1 : m = 1
    · have hnp : n = p ^ a := by rw [hn_eq, hm1, mul_one]
      have hpf : n.primeFactors = {p} := by
        rw [hnp]; exact Nat.primeFactors_prime_pow (by omega) hp
      rw [hpf, Finset.prod_singleton, Finset.prod_singleton, hnp, ← pow_mul, mul_comm a 2]
      exact prime_pow_sigma_lt hp ha1
    · have hm_gt1 : 1 < m := Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hm0, hm1⟩
      have ih := prod_primeFactors_sigma_lt m hm_gt1
      have hcop_sq : Nat.Coprime (p ^ (2 * a)) (m ^ 2) := by
        convert (Nat.Coprime.pow_left a (hp.coprime_iff_not_dvd.mpr hpnd_m)).pow 2 2 using 1
        ring
      have hp_not_m : p ∉ m.primeFactors := fun hmem => hpnd_m (Nat.dvd_of_mem_primeFactors hmem)
      have hpf : n.primeFactors = insert p m.primeFactors := by
        rw [hn_eq, Nat.primeFactors_mul (pow_ne_zero a hp.ne_zero) hm0,
          Nat.primeFactors_prime_pow (by omega) hp]
        ext q; simp
      have hnsq : n ^ 2 = p ^ (2 * a) * m ^ 2 := by rw [hn_eq]; ring
      have h2_pos : 0 < (∏ q ∈ m.primeFactors, (q - 1)) * sigma 1 (m ^ 2) := by
        refine Nat.mul_pos ?_ (lt_of_lt_of_le (pow_pos (Nat.pos_of_ne_zero hm0) 2)
          (self_le_sigma_one (pow_ne_zero 2 hm0)))
        exact Finset.prod_pos fun q hq => Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hq).one_lt
      have hmul := Nat.mul_lt_mul_of_pos_right (prime_pow_sigma_lt hp ha1) h2_pos
      have hmul2 := Nat.mul_lt_mul_of_pos_left ih (Nat.mul_pos hp.pos (pow_pos hp.pos (2 * a)))
      rw [hpf, Finset.prod_insert hp_not_m, Finset.prod_insert hp_not_m, hnsq,
        isMultiplicative_sigma.map_mul_of_coprime hcop_sq]
      calc ((p - 1) * ∏ q ∈ m.primeFactors, (q - 1)) * (sigma 1 (p ^ (2 * a)) * sigma 1 (m ^ 2))
          = ((p - 1) * sigma 1 (p ^ (2 * a))) * ((∏ q ∈ m.primeFactors, (q - 1)) * sigma 1 (m ^ 2)) := by
            ring
        _ < (p * p ^ (2 * a)) * ((∏ q ∈ m.primeFactors, (q - 1)) * sigma 1 (m ^ 2)) := hmul
        _ < (p * p ^ (2 * a)) * ((∏ q ∈ m.primeFactors, q) * m ^ 2) := hmul2
        _ = (p * ∏ q ∈ m.primeFactors, q) * (p ^ (2 * a) * m ^ 2) := by ring

private lemma not_dvd_sigma_euler27 {m : ℕ} (q : ℕ) (hq : q.Prime) (_hq3 : 3 < q)
    (hm0 : m ≠ 0) (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hbad : (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1) : ¬ q ∣ sigma 1 (m ^ 2) := by
  intro ⟨k, hk⟩
  have : Fact q.Prime := ⟨hq⟩
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  have hm1 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm_pos
  have hsig_ge : m ^ 2 ≤ sigma 1 (m ^ 2) := self_le_sigma_one (pow_ne_zero 2 hm0)
  have h27m : 1 ≤ 27 * m ^ 2 := Nat.mul_pos (by norm_num) hm1
  have h27 : 27 * m ^ 2 = 1 + q * (26 * k) := by
    rw [hk] at heq hsig_ge
    zify [hm1, hsig_ge, h27m] at heq ⊢
    linarith only [heq]
  have hz' : 3 * (3 * (m : ZMod q)) ^ 2 = 1 := by
    have hz := congrArg (Nat.cast : ℕ → ZMod q) h27
    push_cast at hz
    simp only [ZMod.natCast_self, zero_mul, add_zero] at hz
    linear_combination hz
  have hne : (3 * (m : ZMod q)) ≠ 0 := by
    intro h0
    rw [h0] at hz'
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hz'
    exact zero_ne_one hz'
  have hflt : (3 * (m : ZMod q)) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hne
  have hodd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
  have hpow2 : 2 * ((q - 1) / 2) = q - 1 := by omega
  have hpow := congrArg (fun x : ZMod q => x ^ ((q - 1) / 2)) hz'
  rw [mul_pow, ← pow_mul, hpow2, hflt, mul_one, one_pow] at hpow
  exact hbad hpow

private lemma sigma_p2e_lower {p e k : ℕ} (hp : p.Prime) (hek : k ≤ e) :
    (∑ i ∈ Finset.range (2 * k + 1), p ^ i) * p ^ (2 * e) ≤
      p ^ (2 * k) * sigma 1 (p ^ (2 * e)) := by
  rw [sigma_one_apply_prime_pow hp]
  let f : ℕ → ℕ := fun i => p ^ i
  have h2k : 2 * k ≤ 2 * e := by omega
  have hsplit : ∑ i ∈ Finset.range (2 * e + 1), f i =
      (∑ i ∈ Finset.range (2 * e - 2 * k), f i) +
      ∑ j ∈ Finset.range (2 * k + 1), f ((2 * e - 2 * k) + j) := by
    rw [← Finset.sum_range_add f (2 * e - 2 * k) (2 * k + 1),
      show (2 * e - 2 * k) + (2 * k + 1) = 2 * e + 1 by omega]
  change (∑ i ∈ Finset.range (2 * k + 1), f i) * p ^ (2 * e) ≤
    p ^ (2 * k) * ∑ i ∈ Finset.range (2 * e + 1), f i
  rw [hsplit, Finset.sum_mul, mul_add]
  refine le_trans ?_ (Nat.le_add_left _ _)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hle : j ≤ 2 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  dsimp [f]
  have hp1 : p ^ j * p ^ (2 * e) = p ^ (2 * k) * p ^ ((2 * e - 2 * k) + j) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  exact hp1.le

private lemma lo_mono {p e N : ℕ} (hp : p.Prime) (he1 : 1 ≤ e) (hpN : p ≤ N) :
    (N ^ 2 + N + 1) * p ^ (2 * e) ≤ N ^ 2 * sigma 1 (p ^ (2 * e)) := by
  have h := sigma_p2e_lower hp he1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  have hpow : (1 + p + p ^ 2) * p ^ (2 * e) ≤ p ^ 2 * sigma 1 (p ^ (2 * e)) := by
    simpa [Nat.zero_add, pow_zero, pow_one, add_assoc] using h
  have hineq : (N ^ 2 + N + 1) * p ^ 2 ≤ N ^ 2 * (1 + p + p ^ 2) := by
    have a1 : N * p ^ 2 ≤ N ^ 2 * p := by
      calc N * p ^ 2 = (N * p) * p := by ring
        _ ≤ (N * N) * p := Nat.mul_le_mul_right p (Nat.mul_le_mul_left N hpN)
        _ = N ^ 2 * p := by ring
    have a2 : p ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left hpN 2
    linarith only [a1, a2]
  have hmul : (N ^ 2 + N + 1) * p ^ (2 * e) * p ^ 2 ≤ N ^ 2 * sigma 1 (p ^ (2 * e)) * p ^ 2 := by
    calc (N ^ 2 + N + 1) * p ^ (2 * e) * p ^ 2
        = ((N ^ 2 + N + 1) * p ^ 2) * p ^ (2 * e) := by ring
      _ ≤ (N ^ 2 * (1 + p + p ^ 2)) * p ^ (2 * e) := Nat.mul_le_mul_right _ hineq
      _ = N ^ 2 * ((1 + p + p ^ 2) * p ^ (2 * e)) := by ring
      _ ≤ N ^ 2 * (p ^ 2 * sigma 1 (p ^ (2 * e))) := Nat.mul_le_mul_left _ hpow
      _ = N ^ 2 * sigma 1 (p ^ (2 * e)) * p ^ 2 := by ring
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos hp.pos 2)

private lemma upper_prod_ratio27 {m : ℕ} (hm : 1 < m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1) :
    27 * (∏ p ∈ m.primeFactors, (p - 1)) ≤ 26 * (∏ p ∈ m.primeFactors, p) := by
  have hm0 : m ≠ 0 := by omega
  have hm_pos : 0 < m := by omega
  have hm1 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm_pos
  have hsig_ge : m ^ 2 ≤ sigma 1 (m ^ 2) := self_le_sigma_one (pow_ne_zero 2 hm0)
  have h27m : 1 ≤ 27 * m ^ 2 := Nat.mul_pos (by norm_num) hm1
  have heq2 : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1 := by
    zify [hm1, hsig_ge, h27m] at heq ⊢
    linarith only [heq]
  set P := ∏ p ∈ m.primeFactors, p
  set Q := ∏ p ∈ m.primeFactors, (p - 1)
  have hlt_sig := prod_primeFactors_sigma_lt m hm
  have h1 : Q * (27 * m ^ 2 - 1) < 26 * P * m ^ 2 := by
    calc Q * (27 * m ^ 2 - 1) = Q * (26 * sigma 1 (m ^ 2)) := by rw [heq2]
      _ = 26 * (Q * sigma 1 (m ^ 2)) := by ring
      _ < 26 * (P * m ^ 2) := Nat.mul_lt_mul_of_pos_left hlt_sig (by decide)
      _ = 26 * P * m ^ 2 := by ring
  have hP_le : P ≤ m := Nat.le_of_dvd hm_pos (Nat.prod_primeFactors_dvd m)
  have hQ_lt_P : Q < P := by
    have hp := Nat.minFac_prime hm.ne'
    have hmem : m.minFac ∈ m.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd m, hm_pos.ne'⟩
    have hrest_pos : 0 < ∏ q ∈ m.primeFactors.erase m.minFac, q :=
      Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)).pos
    have hrest_le : ∏ q ∈ m.primeFactors.erase m.minFac, (q - 1) ≤
        ∏ q ∈ m.primeFactors.erase m.minFac, q :=
      Finset.prod_le_prod' fun q _ => Nat.sub_le q 1
    have hlt1 : m.minFac - 1 < m.minFac := Nat.sub_lt hp.pos Nat.one_pos
    calc Q = (m.minFac - 1) * ∏ q ∈ m.primeFactors.erase m.minFac, (q - 1) :=
          (Finset.mul_prod_erase m.primeFactors (fun q => q - 1) hmem).symm
      _ ≤ (m.minFac - 1) * ∏ q ∈ m.primeFactors.erase m.minFac, q :=
          Nat.mul_le_mul_left _ hrest_le
      _ < m.minFac * ∏ q ∈ m.primeFactors.erase m.minFac, q :=
          Nat.mul_lt_mul_of_pos_right hlt1 hrest_pos
      _ = P := Finset.mul_prod_erase m.primeFactors id hmem
  have hm_le_m2 : m ≤ m ^ 2 := by nlinarith only [hm_pos]
  have hQ_lt_m2 : Q < m ^ 2 := lt_of_lt_of_le hQ_lt_P (le_trans hP_le hm_le_m2)
  by_contra hbad
  have hge : 26 * P + 1 ≤ 27 * Q := Nat.succ_le_of_lt (Nat.lt_of_not_ge hbad)
  have hge_m : 26 * P * m ^ 2 + m ^ 2 ≤ 27 * Q * m ^ 2 := by
    have hmul := Nat.mul_le_mul_right (m ^ 2) hge
    linarith only [hmul]
  have hge_m2 : 1 ≤ 27 * m ^ 2 :=
    le_trans (by decide : 1 ≤ 27) (Nat.le_mul_of_pos_right 27 (pow_pos hm_pos 2))
  have hdiff : Q * (27 * m ^ 2 - 1) + Q = 27 * Q * m ^ 2 := by
    zify [hge_m2]
    ring
  linarith only [h1, hge_m, hdiff, hQ_lt_m2]

private lemma ratio_step {Q0 P0 Q P a p : ℕ} (ha : 1 ≤ a) (hp : 1 ≤ p) (hap : a ≤ p)
    (hprev : Q0 * P ≤ P0 * Q) :
    ((a - 1) * Q0) * (p * P) ≤ (a * P0) * ((p - 1) * Q) := by
  have h1 : (a - 1) * p ≤ a * (p - 1) := by zify [ha, hp]; nlinarith
  calc ((a - 1) * Q0) * (p * P)
      = ((a - 1) * p) * (Q0 * P) := by ring
    _ ≤ (a * (p - 1)) * (P0 * Q) := Nat.mul_le_mul h1 hprev
    _ = (a * P0) * ((p - 1) * Q) := by ring

private lemma elim_ratio27 {Q0 P0 Q P : ℕ} (hP : 0 < P)
    (hratio : Q0 * P ≤ P0 * Q) (hup : 27 * Q ≤ 26 * P) (hgt : 26 * P0 < 27 * Q0) : False := by
  have h1 : 27 * Q0 * P ≤ 27 * P0 * Q := by linarith only [hratio]
  have h2 : 27 * P0 * Q ≤ 26 * P0 * P := by
    have := Nat.mul_le_mul_left P0 hup
    linarith only [this]
  have h3 : 26 * P0 * P < 27 * Q0 * P := Nat.mul_lt_mul_of_pos_right hgt hP
  linarith only [h1, h2, h3]

private lemma odd_ge_of_gt {a b : ℕ} (hab : a < b) (hao : a % 2 = 1) (hbo : b % 2 = 1) :
    a + 2 ≤ b := by omega

private lemma prod_toFinset_of_nodup {L : List ℕ} (hnd : L.Nodup) (f : ℕ → ℕ) :
    ∏ x ∈ L.toFinset, f x = (L.map f).prod := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    have ha : a ∉ t.toFinset := by simp [hnd.1]
    rw [List.toFinset_cons, Finset.prod_insert ha, List.map_cons, List.prod_cons, ih hnd.2]

private lemma sorted_mem_props29 {m : ℕ} (hodd : Odd m) (hge29 : ∀ p : ℕ, p.Prime → p ∣ m → 29 ≤ p) :
    ∀ x ∈ m.primeFactors.sort (· ≤ ·), x.Prime ∧ 29 ≤ x ∧ x % 2 = 1 ∧ x ∣ m := fun x hx => by
  have hx' : x ∈ m.primeFactors := (Finset.mem_sort (r := (· ≤ ·))).mp hx
  have hpx := Nat.prime_of_mem_primeFactors hx'
  have hdx := Nat.dvd_of_mem_primeFactors hx'
  have hxo : x % 2 = 1 := by
    rcases hpx.eq_two_or_odd with rfl | ho
    · exact absurd hdx (fun h2 => Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr h2))
    · exact ho
  exact ⟨hpx, hge29 x hpx hdx, hxo, hdx⟩

private lemma two_nine_ge_379 {m : ℕ} (hm0 : m ≠ 0) (hodd : Odd m)
    (hge29 : ∀ p : ℕ, p.Prime → p ∣ m → 29 ≤ p)
    (h841 : 841 ∣ m) (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1) :
    ∀ q : ℕ, q.Prime → q ∣ m → q = 29 ∨ 379 ≤ q := by
  intro q hqp hqd
  by_cases hq29 : q = 29
  · exact Or.inl hq29
  · right
    by_contra hq378; push Not at hq378
    have hqo : q % 2 = 1 := Nat.odd_iff.mp (Odd.of_dvd_nat hodd hqd)
    have hq31 : 31 ≤ q := by have := hge29 q hqp hqd; omega
    have hq373 : q ≤ 373 := by
      by_contra hgt; push Not at hgt
      interval_cases q <;> exact absurd hqp (by norm_num)
    have hp29 : Nat.Prime 29 := by norm_num
    have he29 : 2 ≤ m.factorization 29 := by
      rw [show (841 : ℕ) = 29 ^ 2 by norm_num] at h841
      exact (hp29.pow_dvd_iff_le_factorization hm0).mp h841
    have hl29 : 732541 * 29 ^ (2 * m.factorization 29) ≤
        707281 * sigma 1 (29 ^ (2 * m.factorization 29)) := by
      have h := sigma_p2e_lower hp29 he29
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
      norm_num at h ⊢; exact h
    have heq1 : 1 ≤ m.factorization q := (hqp.dvd_iff_one_le_factorization hm0).mp hqd
    have hlq := lo_mono hqp heq1 hq373
    let e29 := m.factorization 29
    let m1 := m / 29 ^ e29
    have hm_1 : m = 29 ^ e29 * m1 := by
      dsimp [m1, e29]; exact (Nat.mul_div_cancel' (Nat.ordProj_dvd m 29)).symm
    have hnd29 : ¬ 29 ∣ m1 := by simpa [m1, e29] using Nat.not_dvd_ordCompl hp29 hm0
    have hm1_0 : m1 ≠ 0 := fun h => by rw [h, mul_zero] at hm_1; exact hm0 hm_1
    have hqm1 : q ∣ m1 := by
      have hcop : Nat.Coprime q (29 ^ e29) :=
        ((hqp.coprime_iff_not_dvd.mpr fun hd => hq29 ((Nat.prime_dvd_prime_iff_eq hqp hp29).mp hd)).pow_right e29)
      exact hcop.dvd_of_dvd_mul_left (hm_1 ▸ hqd)
    have hfe : m1.factorization q = m.factorization q := by
      have hcop : Nat.Coprime (29 ^ e29) m1 := (hp29.coprime_iff_not_dvd.mpr hnd29).pow_left e29
      rw [hm_1, Nat.factorization_mul (pow_ne_zero _ hp29.ne_zero) hm1_0]
      simp only [Finsupp.coe_add, Pi.add_apply]
      have h29q : (29 ^ e29).factorization q = 0 := by
        rw [Nat.factorization_pow]
        simp [Nat.factorization_eq_zero_of_not_dvd (fun hd => hq29 ((Nat.prime_dvd_prime_iff_eq hqp hp29).mp hd))]
      rw [h29q, zero_add]
    let eq_v := m.factorization q
    let r := m1 / q ^ eq_v
    have hm1_eq : m1 = q ^ eq_v * r := by
      dsimp [r, eq_v]; rw [← hfe]; exact (Nat.mul_div_cancel' (Nat.ordProj_dvd m1 q)).symm
    have hndq_r : ¬ q ∣ r := by
      dsimp [r, eq_v]; rw [← hfe]; exact Nat.not_dvd_ordCompl hqp hm1_0
    have hnd29_r : ¬ 29 ∣ r := fun hd => hnd29 (hm1_eq ▸ dvd_mul_of_dvd_right hd _)
    have hr0 : r ≠ 0 := fun h => by rw [h, mul_zero] at hm1_eq; exact hm1_0 hm1_eq
    have hmsq : m ^ 2 = 29 ^ (2 * m.factorization 29) * q ^ (2 * m.factorization q) * r ^ 2 := by
      calc m ^ 2 = (29 ^ e29 * (q ^ eq_v * r)) ^ 2 := by rw [hm_1, hm1_eq]
        _ = 29 ^ (2 * m.factorization 29) * q ^ (2 * m.factorization q) * r ^ 2 := by
          dsimp [e29, eq_v]; ring
    have c1 : Nat.Coprime (29 ^ (2 * m.factorization 29)) (q ^ (2 * m.factorization q) * r ^ 2) := by
      have cq : Nat.Coprime 29 q := hp29.coprime_iff_not_dvd.mpr fun hd =>
        hq29 ((Nat.prime_dvd_prime_iff_eq hp29 hqp).mp hd).symm
      have cr : Nat.Coprime 29 r := hp29.coprime_iff_not_dvd.mpr hnd29_r
      exact ((cq.pow_right _).mul_right (cr.pow_right _)).pow_left _
    have c2 : Nat.Coprime (q ^ (2 * m.factorization q)) (r ^ 2) :=
      (hqp.coprime_iff_not_dvd.mpr hndq_r).pow _ _
    have hsig : sigma 1 (m ^ 2) = sigma 1 (29 ^ (2 * m.factorization 29)) *
        (sigma 1 (q ^ (2 * m.factorization q)) * sigma 1 (r ^ 2)) := by
      rw [hmsq, mul_assoc, isMultiplicative_sigma.map_mul_of_coprime c1,
        isMultiplicative_sigma.map_mul_of_coprime c2]
    have hr_sig : r ^ 2 ≤ sigma 1 (r ^ 2) := self_le_sigma_one (pow_ne_zero 2 hr0)
    have hL : (732541 * (373 ^ 2 + 373 + 1)) * m ^ 2 ≤ (29 ^ 4 * 373 ^ 2) * sigma 1 (m ^ 2) := by
      rw [hsig, hmsq]
      calc (732541 * (373 ^ 2 + 373 + 1)) * (29 ^ (2 * m.factorization 29) * q ^ (2 * m.factorization q) * r ^ 2)
          = (732541 * 29 ^ (2 * m.factorization 29)) * ((373 ^ 2 + 373 + 1) * q ^ (2 * m.factorization q)) * r ^ 2 := by ring
        _ ≤ (707281 * sigma 1 (29 ^ (2 * m.factorization 29))) *
            (373 ^ 2 * sigma 1 (q ^ (2 * m.factorization q))) * sigma 1 (r ^ 2) :=
            Nat.mul_le_mul (Nat.mul_le_mul hl29 hlq) hr_sig
        _ = (29 ^ 4 * 373 ^ 2) * (sigma 1 (29 ^ (2 * m.factorization 29)) *
            (sigma 1 (q ^ (2 * m.factorization q)) * sigma 1 (r ^ 2))) := by
            norm_num; ring
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    have hm1 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm_pos
    have hsig_ge : m ^ 2 ≤ sigma 1 (m ^ 2) := self_le_sigma_one (pow_ne_zero 2 hm0)
    have h27m : 1 ≤ 27 * m ^ 2 := Nat.mul_pos (by norm_num) hm1
    have h27 : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1 := by
      zify [hm1, hsig_ge, h27m] at heq ⊢; linarith only [heq]
    have hlt : 26 * sigma 1 (m ^ 2) < 27 * m ^ 2 := by
      zify [h27m] at h27 ⊢; linarith only [h27]
    have h1 : 26 * (732541 * (373 ^ 2 + 373 + 1)) * m ^ 2 ≤ (29 ^ 4 * 373 ^ 2) * (26 * sigma 1 (m ^ 2)) := by
      linarith only [hL]
    have h2 : (29 ^ 4 * 373 ^ 2) * (26 * sigma 1 (m ^ 2)) < (29 ^ 4 * 373 ^ 2) * (27 * m ^ 2) :=
      Nat.mul_lt_mul_of_pos_left hlt (by norm_num)
    have h3 : 27 * (29 ^ 4 * 373 ^ 2) * m ^ 2 ≤ 26 * (732541 * (373 ^ 2 + 373 + 1)) * m ^ 2 :=
      Nat.mul_le_mul_right (m ^ 2) (by norm_num)
    linarith only [h1, h2, h3]

private lemma omega6_small_prime {m : ℕ} (hm_gt1 : 1 < m) (hodd : Odd m)
    (hge29 : ∀ p : ℕ, p.Prime → p ∣ m → 29 ≤ p) (hc6 : m.primeFactors.card = 6)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1) :
    ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ≤ 139 := by
  by_contra hnone; push Not at hnone
  have hup := upper_prod_ratio27 hm_gt1 heq
  set L := m.primeFactors.sort (· ≤ ·)
  have hlen : L.length = 6 := by rw [Finset.length_sort, hc6]
  have hnd : L.Nodup := m.primeFactors.sort_nodup (· ≤ ·)
  have hsorted : L.Pairwise (· ≤ ·) := m.primeFactors.pairwise_sort (· ≤ ·)
  have hmem : ∀ x ∈ L, x.Prime ∧ 29 ≤ x ∧ x % 2 = 1 ∧ x ∣ m := sorted_mem_props29 hodd hge29
  rcases hL : L with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, t⟩⟩⟩⟩⟩⟩ <;>
    rw [hL] at hlen hnd hsorted hmem <;> simp only [List.length_nil, List.length_cons] at hlen <;>
    try (exfalso; linarith only [hlen])
  have ht : t = [] := List.length_eq_zero_iff.mp (by omega)
  subst ht
  obtain ⟨hp0, _, h0o, h0d⟩ := hmem p0 (by simp)
  obtain ⟨hp1, _, h1o, _⟩ := hmem p1 (by simp)
  obtain ⟨hp2, _, h2o, _⟩ := hmem p2 (by simp)
  obtain ⟨hp3, _, h3o, _⟩ := hmem p3 (by simp)
  obtain ⟨hp4, _, h4o, _⟩ := hmem p4 (by simp)
  obtain ⟨hp5, _, h5o, _⟩ := hmem p5 (by simp)
  have h01 : p0 < p1 := lt_of_le_of_ne ((List.pairwise_cons.mp hsorted).1 p1 (by simp))
    (fun h => (List.nodup_cons.mp hnd).1 (by simp [h]))
  have h12 : p1 < p2 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 p2 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (by simp [h]))
  have h23 : p2 < p3 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).1 p3 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2).1 (by simp [h]))
  have h34 : p3 < p4 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).2).1 p4 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2).2).1 (by simp [h]))
  have h45 : p4 < p5 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).2).2).1 p5 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2).2).2).1 (by simp [h]))
  have h0_149 : 149 ≤ p0 := by
    have hgt := hnone p0 hp0 h0d
    by_contra hlt; push Not at hlt
    interval_cases p0 <;> first | exact absurd h0o (by decide) | exact absurd hp0 (by norm_num)
  have h1_151 : 151 ≤ p1 := odd_ge_of_gt (lt_of_le_of_lt h0_149 h01) (by norm_num) h1o
  have h2_157 : 157 ≤ p2 := by
    have h153 := odd_ge_of_gt (lt_of_le_of_lt h1_151 h12) (by norm_num) h2o
    by_contra hlt; push Not at hlt
    interval_cases p2 <;> first | exact absurd h2o (by decide) | exact absurd hp2 (by norm_num)
  have h3_163 : 163 ≤ p3 := by
    have h159 := odd_ge_of_gt (lt_of_le_of_lt h2_157 h23) (by norm_num) h3o
    by_contra hlt; push Not at hlt
    interval_cases p3 <;> first | exact absurd h3o (by decide) | exact absurd hp3 (by norm_num)
  have h4_167 : 167 ≤ p4 := by
    have h165 := odd_ge_of_gt (lt_of_le_of_lt h3_163 h34) (by norm_num) h4o
    by_contra hlt; push Not at hlt
    interval_cases p4 <;> first | exact absurd h4o (by decide) | exact absurd hp4 (by norm_num)
  have h5_173 : 173 ≤ p5 := by
    have h169 := odd_ge_of_gt (lt_of_le_of_lt h4_167 h45) (by norm_num) h5o
    by_contra hlt; push Not at hlt
    interval_cases p5 <;> first | exact absurd h5o (by decide) | exact absurd hp5 (by norm_num)
  have hP_pos : 0 < ∏ p ∈ m.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hP_eq : (∏ p ∈ m.primeFactors, p) = p5 * (p4 * (p3 * (p2 * (p1 * (p0 * 1))))) := by
    rw [← m.primeFactors.sort_toFinset (· ≤ ·)]
    change ∏ x ∈ L.toFinset, id x = _
    rw [hL, prod_toFinset_of_nodup hnd id]; simp; ring
  have hQ_eq : (∏ p ∈ m.primeFactors, (p - 1)) =
      (p5 - 1) * ((p4 - 1) * ((p3 - 1) * ((p2 - 1) * ((p1 - 1) * ((p0 - 1) * 1))))) := by
    rw [← m.primeFactors.sort_toFinset (· ≤ ·)]
    change ∏ x ∈ L.toFinset, (x - 1) = _
    rw [hL, prod_toFinset_of_nodup hnd (fun q => q - 1)]; simp; ring
  have hr0 : 1 * 1 ≤ 1 * 1 := le_rfl
  have hr1 := ratio_step (by norm_num : 1 ≤ 149) hp0.one_lt.le h0_149 hr0
  have hr2 := ratio_step (by norm_num : 1 ≤ 151) hp1.one_lt.le h1_151 hr1
  have hr3 := ratio_step (by norm_num : 1 ≤ 157) hp2.one_lt.le h2_157 hr2
  have hr4 := ratio_step (by norm_num : 1 ≤ 163) hp3.one_lt.le h3_163 hr3
  have hr5 := ratio_step (by norm_num : 1 ≤ 167) hp4.one_lt.le h4_167 hr4
  have hr6 := ratio_step (by norm_num : 1 ≤ 173) hp5.one_lt.le h5_173 hr5
  have hrat : (148 * 150 * 156 * 162 * 166 * 172) * (∏ p ∈ m.primeFactors, p) ≤
      (149 * 151 * 157 * 163 * 167 * 173) * (∏ p ∈ m.primeFactors, (p - 1)) := by
    rw [hP_eq, hQ_eq]; linarith only [hr6]
  exact elim_ratio27 hP_pos hrat hup (by norm_num)

private lemma omega7_small_prime {m : ℕ} (hm_gt1 : 1 < m) (hodd : Odd m)
    (hge29 : ∀ p : ℕ, p.Prime → p ∣ m → 29 ≤ p) (hc7 : m.primeFactors.card = 7)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1) :
    ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ≤ 167 := by
  by_contra hnone; push Not at hnone
  have hup := upper_prod_ratio27 hm_gt1 heq
  set L := m.primeFactors.sort (· ≤ ·)
  have hlen : L.length = 7 := by rw [Finset.length_sort, hc7]
  have hnd : L.Nodup := m.primeFactors.sort_nodup (· ≤ ·)
  have hsorted : L.Pairwise (· ≤ ·) := m.primeFactors.pairwise_sort (· ≤ ·)
  have hmem : ∀ x ∈ L, x.Prime ∧ 29 ≤ x ∧ x % 2 = 1 ∧ x ∣ m := sorted_mem_props29 hodd hge29
  rcases hL : L with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | ⟨p6, t⟩⟩⟩⟩⟩⟩⟩ <;>
    rw [hL] at hlen hnd hsorted hmem <;> simp only [List.length_nil, List.length_cons] at hlen <;>
    try (exfalso; linarith only [hlen])
  have ht : t = [] := List.length_eq_zero_iff.mp (by omega)
  subst ht
  obtain ⟨hp0, _, h0o, h0d⟩ := hmem p0 (by simp)
  obtain ⟨hp1, _, h1o, _⟩ := hmem p1 (by simp)
  obtain ⟨hp2, _, h2o, _⟩ := hmem p2 (by simp)
  obtain ⟨hp3, _, h3o, _⟩ := hmem p3 (by simp)
  obtain ⟨hp4, _, h4o, _⟩ := hmem p4 (by simp)
  obtain ⟨hp5, _, h5o, _⟩ := hmem p5 (by simp)
  obtain ⟨hp6, _, h6o, _⟩ := hmem p6 (by simp)
  have h01 : p0 < p1 := lt_of_le_of_ne ((List.pairwise_cons.mp hsorted).1 p1 (by simp))
    (fun h => (List.nodup_cons.mp hnd).1 (by simp [h]))
  have h12 : p1 < p2 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 p2 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (by simp [h]))
  have h23 : p2 < p3 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).1 p3 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2).1 (by simp [h]))
  have h34 : p3 < p4 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).2).1 p4 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2).2).1 (by simp [h]))
  have h45 : p4 < p5 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).2).2).1 p5 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2).2).2).1 (by simp [h]))
  have h56 : p5 < p6 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).2).2).2).1 p6 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2).2).2).2).1 (by simp [h]))
  have h0_173 : 173 ≤ p0 := by
    have hgt := hnone p0 hp0 h0d
    by_contra hlt; push Not at hlt
    interval_cases p0 <;> first | exact absurd h0o (by decide) | exact absurd hp0 (by norm_num)
  have h1_179 : 179 ≤ p1 := by
    have h175 := odd_ge_of_gt (lt_of_le_of_lt h0_173 h01) (by norm_num) h1o
    by_contra hlt; push Not at hlt
    interval_cases p1 <;> first | exact absurd h1o (by decide) | exact absurd hp1 (by norm_num)
  have h2_181 : 181 ≤ p2 := odd_ge_of_gt (lt_of_le_of_lt h1_179 h12) (by norm_num) h2o
  have h3_191 : 191 ≤ p3 := by
    have h183 := odd_ge_of_gt (lt_of_le_of_lt h2_181 h23) (by norm_num) h3o
    by_contra hlt; push Not at hlt
    interval_cases p3 <;> first | exact absurd h3o (by decide) | exact absurd hp3 (by norm_num)
  have h4_193 : 193 ≤ p4 := odd_ge_of_gt (lt_of_le_of_lt h3_191 h34) (by norm_num) h4o
  have h5_197 : 197 ≤ p5 := by
    have h195 := odd_ge_of_gt (lt_of_le_of_lt h4_193 h45) (by norm_num) h5o
    by_contra hlt; push Not at hlt
    interval_cases p5 <;> first | exact absurd h5o (by decide) | exact absurd hp5 (by norm_num)
  have h6_199 : 199 ≤ p6 := odd_ge_of_gt (lt_of_le_of_lt h5_197 h56) (by norm_num) h6o
  have hP_pos : 0 < ∏ p ∈ m.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hP_eq : (∏ p ∈ m.primeFactors, p) = p6 * (p5 * (p4 * (p3 * (p2 * (p1 * (p0 * 1)))))) := by
    rw [← m.primeFactors.sort_toFinset (· ≤ ·)]
    change ∏ x ∈ L.toFinset, id x = _
    rw [hL, prod_toFinset_of_nodup hnd id]; simp; ring
  have hQ_eq : (∏ p ∈ m.primeFactors, (p - 1)) =
      (p6 - 1) * ((p5 - 1) * ((p4 - 1) * ((p3 - 1) * ((p2 - 1) * ((p1 - 1) * ((p0 - 1) * 1)))))) := by
    rw [← m.primeFactors.sort_toFinset (· ≤ ·)]
    change ∏ x ∈ L.toFinset, (x - 1) = _
    rw [hL, prod_toFinset_of_nodup hnd (fun q => q - 1)]; simp; ring
  have hr0 : 1 * 1 ≤ 1 * 1 := le_rfl
  have hr1 := ratio_step (by norm_num : 1 ≤ 173) hp0.one_lt.le h0_173 hr0
  have hr2 := ratio_step (by norm_num : 1 ≤ 179) hp1.one_lt.le h1_179 hr1
  have hr3 := ratio_step (by norm_num : 1 ≤ 181) hp2.one_lt.le h2_181 hr2
  have hr4 := ratio_step (by norm_num : 1 ≤ 191) hp3.one_lt.le h3_191 hr3
  have hr5 := ratio_step (by norm_num : 1 ≤ 193) hp4.one_lt.le h4_193 hr4
  have hr6 := ratio_step (by norm_num : 1 ≤ 197) hp5.one_lt.le h5_197 hr5
  have hr7 := ratio_step (by norm_num : 1 ≤ 199) hp6.one_lt.le h6_199 hr6
  have hrat : (172 * 178 * 180 * 190 * 192 * 196 * 198) * (∏ p ∈ m.primeFactors, p) ≤
      (173 * 179 * 181 * 191 * 193 * 197 * 199) * (∏ p ∈ m.primeFactors, (p - 1)) := by
    rw [hP_eq, hQ_eq]; linarith only [hr7]
  exact elim_ratio27 hP_pos hrat hup (by norm_num)

private lemma omega6_29_q_le_1873 {m : ℕ} (hm_gt1 : 1 < m) (hodd : Odd m)
    (hge29 : ∀ p : ℕ, p.Prime → p ∣ m → 29 ≤ p) (hc6 : m.primeFactors.card = 6)
    (h29 : 29 ∣ m) (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1) :
    ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q ≠ 29 ∧ q ≤ 1873 := by
  by_contra hnone; push Not at hnone
  have hup := upper_prod_ratio27 hm_gt1 heq
  set L := m.primeFactors.sort (· ≤ ·)
  have hlen : L.length = 6 := by rw [Finset.length_sort, hc6]
  have hnd : L.Nodup := m.primeFactors.sort_nodup (· ≤ ·)
  have hsorted : L.Pairwise (· ≤ ·) := m.primeFactors.pairwise_sort (· ≤ ·)
  have hmem : ∀ x ∈ L, x.Prime ∧ 29 ≤ x ∧ x % 2 = 1 ∧ x ∣ m := sorted_mem_props29 hodd hge29
  rcases hL : L with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, t⟩⟩⟩⟩⟩⟩ <;>
    rw [hL] at hlen hnd hsorted hmem <;> simp only [List.length_nil, List.length_cons] at hlen <;>
    try (exfalso; linarith only [hlen])
  have ht : t = [] := List.length_eq_zero_iff.mp (by omega)
  subst ht
  obtain ⟨hp0, h0_29, _, h0d⟩ := hmem p0 (by simp)
  obtain ⟨hp1, _, h1o, h1d⟩ := hmem p1 (by simp)
  obtain ⟨hp2, _, h2o, _⟩ := hmem p2 (by simp)
  obtain ⟨hp3, _, h3o, _⟩ := hmem p3 (by simp)
  obtain ⟨hp4, _, h4o, _⟩ := hmem p4 (by simp)
  obtain ⟨hp5, _, h5o, _⟩ := hmem p5 (by simp)
  have h01 : p0 < p1 := lt_of_le_of_ne ((List.pairwise_cons.mp hsorted).1 p1 (by simp))
    (fun h => (List.nodup_cons.mp hnd).1 (by simp [h]))
  have h12 : p1 < p2 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 p2 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (by simp [h]))
  have h23 : p2 < p3 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).1 p3 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2).1 (by simp [h]))
  have h34 : p3 < p4 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).2).1 p4 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2).2).1 (by simp [h]))
  have h45 : p4 < p5 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).2).2).1 p5 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2).2).2).1 (by simp [h]))
  have hp0_eq : p0 = 29 := by
    have hm29 : 29 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h29, by omega⟩
    rw [← Finset.mem_sort (r := (· ≤ ·))] at hm29
    change 29 ∈ L at hm29
    rw [hL] at hm29
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm29
    rcases hm29 with rfl | rfl | rfl | rfl | rfl | rfl <;> linarith only [h0_29, h01, h12, h23, h34, h45]
  have h1_1877 : 1877 ≤ p1 := by
    have hgt := hnone p1 hp1 h1d (by linarith only [hp0_eq, h01])
    by_contra hlt; push Not at hlt
    interval_cases p1 <;> first | exact absurd h1o (by decide) | exact absurd hp1 (by norm_num)
  have h2_1879 : 1879 ≤ p2 := odd_ge_of_gt (lt_of_le_of_lt h1_1877 h12) (by norm_num) h2o
  have h3_1889 : 1889 ≤ p3 := by
    have h1881 := odd_ge_of_gt (lt_of_le_of_lt h2_1879 h23) (by norm_num) h3o
    by_contra hlt; push Not at hlt
    interval_cases p3 <;> first | exact absurd h3o (by decide) | exact absurd hp3 (by norm_num)
  have h4_1901 : 1901 ≤ p4 := by
    have h1891 := odd_ge_of_gt (lt_of_le_of_lt h3_1889 h34) (by norm_num) h4o
    by_contra hlt; push Not at hlt
    interval_cases p4 <;> first | exact absurd h4o (by decide) | exact absurd hp4 (by norm_num)
  have h5_1907 : 1907 ≤ p5 := by
    have h1903 := odd_ge_of_gt (lt_of_le_of_lt h4_1901 h45) (by norm_num) h5o
    by_contra hlt; push Not at hlt
    interval_cases p5 <;> first | exact absurd h5o (by decide) | exact absurd hp5 (by norm_num)
  have hP_pos : 0 < ∏ p ∈ m.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hP_eq : (∏ p ∈ m.primeFactors, p) = p5 * (p4 * (p3 * (p2 * (p1 * (p0 * 1))))) := by
    rw [← m.primeFactors.sort_toFinset (· ≤ ·)]
    change ∏ x ∈ L.toFinset, id x = _
    rw [hL, prod_toFinset_of_nodup hnd id]; simp; ring
  have hQ_eq : (∏ p ∈ m.primeFactors, (p - 1)) =
      (p5 - 1) * ((p4 - 1) * ((p3 - 1) * ((p2 - 1) * ((p1 - 1) * ((p0 - 1) * 1))))) := by
    rw [← m.primeFactors.sort_toFinset (· ≤ ·)]
    change ∏ x ∈ L.toFinset, (x - 1) = _
    rw [hL, prod_toFinset_of_nodup hnd (fun q => q - 1)]; simp; ring
  have hr0 : 1 * 1 ≤ 1 * 1 := le_rfl
  have hr1 := ratio_step (by norm_num : 1 ≤ 29) hp0.one_lt.le hp0_eq.ge hr0
  have hr2 := ratio_step (by norm_num : 1 ≤ 1877) hp1.one_lt.le h1_1877 hr1
  have hr3 := ratio_step (by norm_num : 1 ≤ 1879) hp2.one_lt.le h2_1879 hr2
  have hr4 := ratio_step (by norm_num : 1 ≤ 1889) hp3.one_lt.le h3_1889 hr3
  have hr5 := ratio_step (by norm_num : 1 ≤ 1901) hp4.one_lt.le h4_1901 hr4
  have hr6 := ratio_step (by norm_num : 1 ≤ 1907) hp5.one_lt.le h5_1907 hr5
  have hrat : (28 * 1876 * 1878 * 1888 * 1900 * 1906) * (∏ p ∈ m.primeFactors, p) ≤
      (29 * 1877 * 1879 * 1889 * 1901 * 1907) * (∏ p ∈ m.primeFactors, (p - 1)) := by
    rw [hP_eq, hQ_eq]; linarith only [hr6]
  exact elim_ratio27 hP_pos hrat hup (by norm_num)

/-- Six-prime-factor cofactors in `3 || b`: forces a prime factor `p ≤ 139`, `p = 29` gap, and Euler rules. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → m.primeFactors.card = 6 →
    (∀ p : ℕ, p.Prime → p ∣ m → 29 ≤ p) →
    (∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ≤ 139) →
    (29 ∣ m → ∀ q : ℕ, q.Prime → q ∣ m → q = 29 ∨ 379 ≤ q) →
    (29 ∣ m → ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q ≠ 29 ∧ q ≤ 1873) →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m) →
    (∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m) →
    (29 ∣ m → 841 ∣ m) → (83 ∣ m → 6889 ∣ m) →
    (∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2)) →
    ¬ 3 ∣ sigma 1 (m ^ 2) → ¬ 5 ∣ sigma 1 (m ^ 2) → ¬ 7 ∣ sigma 1 (m ^ 2) →
    ¬ 17 ∣ sigma 1 (m ^ 2) → ¬ 19 ∣ sigma 1 (m ^ 2) → ¬ 29 ∣ sigma 1 (m ^ 2) →
    ¬ 31 ∣ sigma 1 (m ^ 2) → ¬ 41 ∣ sigma 1 (m ^ 2) → ¬ 43 ∣ sigma 1 (m ^ 2) →
    ¬ 53 ∣ sigma 1 (m ^ 2) → ¬ 67 ∣ sigma 1 (m ^ 2) →
    13 ∣ m ^ 2 - 1 → 4 ∣ sigma 1 (m ^ 2) - m ^ 2 →
    26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 → False

/-- Seven-prime-factor cofactors in `3 || b`: forces a prime factor `p ≤ 167`, `p = 29` gap, and Euler rules. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → m.primeFactors.card = 7 →
    (∀ p : ℕ, p.Prime → p ∣ m → 29 ≤ p) →
    (∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ≤ 167) →
    (29 ∣ m → ∀ q : ℕ, q.Prime → q ∣ m → q = 29 ∨ 379 ≤ q) →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m) →
    (∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m) →
    (29 ∣ m → 841 ∣ m) → (83 ∣ m → 6889 ∣ m) →
    (∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2)) →
    ¬ 3 ∣ sigma 1 (m ^ 2) → ¬ 5 ∣ sigma 1 (m ^ 2) → ¬ 7 ∣ sigma 1 (m ^ 2) →
    ¬ 17 ∣ sigma 1 (m ^ 2) → ¬ 19 ∣ sigma 1 (m ^ 2) → ¬ 29 ∣ sigma 1 (m ^ 2) →
    ¬ 31 ∣ sigma 1 (m ^ 2) → ¬ 41 ∣ sigma 1 (m ^ 2) → ¬ 43 ∣ sigma 1 (m ^ 2) →
    ¬ 53 ∣ sigma 1 (m ^ 2) → ¬ 67 ∣ sigma 1 (m ^ 2) →
    13 ∣ m ^ 2 - 1 → 4 ∣ sigma 1 (m ^ 2) - m ^ 2 →
    26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 → False

/-- Cofactors in `3 || b` with at least eight distinct prime factors, with `p = 29` gap and Euler rules. -/
def H3 : Prop :=
  ∀ m : ℕ, Odd m → 8 ≤ m.primeFactors.card →
    (∀ p : ℕ, p.Prime → p ∣ m → 29 ≤ p) →
    (29 ∣ m → ∀ q : ℕ, q.Prime → q ∣ m → q = 29 ∨ 379 ≤ q) →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m) →
    (∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m) →
    (29 ∣ m → 841 ∣ m) → (83 ∣ m → 6889 ∣ m) →
    (∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2)) →
    ¬ 3 ∣ sigma 1 (m ^ 2) → ¬ 5 ∣ sigma 1 (m ^ 2) → ¬ 7 ∣ sigma 1 (m ^ 2) →
    ¬ 17 ∣ sigma 1 (m ^ 2) → ¬ 19 ∣ sigma 1 (m ^ 2) → ¬ 29 ∣ sigma 1 (m ^ 2) →
    ¬ 31 ∣ sigma 1 (m ^ 2) → ¬ 41 ∣ sigma 1 (m ^ 2) → ¬ 43 ∣ sigma 1 (m ^ 2) →
    ¬ 53 ∣ sigma 1 (m ^ 2) → ¬ 67 ∣ sigma 1 (m ^ 2) →
    13 ∣ m ^ 2 - 1 → 4 ∣ sigma 1 (m ^ 2) - m ^ 2 →
    26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 → False

theorem main : H1 → H2 → H3 → OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 h3 m hodd hc6 hge29 hm3 hm7 h841 h6889
    hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq
  have hm0 : m ≠ 0 := by rintro rfl; simp at hodd
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  have hm_gt1 : 1 < m := by
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < m.primeFactors.card)
    exact lt_of_lt_of_le (Nat.prime_of_mem_primeFactors hp).one_lt
      (Nat.le_of_dvd hm_pos (Nat.dvd_of_mem_primeFactors hp))
  have hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2) :=
    fun q hq hq3 hbad => not_dvd_sigma_euler27 q hq hq3 hm0 heq hbad
  have hgap29 : 29 ∣ m → ∀ q : ℕ, q.Prime → q ∣ m → q = 29 ∨ 379 ≤ q := fun h29d =>
    two_nine_ge_379 hm0 hodd hge29 (h841 h29d) heq
  by_cases hcard6 : m.primeFactors.card = 6
  · have hle139 := omega6_small_prime hm_gt1 hodd hge29 hcard6 heq
    have hq1873 : 29 ∣ m → ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q ≠ 29 ∧ q ≤ 1873 := fun h29d =>
      omega6_29_q_le_1873 hm_gt1 hodd hge29 hcard6 h29d heq
    exact h1 m hodd hcard6 hge29 hle139 hgap29 hq1873 hm3 hm7 h841 h6889 hs_e
      hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq
  · by_cases hcard7 : m.primeFactors.card = 7
    · have hle167 := omega7_small_prime hm_gt1 hodd hge29 hcard7 heq
      exact h2 m hodd hcard7 hge29 hle167 hgap29 hm3 hm7 h841 h6889 hs_e
        hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq
    · exact h3 m hodd (by omega) hge29 hgap29 hm3 hm7 h841 h6889 hs_e
        hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq

end OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1

