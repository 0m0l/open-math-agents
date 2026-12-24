import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
import Mathlib

/-!
# Eliminating `p1 ∈ {163, 167}` in `ω(m) = 7, 3 || b` and splitting `[29, 157]`

Reduction of `OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2`:
1. Completely eliminates `p1 ∈ {163, 167}`.
2. Splits `29 ≤ p1 ≤ 157` into `H1` (`29 ≤ p1 ≤ 71`), `H2` (`73 ≤ p1 ≤ 113`), and `H3` (`127 ≤ p1 ≤ 157`).
-/

namespace OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1

open ArithmeticFunction

private lemma self_le_sigma_one {n : ℕ} (hn : n ≠ 0) : n ≤ sigma 1 n := by
  rw [ArithmeticFunction.sigma_apply]
  simp only [pow_one]
  exact Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_rfl, hn⟩)

private lemma zmul_step {q a b c : ℕ} (h : (a * b) % q = c) :
    (a : ZMod q) * (b : ZMod q) = (c : ZMod q) := by
  calc ((a : ZMod q) * (b : ZMod q)) = (((a * b : ℕ) : ZMod q)) := by push_cast; rfl
    _ = (((((a * b) % q : ℕ) : ZMod q))) := (ZMod.natCast_mod (a * b) q).symm
    _ = (c : ZMod q) := by rw [h]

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

private lemma euler_bad_79 : (3 : ZMod 79) ^ ((79 - 1) / 2) ≠ 1 := by
  have : NeZero 79 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 79) ^ 2 = (9 : ZMod 79) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 79 = 9)
  have p_4 : (3 : ZMod 79) ^ 4 = (2 : ZMod 79) := by
    have hs : (3 : ZMod 79) ^ 4 = (3 : ZMod 79) ^ 2 * (3 : ZMod 79) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 79 = 2)
  have p_8 : (3 : ZMod 79) ^ 8 = (4 : ZMod 79) := by
    have hs : (3 : ZMod 79) ^ 8 = (3 : ZMod 79) ^ 4 * (3 : ZMod 79) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (2 * 2) % 79 = 4)
  have p_16 : (3 : ZMod 79) ^ 16 = (16 : ZMod 79) := by
    have hs : (3 : ZMod 79) ^ 16 = (3 : ZMod 79) ^ 8 * (3 : ZMod 79) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (4 * 4) % 79 = 16)
  have p_32 : (3 : ZMod 79) ^ 32 = (19 : ZMod 79) := by
    have hs : (3 : ZMod 79) ^ 32 = (3 : ZMod 79) ^ 16 * (3 : ZMod 79) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (16 * 16) % 79 = 19)
  have hval : (3 : ZMod 79) ^ ((79 - 1) / 2) = (78 : ZMod 79) := by
    have hexp : (79 - 1) / 2 = 1 + 2 + 4 + 32 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 79) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_one]
    rw [p_2]
    rw [p_4]
    rw [p_32]
    rw [show (3 : ZMod 79) * (9 : ZMod 79) = (27 : ZMod 79) from zmul_step (by norm_num : (3 * 9) % 79 = 27)]
    rw [show (27 : ZMod 79) * (2 : ZMod 79) = (54 : ZMod 79) from zmul_step (by norm_num : (27 * 2) % 79 = 54)]
    exact zmul_step (by norm_num : (54 * 19) % 79 = 78)
  intro h; rw [hval] at h
  change ((78 : ℕ) : ZMod 79) = ((1 : ℕ) : ZMod 79) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_127 : (3 : ZMod 127) ^ ((127 - 1) / 2) ≠ 1 := by
  have : NeZero 127 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 127) ^ 2 = (9 : ZMod 127) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 127 = 9)
  have p_4 : (3 : ZMod 127) ^ 4 = (81 : ZMod 127) := by
    have hs : (3 : ZMod 127) ^ 4 = (3 : ZMod 127) ^ 2 * (3 : ZMod 127) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 127 = 81)
  have p_8 : (3 : ZMod 127) ^ 8 = (84 : ZMod 127) := by
    have hs : (3 : ZMod 127) ^ 8 = (3 : ZMod 127) ^ 4 * (3 : ZMod 127) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 127 = 84)
  have p_16 : (3 : ZMod 127) ^ 16 = (71 : ZMod 127) := by
    have hs : (3 : ZMod 127) ^ 16 = (3 : ZMod 127) ^ 8 * (3 : ZMod 127) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (84 * 84) % 127 = 71)
  have p_32 : (3 : ZMod 127) ^ 32 = (88 : ZMod 127) := by
    have hs : (3 : ZMod 127) ^ 32 = (3 : ZMod 127) ^ 16 * (3 : ZMod 127) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (71 * 71) % 127 = 88)
  have hval : (3 : ZMod 127) ^ ((127 - 1) / 2) = (126 : ZMod 127) := by
    have hexp : (127 - 1) / 2 = 1 + 2 + 4 + 8 + 16 + 32 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 127) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_one]
    rw [p_2]
    rw [p_4]
    rw [p_8]
    rw [p_16]
    rw [p_32]
    rw [show (3 : ZMod 127) * (9 : ZMod 127) = (27 : ZMod 127) from zmul_step (by norm_num : (3 * 9) % 127 = 27)]
    rw [show (27 : ZMod 127) * (81 : ZMod 127) = (28 : ZMod 127) from zmul_step (by norm_num : (27 * 81) % 127 = 28)]
    rw [show (28 : ZMod 127) * (84 : ZMod 127) = (66 : ZMod 127) from zmul_step (by norm_num : (28 * 84) % 127 = 66)]
    rw [show (66 : ZMod 127) * (71 : ZMod 127) = (114 : ZMod 127) from zmul_step (by norm_num : (66 * 71) % 127 = 114)]
    exact zmul_step (by norm_num : (114 * 88) % 127 = 126)
  intro h; rw [hval] at h
  change ((126 : ℕ) : ZMod 127) = ((1 : ℕ) : ZMod 127) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma dvd_sigma_of_factorization_eq {m p q k : ℕ} (hm0 : m ≠ 0) (hp : p.Prime)
    (hfa : m.factorization p = k) (hq : q ∣ sigma 1 (p ^ (2 * k))) : q ∣ sigma 1 (m ^ 2) := by
  let r := m / p ^ k
  have hmr : m = p ^ k * r := by
    dsimp [r]; rw [← hfa]; exact (Nat.mul_div_cancel' (Nat.ordProj_dvd m p)).symm
  have hpnd : ¬ p ∣ r := by simpa [r, hfa] using Nat.not_dvd_ordCompl hp hm0
  have hcop2 : Nat.Coprime (p ^ (2 * k)) (r ^ 2) := by
    convert (Nat.Coprime.pow_left k (hp.coprime_iff_not_dvd.mpr hpnd)).pow 2 2 using 1; ring
  have hmsq : m ^ 2 = p ^ (2 * k) * r ^ 2 := by rw [hmr]; ring
  rw [hmsq, isMultiplicative_sigma.map_mul_of_coprime hcop2]
  exact dvd_mul_of_dvd_left hq _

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

private lemma geom_sum_step {p : ℕ} (hp : 1 ≤ p) :
    ∀ k : ℕ, (p - 1) * (∑ i ∈ Finset.range k, p ^ i) + 1 = p ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, add_assoc, add_comm ((p - 1) * p ^ k) 1, ← add_assoc, ih]
    rw [pow_succ']; zify [hp]; ring

private lemma sigma_p2e_upper {p e : ℕ} (hp : p.Prime) :
    (p - 1) * sigma 1 (p ^ (2 * e)) ≤ p * p ^ (2 * e) := by
  rw [sigma_one_apply_prime_pow hp]
  have h := geom_sum_step hp.one_le (2 * e + 1)
  rw [pow_succ'] at h
  omega

private lemma up_mono {p e M : ℕ} (hp : p.Prime) (hM1 : 1 < M) (hMp : M ≤ p) :
    (M - 1) * sigma 1 (p ^ (2 * e)) ≤ M * p ^ (2 * e) := by
  have hsub : (M - 1) * p ≤ M * (p - 1) := by
    zify [le_of_lt hM1, le_of_lt (lt_of_lt_of_le hM1 hMp)]; linarith
  have hsig := sigma_p2e_upper (e := e) hp
  have hMpos : 0 < p - 1 := Nat.sub_pos_of_lt (lt_of_lt_of_le hM1 hMp)
  have hmul : (M - 1) * sigma 1 (p ^ (2 * e)) * (p - 1) ≤ M * p ^ (2 * e) * (p - 1) := by
    calc (M - 1) * sigma 1 (p ^ (2 * e)) * (p - 1)
        = (M - 1) * ((p - 1) * sigma 1 (p ^ (2 * e))) := by ring
      _ ≤ (M - 1) * (p * p ^ (2 * e)) := Nat.mul_le_mul_left _ hsig
      _ = ((M - 1) * p) * p ^ (2 * e) := by ring
      _ ≤ (M * (p - 1)) * p ^ (2 * e) := Nat.mul_le_mul_right _ hsub
      _ = M * p ^ (2 * e) * (p - 1) := by ring
  exact Nat.le_of_mul_le_mul_right hmul hMpos

private lemma lo_step {N0 D0 B0 S0 num den B1 S1 : ℕ}
    (h0 : N0 * B0 ≤ D0 * S0) (h1 : num * B1 ≤ den * S1) :
    (N0 * num) * (B0 * B1) ≤ (D0 * den) * (S0 * S1) := by
  calc (N0 * num) * (B0 * B1) = (N0 * B0) * (num * B1) := by ring
    _ ≤ (D0 * S0) * (den * S1) := Nat.mul_le_mul h0 h1
    _ = (D0 * den) * (S0 * S1) := by ring

private lemma up_step {N0 D0 B0 S0 num den B1 S1 : ℕ}
    (h0 : D0 * S0 ≤ N0 * B0) (h1 : den * S1 ≤ num * B1) :
    (D0 * den) * (S0 * S1) ≤ (N0 * num) * (B0 * B1) := by
  calc (D0 * den) * (S0 * S1) = (D0 * S0) * (den * S1) := by ring
    _ ≤ (N0 * B0) * (num * B1) := Nat.mul_le_mul h0 h1
    _ = (N0 * num) * (B0 * B1) := by ring

private lemma factor_m7 {m p1 p2 p3 p4 p5 p6 p7 : ℕ} (hm0 : m ≠ 0)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (h45 : p4 < p5) (h56 : p5 < p6) (h67 : p6 < p7)
    (hpf : m.primeFactors = {p1, p2, p3, p4, p5, p6, p7}) :
    m ^ 2 = p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
      p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
      p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6) *
      p7 ^ (2 * m.factorization p7) ∧
    sigma 1 (m ^ 2) = sigma 1 (p1 ^ (2 * m.factorization p1)) *
      sigma 1 (p2 ^ (2 * m.factorization p2)) * sigma 1 (p3 ^ (2 * m.factorization p3)) *
      sigma 1 (p4 ^ (2 * m.factorization p4)) * sigma 1 (p5 ^ (2 * m.factorization p5)) *
      sigma 1 (p6 ^ (2 * m.factorization p6)) * sigma 1 (p7 ^ (2 * m.factorization p7)) := by
  have hm_eq : m = p1 ^ m.factorization p1 * p2 ^ m.factorization p2 *
      p3 ^ m.factorization p3 * p4 ^ m.factorization p4 *
      p5 ^ m.factorization p5 * p6 ^ m.factorization p6 * p7 ^ m.factorization p7 := by
    have hfac : m = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
      (Nat.prod_factorization_pow_eq_self hm0).symm
    have hn1 : p1 ∉ ({p2, p3, p4, p5, p6, p7} : Finset ℕ) := by simp; omega
    have hn2 : p2 ∉ ({p3, p4, p5, p6, p7} : Finset ℕ) := by simp; omega
    have hn3 : p3 ∉ ({p4, p5, p6, p7} : Finset ℕ) := by simp; omega
    have hn4 : p4 ∉ ({p5, p6, p7} : Finset ℕ) := by simp; omega
    have hn5 : p5 ∉ ({p6, p7} : Finset ℕ) := by simp; omega
    have hn6 : p6 ∉ ({p7} : Finset ℕ) := by simp; omega
    rw [hpf, Finset.prod_insert hn1, Finset.prod_insert hn2, Finset.prod_insert hn3,
      Finset.prod_insert hn4, Finset.prod_insert hn5, Finset.prod_insert hn6,
      Finset.prod_singleton] at hfac
    simpa [mul_assoc] using hfac
  have hmsq : m ^ 2 = p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
      p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
      p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6) *
      p7 ^ (2 * m.factorization p7) := by
    conv_lhs => rw [hm_eq]
    simp only [mul_pow, ← pow_mul, mul_comm _ 2]
  have hcop : ∀ {a b : ℕ}, a.Prime → b.Prime → a < b → ∀ x y, Nat.Coprime (a ^ x) (b ^ y) :=
    fun ha hb hlt x y => ((ha.coprime_iff_not_dvd.mpr
      (fun hd => by have := (Nat.prime_dvd_prime_iff_eq ha hb).mp hd; omega)).pow x y)
  have h13 := h12.trans h23; have h14 := h13.trans h34; have h15 := h14.trans h45
  have h16 := h15.trans h56; have h17 := h16.trans h67
  have h24 := h23.trans h34; have h25 := h24.trans h45; have h26 := h25.trans h56; have h27 := h26.trans h67
  have h35 := h34.trans h45; have h36 := h35.trans h56; have h37 := h36.trans h67
  have h46 := h45.trans h56; have h47 := h46.trans h67
  have h57 := h56.trans h67
  have c1 : Nat.Coprime (p1 ^ (2 * m.factorization p1))
      (p2 ^ (2 * m.factorization p2) * p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
       p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6) * p7 ^ (2 * m.factorization p7)) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (hcop hp1 hp2 h12 _ _) (hcop hp1 hp3 h13 _ _)) (hcop hp1 hp4 h14 _ _)) (hcop hp1 hp5 h15 _ _))
      (hcop hp1 hp6 h16 _ _)) (hcop hp1 hp7 h17 _ _)
  have c2 : Nat.Coprime (p2 ^ (2 * m.factorization p2))
      (p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
       p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6) * p7 ^ (2 * m.factorization p7)) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (hcop hp2 hp3 h23 _ _) (hcop hp2 hp4 h24 _ _)) (hcop hp2 hp5 h25 _ _))
      (hcop hp2 hp6 h26 _ _)) (hcop hp2 hp7 h27 _ _)
  have c3 : Nat.Coprime (p3 ^ (2 * m.factorization p3))
      (p4 ^ (2 * m.factorization p4) * p5 ^ (2 * m.factorization p5) *
       p6 ^ (2 * m.factorization p6) * p7 ^ (2 * m.factorization p7)) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (hcop hp3 hp4 h34 _ _) (hcop hp3 hp5 h35 _ _)) (hcop hp3 hp6 h36 _ _)) (hcop hp3 hp7 h37 _ _)
  have c4 : Nat.Coprime (p4 ^ (2 * m.factorization p4))
      (p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6) * p7 ^ (2 * m.factorization p7)) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (hcop hp4 hp5 h45 _ _) (hcop hp4 hp6 h46 _ _)) (hcop hp4 hp7 h47 _ _)
  have c5 : Nat.Coprime (p5 ^ (2 * m.factorization p5))
      (p6 ^ (2 * m.factorization p6) * p7 ^ (2 * m.factorization p7)) :=
    Nat.Coprime.mul_right (hcop hp5 hp6 h56 _ _) (hcop hp5 hp7 h57 _ _)
  have c6 : Nat.Coprime (p6 ^ (2 * m.factorization p6)) (p7 ^ (2 * m.factorization p7)) :=
    hcop hp6 hp7 h67 _ _
  refine ⟨hmsq, ?_⟩
  rw [hmsq]
  simp only [mul_assoc]
  rw [isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c1),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c2),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c3),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c4),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c5),
    isMultiplicative_sigma.map_mul_of_coprime c6]

private lemma omega7_decompose {m : ℕ} (hm0 : m ≠ 0) (hcard : m.primeFactors.card = 7) :
    ∃ p1 p2 p3 p4 p5 p6 p7 : ℕ,
      p1 < p2 ∧ p2 < p3 ∧ p3 < p4 ∧ p4 < p5 ∧ p5 < p6 ∧ p6 < p7 ∧
      p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p4.Prime ∧ p5.Prime ∧ p6.Prime ∧ p7.Prime ∧
      p1 ∣ m ∧ p2 ∣ m ∧ p3 ∣ m ∧ p4 ∣ m ∧ p5 ∣ m ∧ p6 ∣ m ∧ p7 ∣ m ∧
      m.primeFactors = ({p1, p2, p3, p4, p5, p6, p7} : Finset ℕ) := by
  set L := m.primeFactors.sort (· ≤ ·)
  have hlen : L.length = 7 := by rw [Finset.length_sort, hcard]
  have hnd0 : L.Nodup := m.primeFactors.sort_nodup (· ≤ ·)
  have hsorted : L.Pairwise (· ≤ ·) := m.primeFactors.pairwise_sort (· ≤ ·)
  rcases hL : L with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | ⟨p6, _ | ⟨p7, t⟩⟩⟩⟩⟩⟩⟩ <;>
    rw [hL] at hlen hnd0 hsorted <;> simp only [List.length_nil, List.length_cons] at hlen <;>
    try (exfalso; linarith only [hlen])
  have ht : t = [] := List.length_eq_zero_iff.mp (by omega)
  subst ht
  have h12 : p1 < p2 := lt_of_le_of_ne ((List.pairwise_cons.mp hsorted).1 p2 (by simp))
    (fun h => (List.nodup_cons.mp hnd0).1 (by simp [h]))
  have h23 : p2 < p3 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 p3 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).1 (by simp [h]))
  have h34 : p3 < p4 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).1 p4 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).1 (by simp [h]))
  have h45 : p4 < p5 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).2).1 p5 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).2).1 (by simp [h]))
  have h56 : p5 < p6 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).2).2).1 p6 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).2).2).1 (by simp [h]))
  have h67 : p6 < p7 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).2).2).2).1 p7 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).2).2).2).1 (by simp [h]))
  have hmem : ∀ q, q ∈ ({p1, p2, p3, p4, p5, p6, p7} : Finset ℕ) ↔ q ∈ m.primeFactors := by
    intro q
    have hs : q ∈ m.primeFactors ↔ q ∈ [p1, p2, p3, p4, p5, p6, p7] := by
      rw [← hL]; exact (Finset.mem_sort (r := (· ≤ ·))).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
    exact hs.symm
  have hpf_eq : m.primeFactors = ({p1, p2, p3, p4, p5, p6, p7} : Finset ℕ) :=
    Finset.ext fun q => (hmem q).symm
  have hpr : ∀ q ∈ ({p1, p2, p3, p4, p5, p6, p7} : Finset ℕ), q.Prime ∧ q ∣ m := fun q hq =>
    ⟨Nat.prime_of_mem_primeFactors ((hmem q).mp hq), Nat.dvd_of_mem_primeFactors ((hmem q).mp hq)⟩
  have h1 := hpr p1 (by simp); have h2 := hpr p2 (by simp); have h3 := hpr p3 (by simp)
  have h4 := hpr p4 (by simp); have h5 := hpr p5 (by simp); have h6 := hpr p6 (by simp)
  have h7 := hpr p7 (by simp)
  exact ⟨p1, p2, p3, p4, p5, p6, p7, h12, h23, h34, h45, h56, h67,
    h1.1, h2.1, h3.1, h4.1, h5.1, h6.1, h7.1, h1.2, h2.2, h3.2, h4.2, h5.2, h6.2, h7.2, hpf_eq⟩

private lemma elim_lower27 {m N D : ℕ} (hD : 0 < D) (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hm0 : m ≠ 0) (hL : N * m ^ 2 ≤ D * sigma 1 (m ^ 2)) (hND : 27 * D ≤ 26 * N) : False := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  have hm1 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm_pos
  have hsig_ge : m ^ 2 ≤ sigma 1 (m ^ 2) := self_le_sigma_one (pow_ne_zero 2 hm0)
  have h27m : 1 ≤ 27 * m ^ 2 := Nat.mul_pos (by norm_num) hm1
  have h27 : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1 := by
    zify [hm1, hsig_ge, h27m] at heq ⊢; linarith only [heq]
  have hlt : 26 * sigma 1 (m ^ 2) < 27 * m ^ 2 := by
    zify [h27m] at h27 ⊢; linarith only [h27]
  have h1 : 26 * N * m ^ 2 ≤ D * (26 * sigma 1 (m ^ 2)) := by linarith only [hL]
  have h2 : D * (26 * sigma 1 (m ^ 2)) < D * (27 * m ^ 2) := Nat.mul_lt_mul_of_pos_left hlt hD
  have h3 : 27 * D * m ^ 2 ≤ 26 * N * m ^ 2 := Nat.mul_le_mul_right (m ^ 2) hND
  linarith only [h1, h2, h3]

private lemma elim_upper27 {m N D : ℕ} (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hm0 : m ≠ 0) (hDm : D < m ^ 2)
    (hU : D * sigma 1 (m ^ 2) ≤ N * m ^ 2) (hND : 26 * N < 27 * D) : False := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  have hm1 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm_pos
  have hsig_ge : m ^ 2 ≤ sigma 1 (m ^ 2) := self_le_sigma_one (pow_ne_zero 2 hm0)
  have h27m : 1 ≤ 27 * m ^ 2 := Nat.mul_pos (by norm_num) hm1
  have h27 : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1 := by
    zify [hm1, hsig_ge, h27m] at heq ⊢; linarith only [heq]
  have h1 : D * (26 * sigma 1 (m ^ 2)) ≤ 26 * N * m ^ 2 := by linarith only [hU]
  have h2 : 26 * N * m ^ 2 + m ^ 2 ≤ 27 * D * m ^ 2 := by
    calc 26 * N * m ^ 2 + m ^ 2 = (26 * N + 1) * m ^ 2 := by ring
      _ ≤ 27 * D * m ^ 2 := Nat.mul_le_mul_right (m ^ 2) hND
  have h3 : D * (26 * sigma 1 (m ^ 2)) + D = 27 * D * m ^ 2 := by
    rw [h27]; zify [h27m]; ring
  linarith only [h1, h2, h3, hDm]

private lemma elim_upper_m7 {m p1 p2 p3 p4 p5 p6 p7 q1 q2 q3 q4 q5 q6 q7 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (h45 : p4 < p5) (h56 : p5 < p6) (h67 : p6 < p7)
    (hpf : m.primeFactors = {p1, p2, p3, p4, p5, p6, p7})
    (hq1 : 1 < q1) (hq2 : 1 < q2) (hq3 : 1 < q3) (hq4 : 1 < q4)
    (hq5 : 1 < q5) (hq6 : 1 < q6) (hq7 : 1 < q7)
    (hle1 : q1 ≤ p1) (hle2 : q2 ≤ p2) (hle3 : q3 ≤ p3) (hle4 : q4 ≤ p4)
    (hle5 : q5 ≤ p5) (hle6 : q6 ≤ p6) (hle7 : q7 ≤ p7)
    (hrat : 26 * (q1 * q2 * q3 * q4 * q5 * q6 * q7) <
      27 * ((q1 - 1) * (q2 - 1) * (q3 - 1) * (q4 - 1) * (q5 - 1) * (q6 - 1) * (q7 - 1))) :
    False := by
  obtain ⟨hmsq, hs0⟩ := factor_m7 hm0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 h12 h23 h34 h45 h56 h67 hpf
  have hm_ge : ∀ {p : ℕ}, p.Prime → p ∈ m.primeFactors → 1 ≤ m.factorization p := fun hp hm =>
    (hp.dvd_iff_one_le_factorization hm0).mp (Nat.dvd_of_mem_primeFactors hm)
  have he1 : 1 ≤ m.factorization p1 := hm_ge hp1 (by rw [hpf]; simp)
  have he2 : 1 ≤ m.factorization p2 := hm_ge hp2 (by rw [hpf]; simp)
  have he3 : 1 ≤ m.factorization p3 := hm_ge hp3 (by rw [hpf]; simp)
  have he4 : 1 ≤ m.factorization p4 := hm_ge hp4 (by rw [hpf]; simp)
  have he5 : 1 ≤ m.factorization p5 := hm_ge hp5 (by rw [hpf]; simp)
  have he6 : 1 ≤ m.factorization p6 := hm_ge hp6 (by rw [hpf]; simp)
  have he7 : 1 ≤ m.factorization p7 := hm_ge hp7 (by rw [hpf]; simp)
  have hu1 := up_mono (e := m.factorization p1) hp1 hq1 hle1
  have hu2 := up_mono (e := m.factorization p2) hp2 hq2 hle2
  have hu3 := up_mono (e := m.factorization p3) hp3 hq3 hle3
  have hu4 := up_mono (e := m.factorization p4) hp4 hq4 hle4
  have hu5 := up_mono (e := m.factorization p5) hp5 hq5 hle5
  have hu6 := up_mono (e := m.factorization p6) hp6 hq6 hle6
  have hu7 := up_mono (e := m.factorization p7) hp7 hq7 hle7
  have hU := up_step (up_step (up_step (up_step (up_step (up_step hu1 hu2) hu3) hu4) hu5) hu6) hu7
  rw [← hmsq, ← hs0] at hU
  have h1p : q1 - 1 < p1 ^ (2 * m.factorization p1) :=
    lt_of_lt_of_le (Nat.sub_lt (by omega) zero_lt_one)
      (le_trans hle1 (Nat.le_self_pow (by linarith only [he1]) p1))
  have h2p : q2 - 1 ≤ p2 ^ (2 * m.factorization p2) :=
    le_trans (Nat.sub_le q2 1) (le_trans hle2 (Nat.le_self_pow (by linarith only [he2]) p2))
  have h3p : q3 - 1 ≤ p3 ^ (2 * m.factorization p3) :=
    le_trans (Nat.sub_le q3 1) (le_trans hle3 (Nat.le_self_pow (by linarith only [he3]) p3))
  have h4p : q4 - 1 ≤ p4 ^ (2 * m.factorization p4) :=
    le_trans (Nat.sub_le q4 1) (le_trans hle4 (Nat.le_self_pow (by linarith only [he4]) p4))
  have h5p : q5 - 1 ≤ p5 ^ (2 * m.factorization p5) :=
    le_trans (Nat.sub_le q5 1) (le_trans hle5 (Nat.le_self_pow (by linarith only [he5]) p5))
  have h6p : q6 - 1 ≤ p6 ^ (2 * m.factorization p6) :=
    le_trans (Nat.sub_le q6 1) (le_trans hle6 (Nat.le_self_pow (by linarith only [he6]) p6))
  have h7p : q7 - 1 ≤ p7 ^ (2 * m.factorization p7) :=
    le_trans (Nat.sub_le q7 1) (le_trans hle7 (Nat.le_self_pow (by linarith only [he7]) p7))
  have hDm : (q1 - 1) * (q2 - 1) * (q3 - 1) * (q4 - 1) * (q5 - 1) * (q6 - 1) * (q7 - 1) < m ^ 2 := by
    rw [hmsq]
    exact Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le
      (Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le
        (Nat.mul_lt_mul_of_lt_of_le h1p h2p (pow_pos hp2.pos _))
        h3p (pow_pos hp3.pos _)) h4p (pow_pos hp4.pos _)) h5p (pow_pos hp5.pos _))
      h6p (pow_pos hp6.pos _)) h7p (pow_pos hp7.pos _)
  exact elim_upper27 heq hm0 hDm hU hrat

private lemma close_mono7 {m p1 p2 p3 p4 p5 p6 p7 n1 d1 n2 d2 n3 d3 n4 d4 n5 d5 n6 d6 : ℕ}
    (Nlo Mup : ℕ)
    (hm0 : m ≠ 0) (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (h45 : p4 < p5) (h56 : p5 < p6) (h67 : p6 < p7)
    (hpf : m.primeFactors = {p1, p2, p3, p4, p5, p6, p7})
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hd3 : 0 < d3) (hd4 : 0 < d4) (hd5 : 0 < d5) (hd6 : 0 < d6)
    (hp1_1 : 1 < p1) (hp2_1 : 1 < p2) (hp3_1 : 1 < p3)
    (hp4_1 : 1 < p4) (hp5_1 : 1 < p5) (hp6_1 : 1 < p6) (hM1 : 1 < Mup)
    (hl1 : n1 * p1 ^ (2 * m.factorization p1) ≤ d1 * sigma 1 (p1 ^ (2 * m.factorization p1)))
    (hl2 : n2 * p2 ^ (2 * m.factorization p2) ≤ d2 * sigma 1 (p2 ^ (2 * m.factorization p2)))
    (hl3 : n3 * p3 ^ (2 * m.factorization p3) ≤ d3 * sigma 1 (p3 ^ (2 * m.factorization p3)))
    (hl4 : n4 * p4 ^ (2 * m.factorization p4) ≤ d4 * sigma 1 (p4 ^ (2 * m.factorization p4)))
    (hl5 : n5 * p5 ^ (2 * m.factorization p5) ≤ d5 * sigma 1 (p5 ^ (2 * m.factorization p5)))
    (hl6 : n6 * p6 ^ (2 * m.factorization p6) ≤ d6 * sigma 1 (p6 ^ (2 * m.factorization p6)))
    (hsplit : p7 ≤ Nlo ∨ Mup ≤ p7)
    (hr_lo : 27 * (d1 * d2 * d3 * d4 * d5 * d6 * Nlo ^ 2) ≤
      26 * (n1 * n2 * n3 * n4 * n5 * n6 * (Nlo ^ 2 + Nlo + 1)))
    (hr_up : 26 * (p1 * p2 * p3 * p4 * p5 * p6 * Mup) <
      27 * ((p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1) * (Mup - 1))) :
    False := by
  obtain ⟨hmsq, hs0⟩ := factor_m7 hm0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 h12 h23 h34 h45 h56 h67 hpf
  have hm_ge : ∀ {p : ℕ}, p.Prime → p ∈ m.primeFactors → 1 ≤ m.factorization p := fun hp hm =>
    (hp.dvd_iff_one_le_factorization hm0).mp (Nat.dvd_of_mem_primeFactors hm)
  have he7 : 1 ≤ m.factorization p7 := hm_ge hp7 (by rw [hpf]; simp)
  rcases hsplit with hlo | hup
  · have hl7 := lo_mono hp7 he7 hlo
    have hL := lo_step (lo_step (lo_step (lo_step (lo_step (lo_step hl1 hl2) hl3) hl4) hl5) hl6) hl7
    rw [← hmsq, ← hs0] at hL
    have hNlo : 0 < Nlo := lt_of_lt_of_le hp7.pos hlo
    exact elim_lower27 (by positivity) heq hm0 hL hr_lo
  · exact elim_upper_m7 hm0 heq hp1 hp2 hp3 hp4 hp5 hp6 hp7 h12 h23 h34 h45 h56 h67 hpf
      hp1_1 hp2_1 hp3_1 hp4_1 hp5_1 hp6_1 hM1 le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl hup hr_up

private lemma odd_ge_of_gt {a b : ℕ} (h : a < b) (ha : a % 2 = 1) (hb : b % 2 = 1) : a + 2 ≤ b := by
  omega

private lemma gap_173_179 {q : ℕ} (hq : q.Prime) : q ≤ 173 ∨ 179 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_179_181 {q : ℕ} (hq : q.Prime) : q ≤ 179 ∨ 181 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_181_191 {q : ℕ} (hq : q.Prime) : q ≤ 181 ∨ 191 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_191_193 {q : ℕ} (hq : q.Prime) : q ≤ 191 ∨ 193 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_193_197 {q : ℕ} (hq : q.Prime) : q ≤ 193 ∨ 197 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_197_199 {q : ℕ} (hq : q.Prime) : q ≤ 197 ∨ 199 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_199_211 {q : ℕ} (hq : q.Prime) : q ≤ 199 ∨ 211 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_211_223 {q : ℕ} (hq : q.Prime) : q ≤ 211 ∨ 223 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_223_227 {q : ℕ} (hq : q.Prime) : q ≤ 223 ∨ 227 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_227_229 {q : ℕ} (hq : q.Prime) : q ≤ 227 ∨ 229 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_229_233 {q : ℕ} (hq : q.Prime) : q ≤ 229 ∨ 233 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_233_239 {q : ℕ} (hq : q.Prime) : q ≤ 233 ∨ 239 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_239_241 {q : ℕ} (hq : q.Prime) : q ≤ 239 ∨ 241 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_241_251 {q : ℕ} (hq : q.Prime) : q ≤ 241 ∨ 251 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_251_257 {q : ℕ} (hq : q.Prime) : q ≤ 251 ∨ 257 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_257_263 {q : ℕ} (hq : q.Prime) : q ≤ 257 ∨ 263 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_263_269 {q : ℕ} (hq : q.Prime) : q ≤ 263 ∨ 269 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_277_281 {q : ℕ} (hq : q.Prime) : q ≤ 277 ∨ 281 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_281_283 {q : ℕ} (hq : q.Prime) : q ≤ 281 ∨ 283 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_283_293 {q : ℕ} (hq : q.Prime) : q ≤ 283 ∨ 293 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_293_307 {q : ℕ} (hq : q.Prime) : q ≤ 293 ∨ 307 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma primes_165_179 {q : ℕ} (h1 : 165 ≤ q) (h2 : q ≤ 179) (hq : q.Prime) :
    q ∈ ({167, 173, 179} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_169_173 {q : ℕ} (h1 : 169 ≤ q) (h2 : q ≤ 173) (hq : q.Prime) :
    q ∈ ({173} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_169_181 {q : ℕ} (h1 : 169 ≤ q) (h2 : q ≤ 181) (hq : q.Prime) :
    q ∈ ({173, 179, 181} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_175_181 {q : ℕ} (h1 : 175 ≤ q) (h2 : q ≤ 181) (hq : q.Prime) :
    q ∈ ({179, 181} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_175_193 {q : ℕ} (h1 : 175 ≤ q) (h2 : q ≤ 193) (hq : q.Prime) :
    q ∈ ({179, 181, 191, 193} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_181_181 {q : ℕ} (h1 : 181 ≤ q) (h2 : q ≤ 181) (_hq : q.Prime) :
    q ∈ ({181} : Finset ℕ) := by
  rw [Nat.le_antisymm h2 h1]; simp

private lemma primes_181_191 {q : ℕ} (h1 : 181 ≤ q) (h2 : q ≤ 191) (hq : q.Prime) :
    q ∈ ({181, 191} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_181_193 {q : ℕ} (h1 : 181 ≤ q) (h2 : q ≤ 193) (hq : q.Prime) :
    q ∈ ({181, 191, 193} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_181_199 {q : ℕ} (h1 : 181 ≤ q) (h2 : q ≤ 199) (hq : q.Prime) :
    q ∈ ({181, 191, 193, 197, 199} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_183_191 {q : ℕ} (h1 : 183 ≤ q) (h2 : q ≤ 191) (hq : q.Prime) :
    q ∈ ({191} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_183_193 {q : ℕ} (h1 : 183 ≤ q) (h2 : q ≤ 193) (hq : q.Prime) :
    q ∈ ({191, 193} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_183_197 {q : ℕ} (h1 : 183 ≤ q) (h2 : q ≤ 197) (hq : q.Prime) :
    q ∈ ({191, 193, 197} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_183_199 {q : ℕ} (h1 : 183 ≤ q) (h2 : q ≤ 199) (hq : q.Prime) :
    q ∈ ({191, 193, 197, 199} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_183_206 {q : ℕ} (h1 : 183 ≤ q) (h2 : q ≤ 206) (hq : q.Prime) :
    q ∈ ({191, 193, 197, 199} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_207_229 {q : ℕ} (h1 : 207 ≤ q) (h2 : q ≤ 229) (hq : q.Prime) :
    q ∈ ({211, 223, 227, 229} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_183_229 {q : ℕ} (h1 : 183 ≤ q) (h2 : q ≤ 229) (hq : q.Prime) :
    q ∈ ({191, 193, 197, 199, 211, 223, 227, 229} : Finset ℕ) := by
  by_cases hm : q ≤ 206
  · have h := primes_183_206 h1 hm hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]
  · have h := primes_207_229 (by linarith only [hm]) h2 hq; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, eq_self_iff_true]

private lemma primes_193_193 {q : ℕ} (h1 : 193 ≤ q) (h2 : q ≤ 193) (_hq : q.Prime) :
    q ∈ ({193} : Finset ℕ) := by
  rw [Nat.le_antisymm h2 h1]; simp

private lemma primes_193_197 {q : ℕ} (h1 : 193 ≤ q) (h2 : q ≤ 197) (hq : q.Prime) :
    q ∈ ({193, 197} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_193_199 {q : ℕ} (h1 : 193 ≤ q) (h2 : q ≤ 199) (hq : q.Prime) :
    q ∈ ({193, 197, 199} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_193_211 {q : ℕ} (h1 : 193 ≤ q) (h2 : q ≤ 211) (hq : q.Prime) :
    q ∈ ({193, 197, 199, 211} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_195_197 {q : ℕ} (h1 : 195 ≤ q) (h2 : q ≤ 197) (hq : q.Prime) :
    q ∈ ({197} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_195_199 {q : ℕ} (h1 : 195 ≤ q) (h2 : q ≤ 199) (hq : q.Prime) :
    q ∈ ({197, 199} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_195_211 {q : ℕ} (h1 : 195 ≤ q) (h2 : q ≤ 211) (hq : q.Prime) :
    q ∈ ({197, 199, 211} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_199_199 {q : ℕ} (h1 : 199 ≤ q) (h2 : q ≤ 199) (_hq : q.Prime) :
    q ∈ ({199} : Finset ℕ) := by
  rw [Nat.le_antisymm h2 h1]; simp

private lemma primes_199_211 {q : ℕ} (h1 : 199 ≤ q) (h2 : q ≤ 211) (hq : q.Prime) :
    q ∈ ({199, 211} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma primes_201_211 {q : ℕ} (h1 : 201 ≤ q) (h2 : q ≤ 211) (hq : q.Prime) :
    q ∈ ({211} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

private lemma lo_base1 {m p : ℕ} (hm0 : m ≠ 0) (hp : p.Prime) (hd : p ∣ m) :
    (p ^ 2 + p + 1) * p ^ (2 * m.factorization p) ≤ p ^ 2 * sigma 1 (p ^ (2 * m.factorization p)) := by
  have he1 : 1 ≤ m.factorization p := (hp.dvd_iff_one_le_factorization hm0).mp hd
  simpa only [add_assoc, add_comm 1 p] using lo_mono hp he1 (le_refl p)

private lemma lo_163_3 {m : ℕ} (hm0 : m ≠ 0) (hd : 163 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) :
    18871143464293 * 163 ^ (2 * m.factorization 163) ≤ 18755369578009 * sigma 1 (163 ^ (2 * m.factorization 163)) := by
  have hsq : 163 ^ 2 ∣ m := hm3 163 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 163 := ((by norm_num : Nat.Prime 163).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 163 := by
    by_contra hlt
    have heqk : m.factorization 163 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 31 ∣ sigma 1 (163 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 163), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 31 (by norm_num) (by norm_num) (by have : NeZero 31 := ⟨by norm_num⟩; decide) (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 163) he3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_179_2 {m : ℕ} (hm0 : m ≠ 0) (hd : 179 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) :
    1032393241 * 179 ^ (2 * m.factorization 179) ≤ 1026625681 * sigma 1 (179 ^ (2 * m.factorization 179)) := by
  have hsq : 179 ^ 2 ∣ m := hm7 179 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 179 := ((by norm_num : Nat.Prime 179).pow_dvd_iff_le_factorization hm0).mp hsq
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 179) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_181_5 {m : ℕ} (hm0 : m ≠ 0) (hd : 181 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) :
    37948255718327680635911 * 181 ^ (2 * m.factorization 181) ≤ 37738596846955704499801 * sigma 1 (181 ^ (2 * m.factorization 181)) := by
  have hsq : 181 ^ 2 ∣ m := hm3 181 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 181 := ((by norm_num : Nat.Prime 181).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 181 := by
    by_contra hlt
    have heqk : m.factorization 181 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (181 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 181), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 5 (by norm_num) (by norm_num) (by have : NeZero 5 := ⟨by norm_num⟩; decide) (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 181 := by
    by_contra hlt
    have heqk : m.factorization 181 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 29 ∣ sigma 1 (181 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 181), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 29 (by norm_num) (by norm_num) (by have : NeZero 29 := ⟨by norm_num⟩; decide) (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 181 := by
    by_contra hlt
    have heqk : m.factorization 181 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (181 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 181), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs3 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 181) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_191_5 {m : ℕ} (hm0 : m ≠ 0) (hd : 191 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) :
    64955127378814706256961 * 191 ^ (2 * m.factorization 191) ≤ 64615048177878503606401 * sigma 1 (191 ^ (2 * m.factorization 191)) := by
  have hsq : 191 ^ 2 ∣ m := hm7 191 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 191 := ((by norm_num : Nat.Prime 191).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 191 := by
    by_contra hlt
    have heqk : m.factorization 191 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (191 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 191), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 5 (by norm_num) (by norm_num) (by have : NeZero 5 := ⟨by norm_num⟩; decide) (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 191 := by
    by_contra hlt
    have heqk : m.factorization 191 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 127 ∣ sigma 1 (191 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 191), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 127 (by norm_num) (by norm_num) euler_bad_127 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 191 := by
    by_contra hlt
    have heqk : m.factorization 191 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 7 ∣ sigma 1 (191 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 191), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 7 (by norm_num) (by norm_num) (by have : NeZero 7 := ⟨by norm_num⟩; decide) (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 191) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_193_2 {m : ℕ} (hm0 : m ≠ 0) (hd : 193 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) :
    1394714501 * 193 ^ (2 * m.factorization 193) ≤ 1387488001 * sigma 1 (193 ^ (2 * m.factorization 193)) := by
  have hsq : 193 ^ 2 ∣ m := hm3 193 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 193 := ((by norm_num : Nat.Prime 193).pow_dvd_iff_le_factorization hm0).mp hsq
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 193) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_197_2 {m : ℕ} (hm0 : m ≠ 0) (hd : 197 ∣ m)
    (_hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) :
    1513822861 * 197 ^ (2 * m.factorization 197) ≤ 1506138481 * sigma 1 (197 ^ (2 * m.factorization 197)) := by
  have he1 : 1 ≤ m.factorization 197 := ((by norm_num : Nat.Prime 197).dvd_iff_one_le_factorization hm0).mp hd
  have he2 : 2 ≤ m.factorization 197 := by
    by_contra hlt
    have heqk : m.factorization 197 = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he1
    have hdiv : 19 ∣ sigma 1 (197 ^ (2 * 1)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 197), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 19 (by norm_num) (by norm_num) (by have : NeZero 19 := ⟨by norm_num⟩; decide) (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 197) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_199_2 {m : ℕ} (hm0 : m ≠ 0) (hd : 199 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) :
    1576159601 * 199 ^ (2 * m.factorization 199) ≤ 1568239201 * sigma 1 (199 ^ (2 * m.factorization 199)) := by
  have hsq : 199 ^ 2 ∣ m := hm3 199 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 199 := ((by norm_num : Nat.Prime 199).pow_dvd_iff_le_factorization hm0).mp hsq
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 199) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_211_5 {m : ℕ} (hm0 : m ≠ 0) (hd : 211 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) :
    175746916309386111838061 * 211 ^ (2 * m.factorization 211) ≤ 174913992535407978606601 * sigma 1 (211 ^ (2 * m.factorization 211)) := by
  have hsq : 211 ^ 2 ∣ m := hm3 211 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 211 := ((by norm_num : Nat.Prime 211).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 211 := by
    by_contra hlt
    have heqk : m.factorization 211 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 5 ∣ sigma 1 (211 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 211), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 5 (by norm_num) (by norm_num) (by have : NeZero 5 := ⟨by norm_num⟩; decide) (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 211 := by
    by_contra hlt
    have heqk : m.factorization 211 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 7 ∣ sigma 1 (211 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 211), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 7 (by norm_num) (by norm_num) (by have : NeZero 7 := ⟨by norm_num⟩; decide) (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 211 := by
    by_contra hlt
    have heqk : m.factorization 211 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (211 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 211), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs3 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 211) he5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_223_7 {m : ℕ} (hm0 : m ≠ 0) (hd : 223 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) :
    755474780694158749482954144546273 * 223 ^ (2 * m.factorization 223) ≤ 752087001408534719216214439862209 * sigma 1 (223 ^ (2 * m.factorization 223)) := by
  have hsq : 223 ^ 2 ∣ m := hm3 223 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 223 := ((by norm_num : Nat.Prime 223).pow_dvd_iff_le_factorization hm0).mp hsq
  have he3 : 3 ≤ m.factorization 223 := by
    by_contra hlt
    have heqk : m.factorization 223 = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he2
    have hdiv : 41 ∣ sigma 1 (223 ^ (2 * 2)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 223), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 41 (by norm_num) (by norm_num) (by have : NeZero 41 := ⟨by norm_num⟩; decide) (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he4 : 4 ≤ m.factorization 223 := by
    by_contra hlt
    have heqk : m.factorization 223 = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he3
    have hdiv : 29 ∣ sigma 1 (223 ^ (2 * 3)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 223), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 29 (by norm_num) (by norm_num) (by have : NeZero 29 := ⟨by norm_num⟩; decide) (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he5 : 5 ≤ m.factorization 223 := by
    by_contra hlt
    have heqk : m.factorization 223 = 4 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he4
    have hdiv : 3 ∣ sigma 1 (223 ^ (2 * 4)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 223), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs3 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he6 : 6 ≤ m.factorization 223 := by
    by_contra hlt
    have heqk : m.factorization 223 = 5 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he5
    have hdiv : 67 ∣ sigma 1 (223 ^ (2 * 5)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 223), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 67 (by norm_num) (by norm_num) (by have : NeZero 67 := ⟨by norm_num⟩; decide) (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have he7 : 7 ≤ m.factorization 223 := by
    by_contra hlt
    have heqk : m.factorization 223 = 6 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) he6
    have hdiv : 79 ∣ sigma 1 (223 ^ (2 * 6)) := by
      rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 223), Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    exact hs_e 79 (by norm_num) (by norm_num) euler_bad_79 (dvd_sigma_of_factorization_eq hm0 (by norm_num) heqk hdiv)
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 223) he7
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma lo_229_2 {m : ℕ} (hm0 : m ≠ 0) (hd : 229 ∣ m)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (_hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (_heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (_hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (_hs3 : ¬ 3 ∣ sigma 1 (m ^ 2)) :
    2762120141 * 229 ^ (2 * m.factorization 229) ≤ 2750058481 * sigma 1 (229 ^ (2 * m.factorization 229)) := by
  have hsq : 229 ^ 2 ∣ m := hm3 229 (by norm_num) hd (by norm_num)
  have he2 : 2 ≤ m.factorization 229 := ((by norm_num : Nat.Prime 229).pow_dvd_iff_le_factorization hm0).mp hsq
  have h := sigma_p2e_lower (by norm_num : Nat.Prime 229) he2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h ⊢; exact h

private lemma elim_167_173_179_181_191 {m p6 p7 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h56 : 191 < p6) (h67 : p6 < p7)
    (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp6_o : p6 % 2 = 1) (hp7_o : p7 % 2 = 1)
    (h1d : 167 ∣ m) (h2d : 173 ∣ m) (h3d : 179 ∣ m) (h4d : 181 ∣ m) (h5d : 191 ∣ m) (h6d : p6 ∣ m)
    (hpf : m.primeFactors = {167, 173, 179, 181, 191, p6, p7}) : False := by
  by_cases h6_cut : 211 ≤ p6
  · have h7_cut : 223 ≤ p7 := (gap_211_223 hp7).resolve_left (not_le_of_gt (lt_of_le_of_lt h6_cut h67))
    exact elim_upper_m7 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 hp7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 h67 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl le_rfl h6_cut h7_cut (by norm_num)
  · have hlo : 193 ≤ p6 := odd_ge_of_gt h56 (by decide) hp6_o
    have hhi : p6 ≤ 199 := (gap_199_211 hp6).resolve_right h6_cut
    have hlist := primes_193_199 hlo hhi hp6
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl
    ·
      have hl1 := lo_base1 hm0 (by norm_num) h1d
      have hl2 := lo_base1 hm0 (by norm_num) h2d
      have hl3 := lo_179_2 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_181_5 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_191_5 hm0 h5d hm3 hm7 heq hs_e hs3
      have hl6 := lo_193_2 hm0 h6d hm3 hm7 heq hs_e hs3
      exact close_mono7 229 233 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp7
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h67 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 hl6 (gap_229_233 hp7) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_base1 hm0 (by norm_num) h1d
      have hl2 := lo_base1 hm0 (by norm_num) h2d
      have hl3 := lo_179_2 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_181_5 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_191_5 hm0 h5d hm3 hm7 heq hs_e hs3
      have hl6 := lo_197_2 hm0 h6d hm3 hm7 heq hs_e hs3
      exact close_mono7 223 227 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp7
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h67 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 hl6 (gap_223_227 hp7) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_base1 hm0 (by norm_num) h1d
      have hl2 := lo_base1 hm0 (by norm_num) h2d
      have hl3 := lo_179_2 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_181_5 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_191_5 hm0 h5d hm3 hm7 heq hs_e hs3
      have hl6 := lo_199_2 hm0 h6d hm3 hm7 heq hs_e hs3
      exact close_mono7 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp7
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h67 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 hl6 (gap_211_223 hp7) (by norm_num) (by norm_num)

private lemma elim_167_173_179_181_193 {m p6 p7 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h56 : 193 < p6) (h67 : p6 < p7)
    (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp6_o : p6 % 2 = 1) (hp7_o : p7 % 2 = 1)
    (h1d : 167 ∣ m) (h2d : 173 ∣ m) (h3d : 179 ∣ m) (h4d : 181 ∣ m) (h5d : 193 ∣ m) (h6d : p6 ∣ m)
    (hpf : m.primeFactors = {167, 173, 179, 181, 193, p6, p7}) : False := by
  by_cases h6_cut : 211 ≤ p6
  · have h7_cut : 223 ≤ p7 := (gap_211_223 hp7).resolve_left (not_le_of_gt (lt_of_le_of_lt h6_cut h67))
    exact elim_upper_m7 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 hp7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 h67 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl le_rfl h6_cut h7_cut (by norm_num)
  · have hlo : 195 ≤ p6 := odd_ge_of_gt h56 (by decide) hp6_o
    have hhi : p6 ≤ 199 := (gap_199_211 hp6).resolve_right h6_cut
    have hlist := primes_195_199 hlo hhi hp6
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl
    ·
      have hl1 := lo_base1 hm0 (by norm_num) h1d
      have hl2 := lo_base1 hm0 (by norm_num) h2d
      have hl3 := lo_179_2 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_181_5 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_193_2 hm0 h5d hm3 hm7 heq hs_e hs3
      have hl6 := lo_197_2 hm0 h6d hm3 hm7 heq hs_e hs3
      exact close_mono7 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp7
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h67 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 hl6 (gap_211_223 hp7) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_base1 hm0 (by norm_num) h1d
      have hl2 := lo_base1 hm0 (by norm_num) h2d
      have hl3 := lo_179_2 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_181_5 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_193_2 hm0 h5d hm3 hm7 heq hs_e hs3
      have hl6 := lo_199_2 hm0 h6d hm3 hm7 heq hs_e hs3
      exact close_mono7 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp7
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h67 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 hl6 (gap_211_223 hp7) (by norm_num) (by norm_num)

private lemma elim_167_173_179_181_197 {m p6 p7 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h56 : 197 < p6) (h67 : p6 < p7)
    (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp6_o : p6 % 2 = 1) (hp7_o : p7 % 2 = 1)
    (h1d : 167 ∣ m) (h2d : 173 ∣ m) (h3d : 179 ∣ m) (h4d : 181 ∣ m) (h5d : 197 ∣ m) (h6d : p6 ∣ m)
    (hpf : m.primeFactors = {167, 173, 179, 181, 197, p6, p7}) : False := by
  by_cases h6_cut : 211 ≤ p6
  · have h7_cut : 223 ≤ p7 := (gap_211_223 hp7).resolve_left (not_le_of_gt (lt_of_le_of_lt h6_cut h67))
    exact elim_upper_m7 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 hp7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 h67 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl le_rfl h6_cut h7_cut (by norm_num)
  · have hlo : 199 ≤ p6 := odd_ge_of_gt h56 (by decide) hp6_o
    have hhi : p6 ≤ 199 := (gap_199_211 hp6).resolve_right h6_cut
    have hlist := primes_199_199 hlo hhi hp6
    simp only [Finset.mem_singleton] at hlist
    subst hlist
    have hl1 := lo_base1 hm0 (by norm_num) h1d
    have hl2 := lo_base1 hm0 (by norm_num) h2d
    have hl3 := lo_179_2 hm0 h3d hm3 hm7 heq hs_e hs3
    have hl4 := lo_181_5 hm0 h4d hm3 hm7 heq hs_e hs3
    have hl5 := lo_197_2 hm0 h5d hm3 hm7 heq hs_e hs3
    have hl6 := lo_199_2 hm0 h6d hm3 hm7 heq hs_e hs3
    exact close_mono7 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp7
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h67 hpf
      (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hl1 hl2 hl3 hl4 hl5 hl6 (gap_211_223 hp7) (by norm_num) (by norm_num)

private lemma elim_167_173_179_181 {m p5 p6 p7 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h45 : 181 < p5) (h56 : p5 < p6) (h67 : p6 < p7)
    (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1) (hp7_o : p7 % 2 = 1)
    (h1d : 167 ∣ m) (h2d : 173 ∣ m) (h3d : 179 ∣ m) (h4d : 181 ∣ m) (h5d : p5 ∣ m) (h6d : p6 ∣ m)
    (hpf : m.primeFactors = {167, 173, 179, 181, p5, p6, p7}) : False := by
  by_cases h5_cut : 199 ≤ p5
  · have h6_cut : 211 ≤ p6 := (gap_199_211 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    have h7_cut : 223 ≤ p7 := (gap_211_223 hp7).resolve_left (not_le_of_gt (lt_of_le_of_lt h6_cut h67))
    exact elim_upper_m7 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 hp7 (by norm_num) (by norm_num) (by norm_num) h45 h56 h67 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut h7_cut (by norm_num)
  · have hlo : 183 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have hhi : p5 ≤ 197 := (gap_197_199 hp5).resolve_right h5_cut
    have hlist := primes_183_197 hlo hhi hp5
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl
    · exact elim_167_173_179_181_191 hm0 hm3 hm7 heq hs_e hs3 h56 h67 hp6 hp7 hp6_o hp7_o h1d h2d h3d h4d h5d h6d hpf
    · exact elim_167_173_179_181_193 hm0 hm3 hm7 heq hs_e hs3 h56 h67 hp6 hp7 hp6_o hp7_o h1d h2d h3d h4d h5d h6d hpf
    · exact elim_167_173_179_181_197 hm0 hm3 hm7 heq hs_e hs3 h56 h67 hp6 hp7 hp6_o hp7_o h1d h2d h3d h4d h5d h6d hpf

private lemma elim_167_173_179_191_193 {m p6 p7 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h56 : 193 < p6) (h67 : p6 < p7)
    (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp6_o : p6 % 2 = 1) (hp7_o : p7 % 2 = 1)
    (h1d : 167 ∣ m) (h2d : 173 ∣ m) (h3d : 179 ∣ m) (h4d : 191 ∣ m) (h5d : 193 ∣ m) (h6d : p6 ∣ m)
    (hpf : m.primeFactors = {167, 173, 179, 191, 193, p6, p7}) : False := by
  by_cases h6_cut : 199 ≤ p6
  · have h7_cut : 211 ≤ p7 := (gap_199_211 hp7).resolve_left (not_le_of_gt (lt_of_le_of_lt h6_cut h67))
    exact elim_upper_m7 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 hp7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 h67 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl le_rfl h6_cut h7_cut (by norm_num)
  · have hlo : 195 ≤ p6 := odd_ge_of_gt h56 (by decide) hp6_o
    have hhi : p6 ≤ 197 := (gap_197_199 hp6).resolve_right h6_cut
    have hlist := primes_195_197 hlo hhi hp6
    simp only [Finset.mem_singleton] at hlist
    subst hlist
    have hl1 := lo_base1 hm0 (by norm_num) h1d
    have hl2 := lo_base1 hm0 (by norm_num) h2d
    have hl3 := lo_179_2 hm0 h3d hm3 hm7 heq hs_e hs3
    have hl4 := lo_191_5 hm0 h4d hm3 hm7 heq hs_e hs3
    have hl5 := lo_193_2 hm0 h5d hm3 hm7 heq hs_e hs3
    have hl6 := lo_197_2 hm0 h6d hm3 hm7 heq hs_e hs3
    exact close_mono7 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp7
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h67 hpf
      (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hl1 hl2 hl3 hl4 hl5 hl6 (gap_199_211 hp7) (by norm_num) (by norm_num)

private lemma elim_167_173_179_191 {m p5 p6 p7 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h45 : 191 < p5) (h56 : p5 < p6) (h67 : p6 < p7)
    (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1) (hp7_o : p7 % 2 = 1)
    (h1d : 167 ∣ m) (h2d : 173 ∣ m) (h3d : 179 ∣ m) (h4d : 191 ∣ m) (h5d : p5 ∣ m) (h6d : p6 ∣ m)
    (hpf : m.primeFactors = {167, 173, 179, 191, p5, p6, p7}) : False := by
  by_cases h5_cut : 197 ≤ p5
  · have h6_cut : 199 ≤ p6 := (gap_197_199 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    have h7_cut : 211 ≤ p7 := (gap_199_211 hp7).resolve_left (not_le_of_gt (lt_of_le_of_lt h6_cut h67))
    exact elim_upper_m7 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 hp7 (by norm_num) (by norm_num) (by norm_num) h45 h56 h67 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut h7_cut (by norm_num)
  · have hlo : 193 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have hhi : p5 ≤ 193 := (gap_193_197 hp5).resolve_right h5_cut
    have hlist := primes_193_193 hlo hhi hp5
    simp only [Finset.mem_singleton] at hlist
    subst hlist
    exact elim_167_173_179_191_193 hm0 hm3 hm7 heq hs_e hs3 h56 h67 hp6 hp7 hp6_o hp7_o h1d h2d h3d h4d h5d h6d hpf

private lemma elim_167_173_179 {m p4 p5 p6 p7 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 179 < p4) (h45 : p4 < p5) (h56 : p5 < p6) (h67 : p6 < p7)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1) (hp7_o : p7 % 2 = 1)
    (h1d : 167 ∣ m) (h2d : 173 ∣ m) (h3d : 179 ∣ m) (h4d : p4 ∣ m) (h5d : p5 ∣ m) (h6d : p6 ∣ m)
    (hpf : m.primeFactors = {167, 173, 179, p4, p5, p6, p7}) : False := by
  by_cases h4_cut : 193 ≤ p4
  · have h5_cut : 197 ≤ p5 := (gap_193_197 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    have h6_cut : 199 ≤ p6 := (gap_197_199 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    have h7_cut : 211 ≤ p7 := (gap_199_211 hp7).resolve_left (not_le_of_gt (lt_of_le_of_lt h6_cut h67))
    exact elim_upper_m7 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 hp6 hp7 (by norm_num) (by norm_num) h34 h45 h56 h67 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut h6_cut h7_cut (by norm_num)
  · have hlo : 181 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 191 := (gap_191_193 hp4).resolve_right h4_cut
    have hlist := primes_181_191 hlo hhi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl
    · exact elim_167_173_179_181 hm0 hm3 hm7 heq hs_e hs3 h45 h56 h67 hp5 hp6 hp7 hp5_o hp6_o hp7_o h1d h2d h3d h4d h5d h6d hpf
    · exact elim_167_173_179_191 hm0 hm3 hm7 heq hs_e hs3 h45 h56 h67 hp5 hp6 hp7 hp5_o hp6_o hp7_o h1d h2d h3d h4d h5d h6d hpf

private lemma elim_167_173_181_191_193 {m p6 p7 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h56 : 193 < p6) (h67 : p6 < p7)
    (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp6_o : p6 % 2 = 1) (hp7_o : p7 % 2 = 1)
    (h1d : 167 ∣ m) (h2d : 173 ∣ m) (h3d : 181 ∣ m) (h4d : 191 ∣ m) (h5d : 193 ∣ m) (h6d : p6 ∣ m)
    (hpf : m.primeFactors = {167, 173, 181, 191, 193, p6, p7}) : False := by
  by_cases h6_cut : 199 ≤ p6
  · have h7_cut : 211 ≤ p7 := (gap_199_211 hp7).resolve_left (not_le_of_gt (lt_of_le_of_lt h6_cut h67))
    exact elim_upper_m7 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 hp7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 h67 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl le_rfl h6_cut h7_cut (by norm_num)
  · have hlo : 195 ≤ p6 := odd_ge_of_gt h56 (by decide) hp6_o
    have hhi : p6 ≤ 197 := (gap_197_199 hp6).resolve_right h6_cut
    have hlist := primes_195_197 hlo hhi hp6
    simp only [Finset.mem_singleton] at hlist
    subst hlist
    have hl1 := lo_base1 hm0 (by norm_num) h1d
    have hl2 := lo_base1 hm0 (by norm_num) h2d
    have hl3 := lo_181_5 hm0 h3d hm3 hm7 heq hs_e hs3
    have hl4 := lo_191_5 hm0 h4d hm3 hm7 heq hs_e hs3
    have hl5 := lo_193_2 hm0 h5d hm3 hm7 heq hs_e hs3
    have hl6 := lo_197_2 hm0 h6d hm3 hm7 heq hs_e hs3
    exact close_mono7 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp7
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h67 hpf
      (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hl1 hl2 hl3 hl4 hl5 hl6 (gap_199_211 hp7) (by norm_num) (by norm_num)

private lemma elim_167_173_181_191 {m p5 p6 p7 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h45 : 191 < p5) (h56 : p5 < p6) (h67 : p6 < p7)
    (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1) (hp7_o : p7 % 2 = 1)
    (h1d : 167 ∣ m) (h2d : 173 ∣ m) (h3d : 181 ∣ m) (h4d : 191 ∣ m) (h5d : p5 ∣ m) (h6d : p6 ∣ m)
    (hpf : m.primeFactors = {167, 173, 181, 191, p5, p6, p7}) : False := by
  by_cases h5_cut : 197 ≤ p5
  · have h6_cut : 199 ≤ p6 := (gap_197_199 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    have h7_cut : 211 ≤ p7 := (gap_199_211 hp7).resolve_left (not_le_of_gt (lt_of_le_of_lt h6_cut h67))
    exact elim_upper_m7 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 hp7 (by norm_num) (by norm_num) (by norm_num) h45 h56 h67 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut h7_cut (by norm_num)
  · have hlo : 193 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have hhi : p5 ≤ 193 := (gap_193_197 hp5).resolve_right h5_cut
    have hlist := primes_193_193 hlo hhi hp5
    simp only [Finset.mem_singleton] at hlist
    subst hlist
    exact elim_167_173_181_191_193 hm0 hm3 hm7 heq hs_e hs3 h56 h67 hp6 hp7 hp6_o hp7_o h1d h2d h3d h4d h5d h6d hpf

private lemma elim_167_173_181 {m p4 p5 p6 p7 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 181 < p4) (h45 : p4 < p5) (h56 : p5 < p6) (h67 : p6 < p7)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1) (hp7_o : p7 % 2 = 1)
    (h1d : 167 ∣ m) (h2d : 173 ∣ m) (h3d : 181 ∣ m) (h4d : p4 ∣ m) (h5d : p5 ∣ m) (h6d : p6 ∣ m)
    (hpf : m.primeFactors = {167, 173, 181, p4, p5, p6, p7}) : False := by
  by_cases h4_cut : 193 ≤ p4
  · have h5_cut : 197 ≤ p5 := (gap_193_197 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    have h6_cut : 199 ≤ p6 := (gap_197_199 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    have h7_cut : 211 ≤ p7 := (gap_199_211 hp7).resolve_left (not_le_of_gt (lt_of_le_of_lt h6_cut h67))
    exact elim_upper_m7 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 hp6 hp7 (by norm_num) (by norm_num) h34 h45 h56 h67 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut h6_cut h7_cut (by norm_num)
  · have hlo : 183 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 191 := (gap_191_193 hp4).resolve_right h4_cut
    have hlist := primes_183_191 hlo hhi hp4
    simp only [Finset.mem_singleton] at hlist
    subst hlist
    exact elim_167_173_181_191 hm0 hm3 hm7 heq hs_e hs3 h45 h56 h67 hp5 hp6 hp7 hp5_o hp6_o hp7_o h1d h2d h3d h4d h5d h6d hpf

private lemma elim_167_173 {m p3 p4 p5 p6 p7 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 173 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6) (h67 : p6 < p7)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1) (hp7_o : p7 % 2 = 1)
    (h1d : 167 ∣ m) (h2d : 173 ∣ m) (h3d : p3 ∣ m) (h4d : p4 ∣ m) (h5d : p5 ∣ m) (h6d : p6 ∣ m)
    (hpf : m.primeFactors = {167, 173, p3, p4, p5, p6, p7}) : False := by
  by_cases h3_cut : 191 ≤ p3
  · have h4_cut : 193 ≤ p4 := (gap_191_193 hp4).resolve_left (not_le_of_gt (lt_of_le_of_lt h3_cut h34))
    have h5_cut : 197 ≤ p5 := (gap_193_197 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    have h6_cut : 199 ≤ p6 := (gap_197_199 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    have h7_cut : 211 ≤ p7 := (gap_199_211 hp7).resolve_left (not_le_of_gt (lt_of_le_of_lt h6_cut h67))
    exact elim_upper_m7 hm0 heq (by norm_num) (by norm_num) hp3 hp4 hp5 hp6 hp7 (by norm_num) h23 h34 h45 h56 h67 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h3_cut h4_cut h5_cut h6_cut h7_cut (by norm_num)
  · have hlo : 175 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hhi : p3 ≤ 181 := (gap_181_191 hp3).resolve_right h3_cut
    have hlist := primes_175_181 hlo hhi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl
    · exact elim_167_173_179 hm0 hm3 hm7 heq hs_e hs3 h34 h45 h56 h67 hp4 hp5 hp6 hp7 hp4_o hp5_o hp6_o hp7_o h1d h2d h3d h4d h5d h6d hpf
    · exact elim_167_173_181 hm0 hm3 hm7 heq hs_e hs3 h34 h45 h56 h67 hp4 hp5 hp6 hp7 hp4_o hp5_o hp6_o hp7_o h1d h2d h3d h4d h5d h6d hpf

private lemma elim_167 {m p2 p3 p4 p5 p6 p7 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h12 : 167 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6) (h67 : p6 < p7)
    (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp2_o : p2 % 2 = 1) (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1) (hp7_o : p7 % 2 = 1)
    (h1d : 167 ∣ m) (h2d : p2 ∣ m) (h3d : p3 ∣ m) (h4d : p4 ∣ m) (h5d : p5 ∣ m) (h6d : p6 ∣ m)
    (hpf : m.primeFactors = {167, p2, p3, p4, p5, p6, p7}) : False := by
  by_cases h2_cut : 179 ≤ p2
  · have h3_cut : 181 ≤ p3 := (gap_179_181 hp3).resolve_left (not_le_of_gt (lt_of_le_of_lt h2_cut h23))
    have h4_cut : 191 ≤ p4 := (gap_181_191 hp4).resolve_left (not_le_of_gt (lt_of_le_of_lt h3_cut h34))
    have h5_cut : 193 ≤ p5 := (gap_191_193 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    have h6_cut : 197 ≤ p6 := (gap_193_197 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    have h7_cut : 199 ≤ p7 := (gap_197_199 hp7).resolve_left (not_le_of_gt (lt_of_le_of_lt h6_cut h67))
    exact elim_upper_m7 hm0 heq (by norm_num) hp2 hp3 hp4 hp5 hp6 hp7 h12 h23 h34 h45 h56 h67 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl h2_cut h3_cut h4_cut h5_cut h6_cut h7_cut (by norm_num)
  · have hlo : 169 ≤ p2 := odd_ge_of_gt h12 (by decide) hp2_o
    have hhi : p2 ≤ 173 := (gap_173_179 hp2).resolve_right h2_cut
    have hlist := primes_169_173 hlo hhi hp2
    simp only [Finset.mem_singleton] at hlist
    subst hlist
    exact elim_167_173 hm0 hm3 hm7 heq hs_e hs3 h23 h34 h45 h56 h67 hp3 hp4 hp5 hp6 hp7 hp3_o hp4_o hp5_o hp6_o hp7_o h1d h2d h3d h4d h5d h6d hpf

private lemma elim_163_167_173_179_181 {m p6 p7 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h56 : 181 < p6) (h67 : p6 < p7)
    (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp6_o : p6 % 2 = 1) (hp7_o : p7 % 2 = 1)
    (h1d : 163 ∣ m) (h2d : 167 ∣ m) (h3d : 173 ∣ m) (h4d : 179 ∣ m) (h5d : 181 ∣ m) (h6d : p6 ∣ m)
    (hpf : m.primeFactors = {163, 167, 173, 179, 181, p6, p7}) : False := by
  by_cases h6_cut : 233 ≤ p6
  · have h7_cut : 239 ≤ p7 := (gap_233_239 hp7).resolve_left (not_le_of_gt (lt_of_le_of_lt h6_cut h67))
    exact elim_upper_m7 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 hp7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 h67 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl le_rfl h6_cut h7_cut (by norm_num)
  · have hlo : 183 ≤ p6 := odd_ge_of_gt h56 (by decide) hp6_o
    have hhi : p6 ≤ 229 := (gap_229_233 hp6).resolve_right h6_cut
    have hlist := primes_183_229 hlo hhi hp6
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    ·
      have hl1 := lo_163_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_base1 hm0 (by norm_num) h2d
      have hl3 := lo_base1 hm0 (by norm_num) h3d
      have hl4 := lo_179_2 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_181_5 hm0 h5d hm3 hm7 heq hs_e hs3
      have hl6 := lo_191_5 hm0 h6d hm3 hm7 heq hs_e hs3
      exact close_mono7 293 307 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp7
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h67 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 hl6 (gap_293_307 hp7) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_163_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_base1 hm0 (by norm_num) h2d
      have hl3 := lo_base1 hm0 (by norm_num) h3d
      have hl4 := lo_179_2 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_181_5 hm0 h5d hm3 hm7 heq hs_e hs3
      have hl6 := lo_193_2 hm0 h6d hm3 hm7 heq hs_e hs3
      exact close_mono7 283 293 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp7
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h67 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 hl6 (gap_283_293 hp7) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_163_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_base1 hm0 (by norm_num) h2d
      have hl3 := lo_base1 hm0 (by norm_num) h3d
      have hl4 := lo_179_2 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_181_5 hm0 h5d hm3 hm7 heq hs_e hs3
      have hl6 := lo_197_2 hm0 h6d hm3 hm7 heq hs_e hs3
      exact close_mono7 281 283 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp7
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h67 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 hl6 (gap_281_283 hp7) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_163_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_base1 hm0 (by norm_num) h2d
      have hl3 := lo_base1 hm0 (by norm_num) h3d
      have hl4 := lo_179_2 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_181_5 hm0 h5d hm3 hm7 heq hs_e hs3
      have hl6 := lo_199_2 hm0 h6d hm3 hm7 heq hs_e hs3
      exact close_mono7 277 281 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp7
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h67 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 hl6 (gap_277_281 hp7) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_163_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_base1 hm0 (by norm_num) h2d
      have hl3 := lo_base1 hm0 (by norm_num) h3d
      have hl4 := lo_179_2 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_181_5 hm0 h5d hm3 hm7 heq hs_e hs3
      have hl6 := lo_211_5 hm0 h6d hm3 hm7 heq hs_e hs3
      exact close_mono7 257 263 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp7
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h67 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 hl6 (gap_257_263 hp7) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_163_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_base1 hm0 (by norm_num) h2d
      have hl3 := lo_base1 hm0 (by norm_num) h3d
      have hl4 := lo_179_2 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_181_5 hm0 h5d hm3 hm7 heq hs_e hs3
      have hl6 := lo_223_7 hm0 h6d hm3 hm7 heq hs_e hs3
      exact close_mono7 241 251 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp7
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h67 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 hl6 (gap_241_251 hp7) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_163_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_base1 hm0 (by norm_num) h2d
      have hl3 := lo_base1 hm0 (by norm_num) h3d
      have hl4 := lo_179_2 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_181_5 hm0 h5d hm3 hm7 heq hs_e hs3
      have hl6 := lo_base1 hm0 (by norm_num) h6d
      exact close_mono7 233 239 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp7
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h67 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 hl6 (gap_233_239 hp7) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_163_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_base1 hm0 (by norm_num) h2d
      have hl3 := lo_base1 hm0 (by norm_num) h3d
      have hl4 := lo_179_2 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_181_5 hm0 h5d hm3 hm7 heq hs_e hs3
      have hl6 := lo_229_2 hm0 h6d hm3 hm7 heq hs_e hs3
      exact close_mono7 233 239 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp7
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h67 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 hl6 (gap_233_239 hp7) (by norm_num) (by norm_num)

private lemma elim_163_167_173_179_191 {m p6 p7 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h56 : 191 < p6) (h67 : p6 < p7)
    (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp6_o : p6 % 2 = 1) (hp7_o : p7 % 2 = 1)
    (h1d : 163 ∣ m) (h2d : 167 ∣ m) (h3d : 173 ∣ m) (h4d : 179 ∣ m) (h5d : 191 ∣ m) (h6d : p6 ∣ m)
    (hpf : m.primeFactors = {163, 167, 173, 179, 191, p6, p7}) : False := by
  by_cases h6_cut : 223 ≤ p6
  · have h7_cut : 227 ≤ p7 := (gap_223_227 hp7).resolve_left (not_le_of_gt (lt_of_le_of_lt h6_cut h67))
    exact elim_upper_m7 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 hp7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 h67 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl le_rfl h6_cut h7_cut (by norm_num)
  · have hlo : 193 ≤ p6 := odd_ge_of_gt h56 (by decide) hp6_o
    have hhi : p6 ≤ 211 := (gap_211_223 hp6).resolve_right h6_cut
    have hlist := primes_193_211 hlo hhi hp6
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl
    ·
      have hl1 := lo_163_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_base1 hm0 (by norm_num) h2d
      have hl3 := lo_base1 hm0 (by norm_num) h3d
      have hl4 := lo_179_2 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_191_5 hm0 h5d hm3 hm7 heq hs_e hs3
      have hl6 := lo_193_2 hm0 h6d hm3 hm7 heq hs_e hs3
      exact close_mono7 263 269 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp7
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h67 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 hl6 (gap_263_269 hp7) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_163_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_base1 hm0 (by norm_num) h2d
      have hl3 := lo_base1 hm0 (by norm_num) h3d
      have hl4 := lo_179_2 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_191_5 hm0 h5d hm3 hm7 heq hs_e hs3
      have hl6 := lo_197_2 hm0 h6d hm3 hm7 heq hs_e hs3
      exact close_mono7 257 263 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp7
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h67 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 hl6 (gap_257_263 hp7) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_163_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_base1 hm0 (by norm_num) h2d
      have hl3 := lo_base1 hm0 (by norm_num) h3d
      have hl4 := lo_179_2 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_191_5 hm0 h5d hm3 hm7 heq hs_e hs3
      have hl6 := lo_199_2 hm0 h6d hm3 hm7 heq hs_e hs3
      exact close_mono7 257 263 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp7
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h67 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 hl6 (gap_257_263 hp7) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_163_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_base1 hm0 (by norm_num) h2d
      have hl3 := lo_base1 hm0 (by norm_num) h3d
      have hl4 := lo_179_2 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_191_5 hm0 h5d hm3 hm7 heq hs_e hs3
      have hl6 := lo_211_5 hm0 h6d hm3 hm7 heq hs_e hs3
      exact close_mono7 239 241 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp7
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h67 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 hl6 (gap_239_241 hp7) (by norm_num) (by norm_num)

private lemma elim_163_167_173_179_193 {m p6 p7 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h56 : 193 < p6) (h67 : p6 < p7)
    (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp6_o : p6 % 2 = 1) (hp7_o : p7 % 2 = 1)
    (h1d : 163 ∣ m) (h2d : 167 ∣ m) (h3d : 173 ∣ m) (h4d : 179 ∣ m) (h5d : 193 ∣ m) (h6d : p6 ∣ m)
    (hpf : m.primeFactors = {163, 167, 173, 179, 193, p6, p7}) : False := by
  by_cases h6_cut : 223 ≤ p6
  · have h7_cut : 227 ≤ p7 := (gap_223_227 hp7).resolve_left (not_le_of_gt (lt_of_le_of_lt h6_cut h67))
    exact elim_upper_m7 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 hp7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 h67 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl le_rfl h6_cut h7_cut (by norm_num)
  · have hlo : 195 ≤ p6 := odd_ge_of_gt h56 (by decide) hp6_o
    have hhi : p6 ≤ 211 := (gap_211_223 hp6).resolve_right h6_cut
    have hlist := primes_195_211 hlo hhi hp6
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl
    ·
      have hl1 := lo_163_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_base1 hm0 (by norm_num) h2d
      have hl3 := lo_base1 hm0 (by norm_num) h3d
      have hl4 := lo_179_2 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_193_2 hm0 h5d hm3 hm7 heq hs_e hs3
      have hl6 := lo_197_2 hm0 h6d hm3 hm7 heq hs_e hs3
      exact close_mono7 257 263 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp7
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h67 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 hl6 (gap_257_263 hp7) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_163_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_base1 hm0 (by norm_num) h2d
      have hl3 := lo_base1 hm0 (by norm_num) h3d
      have hl4 := lo_179_2 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_193_2 hm0 h5d hm3 hm7 heq hs_e hs3
      have hl6 := lo_199_2 hm0 h6d hm3 hm7 heq hs_e hs3
      exact close_mono7 251 257 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp7
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h67 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 hl6 (gap_251_257 hp7) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_163_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_base1 hm0 (by norm_num) h2d
      have hl3 := lo_base1 hm0 (by norm_num) h3d
      have hl4 := lo_179_2 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_193_2 hm0 h5d hm3 hm7 heq hs_e hs3
      have hl6 := lo_211_5 hm0 h6d hm3 hm7 heq hs_e hs3
      exact close_mono7 233 239 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp7
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h67 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 hl6 (gap_233_239 hp7) (by norm_num) (by norm_num)

private lemma elim_163_167_173_179_197 {m p6 p7 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h56 : 197 < p6) (h67 : p6 < p7)
    (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp6_o : p6 % 2 = 1) (hp7_o : p7 % 2 = 1)
    (h1d : 163 ∣ m) (h2d : 167 ∣ m) (h3d : 173 ∣ m) (h4d : 179 ∣ m) (h5d : 197 ∣ m) (h6d : p6 ∣ m)
    (hpf : m.primeFactors = {163, 167, 173, 179, 197, p6, p7}) : False := by
  by_cases h6_cut : 223 ≤ p6
  · have h7_cut : 227 ≤ p7 := (gap_223_227 hp7).resolve_left (not_le_of_gt (lt_of_le_of_lt h6_cut h67))
    exact elim_upper_m7 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 hp7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 h67 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl le_rfl h6_cut h7_cut (by norm_num)
  · have hlo : 199 ≤ p6 := odd_ge_of_gt h56 (by decide) hp6_o
    have hhi : p6 ≤ 211 := (gap_211_223 hp6).resolve_right h6_cut
    have hlist := primes_199_211 hlo hhi hp6
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl
    ·
      have hl1 := lo_163_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_base1 hm0 (by norm_num) h2d
      have hl3 := lo_base1 hm0 (by norm_num) h3d
      have hl4 := lo_179_2 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_197_2 hm0 h5d hm3 hm7 heq hs_e hs3
      have hl6 := lo_199_2 hm0 h6d hm3 hm7 heq hs_e hs3
      exact close_mono7 241 251 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp7
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h67 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 hl6 (gap_241_251 hp7) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_163_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_base1 hm0 (by norm_num) h2d
      have hl3 := lo_base1 hm0 (by norm_num) h3d
      have hl4 := lo_179_2 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_197_2 hm0 h5d hm3 hm7 heq hs_e hs3
      have hl6 := lo_211_5 hm0 h6d hm3 hm7 heq hs_e hs3
      exact close_mono7 229 233 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp7
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h67 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 hl6 (gap_229_233 hp7) (by norm_num) (by norm_num)

private lemma elim_163_167_173_179_199 {m p6 p7 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h56 : 199 < p6) (h67 : p6 < p7)
    (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp6_o : p6 % 2 = 1) (hp7_o : p7 % 2 = 1)
    (h1d : 163 ∣ m) (h2d : 167 ∣ m) (h3d : 173 ∣ m) (h4d : 179 ∣ m) (h5d : 199 ∣ m) (h6d : p6 ∣ m)
    (hpf : m.primeFactors = {163, 167, 173, 179, 199, p6, p7}) : False := by
  by_cases h6_cut : 223 ≤ p6
  · have h7_cut : 227 ≤ p7 := (gap_223_227 hp7).resolve_left (not_le_of_gt (lt_of_le_of_lt h6_cut h67))
    exact elim_upper_m7 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 hp7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 h67 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl le_rfl h6_cut h7_cut (by norm_num)
  · have hlo : 201 ≤ p6 := odd_ge_of_gt h56 (by decide) hp6_o
    have hhi : p6 ≤ 211 := (gap_211_223 hp6).resolve_right h6_cut
    have hlist := primes_201_211 hlo hhi hp6
    simp only [Finset.mem_singleton] at hlist
    subst hlist
    have hl1 := lo_163_3 hm0 h1d hm3 hm7 heq hs_e hs3
    have hl2 := lo_base1 hm0 (by norm_num) h2d
    have hl3 := lo_base1 hm0 (by norm_num) h3d
    have hl4 := lo_179_2 hm0 h4d hm3 hm7 heq hs_e hs3
    have hl5 := lo_199_2 hm0 h5d hm3 hm7 heq hs_e hs3
    have hl6 := lo_211_5 hm0 h6d hm3 hm7 heq hs_e hs3
    exact close_mono7 227 229 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp7
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h67 hpf
      (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hl1 hl2 hl3 hl4 hl5 hl6 (gap_227_229 hp7) (by norm_num) (by norm_num)

private lemma elim_163_167_173_179 {m p5 p6 p7 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h45 : 179 < p5) (h56 : p5 < p6) (h67 : p6 < p7)
    (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1) (hp7_o : p7 % 2 = 1)
    (h1d : 163 ∣ m) (h2d : 167 ∣ m) (h3d : 173 ∣ m) (h4d : 179 ∣ m) (h5d : p5 ∣ m) (h6d : p6 ∣ m)
    (hpf : m.primeFactors = {163, 167, 173, 179, p5, p6, p7}) : False := by
  by_cases h5_cut : 211 ≤ p5
  · have h6_cut : 223 ≤ p6 := (gap_211_223 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    have h7_cut : 227 ≤ p7 := (gap_223_227 hp7).resolve_left (not_le_of_gt (lt_of_le_of_lt h6_cut h67))
    exact elim_upper_m7 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 hp7 (by norm_num) (by norm_num) (by norm_num) h45 h56 h67 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut h7_cut (by norm_num)
  · have hlo : 181 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have hhi : p5 ≤ 199 := (gap_199_211 hp5).resolve_right h5_cut
    have hlist := primes_181_199 hlo hhi hp5
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl | rfl
    · exact elim_163_167_173_179_181 hm0 hm3 hm7 heq hs_e hs3 h56 h67 hp6 hp7 hp6_o hp7_o h1d h2d h3d h4d h5d h6d hpf
    · exact elim_163_167_173_179_191 hm0 hm3 hm7 heq hs_e hs3 h56 h67 hp6 hp7 hp6_o hp7_o h1d h2d h3d h4d h5d h6d hpf
    · exact elim_163_167_173_179_193 hm0 hm3 hm7 heq hs_e hs3 h56 h67 hp6 hp7 hp6_o hp7_o h1d h2d h3d h4d h5d h6d hpf
    · exact elim_163_167_173_179_197 hm0 hm3 hm7 heq hs_e hs3 h56 h67 hp6 hp7 hp6_o hp7_o h1d h2d h3d h4d h5d h6d hpf
    · exact elim_163_167_173_179_199 hm0 hm3 hm7 heq hs_e hs3 h56 h67 hp6 hp7 hp6_o hp7_o h1d h2d h3d h4d h5d h6d hpf

private lemma elim_163_167_173_181_191 {m p6 p7 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h56 : 191 < p6) (h67 : p6 < p7)
    (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp6_o : p6 % 2 = 1) (hp7_o : p7 % 2 = 1)
    (h1d : 163 ∣ m) (h2d : 167 ∣ m) (h3d : 173 ∣ m) (h4d : 181 ∣ m) (h5d : 191 ∣ m) (h6d : p6 ∣ m)
    (hpf : m.primeFactors = {163, 167, 173, 181, 191, p6, p7}) : False := by
  by_cases h6_cut : 223 ≤ p6
  · have h7_cut : 227 ≤ p7 := (gap_223_227 hp7).resolve_left (not_le_of_gt (lt_of_le_of_lt h6_cut h67))
    exact elim_upper_m7 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 hp7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 h67 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl le_rfl h6_cut h7_cut (by norm_num)
  · have hlo : 193 ≤ p6 := odd_ge_of_gt h56 (by decide) hp6_o
    have hhi : p6 ≤ 211 := (gap_211_223 hp6).resolve_right h6_cut
    have hlist := primes_193_211 hlo hhi hp6
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl
    ·
      have hl1 := lo_163_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_base1 hm0 (by norm_num) h2d
      have hl3 := lo_base1 hm0 (by norm_num) h3d
      have hl4 := lo_181_5 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_191_5 hm0 h5d hm3 hm7 heq hs_e hs3
      have hl6 := lo_193_2 hm0 h6d hm3 hm7 heq hs_e hs3
      exact close_mono7 263 269 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp7
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h67 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 hl6 (gap_263_269 hp7) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_163_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_base1 hm0 (by norm_num) h2d
      have hl3 := lo_base1 hm0 (by norm_num) h3d
      have hl4 := lo_181_5 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_191_5 hm0 h5d hm3 hm7 heq hs_e hs3
      have hl6 := lo_197_2 hm0 h6d hm3 hm7 heq hs_e hs3
      exact close_mono7 251 257 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp7
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h67 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 hl6 (gap_251_257 hp7) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_163_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_base1 hm0 (by norm_num) h2d
      have hl3 := lo_base1 hm0 (by norm_num) h3d
      have hl4 := lo_181_5 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_191_5 hm0 h5d hm3 hm7 heq hs_e hs3
      have hl6 := lo_199_2 hm0 h6d hm3 hm7 heq hs_e hs3
      exact close_mono7 251 257 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp7
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h67 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 hl6 (gap_251_257 hp7) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_163_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_base1 hm0 (by norm_num) h2d
      have hl3 := lo_base1 hm0 (by norm_num) h3d
      have hl4 := lo_181_5 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_191_5 hm0 h5d hm3 hm7 heq hs_e hs3
      have hl6 := lo_211_5 hm0 h6d hm3 hm7 heq hs_e hs3
      exact close_mono7 233 239 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp7
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h67 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 hl6 (gap_233_239 hp7) (by norm_num) (by norm_num)

private lemma elim_163_167_173_181_193 {m p6 p7 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h56 : 193 < p6) (h67 : p6 < p7)
    (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp6_o : p6 % 2 = 1) (hp7_o : p7 % 2 = 1)
    (h1d : 163 ∣ m) (h2d : 167 ∣ m) (h3d : 173 ∣ m) (h4d : 181 ∣ m) (h5d : 193 ∣ m) (h6d : p6 ∣ m)
    (hpf : m.primeFactors = {163, 167, 173, 181, 193, p6, p7}) : False := by
  by_cases h6_cut : 223 ≤ p6
  · have h7_cut : 227 ≤ p7 := (gap_223_227 hp7).resolve_left (not_le_of_gt (lt_of_le_of_lt h6_cut h67))
    exact elim_upper_m7 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 hp7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 h67 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl le_rfl h6_cut h7_cut (by norm_num)
  · have hlo : 195 ≤ p6 := odd_ge_of_gt h56 (by decide) hp6_o
    have hhi : p6 ≤ 211 := (gap_211_223 hp6).resolve_right h6_cut
    have hlist := primes_195_211 hlo hhi hp6
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl
    ·
      have hl1 := lo_163_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_base1 hm0 (by norm_num) h2d
      have hl3 := lo_base1 hm0 (by norm_num) h3d
      have hl4 := lo_181_5 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_193_2 hm0 h5d hm3 hm7 heq hs_e hs3
      have hl6 := lo_197_2 hm0 h6d hm3 hm7 heq hs_e hs3
      exact close_mono7 251 257 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp7
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h67 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 hl6 (gap_251_257 hp7) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_163_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_base1 hm0 (by norm_num) h2d
      have hl3 := lo_base1 hm0 (by norm_num) h3d
      have hl4 := lo_181_5 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_193_2 hm0 h5d hm3 hm7 heq hs_e hs3
      have hl6 := lo_199_2 hm0 h6d hm3 hm7 heq hs_e hs3
      exact close_mono7 241 251 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp7
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h67 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 hl6 (gap_241_251 hp7) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_163_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_base1 hm0 (by norm_num) h2d
      have hl3 := lo_base1 hm0 (by norm_num) h3d
      have hl4 := lo_181_5 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_193_2 hm0 h5d hm3 hm7 heq hs_e hs3
      have hl6 := lo_211_5 hm0 h6d hm3 hm7 heq hs_e hs3
      exact close_mono7 233 239 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp7
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h67 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 hl6 (gap_233_239 hp7) (by norm_num) (by norm_num)

private lemma elim_163_167_173_181_197 {m p6 p7 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h56 : 197 < p6) (h67 : p6 < p7)
    (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp6_o : p6 % 2 = 1) (hp7_o : p7 % 2 = 1)
    (h1d : 163 ∣ m) (h2d : 167 ∣ m) (h3d : 173 ∣ m) (h4d : 181 ∣ m) (h5d : 197 ∣ m) (h6d : p6 ∣ m)
    (hpf : m.primeFactors = {163, 167, 173, 181, 197, p6, p7}) : False := by
  by_cases h6_cut : 223 ≤ p6
  · have h7_cut : 227 ≤ p7 := (gap_223_227 hp7).resolve_left (not_le_of_gt (lt_of_le_of_lt h6_cut h67))
    exact elim_upper_m7 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 hp7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 h67 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl le_rfl h6_cut h7_cut (by norm_num)
  · have hlo : 199 ≤ p6 := odd_ge_of_gt h56 (by decide) hp6_o
    have hhi : p6 ≤ 211 := (gap_211_223 hp6).resolve_right h6_cut
    have hlist := primes_199_211 hlo hhi hp6
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl
    ·
      have hl1 := lo_163_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_base1 hm0 (by norm_num) h2d
      have hl3 := lo_base1 hm0 (by norm_num) h3d
      have hl4 := lo_181_5 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_197_2 hm0 h5d hm3 hm7 heq hs_e hs3
      have hl6 := lo_199_2 hm0 h6d hm3 hm7 heq hs_e hs3
      exact close_mono7 241 251 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp7
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h67 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 hl6 (gap_241_251 hp7) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_163_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_base1 hm0 (by norm_num) h2d
      have hl3 := lo_base1 hm0 (by norm_num) h3d
      have hl4 := lo_181_5 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_197_2 hm0 h5d hm3 hm7 heq hs_e hs3
      have hl6 := lo_211_5 hm0 h6d hm3 hm7 heq hs_e hs3
      exact close_mono7 227 229 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp7
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h67 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 hl6 (gap_227_229 hp7) (by norm_num) (by norm_num)

private lemma elim_163_167_173_181_199 {m p6 p7 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h56 : 199 < p6) (h67 : p6 < p7)
    (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp6_o : p6 % 2 = 1) (hp7_o : p7 % 2 = 1)
    (h1d : 163 ∣ m) (h2d : 167 ∣ m) (h3d : 173 ∣ m) (h4d : 181 ∣ m) (h5d : 199 ∣ m) (h6d : p6 ∣ m)
    (hpf : m.primeFactors = {163, 167, 173, 181, 199, p6, p7}) : False := by
  by_cases h6_cut : 223 ≤ p6
  · have h7_cut : 227 ≤ p7 := (gap_223_227 hp7).resolve_left (not_le_of_gt (lt_of_le_of_lt h6_cut h67))
    exact elim_upper_m7 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 hp7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 h67 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl le_rfl h6_cut h7_cut (by norm_num)
  · have hlo : 201 ≤ p6 := odd_ge_of_gt h56 (by decide) hp6_o
    have hhi : p6 ≤ 211 := (gap_211_223 hp6).resolve_right h6_cut
    have hlist := primes_201_211 hlo hhi hp6
    simp only [Finset.mem_singleton] at hlist
    subst hlist
    have hl1 := lo_163_3 hm0 h1d hm3 hm7 heq hs_e hs3
    have hl2 := lo_base1 hm0 (by norm_num) h2d
    have hl3 := lo_base1 hm0 (by norm_num) h3d
    have hl4 := lo_181_5 hm0 h4d hm3 hm7 heq hs_e hs3
    have hl5 := lo_199_2 hm0 h5d hm3 hm7 heq hs_e hs3
    have hl6 := lo_211_5 hm0 h6d hm3 hm7 heq hs_e hs3
    exact close_mono7 223 227 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp7
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h67 hpf
      (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hl1 hl2 hl3 hl4 hl5 hl6 (gap_223_227 hp7) (by norm_num) (by norm_num)

private lemma elim_163_167_173_181 {m p5 p6 p7 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h45 : 181 < p5) (h56 : p5 < p6) (h67 : p6 < p7)
    (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1) (hp7_o : p7 % 2 = 1)
    (h1d : 163 ∣ m) (h2d : 167 ∣ m) (h3d : 173 ∣ m) (h4d : 181 ∣ m) (h5d : p5 ∣ m) (h6d : p6 ∣ m)
    (hpf : m.primeFactors = {163, 167, 173, 181, p5, p6, p7}) : False := by
  by_cases h5_cut : 211 ≤ p5
  · have h6_cut : 223 ≤ p6 := (gap_211_223 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    have h7_cut : 227 ≤ p7 := (gap_223_227 hp7).resolve_left (not_le_of_gt (lt_of_le_of_lt h6_cut h67))
    exact elim_upper_m7 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 hp7 (by norm_num) (by norm_num) (by norm_num) h45 h56 h67 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut h7_cut (by norm_num)
  · have hlo : 183 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have hhi : p5 ≤ 199 := (gap_199_211 hp5).resolve_right h5_cut
    have hlist := primes_183_199 hlo hhi hp5
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl
    · exact elim_163_167_173_181_191 hm0 hm3 hm7 heq hs_e hs3 h56 h67 hp6 hp7 hp6_o hp7_o h1d h2d h3d h4d h5d h6d hpf
    · exact elim_163_167_173_181_193 hm0 hm3 hm7 heq hs_e hs3 h56 h67 hp6 hp7 hp6_o hp7_o h1d h2d h3d h4d h5d h6d hpf
    · exact elim_163_167_173_181_197 hm0 hm3 hm7 heq hs_e hs3 h56 h67 hp6 hp7 hp6_o hp7_o h1d h2d h3d h4d h5d h6d hpf
    · exact elim_163_167_173_181_199 hm0 hm3 hm7 heq hs_e hs3 h56 h67 hp6 hp7 hp6_o hp7_o h1d h2d h3d h4d h5d h6d hpf

private lemma elim_163_167_173_191_193 {m p6 p7 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h56 : 193 < p6) (h67 : p6 < p7)
    (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp6_o : p6 % 2 = 1) (hp7_o : p7 % 2 = 1)
    (h1d : 163 ∣ m) (h2d : 167 ∣ m) (h3d : 173 ∣ m) (h4d : 191 ∣ m) (h5d : 193 ∣ m) (h6d : p6 ∣ m)
    (hpf : m.primeFactors = {163, 167, 173, 191, 193, p6, p7}) : False := by
  by_cases h6_cut : 211 ≤ p6
  · have h7_cut : 223 ≤ p7 := (gap_211_223 hp7).resolve_left (not_le_of_gt (lt_of_le_of_lt h6_cut h67))
    exact elim_upper_m7 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 hp7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 h67 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl le_rfl h6_cut h7_cut (by norm_num)
  · have hlo : 195 ≤ p6 := odd_ge_of_gt h56 (by decide) hp6_o
    have hhi : p6 ≤ 199 := (gap_199_211 hp6).resolve_right h6_cut
    have hlist := primes_195_199 hlo hhi hp6
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl
    ·
      have hl1 := lo_163_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_base1 hm0 (by norm_num) h2d
      have hl3 := lo_base1 hm0 (by norm_num) h3d
      have hl4 := lo_191_5 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_193_2 hm0 h5d hm3 hm7 heq hs_e hs3
      have hl6 := lo_197_2 hm0 h6d hm3 hm7 heq hs_e hs3
      exact close_mono7 233 239 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp7
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h67 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 hl6 (gap_233_239 hp7) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_163_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_base1 hm0 (by norm_num) h2d
      have hl3 := lo_base1 hm0 (by norm_num) h3d
      have hl4 := lo_191_5 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_193_2 hm0 h5d hm3 hm7 heq hs_e hs3
      have hl6 := lo_199_2 hm0 h6d hm3 hm7 heq hs_e hs3
      exact close_mono7 229 233 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp7
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h67 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 hl6 (gap_229_233 hp7) (by norm_num) (by norm_num)

private lemma elim_163_167_173_191_197 {m p6 p7 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h56 : 197 < p6) (h67 : p6 < p7)
    (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp6_o : p6 % 2 = 1) (hp7_o : p7 % 2 = 1)
    (h1d : 163 ∣ m) (h2d : 167 ∣ m) (h3d : 173 ∣ m) (h4d : 191 ∣ m) (h5d : 197 ∣ m) (h6d : p6 ∣ m)
    (hpf : m.primeFactors = {163, 167, 173, 191, 197, p6, p7}) : False := by
  by_cases h6_cut : 211 ≤ p6
  · have h7_cut : 223 ≤ p7 := (gap_211_223 hp7).resolve_left (not_le_of_gt (lt_of_le_of_lt h6_cut h67))
    exact elim_upper_m7 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 hp7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 h67 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl le_rfl h6_cut h7_cut (by norm_num)
  · have hlo : 199 ≤ p6 := odd_ge_of_gt h56 (by decide) hp6_o
    have hhi : p6 ≤ 199 := (gap_199_211 hp6).resolve_right h6_cut
    have hlist := primes_199_199 hlo hhi hp6
    simp only [Finset.mem_singleton] at hlist
    subst hlist
    have hl1 := lo_163_3 hm0 h1d hm3 hm7 heq hs_e hs3
    have hl2 := lo_base1 hm0 (by norm_num) h2d
    have hl3 := lo_base1 hm0 (by norm_num) h3d
    have hl4 := lo_191_5 hm0 h4d hm3 hm7 heq hs_e hs3
    have hl5 := lo_197_2 hm0 h5d hm3 hm7 heq hs_e hs3
    have hl6 := lo_199_2 hm0 h6d hm3 hm7 heq hs_e hs3
    exact close_mono7 227 229 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp7
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h67 hpf
      (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hl1 hl2 hl3 hl4 hl5 hl6 (gap_227_229 hp7) (by norm_num) (by norm_num)

private lemma elim_163_167_173_191 {m p5 p6 p7 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h45 : 191 < p5) (h56 : p5 < p6) (h67 : p6 < p7)
    (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1) (hp7_o : p7 % 2 = 1)
    (h1d : 163 ∣ m) (h2d : 167 ∣ m) (h3d : 173 ∣ m) (h4d : 191 ∣ m) (h5d : p5 ∣ m) (h6d : p6 ∣ m)
    (hpf : m.primeFactors = {163, 167, 173, 191, p5, p6, p7}) : False := by
  by_cases h5_cut : 199 ≤ p5
  · have h6_cut : 211 ≤ p6 := (gap_199_211 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    have h7_cut : 223 ≤ p7 := (gap_211_223 hp7).resolve_left (not_le_of_gt (lt_of_le_of_lt h6_cut h67))
    exact elim_upper_m7 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 hp7 (by norm_num) (by norm_num) (by norm_num) h45 h56 h67 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut h7_cut (by norm_num)
  · have hlo : 193 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have hhi : p5 ≤ 197 := (gap_197_199 hp5).resolve_right h5_cut
    have hlist := primes_193_197 hlo hhi hp5
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl
    · exact elim_163_167_173_191_193 hm0 hm3 hm7 heq hs_e hs3 h56 h67 hp6 hp7 hp6_o hp7_o h1d h2d h3d h4d h5d h6d hpf
    · exact elim_163_167_173_191_197 hm0 hm3 hm7 heq hs_e hs3 h56 h67 hp6 hp7 hp6_o hp7_o h1d h2d h3d h4d h5d h6d hpf

private lemma elim_163_167_173_193_197 {m p6 p7 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h56 : 197 < p6) (h67 : p6 < p7)
    (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp6_o : p6 % 2 = 1) (hp7_o : p7 % 2 = 1)
    (h1d : 163 ∣ m) (h2d : 167 ∣ m) (h3d : 173 ∣ m) (h4d : 193 ∣ m) (h5d : 197 ∣ m) (h6d : p6 ∣ m)
    (hpf : m.primeFactors = {163, 167, 173, 193, 197, p6, p7}) : False := by
  by_cases h6_cut : 211 ≤ p6
  · have h7_cut : 223 ≤ p7 := (gap_211_223 hp7).resolve_left (not_le_of_gt (lt_of_le_of_lt h6_cut h67))
    exact elim_upper_m7 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 hp7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 h67 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl le_rfl h6_cut h7_cut (by norm_num)
  · have hlo : 199 ≤ p6 := odd_ge_of_gt h56 (by decide) hp6_o
    have hhi : p6 ≤ 199 := (gap_199_211 hp6).resolve_right h6_cut
    have hlist := primes_199_199 hlo hhi hp6
    simp only [Finset.mem_singleton] at hlist
    subst hlist
    have hl1 := lo_163_3 hm0 h1d hm3 hm7 heq hs_e hs3
    have hl2 := lo_base1 hm0 (by norm_num) h2d
    have hl3 := lo_base1 hm0 (by norm_num) h3d
    have hl4 := lo_193_2 hm0 h4d hm3 hm7 heq hs_e hs3
    have hl5 := lo_197_2 hm0 h5d hm3 hm7 heq hs_e hs3
    have hl6 := lo_199_2 hm0 h6d hm3 hm7 heq hs_e hs3
    exact close_mono7 223 227 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp7
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h67 hpf
      (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hl1 hl2 hl3 hl4 hl5 hl6 (gap_223_227 hp7) (by norm_num) (by norm_num)

private lemma elim_163_167_173_193 {m p5 p6 p7 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h45 : 193 < p5) (h56 : p5 < p6) (h67 : p6 < p7)
    (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1) (hp7_o : p7 % 2 = 1)
    (h1d : 163 ∣ m) (h2d : 167 ∣ m) (h3d : 173 ∣ m) (h4d : 193 ∣ m) (h5d : p5 ∣ m) (h6d : p6 ∣ m)
    (hpf : m.primeFactors = {163, 167, 173, 193, p5, p6, p7}) : False := by
  by_cases h5_cut : 199 ≤ p5
  · have h6_cut : 211 ≤ p6 := (gap_199_211 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    have h7_cut : 223 ≤ p7 := (gap_211_223 hp7).resolve_left (not_le_of_gt (lt_of_le_of_lt h6_cut h67))
    exact elim_upper_m7 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 hp7 (by norm_num) (by norm_num) (by norm_num) h45 h56 h67 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut h7_cut (by norm_num)
  · have hlo : 195 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have hhi : p5 ≤ 197 := (gap_197_199 hp5).resolve_right h5_cut
    have hlist := primes_195_197 hlo hhi hp5
    simp only [Finset.mem_singleton] at hlist
    subst hlist
    exact elim_163_167_173_193_197 hm0 hm3 hm7 heq hs_e hs3 h56 h67 hp6 hp7 hp6_o hp7_o h1d h2d h3d h4d h5d h6d hpf

private lemma elim_163_167_173 {m p4 p5 p6 p7 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 173 < p4) (h45 : p4 < p5) (h56 : p5 < p6) (h67 : p6 < p7)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1) (hp7_o : p7 % 2 = 1)
    (h1d : 163 ∣ m) (h2d : 167 ∣ m) (h3d : 173 ∣ m) (h4d : p4 ∣ m) (h5d : p5 ∣ m) (h6d : p6 ∣ m)
    (hpf : m.primeFactors = {163, 167, 173, p4, p5, p6, p7}) : False := by
  by_cases h4_cut : 197 ≤ p4
  · have h5_cut : 199 ≤ p5 := (gap_197_199 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    have h6_cut : 211 ≤ p6 := (gap_199_211 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    have h7_cut : 223 ≤ p7 := (gap_211_223 hp7).resolve_left (not_le_of_gt (lt_of_le_of_lt h6_cut h67))
    exact elim_upper_m7 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 hp6 hp7 (by norm_num) (by norm_num) h34 h45 h56 h67 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut h6_cut h7_cut (by norm_num)
  · have hlo : 175 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 193 := (gap_193_197 hp4).resolve_right h4_cut
    have hlist := primes_175_193 hlo hhi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl
    · exact elim_163_167_173_179 hm0 hm3 hm7 heq hs_e hs3 h45 h56 h67 hp5 hp6 hp7 hp5_o hp6_o hp7_o h1d h2d h3d h4d h5d h6d hpf
    · exact elim_163_167_173_181 hm0 hm3 hm7 heq hs_e hs3 h45 h56 h67 hp5 hp6 hp7 hp5_o hp6_o hp7_o h1d h2d h3d h4d h5d h6d hpf
    · exact elim_163_167_173_191 hm0 hm3 hm7 heq hs_e hs3 h45 h56 h67 hp5 hp6 hp7 hp5_o hp6_o hp7_o h1d h2d h3d h4d h5d h6d hpf
    · exact elim_163_167_173_193 hm0 hm3 hm7 heq hs_e hs3 h45 h56 h67 hp5 hp6 hp7 hp5_o hp6_o hp7_o h1d h2d h3d h4d h5d h6d hpf

private lemma elim_163_167_179_181_191 {m p6 p7 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h56 : 191 < p6) (h67 : p6 < p7)
    (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp6_o : p6 % 2 = 1) (hp7_o : p7 % 2 = 1)
    (h1d : 163 ∣ m) (h2d : 167 ∣ m) (h3d : 179 ∣ m) (h4d : 181 ∣ m) (h5d : 191 ∣ m) (h6d : p6 ∣ m)
    (hpf : m.primeFactors = {163, 167, 179, 181, 191, p6, p7}) : False := by
  by_cases h6_cut : 223 ≤ p6
  · have h7_cut : 227 ≤ p7 := (gap_223_227 hp7).resolve_left (not_le_of_gt (lt_of_le_of_lt h6_cut h67))
    exact elim_upper_m7 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 hp7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 h67 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl le_rfl h6_cut h7_cut (by norm_num)
  · have hlo : 193 ≤ p6 := odd_ge_of_gt h56 (by decide) hp6_o
    have hhi : p6 ≤ 211 := (gap_211_223 hp6).resolve_right h6_cut
    have hlist := primes_193_211 hlo hhi hp6
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl | rfl
    ·
      have hl1 := lo_163_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_base1 hm0 (by norm_num) h2d
      have hl3 := lo_179_2 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_181_5 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_191_5 hm0 h5d hm3 hm7 heq hs_e hs3
      have hl6 := lo_193_2 hm0 h6d hm3 hm7 heq hs_e hs3
      exact close_mono7 241 251 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp7
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h67 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 hl6 (gap_241_251 hp7) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_163_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_base1 hm0 (by norm_num) h2d
      have hl3 := lo_179_2 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_181_5 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_191_5 hm0 h5d hm3 hm7 heq hs_e hs3
      have hl6 := lo_197_2 hm0 h6d hm3 hm7 heq hs_e hs3
      exact close_mono7 241 251 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp7
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h67 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 hl6 (gap_241_251 hp7) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_163_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_base1 hm0 (by norm_num) h2d
      have hl3 := lo_179_2 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_181_5 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_191_5 hm0 h5d hm3 hm7 heq hs_e hs3
      have hl6 := lo_199_2 hm0 h6d hm3 hm7 heq hs_e hs3
      exact close_mono7 241 251 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp7
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h67 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 hl6 (gap_241_251 hp7) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_163_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_base1 hm0 (by norm_num) h2d
      have hl3 := lo_179_2 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_181_5 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_191_5 hm0 h5d hm3 hm7 heq hs_e hs3
      have hl6 := lo_211_5 hm0 h6d hm3 hm7 heq hs_e hs3
      exact close_mono7 223 227 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp7
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h67 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 hl6 (gap_223_227 hp7) (by norm_num) (by norm_num)

private lemma elim_163_167_179_181_193 {m p6 p7 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h56 : 193 < p6) (h67 : p6 < p7)
    (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp6_o : p6 % 2 = 1) (hp7_o : p7 % 2 = 1)
    (h1d : 163 ∣ m) (h2d : 167 ∣ m) (h3d : 179 ∣ m) (h4d : 181 ∣ m) (h5d : 193 ∣ m) (h6d : p6 ∣ m)
    (hpf : m.primeFactors = {163, 167, 179, 181, 193, p6, p7}) : False := by
  by_cases h6_cut : 223 ≤ p6
  · have h7_cut : 227 ≤ p7 := (gap_223_227 hp7).resolve_left (not_le_of_gt (lt_of_le_of_lt h6_cut h67))
    exact elim_upper_m7 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 hp7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 h67 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl le_rfl h6_cut h7_cut (by norm_num)
  · have hlo : 195 ≤ p6 := odd_ge_of_gt h56 (by decide) hp6_o
    have hhi : p6 ≤ 211 := (gap_211_223 hp6).resolve_right h6_cut
    have hlist := primes_195_211 hlo hhi hp6
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl
    ·
      have hl1 := lo_163_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_base1 hm0 (by norm_num) h2d
      have hl3 := lo_179_2 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_181_5 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_193_2 hm0 h5d hm3 hm7 heq hs_e hs3
      have hl6 := lo_197_2 hm0 h6d hm3 hm7 heq hs_e hs3
      exact close_mono7 241 251 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp7
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h67 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 hl6 (gap_241_251 hp7) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_163_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_base1 hm0 (by norm_num) h2d
      have hl3 := lo_179_2 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_181_5 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_193_2 hm0 h5d hm3 hm7 heq hs_e hs3
      have hl6 := lo_199_2 hm0 h6d hm3 hm7 heq hs_e hs3
      exact close_mono7 233 239 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp7
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h67 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 hl6 (gap_233_239 hp7) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_163_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_base1 hm0 (by norm_num) h2d
      have hl3 := lo_179_2 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_181_5 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_193_2 hm0 h5d hm3 hm7 heq hs_e hs3
      have hl6 := lo_211_5 hm0 h6d hm3 hm7 heq hs_e hs3
      exact close_mono7 223 227 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp7
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h67 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 hl6 (gap_223_227 hp7) (by norm_num) (by norm_num)

private lemma elim_163_167_179_181_197 {m p6 p7 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h56 : 197 < p6) (h67 : p6 < p7)
    (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp6_o : p6 % 2 = 1) (hp7_o : p7 % 2 = 1)
    (h1d : 163 ∣ m) (h2d : 167 ∣ m) (h3d : 179 ∣ m) (h4d : 181 ∣ m) (h5d : 197 ∣ m) (h6d : p6 ∣ m)
    (hpf : m.primeFactors = {163, 167, 179, 181, 197, p6, p7}) : False := by
  by_cases h6_cut : 211 ≤ p6
  · have h7_cut : 223 ≤ p7 := (gap_211_223 hp7).resolve_left (not_le_of_gt (lt_of_le_of_lt h6_cut h67))
    exact elim_upper_m7 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 hp7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 h67 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl le_rfl h6_cut h7_cut (by norm_num)
  · have hlo : 199 ≤ p6 := odd_ge_of_gt h56 (by decide) hp6_o
    have hhi : p6 ≤ 199 := (gap_199_211 hp6).resolve_right h6_cut
    have hlist := primes_199_199 hlo hhi hp6
    simp only [Finset.mem_singleton] at hlist
    subst hlist
    have hl1 := lo_163_3 hm0 h1d hm3 hm7 heq hs_e hs3
    have hl2 := lo_base1 hm0 (by norm_num) h2d
    have hl3 := lo_179_2 hm0 h3d hm3 hm7 heq hs_e hs3
    have hl4 := lo_181_5 hm0 h4d hm3 hm7 heq hs_e hs3
    have hl5 := lo_197_2 hm0 h5d hm3 hm7 heq hs_e hs3
    have hl6 := lo_199_2 hm0 h6d hm3 hm7 heq hs_e hs3
    exact close_mono7 229 233 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp7
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h67 hpf
      (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hl1 hl2 hl3 hl4 hl5 hl6 (gap_229_233 hp7) (by norm_num) (by norm_num)

private lemma elim_163_167_179_181 {m p5 p6 p7 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h45 : 181 < p5) (h56 : p5 < p6) (h67 : p6 < p7)
    (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1) (hp7_o : p7 % 2 = 1)
    (h1d : 163 ∣ m) (h2d : 167 ∣ m) (h3d : 179 ∣ m) (h4d : 181 ∣ m) (h5d : p5 ∣ m) (h6d : p6 ∣ m)
    (hpf : m.primeFactors = {163, 167, 179, 181, p5, p6, p7}) : False := by
  by_cases h5_cut : 199 ≤ p5
  · have h6_cut : 211 ≤ p6 := (gap_199_211 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    have h7_cut : 223 ≤ p7 := (gap_211_223 hp7).resolve_left (not_le_of_gt (lt_of_le_of_lt h6_cut h67))
    exact elim_upper_m7 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 hp7 (by norm_num) (by norm_num) (by norm_num) h45 h56 h67 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut h7_cut (by norm_num)
  · have hlo : 183 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have hhi : p5 ≤ 197 := (gap_197_199 hp5).resolve_right h5_cut
    have hlist := primes_183_197 hlo hhi hp5
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl
    · exact elim_163_167_179_181_191 hm0 hm3 hm7 heq hs_e hs3 h56 h67 hp6 hp7 hp6_o hp7_o h1d h2d h3d h4d h5d h6d hpf
    · exact elim_163_167_179_181_193 hm0 hm3 hm7 heq hs_e hs3 h56 h67 hp6 hp7 hp6_o hp7_o h1d h2d h3d h4d h5d h6d hpf
    · exact elim_163_167_179_181_197 hm0 hm3 hm7 heq hs_e hs3 h56 h67 hp6 hp7 hp6_o hp7_o h1d h2d h3d h4d h5d h6d hpf

private lemma elim_163_167_179_191_193 {m p6 p7 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h56 : 193 < p6) (h67 : p6 < p7)
    (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp6_o : p6 % 2 = 1) (hp7_o : p7 % 2 = 1)
    (h1d : 163 ∣ m) (h2d : 167 ∣ m) (h3d : 179 ∣ m) (h4d : 191 ∣ m) (h5d : 193 ∣ m) (h6d : p6 ∣ m)
    (hpf : m.primeFactors = {163, 167, 179, 191, 193, p6, p7}) : False := by
  by_cases h6_cut : 211 ≤ p6
  · have h7_cut : 223 ≤ p7 := (gap_211_223 hp7).resolve_left (not_le_of_gt (lt_of_le_of_lt h6_cut h67))
    exact elim_upper_m7 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 hp7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 h67 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl le_rfl h6_cut h7_cut (by norm_num)
  · have hlo : 195 ≤ p6 := odd_ge_of_gt h56 (by decide) hp6_o
    have hhi : p6 ≤ 199 := (gap_199_211 hp6).resolve_right h6_cut
    have hlist := primes_195_199 hlo hhi hp6
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl
    ·
      have hl1 := lo_163_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_base1 hm0 (by norm_num) h2d
      have hl3 := lo_179_2 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_191_5 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_193_2 hm0 h5d hm3 hm7 heq hs_e hs3
      have hl6 := lo_197_2 hm0 h6d hm3 hm7 heq hs_e hs3
      exact close_mono7 223 227 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp7
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h67 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 hl6 (gap_223_227 hp7) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_163_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_base1 hm0 (by norm_num) h2d
      have hl3 := lo_179_2 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_191_5 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_193_2 hm0 h5d hm3 hm7 heq hs_e hs3
      have hl6 := lo_199_2 hm0 h6d hm3 hm7 heq hs_e hs3
      exact close_mono7 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp7
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h67 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 hl6 (gap_211_223 hp7) (by norm_num) (by norm_num)

private lemma elim_163_167_179_191_197 {m p6 p7 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h56 : 197 < p6) (h67 : p6 < p7)
    (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp6_o : p6 % 2 = 1) (hp7_o : p7 % 2 = 1)
    (h1d : 163 ∣ m) (h2d : 167 ∣ m) (h3d : 179 ∣ m) (h4d : 191 ∣ m) (h5d : 197 ∣ m) (h6d : p6 ∣ m)
    (hpf : m.primeFactors = {163, 167, 179, 191, 197, p6, p7}) : False := by
  by_cases h6_cut : 211 ≤ p6
  · have h7_cut : 223 ≤ p7 := (gap_211_223 hp7).resolve_left (not_le_of_gt (lt_of_le_of_lt h6_cut h67))
    exact elim_upper_m7 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 hp7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 h67 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl le_rfl h6_cut h7_cut (by norm_num)
  · have hlo : 199 ≤ p6 := odd_ge_of_gt h56 (by decide) hp6_o
    have hhi : p6 ≤ 199 := (gap_199_211 hp6).resolve_right h6_cut
    have hlist := primes_199_199 hlo hhi hp6
    simp only [Finset.mem_singleton] at hlist
    subst hlist
    have hl1 := lo_163_3 hm0 h1d hm3 hm7 heq hs_e hs3
    have hl2 := lo_base1 hm0 (by norm_num) h2d
    have hl3 := lo_179_2 hm0 h3d hm3 hm7 heq hs_e hs3
    have hl4 := lo_191_5 hm0 h4d hm3 hm7 heq hs_e hs3
    have hl5 := lo_197_2 hm0 h5d hm3 hm7 heq hs_e hs3
    have hl6 := lo_199_2 hm0 h6d hm3 hm7 heq hs_e hs3
    exact close_mono7 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp7
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h67 hpf
      (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hl1 hl2 hl3 hl4 hl5 hl6 (gap_211_223 hp7) (by norm_num) (by norm_num)

private lemma elim_163_167_179_191 {m p5 p6 p7 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h45 : 191 < p5) (h56 : p5 < p6) (h67 : p6 < p7)
    (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1) (hp7_o : p7 % 2 = 1)
    (h1d : 163 ∣ m) (h2d : 167 ∣ m) (h3d : 179 ∣ m) (h4d : 191 ∣ m) (h5d : p5 ∣ m) (h6d : p6 ∣ m)
    (hpf : m.primeFactors = {163, 167, 179, 191, p5, p6, p7}) : False := by
  by_cases h5_cut : 199 ≤ p5
  · have h6_cut : 211 ≤ p6 := (gap_199_211 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    have h7_cut : 223 ≤ p7 := (gap_211_223 hp7).resolve_left (not_le_of_gt (lt_of_le_of_lt h6_cut h67))
    exact elim_upper_m7 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 hp7 (by norm_num) (by norm_num) (by norm_num) h45 h56 h67 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut h7_cut (by norm_num)
  · have hlo : 193 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have hhi : p5 ≤ 197 := (gap_197_199 hp5).resolve_right h5_cut
    have hlist := primes_193_197 hlo hhi hp5
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl
    · exact elim_163_167_179_191_193 hm0 hm3 hm7 heq hs_e hs3 h56 h67 hp6 hp7 hp6_o hp7_o h1d h2d h3d h4d h5d h6d hpf
    · exact elim_163_167_179_191_197 hm0 hm3 hm7 heq hs_e hs3 h56 h67 hp6 hp7 hp6_o hp7_o h1d h2d h3d h4d h5d h6d hpf

private lemma elim_163_167_179_193_197 {m p6 p7 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h56 : 197 < p6) (h67 : p6 < p7)
    (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp6_o : p6 % 2 = 1) (hp7_o : p7 % 2 = 1)
    (h1d : 163 ∣ m) (h2d : 167 ∣ m) (h3d : 179 ∣ m) (h4d : 193 ∣ m) (h5d : 197 ∣ m) (h6d : p6 ∣ m)
    (hpf : m.primeFactors = {163, 167, 179, 193, 197, p6, p7}) : False := by
  by_cases h6_cut : 211 ≤ p6
  · have h7_cut : 223 ≤ p7 := (gap_211_223 hp7).resolve_left (not_le_of_gt (lt_of_le_of_lt h6_cut h67))
    exact elim_upper_m7 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 hp7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 h67 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl le_rfl h6_cut h7_cut (by norm_num)
  · have hlo : 199 ≤ p6 := odd_ge_of_gt h56 (by decide) hp6_o
    have hhi : p6 ≤ 199 := (gap_199_211 hp6).resolve_right h6_cut
    have hlist := primes_199_199 hlo hhi hp6
    simp only [Finset.mem_singleton] at hlist
    subst hlist
    have hl1 := lo_163_3 hm0 h1d hm3 hm7 heq hs_e hs3
    have hl2 := lo_base1 hm0 (by norm_num) h2d
    have hl3 := lo_179_2 hm0 h3d hm3 hm7 heq hs_e hs3
    have hl4 := lo_193_2 hm0 h4d hm3 hm7 heq hs_e hs3
    have hl5 := lo_197_2 hm0 h5d hm3 hm7 heq hs_e hs3
    have hl6 := lo_199_2 hm0 h6d hm3 hm7 heq hs_e hs3
    exact close_mono7 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp7
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h67 hpf
      (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hl1 hl2 hl3 hl4 hl5 hl6 (gap_211_223 hp7) (by norm_num) (by norm_num)

private lemma elim_163_167_179_193 {m p5 p6 p7 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h45 : 193 < p5) (h56 : p5 < p6) (h67 : p6 < p7)
    (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1) (hp7_o : p7 % 2 = 1)
    (h1d : 163 ∣ m) (h2d : 167 ∣ m) (h3d : 179 ∣ m) (h4d : 193 ∣ m) (h5d : p5 ∣ m) (h6d : p6 ∣ m)
    (hpf : m.primeFactors = {163, 167, 179, 193, p5, p6, p7}) : False := by
  by_cases h5_cut : 199 ≤ p5
  · have h6_cut : 211 ≤ p6 := (gap_199_211 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    have h7_cut : 223 ≤ p7 := (gap_211_223 hp7).resolve_left (not_le_of_gt (lt_of_le_of_lt h6_cut h67))
    exact elim_upper_m7 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 hp7 (by norm_num) (by norm_num) (by norm_num) h45 h56 h67 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut h7_cut (by norm_num)
  · have hlo : 195 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have hhi : p5 ≤ 197 := (gap_197_199 hp5).resolve_right h5_cut
    have hlist := primes_195_197 hlo hhi hp5
    simp only [Finset.mem_singleton] at hlist
    subst hlist
    exact elim_163_167_179_193_197 hm0 hm3 hm7 heq hs_e hs3 h56 h67 hp6 hp7 hp6_o hp7_o h1d h2d h3d h4d h5d h6d hpf

private lemma elim_163_167_179 {m p4 p5 p6 p7 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 179 < p4) (h45 : p4 < p5) (h56 : p5 < p6) (h67 : p6 < p7)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1) (hp7_o : p7 % 2 = 1)
    (h1d : 163 ∣ m) (h2d : 167 ∣ m) (h3d : 179 ∣ m) (h4d : p4 ∣ m) (h5d : p5 ∣ m) (h6d : p6 ∣ m)
    (hpf : m.primeFactors = {163, 167, 179, p4, p5, p6, p7}) : False := by
  by_cases h4_cut : 197 ≤ p4
  · have h5_cut : 199 ≤ p5 := (gap_197_199 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    have h6_cut : 211 ≤ p6 := (gap_199_211 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    have h7_cut : 223 ≤ p7 := (gap_211_223 hp7).resolve_left (not_le_of_gt (lt_of_le_of_lt h6_cut h67))
    exact elim_upper_m7 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 hp6 hp7 (by norm_num) (by norm_num) h34 h45 h56 h67 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut h6_cut h7_cut (by norm_num)
  · have hlo : 181 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 193 := (gap_193_197 hp4).resolve_right h4_cut
    have hlist := primes_181_193 hlo hhi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl
    · exact elim_163_167_179_181 hm0 hm3 hm7 heq hs_e hs3 h45 h56 h67 hp5 hp6 hp7 hp5_o hp6_o hp7_o h1d h2d h3d h4d h5d h6d hpf
    · exact elim_163_167_179_191 hm0 hm3 hm7 heq hs_e hs3 h45 h56 h67 hp5 hp6 hp7 hp5_o hp6_o hp7_o h1d h2d h3d h4d h5d h6d hpf
    · exact elim_163_167_179_193 hm0 hm3 hm7 heq hs_e hs3 h45 h56 h67 hp5 hp6 hp7 hp5_o hp6_o hp7_o h1d h2d h3d h4d h5d h6d hpf

private lemma elim_163_167_181_191_193 {m p6 p7 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h56 : 193 < p6) (h67 : p6 < p7)
    (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp6_o : p6 % 2 = 1) (hp7_o : p7 % 2 = 1)
    (h1d : 163 ∣ m) (h2d : 167 ∣ m) (h3d : 181 ∣ m) (h4d : 191 ∣ m) (h5d : 193 ∣ m) (h6d : p6 ∣ m)
    (hpf : m.primeFactors = {163, 167, 181, 191, 193, p6, p7}) : False := by
  by_cases h6_cut : 211 ≤ p6
  · have h7_cut : 223 ≤ p7 := (gap_211_223 hp7).resolve_left (not_le_of_gt (lt_of_le_of_lt h6_cut h67))
    exact elim_upper_m7 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 hp7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 h67 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl le_rfl h6_cut h7_cut (by norm_num)
  · have hlo : 195 ≤ p6 := odd_ge_of_gt h56 (by decide) hp6_o
    have hhi : p6 ≤ 199 := (gap_199_211 hp6).resolve_right h6_cut
    have hlist := primes_195_199 hlo hhi hp6
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl
    ·
      have hl1 := lo_163_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_base1 hm0 (by norm_num) h2d
      have hl3 := lo_181_5 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_191_5 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_193_2 hm0 h5d hm3 hm7 heq hs_e hs3
      have hl6 := lo_197_2 hm0 h6d hm3 hm7 heq hs_e hs3
      exact close_mono7 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp7
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h67 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 hl6 (gap_211_223 hp7) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_163_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_base1 hm0 (by norm_num) h2d
      have hl3 := lo_181_5 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_191_5 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_193_2 hm0 h5d hm3 hm7 heq hs_e hs3
      have hl6 := lo_199_2 hm0 h6d hm3 hm7 heq hs_e hs3
      exact close_mono7 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp7
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h67 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 hl6 (gap_211_223 hp7) (by norm_num) (by norm_num)

private lemma elim_163_167_181_191_197 {m p6 p7 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h56 : 197 < p6) (h67 : p6 < p7)
    (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp6_o : p6 % 2 = 1) (hp7_o : p7 % 2 = 1)
    (h1d : 163 ∣ m) (h2d : 167 ∣ m) (h3d : 181 ∣ m) (h4d : 191 ∣ m) (h5d : 197 ∣ m) (h6d : p6 ∣ m)
    (hpf : m.primeFactors = {163, 167, 181, 191, 197, p6, p7}) : False := by
  by_cases h6_cut : 211 ≤ p6
  · have h7_cut : 223 ≤ p7 := (gap_211_223 hp7).resolve_left (not_le_of_gt (lt_of_le_of_lt h6_cut h67))
    exact elim_upper_m7 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 hp7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 h67 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl le_rfl h6_cut h7_cut (by norm_num)
  · have hlo : 199 ≤ p6 := odd_ge_of_gt h56 (by decide) hp6_o
    have hhi : p6 ≤ 199 := (gap_199_211 hp6).resolve_right h6_cut
    have hlist := primes_199_199 hlo hhi hp6
    simp only [Finset.mem_singleton] at hlist
    subst hlist
    have hl1 := lo_163_3 hm0 h1d hm3 hm7 heq hs_e hs3
    have hl2 := lo_base1 hm0 (by norm_num) h2d
    have hl3 := lo_181_5 hm0 h3d hm3 hm7 heq hs_e hs3
    have hl4 := lo_191_5 hm0 h4d hm3 hm7 heq hs_e hs3
    have hl5 := lo_197_2 hm0 h5d hm3 hm7 heq hs_e hs3
    have hl6 := lo_199_2 hm0 h6d hm3 hm7 heq hs_e hs3
    exact close_mono7 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp7
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h67 hpf
      (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hl1 hl2 hl3 hl4 hl5 hl6 (gap_211_223 hp7) (by norm_num) (by norm_num)

private lemma elim_163_167_181_191 {m p5 p6 p7 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h45 : 191 < p5) (h56 : p5 < p6) (h67 : p6 < p7)
    (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1) (hp7_o : p7 % 2 = 1)
    (h1d : 163 ∣ m) (h2d : 167 ∣ m) (h3d : 181 ∣ m) (h4d : 191 ∣ m) (h5d : p5 ∣ m) (h6d : p6 ∣ m)
    (hpf : m.primeFactors = {163, 167, 181, 191, p5, p6, p7}) : False := by
  by_cases h5_cut : 199 ≤ p5
  · have h6_cut : 211 ≤ p6 := (gap_199_211 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    have h7_cut : 223 ≤ p7 := (gap_211_223 hp7).resolve_left (not_le_of_gt (lt_of_le_of_lt h6_cut h67))
    exact elim_upper_m7 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 hp7 (by norm_num) (by norm_num) (by norm_num) h45 h56 h67 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut h7_cut (by norm_num)
  · have hlo : 193 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have hhi : p5 ≤ 197 := (gap_197_199 hp5).resolve_right h5_cut
    have hlist := primes_193_197 hlo hhi hp5
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl
    · exact elim_163_167_181_191_193 hm0 hm3 hm7 heq hs_e hs3 h56 h67 hp6 hp7 hp6_o hp7_o h1d h2d h3d h4d h5d h6d hpf
    · exact elim_163_167_181_191_197 hm0 hm3 hm7 heq hs_e hs3 h56 h67 hp6 hp7 hp6_o hp7_o h1d h2d h3d h4d h5d h6d hpf

private lemma elim_163_167_181_193_197 {m p6 p7 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h56 : 197 < p6) (h67 : p6 < p7)
    (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp6_o : p6 % 2 = 1) (hp7_o : p7 % 2 = 1)
    (h1d : 163 ∣ m) (h2d : 167 ∣ m) (h3d : 181 ∣ m) (h4d : 193 ∣ m) (h5d : 197 ∣ m) (h6d : p6 ∣ m)
    (hpf : m.primeFactors = {163, 167, 181, 193, 197, p6, p7}) : False := by
  by_cases h6_cut : 211 ≤ p6
  · have h7_cut : 223 ≤ p7 := (gap_211_223 hp7).resolve_left (not_le_of_gt (lt_of_le_of_lt h6_cut h67))
    exact elim_upper_m7 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 hp7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 h67 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl le_rfl h6_cut h7_cut (by norm_num)
  · have hlo : 199 ≤ p6 := odd_ge_of_gt h56 (by decide) hp6_o
    have hhi : p6 ≤ 199 := (gap_199_211 hp6).resolve_right h6_cut
    have hlist := primes_199_199 hlo hhi hp6
    simp only [Finset.mem_singleton] at hlist
    subst hlist
    have hl1 := lo_163_3 hm0 h1d hm3 hm7 heq hs_e hs3
    have hl2 := lo_base1 hm0 (by norm_num) h2d
    have hl3 := lo_181_5 hm0 h3d hm3 hm7 heq hs_e hs3
    have hl4 := lo_193_2 hm0 h4d hm3 hm7 heq hs_e hs3
    have hl5 := lo_197_2 hm0 h5d hm3 hm7 heq hs_e hs3
    have hl6 := lo_199_2 hm0 h6d hm3 hm7 heq hs_e hs3
    exact close_mono7 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp7
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h67 hpf
      (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hl1 hl2 hl3 hl4 hl5 hl6 (gap_211_223 hp7) (by norm_num) (by norm_num)

private lemma elim_163_167_181_193 {m p5 p6 p7 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h45 : 193 < p5) (h56 : p5 < p6) (h67 : p6 < p7)
    (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1) (hp7_o : p7 % 2 = 1)
    (h1d : 163 ∣ m) (h2d : 167 ∣ m) (h3d : 181 ∣ m) (h4d : 193 ∣ m) (h5d : p5 ∣ m) (h6d : p6 ∣ m)
    (hpf : m.primeFactors = {163, 167, 181, 193, p5, p6, p7}) : False := by
  by_cases h5_cut : 199 ≤ p5
  · have h6_cut : 211 ≤ p6 := (gap_199_211 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    have h7_cut : 223 ≤ p7 := (gap_211_223 hp7).resolve_left (not_le_of_gt (lt_of_le_of_lt h6_cut h67))
    exact elim_upper_m7 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 hp7 (by norm_num) (by norm_num) (by norm_num) h45 h56 h67 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut h7_cut (by norm_num)
  · have hlo : 195 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have hhi : p5 ≤ 197 := (gap_197_199 hp5).resolve_right h5_cut
    have hlist := primes_195_197 hlo hhi hp5
    simp only [Finset.mem_singleton] at hlist
    subst hlist
    exact elim_163_167_181_193_197 hm0 hm3 hm7 heq hs_e hs3 h56 h67 hp6 hp7 hp6_o hp7_o h1d h2d h3d h4d h5d h6d hpf

private lemma elim_163_167_181 {m p4 p5 p6 p7 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 181 < p4) (h45 : p4 < p5) (h56 : p5 < p6) (h67 : p6 < p7)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1) (hp7_o : p7 % 2 = 1)
    (h1d : 163 ∣ m) (h2d : 167 ∣ m) (h3d : 181 ∣ m) (h4d : p4 ∣ m) (h5d : p5 ∣ m) (h6d : p6 ∣ m)
    (hpf : m.primeFactors = {163, 167, 181, p4, p5, p6, p7}) : False := by
  by_cases h4_cut : 197 ≤ p4
  · have h5_cut : 199 ≤ p5 := (gap_197_199 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    have h6_cut : 211 ≤ p6 := (gap_199_211 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    have h7_cut : 223 ≤ p7 := (gap_211_223 hp7).resolve_left (not_le_of_gt (lt_of_le_of_lt h6_cut h67))
    exact elim_upper_m7 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 hp6 hp7 (by norm_num) (by norm_num) h34 h45 h56 h67 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut h6_cut h7_cut (by norm_num)
  · have hlo : 183 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 193 := (gap_193_197 hp4).resolve_right h4_cut
    have hlist := primes_183_193 hlo hhi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl
    · exact elim_163_167_181_191 hm0 hm3 hm7 heq hs_e hs3 h45 h56 h67 hp5 hp6 hp7 hp5_o hp6_o hp7_o h1d h2d h3d h4d h5d h6d hpf
    · exact elim_163_167_181_193 hm0 hm3 hm7 heq hs_e hs3 h45 h56 h67 hp5 hp6 hp7 hp5_o hp6_o hp7_o h1d h2d h3d h4d h5d h6d hpf

private lemma elim_163_167 {m p3 p4 p5 p6 p7 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 167 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6) (h67 : p6 < p7)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1) (hp7_o : p7 % 2 = 1)
    (h1d : 163 ∣ m) (h2d : 167 ∣ m) (h3d : p3 ∣ m) (h4d : p4 ∣ m) (h5d : p5 ∣ m) (h6d : p6 ∣ m)
    (hpf : m.primeFactors = {163, 167, p3, p4, p5, p6, p7}) : False := by
  by_cases h3_cut : 191 ≤ p3
  · have h4_cut : 193 ≤ p4 := (gap_191_193 hp4).resolve_left (not_le_of_gt (lt_of_le_of_lt h3_cut h34))
    have h5_cut : 197 ≤ p5 := (gap_193_197 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    have h6_cut : 199 ≤ p6 := (gap_197_199 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    have h7_cut : 211 ≤ p7 := (gap_199_211 hp7).resolve_left (not_le_of_gt (lt_of_le_of_lt h6_cut h67))
    exact elim_upper_m7 hm0 heq (by norm_num) (by norm_num) hp3 hp4 hp5 hp6 hp7 (by norm_num) h23 h34 h45 h56 h67 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h3_cut h4_cut h5_cut h6_cut h7_cut (by norm_num)
  · have hlo : 169 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hhi : p3 ≤ 181 := (gap_181_191 hp3).resolve_right h3_cut
    have hlist := primes_169_181 hlo hhi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl
    · exact elim_163_167_173 hm0 hm3 hm7 heq hs_e hs3 h34 h45 h56 h67 hp4 hp5 hp6 hp7 hp4_o hp5_o hp6_o hp7_o h1d h2d h3d h4d h5d h6d hpf
    · exact elim_163_167_179 hm0 hm3 hm7 heq hs_e hs3 h34 h45 h56 h67 hp4 hp5 hp6 hp7 hp4_o hp5_o hp6_o hp7_o h1d h2d h3d h4d h5d h6d hpf
    · exact elim_163_167_181 hm0 hm3 hm7 heq hs_e hs3 h34 h45 h56 h67 hp4 hp5 hp6 hp7 hp4_o hp5_o hp6_o hp7_o h1d h2d h3d h4d h5d h6d hpf

private lemma elim_163_173_179_181_191 {m p6 p7 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h56 : 191 < p6) (h67 : p6 < p7)
    (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp6_o : p6 % 2 = 1) (hp7_o : p7 % 2 = 1)
    (h1d : 163 ∣ m) (h2d : 173 ∣ m) (h3d : 179 ∣ m) (h4d : 181 ∣ m) (h5d : 191 ∣ m) (h6d : p6 ∣ m)
    (hpf : m.primeFactors = {163, 173, 179, 181, 191, p6, p7}) : False := by
  by_cases h6_cut : 211 ≤ p6
  · have h7_cut : 223 ≤ p7 := (gap_211_223 hp7).resolve_left (not_le_of_gt (lt_of_le_of_lt h6_cut h67))
    exact elim_upper_m7 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 hp7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 h67 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl le_rfl h6_cut h7_cut (by norm_num)
  · have hlo : 193 ≤ p6 := odd_ge_of_gt h56 (by decide) hp6_o
    have hhi : p6 ≤ 199 := (gap_199_211 hp6).resolve_right h6_cut
    have hlist := primes_193_199 hlo hhi hp6
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl
    ·
      have hl1 := lo_163_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_base1 hm0 (by norm_num) h2d
      have hl3 := lo_179_2 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_181_5 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_191_5 hm0 h5d hm3 hm7 heq hs_e hs3
      have hl6 := lo_193_2 hm0 h6d hm3 hm7 heq hs_e hs3
      exact close_mono7 233 239 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp7
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h67 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 hl6 (gap_233_239 hp7) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_163_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_base1 hm0 (by norm_num) h2d
      have hl3 := lo_179_2 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_181_5 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_191_5 hm0 h5d hm3 hm7 heq hs_e hs3
      have hl6 := lo_197_2 hm0 h6d hm3 hm7 heq hs_e hs3
      exact close_mono7 229 233 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp7
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h67 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 hl6 (gap_229_233 hp7) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_163_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_base1 hm0 (by norm_num) h2d
      have hl3 := lo_179_2 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_181_5 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_191_5 hm0 h5d hm3 hm7 heq hs_e hs3
      have hl6 := lo_199_2 hm0 h6d hm3 hm7 heq hs_e hs3
      exact close_mono7 229 233 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp7
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h67 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 hl6 (gap_229_233 hp7) (by norm_num) (by norm_num)

private lemma elim_163_173_179_181_193 {m p6 p7 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h56 : 193 < p6) (h67 : p6 < p7)
    (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp6_o : p6 % 2 = 1) (hp7_o : p7 % 2 = 1)
    (h1d : 163 ∣ m) (h2d : 173 ∣ m) (h3d : 179 ∣ m) (h4d : 181 ∣ m) (h5d : 193 ∣ m) (h6d : p6 ∣ m)
    (hpf : m.primeFactors = {163, 173, 179, 181, 193, p6, p7}) : False := by
  by_cases h6_cut : 211 ≤ p6
  · have h7_cut : 223 ≤ p7 := (gap_211_223 hp7).resolve_left (not_le_of_gt (lt_of_le_of_lt h6_cut h67))
    exact elim_upper_m7 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 hp7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 h67 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl le_rfl h6_cut h7_cut (by norm_num)
  · have hlo : 195 ≤ p6 := odd_ge_of_gt h56 (by decide) hp6_o
    have hhi : p6 ≤ 199 := (gap_199_211 hp6).resolve_right h6_cut
    have hlist := primes_195_199 hlo hhi hp6
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl
    ·
      have hl1 := lo_163_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_base1 hm0 (by norm_num) h2d
      have hl3 := lo_179_2 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_181_5 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_193_2 hm0 h5d hm3 hm7 heq hs_e hs3
      have hl6 := lo_197_2 hm0 h6d hm3 hm7 heq hs_e hs3
      exact close_mono7 229 233 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp7
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h67 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 hl6 (gap_229_233 hp7) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_163_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_base1 hm0 (by norm_num) h2d
      have hl3 := lo_179_2 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_181_5 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_193_2 hm0 h5d hm3 hm7 heq hs_e hs3
      have hl6 := lo_199_2 hm0 h6d hm3 hm7 heq hs_e hs3
      exact close_mono7 227 229 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp7
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h67 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 hl6 (gap_227_229 hp7) (by norm_num) (by norm_num)

private lemma elim_163_173_179_181_197 {m p6 p7 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h56 : 197 < p6) (h67 : p6 < p7)
    (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp6_o : p6 % 2 = 1) (hp7_o : p7 % 2 = 1)
    (h1d : 163 ∣ m) (h2d : 173 ∣ m) (h3d : 179 ∣ m) (h4d : 181 ∣ m) (h5d : 197 ∣ m) (h6d : p6 ∣ m)
    (hpf : m.primeFactors = {163, 173, 179, 181, 197, p6, p7}) : False := by
  by_cases h6_cut : 211 ≤ p6
  · have h7_cut : 223 ≤ p7 := (gap_211_223 hp7).resolve_left (not_le_of_gt (lt_of_le_of_lt h6_cut h67))
    exact elim_upper_m7 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 hp7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 h67 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl le_rfl h6_cut h7_cut (by norm_num)
  · have hlo : 199 ≤ p6 := odd_ge_of_gt h56 (by decide) hp6_o
    have hhi : p6 ≤ 199 := (gap_199_211 hp6).resolve_right h6_cut
    have hlist := primes_199_199 hlo hhi hp6
    simp only [Finset.mem_singleton] at hlist
    subst hlist
    have hl1 := lo_163_3 hm0 h1d hm3 hm7 heq hs_e hs3
    have hl2 := lo_base1 hm0 (by norm_num) h2d
    have hl3 := lo_179_2 hm0 h3d hm3 hm7 heq hs_e hs3
    have hl4 := lo_181_5 hm0 h4d hm3 hm7 heq hs_e hs3
    have hl5 := lo_197_2 hm0 h5d hm3 hm7 heq hs_e hs3
    have hl6 := lo_199_2 hm0 h6d hm3 hm7 heq hs_e hs3
    exact close_mono7 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp7
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h67 hpf
      (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hl1 hl2 hl3 hl4 hl5 hl6 (gap_211_223 hp7) (by norm_num) (by norm_num)

private lemma elim_163_173_179_181 {m p5 p6 p7 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h45 : 181 < p5) (h56 : p5 < p6) (h67 : p6 < p7)
    (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1) (hp7_o : p7 % 2 = 1)
    (h1d : 163 ∣ m) (h2d : 173 ∣ m) (h3d : 179 ∣ m) (h4d : 181 ∣ m) (h5d : p5 ∣ m) (h6d : p6 ∣ m)
    (hpf : m.primeFactors = {163, 173, 179, 181, p5, p6, p7}) : False := by
  by_cases h5_cut : 199 ≤ p5
  · have h6_cut : 211 ≤ p6 := (gap_199_211 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    have h7_cut : 223 ≤ p7 := (gap_211_223 hp7).resolve_left (not_le_of_gt (lt_of_le_of_lt h6_cut h67))
    exact elim_upper_m7 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 hp7 (by norm_num) (by norm_num) (by norm_num) h45 h56 h67 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut h7_cut (by norm_num)
  · have hlo : 183 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have hhi : p5 ≤ 197 := (gap_197_199 hp5).resolve_right h5_cut
    have hlist := primes_183_197 hlo hhi hp5
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl
    · exact elim_163_173_179_181_191 hm0 hm3 hm7 heq hs_e hs3 h56 h67 hp6 hp7 hp6_o hp7_o h1d h2d h3d h4d h5d h6d hpf
    · exact elim_163_173_179_181_193 hm0 hm3 hm7 heq hs_e hs3 h56 h67 hp6 hp7 hp6_o hp7_o h1d h2d h3d h4d h5d h6d hpf
    · exact elim_163_173_179_181_197 hm0 hm3 hm7 heq hs_e hs3 h56 h67 hp6 hp7 hp6_o hp7_o h1d h2d h3d h4d h5d h6d hpf

private lemma elim_163_173_179_191_193 {m p6 p7 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h56 : 193 < p6) (h67 : p6 < p7)
    (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp6_o : p6 % 2 = 1) (hp7_o : p7 % 2 = 1)
    (h1d : 163 ∣ m) (h2d : 173 ∣ m) (h3d : 179 ∣ m) (h4d : 191 ∣ m) (h5d : 193 ∣ m) (h6d : p6 ∣ m)
    (hpf : m.primeFactors = {163, 173, 179, 191, 193, p6, p7}) : False := by
  by_cases h6_cut : 211 ≤ p6
  · have h7_cut : 223 ≤ p7 := (gap_211_223 hp7).resolve_left (not_le_of_gt (lt_of_le_of_lt h6_cut h67))
    exact elim_upper_m7 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 hp7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 h67 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl le_rfl h6_cut h7_cut (by norm_num)
  · have hlo : 195 ≤ p6 := odd_ge_of_gt h56 (by decide) hp6_o
    have hhi : p6 ≤ 199 := (gap_199_211 hp6).resolve_right h6_cut
    have hlist := primes_195_199 hlo hhi hp6
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl
    ·
      have hl1 := lo_163_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_base1 hm0 (by norm_num) h2d
      have hl3 := lo_179_2 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_191_5 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_193_2 hm0 h5d hm3 hm7 heq hs_e hs3
      have hl6 := lo_197_2 hm0 h6d hm3 hm7 heq hs_e hs3
      exact close_mono7 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp7
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h67 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 hl6 (gap_211_223 hp7) (by norm_num) (by norm_num)
    ·
      have hl1 := lo_163_3 hm0 h1d hm3 hm7 heq hs_e hs3
      have hl2 := lo_base1 hm0 (by norm_num) h2d
      have hl3 := lo_179_2 hm0 h3d hm3 hm7 heq hs_e hs3
      have hl4 := lo_191_5 hm0 h4d hm3 hm7 heq hs_e hs3
      have hl5 := lo_193_2 hm0 h5d hm3 hm7 heq hs_e hs3
      have hl6 := lo_199_2 hm0 h6d hm3 hm7 heq hs_e hs3
      exact close_mono7 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp7
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h67 hpf
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 hl6 (gap_211_223 hp7) (by norm_num) (by norm_num)

private lemma elim_163_173_179_191 {m p5 p6 p7 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h45 : 191 < p5) (h56 : p5 < p6) (h67 : p6 < p7)
    (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1) (hp7_o : p7 % 2 = 1)
    (h1d : 163 ∣ m) (h2d : 173 ∣ m) (h3d : 179 ∣ m) (h4d : 191 ∣ m) (h5d : p5 ∣ m) (h6d : p6 ∣ m)
    (hpf : m.primeFactors = {163, 173, 179, 191, p5, p6, p7}) : False := by
  by_cases h5_cut : 197 ≤ p5
  · have h6_cut : 199 ≤ p6 := (gap_197_199 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    have h7_cut : 211 ≤ p7 := (gap_199_211 hp7).resolve_left (not_le_of_gt (lt_of_le_of_lt h6_cut h67))
    exact elim_upper_m7 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 hp7 (by norm_num) (by norm_num) (by norm_num) h45 h56 h67 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut h7_cut (by norm_num)
  · have hlo : 193 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have hhi : p5 ≤ 193 := (gap_193_197 hp5).resolve_right h5_cut
    have hlist := primes_193_193 hlo hhi hp5
    simp only [Finset.mem_singleton] at hlist
    subst hlist
    exact elim_163_173_179_191_193 hm0 hm3 hm7 heq hs_e hs3 h56 h67 hp6 hp7 hp6_o hp7_o h1d h2d h3d h4d h5d h6d hpf

private lemma elim_163_173_179 {m p4 p5 p6 p7 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 179 < p4) (h45 : p4 < p5) (h56 : p5 < p6) (h67 : p6 < p7)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1) (hp7_o : p7 % 2 = 1)
    (h1d : 163 ∣ m) (h2d : 173 ∣ m) (h3d : 179 ∣ m) (h4d : p4 ∣ m) (h5d : p5 ∣ m) (h6d : p6 ∣ m)
    (hpf : m.primeFactors = {163, 173, 179, p4, p5, p6, p7}) : False := by
  by_cases h4_cut : 193 ≤ p4
  · have h5_cut : 197 ≤ p5 := (gap_193_197 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    have h6_cut : 199 ≤ p6 := (gap_197_199 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    have h7_cut : 211 ≤ p7 := (gap_199_211 hp7).resolve_left (not_le_of_gt (lt_of_le_of_lt h6_cut h67))
    exact elim_upper_m7 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 hp6 hp7 (by norm_num) (by norm_num) h34 h45 h56 h67 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut h6_cut h7_cut (by norm_num)
  · have hlo : 181 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 191 := (gap_191_193 hp4).resolve_right h4_cut
    have hlist := primes_181_191 hlo hhi hp4
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl
    · exact elim_163_173_179_181 hm0 hm3 hm7 heq hs_e hs3 h45 h56 h67 hp5 hp6 hp7 hp5_o hp6_o hp7_o h1d h2d h3d h4d h5d h6d hpf
    · exact elim_163_173_179_191 hm0 hm3 hm7 heq hs_e hs3 h45 h56 h67 hp5 hp6 hp7 hp5_o hp6_o hp7_o h1d h2d h3d h4d h5d h6d hpf

private lemma elim_163_173_181_191_193 {m p6 p7 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h56 : 193 < p6) (h67 : p6 < p7)
    (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp6_o : p6 % 2 = 1) (hp7_o : p7 % 2 = 1)
    (h1d : 163 ∣ m) (h2d : 173 ∣ m) (h3d : 181 ∣ m) (h4d : 191 ∣ m) (h5d : 193 ∣ m) (h6d : p6 ∣ m)
    (hpf : m.primeFactors = {163, 173, 181, 191, 193, p6, p7}) : False := by
  by_cases h6_cut : 199 ≤ p6
  · have h7_cut : 211 ≤ p7 := (gap_199_211 hp7).resolve_left (not_le_of_gt (lt_of_le_of_lt h6_cut h67))
    exact elim_upper_m7 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 hp7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 h67 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl le_rfl h6_cut h7_cut (by norm_num)
  · have hlo : 195 ≤ p6 := odd_ge_of_gt h56 (by decide) hp6_o
    have hhi : p6 ≤ 197 := (gap_197_199 hp6).resolve_right h6_cut
    have hlist := primes_195_197 hlo hhi hp6
    simp only [Finset.mem_singleton] at hlist
    subst hlist
    have hl1 := lo_163_3 hm0 h1d hm3 hm7 heq hs_e hs3
    have hl2 := lo_base1 hm0 (by norm_num) h2d
    have hl3 := lo_181_5 hm0 h3d hm3 hm7 heq hs_e hs3
    have hl4 := lo_191_5 hm0 h4d hm3 hm7 heq hs_e hs3
    have hl5 := lo_193_2 hm0 h5d hm3 hm7 heq hs_e hs3
    have hl6 := lo_197_2 hm0 h6d hm3 hm7 heq hs_e hs3
    exact close_mono7 211 223 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp7
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h67 hpf
      (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hl1 hl2 hl3 hl4 hl5 hl6 (gap_211_223 hp7) (by norm_num) (by norm_num)

private lemma elim_163_173_181_191 {m p5 p6 p7 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h45 : 191 < p5) (h56 : p5 < p6) (h67 : p6 < p7)
    (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1) (hp7_o : p7 % 2 = 1)
    (h1d : 163 ∣ m) (h2d : 173 ∣ m) (h3d : 181 ∣ m) (h4d : 191 ∣ m) (h5d : p5 ∣ m) (h6d : p6 ∣ m)
    (hpf : m.primeFactors = {163, 173, 181, 191, p5, p6, p7}) : False := by
  by_cases h5_cut : 197 ≤ p5
  · have h6_cut : 199 ≤ p6 := (gap_197_199 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    have h7_cut : 211 ≤ p7 := (gap_199_211 hp7).resolve_left (not_le_of_gt (lt_of_le_of_lt h6_cut h67))
    exact elim_upper_m7 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 hp7 (by norm_num) (by norm_num) (by norm_num) h45 h56 h67 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut h7_cut (by norm_num)
  · have hlo : 193 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have hhi : p5 ≤ 193 := (gap_193_197 hp5).resolve_right h5_cut
    have hlist := primes_193_193 hlo hhi hp5
    simp only [Finset.mem_singleton] at hlist
    subst hlist
    exact elim_163_173_181_191_193 hm0 hm3 hm7 heq hs_e hs3 h56 h67 hp6 hp7 hp6_o hp7_o h1d h2d h3d h4d h5d h6d hpf

private lemma elim_163_173_181 {m p4 p5 p6 p7 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 181 < p4) (h45 : p4 < p5) (h56 : p5 < p6) (h67 : p6 < p7)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1) (hp7_o : p7 % 2 = 1)
    (h1d : 163 ∣ m) (h2d : 173 ∣ m) (h3d : 181 ∣ m) (h4d : p4 ∣ m) (h5d : p5 ∣ m) (h6d : p6 ∣ m)
    (hpf : m.primeFactors = {163, 173, 181, p4, p5, p6, p7}) : False := by
  by_cases h4_cut : 193 ≤ p4
  · have h5_cut : 197 ≤ p5 := (gap_193_197 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    have h6_cut : 199 ≤ p6 := (gap_197_199 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    have h7_cut : 211 ≤ p7 := (gap_199_211 hp7).resolve_left (not_le_of_gt (lt_of_le_of_lt h6_cut h67))
    exact elim_upper_m7 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 hp6 hp7 (by norm_num) (by norm_num) h34 h45 h56 h67 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut h6_cut h7_cut (by norm_num)
  · have hlo : 183 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 191 := (gap_191_193 hp4).resolve_right h4_cut
    have hlist := primes_183_191 hlo hhi hp4
    simp only [Finset.mem_singleton] at hlist
    subst hlist
    exact elim_163_173_181_191 hm0 hm3 hm7 heq hs_e hs3 h45 h56 h67 hp5 hp6 hp7 hp5_o hp6_o hp7_o h1d h2d h3d h4d h5d h6d hpf

private lemma elim_163_173 {m p3 p4 p5 p6 p7 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 173 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6) (h67 : p6 < p7)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1) (hp7_o : p7 % 2 = 1)
    (h1d : 163 ∣ m) (h2d : 173 ∣ m) (h3d : p3 ∣ m) (h4d : p4 ∣ m) (h5d : p5 ∣ m) (h6d : p6 ∣ m)
    (hpf : m.primeFactors = {163, 173, p3, p4, p5, p6, p7}) : False := by
  by_cases h3_cut : 191 ≤ p3
  · have h4_cut : 193 ≤ p4 := (gap_191_193 hp4).resolve_left (not_le_of_gt (lt_of_le_of_lt h3_cut h34))
    have h5_cut : 197 ≤ p5 := (gap_193_197 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    have h6_cut : 199 ≤ p6 := (gap_197_199 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    have h7_cut : 211 ≤ p7 := (gap_199_211 hp7).resolve_left (not_le_of_gt (lt_of_le_of_lt h6_cut h67))
    exact elim_upper_m7 hm0 heq (by norm_num) (by norm_num) hp3 hp4 hp5 hp6 hp7 (by norm_num) h23 h34 h45 h56 h67 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h3_cut h4_cut h5_cut h6_cut h7_cut (by norm_num)
  · have hlo : 175 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hhi : p3 ≤ 181 := (gap_181_191 hp3).resolve_right h3_cut
    have hlist := primes_175_181 hlo hhi hp3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl
    · exact elim_163_173_179 hm0 hm3 hm7 heq hs_e hs3 h34 h45 h56 h67 hp4 hp5 hp6 hp7 hp4_o hp5_o hp6_o hp7_o h1d h2d h3d h4d h5d h6d hpf
    · exact elim_163_173_181 hm0 hm3 hm7 heq hs_e hs3 h34 h45 h56 h67 hp4 hp5 hp6 hp7 hp4_o hp5_o hp6_o hp7_o h1d h2d h3d h4d h5d h6d hpf

private lemma elim_163_179_181_191_193 {m p6 p7 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h56 : 193 < p6) (h67 : p6 < p7)
    (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp6_o : p6 % 2 = 1) (hp7_o : p7 % 2 = 1)
    (h1d : 163 ∣ m) (h2d : 179 ∣ m) (h3d : 181 ∣ m) (h4d : 191 ∣ m) (h5d : 193 ∣ m) (h6d : p6 ∣ m)
    (hpf : m.primeFactors = {163, 179, 181, 191, 193, p6, p7}) : False := by
  by_cases h6_cut : 199 ≤ p6
  · have h7_cut : 211 ≤ p7 := (gap_199_211 hp7).resolve_left (not_le_of_gt (lt_of_le_of_lt h6_cut h67))
    exact elim_upper_m7 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 hp7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h56 h67 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl le_rfl h6_cut h7_cut (by norm_num)
  · have hlo : 195 ≤ p6 := odd_ge_of_gt h56 (by decide) hp6_o
    have hhi : p6 ≤ 197 := (gap_197_199 hp6).resolve_right h6_cut
    have hlist := primes_195_197 hlo hhi hp6
    simp only [Finset.mem_singleton] at hlist
    subst hlist
    have hl1 := lo_163_3 hm0 h1d hm3 hm7 heq hs_e hs3
    have hl2 := lo_179_2 hm0 h2d hm3 hm7 heq hs_e hs3
    have hl3 := lo_181_5 hm0 h3d hm3 hm7 heq hs_e hs3
    have hl4 := lo_191_5 hm0 h4d hm3 hm7 heq hs_e hs3
    have hl5 := lo_193_2 hm0 h5d hm3 hm7 heq hs_e hs3
    have hl6 := lo_197_2 hm0 h6d hm3 hm7 heq hs_e hs3
    exact close_mono7 199 211 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp7
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h67 hpf
      (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hl1 hl2 hl3 hl4 hl5 hl6 (gap_199_211 hp7) (by norm_num) (by norm_num)

private lemma elim_163_179_181_191 {m p5 p6 p7 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h45 : 191 < p5) (h56 : p5 < p6) (h67 : p6 < p7)
    (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1) (hp7_o : p7 % 2 = 1)
    (h1d : 163 ∣ m) (h2d : 179 ∣ m) (h3d : 181 ∣ m) (h4d : 191 ∣ m) (h5d : p5 ∣ m) (h6d : p6 ∣ m)
    (hpf : m.primeFactors = {163, 179, 181, 191, p5, p6, p7}) : False := by
  by_cases h5_cut : 197 ≤ p5
  · have h6_cut : 199 ≤ p6 := (gap_197_199 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    have h7_cut : 211 ≤ p7 := (gap_199_211 hp7).resolve_left (not_le_of_gt (lt_of_le_of_lt h6_cut h67))
    exact elim_upper_m7 hm0 heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 hp7 (by norm_num) (by norm_num) (by norm_num) h45 h56 h67 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut h7_cut (by norm_num)
  · have hlo : 193 ≤ p5 := odd_ge_of_gt h45 (by decide) hp5_o
    have hhi : p5 ≤ 193 := (gap_193_197 hp5).resolve_right h5_cut
    have hlist := primes_193_193 hlo hhi hp5
    simp only [Finset.mem_singleton] at hlist
    subst hlist
    exact elim_163_179_181_191_193 hm0 hm3 hm7 heq hs_e hs3 h56 h67 hp6 hp7 hp6_o hp7_o h1d h2d h3d h4d h5d h6d hpf

private lemma elim_163_179_181 {m p4 p5 p6 p7 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h34 : 181 < p4) (h45 : p4 < p5) (h56 : p5 < p6) (h67 : p6 < p7)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1) (hp7_o : p7 % 2 = 1)
    (h1d : 163 ∣ m) (h2d : 179 ∣ m) (h3d : 181 ∣ m) (h4d : p4 ∣ m) (h5d : p5 ∣ m) (h6d : p6 ∣ m)
    (hpf : m.primeFactors = {163, 179, 181, p4, p5, p6, p7}) : False := by
  by_cases h4_cut : 193 ≤ p4
  · have h5_cut : 197 ≤ p5 := (gap_193_197 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    have h6_cut : 199 ≤ p6 := (gap_197_199 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    have h7_cut : 211 ≤ p7 := (gap_199_211 hp7).resolve_left (not_le_of_gt (lt_of_le_of_lt h6_cut h67))
    exact elim_upper_m7 hm0 heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 hp6 hp7 (by norm_num) (by norm_num) h34 h45 h56 h67 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut h6_cut h7_cut (by norm_num)
  · have hlo : 183 ≤ p4 := odd_ge_of_gt h34 (by decide) hp4_o
    have hhi : p4 ≤ 191 := (gap_191_193 hp4).resolve_right h4_cut
    have hlist := primes_183_191 hlo hhi hp4
    simp only [Finset.mem_singleton] at hlist
    subst hlist
    exact elim_163_179_181_191 hm0 hm3 hm7 heq hs_e hs3 h45 h56 h67 hp5 hp6 hp7 hp5_o hp6_o hp7_o h1d h2d h3d h4d h5d h6d hpf

private lemma elim_163_179 {m p3 p4 p5 p6 p7 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h23 : 179 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6) (h67 : p6 < p7)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1) (hp7_o : p7 % 2 = 1)
    (h1d : 163 ∣ m) (h2d : 179 ∣ m) (h3d : p3 ∣ m) (h4d : p4 ∣ m) (h5d : p5 ∣ m) (h6d : p6 ∣ m)
    (hpf : m.primeFactors = {163, 179, p3, p4, p5, p6, p7}) : False := by
  by_cases h3_cut : 191 ≤ p3
  · have h4_cut : 193 ≤ p4 := (gap_191_193 hp4).resolve_left (not_le_of_gt (lt_of_le_of_lt h3_cut h34))
    have h5_cut : 197 ≤ p5 := (gap_193_197 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    have h6_cut : 199 ≤ p6 := (gap_197_199 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    have h7_cut : 211 ≤ p7 := (gap_199_211 hp7).resolve_left (not_le_of_gt (lt_of_le_of_lt h6_cut h67))
    exact elim_upper_m7 hm0 heq (by norm_num) (by norm_num) hp3 hp4 hp5 hp6 hp7 (by norm_num) h23 h34 h45 h56 h67 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl h3_cut h4_cut h5_cut h6_cut h7_cut (by norm_num)
  · have hlo : 181 ≤ p3 := odd_ge_of_gt h23 (by decide) hp3_o
    have hhi : p3 ≤ 181 := (gap_181_191 hp3).resolve_right h3_cut
    have hlist := primes_181_181 hlo hhi hp3
    simp only [Finset.mem_singleton] at hlist
    subst hlist
    exact elim_163_179_181 hm0 hm3 hm7 heq hs_e hs3 h34 h45 h56 h67 hp4 hp5 hp6 hp7 hp4_o hp5_o hp6_o hp7_o h1d h2d h3d h4d h5d h6d hpf

private lemma elim_163 {m p2 p3 p4 p5 p6 p7 : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m)
    (hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2))
    (hs3 : ¬ 3 ∣ sigma 1 (m ^ 2))
    (h12 : 163 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6) (h67 : p6 < p7)
    (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime) (hp7 : p7.Prime)
    (hp2_o : p2 % 2 = 1) (hp3_o : p3 % 2 = 1) (hp4_o : p4 % 2 = 1) (hp5_o : p5 % 2 = 1) (hp6_o : p6 % 2 = 1) (hp7_o : p7 % 2 = 1)
    (h1d : 163 ∣ m) (h2d : p2 ∣ m) (h3d : p3 ∣ m) (h4d : p4 ∣ m) (h5d : p5 ∣ m) (h6d : p6 ∣ m)
    (hpf : m.primeFactors = {163, p2, p3, p4, p5, p6, p7}) : False := by
  by_cases h2_cut : 181 ≤ p2
  · have h3_cut : 191 ≤ p3 := (gap_181_191 hp3).resolve_left (not_le_of_gt (lt_of_le_of_lt h2_cut h23))
    have h4_cut : 193 ≤ p4 := (gap_191_193 hp4).resolve_left (not_le_of_gt (lt_of_le_of_lt h3_cut h34))
    have h5_cut : 197 ≤ p5 := (gap_193_197 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    have h6_cut : 199 ≤ p6 := (gap_197_199 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    have h7_cut : 211 ≤ p7 := (gap_199_211 hp7).resolve_left (not_le_of_gt (lt_of_le_of_lt h6_cut h67))
    exact elim_upper_m7 hm0 heq (by norm_num) hp2 hp3 hp4 hp5 hp6 hp7 h12 h23 h34 h45 h56 h67 hpf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl h2_cut h3_cut h4_cut h5_cut h6_cut h7_cut (by norm_num)
  · have hlo : 165 ≤ p2 := odd_ge_of_gt h12 (by decide) hp2_o
    have hhi : p2 ≤ 179 := (gap_179_181 hp2).resolve_right h2_cut
    have hlist := primes_165_179 hlo hhi hp2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl | rfl
    · exact elim_163_167 hm0 hm3 hm7 heq hs_e hs3 h23 h34 h45 h56 h67 hp3 hp4 hp5 hp6 hp7 hp3_o hp4_o hp5_o hp6_o hp7_o h1d h2d h3d h4d h5d h6d hpf
    · exact elim_163_173 hm0 hm3 hm7 heq hs_e hs3 h23 h34 h45 h56 h67 hp3 hp4 hp5 hp6 hp7 hp3_o hp4_o hp5_o hp6_o hp7_o h1d h2d h3d h4d h5d h6d hpf
    · exact elim_163_179 hm0 hm3 hm7 heq hs_e hs3 h23 h34 h45 h56 h67 hp3 hp4 hp5 hp6 hp7 hp3_o hp4_o hp5_o hp6_o hp7_o h1d h2d h3d h4d h5d h6d hpf

private lemma primes_127_167 {q : ℕ} (h1 : 127 ≤ q) (h2 : q ≤ 167) (hq : q.Prime) :
    q ∈ ({127, 131, 137, 139, 149, 151, 157, 163, 167} : Finset ℕ) := by
  interval_cases q <;> first | (simp; done) | exact absurd hq (by norm_num)

/-- Subcase `29 ≤ p1 ≤ 71` in `ω(m) = 7`. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → m.primeFactors.card = 7 →
    (∀ p : ℕ, p.Prime → p ∣ m → 29 ≤ p) →
    (∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ≤ 71) →
    (29 ∣ m → ∀ q : ℕ, q.Prime → q ∣ m → q = 29 ∨ 379 ≤ q) →
    (29 ∣ m → 841 ∣ m) → (83 ∣ m → 6889 ∣ m) →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m) →
    (∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m) →
    (∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2)) →
    ¬ 3 ∣ sigma 1 (m ^ 2) → ¬ 5 ∣ sigma 1 (m ^ 2) → ¬ 7 ∣ sigma 1 (m ^ 2) →
    ¬ 17 ∣ sigma 1 (m ^ 2) → ¬ 19 ∣ sigma 1 (m ^ 2) → ¬ 29 ∣ sigma 1 (m ^ 2) →
    ¬ 31 ∣ sigma 1 (m ^ 2) → ¬ 41 ∣ sigma 1 (m ^ 2) → ¬ 43 ∣ sigma 1 (m ^ 2) →
    ¬ 53 ∣ sigma 1 (m ^ 2) → ¬ 67 ∣ sigma 1 (m ^ 2) →
    13 ∣ m ^ 2 - 1 → 4 ∣ sigma 1 (m ^ 2) - m ^ 2 →
    26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 → False

/-- Subcase `73 ≤ p1 ≤ 113` in `ω(m) = 7`. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → m.primeFactors.card = 7 →
    (∀ p : ℕ, p.Prime → p ∣ m → 73 ≤ p) →
    (∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ≤ 113) →
    (83 ∣ m → 6889 ∣ m) →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m) →
    (∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m) →
    (∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2)) →
    ¬ 3 ∣ sigma 1 (m ^ 2) → ¬ 5 ∣ sigma 1 (m ^ 2) → ¬ 7 ∣ sigma 1 (m ^ 2) →
    ¬ 17 ∣ sigma 1 (m ^ 2) → ¬ 19 ∣ sigma 1 (m ^ 2) → ¬ 29 ∣ sigma 1 (m ^ 2) →
    ¬ 31 ∣ sigma 1 (m ^ 2) → ¬ 41 ∣ sigma 1 (m ^ 2) → ¬ 43 ∣ sigma 1 (m ^ 2) →
    ¬ 53 ∣ sigma 1 (m ^ 2) → ¬ 67 ∣ sigma 1 (m ^ 2) →
    13 ∣ m ^ 2 - 1 → 4 ∣ sigma 1 (m ^ 2) - m ^ 2 →
    26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 → False

/-- Subcase `127 ≤ p1 ≤ 157` in `ω(m) = 7`. -/
def H3 : Prop :=
  ∀ m : ℕ, Odd m → m.primeFactors.card = 7 →
    (∀ p : ℕ, p.Prime → p ∣ m → 127 ≤ p) →
    (∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ≤ 157) →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m) →
    (∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m) →
    (∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2)) →
    ¬ 3 ∣ sigma 1 (m ^ 2) → ¬ 5 ∣ sigma 1 (m ^ 2) → ¬ 7 ∣ sigma 1 (m ^ 2) →
    ¬ 17 ∣ sigma 1 (m ^ 2) → ¬ 19 ∣ sigma 1 (m ^ 2) → ¬ 29 ∣ sigma 1 (m ^ 2) →
    ¬ 31 ∣ sigma 1 (m ^ 2) → ¬ 41 ∣ sigma 1 (m ^ 2) → ¬ 43 ∣ sigma 1 (m ^ 2) →
    ¬ 53 ∣ sigma 1 (m ^ 2) → ¬ 67 ∣ sigma 1 (m ^ 2) →
    13 ∣ m ^ 2 - 1 → 4 ∣ sigma 1 (m ^ 2) - m ^ 2 →
    26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 → False

theorem main : H1 → H2 → H3 → OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 h3 m hodd hc7 hge29 hle167 hgap29 hm3 hm7 h841 h6889 hs_e
    hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq
  have hm0 : m ≠ 0 := by rintro rfl; simp at hodd
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, h12, h23, h34, h45, h56, h67,
    hp1, hp2, hp3, hp4, hp5, hp6, hp7, h1d, h2d, h3d, h4d, h5d, h6d, h7d, hpf⟩ :=
    omega7_decompose hm0 hc7
  have hodd_p : ∀ {p : ℕ}, p.Prime → p ∣ m → p % 2 = 1 := fun hp hd =>
    Nat.odd_iff.mp (Odd.of_dvd_nat hodd hd)
  have hp1_o := hodd_p hp1 h1d; have hp2_o := hodd_p hp2 h2d; have hp3_o := hodd_p hp3 h3d
  have hp4_o := hodd_p hp4 h4d; have hp5_o := hodd_p hp5 h5d; have hp6_o := hodd_p hp6 h6d; have hp7_o := hodd_p hp7 h7d
  have hp1_le : p1 ≤ 167 := by
    obtain ⟨q, hqp, hqd, hq167⟩ := hle167
    have hqmem : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqd, hm0⟩
    rw [hpf] at hqmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hqmem
    rcases hqmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> linarith only [h12, h23, h34, h45, h56, h67, hq167]
  have hge_range : ∀ lo : ℕ, lo ≤ p1 → ∀ q : ℕ, q.Prime → q ∣ m → lo ≤ q := by
    intro lo hlo q hqp hqd
    have hqm : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqd, hm0⟩
    rw [hpf] at hqm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
    rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> linarith only [hlo, h12, h23, h34, h45, h56, h67]
  by_cases h71 : p1 ≤ 71
  · exact h1 m hodd hc7 hge29 ⟨p1, hp1, h1d, h71⟩ hgap29 h841 h6889 hm3 hm7 hs_e hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq
  · have hp1_73 : 73 ≤ p1 := by omega
    by_cases h113 : p1 ≤ 113
    · exact h2 m hodd hc7 (hge_range 73 hp1_73) ⟨p1, hp1, h1d, h113⟩ h6889 hm3 hm7 hs_e hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq
    · have hp1_127 : 127 ≤ p1 := by
        have h115 : 115 ≤ p1 := by omega
        by_contra hlt; push Not at hlt
        interval_cases p1 <;> first | exact absurd hp1_o (by decide) | exact absurd hp1 (by norm_num)
      have hp1_list := primes_127_167 hp1_127 hp1_le hp1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp1_list
      rcases hp1_list with hle | hle | hle | hle | hle | hle | hle | rfl | rfl
      · exact h3 m hodd hc7 (hge_range 127 (by omega)) ⟨p1, hp1, h1d, by omega⟩ hm3 hm7 hs_e hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq
      · exact h3 m hodd hc7 (hge_range 127 (by omega)) ⟨p1, hp1, h1d, by omega⟩ hm3 hm7 hs_e hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq
      · exact h3 m hodd hc7 (hge_range 127 (by omega)) ⟨p1, hp1, h1d, by omega⟩ hm3 hm7 hs_e hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq
      · exact h3 m hodd hc7 (hge_range 127 (by omega)) ⟨p1, hp1, h1d, by omega⟩ hm3 hm7 hs_e hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq
      · exact h3 m hodd hc7 (hge_range 127 (by omega)) ⟨p1, hp1, h1d, by omega⟩ hm3 hm7 hs_e hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq
      · exact h3 m hodd hc7 (hge_range 127 (by omega)) ⟨p1, hp1, h1d, by omega⟩ hm3 hm7 hs_e hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq
      · exact h3 m hodd hc7 (hge_range 127 (by omega)) ⟨p1, hp1, h1d, by omega⟩ hm3 hm7 hs_e hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 h13 h4 heq
      · exact elim_163 hm0 hm3 hm7 heq hs_e hs3 h12 h23 h34 h45 h56 h67 hp2 hp3 hp4 hp5 hp6 hp7 hp2_o hp3_o hp4_o hp5_o hp6_o hp7_o h1d h2d h3d h4d h5d h6d hpf
      · exact elim_167 hm0 hm3 hm7 heq hs_e hs3 h12 h23 h34 h45 h56 h67 hp2 hp3 hp4 hp5 hp6 hp7 hp2_o hp3_o hp4_o hp5_o hp6_o hp7_o h1d h2d h3d h4d h5d h6d hpf

end OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1

