import OMAReductions.R_mse_3206134_R2_H1_R2
import Mathlib

/-!
Sub-reduction of `mse-3206134.R2.H1.R2.H3` (narrow even-digit arithmetic-progression products).

We convert `p / 10 ^ k = q` into `IsPalindrome p`, split off all products with at most `18` digits
(`k ≤ 9`, `H1`) and all progressions with `100 < a ≤ 300` (`H2`), and partition the remaining
`10 ≤ k`, `300 < a` regime into the `5`-multiple odd-product branch (`H3`, where `p % 10 = 5` and
`2 ^ n * 5 * 10 ^ (2 * k - 1) < c ^ n ∧ (c - 1) ^ n < 2 ^ n * 6 * 10 ^ (2 * k - 1)`) and the
`5`-coprime step-multiple branch (`H4`, where `d % 5 = 0`, `a % 5 ≠ 0`, `16 ∣ p` when even, and
exact modular invariants hold).

Source: https://math.stackexchange.com/questions/3206134
-- Credit: @bigdegenenergy
-/

namespace OMA.R_mse_3206134_R2_H1_R2_H3_R1

open Finset OMA.S_mse_3206134

private theorem digits_length_eq_two_mul {p k : ℕ} (hk : 0 < k)
    (hlo : 10 ^ (2 * k - 1) ≤ p) (hhi : p < 10 ^ (2 * k)) :
    (Nat.digits 10 p).length = 2 * k := by
  have hle : (Nat.digits 10 p).length ≤ 2 * k :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) p).mpr hhi
  have hgt : 2 * k - 1 < (Nat.digits 10 p).length :=
    (Nat.lt_digits_length_iff (by decide : 1 < 10) p).mpr hlo
  omega

private theorem isPalindrome_of_div_eq_q {p k : ℕ} (hk : 0 < k)
    (hlo : 10 ^ (2 * k - 1) ≤ p) (hhi : p < 10 ^ (2 * k)) (h10 : p % 10 ≠ 0)
    (hdiv : p / 10 ^ k = Nat.ofDigits 10 (Nat.digitsAppend 10 k (p % 10 ^ k)).reverse) :
    IsPalindrome p := by
  let D := Nat.digits 10 p
  have hpos : 0 < p := lt_of_lt_of_le (by positivity) hlo
  have hlen : D.length = 2 * k := digits_length_eq_two_mul hk hlo hhi
  have htake_len : (D.take k).length = k :=
    List.length_take.trans (Nat.min_eq_left (by omega))
  have htake_lt : ∀ x ∈ D.take k, x < 10 := fun _ hx =>
    Nat.digits_lt_base (by decide) (List.mem_of_mem_take hx)
  have hmod : p % 10 ^ k = Nat.ofDigits 10 (D.take k) :=
    Nat.self_mod_pow_eq_ofDigits_take k p (by decide)
  have hdrop : p / 10 ^ k = Nat.ofDigits 10 (D.drop k) :=
    Nat.self_div_pow_eq_ofDigits_drop k p (by decide)
  have happ : Nat.digitsAppend 10 k (p % 10 ^ k) = D.take k := by
    rw [hmod]
    exact (Nat.setInvOn_digitsAppend_ofDigits (by decide) k).1 ⟨htake_len, htake_lt⟩
  rw [hdrop, happ] at hdiv
  have hdrop_lt : ∀ x ∈ D.drop k, x < 10 := fun _ hx =>
    Nat.digits_lt_base (by decide) (List.mem_of_mem_drop hx)
  have hrev_lt : ∀ x ∈ (D.take k).reverse, x < 10 := fun _ hx =>
    htake_lt _ (List.mem_reverse.mp hx)
  have hDne : D ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hpos.ne'
  have hDlast : D.getLast hDne ≠ 0 := Nat.getLast_digit_ne_zero 10 hpos.ne'
  have hdrop_last : ∀ h : D.drop k ≠ [], (D.drop k).getLast h ≠ 0 := by
    intro h
    have hsome : (D.drop k).getLast? = some ((D.drop k).getLast h) := List.getLast?_eq_some_getLast h
    have hsomeD : D.getLast? = some (D.getLast hDne) := List.getLast?_eq_some_getLast hDne
    have hsplit : D = D.take k ++ D.drop k := (List.take_append_drop k D).symm
    conv_lhs at hsomeD => rw [hsplit]
    rw [List.getLast?_append_of_ne_nil _ h, hsome, Option.some.injEq] at hsomeD
    rw [hsomeD]
    exact hDlast
  have hDcons : D = p % 10 :: Nat.digits 10 (p / 10) :=
    Nat.digits_def' (by decide) hpos
  have htake_eq : D.take k = p % 10 :: (Nat.digits 10 (p / 10)).take (k - 1) := by
    conv_lhs => rw [hDcons]
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [hm, List.take_succ_cons]
    simp
  have hrev_last : ∀ h : (D.take k).reverse ≠ [], (D.take k).reverse.getLast h ≠ 0 := by
    intro h
    have hrev_some : (D.take k).reverse.getLast? = some (p % 10) := by
      rw [htake_eq, List.reverse_cons, List.getLast?_concat]
    rw [List.getLast?_eq_some_getLast h, Option.some.injEq] at hrev_some
    rw [hrev_some]
    exact h10
  have heq_lists : D.drop k = (D.take k).reverse := by
    have h1 := Nat.digits_ofDigits 10 (by decide) (D.drop k) hdrop_lt hdrop_last
    have h2 := Nat.digits_ofDigits 10 (by decide) (D.take k).reverse hrev_lt hrev_last
    rw [← h1, ← h2, hdiv]
  unfold IsPalindrome
  change D.reverse = D
  have hsplit : D = D.take k ++ (D.take k).reverse := by
    conv_lhs => rw [← List.take_append_drop k D, heq_lists]
  conv_lhs => rw [hsplit]
  rw [List.reverse_append, List.reverse_reverse, ← hsplit]

private theorem q_bounds_of_mod_ten_eq_five {p k : ℕ} (hk : 0 < k)
    (hlo : 10 ^ (2 * k - 1) ≤ p) (hhi : p < 10 ^ (2 * k)) (h5 : p % 10 = 5) :
    let q := Nat.ofDigits 10 (Nat.digitsAppend 10 k (p % 10 ^ k)).reverse
    5 * 10 ^ (k - 1) ≤ q ∧ q < 6 * 10 ^ (k - 1) := by
  dsimp only
  let D := Nat.digits 10 p
  have hpos : 0 < p := lt_of_lt_of_le (by positivity) hlo
  have hlen : D.length = 2 * k := digits_length_eq_two_mul hk hlo hhi
  have htake_len : (D.take k).length = k :=
    List.length_take.trans (Nat.min_eq_left (by omega))
  have htake_lt : ∀ x ∈ D.take k, x < 10 := fun _ hx =>
    Nat.digits_lt_base (by decide) (List.mem_of_mem_take hx)
  have hmod : p % 10 ^ k = Nat.ofDigits 10 (D.take k) :=
    Nat.self_mod_pow_eq_ofDigits_take k p (by decide)
  have happ : Nat.digitsAppend 10 k (p % 10 ^ k) = D.take k := by
    rw [hmod]
    exact (Nat.setInvOn_digitsAppend_ofDigits (by decide) k).1 ⟨htake_len, htake_lt⟩
  rw [happ]
  have hDcons : D = 5 :: Nat.digits 10 (p / 10) := by
    rw [← h5]
    exact Nat.digits_def' (by decide) hpos
  have htake_eq : D.take k = 5 :: (Nat.digits 10 (p / 10)).take (k - 1) := by
    conv_lhs => rw [hDcons]
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [hm, List.take_succ_cons]
    simp
  let R := ((Nat.digits 10 (p / 10)).take (k - 1)).reverse
  have hsub_len : (Nat.digits 10 (p / 10)).length = 2 * k - 1 := by
    have h1 : D.length = (Nat.digits 10 (p / 10)).length + 1 := by
      rw [hDcons, List.length_cons]
    omega
  have hR_len : R.length = k - 1 := by
    dsimp [R]
    rw [List.length_reverse, List.length_take]
    omega
  have hR_lt : ∀ x ∈ R, x < 10 := fun _ hx =>
    Nat.digits_lt_base (by decide) (List.mem_of_mem_take (List.mem_reverse.mp hx))
  have hR_bound : Nat.ofDigits 10 R < 10 ^ (k - 1) := by
    rw [← hR_len]
    exact Nat.ofDigits_lt_base_pow_length (by decide) hR_lt
  rw [htake_eq, List.reverse_cons]
  change 5 * 10 ^ (k - 1) ≤ Nat.ofDigits 10 (R ++ [5]) ∧
    Nat.ofDigits 10 (R ++ [5]) < 6 * 10 ^ (k - 1)
  rw [Nat.ofDigits_append, hR_len, Nat.ofDigits_singleton]
  omega

private theorem n_lt_k {n a d k : ℕ} (hn : 1 ≤ n) (ha : 100 < a)
    (hlt : (∏ i ∈ range n, (a + i * d)) < 10 ^ (2 * k)) : n < k := by
  have hge : 10 ^ (2 * n) < ∏ i ∈ range n, (a + i * d) := by
    have h100 : (100 : ℕ) ^ n < ∏ i ∈ range n, (a + i * d) := by
      have hprod : ∏ i ∈ range n, (100 : ℕ) < ∏ i ∈ range n, (a + i * d) := by
        refine prod_lt_prod_of_nonempty (fun _ _ => by positivity) (fun i _ => by omega)
          ⟨0, mem_range.mpr (by omega)⟩
      simpa [prod_const, card_range] using hprod
    have hpow : 10 ^ (2 * n) = 100 ^ n := by
      rw [pow_mul]
      norm_num
    rwa [hpow]
  have hpow_lt : 10 ^ (2 * n) < 10 ^ (2 * k) := hge.trans hlt
  have h2 : 2 * n < 2 * k := (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp hpow_lt
  omega

private theorem five_hit (a d : ℕ) (hd : d % 5 ≠ 0) :
    ∃ i : Fin 5, 5 ∣ a + i.val * d := by
  have small : ∀ u v : Fin 5, v ≠ 0 →
      ∃ i : Fin 5, (u.val + i.val * v.val) % 5 = 0 := by decide
  let u : Fin 5 := ⟨a % 5, Nat.mod_lt _ (by decide)⟩
  let v : Fin 5 := ⟨d % 5, Nat.mod_lt _ (by decide)⟩
  have hv : v ≠ 0 := fun h => hd (congrArg Fin.val h)
  obtain ⟨i, hi⟩ := small u v hv
  have hr : a % 5 + i.val * (d % 5) ≡ a + i.val * d [MOD 5] :=
    (Nat.mod_modEq a 5).add ((Nat.mod_modEq d 5).mul_left i.val)
  change (a % 5 + i.val * (d % 5)) % 5 = 0 at hi
  unfold Nat.ModEq at hr
  exact ⟨i, Nat.dvd_of_mod_eq_zero (hr.symm.trans hi)⟩

private theorem prod_odd_of_odd_even {n a d : ℕ} (ha : a % 2 = 1) (hd : d % 2 = 0) :
    (∏ i ∈ range n, (a + i * d)) % 2 = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, Nat.mul_mod, ih]
    have hstep : (a + n * d) % 2 = 1 := by
      rw [Nat.add_mod, Nat.mul_mod, ha, hd]
      simp
    rw [hstep]

private theorem prod_even_of_not_odd_even {n a d : ℕ} (hn : 2 ≤ n)
    (h : ¬ (a % 2 = 1 ∧ d % 2 = 0)) :
    (∏ i ∈ range n, (a + i * d)) % 2 = 0 := by
  apply Nat.mod_eq_zero_of_dvd
  by_cases ha2 : a % 2 = 0
  · have h0 : 2 ∣ a + 0 * d := by simpa using Nat.dvd_of_mod_eq_zero ha2
    exact h0.trans (dvd_prod_of_mem _ (mem_range.mpr (by omega)))
  · have hd2 : d % 2 = 1 := by omega
    have h1 : 2 ∣ a + 1 * d := by
      apply Nat.dvd_of_mod_eq_zero
      omega
    exact h1.trans (dvd_prod_of_mem _ (mem_range.mpr (by omega)))

private theorem prod_five_dvd {n a d : ℕ} (hn : 5 ≤ n) (h : d % 5 ≠ 0 ∨ a % 5 = 0) :
    5 ∣ ∏ i ∈ range n, (a + i * d) := by
  rcases h with hd5 | ha5
  · obtain ⟨i, hi⟩ := five_hit a d hd5
    exact hi.trans (dvd_prod_of_mem _ (mem_range.mpr (i.isLt.trans_le hn)))
  · have h0 : 5 ∣ a + 0 * d := by simpa using Nat.dvd_of_mod_eq_zero ha5
    exact h0.trans (dvd_prod_of_mem _ (mem_range.mpr (by omega)))

private theorem prod_mod_five (n a d : ℕ) (hd5 : d % 5 = 0) :
    (∏ i ∈ range n, (a + i * d)) % 5 = a ^ n % 5 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, pow_succ, Nat.mul_mod, ih]
    have hstep : (a + n * d) % 5 = a % 5 := by
      rw [Nat.add_mod, Nat.mul_mod, hd5]
      simp
    rw [hstep, ← Nat.mul_mod]

private theorem two_pow_dvd_of_even_even {n a d : ℕ} (ha2 : a % 2 = 0) (hd2 : d % 2 = 0) :
    2 ^ n ∣ ∏ i ∈ range n, (a + i * d) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, pow_succ]
    refine Nat.mul_dvd_mul ih ?_
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, Nat.mul_mod, ha2, hd2]
    simp

private theorem sixteen_dvd_of_odd_step {n a d : ℕ} (hn : 6 ≤ n) (hd2 : d % 2 = 1) :
    16 ∣ ∏ i ∈ range n, (a + i * d) := by
  have check6 : ∀ u v : Fin 16, v.val % 2 = 1 →
      (∏ i ∈ range 6, (u.val + i * v.val)) % 16 = 0 := by decide +kernel
  let u : Fin 16 := ⟨a % 16, Nat.mod_lt _ (by decide)⟩
  let v : Fin 16 := ⟨d % 16, Nat.mod_lt _ (by decide)⟩
  have hv : v.val % 2 = 1 := by
    change (d % 16) % 2 = 1
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 16)]
    exact hd2
  have h16_small : (∏ i ∈ range 6, (u.val + i * v.val)) % 16 = 0 := check6 u v hv
  have hcong : ∀ m, (∏ i ∈ range m, (u.val + i * v.val)) ≡
      ∏ i ∈ range m, (a + i * d) [MOD 16] := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [prod_range_succ, prod_range_succ]
      exact ih.mul ((Nat.mod_modEq a 16).add ((Nat.mod_modEq d 16).mul_left m))
  have h6 : 16 ∣ ∏ i ∈ range 6, (a + i * d) := by
    apply Nat.dvd_of_mod_eq_zero
    have hc := hcong 6
    unfold Nat.ModEq at hc
    rw [← hc]
    exact h16_small
  exact h6.trans (prod_dvd_prod_of_subset (range 6) (range n) _ (range_mono hn))

private theorem sixteen_dvd_of_even_prod {n a d : ℕ} (hn : 6 ≤ n)
    (h : a % 2 = 0 ∨ d % 2 = 1) : 16 ∣ ∏ i ∈ range n, (a + i * d) := by
  by_cases hd2 : d % 2 = 1
  · exact sixteen_dvd_of_odd_step hn hd2
  · have ha2 : a % 2 = 0 := by omega
    have h2 : 2 ^ 4 ∣ 2 ^ n := Nat.pow_dvd_pow 2 (by omega)
    exact h2.trans (two_pow_dvd_of_even_even ha2 (by omega))

private theorem mod_ten_four_dvd_n {n a p : ℕ} (ha5 : a % 5 ≠ 0) (hp2 : p % 2 = 0)
    (hp5 : p % 5 = a ^ n % 5) (hn4 : 4 ∣ n) : p % 10 = 6 := by
  obtain ⟨q, rfl⟩ := hn4
  have hpow : a ^ (4 * q) = (a ^ q) ^ 4 := by rw [Nat.mul_comm, pow_mul]
  have hq5 : (a ^ q) % 5 ≠ 0 := by
    intro hz
    have hd : 5 ∣ a ^ q := Nat.dvd_of_mod_eq_zero hz
    have hprime : Nat.Prime 5 := by decide
    exact ha5 (Nat.mod_eq_zero_of_dvd (hprime.dvd_of_dvd_pow hd))
  have hquad : ∀ x : Fin 5, x.val ≠ 0 → (x.val ^ 4) % 5 = 1 := by decide
  let x : Fin 5 := ⟨(a ^ q) % 5, Nat.mod_lt _ (by decide)⟩
  have hres := hquad x hq5
  have hcong : x.val ^ 4 ≡ (a ^ q) ^ 4 [MOD 5] := (Nat.mod_modEq (a ^ q) 5).pow 4
  unfold Nat.ModEq at hcong
  rw [← hpow] at hcong
  have hmod5 : p % 5 = 1 := by
    rw [hp5, ← hcong]
    exact hres
  omega

private theorem block_five_mod_25 (b d : ℕ) (hd5 : d % 5 = 0) :
    (∏ j ∈ range 5, (b + j * d)) ≡ b ^ 5 [MOD 25] := by
  obtain ⟨t, rfl⟩ := Nat.dvd_of_mod_eq_zero hd5
  have hprod : ∏ j ∈ range 5, (b + j * (5 * t)) =
      b * (b + 5 * t) * (b + 2 * (5 * t)) * (b + 3 * (5 * t)) * (b + 4 * (5 * t)) := by
    simp [prod_range_succ]
  have hexp : b * (b + 5 * t) * (b + 2 * (5 * t)) * (b + 3 * (5 * t)) * (b + 4 * (5 * t)) =
      b ^ 5 + (2 * b ^ 4 * t + 35 * b ^ 3 * t ^ 2 + 250 * b ^ 2 * t ^ 3 + 600 * b * t ^ 4) * 25 := by
    ring
  unfold Nat.ModEq
  rw [hprod, hexp, Nat.add_mul_mod_self_right]

private theorem prod_mod_25_of_five_dvd (n a d : ℕ) (hd5 : d % 5 = 0) (hn5 : 5 ∣ n) :
    (∏ i ∈ range n, (a + i * d)) % 25 = a ^ n % 25 := by
  obtain ⟨q, rfl⟩ := hn5
  obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hd5
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_add, Nat.mul_one, prod_range_add]
    have hblock : (∏ j ∈ range 5, (a + (5 * q + j) * d)) ≡ (a + 5 * q * d) ^ 5 [MOD 25] := by
      have hrewrite : (∏ j ∈ range 5, (a + (5 * q + j) * d)) =
          ∏ j ∈ range 5, ((a + 5 * q * d) + j * d) := by
        refine prod_congr rfl fun j _ => ?_
        ring
      rw [hrewrite]
      exact block_five_mod_25 (a + 5 * q * d) d hd5
    have hshift : (a + 5 * q * d) ≡ a [MOD 25] := by
      rw [ht]
      have hs : a + 5 * q * (5 * t) = a + (q * t) * 25 := by ring
      unfold Nat.ModEq
      rw [hs, Nat.add_mul_mod_self_right]
    have hblock' : (∏ j ∈ range 5, (a + (5 * q + j) * d)) ≡ a ^ 5 [MOD 25] :=
      hblock.trans (hshift.pow 5)
    have ih' : (∏ i ∈ range (5 * q), (a + i * d)) ≡ a ^ (5 * q) [MOD 25] := ih
    have hcomb := ih'.mul hblock'
    unfold Nat.ModEq at hcomb
    rw [← pow_add] at hcomb
    exact hcomb

private theorem prod_mod_100_of_twenty_dvd {n a d : ℕ} (ha5 : a % 5 ≠ 0) (hd5 : d % 5 = 0)
    (h16 : 16 ∣ ∏ i ∈ range n, (a + i * d)) (hn20 : 20 ∣ n) :
    (∏ i ∈ range n, (a + i * d)) % 100 = 76 := by
  have hn5 : 5 ∣ n := (show 5 ∣ 20 by decide).trans hn20
  have hmod25 := prod_mod_25_of_five_dvd n a d hd5 hn5
  obtain ⟨q, rfl⟩ := hn20
  have hpow : a ^ (20 * q) = (a ^ q) ^ 20 := by rw [Nat.mul_comm, pow_mul]
  have hq5 : (a ^ q) % 5 ≠ 0 := by
    intro hz
    have hd : 5 ∣ a ^ q := Nat.dvd_of_mod_eq_zero hz
    have hprime : Nat.Prime 5 := by decide
    exact ha5 (Nat.mod_eq_zero_of_dvd (hprime.dvd_of_dvd_pow hd))
  have hcheck : ∀ x : Fin 25, x.val % 5 ≠ 0 → (x.val ^ 20) % 25 = 1 := by decide
  let x : Fin 25 := ⟨(a ^ q) % 25, Nat.mod_lt _ (by decide)⟩
  have hx5 : x.val % 5 ≠ 0 := by
    have h5d : (a ^ q) % 25 % 5 = (a ^ q) % 5 := Nat.mod_mod_of_dvd _ (by decide)
    change (a ^ q) % 25 % 5 ≠ 0
    rw [h5d]
    exact hq5
  have hres := hcheck x hx5
  have hcong : x.val ^ 20 ≡ (a ^ q) ^ 20 [MOD 25] := (Nat.mod_modEq (a ^ q) 25).pow 20
  unfold Nat.ModEq at hcong
  rw [← hpow] at hcong
  have hp25 : (∏ i ∈ range (20 * q), (a + i * d)) % 25 = 1 := by
    rw [hmod25, ← hcong]
    exact hres
  have hp4 : (∏ i ∈ range (20 * q), (a + i * d)) % 4 = 0 :=
    Nat.mod_eq_zero_of_dvd ((by decide : 4 ∣ 16).trans h16)
  omega

private theorem prod_succ_mod_100 (m a d : ℕ) (hd10 : d % 10 = 0) :
    (∏ i ∈ range (m + 1), (a + i * d)) % 100 =
      (a ^ (m + 1) + (∑ i ∈ range (m + 1), i) * a ^ m * d) % 100 := by
  obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hd10
  induction m with
  | zero => simp
  | succ m ih =>
    have hmod : (∏ i ∈ range (m + 1), (a + i * d)) ≡
        a ^ (m + 1) + (∑ i ∈ range (m + 1), i) * a ^ m * d [MOD 100] := ih
    rw [prod_range_succ (fun i => a + i * d) (m + 1), sum_range_succ (fun i => i) (m + 1)]
    have hmul : (∏ i ∈ range (m + 1), (a + i * d)) * (a + (m + 1) * d) ≡
        (a ^ (m + 1) + (∑ i ∈ range (m + 1), i) * a ^ m * d) * (a + (m + 1) * d) [MOD 100] :=
      hmod.mul_right (a + (m + 1) * d)
    have hring : (a ^ (m + 1) + (∑ i ∈ range (m + 1), i) * a ^ m * d) * (a + (m + 1) * d) =
        (a ^ (m + 2) + ((∑ i ∈ range (m + 1), i) + (m + 1)) * a ^ (m + 1) * d) +
          ((∑ i ∈ range (m + 1), i) * (m + 1) * a ^ m) * d ^ 2 := by ring
    have hd100 : 100 ∣ d ^ 2 := by
      rw [ht]
      refine ⟨t ^ 2, by ring⟩
    obtain ⟨s, hs⟩ := hd100
    have hmod_cancel :
        (a ^ (m + 2) + (∑ i ∈ range (m + 1), i + (m + 1)) * a ^ (m + 1) * d +
          (∑ i ∈ range (m + 1), i) * (m + 1) * a ^ m * (100 * s)) % 100 =
        (a ^ (m + 1 + 1) + (∑ i ∈ range (m + 1), i + (m + 1)) * a ^ (m + 1) * d) % 100 := by
      have hmul100 :
          a ^ (m + 2) + (∑ i ∈ range (m + 1), i + (m + 1)) * a ^ (m + 1) * d +
            (∑ i ∈ range (m + 1), i) * (m + 1) * a ^ m * (100 * s) =
          (a ^ (m + 1 + 1) + (∑ i ∈ range (m + 1), i + (m + 1)) * a ^ (m + 1) * d) +
            ((∑ i ∈ range (m + 1), i) * (m + 1) * a ^ m * s) * 100 := by ring
      rw [hmul100, Nat.add_mul_mod_self_right]
    unfold Nat.ModEq at hmul
    rw [hmul, hring, hs, hmod_cancel]

private theorem prod_mod_100_of_ten_dvd {n : ℕ} (hn : 1 ≤ n) (a d : ℕ) (hd10 : d % 10 = 0) :
    (∏ i ∈ range n, (a + i * d)) % 100 =
      (a ^ n + (∑ i ∈ range n, i) * a ^ (n - 1) * d) % 100 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  simpa using prod_succ_mod_100 m a d hd10

private theorem eleven_hit_of_dvd {n a d : ℕ}
    (h11 : (∏ i ∈ range n, (a + i * d)) % 11 = 0) :
    ∃ i < min n 11, 11 ∣ a + i * d := by
  have hdvd : 11 ∣ ∏ i ∈ range n, (a + i * d) := Nat.dvd_of_mod_eq_zero h11
  have hprime : Nat.Prime 11 := by decide
  have hex_aux : ∀ m, 11 ∣ ∏ j ∈ range m, (a + j * d) → ∃ j < m, 11 ∣ a + j * d := by
    intro m hm
    induction m with
    | zero =>
      simp at hm
    | succ m ih =>
      rw [prod_range_succ] at hm
      rcases hprime.dvd_mul.mp hm with hb | hl
      · obtain ⟨j, hj, hjdiv⟩ := ih hb
        exact ⟨j, hj.trans (Nat.lt_succ_self m), hjdiv⟩
      · exact ⟨m, Nat.lt_succ_self m, hl⟩
  obtain ⟨j, hj_lt, hj_div⟩ := hex_aux n hdvd
  have hmod : j % 11 < min n 11 :=
    lt_min ((Nat.mod_le j 11).trans_lt hj_lt) (Nat.mod_lt _ (by decide))
  have hres : a + (j % 11) * d ≡ a + j * d [MOD 11] :=
    ((Nat.mod_modEq j 11).mul_right d).add_left a
  unfold Nat.ModEq at hres
  exact ⟨j % 11, hmod, Nat.dvd_of_mod_eq_zero (hres.trans (Nat.mod_eq_zero_of_dvd hj_div))⟩

private theorem mod_ten_eq_five_of_two_five {m : ℕ} (h2 : m % 2 = 1) (h5 : m % 5 = 0) :
    m % 10 = 5 := by omega

private theorem mod_ten_zero_of_two_five {m : ℕ} (h2 : m % 2 = 0) (h5 : m % 5 = 0) :
    m % 10 = 0 := by omega

/-- Small-product branch (`k ≤ 9`, i.e. `p < 10 ^ 18`). -/
def H1 : Prop :=
  ∀ n a d k : ℕ, 6 ≤ n → 100 < a → 0 < d →
    ((n - 1) * d - 1) ^ 2 < 4 * a → 0 < k → k ≤ 9 →
    (∀ e : ℕ, 2 * a + (n - 1) * d ≠ 2 * 10 ^ e) →
    let p := ∏ i ∈ range n, (a + i * d)
    10 ^ (2 * k - 1) ≤ p → p < 10 ^ (2 * k) →
    p % 10 ≠ 0 → p % 11 = 0 →
    ¬ IsPalindrome p

/-- Small-start branch (`10 ≤ k` and `100 < a ≤ 300`). -/
def H2 : Prop :=
  ∀ n a d k : ℕ, 6 ≤ n → 100 < a → a ≤ 300 → 0 < d →
    ((n - 1) * d - 1) ^ 2 < 4 * a → 10 ≤ k →
    (∀ e : ℕ, 2 * a + (n - 1) * d ≠ 2 * 10 ^ e) →
    let p := ∏ i ∈ range n, (a + i * d)
    10 ^ (2 * k - 1) ≤ p → p < 10 ^ (2 * k) →
    p % 10 ≠ 0 → p % 11 = 0 →
    ¬ IsPalindrome p

/-- Remaining odd-product `5`-multiple branch (`10 ≤ k`, `300 < a`, `p % 10 = 5`). -/
def H3 : Prop :=
  ∀ n a d k : ℕ, 6 ≤ n → 300 < a → 0 < d →
    ((n - 1) * d - 1) ^ 2 < 4 * a → 10 ≤ k →
    (∀ e : ℕ, 2 * a + (n - 1) * d ≠ 2 * 10 ^ e) →
    a % 2 = 1 → d % 2 = 0 → (d % 5 ≠ 0 ∨ a % 5 = 0) →
    let p := ∏ i ∈ range n, (a + i * d)
    let c := 2 * a + (n - 1) * d
    10 ^ (2 * k - 1) ≤ p → p < 10 ^ (2 * k) →
    p % 10 = 5 → p % 11 = 0 → n < k →
    ((c - 1) ^ n < 2 ^ n * p ∧ 2 ^ n * p < c ^ n) →
    (2 ^ n * 5 * 10 ^ (2 * k - 1) < c ^ n ∧ (c - 1) ^ n < 2 ^ n * 6 * 10 ^ (2 * k - 1)) →
    (∃ i < min n 11, 11 ∣ a + i * d) →
    ¬ IsPalindrome p

/-- Remaining `5`-coprime step-multiple branch (`10 ≤ k`, `300 < a`, `d % 5 = 0`, `a % 5 ≠ 0`). -/
def H4 : Prop :=
  ∀ n a d k : ℕ, 6 ≤ n → 300 < a → 0 < d →
    ((n - 1) * d - 1) ^ 2 < 4 * a → 10 ≤ k →
    (∀ e : ℕ, 2 * a + (n - 1) * d ≠ 2 * 10 ^ e) →
    d % 5 = 0 → a % 5 ≠ 0 →
    let p := ∏ i ∈ range n, (a + i * d)
    let c := 2 * a + (n - 1) * d
    10 ^ (2 * k - 1) ≤ p → p < 10 ^ (2 * k) →
    p % 10 ≠ 0 → p % 11 = 0 → p % 5 = a ^ n % 5 → n < k →
    ((c - 1) ^ n < 2 ^ n * p ∧ 2 ^ n * p < c ^ n) →
    (a % 2 = 0 ∨ d % 2 = 1 →
      16 ∣ p ∧ p % 2 = 0 ∧ (4 ∣ n → p % 10 = 6) ∧ (20 ∣ n → p % 100 = 76)) →
    (d % 10 = 0 → p % 100 = (a ^ n + (∑ i ∈ range n, i) * a ^ (n - 1) * d) % 100) →
    (∃ i < min n 11, 11 ∣ a + i * d) →
    ¬ IsPalindrome p

theorem main : H1 → H2 → H3 → H4 → OMA.R_mse_3206134_R2_H1_R2.H3 := by
  intro h1 h2 h3 h4 n a d k hn ha hd narrow hk hnotPow
  dsimp only
  intro hlo hhi h10 h11 hqBracket hdiv
  let p := ∏ i ∈ range n, (a + i * d)
  let q := Nat.ofDigits 10 (Nat.digitsAppend 10 k (p % 10 ^ k)).reverse
  let c := 2 * a + (n - 1) * d
  change 10 ^ (2 * k - 1) ≤ p at hlo
  change p < 10 ^ (2 * k) at hhi
  change p % 10 ≠ 0 at h10
  change p % 11 = 0 at h11
  change (c - 1) ^ n < 2 ^ n * ((q + 1) * 10 ^ k) ∧ 2 ^ n * (q * 10 ^ k) < c ^ n at hqBracket
  change p / 10 ^ k = q at hdiv
  have hpal : IsPalindrome p := isPalindrome_of_div_eq_q hk hlo hhi h10 hdiv
  by_cases hk9 : k ≤ 9
  · exact h1 n a d k hn ha hd narrow hk hk9 hnotPow hlo hhi h10 h11 hpal
  have hk10 : 10 ≤ k := by omega
  by_cases ha300 : a ≤ 300
  · exact h2 n a d k hn ha ha300 hd narrow hk10 hnotPow hlo hhi h10 h11 hpal
  have haLarge : 300 < a := by omega
  have hnk : n < k := n_lt_k (by omega) ha hhi
  have hpBracket : (c - 1) ^ n < 2 ^ n * p ∧ 2 ^ n * p < c ^ n :=
    OMA.R_mse_3206134_R2.center_bracket n a d (by omega) (by omega) hd narrow
  have h11hit : ∃ i < min n 11, 11 ∣ a + i * d := eleven_hit_of_dvd h11
  by_cases hodd : a % 2 = 1 ∧ d % 2 = 0 ∧ (d % 5 ≠ 0 ∨ a % 5 = 0)
  · rcases hodd with ⟨ha2, hd2, hfive⟩
    have hp2 : p % 2 = 1 := prod_odd_of_odd_even ha2 hd2
    have hp5dvd : 5 ∣ p := prod_five_dvd (by omega) hfive
    have hp5 : p % 5 = 0 := Nat.mod_eq_zero_of_dvd hp5dvd
    have hp10 : p % 10 = 5 := mod_ten_eq_five_of_two_five hp2 hp5
    have hqb : 5 * 10 ^ (k - 1) ≤ q ∧ q < 6 * 10 ^ (k - 1) :=
      q_bounds_of_mod_ten_eq_five hk hlo hhi hp10
    have hcHi : 2 ^ n * 5 * 10 ^ (2 * k - 1) < c ^ n := by
      have hpow : 5 * 10 ^ (2 * k - 1) ≤ q * 10 ^ k := by
        have hsplit : 10 ^ (2 * k - 1) = 10 ^ (k - 1) * 10 ^ k := by
          rw [← pow_add]
          congr 1
          omega
        rw [hsplit, ← mul_assoc]
        exact Nat.mul_le_mul_right (10 ^ k) hqb.1
      have hmul : 2 ^ n * (5 * 10 ^ (2 * k - 1)) ≤ 2 ^ n * (q * 10 ^ k) :=
        Nat.mul_le_mul_left (2 ^ n) hpow
      rw [← mul_assoc] at hmul
      exact hmul.trans_lt hqBracket.2
    have hcLo : (c - 1) ^ n < 2 ^ n * 6 * 10 ^ (2 * k - 1) := by
      have hpow : (q + 1) * 10 ^ k ≤ 6 * 10 ^ (2 * k - 1) := by
        have hsplit : 10 ^ (2 * k - 1) = 10 ^ (k - 1) * 10 ^ k := by
          rw [← pow_add]
          congr 1
          omega
        rw [hsplit, ← mul_assoc]
        exact Nat.mul_le_mul_right (10 ^ k) hqb.2
      have hmul : 2 ^ n * ((q + 1) * 10 ^ k) ≤ 2 ^ n * (6 * 10 ^ (2 * k - 1)) :=
        Nat.mul_le_mul_left (2 ^ n) hpow
      rw [← mul_assoc (2 ^ n) 6] at hmul
      exact hqBracket.1.trans_le hmul
    exact h3 n a d k hn haLarge hd narrow hk10 hnotPow ha2 hd2 hfive hlo hhi hp10 h11
      hnk hpBracket ⟨hcHi, hcLo⟩ h11hit hpal
  · have hnot : ¬ (a % 2 = 1 ∧ d % 2 = 0) ∨ (d % 5 = 0 ∧ a % 5 ≠ 0) := by
      by_cases h1' : a % 2 = 1 ∧ d % 2 = 0
      · right
        by_contra hbad
        apply hodd
        refine ⟨h1'.1, h1'.2, ?_⟩
        by_cases hd5 : d % 5 = 0
        · right
          by_contra ha5
          exact hbad ⟨hd5, ha5⟩
        · left
          exact hd5
      · left; exact h1'
    have hfive_cop : d % 5 = 0 ∧ a % 5 ≠ 0 := by
      rcases hnot with hnot_oe | hcop
      · have hp2 : p % 2 = 0 := prod_even_of_not_odd_even (by omega) hnot_oe
        have hfive_not : ¬ (d % 5 ≠ 0 ∨ a % 5 = 0) := by
          intro hbad
          have h5dvd : 5 ∣ p := prod_five_dvd (by omega) hbad
          have h5mod : p % 5 = 0 := Nat.mod_eq_zero_of_dvd h5dvd
          exact h10 (mod_ten_zero_of_two_five hp2 h5mod)
        exact ⟨Classical.not_not.mp fun h => hfive_not (Or.inl h), fun h => hfive_not (Or.inr h)⟩
      · exact hcop
    rcases hfive_cop with ⟨hd5, ha5⟩
    have hp5 : p % 5 = a ^ n % 5 := prod_mod_five n a d hd5
    have heven_branch : a % 2 = 0 ∨ d % 2 = 1 →
        16 ∣ p ∧ p % 2 = 0 ∧ (4 ∣ n → p % 10 = 6) ∧ (20 ∣ n → p % 100 = 76) := by
      intro hev
      have h16 : 16 ∣ p := sixteen_dvd_of_even_prod hn hev
      have hp2 : p % 2 = 0 := Nat.mod_eq_zero_of_dvd ((by decide : 2 ∣ 16).trans h16)
      refine ⟨h16, hp2, ?_, ?_⟩
      · exact mod_ten_four_dvd_n ha5 hp2 hp5
      · exact prod_mod_100_of_twenty_dvd ha5 hd5 h16
    have hten_branch : d % 10 = 0 →
        p % 100 = (a ^ n + (∑ i ∈ range n, i) * a ^ (n - 1) * d) % 100 :=
      prod_mod_100_of_ten_dvd (by omega) a d
    exact h4 n a d k hn haLarge hd narrow hk10 hnotPow hd5 ha5 hlo hhi h10 h11 hp5
      hnk hpBracket heven_branch hten_branch h11hit hpal

end OMA.R_mse_3206134_R2_H1_R2_H3_R1
