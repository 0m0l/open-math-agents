import OMAReductions.R_oeis_a375824_R1

-- Reduction oeis-a375824.R1.H2.R1 of step oeis-a375824.R1.H2
-- Credit: @MBimrose

/-!
# Odd-index triangular numbers of decimal weight nine: where the trailing zeros can go

Parent step `oeis-a375824.R1.H2` asks: put `n = a * 10^k` with `a` free of trailing zeros,
`a % 9 ∈ {0, 5}` and `10^k < 10 * a`, and `v = 2 * a^2 * 10^k - a`; if
`10^k * v > 210010000005` and `v` has decimal digit sum `9`, then `a * 10^k = 10^e + 8` or
`a * 10^k = 4 * 10^e + 1`.

That conclusion is impossible as soon as `k ≥ 1`: `a * 10^k` is a positive multiple of `10`, whereas
neither family value is (`10^e + 8` and `4 * 10^e + 1` equal `9` and `5` at `e = 0`, and are
otherwise congruent to `8` and `1` modulo `10`). So the parent step says nothing about any half with a
non-zero tail, and it splits, with no loss, into

* `H1` (zero tail, `k = 0`): every `a` with `a % 9 ∈ {0,5}`, `(digitsum (2a^2 - a)) = 9` and
  `2a^2 - a > 210010000005` is `a = 10^e + 8` or `a = 4*10^e + 1`. This is the odd-index half of the
  open conjecture on OEIS A375824; it produces the odd families `2*10^(2e) + 31*10^e + 120`
  (`a = 10^e + 8`) and `2*10^(2e) + 13*10^e + 21` (`a = 4*10^e + 1`).
* `H2` (non-zero tail, `k ≥ 1`, and *disjoint from the proved case*): no such `a` above the
  threshold in the remaining regime `a ≥ 10^k` or `2*(10^k - a)^2 ≥ 10^k`.

`main` is the case distinction. One case is proved outright here: in the small-`mu` regime
`a < 10^k` and `2*mu^2 < 10^k` (with `mu = 10^k - a`) the weight identity

    9 = digitsum (2*10^k - 4*mu) + digitsum (2*mu^2 - 1) + digitsum mu

(obtained from the decimal splits `v = (2a^2-1)*10^k + mu` and
`2a^2 - 1 = (2*10^k - 4*mu)*10^k + (2*mu^2 - 1)`) and the complement identity
`digitsum (2*10^k - 4*mu) = 1 + 9*k - digitsum (4*mu - 1)` force
`digitsum (4*mu - 1) = 9*k - 8 + digitsum (2*mu^2 - 1) + digitsum mu ≥ 9*k - 6`, while
`4*mu - 1 < 10^(k/2 + 2)` gives `digitsum (4*mu - 1) ≤ 9*(k/2 + 2) < 9*k - 6` once `k ≥ 5`;
the remaining `k ≤ 4` is a finite check. The unique solution is `(a,k) = (9,1)`, with
`10^k * v = 16110 ≤ 210010000005`. That is `small_mu` below: the small-`mu` regime contributes
nothing to the parent step.

`H1` (a digit-sum classification of `a(2a-1)`, i.e. squares with sparse digits) and `H2` stay open.
-/

namespace OMA.R_oeis_a375824_R1_H2_R1

open OMA.S_oeis_a375824



lemma list_sum_le (l : List ℕ) (c : ℕ) (h : ∀ x ∈ l, x ≤ c) : l.sum ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : a ≤ c := h a (by simp)
    have ht : t.sum ≤ t.length * c := ih (fun x hx => h x (by simp [hx]))
    simp only [List.sum_cons, List.length_cons]
    nlinarith

/-- Every decimal digit is at most nine, so the weight of `n < 10^k` is at most `9*k`. -/
lemma digitsum_le (k n : ℕ) (h : n < 10 ^ k) : (Nat.digits 10 n).sum ≤ 9 * k := by
  have hlen : (Nat.digits 10 n).length ≤ k :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) n).mpr h
  have hd : ∀ x ∈ Nat.digits 10 n, x ≤ 9 := fun x hx =>
    Nat.le_of_lt_succ (Nat.digits_lt_base (by decide : 1 < 10) hx)
  have := list_sum_le _ 9 hd
  nlinarith

/-- A positive number splits into its last digit and the quotient. -/
lemma digitsum_eq (y : ℕ) (hy : 0 < y) :
    (Nat.digits 10 y).sum = y % 10 + (Nat.digits 10 (y / 10)).sum := by
  rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hy.ne', List.sum_cons]

/-- The `9`-complement of `y` among the `k`-digit numbers. -/
theorem digitsum_compl (k y : ℕ) (hy : y < 10 ^ k) :
    (Nat.digits 10 (10 ^ k - 1 - y)).sum = 9 * k - (Nat.digits 10 y).sum := by
  induction k generalizing y with
  | zero =>
    have : y = 0 := by simpa using hy
    subst this
    simp
  | succ k ih =>
    have hpow : 10 ^ (k + 1) = 10 * 10 ^ k := by rw [pow_succ]; ring
    rw [hpow] at hy ⊢
    set q : ℕ := y / 10 with hqdef
    set d : ℕ := y % 10 with hddef
    have hyq : y = 10 * q + d := (Nat.div_add_mod y 10).symm
    have hdk : d < 10 := Nat.mod_lt _ (by decide)
    have hqk : q < 10 ^ k := by
      have : 10 * q ≤ y := by omega
      omega
    have hkey : 10 * 10 ^ k - 1 - y = 10 * (10 ^ k - 1 - q) + (9 - d) := by omega
    have hstep : (Nat.digits 10 (10 * (10 ^ k - 1 - q) + (9 - d))).sum
        = (9 - d) + (Nat.digits 10 (10 ^ k - 1 - q)).sum := by
      rw [add_comm, OMA.R_oeis_a375824_R1.decimal_step]
      rw [show (9 - d) % 10 = 9 - d by omega, show (9 - d) / 10 = 0 by omega, Nat.zero_add]
    rw [hkey, hstep, ih q hqk]
    rcases Nat.eq_zero_or_pos y with h0 | hpos
    · subst h0
      have hq0 : q = 0 := by omega
      have hd0 : d = 0 := by omega
      rw [hq0, hd0]
      simp only [Nat.digits_zero, List.sum_nil, Nat.sub_zero]
      omega
    · have hyeq : (Nat.digits 10 y).sum = d + (Nat.digits 10 q).sum := by
        rw [digitsum_eq y hpos, ← hddef, ← hqdef]
      have h1 : (Nat.digits 10 q).sum ≤ 9 * k := digitsum_le k q hqk
      have h2 : d + (Nat.digits 10 q).sum ≤ 9 * (k + 1) := by
        rw [← hyeq]; exact digitsum_le (k + 1) y (by rw [hpow]; exact hy)
      omega

/-- Weight of the `k`-digit complement of `x` for `0 < x < 10^k`. -/
theorem digitsum_pow_sub {k x : ℕ} (hx0 : 0 < x) (hx : x < 10 ^ k) :
    (Nat.digits 10 (10 ^ k - x)).sum = 9 * k - (Nat.digits 10 (x - 1)).sum := by
  have h := digitsum_compl k (x - 1) (by omega)
  rw [show 10 ^ k - 1 - (x - 1) = 10 ^ k - x by omega] at h
  exact h

/-- The first block of a `k`-digit-complement stacked number. -/
theorem digitsum_two_pow_sub {k x : ℕ} (hx0 : 0 < x) (hx : x < 10 ^ k) :
    (Nat.digits 10 (2 * 10 ^ k - x)).sum = 1 + 9 * k - (Nat.digits 10 (x - 1)).sum := by
  have h1 : 2 * 10 ^ k - x = (10 ^ k - x) + 10 ^ k * 1 := by omega
  have h2 : 10 ^ k - x < 10 ^ k := by omega
  rw [h1, OMA.R_oeis_a375824_R1.decimal_split (10 ^ k - x) 1 k h2,
      digitsum_pow_sub hx0 hx]
  have h3 : (Nat.digits 10 (1 : ℕ)).sum = 1 := by decide
  rw [h3]
  have hx1 : x - 1 < 10 ^ k := by omega
  have hb := digitsum_le k (x - 1) hx1
  omega

set_option maxHeartbeats 4000000 in
/-- The finite residual of the small-`mu` regime: the weight identity forces `(k, mu) = (1, 1)`. -/
lemma small_k_check (mu k : ℕ) (hk1 : 1 ≤ k) (hk4 : k ≤ 4) (hmu : 0 < mu)
    (hb : 2 * mu ^ 2 < 10 ^ k)
    (h : (Nat.digits 10 (4 * mu - 1)).sum
        = 9 * k - 8 + (Nat.digits 10 (2 * mu ^ 2 - 1)).sum + (Nat.digits 10 mu).sum) :
    k = 1 ∧ mu = 1 := by
  have hk10 : 10 ^ k ≤ 10 ^ 4 := Nat.pow_le_pow_right (by decide) hk4
  have hmu70 : mu ≤ 70 := by nlinarith
  interval_cases k
  · have hb1 : 2 * mu ^ 2 < 10 := by simpa using hb
    have hm2 : mu ≤ 2 := by nlinarith
    interval_cases mu <;> first
      | exact ⟨rfl, rfl⟩
      | (exfalso; revert h; decide)
  · have hb2 : 2 * mu ^ 2 < 100 := by simpa using hb
    have hm7 : mu ≤ 7 := by nlinarith
    interval_cases mu <;> (exfalso; revert h; decide)
  · have hb3 : 2 * mu ^ 2 < 1000 := by simpa using hb
    have hm22 : mu ≤ 22 := by nlinarith
    interval_cases mu <;> (exfalso; revert h; decide)
  · have hb4 : 2 * mu ^ 2 < 10000 := by simpa using hb
    have hm70 : mu ≤ 70 := by nlinarith
    interval_cases mu <;> (exfalso; revert h; decide)

set_option maxHeartbeats 1000000 in
/-- In the small-`mu` regime the weight identity leaves only `(a,k) = (9,1)`, whose product is tiny. -/
theorem small_mu (a k : ℕ) (hk : 0 < k) (ha0 : 0 < a) (ha_lt : a < 10 ^ k)
    (hsmall : 2 * (10 ^ k - a) ^ 2 < 10 ^ k)
    (hw : (Nat.digits 10 (2 * a ^ 2 * 10 ^ k - a)).sum = 9) :
    10 ^ k * (2 * a ^ 2 * 10 ^ k - a) ≤ 210010000005 := by
  set T := 10 ^ k with hT
  set mu := T - a with hmu_def
  have hT10 : 10 ≤ T := by
    rw [hT]
    calc (10 : ℕ) = 10 ^ 1 := by norm_num
      _ ≤ 10 ^ k := Nat.pow_le_pow_right (by decide) hk
  have hmu0 : 0 < mu := by omega
  have haT : a + mu = T := by omega
  have hmuT : mu < T := by omega
  have hsmall' : 2 * mu ^ 2 < T := hsmall
  have h2mu2 : 2 * mu ^ 2 - 1 < T := by omega
  have h4mu0 : 0 < 4 * mu := by omega
  have h4mu_lt : 4 * mu < T := by
    rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hmu0.ne') with h1 | h2
    · rw [← h1]
      simp only [mul_one]
      omega
    · nlinarith
  have hTab : T = a + mu := by omega
  have hv : 2 * a ^ 2 * T - a = (2 * a ^ 2 - 1) * T + mu := by
    rw [hTab]
    have h1 : (2 * a ^ 2 - 1) * (a + mu) = 2 * a ^ 2 * (a + mu) - (a + mu) := by
      rw [Nat.sub_mul, one_mul]
    rw [h1]
    have hA : 2 * (a + mu) ≤ 2 * a ^ 2 * (a + mu) := by nlinarith
    have hle : mu ≤ 2 * a ^ 2 * (a + mu) - a := by omega
    rw [← Nat.sub_sub, Nat.sub_add_cancel hle]
  have hW : 2 * a ^ 2 - 1 = (2 * T - 4 * mu) * T + (2 * mu ^ 2 - 1) := by
    rw [hTab]
    have h1 : 2 * (a + mu) - 4 * mu = 2 * a - 2 * mu := by omega
    rw [h1]
    have hsub : 2 * mu ≤ 2 * a := by omega
    have h2 : (2 * a - 2 * mu) * (a + mu) = 2 * a ^ 2 - 2 * mu ^ 2 := by
      rw [Nat.sub_mul]
      have e1 : 2 * a * (a + mu) = 2 * a ^ 2 + 2 * a * mu := by ring
      have e2 : 2 * mu * (a + mu) = 2 * a * mu + 2 * mu ^ 2 := by ring
      rw [e1, e2]
      rw [add_comm (2 * a ^ 2) (2 * a * mu), Nat.add_sub_add_left]
    rw [h2]
    have hB1 : 1 ≤ 2 * mu ^ 2 := by nlinarith
    have hBA : 2 * mu ^ 2 ≤ 2 * a ^ 2 := by nlinarith
    rw [← Nat.add_sub_assoc hB1, Nat.sub_add_cancel hBA]
  have hs1 := OMA.R_oeis_a375824_R1.decimal_split mu (2 * a ^ 2 - 1) k hmuT
  have hs2 := OMA.R_oeis_a375824_R1.decimal_split (2 * mu ^ 2 - 1) (2 * T - 4 * mu) k h2mu2
  have hs3 := digitsum_two_pow_sub h4mu0 h4mu_lt
  have hident : (Nat.digits 10 (4 * mu - 1)).sum
      = 9 * k - 8 + (Nat.digits 10 (2 * mu ^ 2 - 1)).sum + (Nat.digits 10 mu).sum := by
    have h1 : (Nat.digits 10 ((2 * a ^ 2 - 1) * T + mu)).sum
        = (Nat.digits 10 (2 * a ^ 2 - 1)).sum + (Nat.digits 10 mu).sum := by
      rw [show (2 * a ^ 2 - 1) * T + mu = mu + 10 ^ k * (2 * a ^ 2 - 1) by rw [← hT]; ring]
      rw [hs1, add_comm]
    have h3 : (Nat.digits 10 (2 * a ^ 2 - 1)).sum
        = (Nat.digits 10 (2 * mu ^ 2 - 1)).sum + (Nat.digits 10 (2 * T - 4 * mu)).sum := by
      have hL : (2 * mu ^ 2 - 1) + 10 ^ k * (2 * T - 4 * mu) = 2 * a ^ 2 - 1 := by
        rw [← hT, hW]
        ring
      have hS := hs2
      rw [hL] at hS
      exact hS
    have h4 : (Nat.digits 10 (2 * a ^ 2 - 1)).sum + (Nat.digits 10 mu).sum = 9 := by
      rw [← h1, ← hv]; exact hw
    have h5 : (Nat.digits 10 (2 * T - 4 * mu)).sum
        = 1 + 9 * k - (Nat.digits 10 (4 * mu - 1)).sum := hs3
    have hb : (Nat.digits 10 (4 * mu - 1)).sum ≤ 9 * k := digitsum_le k _ (by omega)
    omega
  have hmu_half : mu < 10 ^ (k / 2 + 1) := by
    by_contra hcon
    push_neg at hcon
    have h2 : (10 ^ (k / 2 + 1)) ^ 2 ≤ mu ^ 2 := Nat.pow_le_pow_left hcon 2
    have h3 : (10 : ℕ) ^ (k + 1) ≤ (10 ^ (k / 2 + 1)) ^ 2 := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have h4 : (10 : ℕ) ^ k < 2 * 10 ^ (k + 1) := by
      rw [pow_succ]
      nlinarith [Nat.one_le_pow k 10 (by decide : 0 < 10)]
    have h5 : 2 * 10 ^ (k + 1) ≤ 2 * mu ^ 2 := by nlinarith
    omega
  have hdigits : 4 * mu - 1 < 10 ^ (k / 2 + 2) := by
    have h5 : 4 * mu < 4 * 10 ^ (k / 2 + 1) := by nlinarith
    have h6 : (4 : ℕ) * 10 ^ (k / 2 + 1) < 10 ^ (k / 2 + 2) := by
      have he : 10 ^ (k / 2 + 2) = 10 ^ (k / 2 + 1) * 10 := by
        rw [show k / 2 + 2 = k / 2 + 1 + 1 by omega, pow_succ]
      rw [he]
      have hpos : 1 ≤ 10 ^ (k / 2 + 1) := Nat.one_le_pow _ _ (by decide : 0 < 10)
      nlinarith
    omega
  rcases Nat.lt_or_ge k 5 with hk5 | hk5
  · have hk4 : k ≤ 4 := by omega
    obtain ⟨hke, hmue⟩ := small_k_check mu k hk hk4 hmu0 hsmall' hident
    subst hke
    rw [hmu_def] at hmue
    -- now k = 1, mu = 1, so a = 9 and the product is 16110
    have ha9 : a = 9 := by omega
    subst ha9
    decide
  · have hbound : (Nat.digits 10 (4 * mu - 1)).sum ≤ 9 * (k / 2 + 2) := digitsum_le _ _ hdigits
    have hk3 : k / 2 + 3 ≤ k := by omega
    omega


/-- The zero-tail branch: the odd-index half of the conjecture on A375824. -/
def H1 : Prop :=
  ∀ a : ℕ, 0 < a → ¬ 10 ∣ a → (a % 9 = 0 ∨ a % 9 = 5) →
    210010000005 < 2 * a ^ 2 - a → (Nat.digits 10 (2 * a ^ 2 - a)).sum = 9 →
      ∃ e : ℕ, a = 10 ^ e + 8 ∨ a = 4 * 10 ^ e + 1

/-- The non-zero tail outside the regime proved here: no such `a` above the threshold. -/
def H2 : Prop :=
  ∀ a k : ℕ, 0 < k → ¬ 10 ∣ a → 10 ^ k < 10 * a → (a % 9 = 0 ∨ a % 9 = 5) →
    210010000005 < 10 ^ k * (2 * a ^ 2 * 10 ^ k - a) →
      (Nat.digits 10 (2 * a ^ 2 * 10 ^ k - a)).sum = 9 →
      (10 ^ k ≤ a ∨ 10 ^ k ≤ 2 * (10 ^ k - a) ^ 2) → False

theorem main : H1 → H2 → OMA.R_oeis_a375824_R1.H2 := by
  intro h1 h2 a k hnd hlt hres
  show 210010000005 < 10 ^ k * (2 * a ^ 2 * 10 ^ k - a) →
      (Nat.digits 10 (2 * a ^ 2 * 10 ^ k - a)).sum = 9 →
      ∃ e : ℕ, a * 10 ^ k = 10 ^ e + 8 ∨ a * 10 ^ k = 4 * 10 ^ e + 1
  intro hthr hw
  have ha0 : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · subst h; exact absurd (dvd_zero 10) hnd
    · exact h
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    simp only [pow_zero, mul_one, one_mul] at hthr hw ⊢
    obtain ⟨e, he⟩ := h1 a ha0 hnd hres hthr hw
    exact ⟨e, he⟩
  · by_cases hsmall : a < 10 ^ k ∧ 2 * (10 ^ k - a) ^ 2 < 10 ^ k
    · have hb := small_mu a k hk ha0 hsmall.1 hsmall.2 hw
      omega
    · exact absurd (h2 a k hk hnd hlt hres hthr hw (by omega)) (fun x => x)

end OMA.R_oeis_a375824_R1_H2_R1
