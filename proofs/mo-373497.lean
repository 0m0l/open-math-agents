import OMAStatements.S_mo_373497
import Mathlib

/-!
MathOverflow 373497: a counterexample

Credit: @minilozio

The claim fails for

* `a = 21098708022153807217 = 72 s + 1` with `s = 293037611418802878`,
* `m = m1 * m2 * m3` with the primes `m1 = 21215686372601481749`, `m2 = 21143475556171711811`,
  `m3 = 307204001759383266071`, all larger than `a`.

Then `a * m + 1 = s * x1 * x2 * x3` with the primes `x1 = 2 m1 + 1`, `x2 = 2 m2 + 1`, `x3 = 18 m3 + 1`,
so `a * m + 1` is composite, while `m` divides `(x1 - 1) (x2 - 1) (x3 - 1)`, which divides `φ (a * m + 1)`.

The six primes are certified by the Lucas test (Pratt certificates): for each prime `p` a witness `g` with
`g ^ (p - 1) = 1` and `g ^ ((p - 1) / q) ≠ 1` modulo `p` for every prime factor `q` of `p - 1`. The modular
powers are computed by repeated squaring (`M373497_pm`) and checked by kernel evaluation.

How it was found: a counterexample must have the shape `n = s * (k1 m1 + 1) (k2 m2 + 1) (k3 m3 + 1)`; for
`(k1, k2, k3) = (2, 2, 18)` the equation `72 s x1 x2 x3 = (72 s + 1) (x1 - 1) (x2 - 1) (x3 - 1) + 72` defines a
cubic threefold, and this example lies on a rational line of it (a secant of the curve
`x y z = (x - 1) (y - 1) (z - 1) = -72`).
-/

/-- Modular exponentiation by repeated squaring, with fuel. -/
def M373497_pm : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, p => 1 % p
  | f + 1, a, e, p =>
    if e = 0 then 1 % p
    else if e % 2 = 0 then M373497_pm f (a * a % p) (e / 2) p
    else a * M373497_pm f (a * a % p) (e / 2) p % p

theorem M373497_pm_spec : ∀ (f a e p : ℕ), e < 2 ^ f → M373497_pm f a e p = a ^ e % p := by
  intro f
  induction f with
  | zero =>
    intro a e p h
    have he : e = 0 := by simpa using h
    subst he
    simp [M373497_pm]
  | succ f ih =>
    intro a e p h
    unfold M373497_pm
    by_cases he : e = 0
    · subst he; simp
    · rw [if_neg he]
      have hlt : e / 2 < 2 ^ f := by
        rw [pow_succ] at h
        omega
      have ih' := ih (a * a % p) (e / 2) p hlt
      have hsq : (a * a % p) ^ (e / 2) % p = (a * a) ^ (e / 2) % p := by
        rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod]
      by_cases h2 : e % 2 = 0
      · rw [if_pos h2, ih', hsq]
        have : e = 2 * (e / 2) := by omega
        conv_rhs => rw [this, pow_mul]
        rw [pow_two]
      · rw [if_neg h2, ih', Nat.mul_mod, Nat.mod_mod, hsq, ← Nat.mul_mod]
        have : e = 2 * (e / 2) + 1 := by omega
        conv_rhs => rw [this, pow_succ, pow_mul]
        rw [pow_two, mul_comm]

/-- Lucas primality test packaged with a list of the prime factors of `p - 1`. -/
theorem M373497_lucas (p g : ℕ) (l : List ℕ) (hp : 1 < p)
    (hl : ∀ q ∈ l, Nat.Prime q) (hprod : l.prod = p - 1)
    (h1 : M373497_pm 80 g (p - 1) p = 1)
    (h2 : ∀ q ∈ l, M373497_pm 80 g ((p - 1) / q) p ≠ 1)
    (hsize : p < 1208925819614629174706176) : Nat.Prime p := by
  have h80 : (2 : ℕ) ^ 80 = 1208925819614629174706176 := by norm_num
  apply lucas_primality p (g : ZMod p)
  · have hpow : g ^ (p - 1) % p = 1 := by
      rw [← M373497_pm_spec 80 g (p - 1) p (by rw [h80]; omega)]
      exact h1
    have hc : ((g ^ (p - 1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [ZMod.natCast_eq_natCast_iff', hpow, Nat.mod_eq_of_lt hp]
    simpa using hc
  · intro q hq hqd hpw
    rw [← hprod] at hqd
    obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).1 hqd
    have hqr' : q = r := (Nat.prime_dvd_prime_iff_eq hq (hl r hr)).1 hqr
    subst hqr'
    apply h2 q hr
    have hle : (p - 1) / q ≤ p - 1 := Nat.div_le_self _ _
    rw [M373497_pm_spec 80 g ((p - 1) / q) p (by rw [h80]; omega)]
    have hc : ((g ^ ((p - 1) / q) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      push_cast
      exact hpw
    rw [ZMod.natCast_eq_natCast_iff'] at hc
    rw [hc, Nat.mod_eq_of_lt hp]

theorem M373497_pr_306893 : Nat.Prime 306893 :=
  M373497_lucas 306893 2 [2, 2, 73, 1051] (by norm_num)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)

theorem M373497_pr_1068499 : Nat.Prime 1068499 :=
  M373497_lucas 1068499 10 [2, 3, 3, 3, 47, 421] (by norm_num)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)

theorem M373497_pr_21215686372601481749 : Nat.Prime 21215686372601481749 :=
  M373497_lucas 21215686372601481749 2 [2, 2, 13, 251, 4957, 306893, 1068499] (by norm_num)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact M373497_pr_306893 | exact M373497_pr_1068499 | norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)

theorem M373497_pr_442207 : Nat.Prime 442207 :=
  M373497_lucas 442207 3 [2, 3, 3, 3, 19, 431] (by norm_num)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)

theorem M373497_pr_297509 : Nat.Prime 297509 :=
  M373497_lucas 297509 2 [2, 2, 74377] (by norm_num)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> first | norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)

theorem M373497_pr_21143475556171711811 : Nat.Prime 21143475556171711811 :=
  M373497_lucas 21143475556171711811 2 [2, 5, 109, 283, 521, 297509, 442207] (by norm_num)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact M373497_pr_297509 | exact M373497_pr_442207 | norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)

theorem M373497_pr_1033841 : Nat.Prime 1033841 :=
  M373497_lucas 1033841 3 [2, 2, 2, 2, 5, 12923] (by norm_num)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)

theorem M373497_pr_6203047 : Nat.Prime 6203047 :=
  M373497_lucas 6203047 3 [2, 3, 1033841] (by norm_num)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> first | exact M373497_pr_1033841 | norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)

theorem M373497_pr_111654847 : Nat.Prime 111654847 :=
  M373497_lucas 111654847 17 [2, 3, 3, 6203047] (by norm_num)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl <;> first | exact M373497_pr_6203047 | norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)

theorem M373497_pr_3745020136040269 : Nat.Prime 3745020136040269 :=
  M373497_lucas 3745020136040269 6 [2, 2, 3, 109, 25643, 111654847] (by norm_num)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact M373497_pr_111654847 | norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)

theorem M373497_pr_307204001759383266071 : Nat.Prime 307204001759383266071 :=
  M373497_lucas 307204001759383266071 7 [2, 5, 13, 631, 3745020136040269] (by norm_num)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact M373497_pr_3745020136040269 | norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)

theorem M373497_pr_42431372745202963499 : Nat.Prime 42431372745202963499 :=
  M373497_lucas 42431372745202963499 2 [2, 21215686372601481749] (by norm_num)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> first | exact M373497_pr_21215686372601481749 | norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)

theorem M373497_pr_42286951112343423623 : Nat.Prime 42286951112343423623 :=
  M373497_lucas 42286951112343423623 5 [2, 21143475556171711811] (by norm_num)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> first | exact M373497_pr_21143475556171711811 | norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)

theorem M373497_pr_5529672031668898789279 : Nat.Prime 5529672031668898789279 :=
  M373497_lucas 5529672031668898789279 3 [2, 3, 3, 307204001759383266071] (by norm_num)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl <;> first | exact M373497_pr_307204001759383266071 | norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_373497.main) := by
  intro h
  have hm1 := M373497_pr_21215686372601481749
  have hm2 := M373497_pr_21143475556171711811
  have hm3 := M373497_pr_307204001759383266071
  have hx1 := M373497_pr_42431372745202963499
  have hx2 := M373497_pr_42286951112343423623
  have hx3 := M373497_pr_5529672031668898789279
  have e : 21098708022153807217 *
      (21215686372601481749 * 21143475556171711811 * 307204001759383266071) + 1
      = 293037611418802878 *
        (42431372745202963499 * 42286951112343423623 * 5529672031668898789279) := by
    norm_num
  have hlt : 21098708022153807217 <
      Nat.minFac (21215686372601481749 * 21143475556171711811 * 307204001759383266071) := by
    have hne : (21215686372601481749 * 21143475556171711811 * 307204001759383266071 : ℕ) ≠ 1 := by
      norm_num
    have hp := Nat.minFac_prime hne
    have hd := Nat.minFac_dvd
      (21215686372601481749 * 21143475556171711811 * 307204001759383266071)
    rcases (Nat.Prime.dvd_mul hp).1 hd with h12 | h3
    · rcases (Nat.Prime.dvd_mul hp).1 h12 with h1 | h2
      · rw [(Nat.prime_dvd_prime_iff_eq hp hm1).1 h1]; norm_num
      · rw [(Nat.prime_dvd_prime_iff_eq hp hm2).1 h2]; norm_num
    · rw [(Nat.prime_dvd_prime_iff_eq hp hm3).1 h3]; norm_num
  have hdvd : 21215686372601481749 * 21143475556171711811 * 307204001759383266071 ∣
      Nat.totient (21098708022153807217 *
        (21215686372601481749 * 21143475556171711811 * 307204001759383266071) + 1) := by
    rw [e]
    have c12 : Nat.Coprime 42431372745202963499 42286951112343423623 :=
      (Nat.coprime_primes hx1 hx2).2 (by norm_num)
    have c13 : Nat.Coprime 42431372745202963499 5529672031668898789279 :=
      (Nat.coprime_primes hx1 hx3).2 (by norm_num)
    have c23 : Nat.Coprime 42286951112343423623 5529672031668898789279 :=
      (Nat.coprime_primes hx2 hx3).2 (by norm_num)
    have ht : Nat.totient
        (42431372745202963499 * 42286951112343423623 * 5529672031668898789279)
        = (42431372745202963499 - 1) * (42286951112343423623 - 1) *
          (5529672031668898789279 - 1) := by
      rw [Nat.totient_mul (Nat.Coprime.mul_left c13 c23), Nat.totient_mul c12,
        Nat.totient_prime hx1, Nat.totient_prime hx2, Nat.totient_prime hx3]
    have hd1 : Nat.totient
        (42431372745202963499 * 42286951112343423623 * 5529672031668898789279) ∣
        Nat.totient (293037611418802878 *
          (42431372745202963499 * 42286951112343423623 * 5529672031668898789279)) :=
      Nat.totient_dvd_of_dvd (Dvd.intro_left 293037611418802878 rfl)
    refine Dvd.dvd.trans ?_ hd1
    rw [ht]
    exact ⟨72, by norm_num⟩
  have key := h 21098708022153807217
    (21215686372601481749 * 21143475556171711811 * 307204001759383266071)
    (by norm_num) (by norm_num) hlt hdvd
  rw [e] at key
  exact Nat.not_prime_mul (by norm_num) (by norm_num) key
