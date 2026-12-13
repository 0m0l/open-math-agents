import OMAReductions.R_oeis_a087202_R1

-- Step oeis-a087202.R1.H1: hypothesis H1 of reduction oeis-a087202.R1
-- Credit: @58trgrgy2s-oss
-- For 1<n<=40: pin firstM n and a n via sInf; n!+m composite by base-2 Fermat test (kernel powMod), n!+f and n!+a(n) prime by Lucas-Pratt certificates; a n is a small prime.


open OMA.S_oeis_a087202

namespace OMA.P_oeis_a087202_R1_H1

/-- `powMod v f b e = b ^ e % v` when `e < 256 ^ f` (eight exponent bits per step). -/
def powMod (v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % v
  | f + 1, b, e => (powMod v f b (e / 256)) ^ 256 * b ^ (e % 256) % v

theorem powMod_eq (v : ℕ) : ∀ (f b e : ℕ), e < 256 ^ f → powMod v f b e = b ^ e % v
  | 0, b, e, h => by
    have he : e = 0 := by
      rw [pow_zero] at h
      omega
    rw [he, pow_zero]
    rfl
  | f + 1, b, e, h => by
    have hlt : e / 256 < 256 ^ f := by
      rw [pow_succ] at h
      omega
    unfold powMod
    rw [powMod_eq v f b (e / 256) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 256, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

theorem zpow_one_iff (p a e : ℕ) (hp : 1 < p) :
    ((a : ZMod p) ^ e = 1) ↔ a ^ e % p = 1 := by
  rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hp]

/-- Lucas (Pratt) primality certificate with a full list `L` of prime factors of `p - 1`. -/
theorem lucas_cert (p a f : ℕ) (L : List ℕ) (hp : 1 < p) (hL : ∀ q ∈ L, q.Prime)
    (hfac : L.prod = p - 1) (hf : p - 1 < 256 ^ f) (ha : powMod p f a (p - 1) = 1)
    (hd : ∀ q ∈ L, powMod p f a ((p - 1) / q) ≠ 1) : p.Prime := by
  refine lucas_primality p (a : ZMod p) ?_ ?_
  · rw [zpow_one_iff p a _ hp, ← powMod_eq p f a _ hf, ha]
  · intro q hq hdvd
    rw [← hfac] at hdvd
    obtain ⟨b, hb, hqb⟩ := (Prime.dvd_prod_iff hq.prime).mp hdvd
    have hqb' : q = b := (Nat.prime_dvd_prime_iff_eq hq (hL b hb)).mp hqb
    subst hqb'
    rw [ne_eq, zpow_one_iff p a _ hp, ← powMod_eq p f a _
      (lt_of_le_of_lt (Nat.div_le_self _ _) hf)]
    exact hd q hb

/-- Fermat test to base 2 -/
theorem fermat2 (N : ℕ) (hp : N.Prime) (h2 : 2 < N) : 2 ^ (N - 1) % N = 1 := by
  have := Fact.mk hp
  rw [← zpow_one_iff N 2 _ (by omega)]
  have h0 : ((2 : ℕ) : ZMod N) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have := Nat.le_of_dvd (by norm_num) hd
    omega
  have := ZMod.pow_card_sub_one_eq_one h0
  exact_mod_cast this

/-- every `n! + m` with `2 ≤ m < v`, `m ≠ f` fails the base-2 Fermat test -/
def chk (F f v : ℕ) : Bool :=
  (List.range v).all (fun m => decide (m < 2) || m == f ||
    (decide (2 < F + m) && powMod (F + m) 21 2 (F + m - 1) != 1))

theorem comp_of_chk (F f v : ℕ) (hF : F + v < 256 ^ 21) (h : chk F f v = true) (m : ℕ)
    (hm : 2 ≤ m) (hmv : m < v) (hmf : m ≠ f) : ¬ (F + m).Prime := by
  simp only [chk, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  rcases h m hmv with (h | h) | ⟨h2, h⟩
  · omega
  · exact absurd h hmf
  · intro hp
    rw [powMod_eq _ _ _ _ (by omega)] at h
    exact h (fermat2 _ hp h2)

theorem sInf_eq_of (S : Set ℕ) (v : ℕ) (hv : v ∈ S) (hlt : ∀ m < v, m ∉ S) : sInf S = v := by
  apply le_antisymm (Nat.sInf_le hv)
  apply le_csInf ⟨v, hv⟩
  intro m hm
  by_contra h
  exact hlt m (by omega) hm

theorem key (n F f v : ℕ) (hF : n.factorial = F) (hFv : F + v < 256 ^ 21) (hc : chk F f v = true)
    (hf1 : 1 < f) (hfv : f < v) (hpf : (F + f).Prime) (hpv : (F + v).Prime) : a n = v := by
  have hfirst : firstM n = f := by
    unfold firstM
    refine sInf_eq_of _ _ (show 1 < f ∧ (n.factorial + f).Prime by rw [hF]; exact ⟨hf1, hpf⟩) ?_
    rintro m hm ⟨h1, h2⟩
    rw [hF] at h2
    exact comp_of_chk F f v hFv hc m h1 (by omega) (by omega) h2
  unfold a
  rw [hfirst]
  refine sInf_eq_of _ _ (show f < v ∧ (n.factorial + v).Prime by rw [hF]; exact ⟨hfv, hpv⟩) ?_
  rintro m hm ⟨h1, h2⟩
  rw [hF] at h2
  exact comp_of_chk F f v hFv hc m (by omega) hm (by omega) h2

theorem pr_3628811 : Nat.Prime 3628811 := by
  refine lucas_cert 3628811 2 3 [2, 5, 19, 71, 269] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_3628819 : Nat.Prime 3628819 := by
  refine lucas_cert 3628819 2 3 [2, 3, 3, 449, 449] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_39916817 : Nat.Prime 39916817 := by
  refine lucas_cert 39916817 3 4 [2, 2, 2, 2, 17, 101, 1453] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_39916819 : Nat.Prime 39916819 := by
  refine lucas_cert 39916819 3 4 [2, 3, 3, 29, 47, 1627] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_479001629 : Nat.Prime 479001629 := by
  refine lucas_cert 479001629 2 4 [2, 2, 7, 19, 47, 19157] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_479001643 : Nat.Prime 479001643 := by
  refine lucas_cert 479001643 2 4 [2, 3, 7, 29, 29, 71, 191] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_6227020867 : Nat.Prime 6227020867 := by
  refine lucas_cert 6227020867 2 5 [2, 3, 11, 163, 578827] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_6227020873 : Nat.Prime 6227020873 := by
  refine lucas_cert 6227020873 5 5 [2, 2, 2, 3, 3, 101, 856301] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_54418409 : Nat.Prime 54418409 := by
  refine lucas_cert 54418409 3 4 [2, 2, 2, 11, 653, 947] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_87178291219 : Nat.Prime 87178291219 := by
  refine lucas_cert 87178291219 2 5 [2, 3, 3, 89, 54418409] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_54418409 | norm_num

theorem pr_12175739 : Nat.Prime 12175739 := by
  refine lucas_cert 12175739 2 3 [2, 37, 137, 1201] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_87178291241 : Nat.Prime 87178291241 := by
  refine lucas_cert 87178291241 6 5 [2, 2, 2, 5, 179, 12175739] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_12175739 | norm_num

theorem pr_1307674368043 : Nat.Prime 1307674368043 := by
  refine lucas_cert 1307674368043 5 6 [2, 3, 7, 61, 14813, 34457] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_221489561 : Nat.Prime 221489561 := by
  refine lucas_cert 221489561 3 4 [2, 2, 2, 5, 43, 131, 983] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_326918592037 : Nat.Prime 326918592037 := by
  refine lucas_cert 326918592037 2 5 [2, 2, 3, 3, 41, 221489561] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_221489561 | norm_num

theorem pr_1307674368149 : Nat.Prime 1307674368149 := by
  refine lucas_cert 1307674368149 2 6 [2, 2, 326918592037] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_326918592037 | norm_num

theorem pr_951035904001 : Nat.Prime 951035904001 := by
  refine lucas_cert 951035904001 11 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 5, 5, 5, 7, 7, 13] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_20922789888023 : Nat.Prime 20922789888023 := by
  refine lucas_cert 20922789888023 5 6 [2, 11, 951035904001] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_951035904001 | norm_num

theorem pr_185354269 : Nat.Prime 185354269 := by
  refine lucas_cert 185354269 2 4 [2, 2, 3, 11, 103, 13633] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_6302045147 : Nat.Prime 6302045147 := by
  refine lucas_cert 6302045147 2 5 [2, 17, 185354269] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_185354269 | norm_num

theorem pr_20922789888041 : Nat.Prime 20922789888041 := by
  refine lucas_cert 20922789888041 3 6 [2, 2, 2, 5, 83, 6302045147] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_6302045147 | norm_num

theorem pr_636167173 : Nat.Prime 636167173 := by
  refine lucas_cert 636167173 2 4 [2, 2, 3, 137, 386963] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_355687428096031 : Nat.Prime 355687428096031 := by
  refine lucas_cert 355687428096031 3 7 [2, 3, 5, 18637, 636167173] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_636167173 | norm_num

theorem pr_6840142848001 : Nat.Prime 6840142848001 := by
  refine lucas_cert 6840142848001 13 6 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 5, 5, 5, 7, 7, 11, 17] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_355687428096053 : Nat.Prime 355687428096053 := by
  refine lucas_cert 355687428096053 2 7 [2, 2, 13, 6840142848001] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_6840142848001 | norm_num

theorem pr_6402373705728037 : Nat.Prime 6402373705728037 := by
  refine lucas_cert 6402373705728037 2 7 [2, 2, 3, 3, 10369, 128621, 133349] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_64904491 : Nat.Prime 64904491 := by
  refine lucas_cert 64904491 13 4 [2, 3, 3, 3, 3, 5, 7, 11447] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_425124416051 : Nat.Prime 425124416051 := by
  refine lucas_cert 425124416051 2 5 [2, 5, 5, 131, 64904491] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_64904491 | norm_num

theorem pr_6402373705728061 : Nat.Prime 6402373705728061 := by
  refine lucas_cert 6402373705728061 6 7 [2, 2, 3, 5, 251, 425124416051] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_425124416051 | norm_num

theorem pr_30477349997 : Nat.Prime 30477349997 := by
  refine lucas_cert 30477349997 2 5 [2, 2, 9001, 846499] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_30050667097043 : Nat.Prime 30050667097043 := by
  refine lucas_cert 30050667097043 2 6 [2, 17, 29, 30477349997] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_30477349997 | norm_num

theorem pr_60101334194087 : Nat.Prime 60101334194087 := by
  refine lucas_cert 60101334194087 5 6 [2, 30050667097043] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> first | exact pr_30050667097043 | norm_num

theorem pr_121645100408832089 : Nat.Prime 121645100408832089 := by
  refine lucas_cert 121645100408832089 6 8 [2, 2, 2, 11, 23, 60101334194087] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_60101334194087 | norm_num

theorem pr_2287951 : Nat.Prime 2287951 := by
  refine lucas_cert 2287951 3 3 [2, 3, 5, 5, 7, 2179] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_121645100408832109 : Nat.Prime 121645100408832109 := by
  refine lucas_cert 121645100408832109 2 8 [2, 2, 3, 3, 3, 4259, 115589, 2287951] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2287951 | norm_num

theorem pr_450203924533057 : Nat.Prime 450203924533057 := by
  refine lucas_cert 450203924533057 5 7 [2, 2, 2, 2, 2, 2, 3, 71, 137, 593, 406513] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_2432902008176640029 : Nat.Prime 2432902008176640029 := by
  refine lucas_cert 2432902008176640029 2 8 [2, 2, 7, 193, 450203924533057] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_450203924533057 | norm_num

theorem pr_267945677 : Nat.Prime 267945677 := by
  refine lucas_cert 267945677 2 4 [2, 2, 19, 23, 153287] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_1607674063 : Nat.Prime 1607674063 := by
  refine lucas_cert 1607674063 3 4 [2, 3, 267945677] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_267945677 | norm_num

theorem pr_4070630727517 : Nat.Prime 4070630727517 := by
  refine lucas_cert 4070630727517 2 6 [2, 2, 3, 211, 1607674063] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_1607674063 | norm_num

theorem pr_24423784365103 : Nat.Prime 24423784365103 := by
  refine lucas_cert 24423784365103 6 6 [2, 3, 4070630727517] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_4070630727517 | norm_num

theorem pr_2432902008176640037 : Nat.Prime 2432902008176640037 := by
  refine lucas_cert 2432902008176640037 2 8 [2, 2, 3, 3, 2767, 24423784365103] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_24423784365103 | norm_num

theorem pr_4725156362123 : Nat.Prime 4725156362123 := by
  refine lucas_cert 4725156362123 2 6 [2, 7, 37, 353, 4007, 6449] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_2901246006343523 : Nat.Prime 2901246006343523 := by
  refine lucas_cert 2901246006343523 2 7 [2, 307, 4725156362123] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_4725156362123 | norm_num

theorem pr_51090942171709440031 : Nat.Prime 51090942171709440031 := by
  refine lucas_cert 51090942171709440031 3 9 [2, 3, 5, 587, 2901246006343523] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2901246006343523 | norm_num

theorem pr_2422087 : Nat.Prime 2422087 := by
  refine lucas_cert 2422087 6 3 [2, 3, 403681] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | norm_num

theorem pr_12497968921 : Nat.Prime 12497968921 := by
  refine lucas_cert 12497968921 17 5 [2, 2, 2, 3, 5, 43, 2422087] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2422087 | norm_num

theorem pr_98808942289427 : Nat.Prime 98808942289427 := by
  refine lucas_cert 98808942289427 2 6 [2, 59, 67, 12497968921] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_12497968921 | norm_num

theorem pr_51090942171709440037 : Nat.Prime 51090942171709440037 := by
  refine lucas_cert 51090942171709440037 5 9 [2, 2, 3, 3, 53, 271, 98808942289427] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_98808942289427 | norm_num

theorem pr_1848281 : Nat.Prime 1848281 := by
  refine lucas_cert 1848281 6 3 [2, 2, 2, 5, 7, 7, 23, 41] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_1221003557 : Nat.Prime 1221003557 := by
  refine lucas_cert 1221003557 2 4 [2, 2, 181, 251, 6719] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_13540546052013103 : Nat.Prime 13540546052013103 := by
  refine lucas_cert 13540546052013103 3 7 [2, 3, 1848281, 1221003557] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_1848281 | exact pr_1221003557 | norm_num

theorem pr_1124000727777607680031 : Nat.Prime 1124000727777607680031 := by
  refine lucas_cert 1124000727777607680031 3 9 [2, 3, 5, 2767, 13540546052013103] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_13540546052013103 | norm_num

theorem pr_16967743193 : Nat.Prime 16967743193 := by
  refine lucas_cert 16967743193 3 5 [2, 2, 2, 163, 757, 17189] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_1124000727777607680071 : Nat.Prime 1124000727777607680071 := by
  refine lucas_cert 1124000727777607680071 7 9 [2, 5, 7, 23, 167, 433, 569, 16967743193] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_16967743193 | norm_num

theorem pr_744765583 : Nat.Prime 744765583 := by
  refine lucas_cert 744765583 3 4 [2, 3, 11, 107, 163, 647] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_521335908101 : Nat.Prime 521335908101 := by
  refine lucas_cert 521335908101 2 5 [2, 2, 5, 5, 7, 744765583] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_744765583 | norm_num

theorem pr_25852016738884976640097 : Nat.Prime 25852016738884976640097 := by
  refine lucas_cert 25852016738884976640097 5 10 [2, 2, 2, 2, 2, 3, 5749, 89849, 521335908101] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_521335908101 | norm_num

theorem pr_12301903 : Nat.Prime 12301903 := by
  refine lucas_cert 12301903 3 3 [2, 3, 3, 3, 409, 557] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_2298839 : Nat.Prime 2298839 := by
  refine lucas_cert 2298839 7 3 [2, 71, 16189] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | norm_num

theorem pr_211493189 : Nat.Prime 211493189 := by
  refine lucas_cert 211493189 2 4 [2, 2, 23, 2298839] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_2298839 | norm_num

theorem pr_25852016738884976640109 : Nat.Prime 25852016738884976640109 := by
  refine lucas_cert 25852016738884976640109 2 10 [2, 2, 3, 3, 3, 92003, 12301903, 211493189] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_12301903 | exact pr_211493189 | norm_num

theorem pr_4772680013332611072001 : Nat.Prime 4772680013332611072001 := by
  refine lucas_cert 4772680013332611072001 37 10 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 5, 5, 7, 7, 7, 11, 11, 17, 19, 23] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_620448401733239439360131 : Nat.Prime 620448401733239439360131 := by
  refine lucas_cert 620448401733239439360131 2 10 [2, 5, 13, 4772680013332611072001] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_4772680013332611072001 | norm_num

theorem pr_3231502092360622080001 : Nat.Prime 3231502092360622080001 := by
  refine lucas_cert 3231502092360622080001 53 9 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 5, 5, 5, 7, 7, 7, 11, 11, 13, 17, 19, 23] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_620448401733239439360193 : Nat.Prime 620448401733239439360193 := by
  refine lucas_cert 620448401733239439360193 5 10 [2, 2, 2, 2, 2, 2, 3, 3231502092360622080001] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_3231502092360622080001 | norm_num

theorem pr_2410717 : Nat.Prime 2410717 := by
  refine lucas_cert 2410717 6 3 [2, 2, 3, 7, 11, 2609] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_11851673 : Nat.Prime 11851673 := by
  refine lucas_cert 11851673 3 3 [2, 2, 2, 7, 31, 6827] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_14688851 : Nat.Prime 14688851 := by
  refine lucas_cert 14688851 2 3 [2, 5, 5, 11, 17, 1571] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_160856811929096053 : Nat.Prime 160856811929096053 := by
  refine lucas_cert 160856811929096053 2 8 [2, 2, 3, 7, 11, 11851673, 14688851] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_11851673 | exact pr_14688851 | norm_num

theorem pr_15511210043330985984000041 : Nat.Prime 15511210043330985984000041 := by
  refine lucas_cert 15511210043330985984000041 3 11 [2, 2, 2, 5, 2410717, 160856811929096053] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2410717 | exact pr_160856811929096053 | norm_num

theorem pr_151541059 : Nat.Prime 151541059 := by
  refine lucas_cert 151541059 3 4 [2, 3, 2153, 11731] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_420189646601507569 : Nat.Prime 420189646601507569 := by
  refine lucas_cert 420189646601507569 7 8 [2, 2, 2, 2, 3, 2753, 20983, 151541059] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_151541059 | norm_num

theorem pr_15511210043330985984000097 : Nat.Prime 15511210043330985984000097 := by
  refine lucas_cert 15511210043330985984000097 5 11 [2, 2, 2, 2, 2, 3, 563, 683, 420189646601507569] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_420189646601507569 | norm_num

theorem pr_179972915141 : Nat.Prime 179972915141 := by
  refine lucas_cert 179972915141 2 5 [2, 2, 5, 53, 2753, 61673] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_610374329 : Nat.Prime 610374329 := by
  refine lucas_cert 610374329 3 4 [2, 2, 2, 149, 512059] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_459001495409 : Nat.Prime 459001495409 := by
  refine lucas_cert 459001495409 3 5 [2, 2, 2, 2, 47, 610374329] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_610374329 | norm_num

theorem pr_403291461126605635584000059 : Nat.Prime 403291461126605635584000059 := by
  refine lucas_cert 403291461126605635584000059 2 12 [2, 2441, 179972915141, 459001495409] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_179972915141 | exact pr_459001495409 | norm_num

theorem pr_2722241 : Nat.Prime 2722241 := by
  refine lucas_cert 2722241 3 3 [2, 2, 2, 2, 2, 2, 5, 47, 181] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_145743338659 : Nat.Prime 145743338659 := by
  refine lucas_cert 145743338659 2 5 [2, 3, 8923, 2722241] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_2722241 | norm_num

theorem pr_3015721163532029 : Nat.Prime 3015721163532029 := by
  refine lucas_cert 3015721163532029 2 7 [2, 2, 7, 739, 145743338659] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_145743338659 | norm_num

theorem pr_100822865281651408896000043 : Nat.Prime 100822865281651408896000043 := by
  refine lucas_cert 100822865281651408896000043 3 11 [2, 3, 7, 3163, 251663, 3015721163532029] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_3015721163532029 | norm_num

theorem pr_403291461126605635584000173 : Nat.Prime 403291461126605635584000173 := by
  refine lucas_cert 403291461126605635584000173 2 12 [2, 2, 100822865281651408896000043] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_100822865281651408896000043 | norm_num

theorem pr_1721183 : Nat.Prime 1721183 := by
  refine lucas_cert 1721183 5 3 [2, 17, 23, 31, 71] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_302928209 : Nat.Prime 302928209 := by
  refine lucas_cert 302928209 6 4 [2, 2, 2, 2, 11, 1721183] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_1721183 | norm_num

theorem pr_5979929 : Nat.Prime 5979929 := by
  refine lucas_cert 5979929 3 3 [2, 2, 2, 773, 967] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_2213658058565713 : Nat.Prime 2213658058565713 := by
  refine lucas_cert 2213658058565713 10 7 [2, 2, 2, 2, 3, 11, 83, 8447, 5979929] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_5979929 | norm_num

theorem pr_10888869450418352160768000047 : Nat.Prime 10888869450418352160768000047 := by
  refine lucas_cert 10888869450418352160768000047 5 12 [2, 23, 353, 302928209, 2213658058565713] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_302928209 | exact pr_2213658058565713 | norm_num

theorem pr_155641151 : Nat.Prime 155641151 := by
  refine lucas_cert 155641151 7 4 [2, 5, 5, 7, 7, 63527] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_178772073521557 : Nat.Prime 178772073521557 := by
  refine lucas_cert 178772073521557 2 6 [2, 2, 3, 29, 719, 7823, 91331] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_1072632441129343 : Nat.Prime 1072632441129343 := by
  refine lucas_cert 1072632441129343 3 7 [2, 3, 178772073521557] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_178772073521557 | norm_num

theorem pr_133006422700038533 : Nat.Prime 133006422700038533 := by
  refine lucas_cert 133006422700038533 2 8 [2, 2, 31, 1072632441129343] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_1072632441129343 | norm_num

theorem pr_10888869450418352160768000059 : Nat.Prime 10888869450418352160768000059 := by
  refine lucas_cert 10888869450418352160768000059 2 12 [2, 263, 155641151, 133006422700038533] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_155641151 | exact pr_133006422700038533 | norm_num

theorem pr_15390416179 : Nat.Prime 15390416179 := by
  refine lucas_cert 15390416179 2 5 [2, 3, 3, 3, 3, 3, 3, 31, 37, 9203] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_2805192991216817 : Nat.Prime 2805192991216817 := by
  refine lucas_cert 2805192991216817 3 7 [2, 2, 2, 2, 103, 113, 277, 523, 103979] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_304888344611713860501504000067 : Nat.Prime 304888344611713860501504000067 := by
  refine lucas_cert 304888344611713860501504000067 2 13 [2, 3, 11, 107, 15390416179, 2805192991216817] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_15390416179 | exact pr_2805192991216817 | norm_num

theorem pr_2442497 : Nat.Prime 2442497 := by
  refine lucas_cert 2442497 3 3 [2, 2, 2, 2, 2, 2, 2, 2, 7, 29, 47] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_2006111 : Nat.Prime 2006111 := by
  refine lucas_cert 2006111 7 3 [2, 5, 83, 2417] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_24073333 : Nat.Prime 24073333 := by
  refine lucas_cert 24073333 2 4 [2, 2, 3, 2006111] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_2006111 | norm_num

theorem pr_19710917 : Nat.Prime 19710917 := by
  refine lucas_cert 19710917 2 4 [2, 2, 31, 158959] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_6662289947 : Nat.Prime 6662289947 := by
  refine lucas_cert 6662289947 2 5 [2, 13, 13, 19710917] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_19710917 | norm_num

theorem pr_304888344611713860501504000101 : Nat.Prime 304888344611713860501504000101 := by
  refine lucas_cert 304888344611713860501504000101 2 13 [2, 2, 5, 5, 43, 181, 2442497, 24073333, 6662289947] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2442497 | exact pr_24073333 | exact pr_6662289947 | norm_num

theorem pr_8203361 : Nat.Prime 8203361 := by
  refine lucas_cert 8203361 6 3 [2, 2, 2, 2, 2, 5, 11, 59, 79] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_792305419 : Nat.Prime 792305419 := by
  refine lucas_cert 792305419 2 4 [2, 3, 67, 181, 10889] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_17430719219 : Nat.Prime 17430719219 := by
  refine lucas_cert 17430719219 2 5 [2, 11, 792305419] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_792305419 | norm_num

theorem pr_1798801 : Nat.Prime 1798801 := by
  refine lucas_cert 1798801 17 3 [2, 2, 2, 2, 3, 5, 5, 1499] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_10940307683 : Nat.Prime 10940307683 := by
  refine lucas_cert 10940307683 2 5 [2, 3041, 1798801] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_1798801 | norm_num

theorem pr_65641846099 : Nat.Prime 65641846099 := by
  refine lucas_cert 65641846099 2 5 [2, 3, 10940307683] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_10940307683 | norm_num

theorem pr_8841761993739701954543616000223 : Nat.Prime 8841761993739701954543616000223 := by
  refine lucas_cert 8841761993739701954543616000223 5 13 [2, 3, 157, 8203361, 17430719219, 65641846099] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_8203361 | exact pr_17430719219 | exact pr_65641846099 | norm_num

theorem pr_5321467 : Nat.Prime 5321467 := by
  refine lucas_cert 5321467 3 3 [2, 3, 3, 293, 1009] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_53214671 : Nat.Prime 53214671 := by
  refine lucas_cert 53214671 11 4 [2, 5, 5321467] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_5321467 | norm_num

theorem pr_17028694721 : Nat.Prime 17028694721 := by
  refine lucas_cert 17028694721 3 5 [2, 2, 2, 2, 2, 2, 5, 53214671] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_53214671 | norm_num

theorem pr_5355841 : Nat.Prime 5355841 := by
  refine lucas_cert 5355841 44 3 [2, 2, 2, 2, 2, 2, 3, 5, 7, 797] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_1303001133527 : Nat.Prime 1303001133527 := by
  refine lucas_cert 1303001133527 5 6 [2, 103, 1181, 5355841] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_5355841 | norm_num

theorem pr_88753634095792964043869 : Nat.Prime 88753634095792964043869 := by
  refine lucas_cert 88753634095792964043869 2 10 [2, 2, 17028694721, 1303001133527] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_17028694721 | exact pr_1303001133527 | norm_num

theorem pr_710029072766343712350953 : Nat.Prime 710029072766343712350953 := by
  refine lucas_cert 710029072766343712350953 3 10 [2, 2, 2, 88753634095792964043869] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_88753634095792964043869 | norm_num

theorem pr_8841761993739701954543616000229 : Nat.Prime 8841761993739701954543616000229 := by
  refine lucas_cert 8841761993739701954543616000229 6 13 [2, 2, 3, 19, 54617, 710029072766343712350953] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_710029072766343712350953 | norm_num

theorem pr_28304971 : Nat.Prime 28304971 := by
  refine lucas_cert 28304971 3 4 [2, 3, 5, 943499] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_169829827 : Nat.Prime 169829827 := by
  refine lucas_cert 169829827 3 4 [2, 3, 28304971] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_28304971 | norm_num

theorem pr_57990524456353 : Nat.Prime 57990524456353 := by
  refine lucas_cert 57990524456353 7 6 [2, 2, 2, 2, 2, 3, 397, 36229, 41999] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_21838700791387375155302855261 : Nat.Prime 21838700791387375155302855261 := by
  refine lucas_cert 21838700791387375155302855261 2 12 [2, 2, 5, 7, 47, 337, 169829827, 57990524456353] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_169829827 | exact pr_57990524456353 | norm_num

theorem pr_265252859812191058636308480000107 : Nat.Prime 265252859812191058636308480000107 := by
  refine lucas_cert 265252859812191058636308480000107 2 14 [2, 6073, 21838700791387375155302855261] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_21838700791387375155302855261 | norm_num

theorem pr_1637363332174018880471040000001 : Nat.Prime 1637363332174018880471040000001 := by
  refine lucas_cert 1637363332174018880471040000001 47 13 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 5, 5, 5, 5, 5, 5, 7, 7, 7, 7, 11, 11, 13, 13, 17, 19, 23, 29] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_265252859812191058636308480000163 : Nat.Prime 265252859812191058636308480000163 := by
  refine lucas_cert 265252859812191058636308480000163 2 14 [2, 3, 3, 3, 3, 1637363332174018880471040000001] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_1637363332174018880471040000001 | norm_num

theorem pr_3829848959 : Nat.Prime 3829848959 := by
  refine lucas_cert 3829848959 19 4 [2, 13, 2999, 49117] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_22620409421 : Nat.Prime 22620409421 := by
  refine lucas_cert 22620409421 14 5 [2, 2, 5, 7, 127, 241, 5279] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_2557282525862893 : Nat.Prime 2557282525862893 := by
  refine lucas_cert 2557282525862893 2 7 [2, 2, 3, 9421, 22620409421] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_22620409421 | norm_num

theorem pr_8222838654177922817725562880000127 : Nat.Prime 8222838654177922817725562880000127 := by
  refine lucas_cert 8222838654177922817725562880000127 3 15 [2, 3, 3, 7, 43, 83, 1867, 3829848959, 2557282525862893] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_3829848959 | exact pr_2557282525862893 | norm_num

theorem pr_2035289 : Nat.Prime 2035289 := by
  refine lucas_cert 2035289 3 3 [2, 2, 2, 47, 5413] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_6173394061 : Nat.Prime 6173394061 := by
  refine lucas_cert 6173394061 2 5 [2, 2, 3, 5, 1181, 87121] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_646449579730968774978424754717 : Nat.Prime 646449579730968774978424754717 := by
  refine lucas_cert 646449579730968774978424754717 2 13 [2, 2, 13, 53, 61, 73, 229, 18307, 2035289, 6173394061] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2035289 | exact pr_6173394061 | norm_num

theorem pr_8222838654177922817725562880000241 : Nat.Prime 8222838654177922817725562880000241 := by
  refine lucas_cert 8222838654177922817725562880000241 13 15 [2, 2, 2, 2, 3, 5, 53, 646449579730968774978424754717] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_646449579730968774978424754717 | norm_num

theorem pr_12783571063 : Nat.Prime 12783571063 := by
  refine lucas_cert 12783571063 5 5 [2, 3, 53, 251, 160159] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_554295641291681 : Nat.Prime 554295641291681 := by
  refine lucas_cert 554295641291681 3 7 [2, 2, 2, 2, 2, 5, 271, 12783571063] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_12783571063 | norm_num

theorem pr_5086331087 : Nat.Prime 5086331087 := by
  refine lucas_cert 5086331087 5 5 [2, 71, 269, 133157] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_6086052310495258721 : Nat.Prime 6086052310495258721 := by
  refine lucas_cert 6086052310495258721 3 8 [2, 2, 2, 2, 2, 5, 41, 179, 1019, 5086331087] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_5086331087 | norm_num

theorem pr_263130836933693530167218012160000079 : Nat.Prime 263130836933693530167218012160000079 := by
  refine lucas_cert 263130836933693530167218012160000079 3 15 [2, 3, 13, 554295641291681, 6086052310495258721] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_554295641291681 | exact pr_6086052310495258721 | norm_num

theorem pr_144622003 : Nat.Prime 144622003 := by
  refine lucas_cert 144622003 3 4 [2, 3, 7, 449, 7669] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_1446220031 : Nat.Prime 1446220031 := by
  refine lucas_cert 1446220031 7 4 [2, 5, 144622003] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_144622003 | norm_num

theorem pr_1132783 : Nat.Prime 1132783 := by
  refine lucas_cert 1132783 3 3 [2, 3, 7, 7, 3853] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_8076199 : Nat.Prime 8076199 := by
  refine lucas_cert 8076199 3 3 [2, 3, 13, 47, 2203] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_528878859861999270079 : Nat.Prime 528878859861999270079 := by
  refine lucas_cert 528878859861999270079 6 9 [2, 3, 3, 7, 13, 29, 1217, 1132783, 8076199] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_1132783 | exact pr_8076199 | norm_num

theorem pr_263130836933693530167218012160000083 : Nat.Prime 263130836933693530167218012160000083 := by
  refine lucas_cert 263130836933693530167218012160000083 2 15 [2, 172009, 1446220031, 528878859861999270079] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_1446220031 | exact pr_528878859861999270079 | norm_num

theorem pr_4112981 : Nat.Prime 4112981 := by
  refine lucas_cert 4112981 3 3 [2, 2, 5, 17, 12097] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_353716367 : Nat.Prime 353716367 := by
  refine lucas_cert 353716367 5 4 [2, 43, 4112981] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_4112981 | norm_num

theorem pr_12733789213 : Nat.Prime 12733789213 := by
  refine lucas_cert 12733789213 2 5 [2, 2, 3, 3, 353716367] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_353716367 | norm_num

theorem pr_38292227 : Nat.Prime 38292227 := by
  refine lucas_cert 38292227 2 4 [2, 7, 7, 390737] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_2297533621 : Nat.Prime 2297533621 := by
  refine lucas_cert 2297533621 7 4 [2, 2, 3, 5, 38292227] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_38292227 | norm_num

theorem pr_231249667631214187 : Nat.Prime 231249667631214187 := by
  refine lucas_cert 231249667631214187 3 8 [2, 3, 3, 23, 243119, 2297533621] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2297533621 | norm_num

theorem pr_15262478063660136343 : Nat.Prime 15262478063660136343 := by
  refine lucas_cert 15262478063660136343 3 8 [2, 3, 11, 231249667631214187] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_231249667631214187 | norm_num

theorem pr_1479774645332632327116256714601227 : Nat.Prime 1479774645332632327116256714601227 := by
  refine lucas_cert 1479774645332632327116256714601227 2 14 [2, 3, 3, 3, 3, 47, 12733789213, 15262478063660136343] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_12733789213 | exact pr_15262478063660136343 | norm_num

theorem pr_8683317618811886495518194401280000037 : Nat.Prime 8683317618811886495518194401280000037 := by
  refine lucas_cert 8683317618811886495518194401280000037 2 16 [2, 2, 3, 3, 163, 1479774645332632327116256714601227] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_1479774645332632327116256714601227 | norm_num

theorem pr_300599333 : Nat.Prime 300599333 := by
  refine lucas_cert 300599333 2 4 [2, 2, 11, 11, 167, 3719] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_1426669 : Nat.Prime 1426669 := by
  refine lucas_cert 1426669 2 3 [2, 2, 3, 61, 1949] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_3364448651 : Nat.Prime 3364448651 := by
  refine lucas_cert 3364448651 7 4 [2, 5, 5, 103, 757, 863] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_1583985015516261271 : Nat.Prime 1583985015516261271 := by
  refine lucas_cert 1583985015516261271 3 8 [2, 3, 5, 11, 1426669, 3364448651] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_1426669 | exact pr_3364448651 | norm_num

theorem pr_8683317618811886495518194401280000139 : Nat.Prime 8683317618811886495518194401280000139 := by
  refine lucas_cert 8683317618811886495518194401280000139 2 16 [2, 3, 23, 5023, 26309, 300599333, 1583985015516261271] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_300599333 | exact pr_1583985015516261271 | norm_num

theorem pr_3075341656662543133829360517120000001 : Nat.Prime 3075341656662543133829360517120000001 := by
  refine lucas_cert 3075341656662543133829360517120000001 73 16 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 5, 5, 5, 5, 5, 5, 7, 7, 7, 7, 11, 11, 11, 13, 13, 17, 17, 19, 23, 29, 31] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_295232799039604140847618609643520000097 : Nat.Prime 295232799039604140847618609643520000097 := by
  refine lucas_cert 295232799039604140847618609643520000097 5 16 [2, 2, 2, 2, 2, 3, 3075341656662543133829360517120000001] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_3075341656662543133829360517120000001 | norm_num

theorem pr_4566241 : Nat.Prime 4566241 := by
  refine lucas_cert 4566241 17 3 [2, 2, 2, 2, 2, 3, 3, 3, 5, 7, 151] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_1415831 : Nat.Prime 1415831 := by
  refine lucas_cert 1415831 7 3 [2, 5, 13, 10891] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_2831663 : Nat.Prime 2831663 := by
  refine lucas_cert 2831663 5 3 [2, 1415831] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> first | exact pr_1415831 | norm_num

theorem pr_3916773251579 : Nat.Prime 3916773251579 := by
  refine lucas_cert 3916773251579 2 6 [2, 11, 62873, 2831663] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_2831663 | norm_num

theorem pr_640017449 : Nat.Prime 640017449 := by
  refine lucas_cert 640017449 3 4 [2, 2, 2, 7, 181, 233, 271] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_161836759087219859 : Nat.Prime 161836759087219859 := by
  refine lucas_cert 161836759087219859 2 8 [2, 79, 107, 14957, 640017449] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_640017449 | norm_num

theorem pr_295232799039604140847618609643520000103 : Nat.Prime 295232799039604140847618609643520000103 := by
  refine lucas_cert 295232799039604140847618609643520000103 5 16 [2, 3, 17, 4566241, 3916773251579, 161836759087219859] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_4566241 | exact pr_3916773251579 | exact pr_161836759087219859 | norm_num

theorem pr_623388943 : Nat.Prime 623388943 := by
  refine lucas_cert 623388943 3 4 [2, 3, 3, 11, 773, 4073] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_68154743 : Nat.Prime 68154743 := by
  refine lucas_cert 68154743 5 4 [2, 43, 277, 2861] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_3680356123 : Nat.Prime 3680356123 := by
  refine lucas_cert 3680356123 2 4 [2, 3, 3, 3, 68154743] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_68154743 | norm_num

theorem pr_816545891585519 : Nat.Prime 816545891585519 := by
  refine lucas_cert 816545891585519 7 7 [2, 110933, 3680356123] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_3680356123 | norm_num

theorem pr_10333147966386144929666651337523200000061 : Nat.Prime 10333147966386144929666651337523200000061 := by
  refine lucas_cert 10333147966386144929666651337523200000061 7 17 [2, 2, 3, 5, 157, 193, 49043, 227671, 623388943, 816545891585519] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_623388943 | exact pr_816545891585519 | norm_num

theorem pr_4367609 : Nat.Prime 4367609 := by
  refine lucas_cert 4367609 3 3 [2, 2, 2, 7, 23, 3391] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_5313043 : Nat.Prime 5313043 := by
  refine lucas_cert 5313043 2 3 [2, 3, 3, 7, 149, 283] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_85008689 : Nat.Prime 85008689 := by
  refine lucas_cert 85008689 3 4 [2, 2, 2, 2, 5313043] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_5313043 | norm_num

theorem pr_2217571 : Nat.Prime 2217571 := by
  refine lucas_cert 2217571 3 3 [2, 3, 5, 193, 383] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_1110812652613373 : Nat.Prime 1110812652613373 := by
  refine lucas_cert 1110812652613373 2 7 [2, 2, 103, 131, 9281, 2217571] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2217571 | norm_num

theorem pr_10333147966386144929666651337523200000083 : Nat.Prime 10333147966386144929666651337523200000083 := by
  refine lucas_cert 10333147966386144929666651337523200000083 2 17 [2, 30403, 412039, 4367609, 85008689, 1110812652613373] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_4367609 | exact pr_85008689 | exact pr_1110812652613373 | norm_num

theorem pr_22966667 : Nat.Prime 22966667 := by
  refine lucas_cert 22966667 2 4 [2, 29, 359, 1103] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_9554133473 : Nat.Prime 9554133473 := by
  refine lucas_cert 9554133473 3 5 [2, 2, 2, 2, 2, 13, 22966667] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_22966667 | norm_num

theorem pr_1938997 : Nat.Prime 1938997 := by
  refine lucas_cert 1938997 2 3 [2, 2, 3, 3, 53861] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_228801647 : Nat.Prime 228801647 := by
  refine lucas_cert 228801647 5 4 [2, 59, 1938997] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_1938997 | norm_num

theorem pr_10167029986093 : Nat.Prime 10167029986093 := by
  refine lucas_cert 10167029986093 2 6 [2, 2, 3, 7, 23, 23, 228801647] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_228801647 | norm_num

theorem pr_2116424475004410145974068333 : Nat.Prime 2116424475004410145974068333 := by
  refine lucas_cert 2116424475004410145974068333 2 12 [2, 2, 13, 419, 9554133473, 10167029986093] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_9554133473 | exact pr_10167029986093 | norm_num

theorem pr_371993326789901217467999448150835200000131 : Nat.Prime 371993326789901217467999448150835200000131 := by
  refine lucas_cert 371993326789901217467999448150835200000131 2 18 [2, 5, 13, 4139, 4597, 71059, 2116424475004410145974068333] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2116424475004410145974068333 | norm_num

theorem pr_645821747899134058104165708595200000001 : Nat.Prime 645821747899134058104165708595200000001 := by
  refine lucas_cert 645821747899134058104165708595200000001 61 17 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 5, 5, 5, 5, 5, 5, 5, 7, 7, 7, 7, 7, 11, 11, 11, 13, 13, 17, 17, 19, 23, 29, 31] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_371993326789901217467999448150835200000577 : Nat.Prime 371993326789901217467999448150835200000577 := by
  refine lucas_cert 371993326789901217467999448150835200000577 5 18 [2, 2, 2, 2, 2, 2, 3, 3, 645821747899134058104165708595200000001] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_645821747899134058104165708595200000001 | norm_num

theorem pr_24500768660573 : Nat.Prime 24500768660573 := by
  refine lucas_cert 24500768660573 2 6 [2, 2, 17, 4129, 7309, 11939] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_59271728468833 : Nat.Prime 59271728468833 := by
  refine lucas_cert 59271728468833 14 6 [2, 2, 2, 2, 2, 3, 3, 11, 27043, 691843] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_139321560251148003396091 : Nat.Prime 139321560251148003396091 := by
  refine lucas_cert 139321560251148003396091 3 10 [2, 3, 3, 5, 43, 167, 3637, 59271728468833] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_59271728468833 | norm_num

theorem pr_13763753091226345046315979581580902400000311 : Nat.Prime 13763753091226345046315979581580902400000311 := by
  refine lucas_cert 13763753091226345046315979581580902400000311 11 18 [2, 5, 31, 13007, 24500768660573, 139321560251148003396091] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_24500768660573 | exact pr_139321560251148003396091 | norm_num

theorem pr_4138489 : Nat.Prime 4138489 := by
  refine lucas_cert 4138489 7 3 [2, 2, 2, 3, 3, 229, 251] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_22754639 : Nat.Prime 22754639 := by
  refine lucas_cert 22754639 13 4 [2, 157, 72467] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | norm_num

theorem pr_32196737 : Nat.Prime 32196737 := by
  refine lucas_cert 32196737 3 4 [2, 2, 2, 2, 2, 2, 2, 11, 13, 1759] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_487744022937470480724521307011 : Nat.Prime 487744022937470480724521307011 := by
  refine lucas_cert 487744022937470480724521307011 2 13 [2, 5, 11, 19, 31, 41467, 247799, 22754639, 32196737] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_22754639 | exact pr_32196737 | norm_num

theorem pr_13763753091226345046315979581580902400000397 : Nat.Prime 13763753091226345046315979581580902400000397 := by
  refine lucas_cert 13763753091226345046315979581580902400000397 2 18 [2, 2, 3, 3, 11, 67, 257, 4138489, 487744022937470480724521307011] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_4138489 | exact pr_487744022937470480724521307011 | norm_num

theorem pr_25251857 : Nat.Prime 25251857 := by
  refine lucas_cert 25251857 5 4 [2, 2, 2, 2, 7, 7, 31, 1039] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_524934889 : Nat.Prime 524934889 := by
  refine lucas_cert 524934889 7 4 [2, 2, 2, 3, 19, 23, 50051] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_5917496684446014259 : Nat.Prime 5917496684446014259 := by
  refine lucas_cert 5917496684446014259 3 8 [2, 3, 9769, 192323, 524934889] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_524934889 | norm_num

theorem pr_58038807481046507852273 : Nat.Prime 58038807481046507852273 := by
  refine lucas_cert 58038807481046507852273 3 10 [2, 2, 2, 2, 613, 5917496684446014259] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_5917496684446014259 | norm_num

theorem pr_21360022317249546284872032191 : Nat.Prime 21360022317249546284872032191 := by
  refine lucas_cert 21360022317249546284872032191 37 12 [2, 5, 13, 19, 149, 58038807481046507852273] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_58038807481046507852273 | norm_num

theorem pr_355990951187516156226310081323108933421 : Nat.Prime 355990951187516156226310081323108933421 := by
  refine lucas_cert 355990951187516156226310081323108933421 2 17 [2, 2, 3, 5, 11, 25251857, 21360022317249546284872032191] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_25251857 | exact pr_21360022317249546284872032191 | norm_num

theorem pr_523022617466601111760007224100074291200000043 : Nat.Prime 523022617466601111760007224100074291200000043 := by
  refine lucas_cert 523022617466601111760007224100074291200000043 5 19 [2, 3, 7, 34981, 355990951187516156226310081323108933421] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_355990951187516156226310081323108933421 | norm_num

theorem pr_1722736481 : Nat.Prime 1722736481 := by
  refine lucas_cert 1722736481 6 4 [2, 2, 2, 2, 2, 5, 17, 633359] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_78074417318921 : Nat.Prime 78074417318921 := by
  refine lucas_cert 78074417318921 3 6 [2, 2, 2, 5, 11, 103, 1722736481] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_1722736481 | norm_num

theorem pr_122420227 : Nat.Prime 122420227 := by
  refine lucas_cert 122420227 2 4 [2, 3, 43, 474497] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_489680909 : Nat.Prime 489680909 := by
  refine lucas_cert 489680909 2 4 [2, 2, 122420227] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_122420227 | norm_num

theorem pr_2555099 : Nat.Prime 2555099 := by
  refine lucas_cert 2555099 2 3 [2, 7, 13, 101, 139] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_81763169 : Nat.Prime 81763169 := by
  refine lucas_cert 81763169 3 4 [2, 2, 2, 2, 2, 2555099] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2555099 | norm_num

theorem pr_167501826803119 : Nat.Prime 167501826803119 := by
  refine lucas_cert 167501826803119 3 6 [2, 3, 107, 3191, 81763169] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_81763169 | norm_num

theorem pr_1476404042546013767193079 : Nat.Prime 1476404042546013767193079 := by
  refine lucas_cert 1476404042546013767193079 6 11 [2, 3, 3, 489680909, 167501826803119] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_489680909 | exact pr_167501826803119 | norm_num

theorem pr_523022617466601111760007224100074291200000047 : Nat.Prime 523022617466601111760007224100074291200000047 := by
  refine lucas_cert 523022617466601111760007224100074291200000047 5 19 [2, 23, 98639, 78074417318921, 1476404042546013767193079] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_78074417318921 | exact pr_1476404042546013767193079 | norm_num

theorem pr_7562431 : Nat.Prime 7562431 := by
  refine lucas_cert 7562431 3 3 [2, 3, 3, 3, 5, 37, 757] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_90749173 : Nat.Prime 90749173 := by
  refine lucas_cert 90749173 2 4 [2, 2, 3, 7562431] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_7562431 | norm_num

theorem pr_470925079824045321131 : Nat.Prime 470925079824045321131 := by
  refine lucas_cert 470925079824045321131 2 9 [2, 5, 47, 49451, 223273, 90749173] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_90749173 | norm_num

theorem pr_218106881 : Nat.Prime 218106881 := by
  refine lucas_cert 218106881 3 4 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 41, 1039] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_31135453 : Nat.Prime 31135453 := by
  refine lucas_cert 31135453 2 4 [2, 2, 3, 19, 136559] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_132948384311 : Nat.Prime 132948384311 := by
  refine lucas_cert 132948384311 7 5 [2, 5, 7, 61, 31135453] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_31135453 | norm_num

theorem pr_206867685987917 : Nat.Prime 206867685987917 := by
  refine lucas_cert 206867685987917 2 6 [2, 2, 389, 132948384311] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_132948384311 | norm_num

theorem pr_451192657705119805568771 : Nat.Prime 451192657705119805568771 := by
  refine lucas_cert 451192657705119805568771 2 10 [2, 5, 218106881, 206867685987917] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_218106881 | exact pr_206867685987917 | norm_num

theorem pr_20397882081197443358640281739902897356800000097 : Nat.Prime 20397882081197443358640281739902897356800000097 := by
  refine lucas_cert 20397882081197443358640281739902897356800000097 7 20 [2, 2, 2, 2, 2, 3, 470925079824045321131, 451192657705119805568771] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_470925079824045321131 | exact pr_451192657705119805568771 | norm_num

theorem pr_206325121 : Nat.Prime 206325121 := by
  refine lucas_cert 206325121 13 4 [2, 2, 2, 2, 2, 2, 2, 3, 5, 41, 2621] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_41677674443 : Nat.Prime 41677674443 := by
  refine lucas_cert 41677674443 2 5 [2, 101, 206325121] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_206325121 | norm_num

theorem pr_7809911 : Nat.Prime 7809911 := by
  refine lucas_cert 7809911 7 3 [2, 5, 780991] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | norm_num

theorem pr_87696131694487 : Nat.Prime 87696131694487 := by
  refine lucas_cert 87696131694487 5 6 [2, 3, 7, 267353, 7809911] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_7809911 | norm_num

theorem pr_5631136120231 : Nat.Prime 5631136120231 := by
  refine lucas_cert 5631136120231 3 6 [2, 3, 5, 17, 17, 127, 1093, 4679] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_21139622863514387861 : Nat.Prime 21139622863514387861 := by
  refine lucas_cert 21139622863514387861 2 9 [2, 2, 5, 23, 8161, 5631136120231] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_5631136120231 | norm_num

theorem pr_5099470520299360839660070434975724339200000067 : Nat.Prime 5099470520299360839660070434975724339200000067 := by
  refine lucas_cert 5099470520299360839660070434975724339200000067 2 19 [2, 3, 11, 41677674443, 87696131694487, 21139622863514387861] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_41677674443 | exact pr_87696131694487 | exact pr_21139622863514387861 | norm_num

theorem pr_20397882081197443358640281739902897356800000269 : Nat.Prime 20397882081197443358640281739902897356800000269 := by
  refine lucas_cert 20397882081197443358640281739902897356800000269 2 20 [2, 2, 5099470520299360839660070434975724339200000067] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_5099470520299360839660070434975724339200000067 | norm_num

theorem pr_45523080149 : Nat.Prime 45523080149 := by
  refine lucas_cert 45523080149 3 5 [2, 2, 7, 7, 13, 17, 41, 25633] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_7010291 : Nat.Prime 7010291 := by
  refine lucas_cert 7010291 2 3 [2, 5, 7, 17, 43, 137] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_57458029 : Nat.Prime 57458029 := by
  refine lucas_cert 57458029 2 4 [2, 2, 3, 17, 71, 3967] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_65157404887 : Nat.Prime 65157404887 := by
  refine lucas_cert 65157404887 5 5 [2, 3, 3, 3, 3, 7, 57458029] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_57458029 | norm_num

theorem pr_52072050073146901339 : Nat.Prime 52072050073146901339 := by
  refine lucas_cert 52072050073146901339 3 9 [2, 3, 19, 7010291, 65157404887] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_7010291 | exact pr_65157404887 | norm_num

theorem pr_110756824826467800686032464929411 : Nat.Prime 110756824826467800686032464929411 := by
  refine lucas_cert 110756824826467800686032464929411 7 14 [2, 5, 53, 29179, 137537, 52072050073146901339] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_52072050073146901339 | norm_num

theorem pr_221513649652935601372064929858823 : Nat.Prime 221513649652935601372064929858823 := by
  refine lucas_cert 221513649652935601372064929858823 5 14 [2, 110756824826467800686032464929411] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> first | exact pr_110756824826467800686032464929411 | norm_num

theorem pr_40335934508992373657584104686381050735218509 : Nat.Prime 40335934508992373657584104686381050735218509 := by
  refine lucas_cert 40335934508992373657584104686381050735218509 2 19 [2, 2, 45523080149, 221513649652935601372064929858823] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_45523080149 | exact pr_221513649652935601372064929858823 | norm_num

theorem pr_815915283247897734345611269596115894272000000053 : Nat.Prime 815915283247897734345611269596115894272000000053 := by
  refine lucas_cert 815915283247897734345611269596115894272000000053 2 20 [2, 2, 13, 389, 40335934508992373657584104686381050735218509] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_40335934508992373657584104686381050735218509 | norm_num

theorem pr_13292507539 : Nat.Prime 13292507539 := by
  refine lucas_cert 13292507539 2 5 [2, 3, 3, 3, 163, 383, 3943] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_1196325678511 : Nat.Prime 1196325678511 := by
  refine lucas_cert 1196325678511 3 6 [2, 3, 3, 5, 13292507539] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_13292507539 | norm_num

theorem pr_187379709616349194256087 : Nat.Prime 187379709616349194256087 := by
  refine lucas_cert 187379709616349194256087 5 10 [2, 144349, 542537, 1196325678511] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_1196325678511 | norm_num

theorem pr_446297502484071806673522677421166129447 : Nat.Prime 446297502484071806673522677421166129447 := by
  refine lucas_cert 446297502484071806673522677421166129447 3 17 [2, 3, 7, 103, 809, 2089, 325783, 187379709616349194256087] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_187379709616349194256087 | norm_num

theorem pr_815915283247897734345611269596115894272000000061 : Nat.Prime 815915283247897734345611269596115894272000000061 := by
  refine lucas_cert 815915283247897734345611269596115894272000000061 2 20 [2, 2, 3, 5, 59, 516437, 446297502484071806673522677421166129447] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_446297502484071806673522677421166129447 | norm_num
theorem a_2 : a 2 = 5 :=
  key 2 2 3 5 (by decide +kernel) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem a_3 : a 3 = 7 :=
  key 3 6 5 7 (by decide +kernel) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem a_4 : a 4 = 7 :=
  key 4 24 5 7 (by decide +kernel) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem a_5 : a 5 = 11 :=
  key 5 120 7 11 (by decide +kernel) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem a_6 : a 6 = 13 :=
  key 6 720 7 13 (by decide +kernel) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem a_7 : a 7 = 19 :=
  key 7 5040 11 19 (by decide +kernel) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem a_8 : a 8 = 31 :=
  key 8 40320 23 31 (by decide +kernel) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem a_9 : a 9 = 23 :=
  key 9 362880 17 23 (by decide +kernel) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem a_10 : a 10 = 19 :=
  key 10 3628800 11 19 (by decide +kernel) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
    pr_3628811 pr_3628819

theorem a_11 : a 11 = 19 :=
  key 11 39916800 17 19 (by decide +kernel) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
    pr_39916817 pr_39916819

theorem a_12 : a 12 = 43 :=
  key 12 479001600 29 43 (by decide +kernel) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
    pr_479001629 pr_479001643

theorem a_13 : a 13 = 73 :=
  key 13 6227020800 67 73 (by decide +kernel) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
    pr_6227020867 pr_6227020873

theorem a_14 : a 14 = 41 :=
  key 14 87178291200 19 41 (by decide +kernel) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
    pr_87178291219 pr_87178291241

theorem a_15 : a 15 = 149 :=
  key 15 1307674368000 43 149 (by decide +kernel) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
    pr_1307674368043 pr_1307674368149

theorem a_16 : a 16 = 41 :=
  key 16 20922789888000 23 41 (by decide +kernel) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
    pr_20922789888023 pr_20922789888041

theorem a_17 : a 17 = 53 :=
  key 17 355687428096000 31 53 (by decide +kernel) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
    pr_355687428096031 pr_355687428096053

theorem a_18 : a 18 = 61 :=
  key 18 6402373705728000 37 61 (by decide +kernel) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
    pr_6402373705728037 pr_6402373705728061

theorem a_19 : a 19 = 109 :=
  key 19 121645100408832000 89 109 (by decide +kernel) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
    pr_121645100408832089 pr_121645100408832109

theorem a_20 : a 20 = 37 :=
  key 20 2432902008176640000 29 37 (by decide +kernel) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
    pr_2432902008176640029 pr_2432902008176640037

theorem a_21 : a 21 = 37 :=
  key 21 51090942171709440000 31 37 (by decide +kernel) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
    pr_51090942171709440031 pr_51090942171709440037

theorem a_22 : a 22 = 71 :=
  key 22 1124000727777607680000 31 71 (by decide +kernel) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
    pr_1124000727777607680031 pr_1124000727777607680071

theorem a_23 : a 23 = 109 :=
  key 23 25852016738884976640000 97 109 (by decide +kernel) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
    pr_25852016738884976640097 pr_25852016738884976640109

theorem a_24 : a 24 = 193 :=
  key 24 620448401733239439360000 131 193 (by decide +kernel) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
    pr_620448401733239439360131 pr_620448401733239439360193

theorem a_25 : a 25 = 97 :=
  key 25 15511210043330985984000000 41 97 (by decide +kernel) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
    pr_15511210043330985984000041 pr_15511210043330985984000097

theorem a_26 : a 26 = 173 :=
  key 26 403291461126605635584000000 59 173 (by decide +kernel) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
    pr_403291461126605635584000059 pr_403291461126605635584000173

theorem a_27 : a 27 = 59 :=
  key 27 10888869450418352160768000000 47 59 (by decide +kernel) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
    pr_10888869450418352160768000047 pr_10888869450418352160768000059

theorem a_28 : a 28 = 101 :=
  key 28 304888344611713860501504000000 67 101 (by decide +kernel) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
    pr_304888344611713860501504000067 pr_304888344611713860501504000101

theorem a_29 : a 29 = 229 :=
  key 29 8841761993739701954543616000000 223 229 (by decide +kernel) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
    pr_8841761993739701954543616000223 pr_8841761993739701954543616000229

theorem a_30 : a 30 = 163 :=
  key 30 265252859812191058636308480000000 107 163 (by decide +kernel) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
    pr_265252859812191058636308480000107 pr_265252859812191058636308480000163

theorem a_31 : a 31 = 241 :=
  key 31 8222838654177922817725562880000000 127 241 (by decide +kernel) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
    pr_8222838654177922817725562880000127 pr_8222838654177922817725562880000241

theorem a_32 : a 32 = 83 :=
  key 32 263130836933693530167218012160000000 79 83 (by decide +kernel) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
    pr_263130836933693530167218012160000079 pr_263130836933693530167218012160000083

theorem a_33 : a 33 = 139 :=
  key 33 8683317618811886495518194401280000000 37 139 (by decide +kernel) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
    pr_8683317618811886495518194401280000037 pr_8683317618811886495518194401280000139

theorem a_34 : a 34 = 103 :=
  key 34 295232799039604140847618609643520000000 97 103 (by decide +kernel) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
    pr_295232799039604140847618609643520000097 pr_295232799039604140847618609643520000103

theorem a_35 : a 35 = 83 :=
  key 35 10333147966386144929666651337523200000000 61 83 (by decide +kernel) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
    pr_10333147966386144929666651337523200000061 pr_10333147966386144929666651337523200000083

theorem a_36 : a 36 = 577 :=
  key 36 371993326789901217467999448150835200000000 131 577 (by decide +kernel) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
    pr_371993326789901217467999448150835200000131 pr_371993326789901217467999448150835200000577

theorem a_37 : a 37 = 397 :=
  key 37 13763753091226345046315979581580902400000000 311 397 (by decide +kernel) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
    pr_13763753091226345046315979581580902400000311 pr_13763753091226345046315979581580902400000397

theorem a_38 : a 38 = 47 :=
  key 38 523022617466601111760007224100074291200000000 43 47 (by decide +kernel) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
    pr_523022617466601111760007224100074291200000043 pr_523022617466601111760007224100074291200000047

theorem a_39 : a 39 = 269 :=
  key 39 20397882081197443358640281739902897356800000000 97 269 (by decide +kernel) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
    pr_20397882081197443358640281739902897356800000097 pr_20397882081197443358640281739902897356800000269

theorem a_40 : a 40 = 61 :=
  key 40 815915283247897734345611269596115894272000000000 53 61 (by decide +kernel) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
    pr_815915283247897734345611269596115894272000000053 pr_815915283247897734345611269596115894272000000061

end OMA.P_oeis_a087202_R1_H1

open OMA.P_oeis_a087202_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a087202_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · rw [a_2]; norm_num
  · rw [a_3]; norm_num
  · rw [a_4]; norm_num
  · rw [a_5]; norm_num
  · rw [a_6]; norm_num
  · rw [a_7]; norm_num
  · rw [a_8]; norm_num
  · rw [a_9]; norm_num
  · rw [a_10]; norm_num
  · rw [a_11]; norm_num
  · rw [a_12]; norm_num
  · rw [a_13]; norm_num
  · rw [a_14]; norm_num
  · rw [a_15]; norm_num
  · rw [a_16]; norm_num
  · rw [a_17]; norm_num
  · rw [a_18]; norm_num
  · rw [a_19]; norm_num
  · rw [a_20]; norm_num
  · rw [a_21]; norm_num
  · rw [a_22]; norm_num
  · rw [a_23]; norm_num
  · rw [a_24]; norm_num
  · rw [a_25]; norm_num
  · rw [a_26]; norm_num
  · rw [a_27]; norm_num
  · rw [a_28]; norm_num
  · rw [a_29]; norm_num
  · rw [a_30]; norm_num
  · rw [a_31]; norm_num
  · rw [a_32]; norm_num
  · rw [a_33]; norm_num
  · rw [a_34]; norm_num
  · rw [a_35]; norm_num
  · rw [a_36]; norm_num
  · rw [a_37]; norm_num
  · rw [a_38]; norm_num
  · rw [a_39]; norm_num
  · rw [a_40]; norm_num

