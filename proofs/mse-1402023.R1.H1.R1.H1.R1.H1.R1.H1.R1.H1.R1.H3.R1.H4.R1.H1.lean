import OMAReductions.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1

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

/-- The filter hypothesis fails once the factorization of `2 ^ (2 * t) - 1` is given as an
explicit list of primes; the binomial coefficients are computed as descending factorials. -/
theorem filter_false (t : ℕ) (l : List ℕ) (hprod : l.prod = 2 ^ (2 * t) - 1)
    (hp : ∀ p ∈ l, p.Prime)
    (hc : (∏ p ∈ l.toFinset, (1 + (p + p ^ 2) * ∑ j ∈ Finset.range 5,
      (l.count p * t).descFactorial (j + 1) / (j + 1).factorial * (p ^ 2 - 1) ^ j)) %
        2 ^ min 16 (2 * t + 1) ≠ 1) :
    (∏ p ∈ (2 ^ (2 * t) - 1).primeFactors, (1 + (p + p ^ 2) * ∑ j ∈ Finset.range 5,
      ((2 ^ (2 * t) - 1).factorization p * t).choose (j + 1) * (p ^ 2 - 1) ^ j)) %
        2 ^ min 16 (2 * t + 1) ≠ 1 := by
  have hperm := Nat.primeFactorsList_unique hprod hp
  rw [← Nat.toFinset_factors, ← List.toFinset_eq_of_perm _ _ hperm]
  simp only [← Nat.primeFactorsList_count_eq, ← hperm.count_eq,
    Nat.choose_eq_descFactorial_div_factorial]
  exact hc

theorem pr_2 : Nat.Prime 2 := Nat.prime_two

theorem pr_3 : Nat.Prime 3 := by norm_num

theorem pr_5 : Nat.Prime 5 := by norm_num

theorem pr_7 : Nat.Prime 7 := by norm_num

theorem pr_11 : Nat.Prime 11 := by norm_num

theorem pr_13 : Nat.Prime 13 := by norm_num

theorem pr_17 : Nat.Prime 17 := by norm_num

theorem pr_19 : Nat.Prime 19 := by norm_num

theorem pr_23 : Nat.Prime 23 := by norm_num

theorem pr_31 : Nat.Prime 31 := by norm_num

theorem pr_37 : Nat.Prime 37 := by norm_num

theorem pr_41 : Nat.Prime 41 := by norm_num

theorem pr_43 : Nat.Prime 43 := by norm_num

theorem pr_53 : Nat.Prime 53 := by norm_num

theorem pr_61 : Nat.Prime 61 := by norm_num

theorem pr_71 : Nat.Prime 71 := by norm_num

theorem pr_73 : Nat.Prime 73 := by norm_num

theorem pr_89 : Nat.Prime 89 := by norm_num

theorem pr_107 : Nat.Prime 107 := by norm_num

theorem pr_127 : Nat.Prime 127 := by norm_num

theorem pr_131 : Nat.Prime 131 := by norm_num

theorem pr_151 : Nat.Prime 151 := by norm_num

theorem pr_179 : Nat.Prime 179 := by norm_num

theorem pr_197 : Nat.Prime 197 := by norm_num

theorem pr_257 : Nat.Prime 257 := by norm_num

theorem pr_283 : Nat.Prime 283 := by norm_num

theorem pr_331 : Nat.Prime 331 := by norm_num

theorem pr_337 : Nat.Prime 337 := by norm_num

theorem pr_353 : Nat.Prime 353 := by norm_num

theorem pr_397 : Nat.Prime 397 := by norm_num

theorem pr_643 : Nat.Prime 643 := by norm_num

theorem pr_683 : Nat.Prime 683 := by norm_num

theorem pr_1097 : Nat.Prime 1097 := by norm_num

theorem pr_1231 : Nat.Prime 1231 := by norm_num

theorem pr_1289 : Nat.Prime 1289 := by norm_num

theorem pr_1321 : Nat.Prime 1321 := by norm_num

theorem pr_1499 : Nat.Prime 1499 := by norm_num

theorem pr_1913 : Nat.Prime 1913 := by norm_num

theorem pr_2113 : Nat.Prime 2113 := by norm_num

theorem pr_2351 : Nat.Prime 2351 := by norm_num

theorem pr_2663 : Nat.Prime 2663 := by norm_num

theorem pr_2731 : Nat.Prime 2731 := by norm_num

theorem pr_5419 : Nat.Prime 5419 := by norm_num

theorem pr_6361 : Nat.Prime 6361 := by norm_num

theorem pr_8707 : Nat.Prime 8707 := by norm_num

theorem pr_36457 : Nat.Prime 36457 :=
  lucas_cert 36457 5 2 [2, 2, 2, 3, 7, 7, 31]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_7, pr_7, pr_31])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_43691 : Nat.Prime 43691 :=
  lucas_cert 43691 6 2 [2, 5, 17, 257]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_17, pr_257])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_69431 : Nat.Prime 69431 :=
  lucas_cert 69431 13 3 [2, 5, 53, 131]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_5, pr_53, pr_131])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_91127 : Nat.Prime 91127 :=
  lucas_cert 91127 5 3 [2, 7, 23, 283]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_7, pr_23, pr_283])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_92737 : Nat.Prime 92737 :=
  lucas_cert 92737 5 3 [2, 2, 2, 2, 2, 2, 3, 3, 7, 23]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_3, pr_7, pr_23])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_174763 : Nat.Prime 174763 :=
  lucas_cert 174763 17 3 [2, 3, 3, 7, 19, 73]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_7, pr_19, pr_73])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_649657 : Nat.Prime 649657 :=
  lucas_cert 649657 5 3 [2, 2, 2, 3, 3, 7, 1289]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_7, pr_1289])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_672127 : Nat.Prime 672127 :=
  lucas_cert 672127 5 3 [2, 3, 7, 13, 1231]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_13, pr_1231])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_699053 : Nat.Prime 699053 :=
  lucas_cert 699053 2 3 [2, 2, 174763]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_174763])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_747619 : Nat.Prime 747619 :=
  lucas_cert 747619 17 3 [2, 3, 53, 2351]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_53, pr_2351])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_1020797 : Nat.Prime 1020797 :=
  lucas_cert 1020797 2 3 [2, 2, 7, 36457]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_7, pr_36457])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2369303 : Nat.Prime 2369303 :=
  lucas_cert 2369303 5 3 [2, 13, 91127]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_13, pr_91127])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_20394401 : Nat.Prime 20394401 :=
  lucas_cert 20394401 3 4 [2, 2, 2, 2, 2, 5, 5, 13, 37, 53]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_5, pr_5, pr_13, pr_37, pr_53])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_62020897 : Nat.Prime 62020897 :=
  lucas_cert 62020897 15 4 [2, 2, 2, 2, 2, 3, 7, 17, 61, 89]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_7, pr_17, pr_61, pr_89])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_67254877 : Nat.Prime 67254877 :=
  lucas_cert 67254877 2 4 [2, 2, 3, 3, 13, 131, 1097]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_13, pr_131, pr_1097])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_715827883 : Nat.Prime 715827883 :=
  lucas_cert 715827883 5 4 [2, 3, 7, 11, 31, 151, 331]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_7, pr_11, pr_31, pr_151, pr_331])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2015036747 : Nat.Prime 2015036747 :=
  lucas_cert 2015036747 2 4 [2, 1499, 672127]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [pr_2, pr_1499, pr_672127])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_2931542417 : Nat.Prime 2931542417 :=
  lucas_cert 2931542417 3 4 [2, 2, 2, 2, 11, 1913, 8707]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_11, pr_1913, pr_8707])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_77158673929 : Nat.Prime 77158673929 :=
  lucas_cert 77158673929 11 5 [2, 2, 2, 3, 3, 3, 7, 73, 699053]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_3, pr_3, pr_7, pr_73, pr_699053])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_28059810762433 : Nat.Prime 28059810762433 :=
  lucas_cert 28059810762433 5 6 [2, 2, 2, 2, 2, 2, 3, 41, 53, 67254877]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_2, pr_2, pr_2, pr_3, pr_41, pr_53, pr_67254877])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_18584774046020617 : Nat.Prime 18584774046020617 :=
  lucas_cert 18584774046020617 13 7 [2, 2, 2, 3, 7, 89, 197, 2663, 2369303]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_3, pr_7, pr_89, pr_197, pr_2663, pr_2369303])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_768614336404564651 : Nat.Prime 768614336404564651 :=
  lucas_cert 768614336404564651 3 8 [2, 3, 5, 5, 7, 11, 13, 31, 41, 61, 151, 331, 1321]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_5, pr_7, pr_11, pr_13, pr_31, pr_41, pr_61, pr_151, pr_331, pr_1321])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_3930642404161115957412877 : Nat.Prime 3930642404161115957412877 :=
  lucas_cert 3930642404161115957412877 5 11 [2, 2, 3, 3, 71, 747619, 1020797, 2015036747]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_3, pr_3, pr_71, pr_747619, pr_1020797, pr_2015036747])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_618970019642690137449562111 : Nat.Prime 618970019642690137449562111 :=
  lucas_cert 618970019642690137449562111 3 12 [2, 3, 5, 17, 23, 89, 353, 397, 683, 2113, 2931542417]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_5, pr_17, pr_23, pr_89, pr_353, pr_397, pr_683, pr_2113, pr_2931542417])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_84115747449047881488635567801 : Nat.Prime 84115747449047881488635567801 :=
  lucas_cert 84115747449047881488635567801 3 13 [2, 2, 2, 5, 5, 107, 3930642404161115957412877]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_2, pr_2, pr_5, pr_5, pr_107, pr_3930642404161115957412877])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_162259276829213363391578010288127 : Nat.Prime 162259276829213363391578010288127 :=
  lucas_cert 162259276829213363391578010288127 3 14 [2, 3, 107, 6361, 69431, 20394401, 28059810762433]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_107, pr_6361, pr_69431, pr_20394401, pr_28059810762433])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem pr_56713727820156410577229101238628035243 : Nat.Prime 56713727820156410577229101238628035243 :=
  lucas_cert 56713727820156410577229101238628035243 3 16 [2, 3, 3, 7, 7, 19, 43, 73, 127, 337, 5419, 92737, 649657, 77158673929]
    (by norm_num)
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [pr_2, pr_3, pr_3, pr_7, pr_7, pr_19, pr_43, pr_73, pr_127, pr_337, pr_5419, pr_92737, pr_649657, pr_77158673929])
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)

end OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1

open OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1 in
theorem OMA.solution : OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
  intro t ht hlt hto htp hqm hpm
  have key : ∀ l : List ℕ, l.prod = 2 ^ (2 * t) - 1 → (∀ p ∈ l, p.Prime) →
      (∏ p ∈ l.toFinset, (1 + (p + p ^ 2) * ∑ j ∈ Finset.range 5,
        (l.count p * t).descFactorial (j + 1) / (j + 1).factorial * (p ^ 2 - 1) ^ j)) %
          2 ^ min 16 (2 * t + 1) ≠ 1 →
      (let B := (2 ^ t + 1) / 3
      let poly (p e r : ℕ) :=
        1 + (p + p ^ 2) * ∑ j ∈ Finset.range r, e.choose (j + 1) * (p ^ 2 - 1) ^ j
      let product (b r : ℕ) := ∏ p ∈ b.primeFactors, poly p (b.factorization p * t) r
      let r := (2 * t + 2) / 3
      product (2 ^ (2 * t) - 1) 5 % 2 ^ min 16 (2 * t + 1) = 1 →
      (poly 3 t r * poly (2 ^ t - 1) t r * product B r) % 2 ^ (2 * t + 1) ≠ 1) := by
    intro l h1 h2 h3 _ _ _ _ hf
    exact absurd hf (filter_false t l h1 h2 h3)
  interval_cases t <;>
    first
    | (exfalso; revert hto; decide)
    | (exfalso; revert htp; norm_num; done)
    | skip
  · exfalso
    apply hpm
    rw [show ((2 : ℕ) ^ 5 + 1) / 3 = 11 by decide +kernel]
    exact pr_11
  · exfalso
    apply hpm
    rw [show ((2 : ℕ) ^ 7 + 1) / 3 = 43 by decide +kernel]
    exact pr_43
  · exfalso
    exact (Nat.not_prime_of_dvd_of_lt (m := 23) (n := 2 ^ 11 - 1)
      (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
  · exfalso
    apply hpm
    rw [show ((2 : ℕ) ^ 13 + 1) / 3 = 2731 by decide +kernel]
    exact pr_2731
  · exfalso
    apply hpm
    rw [show ((2 : ℕ) ^ 17 + 1) / 3 = 43691 by decide +kernel]
    exact pr_43691
  · exfalso
    apply hpm
    rw [show ((2 : ℕ) ^ 19 + 1) / 3 = 174763 by decide +kernel]
    exact pr_174763
  · exfalso
    exact (Nat.not_prime_of_dvd_of_lt (m := 47) (n := 2 ^ 23 - 1)
      (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
  · exfalso
    exact (Nat.not_prime_of_dvd_of_lt (m := 233) (n := 2 ^ 29 - 1)
      (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
  · exfalso
    apply hpm
    rw [show ((2 : ℕ) ^ 31 + 1) / 3 = 715827883 by decide +kernel]
    exact pr_715827883
  · exfalso
    exact (Nat.not_prime_of_dvd_of_lt (m := 223) (n := 2 ^ 37 - 1)
      (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
  · exfalso
    exact (Nat.not_prime_of_dvd_of_lt (m := 13367) (n := 2 ^ 41 - 1)
      (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
  · exfalso
    exact (Nat.not_prime_of_dvd_of_lt (m := 431) (n := 2 ^ 43 - 1)
      (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
  · exfalso
    exact (Nat.not_prime_of_dvd_of_lt (m := 2351) (n := 2 ^ 47 - 1)
      (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
  · exfalso
    exact (Nat.not_prime_of_dvd_of_lt (m := 6361) (n := 2 ^ 53 - 1)
      (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
  · exfalso
    exact (Nat.not_prime_of_dvd_of_lt (m := 179951) (n := 2 ^ 59 - 1)
      (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
  · exfalso
    apply hpm
    rw [show ((2 : ℕ) ^ 61 + 1) / 3 = 768614336404564651 by decide +kernel]
    exact pr_768614336404564651
  · exfalso
    exact (Nat.not_prime_of_dvd_of_lt (m := 193707721) (n := 2 ^ 67 - 1)
      (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
  · exfalso
    exact (Nat.not_prime_of_dvd_of_lt (m := 228479) (n := 2 ^ 71 - 1)
      (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
  · exfalso
    exact (Nat.not_prime_of_dvd_of_lt (m := 439) (n := 2 ^ 73 - 1)
      (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
  · exfalso
    exact (Nat.not_prime_of_dvd_of_lt (m := 2687) (n := 2 ^ 79 - 1)
      (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
  · exfalso
    exact (Nat.not_prime_of_dvd_of_lt (m := 167) (n := 2 ^ 83 - 1)
      (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
  · exact key [3, 179, 62020897, 18584774046020617, 618970019642690137449562111]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [pr_3, pr_179, pr_62020897, pr_18584774046020617, pr_618970019642690137449562111])
      (by decide +kernel)
  · exfalso
    exact (Nat.not_prime_of_dvd_of_lt (m := 11447) (n := 2 ^ 97 - 1)
      (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
  · exfalso
    exact (Nat.not_prime_of_dvd_of_lt (m := 7432339208719) (n := 2 ^ 101 - 1)
      (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
  · exfalso
    exact (Nat.not_prime_of_dvd_of_lt (m := 2550183799) (n := 2 ^ 103 - 1)
      (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
  · exact key [3, 643, 84115747449047881488635567801, 162259276829213363391578010288127]
      (by decide +kernel)
      (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      exacts [pr_3, pr_643, pr_84115747449047881488635567801, pr_162259276829213363391578010288127])
      (by decide +kernel)
  · exfalso
    exact (Nat.not_prime_of_dvd_of_lt (m := 745988807) (n := 2 ^ 109 - 1)
      (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
  · exfalso
    exact (Nat.not_prime_of_dvd_of_lt (m := 3391) (n := 2 ^ 113 - 1)
      (by decide +kernel) (by norm_num) (by decide +kernel)) hqm
  · exfalso
    apply hpm
    rw [show ((2 : ℕ) ^ 127 + 1) / 3 = 56713727820156410577229101238628035243 by decide +kernel]
    exact pr_56713727820156410577229101238628035243
