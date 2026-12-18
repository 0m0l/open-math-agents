import OMAStatements.S_oeis_a247822

namespace OMA.A247822

open ArithmeticFunction Finset S_oeis_a247822

private lemma self_le_sigma (n : ℕ) : n ≤ sigma 1 n := by
  by_cases hn : n = 0
  · simp [hn]
  rw [sigma_one_apply]
  exact single_le_sum (f := id) (fun _ _ => Nat.zero_le _) (n.mem_divisors_self hn)

private lemma sigma_prime_power {n : ℕ} (h : (sigma 1 n).Prime) :
    ∃ p e : ℕ, p.Prime ∧ e ≠ 0 ∧ n = p ^ e := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => exact (Nat.not_prime_zero (by simpa using h)).elim
  | prime_pow p e hp =>
    refine ⟨p, e, hp, ?_, rfl⟩
    rintro rfl
    exact Nat.not_prime_one (by simpa using h)
  | coprime a b ha hb hab _ _ =>
    rw [isMultiplicative_sigma.map_mul_of_coprime hab, Nat.prime_mul_iff,
      sigma_eq_one_iff, sigma_eq_one_iff] at h
    rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> omega

private lemma sigma_two_pow (e : ℕ) : sigma 1 (2 ^ e) = mersenne (e + 1) := by
  rw [sigma_one_apply_prime_pow Nat.prime_two, Nat.geomSum_eq (by decide : 2 ≤ 2)]
  simp [mersenne]

private lemma sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  simpa [sum_range_succ, Nat.add_comm] using sigma_one_apply_prime_pow (i := 1) hp

private lemma geom_le_pow_succ (p e : ℕ) :
    ∑ i ∈ range (e + 1), p ^ i ≤ (p + 1) ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [sum_range_succ', pow_zero, pow_succ' (p + 1), add_mul, one_mul]
    simp_rw [pow_succ' p, ← mul_sum]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ ih) (Nat.one_le_pow _ _ (by omega))

private lemma geom_lt_pow_succ {p e : ℕ} (hp : 0 < p) (he : 2 ≤ e) :
    ∑ i ∈ range (e + 1), p ^ i < (p + 1) ^ e := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, e = d + 1 := ⟨e - 1, by omega⟩
  rw [sum_range_succ', pow_zero, pow_succ' (p + 1), add_mul, one_mul]
  simp_rw [pow_succ' p, ← mul_sum]
  exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left _ (geom_le_pow_succ p d))
    (Nat.one_lt_pow (by omega) (by omega))

private def exponents : Finset ℕ := {2, 3, 5, 7, 13, 17, 19, 31, 61}

private def excludedExponents : List ℕ := [11, 23, 29, 37, 41, 43, 47, 53, 59, 67, 71, 73]

private lemma exponent_certificate : ∀ i : Fin 74, i.val.Prime →
    i.val ∈ exponents ∨ i.val ∈ excludedExponents := by decide

private lemma bounded_mersenne_prime {m : ℕ} (hm : m ≤ 73) (hp : (mersenne m).Prime) :
    m ∈ exponents := by
  have h := exponent_certificate ⟨m, by omega⟩ hp.of_mersenne
  rcases h with h | h
  · exact h
  · change m ∈ excludedExponents at h
    simp only [excludedExponents, List.mem_cons, List.not_mem_nil, or_false] at h
    have htest := lucas_lehmer_necessity m (by omega) hp
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num at htest

-- The only odd prime power with divisor sum a Mersenne prime in this list is 25.
private lemma root_certificate : ∀ (m e : Fin 62), m.val ∈ exponents →
    2 ≤ e.val → e.val < m.val →
    let p := Nat.nthRoot e.val (mersenne m.val)
    p % 2 = 1 → (p ^ (e.val + 1) - 1) / (p - 1) = mersenne m.val → p ^ e.val = 25 := by
  decide +kernel

private lemma sigma_eq_mersenne {s m : ℕ} (hm : m ∈ exponents)
    (hp : (mersenne m).Prime) (h : sigma 1 s = mersenne m) :
    s = 2 ^ (m - 1) ∨ s = 25 := by
  have hmpos : 0 < m := mersenne_pos.mp hp.pos
  obtain ⟨p, e, hprime, he, rfl⟩ := sigma_prime_power (h ▸ hp : (sigma 1 s).Prime)
  rcases hprime.eq_two_or_odd with rfl | hpodd
  · left
    rw [sigma_two_pow] at h
    have heq : e + 1 = m := strictMono_mersenne.injective h
    congr 1
    omega
  · right
    have h2e : 2 ≤ e := by
      by_contra! hlt
      have he1 : e = 1 := by omega
      rw [he1, pow_one, sigma_prime hprime] at h
      have hmod := Nat.odd_iff.mp (mersenne_odd.mpr hmpos.ne')
      omega
    have hlo := self_le_sigma (p ^ e)
    rw [h] at hlo
    have hhi : mersenne m < (p + 1) ^ e := by
      rw [← h, sigma_one_apply_prime_pow hprime]
      exact geom_lt_pow_succ hprime.pos h2e
    have hr := Nat.nthRoot_eq_of_le_of_lt hlo hhi
    have helm : e < m := by
      by_contra! hle
      have hh := (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hle).trans
        (Nat.pow_le_pow_left hprime.two_le e)
      have hn := succ_mersenne m
      omega
    have hmb : m < 62 := by
      simp only [exponents, mem_insert, mem_singleton] at hm
      omega
    have hs := root_certificate ⟨m, hmb⟩ ⟨e, helm.trans hmb⟩ hm h2e helm
    dsimp only at hs
    rw [hr] at hs
    apply hs hpodd
    rwa [sigma_one_apply_prime_pow hprime, Nat.geomSum_eq hprime.two_le] at h

private lemma sigma_bound {n b : ℕ} (hn : n ≤ 2 ^ b) : sigma 1 n ≤ 2 ^ b * (b + 1) := by
  have hdiv : n.divisors ⊆ Icc 1 (2 ^ b) := fun d hd =>
    mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, (Nat.divisor_le hd).trans hn⟩
  have hsum : (∑ d ∈ n.divisors, (d : ℝ)⁻¹) ≤ harmonic (2 ^ b) := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    exact sum_le_sum_of_subset_of_nonneg hdiv (fun _ _ _ => by positivity)
  have hlog : (harmonic (2 ^ b) : ℝ) ≤ b + 1 := by
    apply (harmonic_le_one_add_log (2 ^ b)).trans
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have htwo : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    nlinarith [mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg (α := ℝ) b)]
  have hcast : ((sigma 1 n : ℕ) : ℝ) = (n : ℝ) * ∑ d ∈ n.divisors, (d : ℝ)⁻¹ := by
    rw [sigma_eq_sum_div, Nat.cast_sum, mul_sum]
    apply sum_congr rfl
    intro d hd
    rw [pow_one, Nat.cast_div (Nat.dvd_of_mem_divisors hd)
      (by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'), div_eq_mul_inv]
  have hreal : ((sigma 1 n : ℕ) : ℝ) ≤ (2 : ℝ) ^ b * ((b : ℝ) + 1) := by
    rw [hcast]
    exact mul_le_mul (by exact_mod_cast hn) (hsum.trans hlog) (by positivity) (by positivity)
  exact_mod_cast hreal

private lemma sigma_sigma_bound {n : ℕ} (hn : n ≤ 2 ^ 60) :
    sigma 1 (sigma 1 n) ≤ mersenne 73 := by
  have h₁ : sigma 1 n ≤ 2 ^ 66 := (sigma_bound hn).trans (by norm_num)
  exact (sigma_bound h₁).trans (by norm_num [mersenne])

private lemma sigma_odd_ne_25 {n : ℕ} (hn : Odd n) : sigma 1 n ≠ 25 := by
  have hcheck : ∀ i : Fin 26, i.val % 2 = 1 → sigma 1 i.val ≠ 25 := by decide +kernel
  intro h
  have hle := self_le_sigma n
  rw [h] at hle
  exact hcheck ⟨n, by omega⟩ (Nat.odd_iff.mp hn) h

private lemma inner_sigma_eq_pow_two {n m : ℕ} (hn : Odd n) (hm : m ∈ exponents)
    (hp : (mersenne m).Prime) (h : sigma 1 (sigma 1 n) = mersenne m) :
    sigma 1 n = 2 ^ (m - 1) :=
  (sigma_eq_mersenne hm hp h).resolve_right (sigma_odd_ne_25 hn)

-- The decomposition of inputs with power-of-two divisor sum uses oeis-a247838.R1.H1.
private lemma geom_even_length {x l e : ℕ} (hx : x % 2 = 1) (hl : 2 ≤ l)
    (h : ∑ i ∈ range l, x ^ i = 2 ^ e) : l % 2 = 0 := by
  have hpar (j : ℕ) : (∑ i ∈ range j, x ^ i) % 2 = j % 2 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [sum_range_succ]
      have hpow : x ^ j % 2 = 1 := by rw [Nat.pow_mod, hx]; simp
      omega
  have hle : (∑ i ∈ range 2, x ^ i) ≤ (∑ i ∈ range l, x ^ i) :=
    sum_le_sum_of_subset (range_subset_range.mpr hl)
  have he : e ≠ 0 := by
    rintro rfl
    simp [h, sum_range_succ] at hle
    omega
  have hdvd := dvd_pow_self 2 he
  have hh := hpar l
  rw [h] at hh
  omega

private lemma geom_pair (x c : ℕ) :
    ∑ i ∈ range (2 * c), x ^ i = (1 + x) * ∑ i ∈ range c, (x ^ 2) ^ i := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [show 2 * (c + 1) = (2 * c + 1) + 1 by omega, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    ring

private lemma prime_pow_sigma_two {p d e : ℕ} (hp : p.Prime) (hodd : Odd p) (hd : d ≠ 0)
    (h : sigma 1 (p ^ d) = 2 ^ e) : d = 1 ∧ p = mersenne e := by
  have hmod := Nat.odd_iff.mp hodd
  have hd1 : d = 1 := by
    by_contra hd1
    rw [sigma_one_apply_prime_pow hp] at h
    have hl := geom_even_length hmod (show 2 ≤ d + 1 by omega) h
    obtain ⟨c, hc⟩ : ∃ c : ℕ, d + 1 = 2 * c := ⟨(d + 1) / 2, by omega⟩
    rw [hc, geom_pair] at h
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Dvd.intro_left _ h)
    have hp2 : (p ^ 2) % 2 = 1 := by rw [Nat.pow_mod, hmod]
    have hce := geom_even_length hp2 (by omega : 2 ≤ c) hi
    obtain ⟨j, hj⟩ : ∃ j : ℕ, c = 2 * j := ⟨c / 2, by omega⟩
    rw [hj, geom_pair] at hi
    obtain ⟨v, -, hv⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Dvd.intro _ hi)
    have hv2 : 2 ≤ v := by
      by_contra! hlt
      have hp2 := hp.two_le
      interval_cases v <;> norm_num at hv <;> nlinarith
    have h4 : 4 ∣ 1 + p ^ 2 := by
      rw [hv]
      exact pow_dvd_pow 2 hv2
    obtain ⟨t, rfl⟩ := hodd
    have hid : 1 + (2 * t + 1) ^ 2 = 4 * (t ^ 2 + t) + 2 := by ring
    omega
  refine ⟨hd1, ?_⟩
  rw [hd1, pow_one, sigma_prime hp] at h
  unfold mersenne
  omega

private lemma mersenne_factors {n e : ℕ} (hodd : Odd n) (h : sigma 1 n = 2 ^ e) :
    ∃ E : Finset ℕ, (∀ i ∈ E, (mersenne i).Prime ∧ mersenne i ∣ n) ∧
      n = ∏ i ∈ E, mersenne i := by
  induction n using Nat.recOnPrimeCoprime generalizing e with
  | zero => simp at hodd
  | prime_pow p d hp =>
    rcases eq_or_ne d 0 with rfl | hd
    · exact ⟨∅, by simp⟩
    · have hpo : Odd p := (Nat.odd_pow_iff hd).mp hodd
      obtain ⟨rfl, hpEq⟩ := prime_pow_sigma_two hp hpo hd h
      refine ⟨{e}, ?_, by simpa⟩
      intro i hi
      rw [mem_singleton] at hi
      subst i
      simpa only [← hpEq, pow_one] using And.intro hp (dvd_refl p)
  | coprime a b _ _ hab iha ihb =>
    rw [isMultiplicative_sigma.map_mul_of_coprime hab] at h
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Dvd.intro _ h)
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Dvd.intro_left _ h)
    have hpar := Nat.odd_mul.mp hodd
    obtain ⟨E, hE, hEa⟩ := iha hpar.1 hi
    obtain ⟨F, hF, hFb⟩ := ihb hpar.2 hj
    have hdis : Disjoint E F := by
      rw [disjoint_left]
      intro i hiE hiF
      exact (hE i hiE).1.ne_one (Nat.eq_one_of_dvd_coprimes hab (hE i hiE).2 (hF i hiF).2)
    refine ⟨E ∪ F, ?_, by rw [prod_union hdis, ← hEa, ← hFb]⟩
    intro i hi
    rcases mem_union.mp hi with hi | hi
    · exact ⟨(hE i hi).1, dvd_mul_of_dvd_left (hE i hi).2 b⟩
    · exact ⟨(hF i hi).1, dvd_mul_of_dvd_right (hF i hi).2 a⟩

private lemma sigma_mersenne_product (E : Finset ℕ) (hE : ∀ i ∈ E, (mersenne i).Prime) :
    sigma 1 (∏ i ∈ E, mersenne i) = 2 ^ (∑ i ∈ E, i) := by
  have hcop : (E : Set ℕ).Pairwise (fun i j => (mersenne i).Coprime (mersenne j)) := by
    intro i hi j hj hij
    exact (Nat.coprime_primes (hE i hi) (hE j hj)).mpr (strictMono_mersenne.injective.ne hij)
  rw [isMultiplicative_sigma.map_prod mersenne E hcop, ← prod_pow_eq_pow_sum]
  exact prod_congr rfl fun i hi => (sigma_prime (hE i hi)).trans (succ_mersenne i)

private def possibleInputs : Finset ℕ :=
  {3, 2667, 3937, 57337, 172011, 253921, 677207307, 1073602561, 732959441001382539,
    750688035198863979, 1000923107604038521, 1108158528150703969}

-- A subset of the bounded Mersenne exponents determines both divisor sums.
private lemma subset_certificate : ∀ E ∈ exponents.powerset, (∑ i ∈ E, i) + 1 ∈ exponents →
    (∏ i ∈ E, mersenne i) ∈ possibleInputs := by decide +kernel

private lemma small_input {n m : ℕ} (hn : Odd n) (hle : n ≤ 2 ^ 60)
    (hp : (mersenne m).Prime) (h : sigma 1 (sigma 1 n) = mersenne m) : n ∈ possibleInputs := by
  have hm : m ∈ exponents := bounded_mersenne_prime
    (mersenne_le_mersenne.mp (h ▸ sigma_sigma_bound hle)) hp
  have hs := inner_sigma_eq_pow_two hn hm hp h
  obtain ⟨E, hE, heq⟩ := mersenne_factors hn hs
  have hEsub : E ⊆ exponents := by
    intro i hi
    have hdiv := Nat.le_of_dvd (by obtain ⟨j, rfl⟩ := hn; omega : 0 < n) (hE i hi).2
    have hik : mersenne i ≤ mersenne 73 := hdiv.trans (hle.trans (by norm_num [mersenne]))
    exact bounded_mersenne_prime (mersenne_le_mersenne.mp hik) (hE i hi).1
  have hs' := sigma_mersenne_product E (fun i hi => (hE i hi).1)
  rw [← heq] at hs'
  rw [hs', sigma_two_pow] at h
  have hmEq : (∑ i ∈ E, i) + 1 = m := strictMono_mersenne.injective h
  rw [heq]
  exact subset_certificate E (mem_powerset.mpr hEsub) (hmEq.symm ▸ hm)

private theorem impossible_prefix
    (hall : ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, (mersenne m).Prime ∧ a n = mersenne m)
    (h13 : a 13 = mersenne 61) : False := by
  change sigma 1 (sigma 1 (2 * Nat.nth P 12 - 1)) = mersenne 61 at h13
  have hk13 : Nat.nth P 12 ≠ 0 := by
    intro hz
    rw [hz] at h13
    norm_num [mersenne] at h13
  have hb13 (hf : (Set.ofPred P).Finite) : 12 < hf.toFinset.card :=
    Nat.lt_card_toFinset_of_nth_ne_zero hk13 hf
  have hprime61 : (mersenne 61).Prime := by
    have hp := Nat.nth_mem_of_ne_zero hk13
    change (sigma 1 (sigma 1 (2 * Nat.nth P 12 - 1))).Prime at hp
    rwa [h13] at hp
  have hodd {k : ℕ} (hk : k ≠ 0) : Odd (2 * k - 1) := ⟨k - 1, by omega⟩
  have hn13 : 2 * Nat.nth P 12 - 1 ≤ 2 ^ 60 := by
    have hs := inner_sigma_eq_pow_two (hodd hk13) (by decide : 61 ∈ exponents) hprime61 h13
    simpa only [hs] using self_le_sigma (2 * Nat.nth P 12 - 1)
  let input (i : Fin 13) := 2 * Nat.nth P i.val - 1
  have hb (i : Fin 13) (hf : (Set.ofPred P).Finite) : i.val < hf.toFinset.card :=
    (show i.val ≤ 12 by omega).trans_lt (hb13 hf)
  have hinj : Function.Injective input := by
    apply StrictMono.injective
    intro i j hij
    have h := Nat.nth_lt_nth' (p := P) (show i.val < j.val from hij) (hb j)
    dsimp [input]
    omega
  have hsub : univ.image input ⊆ possibleInputs := by
    intro n hn
    obtain ⟨i, -, rfl⟩ := mem_image.mp hn
    obtain ⟨m, hm, hval⟩ := hall (i.val + 1) (by omega)
    have hn0 : Nat.nth P i.val ≠ 0 := by
      exact Nat.nth_ne_zero_anti (by simp [P, Nat.not_prime_zero]) (by omega) hk13
    have hle := Nat.nth_le_nth' (p := P) (show i.val ≤ 12 by omega) hb13
    apply small_input (hodd hn0) (by dsimp [input]; omega) hm
    simpa [a, A247821, input] using hval
  have hcard := card_le_card hsub
  rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin] at hcard
  exact (by decide : ¬ 13 ≤ possibleInputs.card) hcard

end OMA.A247822

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a247822.main) := by
  intro h
  exact OMA.A247822.impossible_prefix h.1 h.2.1
