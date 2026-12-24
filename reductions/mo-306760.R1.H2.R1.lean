import OMAReductions.R_mo_306760_R1

/-!
Split the even case according to whether 4 divides n.

If p is an odd prime with p² dividing n and 2^b divides n for b ≥ 2,
two explicit disjoint families of nonunitary divisors have sum exceeding
n whenever p < 2^b. So every such prime exceeds the full power of two
dividing a surviving n.

If n = 2m with m odd, each nonunitary divisor d of m produces d and 2d
in n, and these are all the nonunitary divisors. Therefore the remaining
case asks whether 3 times the nonunitary divisor sum of m can equal 2m,
and only odd multiples of 3 with an odd prime square factor can occur.
-/

namespace OMA.R_mo_306760_R1_H2_R1

open Finset OMA.S_mo_306760

private theorem geom_two (k : ℕ) : (∑ j ∈ range k, (2 : ℕ) ^ j) + 1 = 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, pow_succ, ← ih]
    omega

/-- When 2^b and p^2 both divide n, two disjoint families of nonunitary divisors
already sum to more than n if the odd prime p is smaller than 2^b. -/
private theorem abundance_of_small_repeated_prime {n p b : ℕ} (hn : 0 < n)
    (hp : p.Prime) (hp2 : p ≠ 2) (hb : 2 ≤ b)
    (hdv : 2 ^ b * p ^ 2 ∣ n) (hsmall : p < 2 ^ b) :
    n < nonunitaryDivisorSum n := by
  classical
  obtain ⟨u, factor⟩ := hdv
  have hu : 0 < u := by
    by_contra! h
    have e : u = 0 := by omega
    simp [factor, e] at hn
  let x := u * p ^ 2
  let y := u * p
  have hx : 0 < x := Nat.mul_pos hu (pow_pos hp.pos _)
  have hy : 0 < y := Nat.mul_pos hu hp.pos
  have hxy : x = y * p := by dsimp [x, y]; ring
  have heq : x * 2 ^ b = n := by rw [factor]; dsimp [x]; ring
  let d1 (j : ℕ) := x * 2 ^ (j + 1)
  let d2 (j : ℕ) := y * 2 ^ j
  let D1 := (range (b - 1)).image d1
  let D2 := (range (b + 1)).image d2
  let D := n.divisors.filter (fun d => ¬ d.Coprime (n / d))
  have h1inj : Function.Injective d1 := by
    intro i j eq
    have e : (2 : ℕ) ^ (i + 1) = 2 ^ (j + 1) := mul_left_cancel₀ hx.ne' eq
    have := Nat.pow_right_injective (by decide : 1 < (2 : ℕ)) e
    omega
  have h2inj : Function.Injective d2 := by
    intro i j eq
    have e : (2 : ℕ) ^ i = 2 ^ j := mul_left_cancel₀ hy.ne' eq
    exact Nat.pow_right_injective (by decide : 1 < (2 : ℕ)) e
  have hdis : Disjoint D1 D2 := by
    refine disjoint_left.mpr (fun d hm1 hm2 => ?_)
    obtain ⟨i, _, rfl⟩ := mem_image.mp hm1
    obtain ⟨j, _, hd⟩ := mem_image.mp hm2
    have e : y * (p * 2 ^ (i + 1)) = y * 2 ^ j := by
      simpa only [d1, d2, hxy, Nat.mul_assoc] using hd.symm
    have hdp : p ∣ 2 ^ j := ⟨2 ^ (i + 1), (mul_left_cancel₀ hy.ne' e).symm⟩
    exact hp2 (((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hdp)).resolve_left hp.ne_one)
  have hsub1 : D1 ⊆ D := by
    intro d hd
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hd
    have hlt := mem_range.mp hj
    have jle : j + 1 ≤ b := by omega
    have fac : d1 j * 2 ^ (b - (j + 1)) = n := by
      calc
        _ = x * (2 ^ (j + 1) * 2 ^ (b - (j + 1))) := Nat.mul_assoc _ _ _
        _ = n := by rw [← pow_add, Nat.add_sub_of_le jle, heq]
    have qeq : n / d1 j = 2 ^ (b - (j + 1)) :=
      Nat.div_eq_of_eq_mul_right (Nat.mul_pos hx (pow_pos (by decide) _)) fac.symm
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨_, fac.symm⟩, hn.ne'⟩, ?_⟩
    apply Nat.Prime.not_coprime_iff_dvd.mpr
    refine ⟨2, Nat.prime_two, dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) _, ?_⟩
    rw [qeq]
    exact dvd_pow_self 2 (by omega)
  have hsub2 : D2 ⊆ D := by
    intro d hd
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hd
    have jle : j ≤ b := by simpa [mem_range, Nat.lt_succ_iff] using hj
    have fac : d2 j * (p * 2 ^ (b - j)) = n := by
      calc
        _ = x * (2 ^ j * 2 ^ (b - j)) := by rw [hxy]; dsimp [d2]; ring
        _ = n := by rw [← pow_add, Nat.add_sub_of_le jle, heq]
    have qeq : n / d2 j = p * 2 ^ (b - j) :=
      Nat.div_eq_of_eq_mul_right (Nat.mul_pos hy (pow_pos (by decide) _)) fac.symm
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨_, fac.symm⟩, hn.ne'⟩, ?_⟩
    apply Nat.Prime.not_coprime_iff_dvd.mpr
    refine ⟨p, hp, dvd_mul_of_dvd_left (dvd_mul_left p u) _, ?_⟩
    rw [qeq]
    exact dvd_mul_right p _
  have sum1 : (∑ d ∈ D1, d) + 2 * x = x * 2 ^ b := by
    change (∑ d ∈ (range (b - 1)).image d1, d) + 2 * x = _
    rw [sum_image h1inj.injOn]
    have geom1 : (∑ j ∈ range (b - 1), d1 j) =
        (2 * x) * ∑ j ∈ range (b - 1), (2 : ℕ) ^ j := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      simp only [d1, pow_succ]
      ring
    rw [geom1]
    calc
      _ = (2 * x) * ((∑ j ∈ range (b - 1), (2 : ℕ) ^ j) + 1) := by ring
      _ = x * 2 ^ ((b - 1) + 1) := by rw [geom_two, pow_succ]; ring
      _ = _ := by rw [Nat.sub_add_cancel (by omega : 1 ≤ b)]
  have sum2 : (∑ d ∈ D2, d) + y = y * (2 * 2 ^ b) := by
    change (∑ d ∈ (range (b + 1)).image d2, d) + y = _
    rw [sum_image h2inj.injOn]
    simp only [d2, ← mul_sum]
    calc
      _ = y * ((∑ j ∈ range (b + 1), (2 : ℕ) ^ j) + 1) := by ring
      _ = _ := by rw [geom_two, pow_succ]; ring
  have hgain : 2 * x + y < y * (2 * 2 ^ b) := by
    calc
      _ = y * (2 * p + 1) := by rw [hxy]; ring
      _ < _ := Nat.mul_lt_mul_of_pos_left (by omega) hy
  have strict : n < (∑ d ∈ D1, d) + ∑ d ∈ D2, d := by omega
  rw [← sum_union hdis] at strict
  exact strict.trans_le (sum_le_sum_of_subset_of_nonneg (union_subset hsub1 hsub2)
    (fun a _ _ => Nat.zero_le a))

/-- Multiplying an odd number by 2 gives the nonunitary divisors d and 2*d
for each original nonunitary divisor d. -/
private theorem sum_double_odd {m : ℕ} (hm : 0 < m) (ho : Odd m) :
    nonunitaryDivisorSum (2 * m) = 3 * nonunitaryDivisorSum m := by
  classical
  let U := m.divisors.filter (fun d => ¬ d.Coprime (m / d))
  let V := (2 * m).divisors.filter (fun d => ¬ d.Coprime ((2 * m) / d))
  let twice (d : ℕ) := 2 * d
  have mnz : m ≠ 0 := hm.ne'
  have npos : 0 < 2 * m := by positivity
  have noTwo {d : ℕ} (hd : d ∣ m) : ¬ 2 ∣ d :=
    fun h => ho.not_two_dvd_nat (h.trans hd)
  have oddQuot {d : ℕ} (hd : d ∣ m) : (2 * m) / d = 2 * (m / d) := by
    have dp : 0 < d := Nat.pos_of_dvd_of_pos hd hm
    obtain ⟨e, he⟩ := hd
    rw [he, Nat.mul_div_cancel_left _ dp]
    calc
      _ = (d * (2 * e)) / d := by congr 1; ring
      _ = 2 * e := Nat.mul_div_cancel_left _ dp
  have notCoprimeOdd {d : ℕ} (hd : d ∣ m) :
      (¬ d.Coprime ((2 * m) / d)) ↔ ¬ d.Coprime (m / d) := by
    rw [oddQuot hd]
    constructor
    · intro h
      obtain ⟨p, hp, hpd, hpm⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      have hp2 : ¬ p ∣ 2 := by
        intro hdiv
        have eq := ((Nat.dvd_prime Nat.prime_two).mp hdiv).resolve_left hp.ne_one
        exact noTwo hd (eq ▸ hpd)
      exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpd, (hp.dvd_mul.mp hpm).resolve_left hp2⟩
    · intro h
      obtain ⟨p, hp, hpd, hpm⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpd, dvd_mul_of_dvd_right hpm 2⟩
  have notCoprimeEven {d : ℕ} (hd : d ∣ m) :
      (¬ (2 * d).Coprime ((2 * m) / (2 * d))) ↔ ¬ d.Coprime (m / d) := by
    rw [Nat.mul_div_mul_left _ _ (by decide : 0 < (2 : ℕ))]
    constructor
    · intro h
      obtain ⟨p, hp, hpd, hpm⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      have hp2 : ¬ p ∣ 2 := by
        intro hdiv
        have eq := ((Nat.dvd_prime Nat.prime_two).mp hdiv).resolve_left hp.ne_one
        exact noTwo (Nat.div_dvd_of_dvd hd) (eq ▸ hpm)
      exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, (hp.dvd_mul.mp hpd).resolve_left hp2, hpm⟩
    · intro h
      obtain ⟨p, hp, hpd, hpm⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, dvd_mul_of_dvd_right hpd 2, hpm⟩
  have hunion : V = U ∪ U.image twice := by
    ext d
    constructor
    · intro hd
      obtain ⟨hdv, hnc⟩ := mem_filter.mp hd
      have dvdN := (Nat.mem_divisors.mp hdv).1
      by_cases h2 : 2 ∣ d
      · obtain ⟨e, rfl⟩ := h2
        have dvdM := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < (2 : ℕ)) dvdN
        have he : e ∈ U := mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvdM, mnz⟩,
          (notCoprimeEven dvdM).mp hnc⟩
        exact mem_union.mpr (Or.inr (mem_image.mpr ⟨e, he, rfl⟩))
      · have cop := (Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm
        have dvdM := cop.dvd_of_dvd_mul_left dvdN
        have he : d ∈ U := mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvdM, mnz⟩,
          (notCoprimeOdd dvdM).mp hnc⟩
        exact mem_union.mpr (Or.inl he)
    · intro hd
      rcases mem_union.mp hd with hd | hd
      · obtain ⟨hdv, hnc⟩ := mem_filter.mp hd
        have dvdM := (Nat.mem_divisors.mp hdv).1
        exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_right dvdM 2, npos.ne'⟩,
          (notCoprimeOdd dvdM).mpr hnc⟩
      · obtain ⟨e, he, rfl⟩ := mem_image.mp hd
        obtain ⟨hdv, hnc⟩ := mem_filter.mp he
        have dvdM := (Nat.mem_divisors.mp hdv).1
        exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left 2 dvdM, npos.ne'⟩,
          (notCoprimeEven dvdM).mpr hnc⟩
  have hdis : Disjoint U (U.image twice) := by
    refine disjoint_left.mpr (fun d hd hv => ?_)
    obtain ⟨e, _, heq⟩ := mem_image.mp hv
    exact noTwo (Nat.mem_divisors.mp (mem_filter.mp hd).1).1 ⟨e, heq.symm⟩
  have hinj : Function.Injective twice := fun _ _ h =>
    Nat.mul_left_cancel (by decide : 0 < (2 : ℕ)) h
  change (∑ d ∈ V, d) = 3 * ∑ d ∈ U, d
  rw [hunion, sum_union hdis, sum_image hinj.injOn]
  have sum_twice : (∑ d ∈ U, twice d) = 2 * ∑ d ∈ U, d := by
    rw [mul_sum]
  rw [sum_twice]
  omega

/-- Even n with at least two factors of 2 and only sufficiently large repeated odd primes. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → 4 ∣ n →
    (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p * p ∣ n) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p * p ∣ n → 2 ^ (n.factorization 2) < p) →
    nonunitaryDivisorSum n = n →
    ∃ k : ℕ, n = 4 * k ∧ Nat.Perfect k ∧ Even k

/-- The normalized equation that would arise when n has exactly one factor of 2. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → Odd m → 3 ∣ m →
    (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p * p ∣ m) →
    3 * nonunitaryDivisorSum m ≠ 2 * m

theorem main : H1 → H2 → OMA.R_mo_306760_R1.H2 := by
  intro divisibleFour exactlyOneTwo n hn he hs perfect
  by_cases h4 : 4 ∣ n
  · apply divisibleFour n hn h4 hs ?_ perfect
    intro p hp hp2 hpp
    let b := n.factorization 2
    have h2n : 2 ^ b ∣ n := Nat.ordProj_dvd n 2
    have hb : 2 ≤ b := (Nat.prime_two.pow_dvd_iff_le_factorization hn.ne').mp (by simpa using h4)
    have hc := ((Nat.coprime_primes Nat.prime_two hp).mpr hp2.symm).pow_left b |>.pow_right 2
    have hd : 2 ^ b * p ^ 2 ∣ n := hc.mul_dvd_of_dvd_of_dvd h2n (by simpa [pow_two] using hpp)
    by_contra! hle
    change p ≤ 2 ^ b at hle
    have hne : p ≠ 2 ^ b := by
      intro eq
      have hdiv : 2 ∣ p := eq.symm ▸ dvd_pow_self 2 (by omega : b ≠ 0)
      exact hp2 (((Nat.dvd_prime hp).mp hdiv).resolve_left (by decide)).symm
    have hlt : p < 2 ^ b := lt_of_le_of_ne hle hne
    have hab := abundance_of_small_repeated_prime hn hp hp2 hb hd hlt
    rw [perfect] at hab
    exact (Nat.lt_irrefl _ hab)
  · obtain ⟨m, hm⟩ := he
    have eq : n = 2 * m := by omega
    have mp : 0 < m := by omega
    have mo : Odd m := by
      rcases Nat.even_or_odd m with he | ho
      · obtain ⟨k, rfl⟩ := even_iff_two_dvd.mp he
        exact (h4 ⟨k, by rw [eq]; ring⟩).elim
      · exact ho
    have hsigma : 3 * nonunitaryDivisorSum m = 2 * m := by
      simpa only [eq, sum_double_odd mp mo] using perfect
    have h3double : 3 ∣ 2 * m := hsigma ▸ dvd_mul_right 3 _
    have h3 : 3 ∣ m := (Nat.prime_three.dvd_mul.mp h3double).resolve_left (by decide)
    obtain ⟨p, hp, hp2, hpp⟩ := hs
    have hc : (p ^ 2).Coprime 2 :=
      ((Nat.coprime_primes hp Nat.prime_two).mpr hp2).pow_left 2
    have hpp' : p * p ∣ m := by
      rw [eq, ← pow_two] at hpp
      simpa [pow_two] using hc.dvd_of_dvd_mul_left hpp
    exact (exactlyOneTwo m mp mo h3 ⟨p, hp, hp2, hpp'⟩ hsigma).elim

end OMA.R_mo_306760_R1_H2_R1