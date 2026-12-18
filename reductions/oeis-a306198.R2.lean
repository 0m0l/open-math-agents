import OMAStatements.S_oeis_a306198

/-!
Reduction oeis-a306198.R2, credit @i-qedaudit.

Every odd primitive-root prime must lie in a class with negative quadratic character.
The signed fundamental discriminant gives the obstruction for even representatives too.
In the remaining classes, H1 is a fixed finite sieve and H2 is a progression-independent
bound on witnesses omitted by that sieve. The cutoff and the prime bound tend to infinity
in separate limits. A cutoff is chosen before the lower bound on the prime search.

The original problem is at https://oeis.org/A306198. For the conditional density calculation
see Pieter Moree, https://arxiv.org/abs/0707.3062.
-/

namespace OMA.R_oeis_a306198_R2
open OMA.S_oeis_a306198 Filter
open scoped Topology Classical


/-- For a fixed cutoff containing 2 and the modulus factors, evaluate the finite Artin sieve
    in a primitive-root-eligible residue class. -/
def H1 : Prop :=
  ∀ (c : ℤ) (b n m : ℕ), Squarefree c → c ≠ 1 → 0 < b → 0 < n → 0 < m →
    (if c % 4 = 1 then c else 4*c) ∣ (n : ℤ) → Nat.Coprime m n →
    let a : ℤ := (b : ℤ)^2*c
    a ≠ -1 → (∀ k : ℕ, 2 ≤ k → ∀ x : ℤ, x^k ≠ a) →
    kronecker c m = -1 → ∀ Q : ℕ, 2 < Q → n < Q →
    Tendsto (fun N : ℕ => (((Finset.range (N+1)).filter fun p =>
      p.Prime ∧ p % n = m % n ∧ (a : ZMod p) ≠ 0 ∧
      ∀ q ∈ Nat.primesBelow Q, q ∣ p-1 → (a : ZMod p)^((p-1)/q) ≠ 1).card : ℝ) / N.primeCounting)
      atTop (𝓝 ((∏ p ∈ Nat.primesBelow Q, (1 - 1 / ((p : ℝ) * ((p : ℝ)-1)))) * (2 * residueWeight n m : ℝ) / modulusWeight n))

/-- Primes with an order obstruction witnessed above the cutoff have arbitrarily small
    upper relative density. This estimate does not involve a progression or any density constant. -/
def H2 : Prop :=
  ∀ a : ℤ, a ≠ -1 → (∀ k : ℕ, 2 ≤ k → ∀ x : ℤ, x^k ≠ a) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ Q : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      (((Finset.range (N+1)).filter fun p =>
      p.Prime ∧ ∃ q : ℕ, Q ≤ q ∧ q.Prime ∧ q ∣ p-1 ∧ (a : ZMod p)^((p-1)/q) = 1).card : ℝ) / N.primeCounting < ε

/-- Reciprocity for a signed discriminant congruent to one modulo four. -/
theorem odd_reciprocity (c : ℤ) (hc : c % 4 = 1) {t : ℕ} (ht : Odd t) :
    jacobiSym c t = jacobiSym (t : ℤ) c.natAbs := by
  rcases Int.natAbs_eq c with h | h
  · have hd : c.natAbs % 4 = 1 := by omega
    nth_rw 1 [h]
    exact jacobiSym.quadratic_reciprocity_one_mod_four hd ht
  · have hd : c.natAbs % 4 = 3 := by omega
    nth_rw 1 [h]
    rw [jacobiSym.neg _ ht]
    rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp ht) with h1 | h3
    · rw [ZMod.χ₄_nat_one_mod_four h1, one_mul]
      exact jacobiSym.quadratic_reciprocity_one_mod_four' (Nat.odd_iff.mpr (by omega)) h1
    · rw [ZMod.χ₄_nat_three_mod_four h3, jacobiSym.quadratic_reciprocity_three_mod_four hd h3]
      ring

theorem at_two_reciprocity (c : ℤ) (hc : c % 4 = 1) :
    atTwo c = jacobiSym 2 c.natAbs := by
  have hab : Odd c.natAbs := by
    apply Nat.odd_iff.mpr
    rcases Int.natAbs_eq c with h | h <;> omega
  rw [jacobiSym.at_two hab, ZMod.χ₈_nat_eq_if_mod_eight, atTwo]
  rcases Int.natAbs_eq c with h | h <;> split_ifs <;> omega

theorem odd_discriminant_symbol (c : ℤ) (m : ℕ) (hc : c % 4 = 1) (hm : 0 < m) :
    kronecker c m = jacobiSym (m : ℤ) c.natAbs := by
  let e := m.factorization 2
  let t := m / 2 ^ e
  have ht : Odd t := by
    apply Nat.odd_iff.mpr
    have h : ¬2 ∣ t := Nat.not_dvd_ordCompl Nat.prime_two hm.ne'
    omega
  have hm' : 2 ^ e * t = m := Nat.ordProj_mul_ordCompl_eq_self m 2
  change atTwo c ^ e * jacobiSym c t = _
  rw [at_two_reciprocity c hc, odd_reciprocity c hc ht]
  conv_rhs => rw [← hm', Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, jacobiSym.mul_left, jacobiSym.pow_left]

theorem odd_denominator_symbol (c : ℤ) {m : ℕ} (hm : Odd m) :
    kronecker c m = jacobiSym c m := by
  have h2 : ¬2 ∣ m := by have := Nat.odd_iff.mp hm; omega
  simp [kronecker, Nat.factorization_eq_zero_of_not_dvd h2]

theorem discriminant_period (c : ℤ) {m n p : ℕ} (hm : 0 < m) (hp : Odd p)
    (hd : (if c % 4 = 1 then c else 4 * c) ∣ (n : ℤ))
    (hcop : Nat.Coprime m n) (hcon : p % n = m % n) :
    kronecker c m = jacobiSym c p := by
  by_cases hc : c % 4 = 1
  · rw [if_pos hc] at hd
    have hd' : c.natAbs ∣ n := by simpa using (Int.natAbs_dvd_natAbs.mpr hd)
    have hmod : p % c.natAbs = m % c.natAbs := Nat.ModEq.of_dvd hd' hcon
    rw [odd_discriminant_symbol c m hc hm, odd_reciprocity c hc hp]
    apply jacobiSym.mod_left'
    exact_mod_cast hmod.symm
  · rw [if_neg hc] at hd
    have hd' : 4 * c.natAbs ∣ n := by simpa [Int.natAbs_mul] using (Int.natAbs_dvd_natAbs.mpr hd)
    have h2n : 2 ∣ n := dvd_trans (by omega : 2 ∣ 4 * c.natAbs) hd'
    have hmOdd : Odd m := by
      apply Nat.odd_iff.mpr
      have h2 : ¬2 ∣ m := fun h => Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) h h2n hcop
      omega
    have hmod : p % (4*c.natAbs) = m % (4*c.natAbs) := Nat.ModEq.of_dvd hd' hcon
    rw [odd_denominator_symbol c hmOdd, jacobiSym.mod_right c hmOdd, jacobiSym.mod_right c hp, hmod]

theorem nonzero_of_order {p : ℕ} (hp : p.Prime) (x : ZMod p) (hx : orderOf x = p - 1) : x ≠ 0 := by
  let : Fact p.Prime := ⟨hp⟩
  rintro rfl
  rw [orderOf_zero] at hx
  have := hp.two_le
  omega

theorem primitive_symbol (c : ℤ) (b : ℕ) {p : ℕ} (hp : p.Prime) (h2 : 2 < p)
    (hx : orderOf (((b : ℤ)^2 * c : ℤ) : ZMod p) = p - 1) : jacobiSym c p = -1 := by
  let : Fact p.Prime := ⟨hp⟩
  apply ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr
  intro hs
  have hs' : IsSquare (((b : ℤ)^2 * c : ℤ) : ZMod p) := by
    push_cast
    exact (IsSquare.sq (b : ZMod p)).mul hs
  have h := (ZMod.euler_criterion p (nonzero_of_order hp _ hx)).mp hs'
  have hd := orderOf_dvd_of_pow_eq_one h
  rw [hx] at hd
  have hl := Nat.le_of_dvd (by omega : 0 < p/2) hd
  omega

theorem prime_order_test {p : ℕ} (hp : p.Prime) {x : ZMod p} (hx : x ≠ 0) :
    orderOf x = p - 1 ↔ ∀ q : ℕ, q.Prime → q ∣ p - 1 → x ^ ((p - 1) / q) ≠ 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hn : 0 < p-1 := Nat.sub_pos_of_lt hp.one_lt
  constructor
  · intro h q hq hd he
    have hv := orderOf_dvd_of_pow_eq_one he
    rw [h] at hv
    exact (Nat.not_dvd_of_pos_of_lt (Nat.div_pos (Nat.le_of_dvd hn hd) hq.pos)
      (Nat.div_lt_self hn hq.one_lt)) hv
  · intro h
    apply orderOf_eq_of_pow_and_pow_div_prime hn (ZMod.pow_card_sub_one_eq_one hx)
    exact h

theorem forbidden_odd_prime (c : ℤ) (b : ℕ) {n m p : ℕ}
    (hm : 0 < m) (hd : (if c % 4 = 1 then c else 4 * c) ∣ (n : ℤ))
    (hcop : Nat.Coprime m n) (hp : p.Prime) (h2 : 2 < p) (hcon : p % n = m % n)
    (hx : orderOf (((b : ℤ)^2 * c : ℤ) : ZMod p) = p - 1) : kronecker c m = -1 :=
  (discriminant_period c hm (hp.eq_two_or_odd'.resolve_left (by omega)) hd hcop hcon).trans
    (primitive_symbol c b hp h2 hx)

/-- At every cutoff the possible contribution in a forbidden class is exactly the prime two. -/
theorem forbidden_count (c : ℤ) (b n m N : ℕ)
    (hm : 0 < m) (hd : (if c % 4 = 1 then c else 4 * c) ∣ (n : ℤ))
    (hcop : Nat.Coprime m n) (hχ : kronecker c m ≠ -1) :
    primeCount ((b : ℤ)^2*c) n m N =
      if 2 ≤ N ∧ 2 % n = m % n ∧ ((((b : ℤ)^2*c : ℤ) : ZMod 2) = 1) then 1 else 0 := by
  classical
  let a : ℤ := (b : ℤ)^2*c
  let F := (Finset.range (N+1)).filter fun p =>
    p.Prime ∧ p % n = m % n ∧ orderOf (a : ZMod p) = p-1
  change F.card = _
  have onlyTwo : ∀ p ∈ F, p = 2 := by
    intro p hp
    obtain ⟨_, hP, hcon, horder⟩ := Finset.mem_filter.mp hp
    by_contra h
    exact hχ (forbidden_odd_prime c b hm hd hcop hP (by have := hP.two_le; omega) hcon horder)
  by_cases h : 2 ≤ N ∧ 2 % n = m % n ∧ ((a : ZMod 2) = 1)
  · rw [if_pos h]
    have h2 : 2 ∈ F := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_range.mpr (by omega), Nat.prime_two, h.2.1, by rw [h.2.2]; simp⟩
    have heq : F = {2} := Finset.ext fun p => by
      simp only [Finset.mem_singleton]
      exact ⟨onlyTwo p, fun h => h ▸ h2⟩
    simp [heq]
  · rw [if_neg h]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain rfl := onlyTwo p hp
    obtain ⟨hl, _, hm', ho⟩ := Finset.mem_filter.mp hp
    exact h ⟨by have := Finset.mem_range.mp hl; omega, hm', orderOf_eq_one_iff.mp ho⟩

theorem forbidden_density (c : ℤ) (b n m : ℕ)
    (hm : 0 < m) (hd : (if c % 4 = 1 then c else 4 * c) ∣ (n : ℤ))
    (hcop : Nat.Coprime m n) (hχ : kronecker c m ≠ -1) :
    Tendsto (fun N : ℕ => (primeCount ((b : ℤ)^2*c) n m N : ℝ) / N.primeCounting)
      atTop (𝓝 0) := by
  have hp : Tendsto (fun N : ℕ => (N.primeCounting : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting
  apply squeeze_zero' (.of_forall (fun _ => by positivity)) (.of_forall ?_)
    ((tendsto_inv_atTop_zero.comp hp).congr (fun _ => (one_div _).symm))
  intro N
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [forbidden_count c b n m N hm hd hcop hχ]
  split <;> norm_num

/-- Finite sieving retains every primitive root. Each excess prime has a witness beyond the cutoff. -/
theorem sieve_comparison (a : ℤ) (n m Q N : ℕ) :
    let small := ((Finset.range (N+1)).filter fun p =>
      p.Prime ∧ p % n = m % n ∧ (a : ZMod p) ≠ 0 ∧
      ∀ q ∈ Nat.primesBelow Q, q ∣ p-1 → (a : ZMod p)^((p-1)/q) ≠ 1)
    let tail := ((Finset.range (N+1)).filter fun p =>
      p.Prime ∧ ∃ q : ℕ, Q ≤ q ∧ q.Prime ∧ q ∣ p-1 ∧ (a : ZMod p)^((p-1)/q) = 1)
    primeCount a n m N ≤ small.card ∧ small.card ≤ primeCount a n m N + tail.card := by
  classical
  let full := (Finset.range (N+1)).filter fun p =>
    p.Prime ∧ p % n = m % n ∧ orderOf (a : ZMod p) = p-1
  let small := ((Finset.range (N+1)).filter fun p =>
      p.Prime ∧ p % n = m % n ∧ (a : ZMod p) ≠ 0 ∧
      ∀ q ∈ Nat.primesBelow Q, q ∣ p-1 → (a : ZMod p)^((p-1)/q) ≠ 1)
  let tail := ((Finset.range (N+1)).filter fun p =>
      p.Prime ∧ ∃ q : ℕ, Q ≤ q ∧ q.Prime ∧ q ∣ p-1 ∧ (a : ZMod p)^((p-1)/q) = 1)
  change full.card ≤ small.card ∧ small.card ≤ full.card + tail.card
  constructor
  · apply Finset.card_le_card
    intro p h
    obtain ⟨hr, hp, hcon, ho⟩ := Finset.mem_filter.mp h
    have hne := nonzero_of_order hp _ ho
    refine Finset.mem_filter.mpr ⟨hr, hp, hcon, hne, ?_⟩
    intro q hq hd
    exact (prime_order_test hp hne).mp ho q (Nat.prime_of_mem_primesBelow hq) hd
  · refine (Finset.card_le_card (t := full ∪ tail) ?_).trans (Finset.card_union_le full tail)
    intro p h
    obtain ⟨hr, hp, hcon, hne, hsmall⟩ := Finset.mem_filter.mp h
    apply Finset.mem_union.mpr
    by_cases ho : orderOf (a : ZMod p) = p-1
    · exact Or.inl (Finset.mem_filter.mpr ⟨hr, hp, hcon, ho⟩)
    · rw [prime_order_test hp hne] at ho
      push Not at ho
      obtain ⟨q, hq, hd, hpow⟩ := ho
      have hQ : Q ≤ q := by
        by_contra! hn
        exact hsmall q (Nat.mem_primesBelow.mpr ⟨hn, hq⟩) hd hpow
      exact Or.inr (Finset.mem_filter.mpr ⟨hr, hp, q, hQ, hq, hd, hpow⟩)

theorem artin_factor_bounds (p : ℕ) (hp : p.Prime) :
    0 ≤ (1 - 1 / ((p : ℝ)*((p : ℝ)-1))) ∧ (1 - 1 / ((p : ℝ)*((p : ℝ)-1))) ≤ 1 := by
  have h : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hden : 1 ≤ (p : ℝ) * ((p : ℝ)-1) := by nlinarith
  constructor
  · exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr hden)
  · have hpos : 0 ≤ (p : ℝ) * ((p : ℝ)-1) := by linarith
    linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 1) hpos]

/-- The increasing prime cutoffs converge to the unconditional Euler product in the statement. -/
theorem finite_artin_limit :
    Tendsto (fun Q : ℕ => ∏ p ∈ Nat.primesBelow Q, (1 - 1 / ((p : ℝ) * ((p : ℝ) - 1))))
      atTop (𝓝 artinConstant) := by
  let f : ℕ → ℝ := fun p => 1 - 1 / ((p : ℝ) * ((p : ℝ) - 1))
  have hb (p : ℕ) (hp : p.Prime) : 0 ≤ f p ∧ f p ≤ 1 := artin_factor_bounds p hp
  let g : {p : ℕ // p.Prime} → ℝ := fun p => f p.1
  have hanti : Antitone (fun s : Finset {p : ℕ // p.Prime} => ∏ p ∈ s, g p) := by
    intro s t h
    exact Finset.prod_le_prod_of_subset_of_le_one h (fun p _ => (hb p.1 p.2).1)
      (fun p _ _ => (hb p.1 p.2).2)
  have hbound : BddBelow (Set.range fun s : Finset {p : ℕ // p.Prime} => ∏ p ∈ s, g p) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact Finset.prod_nonneg fun p _ => (hb p.1 p.2).1
  have hmul : Multipliable g := ⟨_, tendsto_atTop_ciInf hanti hbound⟩
  have hall : HasProd (Set.mulIndicator {p : ℕ | p.Prime} f) artinConstant :=
    hasProd_subtype_iff_mulIndicator.mp hmul.hasProd
  have heq (Q : ℕ) : (∏ i ∈ Finset.range Q, Set.mulIndicator {p : ℕ | p.Prime} f i) =
      ∏ p ∈ Nat.primesBelow Q, f p :=
    Finset.prod_mulIndicator_eq_prod_filter (Finset.range Q) (fun _ => f) (fun _ => {p | Nat.Prime p}) id
  simpa only [heq, f] using hall.tendsto_prod_nat

/-- A uniform numerical error bound for replacing the infinite Artin product by primes below Q. -/
theorem artin_truncation (Q : ℕ) (hQ : 2 ≤ Q) :
    (∏ p ∈ Nat.primesBelow Q, (1 - 1 / ((p : ℝ) * ((p : ℝ)-1)))) - 1 / ((Q : ℝ)-1) ≤ artinConstant ∧
    artinConstant ≤ (∏ p ∈ Nat.primesBelow Q, (1 - 1 / ((p : ℝ) * ((p : ℝ)-1)))) := by
  let f (p : ℕ) : ℝ := 1 - 1/((p : ℝ)*((p : ℝ)-1))
  let P (j : ℕ) : ℝ := ∏ p ∈ Nat.primesBelow j, f p
  have lim : Tendsto P atTop (𝓝 artinConstant) := finite_artin_limit
  have unit (p : ℕ) (hp : p.Prime) : 0 ≤ f p ∧ f p ≤ 1 := artin_factor_bounds p hp
  have mono : Antitone P := by
    intro i j hij
    exact Finset.prod_le_prod_of_subset_of_le_one (Nat.primesBelow_mono hij)
      (fun p hp => (unit p (Nat.prime_of_mem_primesBelow hp)).1)
      (fun p hp _ => (unit p (Nat.prime_of_mem_primesBelow hp)).2)
  have step (j : ℕ) (hj : 2 ≤ j) :
      P j - 1/((j : ℝ)-1) ≤ P (j+1) - 1/(((j+1 : ℕ):ℝ)-1) := by
    have j2 : (2 : ℝ) ≤ j := by exact_mod_cast hj
    have denom : 0 < (j : ℝ)*((j : ℝ)-1) := by nlinarith
    have tel : (1:ℝ)/((j : ℝ)-1) - 1/(j : ℝ) = 1/((j : ℝ)*((j : ℝ)-1)) := by
      field_simp [show (j : ℝ) ≠ 0 by linarith, show (j : ℝ)-1 ≠ 0 by linarith]
      ring
    have bound : P j ≤ 1 := Finset.prod_le_one
      (fun p hp => (unit p (Nat.prime_of_mem_primesBelow hp)).1)
      (fun p hp => (unit p (Nat.prime_of_mem_primesBelow hp)).2)
    have drop : P j - 1/((j : ℝ)*((j : ℝ)-1)) ≤ P (j+1) := by
      by_cases prime : j.Prime
      · have nextProduct : P (j+1) = f j * P j := by
          simp [P, Nat.primesBelow_succ, prime, Finset.prod_insert, Nat.mem_primesBelow]
        rw [nextProduct]
        dsimp [f]
        nlinarith only [mul_le_mul_of_nonneg_left bound (le_of_lt (one_div_pos.mpr denom))]
      · have nextProduct : P (j+1) = P j := by simp [P, Nat.primesBelow_succ, prime]
        rw [nextProduct]
        exact sub_le_self _ (le_of_lt (one_div_pos.mpr denom))
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    linarith only [tel, drop]
  change P Q - 1/((Q:ℝ)-1) ≤ artinConstant ∧ artinConstant ≤ P Q
  constructor
  · apply ge_of_tendsto lim
    filter_upwards [Filter.eventually_ge_atTop Q] with j hj
    have inc : P Q - 1/((Q:ℝ)-1) ≤ P j - 1/((j:ℝ)-1) := by
      induction j, hj using Nat.le_induction with
      | base => exact le_rfl
      | succ k hk ih => exact ih.trans (step k (hQ.trans hk))
    have h : (2:ℝ) ≤ j := by exact_mod_cast hQ.trans hj
    exact inc.trans (sub_le_self _ (div_nonneg (by norm_num) (by linarith)))
  · apply le_of_tendsto lim
    filter_upwards [Filter.eventually_ge_atTop Q] with j hj
    exact mono hj

theorem artin_bounds : (1 : ℝ)/4 < artinConstant ∧ artinConstant < 2/5 := by
  have h := artin_truncation 10 (by decide)
  have cutoff : Nat.primesBelow 10 = {2,3,5,7} := by decide
  rw [cutoff] at h
  norm_num at h
  constructor <;> linarith

/-- The exceptional prime really occurs in an admissible modulus and a forbidden class. -/
theorem class_two_mod_seventeen (N : ℕ) (hN : 2 ≤ N) : primeCount 17 17 2 N = 1 := by
  have hχ : kronecker 17 2 ≠ -1 := by
    norm_num [kronecker, atTwo, Nat.Prime.factorization_self Nat.prime_two]
  have h := forbidden_count 17 1 17 2 N (by decide) (by norm_num) (by decide) hχ
  have odd : (17 : ZMod 2) = 1 := by decide
  simpa [hN, odd] using h

theorem residue_weight_pos (n m : ℕ) : 0 < residueWeight n m := by
  apply Finset.prod_pos
  intro p hp
  have h := (Nat.prime_of_mem_primeFactors hp).two_le
  split <;> omega

theorem modulus_weight_pos {n : ℕ} (hn : 0 < n) : 0 < modulusWeight n := by
  by_cases h1 : n = 1
  · subst n
    norm_num [modulusWeight, residueWeight]
  · have hmem : 1 ∈ (Finset.range n).filter (Nat.Coprime n) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.coprime_one_right n⟩
    exact (residue_weight_pos n 1).trans_le (Finset.single_le_sum (f := residueWeight n)
      (fun _ _ => Nat.zero_le _) hmem)

theorem predicted_density_pos {n : ℕ} (hn : 0 < n) (m : ℕ) :
    0 < artinConstant * (2 * residueWeight n m : ℝ) / modulusWeight n := by
  have ha : 0 < artinConstant := lt_trans (by norm_num) artin_bounds.1
  have hr : 0 < (residueWeight n m : ℝ) := by exact_mod_cast residue_weight_pos n m
  have hw : 0 < (modulusWeight n : ℝ) := by exact_mod_cast modulus_weight_pos hn
  positivity

theorem unbounded_of_positive_case (a : ℤ) {n : ℕ} (hn : 0 < n) (m : ℕ)
    (h : Tendsto (fun N : ℕ => (primeCount a n m N : ℝ)/N.primeCounting) atTop
      (𝓝 (artinConstant * (2 * residueWeight n m : ℝ) / modulusWeight n))) :
    Tendsto (fun N : ℕ => (primeCount a n m N : ℝ)) atTop atTop := by
  have growth : Tendsto (fun N : ℕ => (N.primeCounting : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting
  apply (Filter.Tendsto.pos_mul_atTop (predicted_density_pos hn m) h growth).congr'
  filter_upwards [growth.eventually_gt_atTop 0] with N hN
  exact div_mul_cancel₀ _ hN.ne'

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a306198.main := by
  intro fixedCutoff largeFactors c b n m hs hc hb hn hm hd hcop
  dsimp only
  intro ha hpowers
  by_cases hχ : kronecker c m = -1
  · rw [if_pos hχ]
    let a : ℤ := (b : ℤ)^2*c
    let U (N : ℕ) : ℝ := (primeCount a n m N : ℝ)/N.primeCounting
    let V (Q N : ℕ) : ℝ := (((Finset.range (N+1)).filter fun p =>
      p.Prime ∧ p % n = m % n ∧ (a : ZMod p) ≠ 0 ∧
      ∀ q ∈ Nat.primesBelow Q, q ∣ p-1 → (a : ZMod p)^((p-1)/q) ≠ 1).card : ℝ)/N.primeCounting
    let W (Q N : ℕ) : ℝ := (((Finset.range (N+1)).filter fun p =>
      p.Prime ∧ ∃ q : ℕ, Q ≤ q ∧ q.Prime ∧ q ∣ p-1 ∧ (a : ZMod p)^((p-1)/q) = 1).card : ℝ)/N.primeCounting
    let D (Q : ℕ) : ℝ := (∏ p ∈ Nat.primesBelow Q, (1 - 1 / ((p : ℝ) * ((p : ℝ)-1)))) * (2 * residueWeight n m : ℝ) / modulusWeight n
    let d : ℝ := artinConstant * (2 * residueWeight n m : ℝ) / modulusWeight n
    have hD : Tendsto D atTop (𝓝 d) :=
      (finite_artin_limit.mul_const (2 * residueWeight n m : ℝ)).div_const _
    change Tendsto U atTop (𝓝 d)
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have e : 0 < ε/3 := by linarith
    have cutoff := (Metric.tendsto_nhds.mp hD) (ε/3) e
    have tail := largeFactors a ha hpowers (ε/3) e
    obtain ⟨Q, hD', hTail, h2, hQ⟩ := (cutoff.and (tail.and
      ((Filter.eventually_gt_atTop 2).and (Filter.eventually_gt_atTop n)))).exists
    have hV : Tendsto (V Q) atTop (𝓝 (D Q)) :=
      fixedCutoff c b n m hs hc hb hn hm hd hcop ha hpowers hχ Q h2 hQ
    filter_upwards [Metric.tendsto_nhds.mp hV (ε/3) e, hTail] with N hV' hW
    have hcmp := sieve_comparison a n m Q N
    have hden : 0 ≤ (N.primeCounting : ℝ) := Nat.cast_nonneg _
    have hlo : U N ≤ V Q N := div_le_div_of_nonneg_right (by exact_mod_cast hcmp.1) hden
    have hup : V Q N ≤ U N + W Q N := by
      dsimp only [V, U, W]
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ hden
      exact_mod_cast hcmp.2
    change W Q N < ε/3 at hW
    rw [Real.dist_eq, abs_lt] at hV' hD' ⊢
    constructor <;> linarith
  · rw [if_neg hχ]
    exact forbidden_density c b n m hm hd hcop hχ


end OMA.R_oeis_a306198_R2

