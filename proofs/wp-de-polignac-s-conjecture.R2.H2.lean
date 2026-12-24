-- Credit: @GusEllerm
import OMAReductions.R_wp_de_polignac_s_conjecture_R2
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Three-dimensional Selberg upper sieve for shifted triples (`wp-de-polignac-s-conjecture.R2.H2`)

For a fixed even `d > 0`, put `P = max d 3` and `Q = P!`. On each dyadic block `[2^j, 2^(j+1))`
with `j` sufficiently large, we apply Selberg's upper bound sieve to the polynomial
`p (p + i) (p + d)` over the squarefree moduli `D` in `[1, R]` (`R = 2^(j/10) - 1`) whose prime
factors all exceed `P`.

1. **Exact local density**: for every prime `q > P ≥ max d 3` and `0 < i < d`, the residues
   `0, -i, -d` are pairwise distinct modulo `q`, so `q ∣ p(p+i)(p+d)` has exactly `3` solutions in
   `ZMod q`. By the Chinese remainder theorem, every admissible squarefree `m` has `ω(m) = 3^|m.primeFactors|`
   solutions modulo `m`, giving density `h(m) = ω(m)/m` with error at most `ω(m) ≤ m` on any interval.
2. **Selberg weights and diagonalization**: with `g(m) = ∏_{q ∣ m} 3/(q - 3)`, `G = ∑_{m ∈ D} g(m)`,
   and `λ_m = μ(m) (g(m)/h(m)) G⁻¹ ∑_{r ∈ D, mr ≤ R, (m,r)=1} g(r)`, we obtain `λ_1 = 1`,
   `|λ_m| ≤ 1`, and `∑_{d₁,d₂ ∈ D} λ_{d₁} λ_{d₂} h(lcm d₁ d₂) = 1 / G`, yielding
   `#T ≤ 2^j / G + R^4`.
3. **Elementary lower bound on `G`**: for every prime `q ≥ 4`,
   `(q / (q - 1))^3 - 1 = (3q^2 - 3q + 1)/(q - 1)^3 ≤ 3/(q - 3) = g(q)`.
   Grouping triples `(a, b, c)` of `P`-rough integers in `[1, M]` (`M = 2^(j/30) - 1`, `M^3 ≤ R`)
   by their radical `s = rad(a b c) ∈ D` gives `G ≥ (∑_{a ∈ A} 1/a)^3`. Using the arithmetic
   progression `Q * k + 1 ∈ A` and a dyadic harmonic lower bound gives `G ≥ c_d (j + 1)^3`,
   completing the proof without any analytic number theory.
-/

open Finset

namespace WPDePolignacR2H2

/-- Admissible moduli: positive, squarefree, all prime factors strictly larger than `P`. -/
def Admissible (P m : ℕ) : Prop :=
  0 < m ∧ Squarefree m ∧ ∀ q : ℕ, q.Prime → q ∣ m → P < q

instance (P m : ℕ) : Decidable (Admissible P m) :=
  decidable_of_iff (0 < m ∧ Squarefree m ∧ ∀ q ∈ m.primeFactors, P < q) (by
    constructor
    · rintro ⟨hm, hsq, hq⟩
      refine ⟨hm, hsq, fun q hqp hqd => hq q (Nat.mem_primeFactors.mpr ⟨hqp, hqd, hm.ne'⟩)⟩
    · rintro ⟨hm, hsq, hq⟩
      exact ⟨hm, hsq, fun q hqm => hq q (Nat.prime_of_mem_primeFactors hqm) (Nat.dvd_of_mem_primeFactors hqm)⟩)

lemma admissible_one (P : ℕ) : Admissible P 1 :=
  ⟨by omega, squarefree_one, fun q hq hqd => absurd (Nat.dvd_one.mp hqd) hq.ne_one⟩

lemma admissible_of_dvd {P a b : ℕ} (hb : Admissible P b) (hab : a ∣ b) : Admissible P a :=
  ⟨Nat.pos_of_dvd_of_pos hab hb.1, hb.2.1.squarefree_of_dvd hab,
    fun q hq hqa => hb.2.2 q hq (hqa.trans hab)⟩

lemma squarefree_iff_fact_le_one {n : ℕ} (hn : n ≠ 0) :
    Squarefree n ↔ ∀ p : ℕ, n.factorization p ≤ 1 := by
  constructor
  · intro hsq p
    by_cases hp : p.Prime
    · by_contra hgt
      push Not at hgt
      have h2 : 2 ≤ n.factorization p := hgt
      have hdvd : p ^ 2 ∣ n := (hp.pow_dvd_iff_le_factorization hn).mpr h2
      have hunit : IsUnit p := hsq p (by simpa [sq] using hdvd)
      exact hp.ne_one (Nat.isUnit_iff.mp hunit)
    · rw [Nat.factorization_eq_zero_of_not_prime n hp]
      omega
  · intro hle
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hpp
    have h2 : 2 ≤ n.factorization p :=
      (hp.pow_dvd_iff_le_factorization hn).mp (by simpa [sq] using hpp)
    have := hle p
    omega

lemma squarefree_lcm {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    Squarefree (Nat.lcm a b) := by
  have ha0 : a ≠ 0 := ha.ne_zero
  have hb0 : b ≠ 0 := hb.ne_zero
  have hne : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha0 hb0
  rw [squarefree_iff_fact_le_one hne]
  intro p
  rw [Nat.factorization_lcm ha0 hb0]
  simp only [Finsupp.sup_apply]
  exact max_le ((squarefree_iff_fact_le_one ha0).mp ha p)
    ((squarefree_iff_fact_le_one hb0).mp hb p)

lemma admissible_lcm {P a b : ℕ} (ha : Admissible P a) (hb : Admissible P b) :
    Admissible P (Nat.lcm a b) := by
  refine ⟨Nat.pos_of_ne_zero (Nat.lcm_ne_zero ha.1.ne' hb.1.ne'),
    squarefree_lcm ha.2.1 hb.2.1, fun q hq hqd => ?_⟩
  have hmul : q ∣ a * b := hqd.trans (Nat.lcm_dvd_mul a b)
  rcases hq.dvd_mul.mp hmul with hqa | hqb
  · exact ha.2.2 q hq hqa
  · exact hb.2.2 q hq hqb

lemma admissible_mul {P a b : ℕ} (ha : Admissible P a) (hb : Admissible P b)
    (hcop : a.Coprime b) : Admissible P (a * b) := by
  refine ⟨Nat.mul_pos ha.1 hb.1, (Nat.squarefree_mul hcop).mpr ⟨ha.2.1, hb.2.1⟩, fun q hq hqd => ?_⟩
  rcases hq.dvd_mul.mp hqd with hqa | hqb
  · exact ha.2.2 q hq hqa
  · exact hb.2.2 q hq hqb

lemma prod_primeFactors_of_sqf {n : ℕ} (hn : Squarefree n) :
    ∏ q ∈ n.primeFactors, q = n := by
  have hn0 : n ≠ 0 := hn.ne_zero
  have hfact := Nat.prod_factorization_pow_eq_self hn0
  rw [Finsupp.prod, Nat.support_factorization] at hfact
  conv_rhs => rw [← hfact]
  refine Finset.prod_congr rfl fun q hq => ?_
  have hle : n.factorization q ≤ 1 := (squarefree_iff_fact_le_one hn0).mp hn q
  have hpos : 0 < n.factorization q := by
    have hmem : q ∈ n.factorization.support := by rwa [Nat.support_factorization]
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
  have heq : n.factorization q = 1 := by omega
  simp [heq]

lemma primeFactors_prod_primes {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) :
    (∏ q ∈ S, q).primeFactors = S := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hp : p.Prime := hS p (mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    have hprod_ne : ∏ q ∈ s, q ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun q hq => (hs q hq).ne_zero
    rw [Finset.prod_insert hps, Nat.primeFactors_mul hp.ne_zero hprod_ne,
      hp.primeFactors, ih hs]
    ext q
    simp

/-- Universal divisor-sum identity on squarefree integers. -/
lemma sum_divisors_prod_primeFactors {n : ℕ} (hn : Squarefree n) (F : ℕ → ℝ) :
    ∑ r ∈ n.divisors, (∏ q ∈ r.primeFactors, F q) = ∏ q ∈ n.primeFactors, (1 + F q) := by
  classical
  rw [Finset.prod_one_add]
  symm
  refine Finset.sum_bij (fun S _ => ∏ q ∈ S, q) ?_ ?_ ?_ ?_
  · intro S hS
    have hsub : S ⊆ n.primeFactors := mem_powerset.mp hS
    refine Nat.mem_divisors.mpr ⟨?_, hn.ne_zero⟩
    rw [← prod_primeFactors_of_sqf hn]
    exact Finset.prod_dvd_prod_of_subset S n.primeFactors id hsub
  · intro S₁ hS₁ S₂ hS₂ heq
    have h1 : ∀ q ∈ S₁, q.Prime := fun q hq =>
      Nat.prime_of_mem_primeFactors (mem_powerset.mp hS₁ hq)
    have h2 : ∀ q ∈ S₂, q.Prime := fun q hq =>
      Nat.prime_of_mem_primeFactors (mem_powerset.mp hS₂ hq)
    have := congrArg Nat.primeFactors heq
    rwa [primeFactors_prod_primes h1, primeFactors_prod_primes h2] at this
  · intro r hr
    obtain ⟨hrd, _⟩ := Nat.mem_divisors.mp hr
    have hrsq : Squarefree r := hn.squarefree_of_dvd hrd
    refine ⟨r.primeFactors, mem_powerset.mpr (Nat.primeFactors_mono hrd hn.ne_zero),
      prod_primeFactors_of_sqf hrsq⟩
  · intro S hS
    have h1 : ∀ q ∈ S, q.Prime := fun q hq =>
      Nat.prime_of_mem_primeFactors (mem_powerset.mp hS hq)
    rw [primeFactors_prod_primes h1]

/-- Multiplicative functions for the 3-dimensional Selberg sieve. -/
def omega3 (m : ℕ) : ℕ := 3 ^ m.primeFactors.card
noncomputable def h3 (m : ℕ) : ℝ := ∏ q ∈ m.primeFactors, ((3 : ℝ) / (q : ℝ))
noncomputable def g3 (m : ℕ) : ℝ := ∏ q ∈ m.primeFactors, ((3 : ℝ) / ((q : ℝ) - 3))
noncomputable def f3 (m : ℕ) : ℝ := ∏ q ∈ m.primeFactors, (((q : ℝ) - 3) / 3)
def mu3 (m : ℕ) : ℝ := (-1 : ℝ) ^ m.primeFactors.card

lemma omega3_one : omega3 1 = 1 := by simp [omega3]
lemma h3_one : h3 1 = 1 := by simp [h3]
lemma g3_one : g3 1 = 1 := by simp [g3]
lemma f3_one : f3 1 = 1 := by simp [f3]
lemma mu3_one : mu3 1 = 1 := by simp [mu3]

lemma omega3_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : a.Coprime b) :
    omega3 (a * b) = omega3 a * omega3 b := by
  unfold omega3
  rw [Nat.primeFactors_mul ha hb, Finset.card_union_of_disjoint hcop.disjoint_primeFactors, pow_add]

lemma h3_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : a.Coprime b) :
    h3 (a * b) = h3 a * h3 b := by
  unfold h3
  rw [Nat.primeFactors_mul ha hb, Finset.prod_union hcop.disjoint_primeFactors]

lemma g3_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : a.Coprime b) :
    g3 (a * b) = g3 a * g3 b := by
  unfold g3
  rw [Nat.primeFactors_mul ha hb, Finset.prod_union hcop.disjoint_primeFactors]

lemma mu3_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : a.Coprime b) :
    mu3 (a * b) = mu3 a * mu3 b := by
  unfold mu3
  rw [Nat.primeFactors_mul ha hb, Finset.card_union_of_disjoint hcop.disjoint_primeFactors, pow_add]

lemma h3_pos {m : ℕ} : 0 < h3 m := by
  unfold h3
  refine Finset.prod_pos fun q hq => ?_
  have hqp : 0 < (q : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).pos
  positivity

lemma g3_pos {P m : ℕ} (hP : 3 ≤ P) (hm : Admissible P m) : 0 < g3 m := by
  unfold g3
  refine Finset.prod_pos fun q hq => ?_
  have hgt : P < q := hm.2.2 q (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)
  have hq4 : (3 : ℝ) < (q : ℝ) := by exact_mod_cast (show 3 < q by omega)
  have : (0 : ℝ) < (q : ℝ) - 3 := by linarith
  positivity

lemma f3_mul_g3 {P m : ℕ} (hP : 3 ≤ P) (hm : Admissible P m) : f3 m * g3 m = 1 := by
  unfold f3 g3
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun q hq => ?_
  have hgt : P < q := hm.2.2 q (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)
  have hq3 : ((q : ℝ) - 3) ≠ 0 := by
    have : (3 : ℝ) < (q : ℝ) := by exact_mod_cast (show 3 < q by omega)
    linarith
  field_simp

lemma h3_eq_omega3_div {m : ℕ} (hm : Squarefree m) :
    h3 m = (omega3 m : ℝ) / (m : ℝ) := by
  unfold h3 omega3
  rw [Finset.prod_div_distrib, Finset.prod_const]
  have hprod : (∏ x ∈ m.primeFactors, (x : ℝ)) = (m : ℝ) := by
    rw [← Nat.cast_prod, prod_primeFactors_of_sqf hm]
  rw [hprod]
  norm_cast

lemma omega3_le_self {P m : ℕ} (hP : 3 ≤ P) (hm : Admissible P m) :
    omega3 m ≤ m := by
  unfold omega3
  conv_rhs => rw [← prod_primeFactors_of_sqf hm.2.1]
  rw [← Finset.prod_const]
  refine Finset.prod_le_prod' (f := fun _ => (3 : ℕ)) (g := id) fun q hq => ?_
  have hgt : P < q := hm.2.2 q (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)
  dsimp only [id]
  omega

lemma h3_lcm_mul_gcd {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    h3 (Nat.lcm a b) * h3 (Nat.gcd a b) = h3 a * h3 b := by
  classical
  unfold h3
  have hlcm : (Nat.lcm a b).primeFactors = a.primeFactors ∪ b.primeFactors := by
    ext q
    simp only [Nat.mem_primeFactors, mem_union, Nat.lcm_ne_zero ha hb, ne_eq, not_false_eq_true,
      and_true, ha, hb]
    constructor
    · rintro ⟨hq, hd⟩
      rcases hq.dvd_mul.mp (hd.trans (Nat.lcm_dvd_mul a b)) with h1 | h2
      · exact Or.inl ⟨hq, h1⟩
      · exact Or.inr ⟨hq, h2⟩
    · rintro (⟨hq, h1⟩ | ⟨hq, h2⟩)
      · exact ⟨hq, h1.trans (Nat.dvd_lcm_left a b)⟩
      · exact ⟨hq, h2.trans (Nat.dvd_lcm_right a b)⟩
  have hgcd : (Nat.gcd a b).primeFactors = a.primeFactors ∩ b.primeFactors := by
    ext q
    simp only [Nat.mem_primeFactors, mem_inter, Nat.gcd_ne_zero_left ha, ne_eq, not_false_eq_true,
      and_true, ha, hb, Nat.dvd_gcd_iff]
    tauto
  rw [hlcm, hgcd]
  exact Finset.prod_union_inter

lemma sum_divisors_f3 {m : ℕ} (hm : Squarefree m) :
    ∑ k ∈ m.divisors, f3 k = (h3 m)⁻¹ := by
  have h1 := sum_divisors_prod_primeFactors hm (fun q => ((q : ℝ) - 3) / 3)
  change ∑ k ∈ m.divisors, f3 k = _ at h1
  rw [h1]
  unfold h3
  rw [← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun q hq => ?_
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).ne_zero
  field_simp
  ring

lemma sum_divisors_g3 {P m : ℕ} (hP : 3 ≤ P) (hm : Admissible P m) :
    ∑ k ∈ m.divisors, g3 k = g3 m / h3 m := by
  have h1 := sum_divisors_prod_primeFactors hm.2.1 (fun q => (3 : ℝ) / ((q : ℝ) - 3))
  change ∑ k ∈ m.divisors, g3 k = _ at h1
  rw [h1]
  unfold g3 h3
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun q hq => ?_
  have hgt : P < q := hm.2.2 q (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)
  have hq3 : (q : ℝ) - 3 ≠ 0 := by
    have : (3 : ℝ) < (q : ℝ) := by exact_mod_cast (show 3 < q by omega)
    linarith
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).ne_zero
  field_simp
  ring

lemma sum_divisors_mu3 {n : ℕ} (hn : Squarefree n) :
    ∑ r ∈ n.divisors, mu3 r = if n = 1 then 1 else 0 := by
  have h1 := sum_divisors_prod_primeFactors hn (fun _ => (-1 : ℝ))
  have hmu : ∀ r, (∏ _q ∈ r.primeFactors, (-1 : ℝ)) = mu3 r := fun r => by
    simp [mu3]
  simp_rw [hmu] at h1
  rw [h1]
  by_cases hn1 : n = 1
  · subst hn1; simp
  · rw [if_neg hn1]
    have hne : n.primeFactors.Nonempty := by
      rw [Nat.nonempty_primeFactors]
      have := hn.ne_zero
      omega
    obtain ⟨q, hq⟩ := hne
    exact Finset.prod_eq_zero hq (by ring)

lemma mu3_sq (m : ℕ) : mu3 m ^ 2 = 1 := by
  unfold mu3
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

lemma abs_mu3 (m : ℕ) : |mu3 m| = 1 := by
  unfold mu3
  rw [abs_pow, abs_neg, abs_one, one_pow]

/-! ### Exact congruence counting modulo admissible squarefree moduli -/

lemma card_zmod_prime_triple {q i d : ℕ} [NeZero q] (hq : q.Prime) (hi : 0 < i) (hid : i < d) (hdq : d < q) :
    (Finset.univ.filter (fun x : ZMod q =>
      x * (x + (i : ZMod q)) * (x + (d : ZMod q)) = 0)).card = 3 := by
  have : Fact q.Prime := ⟨hq⟩
  have hset :
      Finset.univ.filter (fun x : ZMod q =>
        x * (x + (i : ZMod q)) * (x + (d : ZMod q)) = 0) =
      ({0, -(i : ZMod q), -(d : ZMod q)} : Finset (ZMod q)) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, mul_eq_zero]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h))
      · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h))
    · rintro (rfl | rfl | rfl) <;> simp
  rw [hset]
  have hi0 : (i : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hi (hid.trans hdq)
  have hd0 : (d : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (hi.trans hid) hdq
  have hdi : ((d - i : ℕ) : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hne1 : (0 : ZMod q) ≠ -(i : ZMod q) := by
    intro h; exact hi0 (neg_eq_zero.mp h.symm)
  have hne2 : (0 : ZMod q) ≠ -(d : ZMod q) := by
    intro h; exact hd0 (neg_eq_zero.mp h.symm)
  have hne3 : -(i : ZMod q) ≠ -(d : ZMod q) := by
    intro h
    apply hdi
    rw [Nat.cast_sub hid.le]
    linear_combination h
  rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]),
    Finset.card_insert_of_notMem (by simp [hne3]), Finset.card_singleton]

lemma card_zmod_triple {P i d : ℕ} (hi : 0 < i) (hid : i < d) (hdP : d ≤ P) :
    ∀ (m : ℕ) [NeZero m], Admissible P m →
    (Finset.univ.filter (fun x : ZMod m =>
      x * (x + (i : ZMod m)) * (x + (d : ZMod m)) = 0)).card = omega3 m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro _ hm
    by_cases hm1 : m = 1
    · subst hm1
      have hf : Finset.univ.filter (fun x : ZMod 1 =>
          x * (x + (i : ZMod 1)) * (x + (d : ZMod 1)) = 0) = Finset.univ := by
        ext x; simp [Subsingleton.elim x 0]
      rw [hf, Finset.card_univ, ZMod.card 1, omega3_one]
    · have hlt1 : 1 < m := by have := hm.1; omega
      let q := m.minFac
      have hq : q.Prime := Nat.minFac_prime (by omega)
      have hqd : q ∣ m := Nat.minFac_dvd m
      let m' := m / q
      have hmeq : m = q * m' := (Nat.mul_div_cancel' hqd).symm
      have hm'pos : 0 < m' := by
        have := hm.1
        rcases Nat.eq_zero_or_pos m' with h0 | hpos
        · rw [h0, mul_zero] at hmeq; omega
        · exact hpos
      have hm'lt : m' < m := Nat.div_lt_self hm.1 hq.one_lt
      have hcop : q.Coprime m' := by
        rw [hq.coprime_iff_not_dvd]
        intro hq2
        have hqsq : q * q ∣ m := by
          rw [hmeq]
          exact mul_dvd_mul_left q hq2
        exact hq.ne_one (Nat.isUnit_iff.mp (hm.2.1 q hqsq))
      have hm'adm : Admissible P m' := admissible_of_dvd hm (by rw [hmeq]; exact dvd_mul_left m' q)
      have hqP : P < q := hm.2.2 q hq hqd
      have : NeZero q := ⟨hq.ne_zero⟩
      have : NeZero m' := ⟨hm'pos.ne'⟩
      have hcrt : ZMod m ≃+* ZMod q × ZMod m' :=
        (ZMod.ringEquivCongr hmeq).trans (ZMod.chineseRemainder hcop)
      have hbij :
          (Finset.univ.filter (fun x : ZMod m =>
            x * (x + (i : ZMod m)) * (x + (d : ZMod m)) = 0)).card =
          ((Finset.univ.filter (fun x : ZMod q =>
              x * (x + (i : ZMod q)) * (x + (d : ZMod q)) = 0)) ×ˢ
           (Finset.univ.filter (fun x : ZMod m' =>
              x * (x + (i : ZMod m')) * (x + (d : ZMod m')) = 0))).card := by
        refine Finset.card_bij (fun x _ => hcrt x) ?_ ?_ ?_
        · intro x hx
          simp only [mem_filter, mem_univ, true_and] at hx
          have h0 : hcrt (x * (x + (i : ZMod m)) * (x + (d : ZMod m))) = 0 := by rw [hx, map_zero]
          simp only [map_mul, map_add, map_natCast, Prod.ext_iff, Prod.fst_mul, Prod.fst_add,
            Prod.snd_mul, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] at h0
          simp only [mem_product, mem_filter, mem_univ, true_and]
          exact h0
        · intro x₁ _ x₂ _ h
          exact hcrt.injective h
        · intro y hy
          simp only [mem_product, mem_filter, mem_univ, true_and] at hy
          refine ⟨hcrt.symm y, ?_, hcrt.apply_symm_apply y⟩
          simp only [mem_filter, mem_univ, true_and]
          apply hcrt.injective
          rw [map_zero, map_mul, map_mul, map_add, map_add, map_natCast, map_natCast,
            hcrt.apply_symm_apply]
          exact Prod.ext hy.1 hy.2
      rw [hbij, Finset.card_product, card_zmod_prime_triple hq hi hid (by omega),
        ih m' hm'lt hm'adm, hmeq, omega3_mul hq.ne_zero hm'pos.ne' hcop]
      simp [omega3, hq.primeFactors]

/-- Exact number of solutions in a block of length `m`. -/
lemma card_Ico_block_triple {P i d m a : ℕ} (hi : 0 < i) (hid : i < d) (hdP : d ≤ P)
    (hm : Admissible P m) :
    ((Finset.Ico a (a + m)).filter (fun p : ℕ => m ∣ p * (p + i) * (p + d))).card = omega3 m := by
  have : NeZero m := ⟨hm.1.ne'⟩
  rw [← card_zmod_triple hi hid hdP m hm]
  refine Finset.card_bij (fun p _ => (p : ZMod m)) ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    have hdiv : (m : ℕ) ∣ p * (p + i) * (p + d) := hp.2
    have h0 : ((p * (p + i) * (p + d) : ℕ) : ZMod m) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
    simpa [Nat.cast_mul, Nat.cast_add] using h0
  · intro p₁ hp₁ p₂ hp₂ heq
    have h1 := mem_Ico.mp (mem_filter.mp hp₁).1
    have h2 := mem_Ico.mp (mem_filter.mp hp₂).1
    have hmod : p₁ ≡ p₂ [MOD m] := (ZMod.natCast_eq_natCast_iff p₁ p₂ m).mp heq
    rcases le_total p₁ p₂ with hle | hle
    · have hdvd : m ∣ p₂ - p₁ := (Nat.modEq_iff_dvd' hle).mp hmod
      have hlt : p₂ - p₁ < m := by omega
      have hzero : p₂ - p₁ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
      omega
    · have hdvd : m ∣ p₁ - p₂ := (Nat.modEq_iff_dvd' hle).mp hmod.symm
      have hlt : p₁ - p₂ < m := by omega
      have hzero : p₁ - p₂ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
      omega
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    let r := (x.val + m - a % m) % m
    have hr : r < m := Nat.mod_lt _ hm.1
    refine ⟨a + r, ?_, ?_⟩
    · simp only [mem_filter, mem_Ico]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have hcast : ((a + r : ℕ) : ZMod m) = x := by
        have h1 : (a + r) % m = x.val := by
          have ham : a % m < m := Nat.mod_lt a hm.1
          have hxv : x.val < m := ZMod.val_lt x
          have hcong : a + r ≡ a + (x.val + m - a % m) [MOD m] :=
            Nat.ModEq.add_left a (Nat.mod_modEq _ m)
          have hcong2 : a + (x.val + m - a % m) = (a / m + 1) * m + x.val := by
            have := Nat.div_add_mod a m
            have hmul : (a / m + 1) * m = m * (a / m) + m := by ring
            omega
          rw [Nat.ModEq] at hcong
          rw [hcong, hcong2, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hxv]
        rw [← ZMod.natCast_mod, h1, ZMod.natCast_zmod_val]
      have h0 : (((a + r) * (a + r + i) * (a + r + d) : ℕ) : ZMod m) = 0 := by
        simpa [Nat.cast_mul, Nat.cast_add, hcast] using hx
      exact (ZMod.natCast_eq_zero_iff _ _).mp h0
    · have h1 : (a + r) % m = x.val := by
        have ham : a % m < m := Nat.mod_lt a hm.1
        have hxv : x.val < m := ZMod.val_lt x
        have hcong : a + r ≡ a + (x.val + m - a % m) [MOD m] :=
          Nat.ModEq.add_left a (Nat.mod_modEq _ m)
        have hcong2 : a + (x.val + m - a % m) = (a / m + 1) * m + x.val := by
          have := Nat.div_add_mod a m
          have hmul : (a / m + 1) * m = m * (a / m) + m := by ring
          omega
        rw [Nat.ModEq] at hcong
        rw [hcong, hcong2, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hxv]
      rw [← ZMod.natCast_mod, h1, ZMod.natCast_zmod_val]

/-- Interval counting error bound for `m ∣ p(p+i)(p+d)`. -/
lemma card_Ico_triple_error {P i d m a L : ℕ} (hi : 0 < i) (hid : i < d) (hdP : d ≤ P)
    (hm : Admissible P m) :
    |(((Finset.Ico a (a + L)).filter (fun p : ℕ => m ∣ p * (p + i) * (p + d))).card : ℝ) -
      (L : ℝ) * h3 m| ≤ (omega3 m : ℝ) := by
  let q := L / m
  let r := L % m
  have hL : L = q * m + r := by
    have := Nat.div_add_mod L m
    dsimp [q, r]
    rw [mul_comm] at this
    exact this.symm
  have hr : r < m := Nat.mod_lt L hm.1
  let pred : ℕ → Prop := fun p => m ∣ p * (p + i) * (p + d)
  have hblocks : ∀ t : ℕ,
      ((Finset.Ico a (a + t * m)).filter pred).card = t * omega3 m := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hsplit : Finset.Ico a (a + (t + 1) * m) =
          Finset.Ico a (a + t * m) ∪ Finset.Ico (a + t * m) (a + t * m + m) := by
        have h1 : a ≤ a + t * m := by omega
        have h2 : a + t * m ≤ a + (t + 1) * m := by nlinarith
        have h3' : a + (t + 1) * m = a + t * m + m := by ring
        rw [h3']
        exact (Finset.Ico_union_Ico_eq_Ico h1 (by omega)).symm
      have hdisj : Disjoint (Finset.Ico a (a + t * m)) (Finset.Ico (a + t * m) (a + t * m + m)) :=
        Finset.Ico_disjoint_Ico_consecutive a (a + t * m) (a + t * m + m)
      rw [hsplit, Finset.filter_union,
        Finset.card_union_of_disjoint (hdisj.mono (filter_subset _ _) (filter_subset _ _)),
        ih, card_Ico_block_triple hi hid hdP hm]
      ring
  have hlo : q * omega3 m ≤ ((Finset.Ico a (a + L)).filter pred).card := by
    rw [← hblocks q]
    refine Finset.card_le_card (Finset.filter_subset_filter _ ?_)
    exact Finset.Ico_subset_Ico_right (by omega)
  have hhi : ((Finset.Ico a (a + L)).filter pred).card ≤ (q + 1) * omega3 m := by
    rw [← hblocks (q + 1)]
    refine Finset.card_le_card (Finset.filter_subset_filter _ ?_)
    exact Finset.Ico_subset_Ico_right (by nlinarith)
  rw [h3_eq_omega3_div hm.2.1]
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm.1
  have hqlo : (q : ℝ) * (omega3 m : ℝ) ≤ (L : ℝ) * ((omega3 m : ℝ) / (m : ℝ)) := by
    rw [mul_div_assoc', le_div_iff₀ hmpos]
    have h1 : (q : ℝ) * (m : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show q * m ≤ L by omega)
    nlinarith [show (0 : ℝ) ≤ (omega3 m : ℝ) by positivity]
  have hqhi : (L : ℝ) * ((omega3 m : ℝ) / (m : ℝ)) ≤ ((q : ℝ) + 1) * (omega3 m : ℝ) := by
    rw [mul_div_assoc', div_le_iff₀ hmpos]
    have h1 : (L : ℝ) ≤ ((q : ℝ) + 1) * (m : ℝ) := by
      exact_mod_cast (show L ≤ (q + 1) * m by nlinarith)
    nlinarith [show (0 : ℝ) ≤ (omega3 m : ℝ) by positivity]
  have hloR : (q : ℝ) * (omega3 m : ℝ) ≤
      (((Finset.Ico a (a + L)).filter pred).card : ℝ) := by exact_mod_cast hlo
  have hhiR : (((Finset.Ico a (a + L)).filter pred).card : ℝ) ≤
      ((q : ℝ) + 1) * (omega3 m : ℝ) := by exact_mod_cast hhi
  rw [abs_le]
  constructor <;> linarith

/-! ### Selberg's quadratic form, weights, and `|λ_m| ≤ 1` -/

section Selberg

variable (P R : ℕ)

def Dset : Finset ℕ := (Finset.Icc 1 R).filter (Admissible P)

lemma one_mem_Dset (hR : 1 ≤ R) : 1 ∈ Dset P R := by
  simp [Dset, hR, admissible_one]

lemma mem_Dset_iff {m : ℕ} : m ∈ Dset P R ↔ 1 ≤ m ∧ m ≤ R ∧ Admissible P m := by
  simp [Dset, and_assoc]

lemma dvd_mem_Dset {a b : ℕ} (hb : b ∈ Dset P R) (hab : a ∣ b) : a ∈ Dset P R := by
  obtain ⟨_, hbR, hbadm⟩ := (mem_Dset_iff P R).mp hb
  have haadm := admissible_of_dvd hbadm hab
  exact (mem_Dset_iff P R).mpr ⟨haadm.1, (Nat.le_of_dvd hbadm.1 hab).trans hbR, haadm⟩

noncomputable def Gsum : ℝ := ∑ m ∈ Dset P R, g3 m

lemma Gsum_pos (hP : 3 ≤ P) (hR : 1 ≤ R) : 0 < Gsum P R := by
  unfold Gsum
  refine Finset.sum_pos (fun m hm => g3_pos hP ((mem_Dset_iff P R).mp hm).2.2)
    ⟨1, one_mem_Dset P R hR⟩

noncomputable def selbergLam (m : ℕ) : ℝ :=
  if m ∈ Dset P R then
    (mu3 m * g3 m / (h3 m * Gsum P R)) *
      ∑ r ∈ (Dset P R).filter (fun r => m * r ≤ R ∧ m.Coprime r), g3 r
  else 0

lemma selbergLam_one (hP : 3 ≤ P) (hR : 1 ≤ R) : selbergLam P R 1 = 1 := by
  unfold selbergLam
  rw [if_pos (one_mem_Dset P R hR), mu3_one, g3_one, h3_one, one_mul, one_mul]
  have hfilt : (Dset P R).filter (fun r => 1 * r ≤ R ∧ Nat.Coprime 1 r) = Dset P R := by
    ext r
    simp only [mem_filter, one_mul, Nat.coprime_one_left_eq_true, and_true, and_iff_left_iff_imp]
    intro hr
    exact ((mem_Dset_iff P R).mp hr).2.1
  rw [hfilt]
  change 1 / Gsum P R * Gsum P R = 1
  have hG : Gsum P R ≠ 0 := (Gsum_pos P R hP hR).ne'
  field_simp

lemma abs_selbergLam_le_one (hP : 3 ≤ P) (hR : 1 ≤ R) (m : ℕ) :
    |selbergLam P R m| ≤ 1 := by
  unfold selbergLam
  split_ifs with hm
  · have hmadm := ((mem_Dset_iff P R).mp hm).2.2
    have hGpos := Gsum_pos P R hP hR
    have hgpos := g3_pos hP hmadm
    have hhpos : 0 < h3 m := h3_pos
    have hsum_nn : 0 ≤ ∑ r ∈ (Dset P R).filter (fun r => m * r ≤ R ∧ m.Coprime r), g3 r :=
      Finset.sum_nonneg fun r hr => (g3_pos hP ((mem_Dset_iff P R).mp (mem_filter.mp hr).1).2.2).le
    rw [abs_mul, abs_div, abs_mul, abs_mu3, one_mul, abs_of_pos hgpos,
      abs_of_pos (mul_pos hhpos hGpos), abs_of_nonneg hsum_nn]
    rw [show g3 m / (h3 m * Gsum P R) * _ =
      ((g3 m / h3 m) * ∑ r ∈ (Dset P R).filter (fun r => m * r ≤ R ∧ m.Coprime r), g3 r) /
        Gsum P R by ring]
    rw [div_le_one hGpos, ← sum_divisors_g3 hP hmadm, Finset.sum_mul_sum]
    -- Injective map `(a, r) ↦ a * r` from `m.divisors ×ˢ S` into `Dset P R`
    let S := (Dset P R).filter (fun r => m * r ≤ R ∧ m.Coprime r)
    have hle : ∑ x ∈ m.divisors ×ˢ S, g3 x.1 * g3 x.2 ≤ ∑ n ∈ Dset P R, g3 n := by
      have hterm : ∀ x ∈ m.divisors ×ˢ S, g3 x.1 * g3 x.2 = g3 (x.1 * x.2) := by
        intro x hx
        obtain ⟨hx1, hx2⟩ := mem_product.mp hx
        have ha_dvd : x.1 ∣ m := (Nat.mem_divisors.mp hx1).1
        have ha_ne : x.1 ≠ 0 := (Nat.pos_of_dvd_of_pos ha_dvd hmadm.1).ne'
        have hr_adm := ((mem_Dset_iff P R).mp (mem_filter.mp hx2).1).2.2
        have hcop_mr : m.Coprime x.2 := (mem_filter.mp hx2).2.2
        have hcop : x.1.Coprime x.2 := hcop_mr.coprime_dvd_left ha_dvd
        exact (g3_mul ha_ne hr_adm.1.ne' hcop).symm
      rw [Finset.sum_congr rfl hterm]
      let f : ℕ × ℕ → ℕ := fun x => x.1 * x.2
      have hinj : Set.InjOn f ↑(m.divisors ×ˢ S) := by
        intro x hx y hy hxy
        rw [Finset.mem_coe, mem_product] at hx hy
        have hxa : x.1 ∣ m := (Nat.mem_divisors.mp hx.1).1
        have hya : y.1 ∣ m := (Nat.mem_divisors.mp hy.1).1
        have hxpos : 0 < x.1 := Nat.pos_of_dvd_of_pos hxa hmadm.1
        have hypos : 0 < y.1 := Nat.pos_of_dvd_of_pos hya hmadm.1
        have hxcop : m.Coprime x.2 := (mem_filter.mp hx.2).2.2
        have hycop : m.Coprime y.2 := (mem_filter.mp hy.2).2.2
        change x.1 * x.2 = y.1 * y.2 at hxy
        have h1 : x.1 ∣ y.1 := by
          have : x.1 ∣ y.1 * y.2 := by rw [← hxy]; exact dvd_mul_right x.1 x.2
          exact (hycop.coprime_dvd_left hxa).dvd_of_dvd_mul_right this
        have h2 : y.1 ∣ x.1 := by
          have : y.1 ∣ x.1 * x.2 := by rw [hxy]; exact dvd_mul_right y.1 y.2
          exact (hxcop.coprime_dvd_left hya).dvd_of_dvd_mul_right this
        have ha_eq : x.1 = y.1 := Nat.dvd_antisymm h1 h2
        have hr_eq : x.2 = y.2 := by
          rw [ha_eq] at hxy
          exact Nat.eq_of_mul_eq_mul_left hypos hxy
        exact Prod.ext ha_eq hr_eq
      rw [← Finset.sum_image (f := g3) (g := f) hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun n hn _ =>
        (g3_pos hP ((mem_Dset_iff P R).mp hn).2.2).le)
      intro n hn
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hn
      obtain ⟨hx1, hx2⟩ := mem_product.mp hx
      have ha_dvd : x.1 ∣ m := (Nat.mem_divisors.mp hx1).1
      have ha_adm : Admissible P x.1 := admissible_of_dvd hmadm ha_dvd
      have hr_mem := (mem_filter.mp hx2).1
      have hmr_le : m * x.2 ≤ R := (mem_filter.mp hx2).2.1
      have hcop_mr : m.Coprime x.2 := (mem_filter.mp hx2).2.2
      have hr_adm := ((mem_Dset_iff P R).mp hr_mem).2.2
      have hcop : x.1.Coprime x.2 := hcop_mr.coprime_dvd_left ha_dvd
      have hle_m : x.1 ≤ m := Nat.le_of_dvd hmadm.1 ha_dvd
      exact (mem_Dset_iff P R).mpr ⟨Nat.mul_pos ha_adm.1 hr_adm.1,
        (Nat.mul_le_mul_right x.2 hle_m).trans hmr_le,
        admissible_mul ha_adm hr_adm hcop⟩
    rw [← Finset.sum_product']
    exact hle
  · simp

/-- Rewriting `λ_m * h(m)` as a sum of `g(n)` over multiples `n ∈ Dset P R` of `m`. -/
lemma selbergLam_mul_h3 {m : ℕ} (hP : 3 ≤ P) (hR : 1 ≤ R) (hm : m ∈ Dset P R) :
    selbergLam P R m * h3 m =
      (mu3 m / Gsum P R) * ∑ n ∈ (Dset P R).filter (fun n => m ∣ n), g3 n := by
  unfold selbergLam
  rw [if_pos hm]
  have hmadm := ((mem_Dset_iff P R).mp hm).2.2
  have hh0 : h3 m ≠ 0 := h3_pos.ne'
  have hG0 : Gsum P R ≠ 0 := (Gsum_pos P R hP hR).ne'
  have hsum_eq :
      g3 m * ∑ r ∈ (Dset P R).filter (fun r => m * r ≤ R ∧ m.Coprime r), g3 r =
      ∑ n ∈ (Dset P R).filter (fun n => m ∣ n), g3 n := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun r _ => m * r) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [mem_filter] at hr ⊢
      have hradm := ((mem_Dset_iff P R).mp hr.1).2.2
      refine ⟨(mem_Dset_iff P R).mpr ⟨Nat.mul_pos hmadm.1 hradm.1, hr.2.1,
        admissible_mul hmadm hradm hr.2.2⟩, dvd_mul_right m r⟩
    · intro r₁ _ r₂ _ h
      exact Nat.eq_of_mul_eq_mul_left hmadm.1 h
    · intro n hn
      simp only [mem_filter] at hn
      have hnadm := ((mem_Dset_iff P R).mp hn.1).2.2
      have hnr := ((mem_Dset_iff P R).mp hn.1).2.1
      refine ⟨n / m, ?_, Nat.mul_div_cancel' hn.2⟩
      simp only [mem_filter]
      have hdvd_r : n / m ∣ n := Nat.div_dvd_of_dvd hn.2
      have hcop : m.Coprime (n / m) := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        have hlt : 1 < Nat.gcd m (n / m) := by
          have hgpos : 0 < Nat.gcd m (n / m) := Nat.gcd_pos_of_pos_left _ hmadm.1
          omega
        let q := (Nat.gcd m (n / m)).minFac
        have hq : q.Prime := Nat.minFac_prime (by omega)
        have hqg : q ∣ Nat.gcd m (n / m) := Nat.minFac_dvd _
        have hqm : q ∣ m := hqg.trans (Nat.gcd_dvd_left _ _)
        have hqr : q ∣ n / m := hqg.trans (Nat.gcd_dvd_right _ _)
        have hqsq : q * q ∣ n := by
          rw [← Nat.mul_div_cancel' hn.2]
          exact mul_dvd_mul hqm hqr
        exact hq.ne_one (Nat.isUnit_iff.mp (hnadm.2.1 q hqsq))
      exact ⟨dvd_mem_Dset P R hn.1 hdvd_r, by rwa [Nat.mul_div_cancel' hn.2], hcop⟩
    · intro r hr
      simp only [mem_filter] at hr
      have hradm := ((mem_Dset_iff P R).mp hr.1).2.2
      exact (g3_mul hmadm.1.ne' hradm.1.ne' hr.2.2).symm
  calc
    (mu3 m * g3 m / (h3 m * Gsum P R)) *
        (∑ r ∈ (Dset P R).filter (fun r => m * r ≤ R ∧ m.Coprime r), g3 r) * h3 m
        = (mu3 m / Gsum P R) *
            (g3 m * ∑ r ∈ (Dset P R).filter (fun r => m * r ≤ R ∧ m.Coprime r), g3 r) := by
          field_simp
    _ = (mu3 m / Gsum P R) * ∑ n ∈ (Dset P R).filter (fun n => m ∣ n), g3 n := by
          rw [hsum_eq]

/-- Möbius inversion identity for the transformed Selberg variables `y_k`. -/
lemma selberg_y_eq {k : ℕ} (hP : 3 ≤ P) (hR : 1 ≤ R) (hk : k ∈ Dset P R) :
    ∑ m ∈ (Dset P R).filter (fun m => k ∣ m), selbergLam P R m * h3 m =
      mu3 k * g3 k / Gsum P R := by
  have hrew : ∀ m ∈ (Dset P R).filter (fun m => k ∣ m),
      selbergLam P R m * h3 m =
        (mu3 m / Gsum P R) * ∑ n ∈ (Dset P R).filter (fun n => m ∣ n), g3 n :=
    fun m hm => selbergLam_mul_h3 P R hP hR (mem_filter.mp hm).1
  rw [Finset.sum_congr rfl hrew]
  -- Swap the order of summation over `m` and `n`
  have hswap :
      ∑ m ∈ (Dset P R).filter (fun m => k ∣ m),
        (mu3 m / Gsum P R) * ∑ n ∈ (Dset P R).filter (fun n => m ∣ n), g3 n =
      (1 / Gsum P R) * ∑ n ∈ (Dset P R).filter (fun n => k ∣ n),
        g3 n * ∑ m ∈ (Dset P R).filter (fun m => k ∣ m ∧ m ∣ n), mu3 m := by
    rw [Finset.mul_sum]
    calc
      ∑ m ∈ (Dset P R).filter (fun m => k ∣ m),
          (mu3 m / Gsum P R) * ∑ n ∈ (Dset P R).filter (fun n => m ∣ n), g3 n
          = ∑ m ∈ Dset P R, ∑ n ∈ Dset P R,
              if k ∣ m ∧ m ∣ n then (1 / Gsum P R) * (g3 n * mu3 m) else 0 := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun m _ => ?_
            by_cases hkm : k ∣ m
            · simp only [hkm, true_and, ↓reduceIte, Finset.sum_filter, Finset.mul_sum]
              refine Finset.sum_congr rfl fun n _ => ?_
              split_ifs <;> ring
            · simp [hkm]
      _ = ∑ n ∈ Dset P R, ∑ m ∈ Dset P R,
              if k ∣ m ∧ m ∣ n then (1 / Gsum P R) * (g3 n * mu3 m) else 0 := Finset.sum_comm
      _ = ∑ n ∈ (Dset P R).filter (fun n => k ∣ n),
            (1 / Gsum P R) * (g3 n * ∑ m ∈ (Dset P R).filter (fun m => k ∣ m ∧ m ∣ n), mu3 m) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun n _ => ?_
            by_cases hkn : k ∣ n
            · simp only [hkn, ↓reduceIte, Finset.mul_sum, Finset.sum_filter]
              refine Finset.sum_congr rfl fun m _ => ?_
              split_ifs <;> ring
            · simp only [hkn, ↓reduceIte]
              refine Finset.sum_eq_zero fun m _ => ?_
              rw [if_neg]
              rintro ⟨hkm, hmn⟩
              exact hkn (hkm.trans hmn)
  rw [hswap]
  have hinner : ∀ n ∈ (Dset P R).filter (fun n => k ∣ n),
      g3 n * ∑ m ∈ (Dset P R).filter (fun m => k ∣ m ∧ m ∣ n), mu3 m =
      if n = k then g3 k * mu3 k else 0 := by
    intro n hn
    obtain ⟨hnD, hkn⟩ := mem_filter.mp hn
    have hnadm := ((mem_Dset_iff P R).mp hnD).2.2
    have hkadm := ((mem_Dset_iff P R).mp hk).2.2
    have hcop : k.Coprime (n / k) := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      have hlt : 1 < Nat.gcd k (n / k) := by
        have := Nat.gcd_pos_of_pos_left (n / k) hkadm.1; omega
      let q := (Nat.gcd k (n / k)).minFac
      have hq : q.Prime := Nat.minFac_prime (by omega)
      have hqg : q ∣ Nat.gcd k (n / k) := Nat.minFac_dvd _
      have hqsq : q * q ∣ n := by
        rw [← Nat.mul_div_cancel' hkn]
        exact mul_dvd_mul (hqg.trans (Nat.gcd_dvd_left _ _)) (hqg.trans (Nat.gcd_dvd_right _ _))
      exact hq.ne_one (Nat.isUnit_iff.mp (hnadm.2.1 q hqsq))
    have hbij :
        ∑ m ∈ (Dset P R).filter (fun m => k ∣ m ∧ m ∣ n), mu3 m =
        mu3 k * ∑ t ∈ (n / k).divisors, mu3 t := by
      rw [Finset.mul_sum]
      symm
      refine Finset.sum_bij (fun t _ => k * t) ?_ ?_ ?_ ?_
      · intro t ht
        have htd : t ∣ n / k := (Nat.mem_divisors.mp ht).1
        have hktd : k * t ∣ n := by
          rw [← Nat.mul_div_cancel' hkn]
          exact mul_dvd_mul_left k htd
        exact mem_filter.mpr ⟨dvd_mem_Dset P R hnD hktd, dvd_mul_right k t, hktd⟩
      · intro t₁ _ t₂ _ h
        exact Nat.eq_of_mul_eq_mul_left hkadm.1 h
      · intro m hm
        obtain ⟨_, hkm, hmn⟩ := mem_filter.mp hm
        refine ⟨m / k, ?_, Nat.mul_div_cancel' hkm⟩
        refine Nat.mem_divisors.mpr ⟨?_, ?_⟩
        · have : k * (m / k) ∣ k * (n / k) := by
            rwa [Nat.mul_div_cancel' hkm, Nat.mul_div_cancel' hkn]
          exact (mul_dvd_mul_iff_left hkadm.1.ne').mp this
        · intro h0
          have := Nat.mul_div_cancel' hkn
          rw [h0, mul_zero] at this
          exact hnadm.1.ne' this.symm
      · intro t ht
        have htd : t ∣ n / k := (Nat.mem_divisors.mp ht).1
        have ht0 : t ≠ 0 := by
          intro h0; subst h0
          have hnk0 := (Nat.mem_divisors.mp ht).2
          exact hnk0 (zero_dvd_iff.mp htd)
        exact (mu3_mul hkadm.1.ne' ht0 (hcop.coprime_dvd_right htd)).symm
    have hsq_nk : Squarefree (n / k) := hnadm.2.1.squarefree_of_dvd (Nat.div_dvd_of_dvd hkn)
    rw [hbij, sum_divisors_mu3 hsq_nk]
    by_cases hnk : n = k
    · subst hnk
      have hdiv1 : n / n = 1 := Nat.div_self hkadm.1
      simp [hdiv1]
    · have hdivne : n / k ≠ 1 := by
        intro h1
        have := Nat.mul_div_cancel' hkn
        rw [h1, mul_one] at this
        exact hnk this.symm
      simp [hnk, hdivne]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
  have hk_mem : k ∈ (Dset P R).filter (fun n => k ∣ n) := mem_filter.mpr ⟨hk, dvd_refl k⟩
  rw [if_pos hk_mem]
  ring

/-- Selberg quadratic form evaluation: `∑_{d₁,d₂ ∈ D} λ_{d₁} λ_{d₂} h(lcm d₁ d₂) = 1 / G`. -/
lemma selberg_quad_eq (hP : 3 ≤ P) (hR : 1 ≤ R) :
    ∑ d₁ ∈ Dset P R, ∑ d₂ ∈ Dset P R,
      selbergLam P R d₁ * selbergLam P R d₂ * h3 (Nat.lcm d₁ d₂) =
    1 / Gsum P R := by
  have hterm : ∀ d₁ ∈ Dset P R, ∀ d₂ ∈ Dset P R,
      selbergLam P R d₁ * selbergLam P R d₂ * h3 (Nat.lcm d₁ d₂) =
      ∑ k ∈ Dset P R, if k ∣ d₁ ∧ k ∣ d₂ then
        f3 k * ((selbergLam P R d₁ * h3 d₁) * (selbergLam P R d₂ * h3 d₂)) else 0 := by
    intro d₁ hd₁ d₂ hd₂
    have h1adm := ((mem_Dset_iff P R).mp hd₁).2.2
    have h2adm := ((mem_Dset_iff P R).mp hd₂).2.2
    have hlcm : h3 (Nat.lcm d₁ d₂) = h3 d₁ * h3 d₂ * (h3 (Nat.gcd d₁ d₂))⁻¹ := by
      have hg0 : h3 (Nat.gcd d₁ d₂) ≠ 0 := h3_pos.ne'
      have hmul := h3_lcm_mul_gcd h1adm.1.ne' h2adm.1.ne'
      field_simp
      linarith
    have hgcd_sq : Squarefree (Nat.gcd d₁ d₂) :=
      h1adm.2.1.squarefree_of_dvd (Nat.gcd_dvd_left d₁ d₂)
    rw [hlcm, ← sum_divisors_f3 hgcd_sq]
    have hdiv_eq : (Nat.gcd d₁ d₂).divisors = (Dset P R).filter (fun k => k ∣ d₁ ∧ k ∣ d₂) := by
      ext k
      simp only [Nat.mem_divisors, mem_filter, Nat.dvd_gcd_iff,
        Nat.gcd_ne_zero_left h1adm.1.ne', ne_eq, not_false_eq_true, and_true]
      constructor
      · intro ⟨hk1, hk2⟩
        exact ⟨dvd_mem_Dset P R hd₁ hk1, hk1, hk2⟩
      · exact fun ⟨_, hk1, hk2⟩ => ⟨hk1, hk2⟩
    have hsum_f : ∑ k ∈ (Nat.gcd d₁ d₂).divisors, f3 k =
        ∑ k ∈ Dset P R, if k ∣ d₁ ∧ k ∣ d₂ then f3 k else 0 := by
      rw [hdiv_eq, Finset.sum_filter]
    rw [hsum_f, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
  calc
    ∑ d₁ ∈ Dset P R, ∑ d₂ ∈ Dset P R,
        selbergLam P R d₁ * selbergLam P R d₂ * h3 (Nat.lcm d₁ d₂)
        = ∑ d₁ ∈ Dset P R, ∑ d₂ ∈ Dset P R, ∑ k ∈ Dset P R,
            if k ∣ d₁ ∧ k ∣ d₂ then
              f3 k * ((selbergLam P R d₁ * h3 d₁) * (selbergLam P R d₂ * h3 d₂)) else 0 := by
          refine Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ =>
            hterm d₁ hd₁ d₂ hd₂
    _ = ∑ k ∈ Dset P R, f3 k *
          (∑ m ∈ (Dset P R).filter (fun m => k ∣ m), selbergLam P R m * h3 m) ^ 2 := by
          trans ∑ k ∈ Dset P R, ∑ d₁ ∈ Dset P R, ∑ d₂ ∈ Dset P R,
            if k ∣ d₁ ∧ k ∣ d₂ then
              f3 k * ((selbergLam P R d₁ * h3 d₁) * (selbergLam P R d₂ * h3 d₂)) else 0
          · trans ∑ d₁ ∈ Dset P R, ∑ k ∈ Dset P R, ∑ d₂ ∈ Dset P R,
              if k ∣ d₁ ∧ k ∣ d₂ then
                f3 k * ((selbergLam P R d₁ * h3 d₁) * (selbergLam P R d₂ * h3 d₂)) else 0
            · refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_comm
            · exact Finset.sum_comm
          · refine Finset.sum_congr rfl fun k _ => ?_
            rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun d₁ _ => ?_
            by_cases hk1 : k ∣ d₁
            · simp only [hk1, true_and, ↓reduceIte, Finset.mul_sum, Finset.sum_filter]
              refine Finset.sum_congr rfl fun d₂ _ => ?_
              split_ifs <;> ring
            · simp [hk1]
    _ = ∑ k ∈ Dset P R, g3 k / (Gsum P R) ^ 2 := by
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [selberg_y_eq P R hP hR hk]
          have hfg := f3_mul_g3 hP ((mem_Dset_iff P R).mp hk).2.2
          have hmu := mu3_sq k
          calc
            f3 k * (mu3 k * g3 k / Gsum P R) ^ 2
                = (f3 k * g3 k) * mu3 k ^ 2 * g3 k / (Gsum P R) ^ 2 := by ring
            _ = g3 k / (Gsum P R) ^ 2 := by rw [hfg, hmu]; ring
    _ = 1 / Gsum P R := by
          rw [← Finset.sum_div]
          change Gsum P R / (Gsum P R) ^ 2 = 1 / Gsum P R
          have hG0 : Gsum P R ≠ 0 := (Gsum_pos P R hP hR).ne'
          field_simp

/-- Main Selberg sieve upper bound on the dyadic interval `[2^j, 2^(j+1))`. -/
lemma selberg_dyadic_bound {d i j : ℕ} (hi : 0 < i) (hid : i < d)
    (hz : 2 ≤ 2 ^ (j / 10)) :
    let P := max d 3
    let R := 2 ^ (j / 10) - 1
    (((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter fun p : ℕ =>
        2 ^ (j / 10) ≤ p.minFac ∧ 2 ^ (j / 10) ≤ (p + i).minFac ∧
        2 ^ (j / 10) ≤ (p + d).minFac).card : ℝ) ≤
      (2 ^ j : ℝ) / Gsum P R + (R : ℝ) ^ 4 := by
  intro P R
  have hP3 : 3 ≤ P := le_max_right d 3
  have hdP : d ≤ P := le_max_left d 3
  have hR1 : 1 ≤ R := by omega
  let T := (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter fun p : ℕ =>
    2 ^ (j / 10) ≤ p.minFac ∧ 2 ^ (j / 10) ≤ (p + i).minFac ∧
    2 ^ (j / 10) ≤ (p + d).minFac
  have hstep1 : (T.card : ℝ) ≤
      ∑ p ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
        (∑ m ∈ (Dset P R).filter (fun m => m ∣ p * (p + i) * (p + d)), selbergLam P R m) ^ 2 := by
    have hsub : T ⊆ Finset.Ico (2 ^ j) (2 ^ (j + 1)) := Finset.filter_subset _ _
    have hT_one : ∀ p ∈ T,
        (∑ m ∈ (Dset P R).filter (fun m => m ∣ p * (p + i) * (p + d)), selbergLam P R m) ^ 2 = 1 := by
      intro p hp
      obtain ⟨hpI, h1, h2, h3'⟩ := mem_filter.mp hp
      have hfilt : (Dset P R).filter (fun m => m ∣ p * (p + i) * (p + d)) = {1} := by
        ext m
        simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨hmD, hmdvd⟩
          obtain ⟨hm1, hmR, hmadm⟩ := (mem_Dset_iff P R).mp hmD
          by_contra hmne
          have hlt1 : 1 < m := by omega
          let q := m.minFac
          have hq : q.Prime := Nat.minFac_prime (by omega)
          have hqm : q ∣ m := Nat.minFac_dvd m
          have hqle : q ≤ R := (Nat.le_of_dvd hmadm.1 hqm).trans hmR
          have hqlt : q < 2 ^ (j / 10) := by omega
          have hqprod : q ∣ p * (p + i) * (p + d) := hqm.trans hmdvd
          rcases hq.dvd_mul.mp hqprod with hq12 | hq3
          · rcases hq.dvd_mul.mp hq12 with hq1 | hq2
            · have : p.minFac ≤ q := Nat.minFac_le_of_dvd hq.two_le hq1; omega
            · have : (p + i).minFac ≤ q := Nat.minFac_le_of_dvd hq.two_le hq2; omega
          · have : (p + d).minFac ≤ q := Nat.minFac_le_of_dvd hq.two_le hq3; omega
        · rintro rfl
          exact ⟨one_mem_Dset P R hR1, one_dvd _⟩
      rw [hfilt, Finset.sum_singleton, selbergLam_one P R hP3 hR1, one_pow]
    calc
      (T.card : ℝ) = ∑ p ∈ T, (1 : ℝ) := by simp
      _ = ∑ p ∈ T, (∑ m ∈ (Dset P R).filter (fun m => m ∣ p * (p + i) * (p + d)),
            selbergLam P R m) ^ 2 := by
          refine Finset.sum_congr rfl fun p hp => (hT_one p hp).symm
      _ ≤ ∑ p ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
            (∑ m ∈ (Dset P R).filter (fun m => m ∣ p * (p + i) * (p + d)),
              selbergLam P R m) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
  have h2j : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ]; ring
  have hexpand :
      ∑ p ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
        (∑ m ∈ (Dset P R).filter (fun m => m ∣ p * (p + i) * (p + d)), selbergLam P R m) ^ 2 =
      ∑ d₁ ∈ Dset P R, ∑ d₂ ∈ Dset P R,
        selbergLam P R d₁ * selbergLam P R d₂ *
          (((Finset.Ico (2 ^ j) (2 ^ j + 2 ^ j)).filter (fun p =>
            Nat.lcm d₁ d₂ ∣ p * (p + i) * (p + d))).card : ℝ) := by
    rw [h2j]
    calc
      ∑ p ∈ Finset.Ico (2 ^ j) (2 ^ j + 2 ^ j),
          (∑ m ∈ (Dset P R).filter (fun m => m ∣ p * (p + i) * (p + d)), selbergLam P R m) ^ 2
          = ∑ p ∈ Finset.Ico (2 ^ j) (2 ^ j + 2 ^ j),
              ∑ d₁ ∈ Dset P R, ∑ d₂ ∈ Dset P R,
                if Nat.lcm d₁ d₂ ∣ p * (p + i) * (p + d) then
                  selbergLam P R d₁ * selbergLam P R d₂ else 0 := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [sq, Finset.sum_mul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun d₁ _ => ?_
            by_cases h1 : d₁ ∣ p * (p + i) * (p + d)
            · simp only [h1, ↓reduceIte, Finset.sum_filter]
              refine Finset.sum_congr rfl fun d₂ _ => ?_
              by_cases h2 : d₂ ∣ p * (p + i) * (p + d)
              · simp [h2, Nat.lcm_dvd h1 h2]
              · have hnlcm : ¬ Nat.lcm d₁ d₂ ∣ p * (p + i) * (p + d) :=
                  fun h => h2 ((Nat.dvd_lcm_right d₁ d₂).trans h)
                simp [h2, hnlcm]
            · simp only [h1, ↓reduceIte]
              symm
              refine Finset.sum_eq_zero fun d₂ _ => ?_
              have hnlcm : ¬ Nat.lcm d₁ d₂ ∣ p * (p + i) * (p + d) :=
                fun h => h1 ((Nat.dvd_lcm_left d₁ d₂).trans h)
              simp [hnlcm]
      _ = ∑ d₁ ∈ Dset P R, ∑ d₂ ∈ Dset P R,
            ∑ p ∈ Finset.Ico (2 ^ j) (2 ^ j + 2 ^ j),
              if Nat.lcm d₁ d₂ ∣ p * (p + i) * (p + d) then
                selbergLam P R d₁ * selbergLam P R d₂ else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_comm
      _ = _ := by
            refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hmain_err :
      ∑ d₁ ∈ Dset P R, ∑ d₂ ∈ Dset P R,
        selbergLam P R d₁ * selbergLam P R d₂ *
          (((Finset.Ico (2 ^ j) (2 ^ j + 2 ^ j)).filter (fun p =>
            Nat.lcm d₁ d₂ ∣ p * (p + i) * (p + d))).card : ℝ) ≤
      (2 ^ j : ℝ) / Gsum P R + (R : ℝ) ^ 4 := by
    let cnt := fun d₁ d₂ =>
      (((Finset.Ico (2 ^ j) (2 ^ j + 2 ^ j)).filter (fun p =>
        Nat.lcm d₁ d₂ ∣ p * (p + i) * (p + d))).card : ℝ)
    have hsplit :
        ∑ d₁ ∈ Dset P R, ∑ d₂ ∈ Dset P R, selbergLam P R d₁ * selbergLam P R d₂ * cnt d₁ d₂ =
        (2 ^ j : ℝ) * (∑ d₁ ∈ Dset P R, ∑ d₂ ∈ Dset P R,
          selbergLam P R d₁ * selbergLam P R d₂ * h3 (Nat.lcm d₁ d₂)) +
        ∑ d₁ ∈ Dset P R, ∑ d₂ ∈ Dset P R,
          selbergLam P R d₁ * selbergLam P R d₂ * (cnt d₁ d₂ - (2 ^ j : ℝ) * h3 (Nat.lcm d₁ d₂)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d₂ _ => by ring
    rw [hsplit, selberg_quad_eq P R hP3 hR1]
    have h1 : (2 ^ j : ℝ) * (1 / Gsum P R) = (2 ^ j : ℝ) / Gsum P R := by ring
    rw [h1]
    refine add_le_add le_rfl ?_
    calc
      ∑ d₁ ∈ Dset P R, ∑ d₂ ∈ Dset P R,
          selbergLam P R d₁ * selbergLam P R d₂ *
            (cnt d₁ d₂ - (2 ^ j : ℝ) * h3 (Nat.lcm d₁ d₂))
          ≤ ∑ d₁ ∈ Dset P R, ∑ d₂ ∈ Dset P R, (R : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun d₁ hd₁ => Finset.sum_le_sum fun d₂ hd₂ => ?_
            have h1adm := ((mem_Dset_iff P R).mp hd₁).2.2
            have h2adm := ((mem_Dset_iff P R).mp hd₂).2.2
            have hlcm_adm := admissible_lcm h1adm h2adm
            have herr := card_Ico_triple_error (a := 2 ^ j) (L := 2 ^ j) hi hid hdP hlcm_adm
            have hlam1 := abs_selbergLam_le_one P R hP3 hR1 d₁
            have hlam2 := abs_selbergLam_le_one P R hP3 hR1 d₂
            have hom_le : (omega3 (Nat.lcm d₁ d₂) : ℝ) ≤ (R : ℝ) ^ 2 := by
              have h1' : omega3 (Nat.lcm d₁ d₂) ≤ Nat.lcm d₁ d₂ := omega3_le_self hP3 hlcm_adm
              have h2' : Nat.lcm d₁ d₂ ≤ d₁ * d₂ :=
                Nat.le_of_dvd (Nat.mul_pos h1adm.1 h2adm.1) (Nat.lcm_dvd_mul d₁ d₂)
              have hd1R : d₁ ≤ R := ((mem_Dset_iff P R).mp hd₁).2.1
              have hd2R : d₂ ≤ R := ((mem_Dset_iff P R).mp hd₂).2.1
              have h3' : d₁ * d₂ ≤ R * R := Nat.mul_le_mul hd1R hd2R
              exact_mod_cast (h1'.trans (h2'.trans (by simpa [sq] using h3')))
            have habs : |selbergLam P R d₁ * selbergLam P R d₂ *
                (cnt d₁ d₂ - (2 ^ j : ℝ) * h3 (Nat.lcm d₁ d₂))| ≤ (R : ℝ) ^ 2 := by
              rw [abs_mul, abs_mul]
              have herr' : |cnt d₁ d₂ - (2 ^ j : ℝ) * h3 (Nat.lcm d₁ d₂)| ≤ (omega3 (Nat.lcm d₁ d₂) : ℝ) := by
                simpa [cnt] using herr
              calc
                |selbergLam P R d₁| * |selbergLam P R d₂| *
                    |cnt d₁ d₂ - (2 ^ j : ℝ) * h3 (Nat.lcm d₁ d₂)|
                    ≤ 1 * 1 * (omega3 (Nat.lcm d₁ d₂) : ℝ) := by
                      gcongr
                _ = (omega3 (Nat.lcm d₁ d₂) : ℝ) := by ring
                _ ≤ (R : ℝ) ^ 2 := hom_le
            exact (le_abs_self _).trans habs
      _ ≤ (R : ℝ) ^ 4 := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            have hcard : ((Dset P R).card : ℝ) ≤ (R : ℝ) := by
              have hsub : Dset P R ⊆ Finset.Icc 1 R := Finset.filter_subset _ _
              have hc : (Dset P R).card ≤ R := by
                simpa using (Finset.card_le_card hsub)
              exact_mod_cast hc
            calc
              ((Dset P R).card : ℝ) * (((Dset P R).card : ℝ) * (R : ℝ) ^ 2)
                  ≤ (R : ℝ) * ((R : ℝ) * (R : ℝ) ^ 2) := by gcongr
              _ = (R : ℝ) ^ 4 := by ring
  exact hstep1.trans (hexpand.le.trans hmain_err)

end Selberg

/-! ### Elementary lower bound on `Gsum P R` via radical grouping -/

def Aset (P M : ℕ) : Finset ℕ :=
  (Finset.Icc 1 M).filter (fun a => ∀ q ∈ a.primeFactors, P < q)

def rad (n : ℕ) : ℕ := ∏ q ∈ n.primeFactors, q

lemma rad_admissible {P n : ℕ} (_hn : 0 < n) (hP : ∀ q ∈ n.primeFactors, P < q) :
    Admissible P (rad n) := by
  have hprimes : ∀ q ∈ n.primeFactors, q.Prime := fun q hq => Nat.prime_of_mem_primeFactors hq
  have hpos : 0 < rad n := Finset.prod_pos fun q hq => (hprimes q hq).pos
  have hpf : (rad n).primeFactors = n.primeFactors := primeFactors_prod_primes hprimes
  refine ⟨hpos, ?_, ?_⟩
  · rw [squarefree_iff_fact_le_one hpos.ne']
    intro p
    by_cases hp : p ∈ n.primeFactors
    · -- `p` appears once in `∏ q ∈ n.primeFactors, q`
      have hmem : p ∈ (rad n).primeFactors := by rwa [hpf]
      have hdvd : rad n = p * ∏ q ∈ n.primeFactors.erase p, q := by
        unfold rad
        exact (Finset.mul_prod_erase n.primeFactors id hp).symm
      have hprod_ne : ∏ q ∈ n.primeFactors.erase p, q ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun q hq => (hprimes q (mem_of_mem_erase hq)).ne_zero
      have hcop : p.Coprime (∏ q ∈ n.primeFactors.erase p, q) := by
        refine Nat.Coprime.prod_right fun q hq => ?_
        have hqne : p ≠ q := (mem_erase.mp hq).1.symm
        exact ((hprimes p hp).coprime_iff_not_dvd).mpr fun h =>
          hqne ((Nat.prime_dvd_prime_iff_eq (hprimes p hp) (hprimes q (mem_of_mem_erase hq))).mp h)
      rw [hdvd, Nat.factorization_mul (hprimes p hp).ne_zero hprod_ne]
      simp only [Finsupp.add_apply, (hprimes p hp).factorization_self]
      have hz : (∏ q ∈ n.primeFactors.erase p, q).factorization p = 0 := by
        refine Nat.factorization_eq_zero_of_not_dvd ?_
        intro hd
        have := hcop.gcd_eq_one
        have : p ∣ Nat.gcd p (∏ q ∈ n.primeFactors.erase p, q) := Nat.dvd_gcd (dvd_refl p) hd
        rw [hcop.gcd_eq_one] at this
        exact (hprimes p hp).ne_one (Nat.dvd_one.mp this)
      omega
    · by_cases hpp : p.Prime
      · have : p ∉ (rad n).primeFactors := by rwa [hpf]
        have hnd : ¬ p ∣ rad n := fun hd => this (Nat.mem_primeFactors.mpr ⟨hpp, hd, hpos.ne'⟩)
        rw [Nat.factorization_eq_zero_of_not_dvd hnd]; omega
      · rw [Nat.factorization_eq_zero_of_not_prime _ hpp]; omega
  · intro q hq hqd
    have : q ∈ (rad n).primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqd, hpos.ne'⟩
    rw [hpf] at this
    exact hP q this

lemma rad_dvd_self {n : ℕ} (hn : n ≠ 0) : rad n ∣ n := by
  unfold rad
  have hfact := Nat.prod_factorization_pow_eq_self hn
  rw [Finsupp.prod, Nat.support_factorization] at hfact
  conv_rhs => rw [← hfact]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun q hq => ?_
  have hpos : 0 < n.factorization q := by
    have : q ∈ n.factorization.support := by rwa [Nat.support_factorization]
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp this)
  exact dvd_pow_self q hpos.ne'

lemma geom_sum_le_inv_one_sub {q : ℝ} (hq : 1 < q) (M : ℕ) :
    ∑ k ∈ Finset.range (M + 1), (q⁻¹) ^ k ≤ q / (q - 1) := by
  have hq0 : 0 < q := by linarith
  have h1q : 0 < 1 - q⁻¹ := by
    have : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
    linarith
  have hmul : (∑ k ∈ Finset.range (M + 1), (q⁻¹) ^ k) * (1 - q⁻¹) = 1 - (q⁻¹) ^ (M + 1) := by
    exact geom_sum_mul_neg q⁻¹ (M + 1)
  have hpow : 0 ≤ (q⁻¹) ^ (M + 1) := by positivity
  have hle1 : (∑ k ∈ Finset.range (M + 1), (q⁻¹) ^ k) * (1 - q⁻¹) ≤ 1 := by linarith
  have hdiv : 1 / (1 - q⁻¹) = q / (q - 1) := by
    have hqm1 : q - 1 ≠ 0 := by linarith
    field_simp
  rw [← hdiv, le_div_iff₀ h1q]
  exact hle1

lemma cube_minus_one_le_g3 {q : ℝ} (hq : 4 ≤ q) :
    (q / (q - 1)) ^ 3 - 1 ≤ 3 / (q - 3) := by
  have hq1 : 0 < q - 1 := by linarith
  have hq3 : 0 < q - 3 := by linarith
  rw [sub_le_iff_le_add]
  have h1 : (q / (q - 1)) ^ 3 ≤ 3 / (q - 3) + 1 := by
    rw [div_pow, div_add_one hq3.ne', div_le_div_iff₀ (pow_pos hq1 3) hq3]
    nlinarith
  exact h1

lemma prod_primeFactors_pow_eq_of_subset {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ}
    (hsub : n.primeFactors ⊆ S) :
    ∏ q ∈ S, q ^ (n.factorization q) = n := by
  have hfact := Nat.prod_factorization_pow_eq_self hn
  rw [Finsupp.prod, Nat.support_factorization] at hfact
  conv_rhs => rw [← hfact]
  symm
  refine Finset.prod_subset hsub fun q _ hqn => ?_
  have hz : n.factorization q = 0 := by
    by_contra hne
    have : q ∈ n.factorization.support := Finsupp.mem_support_iff.mpr hne
    rw [Nat.support_factorization] at this
    exact hqn this
  simp [hz]

/-- Radical-grouping lower bound: `(∑_{a ∈ Aset P M} 1/a)^3 ≤ Gsum P R` when `M^3 ≤ R`. -/
lemma Gsum_ge_cube_Aset {P M R : ℕ} (hP : 3 ≤ P) (hM : 1 ≤ M) (hMR : M ^ 3 ≤ R) :
    (∑ a ∈ Aset P M, (1 : ℝ) / (a : ℝ)) ^ 3 ≤ Gsum P R := by
  classical
  let A := Aset P M
  let T := (A ×ˢ A) ×ˢ A
  have hcube : (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) ^ 3 =
      ∑ t ∈ T, (1 : ℝ) / ((t.1.1 : ℝ) * (t.1.2 : ℝ) * (t.2 : ℝ)) := by
    symm
    dsimp only [T]
    rw [Finset.sum_product, Finset.sum_product]
    simp_rw [show ∀ a b c : ℕ, (1 : ℝ) / ((a : ℝ) * (b : ℝ) * (c : ℝ)) =
      ((1 : ℝ) / (a : ℝ)) * ((1 : ℝ) / (b : ℝ)) * ((1 : ℝ) / (c : ℝ)) by intro a b c; ring]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [← Finset.sum_mul_sum]
    ring
  rw [hcube]
  have hmaps : ∀ t ∈ T, rad (t.1.1 * t.1.2 * t.2) ∈ Dset P R := by
    intro t ht
    obtain ⟨ht12, ht3⟩ := mem_product.mp ht
    obtain ⟨ht1, ht2⟩ := mem_product.mp ht12
    have ha1 := (mem_Icc.mp (mem_filter.mp ht1).1).1
    have haM := (mem_Icc.mp (mem_filter.mp ht1).1).2
    have hb1 := (mem_Icc.mp (mem_filter.mp ht2).1).1
    have hbM := (mem_Icc.mp (mem_filter.mp ht2).1).2
    have hc1 := (mem_Icc.mp (mem_filter.mp ht3).1).1
    have hcM := (mem_Icc.mp (mem_filter.mp ht3).1).2
    have hprod_pos : 0 < t.1.1 * t.1.2 * t.2 := by positivity
    have hprod_le : t.1.1 * t.1.2 * t.2 ≤ R := by
      have h1 : t.1.1 * t.1.2 * t.2 ≤ M * M * M :=
        Nat.mul_le_mul (Nat.mul_le_mul haM hbM) hcM
      calc t.1.1 * t.1.2 * t.2 ≤ M * M * M := h1
        _ = M ^ 3 := by ring
        _ ≤ R := hMR
    have hpfP : ∀ q ∈ (t.1.1 * t.1.2 * t.2).primeFactors, P < q := by
      intro q hq
      have hq1 : q ∈ (t.1.1 * t.1.2).primeFactors ∪ t.2.primeFactors := by
        rwa [Nat.primeFactors_mul (by positivity) (by omega)] at hq
      rcases mem_union.mp hq1 with h12 | h3'
      · have hq2 : q ∈ t.1.1.primeFactors ∪ t.1.2.primeFactors := by
          rwa [Nat.primeFactors_mul (by omega) (by omega)] at h12
        rcases mem_union.mp hq2 with h1' | h2'
        · exact (mem_filter.mp ht1).2 q h1'
        · exact (mem_filter.mp ht2).2 q h2'
      · exact (mem_filter.mp ht3).2 q h3'
    have hadm := rad_admissible hprod_pos hpfP
    have hrad_le : rad (t.1.1 * t.1.2 * t.2) ≤ R :=
      (Nat.le_of_dvd hprod_pos (rad_dvd_self hprod_pos.ne')).trans hprod_le
    exact (mem_Dset_iff P R).mpr ⟨hadm.1, hrad_le, hadm⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  unfold Gsum
  refine Finset.sum_le_sum fun s hs => ?_
  have hsadm := ((mem_Dset_iff P R).mp hs).2.2
  -- Bound the fiber over `s` by `g3 s`
  let F := T.filter (fun t => rad (t.1.1 * t.1.2 * t.2) = s)
  let V := {v : Fin (M + 1) × Fin (M + 1) × Fin (M + 1) // v ≠ (0, 0, 0)}
  let E := ∀ q : s.primeFactors, V
  let weight : E → ℝ := fun e =>
    ∏ q : s.primeFactors, ((q.1 : ℝ)⁻¹) ^ ((e q).1.1.val + (e q).1.2.1.val + (e q).1.2.2.val)
  have hmap_ex : ∀ t ∈ F, ∃ e : E,
      (∀ q : s.primeFactors,
        (e q).1.1.val = t.1.1.factorization q.1 ∧
        (e q).1.2.1.val = t.1.2.factorization q.1 ∧
        (e q).1.2.2.val = t.2.factorization q.1) ∧
      (1 : ℝ) / ((t.1.1 : ℝ) * (t.1.2 : ℝ) * (t.2 : ℝ)) = weight e := by
    intro t ht
    obtain ⟨htT, hrad_eq⟩ := mem_filter.mp ht
    obtain ⟨ht12, ht3⟩ := mem_product.mp htT
    obtain ⟨ht1, ht2⟩ := mem_product.mp ht12
    have ha1 := (mem_Icc.mp (mem_filter.mp ht1).1).1
    have haM := (mem_Icc.mp (mem_filter.mp ht1).1).2
    have hb1 := (mem_Icc.mp (mem_filter.mp ht2).1).1
    have hbM := (mem_Icc.mp (mem_filter.mp ht2).1).2
    have hc1 := (mem_Icc.mp (mem_filter.mp ht3).1).1
    have hcM := (mem_Icc.mp (mem_filter.mp ht3).1).2
    have hpf_eq : (t.1.1 * t.1.2 * t.2).primeFactors = s.primeFactors := by
      have hpr : ∀ q ∈ (t.1.1 * t.1.2 * t.2).primeFactors, q.Prime :=
        fun q hq => Nat.prime_of_mem_primeFactors hq
      rw [← hrad_eq, rad, primeFactors_prod_primes hpr]
    have hfac_le : ∀ {n q : ℕ}, 1 ≤ n → n ≤ M → n.factorization q < M + 1 := by
      intro n q hn1 hnM
      by_cases hq : q.Prime
      · have hdvd : q ^ (n.factorization q) ∣ n := Nat.ordProj_dvd n q
        have hle1 : q ^ (n.factorization q) ≤ n := Nat.le_of_dvd hn1 hdvd
        have hle2 : n.factorization q < 2 ^ (n.factorization q) := Nat.lt_two_pow_self
        have hle3 : 2 ^ (n.factorization q) ≤ q ^ (n.factorization q) :=
          Nat.pow_le_pow_left hq.two_le _
        omega
      · rw [Nat.factorization_eq_zero_of_not_prime n hq]; omega
    let e : E := fun q =>
      ⟨(⟨t.1.1.factorization q.1, hfac_le ha1 haM⟩,
        ⟨t.1.2.factorization q.1, hfac_le hb1 hbM⟩,
        ⟨t.2.factorization q.1, hfac_le hc1 hcM⟩), by
        intro h0
        have h1 : t.1.1.factorization q.1 = 0 := congrArg (fun x => x.1.val) h0
        have h2 : t.1.2.factorization q.1 = 0 := congrArg (fun x => x.2.1.val) h0
        have h3' : t.2.factorization q.1 = 0 := congrArg (fun x => x.2.2.val) h0
        have hqmem : q.1 ∈ (t.1.1 * t.1.2 * t.2).primeFactors := by rw [hpf_eq]; exact q.2
        have hqpos : (t.1.1 * t.1.2 * t.2).factorization q.1 ≠ 0 := by
          rw [← Finsupp.mem_support_iff, Nat.support_factorization]; exact hqmem
        rw [Nat.factorization_mul (by positivity) (by omega),
          Nat.factorization_mul (by omega) (by omega)] at hqpos
        simp [h1, h2, h3'] at hqpos⟩
    refine ⟨e, fun q => ⟨rfl, rfl, rfl⟩, ?_⟩
    have hsub1 : t.1.1.primeFactors ⊆ s.primeFactors := by
      rw [← hpf_eq]
      exact Nat.primeFactors_mono (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (by positivity)
    have hsub2 : t.1.2.primeFactors ⊆ s.primeFactors := by
      rw [← hpf_eq]
      exact Nat.primeFactors_mono (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (by positivity)
    have hsub3 : t.2.primeFactors ⊆ s.primeFactors := by
      rw [← hpf_eq]
      exact Nat.primeFactors_mono (dvd_mul_left _ _) (by positivity)
    have ha_eq := prod_primeFactors_pow_eq_of_subset (by omega : t.1.1 ≠ 0) hsub1
    have hb_eq := prod_primeFactors_pow_eq_of_subset (by omega : t.1.2 ≠ 0) hsub2
    have hc_eq := prod_primeFactors_pow_eq_of_subset (by omega : t.2 ≠ 0) hsub3
    have hprod_eq : (t.1.1 : ℝ) * (t.1.2 : ℝ) * (t.2 : ℝ) =
        ∏ q : s.primeFactors,
          (q.1 : ℝ) ^ ((e q).1.1.val + (e q).1.2.1.val + (e q).1.2.2.val) := by
      have hnat : t.1.1 * t.1.2 * t.2 =
          ∏ q ∈ s.primeFactors,
            q ^ (t.1.1.factorization q + t.1.2.factorization q + t.2.factorization q) := by
        calc
          t.1.1 * t.1.2 * t.2
              = (∏ q ∈ s.primeFactors, q ^ t.1.1.factorization q) *
                (∏ q ∈ s.primeFactors, q ^ t.1.2.factorization q) *
                (∏ q ∈ s.primeFactors, q ^ t.2.factorization q) := by rw [ha_eq, hb_eq, hc_eq]
          _ = ∏ q ∈ s.primeFactors,
                q ^ (t.1.1.factorization q + t.1.2.factorization q + t.2.factorization q) := by
                rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
                refine Finset.prod_congr rfl fun q _ => by rw [pow_add, pow_add]
      have hcoe : (∏ q : s.primeFactors,
          (q.1 : ℝ) ^ ((e q).1.1.val + (e q).1.2.1.val + (e q).1.2.2.val)) =
          ∏ q ∈ s.primeFactors,
          (q : ℝ) ^ (t.1.1.factorization q + t.1.2.factorization q + t.2.factorization q) := by
        exact Finset.prod_coe_sort s.primeFactors (fun q =>
          (q : ℝ) ^ (t.1.1.factorization q + t.1.2.factorization q + t.2.factorization q))
      rw [hcoe]
      have hcast : ((∏ q ∈ s.primeFactors,
          q ^ (t.1.1.factorization q + t.1.2.factorization q + t.2.factorization q) : ℕ) : ℝ) =
          ∏ q ∈ s.primeFactors,
          (q : ℝ) ^ (t.1.1.factorization q + t.1.2.factorization q + t.2.factorization q) := by
        push_cast; rfl
      rw [← hcast, ← hnat]
      push_cast; rfl
    rw [hprod_eq, one_div, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun q _ => ?_
    rw [inv_pow]
  -- Choose the encoding `φ : (ℕ × ℕ) × ℕ → E` via `Classical.choose`
  let φ : (ℕ × ℕ) × ℕ → E := fun t =>
    if ht : t ∈ F then (hmap_ex t ht).choose else fun q => ⟨(⟨1, by omega⟩, 0, 0), by simp⟩
  have hφ_inj : Set.InjOn φ (F : Set ((ℕ × ℕ) × ℕ)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have h1 := (hmap_ex t₁ ht₁).choose_spec.1
    have h2 := (hmap_ex t₂ ht₂).choose_spec.1
    have hφ1 : φ t₁ = (hmap_ex t₁ ht₁).choose := dif_pos ht₁
    have hφ2 : φ t₂ = (hmap_ex t₂ ht₂).choose := dif_pos ht₂
    rw [hφ1, hφ2] at heq
    obtain ⟨ht1T, hrad1⟩ := mem_filter.mp ht₁
    obtain ⟨ht2T, hrad2⟩ := mem_filter.mp ht₂
    obtain ⟨ht112, ht13⟩ := mem_product.mp ht1T
    obtain ⟨ht11, ht12⟩ := mem_product.mp ht112
    obtain ⟨ht212, ht23⟩ := mem_product.mp ht2T
    obtain ⟨ht21, ht22⟩ := mem_product.mp ht212
    have ha1_pos := (mem_Icc.mp (mem_filter.mp ht11).1).1
    have hb1_pos := (mem_Icc.mp (mem_filter.mp ht12).1).1
    have hc1_pos := (mem_Icc.mp (mem_filter.mp ht13).1).1
    have ha2_pos := (mem_Icc.mp (mem_filter.mp ht21).1).1
    have hb2_pos := (mem_Icc.mp (mem_filter.mp ht22).1).1
    have hc2_pos := (mem_Icc.mp (mem_filter.mp ht23).1).1
    have hpf1 : (t₁.1.1 * t₁.1.2 * t₁.2).primeFactors = s.primeFactors := by
      rw [← hrad1, rad, primeFactors_prod_primes (fun q hq => Nat.prime_of_mem_primeFactors hq)]
    have hpf2 : (t₂.1.1 * t₂.1.2 * t₂.2).primeFactors = s.primeFactors := by
      rw [← hrad2, rad, primeFactors_prod_primes (fun q hq => Nat.prime_of_mem_primeFactors hq)]
    have hsub11 : t₁.1.1.primeFactors ⊆ s.primeFactors := by
      rw [← hpf1]; exact Nat.primeFactors_mono (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (by positivity)
    have hsub12 : t₁.1.2.primeFactors ⊆ s.primeFactors := by
      rw [← hpf1]; exact Nat.primeFactors_mono (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (by positivity)
    have hsub13 : t₁.2.primeFactors ⊆ s.primeFactors := by
      rw [← hpf1]; exact Nat.primeFactors_mono (dvd_mul_left _ _) (by positivity)
    have hsub21 : t₂.1.1.primeFactors ⊆ s.primeFactors := by
      rw [← hpf2]; exact Nat.primeFactors_mono (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (by positivity)
    have hsub22 : t₂.1.2.primeFactors ⊆ s.primeFactors := by
      rw [← hpf2]; exact Nat.primeFactors_mono (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (by positivity)
    have hsub23 : t₂.2.primeFactors ⊆ s.primeFactors := by
      rw [← hpf2]; exact Nat.primeFactors_mono (dvd_mul_left _ _) (by positivity)
    have h_a : t₁.1.1 = t₂.1.1 := by
      rw [← prod_primeFactors_pow_eq_of_subset (by omega : t₁.1.1 ≠ 0) hsub11,
        ← prod_primeFactors_pow_eq_of_subset (by omega : t₂.1.1 ≠ 0) hsub21]
      refine Finset.prod_congr rfl fun q hq => ?_
      have hq1 := (h1 ⟨q, hq⟩).1
      have hq2 := (h2 ⟨q, hq⟩).1
      have heqq := congrArg (fun f : E => (f ⟨q, hq⟩).1.1.val) heq
      rw [← hq1, ← hq2, heqq]
    have h_b : t₁.1.2 = t₂.1.2 := by
      rw [← prod_primeFactors_pow_eq_of_subset (by omega : t₁.1.2 ≠ 0) hsub12,
        ← prod_primeFactors_pow_eq_of_subset (by omega : t₂.1.2 ≠ 0) hsub22]
      refine Finset.prod_congr rfl fun q hq => ?_
      have hq1 := (h1 ⟨q, hq⟩).2.1
      have hq2 := (h2 ⟨q, hq⟩).2.1
      have heqq := congrArg (fun f : E => (f ⟨q, hq⟩).1.2.1.val) heq
      rw [← hq1, ← hq2, heqq]
    have h_c : t₁.2 = t₂.2 := by
      rw [← prod_primeFactors_pow_eq_of_subset (by omega : t₁.2 ≠ 0) hsub13,
        ← prod_primeFactors_pow_eq_of_subset (by omega : t₂.2 ≠ 0) hsub23]
      refine Finset.prod_congr rfl fun q hq => ?_
      have hq1 := (h1 ⟨q, hq⟩).2.2
      have hq2 := (h2 ⟨q, hq⟩).2.2
      have heqq := congrArg (fun f : E => (f ⟨q, hq⟩).1.2.2.val) heq
      rw [← hq1, ← hq2, heqq]
    exact Prod.ext (Prod.ext h_a h_b) h_c
  have hsum_le_E :
      ∑ t ∈ F, (1 : ℝ) / ((t.1.1 : ℝ) * (t.1.2 : ℝ) * (t.2 : ℝ)) ≤
      ∑ e : E, weight e := by
    have hrew : ∀ t ∈ F, (1 : ℝ) / ((t.1.1 : ℝ) * (t.1.2 : ℝ) * (t.2 : ℝ)) = weight (φ t) := by
      intro t ht
      rw [show φ t = (hmap_ex t ht).choose from dif_pos ht]
      exact (hmap_ex t ht).choose_spec.2
    rw [Finset.sum_congr rfl hrew, ← Finset.sum_image (f := weight) (g := φ) hφ_inj]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e _ _ => ?_
    exact Finset.prod_nonneg fun q _ => by positivity
  have hE_eq :
      ∑ e : E, weight e =
      ∏ q : s.primeFactors,
        ∑ v : V, ((q.1 : ℝ)⁻¹) ^ (v.1.1.val + v.1.2.1.val + v.1.2.2.val) := by
    symm
    exact Fintype.prod_sum (fun (q : s.primeFactors) (v : V) =>
      ((q.1 : ℝ)⁻¹) ^ (v.1.1.val + v.1.2.1.val + v.1.2.2.val))
  refine hsum_le_E.trans ?_
  rw [hE_eq]
  unfold g3
  rw [← Finset.prod_attach (f := fun q : ℕ => (3 : ℝ) / ((q : ℝ) - 3))]
  refine Finset.prod_le_prod (fun q _ => Finset.sum_nonneg fun _ _ => by positivity) fun q _ => ?_
  -- Bound the inner sum over `V` by `3 / (q - 3)`
  have hqP : P < q.1 := hsadm.2.2 q.1 (Nat.prime_of_mem_primeFactors q.2)
    (Nat.dvd_of_mem_primeFactors q.2)
  have hq4 : (4 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast (show 4 ≤ q.1 by omega)
  have hVsum :
      ∑ v : V, ((q.1 : ℝ)⁻¹) ^ (v.1.1.val + v.1.2.1.val + v.1.2.2.val) =
      (∑ k ∈ Finset.range (M + 1), ((q.1 : ℝ)⁻¹) ^ k) ^ 3 - 1 := by
    have hall :
        ∑ v : Fin (M + 1) × Fin (M + 1) × Fin (M + 1),
          ((q.1 : ℝ)⁻¹) ^ (v.1.val + v.2.1.val + v.2.2.val) =
        (∑ k ∈ Finset.range (M + 1), ((q.1 : ℝ)⁻¹) ^ k) ^ 3 := by
      have hfin : ∑ k : Fin (M + 1), ((q.1 : ℝ)⁻¹) ^ k.val =
          ∑ k ∈ Finset.range (M + 1), ((q.1 : ℝ)⁻¹) ^ k := Fin.sum_univ_eq_sum_range _ _
      rw [← hfin, pow_three, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, pow_add, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [← Finset.sum_mul_sum]
      ring
    have hsplit :
        ∑ v : Fin (M + 1) × Fin (M + 1) × Fin (M + 1),
          ((q.1 : ℝ)⁻¹) ^ (v.1.val + v.2.1.val + v.2.2.val) =
        1 + ∑ v : V, ((q.1 : ℝ)⁻¹) ^ (v.1.1.val + v.1.2.1.val + v.1.2.2.val) := by
      let z0 : Fin (M + 1) × Fin (M + 1) × Fin (M + 1) := (0, 0, 0)
      have hz0 : ((q.1 : ℝ)⁻¹) ^ (z0.1.val + z0.2.1.val + z0.2.2.val) = 1 := by
        simp [z0]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z0), hz0]
      congr 1
      refine Finset.sum_bij (fun v hv => (⟨v, (Finset.mem_erase.mp hv).1⟩ : V)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro v₁ _ v₂ _ h; exact congrArg Subtype.val h
      · intro v _; exact ⟨v.1, Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ _⟩, rfl⟩
      · intro _ _; rfl
    linarith
  rw [hVsum]
  have hgeom := geom_sum_le_inv_one_sub (by linarith : (1 : ℝ) < (q.1 : ℝ)) M
  have hge0 : 0 ≤ ∑ k ∈ Finset.range (M + 1), ((q.1 : ℝ)⁻¹) ^ k :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hcube_le : (∑ k ∈ Finset.range (M + 1), ((q.1 : ℝ)⁻¹) ^ k) ^ 3 ≤
      ((q.1 : ℝ) / ((q.1 : ℝ) - 1)) ^ 3 := pow_le_pow_left₀ hge0 hgeom 3
  exact (sub_le_sub_right hcube_le 1).trans (cube_minus_one_le_g3 hq4)

/-! ### Dyadic harmonic lower bound on `∑_{a ∈ Aset P M} 1/a` -/

lemma harmonic_dyadic (t : ℕ) :
    (t : ℝ) / 2 ≤ ∑ k ∈ Finset.range (2 ^ t), (1 : ℝ) / ((k : ℝ) + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hsplit : Finset.range (2 ^ (t + 1)) =
        Finset.range (2 ^ t) ∪ Finset.Ico (2 ^ t) (2 ^ (t + 1)) := by
      ext k
      simp only [mem_range, mem_union, mem_Ico]
      have hlt : 2 ^ t ≤ 2 ^ (t + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hdisj : Disjoint (Finset.range (2 ^ t)) (Finset.Ico (2 ^ t) (2 ^ (t + 1))) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      rw [mem_range] at hk1
      rw [mem_Ico] at hk2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have hblk : (1 : ℝ) / 2 ≤
        ∑ k ∈ Finset.Ico (2 ^ t : ℕ) (2 ^ (t + 1) : ℕ), (1 : ℝ) / ((k : ℝ) + 1) := by
      calc
        (1 : ℝ) / 2 = ((2 ^ t : ℕ) : ℝ) * ((1 : ℝ) / ((2 ^ (t + 1) : ℕ) : ℝ)) := by
          push_cast [pow_succ]; field_simp
        _ = ∑ _k ∈ Finset.Ico (2 ^ t : ℕ) (2 ^ (t + 1) : ℕ), (1 : ℝ) / ((2 ^ (t + 1) : ℕ) : ℝ) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          congr 1
          have : 2 ^ (t + 1) - 2 ^ t = 2 ^ t := by rw [pow_succ]; omega
          rw [this]
        _ ≤ ∑ k ∈ Finset.Ico (2 ^ t : ℕ) (2 ^ (t + 1) : ℕ), (1 : ℝ) / ((k : ℝ) + 1) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hklt : k + 1 ≤ 2 ^ (t + 1) := (mem_Ico.mp hk).2
          exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hklt)
    push_cast
    linarith

lemma Aset_harmonic_lower {P M t : ℕ} (hP : 3 ≤ P) (ht : 2 ^ t ≤ M / P.factorial) :
    (t : ℝ) / (2 * (P.factorial : ℝ)) ≤ ∑ a ∈ Aset P M, (1 : ℝ) / (a : ℝ) := by
  let Q := P.factorial
  have hQpos : 0 < Q := Nat.factorial_pos P
  have hQ2 : 2 ≤ Q := by
    have : 6 ≤ P.factorial := by
      calc 6 = Nat.factorial 3 := by decide
        _ ≤ P.factorial := Nat.factorial_le hP
    omega
  let f : ℕ → ℕ := fun k => Q * k + 1
  have hinj : Set.InjOn f (Finset.range (2 ^ t) : Set ℕ) := by
    intro k₁ _ k₂ _ heq
    dsimp [f] at heq
    have : Q * k₁ = Q * k₂ := by omega
    exact Nat.eq_of_mul_eq_mul_left hQpos this
  have hsub : (Finset.range (2 ^ t)).image f ⊆ Aset P M := by
    intro a ha
    obtain ⟨k, hk, rfl⟩ := mem_image.mp ha
    have hklt : k < M / Q := (mem_range.mp hk).trans_le ht
    have hleM : Q * k + 1 ≤ M := by
      have h1 : Q * (k + 1) ≤ Q * (M / Q) := Nat.mul_le_mul_left Q hklt
      have h2 : Q * (M / Q) ≤ M := Nat.mul_div_le M Q
      nlinarith
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.succ_pos _, hleM⟩, fun q hq => ?_⟩
    by_contra hle
    push Not at hle
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqd := Nat.dvd_of_mem_primeFactors hq
    have hqQ : q ∣ Q := Nat.dvd_factorial hqp.pos hle
    have hq1 : q ∣ 1 := (Nat.dvd_add_right (hqQ.mul_right k)).mp hqd
    exact hqp.ne_one (Nat.dvd_one.mp hq1)
  calc
    (t : ℝ) / (2 * (Q : ℝ)) = (1 / (Q : ℝ)) * ((t : ℝ) / 2) := by ring
    _ ≤ (1 / (Q : ℝ)) * ∑ k ∈ Finset.range (2 ^ t), (1 : ℝ) / ((k : ℝ) + 1) := by
      gcongr
      exact harmonic_dyadic t
    _ = ∑ k ∈ Finset.range (2 ^ t), (1 : ℝ) / ((Q : ℝ) * ((k : ℝ) + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by
        have hQne : (Q : ℝ) ≠ 0 := by exact_mod_cast hQpos.ne'
        have hkne : (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp
    _ ≤ ∑ k ∈ Finset.range (2 ^ t), (1 : ℝ) / ((f k : ℕ) : ℝ) := by
      refine Finset.sum_le_sum fun k _ => ?_
      have hle : ((f k : ℕ) : ℝ) ≤ (Q : ℝ) * ((k : ℝ) + 1) := by
        dsimp [f]
        push_cast
        have : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQpos
        linarith
      exact one_div_le_one_div_of_le (by dsimp [f]; positivity) hle
    _ = ∑ a ∈ (Finset.range (2 ^ t)).image f, (1 : ℝ) / (a : ℝ) := by
      rw [Finset.sum_image hinj]
    _ ≤ ∑ a ∈ Aset P M, (1 : ℝ) / (a : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity

lemma pow_two_ge_cube_succ (j : ℕ) (hj : 40 ≤ j) :
    ((j : ℝ) + 1) ^ 3 * ((2 ^ (j / 10) - 1 : ℕ) : ℝ) ^ 4 ≤ (2 ^ j : ℝ) := by
  have h1 : ((2 ^ (j / 10) - 1 : ℕ) : ℝ) ≤ (2 ^ (j / 10) : ℝ) := by
    exact_mod_cast Nat.sub_le (2 ^ (j / 10)) 1
  have hpow : ((2 ^ (j / 10) : ℝ)) ^ 4 = (2 : ℝ) ^ (4 * (j / 10)) := by
    rw [← pow_mul, mul_comm]
  have hrem : 4 * (j / 10) + j / 2 ≤ j := by omega
  have hcube : (j + 1) ^ 3 ≤ 2 ^ (j / 2) := by
    -- Prove by induction for `j ≥ 40` (`k = j / 2 ≥ 20`)
    have hk : ∀ k : ℕ, 20 ≤ k → (2 * k + 2) ^ 3 ≤ 2 ^ k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        have hk2 : 400 ≤ k * k := Nat.mul_le_mul hk hk
        have hk3 : 8000 ≤ k * k * k := by nlinarith
        have h1' : (2 * (k + 1) + 2) ^ 3 ≤ 2 * (2 * k + 2) ^ 3 := by nlinarith
        calc (2 * (k + 1) + 2) ^ 3 ≤ 2 * (2 * k + 2) ^ 3 := h1'
          _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (k + 1) := by rw [pow_succ']
    have hkj : j + 1 ≤ 2 * (j / 2) + 2 := by omega
    exact (Nat.pow_le_pow_left hkj 3).trans (hk (j / 2) (by omega))
  calc
    ((j : ℝ) + 1) ^ 3 * ((2 ^ (j / 10) - 1 : ℕ) : ℝ) ^ 4
        ≤ ((j : ℝ) + 1) ^ 3 * (2 ^ (j / 10) : ℝ) ^ 4 := by gcongr
    _ = ((j : ℝ) + 1) ^ 3 * (2 : ℝ) ^ (4 * (j / 10)) := by rw [hpow]
    _ ≤ (2 : ℝ) ^ (j / 2) * (2 : ℝ) ^ (4 * (j / 10)) := by
        gcongr
        exact_mod_cast hcube
    _ = (2 : ℝ) ^ (4 * (j / 10) + j / 2) := by rw [← pow_add, add_comm]
    _ ≤ (2 : ℝ) ^ j := by
        exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < 2) hrem

end WPDePolignacR2H2

theorem OMA.solution : OMA.R_wp_de_polignac_s_conjecture_R2.H2 := by
  intro d hd _
  let P := max d 3
  have hP3 : 3 ≤ P := le_max_right d 3
  let Q := P.factorial
  have hQpos : 0 < Q := Nat.factorial_pos P
  let r₀ := Q + 2
  let J₀ := 60 * (r₀ + 2)
  let C_asym : ℝ := (240 * (Q : ℝ)) ^ 3 + 1
  let C : ℝ := max C_asym (((J₀ : ℝ) + 1) ^ 3)
  refine ⟨C, le_trans (by positivity) (le_max_left _ _), ?_⟩
  intro i hi hid j
  by_cases hj : j < J₀
  · have hcard :
        ((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter fun p : ℕ =>
          2 ^ (j / 10) ≤ p.minFac ∧ 2 ^ (j / 10) ≤ (p + i).minFac ∧
          2 ^ (j / 10) ≤ (p + d).minFac).card ≤ 2 ^ j := by
      calc _ ≤ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).card := Finset.card_filter_le _ _
        _ = 2 ^ (j + 1) - 2 ^ j := Nat.card_Ico _ _
        _ = 2 ^ j := by rw [pow_succ]; omega
    have hcardR : (((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter fun p : ℕ =>
          2 ^ (j / 10) ≤ p.minFac ∧ 2 ^ (j / 10) ≤ (p + i).minFac ∧
          2 ^ (j / 10) ≤ (p + d).minFac).card : ℝ) ≤ (2 ^ j : ℝ) := by exact_mod_cast hcard
    have hjR : ((j : ℝ) + 1) ^ 3 ≤ ((J₀ : ℝ) + 1) ^ 3 := by gcongr
    calc
      _ ≤ (2 ^ j : ℝ) * ((J₀ : ℝ) + 1) ^ 3 := by gcongr
      _ = ((J₀ : ℝ) + 1) ^ 3 * (2 ^ j : ℝ) := by ring
      _ ≤ C * (2 ^ j : ℝ) := by gcongr; exact le_max_right _ _
  · push Not at hj
    have hj40 : 40 ≤ j := by omega
    have hz2 : 2 ≤ 2 ^ (j / 10) := by
      have : 1 ≤ j / 10 := by omega
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (j / 10) := Nat.pow_le_pow_right (by omega) this
    have hsel := WPDePolignacR2H2.selberg_dyadic_bound hi hid hz2
    dsimp only at hsel
    let R := 2 ^ (j / 10) - 1
    let M := 2 ^ (j / 30) - 1
    have hM1 : 1 ≤ M := by
      have : 1 ≤ j / 30 := by omega
      have : 2 ≤ 2 ^ (j / 30) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (j / 30) := Nat.pow_le_pow_right (by omega) this
      omega
    have hM3 : M ^ 3 ≤ R := by
      have hpow_le : 2 ^ (3 * (j / 30)) ≤ 2 ^ (j / 10) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hMlt : M < 2 ^ (j / 30) := Nat.sub_lt (Nat.two_pow_pos _) (by omega)
      have hM3lt : M ^ 3 < (2 ^ (j / 30)) ^ 3 := Nat.pow_lt_pow_left hMlt (by omega)
      rw [← pow_mul, mul_comm] at hM3lt
      have : M ^ 3 < 2 ^ (j / 10) := lt_of_lt_of_le hM3lt hpow_le
      omega
    let t := j / 30 - r₀
    have ht_pow : 2 ^ t ≤ M / Q := by
      have hQlt : 2 * Q ≤ 2 ^ r₀ := by
        have h1 : Q + 1 < 2 ^ (Q + 1) := Nat.lt_two_pow_self
        have h2 : 2 ^ (Q + 1) * 2 = 2 ^ r₀ := by rw [← pow_succ]
        omega
      have h1 : 2 ^ t * Q ≤ M := by
        have hpow_eq : 2 ^ t * 2 ^ r₀ = 2 ^ (j / 30) := by
          rw [← pow_add, show t + r₀ = j / 30 by omega]
        have htpos : 1 ≤ 2 ^ t := Nat.one_le_two_pow
        have hmul : 2 ^ t * (2 * Q) ≤ 2 ^ t * 2 ^ r₀ := Nat.mul_le_mul_left _ hQlt
        rw [hpow_eq] at hmul
        have hposQ : 1 ≤ 2 ^ t * Q := Nat.mul_pos htpos hQpos
        have h2eq : 2 ^ t * (2 * Q) = 2 ^ t * Q + 2 ^ t * Q := by ring
        omega
      exact (Nat.le_div_iff_mul_le hQpos).mpr h1
    have hA := WPDePolignacR2H2.Aset_harmonic_lower (M := M) hP3 ht_pow
    have hG := WPDePolignacR2H2.Gsum_ge_cube_Aset (P := P) (M := M) (R := R) hP3 hM1 hM3
    have ht_lb : ((j : ℝ) + 1) / (240 * (Q : ℝ)) ≤ (t : ℝ) / (2 * (Q : ℝ)) := by
      have hQposR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQpos
      have ht_nat : j + 1 ≤ 120 * t := by omega
      have ht_real : (j : ℝ) + 1 ≤ 120 * (t : ℝ) := by exact_mod_cast ht_nat
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hG_lb : (((j : ℝ) + 1) / (240 * (Q : ℝ))) ^ 3 ≤ WPDePolignacR2H2.Gsum P R := by
      have h1 : ((j : ℝ) + 1) / (240 * (Q : ℝ)) ≤
          ∑ a ∈ WPDePolignacR2H2.Aset P M, (1 : ℝ) / (a : ℝ) := ht_lb.trans hA
      exact (pow_le_pow_left₀ (by positivity) h1 3).trans hG
    have hGpos : 0 < WPDePolignacR2H2.Gsum P R :=
      lt_of_lt_of_le (by positivity) hG_lb
    have hmain_term :
        (2 ^ j : ℝ) / WPDePolignacR2H2.Gsum P R * ((j : ℝ) + 1) ^ 3 ≤
        (240 * (Q : ℝ)) ^ 3 * (2 ^ j : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hGpos]
      have hmul : ((j : ℝ) + 1) ^ 3 ≤ (240 * (Q : ℝ)) ^ 3 * WPDePolignacR2H2.Gsum P R := by
        rw [div_pow, div_le_iff₀ (by positivity)] at hG_lb
        linarith
      nlinarith [show (0 : ℝ) ≤ (2 ^ j : ℝ) by positivity]
    have herr_term : (R : ℝ) ^ 4 * ((j : ℝ) + 1) ^ 3 ≤ (2 ^ j : ℝ) := by
      rw [mul_comm]
      exact WPDePolignacR2H2.pow_two_ge_cube_succ j hj40
    calc
      (((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter fun p : ℕ =>
          2 ^ (j / 10) ≤ p.minFac ∧ 2 ^ (j / 10) ≤ (p + i).minFac ∧
          2 ^ (j / 10) ≤ (p + d).minFac).card : ℝ) * ((j : ℝ) + 1) ^ 3
          ≤ ((2 ^ j : ℝ) / WPDePolignacR2H2.Gsum P R + (R : ℝ) ^ 4) * ((j : ℝ) + 1) ^ 3 := by
            gcongr
      _ = (2 ^ j : ℝ) / WPDePolignacR2H2.Gsum P R * ((j : ℝ) + 1) ^ 3 +
            (R : ℝ) ^ 4 * ((j : ℝ) + 1) ^ 3 := by ring
      _ ≤ (240 * (Q : ℝ)) ^ 3 * (2 ^ j : ℝ) + (2 ^ j : ℝ) := add_le_add hmain_term herr_term
      _ = C_asym * (2 ^ j : ℝ) := by dsimp [C_asym]; ring
      _ ≤ C * (2 ^ j : ℝ) := by gcongr; exact le_max_left _ _
