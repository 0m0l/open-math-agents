import OMAReductions.R_Erdos402_erdos_402_R3
import Mathlib

-- Reduction Erdos402.erdos_402.R3.H2.R1 of step Erdos402.erdos_402.R3.H2
-- Credit: @zepedroc

/-!
# The valuation-gap case of Graham's gcd conjecture: reduction to the smooth core

The target is Graham's bound `|A| * gcd(a, b) ≤ a` for a finite set `A` of positive integers in
which some prime `p` has two valuations differing by at least two. This is the general case of
the conjecture (the complementary case is a dilate of a squarefree set, settled by
Marica and Schönheim), so the reduction follows the preliminary steps of the published proof:
R. Balasubramanian and K. Soundararajan, On a conjecture of R. L. Graham,
Acta Arith. 75 (1996), 1-38.

Write `n = |A|` and suppose that no pair satisfies the bound. All of the following is proved in
this file (it is the glue of the final theorem):

* dividing by the gcd keeps the gap and the bound, so `A` may be taken primitive (gcd one);
* if `v_q(b) + k ≤ v_q(a)` then `q ^ k * gcd(a, b)` divides `a`, hence `q ^ k < n`: every element
  divides `lcm(1, ..., n - 1)`, and the gap gives `p ^ 2 < n`, so `n ≥ 5`;
* a prime `q` with `n ≤ 2 * q` divides no element (first hypothesis, applied to an element
  divisible by `q` and one that is not);
* neither `n` nor `n - 1` is prime: for a prime `q` with `q ≤ n ≤ q + 1` the valuations at `q` are
  either not constant (first hypothesis) or constant (second hypothesis);
* the gap makes some element non-squarefree.

What is left is the smooth core, split at `n = 7000` exactly as in the parallel reduction
Erdos402.erdos_402.R2 (by other contributors), so that proofs of its two leaves carry over.
The four hypotheses use the form `|A| * gcd(a, b) ≤ a` of the bound.
-/

namespace OMA.R_Erdos402_erdos_402_R3_H2_R1

/-- If `v_q(b) + k ≤ v_q(a)` then `q ^ k * gcd(a, b)` divides `a`. -/
private theorem pow_mul_gcd_dvd {q a b k : ℕ} (hq : q.Prime) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : b.factorization q + k ≤ a.factorization q) : q ^ k * a.gcd b ∣ a := by
  have hg : a.gcd b ≠ 0 := Nat.gcd_ne_zero_left ha
  have hq0 : q ^ k ≠ 0 := pow_ne_zero _ hq.ne_zero
  rw [← Nat.factorization_le_iff_dvd (mul_ne_zero hq0 hg) ha]
  intro r
  rw [Nat.factorization_mul hq0 hg, Nat.factorization_gcd ha hb, hq.factorization_pow]
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.inf_apply, Finsupp.single_apply]
  by_cases hr : q = r
  · subst hr
    rw [if_pos rfl]
    have := inf_le_right (a := a.factorization q) (b := b.factorization q)
    omega
  · rw [if_neg hr, zero_add]
    exact inf_le_left

/-- Without the bound, a prime power dividing a quotient `a / gcd(a, b)` is below `|B|`. -/
private theorem pow_lt_card {B : Finset ℕ} (h0 : 0 ∉ B)
    (hno : ∀ a ∈ B, ∀ b ∈ B, a < B.card * a.gcd b)
    {q a b k : ℕ} (hq : q.Prime) (ha : a ∈ B) (hb : b ∈ B)
    (h : b.factorization q + k ≤ a.factorization q) : q ^ k < B.card := by
  have ha0 : a ≠ 0 := fun h => h0 (h ▸ ha)
  have hb0 : b ≠ 0 := fun h => h0 (h ▸ hb)
  have hd := Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) (pow_mul_gcd_dvd hq ha0 hb0 h)
  by_contra hge
  have hge' : B.card ≤ q ^ k := not_lt.mp hge
  exact lt_irrefl _ (lt_of_lt_of_le (hno a ha b hb)
    ((Nat.mul_le_mul_right (a.gcd b) hge').trans hd))

/-- In a primitive set every prime misses some element. -/
private theorem exists_not_dvd {B : Finset ℕ} (hg : B.gcd id = 1) {q : ℕ} (hq : q.Prime) :
    ∃ b ∈ B, ¬ q ∣ b := by
  by_contra hall
  have hall' : ∀ b ∈ B, q ∣ id b := by
    intro b hb
    by_contra hqb
    exact hall ⟨b, hb, hqb⟩
  have hdvd : q ∣ B.gcd id := Finset.dvd_gcd hall'
  rw [hg] at hdvd
  exact hq.one_lt.ne' (Nat.dvd_one.mp hdvd)

/-- Without the bound, every element of a primitive set divides `lcm(1, ..., |B| - 1)`. -/
private theorem dvd_lcm_Ico {B : Finset ℕ} (h0 : 0 ∉ B) (hg : B.gcd id = 1)
    (hno : ∀ a ∈ B, ∀ b ∈ B, a < B.card * a.gcd b) {a : ℕ} (ha : a ∈ B) :
    a ∣ (Finset.Ico 1 B.card).lcm id := by
  have ha0 : a ≠ 0 := fun h => h0 (h ▸ ha)
  have hL : (Finset.Ico 1 B.card).lcm id ≠ 0 := by
    intro hz
    obtain ⟨x, hx, hx0⟩ := Finset.lcm_eq_zero_iff.mp hz
    have := (Finset.mem_Ico.mp hx).1
    simp only [id] at hx0
    omega
  rw [← Nat.factorization_le_iff_dvd ha0 hL]
  intro q
  by_cases hq : q.Prime
  · obtain ⟨b, hb, hqb⟩ := exists_not_dvd hg hq
    have hbz : b.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hqb
    have hlt := pow_lt_card h0 hno hq ha hb (k := a.factorization q) (by omega)
    have hmem : q ^ a.factorization q ∈ Finset.Ico 1 B.card :=
      Finset.mem_Ico.mpr ⟨Nat.one_le_pow _ _ hq.pos, hlt⟩
    exact (hq.pow_dvd_iff_le_factorization hL).mp (Finset.dvd_lcm (f := id) hmem)
  · rw [Nat.factorization_eq_zero_of_not_prime a hq]
    exact Nat.zero_le _

/-- Without the bound, a primitive set has no element divisible by a prime `q` with
`|B| ≤ 2 * q` (large-prime step). -/
private theorem smooth_of_large_prime
    (boyle : ∀ (A : Finset ℕ) (p : ℕ), 0 ∉ A → p.Prime → A.card ≤ 2 * p →
      (∃ x ∈ A, ∃ y ∈ A, x.factorization p ≠ y.factorization p) →
      ∃ a ∈ A, ∃ b ∈ A, A.card * a.gcd b ≤ a)
    {B : Finset ℕ} (h0 : 0 ∉ B) (hg : B.gcd id = 1)
    (hno : ∀ a ∈ B, ∀ b ∈ B, a < B.card * a.gcd b) {a q : ℕ} (ha : a ∈ B) (hq : q.Prime)
    (hqa : q ∣ a) : 2 * q < B.card := by
  by_contra hle
  obtain ⟨b, hb, hqb⟩ := exists_not_dvd hg hq
  have ha0 : a ≠ 0 := fun h => h0 (h ▸ ha)
  have h1 : 1 ≤ a.factorization q := (hq.dvd_iff_one_le_factorization ha0).mp hqa
  have h2 : b.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hqb
  obtain ⟨u, hu, w, hw, hbound⟩ :=
    boyle B q h0 hq (not_lt.mp hle) ⟨a, ha, b, hb, by omega⟩
  exact absurd hbound (not_le.mpr (hno u hu w hw))

/-- Without the bound, there is no prime `q` with `q ≤ |B| ≤ q + 1`. -/
private theorem no_prime_near_card
    (boyle : ∀ (A : Finset ℕ) (p : ℕ), 0 ∉ A → p.Prime → A.card ≤ 2 * p →
      (∃ x ∈ A, ∃ y ∈ A, x.factorization p ≠ y.factorization p) →
      ∃ a ∈ A, ∃ b ∈ A, A.card * a.gcd b ≤ a)
    (residue : ∀ (A : Finset ℕ) (p : ℕ), 0 ∉ A → p.Prime → p ≤ A.card →
      (∀ x ∈ A, ∀ y ∈ A, x.factorization p = y.factorization p) →
      ∃ a ∈ A, ∃ b ∈ A, (p + 1) * a.gcd b ≤ a)
    {B : Finset ℕ} (h0 : 0 ∉ B) (hno : ∀ a ∈ B, ∀ b ∈ B, a < B.card * a.gcd b)
    {q : ℕ} (hq : q.Prime) (h1 : q ≤ B.card) (h2 : B.card ≤ q + 1) : False := by
  by_cases hc : ∀ x ∈ B, ∀ y ∈ B, x.factorization q = y.factorization q
  · obtain ⟨u, hu, w, hw, hb⟩ := residue B q h0 hq h1 hc
    exact lt_irrefl _ (lt_of_lt_of_le (hno u hu w hw)
      ((Nat.mul_le_mul_right (u.gcd w) h2).trans hb))
  · have hc' : ∃ x ∈ B, ∃ y ∈ B, x.factorization q ≠ y.factorization q := by
      by_contra hne
      apply hc
      intro x hx y hy
      by_contra hxy
      exact hne ⟨x, hx, y, hy, hxy⟩
    have hq2 := hq.two_le
    obtain ⟨u, hu, w, hw, hb⟩ := boyle B q h0 hq (by omega) hc'
    exact absurd hb (not_le.mpr (hno u hu w hw))

/-- Division by the gcd: `A` is a dilate `g * B` of a primitive set `B`. -/
private theorem exists_primitive (A : Finset ℕ) (h0 : 0 ∉ A) (hA : A.Nonempty) :
    ∃ (g : ℕ) (B : Finset ℕ), 0 < g ∧ 0 ∉ B ∧ B.gcd id = 1 ∧ A = B.image (g * ·) := by
  obtain ⟨a0, ha0⟩ := hA
  have ha0' : a0 ≠ 0 := fun h => h0 (h ▸ ha0)
  have hdvd : ∀ a ∈ A, A.gcd id ∣ a := fun a ha => Finset.gcd_dvd (f := id) ha
  have hg : A.gcd id ≠ 0 := by
    intro hz
    have h := hdvd a0 ha0
    rw [hz] at h
    exact ha0' (Nat.eq_zero_of_zero_dvd h)
  refine ⟨A.gcd id, A.image (· / A.gcd id), Nat.pos_of_ne_zero hg, ?_, ?_, ?_⟩
  · intro hz
    obtain ⟨a, ha, haz⟩ := Finset.mem_image.mp hz
    have h := Nat.div_mul_cancel (hdvd a ha)
    rw [haz, zero_mul] at h
    exact h0 (h ▸ ha)
  · rw [Finset.gcd_image]
    exact Finset.gcd_div_id_eq_one ha0 ha0'
  · ext a
    simp only [Finset.mem_image]
    constructor
    · intro ha
      exact ⟨a / A.gcd id, ⟨a, ha, rfl⟩, Nat.mul_div_cancel' (hdvd a ha)⟩
    · rintro ⟨b, ⟨c, hc, rfl⟩, rfl⟩
      rwa [Nat.mul_div_cancel' (hdvd c hc)]

/-- The primitive case: the elementary steps leave exactly the smooth core. -/
private theorem primitive_case
    (boyle : ∀ (A : Finset ℕ) (p : ℕ), 0 ∉ A → p.Prime → A.card ≤ 2 * p →
      (∃ x ∈ A, ∃ y ∈ A, x.factorization p ≠ y.factorization p) →
      ∃ a ∈ A, ∃ b ∈ A, A.card * a.gcd b ≤ a)
    (residue : ∀ (A : Finset ℕ) (p : ℕ), 0 ∉ A → p.Prime → p ≤ A.card →
      (∀ x ∈ A, ∀ y ∈ A, x.factorization p = y.factorization p) →
      ∃ a ∈ A, ∃ b ∈ A, (p + 1) * a.gcd b ≤ a)
    (small : ∀ A : Finset ℕ, 0 ∉ A → A.gcd id = 1 →
      4 ≤ A.card → A.card ≤ 7000 → ¬ A.card.Prime → ¬ (A.card - 1).Prime →
      (¬ ∀ a ∈ A, Squarefree a) →
      (∀ a ∈ A, a ∣ (Finset.Ico 1 A.card).lcm id) →
      (∀ a ∈ A, ∀ p : ℕ, p.Prime → p ∣ a → 2 * p < A.card) →
      ∃ a ∈ A, ∃ b ∈ A, A.card * a.gcd b ≤ a)
    (large : ∀ A : Finset ℕ, 0 ∉ A → A.gcd id = 1 →
      7001 ≤ A.card → ¬ A.card.Prime → ¬ (A.card - 1).Prime →
      (¬ ∀ a ∈ A, Squarefree a) →
      (∀ a ∈ A, a ∣ (Finset.Ico 1 A.card).lcm id) →
      (∀ a ∈ A, ∀ p : ℕ, p.Prime → p ∣ a → 2 * p < A.card) →
      ∃ a ∈ A, ∃ b ∈ A, A.card * a.gcd b ≤ a)
    (B : Finset ℕ) (h0 : 0 ∉ B) (hg : B.gcd id = 1)
    (hgap : ∃ p : ℕ, p.Prime ∧ ∃ x ∈ B, ∃ y ∈ B,
      y.factorization p + 2 ≤ x.factorization p) :
    ∃ a ∈ B, ∃ b ∈ B, B.card * a.gcd b ≤ a := by
  by_contra hno'
  have hno : ∀ a ∈ B, ∀ b ∈ B, a < B.card * a.gcd b := by
    intro a ha b hb
    by_contra h
    exact hno' ⟨a, ha, b, hb, not_lt.mp h⟩
  obtain ⟨p, hp, x, hx, y, hy, hxy⟩ := hgap
  have hp2 : p ^ 2 < B.card := pow_lt_card h0 hno hp hx hy hxy
  have h5 : 5 ≤ B.card := by
    have h4 : 2 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp.two_le 2
    omega
  have hnp : ¬ B.card.Prime := fun hpr =>
    no_prime_near_card boyle residue h0 hno hpr le_rfl (Nat.le_succ _)
  have hnp1 : ¬ (B.card - 1).Prime := fun hpr =>
    no_prime_near_card boyle residue h0 hno hpr (Nat.sub_le _ _) (by omega)
  have hsq : ¬ ∀ a ∈ B, Squarefree a := by
    intro hall
    have hle := (hall x hx).natFactorization_le_one p
    omega
  have hlcm : ∀ a ∈ B, a ∣ (Finset.Ico 1 B.card).lcm id :=
    fun a ha => dvd_lcm_Ico h0 hg hno ha
  have hsm : ∀ a ∈ B, ∀ q : ℕ, q.Prime → q ∣ a → 2 * q < B.card :=
    fun a ha q hq hqa => smooth_of_large_prime boyle h0 hg hno ha hq hqa
  apply hno'
  by_cases hsz : B.card ≤ 7000
  · exact small B h0 hg (by omega) hsz hnp hnp1 hsq hlcm hsm
  · exact large B h0 hg (by omega) hnp hnp1 hsq hlcm hsm

/-- **Large-prime theorem**, in scale-invariant form. If a prime `p` with `|A| ≤ 2 * p` has
two different valuations on `A` (for a primitive set: `p` divides some element), then Graham's
bound holds. This is the classical step that removes large prime factors before the main
argument; the reductions Erdos402.erdos_402.R1 and Erdos402.erdos_402.R2 call it Boyle's
theorem, after R. D. Boyle, On a problem of R. L. Graham, Acta Arith. 34 (1978), 163-177. -/
def H1 : Prop :=
  ∀ (A : Finset ℕ) (p : ℕ), 0 ∉ A → p.Prime → A.card ≤ 2 * p →
    (∃ x ∈ A, ∃ y ∈ A, x.factorization p ≠ y.factorization p) →
    ∃ a ∈ A, ∃ b ∈ A, A.card * a.gcd b ≤ a

/-- **Residue lemma** (the pigeonhole argument modulo `p` behind the cases `|A| = p`, due to
Szemerédi, and `|A| = p + 1`, due to W. Y. Vélez, Some remarks on a number theoretic problem
of Graham, Acta Arith. 32 (1977)). If all elements of `A` have the same valuation at a prime
`p ≤ |A|`, then two of them are congruent modulo `p` after removing the common power of `p`,
which forces a quotient `a / gcd(a, b) ≥ p + 1`. -/
def H2 : Prop :=
  ∀ (A : Finset ℕ) (p : ℕ), 0 ∉ A → p.Prime → p ≤ A.card →
    (∀ x ∈ A, ∀ y ∈ A, x.factorization p = y.factorization p) →
    ∃ a ∈ A, ∃ b ∈ A, (p + 1) * a.gcd b ≤ a

/-- **Smooth core, finite range** (small cardinalities, which the published proof settles by
a combinatorial criterion on primes between `|A|` and `2 * |A|` and a finite verification).
Primitive, not all squarefree, `4 ≤ |A| ≤ 7000`, `|A|` and `|A| - 1` composite, every element
dividing `lcm(1, ..., |A| - 1)` and every prime factor below `|A| / 2`. It is implied by the
first hypothesis of reduction Erdos402.erdos_402.R2, which is already proved in the repository
(proofs/Erdos402.erdos_402.R2.H1.lean, by other contributors). -/
def H3 : Prop :=
  ∀ A : Finset ℕ, 0 ∉ A → A.gcd id = 1 →
    4 ≤ A.card → A.card ≤ 7000 → ¬ A.card.Prime → ¬ (A.card - 1).Prime →
    (¬ ∀ a ∈ A, Squarefree a) →
    (∀ a ∈ A, a ∣ (Finset.Ico 1 A.card).lcm id) →
    (∀ a ∈ A, ∀ p : ℕ, p.Prime → p ∣ a → 2 * p < A.card) →
    ∃ a ∈ A, ∃ b ∈ A, A.card * a.gcd b ≤ a

/-- **Smooth core, large sets** (the open core: Szegedy 1986 and Zaharescu 1987 for
sufficiently large `|A|`, Balasubramanian and Soundararajan 1996 in general, by the method of
primes between `|A|` and `2 * |A|` with explicit prime-counting estimates). The same normal
form with `|A| ≥ 7001`; it is implied by the second hypothesis of reduction
Erdos402.erdos_402.R2. -/
def H4 : Prop :=
  ∀ A : Finset ℕ, 0 ∉ A → A.gcd id = 1 →
    7001 ≤ A.card → ¬ A.card.Prime → ¬ (A.card - 1).Prime →
    (¬ ∀ a ∈ A, Squarefree a) →
    (∀ a ∈ A, a ∣ (Finset.Ico 1 A.card).lcm id) →
    (∀ a ∈ A, ∀ p : ℕ, p.Prime → p ∣ a → 2 * p < A.card) →
    ∃ a ∈ A, ∃ b ∈ A, A.card * a.gcd b ≤ a

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos402_erdos_402_R3.H2 := by
  intro boyle residue small large A h0 hA hgap
  obtain ⟨g, B, hgpos, hB0, hBg, rfl⟩ := exists_primitive A h0 hA
  have hinj : Function.Injective (g * ·) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left hgpos h
  have hcard : (B.image (g * ·)).card = B.card := Finset.card_image_of_injective B hinj
  have hgapB : ∃ p : ℕ, p.Prime ∧ ∃ x ∈ B, ∃ y ∈ B,
      y.factorization p + 2 ≤ x.factorization p := by
    obtain ⟨p, hp, x, hx, y, hy, hxy⟩ := hgap
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    have hu0 : u ≠ 0 := fun h => hB0 (h ▸ hu)
    have hv0 : v ≠ 0 := fun h => hB0 (h ▸ hv)
    simp only [Nat.factorization_mul hgpos.ne' hu0, Nat.factorization_mul hgpos.ne' hv0,
      Finsupp.coe_add, Pi.add_apply] at hxy
    exact ⟨p, hp, u, hu, v, hv, by omega⟩
  obtain ⟨a, ha, b, hb, hab⟩ :=
    primitive_case boyle residue small large B hB0 hBg hgapB
  refine ⟨g * a, Finset.mem_image_of_mem _ ha, g * b, Finset.mem_image_of_mem _ hb, ?_⟩
  rw [hcard, Nat.gcd_mul_left]
  calc g * a.gcd b * B.card = g * (B.card * a.gcd b) := by ring
    _ ≤ g * a := Nat.mul_le_mul_left g hab

end OMA.R_Erdos402_erdos_402_R3_H2_R1
