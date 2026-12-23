import OMAReductions.R_TwinPrimes_twin_primes_R3_H2_R3
import Mathlib

/-!
# Parity cancellation for the quadratic cutoff

At the exact centre, the divisor sum on a squarefree shift is an iterated
centred difference with steps equal to half the logarithms of its prime
factors. Reflection replaces the truncated square by a polynomial, which
three differences annihilate. Thus every even order at least four vanishes.
At order five the two outer differences compare the three-step profile at
the sum and the difference of their steps. This leaves an elementary shape
inequality and a signed estimate restricted to odd orders at least seven.
-/

namespace OMA.R_TwinPrimes_twin_primes_R3_H2_R3_H3_R1

open Finset Filter ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius Classical

private noncomputable def diff (a : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f (x + a) - f (x - a)

private noncomputable def profile (l : List ℝ) : ℝ → ℝ :=
  l.foldr diff (fun x => (max x 0)^2)

/-- The three-step profile decreases away from its centre on the positive ray. -/
def H1 : Prop :=
  let D := fun (a : ℝ) (f : ℝ → ℝ) (x : ℝ) => f (x + a) - f (x - a)
  ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c →
    AntitoneOn (D a (D b (D c (fun x => (max x 0)^2)))) (Set.Ici 0)

/-- The residual signed estimate uses only odd factor counts of at least seven. -/
def H2 : Prop :=
  ∀ u : ℝ, 0 < u → ∀ᶠ x : ℕ in atTop,
    let P := (Ioc x (2*x)).filter Nat.Prime
    let B := (P.filter (fun p => Squarefree (p+2))).filter fun p =>
      ∀ q : ℕ, q ∈ (p+2).primeFactors → u^2 * Real.log x < Real.log q
    let R := B.filter fun p => 7 ≤ (p+2).primeFactorsList.length ∧
      Odd (p+2).primeFactorsList.length
    let G := fun p : ℕ => Real.log p *
      ∑ d ∈ (p+2).divisors, (μ d:ℝ) * (max (Real.log (p+2:ℕ)/2 - Real.log d) 0)^2
    (∑ p ∈ R, G p) ≤ 0.07836 * (x*Real.log x)

lemma expand (p m : ℕ) (hp : p.Prime) (h : p.Coprime m) (f : ℕ → ℝ) :
    (∑ d ∈ (p*m).divisors, (μ d : ℝ) * f d) =
      (∑ d ∈ m.divisors, (μ d : ℝ) * f d) -
      ∑ d ∈ m.divisors, (μ d : ℝ) * f (p*d) := by
  rw [h.divisors_mul, sum_map]
  change (∑ z ∈ (p.divisors ×ˢ m.divisors).attach,
    (μ (z.val.1 * z.val.2) : ℝ) * f (z.val.1 * z.val.2)) = _
  rw [sum_attach (f := fun z : ℕ × ℕ => (μ (z.1*z.2) : ℝ) * f (z.1*z.2)),
    sum_product, hp.divisors, sum_pair hp.ne_one.symm]
  simp only [one_mul, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun d hd => ?_
  rw [isMultiplicative_moebius.map_mul_of_coprime (h.of_dvd_right (Nat.mem_divisors.mp hd).1),
    moebius_apply_prime hp]
  push_cast
  ring

private noncomputable def step (p : ℕ) : ℝ := Real.log p / 2

private lemma as_profile (l : List ℕ) (hl : ∀ p ∈ l, Nat.Prime p) (hs : Squarefree l.prod)
    (x : ℝ) :
    (∑ d ∈ l.prod.divisors, (μ d : ℝ) *
      (max (x + Real.log l.prod / 2 - Real.log d) 0)^2) =
      profile (l.map step) x := by
  induction l generalizing x with
  | nil => simp [profile]
  | cons p l ih =>
    rw [List.prod_cons] at hs ⊢
    obtain ⟨hc, _, ht⟩ := Nat.squarefree_mul_iff.mp hs
    have hp := hl p (by simp)
    have hq : ∀ q ∈ l, Nat.Prime q := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    rw [expand p l.prod hp hc (fun d => (max
      (x + Real.log (p * l.prod : ℕ) / 2 - Real.log d) 0)^2)]
    change _ = profile (l.map step) (x + step p) - profile (l.map step) (x - step p)
    rw [← ih hq ht, ← ih hq ht]
    have h0 := ht.ne_zero
    have hp0 := hp.ne_zero
    congr 1
    · refine sum_congr rfl fun d _ => ?_
      rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
      unfold step
      ring_nf
    · refine sum_congr rfl fun d hd => ?_
      have hd0 := Nat.pos_of_mem_divisors hd
      rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)]
      unfold step
      ring_nf

private lemma reflection (l : List ℝ) (x : ℝ) :
    profile l x + (-1:ℝ)^l.length * profile l (-x) =
      l.foldr diff (fun t => t^2) x := by
  induction l generalizing x with
  | nil =>
    change (max x 0)^2 + (-1:ℝ)^0 * (max (-x) 0)^2 = x^2
    rcases le_total x 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
      ring
    rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    ring
  | cons a l ih =>
    rw [List.length_cons, pow_succ, List.foldr_cons, diff, ← ih, ← ih]
    have he : profile (a :: l) = diff a (profile l) := rfl
    rw [he, diff, diff, show -x + a = -(x-a) by ring, show -x - a = -(x+a) by ring]
    ring

private lemma vanish (l : List ℝ) (hl : 3 ≤ l.length) (x : ℝ) :
    l.foldr diff (fun t => t^2) x = 0 := by
  induction l generalizing x with
  | nil => simp at hl
  | cons a l ih =>
    by_cases h : 3 ≤ l.length
    · rw [List.foldr_cons, diff, ih h, ih h, sub_self]
    rw [List.length_cons] at hl
    have eq : l.length = 2 := by omega
    rcases l with _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩ <;> simp at eq
    simp only [List.foldr_cons, List.foldr_nil, diff]
    ring

private lemma even_zero (l : List ℝ) (hl : 3 ≤ l.length) (he : Even l.length) :
    profile l 0 = 0 := by
  have h := reflection l 0
  rw [vanish l hl, he.neg_one_pow, neg_zero, one_mul] at h
  linarith

private lemma five (h : H1) (a b c d e : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) : profile [a,b,c,d,e] 0 ≤ 0 := by
  let f := profile [c,d,e]
  have mono : AntitoneOn f (Set.Ici 0) := h c d e hc hd he
  have symm (x : ℝ) : f (-x) = f x := by
    have hr := reflection [c,d,e] x
    rw [vanish _ (by simp)] at hr
    change f x + (-1:ℝ)^3 * f (-x) = 0 at hr
    linarith
  have hab : f (a + b) ≤ f (a - b) := by
    rcases le_total b a with hba | hab
    · exact mono (sub_nonneg.mpr hba) (add_nonneg ha hb) (by linarith)
    rw [← symm (a-b)]
    exact mono (show 0 ≤ -(a-b) by linarith) (add_nonneg ha hb) (by linarith)
  change diff a (diff b f) 0 ≤ 0
  simp only [diff, zero_add, zero_sub]
  rw [show -a + b = -(a-b) by ring, show -a - b = -(a+b) by ring, symm, symm]
  linarith

private lemma discard (h : H1) (m : ℕ) (hm : Squarefree m)
    (hl : 4 ≤ m.primeFactorsList.length)
    (ho : ¬ (7 ≤ m.primeFactorsList.length ∧ Odd m.primeFactorsList.length)) :
    (∑ d ∈ m.divisors, (μ d : ℝ) * (max (Real.log m / 2 - Real.log d) 0)^2) ≤ 0 := by
  have e := Nat.prod_primeFactorsList hm.ne_zero
  have he := as_profile m.primeFactorsList
    (fun _ hp => Nat.prime_of_mem_primeFactorsList hp) (by rwa [e]) 0
  rw [e, zero_add] at he
  rw [he]
  rcases Nat.even_or_odd m.primeFactorsList.length with hv | hv
  · exact le_of_eq (even_zero _ (by simpa using (show 3 ≤ m.primeFactorsList.length by omega))
      (by simpa using hv))
  have h5 : m.primeFactorsList.length = 5 := by
    obtain ⟨k,hk⟩ := hv
    have := mt (fun h7 => And.intro h7 (show Odd m.primeFactorsList.length from ⟨k,hk⟩)) ho
    omega
  generalize m.primeFactorsList = l at h5 ⊢
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, t⟩⟩⟩⟩⟩⟩ <;> simp at h5
  have hs (p : ℕ) : 0 ≤ step p := div_nonneg (Real.log_natCast_nonneg p) (by norm_num)
  exact five h _ _ _ _ _ (hs a) (hs b) (hs c) (hs d) (hs e)

theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R3_H2_R3.H3 := by
  intro h1 h2 u hu
  filter_upwards [h2 u hu] with x hx
  intro P B R G
  let S := B.filter fun p => 7 ≤ (p+2).primeFactorsList.length ∧ Odd (p+2).primeFactorsList.length
  change (∑ p ∈ S, G p) ≤ _ at hx
  refine le_trans ?_ hx
  have hsub : S ⊆ R := by
    intro p hp
    obtain ⟨hB,hl,_⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hB,by omega⟩
  rw [← sum_sdiff hsub]
  refine add_le_of_nonpos_left (sum_nonpos fun p hp => ?_)
  obtain ⟨hr,hs⟩ := mem_sdiff.mp hp
  obtain ⟨hb,hl⟩ := mem_filter.mp hr
  have hm := (mem_filter.mp (mem_filter.mp hb).1).2
  exact mul_nonpos_of_nonneg_of_nonpos (Real.log_natCast_nonneg p)
    (discard h1 (p+2) hm hl (fun he => hs (mem_filter.mpr ⟨hb,he⟩)))

end OMA.R_TwinPrimes_twin_primes_R3_H2_R3_H3_R1
