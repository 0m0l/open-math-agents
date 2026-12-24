import OMAStatements.S_oeis_a158979

/-!
# A158979 via a truncated divisor sum and its Liouville twist

Credit: @0thomas

For m > 1 list the logarithms of its prime factors with multiplicity.
Write W(m,t) for the alternating sum of (t - sum S)₊ over all sublists S.
Thus a divisor with exponents bₚ occurs with multiplicity ∏ binom(vₚ(m),bₚ).
Only divisors below exp(t) contribute. The exact identity proved here is

  W(m,t) - λ(m) W(m,log m - t) = log m · 1_{m prime}.

It vanishes even at proper prime powers. The difference on the left on
an empty list is the identity function of t. Adjoining a factor takes
one finite difference. Two such differences annihilate a linear function.

Use t = 2 log N on N ≤ i < 2N. Both divisor cutoffs have order N² for
each fixed quartic, although the values themselves have order N⁴.
Split the untwisted weight into a short sum supported on d < N^(9/10)
and a triangular weight supported on N^(4/5) < d < N². Here d is the
product of the primes chosen by a sublist. The proof is conditional on
three mean estimates. No uniformity in a is required. The local Euler
product for the short mean is greater than 53/10. Each of the other
two means may lose 13/5, leaving 1/10 in logarithmic prime weight.
-/

namespace OMA.R_oeis_a158979_R3

open Finset

/-- The short weighted sum has mean at least 53/10 on arbitrarily late blocks. -/
def H1 : Prop :=
  ∀ f : ℕ → ℕ, (f = (fun i => i^4 + (i+1)^4) ∨
    ∃ a : ℕ, 0 < a ∧ f = (fun i => a^4 + ((2*i+1)*a+1)^4)) →
  ∀ B : ℕ, ∃ N : ℕ, B < N ∧
    (53 / 10 : ℝ) * N ≤ ∑ i ∈ range N,
      let L := (f (N+i)).primeFactorsList.map (fun p : ℕ => Real.log (p : ℝ))
      let W := fun t : ℝ =>
        (L.sublists'.map fun S => (-1 : ℝ) ^ S.length * max (t - S.sum) 0).sum
      let u := Real.log N / 10
      12 * W (9*u) - 11 * W (8*u)

/-- A one-sided estimate for the alternating sum in the middle divisor range.
The tent vanishes outside the interval from 8u to 20u and peaks at 9u. -/
def H2 : Prop :=
  ∀ f : ℕ → ℕ, (f = (fun i => i^4 + (i+1)^4) ∨
    ∃ a : ℕ, 0 < a ∧ f = (fun i => a^4 + ((2*i+1)*a+1)^4)) →
  ∃ B : ℕ, ∀ N : ℕ, B < N →
    -((13 / 5 : ℝ) * N) ≤ ∑ i ∈ range N,
      let L := (f (N+i)).primeFactorsList.map (fun p : ℕ => Real.log (p : ℝ))
      let u := Real.log N / 10
      (L.sublists'.map fun S =>
        (-1 : ℝ) ^ S.length * max (min (11 * (S.sum - 8*u)) (20*u - S.sum)) 0).sum

/-- A one-sided mean bound for the complementary Liouville-weighted sum. -/
def H3 : Prop :=
  ∀ f : ℕ → ℕ, (f = (fun i => i^4 + (i+1)^4) ∨
    ∃ a : ℕ, 0 < a ∧ f = (fun i => a^4 + ((2*i+1)*a+1)^4)) →
  ∃ B : ℕ, ∀ N : ℕ, B < N →
    (∑ i ∈ range N,
      let m := f (N+i)
      let L := m.primeFactorsList.map (fun p : ℕ => Real.log (p : ℝ))
      (ArithmeticFunction.liouville m : ℝ) * (L.sublists'.map fun S =>
        (-1 : ℝ) ^ S.length * max (Real.log m - 2 * Real.log N - S.sum) 0).sum)
      ≤ (13 / 5 : ℝ) * N

/-- The two kernels add to the original truncated linear weight. -/
lemma tent_identity (x u : ℝ) (hu : 0 ≤ u) :
    max (20*u - x) 0 = 12 * max (9*u - x) 0 - 11 * max (8*u - x) 0 +
      max (min (11 * (x - 8*u)) (20*u - x)) 0 := by
  rcases le_total x (8*u) with hx | hx
  · rw [min_eq_left (by linarith : 11 * (x - 8*u) ≤ 20*u - x),
      max_eq_right (by linarith : 11 * (x - 8*u) ≤ 0),
      max_eq_left (by linarith : 0 ≤ 20*u - x),
      max_eq_left (by linarith : 0 ≤ 9*u - x), max_eq_left (sub_nonneg.mpr hx)]
    ring
  rw [max_eq_right (sub_nonpos.mpr hx)]
  rcases le_total x (9*u) with hy | hy
  · rw [min_eq_left (by linarith : 11 * (x - 8*u) ≤ 20*u - x),
      max_eq_left (by linarith : 0 ≤ 11 * (x - 8*u)),
      max_eq_left (by linarith : 0 ≤ 20*u - x), max_eq_left (sub_nonneg.mpr hy)]
    ring
  · rw [min_eq_right (by linarith : 20*u - x ≤ 11 * (x - 8*u)),
      max_eq_right (sub_nonpos.mpr hy)]
    ring

lemma split_sum (l : List (List ℝ)) (u : ℝ) (hu : 0 ≤ u) :
    let W := fun t : ℝ =>
      (l.map fun S => (-1 : ℝ) ^ S.length * max (t - S.sum) 0).sum
    W (20*u) = 12 * W (9*u) - 11 * W (8*u) +
      (l.map fun S =>
        (-1 : ℝ) ^ S.length * max (min (11 * (S.sum - 8*u)) (20*u - S.sum)) 0).sum := by
  dsimp only
  induction l with
  | nil => simp
  | cons S l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [tent_identity S.sum u hu, ih]
    ring

/-- Inserting a prime factor gives a first difference of the truncated sum. -/
lemma weight_cons (x t : ℝ) (L : List ℝ) :
    ((x :: L).sublists'.map fun S =>
      (-1 : ℝ) ^ S.length * max (t - S.sum) 0).sum =
    (L.sublists'.map fun S => (-1 : ℝ) ^ S.length * max (t - S.sum) 0).sum -
    (L.sublists'.map fun S => (-1 : ℝ) ^ S.length * max (t - x - S.sum) 0).sum := by
  rw [List.sublists'_cons, List.map_append, List.sum_append, List.map_map,
    sub_eq_add_neg]
  congr 1
  rw [← neg_one_mul (List.sum _), ← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro S _
  simp only [Function.comp_apply, List.length_cons, List.sum_cons, pow_succ,
    ← sub_sub]
  ring

/-- Reflection converts the truncated sum into a finite difference of a linear function. -/
lemma reflect_weight (L : List ℝ) (t : ℝ) :
    let W := fun (l : List ℝ) (u : ℝ) =>
      (l.sublists'.map fun S => (-1 : ℝ) ^ S.length * max (u - S.sum) 0).sum
    W L t - (-1 : ℝ) ^ L.length * W L (L.sum - t) =
      if L.length = 0 then t else if L.length = 1 then L.sum else 0 := by
  dsimp only
  induction L generalizing t with
  | nil =>
    simp only [List.sublists'_nil, List.map_singleton, List.length_nil, List.sum_nil,
      List.sum_singleton, pow_zero, one_mul, sub_zero, zero_sub, if_true]
    rcases le_total 0 t with ht | ht
    · rw [max_eq_left ht, max_eq_right (neg_nonpos.mpr ht), sub_zero]
    · rw [max_eq_right ht, max_eq_left (neg_nonneg.mpr ht), zero_sub, neg_neg]
  | cons x L ih =>
    rw [List.sum_cons, List.length_cons, pow_succ, weight_cons, weight_cons,
      show x + L.sum - t - x = L.sum - t by ring,
      show x + L.sum - t = L.sum - (t - x) by ring]
    have h := congrArg₂ (fun a b : ℝ => a - b) (ih t) (ih (t - x))
    by_cases hL : L.length = 0
    · have hnil := List.length_eq_zero_iff.mp hL
      subst L
      simp only [List.length_nil, List.sum_nil, add_zero, if_true, Nat.zero_add,
        one_ne_zero, if_false] at h ⊢
      linarith
    · simp only [Nat.succ_ne_zero, Nat.succ.injEq, hL, if_false] at h ⊢
      linarith

lemma sum_factor_logs (m : ℕ) (hm : m ≠ 0) :
    (m.primeFactorsList.map (fun p : ℕ => Real.log (p : ℝ))).sum = Real.log m := by
  have hn : ∀ x ∈ m.primeFactorsList.map (fun p : ℕ => (p : ℝ)), x ≠ 0 := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact_mod_cast (Nat.pos_of_mem_primeFactorsList hp).ne'
  simpa only [List.map_map, Function.comp_def, ← Nat.cast_list_prod,
    Nat.prod_primeFactorsList hm] using (Real.log_list_prod hn).symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d750674bcade66b901d92dacab99cb31e6da4c4/proofs/TwinPrimes.twin_primes.R2.H3.R1.H1.lean#L43-L47 (via LTS Wiki)
lemma liouville_cast_eq_neg_one_pow (n : ℕ) (hn : n ≠ 0) :
    ((ArithmeticFunction.liouville n : ℤ) : ℝ) = (-1 : ℝ) ^ n.primeFactorsList.length := by
  rw [ArithmeticFunction.liouville_apply hn, ArithmeticFunction.cardFactors_apply]
  push_cast
  rfl

/-- The duality formula selects primes with their logarithmic weights. -/
lemma prime_weight (m : ℕ) (hm : 1 < m) (t : ℝ) :
    let L := m.primeFactorsList.map (fun p : ℕ => Real.log (p : ℝ))
    let W := fun u : ℝ =>
      (L.sublists'.map fun S => (-1 : ℝ) ^ S.length * max (u - S.sum) 0).sum
    W t - (ArithmeticFunction.liouville m : ℝ) * W (Real.log m - t) =
      if m.Prime then Real.log m else 0 := by
  have hm0 : m ≠ 0 := by omega
  have hL : m.primeFactorsList.length ≠ 0 :=
    fun h => (Nat.primeFactorsList_ne_nil m).mpr hm (List.length_eq_zero_iff.mp h)
  have he : m.primeFactorsList.length = 1 ↔ m.Prime :=
    ArithmeticFunction.cardFactors_eq_one_iff_prime
  have h := reflect_weight (m.primeFactorsList.map (fun p : ℕ => Real.log (p : ℝ))) t
  dsimp only at h ⊢
  rw [liouville_cast_eq_neg_one_pow m hm0]
  simpa only [List.length_map, hL, if_false, he, sum_factor_logs m hm0] using h

/-- On arbitrarily late blocks the hypotheses imply a linear lower bound
for the weighted prime count. -/
lemma prime_mass (h₁ : H1) (h₂ : H2) (h₃ : H3) (f : ℕ → ℕ)
    (hf : f = (fun i => i^4 + (i+1)^4) ∨
      ∃ a : ℕ, 0 < a ∧ f = (fun i => a^4 + ((2*i+1)*a+1)^4))
    (hgt : ∀ i, 0 < i → 1 < f i) :
    ∃ c : ℝ, 0 < c ∧ ∀ B : ℕ, ∃ N : ℕ, B < N ∧
      c * N ≤ ∑ i ∈ range N, if (f (N+i)).Prime then Real.log (f (N+i)) else 0 := by
  have hlow := h₁ f hf
  obtain ⟨K, hmid⟩ := h₂ f hf
  obtain ⟨J, hhigh⟩ := h₃ f hf
  refine ⟨1/10, by norm_num, fun B => ?_⟩
  obtain ⟨N, hN, hlo⟩ := hlow (max K (max J B))
  obtain ⟨hk, hjb⟩ := max_lt_iff.mp hN
  obtain ⟨hj, hb⟩ := max_lt_iff.mp hjb
  have hmi := hmid N hk
  have hhi := hhigh N hj
  have hu : 0 ≤ Real.log N / 10 :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))) (by norm_num)
  refine ⟨N, hb, ?_⟩
  have hid (i : ℕ) := prime_weight (f (N+i)) (hgt _ (by omega)) (2 * Real.log N)
  have hs (l : List (List ℝ)) := split_sum l (Real.log N / 10) hu
  dsimp only at hid hlo hhi hmi hs
  rw [show 20 * (Real.log N / 10) = 2 * Real.log N by ring] at hs hmi
  simp_rw [← hid, hs]
  rw [sum_sub_distrib, sum_add_distrib]
  linarith only [hlo, hmi, hhi]

lemma unbounded (h₁ : H1) (h₂ : H2) (h₃ : H3) (f : ℕ → ℕ)
    (hf : f = (fun i => i^4 + (i+1)^4) ∨
      ∃ a : ℕ, 0 < a ∧ f = (fun i => a^4 + ((2*i+1)*a+1)^4))
    (hgt : ∀ i, 0 < i → 1 < f i) (B : ℕ) :
    ∃ i : ℕ, B < i ∧ (f i).Prime := by
  obtain ⟨c, hc, h⟩ := prime_mass h₁ h₂ h₃ f hf hgt
  obtain ⟨N, hN, hmass⟩ := h B
  by_contra hn
  have hz : (∑ i ∈ range N, if (f (N+i)).Prime then Real.log (f (N+i)) else 0) = 0 := by
    refine sum_eq_zero fun i _ => if_neg (fun hp => hn ⟨N+i, by omega, hp⟩)
  rw [hz] at hmass
  exact (not_lt.mpr hmass) (mul_pos hc (by exact_mod_cast Nat.zero_lt_of_lt hN))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a158979.main := by
  intro h₁ h₂ h₃
  constructor
  · intro a ha
    obtain ⟨i, _, hp⟩ := unbounded h₁ h₂ h₃ (fun i => a^4 + ((2*i+1)*a+1)^4)
      (.inr ⟨a, ha, rfl⟩) (by
        intro j _
        have ha' : 0 < a^4 := by positivity
        have hb : 0 < ((2*j+1)*a+1)^4 := by positivity
        omega) 0
    exact ⟨(2*i+1)*a+1, by rw [add_mul, one_mul]; omega, hp⟩
  · apply Set.infinite_of_forall_exists_gt
    intro B
    obtain ⟨i, hi, hp⟩ := unbounded h₁ h₂ h₃ (fun i => i^4 + (i+1)^4)
      (.inl rfl) (by
        intro j hj
        have ha : 0 < j^4 := by positivity
        have hb : 0 < (j+1)^4 := by positivity
        omega) B
    exact ⟨i, hp, hi⟩

end OMA.R_oeis_a158979_R3
