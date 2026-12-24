import FormalConjectures.GreensOpenProblems.«58»

-- Credit: @yuka30240
/-!
# Green 58 via the distribution of both diagonal multiplicities

For each popular integer sum apply the larger sieve to its representation fiber.
Apply it again to the set of popular sums. Pollard's inequality controls the
upper tail of the support convolution, so there are fewer than floor N^0.43
sums with that many representations, unconditionally under the projection bounds.

H1 is a separate mean estimate for an arbitrary set tested against arbitrary
residue masks. A paper argument uses products of additive frequencies at
separated denominators. See desk note 3034208 on Green58.green_58. It permits
a second and third cutoff, after which at most N^0.979 pairs are on crowded
diagonals, with cutoff floor N^0.251. Reflection gives the other direction.
H2 asks for modular mixing only in this remaining case and is open.

For H1, at scales u = log p / log N, choose m with 1-d < m*u < d.
The mean of the normalized convolution is at most 1/4 plus a vanishing
error on compact subintervals of these scales, and at most 1/2 elsewhere.
For d = 0.605 the good scales cover (0,0.251]. For d = 0.548 use
(0,0.109), (0.114,0.136), (0.151,0.182), (0.227,0.273), length 0.208
in all. The limiting upper bounds are 0.06275 and 0.133, respectively.

The divisor bounds, elementary Mertens estimate and trimming are adapted from
the author's R2. The representation-fiber idea builds on @mikec-ai's
green58/growth.md in math-research (910fb321) and on Section 2 of OpenAI,
The additive indecomposability of the primes. The proof of Pollard's theorem
uses the union/intersection transform.
-/
namespace OMA.R_Green58_green_58_R3
open Finset Filter
open scoped Pointwise Classical

/-- A large-sieve estimate on a single set with arbitrary masks, independent of any prime grid. -/
def H1 : Prop :=
  ∀ a d M : ℝ,
    ((a = 0.251 ∧ d = 0.605 ∧ M = 0.0629) ∨ (a = 0.37 ∧ d = 0.548 ∧ M = 0.134)) →
    ∀ᶠ N : ℕ in atTop, ∀ D : Finset ℕ, D ⊆ Icc 1 (2*N) → (N:ℝ)^d ≤ D.card →
      ∀ S T : ∀ p : ℕ, Finset (ZMod p),
        let P := Nat.primesLE ⌊(N:ℝ)^a⌋₊ \ Nat.primesLE 10000
        (∀ p ∈ P, (S p).card+(T p).card ≤ p) →
        (∑ p ∈ P, Real.log p * ∑ s ∈ D, ((S p).addConvolution (T p) s:ℝ)/(p:ℝ)^2) ≤
          M*Real.log N*D.card

/-- The remaining mixing question. Only a small fraction of the grid points
may lie on diagonals with high multiplicity, for each of the two directions. -/
def H2 : Prop :=
  ∀ᶠ N : ℕ in atTop,
    let K := ⌊(N:ℝ)^(0.49:ℝ)/2⌋₊
    ∀ A B : Finset ℕ, A ⊆ Icc 1 N → B ⊆ Icc 1 N → A.card = K → B.card = K →
      (∀ Y ∈ ({B, B.image (fun x => N+1-x)} : Finset (Finset ℕ)),
        let r := fun s => ((A ×ˢ Y).filter fun z => z.1+z.2=s).card
        (∑ s ∈ (A+Y).filter (fun s => ⌊(N:ℝ)^(0.251:ℝ)⌋₊ ≤ r s), (r s:ℝ)) ≤
          (N:ℝ)^(0.979:ℝ)) →
      ∃ p ∈ Nat.primesLE K, ∃ a ∈ A, ∃ b ∈ B, (a:ZMod p) = -(b:ZMod p)

lemma logp_pos {p : ℕ} (hp : p.Prime) : 0 ≤ Real.log p :=
  Real.log_nonneg (by exact_mod_cast hp.one_lt.le)

lemma divisor_log {d : ℕ} (hd : 0 < d) (U : Finset ℕ)
    (hu : ∀ p ∈ U, p.Prime ∧ p ∣ d) :
    ∑ p ∈ U, Real.log (p:ℝ) ≤ Real.log d := by
  have hsub : U ⊆ d.primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨(hu p hp).1,(hu p hp).2,hd.ne'⟩
  have hdiv : (∏ p ∈ U, p) ∣ d :=
    dvd_trans (prod_dvd_prod_of_subset U d.primeFactors id hsub) (Nat.prod_primeFactors_dvd _)
  have hpos : ∀ p ∈ U, 0 < (p:ℝ) := fun p hp => by exact_mod_cast (hu p hp).1.pos
  rw [← Real.log_prod (fun p hp => (hpos p hp).ne')]
  exact Real.log_le_log (prod_pos hpos) (by rw [← Nat.cast_prod];exact Nat.cast_le.mpr (Nat.le_of_dvd hd hdiv))

lemma pair_weight {N x y : ℕ} (hN : 0 < N) (hx : x ≤ N) (hy : y ≤ N)
    (U : Finset ℕ) (hu : ∀ p ∈ U, p.Prime) :
    (∑ p ∈ U, if (y:ZMod p) = x then Real.log p else 0) ≤
      Real.log N + if y = x then (∑ p ∈ U, Real.log p) else 0 := by
  by_cases e : y = x
  · subst y
    simpa using (Real.log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast hN))
  rw [if_neg e,add_zero,← Finset.sum_filter]
  rcases lt_or_gt_of_ne e with h|h
  · refine (divisor_log (d:=x-y) (by omega) _ ?_).trans
      (Real.log_le_log (by exact_mod_cast (show 0<x-y by omega)) (by exact_mod_cast (show x-y≤N by omega)))
    intro p hp
    obtain ⟨hp,hc⟩ := mem_filter.mp hp
    exact ⟨hu p hp,(Nat.modEq_iff_dvd' h.le).mp ((ZMod.natCast_eq_natCast_iff y x p).mp hc)⟩
  · refine (divisor_log (d:=y-x) (by omega) _ ?_).trans
      (Real.log_le_log (by exact_mod_cast (show 0<y-x by omega)) (by exact_mod_cast (show y-x≤N by omega)))
    intro p hp
    obtain ⟨hp,hc⟩ := mem_filter.mp hp
    exact ⟨hu p hp,(Nat.modEq_iff_dvd' h.le).mp ((ZMod.natCast_eq_natCast_iff x y p).mp hc.symm)⟩

lemma collision_budget {N : ℕ} (hN : 0 < N) (A : Finset ℕ) (ha : A ⊆ Icc 1 N)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
    (∑ p ∈ P, Real.log p * ∑ x ∈ A, ((A.filter fun (y:ℕ) => (y:ZMod p) = x).card:ℝ)) ≤
      (A.card:ℝ)^2 * Real.log N + A.card * (∑ p ∈ P, Real.log p) := by
  let V (p x y : ℕ) := if (y:ZMod p) = x then Real.log p else 0
  calc
    _ = ∑ p ∈ P, ∑ x ∈ A, ∑ y ∈ A, V p x y := by
      apply sum_congr rfl; intro p _
      rw [Finset.mul_sum]
      apply sum_congr rfl; intro x _
      simp [V,← sum_filter,mul_comm]
    _ = ∑ x ∈ A, ∑ y ∈ A, ∑ p ∈ P, V p x y := by
      rw [sum_comm]
      apply sum_congr rfl; intro x _
      rw [sum_comm]
    _ ≤ ∑ x ∈ A, ∑ y ∈ A, (Real.log N + if y = x then ∑ p ∈ P, Real.log p else 0) :=
      sum_le_sum fun x hx => sum_le_sum fun y hy =>
        pair_weight hN (mem_Icc.mp (ha hx)).2 (mem_Icc.mp (ha hy)).2 P hp
    _ = _ := by
      simp only [sum_add_distrib, sum_ite_eq', sum_const, nsmul_eq_mul]
      simp [sq,mul_assoc]

lemma class_cs {ι : Type} [DecidableEq ι] (A : Finset ℕ) (u : ℕ → ι) (S : Finset ι)
    (h : ∀ x ∈ A, u x ∈ S) :
    ((A.card:ℝ)^2) ≤ S.card * ∑ a ∈ A, ((A.filter fun b => u b = u a).card:ℝ) := by
  let w (i : ι) := ((A.filter fun b => u b = i).card : ℝ)
  have ht : ∑ i ∈ S, w i = A.card := by
    simpa [w] using sum_fiberwise_of_maps_to h (fun _ => (1:ℝ))
  have hs : ∑ i ∈ S, (w i)^2 = ∑ a ∈ A, w (u a) := by
    rw [← sum_fiberwise_of_maps_to' h w]
    apply sum_congr rfl; intro i _
    simp [w,sq]
  have hcs := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) w
  simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,ht,hs] using hcs

lemma fiber_budget {N : ℕ} (hN : 0 < N) (T : Finset ℕ) (hT : T ⊆ Icc 1 N)
    (hne : T.Nonempty) (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    (U : ∀ p : ℕ, Finset (ZMod p))
    (hu : ∀ p ∈ P, ∀ x ∈ T, (x:ZMod p) ∈ U p) :
    (∑ p ∈ P, Real.log p * ((T.card : ℝ) * (1 / ((U p).card:ℝ)))) ≤
      T.card * Real.log N + ∑ p ∈ P, Real.log p := by
  have ht : (0:ℝ) < T.card := by exact_mod_cast card_pos.mpr hne
  apply le_of_mul_le_mul_left _ ht
  rw [Finset.mul_sum]
  refine le_trans ?_ (le_trans (collision_budget hN T hT P hp) (le_of_eq (by ring)))
  apply sum_le_sum
  intro p h
  let S := ∑ x ∈ T, ((T.filter fun (y:ℕ) => (y:ZMod p) = x).card:ℝ)
  obtain ⟨z,hz⟩ := hne
  have hpos : 0 < ((U p).card:ℝ) := by
    exact_mod_cast card_pos.mpr (show (U p).Nonempty from ⟨_,hu p h z hz⟩)
  have ht' : ((T.card:ℝ)^2 / (U p).card) ≤ S := by
    rw [div_le_iff₀ hpos,mul_comm S]
    exact class_cs T (fun a => (a:ZMod p)) (U p) (hu p h)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left ht' (logp_pos (hp p h)))
  ring

-- Credit: @yongukpark
-- Credit: @senamakel
-- Adapted OMALib.Mertens lemmas with the convergent sum inlined.
open Real

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d32f6e81f219d3c62a45f508d14aded44ebbe549/proofs/Erdos962.erdos_962.variants.tang_lower_bound.lean#L38-L47 (via LTS Wiki)
theorem log_factorial_eq_sum (N : ℕ) :
    log (N.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE N, ((N.factorial.factorization p : ℕ) : ℝ) * log p := by
  rw [log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    rw [Nat.mem_primesLE]
    exact ⟨(Nat.Prime.dvd_factorial hp.1).1 hp.2.1, hp.1⟩
  · simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d32f6e81f219d3c62a45f508d14aded44ebbe549/proofs/Erdos962.erdos_962.variants.tang_lower_bound.lean#L76-L84 (via LTS Wiki)
theorem log_factorial_ge (N : ℕ) : N * log N - N ≤ log (N.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have h := pow_div_factorial_le_exp (N : ℝ) (Nat.cast_nonneg N) N
  have hf : (0 : ℝ) < N.factorial := by positivity
  have hNp : (0 : ℝ) < (N : ℝ) ^ N := by positivity
  have h2 := log_le_log (by positivity) h
  rw [log_exp, log_div hNp.ne' hf.ne', log_pow] at h2
  grind

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d32f6e81f219d3c62a45f508d14aded44ebbe549/proofs/Erdos962.erdos_962.variants.tang_lower_bound.lean#L87-L113 (via LTS Wiki)
theorem summable_log_div_mul_sub_one :
    Summable (fun n : ℕ => log n / ((n : ℝ) * ((n : ℝ) - 1))) := by
  have hs : Summable (fun n : ℕ => 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    (summable_nat_rpow_inv.mpr (by norm_num)).mul_left 4
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      apply div_nonneg (log_nonneg (by linarith))
      nlinarith
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      have hn : (0 : ℝ) < n := by linarith
      have hlog : log n ≤ (n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) :=
        log_le_rpow_div hn.le (by norm_num)
      have hsq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) = n * n := by
        rw [← rpow_add hn]; norm_num; ring
      have hpos : 0 < (n : ℝ) ^ (3 / 2 : ℝ) := rpow_pos_of_pos hn _
      have hden : (n : ℝ) * n / 2 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
      have hden0 : 0 < (n : ℝ) * n / 2 := by positivity
      calc log n / ((n : ℝ) * ((n : ℝ) - 1))
          ≤ log n / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_left (log_nonneg (by linarith)) hden0 hden
        _ ≤ ((n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2)) / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_right hlog hden0.le
        _ = 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by grind

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d32f6e81f219d3c62a45f508d14aded44ebbe549/proofs/Erdos962.erdos_962.variants.tang_lower_bound.lean#L147-L155 (via LTS Wiki)
theorem sum_log_div_mul_sub_one_le (s : Finset ℕ) :
    ∑ p ∈ s, log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ (∑' n : ℕ, log n / ((n : ℝ) * ((n : ℝ) - 1))) := by
  apply summable_log_div_mul_sub_one.sum_le_tsum s
  intro n _
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> simp
  · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
    apply div_nonneg (log_nonneg (by linarith))
    nlinarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d32f6e81f219d3c62a45f508d14aded44ebbe549/proofs/Erdos962.erdos_962.variants.tang_lower_bound.lean#L158-L195 (via LTS Wiki)
theorem sum_log_div_ge_nat (N : ℕ) :
    log N - 1 - (∑' n : ℕ, log n / ((n : ℝ) * ((n : ℝ) - 1))) ≤ ∑ p ∈ Nat.primesLE N, log p / p := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have := sum_log_div_mul_sub_one_le ∅
    simp at this ⊢
    linarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : log (N.factorial : ℝ) ≤
      ∑ p ∈ Nat.primesLE N, log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ log p := log_nonneg (by exact_mod_cast hpp.one_lt.le)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ hl
    have h1 : ((N.factorial.factorization p : ℕ) : ℝ) ≤ ((N / (p - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorization_factorial_le_div_pred hpp N
    have h2 : ((N / (p - 1) : ℕ) : ℝ) ≤ (N : ℝ) / ((p - 1 : ℕ) : ℝ) := Nat.cast_div_le
    have h3 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hpp.one_lt.le]; simp
    rw [h3] at h2
    have h4 : (N : ℝ) / ((p : ℝ) - 1) = (N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1)) := by grind
    linarith
  have hsplit : ∑ p ∈ Nat.primesLE N, log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) =
      N * (∑ p ∈ Nat.primesLE N, log p / p +
        ∑ p ∈ Nat.primesLE N, log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [hsplit] at key
  have hK := sum_log_div_mul_sub_one_le (Nat.primesLE N)
  have hf := log_factorial_ge N
  have : (N : ℝ) * (log N - 1 - (∑' n : ℕ, log n / ((n : ℝ) * ((n : ℝ) - 1)))) ≤ N * ∑ p ∈ Nat.primesLE N, log p / p := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr

lemma theta_bound (n : ℕ) : (∑ p ∈ Nat.primesLE n, log p) ≤ 4 * (n:ℝ) := by
  rw [← Chebyshev.theta_eq_sum_primesLE_log]
  exact (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)])
      (Nat.cast_nonneg _))

lemma trim {N K : ℕ} {S : Finset ℕ} (hs : S ⊆ Icc 1 N) (hk : 2*K ≤ S.card) :
    ∃ T ⊆ S, T.card = K ∧ ∀ t ∈ T, K < t := by
  have hf : K ≤ (S \ Icc 1 K).card := by
    have ht := card_le_card_sdiff_add_card (s:=S) (t:=Icc 1 K)
    rw [Nat.card_Icc] at ht
    omega
  obtain ⟨T,hT,hc⟩ := exists_subset_card_eq hf
  refine ⟨T,Subset.trans hT sdiff_subset,hc,?_⟩
  intro t ht
  obtain ⟨h,hn⟩ := mem_sdiff.mp (hT ht)
  exact lt_of_not_ge fun e => hn (mem_Icc.mpr ⟨(mem_Icc.mp (hs h)).1,e⟩)

lemma repr_sum {p : ℕ} [NeZero p] (A B : Finset (ZMod p)) :
    ∑ z, A.addConvolution B z = A.card*B.card := by
  simpa [addConvolution] using
    sum_fiberwise (A ×ˢ B) (fun t => t.1 + t.2) (fun _ => (1:ℕ))

lemma repr_eq {p : ℕ} (A B : Finset (ZMod p)) (z : ZMod p) :
    A.addConvolution B z = ∑ a ∈ A, ∑ b ∈ B, if a+b=z then (1:ℕ) else 0 := by
  rw [addConvolution,card_filter,sum_product]

lemma repr_comm {p : ℕ} (A B : Finset (ZMod p)) (z : ZMod p) :
    A.addConvolution B z = B.addConvolution A z := by
  rw [repr_eq,repr_eq,sum_comm]
  simp_rw [add_comm]

lemma repr_split {p : ℕ} {A C : Finset (ZMod p)} (B : Finset (ZMod p)) (hc : C ⊆ A) (z : ZMod p) :
    A.addConvolution B z = (A \ C).addConvolution B z + C.addConvolution B z := by
  rw [repr_eq,repr_eq,repr_eq,sum_sdiff hc]

lemma dyson {p : ℕ} (A B : Finset (ZMod p)) (z : ZMod p) :
    A.addConvolution B z = (A ∪ B).addConvolution (A ∩ B) z +
      (A \ B).addConvolution (B \ A) z := by
  rw [repr_split B (inter_subset_left (s₁:=A) (s₂:=B)),sdiff_inter_self_left,
    repr_comm (A \ B) B,repr_split (A \ B) (inter_subset_right (s₁:=A) (s₂:=B)),
    sdiff_inter_self_right, repr_comm (B \ A) (A \ B),
    repr_comm (A ∩ B) (A \ B), repr_comm (A ∩ B) B,
    repr_split (A ∩ B) (subset_union_right (s₁:=A) (s₂:=B))]
  have hs : (A ∪ B) \ B = A \ B := by ext; simp;tauto
  rw [hs]
  omega

lemma shift_exists {p : ℕ} [NeZero p] (hp : p.Prime) (A B : Finset (ZMod p)) (ha : 0 < A.card)
    (hb : 1 < B.card) (hs : A.card+B.card ≤ p) :
    ∃ x : ZMod p, 0 < (A ∩ (x +ᵥ B)).card ∧ (A ∩ (x +ᵥ B)).card < B.card := by
  have hd := ZMod.cauchy_davenport hp (card_pos.mp ha)
    (show (-B).Nonempty by rw [←card_pos,card_neg];omega)
  rw [card_neg] at hd
  by_contra! h
  have hlt : A.card < (A + -B).card := by omega
  apply (Nat.mul_lt_mul_of_pos_right hlt (by omega : 0 < B.card)).not_ge
  calc
    _ = ∑ _z ∈ A + -B, B.card := by simp
    _ ≤ ∑ z ∈ A + -B, A.addConvolution (-B) z := by
      apply sum_le_sum
      intro z hz
      have hx := addConvolution_pos.mpr hz
      rw [←card_inter_vadd] at hx ⊢
      exact h z hx
    _ ≤ ∑ z, A.addConvolution (-B) z :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ = _ := by rw [repr_sum,card_neg]

lemma shifted {p : ℕ} [NeZero p] (A B : Finset (ZMod p)) (x : ZMod p) (k : ℕ) :
    (∑ z, min k (A.addConvolution (x +ᵥ B) z)) =
      ∑ z, min k (A.addConvolution B z) := by
  simp_rw [repr_comm A (x +ᵥ B),vadd_addConvolution_eq_addConvolution_neg_add,repr_comm B A]
  exact Equiv.sum_comp (Equiv.addLeft (-x)) (fun z => min k (A.addConvolution B z))

theorem pollard {p : ℕ} [NeZero p] (hp : p.Prime) (A B : Finset (ZMod p)) (k : ℕ)
    (ha : k ≤ A.card) (hb : k ≤ B.card) (hs : A.card+B.card ≤ p) :
    k*(A.card+B.card) ≤ (∑ z, min k (A.addConvolution B z)) + k*k := by
  induction hsize : B.card using Nat.strong_induction_on generalizing A B k with
  | h s ih =>
    by_cases hk : k = 0
    · simp [hk]
    by_cases he : B.card ≤ 1
    · have h1 : B.card = k := by omega
      have h2 : ∀ z, A.addConvolution B z ≤ k := fun _ =>
        addConvolution_le_card_right.trans h1.le
      simp_rw [min_eq_right (h2 _)]
      rw [repr_sum,h1]
      nlinarith
    obtain ⟨x,hx,hsmall⟩ := shift_exists hp A B (by omega) (by omega) hs
    rw [←shifted A B x k]
    let E := x +ᵥ B
    let C := A ∩ E
    have heq : E.card = B.card := card_vadd_finset _ _
    have hC : C.card < B.card := hsmall
    have hpos : 0 < C.card := hx
    have hU : (A ∪ E).card + C.card = A.card+B.card := by
      rw [←heq]
      exact card_union_add_card_inter _ _
    have hx1 : (A \ E).card + C.card = A.card := card_sdiff_add_card_inter _ _
    have hx2 : (E \ A).card + C.card = B.card := by
      rw [←heq,show C = E ∩ A from inter_comm _ _]
      exact card_sdiff_add_card_inter _ _
    rw [←hsize]
    change k*(A.card+B.card) ≤ (∑ z, min k (A.addConvolution E z)) + k*k
    rcases le_or_gt k C.card with hle|hlt
    · have hu := ih C.card (by omega) (A ∪ E) C k (by omega) hle (by omega) rfl
      rw [hU] at hu
      refine le_trans hu (Nat.add_le_add_right (sum_le_sum ?_) _)
      intro z _
      rw [dyson A E]
      exact min_le_min_left _ (Nat.le_add_right _ _)
    · let k' := k-C.card
      have hsum : k' + C.card = k := Nat.sub_add_cancel hlt.le
      have hu := ih (E \ A).card (by omega) (A \ E) (E \ A) k' (by omega) (by omega)
        (by omega) rfl
      have hl : (A ∪ E).card*C.card + (∑ z, min k' ((A \ E).addConvolution (E \ A) z)) ≤
          ∑ z, min k (A.addConvolution E z) := by
        rw [←repr_sum,←sum_add_distrib]
        apply sum_le_sum
        intro z _
        rw [dyson A E]
        have hcap : (A ∪ E).addConvolution C z ≤ C.card := addConvolution_le_card_right
        change (A ∪ E).addConvolution C z + min k' ((A \ E).addConvolution (E \ A) z) ≤
          min k ((A ∪ E).addConvolution C z + (A \ E).addConvolution (E \ A) z)
        omega
      have hid : k*(A.card+B.card) + k'*k' =
          k'*((A \ E).card+(E \ A).card) + (A ∪ E).card*C.card + k*k := by
        rw [←hsum]
        rw [←hx1,←hx2] at hU ⊢
        have hcancel : (A ∪ E).card = (A \ E).card+(E \ A).card+C.card := by omega
        rw [hcancel]
        ring
      omega

lemma tail_at {p : ℕ} [NeZero p] (hp : p.Prime) (A B : Finset (ZMod p))
    (hs : A.card+B.card ≤ p) (k : ℕ) (hk : 2*k ≤ p) :
    4*(∑ z, (A.addConvolution B z - k : ℕ)) ≤ (p-2*k)^2 := by
  by_cases h : k ≤ A.card ∧ k ≤ B.card
  · have he : (∑ z, (A.addConvolution B z - k : ℕ)) +
        (∑ z, min k (A.addConvolution B z)) = A.card*B.card := by
      rw [←sum_add_distrib,←repr_sum A B]
      apply sum_congr rfl
      intro z _
      omega
    have ht := pollard hp A B k h.1 h.2 hs
    have hg : 4*(∑ z, (A.addConvolution B z - k : ℕ)) ≤
        ((A.card-k)+(B.card-k))^2 := by
      have hx : A.card-k+k=A.card := Nat.sub_add_cancel h.1
      have hy : B.card-k+k=B.card := Nat.sub_add_cancel h.2
      zify at hx hy he ht ⊢
      nlinarith [sq_nonneg (((A.card-k:ℕ):ℤ)-(B.card-k:ℕ))]
    exact hg.trans (Nat.pow_le_pow_left (by omega) 2)
  · have hz : ∀ z, A.addConvolution B z - k = 0 := by
      intro z
      have ha : A.addConvolution B z ≤ A.card := addConvolution_le_card_left
      have hb : A.addConvolution B z ≤ B.card := addConvolution_le_card_right
      omega
    simp [hz]

lemma tail {p : ℕ} [NeZero p] (hp : p.Prime) (A B : Finset (ZMod p)) (hs : A.card+B.card ≤ p) :
    36*(∑ z, (A.addConvolution B z - p/3 : ℕ)) ≤ (p+6)^2 := by
  have h := tail_at hp A B hs (p/3) (by omega)
  calc
    _ = 9 * (4 * ∑ z, (A.addConvolution B z - p/3 : ℕ)) := by ring
    _ ≤ 9 * (p-2*(p/3))^2 := Nat.mul_le_mul_left 9 h
    _ = (3*(p-2*(p/3)))^2 := by ring
    _ ≤ _ := Nat.pow_le_pow_left (by omega) 2

lemma price {n p d D t : ℝ} (hp : 0 < p) (hn : 0 ≤ n) (hle : 2*n ≤ p)
    (hd : 0 ≤ d) (hD : 0 ≤ D) (ht : 0 ≤ t) (he : 3*n-p ≤ 3*t)
    (empty : n = 0 → d = 0) :
    3*p^2*D*d ≤ p^3*D*(d*(1/n))+p^3/8*d^2+12*D^2*t := by
  rcases hn.eq_or_lt with hx|hx
  · rw [empty hx.symm]
    simp
    positivity
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hx)
  have hcancel : n^2*(p^3*D*(d*(1/n))+p^3/8*d^2+12*D^2*t) =
      n*p^3*D*d+n^2*p^3/8*d^2+12*n^2*D^2*t := by field_simp
  rw [hcancel]
  rcases le_total (3*n) p with h|h
  · linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ n*p^2*D*d by positivity),
      show 0 ≤ n^2*p^3*d^2 by positivity, show 0 ≤ n^2*D^2*t by positivity]
  have hf : (3*n-p)^2*p ≤ 6*t*n^2 := by
    have ha : (3*n-p)*p ≤ 2*n^2 := by
      linarith only [mul_nonneg (show 0 ≤ p-n by linarith) (show 0 ≤ p-2*n by linarith)]
    linarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr h),
      mul_le_mul_of_nonneg_right he (sq_nonneg n)]
  linarith only [mul_le_mul_of_nonneg_right hf (sq_nonneg D),
    mul_nonneg hp.le (sq_nonneg (p*n*d - 4*(3*n-p)*D))]

lemma rounding {p D W C T : ℝ} (hp : 10000 < p) (ht : 36*T ≤ (p+6)^2)
    (h : 3*p^2*D*D ≤ p^3*D*W+p^3/8*C+12*D^2*T) :
    2.66*(D^2/p) ≤ D*W+C/8 := by
  have hpos : 0 < p := by linarith
  have hc : 12*T ≤ 0.34*p^2 := by
    linarith only [ht,hp,mul_le_mul_of_nonneg_right hp.le hpos.le]
  rw [←mul_div_assoc,div_le_iff₀ hpos]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hpos)
  linarith only [h,mul_le_mul_of_nonneg_left hc (sq_nonneg D)]

lemma copies_sum {p : ℕ} [NeZero p] (A : Finset ℕ) (f : ℕ → ZMod p) (v : ZMod p → ℝ) :
    (∑ x, ((A.filter fun t => f t = x).card:ℝ)*v x) = ∑ a ∈ A, v (f a) := by
  rw [←sum_fiberwise A f (fun a => v (f a))]
  apply sum_congr rfl
  intro x _
  rw [←nsmul_eq_mul,←sum_const]
  apply sum_congr rfl
  intro a ha
  rw [(mem_filter.mp ha).2]

lemma copies_mass {p : ℕ} [NeZero p] (A : Finset ℕ) (f : ℕ → ZMod p) : (∑ x, ((A.filter fun t => f t = x).card:ℝ)) = A.card := by
  simpa using copies_sum A f (fun _ => 1)

lemma copies_sq {p : ℕ} [NeZero p] (A : Finset ℕ) (f : ℕ → ZMod p) :
    (∑ x, ((A.filter fun t => f t = x).card:ℝ)^2) = ∑ a ∈ A, ((A.filter fun t => f t = f a).card:ℝ) := by
  simpa only [sq] using copies_sum A f (fun x => ((A.filter fun t => f t = x).card:ℝ))

lemma copies_pos {p : ℕ} (A : Finset ℕ) (f : ℕ → ZMod p) (x : ZMod p) :
    0 < (A.filter fun t => f t = x).card ↔ x ∈ A.image f := by
  simp [card_pos,Finset.Nonempty,mem_image]

lemma copies_conv {p : ℕ} (A B : Finset ℕ) (f g : ℕ → ZMod p) (z : ZMod p) :
    (A.image f).addConvolution (B.image g) z =
      ((A.image f).filter fun i => ∃ b ∈ B, i + g b = z).card := by
  rw [←card_inter_vadd_neg]
  apply congrArg Finset.card
  ext x
  rw [mem_filter,mem_inter]
  apply and_congr_right
  intro _
  rw [mem_vadd_finset]
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨b,hb,hg⟩ := mem_image.mp (show -y ∈ B.image g by simpa using hy)
    exact ⟨b,hb,by rw [hg,vadd_eq_add,add_neg_cancel_right]⟩
  · rintro ⟨b,hb,he⟩
    exact ⟨-g b,mem_neg.mpr ⟨g b,mem_image_of_mem _ hb,rfl⟩,
      by rw [vadd_eq_add,←he,add_neg_cancel_right]⟩

lemma trade {p : ℕ} [NeZero p] (hp : p.Prime) (hP : 10000 < p)
    (S T : Finset (ZMod p)) (hs : S.card+T.card ≤ p)
    (D : Finset ℕ) (f : ℕ → ZMod p) (hv : ∀ h ∈ D, f h ∈ S+T) :
    2.66*((D.card:ℝ)^2/p) ≤ (D.card:ℝ)*(∑ h ∈ D, (1:ℝ)/S.addConvolution T (f h)) +
      (∑ h ∈ D, ((D.filter fun i => f i = f h).card:ℝ))/8 := by
  let n := S.addConvolution T
  let t := fun z => (n z - p/3 : ℕ)
  let d := fun z => (D.filter fun x => f x = z).card
  have he (z : ZMod p) : n z = 0 → d z = 0 := by
    intro hz
    by_contra h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ((copies_pos D f z).mp (Nat.pos_of_ne_zero h))
    exact (addConvolution_pos.mpr (hv x hx)).ne' hz
  have hb (z : ZMod p) : 2*(n z:ℝ) ≤ p := by
    have hx : n z ≤ S.card := addConvolution_le_card_left
    have hy : n z ≤ T.card := addConvolution_le_card_right
    exact_mod_cast (show 2*n z ≤ p by omega)
  have hf (z : ZMod p) : 3*(n z:ℝ)-p ≤ 3*(t z:ℝ) := by
    rw [sub_le_iff_le_add]
    unfold t
    exact_mod_cast (show 3*n z ≤ 3*(n z - p/3)+p by omega)
  have ha : ∀ z : ZMod p,
      3*(p:ℝ)^2*D.card*d z ≤
        (p:ℝ)^3*D.card*((d z:ℝ)*(1/(n z:ℝ)))+(p:ℝ)^3/8*(d z:ℝ)^2+12*(D.card:ℝ)^2*t z := by
    intro z
    exact price (by exact_mod_cast hp.pos) (Nat.cast_nonneg _) (hb z)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (hf z)
      (by intro hx;exact_mod_cast he z (by exact_mod_cast hx))
  have hg := sum_le_sum (s:=univ) (fun z _ => ha z)
  simp only [sum_add_distrib,←mul_sum] at hg
  have hd : (∑ z, (d z:ℝ)) = D.card := copies_mass D f
  have hw : (∑ z, (d z:ℝ)*(1/(n z:ℝ))) = ∑ h ∈ D, (1:ℝ)/S.addConvolution T (f h) :=
    copies_sum D f (fun z => 1/(n z:ℝ))
  have hc : (∑ z, (d z:ℝ)^2) = ∑ h ∈ D, ((D.filter fun i => f i = f h).card:ℝ) :=
    copies_sq D f
  have ht : 36*(∑ z, (t z:ℝ)) ≤ ((p:ℝ)+6)^2 := by
    rw [←Nat.cast_sum]
    exact_mod_cast tail hp S T hs
  rw [hd,hw,hc] at hg
  exact rounding (by exact_mod_cast hP) ht hg

lemma theta_sub {P : Finset ℕ} {Q : ℕ} (h : P ⊆ Nat.primesLE Q) :
    ∑ p ∈ P, Real.log p ≤ 4*(Q:ℝ) := by
  exact (sum_le_sum_of_subset_of_nonneg h
    (fun p hp _ => logp_pos (Nat.mem_primesLE.mp hp).2)).trans (theta_bound Q)

lemma rich_trade {N Q : ℕ} (hN : 0 < N) (D : Finset ℕ)
    (hD : D ⊆ Icc 1 (2*N)) (hQ : Q ≤ D.card)
    (P : Finset ℕ) (hs : P ⊆ Nat.primesLE Q) (ht : ∀ p ∈ P, 10000 < p)
    (S T : ∀ p : ℕ, Finset (ZMod p)) (hc : ∀ p ∈ P, (S p).card+(T p).card ≤ p)
    (hv : ∀ p ∈ P, ∀ h ∈ D, (h:ZMod p) ∈ S p + T p)
    (hf : ∀ h ∈ D, (∑ p ∈ P, Real.log p * ((1:ℝ)/(S p).addConvolution (T p) h)) ≤
        Real.log N + 4) :
    (2.66 * ∑ p ∈ P, Real.log p / p) * (D.card:ℝ)^2 ≤
      ((Real.log N + 4)+(Real.log (2*(N:ℝ))+4)/8)*(D.card:ℝ)^2 := by
  let L (p : ℕ) := ∑ h ∈ D, (1:ℝ)/(S p).addConvolution (T p) h
  let C (p : ℕ) := ∑ h ∈ D, ((D.filter fun (i:ℕ) => (i:ZMod p) = h).card:ℝ)
  have hp : ∀ p ∈ P, p.Prime := fun p hx => (Nat.mem_primesLE.mp (hs hx)).2
  have hh : (2.66 * ∑ p ∈ P, Real.log p / p) * (D.card:ℝ)^2 ≤
      (D.card:ℝ)*(∑ p ∈ P, Real.log p * L p) + (1/8)*∑ p ∈ P, Real.log p * C p := by
    rw [mul_sum,sum_mul,mul_sum,mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro p h
    let : NeZero p := ⟨(hp p h).ne_zero⟩
    have hh := trade (hp p h) (ht p h) (S p) (T p) (hc p h) D (fun h => h) (hv p h)
    change 2.66*((D.card:ℝ)^2/p) ≤ (D.card:ℝ)*L p+C p/8 at hh
    have hw := mul_le_mul_of_nonneg_left hh (logp_pos (hp p h))
    simp only [div_eq_mul_inv] at hw ⊢
    linarith only [hw]
  have hb : (∑ p ∈ P, Real.log p * L p) ≤ D.card*(Real.log N+4) := by
    unfold L
    simp only [mul_sum]
    rw [sum_comm]
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hf
  have hm : (∑ p ∈ P, Real.log p * C p) ≤ (D.card:ℝ)^2*Real.log (2*(N:ℝ)) +
      D.card*(4*D.card:ℝ) := by
    have hd : 4*(Q:ℝ) ≤ 4*(D.card:ℝ) := by gcongr
    have hv' := collision_budget (by omega) D hD P hp
    push_cast at hv'
    exact hv'.trans (by gcongr;exact (theta_sub hs).trans hd)
  linarith only [hh,hm,mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg D.card)]

lemma weight_large {a c k : ℝ} (ha : 0 < a) (hc : k < a*c) (C : ℝ) :
    ∀ᶠ N : ℕ in atTop, k*Real.log N+C <
      c*(∑ p ∈ Nat.primesLE ⌊(N:ℝ)^a⌋₊ \ Nat.primesLE 10000, Real.log p / p) ∨ c ≤ 0 := by
  rcases le_or_gt c 0 with h|h
  · exact Eventually.of_forall (fun _ => Or.inr h)
  let Z := ∑' n : ℕ, Real.log n / ((n:ℝ) * ((n:ℝ)-1))
  let W := ∑ p ∈ Nat.primesLE 10000, Real.log p / p
  let R := C+c*(Real.log 2 + 1 + Z + W)
  have hlog : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun n : ℕ => (n:ℝ)^a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,hlog.eventually (eventually_gt_atTop (R/(a*c-k))),
    hpow.eventually (eventually_ge_atTop 20002)] with N hN h1 h2
  left
  let Q := ⌊(N:ℝ)^a⌋₊
  have hxp : 0 < (N:ℝ) := by exact_mod_cast hN
  have ht : (N:ℝ)^a < Q + (1:ℝ) := Nat.lt_floor_add_one _
  have hql : (N:ℝ)^a/2 ≤ Q := by linarith
  have hps : Nat.primesLE 10000 ⊆ Nat.primesLE Q := by
    have hpq : 10000 ≤ Q := by exact_mod_cast (show (10000:ℝ) ≤ Q by linarith)
    intro p hp
    obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨le.trans hpq,pr⟩
  have lq := Real.log_le_log (by positivity) hql
  rw [Real.log_div (by positivity) (by norm_num),Real.log_rpow hxp] at lq
  rw [sum_sdiff_eq_sub hps]
  have q : Real.log Q - 1 - Z ≤ ∑ p ∈ Nat.primesLE Q, Real.log p / p :=
    sum_log_div_ge_nat Q
  change k*Real.log N+C < c*((∑ p ∈ Nat.primesLE Q, Real.log p / p) - W)
  rw [div_lt_iff₀ (sub_pos.mpr hc)] at h1
  dsimp only [R] at h1
  linarith only [mul_le_mul_of_nonneg_left q h.le,mul_le_mul_of_nonneg_left lq h.le,h1]

lemma proj_hit (A B : Finset ℕ) {s : ℕ} (hs : s ∈ A+B) (p : ℕ) :
    (s:ZMod p) ∈ A.image (fun x : ℕ => (x:ZMod p)) + B.image (fun x : ℕ => (x:ZMod p)) := by
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hs
  exact mem_add.mpr ⟨_,mem_image_of_mem _ ha,_,mem_image_of_mem _ hb,(Nat.cast_add _ _).symm⟩

lemma one_fiber {N Q s : ℕ} (hN : 0 < N) (A B : Finset ℕ) (ha : A ⊆ Icc 1 N)
    (hs : s ∈ A+B) (hr : Q ≤ ((A ×ˢ B).filter fun z => z.1+z.2=s).card)
    (P : Finset ℕ) (hp : P ⊆ Nat.primesLE Q) :
    (∑ p ∈ P, Real.log p * ((1:ℝ)/(A.image (fun x : ℕ => (x:ZMod p))).addConvolution
      (B.image (fun x : ℕ => (x:ZMod p))) s)) ≤ Real.log N+4 := by
  let R := (A ×ˢ B).filter fun z => z.1+z.2=s
  let T := R.image Prod.fst
  let U (p : ℕ) := (A.image (fun x : ℕ => (x:ZMod p))).filter
    fun i => ∃ b ∈ B, i + (b:ZMod p) = (s:ZMod p)
  have hprime : ∀ p ∈ P, p.Prime := fun p hx => (Nat.mem_primesLE.mp (hp hx)).2
  have eq : T.card = R.card := by
    apply card_image_iff.mpr
    intro a ha' b hb' he
    have e := (mem_filter.mp ha').2
    have e' := (mem_filter.mp hb').2
    exact Prod.ext he (by change a.1=b.1 at he; omega)
  have hT : T ⊆ Icc 1 N := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact ha (mem_product.mp (mem_filter.mp hz).1).1
  have hn : T.Nonempty := by
    obtain ⟨a,hA,b,hB,he⟩ := mem_add.mp hs
    exact ⟨a,mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨hA,hB⟩,he⟩,rfl⟩⟩
  have hu : ∀ p ∈ P, ∀ x ∈ T, (x:ZMod p) ∈ U p := by
    intro p _ x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨hz1,hz2⟩ := mem_filter.mp hz
    obtain ⟨ha',hb'⟩ := mem_product.mp hz1
    exact mem_filter.mpr ⟨mem_image_of_mem _ ha',z.2,hb',by rw [←hz2,Nat.cast_add]⟩
  have hf := fiber_budget hN T hT hn P hprime U hu
  have hq : (Q:ℝ) ≤ T.card := by exact_mod_cast hr.trans_eq eq.symm
  have hh := (theta_sub hp).trans (mul_le_mul_of_nonneg_left hq (by norm_num : (0:ℝ) ≤ 4))
  apply le_of_mul_le_mul_left _ (show 0 < (T.card:ℝ) by exact_mod_cast card_pos.mpr hn)
  rw [mul_sum]
  refine le_trans (le_of_eq ?_) (hf.trans (by linarith only [hh]))
  apply sum_congr rfl
  intro p _
  rw [copies_conv]
  change (T.card:ℝ)*(Real.log p*(1/(U p).card)) = _
  ring

lemma rich_sets {N Q : ℕ} (A B : Finset ℕ) (ha : A ⊆ Icc 1 N) (hb : B ⊆ Icc 1 N) :
    ((A+B).filter fun s => Q ≤ ((A ×ˢ B).filter fun z => z.1+z.2=s).card) ⊆ Icc 1 (2*N) := by
  intro s hs
  obtain ⟨a,hx,b,hy,rfl⟩ := mem_add.mp (mem_filter.mp hs).1
  obtain ⟨h1,h2⟩ := mem_Icc.mp (ha hx)
  obtain ⟨h3,h4⟩ := mem_Icc.mp (hb hy)
  exact mem_Icc.mpr ⟨by omega,by omega⟩

lemma prime_cut {Q : ℕ} {p : ℕ} (hp : p ∈ Nat.primesLE Q \ Nat.primesLE 10000) :
    10000 < p := by
  obtain ⟨h,h'⟩ := mem_sdiff.mp hp
  exact lt_of_not_ge fun e => h' (Nat.mem_primesLE.mpr ⟨e,(Nat.mem_primesLE.mp h).2⟩)

theorem high_level :
    ∀ᶠ N : ℕ in atTop,
      let Q := ⌊(N:ℝ)^(0.43:ℝ)⌋₊
      ∀ A B : Finset ℕ, A ⊆ Icc 1 N → B ⊆ Icc 1 N →
        (∀ p ∈ Nat.primesLE Q, (A.image (fun x : ℕ => (x:ZMod p))).card+
          (B.image (fun x : ℕ => (x:ZMod p))).card ≤ p) →
        ((A+B).filter fun s => Q ≤ ((A ×ˢ B).filter fun z => z.1+z.2=s).card).card < Q := by
  have hw := weight_large (a:=0.43) (c:=2.66) (k:=1.125)
    (by norm_num) (by norm_num) (4.5+Real.log 2/8)
  filter_upwards [eventually_ge_atTop 1,hw] with N hN he
  intro Q A B ha hb hc
  let S := fun p => A.image (fun x : ℕ => (x:ZMod p))
  let T := fun p => B.image (fun x : ℕ => (x:ZMod p))
  let P := Nat.primesLE Q \ Nat.primesLE 10000
  let D := (A+B).filter fun s => Q ≤ ((A ×ˢ B).filter fun z => z.1+z.2=s).card
  have hP : P ⊆ Nat.primesLE Q := sdiff_subset
  have hQ : 0 < Q := Nat.floor_pos.mpr (Real.one_le_rpow
    (show (1:ℝ) ≤ N by exact_mod_cast hN) (by norm_num))
  by_contra! h
  have hD : Q ≤ D.card := h
  have hd : 0 < (D.card:ℝ) := by exact_mod_cast hQ.trans_le hD
  have hh := rich_trade hN D (rich_sets A B ha hb) hD P hP (fun _ h' => prime_cut h')
    S T (fun p hp => hc p (hP hp))
    (fun p _ _ hx => proj_hit A B (mem_filter.mp hx).1 p)
    (fun _ hx => one_fiber hN A B ha (mem_filter.mp hx).1 (mem_filter.mp hx).2 P hP)
  have hw' := le_of_mul_le_mul_right hh (sq_pos_of_pos hd)
  rw [Real.log_mul (by norm_num) (by positivity)] at hw'
  have hex : 1.125*Real.log N+(4.5+Real.log 2/8) <
      2.66*(∑ p ∈ P, Real.log p / p) := he.resolve_right (by norm_num)
  linarith only [hw',hex]

lemma linear_recip {n p : ℝ} (hn : 0 < n) (hp : 0 < p) (L : ℝ) :
    2*L*(1/p) ≤ 1/n + L^2*(n/p^2) := by
  field_simp
  linarith only [sq_nonneg (p-L*n)]

lemma reciprocal_test (P D : Finset ℕ) (S T : ∀ p : ℕ, Finset (ZMod p)) (L : ℝ)
    (h : ∀ p ∈ P, p.Prime) (hp : ∀ p ∈ P, ∀ s ∈ D, (s:ZMod p) ∈ S p + T p) :
    (2*L*∑ p ∈ P, Real.log p/p)*D.card ≤
      (∑ s ∈ D, ∑ p ∈ P, Real.log p*((1:ℝ)/(S p).addConvolution (T p) s)) +
      L^2 * ∑ p ∈ P, Real.log p * ∑ s ∈ D, ((S p).addConvolution (T p) s:ℝ)/(p:ℝ)^2 := by
  rw [sum_comm (s:=D),mul_sum,sum_mul,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro p hh
  rw [mul_sum,mul_sum,←sum_add_distrib,mul_comm _ (D.card:ℝ),←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro s hs
  have hn : (0:ℝ) < (S p).addConvolution (T p) s := by
    exact_mod_cast addConvolution_pos.mpr (hp p hh s hs)
  have hl := mul_le_mul_of_nonneg_left
    (linear_recip hn (by exact_mod_cast (h p hh).pos : (0:ℝ) < p) L) (logp_pos (h p hh))
  simp only [div_eq_mul_inv] at hl ⊢
  linarith only [hl]

lemma test_limit {a d M L : ℝ} (ha : 0 < a) (hl : 0 < L) (hc : 1+L^2*M < a*(2*L))
    (test : ∀ᶠ N : ℕ in atTop, ∀ D : Finset ℕ, D ⊆ Icc 1 (2*N) → (N:ℝ)^d ≤ D.card →
      ∀ S T : ∀ p : ℕ, Finset (ZMod p),
        let P := Nat.primesLE ⌊(N:ℝ)^a⌋₊ \ Nat.primesLE 10000
        (∀ p ∈ P, (S p).card+(T p).card ≤ p) →
        (∑ p ∈ P, Real.log p * ∑ s ∈ D, ((S p).addConvolution (T p) s:ℝ)/(p:ℝ)^2) ≤
          M*Real.log N*D.card) :
    ∀ᶠ N : ℕ in atTop,
      let Q := ⌊(N:ℝ)^a⌋₊
      ∀ A B : Finset ℕ, A ⊆ Icc 1 N → B ⊆ Icc 1 N →
        (∀ p ∈ Nat.primesLE Q, (A.image (fun x : ℕ => (x:ZMod p))).card+
          (B.image (fun x : ℕ => (x:ZMod p))).card ≤ p) →
        (((A+B).filter fun s => Q ≤ ((A ×ˢ B).filter fun z => z.1+z.2=s).card).card:ℝ) <
          (N:ℝ)^d := by
  filter_upwards [eventually_ge_atTop 1,weight_large ha hc 4,test] with N hN he ht
  intro Q A B ha' hb hst
  let S := fun p => A.image (fun x : ℕ => (x:ZMod p))
  let T := fun p => B.image (fun x : ℕ => (x:ZMod p))
  let P := Nat.primesLE Q \ Nat.primesLE 10000
  let D := (A+B).filter fun s => Q ≤ ((A ×ˢ B).filter fun z => z.1+z.2=s).card
  have hP : P ⊆ Nat.primesLE Q := sdiff_subset
  by_contra! h
  have hD : (N:ℝ)^d ≤ D.card := h
  have hd : 0 < (D.card:ℝ) := lt_of_lt_of_le (by positivity) hD
  have hv := ht D (rich_sets A B ha' hb) hD S T (fun p hp => hst p (hP hp))
  have hr := reciprocal_test P D S T L (fun p hp => (Nat.mem_primesLE.mp (hP hp)).2)
    (fun p _ _ hx => proj_hit A B (mem_filter.mp hx).1 p)
  have hf : (∑ s ∈ D, ∑ p ∈ P, Real.log p*((1:ℝ)/(S p).addConvolution (T p) s)) ≤
      D.card*(Real.log N+4) := by
    have hf' (s : ℕ) (hx : s ∈ D) := one_fiber hN A B ha' (mem_filter.mp hx).1 (mem_filter.mp hx).2 P hP
    simpa only [S,T,sum_const,nsmul_eq_mul] using sum_le_sum hf'
  have htop : (1+L^2*M)*Real.log N+4 < 2*L*∑ p ∈ P, Real.log p/p :=
    he.resolve_right (not_le.mpr (by positivity))
  have hfinal := hr.trans (add_le_add hf (mul_le_mul_of_nonneg_left hv (sq_nonneg L)))
  linarith only [hfinal,mul_lt_mul_of_pos_right htop hd]

lemma repr_bound (A B : Finset ℕ) (s : ℕ) :
    ((A ×ˢ B).filter fun z => z.1+z.2=s).card ≤ A.card := by
  let R := (A ×ˢ B).filter fun z => z.1+z.2=s
  have he : (R.image Prod.fst).card = R.card := by
    apply card_image_iff.mpr
    intro a ha' b hb' hh
    have e := (mem_filter.mp ha').2
    have e' := (mem_filter.mp hb').2
    exact Prod.ext hh (by change a.1=b.1 at hh;omega)
  rw [←he]
  apply card_le_card
  intro x hx
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  exact (mem_product.mp (mem_filter.mp hz).1).1

lemma three_steps (D : Finset ℕ) (r : ℕ → ℕ) (Q R U K : ℕ)
    (h : ∀ s, r s ≤ K) :
    (∑ s ∈ D.filter (fun s => Q ≤ r s), (r s:ℝ)) ≤
      (D.filter (fun s => Q ≤ r s)).card*(R:ℝ) +
      (D.filter (fun s => R ≤ r s)).card*(U:ℝ) +
      (D.filter (fun s => U ≤ r s)).card*(K:ℝ) := by
  simp only [←nsmul_eq_mul,←sum_const,sum_filter,←sum_add_distrib]
  apply sum_le_sum
  intro s _
  have hs := h s
  split_ifs <;> norm_cast <;> omega

lemma power_combine {N x y z L M H : ℝ} (hn : 1 ≤ N) (hg : 3 ≤ N^(0.001:ℝ))
    (hx : x ≤ N^(0.605:ℝ)) (hy : y ≤ N^(0.548:ℝ)) (hz : z ≤ N^(0.43:ℝ))
    (hl : L ≤ N^(0.37:ℝ)) (hm : M ≤ N^(0.43:ℝ)) (hh : H ≤ N^(0.49:ℝ))
    (a : 0 ≤ x) (b : 0 ≤ y) (c : 0 ≤ z) :
    x*L+y*M+z*H ≤ N^(0.979:ℝ) := by
  have hp : 0 < N := by linarith
  calc
    _ ≤ N^(0.605:ℝ)*N^(0.37:ℝ) + N^(0.548:ℝ)*N^(0.43:ℝ) +
        N^(0.43:ℝ)*N^(0.49:ℝ) := by
      refine add_le_add (add_le_add ?_ ?_) ?_
      · exact (mul_le_mul_of_nonneg_left hl a).trans (mul_le_mul_of_nonneg_right hx (by positivity))
      · exact (mul_le_mul_of_nonneg_left hm b).trans (mul_le_mul_of_nonneg_right hy (by positivity))
      · exact (mul_le_mul_of_nonneg_left hh c).trans (mul_le_mul_of_nonneg_right hz (by positivity))
    _ ≤ N^(0.978:ℝ)+N^(0.978:ℝ)+N^(0.978:ℝ) := by
      simp only [←Real.rpow_add hp]
      gcongr <;> norm_num
    _ = N^(0.978:ℝ)*3 := by ring
    _ ≤ N^(0.978:ℝ)*N^(0.001:ℝ) := mul_le_mul_of_nonneg_left hg (by positivity)
    _ = _ := by rw [←Real.rpow_add hp];norm_num

lemma prime_mono {N : ℕ} (hN : 1 ≤ N) {a b : ℝ} (hab : a ≤ b) :
    Nat.primesLE ⌊(N:ℝ)^a⌋₊ ⊆ Nat.primesLE ⌊(N:ℝ)^b⌋₊ := by
  intro p hp
  obtain ⟨hx,hy⟩ := Nat.mem_primesLE.mp hp
  exact Nat.mem_primesLE.mpr ⟨hx.trans (Nat.floor_mono
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) hab)),hy⟩

theorem thin_pairs (hw : H1) :
    ∀ᶠ N : ℕ in atTop, ∀ A B : Finset ℕ, A ⊆ Icc 1 N → B ⊆ Icc 1 N →
      (A.card:ℝ) ≤ (N:ℝ)^(0.49:ℝ) →
      (∀ p ∈ Nat.primesLE ⌊(N:ℝ)^(0.43:ℝ)⌋₊, (A.image (fun x : ℕ => (x:ZMod p))).card+
        (B.image (fun x : ℕ => (x:ZMod p))).card ≤ p) →
      let r := fun s => ((A ×ˢ B).filter fun z => z.1+z.2=s).card
      (∑ s ∈ (A+B).filter (fun s => ⌊(N:ℝ)^(0.251:ℝ)⌋₊ ≤ r s), (r s:ℝ)) ≤ (N:ℝ)^(0.979:ℝ) := by
  have hq := test_limit (L:=4) (by norm_num) (by norm_num) (by norm_num)
    (hw 0.251 0.605 0.0629 (by simp))
  have hr := test_limit (L:=2.7) (by norm_num) (by norm_num) (by norm_num)
    (hw 0.37 0.548 0.134 (by simp))
  have hpow : Tendsto (fun n : ℕ => (n:ℝ)^(0.001:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.001)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,hpow.eventually (eventually_ge_atTop 3),hq,hr,high_level]
    with N hN h3 hq' hr' hu'
  intro A B ha hb hA hst r
  let Q := ⌊(N:ℝ)^(0.251:ℝ)⌋₊
  let R := ⌊(N:ℝ)^(0.37:ℝ)⌋₊
  let U := ⌊(N:ℝ)^(0.43:ℝ)⌋₊
  have hx := hq' A B ha hb (fun p hp => hst p (prime_mono hN (by norm_num) hp))
  have hy := hr' A B ha hb (fun p hp => hst p (prime_mono hN (by norm_num) hp))
  have hz := hu' A B ha hb hst
  have hz' : (((A+B).filter fun s => U ≤ r s).card:ℝ) ≤ (N:ℝ)^(0.43:ℝ) :=
    (Nat.cast_le.mpr hz.le).trans (Nat.floor_le (by positivity))
  exact (three_steps (A+B) r Q R U A.card (repr_bound A B)).trans
    (power_combine (by exact_mod_cast hN) h3 hx.le hy.le hz'
      (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity)) hA
      (by positivity) (by positivity) (by positivity))

lemma flip_interval {N : ℕ} {B : Finset ℕ} (hb : B ⊆ Icc 1 N) :
    B.image (fun x => N+1-x) ⊆ Icc 1 N := by
  intro x hx
  obtain ⟨b,hb',rfl⟩ := mem_image.mp hx
  obtain ⟨h1,h2⟩ := mem_Icc.mp (hb hb')
  exact mem_Icc.mpr ⟨by omega,by omega⟩

lemma flip_proj {N : ℕ} {B : Finset ℕ} (hb : B ⊆ Icc 1 N) (p : ℕ) :
    ((B.image (fun x => N+1-x)).image (fun x : ℕ => (x:ZMod p))).card ≤
      (B.image (fun x : ℕ => (x:ZMod p))).card := by
  let f := fun y : ZMod p => ((N+1:ℕ):ZMod p)-y
  refine le_trans ?_ (card_image_le (s:=B.image (fun x : ℕ => (x:ZMod p))) (f:=f))
  apply card_le_card
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨b,hb',rfl⟩ := mem_image.mp hx
  exact mem_image.mpr ⟨_,mem_image_of_mem _ hb',
    (Nat.cast_sub (show b ≤ N+1 by have := (mem_Icc.mp (hb hb')).2;omega)).symm⟩

lemma separate (A B : Finset ℕ) {p : ℕ} (hp : p.Prime)
    (h : ∀ a ∈ A, ∀ b ∈ B, ¬ p ∣ a+b) :
    (A.image (fun x : ℕ => (x:ZMod p))).card + (B.image (fun x : ℕ => (x:ZMod p))).card ≤ p := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let S := A.image (fun x : ℕ => (x:ZMod p))
  let T := B.image (fun x : ℕ => (x:ZMod p))
  have hdis : Disjoint S (-T) := by
    refine disjoint_left.mpr ?_
    intro i hi hj
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    obtain ⟨b,hb,hb'⟩ := mem_image.mp (show -(a:ZMod p) ∈ T by simpa using hj)
    exact h a ha b hb ((ZMod.natCast_eq_zero_iff (a+b) p).mp
      (by rw [Nat.cast_add,hb',add_neg_cancel]))
  have hc := card_le_univ (S ∪ -T)
  rw [ZMod.card,card_union_of_disjoint hdis,card_neg] at hc
  exact hc

lemma cut_scale :
    ∀ᶠ N : ℕ in atTop, ⌊(N:ℝ)^(0.43:ℝ)⌋₊ ≤ ⌊(N:ℝ)^(0.49:ℝ)/2⌋₊ := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(0.06:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.06)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,ht.eventually (eventually_ge_atTop 2)] with N hn hx
  apply Nat.floor_mono
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  apply (mul_le_mul_of_nonneg_left hx (show 0 ≤ (N:ℝ)^(0.43:ℝ) by positivity)).trans_eq
  rw [←Real.rpow_add (by positivity : (0:ℝ) < N)]
  norm_num

theorem main : H1 → H2 → type_of% @Green58.green_58 := by
  intro hw hd
  filter_upwards [thin_pairs hw,hd,cut_scale] with N ht hr hq
  intro A ha B hb hA hB
  let K := ⌊(N:ℝ)^(0.49:ℝ)/2⌋₊
  have hk : (K:ℝ) ≤ (N:ℝ)^(0.49:ℝ)/2 := Nat.floor_le (by positivity)
  have hsize : ∀ S : Finset ℕ, (N:ℝ)^(0.49:ℝ) ≤ S.card → 2*K ≤ S.card := by
    intro S hS
    exact_mod_cast (show 2*(K:ℝ) ≤ S.card by linarith)
  obtain ⟨X,hx,hX,h1⟩ := trim ha (hsize A hA)
  obtain ⟨Y,hy,hY,_⟩ := trim hb (hsize B hB)
  have hx' := Subset.trans hx ha
  have hy' := Subset.trans hy hb
  by_contra! bad
  have free : ∀ p ∈ Nat.primesLE K, ∀ a ∈ X, ∀ b ∈ Y, ¬ p ∣ a+b := by
    intro p hp a ax b by' hdiv
    obtain ⟨hle,hpr⟩ := Nat.mem_primesLE.mp hp
    have := h1 a ax
    have hit : a+b ∈ A+B := mem_add.mpr ⟨a,hx ax,b,hy by',rfl⟩
    apply bad _ hit
    refine ⟨by have := hpr.one_lt;omega,?_⟩
    intro prime
    have := hpr.one_lt
    rcases prime.eq_one_or_self_of_dvd p hdiv with h|h <;> omega
  have hs : ∀ p ∈ Nat.primesLE ⌊(N:ℝ)^(0.43:ℝ)⌋₊,
      (X.image (fun x : ℕ => (x:ZMod p))).card +
        (Y.image (fun x : ℕ => (x:ZMod p))).card ≤ p := by
    intro p hp
    obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp hp
    exact separate X Y pr (free p (Nat.mem_primesLE.mpr ⟨le.trans hq,pr⟩))
  have hu : (X.card:ℝ) ≤ (N:ℝ)^(0.49:ℝ) := by
    rw [hX]
    linarith [show (0:ℝ) ≤ K by positivity]
  have hm := hr X Y hx' hy' hX hY
  suffices ∃ p ∈ Nat.primesLE K, ∃ a ∈ X, ∃ b ∈ Y, (a:ZMod p) = -(b:ZMod p) by
    obtain ⟨p,hp,a,ax,b,by',he⟩ := this
    exact free p hp a ax b by' ((ZMod.natCast_eq_zero_iff (a+b) p).mp
      (by rw [Nat.cast_add,he,neg_add_cancel]))
  apply hm
  intro Z hz
  simp only [mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl
  · exact ht X _ hx' hy' hu hs
  · apply ht X _ hx' (flip_interval hy') hu
    intro p hp
    exact (Nat.add_le_add_left (flip_proj hy' p) _).trans (hs p hp)

end OMA.R_Green58_green_58_R3
