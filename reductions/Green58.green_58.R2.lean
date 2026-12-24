import FormalConjectures.GreensOpenProblems.«58»

-- Credit: @yuka30240
/-!
# Green 58 via residue overlaps and odd distances

The joint larger-sieve budget is motivated by Section 2 of OpenAI,
"The additive indecomposability of the primes", and @mikec-ai's growth note
https://github.com/mikec-ai/math-research/blob/910fb321eb282fd13b98e26e22b5dfd4ec027c7d/green58/growth.md.
Here the local estimate averages a reciprocal overlap without truncation.
Summing a separate larger-sieve inequality on each representation fiber,
with its own mass as weight, charges the diagonal to the sumset cardinality.
The local hypothesis has a paper argument via Pollard's inequality and
concavity of the square of the sum of square roots. The global inverse
problem for a single set of distances remains open.
-/
namespace OMA.R_Green58_green_58_R2
open Finset Filter
open scoped Classical Pointwise

/-- A finite cyclic-group inequality. The maps are arbitrary multisets of
equal mass in the prime field. There are no interval or size hypotheses. -/
def H1 : Prop :=
  ∃ P : ℕ, ∀ p : ℕ, P < p → p.Prime →
    ∀ (A B : Finset ℕ) (f g : ℕ → ZMod p), A.card = B.card →
      (∀ a ∈ A, ∀ b ∈ B, f a + g b ≠ 0) →
      let n (t : ZMod p) := ((A.image f).filter fun i => ∃ b ∈ B, i + g b = t).card
      let c (S : Finset ℕ) (u : ℕ → ZMod p) :=
        ∑ x ∈ S, ((S.filter fun y => u y = u x).card : ℝ)
      9017 * ((A.card : ℝ)^2 / p) ≤
        1000 * (∑ a ∈ A, ∑ b ∈ B, (1:ℝ) / n (f a + g b)) + 1410 * (c A f + c B g)

/-- Mixing test on a single set. Many distinct odd distances and a balanced
parity split should force a residue class containing both parities. -/
def H2 : Prop :=
  ∀ᶠ N : ℕ in atTop,
    let K := ⌊(N:ℝ)^(0.49:ℝ) / 2⌋₊
    ∀ T : Finset ℕ, T ⊆ Icc 0 (2*N) → T.card = 2*K →
      (T.filter (fun x => x%2=0)).card = K →
      let D := ((T ×ˢ T).image fun z => Nat.dist z.1 z.2).filter (fun d => d%2=1)
      (N:ℝ)^(0.667:ℝ) ≤ (D.card:ℝ) →
      ∃ d ∈ D, ∃ p ∈ Nat.primesLE K, p ∣ d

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

lemma both_sides {p : ℕ} (hp : p.Prime) (A B : Finset ℕ)
    (hcard : A.card=B.card) (h : ∀ a ∈ A, ∀ b ∈ B, ¬ p ∣ a+b) :
    4 * ((A.card:ℝ)^2/p) ≤
      (∑ x ∈ A, ((A.filter fun (y:ℕ) => (y:ZMod p) = x).card:ℝ)) +
        ∑ x ∈ B, ((B.filter fun (y:ℕ) => (y:ZMod p) = x).card:ℝ) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let f (x : ℕ) := (x:ZMod p)
  let g (x : ℕ) := -(x:ZMod p)
  let S := A.image f
  let T := B.image g
  have hdis : Disjoint S T := by
    refine disjoint_left.mpr ?_
    intro i hi hj
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    obtain ⟨b,hb,hb'⟩ := mem_image.mp hj
    have hab : (a:ZMod p) + b = 0 := eq_neg_iff_add_eq_zero.mp hb'.symm
    exact h a ha b hb ((ZMod.natCast_eq_zero_iff (a+b) p).mp (by push_cast;exact hab))
  have hst : (S.card:ℝ)+T.card ≤ p := by
    have hc := card_le_univ (S ∪ T)
    rw [ZMod.card,card_union_of_disjoint hdis] at hc
    exact_mod_cast hc
  let C := ∑ x ∈ A, ((A.filter fun (y:ℕ) => (y:ZMod p) = x).card:ℝ)
  let D := ∑ x ∈ B, ((B.filter fun (y:ℕ) => (y:ZMod p) = x).card:ℝ)
  have hc : (A.card:ℝ)^2 ≤ S.card*C :=
    class_cs A f S (fun x hx => mem_image_of_mem _ hx)
  have hd : (A.card:ℝ)^2 ≤ T.card*D := by
    simpa [g,D,← hcard] using class_cs B g T (fun x hx => mem_image_of_mem _ hx)
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hC : 0 ≤ C := by unfold C; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  rw [← mul_div_assoc,div_le_iff₀ hp']
  change 4 * (A.card:ℝ)^2 ≤ (C+D)*p
  have haux : 4*(A.card:ℝ)^2 ≤ (S.card+T.card:ℝ)*(C+D) := by
    have hcross : (A.card:ℝ)^2 ≤ Real.sqrt (S.card * D) * Real.sqrt (T.card * C) := by
      rw [← Real.sqrt_mul (by positivity),Real.le_sqrt (sq_nonneg _) (by positivity)]
      nlinarith only [mul_le_mul hc hd (sq_nonneg _) (by positivity)]
    nlinarith only [hc,hd,hcross,Real.sq_sqrt (show 0 ≤ (S.card:ℝ)*D by positivity),
      Real.sq_sqrt (show 0 ≤ (T.card:ℝ)*C by positivity),
      sq_nonneg (Real.sqrt (S.card * D) - Real.sqrt (T.card * C))]
  exact haux.trans (by rw [mul_comm (C+D)];exact mul_le_mul_of_nonneg_right hst (by positivity))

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

lemma regroup (A B : Finset ℕ) (F : ℕ → ℝ) :
    (∑ a ∈ A, ∑ b ∈ B, F (a+b)) =
      ∑ s ∈ A+B, ((((A ×ˢ B).filter fun z => z.1+z.2=s).card : ℝ) * F s) := by
  have h : ∀ z ∈ A ×ˢ B, z.1+z.2 ∈ A+B := fun z hz =>
    mem_add.mpr ⟨_,(mem_product.mp hz).1,_,(mem_product.mp hz).2,rfl⟩
  have eq := sum_fiberwise_of_maps_to' (g:=fun z : ℕ × ℕ => z.1+z.2) h F
  simpa [sum_product] using eq.symm

lemma repr_budget {N : ℕ} (hN : 0 < N) (A B : Finset ℕ) (ha : A ⊆ Icc 1 N)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
    let U (p s : ℕ) := ((A.image fun (a:ℕ) => (a:ZMod p)).filter fun i =>
       ∃ b ∈ B, i + b = (s:ZMod p))
    (∑ p ∈ P, Real.log p * ∑ a ∈ A, ∑ b ∈ B, (1:ℝ) / (U p (a+b)).card) ≤
      (A.card:ℝ)*B.card * Real.log N + (A+B).card * (∑ p ∈ P, Real.log p) := by
  intro U
  let R (s : ℕ) := (A ×ˢ B).filter fun z => z.1+z.2=s
  have tot : (∑ s ∈ A+B, ((R s).card:ℝ)) = (A.card:ℝ)*B.card := by
    simpa [R] using (regroup A B (fun _ => 1)).symm
  calc
    _ = ∑ p ∈ P, ∑ s ∈ A+B, Real.log p * ((R s).card * (1 / ((U p s).card:ℝ))) := by
      apply sum_congr rfl; intro p _
      rw [regroup A B (fun s => (1:ℝ) / (U p s).card), mul_sum]
    _ = ∑ s ∈ A+B, ∑ p ∈ P, Real.log p * ((R s).card * (1 / ((U p s).card:ℝ))) :=
      sum_comm
    _ ≤ ∑ s ∈ A+B, ((R s).card * Real.log N + ∑ p ∈ P, Real.log p) := by
      apply sum_le_sum; intro s hs
      let T := (R s).image Prod.fst
      have eq : T.card = (R s).card := by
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
      rw [← eq]
      apply fiber_budget hN T hT hn P hp (fun p => U p s)
      intro p _ x hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      obtain ⟨hz1,hz2⟩ := mem_filter.mp hz
      obtain ⟨ha',hb'⟩ := mem_product.mp hz1
      exact mem_filter.mpr ⟨mem_image_of_mem (fun a : ℕ => (a:ZMod p)) ha',z.2,hb',by rw [← hz2, Nat.cast_add]⟩
    _ = _ := by
      rw [sum_add_distrib,← sum_mul,tot,sum_const,nsmul_eq_mul]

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

lemma weighted (k : ℝ) (U V : Finset ℕ) (C R : ℕ → ℝ)
    (hu : ∀ p ∈ U, p.Prime) (hv : V ⊆ U)
    (large : ∀ p ∈ U, 4 * (k^2/p) ≤ C p)
    (small : ∀ p ∈ V, 9017 * (k^2/p) ≤ 1000 * R p + 1410 * C p) :
    (3377 * (∑ p ∈ V, Real.log p / p) + 5640 * ∑ p ∈ U, Real.log p / p) * k^2 ≤
      1000 * (∑ p ∈ V, Real.log p * R p) + 1410 * ∑ p ∈ U, Real.log p * C p := by
  have hV : (9017 * ∑ p ∈ V, Real.log p / p) * k^2 ≤
      1000 * (∑ p ∈ V, Real.log p * R p) + 1410 * ∑ p ∈ V, Real.log p * C p := by
    rw [mul_sum,sum_mul,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum; intro p hp
    convert mul_le_mul_of_nonneg_left (small p hp) (logp_pos (hu p (hv hp))) using 1 <;> ring
  have hW : (5640 * ∑ p ∈ U \ V, Real.log p / p) * k^2 ≤
      1410 * ∑ p ∈ U \ V, Real.log p * C p := by
    rw [mul_sum,sum_mul,mul_sum]
    apply sum_le_sum; intro p hp
    have h := (mem_sdiff.mp hp).1
    convert mul_le_mul_of_nonneg_left (large p h)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 1410) (logp_pos (hu p h))) using 1 <;> ring
  rw [sum_sdiff_eq_sub hv,sum_sdiff_eq_sub hv] at hW
  linarith only [hV,hW]

lemma upper_bound {N K Q P : ℕ} (hN : 0 < N)
    (A B : Finset ℕ) (ha : A ⊆ Icc 1 N) (hb : B ⊆ Icc 1 N)
    (hka : A.card = K) (hkb : B.card = K) (hq : Q ≤ K)
    (free : ∀ p ∈ Nat.primesLE K, ∀ a ∈ A, ∀ b ∈ B, ¬ p ∣ a+b)
    (loc : ∀ p : ℕ, P < p → p.Prime →
      ∀ (A B : Finset ℕ) (f g : ℕ → ZMod p), A.card = B.card →
        (∀ a ∈ A, ∀ b ∈ B, f a + g b ≠ 0) →
        let n (t : ZMod p) := ((A.image f).filter fun i => ∃ b ∈ B, i + g b = t).card
        let c (S : Finset ℕ) (u : ℕ → ZMod p) :=
          ∑ x ∈ S, ((S.filter fun y => u y = u x).card : ℝ)
        9017 * ((A.card : ℝ)^2 / p) ≤
          1000 * (∑ a ∈ A, ∑ b ∈ B, (1:ℝ) / n (f a + g b)) + 1410 * (c A f + c B g)) :
    (3377 * (∑ p ∈ Nat.primesLE Q \ Nat.primesLE P, Real.log p / p) +
      5640 * ∑ p ∈ Nat.primesLE K, Real.log p / p) * (K:ℝ)^2 ≤
    (3820 * Real.log N + 11280) * (K:ℝ)^2 + 4000 * (A+B).card * Q := by
  let U := Nat.primesLE K
  let V := Nat.primesLE Q \ Nat.primesLE P
  have hu : ∀ p ∈ U, p.Prime := fun _ h => (Nat.mem_primesLE.mp h).2
  have hv : V ⊆ U := by
    intro p h
    obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp (mem_sdiff.mp h).1
    exact Nat.mem_primesLE.mpr ⟨le.trans hq, pr⟩
  let C (S : Finset ℕ) (p : ℕ) :=
    ∑ x ∈ S, ((S.filter fun (y : ℕ) => (y:ZMod p) = x).card : ℝ)
  let R (p : ℕ) :=
    ∑ a ∈ A, ∑ b ∈ B, (1:ℝ) /
      (((A.image fun (x:ℕ) => (x:ZMod p)).filter fun i =>
        ∃ b' ∈ B, i + b' = ((a+b:ℕ):ZMod p)).card:ℝ)
  have hcard : A.card=B.card := hka.trans hkb.symm
  have large : ∀ p ∈ U, 4 * ((K:ℝ)^2/p) ≤ C A p + C B p := by
    intro p hp
    rw [← hka]
    exact both_sides (hu p hp) A B hcard (free p hp)
  have small : ∀ p ∈ V, 9017 * ((K:ℝ)^2/p) ≤ 1000 * R p + 1410 * (C A p+C B p) := by
    intro p hp
    have pr := hu p (hv hp)
    have hpp : P < p := lt_of_not_ge fun h =>
      (mem_sdiff.mp hp).2 (Nat.mem_primesLE.mpr ⟨h,pr⟩)
    have hnon : ∀ a ∈ A, ∀ b ∈ B, (a:ZMod p) + b ≠ 0 := by
      intro a ha b hb h
      exact free p (hv hp) a ha b hb ((ZMod.natCast_eq_zero_iff _ _).mp (by rw [Nat.cast_add];exact h))
    have h := loc p hpp pr A B (fun x => x) (fun y => y) hcard hnon
    simpa only [hka,R,C,Nat.cast_add] using h
  have h := weighted (K:ℝ) U V (fun p => C A p + C B p) R hu hv large small
  simp only [mul_add, sum_add_distrib] at h
  have ah : (∑ p ∈ U, Real.log p * C A p) ≤
      (K:ℝ)^2 * Real.log N + K * (∑ p ∈ U, Real.log p) := by
    simpa only [C,hka] using collision_budget hN A ha U hu
  have bh : (∑ p ∈ U, Real.log p * C B p) ≤
      (K:ℝ)^2 * Real.log N + K * (∑ p ∈ U, Real.log p) := by
    simpa only [C,hkb] using collision_budget hN B hb U hu
  have rh : (∑ p ∈ V, Real.log p * R p) ≤
      (K:ℝ)*K * Real.log N + (A+B).card * (∑ p ∈ V, Real.log p) := by
    simpa only [R,hka,hkb] using repr_budget hN A B ha V (fun p hp => hu p (hv hp))
  have tu : (∑ p ∈ U, Real.log p) ≤ 4 * (K:ℝ) := theta_bound K
  have tv : (∑ p ∈ V, Real.log p) ≤ 4 * (Q:ℝ) := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (sdiff_subset : V ⊆ Nat.primesLE Q) ?_)
      (theta_bound Q)
    exact fun p h _ => logp_pos (Nat.mem_primesLE.mp h).2
  change (3377 * (∑ p ∈ V, Real.log p / p) + 5640 * ∑ p ∈ U, Real.log p / p) *
    (K:ℝ)^2 ≤ _
  linarith only [h,ah,bh,rh,mul_le_mul_of_nonneg_left tu (Nat.cast_nonneg K),
    mul_le_mul_of_nonneg_left tv (Nat.cast_nonneg (A+B).card)]

lemma scale_weight (P : ℕ) :
    ∀ᶠ N : ℕ in atTop,
    let K := ⌊(N:ℝ)^(0.49:ℝ)/2⌋₊
    let Q := ⌊(N:ℝ)^(0.313:ℝ)/4⌋₊
    0 < N ∧ 2 ≤ K ∧ Q ≤ K ∧
    (N:ℝ)^(0.667:ℝ) * Q ≤ 4 * (K:ℝ)^2 ∧
    3820 * Real.log N + 30000 <
      3377 * (∑ p ∈ Nat.primesLE Q \ Nat.primesLE P, Real.log p / p) +
      5640 * ∑ p ∈ Nat.primesLE K, Real.log p / p := by
  let Z := ∑' n : ℕ, Real.log n / ((n:ℝ) * ((n:ℝ)-1))
  let W := ∑ p ∈ Nat.primesLE P, Real.log p / p
  let D := 30000 + 3377*(Real.log 8 + 1 + Z + W) + 5640*(Real.log 4 + 1 + Z)
  have hlog : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun n : ℕ => (n:ℝ)^(0.313:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.313)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,hlog.eventually (eventually_gt_atTop (D/0.601)),
    hpow.eventually (eventually_ge_atTop (8*((P:ℝ)+1)))] with N hN hN1 hN2
  intro K Q
  have hx : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hxp : 0 < (N:ℝ) := by linarith
  have hm : (N:ℝ)^(0.313:ℝ) ≤ (N:ℝ)^(0.49:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have hpn : 0 ≤ (P:ℝ) := by positivity
  have hkl : (N:ℝ)^(0.49:ℝ)/4 ≤ K := by
    have ht : (N:ℝ)^(0.49:ℝ)/2 < K + (1:ℝ) := Nat.lt_floor_add_one _
    linarith
  have hql : (N:ℝ)^(0.313:ℝ)/8 ≤ Q := by
    have ht : (N:ℝ)^(0.313:ℝ)/4 < Q + (1:ℝ) := Nat.lt_floor_add_one _
    linarith
  have hqu : (Q:ℝ) ≤ (N:ℝ)^(0.313:ℝ)/4 := Nat.floor_le (by positivity)
  have hps : Nat.primesLE P ⊆ Nat.primesLE Q := by
    have hpq : P ≤ Q := by exact_mod_cast (show (P:ℝ) ≤ Q by linarith)
    intro p hp
    obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨le.trans hpq,pr⟩
  refine ⟨hN,?_,?_,?_,?_⟩
  · exact_mod_cast (show (2:ℝ) ≤ K by linarith)
  · exact_mod_cast (show (Q:ℝ) ≤ K by linarith)
  · calc
      _ ≤ (N:ℝ)^(0.667:ℝ)*((N:ℝ)^(0.313:ℝ)/4) :=
        mul_le_mul_of_nonneg_left hqu (by positivity)
      _ = 4 * ((N:ℝ)^(0.49:ℝ)/4)^2 := by
        rw [← mul_div_assoc,← Real.rpow_add hxp,div_pow, sq ((N:ℝ)^(0.49:ℝ)),← Real.rpow_add hxp]
        norm_num
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hkl _) (by norm_num)
  · have lq := Real.log_le_log (by positivity) hql
    have lk := Real.log_le_log (by positivity) hkl
    rw [Real.log_div (by positivity) (by norm_num),Real.log_rpow hxp] at lq lk
    rw [sum_sdiff_eq_sub hps]
    have q : Real.log Q - 1 - Z ≤ ∑ p ∈ Nat.primesLE Q, Real.log p / p :=
      sum_log_div_ge_nat Q
    have k : Real.log K - 1 - Z ≤ ∑ p ∈ Nat.primesLE K, Real.log p / p :=
      sum_log_div_ge_nat K
    change 3820 * Real.log N + 30000 <
      3377 * ((∑ p ∈ Nat.primesLE Q, Real.log p / p) - W) +
      5640 * ∑ p ∈ Nat.primesLE K, Real.log p / p
    rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 0.601)] at hN1
    dsimp only [D] at hN1
    linarith only [q,k,lq,lk,hN1]

lemma odd_between {K : ℕ} (hK : 0<K) (U V : Finset ℕ)
    (hu : U.card=K) (hv : V.card=K)
    (cross : ∀ x ∈ U, ∀ y ∈ V, x%2≠y%2) :
    ((U ∪ V).filter (fun x => x%2=0)).card = K ∧
    ∀ x ∈ U ∪ V, ∀ y ∈ U ∪ V, (Nat.dist x y)%2=1 →
      (x ∈ U ∧ y ∈ V) ∨ (y ∈ U ∧ x ∈ V) := by
  obtain ⟨a,ha⟩ := card_pos.mp (hu.symm ▸ hK : 0 < U.card)
  obtain ⟨b,hb⟩ := card_pos.mp (hv.symm ▸ hK : 0 < V.card)
  have hab := cross a ha b hb
  have u : ∀ x ∈ U, x%2=a%2 := by
    intro x hx
    have := cross x hx b hb
    omega
  have v : ∀ y ∈ V, y%2=b%2 := by
    intro y hy
    have := cross a ha y hy
    omega
  constructor
  · by_cases e : a%2=0
    · have eq : (U ∪ V).filter (fun x => x%2=0) = U := by
        ext x
        rw [mem_filter,mem_union]
        constructor
        · rintro ⟨h|h,h0⟩
          · exact h
          · have := v x h; omega
        · exact fun h => ⟨Or.inl h,(u x h).trans e⟩
      rw [eq,hu]
    · have eq : (U ∪ V).filter (fun x => x%2=0) = V := by
        ext x
        rw [mem_filter,mem_union]
        constructor
        · rintro ⟨h|h,h0⟩
          · have := u x h; omega
          · exact h
        · intro h; exact ⟨Or.inr h,(v x h).trans (by omega)⟩
      rw [eq,hv]
  · intro x hx y hy h
    have hne : x%2 ≠ y%2 := by
      rcases le_total x y with l|l
      · rw [Nat.dist_eq_sub_of_le l] at h; omega
      · rw [Nat.dist_comm,Nat.dist_eq_sub_of_le l] at h; omega
    rcases mem_union.mp hx with hxu|hxv <;> rcases mem_union.mp hy with hyu|hyv
    · exact (hne ((u x hxu).trans (u y hyu).symm)).elim
    · exact Or.inl ⟨hxu,hyv⟩
    · exact Or.inr ⟨hyu,hxv⟩
    · exact (hne ((v x hxv).trans (v y hyv).symm)).elim

lemma pack_odd {N K : ℕ} (hK : 0<K) (A B : Finset ℕ)
    (ha : A ⊆ Icc 1 N) (hb : B ⊆ Icc 1 N)
    (hka : A.card=K) (hkb : B.card=K)
    (odd : ∀ a ∈ A, ∀ b ∈ B, (a+b)%2=1) :
    ∃ T : Finset ℕ, T ⊆ Icc 0 (2*N) ∧ T.card=2*K ∧
      (T.filter (fun x => x%2=0)).card=K ∧
      ((T ×ˢ T).image fun z => Nat.dist z.1 z.2).filter (fun d => d%2=1) = A+B := by
  let U := A.image (fun a => N+a)
  let V := B.image (fun b => N-b)
  have hu : U.card=K := by
    rw [← hka]; exact card_image_iff.mpr fun a _ b _ h => Nat.add_left_cancel h
  have hv : V.card=K := by
    rw [← hkb]; apply card_image_iff.mpr
    intro b h1 c h2 eq
    have := (mem_Icc.mp (hb h1)).2
    have := (mem_Icc.mp (hb h2)).2
    change N-b=N-c at eq
    omega
  have cross : ∀ x ∈ U, ∀ y ∈ V, x%2≠y%2 := by
    intro x hx y hy
    obtain ⟨a,h,rfl⟩ := mem_image.mp hx
    obtain ⟨b,g,rfl⟩ := mem_image.mp hy
    have := odd a h b g
    have := (mem_Icc.mp (hb g)).2
    omega
  have dis : Disjoint U V := disjoint_left.mpr fun x hx hy => cross x hx x hy rfl
  obtain ⟨even,opp⟩ := odd_between hK U V hu hv cross
  refine ⟨U ∪ V,?_,?_,even,?_⟩
  · intro x hx
    rcases mem_union.mp hx with huv|huv
    · obtain ⟨a,h,rfl⟩ := mem_image.mp huv
      have := (mem_Icc.mp (ha h)).2
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    · obtain ⟨b,h,rfl⟩ := mem_image.mp huv
      exact mem_Icc.mpr ⟨by omega,by omega⟩
  · rw [card_union_of_disjoint dis,hu,hv]; omega
  · have dist : ∀ a b : ℕ, b ∈ B → Nat.dist (N+a) (N-b) = a+b := by
      intro a b h
      have := (mem_Icc.mp (hb h)).2
      rw [Nat.dist_comm,Nat.dist_eq_sub_of_le (by omega)]
      omega
    have good : ∀ x ∈ U, ∀ y ∈ V, Nat.dist x y ∈ A+B := by
      intro x hx y hy
      obtain ⟨a,h,rfl⟩ := mem_image.mp hx
      obtain ⟨b,g,rfl⟩ := mem_image.mp hy
      rw [dist a b g]
      exact mem_add.mpr ⟨a,h,b,g,rfl⟩
    ext d
    constructor
    · intro h
      obtain ⟨hd,ho⟩ := mem_filter.mp h
      obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hd
      obtain ⟨hx,hy⟩ := mem_product.mp hxy
      rcases opp x hx y hy ho with ⟨h1,h2⟩|⟨h1,h2⟩
      · exact good x h1 y h2
      · exact Nat.dist_comm y x ▸ good y h1 x h2
    · intro h
      obtain ⟨a,h1,b,h2,rfl⟩ := mem_add.mp h
      refine mem_filter.mpr ⟨mem_image.mpr ⟨(N+a,N-b),mem_product.mpr ⟨?_,?_⟩,dist a b h2⟩,odd a h1 b h2⟩
      · exact mem_union.mpr (Or.inl (mem_image_of_mem _ h1))
      · exact mem_union.mpr (Or.inr (mem_image_of_mem _ h2))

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

/-- The local inequality implies growth
for every pair of sets avoiding the small-prime congruences. -/
theorem growth (hl : H1) :
    ∀ᶠ N : ℕ in atTop,
      let K := ⌊(N:ℝ)^(0.49:ℝ)/2⌋₊
      2 ≤ K ∧ ∀ A B : Finset ℕ, A ⊆ Icc 1 N → B ⊆ Icc 1 N →
        A.card=K → B.card=K →
        (∀ p ∈ Nat.primesLE K, ∀ a ∈ A, ∀ b ∈ B, ¬ p ∣ a+b) →
        (N:ℝ)^(0.667:ℝ) ≤ ((A+B).card:ℝ) := by
  obtain ⟨P,hP⟩ := hl
  filter_upwards [scale_weight P] with N hg
  let K := ⌊(N:ℝ)^(0.49:ℝ)/2⌋₊
  let Q := ⌊(N:ℝ)^(0.313:ℝ)/4⌋₊
  obtain ⟨hn,hk,hq,hscale,hw⟩ := hg
  refine ⟨hk,?_⟩
  intro A B ha hb hka hkb free
  have h := upper_bound (N:=N) (K:=K) (Q:=Q) hn A B ha hb hka hkb hq free hP
  have hpos : 0 < (K:ℝ)^2 := by
    have e : 0<K := by omega
    positivity
  have cmp : (3820 * Real.log N + 30000) * (K:ℝ)^2 <
      (3820 * Real.log N + 11280) * (K:ℝ)^2 + 4000 * (A+B).card * Q :=
    (mul_lt_mul_of_pos_right hw hpos).trans_le h
  by_contra! he
  have hprod : ((A+B).card:ℝ) * Q ≤ 4 * (K:ℝ)^2 :=
    (mul_le_mul_of_nonneg_right he.le (Nat.cast_nonneg Q)).trans hscale
  linarith only [cmp,hprod,hpos]

theorem main : H1 → H2 → type_of% @Green58.green_58 := by
  intro hl hd
  filter_upwards [growth hl,hd] with N hg ht
  intro A hA B hB ha hb
  let K := ⌊(N:ℝ)^(0.49:ℝ)/2⌋₊
  have hsize : ∀ S : Finset ℕ, (N:ℝ)^(0.49:ℝ) ≤ S.card → 2*K ≤ S.card := by
    intro S hS
    have hk : (K:ℝ) ≤ (N:ℝ)^(0.49:ℝ)/2 := Nat.floor_le (by positivity)
    exact_mod_cast (show 2*(K:ℝ) ≤ S.card by linarith)
  obtain ⟨X,hx,hX,h1⟩ := trim hA (hsize A ha)
  obtain ⟨Y,hy,hY,h2⟩ := trim hB (hsize B hb)
  obtain ⟨hk,grow⟩ := hg
  have hkn : 2 ≤ K := hk
  by_contra! bad
  have free : ∀ p ∈ Nat.primesLE K, ∀ a ∈ X, ∀ b ∈ Y, ¬ p ∣ a+b := by
    intro p hp a hx' b hy' hp'
    obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp hp
    have := h1 a hx'
    have hit : a+b ∈ A+B := mem_add.mpr ⟨a,hx hx',b,hy hy',rfl⟩
    apply bad _ hit
    refine ⟨by omega,?_⟩
    intro prime
    have := pr.one_lt
    rcases prime.eq_one_or_self_of_dvd p hp' with h|h <;> omega
  have odd : ∀ a ∈ X, ∀ b ∈ Y, (a+b)%2=1 := by
    intro a h b g
    have := free 2 (Nat.mem_primesLE.mpr ⟨hkn,Nat.prime_two⟩) a h b g
    omega
  have sx := Subset.trans hx hA
  have sy := Subset.trans hy hB
  have sz := grow X Y sx sy hX hY free
  obtain ⟨T,hT,cT,eT,dT⟩ := pack_odd (by omega : 0<K) X Y sx sy hX hY odd
  have hh := ht T hT cT eT
  dsimp only at hh
  rw [dT] at hh
  obtain ⟨d,h,p,hp,hpd⟩ := hh sz
  obtain ⟨a,h1',b,h2',rfl⟩ := mem_add.mp h
  exact free p hp a h1' b h2' hpd

end OMA.R_Green58_green_58_R2
