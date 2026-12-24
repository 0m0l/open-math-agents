import OMAStatements.S_oeis_a293662
import Mathlib

-- Reduction oeis-a293662.R1
-- Credit: @para1lel
/-!
A length n circular prime with unequal digits is aperiodic and coprime to
9^n−1. For every sufficiently large n we find a prime p > 9 with p^7 < n
and p ∤ 9^n−1 by counting small primes of orders dividing n. Divide each
rotation by 9^n−1 modulo p. Moving digit d maps x to (x+d)/9, and paths
of prime rotations must avoid zero. A discrete Poincaré inequality on
ZMod p gives a strict saving over the six possible digits per step.

The two open estimates are exponential moments over a finite set of
words. The first sieves rotations up to n. The second uses primes in
(n,n^10] and the weights of the first sieve. A word surviving every test
contributes 24^n, more than the combined bound after the path saving.
-/
namespace OMA.R_oeis_a293662_R1
open Finset OMA.S_oeis_a293662

open Filter

/-- Small primes. Count each word with weight four for each surviving rotation. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, p.Prime → 9 < p → p^7 < n → (9:ZMod p)^n ≠ 1 →
    ∀ S : Finset (List ℕ), (∀ l, l ∈ S ↔ l.length = n ∧
      (∀ d ∈ l, d ∈ ({1,2,4,5,7,8} : Finset ℕ)) ∧
      (Nat.ofDigits 9 l : ℕ).Coprime (9^n-1) ∧
      (∀ i : ℕ, 0 < i → i < n → l.rotate i ≠ l) ∧
      ∀ i : ℕ, ¬ p ∣ (Nat.ofDigits 9 (l.rotate i) : ℕ)) →
    let A := fun l : List ℕ => ((range n).filter fun i =>
      ∀ q ∈ n.primesLE, ¬ q ∣ (Nat.ofDigits 9 (l.rotate i) : ℕ)).card
    (∑ l ∈ S, 4^(A l)) ≤ 2^(n+n/(2304*p^2)) * S.card

/-- Primes from n to n^10, under the small-prime weight. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, p.Prime → 9 < p → p^7 < n → (9:ZMod p)^n ≠ 1 →
    ∀ S : Finset (List ℕ), (∀ l, l ∈ S ↔ l.length = n ∧
      (∀ d ∈ l, d ∈ ({1,2,4,5,7,8} : Finset ℕ)) ∧
      (Nat.ofDigits 9 l : ℕ).Coprime (9^n-1) ∧
      (∀ i : ℕ, 0 < i → i < n → l.rotate i ≠ l) ∧
      ∀ i : ℕ, ¬ p ∣ (Nat.ofDigits 9 (l.rotate i) : ℕ)) →
    let A := fun l : List ℕ => ((range n).filter fun i =>
      ∀ q ∈ n.primesLE, ¬ q ∣ (Nat.ofDigits 9 (l.rotate i) : ℕ)).card
    let Q : Finset ℕ := (n^10).primesLE \ n.primesLE
    let B := fun l : List ℕ => ((range n).filter fun i =>
      ∀ q ∈ Q, ¬ q ∣ (Nat.ofDigits 9 (l.rotate i) : ℕ)).card
    (∑ l ∈ S, 4^(A l) * 6^(B l)) ≤ 2^(n+n/(2304*p^2)) * ∑ l ∈ S, 4^(A l)

theorem exponential : ∀ᶠ n : ℕ in atTop, 8*n^10+1 < 9^n := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 10 (by norm_num : (1:ℝ)<9)
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/10)),
    eventually_gt_atTop 0] with n hh hn
  change (n:ℝ)^10 / 9^n < 1/10 at hh
  rw [div_lt_iff₀ (by positivity)] at hh
  have he : 10*n^10 < 9^n := by exact_mod_cast (show 10*(n:ℝ)^10 < 9^n by linarith)
  have : 0 < n^10 := by positivity
  omega
open Real
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6a8403e5848170a4350f7f586fed9d3298455316/reductions/oeis-a357062.R1.lean#L103-L157 (via LTS Wiki)
private theorem exponent_succ_le_pow_two (k : ℕ) : k+1 ≤ 2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ]
    omega

private theorem uniform_factor {δ : ℝ} (hδ : 0 < δ) {p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
    (k:ℝ)+1 ≤ (1+1/(δ*log 2)) * ((p:ℝ)^k)^δ := by
  let c := δ*log 2
  have hc : 0 < c := mul_pos hδ (log_pos (by norm_num))
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hpk : (0:ℝ) < p := by linarith
  have hl := log_le_log (by norm_num : 0 < (2:ℝ)) hp'
  have hprod : c*(k:ℝ) ≤ log (p:ℝ)*((k:ℝ)*δ) := by
    calc
      c*(k:ℝ) = log 2*((k:ℝ)*δ) := by dsimp [c]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hl (by positivity)
  have hexp : 1+c*(k:ℝ) ≤ ((p:ℝ)^k)^δ := by
    rw [← rpow_natCast, ← rpow_mul hpk.le, rpow_def_of_pos hpk]
    exact (add_one_le_exp (c*(k:ℝ))).trans' (by linarith) |>.trans (exp_le_exp.mpr hprod)
  have hpoly : (k:ℝ)+1 ≤ (1+1/c)*(1+c*(k:ℝ)) := by
    calc
      (k:ℝ)+1 ≤ 1+(k:ℝ)+1/c+c*(k:ℝ) := by
        have h1 : 0 ≤ 1/c := by positivity
        have h2 : 0 ≤ c*(k:ℝ) := by positivity
        linarith
      _ = _ := by field_simp; ring
  exact hpoly.trans (mul_le_mul_of_nonneg_left hexp (by positivity))

private theorem large_factor {δ : ℝ} (hδ : 0 < δ) {p B : ℕ}
    (hB : (2:ℝ)^(1/δ) ≤ B) (hp : B ≤ p) (k : ℕ) :
    (k:ℝ)+1 ≤ ((p:ℝ)^k)^δ := by
  have hp' : (B:ℝ) ≤ p := by exact_mod_cast hp
  have h₂ : (2:ℝ) ≤ (p:ℝ)^δ := by
    have h := rpow_le_rpow (by positivity) (hB.trans hp') hδ.le
    rw [← rpow_mul (by norm_num : 0 ≤ (2:ℝ)), one_div, inv_mul_cancel₀ hδ.ne', rpow_one] at h
    exact h
  calc
    (k:ℝ)+1 ≤ (2:ℝ)^k := by exact_mod_cast exponent_succ_le_pow_two k
    _ ≤ ((p:ℝ)^δ)^k := pow_le_pow_left₀ (by norm_num) h₂ k
    _ = ((p:ℝ)^k)^δ := by
      rw [← rpow_natCast _ k, ← rpow_mul (by positivity : 0 ≤ (p:ℝ)),
        mul_comm δ, rpow_mul (by positivity : 0 ≤ (p:ℝ)), rpow_natCast]

private theorem prod_rpow {s : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ p ∈ s, 0 ≤ f p) (δ : ℝ) :
    (∏ p ∈ s, f p ^ δ) = (∏ p ∈ s, f p)^δ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, mul_rpow (hf a (mem_insert_self ..))
      (prod_nonneg fun p hp => hf p (mem_insert_of_mem hp)),
      ih (fun p hp => hf p (mem_insert_of_mem hp))]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6a8403e5848170a4350f7f586fed9d3298455316/reductions/oeis-a357062.R1.lean#L158-L207 (via LTS Wiki)
theorem divisor_bound (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (n.divisors.card:ℝ) ≤ C*(n:ℝ)^δ := by
  obtain ⟨B,hB⟩ := exists_nat_gt ((2:ℝ)^(1/δ))
  let C := 1+1/(δ*log 2)
  have hc : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  refine ⟨C^B,pow_pos (by linarith) _,?_⟩
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Real.zero_rpow hδ.ne']
  let S := n.primeFactors
  let weight := fun p : ℕ => if p<B then C else 1
  let f := fun p : ℕ => (p:ℝ)^(n.factorization p)
  have hw : ∀ p : ℕ, 0 ≤ weight p := by
    intro p
    dsimp [weight]
    split <;> linarith
  have hf : ∀ p : ℕ, 0 ≤ f p := by intro p; exact pow_nonneg (by positivity) _
  have hfactor : ∀ p ∈ S, (n.factorization p:ℝ)+1 ≤ weight p * (f p)^δ := by
    intro p hp
    by_cases hpB : p < B
    · simpa [weight,f,C,hpB] using
        uniform_factor hδ (Nat.prime_of_mem_primeFactors hp).two_le (n.factorization p)
    · simpa [weight,f,hpB] using large_factor hδ hB.le (Nat.le_of_not_lt hpB) (n.factorization p)
  have hweights : (∏ p ∈ S, weight p) ≤ C^B := by
    have hcut : (S.filter (fun p => p<B)).card ≤ B := by
      have sub : S.filter (fun p => p<B) ⊆ range B :=
        fun p hp => mem_range.mpr (mem_filter.mp hp).2
      simpa using card_le_card sub
    calc
      (∏ p ∈ S, weight p) = C^((S.filter (fun p => p<B)).card) := by
        classical
        unfold weight
        rw [← prod_filter]
        simp
      _ ≤ C^B := pow_le_pow_right₀ hc hcut
  have hprod : (∏ p ∈ S, f p) = (n:ℝ) := by
    have fact := Nat.prod_factorization_pow_eq_self hn
    rw [Finsupp.prod, Nat.support_factorization] at fact
    dsimp [S,f]
    exact_mod_cast fact
  calc
    (n.divisors.card:ℝ) = ∏ p ∈ S, ((n.factorization p:ℝ)+1) := by
      rw [Nat.card_divisors hn]
      push_cast
      rfl
    _ ≤ ∏ p ∈ S, weight p * (f p)^δ :=
      prod_le_prod (fun p _ => by positivity) hfactor
    _ = (∏ p ∈ S, weight p) * (n:ℝ)^δ := by
      rw [prod_mul_distrib, prod_rpow (fun p _ => hf p), hprod]
    _ ≤ C^B * (n:ℝ)^δ := mul_le_mul_of_nonneg_right hweights (by positivity)

open Filter

private lemma many {t : ℕ} (ht : 100 ≤ t) : 5*t^4 < (t^6).primesLE.card := by
  have ht' : (100:ℝ) ≤ t := by exact_mod_cast ht
  have ht1 : (1:ℝ) ≤ t := by linarith
  have ht0 : (0:ℝ) < t := by linarith
  have ht6 : (1:ℝ) < (t:ℝ)^6 := one_lt_pow₀ (by linarith) (by decide)
  rw [Nat.primesLE_card_eq_primeCounting]
  suffices (5:ℝ)*(t:ℝ)^4 < ((t^6).primeCounting : ℝ) by exact_mod_cast this
  apply lt_of_lt_of_le _ (Chebyshev.pi_ge (t^6))
  rw [Nat.cast_pow,lt_div_iff₀ (Real.log_pos ht6)]
  have hup := Real.log_le_log (by positivity : 0 < (t:ℝ)^6 + 1)
    (show (t:ℝ)^6+1 ≤ 2*(t:ℝ)^6 by linarith)
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hup
  rw [Real.log_pow]
  norm_num at hup ⊢
  have hl := Real.log_le_sub_one_of_pos ht0
  have h5 : (t:ℝ) ≤ (t:ℝ)^5 := le_self_pow₀ ht1 (by decide)
  linarith only [mul_le_mul_of_nonneg_right hl (show 0 ≤ (t:ℝ)^4 by positivity),
    mul_le_mul_of_nonneg_right ht' (show 0 ≤ (t:ℝ)^5 by positivity),hup,hl,ht1,h5,
    mul_lt_mul_of_pos_left Real.log_two_gt_d9 (show (0:ℝ) < (t:ℝ)^6 by positivity),
    Real.log_two_lt_d9,show 0 ≤ (t:ℝ)^4 by positivity]

private def fiber (t d : ℕ) := (t^6).primesLE.filter fun q => d ∣ q-1 ∧ q ∣ 9^d-1

private lemma small_fiber {t d : ℕ} (hd : 0 < d) : (fiber t d).card ≤ 4*t^3 := by
  have hp (q : ℕ) (h : q ∈ fiber t d) := (Nat.mem_primesLE.mp (mem_filter.mp h).1).2
  rcases le_or_gt d (t^3) with h|h
  · have prod : ∏ q ∈ fiber t d, q ∣ 9^d-1 := by
      apply Finset.prod_primes_dvd _ (fun q hq => (hp q hq).prime)
      exact fun q hq => (mem_filter.mp hq).2.2
    have h9 : 1 < 9^d := one_lt_pow₀ (by decide) hd.ne'
    apply (Nat.pow_le_pow_iff_right (a:=2) (by decide)).mp
    calc
      2^(fiber t d).card = ∏ _ ∈ fiber t d, 2 := by simp
      _ ≤ ∏ q ∈ fiber t d, q := prod_le_prod (fun _ _ => Nat.zero_le _) (fun q hq => (hp q hq).two_le)
      _ ≤ 9^d-1 := Nat.le_of_dvd (by omega) prod
      _ ≤ (2^4)^d := (Nat.sub_le _ _).trans (Nat.pow_le_pow_left (by decide : 9 ≤ 2^4) d)
      _ ≤ 2^(4*t^3) := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
  · have ht : (fiber t d).card ≤ (range (t^3)).card := by
      apply card_le_card_of_injOn (fun q => (q-1)/d)
      · intro q hq
        have hle := (Nat.mem_primesLE.mp (mem_filter.mp hq).1).1
        have hq2 := (hp q hq).two_le
        apply mem_range.mpr
        apply (Nat.div_lt_iff_lt_mul hd).mpr
        calc
          q-1 < t^6 := by omega
          _ = t^3*t^3 := by ring
          _ ≤ t^3*d := Nat.mul_le_mul_left _ h.le
      · intro q hq r hr he
        have hmul := congrArg (· * d) (show (q-1)/d = (r-1)/d from he)
        rw [Nat.div_mul_cancel (mem_filter.mp hq).2.1,Nat.div_mul_cancel (mem_filter.mp hr).2.1] at hmul
        have := (hp q hq).two_le
        have := (hp r hr).two_le
        omega
    rw [card_range] at ht
    omega

private theorem spare {n : ℕ} (hn : 0 < n) :
    ∃ p : ℕ, p.Prime ∧ 9 < p ∧ p ≤ (100+n.divisors.card)^6 ∧ (9:ZMod p)^n ≠ 1 := by
  let t := 100+n.divisors.card
  have ht : 100 ≤ t := by unfold t; omega
  by_contra! he
  have sub : (t^6).primesLE ⊆ range 10 ∪ n.divisors.biUnion (fiber t) := by
    intro p hp
    obtain ⟨hle,hpr⟩ := Nat.mem_primesLE.mp hp
    by_cases h9 : 9 < p
    · let _ : Fact p.Prime := ⟨hpr⟩
      have h0 : (9:ZMod p) ≠ 0 := by
        change (↑(9:ℕ) : ZMod p) ≠ 0
        rw [Ne,ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt (by decide) h9
      let d := orderOf (9:ZMod p)
      have hd : d ∣ n := orderOf_dvd_of_pow_eq_one (he p hpr h9 hle)
      refine mem_union_right _ (mem_biUnion.mpr ⟨d,Nat.mem_divisors.mpr ⟨hd,hn.ne'⟩,
        mem_filter.mpr ⟨hp,orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h0),?_⟩⟩)
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ (by decide : 0 < 9)),
        Nat.cast_pow,Nat.cast_one,sub_eq_zero]
      norm_num only [Nat.cast_ofNat]
      exact pow_orderOf_eq_one _
    · exact mem_union_left _ (mem_range.mpr (by omega))
  have hb := (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left
    (card_biUnion_le_card_mul _ _ (4*t^3) (fun d hd => small_fiber (Nat.pos_of_mem_divisors hd))) _))
  rw [card_range] at hb
  have htc : n.divisors.card ≤ t := Nat.le_add_left _ _
  have h3 : t ≤ t^3 := Nat.le_self_pow (by decide) _
  have h4 : t ≤ t^4 := Nat.le_self_pow (by decide) _
  nlinarith [many ht, Nat.mul_le_mul_right (4*t^3) htc]

private lemma slow (k : ℕ) (hk : 0 < k) :
    ∀ᶠ n : ℕ in atTop, (100+n.divisors.card)^k < n := by
  let r := ((k:ℝ)⁻¹)/2
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨C,hC,h⟩ := divisor_bound r hr
  have ht := (tendsto_rpow_atTop hr).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually (eventually_gt_atTop (100+C)),eventually_gt_atTop 0] with n hn hn'
  change 100+C < (n:ℝ)^r at hn
  have hn0 : 0 ≤ (n:ℝ) := by positivity
  have hs : 100+(n.divisors.card:ℝ) < (n:ℝ)^((k:ℝ)⁻¹) := by
    rw [show ((k:ℝ)⁻¹) = r+r by unfold r; ring,Real.rpow_add (by exact_mod_cast hn' : (0:ℝ)<n)]
    nlinarith [h n]
  have hh := pow_lt_pow_left₀ hs (by positivity) hk.ne'
  rw [Real.rpow_inv_natCast_pow hn0 hk.ne'] at hh
  exact_mod_cast hh

theorem small_modulus (k : ℕ) (hk : 0 < k) :
    ∀ᶠ n : ℕ in atTop, ∃ p : ℕ, p.Prime ∧ 9 < p ∧ p^k < n ∧ (9:ZMod p)^n ≠ 1 := by
  filter_upwards [slow (6*k) (by omega),eventually_gt_atTop 0] with n hs hn
  obtain ⟨p,hp,h9,hle,hg⟩ := spare hn
  rw [pow_mul] at hs
  exact ⟨p,hp,h9,(Nat.pow_le_pow_left hle k).trans_lt hs,hg⟩

variable {p : ℕ} [Fact p.Prime]

private noncomputable def mass (f : ZMod p → ℝ) := ∑ x, (f x)^2
private noncomputable def grad (f : ZMod p → ℝ) := ∑ x, (f (x+1) - f x)^2

private theorem poincare (f : ZMod p → ℝ) (hf : f 0 = 0) :
    mass f ≤ (p:ℝ)^2 * grad f := by
  have atx (x : ZMod p) : (f x)^2 ≤ (p:ℝ) * grad f := by
    let J := range x.val
    let g : ZMod p → ℝ := fun i => f (i+1) - f i
    have step : (∑ i ∈ J, g i) = f x := by
      have he := Finset.sum_range_sub (fun i => f i) x.val
      simpa [J,g,hf] using he
    have hi : Set.InjOn (fun i : ℕ => (i : ZMod p)) ↑J := by
      intro i hi j hj he
      have he' := congrArg ZMod.val he
      rwa [ZMod.val_natCast_of_lt ((mem_range.mp hi).trans x.val_lt),
        ZMod.val_natCast_of_lt ((mem_range.mp hj).trans x.val_lt)] at he'
    have hle : (∑ i ∈ J, (g i)^2) ≤ grad f := by
      change _ ≤ ∑ i : ZMod p, (g i)^2
      have sub := Finset.sum_le_sum_of_subset_of_nonneg
        (f:=fun i => (g i)^2) (Finset.subset_univ (J.image (fun i : ℕ => (i : ZMod p))))
        (by intros; positivity)
      rwa [Finset.sum_image hi] at sub
    have hs := Finset.sum_mul_sq_le_sq_mul_sq J (fun _ => (1:ℝ)) (fun i => g i)
    simp only [one_mul, one_pow, step, sum_const, nsmul_eq_mul, mul_one] at hs
    have hc : (J.card : ℝ) ≤ p := by exact_mod_cast (show J.card ≤ p by simpa [J] using x.val_lt.le)
    exact hs.trans (mul_le_mul hc hle (by positivity) (by positivity))
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => atx x)
  simpa [mass,ZMod.card,sq,mul_assoc] using h

private def D : Finset ℕ := {1,2,4,5,7,8}

private theorem gain (g : ZMod p → ℝ) (hg : g 0 = 0) :
    (∑ x : ZMod p, (∑ d ∈ D, g (x+d))^2) ≤ (36 - 1/(p:ℝ)^2) * mass g := by
  have diff (a b c d e f : ℝ) :
      (a+b+c+d+e+f)^2 + (b-a)^2 ≤ 6*(a^2+b^2+c^2+d^2+e^2+f^2) := by
    linarith only [sq_nonneg (a-c),sq_nonneg (a-d),sq_nonneg (a-e),sq_nonneg (a-f),
      sq_nonneg (b-c),sq_nonneg (b-d),sq_nonneg (b-e),sq_nonneg (b-f),sq_nonneg (c-d),
      sq_nonneg (c-e),sq_nonneg (c-f),sq_nonneg (d-e),sq_nonneg (d-f),sq_nonneg (e-f)]
  have hx (x : ZMod p) : (∑ d ∈ D, g (x+d))^2 + (g (x+1+1)-g (x+1))^2 ≤
      6 * ∑ d ∈ D, (g (x+d))^2 := by
    norm_num [D,add_assoc]
    convert diff (g (x+1)) (g (x+2)) (g (x+4)) (g (x+5)) (g (x+7)) (g (x+8)) using 1 <;> ring
  have rot (d : ZMod p) (f : ZMod p → ℝ) : ∑ x, f (x+d) = ∑ x, f x :=
    Equiv.sum_comp (Equiv.addRight d) f
  have hall := Finset.sum_le_sum (s:=univ) (fun x _ => hx x)
  rw [sum_add_distrib, ← mul_sum, sum_comm (s:=univ) (t:=D),
    rot 1 (fun x => (g (x+1)-g x)^2)] at hall
  have hsum : (∑ d ∈ D, ∑ x : ZMod p, (g (x+d))^2) = 6 * mass g := by
    have he (d : ℕ) : (∑ x : ZMod p, (g (x+d))^2) = mass g := rot d (fun x => (g x)^2)
    simp only [he,sum_const,nsmul_eq_mul,show D.card = 6 from by decide]
    norm_num
  rw [hsum] at hall
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hgrad : 1/(p:ℝ)^2 * mass g ≤ grad g := by
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    exact poincare g hg
  unfold grad at hgrad
  linarith only [hall,hgrad]

/- A state is the value of a rotation divided by 9^n−1 modulo p.
   Moving its units digit d to the other end sends x to (x+d)/9. -/
private def paths : ℕ → ZMod p → Finset (List ℕ)
  | 0, x => if x = 0 then ∅ else {[]}
  | k+1, x => if x = 0 then ∅ else
    D.biUnion fun d => (paths k ((x+d)/9)).image (List.cons d)

private def countPaths (n : ℕ) (x : ZMod p) : ℝ := (paths n x).card

private lemma zero_paths (n : ℕ) : countPaths n (0:ZMod p) = 0 := by
  cases n <;> simp [countPaths,paths]

private lemma paths_step (n : ℕ) (x : ZMod p) :
    countPaths (n+1) x ≤ ∑ d ∈ D, countPaths n ((x+(d:ZMod p))/9) := by
  by_cases hx : x = 0
  · rw [hx,zero_paths]; unfold countPaths; positivity
  unfold countPaths
  rw [paths, if_neg hx]
  rw [← Nat.cast_sum]
  apply Nat.cast_le.mpr
  exact card_biUnion_le.trans (Finset.sum_le_sum (fun _ _ => card_image_le))

private lemma nine (h : 9 < p) : (9:ZMod p) ≠ 0 := by
  change (↑(9:ℕ) : ZMod p) ≠ 0
  rw [Ne,ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (by decide) h

private lemma paths_mass (h : 9 < p) (n : ℕ) :
    mass (countPaths (p:=p) n) ≤ (36 - 1/(p:ℝ)^2)^n * p := by
  induction n with
  | zero =>
    have hle : ∀ x : ZMod p, (countPaths 0 x)^2 ≤ 1 := by
      intro x
      by_cases hx : x = 0 <;> simp [countPaths,paths,hx]
    simpa [mass,ZMod.card] using Finset.sum_le_sum (s:=univ) (fun x _ => hle x)
  | succ n ih =>
    let g := fun x : ZMod p => countPaths n (x/9)
    have h0 : g 0 = 0 := by simp [g,zero_paths]
    have he : mass g = mass (countPaths (p:=p) n) := by
      unfold mass g
      simp only [div_eq_mul_inv]
      exact Equiv.sum_comp (Equiv.mulRight₀ _ (inv_ne_zero (nine h))) (fun x => countPaths n x ^ 2)
    have ha : (0:ℝ) ≤ 36 - 1/(p:ℝ)^2 := by
      have hp : (9:ℝ) < p := by exact_mod_cast h
      rw [sub_nonneg,div_le_iff₀ (by positivity)]; nlinarith
    have hh := gain g h0
    rw [he] at hh
    apply le_trans _ (hh.trans ((mul_le_mul_of_nonneg_left ih ha).trans_eq
      (by rw [pow_succ' _ n,mul_assoc])))
    exact sum_le_sum (fun x _ => pow_le_pow_left₀ (by unfold countPaths; positivity) (paths_step n x) 2)

private def pool (p n : ℕ) [Fact p.Prime] : Finset (List ℕ) :=
  univ.biUnion (fun x : ZMod p => paths n x)

theorem pool_bound (h : 9 < p) (n : ℕ) :
    ((pool p n).card:ℝ)^2 ≤ (p:ℝ)^2 * (36 - 1/(p:ℝ)^2)^n := by
  have hu : ((pool p n).card:ℝ) ≤ ∑ x : ZMod p, countPaths n x := by
    unfold pool countPaths
    exact_mod_cast card_biUnion_le
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun _ : ZMod p => (1:ℝ)) (countPaths n)
  simp only [one_mul,one_pow,sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one] at cs
  exact (pow_le_pow_left₀ (by positivity) hu 2).trans (cs.trans
    ((mul_le_mul_of_nonneg_left (paths_mass h n) (by positivity : (0:ℝ) ≤ p)).trans_eq (by ring)))

private lemma first_digit {m : ℕ} (h : IsCircularPrime m) (hm : 3 ≤ (Nat.digits 9 m).length) :
    ∀ d ∈ Nat.digits 9 m, d ∈ D := by
  intro d hd
  have hd9 := Nat.digits_lt_base (by decide : 1 < 9) hd
  obtain ⟨s,t,he⟩ := List.mem_iff_append.mp hd
  have h0 : 0 ∉ Nat.digits 9 m := by
    intro hx
    obtain ⟨u,v,hu⟩ := List.mem_iff_append.mp hx
    have hr := h u.length
    rw [hu,List.rotate_append_length_eq, List.cons_append, Nat.ofDigits_cons,zero_add] at hr
    exact (by decide : ¬Nat.Prime 9) (by
      have h9 := (Nat.dvd_prime hr).mp (Nat.dvd_mul_right 9 _)
      exact (h9.resolve_left (by decide)).symm ▸ hr)
  have hp := h s.length
  rw [he,List.rotate_append_length_eq,List.cons_append,Nat.ofDigits_cons] at hp
  have ht : t ++ s ≠ [] := by
    rw [he] at hm
    intro hem
    have hex := congrArg List.length hem
    simp only [List.length_append,List.length_cons,List.length_nil] at hex hm
    omega
  have ht0 : 0 ∉ t ++ s := by
    rw [he] at h0; simp only [List.mem_append,List.mem_cons] at h0 ⊢; tauto
  have hv : 0 < Nat.ofDigits 9 (t ++ s) := by
    generalize t ++ s = l at *
    cases l with
    | nil => contradiction
    | cons a v =>
      have ha : a ≠ 0 := fun hh => ht0 (hh ▸ List.mem_cons_self)
      rw [Nat.ofDigits_cons]; omega
  have h3 : ¬3 ∣ d := by
    intro h3
    have hdv := Nat.dvd_add h3 (dvd_mul_of_dvd_left (by decide : 3 ∣ 9) (Nat.ofDigits 9 (t ++ s)))
    rcases (Nat.dvd_prime hp).mp hdv with ho|ho <;> omega
  interval_cases d <;> first | exact absurd (by decide) h3 | decide +kernel

private lemma digit_lower (l : List ℕ) (hl : ∀ d ∈ l, d ∈ D) :
    9^l.length ≤ 8 * Nat.ofDigits 9 l + 1 := by
  induction l with
  | nil => simp
  | cons d l ih =>
    have hd := hl _ List.mem_cons_self
    have ht := ih (fun a ha => hl a (List.mem_cons_of_mem _ ha))
    have h1 : 1 ≤ d := by simp [D] at hd; omega
    rw [List.length_cons,Nat.ofDigits_cons,pow_succ]; omega

private lemma rotate_large {m n : ℕ} (hm : IsCircularPrime m)
    (hn : (Nat.digits 9 m).length = n) (h : 3 ≤ n) (i : ℕ) :
    9^n ≤ 8 * Nat.ofDigits 9 ((Nat.digits 9 m).rotate i) + 1 := by
  have hl := digit_lower ((Nat.digits 9 m).rotate i)
    (fun d hd => first_digit hm (by omega) _ (List.mem_rotate.mp hd))
  rwa [List.length_rotate,hn] at hl

private lemma word_path (h9 : 9 < p) (l u : List ℕ) (s : ZMod p)
    (hs : s = (9:ZMod p)^(l ++ u).length - 1) (hs0 : s ≠ 0)
    (hd : ∀ d ∈ l, d ∈ D)
    (ok : ∀ k, (↑(Nat.ofDigits 9 ((l ++ u).rotate k) : ℕ) : ZMod p) ≠ 0) :
    l ∈ paths l.length ((↑(Nat.ofDigits 9 (l ++ u) : ℕ) : ZMod p)/s) := by
  have h0 : (↑(Nat.ofDigits 9 (l ++ u) : ℕ) : ZMod p)/s ≠ 0 :=
    div_ne_zero (by simpa only [List.rotate_zero] using ok 0) hs0
  induction l generalizing u with
  | nil => rw [List.length_nil,paths,if_neg h0]; exact mem_singleton_self _
  | cons d l ih =>
    have hr : ((d::l) ++ u).rotate 1 = l ++ (u ++ [d]) := by
      rw [List.rotate_eq_drop_append_take (by simp)]; simp
    have hs' : s = (9:ZMod p)^(l ++ (u ++ [d])).length - 1 := by
      rw [hs]; simp [Nat.add_assoc]
    have hok (k : ℕ) : (↑(Nat.ofDigits 9 ((l ++ (u ++ [d])).rotate k) : ℕ) : ZMod p) ≠ 0 := by
      rw [← hr,List.rotate_rotate]; exact ok _
    have h1 : (↑(Nat.ofDigits 9 (l ++ (u ++ [d])) : ℕ) : ZMod p)/s ≠ 0 :=
      div_ne_zero (by simpa only [List.rotate_zero] using hok 0) hs0
    have step : ((↑(Nat.ofDigits 9 ((d :: l) ++ u) : ℕ) : ZMod p)/s + d)/9 =
        (↑(Nat.ofDigits 9 (l ++ (u ++ [d])) : ℕ) : ZMod p)/s := by
      rw [← List.append_assoc,List.cons_append,Nat.ofDigits_cons,Nat.ofDigits_append (l1:=l ++ u),
        Nat.ofDigits_singleton]
      have sh : s = (9:ZMod p)^((l++u).length + 1) - 1 := by rw [hs]; simp
      push_cast
      have h9' := nine h9
      field_simp
      rw [sh,pow_succ];ring
    rw [List.length_cons,paths,if_neg h0]
    exact mem_biUnion.mpr ⟨d,hd d List.mem_cons_self,mem_image.mpr ⟨l, by
      rw [step];exact ih _ hs' (fun a ha => hd a (List.mem_cons_of_mem _ ha)) hok h1,rfl⟩⟩


private lemma repunit (n : ℕ) : 8 * Nat.ofDigits 9 (List.replicate n 1) + 1 = 9^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,Nat.ofDigits_cons,pow_succ]
    omega

private lemma primitive {m n : ℕ} (hm : IsCircularPrime m) (hne : ¬HasEqualDigits m)
    (hn : (Nat.digits 9 m).length = n) (h : 3 ≤ n) : m.Coprime (9^n-1) := by
  have hp : m.Prime := by simpa only [List.rotate_zero,Nat.ofDigits_digits] using hm 0
  have hl := rotate_large hm hn h 0
  rw [List.rotate_zero,Nat.ofDigits_digits] at hl
  have hm8 : 8 < m := by
    have : 9^3 ≤ 9^n := Nat.pow_le_pow_right (by decide) h
    omega
  rw [hp.coprime_iff_not_dvd]
  intro hd
  have h8 : 8 ∣ 9^n-1 := Nat.sub_one_dvd_pow_sub_one 9 n
  have hc : m.Coprime 8 := Nat.coprime_of_lt_prime (by decide) hm8 hp
  have hprod := hc.symm.mul_dvd_of_dvd_of_dvd h8 hd
  have h9 : 1 < 9^n := Nat.one_lt_pow (by omega) (by decide)
  have he := Nat.le_of_dvd (by omega : 0 < 9^n-1) hprod
  have eq : Nat.digits 9 m = List.replicate n 1 := by
    apply Nat.ofDigits_inj_of_len_eq (by decide : 1 < 9) (by simpa using hn)
      (fun d hd => Nat.digits_lt_base (by decide) hd)
    · intro d hd
      rw [(List.mem_replicate.mp hd).2]; decide
    rw [Nat.ofDigits_digits]
    have := repunit n
    omega
  apply hne
  intro d hd e he
  rw [eq] at hd he
  exact (List.mem_replicate.mp hd).2.trans (List.mem_replicate.mp he).2.symm

private lemma no_period {l : List ℕ} (hd : ∀ d ∈ l, d ∈ D)
    (hc : (Nat.ofDigits 9 l : ℕ).Coprime (9^l.length-1))
    {i : ℕ} (hi : 0 < i) (hil : i < l.length) : l.rotate i ≠ l := by
  intro he
  let u := l.take i
  let v := l.drop i
  have hl : l = u ++ v := (List.take_append_drop i l).symm
  have hlen : u.length = i := List.length_take_of_le hil.le
  have hr : v ++ u = l := by simpa [u,v,List.rotate_eq_drop_append_take hil.le] using he
  let m := (Nat.ofDigits 9 l : ℕ)
  let x := (Nat.ofDigits 9 u : ℕ)
  let y := (Nat.ofDigits 9 v : ℕ)
  have h1 : m = x + 9^i*y := by unfold m; rw [hl,Nat.ofDigits_append,hlen]
  have h2 : m = y + 9^v.length*x := by unfold m; rw [← hr,Nat.ofDigits_append]
  have hz : (9^i-1)*m = (9^l.length-1)*x := by
    have heq : 9^i*m + x = m + 9^l.length*x := by
      rw [show l.length = i+v.length by rw [hl,List.length_append,hlen],pow_add]
      calc
        _ = 9^i * (y + 9^v.length*x) + x := by rw [← h2]
        _ = (x + 9^i*y) + 9^i * 9^v.length*x := by ring
        _ = _ := by rw [← h1]
    rw [Nat.sub_mul,Nat.sub_mul,one_mul,one_mul]
    omega
  have hv := hc.dvd_of_dvd_mul_left (show m ∣ (9^l.length-1)*x by rw [← hz]; exact Nat.dvd_mul_left _ _)
  have hu := digit_lower u (by intro d hu; apply hd; rw [hl];exact List.mem_append_left _ hu)
  have hv' := digit_lower v (by intro d hv; apply hd; rw [hl];exact List.mem_append_right _ hv)
  have huge : 1 < 9^v.length := Nat.one_lt_pow (by unfold v; simp; omega) (by decide)
  rw [hlen] at hu
  have hs : 1 < 9^i := Nat.one_lt_pow hi.ne' (by decide)
  change 9^i ≤ 8*x+1 at hu
  change 9^v.length ≤ 8*y+1 at hv'
  have hx : 0 < x := by omega
  have hy : 0 < y := by omega
  have hm := Nat.le_of_dvd hx hv
  change m ≤ x at hm
  nlinarith

private def margin (p n : ℕ) := n / (2304*p^2)

theorem thin {n : ℕ} (h9 : 9 < p) (hp : p^7 < n) :
    4^(margin p n) * (pool p n).card < 6^n := by
  let r : ℝ := 1/(36*p^2)
  let c : ℝ := 36 - 1/(p:ℝ)^2
  let N := 2304*p^2
  let t := margin p n
  have hp' : (9:ℝ) < p := by exact_mod_cast h9
  have hpos : (0:ℝ) < p := by linarith
  have hr : 0 < r := by unfold r; positivity
  have hc : 0 < c := by
    unfold c
    rw [sub_pos,div_lt_iff₀ (by positivity)]; nlinarith
  have ht : p ≤ t := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < 2304*p^2)).mpr
    calc
      p*(2304*p^2) = 2304*p^3 := by ring
      _ ≤ p^4*p^3 := Nat.mul_le_mul_right _ ((by decide : 2304 ≤ 10^4).trans (Nat.pow_le_pow_left h9 4))
      _ = p^7 := by ring
      _ ≤ n := hp.le
  have step : (64:ℝ) ≤ (1+r)^N := by
    apply le_trans _ (one_add_mul_le_pow (by linarith : -2 ≤ r) N)
    unfold r N
    push_cast
    field_simp; nlinarith
  have hrn : (64:ℝ)^t ≤ (1+r)^n := by
    refine (pow_le_pow_left₀ (by norm_num) step t).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by linarith) (Nat.mul_div_le n N)
  have hscale : (1+r)*c ≤ 36 := by
    unfold c r
    field_simp; nlinarith
  have hf : (4:ℝ)^t * p < 8^t := by
    have hpt : (p:ℝ) < 2^t := by exact_mod_cast ht.trans_lt Nat.lt_two_pow_self
    rw [show (8:ℝ) = 4*2 by norm_num, mul_pow]
    exact mul_lt_mul_of_pos_left hpt (by positivity)
  have hu := pool_bound h9 n
  suffices ((4:ℝ)^t * (pool p n).card)^2 < ((6:ℝ)^n)^2 by
    have hl := (sq_lt_sq₀ (by positivity) (by positivity)).mp this
    exact_mod_cast hl
  calc
    _ = ((4:ℝ)^t)^2 * ((pool p n).card:ℝ)^2 := by rw [mul_pow]
    _ ≤ ((4:ℝ)^t)^2 * (p^2 * c^n) := mul_le_mul_of_nonneg_left hu (by positivity)
    _ = ((4:ℝ)^t * p)^2 * c^n := by ring
    _ < ((8:ℝ)^t)^2 * c^n := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hf (by positivity) (by decide)) (by positivity)
    _ = (64:ℝ)^t * c^n := by rw [← pow_mul,mul_comm t, pow_mul]; norm_num
    _ ≤ (1+r)^n * c^n := mul_le_mul_of_nonneg_right hrn (by positivity)
    _ ≤ (36:ℝ)^n := by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hscale _
    _ = _ := by rw [← pow_mul,mul_comm n, pow_mul]; norm_num

private def admissible (p n : ℕ) (l : List ℕ) : Prop :=
  l.length = n ∧ (∀ d ∈ l, d ∈ D) ∧ (Nat.ofDigits 9 l : ℕ).Coprime (9^n-1) ∧
  (∀ i : ℕ, 0 < i → i < n → l.rotate i ≠ l) ∧
  ∀ i : ℕ, ¬ p ∣ (Nat.ofDigits 9 (l.rotate i) : ℕ)

private lemma pool_of_good {n : ℕ} (h9 : 9 < p) (he : (9:ZMod p)^n ≠ 1)
    {l : List ℕ} (hl : admissible p n l) : l ∈ pool p n := by
  obtain ⟨hlen,hd,_,_,hok⟩ := hl
  have h0 (i : ℕ) : (↑(Nat.ofDigits 9 (l.rotate i) : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]; exact hok i
  have hx := word_path h9 l [] ((9:ZMod p)^n-1) (by simp [hlen]) (sub_ne_zero.mpr he)
    hd (by simpa only [List.append_nil] using h0)
  rw [hlen] at hx
  exact mem_biUnion.mpr ⟨_,mem_univ _,hx⟩

private def score (n : ℕ) (Q : Finset ℕ) (l : List ℕ) : ℕ :=
  ((range n).filter fun i => ∀ q ∈ Q, ¬ q ∣ (Nat.ofDigits 9 (l.rotate i) : ℕ)).card

private lemma survivors {m n : ℕ} (hm : IsCircularPrime m)
    (hn : (Nat.digits 9 m).length = n) (h : 3 ≤ n) (hl : 8*n^10+1 < 9^n)
    {q : ℕ} (hq : q.Prime) (hle : q ≤ n^10) (i : ℕ) :
    ¬ q ∣ (Nat.ofDigits 9 ((Nat.digits 9 m).rotate i) : ℕ) := by
  intro hd
  have := rotate_large hm hn h i
  have := hq.one_lt
  rcases (Nat.dvd_prime (hm i)).mp hd with hh|hh <;> omega

private lemma full_score {m n : ℕ} (hm : IsCircularPrime m)
    (hn : (Nat.digits 9 m).length = n) (h : 3 ≤ n) (hl : 8*n^10+1 < 9^n)
    (Q : Finset ℕ) (hQ : Q ⊆ (n^10).primesLE) : score n Q (Nat.digits 9 m) = n := by
  unfold score
  rw [filter_true_of_mem,card_range]
  intro i _ q hq
  obtain ⟨hq1,hq2⟩ := Nat.mem_primesLE.mp (hQ hq)
  exact survivors hm hn h hl hq2 hq1 i

private theorem moment_contradiction (n t M A B : ℕ)
    (h : 4^t*M < 6^n) (hA : A ≤ 2^(n+t)*M)
    (hB : B ≤ 2^(n+t)*A) (hC : 4^n*6^n ≤ B) : False := by
  have hh : 4^n*6^n < 4^n*6^n := calc
    _ ≤ 2^(n+t)*(2^(n+t)*M) := hC.trans (hB.trans (Nat.mul_le_mul_left _ hA))
    _ = 4^n*(4^t*M) := by
      rw [← mul_assoc,← mul_pow,← mul_assoc,← pow_add]; norm_num
    _ < _ := Nat.mul_lt_mul_of_pos_left h (by positivity)
  exact lt_irrefl _ hh

private theorem bounded (hA : H1) (hB : H2) :
    ∀ᶠ n : ℕ in atTop, ∀ m, (Nat.digits 9 m).length = n → IsCircularPrime m → HasEqualDigits m := by
  classical
  unfold H1 at hA
  unfold H2 at hB
  filter_upwards [hA,hB,small_modulus 7 (by decide),exponential,eventually_ge_atTop 3]
    with n ha hb hmod hl h m hn hm
  by_contra hne
  obtain ⟨p,hp,h9,hpn,he⟩ := hmod
  let _ : Fact p.Prime := ⟨hp⟩
  let S := (pool p n).filter (admissible p n)
  have hS (l : List ℕ) : l ∈ S ↔ admissible p n l := by
    unfold S
    rw [mem_filter]
    exact and_iff_right_of_imp (pool_of_good h9 he)
  have hthin : 4^(margin p n)*S.card < 6^n :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (card_filter_le _ _)) (thin h9 hpn)
  have hsmall : n ≤ n^10 := Nat.le_pow (by decide)
  have ha' := ha p hp h9 hpn he S hS
  have hb' := hb p hp h9 hpn he S hS
  let l := Nat.digits 9 m
  have hmS : l ∈ S := by
    apply (hS l).mpr
    have hd := first_digit hm (show 3 ≤ (Nat.digits 9 m).length by omega)
    have hc := primitive hm hne hn h
    refine ⟨hn,hd,?_,?_,survivors hm hn h hl hp ?_⟩
    · unfold l; rw [Nat.ofDigits_digits]; exact hc
    · intro i hi hin
      exact no_period hd (by rw [Nat.ofDigits_digits,hn]; exact hc) hi (by omega)
    · exact (Nat.le_self_pow (by decide : 7 ≠ 0) p).trans (hpn.le.trans hsmall)
  let Q := (n^10).primesLE
  let W := fun v : List ℕ => 4^(score n n.primesLE v) * 6^(score n (Q \ n.primesLE) v)
  have hq : n.primesLE ⊆ Q := by
    intro q hq
    obtain ⟨h1,h2⟩ := Nat.mem_primesLE.mp hq
    exact Nat.mem_primesLE.mpr ⟨h1.trans hsmall,h2⟩
  have hw : W l = 4^n * 6^n := by
    unfold W l
    rw [full_score hm hn h hl _ hq,full_score hm hn h hl _ sdiff_subset]
  apply moment_contradiction n (margin p n) S.card _ (∑ v ∈ S, W v) hthin ha' hb'
  rw [← hw]
  exact single_le_sum (f:=W) (fun _ _ => Nat.zero_le _) hmS

private theorem finite_set (ha : H1) (hb : H2) : {m : ℕ | IsCircularPrime m ∧ ¬HasEqualDigits m}.Finite := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (bounded ha hb)
  apply (Set.finite_Iio (9^N : ℕ)).subset
  rintro m ⟨hm,hne⟩
  have hl : (Nat.digits 9 m).length < N := lt_of_not_ge (fun hn => hne (hN _ hn m rfl hm))
  exact (Nat.lt_base_pow_length_digits (by decide : 1 < 9)).trans_le
    (Nat.pow_le_pow_right (by decide) hl.le)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a293662.main := finite_set

end OMA.R_oeis_a293662_R1
