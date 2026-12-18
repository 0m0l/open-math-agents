import OMAReductions.R_oeis_a342100_R1
-- Adapted for R1.H3 from https://github.com/lefttosolve2/open-math-agents/pull/276157
-- Credit: @MMexicann
/-!
# The final record for the density of abundant numbers

The exact prefix scan keeps the number of abundant integers seen, a
maximizer of their density and the number of strict records. It reaches
1810/7254 on the 115th record.

For large N, split by the exact valuations at successive small primes.
In a branch with the extracted part d, the cofactor m has no prime
divisor below p. For sufficiently small weights the sum of the
reciprocals of the distinct primes dividing m must exceed a positive
threshold. Removing one prime decreases this sum by at most 1/p.
Iterate this observation to bound the count by a product of moments.

Each certificate describes a finite tree of such estimates. At every
node the verifier can also use an upper density for rough numbers,
proved by a sieve recurrence on dyadic intervals. All tables and the
trees, including the last tree covering an unbounded interval, are
checked using natural-number arithmetic in the kernel.
-/

namespace OMA.A342100

def Rough (p m : ℕ) : Prop := ∀ q ∈ m.primeFactors, p ≤ q

instance roughDec (p : ℕ) : DecidablePred (Rough p) := by
  intro m
  unfold Rough
  infer_instance

def eligible (p : ℕ) (δ : ℚ) (m : ℕ) : Prop :=
  Rough p m ∧ δ ≤ ∑ q ∈ m.primeFactors, (1:ℚ)/q

instance eligibleDec (p : ℕ) (δ : ℚ) : DecidablePred (eligible p δ) := by
  intro m
  unfold eligible
  infer_instance

/-- Removing one prime factor costs at most its reciprocal. If the
factor occurs more than once, it is still counted after division. -/
theorem eligible_div {p q m : ℕ} {δ : ℚ} (hp : 2 ≤ p)
    (hel : eligible p δ m) (hq : q ∈ m.primeFactors) :
    1 ≤ m / q ∧ eligible p (δ - 1/(p:ℚ)) (m / q) := by
  obtain ⟨pq, hdiv, hm⟩ := Nat.mem_primeFactors.mp hq
  have heq : q * (m / q) = m := Nat.mul_div_cancel' hdiv
  have hn : m / q ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at heq
    exact hm heq.symm
  have he : m.primeFactors.erase q ⊆ (m / q).primeFactors := by
    intro r hr
    obtain ⟨hne,hr⟩ := Finset.mem_erase.mp hr
    obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp hr
    refine Nat.mem_primeFactors.mpr ⟨pr, ?_, hn⟩
    rw [← heq] at hd
    exact (pr.dvd_mul.mp hd).resolve_left (fun h => hne ((Nat.prime_dvd_prime_iff_eq pr pq).mp h))
  have hnon := Nat.primeFactors_mono (show m / q ∣ m from ⟨q,by rw [mul_comm, heq]⟩) hm
  refine ⟨Nat.one_le_iff_ne_zero.mpr hn, fun r hr => hel.1 r (hnon hr), ?_⟩
  have hsum : (∑ r ∈ m.primeFactors.erase q, (1:ℚ)/r) ≤
      ∑ r ∈ (m/q).primeFactors, (1:ℚ)/r :=
    Finset.sum_le_sum_of_subset_of_nonneg he (fun r _ _ => by positivity)
  have hc : (1:ℚ)/q ≤ 1/(p:ℚ) :=
    one_div_le_one_div_of_le (by exact_mod_cast (show 0 < p by omega)) (by exact_mod_cast hel.1 q hq)
  have hh := hel.2
  rw [← Finset.add_sum_erase _ _ hq] at hh
  linarith

private theorem threshold_shift {k p : ℕ} {δ : ℚ}
    (hδ : ∀ j < k + 1, (j:ℚ)/p < δ) :
    ∀ j < k, (j:ℚ)/p < δ - 1/(p:ℚ) := by
  intro j hj
  have h := hδ (j+1) (by omega)
  rw [Nat.cast_add, Nat.cast_one, add_div] at h
  exact lt_sub_iff_add_lt.mpr h

theorem vanish (p m k : ℕ) (δ : ℚ) (hp : 2 ≤ p) (hm : 1 ≤ m)
    (hel : eligible p δ m) (hδ : ∀ j < k, (j:ℚ)/p < δ) : p^k ≤ m := by
  induction k generalizing m δ with
  | zero => simpa using hm
  | succ k ih =>
    have hpos : 0 < δ := by simpa using hδ 0 (by omega)
    have hne : m.primeFactors.Nonempty := by
      by_contra hb
      have hh := hel.2
      rw [Finset.not_nonempty_iff_eq_empty.mp hb, Finset.sum_empty] at hh
      exact (not_le_of_gt hpos) hh
    obtain ⟨q,hq⟩ := hne
    obtain ⟨hmq, he⟩ := eligible_div hp hel hq
    rw [pow_succ]
    exact (Nat.mul_le_mul (ih (m/q) _ hmq he (threshold_shift hδ))
      (hel.1 q hq)).trans (Nat.div_mul_le_self m q)


private def counted (p x : ℕ) (δ : ℚ) : Finset ℕ :=
  (Finset.Icc 1 x).filter (eligible p δ)

private theorem div_inject (p x q : ℕ) (δ : ℚ) (hp : 2 ≤ p) :
    ((counted p x δ).filter (fun m => q ∈ m.primeFactors)).card ≤
      (counted p (x / q) (δ - 1/(p:ℚ))).card := by
  apply Finset.card_le_card_of_injOn (fun m => m/q)
  · intro m hm
    obtain ⟨hc,hq⟩ := Finset.mem_filter.mp hm
    obtain ⟨hx,he⟩ := Finset.mem_filter.mp hc
    obtain ⟨hmq,he'⟩ := eligible_div hp he hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨hmq,Nat.div_le_div_right (Finset.mem_Icc.mp hx).2⟩,he'⟩
  · intro m hm n hn h
    have a := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hm).2).2.1
    have b := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hn).2).2.1
    change m/q = n/q at h
    exact (Nat.mul_div_cancel' a).symm.trans ((congrArg (q * ·) h).trans (Nat.mul_div_cancel' b))

private theorem first_moment (p x : ℕ) (δ : ℚ) (hp : 2 ≤ p) :
    ((counted p x δ).card:ℚ) * δ ≤
      ∑ q ∈ (Finset.Icc p x).filter Nat.Prime,
        ((counted p (x / q) (δ - 1/(p:ℚ))).card:ℚ) * (1/(q:ℚ)) := by
  let S := (Finset.Icc p x).filter Nat.Prime
  let T := counted p x δ
  calc
    (T.card:ℚ) * δ = ∑ _ ∈ T, δ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ m ∈ T, ∑ q ∈ S, if q ∈ m.primeFactors then (1:ℚ) / q else 0 := by
      refine Finset.sum_le_sum ?_
      intro m hm
      obtain ⟨hx,he⟩ := Finset.mem_filter.mp hm
      obtain ⟨hm1,hmx⟩ := Finset.mem_Icc.mp hx
      rw [← Finset.sum_filter]
      refine he.2.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
      intro q hq
      obtain ⟨pq,hqm,_⟩ := Nat.mem_primeFactors.mp hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨he.1 q hq,(Nat.le_of_dvd hm1 hqm).trans hmx⟩,pq⟩,hq⟩
    _ ≤ _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum ?_
      intro q _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast div_inject p x q δ hp) (by positivity)


private theorem moment_core (p x k : ℕ) (δ M r : ℚ) (hp : 2 ≤ p)
    (hM : (∑ q ∈ (Finset.Icc p x).filter Nat.Prime, (1:ℚ)/q^2) ≤ M)
    (hδ : ∀ j < k, (j:ℚ)/p < δ) (hr : 0 ≤ r)
    (hbase : ∀ y : ℕ, ((counted p y (δ - (k:ℚ)/p)).card:ℚ) ≤ y*r) :
    ((counted p x δ).card:ℚ) * ∏ j ∈ Finset.range k, (δ - (j:ℚ)/p) ≤ x*M^k*r := by
  induction k generalizing x δ with
  | zero => simpa using hbase x
  | succ k ih =>
    have hM0 : 0 ≤ M := le_trans
      (Finset.sum_nonneg (fun _ _ => by positivity)) hM
    let W := ∏ j ∈ Finset.range k, (δ - 1/(p:ℚ) - (j:ℚ)/p)
    have hW : 0 ≤ W := Finset.prod_nonneg (fun j hj =>
      (sub_pos.mpr (threshold_shift hδ j (Finset.mem_range.mp hj))).le)
    have hprod : (∏ j ∈ Finset.range (k+1), (δ - (j:ℚ)/p)) = δ * W := by
      rw [Finset.prod_range_succ', mul_comm δ]
      simp only [Nat.cast_zero,zero_div,sub_zero]
      refine congrArg (· * δ) (Finset.prod_congr rfl ?_)
      intro j _
      rw [Nat.cast_add,Nat.cast_one,add_div]
      ring
    let S := (Finset.Icc p x).filter Nat.Prime
    rw [hprod, ← mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_right (first_moment p x δ hp) hW) ?_
    rw [Finset.sum_mul]
    calc
      _ ≤ ∑ q ∈ S, (x:ℚ)*M^k*r * (1/(q:ℚ)^2) := by
        refine Finset.sum_le_sum ?_
        intro q hq
        have hq0 : 0 < (q:ℚ) := by exact_mod_cast (Finset.mem_filter.mp hq).2.pos
        have hm : (∑ t ∈ (Finset.Icc p (x / q)).filter Nat.Prime, (1:ℚ)/t^2) ≤ M := by
          refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)) hM
          intro t ht
          obtain ⟨hb,htp⟩ := Finset.mem_filter.mp ht
          obtain ⟨ht1,ht2⟩ := Finset.mem_Icc.mp hb
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
            ⟨ht1,ht2.trans (Nat.div_le_self x q)⟩,htp⟩
        have hi := ih (x / q) (δ - 1/(p:ℚ)) hm (threshold_shift hδ) (by
          intro y
          rw [show δ - 1/(p:ℚ) - (k:ℚ)/p = δ - ((k+1:ℕ):ℚ)/p by
            rw [Nat.cast_add, Nat.cast_one, add_div]
            ring]
          exact hbase y)
        have hquot : ((x/q:ℕ):ℚ) ≤ (x:ℚ)/q :=
          (le_div_iff₀ hq0).mpr (by exact_mod_cast Nat.div_mul_le_self x q)
        rw [mul_right_comm _ _ W]
        apply le_trans (mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ 1/(q:ℚ)))
        apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hquot (pow_nonneg hM0 k)) hr) (by positivity : 0 ≤ 1/(q:ℚ)))
        exact le_of_eq (by ring)
      _ ≤ _ := by
        rw [← Finset.mul_sum, pow_succ]
        exact (mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ (x:ℚ)*M^k*r)).trans (le_of_eq (by ring))

theorem moment (p x k : ℕ) (δ M : ℚ) (hp : 2 ≤ p)
    (hM : (∑ q ∈ (Finset.Icc p x).filter Nat.Prime, (1:ℚ)/q^2) ≤ M)
    (hδ : ∀ j < k, (j:ℚ)/p < δ) :
    (((Finset.Icc 1 x).filter (eligible p δ)).card:ℚ) *
      ∏ j ∈ Finset.range k, (δ - (j:ℚ)/p) ≤ x*M^k := by
  rw [← mul_one ((x:ℚ)*M^k)]
  refine moment_core p x k δ M 1 hp hM hδ zero_le_one ?_
  intro y
  rw [mul_one]
  have h := Finset.card_filter_le (s := Finset.Icc 1 y) (eligible p (δ - (k:ℚ)/p))
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h
  exact_mod_cast h

theorem moment_rough (p x k : ℕ) (δ M r : ℚ) (hp : 2 ≤ p)
    (hM : (∑ q ∈ (Finset.Icc p x).filter Nat.Prime, (1:ℚ)/q^2) ≤ M)
    (hδ : ∀ j ≤ k, (j:ℚ)/p < δ) (hr : 0 ≤ r)
    (hrough : ∀ y : ℕ, p ≤ y → (((Finset.Icc 1 y).filter (Rough p)).card:ℚ) ≤ y*r) :
    (((Finset.Icc 1 x).filter (eligible p δ)).card:ℚ) *
      ∏ j ∈ Finset.range k, (δ - (j:ℚ)/p) ≤ x*M^k*r := by
  refine moment_core p x k δ M r hp hM (fun j hj => hδ j hj.le) hr ?_
  intro y
  by_cases hy : p ≤ y
  · refine le_trans ?_ (hrough y hy)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro m hm
    obtain ⟨hx,he⟩ := Finset.mem_filter.mp hm
    exact Finset.mem_filter.mpr ⟨hx,he.1⟩
  · have hzero : counted p y (δ - (k:ℚ)/p) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro m hm
      obtain ⟨hx,he⟩ := Finset.mem_filter.mp hm
      obtain ⟨hm1,hmy⟩ := Finset.mem_Icc.mp hx
      have h := vanish p m 1 _ hp hm1 he (by
        intro j hj
        have : j = 0 := by omega
        simpa [this] using sub_pos.mpr (hδ k le_rfl))
      rw [pow_one] at h
      exact hy (h.trans hmy)
    rw [hzero,Finset.card_empty,Nat.cast_zero]
    positivity

end OMA.A342100

namespace OMA.A342100

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

def Count (p a b x : ℕ) : ℕ :=
  ((Finset.Icc 1 x).filter (fun m => Rough p m ∧ b*m ≤ a*(σ 1 m))).card

def PowCount (p a b i x : ℕ) : ℕ :=
  ((Finset.Icc 1 x).filter (fun m => Rough p m ∧ b*p^i*m ≤ a*(σ 1 (p^i*m)))).card

theorem count_eq (p a b x : ℕ) : Count p a b x = PowCount p a b 0 x := by
  simp [Count, PowCount]

theorem count_rec (p a b i x q : ℕ) (hp : p.Prime) (_hq : p < q)
    (hgap : ∀ r : ℕ, p < r → r < q → ¬ r.Prime) :
    PowCount p a b i x ≤ Count q (a*(σ 1 (p^i))) (b*p^i) x + PowCount p a b (i+1) (x/p) := by
  let S := (Finset.Icc 1 x).filter (fun m => Rough p m ∧ b*p^i*m ≤ a*(σ 1 (p^i*m)))
  change S.card ≤ _
  rw [← Finset.card_filter_add_card_filter_not (s := S) (p := fun m => p ∣ m), add_comm]
  apply Nat.add_le_add
  · apply Finset.card_le_card
    intro m hm
    obtain ⟨hs,hn⟩ := Finset.mem_filter.mp hm
    obtain ⟨hx,hr,hσ⟩ := Finset.mem_filter.mp hs
    refine Finset.mem_filter.mpr ⟨hx,?_,?_⟩
    · intro t ht
      obtain ⟨pt,hd,_⟩ := Nat.mem_primeFactors.mp ht
      have hne : p ≠ t := fun h => hn (h.symm ▸ hd)
      exact le_of_not_gt (fun h => hgap t (lt_of_le_of_ne (hr t ht) hne) h pt)
    · rw [isMultiplicative_sigma.map_mul_of_coprime (hp.coprime_pow_of_not_dvd hn).symm,
          ← mul_assoc] at hσ
      exact hσ
  · apply Finset.card_le_card_of_injOn (fun m => m / p)
    · intro m hm
      obtain ⟨hs,hd⟩ := Finset.mem_filter.mp hm
      obtain ⟨hx,hr,hσ⟩ := Finset.mem_filter.mp hs
      obtain ⟨hm1,hmx⟩ := Finset.mem_Icc.mp hx
      have he : p * (m / p) = m := Nat.mul_div_cancel' hd
      have hpos : 1 ≤ m / p := Nat.div_pos (Nat.le_of_dvd hm1 hd) hp.pos
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨hpos,Nat.div_le_div_right hmx⟩, ?_, ?_⟩
      · intro t ht
        exact hr t (Nat.primeFactors_mono (show m/p ∣ m from ⟨p,by rw [mul_comm, he]⟩)
          (by omega) ht)
      · rw [pow_succ, ← mul_assoc b, mul_assoc (b * p^i), he, mul_assoc (p^i), he]
        exact hσ
    · intro m hm n hn h
      have a := (Finset.mem_filter.mp hm).2
      have b := (Finset.mem_filter.mp hn).2
      change m / p = n / p at h
      exact (Nat.mul_div_cancel' a).symm.trans ((congrArg (p * ·) h).trans (Nat.mul_div_cancel' b))

def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => p * geom p i + 1

private theorem geom_eq (p i : ℕ) : geom p i = ∑ j ∈ Finset.range (i+1), p^j := by
  induction i with
  | zero => simp [geom]
  | succ i ih =>
    rw [geom, ih, Finset.sum_range_succ' (fun j => p^j) (i+1), Finset.mul_sum]
    simp only [pow_succ', pow_zero]

theorem sigma_pow (p i : ℕ) (hp : p.Prime) : σ 1 (p^i) = geom p i := by
  rw [geom_eq, sigma_one_apply_prime_pow hp]

private theorem sigma_limit {p m : ℕ} (i : ℕ) (hp : p.Prime) (hm : m ≠ 0) :
    σ 1 (p^i*m) * (p-1) ≤ p^i*p*σ 1 m := by
  obtain ⟨e,n,hn,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm p hp.ne_one
  have he : p^e ≤ σ 1 (p^e) := by
    rw [sigma_pow p e hp, geom_eq]
    exact Finset.single_le_sum (f := fun j => p^j) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_self e))
  rw [← mul_assoc, ← pow_add,
      isMultiplicative_sigma.map_mul_of_coprime (hp.coprime_pow_of_not_dvd hn).symm,
      isMultiplicative_sigma.map_mul_of_coprime (hp.coprime_pow_of_not_dvd hn).symm,
      mul_right_comm, ← mul_assoc, sigma_pow p (i+e) hp, geom_eq,
      geom_sum_mul_of_one_le hp.pos, pow_succ, pow_add, mul_right_comm (p^i)]
  exact Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ he))

theorem count_lim (p a b i x : ℕ) (hp : p.Prime) :
    PowCount p a b i x ≤ Count p (a*p) (b*(p-1)) x := by
  apply Finset.card_le_card
  intro m hm
  obtain ⟨hx,hr,hσ⟩ := Finset.mem_filter.mp hm
  refine Finset.mem_filter.mpr ⟨hx,hr,?_⟩
  have hm0 : m ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hx).1
  apply le_of_mul_le_mul_left _ (pow_pos hp.pos i)
  calc
    p^i*(b*(p-1)*m) = b*p^i*m*(p-1) := by ring
    _ ≤ a*σ 1 (p^i*m)*(p-1) := Nat.mul_le_mul_right _ hσ
    _ = a*(σ 1 (p^i*m)*(p-1)) := by rw [mul_assoc]
    _ ≤ a*(p^i*p*σ 1 m) := Nat.mul_le_mul_left _ (sigma_limit i hp hm0)
    _ = p^i*(a*p*σ 1 m) := by ring

end OMA.A342100

namespace OMA.A342100

open Finset

/-- An integer upper sum. Beyond 256 the factorial gives a single gcd test. -/
private def pCost (n : ℕ) : ℕ :=
  if (if n ≤ 256 then n == Nat.minFac n else Nat.gcd n (Nat.factorial 256) == 1) then
    1000000000000000 / (n*n) + 1
  else 0

private def pScan : ℕ → ℕ → ℕ
  | 0, n => pCost n
  | k+1, n => pScan k n + pScan k (n + 2^k)

set_option maxHeartbeats 6000000 in
private theorem pScan_check : pScan 16 2 ≤ 452246200000000 := by decide +kernel

private theorem pScan_eq (k n : ℕ) :
    pScan k n = ∑ q ∈ Ico n (n + 2^k), pCost q := by
  induction k generalizing n with
  | zero => simp [pScan]
  | succ k ih =>
    rw [pScan, ih, ih, sum_Ico_consecutive pCost (Nat.le_add_right _ _) (Nat.le_add_right _ _)]
    rw [pow_succ]
    congr 2
    omega

private theorem prime_cost {q : ℕ} (h : q.Prime) :
    (1:ℚ) / q^2 ≤ (pCost q : ℚ) / 1000000000000000 := by
  have he : pCost q = 1000000000000000 / (q*q) + 1 := by
    by_cases hq : q ≤ 256
    · simp [pCost, hq, h.minFac_eq]
    · have h' : Nat.gcd q (Nat.factorial 256) = 1 :=
        h.coprime_factorial_of_lt (by omega)
      simp [pCost, hq, h']
  have ht := Nat.div_add_mod 1000000000000000 (q*q)
  have hl := Nat.mod_lt 1000000000000000 (Nat.mul_pos h.pos h.pos)
  have hs : 1000000000000000 ≤ pCost q * q^2 := by
    rw [he, pow_two, add_mul, one_mul, mul_comm (_ / _)]
    omega
  have hp : (0 : ℚ) < q := by exact_mod_cast h.pos
  apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
  rw [one_mul]
  exact_mod_cast hs

private theorem prime_segment :
    (∑ q ∈ (Ico 2 65538).filter Nat.Prime, (1:ℚ)/q^2) ≤ 4522462/10000000 := by
  have H := pScan_check
  rw [pScan_eq] at H
  change (∑ q ∈ Ico 2 65538, pCost q) ≤ 452246200000000 at H
  calc
    _ ≤ ∑ q ∈ (Ico 2 65538).filter Nat.Prime, (pCost q : ℚ)/1000000000000000 :=
      sum_le_sum fun _ h => prime_cost (mem_filter.mp h).2
    _ ≤ ∑ q ∈ Ico 2 65538, (pCost q : ℚ)/1000000000000000 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = ((∑ q ∈ Ico 2 65538, pCost q : ℕ) : ℚ) / 1000000000000000 := by
      simp only [Nat.cast_sum, div_eq_mul_inv, sum_mul]
    _ ≤ (452246200000000:ℚ) / 1000000000000000 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast H
    _ = _ := by norm_num

/-- At most 48 reduced residue classes modulo 210 can occur. -/
private theorem prime_window (a : ℕ) (ha : 210 < a) :
    ((Ico a (a+210)).filter Nat.Prime).card ≤ 48 := by
  have hcard : ((range 210).filter (fun j => j.Coprime 210)).card = 48 := by
    decide +kernel
  rw [← hcard]
  apply card_le_card_of_injOn (fun q => q % 210)
  · intro q hq
    have H := mem_filter.mp hq
    have hl := (mem_Ico.mp H.1).1
    have hc : q.Coprime 210 :=
      H.2.coprime_iff_not_dvd.mpr (fun h => by
        have := Nat.le_of_dvd (by decide : 0 < 210) h
        omega)
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (Nat.mod_lt _ (by decide)), ?_⟩
    change Nat.gcd (q % 210) 210 = 1
    rw [← Nat.gcd_rec]
    exact hc.symm
  · intro m hm n hn he
    have H := mem_Ico.mp (mem_filter.mp hm).1
    have G := mem_Ico.mp (mem_filter.mp hn).1
    change m % 210 = n % 210 at he
    omega

private theorem prime_window_bound (a : ℕ) (ha : 210 < a) :
    (∑ q ∈ (Ico a (a+210)).filter Nat.Prime, (1:ℚ)/q^2) + 48/210/(a:ℚ) ≤
      48/210/((a:ℚ)-210) := by
  have ha' : (210:ℚ) < a := by exact_mod_cast ha
  have hp : (0:ℚ) < a := by linarith
  have hsub : (0:ℚ) < (a:ℚ)-210 := by linarith
  have hi : (∑ q ∈ (Ico a (a+210)).filter Nat.Prime, (1:ℚ)/q^2) ≤ 48 * (1/(a:ℚ)^2) := by
    calc
      _ ≤ ∑ _q ∈ (Ico a (a+210)).filter Nat.Prime, (1:ℚ)/(a:ℚ)^2 := by
        apply sum_le_sum
        intro q hq
        have hle : (a:ℚ) ≤ q := by exact_mod_cast (mem_Ico.mp (mem_filter.mp hq).1).1
        exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hp.le hle 2)
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast prime_window a ha
  refine (add_le_add_left hi _).trans ?_
  field_simp
  nlinarith

private theorem prime_windows (k : ℕ) :
    (∑ q ∈ (Ico 2 (65538+210*k)).filter Nat.Prime, (1:ℚ)/q^2) +
      48/210/(((65538+210*k : ℕ):ℚ)-210) ≤ 45225/100000 := by
  induction k with
  | zero =>
    change (∑ q ∈ (Ico 2 65538).filter Nat.Prime, (1:ℚ)/q^2) +
      48/210/((65538:ℚ)-210) ≤ 45225/100000
    exact (add_le_add_left prime_segment _).trans (by norm_num)
  | succ k ih =>
    let a := 65538+210*k
    rw [Nat.mul_succ, ← add_assoc]
    have hsplit : (∑ q ∈ (Ico 2 (a+210)).filter Nat.Prime, (1:ℚ)/q^2) =
        (∑ q ∈ (Ico 2 a).filter Nat.Prime, (1:ℚ)/q^2) +
        (∑ q ∈ (Ico a (a+210)).filter Nat.Prime, (1:ℚ)/q^2) := by
      simp only [sum_filter]
      exact (sum_Ico_consecutive _ (by unfold a; omega) (by omega)).symm
    rw [hsplit, Nat.cast_add, Nat.cast_ofNat, add_sub_cancel_right, add_assoc]
    exact (add_le_add_right (prime_window_bound a (by unfold a; omega)) _).trans ih

theorem sqsum (x : ℕ) :
    (∑ q ∈ (Icc 2 x).filter Nat.Prime, (1:ℚ)/q^2) ≤ 45225/100000 := by
  have hsub : (Icc 2 x).filter Nat.Prime ⊆ (Ico 2 (65538 + 210*x)).filter Nat.Prime := by
    intro q hq
    simp only [mem_filter, mem_Icc, mem_Ico] at hq ⊢
    exact ⟨⟨hq.1.1, by omega⟩, hq.2⟩
  have hpos : (210:ℚ) < ((65538+210*x : ℕ):ℚ) := by
    exact_mod_cast (show 210 < 65538+210*x by omega)
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
  exact (le_add_of_nonneg_right (by have := sub_pos.mpr hpos; positivity)).trans (prime_windows x)

end OMA.A342100

namespace OMA.A342100

open Finset

/-- At each index p the 10-bit field contains the least prime above p, up to 997. -/
private def primeBits : ℕ := 0x3e5f97e5f97e5f97dff7fdff7fdff7fdff7fd7f5fd7f5fd7f5fd1f47d1f47d1f47cbf2fcbf2fc7f1fc7f1fc7f1fc7f1fc7f1fc7f1fc7f1fb9ee7b9ee7b9ee7b3ecfb3ecfb3ecfadeb7adeb7a9ea7a9ea7a9ea7a9ea7a1e87a1e87a1e87a1e87a1e8797e5f97e5f97e5f97e5f8fe3f8fe3f8be2f8be2f8be2f8be2f8be2f8be2f8be2f8be2f8be2f8be2f77ddf77ddf73dcf71dc771dc76ddb76ddb76ddb76ddb76ddb76ddb76ddb75fd7f5fd7f5bd6f59d6759d6755d5755d5755d5755d5755d5755d5755d5747d1f47d1f47d1f47d1f47d1f3dcf73bcef3bcef37cdf35cd735cd735cd735cd735cd72bcaf29ca729ca729ca729ca729ca729ca71dc771dc771dc771dc771dc7713c4f13c4f13c4f13c4f13c4f13c4f13c4f05c1705c1701c0701c0701c0701c06f9be6f9be6f5bd6f5bd6f5bd6efbbeefbbeefbbeefbbee7b9ee7b9ee3b8ee3b8ee3b8eddb76ddb76ddb76d7b5ed7b5ed7b5ed7b5ecfb3ecfb3ecfb3ecfb3ecfb3ec5b16c5b16c5b16c5b16bdaf6bdaf6bdaf6bdaf6bdaf6b3aceb3aceb3aceb3aceabaaeabaaeabaaea5a96a5a96a1a86a1a86a1a86a1a86a1a86a1a8695a5693a4e93a4e93a4e8da368da368da3687a1e87a1e83a0e81a0681a0681a0681a0681a06779de779de779de779de779de779de6b9ae699a6699a66599665996659965f97e5f97e5f97e599665795e5795e5795e5194651946519464b92e4b92e4b92e4b92e4b92e4190641906419063b8ee398e6398e6398e6338ce338ce338ce2d8b62d8b62d8b62d8b62d8b62388e2388e2388e1d8761d8761d8761d8761d8761d8761d8761d8761d8760b82e098260982609826098260982609825fd7f5fd7f5fd7f5f77ddf77ddf37cdf37cdf37cdf37cdeb7adeb7ade779de779de779de779ddf77ddf77ddf77ddf77ddf77ddf77dd374dd374dcf73dcd735cd735c9725c9725c9725c9725c1705c1705c1705bb6edbb6edb76ddb76ddb76ddb16c5af6bdaf6bdaf6bdaf6bdaf6bda5695a368da368da368da368da368d9966599665996659966591645916458d6358d6358d6358d6358561585615856157f5fd7f5fd7b5ed7b5ed7b5ed755d5755d5755d56f5bd6f5bd6f5bd6f5bd6759d6759d6759d61585615855d5755b56d5b56d5b56d5b56d5b56d5154551545515454b52d4b52d4b52d4b52d4b52d4b52d4b52d3d4f53d4f5394e5374dd374dd334cd334cd334cd334cd334cd334cd334cd25495254952549525495254951b46d19465194651545515455154550f43d0d4350d4350d4350741d0741d0741d014050140501404fb3ecfb3ecfb3ecfb3ecfb3ecf13c4ef3bcef3bcef3bce93a4e93a4e5394e338ce338cdf37cdf37cdf37cdf37cdf37cdf37cd334cd334cd334cd334cd334cd334cc731cc5314c5314c1304bf2fcbf2fcbf2fcbf2fcbf2fcb52d4b32ccb32ccb32ccad2b4ad2b4ad2b4a729ca729ca328ca328ca328c9d2749d2749d2749725c95254952549525495254952548b22c8922489224892248320c8320c7f1fc7f1fc7f1fc7f1fc7f1fc7f1fc7f1fc711c4711c46d1b46b1ac6b1ac6719c6519465194611846118461184611845916459164591645314c5314c4f13c4f13c4f13c491244711c4711c4310c4310c4310c3d0f43b0ec3b0ec3b0ec350d4350d4350d42f0bc2f0bc2b0ac290a4290a42509425094250941f07c1d0741d0741d0741705c1705c1304c11044110440d0340b02c0b02c0701c050140300000

/-- The 49-bit field at p stores an upper bound on the reciprocal-square sum
over primes at least p, scaled by 10^15 and rounded outwards at each step. -/
private def tailBits : ℕ := 0x3ccdd880c8001e66ec4064000f33762032000799bb10190003ccdd880c8001e66ec4064000f51ceb9d08007a8e75ce84003d473ae742001ea39d73a1000f51ceb9d08007a8e75ce84003d473ae742001ea39d73a1000f70a649a38007b85324d1c003dc299268e001ee14c9347000f70a649a38007b85324d1c003e3f7c7f72001f1fbe3fb9000f8fdf1fdc8007c7ef8fee4003e3f7c7f72001f1fbe3fb9000faf7b0b8a0007d7bd85c50003ebdec2e28001f5ef61714000fcf5a0c768007e7ad063b4003f3d6831da001f9eb418ed000fcf5a0c768007e7ad063b4003f3d6831da001f9eb418ed000fcf5a0c768007e7ad063b4003f3d6831da001f9eb418ed000fcf5a0c768007e7ad063b4003fc0aa20be001fe055105f000ff02a882f8007f8154417c003fc0aa20be001fe055105f00101165cccc800808b2e6664004045973332002022cb999900101165cccc800808b2e66640040cc379b8a0020661bcdc50010330de6e280081986f3714004153fee5800020a9ff72c0001054ffb96000082a7fdcb00004153fee5800020a9ff72c0001054ffb96000082a7fdcb000041de1f6a7e0020ef0fb53f00107787da9f80083bc3ed4fc0041de1f6a7e0020ef0fb53f00107787da9f80083bc3ed4fc0041de1f6a7e0020ef0fb53f00109ad16a9b80084d68b54dc00426b45aa6e002135a2d53700109ad16a9b80084d68b54dc00426b45aa6e002135a2d5370010beba554100085f5d2aa080042fae9550400217d74aa820010e2f483378008717a419bc00438bd20cde0021c5e9066f0010e2f483378008717a419bc00438bd20cde0021c5e9066f0010e2f483378008717a419bc00438bd20cde0021c5e9066f0010e2f483378008717a419bc00438bd20cde0021c5e9066f0010e2f483378008717a419bc00438bd20cde0021c5e9066f001108d5a24d8008846ad126c004423568936002211ab449b00112f0ecf808008978767c04004555d1dc4c0022aae8ee260011557477130008aaba3b8980045f0cff6240022f867fb1200117c33fd890008be19fec480045f0cff6240022f867fb1200117c33fd890008be19fec480045f0cff6240022f867fb1200117c33fd890008be19fec480045f0cff6240022f867fb120011a437f6f78008d21bfb7bc004690dfdbde0023486fedef0011cc9b909d8008e64dc84ec0047d4bdec760023ea5ef63b0011f52f7b1d8008fa97bd8ec00487894335600243c4a19ab00121e250cd580090f12866ac00487894335600243c4a19ab00121e250cd580090f12866ac00487894335600243c4a19ab00121e250cd580090f12866ac00487894335600243c4a19ab0012487b79798009243dbcbcc004921ede5e6002490f6f2f30012487b79798009243dbcbcc004921ede5e6002490f6f2f30012487b79798009243dbcbcc0049cf63d4dc0024e7b1ea6e00129f6c338c80094fb619c64004a7db0ce3200253ed867190012cb6c24af800965b61257c004bde8c1ff80025ef460ffc0012f7a307fe00097bd183ff0004bde8c1ff80025ef460ffc0012f7a307fe00097bd183ff0004bde8c1ff80025ef460ffc001324f2c62f800992796317c004d49efc4160026a4f7e20b0013527bf1058009a93df882c004d49efc4160026a4f7e20b0013527bf1058009a93df882c004d49efc4160026a4f7e20b0013527bf1058009a93df882c004e059b21a4002702cd90d200138166c8690009c0b364348004e059b21a4002702cd90d200138166c8690009c0b364348004e059b21a4002702cd90d20013b184cb618009d8c265b0c004ec6132d860027630996c30013b184cb618009d8c265b0c004ec6132d860027630996c30013b184cb618009d8c265b0c004ec6132d860027630996c30013b184cb618009d8c265b0c004f8d9424be0027c6ca125f0013e365092f8009f1b28497c00505729cf2e00282b94e797001415ca73cb800a0ae539e5c00505729cf2e00282b94e797001415ca73cb800a0ae539e5c005125022f800028928117c0001449408be0000a24a045f000051f508ee1c0028fa84770e00147d423b87000a3ea11dc380051f508ee1c0028fa84770e0014b21980f9800a590cc07cc0052c86603e60029643301f30014b21980f9800a590cc07cc0052c86603e60029643301f30014e815a4d8000a740ad26c00053a05693600029d02b49b000151ea7cc4b800a8f53e625c00547a9f312e002a3d4f989700151ea7cc4b800a8f53e625c0055587e60ec002aac3f30760015561f983b000aab0fcc1d80055587e60ec002aac3f307600158e82be36000ac7415f1b000563a0af8d8002b1d057c6c00158e82be36000ac7415f1b000563a0af8d8002b1d057c6c0015c828e7da800ae41473ed4005720a39f6a002b9051cfb50015c828e7da800ae41473ed4005720a39f6a002b9051cfb50015c828e7da800ae41473ed400580dc94100002c06e4a080001603725040000b01b92820000580dc94100002c06e4a080001603725040000b01b92820000590060760a002c80303b05001640181d82800b200c0ec1400590060760a002c80303b05001640181d82800b200c0ec1400590060760a002c80303b0500167e828a68800b3f41453440059fa0a29a2002cfd0514d100167e828a68800b3f41453440059fa0a29a2002cfd0514d10016be657843000b5f32bc218005af995e10c002d7ccaf0860016be657843000b5f32bc218005bfdae50c0002dfed728600016ff6b9430000b7fb5ca180005d04e09912002e82704c89001741382644800ba09c13224005d04e09912002e82704c89001741382644800ba09c13224005d04e09912002e82704c89001741382644800ba09c13224005e15b77fe4002f0adbbff20017ca0dc018000be506e00c0005f28370060002f941b80300017ca0dc018000be506e00c000603fc7cbc800301fe3e5e400180ff1f2f2000c07f8f979000603fc7cbc800301fe3e5e4001857238915800c2b91c48ac00615c8e24560030ae47122b00189f38958c800c4f9c4ac6400639f03db480031cf81eda40018e7c0f6d2000c73e07b69000639f03db480031cf81eda40018e7c0f6d2000c73e07b69000639f03db480031cf81eda40019329a8bbc000c994d45de00064ca6a2ef00032653517780019329a8bbc000c994d45de00064ca6a2ef00032653517780019329a8bbc000c994d45de00064ca6a2ef000326535177800198062440b000cc0312205800673aad211000339d5690880019ceab4844000ce755a4220006877eacb9a00343bf565cd001a1dfab2e6800d0efd59734006877eacb9a00343bf565cd001a6edd7c12000d376ebe0900069bb75f0480034ddbaf824001a6edd7c12000d376ebe090006b057f1fa6003582bf8fd3001b146f5cef800d8a37ae77c006c51bd73be003628deb9df001b146f5cef800d8a37ae77c006da4bda7a60036d25ed3d3001b692f69e9800db497b4f4c006da4bda7a60036d25ed3d3001bbfad4314800ddfd6a18a4006efeb50c5200377f5a8629001bbfad4314800ddfd6a18a4006efeb50c5200377f5a8629001bbfad4314800ddfd6a18a4007064c4f888003832627c44001c19313e22000e0c989f110007064c4f888003832627c44001c749959b7800e3a4cacdbc00734298fd1e0039a14c7e8f001cd0a63f47800e68531fa3c00734298fd1e0039a14c7e8f001d2eac1776800e97560bbb40074bab05dda003a5d582eed001d2eac1776800e97560bbb400763aed286a003b1d769435001d8ebb4a1a800ec75da50d400763aed286a003b1d769435001d8ebb4a1a800ec75da50d400763aed286a003b1d769435001df255d5f2800ef92aeaf940077c95757ca003be4ababe5001df255d5f2800ef92aeaf94007960a46bd8003cb05235ec001e58291af6000f2c148d7b0007960a46bd8003cb05235ec001e58291af6000f2c148d7b0007960a46bd8003cb05235ec001e58291af6000f2c148d7b0007960a46bd8003cb05235ec001e58291af6000f2c148d7b0007960a46bd8003cb05235ec001ec51d8eb3000f628ec7598007ccba243a2003e65d121d1001f32e890e8800f997448744007ccba243a2003e65d121d1001f32e890e8800f997448744007ccba243a2003e65d121d1001f32e890e8800f997448744007e97c1e9b0003f4be0f4d8001fa5f07a6c000fd2f83d360007e97c1e9b0003f4be0f4d800201bbb1d7880100ddd8ebc400806eec75e2004037763af10020936b2178801049b590bc400824dac85e2004126d642f10020936b2178801049b590bc400824dac85e2004126d642f100210f09bba900108784ddd4800843c26eea400421e13775200218cb255158010c6592a8ac008632c9545600431964aa2b00218cb255158010c6592a8ac008632c9545600431964aa2b00220e966e130011074b3709800883a59b84c00441d2cdc2600220e966e130011074b3709800883a59b84c00441d2cdc2600220e966e130011074b3709800883a59b84c00441d2cdc260022973d5edd80114b9eaf6ec008a5cf57b7600452e7abdbb00232243610a00119121b0850008eb9fb752c00475cfdba960023ae7edd4b0011d73f6ea580090f4c6265a00487a63132d00243d31899680121e98c4cb40090f4c6265a00487a63132d00243d31899680121e98c4cb40093441646480049a20b23240024d105919200126882c8c900093441646480049a20b2324002568e1a9948012b470d4ca40095a386a652004ad1c35329002603856e94001301c2b74a000980e15ba50004c070add28002603856e94001301c2b74a0009a89e7b190004d44f3d8c8002742e8f2978013a174794bc009d0ba3ca5e004e85d1e52f002742e8f2978013a174794bc009d0ba3ca5e004e85d1e52f002742e8f2978013a174794bc009fac390c16004fd61c860b002894cf7d9280144a67bec9400a2533df64a0051299efb25002894cf7d9280144a67bec9400a2533df64a0051299efb25002894cf7d9280144a67bec9400a51bdefb9200528def7dc9002946f7bee48014a37bdf72400a51bdefb9200528def7dc9002946f7bee48014a37bdf72400a80137bc6e0054009bde37002a004def1b80150026f78dc00aaf594223a00557aca111d002abd65088e80155eb28447400aaf594223a00557aca111d002abd65088e80155eb28447400ae095e9330005704af4998002b8257a4cc0015c12bd266000ae095e9330005704af4998002c4d8252b0801626c12958400b136094ac200589b04a561002d1cfca57c80168e7e52be400b473f295f2005a39f94af9002d1cfca57c80168e7e52be400b7ccc5f0c4005be662f862002df3317c310016f998be18800b7ccc5f0c4005be662f862002ed07602c98017683b0164c00bb41d80b26005da0ec0593002ed07602c98017683b0164c00bb41d80b26005da0ec0593002fb7b336610017dbd99b30800bedeccd984005f6f666cc2002fb7b336610017dbd99b30800c29b778af400614dbbc57a0030a6dde2bd0018536ef15e800c66e30507600633718283b0032930e6809801949873404c00ca4c39a0260065261cd0130032930e6809801949873404c00ca4c39a0260065261cd0130032930e6809801949873404c00ce65e39b52006732f1cda900339978e6d48019ccbc736a400ce65e39b52006732f1cda90034a97cf1e4801a54be78f2400d2a5f3c792006952f9e3c90034a97cf1e4801a54be78f2400d2a5f3c792006952f9e3c90034a97cf1e4801a54be78f2400d2a5f3c792006952f9e3c90034a97cf1e4801a54be78f2400d7483e835c006ba41f41ae0035d20fa0d7001ae907d06b800dc090ce872006e0486743900383663a969001c1b31d4b4800e0d98ea5a400706cc752d20039729900f4001cb94c807a000e5ca6403d00072e53201e80039729900f4001cb94c807a000e5ca6403d00072e53201e80039729900f4001cb94c807a000e5ca6403d00072e53201e80039729900f4001cb94c807a000eb36fbbb1000759b7ddd88003acdbeeec4001d66df7762000eb36fbbb1000759b7ddd88003acdbeeec4001d66df7762000eb36fbbb1000759b7ddd88003c41dc62cd801e20ee3166c00f6ed2accb0007b76956658003dbb4ab32c001edda55996000fcfececb02007e7f676581003f3fb3b2c0801f9fd9d960400fcfececb02007e7f6765810040d5805ff380206ac02ff9c0109c56e30a40084e2b718520042715b8c29002138adc61480109c56e30a40084e2b718520044203853648022101c29b24011080e14d9200884070a6c90044203853648022101c29b2401178dbdd13a008bc6dee89d0045e36f744e8022f1b7ba27401178dbdd13a008bc6dee89d0047bc7b08588023de3d842c4011ef1ec2162008f78f610b10047bc7b08588023de3d842c4011ef1ec2162008f78f610b10047bc7b08588023de3d842c40126f6637a7a00937b31bd3d004bc7565cda0025e3ab2e6d0012f1d59736800978eacb9b4004bc7565cda0025e3ab2e6d00137b12d5700009bd896ab80004dec4b55c00026f625aae0001409262888400a049314442005266f4d7bd8029337a6bdec01499bd35ef600a4cde9af7b0054be404442002a5f20222100152f901110800a97c8088840054be404442002a5f20222100152f901110800a97c8088840054be404442002a5f20222100152f901110800a97c80888400575ba6771e002badd33b8f0015d6e99dc7800aeb74cee3c00575ba6771e002badd33b8f0015d6e99dc7800aeb74cee3c00575ba6771e002badd33b8f0015d6e99dc7800aeb74cee3c005a4c37140b002d261b8a0580175308d6e2c00ba9846b716005d4c235b8b002ea611adc580181b0e3445200c0d871a22900639d2630390031ce93181c8018e7498c0e400c73a4c607200639d2630390031ce93181c8018e7498c0e400c73a4c607200639d2630390031ce93181c8019cab5a529200ce55ad2949006accf813aa0035667c09d5001ab33e04ea800d599f02754006accf813aa0035667c09d5001bac2f21ed800dd61790f6c006eb0bc87b60037585e43db001bac2f21ed800dd61790f6c0072dd57633700396eabb19b801cb755d8cdc00e5baaec66e00773f09624d003b9f84b126801dcfc25893400ee7e12c49a00773f09624d003b9f84b126801efe06b62e200f7f035b171007bf81ad8b8803dfc0d6c5c401efe06b62e200f7f035b1710081132abce9804089955e74c02194636b6c6010ca31b5b630086518dadb1804328c6d6d8c02194636b6c6010ca31b5b630086518dadb1804328c6d6d8c02194636b6c6010ca31b5b63008c58096fe280462c04b7f14024a2f8a4766012517c523b300928be291d9804945f148ecc024a2f8a4766012517c523b30099548412a6804caa4209534026552104a9a0132a908254d00a08c437ad680504621bd6b40282310deb5a01411886f5ad00a08c437ad680504621bd6b40282310deb5a01411886f5ad00a08c437ad680504621bd6b40282310deb5a01411886f5ad00a08c437ad680504621bd6b402a6a8e3edbc01535471f6de00a9aa38fb6f0054d51c7db7802cdda7f6c780166ed3fb63c00bda1acb8bb805ed0d65c5dc02f686b2e2ee017b4359717700c89ad4543c00644d6a2a1e00350115b718801a808adb8c400d40456dc62006a022b6e31003818f10e1a001c0c78870d000e063c43868007031e21c34003818f10e1a001c0c78870d000e063c43868007031e21c34003bc58d7fc3001de2c6bfe1800ef1635ff0c00778b1aff86003bc58d7fc3001de2c6bfe1800fffc48e368807ffe2471b4403fff1238da201fff891c6d10112a3885c57808951c42e2bc044a8e21715e02254710b8af0112a3885c57808951c42e2bc04a1f00c48b80250f806245c013f93ff892d809fc9ffc496c04fe4ffe24b6027f27ff125b015982f70f8c80acc17b87c6405660bdc3e3202b305ee1f19015982f70f8c80acc17b87c6405e330c1964002f19860cb20019a3d9d575000cd1eceaba800668f6755d4003347b3aaea0019a3d9d575000cd1eceaba80070ebccbb84a03875e65dc2501c3af32ee1280e1d79977094070ebccbb84a03875e65dc2501f8628471fb80fc314238fdc07e18a11c7ee03f0c508e3f702375897e1e3011bac4bf0f1809f2661266f404f93309337a027c998499bd013e4cc24cde80b468bb650b205a345db285902d1a2ed942c8168d176ca1640b468bb650b205a345db2859034ac6b5bd8781a5635adec3c0f54cdea007607aa66f5003b03d5337a801d81ea99bd400ec0f54cdea007607aa66f5003b04b1449266960258a249334b012c512499a5809628924cd2c05f3bf7b462482f9dfbda31241e1a46d13ce20f0d23689e71078691b44f3883c348da279c428ddab3a97c4146ed59d4be20df986fe038f86fcc37f01c7c37e61bf80e3e1bf30dfc071f174159a7391c8ba0acd39c8e4a5c7da31e47252e3ed18f2395bf8ffb3f20066d46a2661000000000000000000000000000

def pn (p : ℕ) : ℕ := (primeBits >>> (10*p)) % 1024

def mb (p : ℕ) : ℕ :=
  if p ≤ 997 then (tailBits >>> (49*p)) % 562949953421312 else 452250000000000

private def tableRow (p : ℕ) : Prop :=
  pn p = (if 2 ≤ p+1 ∧ Nat.minFac (p+1) = p+1 then p+1 else pn (p+1)) ∧
  mb p ≤ mb (p+1) + (if 2 ≤ p ∧ Nat.minFac p = p then 1000000000000000/(p*p) else 0)

private instance tableRowDec (p : ℕ) : Decidable (tableRow p) := by
  unfold tableRow
  infer_instance

private def scanRows : ℕ → ℕ → Bool
  | 0, p => if p < 997 then decide (tableRow p) else true
  | i+1, p => scanRows i p && scanRows i (p+2^i)

set_option maxHeartbeats 2200000 in
private theorem table_checked : scanRows 10 2 = true := by decide +kernel

private theorem scanRows_spec (i n p : ℕ) (hl : n ≤ p) (hu : p < n + 2^i)
    (hp : p < 997) (hs : scanRows i n = true) : tableRow p := by
  induction i generalizing n with
  | zero =>
    have : n = p := by rw [pow_zero] at hu; omega
    simpa [scanRows,this,hp] using hs
  | succ i ih =>
    rw [scanRows, Bool.and_eq_true] at hs
    rw [pow_succ] at hu
    by_cases h : p < n + 2^i
    · exact ih n hl h hs.1
    · exact ih (n+2^i) (by omega) (by omega) hs.2

private theorem table_spec (p : ℕ) (hp : 2 ≤ p) (hp' : p < 997) : tableRow p :=
  scanRows_spec 10 2 p hp (by norm_num; omega) hp' table_checked

private theorem pn_aux (k p : ℕ) (h : p+k = 996) (hp : 2 ≤ p) :
    (pn p).Prime ∧ p < pn p ∧ (∀ r : ℕ, p < r → r < pn p → ¬ r.Prime) := by
  induction k generalizing p with
  | zero =>
    have hp' : p = 996 := by omega
    rw [hp', show pn 996 = 997 by decide +kernel]
    exact ⟨by rw [Nat.prime_def_minFac]; decide +kernel, by decide, fun r hr hr' => by omega⟩
  | succ k ih =>
    have ht := (table_spec p hp (by omega)).1
    simp only [← Nat.prime_def_minFac] at ht
    rw [ht]
    split
    · exact ⟨by assumption, by omega, fun r hr hr' => by omega⟩
    · rename_i hn
      obtain ⟨h1,h2,h3⟩ := ih (p+1) (by omega) (by omega)
      refine ⟨h1, by omega, ?_⟩
      intro r hl hu
      rcases eq_or_lt_of_le (show p+1 ≤ r by omega) with he|hlt
      · exact he ▸ hn
      · exact h3 r hlt hu

theorem pn_spec (p : ℕ) (hp : p.Prime) (hp' : p < 997) :
    (pn p).Prime ∧ p < pn p ∧ (∀ r : ℕ, p < r → r < pn p → ¬ r.Prime) :=
  pn_aux (996-p) p (by omega) hp.two_le


private theorem mb_step (p : ℕ) (hp : 2 ≤ p) (hlim : p < 997) :
    (mb p:ℚ)/1000000000000000 ≤
      (if p.Prime then (1:ℚ)/p^2 else 0) + (mb (p+1):ℚ)/1000000000000000 := by
  have ht := (table_spec p hp hlim).2
  simp only [← Nat.prime_def_minFac] at ht
  by_cases hh : p.Prime
  · rw [if_pos hh] at ht ⊢
    have hc : (mb p:ℚ) ≤ (mb (p+1):ℚ) + ((1000000000000000/(p*p):ℕ):ℚ) := by
      exact_mod_cast ht
    have hp0 : 0 < (p:ℚ) := by exact_mod_cast hh.pos
    have hd : ((1000000000000000/(p*p):ℕ):ℚ) / 1000000000000000 ≤ (1:ℚ)/p^2 := by
      apply (div_le_div_iff₀ (by norm_num) (by positivity)).mpr
      rw [one_mul, pow_two]
      exact_mod_cast Nat.div_mul_le_self 1000000000000000 (p*p)
    linarith only [hc,hd]
  · rw [if_neg hh, add_zero] at ht
    rw [if_neg hh, zero_add]
    exact div_le_div_of_nonneg_right (by exact_mod_cast ht) (by norm_num)

theorem mb_spec (p x : ℕ) (hp : 2 ≤ p) :
    (∑ q ∈ (Icc p x).filter Nat.Prime, (1:ℚ)/q^2) ≤ (mb p:ℚ)/1000000000000000 := by
  induction p, hp using Nat.le_induction with
  | base =>
    rw [show mb 2 = 452250000000000 by decide +kernel]
    exact (sqsum x).trans (by norm_num)
  | succ p hp ih =>
    by_cases hlim : p < 997
    · by_cases hx : p ≤ x
      · have heq : Icc p x = insert p (Icc (p+1) x) := by
          ext q
          simp only [mem_insert, mem_Icc]
          omega
        rw [sum_filter, heq, sum_insert (by simp)] at ih
        rw [sum_filter]
        exact le_of_add_le_add_left (ih.trans (mb_step p hp hlim))
      · rw [Icc_eq_empty_of_lt (by omega : x < p+1), filter_empty, sum_empty]
        positivity
    · rw [mb, if_neg (by omega : ¬ p + 1 ≤ 997)]
      have hs : (Icc (p+1) x).filter Nat.Prime ⊆ (Icc 2 x).filter Nat.Prime := by
        intro q hq
        obtain ⟨hb,hq⟩ := mem_filter.mp hq
        obtain ⟨hl,hu⟩ := mem_Icc.mp hb
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hu⟩,hq⟩
      exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans
        ((sqsum x).trans (by norm_num))

end OMA.A342100

namespace OMA.A342100

def smallFac (n : ℕ) : ℕ :=
  (1580822044995798475846850134235838459226384614150721706168042333813802353943127968426968132352287446209135691043470954536570045549463107354377935228511755336215246168272162083412312867677749658891514430173125493618570418584145640119215884026305410759727593640526813888640 >>> (7*n)) % 128

set_option maxHeartbeats 600000 in
private theorem smallFac_check : ∀ i : Fin 128, smallFac (i.val+1) = Nat.minFac (i.val+1) := by
  decide +kernel

theorem smallFac_spec (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ 128) : smallFac n = n.minFac := by
  have h := smallFac_check ⟨n-1, by omega⟩
  change smallFac (n-1+1) = Nat.minFac (n-1+1) at h
  rwa [Nat.sub_add_cancel hn] at h

end OMA.A342100

namespace OMA.A342100

private theorem rough_succ_iff {p m : ℕ} (hm : 1 ≤ m) (hp : p.Prime) :
    Rough (p+1) m ↔ Rough p m ∧ ¬ p ∣ m := by
  constructor
  · intro h
    exact ⟨fun q hq => Nat.le_of_succ_le (h q hq), fun hd =>
      (Nat.lt_irrefl p) (h p (Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩))⟩
  · rintro ⟨h,hn⟩ q hq
    have hc := h q hq
    have he : p ≠ q := by
      rintro rfl
      exact hn (Nat.mem_primeFactors.mp hq).2.1
    omega

private theorem rough_composite {p : ℕ} (hp : ¬ p.Prime) :
    Rough (p+1) = Rough p := by
  funext m
  apply propext
  constructor
  · exact fun h q hq => Nat.le_of_succ_le (h q hq)
  · intro h q hq
    have hc := h q hq
    have he : p ≠ q := by
      rintro rfl
      exact hp (Nat.mem_primeFactors.mp hq).1
    omega

theorem roughsplit (p x : ℕ) (hp : p.Prime) :
    ((Finset.Icc 1 x).filter (Rough p)).card =
    ((Finset.Icc 1 x).filter (Rough (p+1))).card +
    ((Finset.Icc 1 (x/p)).filter (Rough p)).card := by
  let s := (Finset.Icc 1 x).filter (Rough p)
  have he : s.filter (fun m => ¬ p ∣ m) = (Finset.Icc 1 x).filter (Rough (p+1)) := by
    ext m
    simp only [s, Finset.mem_filter, Finset.mem_Icc]
    by_cases hm : 1 ≤ m
    · rw [rough_succ_iff hm hp, and_assoc]
    · simp [hm]
  have hc : ((Finset.Icc 1 (x/p)).filter (Rough p)).card =
      (s.filter (fun m => p ∣ m)).card := by
    apply Finset.card_bij (fun m _ => m*p)
    · intro m hm
      obtain ⟨hm,hr⟩ := Finset.mem_filter.mp hm
      obtain ⟨hm,hx⟩ := Finset.mem_Icc.mp hm
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨Nat.mul_pos hm hp.pos,(Nat.le_div_iff_mul_le hp.pos).mp hx⟩,?_⟩,dvd_mul_left _ _⟩
      intro q hq
      rw [Nat.primeFactors_mul (by omega) hp.ne_zero, hp.primeFactors] at hq
      rcases Finset.mem_union.mp hq with hq|hq
      · exact hr q hq
      · exact le_of_eq (Finset.mem_singleton.mp hq).symm
    · intro m _ n _ heq
      exact Nat.eq_of_mul_eq_mul_right hp.pos heq
    · intro m hm
      obtain ⟨hm,hd⟩ := Finset.mem_filter.mp hm
      obtain ⟨hm,hr⟩ := Finset.mem_filter.mp hm
      obtain ⟨hm,hx⟩ := Finset.mem_Icc.mp hm
      have h := Nat.div_mul_cancel hd
      have hn : m / p ≠ 0 := by
        intro hz
        rw [hz, zero_mul] at h
        omega
      refine ⟨m/p,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨Nat.one_le_iff_ne_zero.mpr hn,Nat.div_le_div_right hx⟩,?_⟩,h⟩
      exact fun q hq => hr q (Nat.primeFactors_mono ⟨p,h.symm⟩ (by omega) hq)
  rw [← he, hc, add_comm, Finset.card_filter_add_card_filter_not]

end OMA.A342100

namespace OMA.A342100

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

private theorem proper_factor (m d : ℕ) (hd : d ∈ m.divisors) (hne : d ≠ m) :
    ∃ q ∈ m.primeFactors, d*q ∣ m := by
  obtain ⟨hd,hm⟩ := Nat.mem_divisors.mp hd
  obtain ⟨t,ht⟩ := hd
  have ht1 : t ≠ 1 := by
    intro he
    rw [he,mul_one] at ht
    exact hne ht.symm
  obtain ⟨q,hq,hqt⟩ := Nat.exists_prime_and_dvd ht1
  have h : d*q ∣ m := ht.symm ▸ Nat.mul_dvd_mul_left d hqt
  exact ⟨q,Nat.mem_primeFactors.mpr ⟨hq,dvd_trans (dvd_mul_left _ _) h,hm⟩,h⟩

private theorem proper_bound (m q : ℕ) (hq : q ∈ m.primeFactors) :
    (∑ d ∈ m.divisors.filter (fun d => d*q ∣ m), (d:ℚ)) ≤
      ((σ 1 m:ℕ):ℚ) * (1/q) := by
  have hp := (Nat.mem_primeFactors.mp hq).1.pos
  have hp' : (0:ℚ) < q := by exact_mod_cast hp
  rw [← mul_div_assoc, mul_one, le_div_iff₀ hp', Finset.sum_mul, sigma_one_apply,
    Nat.cast_sum]
  let D := m.divisors.filter (fun d => d*q ∣ m)
  have sub : D.image (fun d => d*q) ⊆ m.divisors := by
    intro z hz
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hz
    exact Nat.mem_divisors.mpr
      ⟨(Finset.mem_filter.mp hd).2,(Nat.mem_primeFactors.mp hq).2.2⟩
  have inj : Set.InjOn (fun d : ℕ => d*q) (D : Set ℕ) :=
    fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right hp h
  have le := Finset.sum_le_sum_of_subset_of_nonneg (f := fun z : ℕ => (z : ℚ))
    sub (fun _ _ _ => Nat.cast_nonneg _)
  rw [Finset.sum_image inj] at le
  simpa only [D, Nat.cast_mul] using le


theorem eligible_of_abundant (p m : ℕ) (h : ℚ) (hm : 1 ≤ m) (hr : Rough p m)
    (_hh : 0 ≤ h) (ha : 2*m ≤ h*(σ 1 m : ℕ)) : eligible p (1-h/2) m := by
  refine ⟨hr,?_⟩
  have hn : m ≠ 0 := by omega
  have hs : (0:ℚ) < (σ 1 m:ℕ) := by exact_mod_cast sigma_pos 1 m hn
  have hu : ((σ 1 m:ℕ):ℚ) - m ≤
      ((σ 1 m:ℕ):ℚ) * (∑ q ∈ m.primeFactors, (1:ℚ)/q) := by
    calc
      _ = ∑ d ∈ m.divisors.erase m, (d:ℚ) := by
        rw [sigma_one_apply,Nat.cast_sum,← Finset.add_sum_erase _ _
          (Nat.mem_divisors.mpr ⟨dvd_refl m,hn⟩)]
        ring
      _ ≤ ∑ d ∈ m.divisors.erase m,
          ∑ q ∈ m.primeFactors, if d*q ∣ m then (d:ℚ) else 0 := by
        apply Finset.sum_le_sum
        intro d hd
        obtain ⟨hne,hd⟩ := Finset.mem_erase.mp hd
        obtain ⟨q,hq,hqd⟩ := proper_factor m d hd hne
        have hle := Finset.single_le_sum
          (f:=fun r => if d*r ∣ m then (d:ℚ) else 0)
          (fun r _ => by split <;> positivity) hq
        simpa [hqd] using hle
      _ ≤ _ := by
        rw [Finset.sum_comm,Finset.mul_sum]
        apply Finset.sum_le_sum
        intro q hq
        rw [← Finset.sum_filter]
        exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset_filter _ (Finset.erase_subset _ _))
          (fun _ _ _ => by positivity)) (proper_bound m q hq)
  apply (mul_le_mul_iff_right₀ hs).mp
  linarith

end OMA.A342100

namespace OMA.A342100

/-- The dyadic table has 33 columns and one row per sieve stage. Each
entry is a 30-bit integer giving a rational bound scaled by 10^9. -/
private def dUp : ℕ := 0x6bd108e1af5beac6bdf0ff1afa7b646bf923b1b03fd006c328771b1aa9886cc05571b4a1acc6d8c2fb1b7c6da06e7ca0d1bcae70c700d3651c4f8ce072435de1cf464707935f05204e5b2888832c124acaf9c9e7e82d279fa0b49e7e82d279fa0b49e7e82d279fa0b49e7e82d279fa0b4ee6b28077359403b9aca001b28f2dc6ca943d1b2c32f06cbabe91b320df06cdca901b3eda846d2e0771b5fe0206de51f11b91c19c6ea8b451bcc18606fda4111c2d53b071e63671cbacd7473dfd911e510a3c814787e2224432892c029a27a2c0d09e8b03427a2c0d09e8b03427a2c0d09e8b03427a2c0d09e8b0343b9aca01dcd6500ee6b28006d7f6591b611ed46d8b8a21b653bc46da189a1b6d14106dd0bcc1b7fe48c6e4b8d61bab34e06f0c2f81bdafc1c6fefa451c258a74716bed11ca5824c739adcf1d23ca3879618162055a344889fd5424b39e489e9860927a618249e9860927a618249e9860927a618249e9860927a61824ee6b28077359403b9aca001b9e1fc86e7d2bd1ba0edf06e8c8221ba60e0c6ea94791bb0cebc6eee04d1bcd041c6f907461bfb3d18704a8b71c327210716c8a11c8f1710735ed791d18dfbc75577221e64c1488169934222ca5d892e0b3027aa627c9ea989f27aa627c9ea989f27aa627c9ea989f27aa627c9ea989f3b9aca01dcd6500ee6b28006f7d37b1be05f686f878771be3edb46f9a9451bea81a06fc191b1bfa188870288771c1ff6d470d96471c4d2f5871af5941c938d047317dda1d0c9c387536eb21d8aa10c79d77aa205f827488c6c7424bd15689ebc12027af04809ebc12027af04809ebc12027af04809ebc12027af0480ee6b28077359403b9aca001c2259ec708d4b11c24b58c709a6d21c29200470b277b1c31ee3870eab721c494750717748e1c73733c7226dd01ca730747337a301cfec19c750d8be1d847610770515b1e8baa7081934852236ef709308bc327b3d62c9ecf58b27b3d62c9ecf58b27b3d62c9ecf58b27b3d62c9ecf58b3b9aca01dcd6500ee6b280071a2d431c6995e871ab6561c6c98f471bbb4f1c7213b871db5c51c7ea84c722f57c1c9f09f872cf88d1cc98e5873973851d0b7e2074ead7b1d7d3fec76f91d71dfaff6c7a9b5fa206a8e9c88f265224c7b37c9ee43f427b90fd09ee43f427b90fd09ee43f427b90fd09ee43f427b90fd0ee6b28077359403b9aca001cb1322c72c7f0c1cb3214c72d2ee31cb6e20872e6e821cbdf95c73139f71cd0b54c738a2ea1cf69728742ea1a1d26a878752d2c21d78d98476e50641dfa3d2878db7621ec72eb481c21a422427e289335c8e27be82409efa09027be82409efa09027be82409efa09027be82409efa0903b9aca01dcd6500ee6b280073f5ee71cfe2f8873fcdb51d00abd0740a9781d0536dc7423e591d0f0d84746602e1d29eafc74f48541d51914c75ad1211d8ece8876ea88f1df8d1f478e70601e7649c47bb6b32207700a0892391724d3b0b09f11c4f27c4713c9f11c4f27c4713c9f11c4f27c4713c9f11c4f27c4713cee6b28077359403b9aca001d5198d47548da71d531f807551b761d563a9475622671d5bd32c75843961d6a208075e3f7d1d8b4bf4767c30d1db754bc7766b451e039e7078fd8c91e80466c7af2d881f1ce50881fad7e22508404936c94027cb8edc9f2e3b727cb8edc9f2e3b727cb8edc9f2e3b727cb8edc9f2e3b73b9aca01dcd6500ee6b280076b3acb1dad735076b8f811daf652876c41071db317cc76d7c3d1dba5ba877083cd1dcf432877826031df39be478297e31e2b7038794d7221e8c89c87b358231f09b7387d54b2b20879678896535024e3bfb89f4f32227d3cc889f4f32227d3cc889f4f32227d3cc889f4f32227d3cc88ee6b28077359403b9aca001e0e1f2c783a4b41e0f407878410391e11b220784e4711e1607ec7866c911e20144878ae24d1e3bd86479385931e6341687a0be781ea8c70c7b7cedc1f2005707d710a41f963b9c824596d2263040893b516627dcf0989f73c2627dcf0989f73c2627dcf0989f73c2627dcf0989f73c263b9aca01dcd6500ee6b280079e33811e792df479e6fd11e7a98b079ef6a21e7d8ac879feb0a1e82a5947a1ef9a1e914f907a820e21eb1eb447b157141ee3a0607c1c87e1f3aa4987ded8631fb784987f8c44d209ce80089b9af524f8786c9f9ee5d27e7b9749f9ee5d27e7b9749f9ee5d27e7b9749f9ee5d27e7b974ee6b28077359403b9aca001ee816987ba192f1ee8dc307ba64241eeaa35c7bb0a261eee0a747bc1bbd1ef45b747befece1f0a0c007c6a5e21f2c42107d241d01f6a2cb87e6aa191fdb5804805d81b2038a8e082a4527227a7d3094114d227f327549fcc9d527f327549fcc9d527f327549fcc9d527f327549fcc9d53b9aca01dcd6500ee6b28007d7f52e1f6012987d81c951f6102dc7d879571f633ea07d93ded1f66e3707da6f1f1f6f4d2c7df0a591f8bcb947e6e5201fb6c4047f55a5b2002b01c810d487207f3f48826973e20b6c52c8a204362511ad24a00036628000d98a00036628000d98a00036628000d98a00036628000d98ee6b28077359403b9aca001fe59c807f973c31fe61ee47f9a6141fe757a07fa1ffe1fea0a987faf2d51fee39e47fcb1ef1ffd9480802f8e3201aabc080cf25c2050af9881ecd0120b849fc83d06d1210f012884a572522a5ef4894876c7280fbc64a03ef19280fbc64a03ef19280fbc64a03ef19280fbc64a03ef193b9aca01dcd6500ee6b280081c94e120727c0c81caf5d207321e481cf0442074bb3481d85f12077adf481e7131207d73a0821958b20934698828415820b7ff4c834c5c520fac15c84d0b29216fe158862a38521a477308b511e825332d9ca0822d628208b58a0822d628208b58a0822d628208b58a0822d628208b58ee6b28077359403b9aca002111ffd484487c6211252b8844a8c821132360844fbe021151b34845a11721184ea0846ce1021223d5884b69e0213a3ee8853b5cd2167ec988631aad21c1c23887f56652217cba488c4fda23192bc8952301528358b58a0d62d628358b58a0d62d628358b58a0d62d628358b58a0d62d63b9aca01dcd6500ee6b28008727f3021ca13a48728e9721ca7800872b6c221cb7a2c8731c7421cdab14873cc8f21d1763c875adea21e069c487aedf721fda0e88851ca822355d98899876022a196a88aef31522d4c7508de9b0925645590a141eaf28507abca1c102c287040b0a1c102c287040b0a1c102c287040b0ee6b28077359403b9aca002297e5188a5fd39229810548a60f5e229886a08a63f342299bf248a6b1dd229c14548a7768322a195488aa599c22b36a708b0991b22d6bcc88bceffd231f7bc48d6b5712374cd208e352df23fa1b2c9615ae82870db24a1c36c92947ecb4a51fb2d2947ecb4a51fb2d2947ecb4a51fb2d3b9aca01dcd6500ee6b28008dd50a023754cac8dd57bf23757e9c8dd6c9f237606c08dda54523776db48de21d92379f29c8df219623825f188e2d14523972b648ea3ae423c1d64c8fa13e72423896c90f501a24553e089259a8125a9e454a2525472894951ca87e62e2a1f98b8a87e62e2a1f98b8a87e62e2a1f98b8ee6b28077359403b9aca002471621c91c59e9247172a091c61c52471a97c91c78cd24723cac91cb9362473cc1891d3a7b2476c1b491e9ae424827ea0922c10b2499e4a892b918c24ceec8c94281402523794c94ebc61255c8f2c975b8b828c0bfb8a302fee2af744bcac8624b2b21892cac8624b2b21892cac8624b3b9aca01dcd6500ee6b280096a167c25a85d8896a192625a8725096a229e25a8b3dc96a3d3925a96bd896a87fc25ab079c96b22e425af6ff096d60fd25bd0cc497225d325d9aa6c97d37d72628f5bc990891e2659119499e664026df4e2ca4ab473292ad1ccaf3bc302c543ec4b150fb12c543ec4b150fb12c543ec4ee6b28077359403b9aca002700a43c9c0299c2700aaac9c02cc92700c3089c037cc27010cb09c057262701e1989c0a58c2703ca189c17e3e270a71c09c43b1d2719c1d49c9e42d273d39e89da74ce2782b9309e6453227b87928a066b6129d53da4a754f692ca69cc0b61bd162e6af368b9abcda2e6af368b9abcda3b9aca01dcd6500ee6b2800a319eec28c67cd4a319fbe28c68350a31a30028c69c74a31ae3628c6e890a31cf8728c7bcdca3226a128ca128ca33468d28d240dca3639cd28e33238a3cb0132915ef98a4ba22629444a38a589eab29c14730abd5e532af5794cb5f92312eb9a9f0c21c570308715c0c21c570308715c0ee6b28077359403b9aca002b0a6548ac299702b0a66a4ac29a222b0a6c2cac29ce52b0a8264ac2a7022b0ac95cac2c57b2b0b9fb8ac31efa2b0e506cac476f52b170cb8ac792b42b285158ad008222b586738adb610e2b8a6b70af9a95e2cab5bd8b2ad6f62e55f4c8c01b68132a33814ca8ce0532a33814ca8ce053b9aca01dcd6500ee6b2800b6ec2d02dbb0b68b6ec2ee2dbb0c68b6ec3702dbb1070b6ec5762dbb20a4b6ecd8e2dbb5cccb6ee8502dbc1e8cb6f42792dbec9d0b70a34b2dc8a46cb73c9ce2dda4154b7c8be02e069b78b8888282e7b9688bbdf3bf2ef7cefcbcc82db31bdf418d2fd69b34bf5a6cd2fd69b34bf5a6cee6b28077359403b9aca00318aa164c62a85d318aa194c62a87a318aa280c62a8ed318aa620c62aabd318ab4a0c62b1fc318aee98c62cbac318bbbfcc632f18318ed78cc64c2f93198035cc67f65031ad1318c702f3d31d4f87cc8828513296e3d4ca5b8f53296e3d4ce120133785aaa4df334ba37ccd2e8df334ba3b9aca01dcd6500ee6b2800d9fb92a367ee4acd9fb92e367ee4dcd9fb946367ee598d9fb9a5367ee890d9fbb22367ef470d9fc111367f23ecd9fd8d1367fe1f0da037ce3682d9d8da1b3c1368c2b54da480cb36a4d58cdad1da636e205dcdd1e79937479e64dea5cfc384f56a4eb270ef3cfda508faf78873ebde21cfaf788777359403b9aca003f940ab8fe502ae3f940abcfe502b43f940aecfe502ca3f940b9cfe503223f940e64fe504853f941978fe50a0f3f9445ccfe5203b3f94f71cfe578e33f97bc60fe6db803f9ed808fea67373fb7446cff6a23f402076d50081db5406ffcfd04b77af426521d5107a76e4b4a42892d290a24b4a4289dcd6500ee6b28013de43574f790d5d3de43574f790d653de435c4f790d893de436c4f790e0d3de43b04f7910253de44bc4f7918853de48ed4f793a113de59b04f79c02d3de9cbe4f7bd89d3dfa8f74f843a613e3d9d94fa5c1713f49d624fd275894058a0850aafe25476177f53c4c8e15f5a8bd5bb30f6598b7b2577359403b9aca0077359405dcd650177359405dcd650277359411dcd65087735943ddcd651e773594f1dcd6578773597bddcd66dd7735a2e9dcd6c747735cf9ddcd82ce7736826ddcddc3677394db1dcf41d777447ab5dd4d85a77712ecdddc4bb377ac52d9e088981790b1451eb4969c7e38bad611d1ae48f0d18027bc86abee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00

private def dLow : ℕ := 0x6bb568d1aeb94706ba40e61ae5ca8c6b874e31adc8d106b550dd1acb91b86af903a1aae3fe86a662841a77962c68ec6d219e87974659633018b14584609d6a317d6a8205e66d53171be5485ac8c04160b91cc543d9f6150f67d8543d9f601c0c9b4070326d01c0c9b4070326d01c0c9b4070326d01c0c9b4070326d1b22d8fc6c851381b1ee3dc6c6f6a21b1825d06c4cc951b0c53bc6c0cdbd1af665a86b9b70b1ad4c8b06adafbf1a7dd38068c0ad819b3018863fae931874cf54609073a17e72a145da568416ffa4d859641a51583e28c560f8a31583e28c075601301d5804c075601301d5804c075601301d5804c075601301d5804c6d691e91b58d9d46d5aa751b53d08c6d413061b4b9af86d144131b3c5f3c6cc090b1b211e206c3e1701af3ea146afc0491a75050067f3f2f194ea6586312ed8187408f460dc58817b9461c5d3e43916a8f2a0574f3a615d3ce98574f3a603ab009c07919fb01e467ec07919fb01e467ec07919fb01e467ec07919fb1b991b7c6e5f5561b95d9ac6e4cd321b8fe5546e2df111b854dc86df449b1b717be06d8c25d1b51fb406ce31521b084ccc6b09c3d1a502cb866a20be191e980063379651890f2c0604c8af17a96d845c0b3d0162dab3858b6ace162dab38160203b0220f4ec0883d3b0220f4ec0883d3b0220f4ec0883d3b0220f4ec6f6b4241bd9b0146f5f9ec1bd577606f497631bce3c7c6f21ad11bc0a6506ed6d6c1ba7dc346e5d7421b804f8c6d515431b12c0186a99d6f1a05b6b065ef2ee192b194c63b899e18705674601a84f176002f85a2b7bc168adef05a2b7bc0756013808d48fb023523ec08d48fb023523ec08d48fb023523ec08d48fb1c1e5a9070757411c1bc5c4706624d1c16a4a8704b2871c0d5584701815c1bfbb9046fb9ece1bde8d886f259121ba1d5d46d927041afe67d46992cfa19dac8f066285a1194d23b0633d4eb18659e745efc00c16e9dc285ba770a16e9dc2824ae062023fcda808ff36a023fcda808ff36a023fcda808ff36a023fcda87194b3f1c645030718ba2b1c60dfe87178c4f1c5a9ce4715617e1c4eab40711410d1c38680870a44511c1593206fc99d81bb9b3ec6d6747e1ac76e7868f60e019ecd11466bf79019320e3c63216411821bac05d325ae174c96b85d325ae0b0101d809598910256624409598910256624409598910256624409598911cae187872b56661cac1f4c72a92551ca7d010729200a1c9fc61472657b61c905b0872118e51c75a67c718e5881c44a07c70422861bb71a146cb0ad51aa2405c694637c1a149b1c665b2c6192d15e06219de717b153945ec54e517b15394335a08902625a00098968002625a00098968002625a00098968002625a0073eb25c1cfa262473e45cb1cf773e873d4c251cf2248073b720e1ce7d4a4737dd3d1cd428e073182e31cb5364472693ac1c6b05dc70612da1b951f506c2cd161aba81ec69f63c619ffbf14665827718ef6b9860691e4181a479060691e40eac027409ef21a027bc86809ef21a027bc86809ef21a027bc86809ef21a1d4f4b0c753b0761d4ddda07531bc11d4a6480751e7911d43a4c874f8a761d36761474af9291d1e7528743ad221cf7c6ac7336e6c1c824eb4701e5b71b7dabe46cb3e5e1af006a469c8da81a08816865878c9188cbf1c6232fc7188cbf1c42060b102b594d00ad653402b594d00ad653402b594d00ad653402b594d076abefe1daa8a8476a73c11da895e0769b1801da445fc7682c9f1d9bb2ac7652bd11d8ae5d075f8c1c1d6f588c75706f11d37ab3473d059b1c826e286fe20cc1ba7d0c46dab77c1aed0dec6a0d62d19dcba70641e59a19079668641e59a125703100ba153102e854c40ba153102e854c40ba153102e854c40ba15311e0c86547830a641e0b9330782a3ba1e08fa24781afae1e03920477fc32c1df8b9c077bf0901de3d0147756d031dc5a528769c65c1d6bbfd0740e6d61c79b06070a3f7d1bec0b206db8ec71b0485e469779e81988c39866230e61988c39850b20d8030e80800c3a020030e80800c3a020030e80800c3a020030e808079de1461e773a3479db1581e75f66c79d27ac1e72a77079bf9381e6bdc107998f711e5e294c794c2811e4586b478e00e11e1fd84c77b59931d8f8c5c74168591cb4eef871dff091bfa2c206e41dba1ae9d8a46852d271a14b49c6852d27160203b00d3ed78034fb5e00d3ed78034fb5e00d3ed78034fb5e00d3ed781ee713487b9b5a31ee67d347b9783e1ee4c4e47b8c3551ee0b2807b7484d1ed831b87b4419f1ec6bfa87ae6d171eadc6847a70a591e72de78787e5ef1d95acc47513e961d0807847228de01c2082486de79011aa4bffc6a92fff1aa4bffc5f5e1000367ee480d9fb920367ee480d9fb920367ee480d9fb920367ee487d7c3c31f5edd307d7a6471f5e2e047d7536b1f5bd26c7d677de1f56c3447d4a0311f4c4c807d0baa91f3646f47cab1691f201a5c7c020621eb86dec78ba0bd1dddd088768376d1d230db072e561e1c12ba346cf658b1b3d962c6cf658b19ad044c0e7319b039cc66c0e7319b039cc66c0e7319b039cc66c0e7319b1fe4fe707f934fc1fe49a107f910851fe38f107f893f71fe09af47f77a0a1fda1ef07f527461fcc3b987f024bd1fb582847ead1771f91ea307d510d71ed6a36c7a17c401e48fe2c772cb8a1d6178f072eb6ab1be5b6a46f96da91be5b6a46e0a12707398cd80fe502a03f940a80fe502a03f940a80fe502a03f940a881c75f32071b43081c60d820713b6081c2bba206fa7d881b8ba5206bdf7881a22f42063b614817136e2051a824811c2dc203d3f3480a42721ff5ac487e12ff51f340d687bdc6a51e794a90783e5561d68f714724f4c31c93d30c724f4c31c93d30c2b594d1041c548c1071523041c548c1071523041c548c10715232111a330844619921115e3884449132110b9bc843fa73210ead5c843306e2109e73c841707120ff5b0c83d755420ebb85883899c320d291dc82a70cf2046f7987fd914b1fb952587cee0951ed1cd1c78acbb61d560ad075582b41d560ad075582b40e7319b012570310495c0c412570310495c0c412570310495c0c48726eda21c9a544872615b21c957d8872427a21c86ec8871dbfb21c5e5d4870e1e921c0157886eae1221b2767c86a3a1121a01f0c864f40521756de8848a35220d1dadc82565462017c5147eb83f71f07719878c93641e324d9078c93641e324d90483f807052ed9e814bb67a052ed9e814bb67a052ed9e814bb67a2297b9e88a5ea7a229791d08a5dbb2229737108a5b29e2296073c8a535942292f1408a40af3228bd2fc8a13ca2227bfee889cf1e0226a005889533eb221350e4870a79e218b5920843624720a3d3e47ff4d681f2811987ca04661f2811987ca046615aca68816b4df305ad37cc16b4df305ad37cc16b4df305ad37cc8dd49ed23751cfc8dd42f02374f1948dd327d237481e08dcfd8c23730f948dc6656236f6f788db01b92366983c8d7914b2356a3908d39cd5233ffab88c42c8c22bfffc48a4973722148cd886ab5e82104395c80bc555202f155480bc555202f15546525b3e05f5e10017d784005f5e10017d784005f5e10017d7840247152dc91c532c247141b491c4bd12471146491c396a247091d491bf98c246ed6e091b4e81246ab358919b764245f3aa09160ed92450f3c09117260242aa9888f67dc723bba3e88cfbe1622d5432088ba937215980d48566035215980d485660351ce633641a7daf1069f6bc41a7daf1069f6bc41a7daf1069f6bc496a141a25a84c5896a114c25a8389096a094a25a802f0969f1c025a74d8c9699f1d25a53ee8968d14f25a0502096696d525942c1096368702583842095aeb04252ded60943e68b24a8be0c910d56b239cb7688b1e4d822c793608b1e4d822c79360820be740d3ed78c1fca05507f281541fca05507f281541fca05527009ebc9c0270f270097d89c023f3270082a09c01ac1270042589bffc1826ff58789bf9a3a26fce9209beaccf26f648249bc3d2a26eb2fb89b889cd26cda9389a7cd882680e2ec98cb9b125d53acc94d9e4c24615528918554a24615528918554a241fc03c4f790d50883d3b4220f4ed0883d3b4220f4ed0883d3b4a319e4128c677c0a319d5c28c6711ca319a5d28c65b7ca3190ca28c612e8a316d1628c50ecca31006528c278d0a2fe55628bb53a4a2da03728aec860a279a62287d5ccca17c266282d42fc9f7535527529b8899f5de0267d778099f5de0267d778099f5de01a7daf1c2b594d10ad653442b594d10ad653442b594d12b0a6428ac298eb2b0a62b4ac298312b0a5d24ac2959b2b0a49b0ac28c862b0a034cac268ec2b08f80cac1fd972b0653b0ac0d6452affa2c4abe5bee2aedeb84ab5ce4e2ab8e604aa764d02a646648a7f38772927bdd4a49ef752927bdd4a49ef752927bdd484746b80d3ed78c34fb5e30d3ed78c34fb5e30d3ed78cb6ec2b22dbb0a9cb6ec2922dbb099cb6ec2102dbb0590b6ec00d2dbaf674b6eb8802dbabb10b6e9ac92db9cb80b6e34012db73dc4b6d2ebf2db02658b6a79542d9a81a4b5f0b9c2d6448a4b545d292d17327cb10839d2c420e74b10839d2c420e74b10839d27bc86a83b9aca00ee6b2803b9aca00ee6b2803b9aca0318aa124c62a844318aa0e8c62a827318aa000c62a7b3318a9c68c62a5e6318a8e00c629eb3318a5458c6281e031896dd0c621d783186f788c60f987317f3384c5d68703160675cc5220643135ad90c436ca130876a5cc21da97303c2728bebc2002faf0800b96fc9c1dcd65004f790d513de43544f790d513de4354d9fb921367ee47cd9fb91b367ee44cd9fb904367ee394d9fb8a8367ee0b0d9fb736367ed528d9fb16f367ea6f4d9f9a57367dee30d9f3df5367b9c70d9e15653672e81cd99ba88364f0454d91454d362c2ec4d77e4dc35df9370d6fd7b63497a32cd09dc30342770c0b2d05e017d784005f5e10017d784005f5e1003f940aa4fe502a83f940a98fe502a23f940a70fe5028e3f9409c8fe5023a3f94072cfe500ed3f93fcbcfe4fbb53f93d304fe4e6d93f932c20fe493663f909090fe3459e3f862244fde0e783f6e4ac0fd830283f2f458cfcbd1633f02b848f96c29d3d4ec124ee6b2803b9aca00bebc20027bc86a89ef21aa27bc86a93de43554f790d513de43544f790d493de43504f790d2d3de43414f790cb53de43054f790ad93de42174f7903653de3e5d4f78e5993de2f774f786e613ddf3dc4f76918d3dd05714f6f1e313d94bc44f652f113d45e184f5178613ca65124edc8d3938eca484d22ab0d2a05f2047868c00ee6b2803b9aca00ee6b28077359401dcd650077359401dcd650077359401dcd650077359401dcd650077359401dcd650077359401dcd650077359401dcd650077359401dcd650077359401dcd650077359401dcd650077359401dcd650077359401dcd650077359401dcd650077359401dcd650077359401dcd650077359401dcd650077359403b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00

private def dIdx (p : ℕ) : ℕ := (0x207df7df79e79e79e79e79e79e79e75d75d71c6db6db69a6596596186186186185d75d75d75965965555555555144d34d34924924924514104104103cf3cf3cf38e38e34d30c30c2cb2cb2cb28a2492492492082081c71861861451041040c3082040000 >>> (6*p)) % 64

private def dPrim (i : ℕ) : ℕ := (0x167d53db6313d08f3c1a3093958ed35c402677fbbd600002bf2f5f313b1784cac2b5cf9532aa6cfa27dfc0f200000058971a1a5c1b26e726a401f6937c462b9c3460e00000000c8b33456e751e6dc181b3405d60e36c1f2dee0000000001d75e6cd57f93bb8f7cba04c033ccd527ce600000000000467c2cfc0981c1216b2c9043055a7138320000000000000af2fa8f8a2d02a93ae69c9f8987d5efe000000000000001bc0946e5bb173bc25c4b8131ab10260000000000000000493e3b3316f15babef8dc622959e6000000000000000000d2ad3fdadd5191c088c8b2b9c560000000000000000000289cc55e9fde5ff3c401ad3f92000000000000000000000839acd59846f644d034300ce00000000000000000000001cd849101d06e161897b65e000000000000000000000000680107702ef85b83bd3b2000000000000000000000000018d63744d1e73fe25366000000000000000000000000000683ba8ff3e8b8a015e00000000000000000000000000001c443f2f861d29c3a00000000000000000000000000000088886ffdb34469200000000000000000000000000000002e7ab3bddafc0e00000000000000000000000000000000114b6c8e15f2a00000000000000000000000000000000006bfc675e31a000000000000000000000000000000000002eb25636920000000000000000000000000000000000001819faf2e00000000000000000000000000000000000000d4c208600000000000000000000000000000000000000094016a00000000000000000000000000000000000000007ca2e00000000000000000000000000000000000000000754e0000000000000000000000000000000000000000009060000000000000000000000000000000000000000000d200000000000000000000000000000000000000000001e000000000000000000000000000000000000000000006000000000000000000000000000000000000000000002000000000000000000000000000000000000000000001 >>> (180*i)) % (2^180)

private def dShift (i : ℕ) : ℕ := (0x87777777777777666666655555443321 >>> (4*i)) % 16

private def dRead (A i j : ℕ) : ℕ := (A >>> (30*(33*i+j))) % 1073741824

def ru (p j : ℕ) : ℕ := dRead dUp (dIdx (min p 132)) (min j 32)

end OMA.A342100

namespace OMA.A342100

private def dAll (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && dAll f n

private def dSmall (i : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n+1, x, c =>
    let y := x + 1
    let d := if Nat.gcd (dPrim i) y == 1 then c + 1 else c
    let j := Nat.log2 y
    decide (y * dRead dLow i j ≤ d * 1000000000) &&
      decide (d * 1000000000 ≤ y * dRead dUp i j) &&
      dSmall i n y d

private def dMono (i j : ℕ) : Bool :=
  decide (dRead dLow i j ≤ dRead dLow i (j+1)) &&
  decide (dRead dUp i (j+1) ≤ dRead dUp i j)

private def dLarge (p i k j : ℕ) : Bool :=
  let z := 2^j
  let a := j - dShift i
  decide (2^a * p ≤ z) &&
  decide (dRead dLow k j = 0 ∨ dRead dLow k j * p + dRead dUp i a ≤ dRead dLow i j * p) &&
  decide (dRead dUp i j * (p*z) ≤ dRead dUp k j * (p*z) + dRead dLow i a * (z-p))

private def dStep (p : ℕ) : Bool :=
  let i := dIdx p
  let k := dIdx (p+1)
  if p.Prime then
    (dPrim k == dPrim i * p) &&
    dAll (dMono k) 10 &&
    dAll (fun j => dLarge p i k (j+10)) 23 &&
    dSmall k 1023 0 0
  else i == k

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem dChecked :
    dAll (fun p => dStep (p + 2)) 130 = true := by decide +kernel

end OMA.A342100

namespace OMA.A342100

private def dCount (p x : ℕ) : ℕ := ((Finset.Icc 1 x).filter (Rough p)).card

private def dBounds (p i j x : ℕ) : Prop :=
  x * dRead dLow i j ≤ dCount p x * 1000000000 ∧
  dCount p x * 1000000000 ≤ x * dRead dUp i j

private def dExact (p : ℕ) : Prop :=
  ∀ x : ℕ, 1 ≤ x → (Rough p x ↔ (dPrim (dIdx p)).Coprime x)

private def dValid (p : ℕ) : Prop :=
  ∀ j ≤ 32, ∀ x : ℕ, 2^j ≤ x → dBounds p (dIdx p) j x

private theorem dAll_at {f : ℕ → Bool} {n : ℕ} (h : dAll f n = true)
    (j : ℕ) (hj : j < n) : f j = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [dAll,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|hlt
    · exact h.1
    · exact ih h.2 hlt

private theorem dCheck_at (p : ℕ) (hp : 2 ≤ p) (hp' : p < 132) : dStep p = true := by
  have h := dAll_at dChecked (p-2) (by omega)
  rwa [Nat.sub_add_cancel hp] at h

private theorem dMono_at {i : ℕ} (hm : dAll (dMono i) 10 = true)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ 10) :
    dRead dLow i a ≤ dRead dLow i b ∧ dRead dUp i b ≤ dRead dUp i a := by
  induction b,hab using Nat.le_induction with
  | base => exact ⟨le_rfl,le_rfl⟩
  | succ b _ ih =>
    have h := dAll_at hm b (by omega)
    simp only [dMono,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨hl,hu⟩ := ih (by omega)
    exact ⟨hl.trans h.1,h.2.trans hu⟩

private theorem dShrink {p i a b x : ℕ} (hm : dAll (dMono i) 10 = true)
    (hab : a ≤ b) (hb : b ≤ 10) (h : dBounds p i b x) : dBounds p i a x := by
  obtain ⟨hl,hu⟩ := dMono_at hm hab hb
  exact ⟨(Nat.mul_le_mul_left x hl).trans h.1,h.2.trans (Nat.mul_le_mul_left x hu)⟩

private theorem dCount_add {p : ℕ} (he : dExact p) (x : ℕ) :
    (if Nat.gcd (dPrim (dIdx p)) (x+1) == 1 then dCount p x + 1 else dCount p x) =
    dCount p (x+1) := by
  have hi : Finset.Icc 1 (x+1) = insert (x+1) (Finset.Icc 1 x) := by
    ext y
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have hx : x+1 ∉ (Finset.Icc 1 x).filter (Rough p) := by simp
  have hc := he (x+1) (by omega)
  change Rough p (x+1) ↔ Nat.gcd (dPrim (dIdx p)) (x+1) = 1 at hc
  unfold dCount
  rw [hi, Finset.filter_insert]
  simp only [beq_iff_eq,← hc]
  split <;> simp [Finset.card_insert_of_notMem hx]

private theorem dSmall_at {p : ℕ} (he : dExact p) (n x : ℕ)
    (h : dSmall (dIdx p) n x (dCount p x) = true) :
    ∀ y : ℕ, x < y → y ≤ x+n → dBounds p (dIdx p) y.log2 y := by
  induction n generalizing x with
  | zero => intro y hy hy'; omega
  | succ n ih =>
    rw [dSmall] at h
    simp only [dCount_add he,Bool.and_eq_true,decide_eq_true_eq] at h
    intro y hy hy'
    rcases Nat.eq_or_lt_of_le (show x+1 ≤ y by omega) with rfl|hlt
    · exact h.1
    · exact ih (x+1) h.2 y hlt (by omega)

private theorem dFloor (x p z : ℕ) (hp : 0 < p) (hpz : p ≤ z) (hz : z ≤ x) :
    x * (z-p) ≤ (x/p) * (p*z) := by
  have hy : x ≤ (x/p+1)*p :=
    Nat.le_of_lt ((Nat.div_lt_iff_lt_mul hp).mp (by omega))
  have h1 := Nat.mul_le_mul_right z hy
  have h2 := Nat.mul_le_mul_left p hz
  have h3 := congrArg (x * ·) (Nat.sub_add_cancel hpz)
  nlinarith only [h1,h2,h3]

private theorem dLower (x p L l u a b : ℕ) (hp : 0 < p)
    (h : l = 0 ∨ l * p + u ≤ L * p)
    (h₁ : x * L ≤ (a+b) * 1000000000) (h₂ : b * 1000000000 ≤ x / p * u) :
    x * l ≤ a * 1000000000 := by
  rcases h with rfl|h
  · simp
  apply Nat.le_of_mul_le_mul_right _ hp
  have ha := Nat.mul_le_mul_left x h
  have hb := Nat.mul_le_mul_right p h₁
  have hc := Nat.mul_le_mul_right p h₂
  have hd := Nat.mul_le_mul_right u (Nat.div_mul_le_self x p)
  nlinarith only [ha,hb,hc,hd]

private theorem dUpper (x p z U v w a b : ℕ) (hp : 0 < p) (hpz : p ≤ z) (hz : z ≤ x)
    (h : U * (p*z) ≤ v * (p*z) + w * (z-p))
    (h₁ : (a+b) * 1000000000 ≤ x * U) (h₂ : x/p * w ≤ b * 1000000000) :
    a * 1000000000 ≤ x * v := by
  have haux : x * U ≤ x * v + x/p * w := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hp (hp.trans_le hpz))
    have ha := Nat.mul_le_mul_left x h
    have hb := Nat.mul_le_mul_right w (dFloor x p z hp hpz hz)
    nlinarith only [ha,hb]
  linarith


private theorem dLarge_at (p : ℕ) (hp : p.Prime) (hv : dValid p)
    (hl : dAll (fun j => dLarge p (dIdx p) (dIdx (p+1)) (j+10)) 23 = true)
    (j : ℕ) (hj : 10 ≤ j) (hj' : j ≤ 32) (x : ℕ) (hx : 2^j ≤ x) :
    dBounds (p+1) (dIdx (p+1)) j x := by
  let a := j - dShift (dIdx p)
  have hc := dAll_at hl (j-10) (by omega)
  rw [Nat.sub_add_cancel hj] at hc
  simp only [dLarge, Bool.and_eq_true, decide_eq_true_eq] at hc
  have haz : 2^a * p ≤ 2^j := hc.1.1
  have hpz : p ≤ 2^j := (Nat.le_mul_of_pos_left p (show 0 < 2^a by positivity)).trans haz
  have hax : 2^a ≤ x/p := (Nat.le_div_iff_mul_le hp.pos).mpr (haz.trans hx)
  obtain ⟨hlx,hux⟩ := hv j hj' x hx
  obtain ⟨hla,hua⟩ := hv a ((Nat.sub_le _ _).trans hj') (x/p) hax
  have hs : dCount p x = dCount (p+1) x + dCount p (x/p) := roughsplit p x hp
  rw [hs] at hlx hux
  exact ⟨dLower _ _ _ _ _ _ _ hp.pos hc.1.2 hlx hua,
    dUpper _ _ _ _ _ _ _ _ hp.pos hpz hx hc.2 hux hla⟩

private theorem dPrime_step (p : ℕ) (hp : p.Prime) (h : dStep p = true)
    (he : dExact p) (hv : dValid p) : dExact (p+1) ∧ dValid (p+1) := by
  simp only [dStep,hp,if_true,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨hprim,hm⟩,hl⟩,hs⟩ := h
  have he' : dExact (p+1) := by
    intro x hx
    rw [hprim, Nat.coprime_mul_iff_left, hp.coprime_iff_not_dvd,
      rough_succ_iff hx hp,he x hx]
  refine ⟨he',?_⟩
  intro j hj x hx
  by_cases hj' : 10 ≤ j
  · exact dLarge_at p hp hv hl j hj' hj x hx
  by_cases hx' : 2^10 ≤ x
  · exact dShrink hm (by omega) le_rfl (dLarge_at p hp hv hl 10 le_rfl (by omega) x hx')
  · have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
    have hjx := (Nat.le_log2 hx0.ne').mpr hx
    have hx10 : x.log2 ≤ 10 := ((Nat.log2_lt hx0.ne').mpr (lt_of_not_ge hx')).le
    have hh : dCount (p+1) 0 = 0 := by simp [dCount]
    have hs' : dSmall (dIdx (p+1)) 1023 0 (dCount (p+1) 0) = true := by
      rw [hh]
      exact hs
    exact dShrink hm hjx hx10 (dSmall_at he' 1023 0 hs' x hx0 (by omega))

private theorem dBase : dExact 2 ∧ dValid 2 := by
  constructor
  · intro x _
    have hi : dPrim (dIdx 2) = 1 := by decide
    rw [hi]
    exact iff_of_true (fun q hq => (Nat.mem_primeFactors.mp hq).1.two_le)
      (Nat.coprime_one_left x)
  · have h : dAll (fun j => (dRead dLow (dIdx 2) j == 1000000000) &&
        (dRead dUp (dIdx 2) j == 1000000000)) 33 = true := by decide
    intro j hj x _
    have h' := dAll_at h j (by omega)
    simp only [Bool.and_eq_true,beq_iff_eq] at h'
    have hc : (Finset.Icc 1 x).filter (Rough 2) = Finset.Icc 1 x :=
      Finset.filter_true_of_mem (fun _ _ q hq => (Nat.mem_primeFactors.mp hq).1.two_le)
    simp [dBounds,dCount,hc,Nat.card_Icc,h'.1,h'.2]

private theorem dValid_all (p : ℕ) (hp : 2 ≤ p) (hp' : p ≤ 132) :
    dExact p ∧ dValid p := by
  induction p,hp using Nat.le_induction with
  | base => exact dBase
  | succ p hp ih =>
    obtain ⟨he,hv⟩ := ih (by omega)
    have h := dCheck_at p hp (by omega)
    by_cases hpr : p.Prime
    · exact dPrime_step p hpr h he hv
    · simp only [dStep,hpr,if_false,beq_iff_eq] at h
      constructor
      · intro x hx
        rw [← h,rough_composite hpr]
        exact he x hx
      · intro j hj x hx
        have hc : dCount (p+1) x = dCount p x := by
          have hf : (Finset.Icc 1 x).filter (Rough (p+1)) =
              (Finset.Icc 1 x).filter (Rough p) := by
            ext m
            simp only [Finset.mem_filter,rough_composite hpr]
          exact congrArg Finset.card hf
        unfold dBounds
        rw [hc,← h]
        exact hv j hj x hx

theorem ru_spec (p j x : ℕ) (hx : 2^j ≤ x) :
    (((Finset.Icc 1 x).filter (Rough p)).card:ℚ) * 10^9 ≤ x * (ru p j:ℚ) := by
  have h : dCount p x * 1000000000 ≤ x * ru p j := by
    by_cases hp : p < 2
    · have hidx : dIdx (min p 132) = dIdx 2 := by
        have h : p = 0 ∨ p = 1 := by omega
        rcases h with rfl|rfl <;> decide
      have h₂ : dCount p x ≤ dCount 2 x := by
        apply Finset.card_le_card
        intro m hm
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1,
          fun q hq => (Nat.mem_primeFactors.mp hq).1.two_le⟩
      unfold ru
      rw [hidx]
      exact (Nat.mul_le_mul_right _ h₂).trans
        (dBase.2 (min j 32) (by omega) x
          ((Nat.pow_le_pow_right (by omega) (min_le_left j 32)).trans hx)).2
    · have h₁ : dCount p x ≤ dCount (min p 132) x := by
        apply Finset.card_le_card
        intro m hm
        obtain ⟨hm,hr⟩ := Finset.mem_filter.mp hm
        exact Finset.mem_filter.mpr ⟨hm,fun q hq => (min_le_left p 132).trans (hr q hq)⟩
      exact (Nat.mul_le_mul_right _ h₁).trans
        ((dValid_all (min p 132) (by omega) (by omega)).2 (min j 32) (by omega) x
          ((Nat.pow_le_pow_right (by omega) (min_le_left j 32)).trans hx)).2
  norm_num
  exact_mod_cast h

end OMA.A342100

namespace OMA.A342100

def direct (p L d : ℕ) : ℕ :=
  ru p (Nat.log2 (L/d))*1000/d+1

def smallR (p L d : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | n+1 =>
    let v := smallR p L d n
    if n == 0 || p ≤ smallFac (n+1) then
      (v.1+1, max v.2 ((v.1+1)*1000000000000 / max L (d*(n+1)) + 1))
    else v

def falling (p a b : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => falling p a b k * ((b-a)*p-b*k)

def momentB (p a b H d : ℕ) : ℕ :=
  let k := min 7 (((b-a)*p-1)/b)
  let m := p^(k+1)
  if H ≠ 0 ∧ H < d*m then 0 else
    min (direct p (d*m) d)
      (ru p (Nat.log2 p) * 1000 * (b*p*mb p)^k /
      (1000000000000000^k * falling p a b k * d) + 1)

def leftCode (c : ℕ) : ℕ :=
  if c%8 = 4 then c >>> 6 else
  if c%8 = 5 then (c >>> 3) % 8 else
  if c%8 = 6 then c >>> (11+(c >>> 3)%256) else
  c >>> (23+(c >>> 3)%1048576)

def rightCode (c : ℕ) : ℕ :=
  if c%8 = 5 then c >>> 6 else
  if c%8 = 4 then (c >>> 3) % 8 else
  if c%8 = 6 then (c >>> 11) % (1 <<< ((c >>> 3)%256)) else
  (c >>> 23) % (1 <<< ((c >>> 3)%1048576))

def cost (L H : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,p,_,_,_,d,_ => direct p L d
  | n+1,p,a,b,i,d,c =>
    if c%8 = 0 then direct p L d else
    if c%8 = 1 ∧ H ≠ 0 ∧ H/d ≤ 128 then (smallR p L d (H/d)).2 else
    if c%8 = 2 ∧ i = 0 ∧ a < b then min (direct p L d) (momentB p a b H d) else
    if p < 997 then
       cost L H n (pn p) (a * geom p i) (b*p^i) 0 d (leftCode c) +
       cost L H n p a b (i+1) (d*p) (rightCode c)
    else direct p L d

end OMA.A342100

namespace OMA.A342100

private def roughN (p x : ℕ) : ℕ :=
  ((Finset.Icc 1 x).filter (Rough p)).card

private theorem le_roughN (p a b i x : ℕ) : PowCount p a b i x ≤ roughN p x := by
  apply Finset.card_le_card
  intro m hm
  obtain ⟨hx,hp,-⟩ := Finset.mem_filter.mp hm
  exact Finset.mem_filter.mpr ⟨hx,hp⟩

private theorem round_up (u v : ℕ) (hv : 0 < v) : u ≤ (u / v + 1) * v := by
  have ht := Nat.div_add_mod u v
  have hl := Nat.mod_lt u hv
  rw [add_mul,one_mul,mul_comm (u / v)]
  omega

theorem direct_spec (p a b i L d x : ℕ) (_hp : p.Prime) (hd : 0 < d) :
    PowCount p a b i x * 1000000000000 ≤ direct p L d * max L (d*x) := by
  let y := max (L/d) x
  have hx : x ≤ y := le_max_right _ _
  have hx' : roughN p x ≤ roughN p y := by
    apply Finset.card_le_card
    intro m hm
    obtain ⟨hm,hp⟩ := Finset.mem_filter.mp hm
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl,hu.trans hx⟩,hp⟩
  have hy : d*y ≤ max L (d*x) := by
    unfold y
    rw [mul_max_of_nonneg _ _ (by omega : 0 ≤ d)]
    exact max_le_max (Nat.mul_div_le L d) le_rfl
  by_cases hy0 : y = 0
  · have hx0 : x = 0 := by omega
    simp [hx0,PowCount]
  have hlog : 2^(L/d).log2 ≤ y := by
    by_cases h : L/d = 0
    · rw [h,Nat.log2_zero,pow_zero]
      omega
    exact (Nat.log2_self_le h).trans (le_max_left _ _)
  let r := ru p (L/d).log2
  have hr : roughN p y * 1000000000 ≤ y * r := by
    have H := ru_spec p _ y hlog
    norm_num at H
    exact_mod_cast H
  calc
    _ ≤ roughN p y * 1000000000000 :=
      Nat.mul_le_mul_right _ ((le_roughN p a b i x).trans hx')
    _ = roughN p y * 1000000000 * 1000 := by rw [mul_assoc]; rfl
    _ ≤ y * r * 1000 := Nat.mul_le_mul_right _ hr
    _ = r * 1000 * y := by ac_rfl
    _ ≤ ((r * 1000 / d + 1) * d) * y :=
      Nat.mul_le_mul_right _ (round_up _ _ hd)
    _ = direct p L d * (d*y) := by rw [mul_assoc]; rfl
    _ ≤ _ := Nat.mul_le_mul_left _ hy

private theorem small_test (p n : ℕ) (hn : n+1 ≤ 128) :
    (n == 0 || p ≤ smallFac (n+1)) = true ↔ Rough p (n+1) := by
  simp only [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,
    smallFac_spec (n+1) (by omega) hn]
  constructor
  · rintro (rfl|ha) q hq
    · simp at hq
    obtain ⟨pq,hd,-⟩ := Nat.mem_primeFactors.mp hq
    exact ha.trans (Nat.minFac_le_of_dvd pq.two_le hd)
  · intro h
    by_cases hn0 : n = 0
    · exact Or.inl hn0
    exact Or.inr (h _ (Nat.mem_primeFactors.mpr
      ⟨Nat.minFac_prime (by omega),Nat.minFac_dvd _,by omega⟩))

private theorem roughN_succ (p n : ℕ) :
    roughN p (n+1) = if Rough p (n+1) then roughN p n + 1 else roughN p n := by
  have h : Finset.Icc 1 (n+1) = insert (n+1) (Finset.Icc 1 n) := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have hn : n+1 ∉ (Finset.Icc 1 n).filter (Rough p) := by simp
  unfold roughN
  rw [h,Finset.filter_insert]
  by_cases hr : Rough p (n+1)
  · simp only [if_pos hr,Finset.card_insert_of_notMem hn]
  simp only [if_neg hr]

private theorem smallR_spec (p L d k : ℕ) (hL : 0 < L) (hk : k ≤ 128) :
    (smallR p L d k).1 = roughN p k ∧
    ∀ x ≤ k, roughN p x * 1000000000000 ≤ (smallR p L d k).2 * max L (d*x) := by
  induction k with
  | zero =>
    have he : roughN p 0 = 0 := by
      rw [roughN, Finset.Icc_eq_empty_of_lt (by decide : 0 < 1)]
      simp
    simp [smallR,he]
  | succ k ih =>
    obtain ⟨he,hb⟩ := ih (by omega)
    rw [smallR]
    rw [if_congr (small_test p k hk) rfl rfl,roughN_succ]
    by_cases hr : Rough p (k+1)
    · rw [if_pos hr,if_pos hr,he]
      refine ⟨rfl,?_⟩
      intro x hx
      rcases eq_or_lt_of_le hx with rfl|hl
      · rw [roughN_succ,if_pos hr]
        exact (round_up _ _ (lt_of_lt_of_le hL (le_max_left _ _))).trans
          (Nat.mul_le_mul_right _ (le_max_right _ _))
      exact (hb x (by omega)).trans (Nat.mul_le_mul_right _ (le_max_left _ _))
    · rw [if_neg hr,if_neg hr]
      refine ⟨he,?_⟩
      intro x hx
      rcases eq_or_lt_of_le hx with rfl|hl
      · rw [roughN_succ,if_neg hr]
        exact (hb k le_rfl).trans (Nat.mul_le_mul_left _
          (max_le_max le_rfl (Nat.mul_le_mul_left _ (Nat.le_succ k))))
      exact hb x (by omega)

end OMA.A342100

namespace OMA.A342100

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

private theorem scale_bound {c A B x d L : ℕ} (h : c*1000000000000*B ≤ A*x)
    (hB : 0 < B) (hd : 0 < d) :
    c*1000000000000 ≤ (A/(B*d)+1)*max L (d*x) := by
  apply le_of_mul_le_mul_right _ (Nat.mul_pos hB hd)
  calc
    c*1000000000000*(B*d) = c*1000000000000*B*d := by rw [mul_assoc (c*_)]
    _ ≤ A*x*d := Nat.mul_le_mul_right _ h
    _ = A*(d*x) := by ring
    _ ≤ (A/(B*d)+1)*(B*d)*max L (d*x) := by
      exact Nat.mul_le_mul (by rw [Nat.succ_mul]; exact (Nat.lt_div_mul_add (Nat.mul_pos hB hd)).le)
        (le_max_right _ _)
    _ = _ := by ring

private theorem weight_eligible {p a b m : ℕ} (ha : a < b) (hm : 1 ≤ m)
    (hr : Rough p m) (hw : b*m ≤ a*(σ 1 m)) : eligible p (1-(2*(a:ℚ)/b)/2) m := by
  have hb : (0:ℚ) < b := by exact_mod_cast (show 0 < b by omega)
  apply eligible_of_abundant p m _ hm hr (by positivity)
  have hc : (b:ℚ)*m ≤ a*(σ 1 m:ℕ) := by exact_mod_cast hw
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hb).mpr (by linarith)

private theorem delta_lt {p a b k : ℕ} (hp : p.Prime) (ha : a < b)
    (hk : b*k < (b-a)*p) :
    ∀ j ≤ k, (j:ℚ)/p < 1-(2*(a:ℚ)/b)/2 := by
  intro j hj
  have hc : (b:ℚ)*j < (b-a:ℕ)*p := by
    exact_mod_cast lt_of_le_of_lt (Nat.mul_le_mul_left b hj) hk
  rw [Nat.cast_sub ha.le] at hc
  have hb : (0:ℚ) < b := by exact_mod_cast (show 0 < b by omega)
  have hp0 : (0:ℚ) < p := by exact_mod_cast hp.pos
  field_simp
  linarith

private theorem falling_eq {p a b k : ℕ} (hp : p.Prime) (ha : a < b)
    (hk : b*k < (b-a)*p) :
    0 < falling p a b k ∧
    (falling p a b k:ℚ) = (∏ j ∈ Finset.range k, (1-(2*(a:ℚ)/b)/2 - (j:ℚ)/p)) *
      ((b:ℚ)*p)^k := by
  induction k with
  | zero => simp [falling]
  | succ k ih =>
    have h : b*k < (b-a)*p := lt_of_le_of_lt (Nat.mul_le_mul_left b (Nat.le_succ k)) hk
    obtain ⟨hl,he⟩ := ih h
    rw [falling]
    refine ⟨Nat.mul_pos hl (Nat.sub_pos_of_lt h), ?_⟩
    rw [Nat.cast_mul, he, Nat.cast_sub h.le, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub ha.le,
      Finset.prod_range_succ, pow_succ]
    have hb : (0:ℚ) < b := by exact_mod_cast (show 0 < b by omega)
    have hp0 : (0:ℚ) < p := by exact_mod_cast hp.pos
    have hu : ((b:ℚ)-a)*p - b*k = (1-2*(a:ℚ)/b/2-(k:ℚ)/p) * ((b:ℚ)*p) := by
      field_simp
    rw [hu]
    ring

private theorem moment_ratio (p a b k x : ℕ) (hp : p.Prime) (ha : a < b)
    (hk : b*k < (b-a)*p) :
    Count p a b x * 1000000000000 * (1000000000000000^k * falling p a b k) ≤
      ru p (Nat.log2 p) * 1000 * (b*p*mb p)^k * x := by
  let δ : ℚ := 1 - (2*(a:ℚ)/b)/2
  let R : ℚ := ru p (Nat.log2 p)
  let W := ∏ j ∈ Finset.range k, (δ - (j:ℚ)/p)
  have hc : Count p a b x ≤ ((Finset.Icc 1 x).filter (eligible p δ)).card := by
    apply Finset.card_le_card
    intro m hm
    obtain ⟨hx,hr,hw⟩ := Finset.mem_filter.mp hm
    exact Finset.mem_filter.mpr ⟨hx,weight_eligible ha (Finset.mem_Icc.mp hx).1 hr hw⟩
  have hd := delta_lt hp ha hk
  have hw : 0 ≤ W := Finset.prod_nonneg (fun j hj =>
    (sub_pos.mpr (hd j (Finset.mem_range.mp hj).le)).le)
  have hr : ∀ y : ℕ, p ≤ y → (((Finset.Icc 1 y).filter (Rough p)).card:ℚ) ≤ y*(R/10^9) := by
    intro y hy
    rw [← mul_div_assoc]
    exact (le_div_iff₀ (by norm_num)).mpr
      (ru_spec p (Nat.log2 p) y ((Nat.log2_self_le hp.ne_zero).trans hy))
  have hi := moment_rough p x k δ ((mb p:ℚ)/1000000000000000) (R/10^9) hp.two_le
    (mb_spec p x hp.two_le) hd (by unfold R; positivity) hr
  have hc' : (Count p a b x:ℚ) * W ≤
      (x:ℚ) * ((mb p:ℚ)/1000000000000000)^k * (R/10^9) :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hw).trans hi
  have hf : (falling p a b k:ℚ) = W * ((b:ℚ)*p)^k := (falling_eq hp ha hk).2
  have hres : (Count p a b x:ℚ) * 1000000000000 * (1000000000000000^k * (falling p a b k:ℚ)) ≤
      R * 1000 * ((b:ℚ)*p*mb p)^k * x := by
    rw [hf]
    let Z : ℚ := 1000000000000 * (1000000000000000:ℚ)^k * ((b:ℚ)*p)^k
    calc
      _ = (Count p a b x:ℚ) * W * Z := by unfold Z; ring
      _ ≤ ((x:ℚ) * ((mb p:ℚ)/1000000000000000)^k * (R/10^9)) * Z :=
        mul_le_mul_of_nonneg_right hc' (by unfold Z; positivity)
      _ = _ := by
        unfold Z
        rw [div_pow, mul_pow ((b:ℚ)*p)]
        field_simp
        ring
  unfold R at hres
  exact_mod_cast hres

theorem momentB_spec (p a b L H d x : ℕ) (hp : p.Prime) (ha : a < b) (hd : 0 < d)
    (hx : H ≠ 0 → d*x ≤ H) :
    Count p a b x * 1000000000000 ≤ momentB p a b H d * max L (d*x) := by
  by_cases hc : Count p a b x = 0
  · rw [hc, zero_mul]
    exact Nat.zero_le _
  let k := min 7 (((b-a)*p-1)/b)
  have hk : b*k < (b-a)*p := by
    have hpos := Nat.mul_pos (Nat.sub_pos_of_lt ha) hp.pos
    calc
      _ ≤ b * (((b-a)*p-1)/b) := Nat.mul_le_mul_left b (min_le_right _ _)
      _ ≤ (b-a)*p-1 := Nat.mul_div_le _ _
      _ < _ := by omega
  have hm : p^(k+1) ≤ x := by
    obtain ⟨m,hm⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hc)
    obtain ⟨hw,hr,hσ⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm1,hmx⟩ := Finset.mem_Icc.mp hw
    exact (vanish p m (k+1) _ hp.two_le hm1 (weight_eligible ha hm1 hr hσ)
      (fun j hj => delta_lt hp ha hk j (Nat.le_of_lt_succ hj))).trans hmx
  have hm' := Nat.mul_le_mul_left d hm
  have hno : ¬ (H ≠ 0 ∧ H < d*p^(k+1)) :=
    fun h => (not_lt_of_ge (hm'.trans (hx h.1))) h.2
  unfold momentB
  dsimp only
  rw [if_neg hno, min_mul_of_nonneg _ _ (Nat.zero_le _)]
  apply le_min
  · have h := direct_spec p a b 0 (d*p^(k+1)) d x hp hd
    rw [max_eq_right hm', ← count_eq] at h
    exact h.trans (Nat.mul_le_mul_left _ (le_max_right _ _))
  · have hi := moment_ratio p a b k x hp ha hk
    exact scale_bound hi (Nat.mul_pos (by positivity) (falling_eq hp ha hk).1) hd

end OMA.A342100

namespace OMA.A342100

theorem cost_spec (n L H p a b i d x c : ℕ) (hp : p.Prime) (hd : 0 < d)
    (hL : 0 < L) (hx : H ≠ 0 → d*x ≤ H) :
    PowCount p a b i x * 1000000000000 ≤ cost L H n p a b i d c * max L (d*x) := by
  induction n generalizing p a b i d x c with
  | zero => exact direct_spec p a b i L d x hp hd
  | succ n ih =>
    rw [cost]
    split
    · exact direct_spec p a b i L d x hp hd
    split
    · rename_i h
      have hx' : x ≤ H/d := (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm]; exact hx h.2.1)
      exact (Nat.mul_le_mul_right _ (le_roughN p a b i x)).trans
        ((smallR_spec p L d _ hL h.2.2).2 x hx')
    split
    · rename_i h
      obtain ⟨_,rfl,ha⟩ := h
      rw [min_mul_of_nonneg _ _ (by omega : 0 ≤ max L (d*x))]
      refine le_min (direct_spec p a b 0 L d x hp hd) ?_
      rw [← count_eq]
      exact momentB_spec p a b L H d x hp ha hd hx
    split
    · rename_i hp'
      obtain ⟨hq,hlt,hgap⟩ := pn_spec p hp hp'
      have hs := count_rec p a b i x (pn p) hp hlt hgap
      rw [sigma_pow p i hp, count_eq] at hs
      have hR : d*p*(x/p) ≤ d*x := by
        rw [mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.mul_div_le x p)
      refine (Nat.mul_le_mul_right _ hs).trans ?_
      rw [add_mul,add_mul]
      exact Nat.add_le_add (ih _ _ _ _ _ _ _ hq hd hx)
        ((ih p a b (i+1) (d*p) (x/p) _ hp (Nat.mul_pos hd hp.pos)
          (fun h => hR.trans (hx h))).trans (Nat.mul_le_mul_left _ (max_le_max le_rfl hR)))
    exact direct_spec p a b i L d x hp hd

end OMA.A342100

namespace OMA.A342100

open ArithmeticFunction OMA.S_oeis_a342100
open scoped ArithmeticFunction.sigma

/-- Independently checked subtrees are combined by the same prime split.
This lets the verifier reclaim the computation for each subtree separately. -/
private def Works (L H p a b i d r : ℕ) : Prop :=
  ∀ x, (H ≠ 0 → d*x ≤ H) → PowCount p a b i x * 1000000000000 ≤ r * max L (d*x)

private theorem checked {L H p a b i d r : ℕ} (n c : ℕ)
    (hp : p.Prime) (hd : 0 < d) (hL : 0 < L)
    (hc : cost L H n p a b i d c = r) : Works L H p a b i d r := by
  intro x hx
  rw [← hc]
  exact cost_spec n L H p a b i d x c hp hd hL hx

private theorem combine {L H p a b i d r : ℕ} (s t : ℕ)
    (hp : p.Prime) (hp' : p < 997)
    (hl : Works L H (pn p) (a * geom p i) (b*p^i) 0 d s)
    (hr : Works L H p a b (i+1) (d*p) t)
    (he : s + t = r) : Works L H p a b i d r := by
  intro x hx
  obtain ⟨_,hlt,hgap⟩ := pn_spec p hp hp'
  have hs := count_rec p a b i x (pn p) hp hlt hgap
  rw [sigma_pow p i hp, count_eq] at hs
  have hR : d*p*(x/p) ≤ d*x := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_div_le x p)
  refine (Nat.mul_le_mul_right _ hs).trans ?_
  rw [← he,add_mul,add_mul]
  exact Nat.add_le_add (hl x hx)
    ((hr (x/p) (fun h => hR.trans (hx h))).trans
      (Nat.mul_le_mul_left _ (max_le_max le_rfl hR)))


private theorem from_tree (L H r k : ℕ) (hL : 0 < L) (hl : L ≤ k) (hu : H ≠ 0 → k ≤ H)
    (hw : Works L H 2 1 2 0 1 r)
    (hc : r * 7254 ≤ 1810 * 1000000000000) :
    rho k ≤ 1810/7254 := by
  have count_le : ((Finset.Icc 1 k).filter IsAbundant).card ≤ Count 2 1 2 k := by
    apply Finset.card_le_card
    intro m hm
    obtain ⟨hx,ha⟩ := Finset.mem_filter.mp hm
    refine Finset.mem_filter.mpr ⟨hx, fun q hq => (Nat.mem_primeFactors.mp hq).1.two_le, ?_⟩
    rw [one_mul, sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold IsAbundant at ha
    omega
  have hs := hw k (by simpa using hu)
  rw [← count_eq,one_mul,max_eq_right hl] at hs
  have h : ((Finset.Icc 1 k).filter IsAbundant).card * 7254 ≤ 1810 * k := by
    apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 1000000000000)
    calc
      _ = ((Finset.Icc 1 k).filter IsAbundant).card * 1000000000000 * 7254 := by ac_rfl
      _ ≤ r * k * 7254 :=
        Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ count_le).trans hs)
      _ = r * 7254 * k := by ac_rfl
      _ ≤ 1810 * 1000000000000 * k := Nat.mul_le_mul_right _ hc
      _ = _ := by ac_rfl
  have hk : 0 < (k : ℚ) := by exact_mod_cast hL.trans_le hl
  unfold rho
  exact (div_le_div_iff₀ hk (by norm_num : (0 : ℚ) < 7254)).mpr (by exact_mod_cast h)


private theorem from_cost (L H n c k : ℕ) (hL : 0 < L) (hl : L ≤ k) (hu : H ≠ 0 → k ≤ H)
    (hc : cost L H n 2 1 2 0 1 c * 7254 ≤ 1810 * 1000000000000) :
    rho k ≤ 1810/7254 :=
  from_tree L H _ k hL hl hu (checked n c Nat.prime_two Nat.zero_lt_one hL rfl) hc

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem block0 (k : ℕ) (hl : 200000 ≤ k) (hu : 290000 ≠ 0 → k ≤ 290000) :
    rho k ≤ 1810/7254 :=
  from_cost 200000 290000 106 0x23155555555518aaaaaaaa3155555518aaaaa315555462aa8ae3bcc3a375fe462aaaaaa315555462aaaa8c55515c779872315555462aaa31554571ae462aaa311813877231530c3118138d7230c30c30c30c30c30c462a1f997088c55542088c09c478c3118623150fc53a0f000c0f462aaa3150fcaa11181395420862302714e462a1f9c72315550822302711e30c1118618618844604e1dc93aa723155508618621044604e23c93918aaa8410c3118138bf2315545737ee3c004a7c01177a3155555518aaaaa31554571de462aaa3150fcaa31555088c09c3b918687e462a1f9c723155518aaa2b8d778e462aaa3150fcaa11181395420862302714e462a1f9c72315550822302711e30c461862302714e83c8c30c30c30c30c30c30c30c30c30c30c30c124f23155518aa302711e461862302714e462a6186186186188c09ca78442088c09caa30d0fc6231188c09c3b8c742e0016be006bfd18aaaaa3155518aa3150fc53918aaa8c4604e1dc8c543f2beabc8c555462a6188c09c5f918618618621044604e23cab84462aaa1044604e23c8c343f182231530c462a6188c09c5f95764e00189e8c5555518aaa8c4604e1dc8c55515cbb918aaa8c55181388f230c3118138a7230c30c30c30c311813937088c54c11186188c543f17e55c0026bd18aaa844604e1dc8c543f2a844604e55082188c09c538c4618621118138771eea5c8c55555188410c4604e29c7b918aaa8c462a1f88f211181395462aa8ae43d23bff0010bf003fde00d0bc02dd780846f462aaaaaa315555462aa8ae3bc8c5555518aaa8c543f17e462aaa30c3118138a7230c30c30c31181390723150fd5f918aaa8c54c30c4604e35c8c30c30c30c30c31181394f230d0fc2231531088c09c3b8f70008df42230272aaa30c310820862302717e4fc8c55181395461862302714e462aa8ae7dc00217c00d8fa315555462aaa11181387723150fcaf918aaa841044604e29c8410410c4604e35c8c343f23150fd7b918aaa8411181388f230d0fc8c343f230d0fc623118138775fe462aaa11181387721041118138a7230d0fc6186082230c30c30c462a1f9077ae46186186186082082230c30c30c30c30c30c30c30c30c31082188c09c53aa77ce11186230272a8c54c30c30c31181391f230c30c30c30c30c31088c09c3b9b7082088c555462a8c09c4790821862302717e461a1f918687e10411182188c30c42230270ee3dcbb8004af80123f00677e22315555462aaa3150fc5f9188c09caa30c30c4604e2fc8c543f3be462aaa30c4604e23c8c54c30c30c30c4604e4dc8c30c30430c30c30c30c30c30c30c30c311813a6f030c30c3087231554c462a62302714e4fc0038fd18aaa8c4604e1dc8c30c4604e29c8c30c30c30c31181391f231530c30c30c30c30c31181399723050fc2082230c30c46186188c09c5f957000dff1041118aaaaa31088c09c3b8c7230c30c31186186186230271de67c8c30c30c30c30c30c30c461a1f9af230c30c30c30c30c30c30c30c30c30c30c30c3118287eb3c208208223155518a988c09c539186186188c09c6b9186186186186188c09c9b9186186186186186186186186230273be462a6186186186186186186186186188c09d1f918a9861861861861861861861861861861861861861861861862302771e10410410410410442088c09caa1041041044604e3bc8c343f230d0fc8c343f210410410410430c30c311813997082082082082082082082082088c30c30c30c30c30c30c30c30c30c30410410410410411186186186186186186186186186186186186186186186186186186186186186186186082082082088c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c10410410400249e00743c011bf8030cf00957e01713c040f780d64f k (by decide) hl hu (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem block1 (k : ℕ) (hl : 290000 ≤ k) (hu : 410000 ≠ 0 → k ≤ 410000) :
    rho k ≤ 1810/7254 :=
  from_cost 290000 410000 106 0x8c555555555462aaaaaaa8c555555462aaaaaa315555462aaaa3790736e99d97918aaaaaa8c555555462aaaa8c55515c8c555546f30e8dc8c5555518aaaaa11181395462a1f8f731e462aaa311813877231530c3118138d7230c10c30c30c30c30c420822302714e7fc22315550822302711e42086188c09c5f8c1118621118138771becbc003c7d18aaaaa3155518a87e2fc8c55546230270ee42086186230271ae462a1fa5f21044604e5518687e30431186186188431181388f27eafc8c55546186188410c3118138bf2ae462aaa30c3044604e2fc8c55515cdfbbf00155f00545e8c555555462aaaa8c55515c77918aaaaa3155518a87e2fc8c55546230270ee46186186230271ae462a1fa5f23155518aaa8c543f17e4fc002a3d18aaaaa31555088c09c3b918a87e57c844604e55082188c09c53918687e462a1fa2f21044604e5518687e304461862302714e83c8c30c30c30c30c30c30c30c30c30c30c10c124f23155518aa302711e461862302714e462a618618618618844604e1dccf84462aaa111813877210c3118138a7230d0fc2231188c09c3b8c766e001c7e0083bd18aaaaaa8c555422a844604e1dc6f918aaa8c4604e1dc8c543f2beb9c8c555462a618844604e1dc879186186186210430c4604e2fcc384462aaa1044604e23c8410c3118138bf230d0fc2188c54c3118a9862302717e55c00207c007bfa315555462aaa311813877231554572ee462aaa3154604e23c8c30c4604e29c8c30c30c30c30c4604e4dc2211530c4618621118138771ee63c00287d18aaaaa31555188c09c3b918a87e57c844604e55082188c09c53918687e31186188410c4604e29c93b2f231555546230c3118138a71ee462aaa31088c09c3b8c7231555188c09c3b918aaa2b9775ce00127e00523c01217803c3f00da1e0279bd18aaaaaa8c5555518aaaa8de41c8c5555518aaa8c543f17e462aaa30c3118138a7230c30c30c311813907231554575ae462aaa31530c3118138d7230c30c30c30c30c4604e53c8c30c30c30c30c30c30c30c30c311813a0f088c54c462a62302714e49c00337d18aaa8c4604e1dcaa30c311861862302717e4fc8c55181395461862302714e462aa8ae7dc0024bc0100fa315555462aaa31181387723150fcaf918aaa8c30c4604e29c8c30c30c4604e35c8c343f23150fd7b918aaa8c31181388f231510c30c30c4604e47c8410430c30c30c4604e4dc8c343f088c4604e1dc0026bd088c09caa1041044604e2fc8c343f230d0fc8c343f186082088c30c30c31088c09c3b93f00091f462aaa111813877186186182082082088c30c30c30c30c30c30c30c30c30c461a1fa3f0008cf11186230272a8c54c30c30c3118a87e4dc8c30c30c30c30c30c42188c09c479cf082088c555462a8c09c4791861862302717e462a2186186186186188c09cbf918687e30411088c09ca986188c30c420862302714e49d1380069f80167f007e7e22315555462aaa3150fc5f9188c09caa30c30c4604e2fc8c55515cfb918aaa8c31181388f231530c30c30c311813937230c30c30c30c30430c30c30c30c30c30c462a1fa87088c555420822302714e3118a988c09c53a0f000edf462aaa311813877230c3118138a7230c30430c30c4604e47c8c54c30c30c30c30c30c4604e65c8c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c4604e00125e2082231554c30c111861862302717e67c005e7c4104462aaaa8411181395462a1f90f211181395420822302714e31188c09c3ba17231554c30c30c46186186188c09c779e7230c30c30c30c30c30c11186186186186186186186186230273bed3c8c30c30c30c30c30c30c30c30c30c30c30c104061862302714ecdc208208223155518a988c09c539186186188c09c6b9186186186186188c09c9b9186186186186186186186186230273be462a6186186186186186186186186188c09d1f918a9861861861861861861861861861861861861861861861862302771e104104104104104462aaa11181387721044604e23c841044604e29c841041118138bf2104104104111813907210410410410430c4604e53c8410410410410c30c30c4604e65c8410410410430c30c30c30c4604e71c8410410410410410c30c30c30c30c4604e89c8410410410410410430c30c30c30c30c4604e95c8410410410410410430c30c30c30c30c30c311813a9f082082082082082082082082088c30c30c30c30c30c30c30c30410410410410410410411186186186186186186186186186186186186186186186186186186186186186186182082082082088c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30430c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30410410400249e00743c011bf804a0f00c7fe01fcfc057a781145f k (by decide) hl hu (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem block2 (k : ℕ) (hl : 410000 ≤ k) (hu : 610000 ≠ 0 → k ≤ 610000) :
    rho k ≤ 1810/7254 :=
  from_cost 410000 610000 106 0x8c555555555462aaaaaa31555554872a8c5555555518aaaaaa8c5555518aaaa8de41cdba7f7ee462aaaaaaa8c555555462aaaa8c55515c77918aaaaa315545723155551bcc3b4f231555555088c09caaa8c4604e5518a87e3dce3918aaa8c4604e1dc8c54c30c42230270ee49c8c30c30c30c30c30c3118687e65c221044604e5518687e461a1f8431186210c4604e23c7bac7000e1f462aaaa8c555462a1f8bf231555188c09c3b9186182188c09c6b918a87e97c844604e550822302711e461a1f918687e30411186186188c143f1deddc8c5555518618223050fc6b918aaa8c30c3118138bf23155518a87e2fd13bbf0016cf00567e8c555555462aaaa8c55515c77918aaaaa3155518a87e2fc8c55546230270ee46186186230271ae462a1fa5f2315555462aaa3150fc5f957000abf462aaaa8c555462a62302714e462a1f98f231555082188c09c53918687e461a1f918a87e97c844604e55082088c09c53918687e461a1f8c11186188c09c53b2f230c30c30c30c30c30c30c30c30c30c10410493c8c555462a8c09c479186188c543f17e462a2186186186188410c4604e29ce784462aaa311813877210430c3118138d723050fc6231188c09c3b8c76ce001e5e00937d18aaaaaa8c5555518aaa8410c15c8c4604e1dcbb918aaa8c4604e1dc8c55515cbbbaf23155518a98621043118138a727e46186186188c343f20e1118aaa8c31181388f230c30c4604e2fc8c343f1822115304462a618844604e1dc879a70008bf001efe8c5555518aaa8c4604e1dc844604e5518a87e3dd0b918aaa8c55181388f230c3118138a7230c30c30430c3118a87e53c2231554c10c46186210c4604e23c879d7000adf462aaaa8c55546230270ee462aa8ae5dc8c55546230270ee462a2186188c09c77918287e11186188c30c4604e29c93bdf231555542230272a2230c3118a87e2fcc7918aaa8c42188c09c478df231555188c09c3b918aaa8c55515c6b9f76fe00173e0061fc0150f8043bf00f15e02b5fd18aaaaaa8c5555518aaaaa31554571de61c8c5555518aaa8c543f17e462aaa30c3118138a7230c30c30c311813907231554575ae462aaa31530c3118138d7230c30c30c30c30c4604e53c8c30c30c30c30c30c30c30c30c311813a0f08841153118a988c09c5393f000d0f462aaa3150fcaa1118139542088c09c479188c09c3b9e7231554c30446186188c09c5f98723154604e55186188c09c53918aaa8c543f17e97c0038fc012afa315555462aaa31181387723150fcaf918aaa8c30c4604e29c8c30c10c4604e35c8c30c30c30c30c30c30c3118139af23150fc00233d18aaa8c31181388f231530c30c30c4604e47c8c30c30c30c30c4604e4dc8c143f088c4604e1dc0026bd18aa30272a8411181388f210410410c4604e3bc8c343f230d0fc8c343f230d0fc2082082230c30c30c420862302714e5bc00313d18aaa844604e1dc841044604e29c841041041118138ef230d0fc6186082082082082230c30c30c30c30c30c30c30c30c3118287e8fc0035bc446188c543f2a8c54c30c30c31082088c09c5399f230c30c30c30c30c3118687e5fc208223155518aa302711e46186188c09c5f918a986186086186186230272fe460a1f8410442230272a8431181388f186088c30c461862302714e49d6f80075780184f00983e22315555462aaa31554571ae46230272a8c30c31088c09c3b90f211181395462a1f8f75ce462aaa30c4604e23c8c54c30c30c30c4604e4dc8c30c10c30c30c30c30c30c30c30c30c31082088c09c53aef230c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c3000777a11181395420822302714e461a1f8c462a62302714eabc00817d18aaa8c4604e1dc8c30c4604e29c8c30c30c30c31181391f231530c30c30c30c30c311813997230c30c30c30c30c30c30c30c30c30c30c30c30c30c10c30c30c30c30c30c30c30c3118a87e0012be208221118139542082088c09c5f8c304111821862302717eafc00683c4104462aaa3150fcaa1118139542088c09c47918a87e6bc8c55542088c09c4790820822302717e461a1f918a87eb1c844604e550820822302717e42082082230271ae461a1f8c46230270eee5c841118139542082088c09c5f8c30c30446186186188c09c77b1f230c30c30c30c30c10411186186186186186186186186230273bed3c8c30c30c30c30c30c30c30c30c30c30c104104460a1facf082082088c555462a62302714e46186186230271ae461861861861862302726e46186186186186186186186188c09cef918a9861861861861861861861861862302747e462a6186182186186186186186186186186186186186186186188c09dc7841041041041041118aaa841041118138bf231510410410c4604e47c8410410410c31181391f210410410410430c311813967210410410410410c30c311813997210410410410410430c30c30c3118139f7210410410410410410410c30c30c30c30c311813a87210410410410410410410430c30c30c30c30c30c311813ae7082082082082082082082082082082088c30c30c30c30c30410410410410410410410410410411186186186186186186186186186186186186186186186186186186186186186182082082082082088c30c30c30c30c30c30c30c30c30c10c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c10410410410400249e00743c011bf80461f00c01e021f7c066f781461f k (by decide) hl hu (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem block3 (k : ℕ) (hl : 610000 ≤ k) (hu : 970000 ≠ 0 → k ≤ 970000) :
    rho k ≤ 1810/7254 :=
  from_cost 610000 970000 106 0x2315555555555462aaaaaaa8c555555462aaaaa90e4dc8c5555555518aaaaaa8c5555518aaaa8de41cdba7f00094f462aaaaaa3155551bcaa3155555518aa30272a8c543f2a8c55515cd3918aaaaa315545723155551bcc3800407a315555462aa8ae5518aaaaa1118139542088c09c479188c09c3b9e7231181395462a1f8f773e462aaa31088c09c3b8c7231530c3118687e3bc8c30c30c30c30c30c3118687e65c8c30c30c30c30c30c30c30c30c30c30430c30c30c30c30c30c30c30c30c30c30c30430c30c30c30c30c30c30c30c30c30c30c30c30430006cfa30c4604e55086186186188c09c83918687e10c46188c31181388f1eee3c0077fd18aaaaa3155518a87e2fc8c55546230270ee46186186230271ae462a1fa5f23118139542086188c09c5f918687e461a1f8410446186182230c30c3118138d730e0010fe8c55555088c09caa3150fc7b9186182231530c30c30c462a1f93739e462aaa30c30c462a1f8d721044604e5518a87e43d4780063f801e1f008e3e8c555555462aaaa8c55515c77918aaaaa3155518a87e2fc8c55546230270ee46186186230271ae462aa8ae9dc8c5555518aaa8c55181388f21e462aaa3150fc5fa8f000d5f462aaaa8c555462a62302714e462a1f98f231555186188c09c5391861861861862302723e461a1f918a87ecfc8c54c4604e550861862302717e461a1f918687e1044618621118138771eef1c8c30c30c30c30c30c30c30c30c304104104124f23155518aa302711e4618621041118138a724e462a6186186186188c343f2ce1118aaa8c4604e1dc8c30c30c4604e35c8c54430c30c30c30c30c4604e65c2231555088c09c3b844623150fc479c7000b7f00287e00b37d18aaaaaa8c5555518aaa2b8ef2315555462aaa1044604e23c8c543f2ee42230272a8411181388f188c4604e1dcff918aaa8c4604e1dc8c55515cbb8005d7a315555462aaa3150fc5f908a986230c3118138a727e46186186088c54410c30c30c31181394f42e1118aaa8c31181388f230c30c4604e2fc8c143f082210431510c462a6188431181388f24e7bc00253c00a17a315555462aaa31088c09c3b8c723155518a8862302717e462a1f9a762e462aaa3154604e23c8c30c462a1f8bf230c30c30c30c31082088c09c539b708844604e550822302711e30c11186188430c4604e29c93adf000def462aaaa8c55546230270ee462aa8ae5dc8c55546230270ee462a6186188c09c7790861861861861862302729e11186088c30c462a1f8bf27e00141e8c55542230270ee462a1f9542088c09caa30d0fc6230c31088c09c3b8f748e462aaaa8c421862302714e3dc8c5554623150fc47918aaa844604e1dc8c55515cbbaaf0008cf00229e00837c01bc7805cbf01389e03bffd18aaaaaaaa3155555518aaa8c543f2a8c55515caba072315555462aaa3150fc5f918aaa8c30c4604e29c8c30c30c30c462a1f91f2315550822302711e462a1f97700081f462aaa31530c3118138d7230c30c30c30c30c4604e53c8c30c30c30c30c30c30c30c30c31088c09c3ba5f088c55542088c09c478c1118a988c09c53a0f000f4f462aaaa8c55542088c09c47918a87e5dc841118139542082188c09c5f918687e46230270eea5c844604e55082088c09c538c30446186188c09c5fa8f23154604e55186188c543f17e462aaa1044604e23c8c543f2eecbc0056fc018f7a315555462aaa31181387723150fcaf918aaa8c30c4604e29c8c30c30c4604e35c8c30c30c30c30c30c30c3118139af23150fc00233d18aaa8c31181388f231530c30c30c4604e47c8c30c30c30c30c4604e4dc8c143f088c42230270ee31c00293d18aa30272a8c31181388f230c30c30c4604e3bc8c30c30c30c30c31181394f210430c30c30c30c30c30c30c4604e77c8c143f23050fc2082082230c30c30c42082186188c09c779b700123f42230272a841041118138bf2104104104111813907230d0fc8c343f210410410410410430c311813997210410410410410430c30c30c4604e77c2082082082082082088c30c30c30c30c30c30c30c30c304460a1fa3f00158f1118621044604e23caa31530c30c30c461a1f937230c30c30c30c30c3118687e5fc208223155518aa302711e46186188c09c5f918a986186186186186230272fe46186186186186086186186186186186188c09d378410442088c09caa10410c4604e2fc8c343f082088c3044618623150fc5f93f74e00293e00783c03047888c5555518aaaaa3155518a87e2fcab9188c543f2a8c30c310820862302717e55c8411181395461a1f918a87e5dde3918aaa8c31181388f231530c30c30c310822302711e67c8c30c30c30c30c30c30c30c30c30c30c3118687ea1c8c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c001dde8c555420822302714e461a1f918687e461a1f84462a22302714ed1c00863d18aaa8c4604e1dc8c30c4604e29c8c30c30c30c31181391f231530c30c30c30c30c311813997230c30c30c30c30c30c30c30c30c30430c30c30c30c30c30c30c30c30c30c30c30c310820822302717e0014be20822315550822302711e42082088c09c5f918687e461a1f8c30411186186211181387721e00117e007abc4104462aaaa8c555462a1f8bf2315550822302711e462a1f97723155518a888c09c53918a882086230271de462a20820821862302726e462a1f800407a31555088c09c3b918a882088c09c6b918687e461a1f918687e461a1f918a87effc844604e550822302711e42082082230271ae461a1f918687e461a1f918687e11188c09c3b80049fa1118139542088c09c479082082088c09c6b918687e461a1f918687e30c10411186186186230271de00143e8c55530c30c30c10410410411186186186186186186186186230273bee5c8c30c30c30c30c30c30c30c30410410410410446186186186186186186186186186186086186186186186186186186186186186186188411181388f000a2f001f5e208208223155518a988c09c539186186188c09c6b9186186186186188c09c9b9186186186186186186186186230273be462a6186186186186186186186186188c09d1f918a98618618618618618618618618618618618618618618618621044604e23dfb841041041041041118aaa8c30c3118138bf231530c30c30c4604e47c8c30c30c30c31181391f230c30c30c30c30c311813967230c30c30c30c30c30c311813997230c30c30c30c30c30c30c30c3118139f7230c30c30c30c30c30c30c30c30c30430c311813a87210410410410430c30c30c30c30c30c30c30c30c30c30c30c311813b77082082082082082082082082082082088c10410410410410410410410410410410410410410411186186186186186186186186186186186186186186186186186186186082082082082082082082088c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30410410410410410400249e00743c011bf80473f00c3fe029cfc07aef81903f k (by decide) hl hu (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem block4 (k : ℕ) (hl : 970000 ≤ k) (hu : 1500000 ≠ 0 → k ≤ 1500000) :
    rho k ≤ 1810/7254 :=
  from_cost 970000 1500000 106 0x2315555555462aaaaaaa4f95462aaaaaaa8c555555462aaaaa90e4dc8c5555555518aaaaaa8c5555518aaaaa31554571de61d1baff000a4f462aaaaaaa8c555555462aaaa3791f23155555518aaaaa3155518aa302711e462a1f9772315545751e462aaaa8c55515c8c5555518aaa2b8ef40e0015be8c555555462aaaa844604e5518a87e3dc8c55515d07918aaaaa31555088c09c3b918a87e57c844604e55082188c09c53918687e46230270ee99c8c4604e5518a87e3dc002d3d18aaaaa31188c09c3b8c7231530c311861862302717e5bc8c30c30c30c30c30c3118287e65c8c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c10410006cfa30c4604e55186186186188c09c839186186186186186182230272fe104462aa982230c4604e23c9f80051780229f462aaaa8c555462a1f8bf231555188c09c3b9186186188c09c6b918aaa2ba7723118139546186188c09c5f91861861861861862302729e460a1f8410446186182230c30c3118a87e3bccf800567a3155518a87e5518aaa844604e1dc8410c4604e29c8c543f45e462aa986082231530c30c10c42230270ee5bd27918aaa8c30c310822302711e49c8c55542086188c09c5f918aaa2b9bf71e00257e009b7c02e2fa3155555518aaaaa3155551bc83918aaaaa3155518a87e2fc8c55546230270ee46186186230271ae462aaa3150fc5fadf2315555462aaa1041118138a723154604e23cef918aaa8c55515c6bb77000fff462aaaa8c555462a62302714e462a1f98f231555186188c09c5391860861861862302723e46186186186186186186186188c09cef918aaa2b8004f7a3153118139546186188c09c5f9186186186186186186230272fe460a1f8411186188410c4604e29c93800537a30c30c30c30c30c30c30c30410410410410493c8c555422a844604e1dc6f9186188410c30c4604e35cab918a98618618618223050fcb384462aaa311813877230c30c3118138d7231530c30c30c30c10c3118a87e6bc221044604e5518687e3118844604e1dc63a17000c4f002c1e00d6fd18aaaaaa8c5555518aaa2b8ef2315555462aaa3150fc5f9088c09caa10c4604e23c8c543f35e462aaa1043118138a7230d0fc2231181387748e462aaa311813877211181395462a1f8f742e001f7e8c555462a1f95462aaa1041118138a723150fcc7918aaa6186230c3118138a72de46186186088c54c30c30c30c31181394f42e1118aaa8c31181388f230c30c4604e2fc8c30c30c30c30c30c30c30c30c3118a87e89c208844604e550822302711e3041118a986231530c4604e2fcabb0f000f5f003a1e8c555555462aaaa8c46230270ee31c8c555462a6188c09c5f918aaa2b9bf68e462aaa3154604e23c8c30c42088c09c4790f230c30c30c30c3118687e53c223154604e550820862302717e461a1f8410446182230c3118a87e2fc9fba7000f4f462aaaa8c55546230270ee462aaa3150fc5f9df231555188c09c3b918a986186230271de46186186186186188c09ca78446086230c31088c09c3b8f72ee0014fe8c5555518aaa8c4604e1dc8c543f2be462aaa111813877230d0fc8c343f088430c420862302714e49d97918aaaaa3155444618623150fc5f95723155518844604e1dc63918aaa8c4604e1dc8c555462a1f8bf3bed3c002b3c00b0f8026ef007f1e01c6bc05e77812a0f462aaaaaaa8c5555518aaa8c543f17e5518aaaaa3155518a87e2fc8c55515cebb6f2315555462aaa3155518a87e2fc9f918aaa8c30c462a1f8bf230c30c30c310822302711e5bc8c555420822302714e461a1f918a87e7dc0027bd18aaa8c54c30c4604e35c8c30c30c30c30c31088c09c3b99f230c30c30c30c30c30c30c30c30c42082188c09c5faa7088c555420822302714e461a1f8c1118a888c09c53a8f00117f462aaaa8c555462a1f8bf231555086188c09c53918a87e63c8c55542230270ee461a1f918687e461a1f9188c09c3bacf231555082088c09c53918687e461a1f8c10446186188c543f1aecfc8c551813954618621044604e23c87918aa30272a8430c4604e29c8c543f3bef9c006bfc01e17a315555462aaa31181387723150fcaf918aaa8c10c4604e29c8c10c30c4604e35c8c30c30c30c30c30c30c3118139af231554570008ff462aaa30c4604e23c8c54c30c30c31181391f230c30c30c30c311813937230c30c30c30c30c30c30c30c30c30c30c10c30c30c30c311813b47088c46230270ee31c00417d18aa30272a8c31181388f230c30c30c4604e3bc8c30c10c30c30c31181394f230c30c30c30c30c30c30c30c4604e77c8c30c30c30c30c30c30c30c30c30c30c4604e95c8c143f082082088c30c30c31186186186230271de6dc0059bd18aaa844604e1dc841044604e29c841041118138bf21041041118138d72315104104104104311813967231510410410410410c30c3118139c7210410410410410430c30c30c3118139f7210410410410410410430c30c30c30c311813a57082082082082082082082088c30c30c30c30c30c30c30c30c304460a1fa3f001f3f1118aaaaa3155518a87e2fc8c311862302711e3dc8c54c30c30c310861861861862302723e85c8c30c30c30c30c30c461a1f97f082088c555462a8c09c4790861862302717e462a6186186186186188c09cbf9186186186186186186186186186186186211181387757e1041118aaa844604e1dc8410430c4604e35c8c343f230d0fc208223043118618844604e1dc7b97700095f002f5e0096bc03e27888c555555462aaa3150fcaa3155518a87e2fcdf9188c5444604e29caa30c30c42086186188c09c77987230c4604e55186186186230271de462a1fa27000a1f462aaa30c42230270ee37c8c54c30c30c30c461a1f94f230c30c30c30c30c30c30c30c30c30c30c461a1fa87230c30c30c30c30c30c30c30c30c30c30c30c30c30410c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c1000777a31555186188c09c539186186188c09c6b918687e460a1f84462a623150fc5fbf70022ef462aaa311813877230c3118138a7230c30c30c30c462a1f937231530c30c30c30c30c310822302711e7fc8c30410c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c461a1f8004af88208844604e550820822302717e462a20821862302720e461a1f918687e461a1f8410411186186230d0fc6b80053f80206f1041118aaaaa3155518a87e2fc8c55546188c09c47918a87e5dc8c555462a62302714e462a6186188c09c77918a986186186188c09c9b918a87e00101e8c55546230270ee462a6186230271ae42186186186188c09c8f9082186186186186186230272fe460a1f918287e462a1f80061fa31181395421862302714e420861861862302720e42082086186186186188c09cbf918287e460a1f918287e11188c09c3b800627a315550822302711e42082082230271ae461a1f918687e461a1f90820820820820861861862302735e42082082082082086186186188c09cef84460a1f8410410446186186188c09c77800937a1118139542082082230271ae420820820822302720e42082082082088c09c8f841041041041041041044608618618618618618618618844604e1dd17800797a30c30c30c30c30410410410410410410410411186186186186186186186186186186186186186082186186186186186186186186186230d0fc00263c00787882082088c555462a62302714e46186186230271ae461861861861862302726e4618618618618618618618618844604e1dd17918a98618618618618618618618618621041118138a757e462a6186186186186186186186186186186186186186186186188c343f74e104104104104104462aaa30c30c4604e2fc8c54c10430c31181391f230c10c30c30c4604e47c8c30c30c30c30c30c4604e59c8c30c30430c30c30c30c4604e65c8c30c30c30c30c30c30c30c30c4604e7dc8c30c30c30c30c30c30c30c30c30c30c30c4604ea1c8c30c30c30c30c30c30c30430c30c30c30c30c30c30c30c3044604eddc8c30c30c30c30c30c30c30c30c30c30c30430c30c30c30c30c30c30c30c30c30c4604e00119e2082082082082082082082082082088c55542088c09c479082082088c09c6b9082082082230271de42082082082088c09c8f8410410410410410410410410410410410410410410411186186186186186186186186186186186186186186186082082082082082082082082082082082088c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c10410410410410410410400249e00743c0161f80594f00ea1e03483c093df81eaef k (by decide) hl hu (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece1 : Works 1500000 2500000 3 1 2 0 1 2197067719 :=
  checked 80 0x8c555555555462aaaaaaa8c555555549f2ce462aaaaaaa8c555555462aaaaa90e4dc8c5555555518aaaaaaaa3155555518aaaaa3155551bc839b74fed1c002b7d18aaaaaaaa3155555518aaaa8de47c8c555555462aaaa8c555462a8c09c47918a87e5dc8c55515d47918aaaaa3155551bc8c5555518aaa8c543f17e462aaaa379ef63e001a1e8c555555462aaaa8c55515c77918aaaaa31181395462a1f8f72315545741e462aaaa8c555462a1f8bf231555082188c09c53918a87e63c8c55542230270ee461a1f918687e461a1f9188c09c3bacf231181395462aa8ae43c0039fd18aaa844604e1dc8c543f2a844604e550820822302717e31188c09c3ba2f2315550820820de30c111861862302717e87c8c30c30c30c30c3041118287e65c8c30c30c30c30c30410410c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30410410006cfa30c4604e55186186186188c09c839186086186186182186230272fe10442230272a8411181388f082230c462a1f8a748e00187e00abbd18aaaaa3155518aaa2b8d7231555188c09c3b918618618844604e1dc939082230272a8c543f21edfc8c4604e551861862302717e46086186186182188c09ca7918287e10411186182088c30c30c42088c09c4793f3de0016de8c5555518aaa8c55181388f23150fcbb918aaa8431181388f230d0fc8c543f3be42230272a841041118138bf182082231530c30c30c460a1f93766e462aaaa8c30c3118287e35c8c55546186188c09c5f918aaa8c543f17e89ddf800b5f802dbf00e1de8c555555462aaaa8c5555518aaa2b8ef30e462aaaa8c555462aa8ae35c8c55546230270ee4618618621044604e23c9f9088c09caa1041118138a723150fce380044fa315555462aaa3151118138a723150fcc79088c09caa1041118138a7230d0fc8c55181388f4fe462aaa31554571ae00173e0061fd18aaaaa3155518a988c09c53918a87e63c8c555461862302714e46186186186188c09c8f9186186186186186182186186230273be42230272a8c543f1ee00165e8c54c4604e551861862302717e46186186186186186188c09cbf918287e10446182230c3118138a724e0014de8c30c30c30c30c104104104104104104104124f23155518a87e5518aaa6231181387721e462aa986088c30c30c4604e35ccf918a98618618608223050fcb384462aaa111813877230c30c3118a87e3bc8c54c30c30c30430c30c42088c09c479ff088c55542230270ee461a1f918287e11188c4604e1dc63acf000e8f00347e00ecbd18aaaaaa8c5555518aaa2b8ef2315555462aaa3150fc5f9188c09caa30c4604e23c8c543f35e462aaa30c3118138a7210c30c30c311813907088c4604e1dd87918aaa8c42230270ee31c8c555462a62302714e462a1f98f5fe00263e8c5555518aaa8c55181388f21041044604e2fc8c543f4be462aaa3151118138a7230d0fc8c343f23150fd2f918aaa841044604e29c8c343f182088c30c4604e29d53918aaa8411181388f186182082231530c30c30c30c42230270ee67db384462aaa10c4604e23c8430c3118138bf230430c30c30c30c30430c30c30c42088c09c47a7708223155518a882088c09c6b918687e1041118a982231530c462a1f8d72dee7c00447c014dfa3155555518aaaaa31554571de42230272a8c543f2a8c55542088c09c478c46230270ee71c8c555462a2188c09c5f918aaa2b9bf0009cf462aaa11542230270ee37c8c30c461a1f8bf230c30c30c30c1118287e53c223154604e551861862302717e42086186186188c09c8f8410446086230c31088c09c3b8f72ee0012fe00477d18aaaaa31555188c543f11e462aaa1041118138a723150fcc7ac7231555188c09c3b918a982186230271de46186186186186188411181388f36e1118aaa8411181388f082088c30c420862302714e49d538006d7a315555462aaa111813877231554572ee462aaa311813877210c30c3118138d723050fc2230c11186188c543f17e4fdef9088c09caa3150fcaa11181395420822302714e1118618844604e1dc7ba9723155554621043118138a71ee462aaa3118a87e23c844604e5518aaa2b90f48effc003fbc00e6780329f00a73e02573c077ff8173df (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece2 : Works 1500000 2500000 2 1 2 1 2 247067865905 :=
  checked 109 0x8c555555462aaaa3795462aaaaaa31555542230272a8c543f1ee462aaa3150fc5fa772315555462aaa3150fc5f918aaa2b9d7000a4f462aaaaaa3155518aa302711e55088c09caa3150fc7ba47231555546186230d0fc5f9186186186188c343f23e462a2230272a8c54410c30c4604e41c8c343f23150fd5f800587a3155518a98618844604e1dc939186186186186186230d0fcb39186186186186186186186186186230d0fd1384462aaa1044604e23c8c343f230d0fc2088c54c462a1f8bf5ee0022fe8c5555518aaa8c543f17e462aaa30c3118138a723150fcc7918aaa8c4604e1dc8c30c30c3118138ef23050fc8c143f23118138776fe462aaa1044604e23c8410c30c4604e35c8410410c30c31181391f230d0fc2082230c30c420822302714e4fc002b7d18aa1118138772a8c30c42086188c09c5f93f23154604e55186188c09c53918aaa2b9f70008ff00455e011cfd18aaaaa31555188c09c3b918a87e57c8c555461862302714e46186186230271ae42186186186186186186188c543f38e42230272a8c543f1ee0014de8c55546188c09c47918a9861861862302723e461861861861862302726e4618618618618618618618618618618618618618618618623150fdaf84462aaa1041118138a7188c4604e1dcef80095fa3154604e551862302711e46186186188c09c7791861861861820862302729e46186186186186186086186188c09cef9082186186186186186186182186186188c09d2b9186186186186186186186186186186186186186186186186186188c09dd38410410446186182088c30c30c1118138ef36e003a7e8c55546230270ee461862302714e46186188c09c5f9186186188c09c6b918a986186186186188c09cb3918a986186186186186186188c09ce3918a986186186186186186186186188c09d13918a882082186186186186186186186186186186188c09d73918a882082082086186186186186186186186186186186188c09da38410410410410410410411186186186186186186186186082088c30c30c30c30c30c30c30c30c30c310822302711ea9c00253c0164f888411181395462a1f95462aaa1044604e23c8c343f23150fcef9088c09caa1041118138a721041044604e2fc6188c31181388f65e4208a986186182230c30430c30c4604e47d179186186186186182088c30c30c30c30c30c30c30c4604e71d8384104462aaa3154604e23c8c30c3118138bf231530c30c30c30c30c42230270ee73c8c30c30c30c30c30c30c30c30c30c30c3118687ea1c2082231555188c09c3b9186186188c09c6b918287e460a1f84104462aaa1044604e23c6082230c31082188c09c5392754e00177e0068fc019cf80a23f1118aaaaa31554572a8c5555518aaa8c543f17e462aaa1041118138a7230d0fc8c543f3ee462aaa3150fc5f80045fa31555542230272a8c543f1ee42088c09caa1041044604e2fc623153118138a74ee462aaa1044604e23c6186188c30c30c3118138ef50e46188c09caa30c30c30c4604e3bc8c543f44e0024be844604e55088c09c3b9546188c5443118138bf24e462a6186186186210410c30c30c31181393748e46186186186186186186186186186186088c143f50e46186082082186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186186182082000eef462aaa30c3118138a7230c30c3118138d7230c30c30c30c10c30c30c4604e6bc8c143f088c54c462a22302714e49c002e7c015afa31555188c09c3b918618844604e1dc7b9186186186186230d0fc9b918a986186186186186188c343f35e4618618618618618618618618618618618618618618618618618618618618618618623050fc00257c410446230272a8c30c3118138bf231530c30c311813907230c30c30c30c3044604e53c8c143f23050fc2082088c30c111861862302717e55c00367c011c7882088c5555518aaa8c543f17e462aaa10c4604e23c8c543f2ee462aaa3151118138a7231530c30c4604e3bc8c54c30430c30c4604e4dc8c543f00080f462aaa311813877231530c3118138d7230c30c30c30c4604e47c8c30c30c30c30c30c31181397f230c30c30c30c30430c30c30c3118139f7231530c30c30c30c30c30c30c30c30c30c30c30c311813ae723150fc0053fd188c09caa30c3118138a7230c30c30c311813907230c30c30c30c10c30c4604e5fc8c54c30c30c30c30c30430c30c30c4604e89c8c30c30c30c30c30c30c30c30c30c30c30c4604ea1c8c143f088c4604e1dc0052bd18aaa8431181388f210430c3118138d7210430c30c30c311813937210c30c30c30c30c4604e53c8410410c30c30c30c30c30c4604e71c208223050fc2082082230c30c30c462a1f90700125f462aaa1041044604e2fc841041041118138ef21041041041044604e47c8410410410410411181394f210410410410410411181396721041041041041041041044604e6bc8410410410410410410410c30c311813a0f082082082082082082082088c30c30c30c30c30c30c30c3118687e7dc0071fd082082082082082082082082082082082082088c30c30c30c30c30c30c30c30430c30c30c30c30c30c30c30c30c30c30c30c30c30c3118687e00131e003c3c4104104462aaa3153118138a7230c30c3118a87e3bc8c30c30c30c30c42082088c09c5f9cf230c30c30c30c30c30c30c30c461a1f9f7231530c30c30c30c30c30c30c30c30c461a1fa57231530c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c460a1fba70820820820820822315551861862302717e462a6186186188c09c8f91861861861822302723e46186186186182086230272ce461861861861860861862302732e46186186186186186186186186230273ee461861861861861861861860821861861862302750e46186186186186186186186186186186182086186186186186230276ee46186086186186186186186186186186186186186186186186186186186186186230270008cf462a618618618618618618618618618618618618208618618618618618618618618618618618618618608618618618618618618618623027000e0f461861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861860821861861861861861861861862302700104f104104104104104104104104104462aaa1044604e23c841044604e29c841041044604e35c841041041118138ef21041041041044604e47c8410410410410410411181397f21041041041041041041044604e6bc841041041041041041041041118139df2104104104104104104104104104111813a27210410410410410410410410410410c4604e8fc8410410410410410410410410410410410c30c311813acf210410410410410410410410410410410410c30c30c4604ebfc8410410410410410410410410410410410c30c30c30c311813b2f082082082082082082082082082082082082082082082230c30c30c30c30c30c30c30c30c104104104104104104104104104104104104104104104104104111861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861860820820820820820820820820820820800493c00e8780554f01437e02f67c09c7f81a91f (by decide) (by decide) (by decide) (by decide +kernel)

private theorem piece3 : Works 1500000 2500000 2 1 2 0 1 249264933624 :=
  combine 2197067719 247067865905 (by decide) (by decide) piece1 piece2 (by decide)

private theorem block5 (k : ℕ) (hl : 1500000 ≤ k) (hu : 2500000 ≠ 0 → k ≤ 2500000) :
    rho k ≤ 1810/7254 :=
  from_tree 1500000 2500000 249264933624 k (by decide) hl hu piece3 (by decide)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece4 : Works 2500000 4200000 3 1 2 0 1 2241974438 :=
  checked 80 0x23155555555518aaaaaaaa31555555527cb3918aaaaaaaa3155555508aaaaa1155551bc839b721155555508aaaaa1155551bc83918aaaaaaaa3155555518aaaaa3155551bc839b74fe00117e0039bd18aaaaaaaa3155555518aaaa8de47c8c555555462aaaa8c555462a8c09c47918a87e5dc8455515d47908aaaaa1155508aa3150fc539272315555462aaa3150fc5f918aaaa8de7bdeb80073fa3155555518aaaaa31554571de462aaaa8c4604e5518a87e3dc8c55515d07918aaaaa3155518a87e2fc8c555461822302714e462a1f98f231555188c09c3b9186186186230271de460a1f918287e46230270eedfc8c4204e5508aa3150fc5395f00107f422aaa1041154204e2fc84550820820de461a1f918687e462a1fa0f210455082082b8c461a1f918687e11188c09c3ba772115420820ae420820837918687e30410446186088c09c5fb07230c30c30c30c1041044618618618618618618618618618621040fd1fb97230c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c304104104104001b3e8c31181395460821861862302720e461861821861861861884103f32e104420822a8c343f230d0fc2088c310822302711e3dd4780067f80360f462aaaa8c5554208aa3150fc5f93f231555188409c3b9186186188c343f1de422a8410415c8c343f23150fcc7bc721118139546086188c09c5f91861861861861862302729e462a61861861861861861861861861861861860821861861861862102774e1041108aa1041057186082088430c30c460a1f8ef49e0025fe8c5555518aaa8c55181388f23150fcbb918aaa8c31181388f230c30c30430c4604e47c8c543f57e4208a988c343f230d0fc2082088c54c30c30c1118287e4dd7f908aaa845518a87e29c8c3041118287e35c8c55542186188409c5f9088c09caa3150fc7ba5f00095f00349e00e8fc04547a1155555508aaaaa315555462aa8ae3bcc3918aaaaa1155508aa3150fc539272315551884103f11e46186186230d0fc77908aa1044604e23c8c343f23150fce3800417a315555462aaa3153118138a723150fcc7908aa311813877210430c4604e2fc8c143f23154604e23d73908aaa845518a87e29c93800687801a1f462aaaa8c555462a62302714e422a1f98f231555186188c09c5390861861861862102723e46186186082186186186186188410415d07908aa1041057230d0fc8c543f31e00197e8c54c4604e550821862302717e46186186086186186188c09cbf918618618618618618618608218618618618618618608618618618618621040fc00203c41108208a982088c30c4604e29cc380098fa11542081f9082082b84104104104104104104104104104104104136721155508aa1040fc841041118138bf23150fcfb908aa1041057230d0fc621118138773be422a84104106f230d0fc6082230c30c3118138d750e462a6186182082088c30c30c30c30c30c30c42081f9af5ae1118aaa8c4604e1dc8c30c30c42088c09c4793f231530430c30c30c30c1118687e6bc2231555188c09c3b9186186088c09c6b918287e110822a2231081387721eebc00413c012c78052ef462aaaaaa315555462aa8ae3bc8c5555518aaa8c543f17e46230272a8c31181388f23150fcd7918aaa8430c4604e29c8c30c30c30c4604e41c223108207e23d93908aaa8c42188c09c478df23155518a988c09c53908a87e63d8b8009bfa315555462aaa3154604e23c8430c3118138bf23150fd2f918aaa8c54c4604e29c8410c30c30c4604e41c8c143f23150fd9390822a8410415c841041044604e35c8c343f230d0fc2082230c3108138a777e422a8410415c8410410421c8c343f230d0fc2082082088c54c10c30c30c3118287e59c0022fc4462aaa30c4604e23c8c30c3108207e35c8c30c30410c30c30c30c30c30c3118687e89c2088c555462a6186230271ae42086186186188c09c8f84104420822a2088c54c31088c09c3b90f3ae00139e004e7c01927a3155555518aaaaa31554571de422aaa1154204e23c8455082082b918687e462a1f98f210455082088c09c53918687e11188c09c3ba4723155518a9862302717e4208aa3150fc5fa27000f0f422a8409caa11531188c09c3b8f7230c11186186188c09c6b957230c30c30c3041118287e53c223154604e551821862302717e46186186186188c09c8f84104422a8410415c2082230c31082188c09c539274ae00167e00567d08aaaaa1155518844604e1dc63918aaa8430c4604e29c84543f31ebfc8c55546230270ee462a6186188410415c8f918218618618618223050fcb3844208aa1041118138a7230d0fc2082230c11186188409c5392764e001cde8c5555518aaa8c4604e1dc8c55515cbb918aaa8c4604e1dc8c30c30c4604e35c8c54c30c30430c30c31181397f088c1044618621118138771ee5dc002abd08aaa8455188c09c3b918a87e51c845508207e461a1f918287e11182188c143f17e9dc8c5555508a888c30c4204e29c93918aaa8c42230270ee31c8455188c09c3b918aaa2b95f59e0012de004bbc0118f803a1f00c83e02bcfc0916781c1bf (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece5 : Works 2500000 4200000 2 1 2 1 2 247137807700 :=
  checked 109 0x21155555508aaaaa1155518aaa2b8d723155551bd03908aaaaa1155518aaa2b8d721155508208aa3150fc6b908a988c343f23150fc93918aaa8c543f17ee3c8c5555518aaa8c543f17e422aa8ae75c00393d08aaaaa1155518aaa2b8d72115550822a841044604e29c8c55181388f3be46230272a8c543f1eedfc845508207e462a1f9546186210c30c4604e2fc9f9186186186088430c30c30431181391f3fe462a6230272a8c54c30c30c4604e41c8c30c30c10c30c4604e4dc8c543f76e00225e841155518a986188410410c4604e35cc3918618618618618623050fcb3918618618618618618618618618223050fd1384462aaa30c4604e23c8c54c30c30c10c4604e4dc8c143f0822315310822302711e43c0021fc00aafa315555462aaa3150fc5f918aaa8c30c4604e29c8c543f31e462aaa311813877230c10c30c4604e3bc8c30c30c30c30c30c30c30c3118139df23050fc8c42081f88f000a6f462aaa30c4604e23c8c30c3044604e35c8c30c30c30c31181391f23050fc2082230c30442086188c09c5f957000b0f422aaa10455082082b9188c09c3b977211530c111861862302717e5bc8c55181395461862302714e422a8c543f14e91c002ffc014d7805c7f462aaaa8c55546230270ee422a1f95f231555186188c09c539186186188c09c6b918618618618618618618621041044604e2fd2390822a8410415c8c343f23150fcd3800667a315551862302711e462a6186186188c09c8f9186186186186188409c9b9186182082186186186186186186186186186186186186188c343f6be1108aa1041041bc8c343f230d0fc223118138774be00277e8c5518139546188c09c479186186186230271de42186186186186188c09ca79182082186186186186186186230273be46186182082186186186186186186186230274ae461861861861861861861861821861861861861861861861861862302774e1041041108aa1041057186182082088c30c30c3108138ef4fe003d9e8c55546230270ee460822302714e46086188c09c5f9086186188c09c6b918a986086186186188c09cb3918a986186086186186186188c09ce3918a986186182086186186186186188c09d13918a986186186186186082186186186186186186188c09d73918a986186186186186186086186186186186186186182088c09da3918a986186186186186186186186186186182086186186186186186186182086188c09c00233c410410410410410410446186186186186186186082082082230c30c30c30c30c30430c30c30c304460a1fa570008af006a9e221155508aa1040fc8409c7b908aa104105721041041087230d0fc8c543f47e4208aa1041041087230d0fc8c343f230d0fc8c543f54e4208aa1041041bc6230d0fc8c343f230d0fc2088c31181388f64e420822a8410410421c6186182082088c30c30c30c31181391f64e420822a6186182082082082230c30c30c30c10430c30c3108139c76ce1041118aaa8c55181388f230c30c420820ae3bc8c54c30c30c30c30c3118687e65c8c30c30c30c30c30c30c30c30c30c30c3118687ea1c2082231555188c09c3b9086186188c09c6b9186186186186186186188c09ccb918287e104110822a841044604e29c8c343f082088c304461862102714e49d938007b7801ddf0081be02f47c4422aaaa84555422a1f8bf2115550822a8c543f17e462aa8ae6fc845554208aa3150fc5f908aa1041057230d0fc8c543f31e422a8410415c84104106f230d0fc8c343f230d0fc8c543f5ee462aaa3150fc5f8006ffa1155508aa1041057188c543f27e4208aa1041057188c343f23150fcdf90822a8410410421c6230d0fc8c343f088c54c4604e29d6b908208aa1041041087230d0fc8c343f182082230c30c30c4604e3bdb39186230272a8c30c30c3118138ef23150fd13800c87a1155508aa102711e4208aa1041041bc8409c9f90822a84104106f188c343f231181387741e420822a8410410421c6186231530c4604e2fd27908a986186182088c30c30c30c30c4604e4dd23918618618618618618618618618608208223050fd43918618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618618608208208208003bbd18aaa8c30c4604e29c8c30c3044604e35c8c10c30c30c30c30c10c3118139af23050fc2210454c462a62302714e4fc002f3c01a57a1154204e5508a9884103f17e4618621041118138a724e46186186186188c343f26e462a618618618618618223050fcd79186186186186186186186186186186186186186186186186186186186186186082088c143f00095f10411088c09caa30430c4604e2fc8c54430c30c4604e41c8c30c10c30c30c31181394f230c30c30c30c30c10c30c30c30c30c10c4604e9bc8c143f082082230c10446186188c09c5f9570011ff0052fe20822315555462aaa3150fc5f918aaa8c31181388f23150fcbb918aaa8c54c4604e29c8c54c30c1118138ef231530c30c30431181393723150fc00203d18aaa8c4604e1dc8c54c30c4604e35c8c30c30c30c11181391f230c30c30c30c30c30c4604e5fc8c30c30c30c30c30c30410c30c4604e7dc8c54c30c30c10c30c30c30c30c30c30430c30c30c4604eb9c8c543f0014ff46230272a8c30c4604e29c8c30c30c30c4604e41c8c30c30c30c30c30c11181397f231530c30c30c30c30c30c30410c311813a27230c30c10430c30c30c30c30c30c10c30c311813a87230c30c30c30c30c30c30c30c30c30c10c30c30c30c30c30c30c10430c30c30c4604e00113e22311813877001d2f462aaa30c4604e23c8c30c3044604e35c8c30c30c30430c4604e4dc8c30c30c30c30c31181394f230c30c30c30c10430c30c3118139c7230c30c30c30c30c30410c30c30c30c30c4604e9bc8c54c30c30c30c30c30c30c10c30c30c30c30c30c311813aff088c143f082082088c30c30c3118687e41c0075fd08aa1040fc8410410421c841041041042dc8410410410410439c841041041041041044604e59c8410410410410410410410430c311813a0f210410410410410410410410410410c30c30c4604ea7c8410410410410410410410410410410c30c30c311813acf082082082082082082082082082088c30c30c30c30c30c30c30c3118287e7dc0085bd08aa1041041bc8410410421c8410410410410cf2104104104104104111721041041041041041044bc84104104104104104104115f210410410410410410410410463c2082082082082082082082082082082082082230c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c104460a1f8004c7801f9f1041041108aaa8c54c420820ae35c8c30c30c42082082088c09c7799f230c30c30c30c310820820821861862302729e97c8c30c30c30c30c30c30c30c1118287e7dc8c54c30c30c30c30c30c30c30c3041118287e95c8c54c30c30c30c30c30c30c30c30c30c30c30c30c30c3041041118287ee9c2082082082082088c55546186188c09c5f918a9861861862302723e46186186186188c09c8f9186186186186186188c09cb39186186186186186186188c09ccb9186186186186186186186186188c09cfb9086186186186186186186186186186186188c09d439186186182082086186186186186186186186186186186186188c09dbb9186186186186186186082082086186186186186186186186186186186186186188c09c00233d18a986186186186186186186186186186186186186186186186186082086186186186186186186186186186186186186186186186188c09c00383d186082186186186186186186186186186186186186186186186186186186186186182082082186186186186186186186186186186186186186186186186188c09c00413c4104104104104104104104104110822a8410410421c841041041042dc8410410410410410ff21041041041041041044bc8410410410410410410451c841041041041041041041045dc8410410410410410410410410411bf2104104104104104104104104104104120721041041041041041041041041041041044604e9bc84104104104104104104104104104104104111813a9f2104104104104104104104104104104104104311813ab7210410410410410410410410410410410410410430c30c4604ecbc8410410410410410410410410410410410410410c30c30c4604ed1c8410410410410410410410410410410410410410410c30c30c30c4604ee9c8410410410410410410410410410410410410410410410c30c30c30c311813bef210410410410410410410410410410410410410410410430c30c30c30c30c3118138004378820820820820820820820820820820820820820820820820820822104104104104104104104104104104104104104104104104104104104104104104104104104104111861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861861860820820820820820820820820820820820820820820820800493c00e8780729f017e1e03773c0c12782120f (by decide) (by decide) (by decide) (by decide +kernel)

private theorem piece6 : Works 2500000 4200000 2 1 2 0 1 249379782138 :=
  combine 2241974438 247137807700 (by decide) (by decide) piece4 piece5 (by decide)

private theorem block6 (k : ℕ) (hl : 2500000 ≤ k) (hu : 4200000 ≠ 0 → k ≤ 4200000) :
    rho k ≤ 1810/7254 :=
  from_tree 2500000 4200000 249379782138 k (by decide) hl hu piece6 (by decide)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece7 : Works 4200000 7500000 3 1 2 0 1 2279549530 :=
  checked 80 0x8c555555555462aaaaaaa84555555549f2ce462aaaaaaa84555555422aaaa8c55515c84555546f30e8dc84555555422aaaa84555462a1f8bf23155551bcf7918aaaaaaaa3155555518aaaaa1155518aaa2b8d72de87d738005af80120f462aaaaaaa8c555555422aaaa3791f23155555518aaaaa3155518aa302711e422a1f97721155518a87e2fd7b908aaaaa10455181395462a8c543f14e63c8c5555518aaa8c543f17e462aaaa379ef00087f0020fe8c555555462aaaa8c55515c77918aaaaa31181395462a1f8f72115545741e462aaaa8c555462a1f8bf231555186188c09c53918a87e63c8c55546230270ee46182186188c09c779186186186186186186186182230273be460a1f91884103f11e0014de8c420820ae5508218aa3150fc6b9bf00150f462aaa30c3154604e2fc845508207e4218618379082086186188c09c83918287e462a1fb3f211542081f908208218439082082186185b841118287e11188c09c3bb87211542081f908208208213e30c10410410442186188c09c5fb17211542081f90820820de30c3041041041041044618618618618208618618618618608f7800477a30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c104104104104104104001b3e8c311813954618618618621040fc8f918618618618618618608a3841108aa10c30c1bc223050fc2088c111862302711e3dd5380065f803c8f422aaaa845554208aa102714e422a84303f23150fc87a5f21155508a988410415c6b918618608213e462a8c30c15c8c143f23150fcc7bd723118139546186188c09c5f91861861861861862102729e462a618618618618618618618208218618618618618618618618619b7841044208aa1041057186182082082230c3041118287e3bd578009a7a315555462aaa3154604e23c8c543f2ee462aaa30c4604e23c8c30430c30411181391f21150fd5f90862a8430c30c309f210410c30c30c4604e47c8c143f082082231530c30c10410e700087f422a8409caa11542081f84462a1f92721153041044618618618221040fc8f9e72315551861860843908aa3050fc84543f21e8fc00337c0105780434f013d5e8c555555422aaa3150fcaa315555462aa8ae3bcf7908aaa84543f2a84555422a84103f210271ee462a8c543f14e91c8455081395422a6230c0fc5f9186182088430c30c1118138ef33e462a8c31181388f23050fc8c543f38e00151e8c5555518aaa8c54c4604e29c8c543f31e462a8c4604e1dc8c30c3118138bf23050fc8c55081388f5ce422aaa11542081f8a72315422a1f8a73ee001d5e0084bd08aaaaa3155518a9884103f17e422a8410415c8c09c87a77231555186188409c5391861861861861873918618618618618618618618608d3908aa1040fc608223150fcab800587a3153118139546186188c09c5f9186186186186186186210272fe4618618618618618618618618608208208618618618618618618618618676e104422a84104106f186082088c10c4204e29d0f8009a7a10455082082b908208208213e4208208208208679082082082082082088b908208208208208208225e4208208208208208208208208234e420820820820820820820820820863ae4208208208208208208208208218618f7841041041041041041041041041041041041000d57a1154604e550822a8430c15c223150fcab908aa1041043087210410430c27c8c143f088c4604e1dd6b90822a84104106f186088c143f082088c30c30c4204e35d73908aa1041041bc6182082082082230c30c30c10c30c30c10457d9b84462aaa31082082b8a7230c30c30427c8c54c30c30c30c30c104460a1f9af088c55546230270ee46186186230271ae1044208221108607e23c87b5f000ecf004dbe01a33d18aaaaaa8c5555508aaa84543f17e55c8c5555518aaa8c543f17e46230272a8431181388f21150fcd7918aaa8c3044604e29c8c30c30430c4604e41c2210454446181f8d76de422aaa115420820ae4604e43c8411530446088c09c4793f23155518a988c09c53918a87e63c00257c00bcfa315555462aaa3154604e23c8c30c3118138bf23150fd2f918aaa8c5444604e29c8c30c30430c4604e41c8c143f23150fd9391862a8c30c15c8c30c30c4604e35c223050fc2082230c3041bd9b90822a84104106f182082082082082088c54c30c30c30c1118287e59dc384462aaa30c420820ae2fc8c30c30421c8c30c30c30c30c30c30c30c3041118287e89c2088c555462a2186230271ae46186186186188c09c8f841044208aa1041057082088c54c1118287e35d0f80052f8013ef005efe8c555555462aaaa8c55515c77908aaa8c55181388f2115421860ae42086186230271ae462a1fa272115420860ae10411188c09c3b9a723155518a98621040fc6b908a888c543f17e8fc003cbd08aaa845508207e31181390f2115420820ae30446230270ee63c84550820820de30410446086186230271ae8dc8c30c30c104104461861861821861860861884103f38eb5c223154604e551861862302717e46186186086188c09c8f84104420822a6082082230411186188409c5392746e0015fe0074bd08aaaaa1155518a87e2fc841154604e5508aa1041057088c4604e1dcbb918aaa8c30c4604e29c84543f31e00105e8c5554621040fc47918a986186085b918618618618608223050fcb384420862a8410430c3118138ef0820822304110861884303f17e4fda780070fa315555462aaa31081387721151118a87e2fcef918aaa8c4604e1dc8c30c10c4604e35c8c54c30c30c30430c30451c22115420820ae10411182088c143f17e7bc002cbd18aaa8c55188c09c3b908a87e51c845518607e42086186230271ae460a1f8446182230c3108138a724eddc84115462a1f954208a882230c3108207e2fcb7908aaa8c460a1f88f231542210270ee4221150fc4799759e00159e00593c013e78042df00e91e03073c0a98f82082f (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece8 : Works 4200000 7500000 3 3 4 0 2 90903018833 :=
  checked 95 0x21155555508aaaaa31554571de462aaaa8c555462aa8ae35c8c555546f40e462aaaa8c555462aa8ae35c8c555461862a8c543f1ae422a8430c306f088c543f2ae462aaa3150fc5fbbf2315555462aaa1150fc5f908aaa8c543f17e8fc003dfd08aaaaa1155508aa10410572302721e462aa8ae83c84555422a8409c47908aa1041041bc62302727e420822a618223154604e23cb79188c09caa3150fc7b80052fa1155508aa1041041bc8409c9390822a84104106f18223150fcc390822a8410415c8410410421c6082230430c4604e2fd5b908a986182082088c30c10c30c11181391f45e462a6230272a8c54c30c3044604e41c8c30c30c30c10c4604e4dc84543f76e0031be841154204e5508208a9884303f1de4208aa1041057186088c30c30c4604e35d0f918618618618208223050fcb3918618618618618618618208208223050fd1384462aaa30c4604e23c8c54430c30c30c4604e4dc8c143f0822115420820ae111862302711e63c0025fc00d2fa315555462aaa3150fc5f918aaa8410c4604e29c8c543f31e462aaa311813877230c30c10c4604e3bc8c10c30c30c30c30410c30c3118139df08841153118607e35c00297d18aaa8c31181388f230c30c3118138d7230c30c30c3044604e47c8c30c30c30c30c30c10430c30c30c30c10430c4604eadc2082230c10446186188c09c5f957000fff422a8409caa1153118138a7210411510442230270ee4fc845508207e30410446186188c09c5f9ef23154604e55086188409c5390822a223150fc6ba77000f2f00637e01ddbd08aaaaa115551884103f11e422a8410415c8c09c87a47231555186188410415c6b918618618613e461861861861861861861822ee422a8410410c21c223050fc8c543f3ae0016fe8c55546188c09c47918a98618618621041041bcb391861861861861861fe46186186186186186186186186186186186186186186182098784422a8410415c8410410421c223050fc8c143f08844604e1dd87800a4fa3154604e551862302711e46186186188c09c7791861861861861862302729e46186186186186186186186188c09cef9186186186186186186186186186186188c09d2b90820820861861861861861861861861861861861861861861861884103f77e1041041108208aa1041041087186082082082082230c30c30c10b75de003fbe8c55546230270ee461862302714e46186188c09c5f9186186188c09c6b918a986186182082088c09cb3918a986186186082082086188c09ce3918a986186186186182082186186188c09d13918a986186186186186186186182086186186186188c09d73918a986186186186186186186186182086186186186186188c09da3918a882082086186186186186186186186186186186082082186186186186186188c09c00233d18618618618618618618618618618618618618618608208618618618618618618618618618618618618608208218618618618618618618623027000e9f10410410410410410446186186186182082082082082082230c30c10430c30c30c30c30c30c104460a1fa570008af0088de223155518aa30c0fc8c09c7b918aa30c3057230c30c3087210c30c30c30c4604e47c8c543f63e4618aa30c30c3087210c30c30c4604e3bc8410430c30c30c30c4604e59c8c143f23150fc0023fd08aa1041041bc8410410421c8410410430c30cf082082082230c4604e23de390822a84104106f210410410410433c6182082082082082088430c30c30c31081391f00089f4208aa1041041087210410410410433c6182082082082082082088c30410c30c30c30c30c30c318f000a0f1041108aaa845508207e29c8c30c30c21c8c54c30c30c30c30c10451c8c30c30c30c30c30c30c30c30c30c3041118287ea1c2082231555188c09c3b9186186188c09c6b9186186186182086186188c09ccb918618618608618618618618608218618618621040fd5b84104422a84103f1820820822304110861884103f17e4fd4f8009a780207f00a1be037abc4 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece9 : Works 4200000 7500000 2 1 2 2 4 156268487345 :=
  checked 108 0x2315555462aaa3150fc5f918aaa8c315462a1f8bf2315545737e462aaa30c5518a87e2fc8c55186182b9086186186230271de462a1fa3f210c550821860de42086186184f9082082186186188c09c9b84460a1f918a87effc8c555462a1f8bf00116f422a8c09caa115421860ae4218618610e462a1f9d7211542181f90861860de4208618618616e1118a87ea7c8455082082b9082082082185b84104460a1f84462a22302714ecdc84115420820ae4208208210e4208208208216e30c10410410411182086186230271de00115e8c3118139542086186188c09c77908aa102711e9dc0080fd08aa10272a84550820820de4204e49c841154208208210e31181396f211542081f908208208438c30c4604e7bc84550820820de4208208210e30c10411188c09c3ba9f21041154208208210e30c3041041118a9862302717eabc8455082082b90820820de42082082084f8c304104104104461861861821862302726e00115e8c30c30c30c30c30c30c304104104104111861861861861861861820861861861861861860861861861862102771e00175e8c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c104104104104104104001dde8c555421862302714e42186186230271ae46186182082186186186188c09cd7841108a982088c5444604e29cab8005af8047ff422aaa104550820820de4204e4fc8455082082b908208208213e3118139ef210455082082b908208208213e30c46181fa372115420820837908208208438c30411186188c09c53ab7211542081f8c30c304104111861861860861862302729eb7c8c54c30c30c304104104461861861860861861862302732ec1c8c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c304104104104460a1f8004af882088c4604e551861822302717e462a61860862302720e46186186182186188c09ca79082186186186186186186082186186186230274de461861861861861820861861861861861861820821861861861862302774e104104422a84104106f182082088c3043108138bf46e00351e0111fc4104462aaaa8c555462a1f8bf2315551862302711e462a1f97723155518a988c09c53918a986186230271de462a61861861862302726e462a1f800407a31555188c09c3b918a986188c09c6b90821861861862302723e46082186186186186188c09cbf9186182082086186186186186188c09cfb918a986186186182082082186186186186186186188c09d73908a87e0029fe844604e55082188c09c539082186186188c09c839186182086186186186230272fe462a61861820821861861861861862302744e461861861860820820861861861861861862302750e46082082086186186186186186186186186182082186186186186186186186188c09c00227c44621040fc47800eafa315551862302711e46186186230271ae461861861861862302726e46186186186182088c09ca79186186186186186182082188c09ce39086186186186186186186186082186186230274de462a2082186186186186186186186186082186186188c09d7f91861861861861861861861820861861861861861861861861860820821861861861862302700095f460a1f8410410446186186088410430c3118138ef36e00517e8c5518607e4618618610e4618618618616e461861861861861ce46186186186186186230272ce46186186186186186186186186188c09d0790821861861861861861861861861861861862302753e42082186186186186186186186186186186086188c09d679082082082186186186186186186186186186186182086186230276be42082082082086186186186186186186186186186186182086186188c09ddf8410410410410410410410410446186186186186186186082088c143f3ee005fde8455082082b90820820843908208208213e420820820820821ce4208208208208208208208af908208208208208208208208bb908208208208208208208208208237e420820820820820820820820820823ae4208208208208208208208208208208240e4208208208208208208208208208208208246e4208208208208208208208208208208208208208252e4208208208208208208208208208208208208208219579082082082082082082082082082082082082082082186197b841041041041041041041041041041041041041041041118618618618618618618618618618618618618618618618618618618618618208208223050fc00263c01f8f8820820884550813954208aa1041041bc8409c9f908aa1040fc84104106f210410410427c8409d2b90822a84104106f210410410410b71862302749e422a84103f21041041bc8410410410410cf186088c30c15d7f90822a8410410421c8410410410410cf186082088c30c30c3118138ef71e4208a986182082082088c30c30c30c30431181394f54e46186186186082082082082088c30c30c30c30c30c10c30c3118139df72e462a6186186186182082082082082088c30c30c30c30c30c30c10c30c30c30c4604e95c00237d18a98618618618618618618618618618208208208208208208223050fdd3841041041041041118aaa8c30c3118138bf231530c30c30c4604e47c8c30c30c30c31181391f230c30c30c30c30c311813967230c30c30c30c30c30c311813997230c30c30c30c30c30c30c30c3118139f7230c30c30c30c30c30c30c30c30c30c30c311813a87230c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c311813b77230c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c311813800467a31530c30410410410410410430c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c311813800707a30c30c30c30c30c30c30c10410410410410410430c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c31181380082788208208208208208208208208221045508208618439082082186185b90820820861861861fe420820821861861861897908208208618618618618a3908208218618618618618618bb90820820861861861861861861861863de42082082082082186186186186186186186186193f9082082082082086186186186186186186186186188c09d7390820820820820861861861861861861861861861861862302765e42082082082082086186186186186186186186186186186188c09daf90820820820820820820820861861861861861861861861861861861861862302700083f42082082082082082082082082186186186186186186186186186186186186186088c09c0023fd08208208208208208208208208208208218618618618618618618618618618618618618618608223027000a7f10410410410410410410410410410410410410410410410410410410442082082082082082082082082082082082082082082082082082082082082082082082082082082230c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c1041041041041041041041041041041041041041041041041041041041041041041041041000927801d0f00ddfe02edbc07c0f81d60f (by decide) (by decide) (by decide) (by decide +kernel)

private theorem piece10 : Works 4200000 7500000 2 1 2 1 2 247171506178 :=
  combine 90903018833 156268487345 (by decide) (by decide) piece8 piece9 (by decide)

private theorem piece11 : Works 4200000 7500000 2 1 2 0 1 249451055708 :=
  combine 2279549530 247171506178 (by decide) (by decide) piece7 piece10 (by decide)

private theorem block7 (k : ℕ) (hl : 4200000 ≤ k) (hu : 7500000 ≠ 0 → k ≤ 7500000) :
    rho k ≤ 1810/7254 :=
  from_tree 4200000 7500000 249451055708 k (by decide) hl hu piece11 (by decide)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece12 : Works 7500000 13500000 3 1 2 0 1 2293963352 :=
  checked 80 0x23155555555508aaaaaaaa1155555518aaaaaa439373fe422aaaaaaa84555555422aaaa8c55515c77908aaaaa115545723155551bcc3b4f21155555518aaaa8de462aaaa8c555462aa8ae35c8c555546f40e422aaaa8c555546f2a84555555422aaaa8c555422aa8ae35cb7a1f6ce001b7e005a7d18aaaaaaaa1155555508aaaaa31554571de67c84555555462aaaa8c555462a8c09c4790822a8c09c539df21155508aa1040fc8c09c7b908a87e77c0023fd08aaaaa1155518a87e2fc84555422a8409c4790822a8410c15c8409c93918aa3150fc53b2f2315555462aaa3150fc5f908aa10272a8c55515c93aa7000eff0034de8c555555462aaaa8c55515c77918aaaaa31181395462a1f8f721155518a87e2fd3b918aaaaa3155518a87e2fc8c555420862302714e462a1f98f231555188c09c3b9186182086230271de42086186186186182082186188c09cef844208a888c303f1ae0014be845554208aa102714e422a6088c30c15c77918608aa3150fc6bb3f0017ff462aaa3044604e5518a87e43c8c5518607e4618218379186182186188c09c839186186182186186188c09cb3918a87e00119e8c5518607e4618618210e4618618608216e46186186186182186230272ce1118287e11188c09c3b8004ffa31546181f908218618613e421861861861861ce10410410411186186210410571de0010fe8411542082082084f908208208208219e420820820820821ce42082082082082082089784104104104104104104110821861861861861861861861860823de001f9e8c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30410410410410410410410410410410006cfa30c420820ae5518618618618219e4218618618618618208228e104462a8c1044604e29c8c30c30430c31181391f23050fc208845508207e10446188409c4798f00094f0021be01437d08aaaaa1154204e5518a87e43c84555420822a8409c5f908208a888c09c6b918aa3040fc8c543f21eddc84555422a62302714e422a84103f182230c30572ae46182082230c30c30c31181390736e462a8431181388f230c30410c30c4604e47c84543f54e001d5e8c4604e551861862102717e4618618618618618222e462a208208208618618618618618618618618618618618618618209b7841044208aa1041041087210410410c30b7082082082082230c30411182186188409c6b9870008af002d1e8c5555518aaa8c55181388f21150fcbb918aaa8431181388f230c30410c30c10e721151118138a75de4608aa30c1043118138d7230c30430c30c4604e47c8c143f082082231530c3041044608618608608679c7000aaf422aaa11542081f918138f7210455082182b84462a1f957211542081f84104104461860821820867a172115551861820843918aa30c3044604e2fc8455181388f3bec3c00437c0139f80591f01991e84555555422aaaa8455515c77908aaaaa1155508aa302711e462aa8ae63c8c5555518aaa2b8ef67e422aaaa84555422a8409c47918a87e5dc84555422a62302714e422a84103f1822302724e462a8c543f14ed1c8455081395422a84103f088c09c87908aa104105708223040fcab908a982082088c10430c3118138ef39e462aaa30c4604e23c8c30430c30c11181391f21150fd5f80083fa315555462aaa3151118138a721150fcc7918aaa8c4604e1dc8c30c1118138bf230c30c10430c30c30430c3108139c721108607e23c00243d0822a8409caa11510446181f8d723155508a87e2fd538009d780308f422aaaa84555422a8c09c4790f2115550822a6210430c1bc83908aa10430c1bc8c09c93ad72315551861820de461861861860821ce4618618618618618618618208234e422a84303f082088c543f2ae00153e8c54c4604e5518618621040fc6b918618618618618618608a3908208208208208618618618618618618208618618618618618618608209db841108aa1041057082082082230c3041bcf380094fa10455082082b90820820de42082082084f90820820820820821fe42082082082082082089790820820820820820820822be4208208208208208208208208c7908208208208208208208208208237e42082082082082082082082082082082090f90820820820820820820820820820820820820824fe10410410410410410410410410410410410410410410410400473e8c5518a87e551862a8c30415c8c30c30c30430c4604e4dc8c543f53e462a8c30c30421c8c30c304309f23050fc223118138775ae422a84104306f210410410430c33c208223050fc2082230c30c30427dc7908aa1040fc84104106f210410410410b7186082082082082082210430c30c30c30c30c10457c00263c4422a8409caa10454c421860ae3bc8c30c104109f231530c30c30c3041041118287e6bc2231555088c09c3b9186086188409c6b91821861861860861861822be1108aa1040fc208221118207e23cd380056780146f00681e0203fd08aaaaaa845555508aaa8c543f17e55c8c5555518aaa8c543f17e46230272a8c3108207e29c8455082082b9181390f52e462aaa30c3118138a7210c30c30c3108207e47c2211510411188c09c3b9277ae422aaa1045518138a72104115104462a1f907210454c104111862302711e5bc8c555462a62102714e422a22302714e7dc00307c00e7fa315555462aaa3154604e23c8c3041118138bf23150fd2f918aaa8c54c4604e29c8c30c30c1044604e41c8c30c30c10430c30c30c30c10430c311813a3f21150fc00293d0862a8430c15c8c10c30c4604e35c8c30c30430c30c30c31181397f230c30c30410430c30c30c3044604e77c20822304110861860de3bc00373d1862a8c30c306f230c30c30c30c33c8410430c30c30c30c10c51c2082082082082231530c30c304104460a1f967000b7f1108aa10272a8454c110821860de41c8c30410421c8c30c30c30c30c30c30c3041041118287e89c2088c555462a6086230271ae462a61860821862302726e104110822a20820822315104461862102714e4fd1b80055f80157f0083fe8c555555462aaaa8455515c77918aaa845518a87e29c8c551862302711e46182186230271ae462a1fa5f2315461860ae461861820862302720e1044621040fc47ad721155518a9820843918aa30c3041bc84543f27e9bc004a3d08aa30272a8411542082183784462a1f96f21154208208610e10411188c09c3b9d72104550820820de30c10410411186086188409c6ba9721154208208378c104104104104461861861860821861860822eed3c223154604e551861862302717e421861861861821ce1041108aa104305708208208841044618208378ef49e00157e00823d08aaaaa3155508a87e2fc84555422a8409c47908a9822102717e420822a608223118138772ae462aaa30c1118138a721045518138a73ee00165e8455081395422a6210c0fc5f918a986082085b918618618608208223050fcb384461862a8c30c1043118138ef230c30c30c30c30c4604e53c2082210455082082b841044608208379b7000a4f00265e845555508aaa8c103f23151108a87e2fcd3918aaa8c4604e1dc8c30c30c109f231530410c30c30c3041147088410454c10410446082230c3108138a724e8dc002d3d18aaaaa31555188c09c3b908aa302711e6bc8c5508607e46186186230271ae460a1f8446082210c3041bc77b3f21155508aa30c0fc8c543f21e422a84103f082088c104106f30e422aaa11511186088409c5392723155518207e422a8c303f21154604e23cafa4700082f001ebe006dbc0164f804fbf01105e03b53c0d57f8298df (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece13 : Works 7500000 13500000 3 3 4 0 2 90875600658 :=
  checked 121 0x8c555555462aaaa8c555546f20e422aaaa8c555462aa8ae35c84555546f40e462aaaaaa315555462aa8ae3bc8455546088c09caa3150fc87918aa3043118138a7230c30c10c30c4604e47c8c543f57e462aaa1150fc5f80055fa315555462aaa1154204e23c87908aaa8455181388f21150fcbbb4700158f462aaaa8c555462a8c30c15c8c09c87918aaa2ba0f21155518aa302711e422a8410c306f210430c30c27c8c543f40e422a84103f2104104308708223050fc8c55181388f54e42230272a8c543f1ee001cbe84555422a8410415c8c09c87908aa1040fc84104106f088c09cd3908aa1041041bc84104104109f08208223150fd33908aa1040fc84104104109f182082082088c30c1118138bf5fe420822a8410410421c6082082082082230c30c10430c4604e47d9f918a888c09caa31510430c311813907230c10430c30c3108207e53c84115420820ae4604e49c0025bc0118fa115550822a8409c53908aa104105721041041bc8409cd3908aa104105721041041087182230273de422a84104106f182082230c0fccf908aa1040fc8410410421c6082082088410c30c4604e35d73908a986182082082082230c10430c30c30c1043118139975de461861861861861820820820820823ae1118aaa8411181388f231530410430c311813937210410c30c30c30c30c30c10430c30c30c4204e9bc2088410454c10442188c09c4796f000d9f0058fe8c5555518aaa84543f17e462aaa30c3108138a721045508138a73ee462aaa311813877230c30c30c4604e3bc8c30c10410c30c30c30c30c30c69c8c30c30410410c30c30c30c30c30c30c10410430c30c30c30c30c30c139f210411510442230270ee4fc00487d18aaa8411181388f210430c3118138d7230410c30c30c4604e47c8410c30c30c30c30c30c10410430c30c30c30c4204eadc20822115420820ae10410446186088c09c5fa0700115f422aaa1154604e23c843154208618610e4204e55c8455082082b8410446230270ee69c841154208208378c1041041118218621040fc6ba7f23154204e551860820de4218a8884543f1ae8fc004b7c01faf80a56f422aaaa8455081395422a1f90f21155508aa1040fc84104106f2102731e4208aa1041057182230c0fcb7918aa30c305723150fc938004f7a1155508aa1040fc8409c7b908a986188410410c21c9b918618608213e46186186186186182082088c143f38e462a8c30c30421c8c30c30c30c2dc8c143f23150fd4f800857a11542081f95461884104106f1ae462a61861861821ce46186186186082087f9186186186186186186186186186186186186186182082088c143f6be1118aa30c3057230c30c3087230c30c30c30c10c4604e53c8c143f23050fc223118138770008df00317e8c5518139546188c09c479186186186230271de46186186186186188409ca791861861861861861861861862104105741e46186186186186186186186186186186190f91861820861821861861861861861861861861861861861861861826de104104110822a84104106f210410410427c8410410410410430ff082082082082082088c30c30c1042dc00263c0119fa31555188c09c3b9186188c09c5391861862302717e46186186230271ae462a6186186186186230272ce462a61861861861861821862302738e462a61861861861861860861821862302744e462a2082086186186186186186182186186186186230275ce462a20820820861861861861861861861860861861861862302768e462a6186186182082082082086186186186186186186186082186186186186186230270008cf46186186186186186186186186186186186186186186186186082082082082082082186186186186186186182086186186186186186186188c09c003a7d186186186186186186082082082082086186186186186186186186186186186186186186186186186186182082082082082082186186186186186186186186086186186186186186186186188c09c004ebc41041041041041044208aa1041041bc84104104109f182082082082082082082082082088c30c30c30c30c30c30c30c3041041118287e95c002ffc02df78884555422a8c303f23150fc87908aa10c4604e23c8410c3118138bf230c10430c30c4604e47c8c543f71e4218aa30430c4604e2fc8c10430c3118138ef230c30c10c30c30c31181396723050fc8c543f00096f462a8c30c306f230c30c3087230c30c30410c33c8c30c30c30c30c30430c3118139af08223050fc2088c31181388f000baf4208aa10410410c27c8410410410430c39c8410410410430c30c45c8410410410410c30c30c315f082082082082082088c30c30c30c30c39c00387d08208208aa10410410427c841041041042dc8410410410410410ff21041041041041041044bc84104104104104104104115f082082082082082082082082088c30c30c30c30c30c30c304118f00133f1041108aaa84550820820de4204e49c845508207e4208208378c46181f9bf2115420820ae30c10446186186184f9e7231530c30c30c104104460a1f997230c30c30c30c30c30c30c30c104104104460a1fa87082088c55546230270ee46186186230271ae4208218618618618618618af9186186186186082082186186186186186186093384104462a8c303f230c30c30c27c20820822115420820ae104111820820de67dd7800a2f8029bf00dd9e04a3fc4 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece14 : Works 7500000 13500000 3 7 8 0 4 69381101655 :=
  checked 87 0x845555508aaa8c55515c6b918aaaaa31181395462a1f8f72315545741e462aaa10c5518a87e2fc8455082182b9182186186230271de462a1fa3f230c551860860de46186086230271ae461861860861862302726e460a1f918287e462a1f800487a3155508a87e2fc004b7d18aa10272a8c55182082b91820862302717e462a1fa0f231546081f91860860de46186086188c09c779186186186082186186188c09ccb918a87e0011fe8c55186182b9186186186085b91861861861860862302729e46186186186186186086188c09cd784460a1f84462a62302714e00195e8455082082b908208218439082082186185b841041041041041118618618621040fc8380046fa30c4604e55186186186185b90822a62302717e9bc00ae3d08aa30272a8c551861860de4604e49c843154218618610e420861861861861ce4204e99c845508207e4208618610e420861861861861ce104462a1faff211542081f9082082b908208218613e4208208218618678410410442230270eeffc8455082082b90820820de42082082084f9082082082082186188b84104104104462a2188c09c5f8004efa104115420820837908208208213e4208208208216e42082082082082087f908208208208208208208a38410410410410410411082186186186188c09c9b8007c7a30c304104104104104104104104104104420861861861861861861861860820861861861861861861861866ae00167e8c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c104104104104104104104104104104104104001dde8c555461862302714e42186186230271ae461861861821861861861862ee104422a84104106f08208223153118138a740e00189e016c3d08aa10272a84550820820de4204e49c8455082082b908208208213e3118139ef2115420820ae420820837908208208213e304111813ab72115420820ae4208208210e42082082084f8c1041044204ebfc84115420820ae42082082084f908208208208219e30410410446181fb8f2115420820ae42082082084f8c30c104104104461862302714ecbc8411542082082084f908208208208219e420820820820821ce4208208208208208208978410410410410446186186186082088c09ca78006cfa1045508208208439082082082085b908208208208208739082082082082082088b84104104104104104461861861861820821862302732e001bfe8c30c30c30c30c30c30c30c30c30c30c30c30c30c104104104104104104104104104100045f882088c4604e551861862302717e462a61860862302720e46186186186186188c09ca79186182082082186186186182186186186230274de462a61861861861861861820820821861861861861861861861861884103f7ae1041044208aa1041057182082082082230c30c108748e00361e01943c4104 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece15 : Works 7500000 13500000 2 1 2 3 8 86955620330 :=
  checked 126 0x2315555462aaa3150fc5f918aaa8c31181388f23150fcbb918aaa8c54c4604e29c8c54c30c3118138ef231530c30c30c31181393723150fc00203d18aaa8c4604e1dc8c54c30c4604e35c8c10c30c30c31181391f230c30c10c30c30c30c4604e5fc8c30c30c30c30c30c30c30c30c4604e7dc8c54c30c30c30c30c30c10c30c30c30c30c30c30c4204eb9c84550820820de4204e49c005b3d188c09caa3041118138a7230c30c30c311813907230c30c30c30c30c30c4604e5fc8c54c30c30c30c30c30c30c30c30c4604e89c8c30c30c30c30c30c10c30c30c30c30c30c4604ea1c8c30c30c30c10410410410c30c30c30c30c30c10430c10c30c30c30c30c30c3108207e00119e22115420820ae30446181f957001f1f462aaa30c4604e23c8430c30c4604e35c8430c30c30c30c4604e4dc8c30c30c30c30c31181394f210410430c30c30c30c30c3118139c7230410410410430c30c30c30c30430c30c4604e9bc8c54c30c30410410410c30c30c30c30c30c30c30c311813aff230c30c30c30c30c30c30c30c30c30410410410430c30c30c30c30c30c30c30c30c30c4604e0012be2082082088411530c10410446186086188c09c779ff0028af422a84103f210c30c4604e2fc8410c30c3118138ef210c30c30c30c4604e47c8410430c30c30c30c4604e59c8c10410c30c30c30c30c30c30c311813a0f230c30c30410c30c30c30c30c30c30c30c3044604ea7c8c30c30410410c30c30c30c30c30c30c30c304111813acf230c30c30c30410410430c30c30c30c30c30c30c30c3041044604ed7c8c30c30c30c30c10410410430c30c30c30c30c30c30c30c304104111813bbf230c30c30c30c30c30c30410410410c30c30c30c30c30c30c30c30c10410410c4604e00113e2082082082082082082082088c30c30c30c30c10410410411186186182086186186182086230273bee5c00f67d08aa1040fc84104106f210410410410b7210410410410410e72104104104104104111721041041041041041041147210410410410410410410410463c8410410410410410410410410411bf210410410410410410410410410411d721041041041041041041041041041041207210410410410410410410410410410410410430c30cabc8410410410410410410410410410410410410410410430c30c30c30ce1c8410410410410410410410410410410410410410410410c30c30c30c30cedc2082082082082082082082082082082082082082082082082082082230c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30410410410410410004778040bf1041041108aa10272a8410455082082082085b9081399f211542081f908208208439082082082085b9082082082082087390813b972115420820ae4208208210e42082082084f908208208208219e420820820820820820897908208208208208208208a391813800647a11542081f90820820de4208208210e42082082084f90820820820820873908208208208208208225e1044604e00167e84115420820ae420820837908208208439082082082085b9082082082082082088b841041118138004efa11542081f90820820de42082082084f9082082082085b90820820820820821fe4208208208208208208228e104104110813800647a115420820837908208208439082082082085b9082082082082087390820820820820821fe4208208208208208208208af8410410411082182b800737a10410411542082082084f9082082082085b90820820820820821fe42082082082082082089790820820820820820820822be10410410410442186186188c09c77800827a104550820820de42082082082086790820820820820821fe42082082082082082089790820820820820820820822be420820820820820820820822ee10410410410410442186186186186088c09ca78009f7a11542081f90820820de42082082084f8410410410410410410410411086186186186186186082086230273be00163e8455082082b908208208213e10410410410410410410410410442082086186186186186186082086186230274ae0016de8c54c30c30410410410410410410410410410410410410410411186186186186186182082186186186186186186182082086186186186230277de001d5e2082082082082088c55546186188c09c5f918a9861861862302723e46186186186188c09c8f9186186186186186188c09cb39186186186186186186188c09ccb9186186186186186186186186188c09cfb9186186186186186186186186186186186188c09d439186186186186186186186186186186186186186186186186188c09dbb9186186186186186186186186186186186186186186186186186186186186186188c09c00233d18a9861861861861861820821861860861861861861861861861861861861861861861861861861861861861861861861861861861884103f000e3f4618618618618618618618618618618618608208618618218618618618618618618618618618618618618618618618618618618618618618618618618618621041041bc00437c4104104104104104104104104111862a8c30c30421c8c30c30c1042dc8c30c30c30410410ff230c30c30c3041041044bc8c30c30c30410410410c51c8c30c30c30c10410430c30c5dc8c30c30c30c10410410430c30c30c4604e89c8c30c30c30c30c10410410410c30c30c30c30c4604eadc8c30c30c30c30c30410410410c30c30c30c30c30c4604eb9c8c30c30c30c30c30c30410410430c30c30c30c30c30c311813b2f230c30c30c30c30c30c30410410c30c30c30c30c30c30c30c4604ed7c8c30c30c30c30c30c30c30c30410410430c30c30c30c30c30c30c30c30c31181380041fa30c30c30c30c30c30c30c30c30c30410410430c30c30c30c30c30c30c30c30c30c4604e0011fe8c30c30c30c30c30c30c30c30c30c30c30c30410410410c30c30c30c30c30c30c30c30c30c30c31181380053fa30c30c30c30c30c30c30c30c30c30c30c30c30c30c30410410410c30c30c30c30c30c30c30c30c30c30c30c3044604e0017fe8c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30410410410c30c30c30c30c30c30c30c30c30c30c30c30c1041118138006bfa30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30410410410430c30c30c30c30c30c30c30c30c30c30c30c3041041044604e0020fe2082082082082082082082082082082082082082082082082082210455082082b90820820843908208208213e4208208208208208222e4208208208208208208228e420820820820820820820822ee4208208208208208208208208234e4208208208208208208208208208208f790820820820820820820820820820820903908208208208208208208208208208208208249e42082082082082082082082082082082082082093f841041041041041041041041041041041041041041041041041041041041041041041041041041044618618618618618618618618618208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208200124f00813e02fbbc0860f81a81f (by decide) (by decide) (by decide) (by decide +kernel)

private theorem piece16 : Works 7500000 13500000 2 1 2 2 4 156336721985 :=
  combine 69381101655 86955620330 (by decide) (by decide) piece14 piece15 (by decide)

private theorem piece17 : Works 7500000 13500000 2 1 2 1 2 247212322643 :=
  combine 90875600658 156336721985 (by decide) (by decide) piece13 piece16 (by decide)

private theorem piece18 : Works 7500000 13500000 2 1 2 0 1 249506285995 :=
  combine 2293963352 247212322643 (by decide) (by decide) piece12 piece17 (by decide)

private theorem block8 (k : ℕ) (hl : 7500000 ≤ k) (hu : 13500000 ≠ 0 → k ≤ 13500000) :
    rho k ≤ 1810/7254 :=
  from_tree 7500000 13500000 249506285995 k (by decide) hl hu piece18 (by decide)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece19 : Works 13500000 26000000 3 1 2 0 1 2311534776 :=
  checked 80 0x84555555555422aaaaaaa8c555555422aaaaa90e4dcff908aaaaaaaa1155555518aaaa8de47c84555555462aaaa8455515c77918aaaaa31554572115555462aa8ae3bd03bcf23155555518aaaa8de462aaaa8c555462aa8ae35c845555508aaaa8de41d4f908aaaaaa845555508aaa84543f17e422aaaa379ef23155555518aaaaa3155518aaa2b8d72de87c00273c00927801ebf422aaaaaaa84555555462aaaa8c55515c7799f2115555422aaa3150fc5f95422aaaa845554208aa1040fc5f908aa1040fc8409c7ba5f21155508aa30c0fc8409c7b918a87e77c0027fd08aaaaa3155518a87e2fc8c555462a8c09c4791862a8c30415c8c09c93918aaa84543f17ed1c8c5555508aaa8455081388f21e422aaa1154604e23c8455515cc7b5f00109f003dbe8c555555462aaaa8455515c77908aaaaa310813954208aa102714e57c84555422a84103f210271ee422a1f9df7fe462aaaa8c555422a1f8bf2315550821884103f17e422a84103f210271ee97c8c55546230270ee42086182088c09c77918608208208208618208618608d3844208a8820884303f20e00149e845554208aa102714e422a8410415c22302724e422a8410415c2082210c305730e461822a8c543f1ae00149e0076fd08aaa8c31181395462a1f90f231546181f91861820de461861820822302720e46186186182082082230272ce462a1f800467a11546181f918618618439186186186085b9082186186186182088c09cb3918287e460a1f844621040fc47800567a11542081f918208208613e460820821861861ce4618618208218618618608af9186186186082086186186186088c09cfb841041044618208210e001d3e8411542082082084f9082082082082087390820820820820821fe4208208208208208208228e1041041041041041041041041041044608208208218618618618208208208f78008bfa30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c104104104104104104104104104104104104104104104104104104001b3e845554208aa102714e4208a8822104305720e461860820820867918618618618208208208a3841118aa30c3118138a7230c30c3041044604e47c8c10410c30c30c30410430c4204e71c2088410454410411082082b94f000bdf002cde017c3d08aaaaa1155518a87e2fc84555422a8c09c47908a87e5dc84555422a84103f088409c8790822a8410415c2088c09cab918aa30c0fc8c543f21e00111e84555422a8410415c8c09c87908a882088409c6b908aa1040fc84104106f082082230c305743e422a8410415c2082082082210c30c10411081390752e422a8c11181388f230c30c30410c4204e47c844204e1dd6f800a9fa31082082b954618208210e4618618618608208222e462a618208208208208208218618618618618618618618208208209b7841044618aa30c30c3087230c30c30410b708223050fc2082082211542081f8410410446182082084f9e7000a0f002fbe8c5555518aaa8c55081388f211542081f918138f745e462aaa10c42081f8a7210430410c30410e7211542081f8411181392770e4618aa30c3041118138d7230c30c1041044604e47c8c30410410430c30c30c30c10410410c311813a6f08208221151041041041118608208208219e77c003cfd18aaa8c5518607e4604e3dc8c315460820ae1118a87e55c8455082082b84104104104420821860820867a5f211555088409c3b91820820843908aa10430c1087211081387731ed7c00483c017cf806dff01f0de84555555462aaaa8455515c77918aaaaa3155518aa102711e462aa8ae63c8c5555508aaa2b8ef67e462aaaa84555462a8c09c47918a87e5dc8c555422a84103f088409c87908aa10410570822302727e462aaa1150fc5fbdf21155508aa1040fc8c09c7b908aa1041041bc2088c09cab908aa1041041bc2082088c303f33e422a84104106f082082082082230c30410c10b74ee462aaa1044604e23c8c30c10410c30439c845444604e29d77800a77a315555462aaa3153118138a721045508138a73ee462aaa11181387721043044204e2fc8c30c30c10410410c30c304118f21045441118207e3bc00257d08aaa84543f21151118138a72115420820ae10446181f95723155508aa302711e43c00223c00c37803aef422aaa1150fcaa1155508aa102711e420822a2230271ae462a8409c47ac72115550822a8409c53908a8822302717e4208aa1041041bc2082230c10c1bce7918aa30c10c1bc8c09c93800557a1154204e550822a22102717e422a8410415c2082210430c308736e461860820820821ce4618618618618618208208208234e462a8c103f230c30430c30b708221150fd0f800897a1155508a9884104106f1de4618208210e4618618618618608208228e4618618608208208208208208618618618618618618618618208208208276e104462a8c30c15c8c30c30c10c2dc8c30c30c30410c30ff08208223041041bddf800b87a10455082082b908208208213e420820820820867908208208208208618625e4208208208208218618628e4208208208208208618618618634e4208208208208208208618618618618640e420820820820820820820861861861861861927908208208208208208208208218618618618618618655e10410410410410410410410410410410410410410410410410011c7a315462a1f954618aa30c3057210430c30c30411181393723150fd4f918aa10c30c3087230c30c30427c8c30c10410c30c30c3041044604e71c223108207e23c0023bd18aa30c3041bc8c30c30c10430cf230c30c30c30410c3117082082082230c30410427c00233d08aa1041057210410410410b7210410410410410e7082082082082082082082210410410c30c30410410457c002c3c4422a84103f210272a841151044604e35c8410411182182b8ef2104550820820de10410411186086186088c09c83a97231530c30c10410410410457c2231555188c09c3b908208608213e4618208208218618608208af84462a8c303f08208845441118207e35cf7800577801aaf0082fe028bfd18aaaaaa845555508aa10272a8c543f21e462aaa3150fc5fa8f2115555422aaa1154204e23c8791884103f2a8c10415c845508207e11181390f4be422aaa10c3041bc8410c30c10410cf230c30c30c30c30c30c10410410410410c30c10410410c30c3041041387210411510411088c09c3b957000e2f462aaa30c5508138a72104315104462a1f907211542081f8410411082082b98721155518a8820de462a22102714e6fc002f7c011e7a315555462aaa3154604e23c8410c3118138bf21154204e23d57918aaa8c5444604e29c8410410c1044604e41c8c30c30c30c10410410410c30410c30481c845444204e29c002abd1822a8c11181388f230c1041118138d7230c30c30410410410c4604e5fc8c30c30c30c30410410410c1118139df082088455082082b8410446086183799f000f9f4218aa10430c1bc8410410c30c30cf230c30410c30c30c30c1147230c30c10410430c30c30c30c1118139f7230c30c30c10410410c30c30c30c3041044604e9bc2082082082231530c10410410446182086186082087fa2700160f1108aaa841045508138bf21041151044604e3bc84115420820ae1041044618218379cf211542081f90820820de10410411186082186085ba97230c30c30c30c30c10410410410411d708223155518a986088409c6b918a8820860860821fe104110862a8430c30421c2082088454410446182083791f55e00167e0079bc02c27a3155555508aaaaa1155508a87e2fcab918aaa8c5518a87e29c8c551822302711e46186082230271ae422a1fa5f2315461820ae421861861822302720e461820821861860820862302732e1108aa1040fc2230c0fc93800517a1154204e550822a22302717e422a2082230c10c1bc8f918aa10c3041bc8455181388f31e00123e00703d18aa30272a8c31546186083784462a1f96f23154618618210e4618618608216e10442230270eea7c841154208208210e10410410410442182182084fa8f210455082082b908208208439082082082085b841041041041041041108208208218608218208208bb800527888c550813954218618210e420821861820821ce1041118aa30c3057082082088411510410442082083794f55e00161e0099bd18aaaaa1155518a87e2fc84555462a8c09c47908aa10430c1bc22302727e422a84104306f08208844204e1dcdf918aaa8410c106f21151118138a737e00191e841154204e5508aa1041057088c09c9390822a208221040fc83908208a882082088c10430c3118138ef3fe4618608208208208222e1118608aa30c30c1044604e3bc8430c30c30410431181394f0820884544104104111820820de59c0026bc00befa115555422aaa3150fc5f908aaa845444204e29c84115104461860ae41c84551821860de422a1f93f77e422aaa3108207e23c8430c104109f231530c10430c3041041147088410c54410410442082210c1041bc779ff000b0f462aaaa8c55542081f908a888c09c5398f231546081f9186082088409c6b908218618618208608225e110822a2082088c104106f29e00123e8c555462a84103f21150fc87908aa30c0fc208221041041bcc3908a888c09caa104110861820de3bc8455542081f918aa10c0fc844204e1dca3a2f00085f001f1e00797c01aa7805e7f014e3e04af3c10aef83340f (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece20 : Works 13500000 26000000 3 3 4 0 2 90878373956 :=
  checked 121 0x8c555555462aaaa8c555546f20e462aaaa8c5555518aaa2b8ef23155551bd0f918aaaaaa8c5555518aaa2b8ef231555186230272a8c543f21e462a8c3044604e29c8c30c30c10411181391f21150fd5f908aaa8455081388f21154604e23ce3800667a115555422aaa1045508138a721154604e23cef908aaa8c55081388f23150fcbb80041780199f462aaaa84555422a8430c15c8409c87918aaa2ba0f23155508aa102711e462a8c304306f230c10430c27c8c543f40e462a8c303f230c30c1087230c30c30410430c3fc2088c55181388f6ce46230272a8455081388f28e0020fe8c555462a8c30c15c8c09c87918aa30c0fc8c30c306f230c30c30c10430e72302753e422a8410c306f210c30c30c27c2082088c543f4ce4208aa1041041087210410410410b7082082082082210c3044204e2fdc790822a84104106f210410410410433c2082082082082082082210410c10430410e700085f462a2230272a8c54c10430c10cf210c30410c30c1043fc841045441118138ef7ee004d1e84555422a84103f230271ee422a8410c15c8410430c309f230273ae4208aa1041043087082088c09ccf908aa1040fc84104106f082082088c303f43e4208aa1041041bc8410410421c8410410410410cf082082082082088c1041044604e35c00237d0822a84104104109f210410410410433c2082082082082082082230c30c1041041043043108207e6bc00293d186182082082082082082082082210410410c30c30c30c30c10410410410c30410c30412c700095f1118aaa8c11181388f231510c1041043108207e53c8c30c10410410410410c30c10410430c1048dc20884115420820ae10410446088409c479ef000e5f0079de8c5555508aaa8455081388f21e4208aaa8c304106f21045444604e2fcf7918aaa8c4604e1dc8410430c3042dc8430c30c10410410c30c30410469c8c30c30c30c30410410410410410410c30c10410410430c30c304104139f210454410411188c09c3b9570011df462aaa3044604e23c8c1041044604e35c8c30410410c31181391f230c10410410410410430c30410410430c30c3049fc20822104550820820de104104104110820860843a4700116f462aaa3154604e23c8c1154618218610e4204e55c8c55186182b918618618208619e10446081fa4f211542081f90820860de1041041044608608210e9fc84555422a2083791820820de4608aa30430c1bc84543f2aec1c0056fc0214f80beaf422aaaa84555422a84103f210271ee462a1f9df21155508aa102711e422a8410415c8409c8790822a84104106f082230272de462a1f800447a115550822a8409c5390822a8410410421c8409cab908aa1041041bc2088409cab90822a84104106f0820822302733e422a84103f210410410427c208208221040fd27918aa10c305723150fc938009b7a1154204e550822a8410410421c8409cab908208a882210271de4208aa1041041bc20822302730e420822a8410410421c2082082230c30c108748e422a84104106f210410410427c2082082088c30c10430c2dd87918618618208208208208208bb918aa30c30c3087230c30c3044604e3bc221150fd43800ee7a1155508208aa102717e422a84104106f088409c9f908aa1040fc84104106f08221040fceb90822a8410415c84104104109f082088c30c306f4fe420822a8410410421c2082082088c30c30c10430cf54e4208a98208208208208228e46186186186186186186186186186186182082082082082098784462a8430c15c8430c30c21c8410430c30c30c11181394f230c10410430c30c30c1044604e6bc2088454442081f8bf000baf00543e8c5518139546188c09c4791861861862104104108729e4618618618618608222e4618618618618618618618208234e46186186186186186186186186082082090f91861861861861861861861861861861861861861861820820820826de104104111862a8c30c306f230c30c30c27c8c30c30c30c30c10ff230c30c30c30c30c1041147082082082082082230c30410410b7000c3f004ade8c55542230270ee420822302714e42082088c09c5f9082082188c09c6b918a882082186182188c09cb3918a882082082182186186188c09ce3918a882082082082082186186186188c09d13918a882082082082082082082186186186186186188c09d73918a986082082082082082082082186086186186186186188c09da3918a886186186186186182082082082082082082082186186186186186186186188c09c00233d08208208208208208208208208208208208208208208218618618618608208208208208208208208208618218618618618618618618618621027000e9f461861861861861861861861861861860820820820820820820820820820820820820820820820821861861861861860820820820820820820820820861821861861861861861861861861862104105700140f1041041041041041108208aa1041041bc841041041042dc8410410410410439c8410410410410410410451c2082082082082082082082082082082082088410430c30c30c30c30c10410410410481c0046bc030ff888c555462a844604e1dc8c543f28e462a8c11181388f23041044604e2fc8c30c30410411181391f23150fdc791822a8c3041118138bf230c3041044604e3bc8c30c30c1041041044604e59c8410410c30c30c30c30c10410410410c3044604ea1c8c543f000dff462a8c30c306f230c30c3087230c30c30c30433c8410430c30c30c30c1041118139af230c10410c30c30c30c30c3041041044604e8fc8c30c30c10410430c30c30c30c30c104104104311813acf23050fc2088c31082082b8bf00166f4618aa30c30c30427c8c30c30c30410439c8c30c30c30410430c45c8c30c30c30c30410430c315f230c30c30c30c30410410c30c30c6fc2082082082082088c30c30c10410439c0046fd0822a8410410410c2dc8410410410430c39c8410410410410c30c45c8410410410410410c30c315f210410410410410430c30c30c63c2082082082082082082082082088430c30c30c30c304104104118f00145f1041108aa10272a845508207e4204e3dc841154208208210e11081396f21041151041044604e47c84550820820de1041041108207e6dc84550820820de4208208210e10410410411086186188c09c6bb2f211542081f90820820de10410410410410446082086186186182082088c09cd7800407a30c30c30c30c30c3041041041041041041237082088c55546230270ee42086186084f91820820820861861820822be420820820821860820820820821861860820824ce1041108aa10c0fc8410c30c109f230c30c30410c30c30c11181399723050fc20822104115104104111820820de5fc002c3c00bff803a7f01281e06257c4 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece21 : Works 13500000 26000000 3 7 8 0 4 69412803155 :=
  checked 87 0x8c5555518aaa8c55515c6b918aaaaa11181395462a1f8f72115545741e462aaa3045518a87e2fc8c551822302711e46182082088c09c77918a87e9dc8c3154618608379186182088c09c6b9186186186082088c09c9b9082082186186186186082082082188c09d1384422a1f80061fa1155508aa302711e43c005c7d18aa30272a8c55186182b91860822302717e462a1fa0f231546181f91861820de46186182088c09c779186186186186082082088c09ccb918a87e0011fe8c55186182b9186186186185b90821861861861822302729e42082086186186186182088c09cd79186186082082082186186186186082082230274de104462a6210410571ae0022de8c55186182b918618208439186186082085b918618618618208208618a391861861861820821861862be1041041041044618618608216e001b9e8c31082082b954618618608216e420862a2210271aeadc00d73d18aa30272a84550820860de4604e49c841154208218610e460820821861861ce4604e99c8c5518207e4618208610e461820821861861ce4618618208218618618628e4618618618608208218618618608df918a87e00189e8c5518607e461860ae46186182084f918618618208219e4618618618608208218618af8410411188c09c3b80056fa315461860ae461861837918618618613e4618618618608208222e4618618618618608208618af841041041118a8822302717e00197e8455082082b90820820843908208208208219e420820820820821ce4208208208208208208978410410410410410410410442082082186186087f80075fa1041154208208210e42082082084f908208208208208739082082082082082088b908208208208208208208208bb908208208208208208208208231e104104104104104104104104104104104460820820820820820821861861820820820820821861860820826ae00347e8c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c304104104104104104104104104104104104104104104104104104104104104104001dde8c5554618621040fc5f918618618213e420820861861861861820822ee46186186186186186186186186186082082082082082082082082082186186182082082082082186186186186186182082082000caf1108aa10430c1bc8430c30c309f082088c54c106f4fe00345e020fbd08aa30272a84550821860de4604e49c8455086182b908218618613e42086186186186790813acf2115420860ae420861837908218618613e104111813ab72115420820ae42082086184f908208208618619e104104111813b47211542081f9082082084390820820820861861fe4208208208218618622e10410410442230270ee0013be8455082082b9082082082085b90820820820820873908208208208208218625e10410410410411082088c09c538005afa10411542082083790820820820820821fe420820820820820820897908208208208208208208a3841041041041041041041041118a882082086186088c09cb3800807a11542081f908208208439082082082085b908208208208208208225e4208208208208208208208af8410410410410410410410410411082082082086182082188c09ccb800887a30c30c30c30c10410410410410410410410410410410410410410410410410410410400117e208221118139542082188c09c5f918a882186188c09c8390820820861861862102729e4218618208208208208218618618618608246e462a208208208208208618618208208208208218218618618618208270e104104422a84103f210410c30870820820820822304104108758e0035fe01d53c4104 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece22 : Works 13500000 26000000 3 15 16 0 8 39861604097 :=
  checked 94 0x8c5555518aaa8c543f17e462aaa30c4604e23c8455081388f38e462aaa3153118138a7231530c30c42081f907231530c30c30c31082082b9672115420820ae420820837908139a7000b6f462aaa311813877231530c3118138d7230c30c30c30c4204e47c8c30c30c30c30c30c31082082b9af210410c30430c30c30c30c30c3046fc8c54410410410430c10c30c30c30c30c30c30c10412af21041151041044604e47c0058fd188c09caa30c3118138a7230c30c30c311813907210430c30c30c30c30c4204e5fc8c54410430c30c30c30c30c30c30c420820837a6f210410410430c30430c30c30c30c30c30c10493c8410430c30c30c30410410410410410410410c30c30c30c30c30c30c30c30410400105e2211542081f908208208438410410442081fa3700205f462aaa1044604e23c841041044604e35c8410410410410c4604e4dc8410410410410c31181394f230c10410410410410c30c3118139c7230c30c30410410410410410410c30c30c4604e9bc8c54430c30c30c10410410410410410c30c30c30c311813aff210410410410410410410410430c30c30c10410410410410410c30c10c30c30c30c30c4604e0012be20820820884104550820820de42082082084f8410410410410446186182088c09c77bbf002c2f462a8c103f23041044604e2fc8c3041041118138ef23041041041044604e47c8c3041041041041044604e59c8c30c304104104104104104104111813a0f230c30c30c30410410410410410410410410c4604ea7c8c30c30c30c30410410410410410410410410c311813acf230c30c30c30c30c30c10410410410410410410410430c3044604ed7c8c30c30c30c30c30c30c30c10410410410410410410410c30c104111813bbf230c30c30c30c30c30c30c30c30c10410410410410410410410430c3041041044604e00113e8410410410410410410c30c30c30c30c30c30c30c30c30c30c30c30c30c10410410410410410410410410c30c30c3041041041118138006bf882082082082082082082088c3041041041041041041041118618618608208208218608621040fcfbbaf004bcf462a8c303f230c30c1bc8c30c30c30c2dc8c30c30c30c30c39c8c30c30c30c30c30c45c8c30c30c30c30c30c30c51c8c30c30c30c30c30c30c30c318f230c30c30c30c30c30c30c30c30c6fc8c30c30c30c30c30c30c30c30c30c75c8c30c30c30c30c30c30c30c30c30c30c81c8c30c30c30c30c30c30c30c30c30c30c30c10410412af210430c30c30c30c30c30c30c30c30c30c30c30c30c3041041041043387210410c30c30c30c30c30c30c30c30c30c30c30c30c30410410410410c33b7210410410c30c30c30c30c30c30c30c30c30c30c30c30c30c10410410410430c30c0010be8410410410410c30c30c30c30c30c30c30c30c30c30c30c30c30c10410410410430c30c300048f882082082082082082082082082082082082082082082082082088c30c30c30c30c30c30c30c30c30c30c30c30c30c30c3041041041041041041041041040011de014cfc4104104 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece23 : Works 13500000 26000000 2 1 2 4 16 47044499113 :=
  checked 154 0x8455081395422a8410415c8410410410c2dc8c09cf7908aa104105721041041087210410410c30b7210410410410c30c30c4bc8c09dfb908aa104105721041041bc8410410421c8410410410c2dc8410410410430c30c45c2088409c00253d08aa1040fc8410415c84104106f21041041087210410410410c33c8410410410430c30c30c51c208221027000adf422a8410415c8410410421c841041041042dc8410410410410c39c8410410410410c30c45c208208223027000acf4208aa10410410427c8410410410410439c8410410410410410ff210410410410410430c3147210410410410410410c30c3177082082082088c09c003afd08aa1041041bc8410410410410439c8410410410410410445c8410410410410410430c51c8410410410410410410c30c318f082082082082088c30415c003d3d08aa1041057210410410427c8410410410410cf210410410410410411172104104104104104104114708208208208208208208223041041044604e3bc003cbd0822a84104106f210410410410b7210410410410433c8410410410410410ff21041041041041041117210410410410410410410457c84104104104104104104104118f082082082082082082082082082088c10410410410431181394f00175f422a8410415c8410410421c841041041042dc8410410410410cf21041041041041043fc8410410410410410410451c84104104104104104104104118f21041041041041041041041041046fc2082082082082082082082082082082210410410410410410c30c1044604e77c006bfd08aa1040fc8410415c84104106f210410410427c841041041042dc8410410410410410445c8410410410410410410451c84104104104104104104104118f21041041041041041041041041046fc8410410410410410410410410410411ef082082082082082082082082082082082230c30c10410410410410c30c104104111813a570020bf4208aa1041057082082082082082082082082082082082082082082082082230c30c30c30c30c30c30c10410410410410410430c30410410410c30c4604efbc003f7c41041041041041118aaa8c30c3118138bf231530c30c30c4604e47c8c30c30c30c31181391f230c30c30c30c30c311813967230c30c30c30c30c30c311813997230c30c30c30c30c30c30c30c3118139f7230c30c30c30c30c30c30c30c30c30c30c31082082bab7230c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c3108208208208219e00107e8c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c100042fa31510c30c30c30c10430c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c304104001b3e8410410410410410410c30c30c30410430c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30410410007ef882082082082082082082082082230c5518618618439186186186185b91861861861861861fe461861861861861860897918618618618618618208a3918618618618618618208208bb9186186186186186186182082082088c09d139186186186186186186186182082082082082088c09d5b9186186186186186186186186082082082082082088c09d7391861861861861861861861860820820820820820820822302765e46186186186186186186186186082082082082082082082088c09daf91861861861861861861861861861861820820820820820820820820820822302700083f46186186186186186186186186186186186082082082082082082082082082082088c09c0023fd18618618618618618618618618618618618618618618608208208208208208208208208208218623027000a7f42086186186186186186186186186186186186186186186186182082082082082082082082082082082086186188c09c002ffd08208208208618618618618618618618618618618618618618618618618608208208208208208208208208208208218618618623027000d7f42082082082082082082082082082086186186186186186186186186186186186186186186186186182082082082082082082082082082082186186186182088c09c0041fd186186186186186186186082082082082082082082082082082186186186186186186186186186186186186186186186186186182082082082082082082082082082082082186186186182082088c09c00503d186186186186186186186186186186186186082082082082082082082082082082186186186186186186186186186186186186186186186186186182082082082082082082082082082082082086186186186082082088c09c00593c4104104104104104104104104104104104104104104104104422a8410415c8410410421c8410410410410cf210410410410410e72104104104104104111721041041041041041044bc841041041041041041041045dc8410410410410410410410410411bf21041041041041041041041041041047bc84104104104104104104104104104104121f210410410410410410410410410410410410493c8410410410410410410410410410410410410499c84104104104104104104104104104104104104104a5c84104104104104104104104104104104104104104104b1c84104104104104104104104104104104104104104104104130f21041041041041041041041041041041041041041041041041041357210410410410410410410410410410410410410410410410410410413872104104104104104104104104104104104104104104104104104104104e7c8410410410410410410410410410410410410410410410410410410410410410400105e84104104104104104104104104104104104104104104104104104104104104104104100045f882082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082088410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410400249e01fcfc0947781761f (by decide) (by decide) (by decide) (by decide +kernel)

private theorem piece24 : Works 13500000 26000000 2 1 2 3 8 86906103210 :=
  combine 39861604097 47044499113 (by decide) (by decide) piece22 piece23 (by decide)

private theorem piece25 : Works 13500000 26000000 2 1 2 2 4 156318906365 :=
  combine 69412803155 86906103210 (by decide) (by decide) piece21 piece24 (by decide)

private theorem piece26 : Works 13500000 26000000 2 1 2 1 2 247197280321 :=
  combine 90878373956 156318906365 (by decide) (by decide) piece20 piece25 (by decide)

private theorem piece27 : Works 13500000 26000000 2 1 2 0 1 249508815097 :=
  combine 2311534776 247197280321 (by decide) (by decide) piece19 piece26 (by decide)

private theorem block9 (k : ℕ) (hl : 13500000 ≤ k) (hu : 26000000 ≠ 0 → k ≤ 26000000) :
    rho k ≤ 1810/7254 :=
  from_tree 13500000 26000000 249508815097 k (by decide) hl hu piece27 (by decide)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece28 : Works 26000000 52000000 5 1 2 0 1 1418226 :=
  checked 12 0x8c555555555422aaaaaaa84555555422aaaa3791f23155555508aaaaaa4393768e422aaaaaaa8c555555462aaaa3791f21155555508aaaaa11554571de462aaaa84555546f2115555422aa8ae422aaaa3798756e0011fe8c555555422aaaaa90e462aaaaaa315555422aaa1150fc5f9572115555422aaa3150fc5f918aaaa8de7bc0020fd18aaaaaa845555508aaa84543f17e462aaaa379ef23155555518aaaaa115555422aaa3150fc5f9573dea7c002b3c00b6f80250f (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece29 : Works 26000000 52000000 3 1 2 1 3 2276436215 :=
  checked 88 0x2315555555422aaaaaa115555422aa8ae3bc8c5555518aaaa8de41d67908aaaaaa845555508aaa2b8ef2115555422a8409caa1150fc87918aaa8c543f17ea3c845555508aaa841154204e29c8c543f31e422aaa1045444604e2fc845508207e10446181f93f231542081f918138f778e422aaa11542181f908138f7211554573ee0020de845555518aaa8c55515c6b908aaa8c55181388f230c55186082b908a87e4fc84555422a8409c4790f75e422aaaa844204e5518aa302711e51c8c555462a8c09c47918aaa2b98f72e00241e00b23d08aaaaaa845555508aaa84543f17e55c84555422a1f95422aaa1108207e23c845508607e4604e3dd17918aaa845518607e4204e3dc84543f3be0014de845555508aaa8455081388f21e4208aaa8c304106f21045444604e2fcf7918aaa8c4604e1dc8410c30c1042dc8c30410410410410c30c10410469c8c30c30c30410410410410410410430c30410410410410430c30c10410413cf210454410411088c09c3b95700123f422aaa10c5508138a72115421860ae111813927211542082083784104110822102711e7bc8c5444204e55088409c3b95f000c2f004e9e8c55555086230272a8c543f21e462aaa11181387721043118138a7210410c104111813907210410410c30410431181396721045508138a7000aaf422a844604e1dc841041118138bf210410410c4604e3bc8410410410410c1044604e59c8c30c30c30c30c10410410410410c30c1041044604eadc8410410410c30c30c30c30c30c30c10410410410410410c30410410c310813bef088454410446181f8ef00192f462a84103f230c1041118138d7230c1041041044604e47c8c30c30410410410410c4604e65c8c30c30c30c1041041041043044604e7dc8410430c30c30c30c30c30c10410410410410c104111813aff0820822115420820ae1041044618218610e73c00627d0822a8410430c309f210410c30c30c30e7210410c30c30c30c3fc8410410c30c30c30c30c51c8410410c30c30c30c30c30c5dc8410410410c30c30c30c30c30c30475c2082082082082082082082082088c30c30c30c30c30410410410410411ef00185f461861861820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820800367d08aaa845508207e4204e3dc8455082082b90820820de1108139bf2115420820ae104111813957211542082083784104104420860ae73c845508207e4208208378410410410446082086186088c09c8fb2f230c304104104104104114708223155518a9862302717e420820860821884103f26e4608208208208618208618208c7841108aa10410c1bc2082088c10415cdb80066780251f011e1e8c5555518aaa8c543f17e462aaa1154604e23c84543f2ee422aaa31546181f918618608613e4604e6fc8c315461860ae104462a1f96f23155518aa302711e422a8409c479c7000b8f462aaa315461860ae4604e43c845508618618438411081396f211542081f90820860de104104462a22302714e9bc84550820820de42082082084f841041041041041108208208608219ee1c8c555460820ae420821861820821ce4208a882210271aeb9c0063fd08aa10272a8455082082b9081390f21045441108138d7210455082082084384104461860ae73c841045441041044618618210e65c8c30c10410410410445c8c54c30430c30c30c30c30c30c30c30c30c30c104104104104104136f082088c3154618618610e4618618608216e42186186186082088c09ca79186082082082186186186186082082088c09d2b918287e104104110822a8410415c20820820820884304104109f4be00251e00aabd08aaaaa1155508a87e2fc8455081395422a221040fc5f908aa30c0fc8409c7baaf21155508aa1040fc539082082b90820860820820873908aa30c0fc2088c543f27e00107e844604e55082186088c09c6b918a882186082088c09c9b9186182082082082082086182082082186091b841041108aa1041057082082082082082210c10410410433d5380087fa3155518aa30c0fc8c543f21e4618aa30c1057210430c3041044204e47c844204e1dd5f908aa30c3057210c30c30427c2082082088410c10410410cf61e422aaa11542081f918138f721045441108138d721041041118608618208219e5fc84550820820843908a888409c539bf000c0f00383e00ff3c04bdf815f5f422aaaaaa315555422aaaa379072315555462aaa3154204e23c8455515cc7908aaaaa1155518a87e2fcabba72315555462aaa1154604e23c8c55515cc7918aaa8c5518607e4618218610e4204e69c8c55182082b918618608618619e1118a87e8dc8c555422a8409c4790f000b7f462aaa31546181f918138f72315461860837918618608213e1118a87e87c8c551861860de10410446230270ee75c841154208208378410410410410411086186082085babf231555082082b918a8860821820821fe422a2088c09c5fae700176f422aaa1150fcaa1155508a8820de4208a888409c5f9d723155518207e4208608210e4208208618208208618208208c7908a882088c103f1de0010fe84555462a1f918aa30410572302721e462a8c30415c8c30c10c21c223154204e23d1f908aaa8454415c8c55181388f31e00185e006efc02287a115555422aaa1154204e23c84543f2ee422aaa1045518138a72115420820ae1044604e4fc8c55081388f68e422a8409caa1151118138a7211542081f9082082b841044604e6fc84104544104104104461822302714e79c8c55186088c09c53918a87e5dc00387d08aaa8455081388f211542081f90820820de4204e63c84550820820de10411181396f211542082083784104111813987211542081f9082082084384104104110821861843a972115420820837908208208213e10410410410442082186186182088c09ca7bd7230c30c30410410410410410411a7231546081f9186182082230271de42086186186182082082188c09cd7844208a888c09c5f80049780271f422aaa1154204e23c841154208208379081393f2115420820ae1044204e4fc84104544104111861860de59c841154208208378410410446186182084fa2f230c30c1041041041041147210410c30c30c30c30c30c30c30c30c30c30c30c30c10410410410410413b70822315461860ae46186186088c09c779086186186082088c09c9b841041108a882082210430c1bc9b8004f780252f4608aa3041057230c10410427c8c30c10410410cf230c30c10410410410c4bc8c30c10410410410430c51c8c30c30c10410410410c30c30c69c8c30c30c30410410410430c30c30c30c81c8c30c30c30c10410410410430c30c30c30c324f230c30c30c30c30410410410410c30c30c30c30c30cabc8c30c30c30c30c30410410410410410430c30c30c30c30c30cc9c8c30c30c30c30c30c10410410410410430c30c30c30c30c30c30cd5c8c30c30c30c30c30c30c30c30c30410410410410410c30c30c30c30c30c30c30c30c3040011de8c30c30c30c30c30c30c30c30c30c30c30410410410410430c30c30c30c30c30c30c30c30c10410004ef8820820820820820820820820820820820820820820801127d18aaa8c543f2a8c5518139542088c09c479082082082182088c09c9b908aa102711eddc8c55542082088c09c5f9082082188c09c6b9186182082082082186182188409ce38442088c303f14e00145e8c551861820de461861861822302720e46186186186082088c09ca79082186186186186082082088c09ce38410410442082082230c10c30427ca780075fa315461860ae4618618618616e461861861860821ce461861861861860820897918618618618618618208208618d384104104104104104110861861860820820820822be0021fe221155508aa1040fc8c09c7b908a882088c09c6b908aa1040fc84104106f08208223044604e23d2b908aa1041041bc2082082082082230c10410c10433d5390822a84104106f08208208208208208241e1108aaa84544106f210c30410427c8c30c10410430c104104115f088c5518607e42086182230271ae104422a84103f0820884103f2aed5c0036bc0114780585f020bbe84555555422aaaa84555422a1f8bf231554573ae422aaaa84555422a1f8bf21155508aa102711e422a22302714e462a1fa4723155508aaa2b8d700098f422aaa1150fcaa1155508a888409c53918aa302711e77c841154204e5508aa1041057088c303f27e4208a88208216e462a8c103f230c10c308723150fcdf8004efa1155508aa10410572102721e420820837918618208208219e4208208208208618618208208208208208218618618618208208208270e461822a208223040fc8f800817a315551862a8409c53908218aa30c10c30c10b7230c10410c30c11181393721150fd8b918aa3040fc8c30c10c30c2dc20822104105749e422aaa1151118138a7210454410427c8455086182b908a87e49d9f800a4780366f422aaaa8c555462a8c09c4790821860843908aa1040fc22302721ebdc8c555462a62302714e420820861860867918a88208218608208208208218618208243e4208a882088409c7780057fa3118139546088c09c47918a982082230271de42082086182082082188c09cbf908208208618608208208618621040fcfb84104422a8410415c84104106f08208208223041108138a756e00253e844604e55082088c09c539182082082088c09c839186182082082082086230272fe46186186082082082082086182230273ee46186186186182082082082082186082088c09d379186082082082082186186186186186186182082082082082082186082082088c09c0021bc4104104110822a8410410421c2082082082082230c3041043041043fd8380113f8884551813954208aa1041043087230272ae422a84103f21041041bc2082230273ae422a84104106f082082082088c3044604e29d27908aa1041041bc8410410421c2082082082082230c10410c4604e3bdbb918618618608208208208208208208eb84110822aaa31530c10427c8c54410c30410410ff230c30c30c30c30c30c30c10410410410410410c30410410410410c30c1041041000417882210c55086186084391820821861822302723e1041108a882082088c54410421cb38004278016ff00611e01eafd08aaaaaa845555508aa10272a8c543f21e69c8c5555518aaa84543f17e462aaa1044204e23c8c5443041042dc845508207e11181390f64e462aaa1044604e23c8410410c30c42081f91f230c10410410410c10c10457c2210410446181f8d70009ef422a8409caa1151118138a7211542081f841044604e4fc8411510410411186088c09c5399f2315550820820de422a22302714e6fc00347c010dfa315462a1f954618aa30c3041bc8430c30c30c1044604e4dc8c543f56e462a8c30c30c21c8430c30c1042dc8c30c30410410c30c30c1041044604e7dc221108207e23c0025fd1862a8c30c30421c8c30c30c30410c39c8c30c30c30c10430c312f082082082230c10410427c00263d08aa1040fc8410410421c2082082082082082082082088c54410410430c304104104118f00091f1108aaa8455082082b9082082b93f23041041087230c30c10410410e7230c30c30c30c30c30c30c30c30c30c30c30410410410410410410410410410430c30c10410410410410410c30c30c30410410410410006b7882231546188c09c4791861861820822302723e42082186186186082082188409cd784104422a2082082088c104106f2ce0017be00883c02437a315555422aaa11554571ae422aaa3154604e23c84551821860de4618208618216e422a1fa1f23154618218378410442081f98721108207e551820820de462a8c304306f21150fc9faa7000faf422aaa11542081f918138f72115420820ae1044604e4fc8455082082b841041118207e61c841045508208208438410410410411182082086085babf211542081f841041041041041044208618618618208208218608208dfb97088411181395420821861884103f20e4208208208208608222e1041108aa10430c1bc208208221041044618208379074fe00181e008d7d18aaaaa3155508a87e2fc84555422a8409c47908a8822102717e422a2082088c30c15c8f908aa30c1108138a721151108138a73be00151e8455542210270ee420822a2230c0fc77918208208213e462a2186182082082088c143f32e1108218aa30c10430c30b70820822115104104110820820de53d938007ffa115555422aaa1151041bc8c544422a1f8bf3ae462aaa311813877210430c10427c8410410430c10c104112f088410454410410446082083797f0009af462aaa31546081f9088c09c3b947211542181f9182186188c09c6b841108a8820884304106f23ec7c84555422a8c303f230271ee422a84103f0820884104106f30e422a8c09caa1151041087231542081f908aa30c0fc844604e1dca3a1772e001b9e00627c014478047df00ffbe03c33c0d9af830b6f (by decide) (by decide) (by decide) (by decide +kernel)

private theorem piece30 : Works 26000000 52000000 3 1 2 0 1 2277854441 :=
  combine 1418226 2276436215 (by decide) (by decide) piece28 piece29 (by decide)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece31 : Works 26000000 52000000 3 3 4 0 2 90861249558 :=
  checked 121 0x2315555555462aaaaaa1155551bc8f918aaaaaa8c5555508aaa84543f17e55c845555508aaa84543f17e462aa8ae75c00203d18aaaaaa845555508aaa84543f17e55c8c5555518a988c09caa1150fc93918aaa8c54c1118138bf210410c30410c10e721151108138a763e422aaa11081387721041151118138d723154604e23d578007dfa115555422aaa1154204e23c8c543f2ee422aaa1151108138a7211542081f8411181392721154604e23d97918aaa8c55081388f2115545731e001c7e008dbd18aaaaaa84555422a8c11181388f23150fcaf908aaa2ba5f23155518aa102711e462a8c3044604e29c8c30c1044604e35c8c543f4ee462a8c303f230c30c1087230c30c30c104111813937210c30c30c30c10410411181399723050fc845508207e29c002d7d08aaa8c42081f88f21045518138a73be002efe8c555462a8c30c15c8c543f24e462a8c303f230c30c1bc8430c30c30c11181391f23150fd77908aa10430c1bc8410430c309f210410c30c30c30e7230410410c30c30c304114708221150fc0025bd1862a8c30c30421c8c30c30c1042dc8c30c30c30410430ff082082082088430c10421c00233d0822a8410c306f210410430c30c33c8410410430c30c30ff210410430c30c30c30c4bc2082082082082082210410c30c10410e7000cff462a2210410572a8c54c30c10410cf210430c3041041043fc8430c5441118a87e41c0021fc019ffa1155518aa1040fc8409c7b908aa1041057230c10430c27c8c09ceb91862a8c30c10421c8c30c30410430c39c8c30c30c30410c30c312f088c543f7de462a8c303f230c3041bc8c30c30410430cf230c30c30c10410c30c4bc208223154604e23c00247d0822a8410c306f210c30c3087210410c30c30c33c2082082082082230c1041108138d70008df422a8410410421c841041041042dc8410410410410439c8410410410410410445c2082082082082082082082082088410c30c10410430c104115f000eaf422a84103f21041041087210410410427c8410410410410410445c2082082082082082082082082082082088c10410410410410410c30410410410410c30c104104b1c0042fc4422aaa30c42081f8a7231510c30c3041043fc8c30c30c10410410410410c30c3041041048dc20884315461860ae104104462a208379cf000daf00a3be845555508aa10272a841151108138bf23154204e23d23908aaa8455081388f210442181f8a72104115104110861860843967230c551861821843918139570009df422aaa11511082082b8d7230c30410410b7210410c30c30c30c30410410411a7231510410c30c30c10410410410410410430c30c30c30c30c10410410413b7230c5518618618438410446081f9b700138f462aaa30c4604e23c8c30c30c109f210430c30c10410e7230c10410410410410410c30430c30c3041041049fc20822115420820ae420861837841041041044218208210eabc00457d18aaa8c5518a87e29c8c11546182088c09c5f918a87e69c8c55186182b9086186182088c09c8384110822a20843acf231546081f91820860de461820861861867918618608218618618225e1041044608208210e00127e8455081395422a22102714e420822a2088c30415c8f908aa1040fc2082088c10c30421cdb91822a8c1044204e29c845444204e29cfb8006bf8023ff00b69e04063d18aaaaa1155508aa30c0fc8c09c7b918a87e77c84555422a8c09c47918aa30c30572302721e4218aa10c30c1bc8410c30c309f088c09d0f918a87e0013de845554208aa302714e4218aa10410c3087230272ae422a84104306f082210272ae4208aa1041057210410410430b7082082230274ce4208aa1041041087210410410410b708208208221040fd6f918aaa8411181388f23150fcbb800b5fa1155508aa1040fc84104106f2302731e4208aa1041057210410410410b7088c09d0f908aa1041041bc8410410421c20822302743e422a84103f21041041bc841041041042dc2082082230275ce422a8410415c84104104109f082082082082082230c30c108764e422a84104106f210410410410433c2082082082082082088c30c3041118138ef00080f422a84103f21041041bc8410410421c84104104109f210410410410410e7082082082082082082082230c30c30c30c30410410410c1044604e83c003a7d18aaa841041118138bf21041041044604e3bc8c30c30c30c30c10410410410c3041044204e95c844204e1dc002bbc01ed7a1155508aa102711e422a84104106f210410410427c8409cf7908aa1040fc84104106f210410410410b70822302753e422a8410415c8410410421c84104104109f082082230275ce422a84103f21041041bc84104104109f08208208221040fd7f908aa1041057210410410427c2082082082082210c30c1bd7b90822a84104104109f210410410410433c8410410410410439c2082082082082088c30c30c3044604e41c002a3d0822a84104106f210410410410b7210410410410410e7082082082082082082230c30c30c304104111813967000b1f46186186186186186186082082082082082082082082082098784462aaa1044604e23c841041118138bf230410410410430c4604e53c8c30c10410410410c3041118139af082211542081f841118607e4fc0036fc02557a1155508aa102711e4208aa1041041bc8409c9f90822a84104106f21041041087210410410410b721040fd7390822a84104106f2104104108708221041041bd3390822a6082082088410410410c2dce39186182082082082088b918618618618208208208208208d3918618618618618618208208208208208243e4618618618618618618618618618618618608208208208208208209b7841041044618aa30c30c1bc8c30c30c309f210c30c30c30c3043fc8410c30c30c30c30c10451c8410410c30c30c30c30c304104111813a0f088c143f23050fc2082082088455082082b90820820de10410410442186182088409c77aff00164f007bbe8c55546230270ee461862302714e46186188c09c5f9186186188c09c6b918a986186186186188c09cb3918a986186186186186186188c09ce3918a986186186186186186186186188c09d13918a986186186186186186186186186186186186188410415d8b918a986086186186186186186186186186186186186186188410410421dd3918a88208208208618618208618618618618618618618618618618618618618618200085f462a20820820820820820820820820820820820820820820820820821861861861861861861861861861861861861861861861861861820820800397d08208208208208208618618618618618618208208208208208208208208208208208208208208208208208208218618218618618618618618618618618618618618618618618618618208208200133f1041041041041041108aa1041057210410410427c8410410410410cf21041041041041043fc84104104104104104112f210410410410410410410410463c8410410410410410410410410410475c2082082082082082082082082082082082082082082230c30c30c30c3041041041041041041207001b3f00d65e22315555462aaa31181387723150fcaf918aaa8c11181388f230c1044604e2fc8c54430c1041044604e4dc84543f77e46230272a8c30c1118138bf210c3041044604e3bc8c54410c30c10410411181397f210410410410410410c30c10410410410c3108207ea7c841154204e29c003e7d18aaa8c5441118138bf21041044604e2fc8410410430c4604e41c8410410410410410c3041118139af230c10410410410410410c30c1041044604e8fc8c30c30c30410410410410410430c304104104311813acf210410410410410c30c30c30c30c30c30c30c30c10410410410410410430c30410410410430c4604e00143e2088455082082b84104461860ae61c008ebd1862a8c30c30c309f230c30c30c30410e7230c30c30c3041044604e53c8c30c30c30c30c1041044604e65c8c30c30c30c30c3041041041044604e7dc8410410c30c30c30c30c30c30c104104104104104111813aff210410410430c30c30c30c30c30c10410410410410410c311813b470820820820822304104104104461861820861861ce77c00873d1862a8c30c3041042dc8c30c10410430c39c8c30c30410410c30c45c8c30c30c30410410c30c315f230c30c30410410410c30c30c63c8c30c30c30c10410410430c30c30c31ef230c30c30c30c30c30c10410410c30c30c30c30c30cabc2082082082082082082082088c30c30c304104104104104118f001ddf1041108aa30272a845518607e4604e3dc843154208218610e42086186184f90813a1f2115420820ae4208208218616e104111813a37211542081f908208208613e1041041118207e93c8455082082b90820820843908208208208219e10410410410410442082082230271ae00115e8455082082b908208208439082082082085b84104104104104104104104461820820820821860821822ee00155e8c30c30c1041041041041041041041041108208208218618618618618608208208208208608208218208267e00161e208221155508a8884103f17e46182082084f91861861861860820820822be420820820820861861861861860820820820824ce1041108aa11181387721041041118138d7230c30c30410410430c3108207e6bc8c30410410430c30c30c304104104104304104127f08208845508207e10410410442082088c304106f20e99c0049bc00ff780537f01ac7e08c93c4 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece32 : Works 26000000 52000000 3 7 8 0 4 69397411035 :=
  checked 93 0x8c555555462aaaa8c55515c77918aaaaa11181395462a1f8f721155508a87e2fd3b918aaaaa31181395462a1f8f72315551862302711e42182082088c09c77918a87ea3c844604e55082188c09c539082186088c09c6b9082082186082088c09c9b9082082082082082086182082082188c09d13918618618618618208208208208208618608208208618621040fda3908208a888409c6b800a7fa115550822a8409c5390822a2088c09c6b918aa302711eb7c00913d18aaa8c543f2a8c55542188c09c4790861822302717e462a1fa5f231555088c09c3b9086188c09c539082086082230271de420820820861820820822302732e422a1f800507a315550822302711e42082082088c09c7790820820820821822302729e46082082082082086182088c09cd79186186182082082082082082186082082230274de104422a2088410c15c77800957a315461860ae4618618610e4618618208216e46186186186182082088c09cbf9186186186182082082088c09ccb9086186186186186186182082082082088c09d2b9186186186082082082086186186186186186182082082082082086182230277de460a1f918287e1041044608208208216e00397e84550813954208a888409c5f908aa104105721041041bc2088c30c15d03908a9820820820873918618aa30c30410c30b72102733e001a5e0140bd18aa3150fcaa115420822302714e462a1f9772304551820822302717e46186082082088c09c8f918a87ebbc8c5518607e46182088c09c5f91861820820822302723e46186186082082082088c09cbf9186186186186082082082086188c09cfb918a87e001c1e8c5518607e461860ae46186186084f918618618208219e461861861861820820822302732e42086186186186186186082082082082230274ae46186186082082082186186186186186186082082082082186230276ee460a1f918287e46210270ee0030de8c55186182b91861860de46186186184f9186186186186182088b9186186186186182082088c09ccb90821861861861861860820820822302741e46186186182082082082086186186186186182082082082086230276ee460a1f918287e104462a618210e00329e8c55186182b91861861843918618618618219e461861861820821ce461861861860820820897918618618618618608208208618d3918618618618618618618618208208618618649e104104104104104104111861861860820821fe002dde845508207e4208208379082082082085b9082082082082082088b908208208208208208225e420820820820820820820822ee4208208208208208208208208c790820820820820820820820820820823de1041041041041041041041041041041041041041041041041118608208208208208208208208208618618618618608208208209ab8010bfa1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041000777a1154204e550822a8410415c8409c93908a98208213e46082082084f918618618618608208208208bb9082082082082082082186186186186082082082082082082082082082082186186186186186186186186186082082082082080032bc4422a8410c306f210430c30c27c20822104544108752e003abe02d13d08aa30272a84550820860de4604e49c8455082182b908218618613e42082186186186791813acf2115420820ae420821837908208618613e46182082086186186189791861820820861861861862be461861820820820861861861860823ae462a1f800767a315460820ae46182082184f918618208218619e461861820821861861897918618608208208618618618631e461861860820820821861861861863ae104462a1f800827a31546081f9186082084391861861820821861fe4618618208208618622e4618618208208218618618af91861861861820820820861861861863de10410442230270ee00217e8c55186182b9186186186085b91861861861820873918618618618208208625e4618618618618208208208618634e4618618618618618208208218618618f784104104104420822302714e00259e84104550820820de42082082082186187f908208208218618618625e420820820820861861861862ee4208208208208218618618618618df84104104104104104104104462a208208208618621040fcbf800a1fa115420820ae4208208210e420820820820821ce42082082082082087f908208208208208208208208bb908208208208208208208208631e1041041041041041041041041041044208208208208618618208af800a67a10410410410410410410410410410410410410410410410410410410410410410411082086186186186186186186186186186186186186186182082082082082082082082082082082186186082082082082082082086086186186182082082000f7f00317e208223108139546186188410415c77918a98618608219e4618618618608208222e4208218618618618618618618618208208246e462a208208208208208208218618618618618618618618608208208270e104104462a8c103f230c1043087230c10430c30b7230c30c30410c30c30c4bc2082082088454410411182086184394f000b2f0040fe02d3bc4104 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece33 : Works 26000000 52000000 3 15 16 0 8 39786643135 :=
  checked 140 0x2115555422aaa1045508138a721154204e23cef908aaa841045508207e35c8411510442082083791f2104550820820de4204e4fc00203d08aaa845508207e310820820de55c8c54c3041042dc8c54c30c30410410ff211542082083784111813957000abf462aaa310813877231530c30427c8c30c30c30410439c8c30c30c30c30410410451c8c30c30c30c30c30c30410410411bf231530c30c30c30c30c30c30c30c30c304104104104abc8455082082b908208208213e1041044604e8dc005afd188c09caa30c3108207e2fc8c30c30c30410cf230c30c30c30c30c1041147231530c30c30c30c30c30c3041041047bc8c30c30c30c30c30c30c30c30c304104104124f210410410410430c10430c30c30c30c30c30c30c30c30c30c30c30410410410410004178884550820820de42082082084f841041041108207ea5c007dbd18aaa8c31181388f230c30c3118138d7230c30c30c30c311813937230c30c30c30c30c4604e53c8c30c30c30c30c30c30c30c4604e71c8410430c10c30c30c30c30c30c30c30c310820820deadc8c54410410430c10c30c30c30c30c30c30c30c30c3108208208213eddc8410410410410410410410410410410c30c30c30c30c30c30c30c30c30c30c30c3041040011de2082082088411542082082084f908208208208219e10410410410410410411082086082210271de00119e00bbbd18aaa8c4604e1dc8c3041118138bf231530c104111813907230c1041041044604e47c8c30c1041041041044604e59c8430c30c304104104104104104111813a0f210410c30c30c3041041041041041041041044604ea7c8410430c30c304104104104104104104104104311813acf210410410430c30c30c30410410410410410410410410c3044604ed7c8410410410410430c30c30c10410410410410410410410410c104311813bbf210410410410410410430c30c30c30c10410410410410410410410410430c30c4604e00113e8410410410410410410410410410410410410410410410410c30c30c30c30410410410410410410410410410410c30c30c30c3118138006bfa30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30410410410410410410410410410410410410410410410410410430c30c30c30410410410410410410410410410410430c10c30c30c30c311813800b278820820820820820820822104550820820de42082082082086790820820820820821fe420820820820820820897841041041041041041041041041044208208218608208208618208234e001ffe01b1bd18aa30c0fc8c30c306f230c30c30c30b7230c30c30c30c30e7230c30c30c30c30c3117230c30c30c30c30c30c3147230c30c30c30c30c30c30c30c63c8c30c30c30c30c30c30c30c30c31bf230c30c30c30c30c30c30c30c30c31d7230c30c30c30c30c30c30c30c30c30c3207210c30c30c30c30c30c30c30c30c30c30c30c30c104abc8410410430c30c30c30c30c30c30c30c30c30c30c30c304104104111813bbf210410410430c30c30c30c30c30c30c30c30c30c30c30c1041041041044604efbc8410410410410c30c30c30c30c30c30c30c30c30c30c30c30c3041041041041044604e00119e8410410410410410430c30c30c30c30c30c30c30c30c30c30c30c30c1041041041041044604e00131e8410410410410410410410410430c30c30c30c30c30c30c30c30c30c30c30c30c1041041041041041041044604e0016de8c30410410410410410410410410c30c30c30c30c30c30c30c30c30c30c30c30c30c1041041041041041041041118138005ffa30c30c30c30c30c30c30410410410410410410410430c30c30c30c30c30c30c30c30c30c30c30c30c30c1041041041041041041041041044604e001d3e8c30c30c30c30c30c30c30c30c30c30c30410410410410410410410430c30c30c30c30c30c30c30c30c30c30c30c30c30c30410410410410410410410410410410411181380089fa30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c10410410410410410410410c30c30c30c30c30c30c30c30c30c30c30c30c30c30c10410410410410410410410410410410410c4604e0026fe2082082082082082082082082082082082082082082088c30c30c30c30c30c30c1041041041041041041041041041041041041041041041041118618618618618618618618608208208208208208208618608208208208218618208208200091f00251e02afbc4104104 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece34 : Works 26000000 52000000 2 1 2 4 16 47001612138 :=
  checked 154 0x23154204e5518aa30c1057230410410430b7230273de462a8c30415c8c30410421c8410410410c2dc8c30c30410410430c312f230277ee462a8c30c15c8c304106f23041041087230410410410b7230c30c10410430c3117230c30c30410410c30c30c3177230c30c30c30410410c30c30c30c30c7bc8409c00417d18aa30c0fc8c30c15c8c104106f21041041087230c10410410433c8c30c30c10410430c30c51c8c30c30c30c10410430c30c30c31bf230c30c30c30c30c10410430c30c30c30c3237088409c004c3d18aa30c1057230c1041087230c30410410b7230c30c10410410e7230c30c30410410c3117230c30c30c30c10410c30c30c31a7230c30c30c30c30c30c10410430c30c30c30c93c8c30c30c30c30c30c30c30410410410c30c30c30c30cb1c2088c543f0018df4618aa30c30c30427c8c30c30c30c10439c8c30c30c30c10410ff230c30c30c30c1041043147230c30c30c30c10410410c3177230c30c30c30c30c10410430c30c31d7230c30c30c30c30c30c30c30410410430c30c30c3297082082088c543f00180f462a8c30c306f230c30c30c30c10e7230c30c30c30c3041117230c30c30c30c3041041147230c30c30c30c30c10410430c63c8c30c30c30c30c30c30410430c30c75c8c30c30c30c30c30c30c10410430c30c30c8dc2082082082230c4604e23c00607d18aa30c3057230c30c30c27c8c30c30c30c30cf230c30c30c30c30c3117230c30c30c30c30c30c3147210410430c30c30c30c30c30c30c30410487c8410410430c30c30c30c30c30c30c30410410c327f08208208208208208223153041041118139070018df420822a84104106f210410410410b7210410410410430e7210410410410430c3fc8410410410410410c30c315f210410410410410410c30c30c30c6fc8410410410410410430c30c30c30c75c208208208208208208208208208223041041041041044604e53c00667d08aa1040fc84104106f210410410410b721041041041041041117210410410410410410410457c84104104104104104104104118f210410410410410410410410410411d7210410410410410410410410410410410487c8410410410410410410410410410410410410499c2082082082082082082082082082082082082088c10410410410410410c30c3118139df0023df4208aa1041041087210410410410410e721041041041041043fc84104104104104104112f210410410410410410411472104104104104104104104117721041041041041041041041041046fc84104104104104104104104104104104121f082082082082082082082082082082082082082082082082088c30c30410410410410410430c30c30c420820aea1c008cfd08aa104105721041041087210410410410433c8410410410410439c8410410410410410ff21041041041041041044bc84104104104104104104115f210410410410410410410410411a721041041041041041041041041041047bc84104104104104104104104104104104121f210410410410410410410410410410410410493c84104104104104104104104104104104104104104a5c8410410410410410410410410410410410410410412af082082082082082082082082082082082082082082082082082082231510410410410410c30c30c30410410410410410410c30c30c30c30c104f3c00e8bc41041041041041118aaa8c30c3108207e35c8c54c30c30c110820820de59c8c30c30c30411082082082085b9af230c30c30c30c104110820820820820821fe8fc8c30c30c30c30c104104115f230c30c30c30c30c3041041041046fc8c30c30c30c30c30c30c104104104104104124f230c30c30c30c30c30c30c30c30c30c104104104104104104104cfc8c30c30c30c30c30c30c30c30c30c30c30c30c30c304104104104104104104104100042fa31530c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c304104104104104104104104104104001b3e8c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c10410410410410410410410410410410007ef88208208208208208208208208221118139542082088c09c5f9082082086230271de462a2082082186188c09ca79082082082186186188c09cb39082082082186186186230272fe42082082086186186186088c09cd79082082082186186186186082082088c09d13918a8820820820821861861861860820820820822302759e42082082082082086186186186082082082082082230275ce42082082082082082186186186182082082082082082088c09d979082082082082082086186186186182082082082082082082230276be42082082082082082082082086186186186082082082082082082082082088c09c0020fd082082082082082082082082082186186186082082082082082082082082082082230270008ff42082082082082082082082082082082082086186186182082082082082082082082082082082088c09c0029fd08208208208208208208208208208208208208208218618618618618208208208208208208208208208208208223027000bff42082082082082082082082082082082082082082082082082086186186186182082082082082082082082082082082082082188c09c0035fd1861860820820820820820820820820820820820820820820820820820820820820821861861861861820820820820820820820820820820820820820861862302700107f461861861861861861861861861820820820820820820820820820820820820820820820820820820820820820820861861861861861820820820820820820820820820820820820821860861862302700140f461861861861861861861861861861861861861860820820820820820820820820820820820820820820820820820820820820820820861861861861861820820820820820820820820820820820820820861821861862302700164f1041041041041041041041041041041041041041041041041108aa1040fc8410410421c84104104109f210410410410b721041041041041043fc8410410410410410410451c841041041041041041041045dc8410410410410410410410410469c8410410410410410410410410410475c8410410410410410410410410410410481c8410410410410410410410410410410410410499c84104104104104104104104104104104104104104a5c84104104104104104104104104104104104104104104104bdc84104104104104104104104104104104104104104104104130f21041041041041041041041041041041041041041041041041041041387210410410410410410410410410410410410410410410410410410410413b721041041041041041041041041041041041041041041041041041041041041041040010be8410410410410410410410410410410410410410410410410410410410410410410410c300048fa10410410410410410410410410410410410410410410410410410410410410410410410c30c0012fe8410410410410410410410410410410410410410410410410410410410410410410410410410c30c30c300054fa10410410410410410410410410410410410410410410410410410410410410410410410410410410c30c30c30c0016be2082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082088410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410400249e0258bc0a1a781903f (by decide) (by decide) (by decide) (by decide +kernel)

private theorem piece35 : Works 26000000 52000000 2 1 2 3 8 86788255273 :=
  combine 39786643135 47001612138 (by decide) (by decide) piece33 piece34 (by decide)

private theorem piece36 : Works 26000000 52000000 2 1 2 2 4 156185666308 :=
  combine 69397411035 86788255273 (by decide) (by decide) piece32 piece35 (by decide)

private theorem piece37 : Works 26000000 52000000 2 1 2 1 2 247046915866 :=
  combine 90861249558 156185666308 (by decide) (by decide) piece31 piece36 (by decide)

private theorem piece38 : Works 26000000 52000000 2 1 2 0 1 249324770307 :=
  combine 2277854441 247046915866 (by decide) (by decide) piece30 piece37 (by decide)

private theorem block10 (k : ℕ) (hl : 26000000 ≤ k) (hu : 52000000 ≠ 0 → k ≤ 52000000) :
    rho k ≤ 1810/7254 :=
  from_tree 26000000 52000000 249324770307 k (by decide) hl hu piece38 (by decide)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece39 : Works 52000000 130000000 3 1 2 0 1 2319930790 :=
  checked 102 0x21155555555508aaaaaaaa1155555508aaaaaa439373fe422aaaaaaa84555555422aaaa3791f21155555508aaaaa1155508a87e2fcab908aaaaa1155508a87e2fc845555508aaa2b8ef4de00127e84555555422aaaa37908aaaaa1154204e5508aa3150fc539772115555422aaa1150fc5f908aaa8455515c6ba5700091f422aaaaaa115555422aaa1150fc5f908aaa845508a87e29c93aa721155555508aaaaa1155508aaa2b8d72de87c002cfc00bff80266f422aaaaaa115555422aaaa3790721155555508aaaaa11554571de422aaaa8455515c77ab721155555508aaaaa11554571de422aaaa8455081395422a1f90f21155508a87e2fd47908aaaaa1155508a87e2fc8455542230270ee422a1f95f21154204e5508a8822102717e422a20820884103f20e422a84103f210271eef7c84555422a84103f21040fc8790822a8409c53a5f0012df422aaaa84555422a8409c4790f21155508aa102711e4208aa1041057210410572ae422aaa1154204e23c87bc721155508aa1150fc53908aa1040fc84543f21154204e23ce3908aaa8455081388f2115545731e00133e0055fc01937a115555422aaa11554571ae422aaaa84555422a1f8bf21155508a87e2fd1f908aa1150fcaa11542210270ee420822102714e422a1fa17211542210270ee42082088409c5f908208208223040fc83908aa1040fc8409c7b800417a1155508aa1040fc8409c7b908a87e77c004bbd08aaa845508207e422a1f90f2115550822102711e42082088409c5f908aa102711eabc844204e550822102711e422a20820884103f20e422a20820820821ce4208a888409c5f80046fa1155508a8822102717e4208208210e4208208208216e4208208208208208208208208234e4208208208208208208208208208208208208208208208208208208208209e790862a20820884103f23e00277e845554208aa102714e422a8410415c22102724e422a20820822104105726e4208aa104105721118138772ee0015de00c9bd08aaa84104550822102711e49c845508207e420820837908208208208219e420820820820820820897908a882082210271de00129e845508207e4208208210e4208208208216e42082082082082082089790820820820820820820820820820820820820824fe4208208208208208208208208208208208208208208208208208208208276e1108208208208221040fc9b800b8fa11542081f908208208213e420820820820821ce4208208208208208208208af908208208208208208208208208237e4208208208208208208208208208208208208208208258e104104420820820820820822104104108738e002cbe8411542082082084f9082082082082087390820820820820821fe4208208208208208208228e420820820820820820820822ee420820820820820820820820820823ae1041041041041041041041041044208208208208208208208208208208f7800c2fa104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104001b3e84555422a1f908a888409c53908aa10410570822102727e422a8410415c2082088409cb7908a882082082082088410415ccb9082082082082082082082082210410410410410e753e4208a882082082082082082082082082090f841108aa1041041bc8410410410410439c84104104104104104104104118f0822115420820837841041108208208439e7000bbf00471e021f3d08aaaaa1155508a87e2fc84555422a8409c47908a87e5dc84555422a84103f210410410427c8409cdf90822a8410415c20884103f2de4208aa104105721044604e23cc780058fa1155508aa10410572102721e422a8410410421c2088409cb7908aa1040fc84104106f0820822104105743e422a84104106f082082082082082088410410410410cf5ae422a84103f21041041bc8410410410410439c841044204e29d8f800bb7a115550822a8409c53908a8822102717e422a84103f082088409c9f908a8820820822302723e422a2082082082082088410415cd790822a2082082082082082088410410421d13908aa1040fc208208208208208208208208247e462a208208208208208208208208208208208208208208208208209b7841044208aa1041041087210410410410b721041041041041041117210410410410410410410410410410410487c2082082088454410410410410410442082082084fa0f00106f005efe84555422a84543f14e422a844204e1dc84543f28e42210272a841044204e29c845441041118207e41c845508207e4204e3ddd7908aa1040fc841044204e29c8410410421c8454410410410439c8454410410410410445c845508207e10442081f93f000bbf4208aa10410410427c8410410410410439c841041041041041041041041041041041048dc208208845508207e104104104104104104420820820820867abf000faf422aaa11542081f908138f7210455082082b90820820820820873918a87e93c8455082082b908208208213e104104104420820820820821cec9c84555422a22102714e420822102714e422a208208208208222e422a84103f2104104108723151108207e2fd1f80059f801a6f00899e027e3c0bb97a1155555508aaaaa1155508a87e2fcab908aaaaa1155508aa102711e422aa8ae63c84555422a84103f21150fc87918aaa84543f17e9dc00263d08aaaaa1155508aa102711e422a8409c479c721155508aa1040fc8410410421c8409cd3908aa1041057210410410410433c22104105749e422a84103f2104105721154204e23cef8006a7a1155508aa1040fc8409c7b908aa1041041bc84104104109f088409d03908aa1041041bc8410410410410cf082088410415d4b90822a84104106f082082082082082210410410410b757e422a8410415c8410410421c8410410410410439c845441108138bf6ce00337e84555422a84543f14e422a8411081388f21150fcaf9082210272a841044204e29c8410410421c843151108138bf61e422a8411081388f21041041087210410410427c84104104104104104104104118f23151041108207e3bc0029fd08aaa84543f2115420820ae4204e43c8455082082b9082082084384420820ae81c8455082082b90813908aa1040fc539df000c5f00481e0147bd08aaaaa1155508aa102711e422a1f9772115550822a8409c53908aa10430570822102727e422a8409c47b4721154204e5508a888409c53908aa1040fc8410415c20822102737e420822a208208208221041041bcd7908aa1041041bc8410415cab8006b7a1155508aa102711e422a84103f088409c87908a882082210271de420822a20820822102726e422a8410415c2082082082082088410410421d2f90822a2082082082082082082082082082210410410410410411176be422a84103f21041057082082082082082082082082082082098f908aa1040fc841041041042dc841041041041041041041045dc221151041044204e3bc0022bc012c7a11555088409c3b908aa1040fc2088409c93908aa1040fc20822102727e422a2082082088409c8f908aa1040fc20820820820820884104106f45e422a8410415c20820820820820820884104104109f54e420822a2082082082082082082082082090f908208208208208208208208208208208208208208208208208208208209db841108aa1041057210410410410b721041041041041043fc2082088454410410410442082083797f00099f00567e84115420820ae42082082084f908208208208219e420820820820820820897908208208208208208208a3908208208208208208208208208d390820820820820820820820820820820903908208208208208208208208208208208208249e42082082082082082082082082082082082082082095790820820820820820820820820820820820820820820820820993908208208208208208208208208208208208208208208208208209ab9082082082082082082082082082082082082082082082082082082082082082082082080023bd0820820820820820820820820820820820820820820820820820820820820820820820820820820009df42082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082080031fc410410410410410410410410410410410410410410028cfa11542088409c47954208aa104105721041041041041043fc841044204e29d67908aa1041041087210410410427c84104104104104104104104118f088454410410442081f91f00099f422a84104106f210410410410433c8410410410410410445c84104104104104104104104118f08208208841041041041041108208208213e71c00397d08aa1041057210410410410b7210410410410410e721041041041041041044bc8410410410410410410410410469c208208208208208208841041041041041041041045dc0044bc4462aaa11542081f908138f721151041108138d7211542081f84104104420820ae67c845441041041041041041108208208208219e95c84115104104104104104104104104104104124f088411081395420822102714e4208208210e42082082082086790820820820820820820822be1108aa1040fc84104104109f08221151041044208208379375fe001f9e008c7c02ba781159f422aaaa84555546f2115555422aaa1150fc5f908aaa2b9d72115555422aaa1150fc5f908aaa8455181388f21151108138a721150fd23908aaa8455081388f21e0013fe845555508aaa84543f17e422a8409caa1041108138a721154204e23d17908aaa844204e1dc845441044204e35c845441041041108207e4dc845441041041041108208208439af211542081f90820820843908207e6fc0038bd08aaa845444204e29c845441044204e35c841041041108138ef210410410410410e721041041041041041117210410410410410410410410410410410410410410410410410410413872104115104110820820de53c0055bd08aaa841154204e29c8410455082082082085b90820820820820821fe420822102714ed1c845508207e4208208208216e104110820820843a7f211542088409c479082088409c539082082082085b908aa10410572102721ef7c005a3c021cfa1155508aa102711e422aaa1044204e23c84543f2ee422a844204e1dc8454410421c84104104109f211542081f844204e43dc7908aa1044204e23c84544104109f210410410410433c8410410410410410410410410410410481c841151041108138ef000bff4208aa1041057210410410427c8410410410410410410451c8410410410410410410410410469c2082211542081f84104104104110820820de7fc003a7d0822a84104106f210410410410433c8410410410410410410451c8410410410410410410410410411bf210410410410410410410410410410410412372104104104104104104104104104104104104104104104104104104104104104ffc20820820884115104104104104104104104104110820820820820821fec5c007cbc4422a8409caa10c5444204e2fc845508207e420861837841044204e75c84550820820de104104104110820820de85c8455082082b841041041041041044208208208216ea9c8410454410410410410410410410410410410410412af082211542210270ee4208208379082082082085b908a8820820820821fe4208208208208208208208208208208208208208208208208208208208208208200082f1044208aa1041041087210410410410410e7082088410410411082082084394f7ae00307e00c0fc03ce7a115555422a8409caa115545724e422aaa1154204e23c84115420820ae422a1f93f21154204e5508a87e43dd7908aaa845508207e422a8409c4795f2115420820ae42082082084f908a8822102717e9bc8455082082b908208208208219e4208208208208208208208af84422a208208221040fc8f80049fa1154604e5508a888409c53908aa1040fc20822102727e422a20820820884104106f2ce4208aa1041041bc845444204e29cdf80065780203f422a8409caa104550820820de42082082082082087f90822102711eb3c845508208208439082082082085b908208208208208208208208208237e11082082084380047fa10455082082084390820820820820873908208208208208208225e104104104422a2082082082087f800527a11542081f90820821843841041041041041041041041108208208208208208208208bb8004778884555422a2088409c5f908a882082210271de4208208208216e420820820820821ce422a208208208208208228e42082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082000d6f104422a8410415c8410410410410439c841041041041041041041045dc2082211510410410442082082084f997000aef004b1e012ffd08aaaaa115550822a8409c5392721155508aa102711e422a84104106f210410410410b72104105746e422a84104106f082088410410421ce790822a8410415c84104106f210410410410b721154208208379081392773e0024be84555462a84103f210271ee422a8430415c2088409c9f908aa104305708208221040fcc3908aa1040fc208208208208208841041041042dd3b908a882082082082082082082082082088410410410410410410410410411bf7de1108208aa10410410410b7210410410410410411170820884550820820de104104110820820820884104106f29eb1c002e3c0117fa115555422aaa1150fc5f908aaa8455081388f21151044204e2fc8454410411082082b91f211542082083790822102711e63c0027bd08aaa845444204e29c845441044204e35c8454410410442081f91f21041041041041043fc84104104104104104112f088410455082082082085b84104110820884104106f1deb1c0047bd08aaa845508a87e29c845508207e422a1f90820820843908a888409c53a8f210455082082b908208208213e42082082082082082089784420820820884104104109f2ce00127e84555422a84103f21044204e23caf908aa1040fc84104104109f08221041041044208208379375fe462aaa11542081f908207e43c84544104110820820de4dc845508a87e42081f908aa104105721044204e23cbbaaf000b8f002c9e00a2bc024a780843f01fb7e0737fc1a2f784facf (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece40 : Works 52000000 130000000 3 3 4 0 2 90944356487 :=
  checked 121 0x21155555508aaaaa1155508aaa2b8d72de422aaaa84555422a84543f14e422aaa1150fc5fa0f2115555422aaa3150fc5f908aaa2b9d700094f422aaa11554572a84555422a8455081388f1ee422a8409caa1150fc87aaf21155508208aa11081387721e422a84104106f210410410410410e721151041108138d75ce422aaa1151108138a721151041108138d721154204e23d6f8007a7a115555422aaa1154604e23c84543f2ee422aaa1151108138a7211542081f8411081392721154204e23d97908aaa8455081388f21045508138a73be001dbe009c7d08aaaaa1155508aa104105721040fc93908aa1044204e23c84543f2becbc84555422a8409c47908aa1041041bc84104104109f21044204e23d2b908aa1040fc8410410421c8410410410410410ff210410410410410410410457c22104104108700099f422a84103f21041108138a721041041108607e3bc841154204e29daf800c3fa1155508aa10410572102721e422a84103f21041041bc8410410410410439c8409d4f908aa1041041bc84104104109f210410410410410e72104104104104104104114708221044204e23c00283d0822a8410410421c841041041042dc8410410410410410ff210410410410410410410410411a7082082082211510410410433c00333d0822a84104106f210410410410433c8410410410410410ff21041041041041041044bc2082082082082082210410410410410e7000cff422a8411081388f21151041108138d7211510410410433c8454410410410410ff21041041041041043fc841045441108207e41c00337c01e17a1155508aa1040fc8409c7b908aa1041057210410410427c8409ceb90822a8410410421c8410410410410439c84104104104104104112f088409deb908aa1040fc84104106f210410410410433c84104104104104104112f0820884103f00087f4208aa1041041bc8410410421c8410410410410cf0820820820820884104104109f00086f422a8410410421c841041041042dc8410410410410439c2082082082082082082082082082210410410410410410410457c00317d08aa1040fc8410415c84104106f210410410410b7082082082082082082082082082082082082082082082082082210410410410410410410410410410410410410410412c700117f1108aa10272a8411081388f211510410427c84104104109f23151041041041043fc841041041041041041041041041041041048dc20884115420820ae1041044208208210e79c0045bc02967a115555422aa8ae422aaa1154204e23c8c543f2ee422a8409caa1044204e23c845441041044204e41c8455081388f68e422aaa1151044204e2fc845441044204e35c845441041041108207e4dc841041041041041108208208439af210455082082084390813957000def422a8409caa1151108138a721041108138a721041041108138d7211510410410410e721041041041041043fc8410410410410410410410410469c84104104104104104104104104104104104104104104104104104104139f2104550820820843841044208208379e7001a4f422aaa11081387721151044204e2fc8410410421c8454410410410439c8410410410410439c84104104104104104104104104104104104104127f082088c55182082b90820820de10410410411082082082085badf00154f422aaa1154204e23c841154208208210e420820ae61c8455082082b908208208208219e10442082082084faaf211542081f90820820de420820820820867908208208208208208225e1041044208208208208678004e7a1155508aa102711e42088409c47908a8820822104105723e422a2082082082088410410421cd790822a84104106f21044204e23cd38006b78023cf00e03e0487bd08aaaaa1155508aa1040fc8409c7b908a87e77c84555422a8409c47908aa10410572102721e4208aa1041041bc84104104109f088409d0f908a87e0013de845554208aa102714e4208aa1041041087210272ae422a84104106f082210272ae4218aa3041057210c30410410b7082082210274ce4208aa10410c10870820820820884103f42e422a8410415c8411081388f2ee002a5e8c555422a84103f21043041bc8409cc790822a8410415c2088409cab908aa1041041bc8410430c21c20822102743e422a84103f21041041bc2082082088409d0f908aa1041057210410410427c2082082082082088410410421d9390822a84104104109f08208208208208208208841041041042dd9b90822a8410410421c2082082082082082082082082082082082082082088410410410410410410410410410475c002d3d08aa1041041087210410410410b7210410410410410410410410410410410487c841041108138bf0009ff00689e84555422a8409c47908aa1041041bc22102727e422a84103f21041041bc2082210273ae422a8410415c8410410421c20820822102746e422a84103f21041041bc208208208221040fd2790822a8410410421c20820820820820884104106f51e420822a8410410421c2082082082082082082082082210410410410433dd7908aa1040fc84104106f0820820820820820820820820820820884104104104104104112f00091f422a84103f08208208208208208208208208208208208208208208208274e1108aa1041057210410410872104104104104104111721041041041041041041041177082211510410410442081f937000bbf007b9e845554208aa102714e422a84103f0822102724e422a8410415c2082088409cb7908aa1040fc8410415c2082082088409d03908aa1040fc8410415c20820820822102743e420822a2082082082082088409cd7908a88208208208208208221040fce390822a2082082082082082082210430c1bd13908aa104105721041041bc208208208208208208208843041041042ddc3908208aa1041041bc2082082082082082082082082095b908aa1040fc208208208208208208208208208208253e4208aa1041041bc2082082082082082082082082082082097f90820820820820820820820820820820820820820820820820820826de104104110822a84104106f210410410427c8410410410410410ff21041041041041041041147210410410410410410410410410411d721041041041041041041041041041041041041041041041041327082082082082210454410410410410410410411082082082085ba87001a1f00b25e8c55542230270ee42082210410571ae4208208210e42082082084f918a88208208208208225e462a208208208208208208208c7918a8820820820820820820820820823de462a20820820820820820820820820820820820820957918a88208208208208208208208208208208208208208208261e462a20820820820820820820820820820820820820820820820820820820820820800217d082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082080038bd08208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208200133f1041041041041041108aa1041057210410410427c8410410410410cf21041041041041043fc84104104104104104112f082082082082082082082082082082082082082082082088410410410410410410410410410410481c0050bc0300f8884555422a844204e1dc845444204e29cd7908aa1044204e23c8410410421c8410410410410439c841041108138bf73e4208aa1041041087210410410410b721041041041041041044bc84104104104104104104104104104104104124f2115104104110813907000dcf422a84104106f21041041087210410410410433c841041041041041041041108139af2104104104104104104104104104104120721041041041041041041041041041041041041041297210410410410410410410410410410410410410410410410410410410410410410410410410410004d78822104104104104104420820ae5fc00827d0822a84104104109f210410410410410e721041041041041041117210410410410410410410457c8410410410410410410410410411bf210410410410410410410410410410410410410410412c72104104104104104104104104104104104104104104104104c3c20820820820884544104104104104104104110820820820820873a9f00211f4208aa10410410410b7210410410410410e721041041041041041117210410410410410410410457c84104104104104104104104118f21041041041041041041041041041047bc8410410410410410410410410410410410410410412af08208208208208208208208221041041041041041041041041046fc0078fc4104422a8409caa11542081f908138f72104550820820843908208208213e4204e87c8c55082082b9182082082085b841044204e8dc8c5518207e46182082084f8410410442081fa4f2115420820ae4208208210e1041041041041041108208208213ecfc84115420820837841041041041041041041041041041041108208208208208208208208bb80049fa11542082083790820820843841041041041041041041041041041041041041041041108208208208208208208208208208208208208208208208208267e001efe208221155508aa102711e422a22102714e422a2082210271ae42082082210271ae422a20820820884103f26e422a2082082082082089790820820820820820820822be420820820820820820820820820820820820824ce1041108aa1040fc84104104109f210410410410410410410457c208208845518607e104104104420820820884104106f26ea5c0030bc011678056cf01a91e08a43c4 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece41 : Works 52000000 130000000 3 7 8 0 4 69420318504 :=
  checked 87 0x2115555422aaa115422a1f8a724e422aaaa8411542210270ee3dc84555422a22102714e422a1f98f68e422aaa1045508a888409c539272115420820ae4208208208216e422a2082210271aea7c84115420820837908208208213e42082082082082087f90820820820820820820820820820823de420820820820820820820820820820820820820820820825ee422a2082082088409c8f80095fa1155508a888409c53908a882088409c6b908a8820820822102723e422a8409c4780042780254f422a8409caa115420820ae4208208210e422a2088409c5fa57211542081f90820820de4208208208216e4208208208208208208208af908a882082210271de0012fe8455082082b9082082082085b90820820820820822102729e420820820820820820820822ee4208208208208208208208208208208208246e10442082082082088410415ca78008bfa115420820ae4208208210e4208208208216e4208208208208208208228e4208208208208208208208af908208208208208208208208208208208243e42082082082082082082082082082082082082082082082082082082088c09df784104104110822a2082082082082082210410410410b747e003a7e84555422a22102714e422a2082210271ae4208a8820822302720e4208a8820820820822104105732e4208a882082082082082082210410410410433d37908208aa10410410410b721040fcdb80098f80546f422a8409caa1154208208379081392721045508208208439082082082082087390813a67211542081f9082082084390820820820820873908208208208208208208a3908208208208208208208208208237e42210270ee00197e845508207e420820ae42082082084f908208208208219e4208208208208208208208af908208208208208208208208208208208243e42082082082082082082082082082082082082082082082082210276ee104420820884103f1ae002e1e8455082082b90820820de42082082084f9082082082082082088b90820820820820820820822be420820820820820820820820820823ae42082082082082082082082082082082082082082082082082099f841041108a88208208219e002e9e8455082082b90820820843908208208208219e420820820820821ce420820820820820820897908208208208208208208208208d3908208208208208208208208208208208208249e1041041041041041041108a88208208208208225e002e9e84115420820ae4208208210e4208208208216e4208208208208679082082082082082088b84104104104104104104104104104104104104104104104104104104104420820820820820820820820820820820820820820820820820826ae002f1e84104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104001dde84555422a2088409c5f90820822102717e422a20820822102720e42082082082088409c8f9082082082082082088b90822a208208208208208208bb908a88208208208208208208208d39082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082080032bc4422a84104106f210410410427c2082210410410427d578012ef80acaf422a8409caa115420820837908139272115420820ae42082082084f908208208208219e4204eb3c8455082082b90820820de42082082084f908208208208208208225e4208208208208208208208af908208208208208208208208208208eb9081380074fa115420820ae42082082084f908208208208219e420820820820820820897908208208208208208208208231e420820820820820820820820820823ae1044204e00203e845508207e4208208210e42082082082082087f9082082082082082088b90820820820820820820822be4208208208208208208208208208208f7908208208208208208208208208208208208249e10411088409c3b800abfa115420820ae4208208208216e420820820820821ce420820820820820820897908208208208208208208208208d390820820820820820820820820820823de104104104110820820de0024be84104550820820de42082082082082087f908208208208208208225e461820820820820820820822ee4618208208208208208208208208df84104104104104104104104462a208208208208208978009cfa115420820ae4208208610e420820821861821ce42082082186182087f908208208208618608208208bb908208208218618208208208231e1041041041041041041041041041044208208208208208208208af800a67a104550820820de4208208210e42082082082086790820820820820821fe1041041041041041041041041041041041041041041041041041041041041041041041041041041041041040024be208221155508a888409c53908a882088409c6b908a8820820884103f23e422a2082082082087f908a882082082082088b908a88208208208208208a39082082082082082082082082082082082091b918a88208208208208208208208208208208208208208208208208209c3841041108aa1040fc8410410421c841041041042dc84104104104104104112f08208208221151041041041041108208208439c7000c1f00507e02e67c4104 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece42 : Works 52000000 130000000 2 1 2 3 8 86820227898 :=
  checked 155 0x845555508aaa84543f17e422a8409caa1151108138a721150fcef908aaa845508207e11081390f21151041108138d7211510410411081390721150fc00213d08aaa845508207e4204e3dc841044204e29c845441041108138ef21151041041044204e47c845508207e10410410411081399f21154604e23c00393d08aaa8455081388f21045444204e2fc845441044204e35c841151041044204e41c841151041041044204e4dc845441041041041108207e59c84104104104104110820860de65c841154208608379081393f00147f422aaa11081387721151044204e2fc845441041108138ef21045441041044204e47c845441041041044204e4dc8410410410410442082083797f211510410410410410410457c845508207e10410410410410410411df2115420860837841108139570018af422aaa1151108138a721151044204e2fc841151041108138ef211510410411081390721045441041041108207e53c84115104104104104112f210454410410410410410411772115420820ae10410410410410410410483c8410410410410410410410410411bf2315104104104104104104104104104104104104104abc8455086182b908218208213e1041044204e8dc0090fd08aa10272a841151108138bf21045441108138d721151041044204e3bc8410410411082082b91f21151041041041043fc8411510410410410410451c845508207e10410410410410410411df23151041041041041041041041041047bc84104104104104104104104104104104104124f210410410410410410410410410410410410410410410410410410410410410410004178884550821820de42086182084f841041041108207ea5c00ab3d08aaa8410415c84104104109f21041041041041043fc8410410410410410445c84104104104104104104104118f21041041041041041041041041041041041237231510410410410410410410410410410410410410412c72104104104104104104104104104104104104104104104104104104104104104104104100047788208208221045508208208213e1041041041041041041044208208208216ed3c009f3d08aa1040fc841041118138bf21041041044604e3bc8410410410411181391f210410410410410411181396721041041041041041041041041044604e83c84104104104104104104104104104104104111813a9f21041041041041041041041041041041041041044604eb3c84104104104104104104104104104104104104104104104111813b5f21041041041041041041041041041041041041041041041041041044604eefc8410410410410410410410410410410410410410410410410410410410410411181380044fa1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041000687a104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104002bbe208208208208208208208841045508208208439082082082085b841041041041041041041041041041041041041041041044208208208208208208208208234e001ade01a0bd08aa1040fc84104106f210410410410b7210410410410410e72104104104104104111721041041041041041041147210410410410410410410410463c8410410410410410410410410411bf210410410410410410410410410411d7210410410410410410410410410410412072104104104104104104104104104104104104104104abc84104104104104104104104104104104104104104104104104104104e1c84104104104104104104104104104104104104104104104104104104104edc84104104104104104104104104104104104104104104104104104104104104104100042fa10410410410410410410410410410410410410410410410410410410410410410410410400123e84104104104104104104104104104104104104104104104104104104104104104104104104104104104104100057fa10410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410005c7a1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041000717a1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041000867a10410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410009878820820820820820820820820820820820820820820822104104104104104104104104104104104104104104104104104104104104104104104420820820820820820820820820820820820820820820820820820820820820820820820800247c0094780a7ff1041041108aa10272a8455082082b9082082082085b908139ef2115420820ae4208208210e4208208208216e42082082082082082089790813bf72115420820ae420820837908208208439082082082085b9082082082082082088b908208208208208208208208bb90820820820820820820820820820823de4204e0020be845508207e420820ae42082083790820820843908208208208219e4208208208208208208228e4208208208208208208208208208df9082082082082082082082082082082082091b844204e00261e8455082082b908208208439082082082085b908208208208208739082082082082082088b908208208208208208208208208d3908208208208208208208208208208208208249e4208208208208208208208208208208208208208208258e1044204e00315e8411542082082084f9082082082082087390820820820820821fe4208208208208208208228e420820820820820820820822ee420820820820820820820820820823ae4208208208208208208208208208208208208208252e104104110813800befa115420820837908208208208208739082082082082082088b908208208208208208208a3908208208208208208208208231e420820820820820820820820820823ae4208208208208208208208208208208208246e10410410411082082b800bd7a115420820ae42082082084f908208208208219e4208208208208208222e4208208208208208208228e42082082082082082082082082082082090f90820820820820820820820820820820820820824fe4208208208208208208208208208208208208208208258e10410410410410411082082082210271de003cbe8c104550820820de4208208208216e460820820820821ce42082082082082087f91861820820820820820822be4618618208208208208208208208df918618208208208208208208208208eb841041041041041041041041041044208208208208208222e00325e845508207e4208208379082082082085b9082082082082082188b90820820820820820821862be4208208208208208208618608c7908208208208208208208218608208eb841041041041041041041041041041041041041041108208208208208208208208208d3800d0fa1045508208208439082082082082087390820820820820821fe420820820820820820897908208208208208208208a3908208208208208208208208bb908208208208208208208208208237e10410410410410410410410410410410410410410410410410442082082082082082082082082082082090f800f07a104550820820de42082082084f9082082082085b90820820820820821fe4208208208208208208228e4208208208208208208208208c7841041041041041041041041041041041041041041041041041041041041041041041041041041041041041108208208208208208208208208208208208208208208208208208208209db80103788208208208208221155508aa10410572102721e4208aa1041041bc2210272ae4208aa1041041bc20822102730e4208aa10410410870820822102736e4208aa1041041bc8410410421c2082082210274ce420822a8410410421c20820820822102742e4208208a882082082082082088410410421d1f908aa1040fc8410410421c84104104109f082082082082082088410410410410cf00083f422a8410415c8410410421c2082082082082082082095f90822a8410415c84104106f210410410427c208208208208208208208273e422a84103f2104105721041041bc84104104109f08208208208208208208208200080f422a8410415c84104106f2104104108708208208208208208208208208276e420820820820820820820820820820820820927908208208208208208208208208208208208208208208208208267e420820820820820820820820820820820820820820820820820820820820820820800217d18a882082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082000d9f4208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208003f7c4104104104104104104104104110822a8410410421c841041041042dc8410410410410410ff21041041041041041044bc8410410410410410410451c841041041041041041041045dc841041041041041041041041041044604e89c841041041041041041041041041041041041044604eadc841041041041041041041041041041041041041044604eb9c84104104104104104104104104104104104104104104111813b2f21041041041041041041041041041041041041041041041044604ed7c8410410410410410410410410410410410410410410410410410410410411181380041fa1041041041041041041041041041041041041041041041041041041041041041044604e0011fe8410410410410410410410410410410410410410410410410410410410410410410410410410411181380053fa1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041044604e0017fe841041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041118138006bfa1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041044604e0020fe841041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041044604e00281e841041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041044604e002c9e2082082082082082082082082082082082082082082082082211542081f90820820843908208208213e4208208208216e42082082082082087f908208208208208208218a3908208208208208208208618bb908208208208208208208618618d3908208208208208208208218618618eb90820820820820820820861861861860903908208208208208208208208618618618608209339082082082082082082082086186186186082082094b9082082082082082082082082086186186182082082082097b908208208208208208208208208618618618208208208208261e4208208208208208208208208208218618618618208208208208208270e4208208208208208208208208208208618618618608208208208208208276e420820820820820820820820820820820821861861860820820820820820820820800217d08208208208208208208208208208208208208618618608208208208208208208208208200091f42082082082082082082082082082082082082186186182082082082082082082082082082080025fc41041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041108aa1041057210410410427c8410410410410439c8410410410410410ff21041041041041041044bc841041041041041041041045dc8410410410410410410410410469c8410410410410410410410410410475c8410410410410410410410410410411ef210410410410410410410410410410410487c841041041041041041041041041041041048dc208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208200381f0149fe053abc0e47782dbff (by decide) (by decide) (by decide) (by decide +kernel)

private theorem piece43 : Works 52000000 130000000 2 1 2 2 4 156240546402 :=
  combine 69420318504 86820227898 (by decide) (by decide) piece41 piece42 (by decide)

private theorem piece44 : Works 52000000 130000000 2 1 2 1 2 247184902889 :=
  combine 90944356487 156240546402 (by decide) (by decide) piece40 piece43 (by decide)

private theorem piece45 : Works 52000000 130000000 2 1 2 0 1 249504833679 :=
  combine 2319930790 247184902889 (by decide) (by decide) piece39 piece44 (by decide)

private theorem block11 (k : ℕ) (hl : 52000000 ≤ k) (hu : 130000000 ≠ 0 → k ≤ 130000000) :
    rho k ≤ 1810/7254 :=
  from_tree 52000000 130000000 249504833679 k (by decide) hl hu piece45 (by decide)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece46 : Works 130000000 400000000 3 1 2 0 1 2327633897 :=
  checked 115 0x84555555555422aaaaaaa84555555422aaaaa90e4dcff908aaaaaaaa1155555508aaaa8de47c84555555422aaaa84555422a1f8bf2ae422aaaa84555422a1f8bf2115555422aa8ae3bd3780049fa1155555508aaaa8de422aaaa8455081395422a84543f14e5dc845555508aaa84543f17e422aaaa379ef00084f422aaaaaa115555422aaa1150fc5f908aa1150fca97e8fc84555555422aaaa84555422aa8ae35cb7a1f000a6f002cbe00933d08aaaaaa845555508aaaa8de41c84555555422aaaa8455515c77908aaaaa11554571deadc84555555422aaaa8455515c77908aaaaa1154204e5508a87e43c84555422a1f8bf51e422aaaa84555422a1f8bf2115550822a8409c53908a87e63c8455081395422a2088409c5f908a88208221040fc8390822a8410415c8409c9380040fa1155508aa102711e4208aa10410572102724e422a1fac70014cf422aaaa84555422a1f908aa102711e5dc8455081395422a84103f21040fc87908aa1041041bc8410410421c8409ceb908aaa8455081388f21e00145e84555422a84543f14e422a84103f21150fc8455081388f38e422aaa11542081f8a72115545734e00139e0065fc01c2fa115555422aaa11554571ae422aaa1155508a87e2fc84555422a1f8bf44e422a84543f2a845508207e420822102714e422a1f9df211542210270ee42082088409c5f908a88208208221040fc9b908aa1040fc84103f21e00117e84555422a84103f210271ee422a1f9df00130f422aaa1150fc845508207e422a1f90f21108139542088409c47908a87e422a8409c47a672115420822102714e42082088409c5f90822a2b90820820de4208a8884103f1ae00103e845508207e42082083790820822102717e422a1f908207e4208208208216e4208208208208208208208208208df908208208208208208208208208208208208208208208208208208208208279e4208a88208221040fc8f800affa115550822a84103f17e422a8410415c22102724e422a84104106f210410410427c2082210410574ce420822a844204e1dc878006578035ef422aaa1154204e23c84115420820ae4204e49c8455082082b90820820de4208208210e4204e95c8455082082b90820820de4204e42082082082086790822102711ed5c8455082082b90820820843908208208213e4208208208216e4208208208208208222e420820820820820820897908a882082210271de001b1e84104550820820de42082082084f9082082082085b908208208208208208225e42082082082082082082082082082082082082093f908208208208208208208208208208208208208208208208208208208209db84420820820820884103f26e00301e845508207e42082082084f9082082082082087390820820820820820820822be4208208208208208208208208208df90820820820820820820820820820820820820820820963841041108a882082082082082088410410421cfb800b5fa1045508208208213e420820820820821ce42082082082082087f908208208208208208208a3908208208208208208208208bb908208208208208208208208208208eb9082082082082082082082082082082082082082094b8410410410410410410410410442082082082082082082082082082082082082082082096f800fc7a115420820837908208208213e104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104002bfe84555422a1f908aa10410572102721e422a8410415c2088409c9f908aa1041057082082210272de422a20820820820822104105732e422a2082082082082082082082088410410410410439d6790820820820820820820820820820820820820824fe1044208aa10410572102721027210410410410433c8410410410410410445c84104104104104104104104118f08221154208208378410411082082b9b7000eef00515e02bdfd08aaaaa1155508a87e2fc84555422a84103f14e422a1f98f21155508aa1040fc84104104109f2102737e4208aa104105721041041041041043fc2210274ce4208aa102721040fc8411081388f38e001afe84555422a8410415c84103f24e422a8410410421c841041041042dc22102746e422a84103f21041041bc8410410410410439c2082210410410427daf908aa1041041bc20820820820820822104104104104104111763e422a84103f2102721027210410572104104104104104111721045441108138d700080f003cde845554208aa102714e422a2088409c5f908aa1040fc20822102727e422a2082082088409c8f908a8820820820820822104105735e4208a8820820820820820822104104108744e422a84103f0820820820820820820820820820820820825ce422a208208208208208208208208208208208208208208208208208208209e7841044208aa1041041087210410410410b721041041041041041117210410410410410410410410410410410487c2082082088454410410410410410442082082084fa0f00106f00631e84555422a84543f14e422a844204e1dc84543f28e42210272a841044204e29c8410410442081f8ef211542081f908138f772e422a84103f21041108138a7210454572104420820ae2fc8410410410410439c845508207e4208208210e1108139bf000baf422a84103f21041041bc8410410421c841041041042dc8410410410410439c8410410410410410445c841041041041041041041041041041041048dc208208845508207e104104104104104104420820820820867abf00158f422aaa1150fc84550813908207e4204e51c841154208208379082082084390820820820820873908a87ec5c8455082082b908208208213e420820820820821ce1041041108208208208219e00101e84555422a22102714e4208a882210271ae422a2082082082088410410410410cf3ee422a8410410421c845444204e29cdf80062f8020af00a15e02dc3c0dce7a1155555508aaaaa1155508a87e2fc84555422a1f8bf47e422aaaa84555422a1f8bf21155508aa102711e422a8409c84103f1ee422aa8aeabc84555422a84103f21150fc87908aaa84543f17e9dc00367d08aaa8455081388f2a845554208aa1040fc5f908a87e69c84555422a84103f210410410872102734e422a8410415c8410410410410cf088409d0f90822a8409c8409c8455081388f35e00191e84555422a84103f210271ee422a84104106f210410410427c22102740e422a84104106f210410410410433c8410410410410410445c20884103f74e4208aa1041041bc2082082082082088410410410410410445d8f908aa1040fc8409c8409c8410415c8410410410410410410451c8455082082b844204e49c00243c00f9fa1155508aa1150fc53908aa1150fc84543f21e422a84103f2104105721150fc8410415c84115420820ae4204e49daf90822a8410415c84543f21040fc8410410421c8410410410410410410410410469c84550820820de10442081f96f000b7f422aaa1154204e23c8455082082b9081390f2115420820ae4208208210e1108207e7bc84550822a84103f17e49c002d7c012078057df422aaaa84555422a8409c47908a87e5dc845554208aa102714e422a8410415c84104104109f0884103f40e422a8410415c84103f24e00129e8455081395422a8410410421c8409c9f908aa1040fc8410415c2082210410573de420822a20820820822104104108738e422a84103f2104105721041041087210410574ae00225e84555422a8409c47908aa1040fc84104106f2102731e422a84104106f082088409cb7908208a882082088409c9b908aa1041057082082082082082210410410874be422a84103f21041057082082082082082082082082082088410410410410410445c00217d08a88208208208208208208208208208208208208208208208267e422a8410415c84104106f210410410410b721041041041041041041041177088411515c00237c014ffa11555088409c3b908aa1040fc2088409c93908aa1040fc20822102727e422a2082082088409c8f908aa1040fc20820820820820884104106f45e422a2082082082082082082210410410427d1f90820820820820820820820820820820820820824fe4208208208208208208208208208208208208208208208208208208208276e104422a8410415c841041041042dc8410410410410410ff08208221151041041041108208208439970009cf0056be84115420820ae42082082084f908208208208219e420820820820820820897908208208208208208208a3908208208208208208208208208d390820820820820820820820820820820903908208208208208208208208208208208208249e42082082082082082082082082082082082082082095790820820820820820820820820820820820820820820820820993908208208208208208208208208208208208208208208208208209ab9082082082082082082082082082082082082082082082082082082082082082082082080023bd0820820820820820820820820820820820820820820820820820820820820820820820820820820009df42082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082080031fd082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082000e5f104104104104104104104104104104104104104100303fa1154204e5508aa1027210271be4208aa1041057210272102721044204e23d17908aa104105721041041bc84104104109f210410410410b721041041041041043fc841044204e29c0027bd08aa1040fc8410415c8410410421c84104104109f210410410410433c84104104104104104104104118f088454410410442081f91f000d5f422a84104106f210410410410433c8410410410410410445c84104104104104104104104118f08208208841041041041041041108208208213e7dc003afd08aa1041057210410410410b7210410410410410e721041041041041041044bc8410410410410410410410410469c8410410410410410410410410410411ef0820820820820820884104104104104104104115f0014ff1108aaa845508207e4204e3dc845508208208438411081396f211542081f90820820de1041044208208210e93c84544104104104104104110820820820820873a6f211510410410410410410410410410410410410412970884550822102711e42082088409c5f908207e42082082084f908208208208208208208208208237e1108aa1040fc8410415c84104104109f082211510410442081f90769e00221e009ebc0373781470f422aaaa84555546f2115555422aaa1150fc5f908aaa2b9d72115555422aaa1150fc5f908aaa8455081388f21151108138a721150fd23908aaa8455081388f21e0013fe845555508aaa84543f17e422a8409caa1041108138a721154204e23d17908aaa844204e1dc845441044204e35c845441041041108207e4dc841041041041044208208210e65c845508207e4208208210e4204e69c00373d08aaa845444204e29c845441044204e35c8454410410411081391f2104110820820843907210410410410433c84104104104104104104104104104104104104104104104104104104e1c841045508208208208219e10442081f9ff0016df422aaa1154204e23c8455082082b9081390f21041154208208208216e42082082082082087f908a87eb7c845508207e4208208208216e10411082082ba4f211542088409c479082088409c53908208208221041041bc9b908aa10410572102721e00117e0063fc0238fa1155508aa1040fc8409c7b908aa1040fc84543f21150fc84543f3be422a8410415c84104106f21041041108138d721040fc8410410421c845508207e11081390f00094f422a8410415c84104106f2102721150fc8410415c841041041041041041041045dc8410410410410410410410410410410481c841151041108138ef000eef422a84103f2104105721041041087210410410410b7210410410410410e721041041041041043fc8410410410410410410451c8410410410410410410410410469c2082211542081f841041041041108208208213e8bc00567d0822a84104106f210410410410433c8410410410410410410451c8410410410410410410410410411bf210410410410410410410410410410410412372104104104104104104104104104104104104104104104104104104104104104ffc2082082088411510410410410410410410410411082082082082082088bb2f001f5f1108aa10272a841154208208210e4204e55c845508207e42082083784104420820ae81c84550820820de104104104110820820843a2f2115420820ae1041041041041041108208208208219eafc845508207e10410410410410410410410410410410410410410410410410413ef082211542082083790820822102717e4208a8ae4208208210e420820820820821ce4208208208208208208208208208208208208208208208208208208208208208200082f104420822a8410410421c8410410410410439c2082210454410410442082083796700080f0033fe00d9bc04727a1155508aa102711e422aa8ae5508aaa8455081388f211542081f9082082b908a87e63c8455081395422a1f90f7fe422aaa115420820ae4204e43c845508139082082b908139088409c3b9ff211542081f9082082b908139082082b90820820820820821fe422a20884103f1ae00107e841154204e4204e4208208208216e420820820820821ce4208208208208208208208af84422a208208221040fc8f8005cfa1154204e5508a888409c53908aa1040fc20822102727e422a2082082088410410421cbf908aa1041041bc845444204e29cd3800657802a0f422aaa1154204e23c84115420820ae420820ae55c845508207e42082083790820820820820821fe422a1facf21154208208210e4208208208216e4208208208208208208208208208df844221040fc47800487a10455082082084390820820820820873908208208208208208225e10410410442082082084f8004c7a11542081f9082082084390820820820820821fe4208208208208208222e1041041041041041041044208208208208208208208208208208f78007278884555422a2088409c5f908a882082210271de422a2082082082210410572ce4208208210e420820820820821ce42082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082000d6f104422a84103f21041041087210410410410410e7210410410410410410410411770820884544104104110820820de59c002efc0131f80552f422aaaa84115550822a8409c5393f21154204e5508aa1040fc84103f21e422a84104106f210410410410b72102740e422a84104106f210410410410410e708221040fd3f90822aaa10410410410433c84550820820de4204e49d5b800997a1155508aa1040fc8409c7b908aa104105721041041087088410415d03908aa1041057210410410427c208221040fd1b908aa1040fc2082082082082088410410410410439d53908a88208208208208208208208208208221041041041041041041041041046fc00203c44208aa10272102721041057210410410410410e721041041041041041044bc20822115420820837841041044208208379e7000c6f004f7e845555508aaa84543f17e422aaa1154204e23c845441108138bf2115104104420820ae47c84550820820de42088409c4798f0009ef422a845444204e29c845441044204e35c8454410410442081f91f211510410410410410410457c8410410410410410410410410410410481c221041154208208208216e1041044208221041041bc77ac700142f422aaa115422a1f8a7211542081f908a87e42081f908aa1041041bc8409c93ac72115420820ae4204e42081f908208208213e42082082082082082089784420822a208208221041041bcbf800557a1154204e5508aa1040fc8411081388f2be422a84103f21041057210410410427c208841041041042dd7f908aaa845508207e4204e3dc845508207e104110820820de61c84550813908207e422a84103f21044204e23cafa7f000b9f002dfe00acfc0270f808ecf02377e080ffc1dc9785b69f (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece47 : Works 130000000 400000000 3 3 4 0 2 90954237989 :=
  checked 121 0x84555555422aaaa84555422a1f8bf21155508aaa2b8d74ae422aaaa84555422a1f8bf21155508aa10410572102721e422aaa1150fc5fa772115555422aaa1150fc5f908aaa84543f17e8fc0032fd08aaaaa1154204e5508aaa2b92721155508aa1027210271be422a84103f21027211081387732e422a8409caa1150fc87800457a1155508aa102711e422a84103f21041057210272ee422a84103f21027210272104105721108138774ce422a84103f210272102721027210410410410410e72104104104104104111721151041108138d70009cf422aaa1151108138a7211542081f841108207e4fc845508207e42081f90f78e0039be845555508aaa8455081388f21150fcbb908aaa845444204e29c845508207e10442081f93f21154204e42081f8f775e422a8409caa104550813908207e43c84543f48e00215e00ef3d08aaa84543f2a845554208aa102714e422a1f98f21155508aa1040fc8409c7b90822a84104106f210410410427c8410415d1b908aa1040fc8411081388f21150fce38005c7a1154204e5508aa1041041bc84103f27e422a8410415c8410410421c84104104109f21041108138a760e422a84103f2104104108721041041041041043fc84104104104104104104115f088442081f88f0009af422a84103f21041108138a721108207e23c841154204e29d7f800d97a1155508aa10410572102721e422a84103f21041041bc8410410410410439c8409d4f908aa1041041bc84104104109f210410410410410e72104104104104104104114708221150fc0025bd0822a8410410421c841041041042dc8410410410410410ff210410410410410410410410411a708208208221041041087000c3f4208aa1041041bc8410410410410cf21041041041041043fc84104104104104104112f210410410410410410410410410411d7082082082082082210410410410410410410410411a700124f422a84103f21041044204e2fc841041044204e35c8411082082b8bf210410410410b7210410410410410410410410410411d721041154208208208216e1108139b700106f0087be84555422a84103f210271ee422a8410415c84104104109f2104105740e4208aa1041041087210410410410410e721041041041041041044bc8410410410410410410410410410475c8409c002dfd08aa1040fc84104106f210410410410433c84104104104104104112f210410410410410410410410411a708221040fc002fbd0822a84104106f21041041087210410410410433c8410410410410410410451c841041041041041041041045dc208208208221041041041041041117000f1f422a8410410421c841041041042dc8410410410410439c8410410410410410445c20820820820820820820820820884104104104104104104104118f000f0f422a84103f2104105721041041bc841041041042dc20820820820820820820820820820820820820820820820820884104104104104104104104104104104104104104104b1c0045fc4422a8410415c841044204e29c84543f210454572104105721041041041041041041041041046fc841041041041041041041041041041041048dc20884115420820ae104104420820ae6dc004a7c032afa115555422aa8ae422aaa1154204e23c84543f2ee422a8409caa1044204e23c845441041044204e41c845508207e29daf908aaa845441108138bf21151041108138d7211510410410442081f93721151041041041041041108208208439f7210455082082084390813957000e7f422aaa11081387721151044204e2fc841041108138bf2104104104110813907211082082b8a7210410410410b7210410410410410410410410410410410410493c84104104104104104104104104104104104104104104104104104104139f21045508208208438410442081f9b7001b8f422a84103f2104105721041041108138d721150fc84543f21041057210410410427c8410410410410439c84104104104104104104104104104104104104127f082088455082082b90820820de4208208208216e1041041044208208210eddc005efd08aa10272a845508207e420820ae42081f98f211542081f90820820de42082082084f9082082ba87210455082082b908208208208219e104422104105714eb3c845508207e420820837908208208208219e4208208208208208208978410411082082084380049fa1155508aa102711e4208a888409c5f908a8820822104105723e422a2082082082088410410421cd790822a84104106f21044204e23cd38006e780287f00f27e05473d08aaaaa1155508aa1040fc8409c7b908a87e77c84555422a8409c47908aa10410572102721e4208aa1041041bc84104104109f21041041041041043fc84103f68e4208aa102714e001a1e845554208aa102714e4208aa1041041087210272ae422a84104106f210410410410433c8410410410410410445c8409daf90822a8410415c841041041042dc8410410410410410445c20822104105777e4208aa1041041087210410410410b721041041041041043fc20820822104104108700086f422a8410415c8410410421c84104104109f21044204e23d778011bfa1155508aa1040fc84104106f2102731e4208aa1041057210410410410b7088409d0f908aa1041041bc8410410421c20822102743e422a84103f21041041bc841041041042dc8410410410410cf0820822102778e422a8410415c84104104109f0820820820820822104104108764e4208aa10410410427c2082082082082082082210410410410b766e422a84104106f21041041087082082082082082082082082082082082082082082210410410410410410410410410411d7000c4f422a84103f2104105721041041087210410410410b7210410410410410e7210410410410410410410410410410410487c841041108138bf000def007c3e84555422a8409c47908aa1041041bc84104104109f210273de422a84103f21041041bc841041041042dc2088409d4f908aa104105721041041087210410410427c2082088409d73908aa1040fc84104106f210410410427c20820820884103f5fe4208aa104104108708208208208208221041041bd47908208aa1041041087082082082082082082082082088410410410410cf75e422a84103f21041041bc208208208208208208208208208208221041041041041041044bc00247d08aa1040fc8410415c2082082082082082082082082082082082082082082082082082082082082082082082082082082082000c9f110822a8410415c84104106f210410410410b72104104104104104111721041041041041041041041177082211510410410442081f937000d7f0095de845554208aa102714e422a84103f0822102724e422a8410415c2082088409cb7908aa1040fc8410415c2082082088409d03908aa1040fc8410415c20820820822102743e420822a2082082082082088409cd7908a8820820820820820820884103f3be422a84103f2104105708208208208208208208221041041bd87908a882082082082082082082082082082210410410410b75fe422a8410415c20820820820820820820820820820820820820820826ee422a84103f08208208208208208208208208208208208208208208208208208208200086f422a20820820820820820820820820820820820820820820820820820820820820820820008ef4208a8820820820820820820820820820820820820820820820820820820820820820820820820800277c41041044208aa1041041bc84104104109f21041041041041043fc8410410410410410410451c8410410410410410410410410410475c84104104104104104104104104104104104104104104104104c9c208208208208845441041041041041041041044208208208216ea1c00687c032efa11555088409c3b9082088409c5390820822102717e42082082088409c77908a882082082088409c9b908a882082082082082210272fe422a2082082082082082088409cd7908a8820820820820820820884103f3be4208208208208208208208208c7908208208208208208208208208d3908a8820820820820820820820820820903908a88208208208208208208208208208208249e4208a882082082082082082082082082082082093f908a882082082082082082082082082082082082094b908a8820820820820820820820820820820820820820963918a88208208208208208208208208208208208208208208261e462a20820820820820820820820820820820820820820820820820820820820820800217d082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082080038bd08208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208200133f1041041041041041108aa1041057210410410427c8410410410410cf21041041041041043fc84104104104104104112f210410410410410410410410463c8410410410410410410410410410475c208208208208208208208208208208208208208208221151041041041041041041041041041041041041041041041041044208208208208208208208208208208240e00167e008b3c047278884555422a8409c4790822a84104106f2102727e4208aa1041041bc84104104109f2102740e422a8410415c8410410421c84104104109f210410410410433c845444204e29dff908aa1040fc84104106f210410410410b7210410410410433c8410410410410410ff21041041041041041044bc841041108138bf000cff4208aa104105721041041087210410410410b7210410410410410e721041041041041043fc84104104104104104112f210410410410410410410410410410410410493c845441041044204e41c004cfd0822a84104106f21041041087210410410410433c841041041041041041041045dc8410410410410410410410410410410481c84104104104104104104104104104104104104104a5c8410410410410410410410410410410410410410410410410410410410410410410410410410400135e2088454410410410410411082082b9af0020bf4208aa10410410427c8410410410410439c8410410410410410445c84104104104104104104115f21041041041041041041041041046fc84104104104104104104104104104104104104104104b1c84104104104104104104104104104104104104104104104130f0820820820822115104104104104104104104104104110820820820820873b1700220f4208aa10410410410b7210410410410410e721041041041041041117210410410410410410410457c84104104104104104104104118f21041041041041041041041041041047bc8410410410410410410410410410410410410410412af210410410410410410410410410410410410410410410410410410410413b721041041041041041041041041041041041041041041041041041041041041041041041041040012fe20820820820820820820884544104104104104104104104104104104104104104104104c9c00ca7c4104422a8409caa11542081f908138f72104550820820843908208208213e4204e87c8455082082b9082082082085b90820820820820821fe10442081fb5f211542081f908208208213e42082082082082087f84104110820820843ba72115420820ae4208208210e420820820820867841041041041041108208208208219e00113e84115420820837841041041041041041041041041041041108208208208208208208208bb80049fa11510410410410410410410410410410410410410410410410410410410410442082082082082082082082082082082082082082082082082099f8007678820884555422a8409c47908a888409c53908a882088409c6b908a8820820822102723e420820820820884103f26e42082082084f908208208208208208208208208208208208249e422a20820820820820820820820820820820820820957841044208aa1041041bc8410410421c841041041042dc84104104104104104104115f21041041041041041041041041041041041041049fc2082211542081f84104104110820820de73c00477c0152f80652f02225e0b23bc4 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece48 : Works 130000000 400000000 3 7 8 0 4 69423810841 :=
  checked 128 0x845555508aaa8455081388f21150fcbb908aaa8455081388f211542081f90820820de4204e63c845508a87e29dcb908aaa8455081388f211542081f9082082b90813977210455082082b90820820de4204e422a1fa27211542081f90820820de4204e4204e42081f9088409c3bae721155508a888409c53908a87e63c004e3d08aaa8455081388f2115420820ae4204e43c84115420820ae420820837908139bf2115420820ae4208208210e42082082084f908208208208219e422a22102714effc84550820820de4208208210e42082082084f908208208208219e4208208208208208222e422a2082210271ae00161e845508207e420820ae4208208210e4208208208216e420820820820821ce42082082082082087f90820820820820820820820820820823de420820820820820820820820820820820820820820820825ee422a2082082088409c8f800b6fa1155508a888409c53908a882088409c6b908a8820820822102723e422a84103f14e0010fe00f4bd08aaa841154204e29c84115420820ae4204e49c845508207e420820837908208208213e42081fa6f2104550820820de4208208210e4208208208216e420820820820821ce420822102714e00117e84104550820820de42082082084f9082082082085b90820820820820821fe4208208208208208208208af908a882082210271de0019de845508207e4208208379082082082085b9082082082082082088b908208208208208208208208bb9082082082082082082082082082082082091b841108a882082082082210410572fe0024de8455082082b908208208439082082082085b908208208208208208208a390820820820820820820822be42082082082082082082082082082082090f908208208208208208208208208208208208208208208208208208208209db841041041108a88208208208208208208208841041041042dd43800eafa1155508a888409c53908a882088409c6b9082082088409c6b90822a2082082082088410415ccb908a882082082082082082082088410410410410cf53e420822a841041041042dc8410415ce78009a780665f422a84103f2a84550820820de420820ae55c841154208208210e420820820820821ce420820837aaf211542081f9082082084390820820820820873908208208208208208208a3908208208208208208208208208237e422a1f800627a11542081f9082082b908208208213e42082082082086790820820820820820820822be42082082082082082082082082082082090f908208208208208208208208208208208208208208208208208267e1044221040fc47800b07a115420820ae420820837908208208213e4208208208208208222e4208208208208208208208af908208208208208208208208208208eb908208208208208208208208208208208208208208208208208267e104104420820837800b47a115420820ae4208208210e42082082082086790820820820820873908208208208208208225e4208208208208208208208208234e42082082082082082082082082082082082092790820820820820820820820820820820820820820820825be10410410410410410442082082082082082082082082082082090f800f87a10455082082b908208208439082082082085b908208208208219e4208208208208208222e4208208208208208208208208c7841041041041041041041041041041041041041041041041041041041108208208208208208208208208208208208208208208208208209ab800d67a1041045508208208439082082082085b841041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041000c97a1155508a8822102717e42082088409c5f908a882082088409c83908a8820820820822102729e422a2082082082082082088410410421d07908208208208208208208208841041041042dd2b908208208208208208208208208208208208208208209639082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082080032bc4422a84104106f210410410427c84104104104104104104104118f0822104104104420820ae47c00267c0186780cbcf422a8409caa115420820837908139272115420820ae42082082084f908208208208219e4204eb3c8455082082b90820820de42082082084f908208208208208208225e4208208208208208208208af908208208208208208208208208208eb90820820de001e5e8455082082b908208208213e420820820820867908208208208208208225e4208208208208208208208208c7908208208208208208208208208208eb9082082082082082082082082082082082082082082082097b8442082082084f800b8fa11542081f9082082084390820820820820821fe4208208208208208222e4208208208208208208208af90820820820820820820820820820823de4208208208208208208208208208208208209278410442081f800a87a115420820ae4208208208216e420820820820821ce420820820820820820897908208208208208208208208208d390820820820820820820820820820823de4208208208208208208208208208208208208208209578410410411082082082082082088b800c97a10411542082083790820820820820821fe420820820820820820897908208208208208208208208bb908208208208208208208208208237e4208208208208208208208208208208240e4208208208208208208208208208208208246e1041041041041041041108208208208208208208208bb800e77a115420820ae4208208210e420820820820821ce42082082082082087f908208208208208208208208bb908208208208208208208208231e1041041041041041041041041041044208208208208208208208208208df800ac7a115420820ae4208208379082082082085b908208208208219e1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041044208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208003dfc012f7882088455081395422a22102714e422a2082210271ae422a20820822102720e422a2082082088409c8f908a8820820820822102729e4221040fc47908208208208208208208208208d390820820820820820820820820820823de422a20820820820820820820820820820820824ce422a208208208208208208208208208208208208208258e462a208208208208208208208208208208208208208208208208208270e104104422a84103f21041041087210410410410b721041041041041041044bc2082082088410411082082084391f000acf00695e03c67c4104 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece49 : Works 130000000 400000000 2 1 2 3 8 86791525890 :=
  checked 155 0x2115555422aaa1150fc5f908aa10272a845444204e29c84543f3be422aaa11542081f844204e43c845441044204e35c845441041044204e41c84543f00084f422aaa1154204e23c845508207e4204e3dc845441044204e35c845441041108138ef2104544104104110813937211510410410410411081396721154204e23c003f7d08aaa8455081388f21151044204e2fc845508207e10411081393f21151041041108139072115104104104110813937211542081f841041041041041108207e7fc845508207e104104104104104104104420820837a8f2104550820820de4204e4fc0061bd08aaa845508207e4204e3dc845508207e11081390f21045441044204e3bc845441041044204e41c841041041044204e41c8454410410410410411081397f2115104104104104104104104420820837a27210454410410410410410410410410442082082084fab7210410410410410410410410410410410487c84550820820de4208208208216e110813a1f00231f422aaa1151108138a721151044204e2fc845441041044204e41c845441041041044204e4dc8410410410410411081394f21045441041041041041044204e6bc8410410410410410410442081f9af211542081f841041041041041041041041048fc8410410410410410410410410410410410410499c84544104104104104104104104104104104104104104104130f21041041041041041041041041041041041041041041041041327210454410410410410410410410410410410410410410410410410413872115420820ae42082082084f90820820820820821fe1041108207ed7c00e3fd08aaa845441108138bf21151041044204e3bc8454410410411081391f21151041041041044204e53c8410410410410411081394f2115104104104104104110813997211510410410410410410410411082082ba2721041041041041041041041041046fc8454410410410410410410410410410410410499c8454410410410410410410410410410410410410410412df2115104104104104104104104104104104104104104104104104cfc84115104104104104104104104104104104104104104104104104136f210410410410410410410410410410410410410410410410410410410410410410004178884550820820de42082082084f90820820820820873841041044208208210ef5c010d3d08aaa841044204e29c845441041108138ef2115104104110813907210410410411081390721041041041044204e47c845441041041041044204e59c8410410410410410411081397f21041041041041041041041177210410410410410410410410411a7210410410410410410410410410411d7211510410410410410410410410410410487c841041041041041041041041041041041048dc8410410410410410410410410410410410410499c8c544104104104104104104104104104104104104104b1c841041041041041041041041041041041041041041041041041041041041041041041040011de2082082088411542082082084f908208208208219e104104104104104104110820820820820821fe0011de01173d08aa1040fc841041118138bf210410410410b7210410410410410e721041041041041041044bc8410410410410410410410410410475c8410410410410410410410410410410410410499c84104104104104104104104104104104104104104a5c84104104104104104104104104104104104104104104104104c9c84104104104104104104104104104104104104104104104104104104e1c8410410410410410410410410410410410410410410410410410410410410410400105e84104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104001a1e841041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041000aef88208208208208208208221041154208208210e4208208208216e1041041041041041041041041041041041041041041041108208208208208208208208208d38006b780643f422a84103f21041041bc841041041042dc8410410410410439c8410410410410410445c8410410410410410410451c84104104104104104104104118f21041041041041041041041041046fc8410410410410410410410410410475c8410410410410410410410410410410481c8410410410410410410410410410410410410410412af21041041041041041041041041041041041041041041041041041041387210410410410410410410410410410410410410410410410410410410413b721041041041041041041041041041041041041041041041041041041041041041040010be84104104104104104104104104104104104104104104104104104104104104104104104100048fa1041041041041041041041041041041041041041041041041041041041041041041041041041041041041040015fe8410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410400171e84104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104001c5e8410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410400219e8410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410400261e208208208208208208208208208208208208208208208841045441041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041108208208208208208208208208208208208208208208208208208208208208208208208200091f00305e02b67c4104104422a8409caa115420820ae4208208208216e4204e7bc8455082082b908208208439082082082085b908208208208208208225e4204efdc8455082082b90820820de4208208210e4208208208216e4208208208208208222e420820820820820820820822ee4208208208208208208208208208208f79081380082fa11542081f9082082b90820820de4208208210e420820820820867908208208208208208208a3908208208208208208208208208237e4208208208208208208208208208208208246e4208208208208208208208208208208208208208208208208264e4204e0032fe8455082082b908208208439082082082085b908208208208208739082082082082082088b908208208208208208208208208d3908208208208208208208208208208208208249e4208208208208208208208208208208208208208208258e4208208208208208208208208208208208208208208208208208208208208209ff84420820ae00425e8411542082082084f9082082082082087390820820820820821fe4208208208208208208228e420820820820820820820822ee420820820820820820820820820823ae4208208208208208208208208208208208208208252e4208208208208208208208208208208208208208208208208208208208276e1041044208208210e00405e84550820820de420820820820821ce4208208208208208222e4208208208208208208228e4208208208208208208208208c7908208208208208208208208208208eb9082082082082082082082082082082082091b908208208208208208208208208208208208208208208208209938410410411082082082085b800f6fa115420820ae42082082084f908208208208219e4208208208208208222e4208208208208208208228e42082082082082082082082082082082090f90820820820820820820820820820820820820824fe4208208208208208208208208208208208208208208258e4208208208208208208208208208208208208208208208208208209b7908208208208208208208208208208208208208208208208208208208209db84104104104104420820820820821ce0059be84104550820820de4208208208216e420820820820821ce42082082082082087f90820820820820820820822be4208208208208208208208208208df908208208208208208208208208208eb908208208208208208208208208208208208208208255e4208208208208208208208208208208208208208208258e420820820820820820820820820820820820820820820820820826ae1041041041041041041041044208208208208208208228e00571e845508207e4208208379082082082085b9082082082082082088b90820820820820820820822be4208208208208208208208208c7908208208208208208208208208208eb908208208208208208208208208208208243e420820820820820820820820820820820820824ce420820820820820820820820820820820820820820957841041041041041041041041041041041041044208208208208208208208208234e0051de841154208208210e420820820820821ce42082082082082087f908208208208208208225e4208208208208208208228e420820820820820820820822ee4208208208208208208208208208df908208208208208208208208208208208243e1041041041041041041041041041041041041041041041041108208208208208208208208208208208243e0044de84115420820837908208208213e4208208208216e42082082082082087f908208208208208208208a3908208208208208208208208231e1041041041041041041041041041041041041041041041041041041041041041041041041041041041041044208208208208208208208208208208208208208208208208208208208276e0040de208208208208208845554208a888409c5f908aa10410570822102727e422a84103f21041057082088409cdf908aa1041057082082088409cc390822a8410415c2082082088409cdb908a882082082082088409cb390822a2082082082082088409ccb9082082082082082082210272fe422a84103f082082082082082082082088409d2f908aa1041041bc2082082082082082082082088409d53908aa1041057082082082082082082082082082088409d6b908aa1041041bc20820820820820820820820820820822102763e4208aa104105721041041bc2082082082082082082082082082082082082082088410410421c0025fd08208a882082082082082082082082082082082082082082082082210410410410433c00233d08aa104105708208208208208208208208208208208208208208208208208221041041041041043fc0028bd08208aa1041041bc2082082082082082082082082082082082082082082082082082082080024bd08aa1041057082082082082082082082082082082082082082082082082082082082082080024bd0822a20820820820820820820820820820820820820820820820820820820820820820820800253d08aa104105708208208208208208208208208208208208208208208208208208208208208208208208208002abd0822a84104106f082082082082082082082082082082082082082082082082082082082082082082082082082082000b9f422a8410415c2082082082082082082082082082082082082082082082082082082082082082082082082082082082000bcf462a20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820800367d082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082000fdf1041041041041041041041041044208aa1041041087210410410410b721041041041041043fc84104104104104104112f21041041041041041041147210410410410410410410411772104104104104104104104104104111813a272104104104104104104104104104104104104111813ab72104104104104104104104104104104104104104111813ae721041041041041041041041041041041041041041041044604ecbc84104104104104104104104104104104104104104104104111813b5f21041041041041041041041041041041041041041041041041041041041044204e00107e8410410410410410410410410410410410410410410410410410410410410410410400111e8410410410410410410410410410410410410410410410410410410410410410410410410410410400141e8410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410400171e84104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104001a1e8410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410400201e8410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410009cfa104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104002bbe2082082082082082082082082082082082082082082082082211542081f90820820843908208208213e4208208208216e42082082082082087f908208208208208208208a3908208208208208208208208bb908208208208208208208208208d3908208208208208208208208208208eb90820820820820820820820820820820903908208208208208208208208208208208208209339082082082082082082082082082082082082082094b9082082082082082082082082082082082082082082082097b908208208208208208208208208208208208208208208208261e4208208208208208208208208208208208208208208208208208208270e4208208208208208208208208208208208208208208208208208208208276e420820820820820820820820820820820820820820820820820820820820820820800217d08208208208208208208208208208208208208208208208208208208208208208208208200091f42082082082082082082082082082082082082082082082082082082082082082082082082080025fd082082082082082082082082082082082082082082082082082082082082082082082082082082082082000a9f4208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208002d7d08208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208002fbd082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082080032bd0820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820800373c41041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041044208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208200124f017c3e0592fc10ccf837f2f (by decide) (by decide) (by decide) (by decide +kernel)

private theorem piece50 : Works 130000000 400000000 2 1 2 2 4 156215336731 :=
  combine 69423810841 86791525890 (by decide) (by decide) piece48 piece49 (by decide)

private theorem piece51 : Works 130000000 400000000 2 1 2 1 2 247169574720 :=
  combine 90954237989 156215336731 (by decide) (by decide) piece47 piece50 (by decide)

private theorem piece52 : Works 130000000 400000000 2 1 2 0 1 249497208617 :=
  combine 2327633897 247169574720 (by decide) (by decide) piece46 piece51 (by decide)

private theorem block12 (k : ℕ) (hl : 130000000 ≤ k) (hu : 400000000 ≠ 0 → k ≤ 400000000) :
    rho k ≤ 1810/7254 :=
  from_tree 130000000 400000000 249497208617 k (by decide) hl hu piece52 (by decide)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece53 : Works 400000000 1400000000 5 1 2 0 1 4793688 :=
  checked 12 0x21155555555508aaaaaaaa1155555508aaaaaa439373fe422aaaaaaa84555555422aaaa3791f21155555508aaaaa1155508a87e2fcab908aaaaa1155508a87e2fc845555508aaa2b8ef4de00127e84555555422aaaa37908aaaaa1154204e5508aa1150fc539772115555422aaa1150fc5f908aaaa8de7bc00213d08aaaaaa845555508aaa84543f17e422aaaa379ef21155555508aaaaa1155508aaa2b8d72de87c00273c00adf80242f (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece54 : Works 400000000 1400000000 3 1 2 1 3 2366554523 :=
  checked 141 0x21155555508aaaaa1155551bc83908aaaaaa845555508aaa2b8ef2115555422aa8ae3bd5b908aaaaaa845555508aaa2b8ef2115555422a8409caa1150fc87908aaa84543f17ea3c845555508aaa84543f17e422aaa1045508138a721150fcc7908aa10272a845441108138bf211510410442081f907211542081f908138f77be422aaa11542081f908138f721150fcef80091fa115555422aaa1154204e23c87908aa10272a841154204e42081f90f210455082082b90813927211542210270ee37c0021bd08aaa845508a87e29c845508207e422a1f908aa102711e71c84555422a84103f14e422aa8ae69c00273c00b7780333f422aaaa84555422aa8ae35c845555508aaa84543f17e422aaa1150fc5fa3f2115422a1f95422a844204e1dc841044204e29c84543f42e422a844204e1dc841041108138bf211510410410442081f937211542081f908138f700088f422aaa1045457211542081f908138f721150fd2f800a27a1155508a87e422a84103f21150fc879088409caa1044204e23c8411515c8455081388f4fe422a841044204e29c841041108138bf2104545721041041bc841045444204e35c00207d08aa1040fc84104106f21041044204e2fc84543f21040fc841041041042dc8410410410410410410410410469c8410410410410410410410410410410410410410410410410410410410413cf21045508208208438410442081f9b70016ff422aaa1150fc8411542081f8bf21045508139082082b844204e63c84550820820de42082082084f84104420820ae99c8410455088409c3b90f000e4f00717e84555422a84103f210271ee422a84103f21041057210272ee422a84103f2104105721027210272102742e422a84103f2102721027210272104105721044204e23d67908aa104105721027210272102721040fc84104106f210410410410433c84104104104104104112f21151041044204e3bc0030bd08aa1040fc8410410421c841041041042dc84104104104104104112f21041041041041041041041041041041041041049fc84104104104104104104104104104104104104104104104104104104104edc2210410410410442081f93700171f422a8410415c84104106f2102721027210272102721040fc84104104109f210410410410410e7210410410410410410410410410411d721041041041041041041041041041041207210410410410410410410410410410410410410410412c708208221151041041041041041108208208439f7001cef4208aa10410410427c8410410410410439c8410410410410410ff2104104104104104104114721041041041041041041041177210410410410410410410410410411d721041041041041041041041041041041041041041297082082082082082082082082088410410410410410410410410410411ef001daf422a8410415c84104106f08208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208006b7d08aaa84543f2115420820ae4204e43c8455082082b8411081393f2115420820ae1041044204e5bc84550820820de104104104104420820ae85c84544104104104104104104104110820820820820873acf21041041041041041041041041041041041041049fc208845508207e4204e4204e4204e42082083790820820820820873908208208208208208208208231e104422a84103f210410410870820822104105746e001e1e00a73c05bafa115555422aaa1150fc5f908aaa845508207e29c84543f31e422aaa11542081f908208208208219e4204e7bc84115420820ae42082082082082087f844204e99c841154204e42081f90822102711e71c00377d08aa10272a84543f2115420820ae4204e43c845508207e4204e42082082084f9082082082085b844204ec1c84115420820ae4208208379082082082082087384104420820aed1c84550820820de42082082084f841041041041041108208208208219ee1c845508207e4204e4204e420820ae420820820820821ce4208a882210271aef5c0084bd08aaa841154204e29c8455082082b844204e49c845508207e10411081393f2115420820ae1041041108139872115420820ae104104104104110820820843a47210454410410410410410411082082082085ba57211542081f8410410410410410410410410410410410412e72104104104104104104104104104104104104104104104104104135708208841154208208210e4208208208216e420820820820820820820822ee42082082082082082082082082082082090f841041041108a8820820820820820884104104109f41e00225e00d23d08aaa845508a87e29c8455088409c3b908a87e51c844204e550820884103f17e422a208208216e422a84103f210271eeddc845508207e420822102714e420822a379082082082082087390820820820820873908aa1040fc2088409c9380057fa1154204e420820ae4204e4204e4204e42081f908208208213e420820820820821ce420820820820820820820820820820820820820820957841041108aa1040fc2082082082082082088410410410410cf57e00297e84555422a84103f210271ee4208aa1041057210410410410410e72102746e422a84103f2104105721041041087210410410427c8410410410410439c2082082210410410410433c0028fd08aaa845444204e29c841151044204e35c8454410410410410445c8455082082084390822102711e69c0029bc00edf804bff0170fe071d7d08aaaaaa845555508aaa84543f17e422aaa1150fc5fa3f2115555422aaa1045508138a7211542081f8a7211554574ee422aaa11542081f908a87e43c84555422a1f8bf4ee0016be845555508aa10272a53908aaa845508207e29c84543f31e422aaa1150fc84543f211542081f90820820843908139a72115420820ae42082082082082087f844204e93c841154204e4204e42210270ee65c00397d08aaa84543f21150fc845508207e4204e3dc845508208208213e420820820820867844204e99c845508207e4204e4208208210e4208208208208679082082082082082088b841108207e0011de84115420820837908208208208219e10410410410411082082082085bb9f211542081f90813908139082082b90820820820820873908a8822102717eefc008abd08aaa845508a87e29c8455082088409c53908a87e5dc845508207e42088409c4790822a2b9082082b90822102711ec5c84115420820ae422a1f908207e4208208210e4208208208208208208208208c7908aa10270820884103f27e0015de84555422a1f908aa10410572102721e422a8410415c20884103f2ae422a845508207e29c878004af8021bf00b59e845555508aaa84543f17e422aaa1045508207e2fc84543f34e422a8409caa115420820ae42081f9272115420820ae42082082084f844204e7bc845508207e29c0026fd08aa1040fcaa10455082082084390813957211542081f9082082b908208208213e1044204e9bc841045441041041044208208379af21154208208379082082b95700105f422aaa1154204e23c845508207e420820837908207e69c84550820820de10411081396f21041151041041108139372115420820ae1041041041041044208208210e97c845508207e420820ae1041041041041041041041041041108208208208208208208208bb80048fa115104104104104104104104104104104104104104104104104cfc845508207e4208208208216e4208208208208208208208208208df84422a2082088409c7780049f802b4f422aaa1041154204e2fc845508207e1044204e49c845508207e10411081393f21151041041044204e47c845508207e10410410410410442082082084fa5f2115420820ae1041041041041041044208208208216eafc84104104104104104104104104104104104104127f210410410410410410410410410410410410410410410410410410410413b70822115420820ae4208208208216e42082082082082087f841041108a8820820820884104106f2fe00133e00b47d0822a8410415c84104104109f210410410410433c84104104104104104112f21041041041041041041147210410410410410410410410411a721041041041041041041041041041041207210410410410410410410410410410410410493c8410410410410410410410410410410410410410412af210410410410410410410410410410410410410410410410413272104104104104104104104104104104104104104104104104104135721041041041041041041041041041041041041041041041041041041041041041041041000477a1041041041041041041041041041041041041041041041041041041041041041041041041041040013be84104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104100063f88208208208208208208208208208208208208208200519f422aaa1154204e23c841154204e4204e3dc845508207e4204e4204e4204e42088409c47a4f210455082082b9081390813908207e420820ae42082082082082087f9082088409c53800457a10455081390813908139081390820820843908208208213e42082082082082082082082082082082090f84422a208208221040fc8f8006b7a10455082082b9081390813908139081390820820de420820820820867908208208208208208208208231e420820820820820820820820820823ae10410411082082082082082082210410410427cfb8009f7a115420820ae4208208208216e420820820820821ce420820820820820820897908208208208208208208208208d390820820820820820820820820820823de104104104104104110820820820820820820822be0029fe22115550822a8409c53908aa102721040fc8409ca390822a8410410421c2088409cc3908aa1040fc84104106f0820822104105743e422a84104106f082082082082082088410410410410cf5ae422a8410415c2082082082082082082082082082082082097f84422a8411081388f210410442081f8d721040fc84104104109f210410410410410410410457c2211542081f908208208213e104422a20820884103f20eb3c003dfc014e78075cf0288de845555508aaaa8de422aaaa84555422a1f8bf211554573ae422aaaa84555422a1f8bf21155508aa102711e4208a888409c5f908a87e97c84555422a8409c4790f000a2f422aaaa84555422a1f8bf21154204e550822a2088409c6b908aa1040fc53a77211555088409c3b908a882088409c6b908a88208208221040fc9b90820820820820821fe422a84103f210410410872102734e00193e84555422a22102714e422a2082210271ae422a2082082088409c8f90820820de420820820820867908208208208208208208208208208208208208208208208208208208208208208200085f420822a8410410410410439c20884103f42e002f1e84555422a1f90822a8409c53908208aa10410410410b7088409cdb908aa1040fc841041041042dc20822104105749e422a8410415c841044204e29c841041041042dc8455082082b9081390f74e0026de01067d08aaa845508207e4204e3dc845508207e422a1f908a87e422a1f9df2115420820ae4208208379082082088409c6b90884103f11e4208208210e422a84103f088409c878004f7a115420820ae42082083790813908a87e420820ae4208208208208679082082082082082082082082082082090390822a2082210271de001b3e84550820820de4204e4204e4204e42081f9082082b908208208213e4208208208208208208228e4208208208208208208208208234e1041108aa1040fc20820820820884104106f3fe00249e8455082082b9081390813908139081390813908207e420820837908208208208219e4208208208208208208208208208208f790820820820820820820820820820820903908208208208208208208208208208208208249e4208208208208208208208208208208208208208208208208208208208208209ff84104104110822a8410415c2082082082082082082082088410410410410410ff6fe004d9e22115550822a84103f17e422a8410415c8410410421c8409cdf908aa1040fc84104106f210410410410b70822102753e422a84104106f0820820820884104106f42e422a8410415c84104104109f082082082082082210410410410b76ae422a84103f08208208208208208208208208208208208208208208208208209f7841108aa1041041bc841041108138bf2104545721041041087210410410410410e721041041041041041041041041041041041041041041041041041041041041041000417882210455082082084390820820820820873841044208a8820820884104106f2cefbc0065bc01d0780955f422aaa1154204e23c8455515caa1155508aa102711e422a84103f2104105721150fcc7908aa10272a84543f21effc84555422a8410415c8409c87908aa10272104105721027211510573be422a84103f210410572102721041057210410410427c845441108138bf74e422a8410415c8410410410410cf210410410410410410410457c2211542081f841041108207e5bc00277d08aa10272a841151108138bf211542081f841044204e4fc84544104104110820820de59c84550820820de42088409c4798f000c7f004d1e84555422a8409c47908a87e422a8410415c5f90822a84104106f21041041041041043fc84543f4fe422a8410410421c841041041042dc8410410410410410410410410411bf0884103f00086f422a8410415c84104106f210410410410b7210410410410410e721041041041041041044bc20820820884104104109f000bef422a84103f2104104108721041041041041043fc8410410410410410445c84104104104104104104115f08208208208208208208841041041041041041041045dc0040fc4422aaa1151044204e2fc845441041108138ef211510410410411082082b96721041041087210410410410410e7210410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410006b78822115420820ae420820820820821ce4208208208208208208208208208df84104422a20820820884104106f2ce00163e00967c02b9fa1155554208aaa841154204e29c9f908aaa84543f211542081f8a721154208208379082082082085b90813a0721154208208378410442081f9872115420820820820867908a888409c53a07000f3f422aaa1154204e23c8411542081f9081390f211542082083790820820843844204e7bc8455082082b908208208213e1041108207e8dc845508207e4208208210e10410410410411082082082085bb0f2115420820ae1041041041041041041041041041108208208208208208208208208208209038004b7888410455082082082085b9082082082082082088b841044208aa102721041041bc20820822104110820820de3bd678005cf802a8f422aaaa84555422a1f8bf21155508aa102711e4208a882210271ae422a2082088410415c8f908aa1041041bc8411081388f31e00143e84555422a22102714e422a2082210271ae422a208208221040fc8f908a8820820820820820822be42082082082082082089784420822a841041041042dc2082088454410410410442082083797f6ae00279e84555422a84543f14e422a84103f2102721040fc845444204e29d17908aa10410572102721040fc84104104109f21041041041041041044bc22115420820ae104104110820820de73c002d3d08aa10272a845508207e42088409c4795f211542081f908208208213e1044208208208216e9fc84555422a22102714e4208a88208221041041bca7908aa102721040fc845508207e42088409c4795f4fe00151e0053bc0144f804b4f0115be04597c1002f83b39f (by decide) (by decide) (by decide) (by decide +kernel)

private theorem piece55 : Works 400000000 1400000000 3 1 2 0 1 2371348211 :=
  combine 4793688 2366554523 (by decide) (by decide) piece53 piece54 (by decide)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece56 : Works 400000000 1400000000 3 3 4 0 2 90992138751 :=
  checked 121 0x84555555422aaaa84555422a1f8bf21155508aaa2b8d74ae422aaaa84555422a1f8bf21155508aa104105721150fc93908aaa84543f17ea3c845555508aaa84543f17e422aa8ae75c00307d08aaaaa1154204e5508aaa2b92721155508aa1027210271be422a84103f2102721154204e23cd7908aa10272a84543f21e0011be84555422a8409c47908aa1040fc8410415c8409cbb908aa1040fc8409c8409c8410415c844204e1dd33908aa1040fc8409c8409c8409c84104106f210410410410410e721151041108138d700087f422aaa1151108138a7211542081f84110813927211542081f8a768e00351e845555508aaa8455081388f21150fcbb908aaa845444204e29c845508207e1044204e49c845508207e29da3908aaa845508207e29c84543f31e001cde00ddbd08aaaaa1155508a87e2fc84555422a8409c47908aa1027210271be422a1fa7f21155508a87e422a1f908aa10410572104105727e422a84103f21044204e23c84543f38e0011fe84555422a1f908a87e422a1f908aa1040fc53908aa1041041bc84104104109f21041108138a74de422a84103f210410410872104104104104104104104117721041041041041041041041041046fc221040fc002afd08aa1040fc841044204e29c84420820ae29c8411542081f8bf65e00381e84555422a84103f210271ee422a1f908a87e422a8410415c8409c87908aa1040fc84104106f210410410410410e72102753e422a8409c8409c8409c84104106f21041041041041043fc84104104104104104112f2104104104104104104114708221150fc00327d08aa1040fc8410415c8410410421c841041041042dc8410410410410410ff210410410410410410410410411a708208208221041041087000ddf4208aa1041041bc8410410410410cf21041041041041043fc84104104104104104112f210410410410410410410410410411d7082082082082082210410410410410e70010cf422a84103f21041044204e2fc841041044204e35c8411082082b8bf210410410410b721041041041041043fc841045441108138ef000d2f008f9e845554208aa102714e422a8410415c8409c8409caf90822a8410415c8409c84103f2104105741e422a84103f210272102721041057210410410410410e72102764e4208aa104105721040fc841041041042dc8410410410410439c84104104104104104112f210410410410410410410410410411d721027000daf422a8410415c84104106f210410410427c8410410410410cf21041041041041041044bc8410410410410410410410410469c20884103f000daf4208aa1041041bc8410410421c8410410410410cf21041041041041041041147210410410410410410410411770820820820884104104109f000e2f422a8410410421c841041041042dc8410410410410439c8410410410410410445c84104104104104104104115f0820820820820820820820820884104104104104104104115f00118f422a84103f2104105721041041bc841041041042dc8410410410410439c20820820820820820820820820820820820820820820820822104104104104104104104104104104104104104104104104104cfc00517c4422a8410415c841044204e29c84543f2104545721041057210410410410410e721041041041041041041041041041041041237082210455082082b8410411082082b9b70010ef00ea5e845555508aaa2b908aaa8455081388f21150fcbb908aa10272a841151108138bf211542081f84104110813957211542081f8a77be422aaa1151044204e2fc8454410442081f8ef211510410410442081f937211510410410410410410457c841154208208210e4204e55c0035fd08aaa844204e1dc845441108138bf21041044204e2fc841041041044204e41c84420820ae29c841041041042dc8410410410410410410410410469c84104104104104104104104104104104104104104104104104104104104104104104104100048fa10455082082082085b8410442081f9e7001cdf422a84103f21044204e23c841041044204e35c84543f21150fc8410415c84104104109f210410410410410e721041041041041041041041041041041041041049fc20822115420820ae4208208379082082082085b84104104110820820843b7700182f422aaa11542081f8a721045508208208439082082b9872115420820ae420820820820867841108207e93c841154204e4204e42081f90820820de4208208208208208222e4208208208208208208228e1041044208208210e0016de84555422a8409c4790822a22102717e422a2082088410415c8f908a8820820820822104104108735e4208aa1041041bc8411081388f34e001b9e0094fc03bdf81653f422aaaa84555422a8409c47908a87e5dc8455081395422a84103f210271ee422a8410415c84104106f2102734e422a1fbff21154204e5508aa1040fc84103f21e422a8410415c84104106f2102734e422a84103f21041041bc84104104109f21041041041041043fc8409dbf908a87e001efe845554208aa1040fc5f90822a8410410421c8409cab908aa1041041bc8410410410410cf21041041041041041117210276be4208aa1041057210410410410b721041041041041041117082088409dc790822a8410410421c841041041042dc8410410410410410ff0820820884103f7de422a8410415c8411081388f2ee003ede84555422a84103f21041041bc84103f34e4208aa1041057210410410410b7210410410410410411172102768e422a84104106f21041041087210410410410410e70822102762e422a84103f21041041bc841041041042dc8410410410410cf0820822102778e422a8410415c84104104109f21041041041041043fc20820820820822104104108700086f4208aa10410410427c8410410410410cf082082082082082082210410410410b700082f422a84104106f21041041087082082082082082082082082082082082082082082210410410410410410410410410410410487c00337d08aa1041041087210410410410b72104104104104104104104104104104104123721041044204e2fc0028bc021ffa1155508aa102711e422a84104106f210410410427c8409cf7908aa1040fc84104106f210410410410b7210410410410410e7088409dcb908aa104105721041041087210410410427c2082088409d73908aa1040fc84104106f210410410427c20820820884103f5fe4208aa1041041087210410410410433c208208208208221041041bdb7908208aa1041041087210410410410b7210410410410433c2082082082082082082082210410410410433c002abd08aa1040fc84104106f210410410427c20820820820820820820820820820884104104104104104104104118f000b3f422a8410415c2082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082000cef1108aa1040fc8409c8409c8409c8409c8410415c8410410421c8410410410410410445c84104104104104104104104104104104121f082211510410410442081f93700105f00af3e845554208aa102714e422a84103f0822102724e422a8410415c2082088409cb7908aa1040fc8410415c84104106f082082088409d43908aa1040fc8410415c20820820822102743e420822a2082082082082088409cd7908aa1041041bc20820820820820820884103f4be422a84103f2104105708208208208208208208221041041bd87908aa1041041bc2082082082082082082082082082210410410410b76fe422a8410415c2082082082082082082082082082082082082082088410410410410410410451c00267d08aa1040fc2082082082082082082082082082082082082082082082082082082080021bd0822a20820820820820820820820820820820820820820820820820820820820820820820800253d0820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820800373c4104104422a8410415c8410410421c841041041042dc8410410410410439c8410410410410410445c8410410410410410410451c84104104104104104104115f210410410410410410410410410411d721041041041041041041041041041041041041041041041041327082082082082211510410410410410410410411082082082085ba870020af00ed9e84555422a22102714e420822102714e42082088409c5f908a8820820822102723e422a2082082082088409ca790820820820820822102729e422a20820820820820822102732e42082082082082082082082088409cef90820820820820820820820820822102741e4208208208208208208208208208221040fd1f908a882082082082082082082082082082082093390820820843908208208213e4208208208208208222e420820820820820820820822ee420820820820820820820820820823ae4208208208208208208208208208208208208208252e42082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082000bef42082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082080031fd082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082080038bd08208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208200133f1041041041041041108aa1041057210410410427c8410410410410cf21041041041041043fc84104104104104104112f210410410410410410410410463c8410410410410410410410410410475c208208208208208208208208208208208208208208221041041041041041041041041041044208208208208208208208208208208240e00107e007f3c04abf8884555422a8410415c8409c87908aa1040fc8410415c8409c8409ce3908aa1040fc84104106f21027210272102745e4208aa104105721027210272102721040fc845444204e29d7f908aa1040fc8410415c8410410421c8409c8409c8409c8410415c8410410421c8410410410410439c841041108138bf000bdf422a84103f210410572102721027210272102721040fc8410410421c841041041042dc84104104104104104112f2104104104104104104104104104104104104104104104b7c8454410410442081f91f00140f422a84103f21027210272102721027210272102721041041bc8410410421c8410410410410cf2104104104104104104104104104104104123721041041041041041041041041041041041041049fc84104104104104104104104104104104104104104a5c8410410410410410410410410410410410410410410410410410410410410410410410410410400135e2088454410410410410411082082b9af00278f422a84103f2104105721041041bc8410410421c84104104109f210410410410433c8410410410410410ff21041041041041041117210410410410410410410457c841041041041041041041045dc8410410410410410410410410411bf210410410410410410410410410410410410410410412c72104104104104104104104104104104104104104104104104c3c208208208208845441041041041041041041041041044208208208208208222ed1c00affd0822a841041041042dc8410410410410439c8410410410410410445c84104104104104104104115f210410410410410410410410463c8410410410410410410410410410411ef2104104104104104104104104104104104104104104abc84104104104104104104104104104104104104104104104104104104104edc20820820820820820820822115104104104104104104104104104104104104104104104132700289f1041108aaa845508207e29c84115420820ae4204e49c845508207e4208208210e42082082084f90813a6f2115420820ae4208208208216e42082082082082087f84110813b47211542081f908208208213e42082082082082087f841041108207ed7c8455082082b90820820843908208208208219e10410410410410442082082084f80041fa104550820820de104104104104104104104104104104104420820820820820820820822ee00127e845441041041041041041041041041041041041041041041041041041041041108208208208208208208208208208208208208208208208208267e001d9e208221155508aa102711e422a22102714e422a2082210271ae422a2082082088409c8f908208208208221040fc9b908208208213e4208208208208208208208af9082082082082082082082082082082082082093384104422a84103f210410410427c84104104104104104104115f21041041041041041041041041041041041041049fc2082210455082082b84104104110820884104106f1de9fc00447c013978062df022b5e0bf7fc4 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece57 : Works 400000000 1400000000 3 7 8 0 4 69434135075 :=
  checked 157 0x845555508aaa8455081388f21150fcbb908aaa8455081388f211542081f90820820de4204e63c845508a87e29dcb908aaa8455081388f211542081f9082082b90813977210455082082b90820820de4204e422a1fa27211542081f90820820de4204e4204e42081f9088409c3bae721155508a888409c53908a87e63c004e3d08aaa841154204e29c845508207e420820ae4204e5dc845508207e4204e4204e4204e65c8455082082b908139081390813908207e422a22102714eb9c845508207e4208208379081390813908139082082b9082082082085b908a882088409c6b80048fa11542081f90820820de4204e4204e4204e42081f90820820de42082082084f90820820820820821fe4208208208208208208208208208208208208208252e420820820820820820820820820820820820820820820825ee422a2082082088409c8f800c47a1155508a888409c53908aa1040fc20884103f27e422a2082082088409c8f908aa1040fc538004a7803c3f422aaa1154204e23c84550820820de4204e49c84115420820837908139081398f211542081f9082082b908139081390813908207e9fc8455082082b90820820de4204e4204e4204e420820ae4208208210e420822102714e00111e8455082082b90820820de4204e4204e4204e42081f90820820de4208208208216e4208208208208208208208af908a882082210271de001b1e845508207e420820ae4204e4204e4204e4204e4204e420820ae4208208208216e4208208208208208222e42082082082082082082082082082082090f90820820820820820820820820820820820820933841108a882082082082210410572fe00301e84115420820ae4204e4204e4204e420820ae4208208208208208222e4208208208208208208228e420820820820820820820822ee4208208208208208208208208c7908208208208208208208208208208208243e4208208208208208208208208208208208208208208208208208208208276e104104104422a208208208208208208208208df8010efa1155508aa1040fc8409c7b908a882088409c6b90822a2082088409c8390822a2082082082088410415ccb908a882082082082082082082088410410410410439d5b908208aa10410410410b72104105739e0028fe01d5fd08aaa845508207e4204e3dc845508207e4204e4204e51c84543f211542081f8a721154208208379082082b95721045508208208439082082082082087390820820deabc845508207e420820ae4204e4204e4204e4204e42081f9082082084390820820820820873908208208208208208208208208237e4208208208208208208208208208208f7908a87e0023de841154208208379081390813908207e420820ae42082082084f90820820820820820820822be4208208208208208208208208c7908208208208208208208208208208208243e42082082082082082082082082082082082082082082082082099f84110884103f11e00345e8455082082b90820820843908139082082b90820820de420820820820820820897908208208208208208208a390820820820820820820822be420820820820820820820820820823ae42082082082082082082082082082082082082082082082082099f84104110820820de00361e8455082082b90820820843908208208208219e420820820820821ce420820820820820820897908208208208208208208208208d3908208208208208208208208208208208208249e42082082082082082082082082082082082082082082096f84104104104104104110820820820820821fe00399e84115420820ae4208208210e4208208208216e4208208208208679082082082082082088b908208208208208208208208231e4208208208208208208208208208208240e10410410410410410410410410410410410410410410410410410411082082082082082082082082082082082082082082082082082082082082082082082082082080026bc0112fa11542081f90820820de4208208210e1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041000f57a1155508aa1040fc22102721e4208a882088409c77908a882082088409c83908aa1040fc20820820822102733e422a2082082082082082088410410421d0790822a208208208208208208208841041041042dd43908208208208208208208208bb9082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082080032bc4422a84104106f210410410427c84104104104104104104104118f082210410410410b70008cf005ebe03a8bd08aaa8455081388f210455082082b908139272115420820ae42082083790820820843908207e9bc8455082082b90820820de4204e4208208208216e420820aec1c845508207e42082083790820820843908208208213e420820820820867908208208208208739081380050fa10455082082b90820820de42082082084f9082082082085b908208208208208208225e4208208208208208208208af908208208208208208208208208208eb90813800847a11542081f9082082b908208208213e420820820820867908208208208208208225e4208208208208208208208208c7908208208208208208208208208208eb9082082082082082082082082082082082082082082082097b844204e002dfe845508207e4208208210e42082082082082087f9082082082082082088b90820820820820820820822be4208208208208208208208208208208f7908208208208208208208208208208208208249e1041108207e002a1e8455082082b9082082082085b90820820820820873908208208208208208225e4208208208208208208208208234e4208208208208208208208208208208f7908208208208208208208208208208208208208208255e104104104420820837800befa10411542082083790820820820820821fe420820820820820820897908208208208208208208208bb908208208208208208208208208237e4208208208208208208208208208208240e4208208208208208208208208208208208246e10410410410410410411082082082082082088b800e17a115420820ae4208208210e420820820820821ce42082082082082087f908208208208208208208208bb908208208208208208208208231e4208208208208208208208208208208208208208252e104104104104104104104104104110820820820820820820822be00343e8455082082b90820820de4208208208216e4208208208208678410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410411082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082000f7f004bde208221154204e5508a888409c53908a882088409c6b908a882082088409c83908a8820820822102723e422a2082082082088409ca790884103f11e4208208208208208208208208234e4208208208208208208208208208208f79082082082082082088b9082082082082082082082082082082082091b9082082082082082082082082082082082082082082082082082082082082082082082082082082082082000a9f104104422a84103f2102721040fc8410410410410cf21041041041041043fc84104104104104104112f08208208221041041087000c2f006c7e0420bc4104 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece58 : Works 400000000 1400000000 3 15 16 0 8 39815016765 :=
  checked 140 0x2115555422aaa1150fc5f908aa10272a845444204e29c84543f3be422aaa11542081f844204e43c845441044204e35c845441041044204e41c84543f00084f422aaa1154204e23c845508207e4204e3dc845441044204e35c845441041108138ef2104544104104110813937211510410410410411081396721154204e23c003f7d08aaa8455081388f21151044204e2fc845508207e10411081393f21151041041108139072115104104104110813937211542081f841041041041041108207e7fc845508207e104104104104104104104420820837a8f2104550820820de4204e4fc0061bd08aaa845508207e4204e3dc845508207e11081390f21045441044204e3bc845441041044204e41c841041041044204e41c8454410410410410411081397f2115104104104104104104104420820837a27210454410410410410410410410410442082082084fab7210410410410410410410410410410410487c84550820820de4208208208216e420820820820821ce4204ec5c00943d08aaa845444204e29c845441108138bf2115104104110813907211510410410411081393721045441041041041044204e5fc841151041041041041041108139af21041041041041041041108207e6bc845508207e10410410410410410410410442082082084faef210410410410410410410410410410410410412672115104104104104104104104104104104104104104104104104cfc84544104104104104104104104104104104104104104104104104104104edc84104104104104104104104104104104104104104a5c8455082082b908208208213e42082082082082087f841044204ed1c00e8bd08aaa845441108138bf21151041044204e3bc8454410410411081391f21151041041041044204e53c8411510410410410411081397f2115104104104104104110813997211510410410410410410410411082082ba272104544104104104104104104104110820820843a87211510410410410410410410410410410410412672104104104104104104104104104104104104104104104104c3c8410410410410410410410410410475c84104104104104104104104104104104104124f21041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041040019be22115420820837908208208213e420820820820821ce1041041108207ee3c0112bd08aa104105721041108138a721041041044204e3bc841041041044204e41c8454410410410411081394f21151041041041041044204e5fc845441041041041041044204e65c841041041041041041041108139af21150fc8410415c84104104109f21041041041041043fc8410410410410410445c84104104104104104104104118f210410410410410410410410410410410412372104104104104104104104104104104104104104104abc8410410410410410410410410410410410410410410410410410410410410410410410410410410410410410400165e2082082088411542082082084f908208208208219e4208208208208208222e1041041041041041044208208208216e00155e010e3d0822a8410415c84104106f21041041087210410410410b7210410410410433c8410410410410410445c8410410410410410410451c84104104104104104104115f2102721041041041041041041041041046fc8410410410410410410410410410475c84104104104104104104104104104104121f2104104104104104104104104104104104123721041041041041041041041041041041041041267210410410410410410410410410410410410410412972104104104104104104104104104104104104104104104104c3c84104104104104104104104104104104104104104104104104c9c84104104104104104104104104104104104104104104104104104d5c84104104104104104104104104104104104104104104104104104136f2104104104104104104104104104104104104104104104104104104138721041041041041041041041041041041041041041041041041041041041041041000417a1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041000687a104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104002bbe208208208208208208208841045508208208439082082082085b90820820820820873841041041041041041041041041041041041041041041108208208208208208208208208d38007af808f3f422a84103f21041041bc841041041042dc8410410410410439c8410410410410410445c8410410410410410410451c84104104104104104104104118f21041041041041041041041041046fc8410410410410410410410410410475c8410410410410410410410410410410481c8410410410410410410410410410410410410410412af21041041041041041041041041041041041041041041041041041041387210410410410410410410410410410410410410410410410410410410413b721041041041041041041041041041041041041041041041041041041041041041040010be84104104104104104104104104104104104104104104104104104104104104104104104100048fa1041041041041041041041041041041041041041041041041041041041041041041041041041041041041040015fe8410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410400171e84104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104001c5e8410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410400219e8410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410400261e208208208208208208208208208208208208208208208841045441041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041108208208208208208208208208208208208208208208208208208208208208208208208200091f0034de02bf7c4104104 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece59 : Works 400000000 1400000000 2 1 2 4 16 46887879045 :=
  checked 154 0x211542081f95422a8410415c841041041042dc84104106f46e422a8410415c8410410421c841041041042dc84104104104104104112f210277ee422a8410415c84104106f21041041087210410410410b7210410410410410411172104104104104104104104117721041041041041041041041041041047bc8409c00417d08aa1040fc8410415c84104106f21041041087210410410410433c8410410410410410410451c8410410410410410410410410411bf21041041041041041041041041041041041237210410410410410410410410410410410410410410410410413272102700197f422a8410415c8410410421c841041041042dc8410410410410439c8410410410410410445c8410410410410410410410410469c84104104104104104104104104104104104124f210410410410410410410410410410410410410410412c7082210270018af4208aa10410410427c8410410410410439c8410410410410410ff2104104104104104104114721041041041041041041041177210410410410410410410410410411d721041041041041041041041041041041041041041297210410410410410410410410410410410410410410410410410410410413b708208221027001f6f422a84104106f210410410410410e72104104104104104111721041041041041041041147210410410410410410410410463c8410410410410410410410410410475c841041041041041041041041041041041048dc84104104104104104104104104104104104104104104104104c9c2082082088410415c00787d08aa1041057210410410427c8410410410410cf2104104104104104111721041041041041041041147210410410410410410410410410410410487c84104104104104104104104104104104104104127f210410410410410410410410410410410410410410412c72104104104104104104104104104104104104104104104104104104dbc208208208208208841041041042dc0093bd08208aa1041041bc841041041042dc8410410410410439c8410410410410410ff210410410410410410410457c8410410410410410410410410411bf210410410410410410410410410411d72104104104104104104104104104104104104104104abc84104104104104104104104104104104104104104104b1c84104104104104104104104104104104104104104104104104104d5c2082082082082082082082088410410410410410445c00acbd08aa1040fc84104106f210410410410b721041041041041041117210410410410410410410457c84104104104104104104104118f210410410410410410410410410411d7210410410410410410410410410410410487c8410410410410410410410410410410410410499c8410410410410410410410410410410410410410412af2104104104104104104104104104104104104104104104104104cfc2082082082082082082082082082082082088410410410410410410410410469c00be3d0822a8410410421c8410410410410439c8410410410410410ff21041041041041041044bc8410410410410410410451c841041041041041041041045dc8410410410410410410410410411bf210410410410410410410410410410410487c8410410410410410410410410410410410410410410412df2104104104104104104104104104104104104104104104104c3c20820820820820820820820820820820820820820820822104104104104104104104104104104104104104104104104104104138700315f4208aa1041041bc84104104109f210410410410b721041041041041043fc8410410410410410410451c84104104104104104104104118f21041041041041041041041041046fc8410410410410410410410410410475c2082082082082082082082082082082082082082082082082082082082082082082082082082082082088410410410410410410410410410410410410410410410410410410410410410400105e00a3fc41041041041041108aaa841151108138bf2115420820ae1044204e4fc845508207e420820ae1041108139bf2115420820ae42082083784104110813a07210455082082b841041041108139b72115420820837841041041041108139e7210454410410410410411081399721041045441041041041041044204e77c845508207e42082083784104104104104104104110813adf211542082083784104104104104104104104110813aa72115420820ae104104104104104104104104104110813ad72115420820837841041041041041041041041041041044204ec7c84115420820ae420820837841041041041041041041041041041041041041041108208208438004bfa104115104104104104104104104104104104104104104104104104420820820820867800467a115420820ae10410410410410410410410410410410410410410410410410442082082082082087f800517a104115420820837841041041041041041041041041041041041041041041041041041044208208208208208208228e0017be8455082082b8410410410410410410410410410410410410410410410410410410410410400125e8411510410410410410410410410410410410410410410410410410410410410410410410410004bfa10454410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410005f7a11542081f84104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104001ebe845441041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041040023de845508207e1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041000b6fa104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104002c7e2082082082082082082082082088411542082083790820820843908208208213e4208208208216e420820820820821ce42082082082082087f9082082082082082088b908208208208208208225e4208208208208208208208af908208208208208208208208bb908208208208208208208208208237e4208208208208208208208208208208f790820820820820820820820820820820820820824fe4208208208208208208208208208208208208208209579082082082082082082082082082082082082082082082097b90820820820820820820820820820820820820820820820820993908208208208208208208208208208208208208208208208208208208208209f390820820820820820820820820820820820820820820820820820820820820820820800223d0820820820820820820820820820820820820820820820820820820820820820820820820820820800283d08208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208002e3d0820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820800343d0820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820800403d08208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208200139f420820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820800577c4104104104104104104104104104104104104104104104104422a84103f21041041087210410410427c841041041042dc8410410410410410ff2104104104104104104114721041041041041041041041177210410410410410410410410411a7210410410410410410410410410411d7210410410410410410410410410410412072104104104104104104104104104104104104126721041041041041041041041041041041041041041297210410410410410410410410410410410410410410410412f72104104104104104104104104104104104104104104104104c3c84104104104104104104104104104104104104104104104104104104e1c84104104104104104104104104104104104104104104104104104104104edc84104104104104104104104104104104104104104104104104104104104104104100042fa10410410410410410410410410410410410410410410410410410410410410410410410400123e8410410410410410410410410410410410410410410410410410410410410410410410410410004bfa10410410410410410410410410410410410410410410410410410410410410410410410410410410410400153e8410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410005afa10410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410005f7a1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041000657a10410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410006e7882082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082088410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410400255e02f9fc0b6bf8243bf (by decide) (by decide) (by decide) (by decide +kernel)

private theorem piece60 : Works 400000000 1400000000 2 1 2 3 8 86702895810 :=
  combine 39815016765 46887879045 (by decide) (by decide) piece58 piece59 (by decide)

private theorem piece61 : Works 400000000 1400000000 2 1 2 2 4 156137030885 :=
  combine 69434135075 86702895810 (by decide) (by decide) piece57 piece60 (by decide)

private theorem piece62 : Works 400000000 1400000000 2 1 2 1 2 247129169636 :=
  combine 90992138751 156137030885 (by decide) (by decide) piece56 piece61 (by decide)

private theorem piece63 : Works 400000000 1400000000 2 1 2 0 1 249500517847 :=
  combine 2371348211 247129169636 (by decide) (by decide) piece55 piece62 (by decide)

private theorem block13 (k : ℕ) (hl : 400000000 ≤ k) (hu : 1400000000 ≠ 0 → k ≤ 1400000000) :
    rho k ≤ 1810/7254 :=
  from_tree 400000000 1400000000 249500517847 k (by decide) hl hu piece63 (by decide)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece64 : Works 1400000000 6000000000 5 1 2 0 1 4170251 :=
  checked 12 0x21155555555508aaaaaa84555546f2a84555555422aaaaa90e4dd4b908aaaaaaaa1155555508aaaa8de47c84555555422aaaa84555422a1f8bf2ae422aaaa84555422aa8ae35c845555508aaa2b908aaaa8de61d8f80054fa1155555508aaaaa1155551bc83908aaaaa1154204e5508aaa84543f17e63c845555508aaa84543f17e422aaaa379ef00087f422aaaaaa115555422aaa1150fc5f908aaaa8de7bc84555555422aaaa84555422aaa1150fc5f93f3aea1c002a7c00bf78027bf (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece65 : Works 1400000000 6000000000 5 4 6 0 3 562532869 :=
  checked 141 0x84555555422aaaaaa1155551bc8f908aaaaaa845555508aaa2b8ef2115555422aa8ae3bd5b908aaaaaa845555508aaa2b8ef2115555422a8409caa1150fc87908aaa84543f17ea3c845555508aaa84543f17e422aaa1045508207e2fc84543f34e422a8409caa1151044204e2fc845441041108207e41c845508207e4204e3ddef908aaa845508207e4204e3dc8455515cfb80094fa115555422aaa1150fc5f908aaa8455081388f21e422aaa1154204e23c841154204e42081f90f210455082082b9081392721155508aa102711e43c00267d08aaa84555422a1f8bf21155508207e422a1f908aa1040fc539f721155508aa102711e422aa8ae63c0028bc00d278036ff422aaaa845555508aaa2b8ef2115555422aaa1150fc5f908aaa84543f17e8fc84555422a1f95422aaa11081387721041108138a721150fd17908aaa844204e1dc841041108138bf211510410410442081f937211542081f908138f70008bf4208aaa845508207e4204e3dc84543f3ee00281e84555422aa8ae422aaa11081387721150fcaf908aa1154204e23c8411081388f2115104104110813907211542081f8a775e422aaa1151044204e2fc845441044204e35c845441041041108207e4dc84104106f21045444204e2fc0028fd08aa11081387721041108138a721041044204e2fc84543f21040fc841041041042dc8410410410410410410410410469c8410410410410410410410410410410410410410410410410410410410413cf21045508208208438410442081f9b70017df422aaa1045508207e2fc8455082082b844204e49c84550820820de104104420820ae6dc8410455088409c3b90f000b4f0077de84555422a84103f210271ee422a84103f21041057210272ee422a84103f21041057210410410872102721150fd47908aa1040fc8409c8409c8409c8410415c8411081388f59e422a8410415c8409c8409c8409c84103f21041041bc8410410410410cf21041041041041041044bc845508207e1041044204e55c0033fd08aa1040fc84104106f2102721027210272102721040fc8410410421c841041041042dc84104104104104104112f21041041041041041041041041041041041041049fc84104104104104104104104104104104104104104104104104104104104edc2210454410410410442081f967001bff422a8410415c8409c8409c8409c8409c8409c84103f210410410427c8410410410410439c84104104104104104104115f21041041041041041041041041046fc84104104104104104104104104104104104104104104b1c208208845441041041041041044208208210e7dc006b7d08aa104105721041041bc8409c8409c8409c8409c84103f210410410427c8410410410410439c8410410410410410ff21041041041041041041147210410410410410410410410410410412072104104104104104104104104104104104123721041041041041041041041041041041041041041297082082082082082082082082088410410410410410410410410410411ef0024df422a8410415c84104106f210410410427c841041041042dc2082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082001dcf422aaa1150fc8455082082b9081390f2115420820ae1044204e4fc8455082082b8410411081396f2104550820820de104104104104420820ae8bc84550820820de104104104104104104104110820820820820873b4f210411510410410410410410410410410410410410412c7082211542081f90813908139081390820820de420820820820821ce4208208208208208208208208c7841108aa1041041bc2082088410415cdb800707802a8f018d9e845555508aaa84543f21154204e23cbb908aaa845508207e29c845508207e4204e3dd23908aaa845508207e42082082084f908139bf210455082082b841108139572104550820820de42081f90822102711e83c002fbd08aaa84543f21150fc8455082082b9082082b93f21154208208210e4208208208216e110813a37211542081f90820820de104104420820ae87c84550820820de42082082084f841041041041041108208208208219ee1c845508207e420820837908139082082b908208208208208739082088409c53bef001dff422a8409caa1045508207e2fc8455081390820820de11081398f210455082082b9082082084384110813a072115420820ae4208208210e1041044204e87c8455082082b908208208438410410410411082082baaf2104550820820de104104104104104110820820843aa7211542081f8410410410410410410410410410410410412e72104104104104104104104104104104104104104104104104104135708208841154208208210e4208208208216e4208208208208208222e42082082082082082082082082082082090f841041041108a8820820820820820884104104109f41e0020de00e67d08aaa84555422a1f8bf211555088409c3b908a87e57c844204e55082088409c5390820820884103f1de422a84103f210271eee5c8455542081f9082088409c53908a8820820884103f23e42082082082088410415ca790820820820820873908aa1040fc8410410421c22102737e001d1e845508139082082b908208208439081390813908207e42082082084f908208208208208739082082082082082082082082082082082091b841041108aa102721040fc84104104109f082082082082082088410410410410cf77e002d1e84555422a84103f210271ee4208aa1041057210410410410410e721150fd27908aa1041057210410410427c8410410410410439c2082082210410410410433c00203d08aaa845444204e29c841044204e29c84550813841041041041108208208208219e91c84550820820843908a888409c539bf000c9f003bde0148bc060bf81e2ef (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece66 : Works 1400000000 6000000000 3 1 2 2 9 1808302337 :=
  checked 109 0x21155555508aaaaa1155508a87e2fc84555422aa8ae35d2b908aaaaa11554572115550822a8409c53908aa1040fc53908aaa2ba7721155508a87e422aa8ae422aaa1150fc5fa27000bbf422aaaa84555422a1f908aa102711e5dc84555422a84103f14e422a84103f210271ee91c84555422a1f908a87e422a84103f210410410872102734e422a8410415c8410410410410cf088409d0f90822a84104106f2102721154204e23cfb80075fa1155508a87e422a1f908aa1040fc8410415c93908aa1041041bc84104104109f088409d03908aa1041041bc8410410410410cf0820884103f4fe4208aa1041041bc8410410410410cf08208208208208841041041042ddcf908aa1040fc84104106f2102721041057210410410410410e721151044204e2fc00203c00f77a1155508aa1150fc53908aaa841044204e29c84543f31e422a84103f21044204e23c841041044204e35c8410415c841151108138bf78e4208aa104105721150fc8410410410410439c8410410421c84104104104104104104104118f21151041108207e3bc002e7d08aaa84543f2115420820ae4204e43c8455082082b908208208438442081f9ef2115422a8409c478f7000a5f0049fe0176fd08aaaaa115545721155508aa1040fc53908a87e63c845554208aa1040fc5f908aa1041057210410410427c2210273de422a84103f14e00109e845508207e5508aa10410410872102727e422a84103f21041057082088409cdf908208a8820820820884104106f35e422a84104106f210410572ae001d9e84555422a1f908a87e422a84103f14e422a84103f21041041bc8409cc7908aa1041041bc2082210272de420822a20820822102726e422a8410415c8410410421c2082082082082210410410875ee422a84103f2104105721041041bc2082082082082082082082082088410410410410410445c00257d08aa104105708208208208208208208208208208208208208208208209d3908aa1040fc841041041042dc841041041041041041041045dc221041041108138d700087f005cde84555422a1f908aa1040fc84104106f21040fcd390822a8410415c8410410421c2210273de4208aa1041057082088409cb7908aa1041041bc20820822102733e422a84103f21041041bc208208208208221041041bd57908aa1041057082082082082082082210410410427d5390820820820820820820820820820820820820824fe4208208208208208208208208208208208208208208208208208208208276e104422a8410415c841041041042dc8410410410410410ff0820822115104104104110820820de5fc00267c0198fa104550820820de4208208210e420820820820867908208208208208739081390813908139081390813908207e420820ae42082082084f908208208208219e420820820820820820820820820820820820824ce42082082082082082082082082082082082082093f908208208208208208208208208208208208208208255e42082082082082082082082082082082082082082082096f9082082082082082082082082082082082082082082082097b9082082082082082082082082082082082082082082082082099390820820820820820820820820820820820820820820820820820826de4208208208208208208208208208208208208208208208208208208270e420820820820820820820820820820820820820820820820820820820820820820820820008ef420820820820820820820820820820820820820820820820820820820820820820820820820820800277d082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082000c7f420820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820800397c410410410410410410410410410410410410410400edbe84555422a8409c4790822a84104106f2102727e422a84103f21041041bc8409c8409c8411081388f52e4208aa104105721041041bc8409c84103f2104105721041041041041043fc841044204e29c0024fd0822a84104106f21027210272102721041041087210410410427c84104104104104104104104118f08845508138410410442081f96f000d7f422a84104106f210410410410433c8410410410410410445c84104104104104104104104118f08208208841151041041041041041108208208213e89c003c7d08aa1041057210410410410b7210410410410410e721041041041041041044bc8410410410410410410410410469c8410410410410410410410410410411ef0820820820820820884104104104104104104115f0014ff1108aaa84543f21150fc845508207e4204e3dc845508208208438411081396f211542081f90820820de104104420820ae87c845508207e4204e4208208210e4208208210e10410410410410442082082082086780043fa115420820ae104104104104104104104104104104104104bfc2211542088409c4790820822102717e422a20820820821ce42082082084f90820820820820820820822be1108aa1040fc84104104109f082211510410442081f90759e00213e00b53c03b1f816f3f422aaaaaa1155551bc845555508aaa84543f17e422aa8ae75c845555508aaa84543f17e422aaa11542081f8a721151108138a721150fd2f908aaa8455081388f21e00145e845555508aaa84543f17e422a8409caa1041108138a7211542081f8a748e422aaa1150fc844204e1dc845441044204e35c845441041041108207e4dc841151041041041044208208210e71c845508207e4208208210e4204e69c003bfd08aaa84543f21154204e1108138f721151041108138d721151041041044204e47c845441041041041041044208208210e7dc8454410410410410410410410410475c84104104104104104104104104104104104104104104104104104104e1c841045508208208208219e10442081f9ff001c3f422a8409caa1150fc841154204e29c8410455082082082085b90820820820820821fe4204eb1c845508207e4208208208216e10411082082ba4f2115550822102711e420822102714e4208208208216e422a8410415c84543f24e00103e005d7c0261fa115555422a84103f21150fc87908aa1040fc841041108138bf21041041108138d721150fd7b908aa104105721041041bc841041044204e35c84103f21041041087211542081f844204e43c00253d08aa104105721041108138a7210410410427c84543f21041057210410410410433c8410410410410410410410410410410481c841151041108138ef000eff422a84104106f210410410872102721150fc84103f21041057210410410427c8410410410410410410451c8410410410410410410410410469c2082211542081f84104104104110820820de7fc004cfd08aa1041041bc8409c8409c8409c8409c8409c84103f21041041bc8410410410410cf2104104104104104104114721041041041041041041041041046fc841041041041041041041041041041041048dc841041041041041041041041041041041041041041041041041041041041041041041041041041041040014de20820820884115420820ae10410410410410410410410442082082082082087fb7f0027bf1108aaa845508207e29c841154208208210e4204e55c845508207e420820837841044204e75c84550820820de104104104110820820de85c84550813908139082082b9082082082085b8410410410410411082082082085b80040fa11542081f84104104104104104104104104104104104104104104104104104fbc20884550820820de42082088409c5f908a882082082087390820820843908208208208208739082082082082082082082082082082082082082082082082082082082082082080020bc4110822a8410410421c8410410410410439c2082210410410442082083793777e00345e00e83c04d47a1155508aa102711e422aa8ae5508aaa8455081388f211542081f9082082b908a87e63c845508207e5508a87e49c0020bd08aaa8455082082b908a87e49c845508139082082b908139088409c3b9ff211542081f9082082b908139082082b908208208213e422a2088409c5fba7211542081f9082082b90813908139082082b908208208208219e4208208208208208208208af84422a208208221040fc8f800627a1154204e5508a888409c53908aa1040fc20822102727e422a20820820884104106f2ce422a84104106f21151108138a734e0018fe00a5bd08aaa8455081388f21150fc8455082082b8bf2104550820820de42082082082082087f90820822102717ebfc845508208208439082082082085b908208208208208208208208208237e11082082082085b8004afa10455082082084390820820820820873908208208208208208225e10410410442082082084f8004c7a11542081f90813908139081390813908207e4208208210e42082082082082082089790820820820820820820822be104104104104104104104420820820820820820820822ee00233e221155508a87e422a2088409c5f908aa1040fc20822102727e422a2082082082210410572ce422a208208208208208208208c790820820820820873908208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208200103f104422a8410415c8410410410410439c841041041041041041041045dc20822115104104104420820837967000a8f0056be0177bd08aaaaa1045554208aa1150fc5f95721155508a87e422a84103f14e422a84104106f210410410410b721041041bd27908aa1041041bc8410410410410439c20884103f4fe422a84103f21041057210410410427c8410410410410cf21154208208379081392700086f002cfe84555422a84103f210271ee422a8410415c8410410421c2210273ae422a8410415c20820884103f30e422a84103f2104104108708208208208208841041041042dd87908aa1041057082082082082082082082082082088410410410410410410410410411bf0008df1108aa1041057210272102721041057210410410410b7210410410410410411170820884550820820de104104110820884104106f1de99c0036bc0146fa1155554208aaa84543f1ae422aaa11542081f8a721151044204e2fc8454410411082082b91f211542082083790822102711e63c00287d08aaa845444204e29c845441044204e35c8454410410442081f91f211510410410410410410457c84104104104104104112f088410455082082082085b841041108a8820820820884104106f2fed5c004f3d08aaa845508a87e29c8455542081f908a888409c5398f2115420820ae4204e42081f908208208213e42082082082082082089784420822a208208221041041bcbf800557a1155508aa1040fc8411081388f2be422a84103f210410410427c20884104104110820820de4dd7f908aaa845508207e4204e3dc845508207e104110820820de61c8455542081f908aa1040fc8411081388f2be91c002cbc00af78027bf00953e023fbc092c7821f8f (by decide) (by decide) (by decide) (by decide +kernel)

private theorem piece67 : Works 1400000000 6000000000 3 1 2 1 3 2370835206 :=
  combine 562532869 1808302337 (by decide) (by decide) piece65 piece66 (by decide)

private theorem piece68 : Works 1400000000 6000000000 3 1 2 0 1 2375005457 :=
  combine 4170251 2370835206 (by decide) (by decide) piece64 piece67 (by decide)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece69 : Works 1400000000 6000000000 3 3 4 0 2 90998292601 :=
  checked 121 0x845555508aaa2b95422aaaa84555422a1f8bf2115555422aa8ae3bd37908aaaaa1155508aaa2b8d721155508aa104105721150fc93908aaa84543f17ea3c845555508aaa84543f17e422aa8ae75c00313d08aaaaa1154204e5508aaa2b92721155508aa1027210271be422a84103f21027211081387732e422a8409caa1150fc87800457a1155508aa102711e422a84103f2104105721150fcc7908aa1040fc84104106f2102721041057211081387755e422a84103f21041041bc8409c8409c84104106f210410410410410e721151041108138d700090f422aaa1151108138a721151041108138d721154204e23d6f800d87a115555422aaa1154204e23c84543f2ee422aaa1151108138a7211542081f84110813927211542081f8a768e422aaa1150fc845508207e29c8455515d078007b78038bf422aaaa84555422a1f8bf21155508aa102711e422a8409c8409c6f908aaa2ba9721155508a87e422a1f908aa1041057210272102721027210410572104105755e422a84103f21044204e23c84543f38e0017be84555422a1f908aa1040fc8409c7b908a87e422a84103f14e422a8410415c8409c8409c8409c84104106f210410410427c841044204e29def908aa1040fc8410410421c8410410410410410ff210410410410410410410457c221108207e23c0026bd08aaa84103f21041108138a7211510410410442081f93721045508207e2fdeb80104fa1155508aa1040fc8409c7b908aa1040fc8409c8409ca3908a87e422a8410415c84104106f2ae422a84103f21041041bc8410410410410439c8409d4f908aa1041041bc84104104109f210410410410410e72104104104104104104114708221150fc0025bd0822a8410410421c841041041042dc8410410410410410ff210410410410410410410410411a708208208221041041087000c3f4208aa1041041bc8410410410410cf21041041041041043fc84104104104104104112f21041041041041041041041041041041041237082082082082082210410410410410e700118f422aaa115105721151041108138d721151041044204e3bc8454410410410411082082b97f210410410410b721041041041041043fc841045441108138ef000f6f00913e84555422a8409c47908aa1040fc8409c7b908a87e422a1f908aa1040fc8410415c93908aa1041057210410410427c84104106f43e4208aa1041041087210410410410410e721041041041041041044bc2210277ae422a84103f21041041bc8410410410410cf21041041041041041044bc8410410410410410410410410469c20884103f000bef4208aa1041041bc8410410421c8410410410410cf21041041041041041041147210410410410410410410411770820820820884104104109f000e2f422a8410410421c841041041042dc8410410410410439c8410410410410410445c84104104104104104104115f210410410410410410410410411a7082082082082082082082082210410410410410410410457c0053fd08aa1040fc8410415c84104106f210410410410b7210410410410410e721041041041041041044bc20820820820820820820820820820820820820820820820884104104104104104104104104104104104104104104b1c0057bc4422aaa1151108138a721041108138a72115104104110813907211510410410410442081f96721041041041041041044bc8410410410410439c841041041041041041041041041041041048dc84104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104001e9e2210455082082b8410411082082082085ba170027af010b1e845555508aaa2b908aaa8455081388f21150fcbb908aa10272a8411081388f210455082082b84104110813987211542081f8a77be422aaa11542081f8411081392721154204e104110813927211510410410442081f93721151041041041041041108208208439f721045508208208439082082b98700104f422aaa1045508138a7211542081f844204e43c841151041108138ef2104544104104110813937211510410410410411082082b997211510410410410410410410410411d7210410410410410410410410411a72104104104104104104104104104104104104104104104104104104104e7c841154208208210e1041108208208213e85c00837d08aaa8455081388f21044204e23c845441041108138ef21151041041044204e47c84543f21041041041041041044bc84104104109f210410410410410e721041041041041041041041041041041041041049fc20822115420820ae4208208379082082082085b84104104110820820843b77001c9f422a84103f210272a845508207e29c8455081390813908207e4208208210e420820ae9dc8455082082b908208208208219e1044208208208216eb1c845508207e420820837908208208208219e4208208208208208208978410411082082082082082088b80052fa1155508aa102711e42088409c47908a8820822104105723e422a84103f0820820820822104104108742e4208aa1041041bc8411081388f34e001c7e00a37c0434f818cef422aaaa84555422a1f8bf2115550822a8409c53908a87e63c8455081395422a1f908a87e422a1f9df2115550822a8409c53908a87e422a1f908aa1040fc8409c7b908aa10410572102721e00113e84555422a1f908a87e422a84103f14e422a8410415c8409c8790822a84104106f210410410427c8410410410410410ff2102765e422a1f8006efa115550822a8409c53908a87e422a1f90822a84103f17e4208aa1041041087210272ae422a84104106f210410410410433c22102746e4208aa1041057210410410410b7082082210274ce4208aa1041041087210410410410b721041041041041043fc208208221040fdf7908aa10410572102721027210272104105721044204e23d73801077a1155508aa102711e422a1f908a87e422a1f908a87e422a84103f21041041bc8409cc790822a8410415c841041041042dc22102743e422a84104106f21041041087210410410410410e70822102762e4208aa1027210272102721040fc84104106f210410410410b7210410410410433c2082088409c00267d0822a8409c8410415c84104104109f21041041041041043fc8410410410410410445c2082082082088410410421c002e3d0822a8410415c84104104109f210410410410433c8410410410410410445c2082082082082082210410410410b7000b7f422a84104106f21041041087210410410410433c2082082082082082082082082082082082082082210410410410410410410410410411d7000e0f422a8410415c84104106f21027210272102721041041087210410410410b7210410410410410410410410410410410487c841041108138bf000e0f00a83e84555422a1f908a87e422a1f908aa1040fc53908aa1041041bc84104104109f210273de422a84103f210272102721040fc84104106f210410410410b70822102774e422a8410415c8409c8410415c8410410421c84104104109f0820822102776e4208aa102721040fc84104106f210410410427c20820820884103f6ce422a84104106f210410410427c8410410410410cf21041041041041043fc20820820820884104106f000a2f420822a8410410421c841041041042dc8410410410410cf082082082082082082082088410410410410cf000aaf422a84103f21041041bc84104104109f08208208208208208208208208208221041041041041041044bc0029fd08aa104105721041041bc2082082082082082082082082082082082082082082082082082082082082082082082082082082082082082080037bc4422a84103f21041041bc8409c8409c8409c8410415c8410410421c8410410410410410445c841041041041041041041045dc20884550813841041041108207e61c0040fc0304fa115550822a8409c53908aa1040fc8410410421c22102737e422a8410415c8410410421c84104104109f08221040fd67908aa1040fc8410415c84104106f210410410427c2082088409d9b908aa1040fc8410415c84104104109f0820820822102759e420822a8410410421c20820820820822102748e422a84104106f08208208208208208221040fd2f908aa1040fc8410415c84104104109f0820820820820820820884104106f77e422a84104106f21041041087082082082082082082082082082210410410410b700082f422a8410415c84104106f0820820820820820820820820820820820820820827ee422a84103f21041041bc208208208208208208208208208208208208208208208208208208200096f4208aa1041041bc2082082082082082082082082082082082082082082082082082082082082082082000a4f4208a882082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082000e2f1041041108aa1040fc8410415c84104106f210272102721027210272102721040fc84104106f210410410427c8410410410410410ff21041041041041041041147210410410410410410410410410411d7210410410410410410410410410410410410410410410410413270820820820822115420820ae1041041041041041041044208208208216ebbc0086bc04177a1155508a888409c539082088409c5390820822102717e422a2082082088409c8f908a8820820820822102729e4208a882082082082088409cbf908a882082082082082088409ccb90822a20820820820820820820822102741e4208a882082082082082082082082088409d1f90820820820820820820820820820884103f47e422a20820820820820820820820820820820884104106f5ce422a2082082082082082082082082082082082088410410421d9790822a2082082082082082082082082082082082082082097b908a88208208208208208208208208208208208208208208208208209c3908a88208208208208208208208208208208208208208208208208208208208208200085f422a208208208208208208208208208208208208208208208208208208208208208208208200094f4208208208208208208208208208208208208208252e420820820820820820820820820820820820820820820825ee4208208208208208208208208208208208208208208208208208208208208208200082f42082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082000e2f4208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208004cfc4104104104104104422a8410415c84104104109f210410410410433c8410410410410410ff21041041041041041044bc84104104104104104104104118f210410410410410410410410410411d72104104104104104104104104104104104104126708208208208208208208208208208208208208208221151041041041041041041041041041041041041041041041041041041041108208208208208208208208208208209038006178028af0160fe221155508aa10410572102721e422a84103f210410572102721150fcef908aa1040fc84104106f2102721150fc84543f4be4208aa10410572102721150fc84543f21040fc845444204e29d97908aa1040fc8410415c8410410421c8409c8409c84543f2104105721041041087210410410410410e721045441044204e3bc0031bd08aa1040fc8410415c8410410421c8409c8409c84543f21040fc8410410421c841041041042dc84104104104104104112f210410410410410410410410410410410410493c845441041044204e41c004ebd08aa1040fc8410410421c8409c8409c8409c8409c8409c84104106f21041041087210410410410433c841041041041041041041045dc8410410410410410410410410410410481c84104104104104104104104104104104104104104a5c841041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041040017de2088455082082b84104104104104420820ae85c00a3bd08aa1040fc8410415c8410410421c8409c8409c8409c8409c8409c8409c84103f210410410427c8410410410410439c8410410410410410445c84104104104104104104115f21041041041041041041041041046fc84104104104104104104104104104104104104104104b1c84104104104104104104104104104104104104104104104130f210410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410005c7882082082088455082082b84104104104104104104104104110820820820820873b7f00367f422a84104106f2102721027210272102721027210272102721027210272102721040fc841041041042dc8410410410410439c8410410410410410445c84104104104104104104115f210410410410410410410410463c8410410410410410410410410410411ef21041041041041041041041041041041041041041041041041041041387210410410410410410410410410410410410410410410410410410410413b721041041041041041041041041041041041041041041041041041041041041041041041041040012fe20820820820820820820884544104104104104104104104104104104104104104104104c9c00f17c4104422aaa1154204e23c84543f21150fc845508207e29c845508207e4204e3dc841154208208210e42082082084f90813a1f2115420820ae4208208208216e42082082082082087f84110813b47211542081f908208208213e42082082082082087f841041108207ed7c8455081390813908139082082b90820820843908208208208219e4208208208208208208978410410410410442082082084f80064fa104550820820de420820820820821ce1041041041041041041041041041041108208208208208208208208bb800597a1154208208210e1041041041041041041041041041041041041041041041041041041041108208208208208208208208208208208208208208208208208267e001ffe208221155508aa102711e422a22102714e422a84103f0822102724e422a84103f082082088409cb790822a208208208221040fcb3908a88208208208208208208208d39082082082082082082082082082082082082082094b9082082082082082082082082082082082082093384104422a84103f210410410427c84104104104104104104115f21041041041041041041041041041041041041049fc2082211542081f84104104110820884104106f1de93c0042fc0167780722f028b7e0dd4fc4 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece70 : Works 1400000000 6000000000 3 7 8 0 4 69432821034 :=
  checked 158 0x2115555422aaa1154204e23c8455515cc7908aaa8455081388f211542081f90820820de422a1f9a721155508a87e2fde3908aaa8455081388f211542081f9082082b90813977210455082082b90820820de422a1f908a87e8fc845508207e42082083790813908a87e42081f9088409c3baff21155508a888409c53908a87e63c004fbd08aaa841154204e29c845508207e420820ae4204e5dc845508207e4208208210e4204e422a1fa0f2115420820ae4208208210e4204e422a1f908207e42088409c47b47211542081f90820820de4204e422a1f908a87e420820ae4208208208216e422a2082210271ae0012fe845508207e420820837908139081390813908207e420820837908208208213e42082082082082087f90820820820820820820820820820823de420820820820820820820820820820820820820820820825ee422a8410415c20820822102730e00301e84555422a22102714e422a84103f0822102724e422a2082082088409c8f908aa1040fc5380048f803d9f422aaa1154204e23c84550820820de4204e49c84115420820837908139081398f211542081f9082082b908208208439081390813908a882baf72115420820ae4208208379081390813908139082082b908208208439082088409c53800447a115420820ae420820837908208208439081390813908207e4208208379082082082085b90820820820820820820822be422a2082088409c77800727a11542081f9082082b90820820843908139081390813908139082082b9082082082085b9082082082082082088b908208208208208208208208bb9082082082082082082082082082082082091b841108aa1040fc20820820822104105739e002f7e845508207e4208208379082082084390813908139081390813908139082082b908208208439082082082085b908208208208208208208a390820820820820820820822be42082082082082082082082082082082090f9082082082082082082082082082082082082082082082082082082082082082082082082082080026bc41041041108aa1040fc208208208208208208208841041041042dd6b80138fa1155508aa1040fc8409c7b908aa1027082088409c93908aa1040fc2082088409cab90822a2082082082088410415ccb908a882082082082082082082088410410410410cf53e420822a841041041042dc8410415ce7800ac7807d2f422aaa11542081f908138f7211542081f90820820de4204e63c845508207e420820ae4204e4204e4204e85c845508207e42082083790813908139081390813908207eb9c845508207e420820ae4204e4204e4204e4204e4204e42082083790822102711e00101e845508207e42082083790813908139081390813908207e4208208210e420820820820821ce420822102714e0015de8455082082b90820820de4204e4204e4204e4204e42081f9082082084390820820820820873908208208208208208208a3908208208208208208208208208237e42082082088409c7780092fa11542081f9082082b908139081390813908139081390813908207e420820ae42082082084f908208208208219e4208208208208208208208af908208208208208208208208208208208243e42082082082082082082082082082082082082082082082082099f908208208208208208208208208208208208208208208208208208208208208208208208208200097f110884103f11e004b3e845508207e420820ae4204e4204e4204e4204e4204e4204e420820ae420820837908208208213e4208208208208208222e4208208208208208208208af908208208208208208208208208208eb908208208208208208208208208208208208208208208208208267e104104420820837800e0fa10455082082b90820820de4204e4204e4204e4204e4204e4204e4204e420820ae4208208210e42082082082086790820820820820873908208208208208208225e4208208208208208208208208234e420820820820820820820820820820820820820820820825ee4208208208208208208208208208208208208208208208208264e4208208208208208208208208208208208208208208208208208208208208208200082f104104104104104110820820820820821fe005c3e84115420820ae4208208210e4208208208216e4208208208208679082082082082082088b908208208208208208208208231e4208208208208208208208208208208240e42082082082082082082082082082082090f9082082082082082082082082082082082082093390820820820820820820820820820820820820824fe104104104104104104104104104104104104104104104104104420820820820820820820820820820820820820820820820820826ae005ade845508207e420820837908208208439082082082085b908208208208219e10410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410010ffa1155508aa1040fc22102721e4208a882088409c77908a882082088409c83908aa1040fc20820820822102733e422a8410415c2082082082082082210410410874ee4208a88208208208208208208208df908a88208208208208208208208208208208208208208208209939082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082080032bc4422a84104106f210410410427c84104104104104104104104118f082210410410410b70008cf0063fe04b77d08aaa845508207e4204e3dc845508207e4204e4204e51c8455082082b9081390813908139af2104550813908139081390813908139e721154204e4204e4204e4204e4204e4204e42081fa8721154208208379082082b95721154204e420820ae42082082084f908208208208219e4204ec7c8455082082b90820820de42082082084f908208208208208208225e4208208208208208208208af908208208208208208208208208208eb9081380074fa1154204e420820ae42082082084f908208208208219e420820820820820820897908208208208208208208208231e420820820820820820820820820823ae104422a1f800877a11542081f9082082084390820820820820821fe4208208208208208222e4208208208208208208208af90820820820820820820820820820823de4208208208208208208208208208208208209278410442081f800a87a115420820ae4208208208216e420820820820821ce420820820820820820897908208208208208208208208208d390820820820820820820820820820823de4208208208208208208208208208208208208208208208208264e104104104420820837800c67a115420820ae4208208379082082084390813908139082082b90820820de4208208208208208208208208c7908208208208208208208208208237e420820820820820820820820820823ae4208208208208208208208208208208f7908208208208208208208208208208209039082082082082082082082082082082082091b841041041041041041044208208208208208222e0049fe845508207e42082083790820820843908208208213e420820820820821ce42082082082082087f908208208208208208208208bb908208208208208208208208231e4208208208208208208208208208208208208208252e104104104104104104104104104110820820820820820820822be00395e8455082082b90820820de4208208208216e4208208208208679082082082082082088b908208208208208208225e104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104420820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820800427c015ef882088455081395422a22102714e422a84103f0822102724e422a84103f082082210272ae422a2082082088409c8f908a8820820820822102729e4221040fc47908208208208208208208208208d390822a208208208208208208208208208243e422a208208208208208208208208208208208208209579082082082082082082082082082082082091b90820820820820820820820820820820820820820820820820820826de104104422a84103f21041041087210410410410b721041041041041041044bc208208208845441041041041041108208208439df000c4f006e1e0452bc4104 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece71 : Works 1400000000 6000000000 3 15 16 0 8 39821295873 :=
  checked 140 0x2115555422aaa1150fc5f908aa10272a845444204e29c84543f3be422aaa11542081f844204e43c8455082082b8411081393f21154208208378410411081398721150fc00287d08aaa8455081388f211542081f908138f72115420820ae10442081f95721151041044204e3bc84115420820837841041044204e6dc845441041041041044204e59c845508207e29c00483d08aaa8455081388f2115420820ae110813927211542081f90820820de10442081f9d72115420820ae1041044204e5bc84550820820de1041041044204e6dc845508207e10410410410410442081f9ff211542081f9082082b84104104104104104104420820837af72104550820820de4204e4fc00743d08aaa845508207e4204e3dc845508207e11081390f210455082082b84110813957211510410411081390721041151041041044204e53c8455082082b841041041041044204e79c8455082082b84104104104104104104420820837a8f210454410410410410410410410410442082082084fab72104115104104104104104104104104104104126721154208208379082082082085b844204e87c009abd08aaa845444204e29c845441108138bf2115420820ae1041044204e5bc8455082082b8410410411081399f210455082082b841041041041108139e721045441041041041041044204e6bc8410410410410410410442081f9af211542081f841041041041041041041041108208208213ebbc84115420820ae10410410410410410410410410410410412ff2115104104104104104104104104104104104104104104104104cfc84544104104104104104104104104104104104104104104104104104104edc841041041041041041041041041041041041041041041041041041041041041041041041041041041040014de8455082082b908208208213e42082082082082087f841044204ed1c010dbd08aaa845508207e11081390f21151041044204e3bc8454410410411081391f2115420820ae1041041041108139b721045441041041041044204e5fc845441041041041041044204e65c845508207e420820ae10410410410410410411082082badf2104544104104104104104104104110820820843a87211542081f8410410410410410410410410410410412b72104544104104104104104104104104104104104104104104104cfc84115104104104104104104104104104104104104104104104104104104104104100042fa1041041041041041041041041041041041041041041041041041041041041041041041041040012fe8410410410410410410410410410410410410410410410410410410410410410400105e22115420820837908208208213e420820820820821ce1041041108207ee3c0138bd08aaa845444204e29c845441108138bf2115104104110813907210410410411081390721151041041041044204e53c8454410410410410411081397f211510410410410410411081399721041041041041041041044204e6bc845441041041041041041041041044204e89c84110820820de35c84544104104104104104104104104104104104104a5c8410410410410410ff21041041041041041117210410410410410410410410463c841041041041041041041041041041041048dc8410410410410410410410410410410410410410412af21041041041041041041041041041041041041041041041041041041041041041041041000477882082082210455082082b9081390813908207e4208208208216e420820820820821ce4208208208208208222e1041041041041041044208208208216e001c3e013abd08aa104105721041041087210410410410433c8410410410410439c8410410410410410ff21041041041041041117210410410410410410410457c8409c8409c8409c84543f21150fc84543f21040fc8410410421c841041041042dc8410410410410439c84104104104104104112f210410410410410410410410410411d72104104104104104104104104104104104104126721041041041041041041041041041041041041041297210410410410410410410410410410410410410410410410413272104104104104104104104104104104104104104104104104104104138721041041041041041041041041041041041041041041041041041041041041041000417a1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041040024fe841041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041000aef88208208208208208208221041154208208210e4208208208216e420820820820821ce42082082082082087f841041041041041041041041041041041041041041044208208208208208208208208234e0022fe01ffbd08aa1040fc8410415c8410410421c84104104109f210410410410410e721041041041041043fc8410410410410410445c8410410410410410410451c841041041041041041041045dc8409c8409c8409c8409c84103f21041041bc841041041042dc8410410410410410410410410410410410410410412af2104104104104104104104104104104104104104104104b7c84104104104104104104104104104104104104104104104bdc84104104104104104104104104104104104104104104104104133f2104104104104104104104104104104104104104104104104104135721041041041041041041041041041041041041041041041041041041387210410410410410410410410410410410410410410410410410410410413b72104104104104104104104104104104104104104104104104104104104104104ffc84104104104104104104104104104104104104104104104104104104104104104104100045fa1041041041041041041041041041041041041041041041041041041041041041041041000477a10410410410410410410410410410410410410410410410410410410410410410410410400123e8410410410410410410410410410410410410410410410410410410410410410410410410410004bfa1041041041041041041041041041041041041041041041041041041041041041041041041041041041041040015fe8410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410400171e84104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104001c5e8410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410400219e8410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410400261e208208208208208208208208208208208208208208208841045441041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041108208208208208208208208208208208208208208208208208208208208208208208208200091f0034de038ebc4104104 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece72 : Works 1400000000 6000000000 2 1 2 4 16 46860441311 :=
  checked 163 0x84555422a84103f210271ee422a84103f210272102728e422a8410415c8409c8409c8409cd7908aa1041057210272102721027210272102749e422a8410415c8409c8409c8409c8409c8409c8409d4f908a87e4208aa1041041bc8409c8409c8409c8409c8409c8409c8409c8409c84103f7ae422a84103f21041041bc8409c8409c8409c8409c8409c8409c8409c8409c8410415c841041041042dc84104106f000b6f422a84103f2104105721027210272102721027210272102721027210272104105721041041087210410410410b721041041041041041044bc8409c003afd0822a8410415c8409c8409c8409c8409c8409c8409c8409c8409c8410415c84104106f21041041087210410410410b7210410410410410411172104104104104104104104117721041041041041041041041041041047bc8409c005a3d08aa1040fc84104106f2102721027210272102721027210272102721040fc8410415c84104106f21041041087210410410410433c8410410410410410410451c8410410410410410410410410411bf210410410410410410410410410410410412372104104104104104104104104104104104104104104104104104104dbc8409c0081bd0822a84104106f2102721027210272102721027210272102721027210272104105721041041087210410410410b7210410410410410e721041041041041041117210410410410410410410410411a721041041041041041041041041041041041041041041041041327210410410410410410410410410410410410410410410410410413572104104104104104104104104104104104104104104104104104104104104104ffc221027002a9f422a84103f21041057210272102721027210272102721027210272102721040fc84104104109f210410410410410e721041041041041043fc8410410410410410410451c841041041041041041041045dc8410410410410410410410410410475c84104104104104104104104104104104104104104104104130f210410410410410410410410410410410410410410410410410410410413b708208221150fc009ffd08aa1040fc84104106f210272102721027210272102721027210272102721041041bc8410410410410439c8410410410410410445c8410410410410410410451c84104104104104104104104118f2104104104104104104104104104104104104104104abc8410410410410410410410410410410410410410410412df21041041041041041041041041041041041041041041041041327210410410410410410410410410410410410410410410410410410410410410410410400117e20820822104105700315f422a84104106f21041041087210272102721027210272102721041057210410410427c8410410410410cf2104104104104104111721041041041041041041041041041041207210410410410410410410410410410410410493c84104104104104104104104104104104104104127f210410410410410410410410410410410410410410412c72104104104104104104104104104104104104104104104104104104dbc84104104104104104104104104104104104104104104104104104104104edc2082082082082210410410410b700340f422a84103f2104105721041041bc8410410421c841041041042dc8410410410410cf210410410410410e721041041041041043fc84104104104104104104115f21041041041041041041041041046fc8410410410410410410410410410475c8410410410410410410410410410410410410410412af210410410410410410410410410410410410410410412c7210410410410410410410410410410410410410410410410410413572104104104104104104104104104104104104104104104104104104104104f3c2082082082082082082082210410410410410411170037af422a84103f21041041bc841041041042dc8410410410410410445c84104104104104104104115f210410410410410410410410463c8410410410410410410410410410475c84104104104104104104104104104104121f210410410410410410410410410410410410412672104104104104104104104104104104104104104104abc84104104104104104104104104104104104104104104104104133f21041041041041041041041041041041041041041041041041041041387082082082082082082082082082082082088410410410410410410410410469c00dafd0822a8410410421c8410410410410439c8410410410410410ff21041041041041041044bc8410410410410410410451c841041041041041041041045dc8410410410410410410410410411bf210410410410410410410410410410410487c8410410410410410410410410410410410410410410412df2104104104104104104104104104104104104104104104104c3c84104104104104104104104104104104104104104104104104104136f082082082082082082082082082082082082082082082210410410410410410410410410410410487c00d63d0822a84104106f210410410427c841041041042dc8410410410410410ff21041041041041041041147210410410410410410410410463c8410410410410410410410410411bf210410410410410410410410410411d7210410410410410410410410410410410410493c84104104104104104104104104104104104104127f082082082082082082082082082082082082082082082082082082082082082082082082082082082210410410410410410410410410410410410410410410410410410410413b70031bf104104104104104422aaa104550820820de4204e4fc8455082082b90820820de1108139bf211542081f9082082b90820820de1044204e8fc8455082082b90820820de4208208210e104110813a9f210455082082b90820820843841041044204e93c84550820820de42082082084f841041041044204ea5c841151041041041041044204e65c841041151041041041041041108139df211542081f90820820de42082082084f841041041041041041044204ee3c84550820820de4208208210e42082082084f84104104104104104104110813bef2115420820ae4208208210e1041041041041041041041041044204edbc84550820820de4208208210e1041041041041041041041041041044204eedc84115420820ae420820837908208208213e10410410410410410410410410410410410410411082082084380056fa10411542082082084f84104104104104104104104104104104104104104104104420820820820867800517a115420820ae4208208210e104104104104104104104104104104104104104104104104110820820820820821fe0016be84104550820820de42082082084f841041041041041041041041041041041041041041041041041041108208208208208208208a380069fa115420820ae1041041041041041041041041041041041041041041041041041041041044208208208208208208208af800607a104550820820de1041041041041041041041041041041041041041041041041041041041041041041040014fe84115420820837841041041041041041041041041041041041041041041041041041041041041041041041041041041041041040019de845508207e10410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410007afa11510410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410008f7a1045441041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041040034be8410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410007ef882082082082082082082082082211542081f9082082b90820820843908208208213e42082082082086790820820820820821fe4208208208208208222e4208208208208208208228e4208208208208208208208af908208208208208208208208208d3908208208208208208208208208237e4204e4204e4204e4204e4204e4204e4204e4204e4204e4204e42081f908208208439082082082085b90820820820820821fe420820820820820820897908208208208208208208a3908208208208208208208208bb90820820820820820820820820820823de42082082082082082082082082082082082082093f908208208208208208208208208208208208208208255e420820820820820820820820820820820820820820820825ee4208208208208208208208208208208208208208208208208264e420820820820820820820820820820820820820820820820820820820820827ce4208208208208208208208208208208208208208208208208208208208208208208200088f4208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208200112f42082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082080046fd0820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820800493d0820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820012df4208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208004e7d0820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820015df1041041041041041041041041041041041041041041041041108aa1040fc8410410421c84104104109f210410410410b721041041041041043fc8410410410410410410451c841041041041041041041045dc8410410410410410410410410469c8410410410410410410410410410475c8410410410410410410410410410410481c8410410410410410410410410410410410410499c84104104104104104104104104104104104104104a5c84104104104104104104104104104104104104104104104bdc84104104104104104104104104104104104104104104104130f21041041041041041041041041041041041041041041041041041041387210410410410410410410410410410410410410410410410410410410413b721041041041041041041041041041041041041041041041041041041041041041040010be84104104104104104104104104104104104104104104104104104104104104104104104100048fa1041041041041041041041041041041041041041041041041041041041041041041041041040012fe84104104104104104104104104104104104104104104104104104104104104104104104104104104104100054fa1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041040016be841041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041040017de8410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410400195e84104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104001b9e8410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410007bfa104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104100083788208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208841041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041040029de0386bc0dd3782a50f (by decide) (by decide) (by decide) (by decide +kernel)

private theorem piece73 : Works 1400000000 6000000000 2 1 2 3 8 86681737184 :=
  combine 39821295873 46860441311 (by decide) (by decide) piece71 piece72 (by decide)

private theorem piece74 : Works 1400000000 6000000000 2 1 2 2 4 156114558218 :=
  combine 69432821034 86681737184 (by decide) (by decide) piece70 piece73 (by decide)

private theorem piece75 : Works 1400000000 6000000000 2 1 2 1 2 247112850819 :=
  combine 90998292601 156114558218 (by decide) (by decide) piece69 piece74 (by decide)

private theorem piece76 : Works 1400000000 6000000000 2 1 2 0 1 249487856276 :=
  combine 2375005457 247112850819 (by decide) (by decide) piece68 piece75 (by decide)

private theorem block14 (k : ℕ) (hl : 1400000000 ≤ k) (hu : 6000000000 ≠ 0 → k ≤ 6000000000) :
    rho k ≤ 1810/7254 :=
  from_tree 1400000000 6000000000 249487856276 k (by decide) hl hu piece76 (by decide)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece77 : Works 6000000000 0 5 1 2 0 1 2738502 :=
  checked 13 0x21155555555508aaaaaaaa1155555508aaaa8de47c845555555508aaaaaa8455555521c9b9ff00081f422aaaaaaa84555555422aaaa3791f21155555508aaaaa1155508aaa2b8d72de422aaaaaa115555422aa8ae3bc845555508aaa2b908aaaa8de61da7800597a1155555508aaaaaa84555546f23e422aaaaaa1155508aaa84543f17e422aaa1150fc5fa272115555422aaa1150fc5f908aaa8455515c6ba57000aaf422aaaaaa1155551bc845555508aaa84543f17e422aaaa84555422a1f8bf2aeb5c845555508aa1150fcaa115545727e422aaaaaa115555422aaa1150fc5f95740e00101e0043fc0105780310f (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece78 : Works 6000000000 0 5 4 6 0 3 546964493 :=
  checked 142 0x845555555508aaaaaa84555546f23e422aaaaaa115555422aa8ae3bc845555508aaa8455515c6b96f66e422aaaaaa115555422aa8ae3bc845555508aa10272a84543f21e422aaa1150fc845508a87e29cc7b5f2115555422aaa1150fc5f908aaa841154204e29c84543f31e422a8409caa115420820ae11081392721154208208378410442081f987211542081f908138f700098f422aaa11542081f90822102711e57c84550822102711e422a1f95f6ce002efe845555508aaa84543f17e422a8409caa11542081f908138f721155508a87e2fd57908aaa8455081388f2104550813908207e43c84115420820ae420822102714e69c8455542210270ee422a2088409c5f908aa102711ea5c0036bd08aaaaa1155508a87e2fc84555422a8409c47908aa1040fc22102721e422a8409c47aff21155508aa1040fc53908aaa2b9a7000c9f00481e011cfd08aaaaaa845555508aaa2b8ef2115555422aaa1150fc5f908aaa84543f17e8fc84555422a1f95422aaa1154204e23c845441108138bf21150fd2f908aaa841154204e29c845441044204e35c845441041041108207e4dc845508207e4204e3dc00253d0822aaa11542081f908138f72115545741e002a5e845555508aaa2b908aaa8455081388f21150fcbb908aa10272a841151108138bf211542081f84104110813957211542081f8a77be422aaa11542081f844204e43c845441044204e35c845441041041108207e4dc84544104104104104104110820820843a0f21045508208208213e4204e5bc003dfd08aaa844204e1dc845441108138bf21041044204e2fc845441041041044204e4dc84544104104104104420820ae65c841041041042dc8410410410410410410410410469c8410410410410410410410410410410410410410410410410410410410413cf21045508208208438410442081f9b7001cdf422aaa1045508207e2fc8455082082b908208208208219e4204e81c84550820820de42082082084f84104420820ae99c845508207e420822102714e420820ae42210270eea5c0045fc0268fa1155508aa1040fc8409c7b908aa1040fc8410415c84543f31e422a84103f2104105721041044204e2fc84543f21150fd6f908aa1040fc841041108138bf21041041108138d721150fc8410415c845444204e29c00223d08aa10410572104104108721150fc84543f21040fc84104106f210410410410433c84104104104104104112f2115420820ae104110813957000e1f422a84103f21041041bc8410410421c8409c8409c8409c84103f21041041087210410410410b721041041041041041044bc84104104104104104104104104104104104104127f210410410410410410410410410410410410410410410410410410410413b708841151041041041108207e59c0072fd08aa1041057210410410872102721027210272102721040fc84104104109f210410410410410e7210410410410410410410457c8410410410410410410410410411bf210410410410410410410410410410410410410410412c7082082211542082083784104104104104110820820843a77001c9f422a84103f210272102721027210272102721027210272102721027210272102721040fc84104104109f210410410410410e721041041041041043fc8410410410410410410451c841041041041041041041045dc8410410410410410410410410410475c84104104104104104104104104104104104104104a5c84104104104104104104104104104104104104104104104104104104104edc208208208208208208208208845508207e10410410410410410410410410410410410410410410410410410410442082082082082082082082082082082090f80067f80370f422a8410415c84104106f210410410427c841041041042dc8410410410410439c8410410410410410ff0820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820800877d08aaa84543f21150fc84543f2115420820ae4204e43c8455082082b908208208213e1108139ef2115420820ae42082082084f908208208208219e1044204ebfc84550820820de42082082084f84104104104420820aeb1c84550820820de104104104104104104104110820820820820873b4f2104115420820837841041041041041041041041041041041044208208208208208208208208234e0013fe208845508207e420820837908a87e422a1f90820820de420820820820821ce4208208208208208208208208c7841108aa1041041bc8410410410410439c20822104104104420820ae47dbb80093f803b1f01eabe845555508aaa84543f21154204e23cbb908aaa845508207e29c845508207e422a1f90f4be422a8409caa1150fc84543f211542081f908208208213e4204e6fc84115420820ae42082082082082087f8442082088409c5faff210455082088409c53908208208213e422a84103f210271eec3c004dfd08aaa84543f21150fc8455082082b9082082b93f21154208208210e4208208208216e110813a37211542081f90820820de420820820820821ce4208208208208208208228e104420820ae0011be84550820820de42082082084f908208208208208738410410410410442082082082086780047fa11542081f9082088409c5390884103f11e420820820820821ce420820820820821ce4208aa1041057088409c9f8005b780293f422aaa1045508138a72115420820ae110813927211542081f90820820843841108139d72115420820ae4208208210e1041044204e87c8455082082b908208208438410410410411082082baaf2104550820820de104104104104104110820820843aa7211542081f90820820de1041041041041041041041041041041044208208208208208208208af8004d7a1151041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041040018fe2082210455082082b90813908139081390813908207e4208208210e4208208208216e4208208208208208222e42082082082082082082082082082082090f908208208208208208208208208208208208208208208208208267e1041041108aa1041041bc208208208208208841041041108208208213e59dab800ef7804f8f422aaaa84555422a1f8bf2115550822a8409c53908a87e63c84550813954208a882210271ae422a20820884103f20e422a84103f210271eefdc84555422a8409c47908a8822102717e422a84103f08208221040fcb790822a2082082082210410572fe4208208208208208208208208208df908aa1040fc8410410421c221150fceb80091fa1154204e420820ae42082088409c5f908a87e422a1f908207e42082082084f908208208208208739082082082082082082082082082082082091b841041108aa1040fc8410410421c208208208208208221041041041108208208208219e6bc0021bc00c57a1154204e5508aa1040fc8409c7b908aa1040fc8411081388f2be4208aa1041057210410410410410e721151041108138d75ce422a8410415c84104104109f210410410410410e708208208841041041041041041041108208208208219e95c002c7d08aaa845508207e4204e3dc84115420820ae11081393f21151041041041044208208208208679f72115550820820843908aa104104108721044204e23cd3ad7000fff00527e01927c07e6f825f5f (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece79 : Works 6000000000 0 3 1 2 2 9 1786637711 :=
  checked 109 0x21155555508aaaaa1155508a87e2fc845555508aaa2b8ef4de422aaaa84555422a8409c47908a87e5dc845554208aa102714e422a844204e1dc6f908aaa8455081388f21150fcbbbcf21155508aaa2b908aaa8455081388f21150fcbb908aaa84543f17ed7c004c7d08aaaaa1155508a87e422a8409c4797721155508aa1040fc53908aa1040fc84543f21e97c84555422a1f908a87e422a84103f2104104108721041108138a744e422a8410415c8410410410410cf2104104104104104104104104104104120721041044204e2fc00267d088409caa1041108138a721041041108207e3bc8455081388f65e002fde84555422a1f908a87e422a84103f2104105724e422a84104106f210410410427c84104104104104104104104118f21041044204e2fc0021fd08aa1041041bc8410410410410cf210410410410410411170822104105777e4208aa1041041bc8410410410410cf21041041041041041041147082082082082210410410410b70009ef422a84103f21041108138a7210410410442081f9072104104104104420820ae53c8410410410410439c8455082082b844204e49c0033fc0171fa115555422aaa1150fc5f908aaa845441108138bf21150fcd3908aaa8455081388f21044204e23c845441041108138ef211510410410411082082b967210455082082b90813927000b7f42210272a845444204e29c845441041108138ef211510410410411082082b96721041041087210410410410410410410410463c84550820820de4208208208208678442081fa4f0011cf422aaa1150fc8455082082b9082082b93f2115420820ae4208208210e110820820843a372115422a1f908a888409c53908208221040fc6b908aa1040fc53b47000fef006b3e021c3d08aaaaa11554572115545721155508aa1040fc53908a87e63c845554208aa1040fc5f908aa1041057210410410427c8410410410410439c8409d73908aa10272102721108138772fe0017de84555422a84103f14e422a8410410421c8409c9f908aa1040fc8410415c84104104109f082210274de420822a841041041042dc8410410410410410ff0820820884104106f70e422a84103f210272102721041041bc845444204e29d57800bafa1155508a87e422a84103f14e422a84103f21041041bc8409cc7908aa1041041bc84104104109f210410410410410e7088409d8b908208aa10410410427c2082088409cf3908aa104105721041041087210410410410433c2082082082088410410421deb908aa1040fc8410415c84104106f210410410427c208208208208208208208208221041041041041041117000abf422a8410415c20820820820820820820820820820820820820820820884104104104104104104104104104104104124f000c0f422a84103f21041057210272102721040fc841041041042dc841041041041041041041045dc84104104104104104104104104104104104104104104104bdc845508207e10411081393f00126f0088fe84555420822a8409c5f908aa1040fc84104106f088409cd3908aa1040fc84104104109f082210273de422a84104106f210410410427c2082088409d27908aa1040fc84104106f210410410427c20820820820884104106f6be422a8410415c84104104109f0820820820820820884104104109f6ae4208208aa104104108708208208208208208208208208208208208841041041041041041041045dc0027fd0820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820800373c41108aa1040fc8409c8409c8409c8409c8410415c841041041042dc8410410410410410ff210410410410410410410410410410410410410410410412f7082088454410410410442082083797f0012ff00951e845508207e420820837908208208439082082082085b908208208208219e420820820820821ce4204e4204e4204e4204e4204e4204e4204e4204e4204e4204e4204e4204e42081f9082082b908208208213e420820820820867908208208208208208225e4208208208208208208228e4208208208208208208208208234e4208208208208208208208208208208240e420820820820820820820820820820820820927908208208208208208208208208208208208208208255e4208208208208208208208208208208208208208208208208264e420820820820820820820820820820820820820820820820820826ae420820820820820820820820820820820820820820820820820820820820820820820820008ef420820820820820820820820820820820820820820820820820820820820820820820820820820800277d082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082000c7f420820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820800397c410410410410410410410410410410410410410400e39e84555422a84543f14e4208aa1041041bc84543f2ae422a84103f21041041bc84543f21027211542081f908138f762e4208aa104105721041041bc8409c84103f2104105721041041041041043fc841044204e29c0024fd0822a84104106f210272102721150fc8410410421c84104104109f210410410410410410410410463c221151041041108207e47c00343d08aa1040fc84104106f210272102721027210272102721041041bc8410410410410cf21041041041041041117210410410410410410410410463c84104104104104104104104104104104104104104104104104104104139f082082210454410410410410410442082082084fa27001b9f422a8409c8409c8409c8409c8409c8409c8409c8409c8410415c841041041042dc8410410410410439c84104104104104104112f210410410410410410410410411a721041041041041041041041041041047bc84104104104104104104104104104104104104104104104130f0820820820820822115104104104104104104104104104104104104110820820820820820820822be00107e00987c4422aaa1150fc84543f211542081f908138f721154208208210e4208208208216e110813a37211542081f90820820de420820820820821ce4208208208208208208978411082082b800457a115420820837908208208439082082082082087384104104104104420820820820867800467a115420820ae4208208210e1041041041041041041041041041041044208208208208208208208208208208208209278005f78884555422a22102714e42082088409c5f908a8820820822104105729e4208208208216e4208208208208208208208af84422a84103f210410410427c84104104104104104104115f08845508207e104110884103f11e69c0026fc00b3f80402f014f5e07593d08aaaaaa84555546f2115555422aaa1150fc5f908aaa2b9d72115555422aaa1150fc5f908aaa8455081388f21154208208379081392721150fd63908aaaaa1155508a87e2fcab8005c7a115555422aaa1150fc5f908aa10272a84115420820837844204e55c845508207e29d7b908aaa841154204e29c8455082082b8411081393f2115420820ae1041041108207e67c841151041041041044208208210e71c845508207e4208208210e422a1f9bf00105f422aaa1151108138a7211542081f8411081392721151041041044204e47c845441041041041041044208208210e7dc845508207e104104104104104104104110820820820820873b1f210410410410410410410410410410410410410410410410410410413872104115420820820820867908208208208208208208a3844208208221040fc7780040780226f422a8409caa1150fc84115420820ae35c8410455082082082085b90820820820820821fe42082088409c5fb5f211542081f9082082082085b908208208208208208208208208d384110820820820884104106f29e0013fe84555422a84103f210271ee420822102714e422a208208221041041bca7908aa104105721044204e23cbb80055f80214f00be3e845555508aaa8455081388f21150fcbb908aaa8455081388f21151041108138d721151041044204e3bc84543f71e422aaa1151108138a721041108138a721041041108138d721151041041041108207e53c84104104109f211542081f844204e43c00337d08aaa845444204e29c845441108138bf21151041044204e3bc8410410410411081391f2115104104104104104420820ae6bc8410410410410cf2104104104104104104104104104104120721045508208208438411081398700163f422a84104106f2104104108721150fc84543f21108207e23c8410415c84104104109f21041041041041041041147210410410410410410410410411a708208845508207e4208208210e104104104110820820dea5c0054fd08aa1041041bc84104104109f2102721027210272102721040fc84104106f210410410410433c8410410410410410410451c8410410410410410410410410411bf210410410410410410410410410410410412372104104104104104104104104104104104104104104104104104104104104104ffc20820820884115420820ae10410410410410410410410442082082082082087fb7f0025df1108aaa845508207e29c841154208208210e4204e55c845508207e4208208379082082082085b84110813a9f2115420820837908208208208219e4208208208208208222e104104110820820de00107e8455082082b908208208213e420820820820867841041041041044208208208216e0010de845508207e4208208210e1041041041041041041041041041041041041041041041041108208208208208208208208208208208208208208208208208208209c380081f88221155508a8822102717e422a2082210271ae422a20820820884103f26e420820884104104109f26e4208208208208208208208208208df9082082082082082082082082082082082082082082082082082082082082082080020bc4110822a8410410421c8410410410410439c20822104544104104420820820884104106f26e8bc0025bc0109780501f017b1e84555422aa8ae5508aaaaa1155508a87e2fc8455515ceb908aaaaa1155508a87e2fc84555422a8409c4790822102711e422a1fa2f21154204e5508a87e43c00273d08aaaaa11542088409c47908a87e57c8455081390822102711e42082082210271ae422a8409c47aff211542081f9082082b908a87e420820ae42082082084f908a8822102717eefc845508207e420820ae4208208210e422a1f9082082b908208208208219e4208208208208208208208af84422a84103f08208221040fcb78006efa1154204e5508aa1041041bc8409c93908aa1040fc8410410421c2088409ceb908aa1041041bc208208221041041bcf3908aa1041041bc845444204e29cd38007d78030ff422aaa1154204e23c845508207e4204e4204e51c8455082082b90813908139081390822102711e99c845508207e420820ae4204e4204e42081f90820820de42082082082082087f908a882088409c6b8004efa104550813908139081390813908208208439082082082085b908208208208208208208208208237e1108a8820820884103f23e0019be841154208208210e420820820820821ce420820820820820820897908208208208208208208208208208eb84104104422a20820820820820820884104104109f44e0020de845508207e4208208210e42082082082082087f9082082082082082088b90820820820820820820822be4208208208208208208208208208208f7841041041041041041108208208208208208208208bb800a1f8884555422a2088409c5f908aa1040fc20822102727e422a2082082082210410572ce422a2082082082082082082210410410410b74ae422a84103f08208208208208208208208208221041041041041041044bdd79082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082080035bc41108aa102721041057210410410410410e7210410410410410410410411770820884550820820de104104110820820820884104106f29eb1c0037bc0191f807b6f422aaaaaa1155508aa102711e42210272a479088409caa1150fc7bae721155508a87e422a84103f14e422a84104106f210410410410b721041108138a750e422a84104106f210410410410410e7210410410410410410410410411a7088410410411082082b91f000a2f422aaa1154204e23c845444204e29c845441041108207e41c841041041044208208210e59c84550820820de42088409c4798f000caf00417e84555422a1f908a87e422a84103f210271ee422a8410415c8410410421c2210273ae422a8410415c84104104109f210410410410410e708221040fd97908aa1040fc8410410421c8410410410410439c208208208208841041041042dc00203d08aa1041057082082082082082082082082082088410410410410410410410410411bf0008df1108aa10410572102721150fc8410415c841041041042dc8410410410410410445c208221154208208379082082082082082088b841041108a8820820820884104106f2fe00107e0046bc01a0fa115555422aaa1150fc5f908aaa8455081388f2115420820837844204e4fc84550820820de10411082082b99f211542082083790822a22102717e6fc00313d08aaa845508207e4204e3dc845441044204e35c8455082082b841041108207e61c845441041041041041044208208208216e89c84104104104104104112f088410455082082082085b908208208208208208225e1041108aa1040fc20820820884104106f39e00139e00693d08aaaaa1155508a87e2fc84555422a8409c47908a8822102717e422a2082088410415c8f908aa1041041bc8411081388f31e0013de84550822102711e42082088409c5f908208208221040fc83908208208213e42082082082082082089784420822a20820822104110820820de3bcff80076fa1155508aa102711e422a84103f21151108138a72ee422a84103f210410410427c84104104104104104112f0884104104110820820de4dc0021fd08aaa845508207e422a1f90f211542081f908208208213e104420820837a3721155508a888409c53908a88208221041041bc9b908aa1040fc845508207e42088409c4795f45e00137e00493c010c7803f1f00d4fe03227c0c3bf82b8bf (by decide) (by decide) (by decide) (by decide +kernel)

private theorem piece80 : Works 6000000000 0 3 1 2 1 3 2333602204 :=
  combine 546964493 1786637711 (by decide) (by decide) piece78 piece79 (by decide)

private theorem piece81 : Works 6000000000 0 3 1 2 0 1 2336340706 :=
  combine 2738502 2333602204 (by decide) (by decide) piece77 piece80 (by decide)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece82 : Works 6000000000 0 7 3 4 0 2 348558566 :=
  checked 82 0x21155555508aaaaa1155551bc83908aaaaa1155508aaa2b8d72115555422aa8ae3bd43908aaaaa115555422aa8ae3bc845555508aa1044204e23c84543f2be422aaa1150fc5fadf2115555422aaa1150fc5f908aaa2b9d7000d1f422aaaaaa115422a1f95422aa8ae4fc84555422a8409c84543f1ee422a844204e1dc841041108138bf21154204e23d3f908aa10272a84543f21e00155e84555422a8409c47908aa1040fc8411081388f21150fce3908aa1040fc841044204e29c84543f2104105721041154204e2fda3908aa1040fc84104106f21150fc841041041108138ef21041041bc8410410410410439c845508207e1044204e49c002dbd08aaa84550820820de4204e49c845508207e1044204e49c845508207e29de380106fa115555422aa8ae422aaa1154204e23c84543f2ee422aaa11542082083790813927211542081f84110813927211542081f8a778e422aaa1150fc8455088409c3b8df211542210270ee422a1f94766e00277e0114fd08aaaaa1155508a87e2fc84555422a8409c47908aa1027210271be422aa8aea5c84555422a84103f21041057210272ee422a84103f210272102721150fcd7908aa104105721041041bc8409c8409c8410415c8411081388f65e422aaa1154204e23c8411081388f21150fd1780097fa1155508a87e422a84103f210271ee422a84103f2104105721041041bc8409d07908aa1040fc8410415c8409c8409c844204e1dd33908aa104105721027210272102721041041bc84104104109f21151044204e2fdfb908aa1040fc8410415c8409c8409c8409c84103f2104104108721041041041041043fc84104104104104104104115f08845441041041108207e4dc003abd08aaa8455081388f21045441108138d7211542081f8410410442081f98721045508207e2fc00253c01777a1155508aa1040fc8409c7b908aa1040fc8409c8409ca3908aa10272102721027210272fe422a84103f210272102721027210272104105721041108138a766e4208aa104105721027210272102721040fc84104106f210410410410410e721041044204e2fc0025fd08aa1041041bc84104104109f210410410410410e7210410410410410410411472104104104104104104104104104104104104104104104b7c221041041041108139070010df422a84103f21027210272102721027210272102721040fc8410410421c841041041042dc8410410410410410ff210410410410410410410410411a7210410410410410410410410410410410410410412972104104104104104104104104104104104104104104104104104135708208221041041041041041041108208208439f700206f422a84103f21041041bc8410410410410cf21041041041041043fc84104104104104104112f210410410410410410410410410411d7210410410410410410410410410410410487c2082082082082210410410410410e70015cf422aaa1154204e23c845508207e1044204e49c845441041108138ef211542081f84104104104420820ae73c84115104104104104104104104420820820820867a9f21041041041041043fc8410455082082082085b9082082082082082088b9082088409c53b5f0019cf00fb7e84555422a8409c47908aa1040fc8409c7b90822a8410415c8409c8409cbb908aa102711e422a84103f2104105724e422a8410415c84104104109f21041041bd0f90822a8410410421c8410410410410439c84104104104104104112f210410410410410410410410410411d721150fc002ebd08aa1040fc84104106f210410410410433c84104104104104104112f210410410410410410410410411a7210410410410410410410410410410410410412670884103f0010df422a84103f21041041bc8410410421c8410410410410cf2104104104104104104114721041041041041041041041177210410410410410410410410410410410410493c20820820884104104109f00138f422a8410410421c841041041042dc8410410410410439c8410410410410410445c84104104104104104104115f210410410410410410410410411a7082082082082082082082082210410410410410410410457c0053fd08aa1040fc8410415c84104106f210410410410b7210410410410410e721041041041041041044bc841041041041041041041045dc2082082082082082082082082082082082082082082082210410410410410410410410410410410410410410412c70018ff1108aaa845444204e29c841044204e29c845441041044204e41c845441041041041108207e59c841041041041041044208208379af210410410410410e7210410410410410410410410410410410412372104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104001bfe2210455082082b90820820820820821fe104110820820822104105723ee3c00a93c04e7fa115555422aa8ae422aaa1154204e23c84543f2ee422a8409caa1045444204e2fc845508207e420820837841044204e75c845508207e29c0022fd08aaa845508207e11081390f2115420820ae1044204e4fc84550820820de1041041108207e6dc8455082082b84104104104104110820820843a5f21045508208208439082082b98700121f422aaa1045508138a7211542081f844204e43c841151041108138ef21045441041041108139372115420820ae104104104104420820ae7fc845441041041041041041041041108208208208219eadc84544104104104104104104104104104104104104104104104104136f2104104104104104104104104104104104104104104104104104104104e7c841154208208210e4208208208208208222e1044208208221040fc77b8f0029ef422aaa1154204e23c841151108138bf21151041044204e3bc8454410410411081391f21151041041041044204e53c84115104104104104104420820ae71c841041044208208208216e59c845441041041041041041041041041041048dc84104104104104104104104104104104104104127f082088455082082b90820820de4208208208216e420820820820820820820822ee104104110820820820820822104104108735e00189e00a8fd08aaa8455081388f211542081f908138f7211542081f90813908139088409c3b9e721154204e4204e42081f9082082084390822102711eabc8455082082b9081390813908139082082b908208208208219e4208208208208208208208208208208208246e1108a882082088410415c9b8006ffa1154204e4204e4204e4204e42081f90820820de420820820820867908208208208208208225e10410442082082082082088410410421cd7800707a1155508aa102711e4208a888409c5f908aa1041057082088410415cc3908aa1040fc2082082082210410410873fe4208aa1041041bc841151108138bf3ae001f3e00efbc059c7821bdf (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece83 : Works 6000000000 0 5 3 4 1 10 7290973920 :=
  checked 119 0x2115555422aaa1150fc5f908aaa841154204e29c84543f31e422a8409caa1150fc84543f21150fcef908aaa841154204e29c84543f21150fc845508207e4204e3dc8455082082b9081390f00089f422aaa1150fc84543f211542081f8a72115420820ae420820ae4fc84115420820837908208208213e42082082082082087f90813b2f211542081f9082082b90813908139c700114f422aaa1045508138a721150fc84543f21045508207e2fc841154208208210e4204e55c84550820820de4208208208208679082082082082082088b90813b5f210455082082b9082082082085b9082082082082082088b908208208208208208208208208d384110813800547a1045508208208439082082082085b90820820820820821fe4208208208208208208208208234e10410442081f8005a7a115420820ae42082083790813908a87e420820ae422a22102714ed7c00b87d08aaa8455081388f21150fc84543f21150fc84543f211542081f90820820de4204e63c84115420820ae4208208208216e4208208208208208222e4204ed1c84550820820de4208208210e420820820820821ce420820820820820820820822ee11081380049fa11542081f90820820de4208208208216e420820820820867908208208208208208208208bb841044204e00153e8455082082b908208208213e42082082082082087f9082082082082082088b90820820820820820820822be1041041041108208208438006cfa1045508208208213e4208208208208679082082082082082088b908208208208208208208208231e1041041041041044208208208216e001b7e84550820820de4208208210e4208208208208679082082082082082088b841041041041041041041041041041041041041108208208208208208208208208208eb80082fa115420820ae420820837908139081390813908208208439082082082085b908208208208208208208208208208208243e4208a882088409c778007378061df422aaa1154204e23c84543f21150fc84543f21150fc845508207e29c84550820820de42082082084f908139ef211542081f90820820de4208208208216e420820820820821ce420820820820820820820822ee4204e00147e8455082082b90820820843908208208213e42082082082082082089790820820820820820820822be1044204e00165e845508207e420820837908208208213e42082082082082087f90820820820820820820822be10410442081f80057fa104550820820843908208208208219e42082082082082087f908208208208208208208a3841041041044208208378005d7a1041154208208210e4208208208216e4208208208208679082082082082082088b908208208208208208208a3841041041041041041044208208208208678007d7a11542081f90820820de42082082084f908208208208208208208a384104104104104104104104104104420820820820820820897800697a115420820ae42082083784104104104104104104104104104104104104104104104104104104104104104104104104104104104104104420820820820820820820820820820820820820820820820820820820820820820820820008ef002ebe2211542081f90820820de4204e4204e4204e420820ae4208208210e4208208208208208222e420820820820820820820822ee104422a8410415c208208221040fccf8008378081af422aaa1150fc84543f21150fc84543f21150fc84543f21045508138a7211542081f908208208439082082082085b90813a872115420820ae4208208210e42082082084f84110813ab7211542081f9082082b90820820de42082082084f908208208208219e104110813800417a11542081f9082082b908208208213e4208208208216e104104110813b9721041154208208210e4208208208216e420820820820867841041041044204efbc84550820820de4208208208208678410410410410410442081fb3f211542081f9082082b908208208213e104104104104104104110820820deefc84550820820de4208208210e1041041041041041041041041044208208208216e00105e8455082082b90820820de42082082084f9082082082085b841041041041041041041041041041041041044208208208208208208228e001b1e845508207e42082083790820820843841041041041041041041041041041041041041041041041041044208208208208208208208208208df80071fa104550820820de4208208210e1041041041041041041041041041041041041041041041041041041041041041108208208208208208208208208208208208249e00207e84115420820ae104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104100077f88208208845508207e420820ae4208208379082082084390813908139081390813908207e420820837908208208213e42082082082082087f908208208208208208208a3908208208208208208208208208208eb90820820820820820820820820820820820820820820820820993841041041041108aa104105721041041bc2082082082082082082210410410410b76de0046de0294fd08aaa84543f211542081f908138f721045441108138d721045441044204e3bc8454410410411081391f211542081f841041041044204e67c8411510410410410411081397f211510410410410410411081399721045441041041041041041041044204e83c84115104104104104104104104104110813a3f21041041041041041041041041041108207e8fc8455082082b84104104104104104104104104104104420820837b4f21151041041041041041041041041041041041044208208210ecbc84115420820ae10410410410410410410410410410410410410442082082084f80040fa1151041041041041041041041041041041041041041041041041041387211542081f841041041041041041041041041041041041041041041041041041041041040011fe8454410410410410410410410410410410410410410410410410410410410410410410410400129e845508207e10410410410410410410410410410410410410410410410410410410410410410410410410410410410410410400191e84544104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104100069fa11510410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410400207e84104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104001c5e84104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104100099f882082082082082088455082082b908208208213e42082082082086790820820820820821fe420820820820820820897908208208208208208208208231e420820820820820820820820820823ae420820820820820820820820820820820820824ce4208208208208208208208208208208208208208208258e42082082082082082082082082082082082082082082082082099f841041041041041041041041041041041041041108aa104105708208208208208208208208208208208208208208208208208208208221041041041041041041041041041041207000cff006b9e036fbc4422aaa115420820ae422a1f927211542081f90822102711e42082082210271ae422a1fac7211542081f9082088409c53908a87e422a1f908a87eabc84115420820ae42082082210271ae422a1f908a87e42081f908a888409c53bdf211542081f9082082b90820822102717e422a1f908a87e422a1f9082082b908208208439082082082082087390822a2082210271de001a7e845508207e420820ae4208208210e42082082088409c77908a87e422a1f90884103f11e4208208210e4208208208216e420820820820820820897908208208208208208208208208208208208249e422a20820822102720e002c1e845508207e4208208210e4208208208216e4204e4204e4204e422a1f90820820de4208208210e420820820820867908208208208208208208208bb908208208208208208208208208208209039082082082082082082082082082082082082082094b9082082082082082082082082082082082082082082082082082082082082082082082082082080026bc41108aa1041057082082082082088410415d0b8013ffa11542081f9082082b90820820843908139081390813908139081390813908207e42082082084f908208208208208739082082082082082088b90820820820820820820822be4208208208208208208208208208df90820820820820820820820820820820820820820820963908208208208208208208208208208208208208208208208261e42082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082000b8f1041041041108aa1041057082082082082082082082082082210410410410410e76fe006cfe8455082082b9082082084390813908139081390813908139081390813908139081390813908207e4208208208216e420820820820821ce4208208208208208222e4208208208208208208208af908208208208208208208208231e4208208208208208208208208208208f7908208208208208208208208208208208208208208255e4208208208208208208208208208208208208208208208208208208208276e42082082082082082082082082082082082082082082082082082082082082082082082082080025fc41041041041041041041108aa1041057082082082082082082082082082082082082082082088410410410410410410410410469c002a3c0203f8820884555422a8409c47908a87e422a1f908aa1040fc53908aa1040fc8410415c9390822a8410410421c84104104109f2102743e422a8410415c841041041042dc8410410410410410ff2104104104104104104114721041041041041041041041041041047bc8409c0034fd08aa1040fc84104104109f21041041041041043fc841041041041041041041045dc8410410410410410410410410411bf08221040fc0035bd08aa104105721041041087210410410410433c84104104104104104112f210410410410410410410410463c8410410410410410410410410411bf0820820820884104104109f00119f4208aa1041041bc8410410410410439c84104104104104104112f210410410410410410410457c20820820820820820820820820822104104104104104104104117700108f422a8410410421c8410410410410439c20820820820820820820820820820820820820820820820820820820884104104104104104104104104104104104104104104104104133f0011ef1041108aaa8455081388f2115420820ae4204e43c845508207e1044204e49c845508207e10410411081396f210454410410410442081f9672115420820ae10410410410410410411082082082085bad7210410410410410410410410410410410410410412972104104104104104104104104104104104104126708208845508207e420820ae4204e4204e42081f908208208213e4208208208208208208208af90820820820820820820820820820820820820824fe1041108aa1040fc84104104109f082082088454410410410442082083797f71e002c9e00d6bc04adf8173af (by decide) (by decide) (by decide) (by decide +kernel)

private theorem piece84 : Works 6000000000 0 5 3 4 0 2 7639532486 :=
  combine 348558566 7290973920 (by decide) (by decide) piece82 piece83 (by decide)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece85 : Works 6000000000 0 3 3 4 1 6 83333333667 :=
  checked 1 0x0 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem piece86 : Works 6000000000 0 3 3 4 0 2 90972866153 :=
  combine 7639532486 83333333667 (by decide) (by decide) piece84 piece85 (by decide)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece87 : Works 6000000000 0 3 7 8 0 4 69419965083 :=
  checked 159 0x845555508aaa845508a87e29c8455515cd3908aaa845508a87e29c8455542210270ee420822102714e422a1fa2f21155508a87e2fc00233d08aaa845508a87e29c845508207e42088409c47908a87e71c8411542088409c479082088409c53908a87e422a1faaf211542210270ee420822102714e42082082210271ae42082082088409c77908207e42210270ee00133e84555422a22102714e422a1f98f00199f422aaa1045508a87e2fc845508207e42088409c47908a87e71c845508207e42082088409c5f9082082088409c6b908a87ebdc8455082082b90820822102717e422a1f908a87e42081f908a888409c53baf211542081f90820820de422a1f908a87e422a1f9082082b9082082082085b908aa1040fc2088409c93800527a11542081f90820820de42082082084f90813908a87e42081f90820820de42082082084f90820820820820821fe4208208208208208208208208208208f79082082082082082082082082082082082082082082082097b908aa1041057082082088409cc3800c97a1155508aa1041041bc8409c93908aa1040fc2088409c93908aa1041041bc20820822102733e422a84103f14e00163e0113fd08aaa8455081388f2115420820837908a87e4fc841154208208379082082088409c6b908a87e95c845508207e420820ae42082088409c5f908a87e422a1f908aa102711ee5c8455082082b90820820de42082082084f908a87e4204e420820ae4208208210e4208a882210271ae00141e8455082082b90820820de4208208210e422a1f908a87e42081f90820820de4208208208216e4208208208208208208208af908a882082210271de001d5e845508207e420820ae4208208210e4204e4204e4204e422a1f9082082b9082082082085b9082082082082082088b908208208208208208208208bb9082082082082082082082082082082082091b841108aa1040fc20820820822104105739e002fde845508207e4208208379082082084390813908139081390813908139082082b908208208439082082082085b908208208208208208208a390820820820820820820822be42082082082082082082082082082082090f908208208208208208208208208208208208208208208208208208208209db841041041108aa1040fc208208208208208208208841041041042dd6b80123fa1155508aa1040fc8409c7b908aa104105721041041bc22102737e4208a8820822102720e4208aa1041041087082082082088410415d17908aa1041041bc2082082082082082082088410410410410cf63e420822a841041041042dc8411081388f40e00317e020b3d08aaa845508207e4204e3dc845508207e4208208379081398f211542081f9082082b908208208439081390813a77211542081f90820820de4208208210e4204e4204e4204e42210270eedfc845508207e420820ae4208208210e4204e4204e4204e4204e420820837908a888409c5380047fa11542081f90820820de4208208210e4204e4204e4204e42081f90820820843908208208208208739082088409c538005d7a115420820ae42082083790813908139081390813908207e4208208210e420820820820821ce4208208208208208208228e4208208208208208208208208208df908a882082088409c83800947a11542081f9082082b908208208439081390813908139081390813908207e420820ae42082082084f908208208208219e4208208208208208208208af908208208208208208208208208208208243e42082082082082082082082082082082082082082082082082099f9082082082082082082082082082082082082082082082082082082082082082082082080023bc4422a208208208208221040fcbf8013d7a11542081f9082082b9082082084390813908139081390813908139082082b90820820de42082082084f9082082082082082088b90820820820820820820822be420820820820820820820820820823ae42082082082082082082082082082082082082082082082082099f841041108aa1040fc208208208208208221041041bd23801047a115420820ae4208208379082082084390813908139081390813908139081390813908139082082b90820820843908208208208219e420820820820821ce420820820820820820897908208208208208208208208208d3908208208208208208208208208208208208249e42082082082082082082082082082082082082082082096f9082082082082082082082082082082082082082082082082082082082082082080020bd08208208208208208208208208208208208208208208208208208208208208208208208208200097f104104104104104422a2082082082082082082082082082082088410410410410410445dc7801e97a11542081f9082082b908208208439082082082085b908208208208219e4208208208208208222e4208208208208208208208208c790820820820820820820820820820820903908208208208208208208208208208208243e420820820820820820820820820820820820824ce42082082082082082082082082082082082082093f908208208208208208208208208208208208208208208208208267e1041041041041041041041041041041041041041041041041108208208208208208208208208208208208208208208208208209ab801a57a11542081f90820820de4208208210e4208208208216e42082082082086790820820820820821fe10410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410400483e84555422a84103f21041041bc8409cc790822a84104106f082210272de422a84104106f0820822102730e422a84103f21041041bc2082082088409d0f908aa1041057082082082082082088410410421d3b90822a208208208208208208208841041041042dd43908a88208208208208208208208208208208208208208208209939082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082080032bc4422a8409c8409c8409c8409c84104106f210410410427c84104104104104104104104118f082211510410411082082b937000c4f00761e0566bd08aaa845508207e4204e3dc845508207e4208208379081398f2115420820ae4204e4204e4204e6bc8411542082083790813908139081390813a2f21154208208379081390813908139081390813908207eb3c8455082082b90813908139081390813908139081390820820de420820aeedc845508139082082b90820820de4204e4204e4204e4204e4204e4204e420820ae42082082084f908208208208219e4204e00185e845508207e420820ae4204e4204e4204e4204e4204e4204e420820ae420820837908208208213e42082082082082082089790820820820820820820822be420820820820820820820820820823ae422a1f800a2fa115420820ae4204e4204e4204e4204e4204e4204e4204e420820ae42082082084f908208208208219e420820820820820820897908208208208208208208208231e420820820820820820820820820823ae420820820820820820820820820820820820820820820825ee1108a87e00377e8455082082b90813908139081390813908139081390813908207e4208208210e42082082082082087f9082082082082082088b90820820820820820820822be4208208208208208208208208208208f7908208208208208208208208208208208208249e420820820820820820820820820820820820820820820820820820820820827ce1044221040fc4780117fa11542081f90820820de4204e4204e4204e4204e4204e4204e4204e4204e420820ae4208208208216e420820820820821ce420820820820820820897908208208208208208208208208d390820820820820820820820820820823de42082082082082082082082082082082082082082095790820820820820820820820820820820820820820820820820820820820820827fe104104110820820de004dfe845508207e420820ae420820837908139081390813908139081390813908139081390813908139082082b90820820de42082082082082087f908208208208208208225e420820820820820820820822ee4208208208208208208208208208df908208208208208208208208208208209039082082082082082082082082082082082091b90820820820820820820820820820820820820820820820820820826de1041041041041041044208208208208208222e005a1e845508207e4204e4204e4204e4204e4204e4204e4204e4204e4204e4204e4204e4204e4204e4204e420820ae4208208210e420820820820821ce42082082082082087f908208208208208208208208bb908208208208208208208208231e4208208208208208208208208208208208208208252e4208208208208208208208208208208208208208208208208264e420820820820820820820820820820820820820820820820820826ae104104104104104104104104110820820820820820820822be0061de8455082082b90820820de4208208208216e4208208208208679082082082082082088b908208208208208208225e4208208208208208208208af908208208208208208208208231e1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041044208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208003dfc0186f882088455081395422a22102714e422a84103f0822102724e422a84103f082082210272ae422a8410415c20820822102730e422a2082082082088409ca790822a8410415c20820820820820820884103f4be42082082082082082082082088410410421d1f90822a208208208208208208208208208841041041042dd73908a88208208208208208208208208208208208208255e422a2082082082082082082082082082082082082082082082082082082082082082082082080025fd0820820820820820820820820820820820820820820820820820826de104104422a84103f21041041087210410410410b721041041041041041044bc84104104104104104104104104104104104104127f08208208845508207e104104104104110820820843a2f00120f0092de06073c4104 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece88 : Works 6000000000 0 3 15 16 0 8 39827086809 :=
  checked 140 0x845555508aaa84543f17e422aa8ae422aa8ae422aa8ae422aaa1150fc5f908aaa8455081388f21154208208379081392721150fd63908aaa845508207e4208208379081398f2115420820ae4208208210e1108139d7211542082083790820820843841044204e87c84543f000d7f422aaa1154204e23c845508207e4204e3dc8455082082b90820820de1108139bf21154208208379082082084384110813a072104550820820de1041041108139b721154208208210e1041041041044204e7fc845508207e29c0058fd08aaa8455081388f2115420820ae420820837908139a7211542081f90820820de1044204e6fc8455082082b90820820843841044204e81c84550820820de1041041044204e6dc845508207e4208208210e1041041041041108207ea5c845508207e420820ae4208208210e104104104104104104420820837b8f2104550820820de4204e4fc0085bd08aaa84543f211542081f908138f7211542081f90820820843908139a7210455082082b8411081395721154208208210e1041044204e67c8410454410410411081394f2115420820ae4208208210e1041041041044204e9fc8455082082b9082082084384104104104104104110820820dec9c84115420820837841041041041041041041041108208208213ecdc84104550820820de104104104104104104104104104110820820820820873bdf21154208208379082082082085b9082082082082087390813b1700321f422aaa1154208208379081392721151044204e2fc8455082082b8410411081396f2115420820ae420820837841041044204e87c84115420820ae420820837841041041044204e99c8411542082083784104104104104110813a2f210410411510410410410410410442081fa27211542081f841041041041041041041041108208208213ebbc84115420820ae10410410410410410410410410410410442082082082082087f80040fa115420820ae420820837841041041041041041041041041041041041041041041000427a115420820ae10410410410410410410410410410410410410410410410410410400107e8411510410410410410410410410410410410410410410410410410410410410410410410410410410410400159e8455082082b908208208213e42082082082082087f908208208208208208208208208d3908208208208208208208208208208eb844204e001b9e0158fd08aaa845508207e11081390f2115420820ae1041108139572115420820ae42082083784104110813a072115420820ae42082083784104104110813a372104550820820de1041041041044204e7fc845441041041041041044204e65c845508207e420820ae10410410410410410411082082badf2104550820820de104104104104104104104110820820843b07211542081f84104104104104104104104104104104420820820820867b97210455082082b8410410410410410410410410410410410410410410413a721045441041041041041041041041041041041041041041041041041041041041040010be8410410410410410410410410410410410410410410410410410410410410410410410410410004bfa11510410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410400207e22115420820837908208208213e420820820820821ce4208208208208208208208208c7841041108207e0014be01883d08aaa84543f211542081f908138f7211542081f844204e43c845508207e1041044204e55c841151041041044204e4dc8454410410410411081394f21151041041041041044204e5fc845441041041041041044204e65c841151041041041041041041108139df2115104104104104104104104104110813a27211542081f84104104104104104104104104104104420820837b3721151041041041041041041041041041041041041297211510410410410410410410410410410410410410410410413272115104104104104104104104104104104104104104104104104104dbc8411510410410410410410410410410410410410410410410410410410410410400105e845508207e104104104104104104104104104104104104104104104104104104104104104104104104104100056fa1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041040016be841041041041041041041041041041041041041041041041041041041041041041041040011de2082082088411542082082084f908208208208219e4208208208208208222e4208208208208208208208208c7908208208208208208208208208237e1041041041041044208208208216e00231e01d7bd08aa104105721041041087210410410411081390721041041041044204e47c841041041041044204e4dc8410410410410411081394f210410410410410410411081399721041041041041041041044204e6bc841041041041041041041041108139df21150fc84543f21150fc84543f21108207e23c8410410421c841041041042dc8410410410410439c84104104104104104112f210410410410410410410410410411d72104104104104104104104104104104104104126721041041041041041041041041041041041041041297210410410410410410410410410410410410410410410410413272104104104104104104104104104104104104104104104104104104138721041041041041041041041041041041041041041041041041041041041041041000417a1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041000687a104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104002bbe208208208208208208208841045508208208439082082082085b9082082082082087390820820820820821fe420820820820820820820822ee1041041041041041041041041041041041041041044208208208208208208208208234e00291e021c3d0822a8410415c84104106f210410410427c8410410410410cf210410410410410e721041041041041043fc8410410410410410410451c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c84103f21041041bc841041041042dc8410410410410439c8410410410410410445c8410410410410410410451c84104104104104104104104118f21041041041041041041041041046fc8410410410410410410410410410475c8410410410410410410410410410410481c8410410410410410410410410410410410410410412af21041041041041041041041041041041041041041041041041041041387210410410410410410410410410410410410410410410410410410410413b721041041041041041041041041041041041041041041041041041041041041041040010be84104104104104104104104104104104104104104104104104104104104104104104104100048fa1041041041041041041041041041041041041041041041041041041041041041041041041041041041041040015fe8410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410400171e84104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104001c5e8410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410400219e8410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410400261e208208208208208208208208208208208208208208208841045508208208213e420820820820867841041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041108208208208208208208208208208208208208208208208208208208208208208208208200091f003b1e0323bc4104104 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece89 : Works 6000000000 0 2 1 2 4 16 46855515049 :=
  checked 163 0x84555422a84103f210271ee422a84103f210272102728e422a8410415c8410410421c8409c8409d07908aa104105721041041bc8409c8409c8409c8409d4b908aa104105721041041bc8409c8409c8409c8409c8409d73908aa1040fc8410415c84104106f21027210272102721027210272102773e4208aa1041041bc8410410421c8409c8409c8409c8409c8409c8409c8409c84103f00086f422a84103f21041041bc8410410421c8409c8409c8409c8409c8409c8409c8409c8410415c841041041042dc84104106f000c2f422a84103f2104105721027210272102721027210272102721027210272104105721041041087210410410410b721041041041041041044bc84104104109f000faf4208aa104105721041041087210272102721027210272102721027210272104105721041041bc8410410421c841041041042dc8410410410410410445c841041041041041041041045dc8410410410410410410410410410411ef2102700174f422a84103f21041041bc8409c8409c8409c8409c8409c8409c8409c84103f2104105721041041bc8410410421c8410410410410cf2104104104104104104114721041041041041041041041041046fc841041041041041041041041041041041048dc84104104104104104104104104104104104104104104104104c9c84543f00200f4208aa1041041bc8410410421c8409c8409c8409c8409c8409c8409c8409c8409c8410415c8410410421c841041041042dc8410410410410439c8410410410410410445c8410410410410410410410410469c84104104104104104104104104104104104124f210410410410410410410410410410410410410410412c72104104104104104104104104104104104104104104104104104104104104104ffc8410410410410410410410410410410410410410410410410410410410410410410410410400129e84543f00328f422a84103f210410410872102721027210272102721027210272102721027210272102721040fc84104104109f210410410410410e721041041041041043fc8410410410410410410451c841041041041041041041045dc8410410410410410410410410410475c84104104104104104104104104104104104104104a5c84104104104104104104104104104104104104104104104104104104104edc841041041041041041041041041041041041041041041041041041041041041041041040011de208221150fc00c87d08aa1040fc8410415c84104106f210272102721027210272102721027210272102721027210272102721041041bc8410410410410439c8410410410410410445c8410410410410410410451c84104104104104104104104118f210410410410410410410410410411d72104104104104104104104104104104104123721041041041041041041041041041041041041041041041041327210410410410410410410410410410410410410410410410410410410410410410410400117e20820822104105700313f422a84103f21041041bc8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8410415c84104104109f210410410410433c8410410410410410445c8410410410410410410451c84104104104104104104104104104104121f21041041041041041041041041041041041041049fc84104104104104104104104104104104104104104104b1c84104104104104104104104104104104104104104104104104104136f210410410410410410410410410410410410410410410410410410410413b721041041041041041041041041041041041041041041041041041041041041041041041000477882082082082210410410410b7003f6f422a8410415c84104106f2102721027210272102721027210272102721027210272102721027210272102721027210272104105721041041bc841041041042dc8410410410410439c8410410410410410ff210410410410410410410457c8410410410410410410410410411bf210410410410410410410410410411d72104104104104104104104104104104104104104104abc84104104104104104104104104104104104104104104b1c84104104104104104104104104104104104104104104104104104d5c8410410410410410410410410410410410410410410410410410410410413cf082082082082082082082088410410410410410445c00fc7d08aa1041041bc8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c84103f21041041bc841041041042dc8410410410410410445c84104104104104104104115f210410410410410410410410463c8410410410410410410410410410475c84104104104104104104104104104104121f210410410410410410410410410410410410412672104104104104104104104104104104104104104104abc84104104104104104104104104104104104104104104104104133f2104104104104104104104104104104104104104104104104104104138721041041041041041041041041041041041041041041041041041041041041041040010be2082082082082082082082082082082088410410410410410410410410469c012dbd08aa104105721041041bc8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c84103f21041041087210410410410410e721041041041041043fc84104104104104104112f210410410410410410411472104104104104104104104117721041041041041041041041041046fc84104104104104104104104104104104121f2104104104104104104104104104104104104104104104b7c84104104104104104104104104104104104104104104104130f2104104104104104104104104104104104104104104104104104104dbc84104104104104104104104104104104104104104104104104104104139f0820820820820820820820820820820820820820820884104104104104104104104104104104121f004b9f422a8409c8409c84103f21041041bc84104104109f210410410410b721041041041041043fc8410410410410410410451c84104104104104104104104118f21041041041041041041041041046fc8410410410410410410410410410475c84104104104104104104104104104104104124f21041041041041041041041041041041041041049fc84104104104104104104104104104104104104104104104130f210410410410410410410410410410410410410410410410410413572104104104104104104104104104104104104104104104104104104dbc2082082082082082082082082082082082082082082082082082082082082082082082082082210410410410410410410410410410410410410410410410410410410413b70047af104104104104104422aaa1154204e4204e37c84543f21150fc84543f21150fc84543f21150fc84543f21150fc84543f21150fc841154208208379081393f2115420820ae420820837908208208213e4204e9bc845508207e420820ae4208208379082082082085b844204ec1c8455082082b90820820de4208208210e104110813a9f210455082082b908208208439082082082085b84104110813b172115420820837908208208213e42082082082086784104104110813b7721045508208208208219e104104104104110813a7721041045508208208208219e1041041041041044204eafc845508207e420820837908208208213e104104104104104104110813b8f211542082083790820820843908208208213e1041041041041041041044204efbc8455082082b908208208439082082082085b908208208208219e1041041041041041041041044204e00145e84550820820de4208208210e420820820820867841041041041041041041041041044204e00125e84115420820ae420820837908208208213e4208208208216e1041041041041041041041041041041041041044208208210e0018de841045508208208213e4208208208216e1041041041041041041041041041041041041041041044208208208208678005dfa115420820ae4208208210e42082082082086784104104104104104104104104104104104104104104104110820820820820821fe001a3e84104550820820de42082082084f841041041041041041041041041041041041041041041041041041108208208208208208208a380069fa115420820ae4208208208216e104104104104104104104104104104104104104104104104104104104110820820820820820820822be001b3e84115420820837908208208213e1041041041041041041041041041041041041041041041041041041041041041044208208208208208208208208208df8007bfa104550820820de42082082084f9082082082085b84104104104104104104104104104104104104104104104104104104104104104104104104104104104104001fbe845508207e4208208210e10410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410400211e84550820820de4208208210e1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041000a0fa1045441041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041040034be84104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104100084f88208208208208208208208208221154204e42081f9082082b90820820843908208208213e42082082082086790820820820820821fe4208208208208208222e4208208208208208208228e4208208208208208208208af908208208208208208208208208d3908208208208208208208208208237e4208208208208208208208208208208f79082082082082082082082082082082088409d2b9082082082082082082082082082082082082088409d5b908a87e422a1f908a87e422a1f908a87e422a1f908a87e42081f908208208439082082082085b90820820820820821fe420820820820820820897908208208208208208208a3908208208208208208208208bb90820820820820820820820820820823de42082082082082082082082082082082082082093f908208208208208208208208208208208208208208255e420820820820820820820820820820820820820820820825ee4208208208208208208208208208208208208208208208208264e420820820820820820820820820820820820820820820820820820820820827ce4208208208208208208208208208208208208208208208208208208208208208208200088f42082082082082082082082082082082082082082082082082082082082082082082082082082082000a0f42082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082000b8f42082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082000d0f4208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208200100f4208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208004e7d0820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820015df104104104104104104104104104104104104104104104104110822a8410415c8410410421c84104104109f210410410410b7210410410410433c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c84103f21041041087210410410427c841041041042dc8410410410410410ff2104104104104104104114721041041041041041041041177210410410410410410410410411a7210410410410410410410410410411d7210410410410410410410410410410412072104104104104104104104104104104104104126721041041041041041041041041041041041041041297210410410410410410410410410410410410410410410412f72104104104104104104104104104104104104104104104104c3c84104104104104104104104104104104104104104104104104104104e1c84104104104104104104104104104104104104104104104104104104104edc84104104104104104104104104104104104104104104104104104104104104104100042fa10410410410410410410410410410410410410410410410410410410410410410410410400123e8410410410410410410410410410410410410410410410410410410410410410410410410410004bfa10410410410410410410410410410410410410410410410410410410410410410410410410410410410400153e8410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410005afa10410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410005f7a1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041000657a10410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410006e7a104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104001efe841041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041040020de20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820822104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104002ebe04023c0e97782e9cf (by decide) (by decide) (by decide) (by decide +kernel)

private theorem piece90 : Works 6000000000 0 2 1 2 3 8 86682601858 :=
  combine 39827086809 46855515049 (by decide) (by decide) piece88 piece89 (by decide)

private theorem piece91 : Works 6000000000 0 2 1 2 2 4 156102566941 :=
  combine 69419965083 86682601858 (by decide) (by decide) piece87 piece90 (by decide)

private theorem piece92 : Works 6000000000 0 2 1 2 1 2 247075433094 :=
  combine 90972866153 156102566941 (by decide) (by decide) piece86 piece91 (by decide)

private theorem piece93 : Works 6000000000 0 2 1 2 0 1 249411773800 :=
  combine 2336340706 247075433094 (by decide) (by decide) piece81 piece92 (by decide)

private theorem block15 (k : ℕ) (hl : 6000000000 ≤ k) (hu : 0 ≠ 0 → k ≤ 0) :
    rho k ≤ 1810/7254 :=
  from_tree 6000000000 0 249411773800 k (by decide) hl hu piece93 (by decide)

set_option maxHeartbeats 1000000 in
theorem no_tail (k : ℕ) (h : 200000 ≤ k) : rho k ≤ 1810/7254 := by
  by_cases h0 : k ≤ 290000
  · exact block0 k (by omega) (fun _ => h0)
  by_cases h1 : k ≤ 410000
  · exact block1 k (by omega) (fun _ => h1)
  by_cases h2 : k ≤ 610000
  · exact block2 k (by omega) (fun _ => h2)
  by_cases h3 : k ≤ 970000
  · exact block3 k (by omega) (fun _ => h3)
  by_cases h4 : k ≤ 1500000
  · exact block4 k (by omega) (fun _ => h4)
  by_cases h5 : k ≤ 2500000
  · exact block5 k (by omega) (fun _ => h5)
  by_cases h6 : k ≤ 4200000
  · exact block6 k (by omega) (fun _ => h6)
  by_cases h7 : k ≤ 7500000
  · exact block7 k (by omega) (fun _ => h7)
  by_cases h8 : k ≤ 13500000
  · exact block8 k (by omega) (fun _ => h8)
  by_cases h9 : k ≤ 26000000
  · exact block9 k (by omega) (fun _ => h9)
  by_cases h10 : k ≤ 52000000
  · exact block10 k (by omega) (fun _ => h10)
  by_cases h11 : k ≤ 130000000
  · exact block11 k (by omega) (fun _ => h11)
  by_cases h12 : k ≤ 400000000
  · exact block12 k (by omega) (fun _ => h12)
  by_cases h13 : k ≤ 1400000000
  · exact block13 k (by omega) (fun _ => h13)
  by_cases h14 : k ≤ 6000000000
  · exact block14 k (by omega) (fun _ => h14)
  exact block15 k (by omega) (by omega)

end OMA.A342100

namespace OMA.A342100

open ArithmeticFunction Finset

private def pickSmall (n : ℕ) :=
  if n % 2 = 0 then 2 else if n % 3 = 0 then 3
  else if Nat.gcd n (Nat.factorial 1024) = 1 then n else Nat.minFac n

private theorem pickSmall_spec (n : ℕ) (hn : 1 < n) (hu : n < 2^20) :
    (pickSmall n).Prime ∧ pickSmall n ∣ n := by
  unfold pickSmall
  split_ifs with h2 h3 h
  · exact ⟨Nat.prime_two, Nat.dvd_of_mod_eq_zero h2⟩
  · exact ⟨Nat.prime_three, Nat.dvd_of_mod_eq_zero h3⟩
  · refine ⟨?_, dvd_refl _⟩
    by_contra hp
    have hg := (Nat.coprime_factorial_iff hn.ne').mp h
    have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hp
    have hb := Nat.pow_le_pow_left (by omega : 1024 ≤ n.minFac) 2
    omega
  · exact ⟨Nat.minFac_prime hn.ne', Nat.minFac_dvd n⟩

private def quickSigma : ℕ → ℕ → ℕ
  | 0, _ => 1
  | t+1, n =>
    if n = 1 then 1 else
    let p := pickSmall n
    let v := Nat.gcd n (p^20)
    ((p*v-1)/(p-1)) * quickSigma t (n/v)

private theorem fast_primepart {n p : ℕ} (hn : 0 < n) (hu : n < 2^20)
    (hp : p.Prime) (hd : p ∣ n) :
    let v := Nat.gcd n (p^20)
    2 ≤ v ∧ v.Coprime (n/v) ∧ (p*v-1)/(p-1) = sigma 1 v := by
  let v := Nat.gcd n (p^20)
  have dvd : v ∣ n := Nat.gcd_dvd_left _ _
  have hv : 0 < v := Nat.pos_of_dvd_of_pos dvd hn
  have hpv : p ∣ v := Nat.dvd_gcd hd (dvd_pow_self _ (by decide : 20 ≠ 0))
  have hl : 2 ≤ v := hp.two_le.trans (Nat.le_of_dvd hv hpv)
  obtain ⟨k, hk, he⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right n (p^20))
  change v = p^k at he
  refine ⟨hl, ?_, ?_⟩
  · have hc : p.Coprime (n/v) := by
      apply hp.coprime_iff_not_dvd.mpr
      intro h
      have hk' : k < 20 := by
        have h1 : p^k < 2^20 := he ▸ (Nat.le_of_dvd hn dvd).trans_lt hu
        have h2 := Nat.pow_le_pow_left hp.two_le k
        by_contra! h3
        exact (Nat.not_lt_of_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) h3).trans h2)) h1
      have h1 : v*p ∣ n := by
        have hh := mul_dvd_mul_left v h
        rwa [Nat.mul_div_cancel' dvd] at hh
      have h2 : v*p ∣ p^20 := by
        rw [he, ← pow_succ]
        exact pow_dvd_pow _ hk'
      have h3 := Nat.le_of_dvd hv (Nat.dvd_gcd h1 h2)
      exact (Nat.not_lt_of_ge h3) (by nlinarith [hp.two_le])
    change v.Coprime (n/v)
    rw [he] at hc ⊢
    exact hc.pow_left k
  · change (p*v-1)/(p-1) = sigma 1 v
    rw [he, sigma_one_apply_prime_pow hp, ← pow_succ', ← geom_sum_mul_of_one_le hp.one_le]
    exact Nat.mul_div_cancel _ (by have := hp.two_le; omega : 0 < p-1)

private theorem quickSigma_spec (t n : ℕ) (hn : 0 < n) (hu : n < 2^20)
    (ht : n < 2^t) : quickSigma t n = sigma 1 n := by
  induction t generalizing n with
  | zero => simp at ht; omega
  | succ t ih =>
    rw [quickSigma]
    split_ifs with he
    · simp [he]
    have hp := pickSmall_spec n (by omega) hu
    let p := pickSmall n
    let v := Nat.gcd n (p^20)
    have dvd : v ∣ n := Nat.gcd_dvd_left _ _
    have hv : 0 < v := Nat.pos_of_dvd_of_pos dvd hn
    obtain ⟨hl, hc, hr⟩ := fast_primepart hn hu hp.1 hp.2
    change 2 ≤ v at hl
    have hpos : 0 < n/v := Nat.div_pos (Nat.le_of_dvd hn dvd) hv
    have hlt : n/v < 2^t := by
      apply (Nat.div_lt_iff_lt_mul hv).mpr
      rw [pow_succ] at ht
      exact ht.trans_le (Nat.mul_le_mul_left _ hl)
    have hrec := ih (n/v) hpos ((Nat.div_le_self n v).trans_lt hu) hlt
    change (p*v-1)/(p-1) * quickSigma t (n/v) = sigma 1 n
    rw [hrec, hr, ← isMultiplicative_sigma.map_mul_of_coprime hc, Nat.mul_div_cancel' dvd]

end OMA.A342100

namespace OMA.A342100

open ArithmeticFunction Finset OMA.S_oeis_a342100
open scoped Classical

private structure PCState where
  cnt : ℕ
  best : ℕ
  idx : ℕ
  recs : ℕ
  deriving DecidableEq

private def pcUpdate (s : PCState) (n : ℕ) : PCState :=
  let c := s.cnt + (if 2*n < quickSigma 20 n then 1 else 0)
  if s.best*n < c*s.idx then ⟨c,c,n,s.recs+1⟩ else ⟨c,s.best,s.idx,s.recs⟩

private def pcScan : ℕ → ℕ → PCState → PCState
  | 0, k, s => pcUpdate s (k+1)
  | t+1, k, s => pcScan t (k + 2^t) (pcScan t k s)

private def pcCount (k : ℕ) := ((Icc 1 k).filter IsAbundant).card

private noncomputable def pcRecords (k : ℕ) := (Icc 1 k).filter (· ∈ records)

private theorem pc_count_succ (P : ℕ → Prop) [DecidablePred P] (k : ℕ) :
    ((Icc 1 (k+1)).filter P).card = ((Icc 1 k).filter P).card + if P (k+1) then 1 else 0 := by
  have he : Icc 1 (k+1) = insert (k+1) (Icc 1 k) := by
    ext x
    simp only [mem_insert, mem_Icc]
    omega
  rw [he, filter_insert]
  split <;> simp

private theorem pc_count_succ_fast (k : ℕ) (hu : k+1 < 2^20) :
    pcCount (k+1) = pcCount k + if 2*(k+1) < quickSigma 20 (k+1) then 1 else 0 := by
  rw [quickSigma_spec 20 _ (by omega) hu hu, sigma_one_apply,
    Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have h : (2*(k+1) < (∑ i ∈ (k+1).properDivisors, i) + (k+1)) ↔ IsAbundant (k+1) := by
    unfold IsAbundant
    omega
  simp only [pcCount, h, pc_count_succ]

private theorem pc_rho_lt (i n : ℕ) (hi : 1 ≤ i) (hn : 1 ≤ n) :
    rho i < rho n ↔ pcCount i * n < pcCount n * i := by
  have hi' : (0:ℚ) < i := by exact_mod_cast (show 0 < i by omega)
  have hn' : (0:ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  unfold rho pcCount
  rw [div_lt_div_iff₀ hi' hn']
  norm_cast

private theorem pc_rise {k : ℕ} (hk : 1 ≤ k) (h : rho k < rho (k+1)) : IsAbundant (k+1) := by
  have hm := (pc_rho_lt k (k+1) hk (by omega)).mp h
  by_contra hn
  have he : pcCount (k+1) = pcCount k := by
    unfold pcCount
    rw [pc_count_succ, if_neg hn, add_zero]
  rw [he, Nat.mul_succ] at hm
  omega

private structure PCGood (k : ℕ) (s : PCState) : Prop where
  count : s.cnt = pcCount k
  value : s.best = pcCount s.idx
  lower : 1 ≤ s.idx
  upper : s.idx ≤ k
  witness : s.idx = 1 ∨ s.idx ∈ records
  maximum : ∀ j, 1 ≤ j → j ≤ k → rho j ≤ rho s.idx
  total : s.recs = (pcRecords k).card

private theorem pc_initial : PCGood 1 ⟨0,0,1,0⟩ := by
  have h : ¬IsAbundant 1 := by simp [IsAbundant]
  have hr : 1 ∉ records := fun he => h he.1
  have hcount : pcCount 1 = 0 := by simp [pcCount, h]
  refine ⟨hcount.symm, hcount.symm, le_rfl, le_rfl, Or.inl rfl, ?_, ?_⟩
  · intro j h1 h2
    exact le_of_eq (congrArg rho (le_antisymm h2 h1))
  · have he : pcRecords 1 = ∅ := by
      unfold pcRecords
      apply filter_eq_empty_iff.mpr
      intro x hx
      have ex : x = 1 := by simpa using hx
      exact ex.symm ▸ hr
    rw [he]
    rfl

private theorem pc_next {s : PCState} {k : ℕ} (hs : PCGood k s) (hu : k+1 < 2^20) :
    PCGood (k+1) (pcUpdate s (k+1)) := by
  have hk := hs.lower.trans hs.upper
  have hn : 1 ≤ k+1 := by omega
  have hrec : (pcRecords (k+1)).card =
      (pcRecords k).card + if k+1 ∈ records then 1 else 0 :=
    pc_count_succ _ _
  have hmax := hs.maximum
  unfold pcUpdate
  rw [hs.count, ← pc_count_succ_fast k hu]
  dsimp only
  rw [hs.value]
  split_ifs with hcomp
  · have hc := (pc_rho_lt _ _ hs.lower hn).mpr hcomp
    have hm : ∀ j, 1 ≤ j → j < k+1 → rho j < rho (k+1) :=
      fun j hj hj' => (hmax j hj (by omega)).trans_lt hc
    have hr : k+1 ∈ records := ⟨pc_rise hk (hm k hk (by omega)), hm⟩
    refine ⟨rfl, rfl, hn, le_rfl, Or.inr hr, ?_, ?_⟩
    · intro j hj hj'
      rcases eq_or_lt_of_le hj' with rfl | hj''
      · exact le_rfl
      · exact (hm j hj hj'').le
    · rw [hrec, if_pos hr, ← hs.total]
  · have hc : ¬rho s.idx < rho (k+1) := fun h => hcomp ((pc_rho_lt _ _ hs.lower hn).mp h)
    have hr : k+1 ∉ records :=
      fun h => hc (h.2 s.idx hs.lower (Nat.lt_succ_of_le hs.upper))
    refine ⟨rfl, rfl, hs.lower, hs.upper.trans (Nat.le_succ k), hs.witness, ?_, ?_⟩
    · intro j hj hj'
      rcases eq_or_lt_of_le hj' with rfl | hj''
      · exact le_of_not_gt hc
      · exact hmax j hj (by omega)
    · rw [hrec, if_neg hr, add_zero, ← hs.total]

private theorem pc_valid (t k : ℕ) (s : PCState) (hs : PCGood k s) (hu : k+2^t < 2^20) :
    PCGood (k+2^t) (pcScan t k s) := by
  induction t generalizing k s with
  | zero =>
    rw [pow_zero] at hu ⊢
    exact pc_next hs hu
  | succ t ih =>
    rw [pow_succ, mul_two, ← add_assoc] at hu ⊢
    rw [pcScan]
    exact ih _ _ (ih _ _ hs ((Nat.le_add_right _ _).trans_lt hu)) hu

end OMA.A342100

namespace OMA.A342100

private def pcMod : ℕ := 0x3b29322c40feb06aca0706e58094a93e7b2a6c8094f15bb949f4435a0478234e25ab947a600a2bc29b3a0b99933991065bbce35fa15f856707507e84a6927b85c56b0f851c4f1d2dcbae861591cff41610e251007167a3a4bf5835411ef6184319085cc02533cd1ee2a59200754b00d69204e0ea1c6d4d75be6c40944ecf409984cfb44fcc9f4de3d80ba5ff9d7df8f618a3f7f8fe7c560dee29438b5ee95dd4c5e098cfa07bbf43488489692834389bb38ce57fcf0e5ec3d0cb1340b31ae620828b45900debf6ee2e0fe6bc3ea8c176278cccbbefde4bd204a238d8eafd889d1c3a207f429682bc5e2e91785afcf97691d88c529948aa8bb77901bff362f08601c933ae100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def pcMask (u : ℕ) : ℕ :=
  if 4095 < u then 0 else
  (0x69a99aa9aa9899a899a9aa99a9a99aa99898a9a898a9a999a9a89aa9a999a9a99aa9a89989a999a9aa98a9a998a98a99a9a899a9a299a9a99aa9a998a9999aa9a998a9a099a9aa99a9a998a9aa99a9a99899aa99a9a99aa9a998a9a899a9aa9999a899a9a898a9a99a29a998a9a89889aa99a9a89aa9a998a98998a9a898a9a999a9a898a9a999a98a9889a99aa9aa99a9a89aa9a999a9a898a9a899a9a49989aa98a9a99aa99a98a9a99a99a899a9a999a9a99829a89aa9aa9889a999a9a999a9a99aa9aa99a9a89a99aa99a9a898a9a99929999aa9aa9899a999a9a898a9a998a99a98a9a898a9a999a9a89aa9a999a9a998a9a898a9a099a98a98a9a99aa9a898a9a89989a299a9a89aa9a999a9999aa9a99999a899a9aa99a9a99aa98899a9a89aa98099a9a99aa9a998a98899a9aa9899a899a9a898a9a99a69a998a9a998a9a299a9a898a9a998a9a89aa9a89999a999a9aa99a9a999a9aa99a9a89aa9a899a9a898a9a998a9889aa9aa99a9a19989aa98a9a998a99a99a9a99aa9a299a9a999a9a998a9989aa9a898a9a899a9a998a9a99a299a99a9a89a99a899a9a99aa9a99829a99aa9aa99a9a899a9aa9989a998a98a98a9a898a9a999a9a89aa9a99929a99aa9aa98a9a899a9aa98a9a998a9aa98a9a89999a499a9a89aa9a999a9989aa9a99889a099a9a899a9a99aa9a898a9a89a99aa9929a998a9a998a98899a9aa9899a199a9aa98a9999a29a999a9a998a9aa99a9a99aa9a999a9a898a9aa98a9a999a9a899a9a999a99a98a9a99a89aa99a9a89aa9a998a9a898a9aa99a9a099a9aa99a9a99a299898a9a99aa9aa99a9a899a9a99989889aa9aa99a98999a9a998a9a99aa9a899a9a89899aa99a9a89aa9a99869a998a9aa9889a899a9aa98a9a99aa9a899a9a99aa9a199a9a99aa9a999a98898a9aa9899a899a9aa99a9a99aa9aa98a9a999a9a099a9a99aa9a998a9989aa9a999a9a899a9a899a9a99889aa98a9a89a89aa99a9a99aa9a999a98899a9a89899a999a9aa98a9a998298999a9a89aa9aa99a9a89aa9a998a9a99aa98a98a9a999a9aa98a9a999a9aa98a9a898a9aa99a9a998a9a998a9a99aa9aa9989a499a9aa99a9a99aa99a98a9a99aa9a899a9a899a9a998a9889aa9a999a9a899a9a998a9a99aa9aa99a9a89a99aa99a9a899a9a99929a99aa9aa98a9a999a9aa98a9a998a9aa98a9a89a99a999a9a89aa9a999a9a99aa9aa98a9a099a9a998a9a99aa99a99a9a899a9a299a9a89aa9a999299898a9a998a9a999a9aa99a9a99aa9aa98a9a99a89aa99a9a99aa9a998a98999a9aa9999a899a9aa98a9a99a298999a9a89a89aa99a9a99aa9a998a9889aa9aa9889a999a9aa99a9a999a98a9889a99a89aa99a9889aa9a998a9889aa9aa9989a999a9aa99a9a99aa99898a9a99889a899a9a899a9a998a9a89aa8 >>> (2*u)) % 4

private def pcFlag (n : ℕ) : ℕ :=
  if n ≤ 4095 then if 2*n < quickSigma 20 n then 1 else 0 else
  let i := pcMask (Nat.gcd n pcMod)
  if i = 0 then if 2*n < quickSigma 20 n then 1 else 0
  else if i = 1 then 1 else 0

end OMA.A342100

namespace OMA.A342100

open ArithmeticFunction Finset

private theorem pc_rough_quotient {n : ℕ} (hn : 0 < n) (hu : n < 2^20) :
    let a := Nat.gcd n pcMod
    a.Coprime (n/a) ∧ (∀ p : ℕ, p.Prime → p ∣ n/a → 37 ≤ p) := by
  let a := Nat.gcd n pcMod
  have ha : a ∣ n := Nat.gcd_dvd_left _ _
  have hm : pcMod = (Nat.factorial 36)^20 := by decide +kernel
  have hrough : ∀ p : ℕ, p.Prime → p ∣ n/a → 37 ≤ p := by
    intro p hp hpr
    by_contra! hsmall
    have hg : p^20 ∣ pcMod := by
      rw [hm]
      exact pow_dvd_pow_of_dvd (hp.dvd_factorial.mpr (by omega)) _
    have hd := hpr.trans (Nat.div_dvd_of_dvd ha)
    let v := Nat.gcd n (p^20)
    have hv : v ∣ a := Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans hg)
    have hdv : p ∣ v := Nat.dvd_gcd hd (dvd_pow_self _ (by decide : 20 ≠ 0))
    have hc : v.Coprime (n/v) := (fast_primepart hn hu hp hd).2.1
    exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt hdv
      (hpr.trans (Nat.div_dvd_div_left ha hv))) hc
  refine ⟨Nat.coprime_of_dvd (fun p hp hpa hpr => ?_), hrough⟩
  have hd : p ∣ pcMod := hpa.trans (Nat.gcd_dvd_right _ _)
  rw [hm] at hd
  exact (not_lt_of_ge (hrough p hp hpr)) (Nat.lt_succ_of_le
    (hp.dvd_factorial.mp (hp.dvd_of_dvd_pow hd)))

private theorem pc_rough_sigma (j r : ℕ) (hr : 0 < r) (hu : r < 2^20)
    (ht : r < 37^(j+1)) (h : ∀ p : ℕ, p.Prime → p ∣ r → 37 ≤ p) :
    sigma 1 r * 36^j ≤ r * 37^j := by
  induction j generalizing r with
  | zero =>
    have he : r = 1 := by
      by_contra hn
      have hp := h _ (Nat.minFac_prime hn) (Nat.minFac_dvd r)
      exact (not_lt_of_ge (hp.trans (Nat.minFac_le hr))) (by simpa using ht)
    simp [he]
  | succ j ih =>
    by_cases h1 : r = 1
    · simp [h1, Nat.pow_le_pow_left (by decide : 36 ≤ 37) (j+1)]
    let p := r.minFac
    have hp : p.Prime := Nat.minFac_prime h1
    have hd : p ∣ r := Nat.minFac_dvd r
    have h37 := h p hp hd
    let v := Nat.gcd r (p^20)
    have hv : v ∣ r := Nat.gcd_dvd_left _ _
    have hvp : 0 < v := Nat.pos_of_dvd_of_pos hv hr
    have hpv : p ∣ v := Nat.dvd_gcd hd (dvd_pow_self _ (by decide : 20 ≠ 0))
    have hv37 := h37.trans (Nat.le_of_dvd hvp hpv)
    have hs : sigma 1 v * 36 ≤ v*37 := by
      have he : (p*v-1)/(p-1) = sigma 1 v := (fast_primepart hr hu hp hd).2.2
      rw [← he]
      apply le_of_mul_le_mul_right _ (show 0 < p-1 by omega)
      have hd' := Nat.div_mul_le_self (p*v-1) (p-1)
      rw [mul_right_comm _ 36]
      refine (Nat.mul_le_mul_right _ hd').trans ?_
      rw [Nat.mul_sub, mul_one]
      have hle := Nat.mul_le_mul_left v h37
      apply Nat.le_sub_of_add_le
      nlinarith only [hle, Nat.sub_le (p*v) 1]
    have hpos : 0 < r/v := Nat.div_pos (Nat.le_of_dvd hr hv) hvp
    have hlt : r/v < 37^(j+1) := by
      apply (Nat.div_lt_iff_lt_mul hvp).mpr
      rw [pow_succ 37 (j+1)] at ht
      exact ht.trans_le (Nat.mul_le_mul_left _ hv37)
    have hrq := ih (r/v) hpos ((Nat.div_le_self r v).trans_lt hu) hlt
      (fun q hq hqr => h q hq (hqr.trans (Nat.div_dvd_of_dvd hv)))
    have hc : v.Coprime (r/v) := (fast_primepart hr hu hp hd).2.1
    have he : sigma 1 r = sigma 1 v * sigma 1 (r/v) := by
      rw [← isMultiplicative_sigma.map_mul_of_coprime hc, Nat.mul_div_cancel' hv]
    rw [he]
    calc
      _ = (sigma 1 v * 36) * (sigma 1 (r/v)*36^j) := by ring
      _ ≤ (v*37)*((r/v)*37^j) := Nat.mul_le_mul hs hrq
      _ = (v*(r/v)) * 37^(j+1) := by ring
      _ = _ := by rw [Nat.mul_div_cancel' hv]

end OMA.A342100

namespace OMA.A342100

open ArithmeticFunction Finset

private def pcCheck (a : ℕ) : Bool :=
  if pcMask a = 0 then true else
  if pcMask a = 1 then decide (2*a ≤ quickSigma 20 a)
  else decide (quickSigma 20 a * 37^3 ≤ 2*a*36^3)

private def pcTree : ℕ → ℕ → Bool
  | 0, k => pcCheck k
  | t+1, k => pcTree t k && pcTree t (k + 2^t)

set_option maxHeartbeats 6000000 in
private theorem pcTable : pcTree 12 0 = true := by decide +kernel

private theorem pcTree_valid (t k a : ℕ) (ht : pcTree t k = true) (h1 : k ≤ a)
    (h2 : a < k+2^t) : pcCheck a = true := by
  induction t generalizing k with
  | zero =>
    rw [pow_zero] at h2
    have := show k = a by omega
    subst k
    exact ht
  | succ t ih =>
    rw [pcTree, Bool.and_eq_true] at ht
    rw [pow_succ, mul_two, ← add_assoc] at h2
    rcases lt_or_ge a (k+2^t) with h | h
    · exact ih k ht.1 h1 h
    · exact ih _ ht.2 h h2

private theorem pc_flag_spec {n : ℕ} (hn : 4095 < n) (hu : n < 2^20) :
    pcFlag n = if 2*n < quickSigma 20 n then 1 else 0 := by
  let a := Nat.gcd n pcMod
  have ha : a ∣ n := Nat.gcd_dvd_left _ _
  have hp : 0 < a := Nat.pos_of_dvd_of_pos ha (by omega)
  have he : a*(n/a) = n := Nat.mul_div_cancel' ha
  have hpos : 0 < n/a := Nat.div_pos (Nat.le_of_dvd (by omega : 0 < n) ha) hp
  obtain ⟨hc, hr⟩ := pc_rough_quotient (by omega : 0 < n) hu
  have hs : quickSigma 20 n = sigma 1 a * sigma 1 (n/a) := by
    rw [quickSigma_spec _ _ (by omega) hu hu, ← isMultiplicative_sigma.map_mul_of_coprime hc,
      Nat.mul_div_cancel' ha]
  unfold pcFlag
  rw [if_neg (not_le_of_gt hn)]
  dsimp only
  by_cases hz : pcMask a = 0
  · rw [if_pos hz]
  rw [if_neg hz]
  have hmin : a ≤ 4095 := by
    by_contra! h
    exact hz (by simp only [pcMask, if_pos h])
  have ht := pcTree_valid 12 0 a pcTable (by omega) (by omega)
  rw [pcCheck, if_neg hz, quickSigma_spec 20 a hp (by omega) (by omega)] at ht
  rw [hs]
  by_cases h : pcMask a = 1
  · rw [if_pos h] at ht ⊢
    have ht' := of_decide_eq_true ht
    have hgt : 1 < n/a := by
      by_contra! h1
      have hh := Nat.mul_le_mul_left a h1
      rw [he, mul_one] at hh
      omega
    have hlarge : n/a < sigma 1 (n/a) := by
      rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
      have hsum : 0 < ∑ d ∈ (n/a).properDivisors, d := by
        exact Finset.sum_pos (fun _ hd => Nat.pos_of_mem_properDivisors hd)
          ⟨1, Nat.one_mem_properDivisors_iff_one_lt.mpr hgt⟩
      omega
    have hB : 2*n < sigma 1 a * sigma 1 (n/a) := by
      calc
        _ = 2*a*(n/a) := by rw [mul_assoc, he]
        _ < 2*a*sigma 1 (n/a) := Nat.mul_lt_mul_of_pos_left hlarge (by omega)
        _ ≤ _ := Nat.mul_le_mul_right _ ht'
    rw [if_pos hB]
  · rw [if_neg h] at ht ⊢
    have ht' := of_decide_eq_true ht
    have hrough := pc_rough_sigma 3 (n/a) hpos ((Nat.div_le_self n a).trans_lt hu)
      (by have := Nat.div_le_self n a; omega) hr
    have hB : sigma 1 a * sigma 1 (n/a) ≤ 2*n := by
      apply le_of_mul_le_mul_right _ (by decide : 0 < (36:ℕ)^3)
      calc
        _ = sigma 1 a * (sigma 1 (n/a)*36^3) := by rw [mul_assoc]
        _ ≤ sigma 1 a * ((n/a)*37^3) := Nat.mul_le_mul_left _ hrough
        _ = (sigma 1 a * 37^3)*(n/a) := by ring
        _ ≤ 2*a*36^3*(n/a) := Nat.mul_le_mul_right _ ht'
        _ = 2*(a*(n/a))*36^3 := by ring
        _ = _ := by rw [he]
    rw [if_neg (not_lt.mpr hB)]

end OMA.A342100

namespace OMA.A342100

open OMA.S_oeis_a342100

/-- Count and greatest excess over all initial subintervals including the empty one. -/
private def pcBlock : ℕ → ℕ → ℕ × ℕ
  | 0, k =>
    let c := pcFlag (k+1)
    (c, 7254*c - 1810)
  | t+1, k =>
    let l := pcBlock t k
    let r := pcBlock t (k + 2^t)
    (l.1 + r.1, max l.2 (7254*l.1 + r.2 - 1810*2^t))

private theorem pc_block_valid (t k : ℕ) (hk : 4095 ≤ k) (hu : k+2^t < 2^20) :
    pcCount (k+2^t) = pcCount k + (pcBlock t k).1 ∧
    ∀ j, k ≤ j → j ≤ k+2^t →
      7254*pcCount j + 1810*k ≤ 7254*pcCount k + 1810*j + (pcBlock t k).2 := by
  induction t generalizing k with
  | zero =>
    rw [pow_zero] at hu ⊢
    rw [pcBlock, pc_flag_spec (by omega : 4095 < k+1) hu]
    dsimp only
    rw [pc_count_succ_fast k hu]
    refine ⟨rfl, ?_⟩
    intro j h1 h2
    have hj : j = k ∨ j = k+1 := by omega
    rcases hj with rfl | rfl
    · omega
    · rw [pc_count_succ_fast k hu]
      omega
  | succ t ih =>
    rw [pow_succ, mul_two, ← add_assoc] at hu ⊢
    obtain ⟨hl, sl⟩ := ih k hk ((Nat.le_add_right _ _).trans_lt hu)
    obtain ⟨hr, sr⟩ := ih (k+2^t) (hk.trans (Nat.le_add_right _ _)) hu
    rw [pcBlock]
    dsimp only
    refine ⟨by rw [hr, hl, add_assoc], ?_⟩
    intro j h1 h2
    let c := pcBlock t k
    let d := pcBlock t (k+2^t)
    have hL : c.2 ≤ max c.2 (7254*c.1+d.2-1810*2^t) := le_max_left _ _
    have hR : 7254*c.1+d.2-1810*2^t ≤ max c.2 (7254*c.1+d.2-1810*2^t) := le_max_right _ _
    rcases le_total j (k+2^t) with hj | hj
    · exact (sl j h1 hj).trans (Nat.add_le_add_left hL _)
    · have h := sr j hj h2
      rw [hl] at h
      omega

private def PCPrefix (k c : ℕ) : Prop :=
  pcCount k = c ∧ ∀ j, 1 ≤ j → j ≤ k → 7254 * pcCount j ≤ 1810 * j

private theorem pc_attach {k c b e : ℕ} (he : pcBlock 12 k = (b,e))
    (h : PCPrefix k c) (hk : 4095 ≤ k) (hu : k+4096 < 2^20)
    (hs : 7254*c+e ≤ 1810*k) : PCPrefix (k+4096) (c+b) := by
  have H := pc_block_valid 12 k hk hu
  rw [he] at H
  change pcCount (k+4096) = pcCount k + b ∧
    ∀ j, k ≤ j → j ≤ k+4096 →
      7254*pcCount j + 1810*k ≤ 7254*pcCount k + 1810*j + e at H
  rw [h.1] at H
  refine ⟨H.1, ?_⟩
  intro j hj hj'
  rcases le_total j k with h1 | h1
  · exact h.2 j hj h1
  · have := H.2 j h1 hj'
    omega

end OMA.A342100

namespace OMA.A342100

open Finset OMA.S_oeis_a342100
open scoped Classical

private theorem pc_commit {k : ℕ} {s u : PCState} (he : pcScan 12 k s = u)
    (hs : PCGood k s) (hu : k+4096 < 2^20) : PCGood (k+4096) u := by
  rw [← he]
  exact pc_valid 12 _ _ hs hu

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem pc_chunk_0 :
    pcScan 12 1 ⟨0,0,1,0⟩ = ⟨1015,862,3474,67⟩ := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem pc_chunk_1 :
    pcScan 12 4097 ⟨1015,862,3474,67⟩ = ⟨2040,1810,7254,115⟩ := by decide +kernel


private theorem pc_final : PCGood 8193 ⟨2040,1810,7254,115⟩ := by
  have h := pc_commit pc_chunk_0 pc_initial (by decide)
  exact pc_commit pc_chunk_1 h (by decide)

private theorem pc_ratio : rho 7254 = 1810/7254 := by
  have h : 1810 = pcCount 7254 := pc_final.value
  change (pcCount 7254 : ℚ) / ((7254:ℕ):ℚ) = _
  rw [← h]
  norm_num


private theorem pc_first : PCPrefix 8193 2040 := by
  have h0 := pc_final
  refine ⟨h0.count.symm, ?_⟩
  intro j hj hj'
  have hm : rho j ≤ rho 7254 := h0.maximum j hj hj'
  have hb : 1810 = pcCount 7254 := h0.value
  by_contra! h
  apply hm.not_gt
  rw [pc_rho_lt 7254 j (by decide) hj, ← hb, mul_comm _ 7254]
  exact h

set_option maxHeartbeats 6000000 in
private theorem scan8193 : pcBlock 12 8193 = (1014,24804) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan12289 : pcBlock 12 12289 = (1008,5458) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan16385 : pcBlock 12 16385 = (1011,16598) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan20481 : pcBlock 12 20481 = (1011,20274) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan24577 : pcBlock 12 24577 = (1015,21226) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan28673 : pcBlock 12 28673 = (1017,22892) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan32769 : pcBlock 12 32769 = (1015,17088) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan36865 : pcBlock 12 36865 = (1021,26656) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan40961 : pcBlock 12 40961 = (1017,13328) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan45057 : pcBlock 12 45057 = (1014,1824) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan49153 : pcBlock 12 49153 = (1021,46474) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan53249 : pcBlock 12 53249 = (1013,12038) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan57345 : pcBlock 12 57345 = (1025,67206) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan61441 : pcBlock 12 61441 = (1011,21142) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan65537 : pcBlock 12 65537 = (1019,24020) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan69633 : pcBlock 12 69633 = (1017,25644) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan73729 : pcBlock 12 73729 = (1016,21436) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan77825 : pcBlock 12 77825 = (1015,9134) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan81921 : pcBlock 12 81921 = (1018,31176) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan86017 : pcBlock 12 86017 = (1013,20680) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan90113 : pcBlock 12 90113 = (1009,5444) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan94209 : pcBlock 12 94209 = (1017,6858) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan98305 : pcBlock 12 98305 = (1013,13006) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan102401 : pcBlock 12 102401 = (1014,24146) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan106497 : pcBlock 12 106497 = (1015,1824) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan110593 : pcBlock 12 110593 = (1010,5584) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan114689 : pcBlock 12 114689 = (1012,13034) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan118785 : pcBlock 12 118785 = (1007,17004) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan122881 : pcBlock 12 122881 = (1012,13720) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan126977 : pcBlock 12 126977 = (1015,11822) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan131073 : pcBlock 12 131073 = (1008,12978) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan135169 : pcBlock 12 135169 = (1012,7096) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan139265 : pcBlock 12 139265 = (1009,5444) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan143361 : pcBlock 12 143361 = (1005,5514) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan147457 : pcBlock 12 147457 = (1012,22108) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan151553 : pcBlock 12 151553 = (1015,24230) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan155649 : pcBlock 12 155649 = (1003,12810) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan159745 : pcBlock 12 159745 = (1008,9742) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan163841 : pcBlock 12 163841 = (1012,5696) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan167937 : pcBlock 12 167937 = (1014,17046) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan172033 : pcBlock 12 172033 = (1012,13678) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan176129 : pcBlock 12 176129 = (1010,9344) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan180225 : pcBlock 12 180225 = (1015,27444) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan184321 : pcBlock 12 184321 = (1008,29278) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan188417 : pcBlock 12 188417 = (1011,13664) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan192513 : pcBlock 12 192513 = (1008,17676) := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem scan196609 : pcBlock 12 196609 = (1017,25168) := by decide +kernel
set_option maxHeartbeats 1800000 in
private theorem pc_last : PCPrefix 200705 49654 := by
  have h := pc_first
  have h := pc_attach scan8193 h (by decide) (by decide) (by decide)
  have h := pc_attach scan12289 h (by decide) (by decide) (by decide)
  have h := pc_attach scan16385 h (by decide) (by decide) (by decide)
  have h := pc_attach scan20481 h (by decide) (by decide) (by decide)
  have h := pc_attach scan24577 h (by decide) (by decide) (by decide)
  have h := pc_attach scan28673 h (by decide) (by decide) (by decide)
  have h := pc_attach scan32769 h (by decide) (by decide) (by decide)
  have h := pc_attach scan36865 h (by decide) (by decide) (by decide)
  have h := pc_attach scan40961 h (by decide) (by decide) (by decide)
  have h := pc_attach scan45057 h (by decide) (by decide) (by decide)
  have h := pc_attach scan49153 h (by decide) (by decide) (by decide)
  have h := pc_attach scan53249 h (by decide) (by decide) (by decide)
  have h := pc_attach scan57345 h (by decide) (by decide) (by decide)
  have h := pc_attach scan61441 h (by decide) (by decide) (by decide)
  have h := pc_attach scan65537 h (by decide) (by decide) (by decide)
  have h := pc_attach scan69633 h (by decide) (by decide) (by decide)
  have h := pc_attach scan73729 h (by decide) (by decide) (by decide)
  have h := pc_attach scan77825 h (by decide) (by decide) (by decide)
  have h := pc_attach scan81921 h (by decide) (by decide) (by decide)
  have h := pc_attach scan86017 h (by decide) (by decide) (by decide)
  have h := pc_attach scan90113 h (by decide) (by decide) (by decide)
  have h := pc_attach scan94209 h (by decide) (by decide) (by decide)
  have h := pc_attach scan98305 h (by decide) (by decide) (by decide)
  have h := pc_attach scan102401 h (by decide) (by decide) (by decide)
  have h := pc_attach scan106497 h (by decide) (by decide) (by decide)
  have h := pc_attach scan110593 h (by decide) (by decide) (by decide)
  have h := pc_attach scan114689 h (by decide) (by decide) (by decide)
  have h := pc_attach scan118785 h (by decide) (by decide) (by decide)
  have h := pc_attach scan122881 h (by decide) (by decide) (by decide)
  have h := pc_attach scan126977 h (by decide) (by decide) (by decide)
  have h := pc_attach scan131073 h (by decide) (by decide) (by decide)
  have h := pc_attach scan135169 h (by decide) (by decide) (by decide)
  have h := pc_attach scan139265 h (by decide) (by decide) (by decide)
  have h := pc_attach scan143361 h (by decide) (by decide) (by decide)
  have h := pc_attach scan147457 h (by decide) (by decide) (by decide)
  have h := pc_attach scan151553 h (by decide) (by decide) (by decide)
  have h := pc_attach scan155649 h (by decide) (by decide) (by decide)
  have h := pc_attach scan159745 h (by decide) (by decide) (by decide)
  have h := pc_attach scan163841 h (by decide) (by decide) (by decide)
  have h := pc_attach scan167937 h (by decide) (by decide) (by decide)
  have h := pc_attach scan172033 h (by decide) (by decide) (by decide)
  have h := pc_attach scan176129 h (by decide) (by decide) (by decide)
  have h := pc_attach scan180225 h (by decide) (by decide) (by decide)
  have h := pc_attach scan184321 h (by decide) (by decide) (by decide)
  have h := pc_attach scan188417 h (by decide) (by decide) (by decide)
  have h := pc_attach scan192513 h (by decide) (by decide) (by decide)
  have h := pc_attach scan196609 h (by decide) (by decide) (by decide)
  exact h

theorem prefix_bound (k : ℕ) (h1 : 7254 < k) (h2 : k < 200000) : rho k ≤ 1810/7254 := by
  have h := pc_last.2 k (by omega) (by omega)
  rw [← pc_ratio]
  apply le_of_not_gt
  rw [pc_rho_lt 7254 k (by decide) (by omega)]
  have he : 1810 = pcCount 7254 := pc_final.value
  rw [← he, mul_comm _ 7254]
  exact not_lt.mpr h


private theorem scanned_records : records = (pcRecords 8193 : Set ℕ) := by
  ext k
  simp only [pcRecords, mem_coe, mem_filter, mem_Icc]
  refine ⟨fun hk => ⟨⟨?_, ?_⟩, hk⟩, fun h => h.2⟩
  · by_contra! h
    have ha := hk.1
    rw [show k = 0 by omega] at ha
    simp [IsAbundant] at ha
  · by_contra! h
    have higher := hk.2 7254 (by decide) (by omega)
    rw [pc_ratio] at higher
    apply higher.not_ge
    exact if hu : k < 200000 then prefix_bound k (by omega) hu else no_tail k (by omega)

end OMA.A342100

open OMA.A342100 in
theorem OMA.solution : OMA.R_oeis_a342100_R1.H3 := by
  change OMA.S_oeis_a342100.records.ncard = 115
  rw [scanned_records, Set.ncard_coe_finset]
  exact pc_final.total.symm
