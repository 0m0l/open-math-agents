import OMAStatements.S_oeis_a379643
import Mathlib

namespace OMA.S_oeis_a379643

open Finset

-- pi_{m,b}(x), as in the statement of oeis-a380333.
def primeCountingMod (x m b : ℕ) : ℕ :=
  ((Finset.range (x + 1)).filter (fun q => q.Prime ∧ q % m = b)).card

def raceWeight (b : Bool) (n : ℕ) : ℤ :=
  match n % 8 with
  | 1 => 1
  | 3 => if b then 1 else -1
  | 5 => -1
  | 7 => if b then -1 else 1
  | _ => 0

theorem raceWeight_mod (b : Bool) (n : ℕ) : raceWeight b (n % 8) = raceWeight b n := by
  simp only [raceWeight, Nat.mod_mod]

theorem raceWeight_mul (b : Bool) (m n : ℕ) :
    raceWeight b (m*n) = raceWeight b m * raceWeight b n := by
  have h : ∀ (u v : Fin 8) (c : Bool),
      raceWeight c (u.val * v.val % 8) = raceWeight c u.val * raceWeight c v.val := by
    decide +kernel
  rw [← raceWeight_mod b (m*n), Nat.mul_mod, ← raceWeight_mod b m, ← raceWeight_mod b n]
  exact h ⟨m % 8, Nat.mod_lt _ (by decide)⟩ ⟨n % 8, Nat.mod_lt _ (by decide)⟩ b

def racePrimes (x : ℕ) : Finset ℕ := (range (x + 1)).filter Nat.Prime

def raceSum (b : Bool) (x : ℕ) : ℤ := ∑ n ∈ racePrimes x, raceWeight b n

def raceIndicator (r n : ℕ) : ℤ := if n % 8 = r then 1 else 0

theorem raceWeightsDiff (n : ℕ) :
    raceWeight true n - raceWeight false n = 2 * (raceIndicator 3 n - raceIndicator 7 n) := by
  unfold raceWeight raceIndicator
  have h := Nat.mod_lt n (by decide : 0 < 8)
  interval_cases n % 8 <;> decide

theorem raceWeightsSum (n : ℕ) :
    -(raceWeight false n + raceWeight true n) = 2 * (raceIndicator 5 n - raceIndicator 1 n) := by
  unfold raceWeight raceIndicator
  have h := Nat.mod_lt n (by decide : 0 < 8)
  interval_cases n % 8 <;> decide



theorem sum_raceIndicator (x r : ℕ) :
    (∑ n ∈ racePrimes x, raceIndicator r n) = (primeCountingMod x 8 r : ℤ) := by
  unfold raceIndicator primeCountingMod racePrimes
  rw [← filter_filter, ← sum_filter]
  simp

theorem raceSumDiff (x : ℕ) :
    raceSum true x - raceSum false x =
      2 * ((primeCountingMod x 8 3 : ℤ) - primeCountingMod x 8 7) := by
  rw [raceSum, raceSum, ← sum_sub_distrib]
  simp only [raceWeightsDiff, ← mul_sum, sum_sub_distrib, sum_raceIndicator]

theorem raceSumSum (x : ℕ) :
    -(raceSum false x + raceSum true x) =
      2 * ((primeCountingMod x 8 5 : ℤ) - primeCountingMod x 8 1) := by
  rw [raceSum, raceSum, ← sum_add_distrib, ← sum_neg_distrib]
  simp only [raceWeightsSum, ← mul_sum, sum_sub_distrib, sum_raceIndicator]

theorem disproof_of_raceSums (hp : Nat.Prime 5302221931939)
    (hu : raceSum false 5302221931939 = 3637) (hv : raceSum true 5302221931939 = 3637) :
    ¬ (¬ ∃ p : ℕ, p.Prime ∧
      (primeCountingMod p 8 3 : ℤ) - primeCountingMod p 8 7 = 0 ∧
      (primeCountingMod p 8 5 : ℤ) - primeCountingMod p 8 1 < 0) := by
  intro hn
  have h₁ := raceSumDiff 5302221931939
  have h₂ := raceSumSum 5302221931939
  rw [hu, hv] at h₁ h₂
  exact hn ⟨5302221931939, hp, by omega, by omega⟩

end OMA.S_oeis_a379643

namespace OMA.S_oeis_a379643

open Finset

def roughSet (s : Finset ℕ) (x : ℕ) : Finset ℕ :=
  (Icc 1 x).filter fun n => ∀ p ∈ s, ¬ p ∣ n

def roughSum (b : Bool) (x : ℕ) (s : Finset ℕ) : ℤ :=
  ∑ n ∈ roughSet s x, raceWeight b n

theorem roughSum_split (b : Bool) (x p : ℕ) (s : Finset ℕ)
    (hp : p.Prime) (hs : ∀ q ∈ s, q.Prime) (hps : p ∉ s) :
    roughSum b x s =
      roughSum b x (insert p s) + raceWeight b p * roughSum b (x / p) s := by
  classical
  unfold roughSum
  have hFilter : ((roughSet s x).filter fun n => ¬ p ∣ n) = roughSet (insert p s) x := by
    ext n
    simp [roughSet, and_assoc, and_left_comm, and_comm]
  have hsplit := sum_filter_add_sum_filter_not (s := roughSet s x) (fun n => ¬ p ∣ n)
    (raceWeight b)
  rw [hFilter] at hsplit
  rw [← hsplit, mul_sum]
  congr 1
  simp only [not_not]
  symm
  refine sum_bij (fun m _ => p * m) ?_ ?_ ?_ ?_
  · intro m hm
    simp only [roughSet, mem_filter, mem_Icc] at hm ⊢
    refine ⟨⟨⟨Nat.mul_pos hp.pos hm.1.1, ?_⟩, ?_⟩, dvd_mul_right _ _⟩
    · simpa [Nat.mul_comm m p] using (Nat.le_div_iff_mul_le hp.pos).mp hm.1.2
    · intro q hqs hq
      rcases (hs q hqs).dvd_mul.mp hq with hqp | hqm
      · exact hps ((Nat.prime_dvd_prime_iff_eq (hs q hqs) hp).mp hqp ▸ hqs)
      · exact hm.2 q hqs hqm
  · intro a ha c hc h
    exact Nat.eq_of_mul_eq_mul_left hp.pos h
  · intro n hn
    simp only [roughSet, mem_filter, mem_Icc] at hn
    obtain ⟨m, hm⟩ := hn.2
    refine ⟨m, ?_, hm.symm⟩
    simp only [roughSet, mem_filter, mem_Icc]
    refine ⟨⟨?_, (Nat.le_div_iff_mul_le hp.pos).2 ?_⟩, ?_⟩
    · by_contra hh
      have : m = 0 := by omega
      have hn0 := hn.1.1.1
      simp [this] at hm
      omega
    · simpa [Nat.mul_comm m p, ← hm] using hn.1.1.2
    · intro q hqs hq
      exact hn.1.2 q hqs (hm ▸ dvd_mul_of_dvd_right hq p)
  · intro m hm
    exact (raceWeight_mul b p m).symm

def cutStage (b : Bool) (x y : ℕ) (lo hi : Finset ℕ) : ℤ :=
  ∑ a ∈ hi.powerset,
    if (∏ q ∈ a, q) ≤ y then
      (-1) ^ a.card * raceWeight b (∏ q ∈ a, q) * roughSum b (x / (∏ q ∈ a, q)) lo
    else 0

def crossStage (b : Bool) (x y p : ℕ) (lo hi : Finset ℕ) : ℤ :=
  ∑ a ∈ hi.powerset,
    if (∏ q ∈ a, q) ≤ y ∧ y < p * (∏ q ∈ a, q) then
      -((-1) ^ a.card * raceWeight b (p * (∏ q ∈ a, q)) *
        roughSum b (x / (p * (∏ q ∈ a, q))) lo)
    else 0

theorem pivot_cross (b : Bool) (x y p : ℕ) (lo hi : Finset ℕ)
    (hp : p.Prime) (hlo : ∀ q ∈ lo, q.Prime) (hpl : p ∉ lo) (hph : p ∉ hi) :
    cutStage b x y (insert p lo) hi =
      cutStage b x y lo (insert p hi) + crossStage b x y p lo hi := by
  classical
  unfold cutStage crossStage
  rw [sum_powerset_insert hph, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro a ha
  have hpa : p ∉ a := fun hh => hph ((mem_powerset.mp ha) hh)
  rw [prod_insert hpa, card_insert_of_notMem hpa]
  set m : ℕ := ∏ q ∈ a, q
  by_cases hm : m ≤ y
  · have hsplit := roughSum_split b (x / m) p lo hp hlo hpl
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm m p] at hsplit
    have hdiff : roughSum b (x / m) (insert p lo) =
        roughSum b (x / m) lo - raceWeight b p * roughSum b (x / (p * m)) lo := by
      omega
    by_cases hpm : p * m ≤ y
    · simp [hm, hpm, hdiff, Nat.not_lt_of_ge hpm, raceWeight_mul, pow_succ]
      ring
    · simp [hm, hpm, hdiff, Nat.lt_of_not_ge hpm, raceWeight_mul, pow_succ]
      ring
  · have hpm : ¬ p * m ≤ y := by
      have h : m ≤ p*m := by
        simpa using Nat.mul_le_mul_right m (show 1 ≤ p from hp.pos)
      omega
    simp [hm, hpm]

def abovePivots (y k : ℕ) : Finset ℕ := (racePrimes y).filter (k < ·)

def partialSieve (b : Bool) (x y k : ℕ) : ℤ :=
  cutStage b x y (racePrimes k) (abovePivots y k)

def specialAt (b : Bool) (x y p : ℕ) : ℤ :=
  if p.Prime then crossStage b x y p (racePrimes (p - 1)) (abovePivots y p)
  else 0

theorem mem_racePrimes {n x : ℕ} : n ∈ racePrimes x ↔ n ≤ x ∧ n.Prime := by
  simp only [racePrimes, mem_filter, mem_range, Nat.lt_succ_iff]

theorem partialSieve_succ (b : Bool) (x y k : ℕ) (hk : k < y) :
    partialSieve b x y (k+1) = partialSieve b x y k + specialAt b x y (k+1) := by
  classical
  unfold partialSieve specialAt
  have he₁ : racePrimes (k+1) =
      if (k+1).Prime then insert (k+1) (racePrimes k) else racePrimes k := by
    ext n
    by_cases hp : (k+1).Prime <;> simp only [hp, if_true, if_false, mem_insert, mem_racePrimes]
    · constructor
      · intro h
        rcases eq_or_lt_of_le h.1 with h₁ | h₁
        · exact Or.inl h₁
        · exact Or.inr ⟨by omega, h.2⟩
      · rintro (rfl | ⟨h₁, h₂⟩)
        · exact ⟨le_rfl, hp⟩
        · exact ⟨by omega, h₂⟩
    · refine ⟨fun h => ⟨?_, h.2⟩, fun h => ⟨by omega, h.2⟩⟩
      rcases eq_or_lt_of_le h.1 with h₁ | h₁
      · exact (hp (h₁ ▸ h.2)).elim
      · omega
  have he₂ : abovePivots y k =
      if (k+1).Prime then insert (k+1) (abovePivots y (k+1)) else abovePivots y (k+1) := by
    ext n
    by_cases hp : (k+1).Prime <;>
      simp only [abovePivots, hp, if_true, if_false, mem_insert, mem_filter, mem_racePrimes]
    · constructor
      · intro h
        rcases eq_or_lt_of_le (show k+1 ≤ n by omega) with h₁ | h₁
        · exact Or.inl h₁.symm
        · exact Or.inr ⟨h.1, h₁⟩
      · rintro (rfl | ⟨h₁, h₂⟩)
        · exact ⟨⟨by omega, hp⟩, by omega⟩
        · exact ⟨h₁, by omega⟩
    · refine ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, by omega⟩⟩
      rcases eq_or_lt_of_le (show k+1 ≤ n by omega) with h₁ | h₁
      · exact (hp (h₁.symm ▸ h.1.2)).elim
      · exact h₁
  rw [he₁, he₂, Nat.add_sub_cancel]
  by_cases hp : (k+1).Prime
  · simp only [if_pos hp]
    apply pivot_cross b x y (k+1) _ _ hp
    · exact fun q hq => (mem_racePrimes.mp hq).2
    · simp [mem_racePrimes]
    · simp [abovePivots]
  · simp [hp]

theorem sum_special_prefix (b : Bool) (x y k : ℕ) (hk : k ≤ y) :
    partialSieve b x y k = partialSieve b x y 0 + ∑ i ∈ range k, specialAt b x y (i+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [partialSieve_succ b x y k (by omega), ih (by omega), sum_range_succ, add_assoc]

theorem LMO_residual (b : Bool) (x y : ℕ) (hy : 1 ≤ y) :
    roughSum b x (racePrimes y) =
      partialSieve b x y 0 + ∑ i ∈ range y, specialAt b x y (i+1) := by
  have hi : abovePivots y y = ∅ := by
    ext n
    simp only [abovePivots, mem_filter, mem_racePrimes, notMem_empty, iff_false]
    omega
  simpa [partialSieve, hi, cutStage, hy, raceWeight] using sum_special_prefix b x y y le_rfl

end OMA.S_oeis_a379643

namespace OMA.S_oeis_a379643

open Finset ArithmeticFunction
open scoped Moebius

def squarefreeProducts (s : Finset ℕ) (y : ℕ) : Finset ℕ :=
  (Icc 1 y).filter fun m => Squarefree m ∧ m.primeFactors ⊆ s

theorem moebius_product (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    μ (∏ p ∈ s, p) = (-1) ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hp := hs p (mem_insert_self p s)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (mem_insert_of_mem hq)
    rw [prod_insert hps, isMultiplicative_moebius.map_mul_of_coprime,
      moebius_apply_prime hp, ih hs', card_insert_of_notMem hps, pow_succ, mul_comm]
    change p.Coprime (∏ q ∈ s, q)
    rw [hp.coprime_iff_not_dvd, hp.prime.dvd_finsetProd_iff]
    push_neg
    intro q hq hdiv
    exact hps ((Nat.prime_dvd_prime_iff_eq hp (hs' q hq)).mp hdiv ▸ hq)

theorem squarefree_product (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) :=
  moebius_ne_zero_iff_squarefree.mp (by rw [moebius_product s hs]; positivity)

theorem sum_squarefreeProducts (s : Finset ℕ) (y : ℕ) (hs : ∀ p ∈ s, p.Prime)
    (f : ℕ → ℤ) :
    (∑ a ∈ s.powerset, if (∏ p ∈ a, p) ≤ y then
      (-1) ^ a.card * f (∏ p ∈ a, p) else 0) =
    ∑ m ∈ squarefreeProducts s y, μ m * f m := by
  classical
  have hsub : ∀ a ∈ s.powerset, ∀ p ∈ a, p.Prime :=
    fun a ha p hp => hs p (mem_powerset.mp ha hp)
  rw [← sum_filter]
  refine sum_bij (fun a _ => ∏ p ∈ a, p) ?_ ?_ ?_ ?_
  · intro a ha
    have ha' := mem_filter.mp ha
    have hpa := hsub a ha'.1
    have hsf := squarefree_product a hpa
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hsf.ne_zero, ha'.2⟩,
      hsf, by rw [Nat.primeFactors_prod hpa]; exact mem_powerset.mp ha'.1⟩
  · intro a ha c hc h
    have h' := congrArg Nat.primeFactors h
    rwa [Nat.primeFactors_prod (hsub a (mem_filter.mp ha).1),
      Nat.primeFactors_prod (hsub c (mem_filter.mp hc).1)] at h'
  · intro m hm
    have ⟨hm', hsf, hsub'⟩ := mem_filter.mp hm
    have he := Nat.prod_primeFactors_of_squarefree hsf
    exact ⟨m.primeFactors, mem_filter.mpr ⟨mem_powerset.mpr hsub',
      by rw [he]; exact (mem_Icc.mp hm').2⟩, he⟩
  · intro a ha
    simp only [moebius_product a (hsub a (mem_filter.mp ha).1)]

theorem ordinary_reindex (b : Bool) (x y : ℕ) :
    partialSieve b x y 0 = ∑ m ∈ squarefreeProducts (racePrimes y) y,
      μ m * (raceWeight b m * roughSum b (x / m) ∅) := by
  have h0 : racePrimes 0 = ∅ := by
    ext n
    simp only [mem_racePrimes, Nat.le_zero, notMem_empty, iff_false]
    rintro ⟨rfl, h⟩
    exact Nat.not_prime_zero h
  have h1 : abovePivots y 0 = racePrimes y := by
    ext n
    simp only [abovePivots, mem_filter, mem_racePrimes]
    exact ⟨And.left, fun h => ⟨h, h.2.pos⟩⟩
  simp only [partialSieve, h0, h1, cutStage]
  simp only [mul_assoc]
  exact sum_squarefreeProducts (racePrimes y) y (fun q hq => (mem_racePrimes.mp hq).2)
    (fun m => raceWeight b m * roughSum b (x / m) ∅)

theorem special_reindex (b : Bool) (x y p : ℕ) (hp : p.Prime) :
    specialAt b x y p = ∑ m ∈ squarefreeProducts (abovePivots y p) y,
      μ m * (if y < p*m then
        -(raceWeight b (p*m) * roughSum b (x/(p*m)) (racePrimes (p-1))) else 0) := by
  have hs : ∀ q ∈ abovePivots y p, q.Prime :=
    fun q hq => (mem_racePrimes.mp (mem_filter.mp hq).1).2
  rw [specialAt, if_pos hp, crossStage, ← sum_squarefreeProducts (abovePivots y p) y hs
    (fun m => if y < p*m then
      -(raceWeight b (p*m) * roughSum b (x/(p*m)) (racePrimes (p-1))) else 0)]
  apply sum_congr rfl
  intro a ha
  by_cases h1 : (∏ q ∈ a, q) ≤ y <;> by_cases h2 : y < p * (∏ q ∈ a, q) <;>
    simp [h1, h2, mul_assoc]

end OMA.S_oeis_a379643

namespace OMA.S_oeis_a379643

open Finset

def primePairs (x y : ℕ) : Finset (ℕ × ℕ) :=
  ((abovePivots x y).product (abovePivots x y)).filter fun (p,q) => p ≤ q ∧ p*q ≤ x

theorem mem_abovePivots (x y p : ℕ) :
    p ∈ abovePivots x y ↔ (p ≤ x ∧ p.Prime) ∧ y < p := by
  simp only [abovePivots, mem_filter, mem_racePrimes]

theorem mem_primePairs (x y p q : ℕ) :
    (p,q) ∈ primePairs x y ↔
      p ∈ abovePivots x y ∧ q ∈ abovePivots x y ∧ p ≤ q ∧ p*q ≤ x := by
  simp [primePairs, and_assoc]

theorem mul_inj_primePairs (x y : ℕ) :
    Set.InjOn (fun a : ℕ × ℕ => a.1*a.2) (primePairs x y : Set (ℕ × ℕ)) := by
  rintro ⟨a,b⟩ ha ⟨c,d⟩ hcd' (h : a*b = c*d)
  obtain ⟨ha, hb, hab, -⟩ := (mem_primePairs x y a b).mp ha
  obtain ⟨hc, hd, hcd, -⟩ := (mem_primePairs x y c d).mp hcd'
  have pa := (mem_abovePivots x y a |>.mp ha).1.2
  have pb := (mem_abovePivots x y b |>.mp hb).1.2
  have pc := (mem_abovePivots x y c |>.mp hc).1.2
  have pd := (mem_abovePivots x y d |>.mp hd).1.2
  have hdvd₁ : a ∣ c*d := h ▸ dvd_mul_right a b
  have hdvd₂ : c ∣ a*b := h.symm ▸ dvd_mul_right c d
  have he₁ : a = c ∨ a = d := by
    simpa only [Nat.prime_dvd_prime_iff_eq pa pc, Nat.prime_dvd_prime_iff_eq pa pd]
      using pa.dvd_mul.mp hdvd₁
  have he₂ : c = a ∨ c = b := by
    simpa only [Nat.prime_dvd_prime_iff_eq pc pa, Nat.prime_dvd_prime_iff_eq pc pb]
      using pc.dvd_mul.mp hdvd₂
  have hac : a = c := by
    rcases he₁ with he | he
    · exact he
    · rcases he₂ with he' | he' <;> omega
  subst c
  have hbd := Nat.eq_of_mul_eq_mul_left pa.pos h
  simp [hbd]

theorem rough_classify (x y : ℕ) (hx : 1 ≤ x) (hy : x < (y+1)^3) :
    roughSet (racePrimes y) x =
      {1} ∪ abovePivots x y ∪ (primePairs x y).image (fun a => a.1*a.2) := by
  classical
  ext n
  simp only [roughSet, mem_filter, mem_Icc, mem_union, mem_singleton, mem_image]
  constructor
  · rintro ⟨⟨hn, hnx⟩, hr⟩
    have hf : ∀ q ∈ n.primeFactorsList, q.Prime ∧ y < q := by
      intro q hq
      have hq' := Nat.prime_of_mem_primeFactorsList hq
      refine ⟨hq', ?_⟩
      by_contra hh
      exact hr q (mem_racePrimes.mpr ⟨by omega, hq'⟩) (Nat.dvd_of_mem_primeFactorsList hq)
    have hprod := Nat.prod_primeFactorsList (show n ≠ 0 by omega)
    have hs := (Nat.primeFactorsList_sorted n).pairwise
    match hl : n.primeFactorsList with
    | [] =>
      left; left; simpa [hl] using hprod.symm
    | [p] =>
      have hp := hf p (by simp [hl])
      have he : p = n := by simpa [hl] using hprod
      left; right
      exact mem_abovePivots x y n |>.mpr ⟨⟨hnx, he ▸ hp.1⟩, he ▸ hp.2⟩
    | [p,q] =>
      have hp := hf p (by simp [hl])
      have hq := hf q (by simp [hl])
      have he : p*q = n := by simpa [hl] using hprod
      have hpq : p ≤ q := by simpa [hl] using hs
      right
      refine ⟨(p,q), ?_, he⟩
      apply (mem_primePairs x y p q).2
      exact ⟨(mem_abovePivots x y p).2 ⟨⟨(Nat.le_of_dvd (by omega) (he ▸ dvd_mul_right p q)).trans hnx,
        hp.1⟩, hp.2⟩, (mem_abovePivots x y q).2 ⟨⟨(Nat.le_of_dvd (by omega)
        (he ▸ dvd_mul_left q p)).trans hnx, hq.1⟩, hq.2⟩, hpq, he ▸ hnx⟩
    | p::q::r::tl =>
      have hp := (hf p (by simp [hl])).2
      have hq := (hf q (by simp [hl])).2
      have hv := (hf r (by simp [hl])).2
      have he : p*q*r*tl.prod = n := by simpa [hl, Nat.mul_assoc] using hprod
      have ht : 1 ≤ tl.prod := by
        by_contra hh
        have hz : tl.prod = 0 := by omega
        simp [hz] at he
        omega
      have hm₁ := Nat.mul_le_mul (show y+1 ≤ p by omega) (show y+1 ≤ q by omega)
      have hm₂ := Nat.mul_le_mul hm₁ (show y+1 ≤ r by omega)
      have hm₃ := Nat.mul_le_mul hm₂ ht
      rw [Nat.mul_one, he] at hm₃
      have hm₄ : (y+1)^3 ≤ n := by simpa [pow_succ] using hm₃
      omega
  · rintro ((rfl | h) | ⟨⟨a,b⟩, hab, rfl⟩)
    · exact ⟨⟨le_rfl, hx⟩, fun p hp h => (mem_racePrimes.mp hp).2.ne_one (Nat.dvd_one.mp h)⟩
    · obtain ⟨⟨hn, hnp⟩, hny⟩ := (mem_abovePivots _ _ _).mp h
      refine ⟨⟨hnp.pos, hn⟩, fun q hq hd => ?_⟩
      have he := (Nat.prime_dvd_prime_iff_eq (mem_racePrimes.mp hq).2 hnp).mp hd
      have hle := (mem_racePrimes.mp hq).1
      omega
    · obtain ⟨ha, hb, _, hab⟩ := (mem_primePairs x y a b).mp hab
      obtain ⟨⟨_, ha⟩, hay⟩ := (mem_abovePivots x y a).mp ha
      obtain ⟨⟨_, hb⟩, hby⟩ := (mem_abovePivots x y b).mp hb
      refine ⟨⟨Nat.mul_pos ha.pos hb.pos, hab⟩, fun q hq hd => ?_⟩
      have ⟨hle, hqp⟩ := mem_racePrimes.mp hq
      rcases hqp.dvd_mul.mp hd with hd | hd
      · have he := (Nat.prime_dvd_prime_iff_eq hqp ha).mp hd
        omega
      · have he := (Nat.prime_dvd_prime_iff_eq hqp hb).mp hd
        omega

def weightedSemiprime (b : Bool) (x y : ℕ) : ℤ :=
  ∑ z ∈ primePairs x y, raceWeight b z.1 * raceWeight b z.2

theorem rough_count (b : Bool) (x y : ℕ) (hx : 1 ≤ x) (hxy : y ≤ x)
    (hy : x < (y+1)^3) :
    roughSum b x (racePrimes y) = 1 + raceSum b x - raceSum b y + weightedSemiprime b x y := by
  classical
  have hdis₁ : Disjoint ({1} : Finset ℕ) (abovePivots x y) := by
    rw [disjoint_singleton_left, mem_abovePivots]
    simp [Nat.not_prime_one]
  have hdis₂ : Disjoint (({1} : Finset ℕ) ∪ abovePivots x y)
      ((primePairs x y).image fun z => z.1*z.2) := by
    rw [disjoint_left]
    rintro n hn hm
    obtain ⟨⟨a,c⟩, hac, rfl⟩ := mem_image.mp hm
    obtain ⟨ha, hc, -, -⟩ := (mem_primePairs _ _ _ _).mp hac
    have ha' := ((mem_abovePivots _ _ _).mp ha).1.2
    have hc' := ((mem_abovePivots _ _ _).mp hc).1.2
    have hg : a < a*c := lt_mul_of_one_lt_right ha'.pos hc'.one_lt
    rcases mem_union.mp hn with hn | hn
    · have he : a*c = 1 := mem_singleton.mp hn
      exact (ne_of_gt (lt_trans ha'.one_lt hg)) he
    · have hpr := ((mem_abovePivots _ _ _).mp hn).1.2
      exact (Nat.ne_of_lt hg) ((Nat.prime_dvd_prime_iff_eq ha' hpr).mp (dvd_mul_right _ _))
  have hsub : racePrimes y ⊆ racePrimes x := by
    intro p hp
    exact mem_racePrimes.mpr ⟨(mem_racePrimes.mp hp).1.trans hxy, (mem_racePrimes.mp hp).2⟩
  have hsd : racePrimes x \ racePrimes y = abovePivots x y := by
    ext p
    simp only [mem_sdiff, mem_abovePivots, mem_racePrimes]
    grind
  have hdiff := sum_sdiff hsub (f := raceWeight b)
  rw [hsd] at hdiff
  rw [roughSum, rough_classify x y hx hy, sum_union hdis₂, sum_union hdis₁,
    sum_singleton, sum_image (mul_inj_primePairs x y)]
  simp only [raceWeight_mul b (_ : ℕ) (_ : ℕ)]
  change 1 + (∑ p ∈ abovePivots x y, raceWeight b p) + weightedSemiprime b x y = _
  unfold raceSum
  omega

end OMA.S_oeis_a379643

namespace OMA.S_oeis_a379643

open Finset ArithmeticFunction
open scoped Moebius

def periodicWeight (b : Bool) (x : ℕ) : ℤ :=
  match x % 8 with
  | 1 | 2 => 1
  | 3 | 4 => if b then 2 else 0
  | 5 | 6 => if b then 1 else -1
  | _ => 0

theorem periodicWeight_step (b : Bool) (x : ℕ) :
    periodicWeight b (x+1) = periodicWeight b x + raceWeight b (x+1) := by
  have hb := Nat.mod_lt x (by decide : 0 < 8)
  unfold periodicWeight raceWeight
  have hs : (x+1)%8 = (x%8+1)%8 := by omega
  rw [hs]
  interval_cases x % 8 <;> cases b <;> decide

theorem roughSum_empty (b : Bool) (x : ℕ) :
    roughSum b x ∅ = periodicWeight b x := by
  have ht : roughSet ∅ x = (range (x+1)).erase 0 := by
    ext n
    simp only [roughSet, mem_filter, mem_Icc, notMem_empty, false_implies, implies_true,
      and_true, mem_erase, mem_range]
    omega
  unfold roughSum
  rw [ht, sum_erase_eq_sub (mem_range.mpr (by omega))]
  have h0 : raceWeight b 0 = 0 := by simp [raceWeight]
  rw [h0, sub_zero]
  clear ht
  induction x with
  | zero => simp [periodicWeight, h0]
  | succ x ih =>
    rw [sum_range_succ, ih, periodicWeight_step]

def ordinaryWeight (b : Bool) (x y : ℕ) : ℤ :=
  ∑ m ∈ squarefreeProducts (racePrimes y) y, μ m * (raceWeight b m * periodicWeight b (x/m))

def specialWeight (b : Bool) (x y : ℕ) : ℤ :=
  ∑ i ∈ range y, specialAt b x y (i+1)

theorem weightedLMO (b : Bool) (x y : ℕ) (hy : 1 ≤ y) (hxy : y ≤ x)
    (hcube : x < (y+1)^3) :
    raceSum b x = ordinaryWeight b x y + specialWeight b x y - 1 +
      raceSum b y - weightedSemiprime b x y := by
  have h₁ := LMO_residual b x y hy
  have h₂ := rough_count b x y (hy.trans hxy) hxy hcube
  rw [ordinary_reindex] at h₁
  simp_rw [roughSum_empty] at h₁
  change roughSum b x (racePrimes y) = ordinaryWeight b x y + specialWeight b x y at h₁
  omega

end OMA.S_oeis_a379643

namespace OMA.S_oeis_a379643

open Finset ArithmeticFunction
open scoped Moebius

theorem ordinaryWeight_range (b : Bool) (x y : ℕ) :
    ordinaryWeight b x y =
      ∑ m ∈ range (y+1), μ m * (raceWeight b m * periodicWeight b (x/m)) := by
  classical
  have hh : squarefreeProducts (racePrimes y) y = (range (y+1)).filter Squarefree := by
    ext m
    simp only [squarefreeProducts, mem_filter, mem_Icc, mem_range, Nat.lt_succ_iff]
    refine ⟨fun h => ⟨h.1.2, h.2.1⟩, fun h => ⟨⟨Nat.pos_of_ne_zero h.2.ne_zero,h.1⟩, h.2, ?_⟩⟩
    intro p hp
    have hh := Nat.mem_primeFactors.mp hp
    exact mem_racePrimes.mpr ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero h.2.ne_zero) hh.2.1).trans h.1, hh.1⟩
  rw [ordinaryWeight, hh, sum_filter]
  exact sum_congr rfl fun m _ => by
    by_cases hsf : Squarefree m <;> simp [hsf]

def checkedInterval (f : ℕ → ℤ) (L : ℕ) : ℕ → ℤ
  | 0 => 0
  | n+1 => checkedInterval f L n + f (L+n)

theorem checkedInterval_spec (f : ℕ → ℤ) (L n : ℕ) :
    checkedInterval f L n = ∑ i ∈ range n, f (L+i) := by
  induction n with
  | zero => simp [checkedInterval]
  | succ n ih => simp only [checkedInterval, ih, sum_range_succ]

theorem checkedInterval_add (f : ℕ → ℤ) (L m n : ℕ) :
    checkedInterval f L (m+n) = checkedInterval f L m + checkedInterval f (L+m) n := by
  induction n with
  | zero => simp [checkedInterval]
  | succ n ih =>
    rw [Nat.add_succ, checkedInterval, ih, checkedInterval, Nat.add_assoc, add_assoc]

end OMA.S_oeis_a379643

namespace OMA.S_oeis_a379643

open Finset ArithmeticFunction
open scoped Moebius

def racePrimeInterval (L H : ℕ) : Finset ℕ :=
  (racePrimes H).filter (L ≤ ·)

theorem primeInterval_sum (b : Bool) (L H : ℕ) (hL : 0 < L) (hLH : L ≤ H+1) :
    (∑ n ∈ racePrimeInterval L H, raceWeight b n) = raceSum b H - raceSum b (L-1) := by
  have hsub : racePrimes (L-1) ⊆ racePrimes H := by
    intro p hp
    rw [mem_racePrimes] at hp ⊢
    exact ⟨by omega, hp.2⟩
  have hd : racePrimeInterval L H = racePrimes H \ racePrimes (L-1) := by
    ext p
    simp only [racePrimeInterval, mem_filter, mem_sdiff, mem_racePrimes]
    grind
  have h := sum_sdiff hsub (f := raceWeight b)
  rw [← hd] at h
  unfold raceSum
  omega

theorem semiprime_query (b : Bool) (x y : ℕ) :
    weightedSemiprime b x y =
      ∑ p ∈ abovePivots x.sqrt y,
        raceWeight b p * (raceSum b (x/p) - raceSum b (p-1)) := by
  classical
  unfold weightedSemiprime primePairs
  rw [sum_filter]
  change (∑ a ∈ abovePivots x y ×ˢ abovePivots x y,
      (if a.1 ≤ a.2 ∧ a.1*a.2 ≤ x then raceWeight b a.1 * raceWeight b a.2 else 0)) = _
  rw [sum_product]
  have hs (p : ℕ) (hps : ¬p ≤ x.sqrt) :
      (∑ q ∈ abovePivots x y, if p ≤ q ∧ p*q ≤ x then
        raceWeight b p * raceWeight b q else 0) = 0 := by
    apply sum_eq_zero
    intro q hq
    by_cases h : p ≤ q ∧ p*q ≤ x
    · have h' := (Nat.mul_le_mul_left p h.1).trans h.2
      exact (hps (Nat.le_sqrt.mpr h')).elim
    · simp [h]
  have hz : (∑ p ∈ abovePivots x y, ∑ q ∈ abovePivots x y,
      if p ≤ q ∧ p*q ≤ x then raceWeight b p * raceWeight b q else 0) =
      ∑ p ∈ (abovePivots x y).filter (fun p => p ≤ x.sqrt), ∑ q ∈ abovePivots x y,
        if p ≤ q ∧ p*q ≤ x then raceWeight b p * raceWeight b q else 0 := by
    rw [sum_filter]
    apply sum_congr rfl
    intro p hp
    by_cases h : p ≤ x.sqrt <;> simp [h, hs]
  rw [hz]
  have he : (abovePivots x y).filter (fun p => p ≤ x.sqrt) = abovePivots x.sqrt y := by
    ext p
    simp only [mem_filter, mem_abovePivots]
    have hx := Nat.sqrt_le_self x
    constructor
    · rintro ⟨⟨⟨_, hprime⟩, hpy⟩, hps⟩
      exact ⟨⟨hps, hprime⟩, hpy⟩
    · rintro ⟨⟨hps, hprime⟩, hpy⟩
      exact ⟨⟨⟨hps.trans hx, hprime⟩, hpy⟩, hps⟩
  rw [he]
  apply sum_congr rfl
  intro p hp
  have hp' := (mem_abovePivots _ _ _).mp hp
  have hpos := hp'.1.2.pos
  rw [← sum_filter]
  have hfilter : (abovePivots x y).filter (fun q => p ≤ q ∧ p*q ≤ x) =
      racePrimeInterval p (x/p) := by
    ext q
    simp only [mem_filter, mem_abovePivots, racePrimeInterval, mem_racePrimes]
    rw [Nat.mul_comm p q, ← Nat.le_div_iff_mul_le hpos]
    have hd := Nat.div_le_self x p
    constructor
    · rintro ⟨⟨⟨_, hq⟩,_⟩, hpq, hqx⟩
      exact ⟨⟨hqx, hq⟩, hpq⟩
    · rintro ⟨⟨hqx, hq⟩, hpq⟩
      exact ⟨⟨⟨hqx.trans hd, hq⟩, hp'.2.trans_le hpq⟩, hpq, hqx⟩
  rw [hfilter, ← mul_sum, primeInterval_sum b p (x/p) hpos]
  have hp₂ : p*p ≤ x := Nat.le_sqrt.mp hp'.1.1
  exact Nat.le_succ_of_le ((Nat.le_div_iff_mul_le hpos).mpr hp₂)

theorem large_squarefree_prime (y p m : ℕ) (hy : y < p*p)
    (hm : 1 ≤ m ∧ m ≤ y)
    (hf : ∀ q ∈ m.primeFactorsList, p < q) : m = 1 ∨ (m.Prime ∧ p < m) := by
  have hp := Nat.prod_primeFactorsList (show m ≠ 0 by omega)
  match hl : m.primeFactorsList with
  | [] => left; simpa [hl] using hp.symm
  | [q] =>
    have h : q = m := by simpa [hl] using hp
    have hq := Nat.prime_of_mem_primeFactorsList (show q ∈ m.primeFactorsList by simp [hl])
    exact Or.inr ⟨h ▸ hq, h ▸ hf q (by simp [hl])⟩
  | q::r::tl =>
    have hq := hf q (by simp [hl])
    have hr := hf r (by simp [hl])
    have ht : 0 < tl.prod := by
      by_contra! h
      have hz : tl.prod = 0 := Nat.le_zero.mp h
      simp [hl, hz] at hp
      omega
    have hqr : q*r ≤ m := by
      calc
        q*r ≤ q*r*tl.prod := Nat.le_mul_of_pos_right _ ht
        _ = m := by simpa [Nat.mul_assoc, hl] using hp
    have hh := (Nat.mul_le_mul (Nat.le_of_lt hq) (Nat.le_of_lt hr)).trans hqr
    omega

theorem largeSpecial_query (b : Bool) (x y p : ℕ) (hp : p.Prime) (hpy : p ≤ y)
    (hy : y < p*p) :
    specialAt b x y p = ∑ q ∈ abovePivots y p,
      raceWeight b (p*q) * roughSum b (x/(p*q)) (racePrimes (p-1)) := by
  classical
  have hprod : squarefreeProducts (abovePivots y p) y = insert 1 (abovePivots y p) := by
    ext m
    simp only [squarefreeProducts, mem_filter, mem_Icc, mem_insert, mem_abovePivots]
    constructor
    · intro hm
      have hf : ∀ q ∈ m.primeFactorsList, p < q := by
        intro q hq
        have hpq : q ∈ m.primeFactors := Nat.toFinset_factors _ ▸ List.mem_toFinset.mpr hq
        exact (mem_abovePivots _ _ _ |>.mp (hm.2.2 hpq)).2
      rcases large_squarefree_prime y p m hy hm.1 hf with h | ⟨hm', hpm⟩
      · exact Or.inl h
      · exact Or.inr ⟨⟨hm.1.2, hm'⟩, hpm⟩
    · rintro (rfl | ⟨⟨hm, hmp⟩, hpm⟩)
      · simp [show 1 ≤ y from hp.pos.trans_le hpy]
      · refine ⟨⟨hmp.pos,hm⟩, hmp.squarefree, ?_⟩
        simpa only [hmp.primeFactors, singleton_subset_iff, mem_abovePivots] using
          (show (m ≤ y ∧ m.Prime) ∧ p < m from ⟨⟨hm, hmp⟩, hpm⟩)
  rw [special_reindex b x y p hp, hprod, sum_insert (by simp [mem_abovePivots, Nat.not_prime_one])]
  simp only [Nat.mul_one, if_neg (Nat.not_lt_of_ge hpy), mul_zero, zero_add]
  refine sum_congr rfl fun m hm => ?_
  have hp' := (mem_abovePivots _ _ _).mp hm
  have ht := (Nat.mul_le_mul_left p (Nat.le_of_lt hp'.2))
  simp [moebius_apply_prime hp'.1.2, show y < p*m by omega]

end OMA.S_oeis_a379643

namespace OMA.S_oeis_a379643

open Finset

def roughComposite (b : Bool) (p t : ℕ) : ℤ :=
  ∑ n ∈ (roughSet (racePrimes (p-1)) t).filter (fun n => 1 < n ∧ ¬ n.Prime), raceWeight b n

theorem roughSplitPrime (b : Bool) (p t : ℕ) (hp : 0 < p) (ht : p-1 ≤ t)
    (ht₁ : 1 ≤ t) :
    roughSum b t (racePrimes (p-1)) =
      1 + (raceSum b t - raceSum b (p-1)) + roughComposite b p t := by
  classical
  let S := roughSet (racePrimes (p-1)) t
  have hdis : Disjoint ({1} : Finset ℕ) (racePrimeInterval p t) := by
    rw [disjoint_singleton_left]
    simp [racePrimeInterval, mem_racePrimes, Nat.not_prime_one]
  have hfilter : S.filter (fun n => ¬(1 < n ∧ ¬n.Prime)) =
      insert 1 (racePrimeInterval p t) := by
    ext n
    simp only [S, roughSet, mem_filter, mem_Icc, racePrimeInterval, mem_racePrimes, mem_insert]
    constructor
    · rintro ⟨⟨⟨hn, hn'⟩, hr⟩, h⟩
      by_cases he : n = 1
      · exact Or.inl he
      · have hpr : n.Prime := by
          by_contra hnp
          exact h ⟨by omega, hnp⟩
        refine Or.inr ⟨⟨hn', hpr⟩, ?_⟩
        by_contra! hlt
        exact hr n ⟨by omega, hpr⟩ (dvd_refl n)
    · rintro (rfl | ⟨⟨hn, hpr⟩, hnp⟩)
      · refine ⟨⟨⟨le_rfl, ht₁⟩, fun q hq hd => ?_⟩, by simp⟩
        exact hq.2.ne_one (Nat.dvd_one.mp hd)
      · refine ⟨⟨⟨hpr.pos, hn⟩, fun q hq hd => ?_⟩, by simp [hpr]⟩
        have he := (Nat.prime_dvd_prime_iff_eq hq.2 hpr).mp hd
        have hh := hq.1
        omega
  have hh := sum_filter_add_sum_filter_not (s := S)
    (fun n => ¬(1 < n ∧ ¬n.Prime)) (raceWeight b)
  rw [hfilter, sum_insert (disjoint_singleton_left.mp hdis)] at hh
  simp only [not_not] at hh
  rw [primeInterval_sum b p t hp (by omega)] at hh
  simpa only [show raceWeight b 1 = 1 by rfl, S, roughSum, roughComposite] using hh.symm

def smallSpecial (b : Bool) (x y s : ℕ) : ℤ :=
  ∑ i ∈ range s, specialAt b x y (i+1)

def largeBaseline (b : Bool) (y s : ℕ) : ℤ :=
  ∑ p ∈ abovePivots y s, raceWeight b p * (raceSum b y - raceSum b p)

def largeInterior (b : Bool) (y s : ℕ) : ℤ :=
  ∑ p ∈ abovePivots y s, raceWeight b p * (raceSum b y - raceSum b p) *
    (raceSum b y - raceSum b (p-1))

def largeTail (b : Bool) (x y s : ℕ) : ℤ :=
  ∑ p ∈ abovePivots y s, ∑ q ∈ abovePivots y p,
    raceWeight b (p*q) * (raceSum b (x/(p*q)) - raceSum b y)

def largeComp (b : Bool) (x y s : ℕ) : ℤ :=
  ∑ p ∈ abovePivots y s, ∑ q ∈ abovePivots y p,
    raceWeight b (p*q) * roughComposite b p (x/(p*q))

theorem sum_abovePivots (b : Bool) (p y : ℕ) (hpy : p ≤ y) :
    (∑ q ∈ abovePivots y p, raceWeight b q) = raceSum b y - raceSum b p := by
  have h : abovePivots y p = racePrimeInterval (p+1) y := by
    ext q
    simp [mem_abovePivots, racePrimeInterval, mem_racePrimes, Nat.succ_le_iff]
  rw [h, primeInterval_sum b (p+1) y (by omega) (by omega), Nat.add_sub_cancel]

theorem special_cut (b : Bool) (x y s : ℕ) (hys : s ≤ y)
    (hs : y < (s+1)^2) (hyx : y^3 ≤ x) (hy : 1 ≤ y) :
    specialWeight b x y = smallSpecial b x y s + largeBaseline b y s +
      largeInterior b y s + largeTail b x y s + largeComp b x y s := by
  classical
  have hfilter : (range y).filter (s ≤ ·) =
      ((abovePivots y s).image (fun p => p-1)) ∪
        ((range y).filter fun i => s ≤ i ∧ ¬(i+1).Prime) := by
    ext i
    simp only [mem_filter, mem_range, mem_union, mem_image, mem_abovePivots]
    constructor
    · rintro ⟨hi, his⟩
      by_cases hp : (i+1).Prime
      · exact Or.inl ⟨i+1, ⟨⟨by omega, hp⟩, by omega⟩, by omega⟩
      · exact Or.inr ⟨hi, his, hp⟩
    · rintro (⟨p, ⟨⟨hpy, hpp⟩, hps⟩, rfl⟩ | ⟨hi, his, hp⟩)
      · exact ⟨by omega, by omega⟩
      · exact ⟨hi, his⟩
  have hdis : Disjoint ((abovePivots y s).image fun p => p-1)
      ((range y).filter fun i => s ≤ i ∧ ¬(i+1).Prime) := by
    rw [disjoint_left]
    rintro i hi hj
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hi
    have hp' := (mem_abovePivots _ _ _).mp hp
    exact (mem_filter.mp hj).2.2 (by convert hp'.1.2 using 1; omega)
  have hsmall : (range y).filter (fun i => ¬ s ≤ i) = range s := by
    ext i
    simp only [mem_filter, mem_range, not_le]
    omega
  have hsplit := sum_filter_add_sum_filter_not (s := range y) (fun i => s ≤ i)
    (fun i => specialAt b x y (i+1))
  rw [hsmall, hfilter, sum_union hdis] at hsplit
  have hz : (∑ i ∈ (range y).filter (fun i => s ≤ i ∧ ¬(i+1).Prime),
      specialAt b x y (i+1)) = 0 := by
    apply sum_eq_zero
    intro i hi
    simp [specialAt, (mem_filter.mp hi).2.2]
  have hinj : Set.InjOn (fun p : ℕ => p-1) (abovePivots y s : Set ℕ) := by
    intro p hp q hq h
    have hp' := ((mem_abovePivots y s p).mp hp).1.2.pos
    have hq' := ((mem_abovePivots y s q).mp hq).1.2.pos
    change p-1 = q-1 at h
    omega
  rw [hz, add_zero, sum_image hinj] at hsplit
  have hreplace : (∑ p ∈ abovePivots y s, specialAt b x y (p-1+1)) =
      ∑ p ∈ abovePivots y s, specialAt b x y p := by
    exact sum_congr rfl fun p hp => by
      have hp' := ((mem_abovePivots y s p).mp hp).1.2.pos
      rw [show p-1+1=p by omega]
  rw [hreplace] at hsplit
  unfold specialWeight smallSpecial largeBaseline largeInterior largeTail largeComp
  rw [← hsplit]
  have hrow (p : ℕ) (hp : p ∈ abovePivots y s) :
      specialAt b x y p =
      raceWeight b p * (raceSum b y - raceSum b p) +
        raceWeight b p * (raceSum b y - raceSum b p) * (raceSum b y - raceSum b (p-1)) +
        (∑ q ∈ abovePivots y p, raceWeight b (p*q) * (raceSum b (x/(p*q)) - raceSum b y)) +
        (∑ q ∈ abovePivots y p, raceWeight b (p*q) * roughComposite b p (x/(p*q))) := by
    obtain ⟨⟨hpy, hpprime⟩, hsp⟩ := (mem_abovePivots _ _ _).mp hp
    have hsq := Nat.mul_le_mul (show s+1 ≤ p by omega) (show s+1 ≤ p by omega)
    have hsq' : y < p*p := by rw [pow_two] at hs; omega
    rw [largeSpecial_query b x y p hpprime hpy hsq', ← sum_abovePivots b p y hpy,
      mul_sum, sum_mul, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun q hq => ?_
    obtain ⟨⟨hqy, hqprime⟩, _⟩ := (mem_abovePivots _ _ _).mp hq
    have hd := Nat.mul_pos hpprime.pos hqprime.pos
    have hyq : y ≤ x/(p*q) := by
      apply (Nat.le_div_iff_mul_le hd).2
      have hmul := Nat.mul_le_mul_left y (Nat.mul_le_mul hpy hqy)
      exact hmul.trans (by simpa [pow_succ, Nat.mul_assoc] using hyx)
    rw [roughSplitPrime b p _ hpprime.pos (by omega) (by omega), raceWeight_mul b p q]
    ring
  have hd : (∑ p ∈ abovePivots y s, specialAt b x y p) =
      ∑ p ∈ abovePivots y s,
      (raceWeight b p * (raceSum b y - raceSum b p) +
        raceWeight b p * (raceSum b y - raceSum b p) * (raceSum b y - raceSum b (p-1)) +
        (∑ q ∈ abovePivots y p, raceWeight b (p*q) * (raceSum b (x/(p*q)) - raceSum b y)) +
        (∑ q ∈ abovePivots y p, raceWeight b (p*q) * roughComposite b p (x/(p*q)))) :=
    sum_congr rfl hrow
  have hadd (f g h i : ℕ → ℤ) :
      (∑ p ∈ abovePivots y s, (f p + g p + h p + i p)) =
        (∑ p ∈ abovePivots y s, f p) + (∑ p ∈ abovePivots y s, g p) +
          (∑ p ∈ abovePivots y s, h p) + (∑ p ∈ abovePivots y s, i p) := by
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib]
  have he := hd.trans (hadd
    (fun p => raceWeight b p * (raceSum b y - raceSum b p))
    (fun p => raceWeight b p * (raceSum b y - raceSum b p) * (raceSum b y - raceSum b (p-1)))
    (fun p => ∑ q ∈ abovePivots y p, raceWeight b (p*q) * (raceSum b (x/(p*q)) - raceSum b y))
    (fun p => ∑ q ∈ abovePivots y p, raceWeight b (p*q) * roughComposite b p (x/(p*q))))
  omega

end OMA.S_oeis_a379643

namespace OMA.S_oeis_a379643

open Finset

theorem triangularPairSum (S : Finset ℕ) (f : ℕ → ℤ) :
    2 * (∑ p ∈ S, ∑ q ∈ S, if p ≤ q then f p * f q else 0) =
      (∑ p ∈ S, f p)^2 + ∑ p ∈ S, f p^2 := by
  have hswap : (∑ p ∈ S, ∑ q ∈ S, if q ≤ p then f p * f q else 0) =
      ∑ p ∈ S, ∑ q ∈ S, if p ≤ q then f p * f q else 0 := by
    rw [sum_comm]
    simp only [Int.mul_comm]
  have hpoint (p q : ℕ) :
      (if p ≤ q then f p * f q else 0) + (if q ≤ p then f p * f q else 0) =
        f p*f q + if p = q then f p^2 else 0 := by
    rcases lt_trichotomy p q with hpq | he | hqp
    · simp [hpq.le, Nat.not_le_of_gt hpq, hpq.ne]
    · subst q
      simp [pow_two]
    · simp [hqp.le, Nat.not_le_of_gt hqp, hqp.ne.symm]
  have hsum : (∑ p ∈ S, ∑ q ∈ S,
      ((if p ≤ q then f p * f q else 0) + (if q ≤ p then f p * f q else 0))) =
      ∑ p ∈ S, ∑ q ∈ S, (f p*f q + if p = q then f p^2 else 0) := by
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => hpoint p q
  have hsum' := hsum
  simp only [sum_add_distrib] at hsum'
  rw [hswap] at hsum'
  have hdiag (p : ℕ) (hp : p ∈ S) :
      (∑ q ∈ S, if p=q then f p^2 else 0) = f p^2 := by
    rw [sum_eq_single p]
    · simp
    · intro q _ hq
      simp [Ne.symm hq]
    · exact fun h => (h hp).elim
  have hdiag' : (∑ p ∈ S, ∑ q ∈ S, if p=q then f p^2 else 0) =
      ∑ p ∈ S, f p^2 := sum_congr rfl hdiag
  rw [hdiag'] at hsum'
  simp only [← mul_sum, ← sum_mul, ← pow_two] at hsum'
  omega

def semiprimeTail (b : Bool) (x y : ℕ) : ℤ :=
  ∑ p ∈ abovePivots x.sqrt y, raceWeight b p * (raceSum b (x/p) - raceSum b x.sqrt)

theorem raceWeight_square (b : Bool) (p : ℕ) (h : p%2 = 1) : raceWeight b p^2 = 1 := by
  unfold raceWeight
  have hp := Nat.mod_lt p (by decide : 0 < 8)
  have ho : p%8%2 = 1 := by omega
  interval_cases p%8 <;> simp_all <;> cases b <;> decide

theorem semiprime_split (b : Bool) (x y : ℕ) (hy : 2 ≤ y) (hs : y ≤ x.sqrt) :
    2 * weightedSemiprime b x y =
      (raceSum b x.sqrt - raceSum b y)^2 + ((abovePivots x.sqrt y).card : ℤ) +
        2 * semiprimeTail b x y := by
  rw [semiprime_query]
  let S := abovePivots x.sqrt y
  have hlo (p : ℕ) (hp : p ∈ S) :
      (∑ q ∈ S, if p ≤ q then raceWeight b q else 0) = raceSum b x.sqrt - raceSum b (p-1) := by
    have h := (mem_abovePivots _ _ _).mp hp
    rw [← sum_filter]
    have he : S.filter (p ≤ ·) = racePrimeInterval p x.sqrt := by
      ext q
      simp only [S, mem_filter, mem_abovePivots, racePrimeInterval, mem_racePrimes]
      exact ⟨fun x => ⟨x.1.1,x.2⟩, fun x => ⟨⟨x.1,h.2.trans_le x.2⟩,x.2⟩⟩
    rw [he, primeInterval_sum b p _ h.1.2.pos (Nat.le_succ_of_le h.1.1)]
  have hrow (p : ℕ) (hp : p ∈ S) :
      raceWeight b p * (raceSum b (x/p) - raceSum b (p-1)) =
      (∑ q ∈ S, if p ≤ q then raceWeight b p * raceWeight b q else 0) +
      raceWeight b p * (raceSum b (x/p) - raceSum b x.sqrt) := by
    have hh :
        (∑ q ∈ S, if p ≤ q then raceWeight b p * raceWeight b q else 0) =
          raceWeight b p * (∑ q ∈ S, if p ≤ q then raceWeight b q else 0) := by
      rw [mul_sum]
      exact sum_congr rfl fun q _ => by split <;> simp
    rw [hh, hlo p hp]
    ring
  have hsum := sum_congr (rfl : S = S) hrow
  rw [sum_add_distrib] at hsum
  change 2 * (∑ p ∈ S, raceWeight b p * (raceSum b (x/p) - raceSum b (p-1))) = _
  rw [hsum, mul_add, triangularPairSum]
  have h1 : (∑ p ∈ S, raceWeight b p^2) = (S.card : ℤ) := by
    calc
      (∑ p ∈ S, raceWeight b p^2) = ∑ _ ∈ S, (1 : ℤ) := by
        apply sum_congr rfl
        intro p hp
        have hp' := (mem_abovePivots _ _ _).mp hp
        have hne : p ≠ 2 := by omega
        exact raceWeight_square b p (Nat.odd_iff.mp ((hp'.1.2.eq_two_or_odd').resolve_left hne))
      _ = _ := by simp
  rw [h1, sum_abovePivots b y _ hs]
  rfl

end OMA.S_oeis_a379643

namespace OMA.S_oeis_a379643

def modPower (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, e =>
    let b := modPower p a k (e / 2)
    (b * b * (if e % 2 = 0 then 1 else a)) % p

theorem cast_modPower (p a k e : ℕ) (h : e < 2 ^ k) :
    (modPower p a k e : ZMod p) = (a : ZMod p) ^ e := by
  induction k generalizing e with
  | zero =>
    have : e = 0 := by simpa using h
    subst e
    simp [modPower]
  | succ k ih =>
    have h' : e / 2 < 2 ^ k := by rw [pow_succ] at h; omega
    rw [modPower, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, ih _ h']
    split
    · next he =>
      calc
        (a : ZMod p) ^ (e / 2) * (a : ZMod p) ^ (e / 2) * (↑(1 : ℕ) : ZMod p)
            = (a : ZMod p) ^ (e / 2 * 2) := by rw [pow_mul, pow_two, Nat.cast_one, mul_one]
        _ = (a : ZMod p) ^ e := by congr 1; omega
    · next he =>
      calc
        (a : ZMod p) ^ (e / 2) * (a : ZMod p) ^ (e / 2) * (a : ZMod p)
            = (a : ZMod p) ^ (e / 2 * 2 + 1) := by rw [pow_succ, pow_mul, pow_two]
        _ = (a : ZMod p) ^ e := by congr 1; omega

theorem prime_of_modPower (p a k : ℕ) (hp : 1 < p) (hk : p - 1 < 2 ^ k)
    (ha : modPower p a k (p - 1) = 1)
    (hd : ∀ q : ℕ, q.Prime → q ∣ p - 1 → modPower p a k ((p - 1) / q) ≠ 1) :
    p.Prime := by
  letI : Fact (1 < p) := ⟨hp⟩
  apply lucas_primality p (a : ZMod p)
  · rw [← cast_modPower p a k _ hk, ha, Nat.cast_one]
  · intro q hq hqd
    have he : (p - 1) / q < 2 ^ k := (Nat.div_le_self ..).trans_lt hk
    rw [← cast_modPower p a k _ he]
    intro hc
    have hv := congrArg ZMod.val hc
    rw [ZMod.val_natCast, ZMod.val_one] at hv
    have hm : modPower p a k ((p - 1) / q) < p := by
      cases k with
      | zero => simpa [modPower] using hp
      | succ _ => exact Nat.mod_lt _ (by omega)
    rw [Nat.mod_eq_of_lt hm] at hv
    exact hd q hq hqd hv

theorem prime_1511 : Nat.Prime 1511 := by norm_num
set_option maxRecDepth 4096 in
theorem prime_584846893 : Nat.Prime 584846893 := by
  apply prime_of_modPower 584846893 2 30
  · decide
  · decide
  · decide +kernel
  · intro q hq hdiv
    change q ∣ 2 * (2 * (3 * (3 * (3 * (3 * (7 * 257869)))))) at hdiv
    simp only [hq.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h | h | h | h | h
    all_goals
      have he : q = 1 ∨ q = _ := (Nat.dvd_prime (by norm_num)).mp h
      rcases he with h1 | h2
      · exact (hq.ne_one h1).elim
      · subst q; decide +kernel

set_option maxRecDepth 4096 in
theorem witness_prime : Nat.Prime 5302221931939 := by
  apply prime_of_modPower 5302221931939 2 43
  · decide
  · decide
  · decide +kernel
  · intro q hq hdiv
    change q ∣ 2 * (3 * (1511 * 584846893)) at hdiv
    simp only [hq.dvd_mul] at hdiv
    rcases hdiv with h | h | h | h
    · have he := (Nat.dvd_prime Nat.prime_two).mp h
      rcases he with h1 | h2
      · exact (hq.ne_one h1).elim
      · subst q; decide +kernel
    · have he := (Nat.dvd_prime Nat.prime_three).mp h
      rcases he with h1 | h2
      · exact (hq.ne_one h1).elim
      · subst q; decide +kernel
    · have he := (Nat.dvd_prime prime_1511).mp h
      rcases he with h1 | h2
      · exact (hq.ne_one h1).elim
      · subst q; decide +kernel
    · have he := (Nat.dvd_prime prime_584846893).mp h
      rcases he with h1 | h2
      · exact (hq.ne_one h1).elim
      · subst q; decide +kernel

end OMA.S_oeis_a379643

namespace OMA.S_oeis_a379643

def ones (n : ℕ) : ℕ := Nat.sub (Nat.shiftLeft 1 n) 1

theorem ones_eq (n : ℕ) : ones n = 2^n - 1 := by simp [ones, Nat.shiftLeft_eq]

def geom (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 2^q * geom q n + 1

def progression (q n : ℕ) : ℕ := Nat.div (ones (q*n)) (ones q)

theorem geom_mul (q n : ℕ) :
    geom q n * (2^q-1) + 1 = 2^(q*n) := by
  have ht := Nat.two_pow_pos q
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    rw [geom, Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.add_assoc,
      Nat.sub_add_cancel (show 1 ≤ 2^q from ht), ← Nat.mul_succ]
    change 2^q * (geom q n * (2^q-1) + 1) = 2^(q*(n+1))
    rw [ih, Nat.mul_succ, pow_add, Nat.mul_comm]

theorem geom_eq_progression (q n : ℕ) (hq : 0 < q) :
    geom q n = progression q n := by
  simp only [progression, ones_eq]
  apply Nat.eq_div_of_mul_eq_left
  · have ht : 1 < 2^q := one_lt_pow₀ (by decide) (by omega)
    omega
  · exact Nat.eq_sub_of_add_eq (geom_mul q n)

theorem testBit_progression (q n i : ℕ) (hq : 0 < q) :
    (progression q n).testBit i = decide (q ∣ i ∧ i < q*n) := by
  rw [← geom_eq_progression q n hq]
  induction n generalizing i with
  | zero => simp [geom]
  | succ n ih =>
    have ht : 1 < 2^q := one_lt_pow₀ (by decide) (by omega)
    rw [geom, Nat.testBit_two_pow_mul_add _ ht]
    by_cases hi : i < q
    · rw [if_pos hi]
      have hbit : (1 : ℕ).testBit i = decide (0 = i) := by
        simpa using (Nat.testBit_two_pow (n := 0) (m := i))
      rw [hbit]
      have hd : q ∣ i ↔ i = 0 := by
        refine ⟨fun h => ?_, fun h => h ▸ dvd_zero _⟩
        by_contra hn
        exact (not_le_of_gt hi) (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h)
      simp [hd, Nat.mul_succ, show i < q*n+q by omega, eq_comm]
    · have hle : q ≤ i := by omega
      have hd : q ∣ i - q ↔ q ∣ i := by
        constructor
        · intro h
          simpa [Nat.sub_add_cancel hle] using dvd_add h (dvd_refl q)
        · exact fun h => Nat.dvd_sub h (dvd_refl q)
      rw [if_neg hi, ih, Nat.mul_succ]
      simp [hd, show i - q < q*n ↔ i < q*n+q by omega]

def oddIndex (i : ℕ) : ℕ := 2*i+1

def phase (L q : ℕ) : ℕ := Nat.mod (Nat.sub (Nat.add q (Nat.div q 2)) (Nat.mod L q)) q

theorem dvd_oddIndex (q j : ℕ) (hq : q % 2 = 1) :
    q ∣ oddIndex j ↔ j % q = q/2 := by
  have hq₀ : 0 < q := by omega
  have hmod := Nat.mod_lt j hq₀
  have hform : oddIndex j = q * (2*(j/q)) + (2*(j%q)+1) := by
    unfold oddIndex
    nth_rw 1 [← Nat.mod_add_div j q]
    ring
  rw [hform, ← Nat.dvd_add_iff_right (dvd_mul_right q (2*(j/q)))]
  constructor
  · rintro ⟨k, hk⟩
    have hkpos : 0 < k := by
      by_contra hh
      have : k = 0 := by omega
      simp [this] at hk
    have hklt : k < 2 := by
      by_contra hh
      have h := Nat.mul_le_mul_left q (show 2 ≤ k by omega)
      omega
    have hk1 : k = 1 := by omega
    rw [hk1, Nat.mul_one] at hk
    omega
  · intro h
    rw [h, show 2*(q/2)+1=q by omega]

theorem phase_spec (L q i : ℕ) (hq : q % 2 = 1) :
    q ∣ oddIndex (L+i) ↔ i % q = phase L q := by
  rw [dvd_oddIndex q _ hq]
  have hp : 0 < q := by omega
  have h₁ := Nat.mod_lt L hp
  have h₂ : q/2 < q := by omega
  have h₃ := Nat.mod_lt i hp
  have h₄ := Nat.mod_lt (q+q/2-L%q) hp
  have he : (q + q/2 - L%q) + L%q = q + q/2 := by omega
  have hc : (L + phase L q) % q = q/2 := by
    have hA : L + phase L q ≡ L%q + (q+q/2-L%q) [MOD q] :=
      (Nat.mod_modEq L q).symm.add (Nat.mod_modEq _ _)
    rw [Nat.add_comm (L%q), he] at hA
    have hB : q + q/2 ≡ q/2 [MOD q] := by
      simpa using (Nat.ModEq.modulus_mul_add (m := q) (a := 1) (b := q/2))
    have hC := hA.trans hB
    change (L + phase L q) % q = (q/2) % q at hC
    simpa only [Nat.mod_eq_of_lt h₂] using hC
  change (L+i) % q = q/2 ↔ i % q = phase L q
  rw [← hc]
  constructor
  · intro h
    have hm := Nat.ModEq.add_left_cancel' L h
    unfold Nat.ModEq at hm
    exact hm.trans (Nat.mod_mod _ _)
  · intro h
    exact Nat.ModEq.add_left L (h.trans (Nat.mod_mod _ _).symm)

def strikeMask (L w q : ℕ) : ℕ :=
  Nat.shiftLeft (progression q (Nat.add (Nat.div w q) 1)) (phase L q)

theorem testBit_strikeMask (L w q i : ℕ) (hi : i < w) (hq : q % 2 = 1) :
    (strikeMask L w q).testBit i = decide (q ∣ oddIndex (L+i)) := by
  have hp : 0 < q := by omega
  have hphase : phase L q < q := Nat.mod_lt _ hp
  have hr := Nat.mod_lt w hp
  have hm := Nat.mod_add_div w q
  change (progression q (w/q+1) <<< phase L q).testBit i = _
  rw [Nat.testBit_shiftLeft, testBit_progression _ _ _ hp]
  simp only [phase_spec L q i hq]
  by_cases hle : phase L q ≤ i
  · have hbig : i - phase L q < q * (w / q + 1) := by rw [Nat.mul_succ]; omega
    have he : q ∣ i-phase L q ↔ i % q = phase L q := by
      rw [Nat.dvd_iff_mod_eq_zero]
      have hass : i - phase L q + phase L q = i := Nat.sub_add_cancel hle
      constructor
      · intro hd
        rw [← hass, Nat.add_mod, hd, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hphase]
      · intro hd
        have hx : phase L q ≡ i [MOD q] := (Nat.mod_eq_of_lt hphase).trans hd.symm
        have hy : phase L q + (i - phase L q) ≡ phase L q + 0 [MOD q] := by
          rw [Nat.add_comm (phase L q), hass, Nat.add_zero]
          exact hx.symm
        simpa [Nat.ModEq] using Nat.ModEq.add_left_cancel' _ hy
    simp [hle, hbig, he]
  · have hil : i < phase L q := by omega
    simp [hle, Nat.mod_eq_of_lt (hil.trans hphase), ne_of_lt hil]

def exceptionBit (L q : ℕ) : ℕ :=
  if L ≤ q/2 then Nat.shiftLeft 1 (q/2-L) else 0

def sieveStep (L w a q : ℕ) : ℕ :=
  Nat.land a (Nat.xor a (Nat.xor (strikeMask L w q) (exceptionBit L q)))

theorem testBit_exceptionBit (L q i : ℕ) (hq : q % 2 = 1) :
    (exceptionBit L q).testBit i = decide (oddIndex (L+i) = q) := by
  unfold exceptionBit
  split
  · change (1 <<< (q/2-L)).testBit i = _
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
    unfold oddIndex
    have he : q/2 - L = i ↔ 2*(L+i)+1 = q := by omega
    simp [he]
  · unfold oddIndex
    have h : 2*(L+i)+1 ≠ q := by omega
    simp [h]

theorem testBit_sieveStep (L w a q i : ℕ) (hi : i < w) (hq : q % 2 = 1) :
    (sieveStep L w a q).testBit i =
      (a.testBit i && decide (¬q ∣ oddIndex (L+i) ∨ oddIndex (L+i) = q)) := by
  change (a &&& (a ^^^ (strikeMask L w q ^^^ exceptionBit L q))).testBit i = _
  rw [Nat.testBit_land, Nat.testBit_xor, Nat.testBit_xor,
    testBit_strikeMask _ _ _ _ hi hq, testBit_exceptionBit _ _ _ hq]
  by_cases h : q ∣ oddIndex (L+i) <;> by_cases he : oddIndex (L+i) = q
  · cases hb : a.testBit i <;> simp [h, he, hb]
  · cases hb : a.testBit i <;> simp [h, he, hb]
  · exact False.elim (h (he ▸ dvd_refl q))
  · cases hb : a.testBit i <;> simp [h, he, hb]

def startMask (L w : ℕ) : ℕ := if L = 0 then Nat.land (ones w) (Nat.shiftLeft (ones w) 1) else ones w

theorem testBit_startMask (L w i : ℕ) (hi : i < w) :
    (startMask L w).testBit i = decide (1 < oddIndex (L+i)) := by
  unfold startMask oddIndex
  by_cases hL : L = 0
  · rw [if_pos hL, hL]
    change (ones w &&& (ones w <<< 1)).testBit i = _
    have hs : i-1 < w := by omega
    simp [Nat.testBit_land, ones_eq, hi, hs, show 1 ≤ i ↔ 1 < 2*i+1 by omega]
  · simp [hL, ones_eq, hi, show 1 < 2*(L+i)+1 by omega]

def primeMask (L w : ℕ) (ps : List ℕ) : ℕ :=
  ps.foldl (sieveStep L w) (startMask L w)

theorem testBit_foldl_sieveStep (L w i a : ℕ) (ps : List ℕ)
    (hi : i < w) (hp : ∀ q ∈ ps, q % 2 = 1) :
    (ps.foldl (sieveStep L w) a).testBit i = true ↔
      a.testBit i = true ∧ ∀ q ∈ ps, ¬q ∣ oddIndex (L+i) ∨ oddIndex (L+i) = q := by
  induction ps generalizing a with
  | nil => simp
  | cons p ps ih =>
    rw [List.foldl_cons, ih _ (fun q h => hp q (List.mem_cons_of_mem _ h)),
      testBit_sieveStep _ _ _ _ _ hi (hp p (by simp))]
    simp [and_assoc]

theorem testBit_primeMask (L w i R : ℕ) (ps : List ℕ)
    (hi : i < w) (hb : oddIndex (L+i) < (R+1)^2)
    (hp : ∀ q ∈ ps, q.Prime ∧ q % 2 = 1)
    (hcov : ∀ q, q.Prime → q % 2 = 1 → q ≤ R → q ∈ ps) :
    (primeMask L w ps).testBit i = true ↔ (oddIndex (L+i)).Prime := by
  rw [primeMask, testBit_foldl_sieveStep _ _ _ _ _ hi (fun q h => (hp q h).2),
    testBit_startMask _ _ _ hi]
  simp only [decide_eq_true_eq]
  set n := oddIndex (L+i)
  constructor
  · rintro ⟨hn, hh⟩
    by_contra hnp
    have hp₁ : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hd := Nat.minFac_dvd n
    have ho : n.minFac % 2 = 1 := by
      rcases hp₁.eq_two_or_odd' with he | he
      · rw [he, Nat.dvd_iff_mod_eq_zero] at hd
        unfold n oddIndex at hd
        omega
      · exact Nat.odd_iff.mp he
    have hs := Nat.minFac_sq_le_self (show 0 < n by omega) hnp
    have hR : n.minFac ≤ R := by
      by_contra hh'
      have hm := Nat.pow_le_pow_left (show R+1 ≤ n.minFac by omega) 2
      omega
    rcases hh n.minFac (hcov _ hp₁ ho hR) with h | h
    · exact h hd
    · exact hnp (h ▸ hp₁)
  · intro hn
    refine ⟨hn.one_lt, fun q hq => ?_⟩
    by_cases hd : q ∣ n
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq (hp q hq).1 hn).mp hd).symm
    · exact Or.inl hd

end OMA.S_oeis_a379643

namespace OMA.S_oeis_a379643

set_option maxRecDepth 32768 in
def verySmallPrimes : List ℕ := [
  3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59,
  61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131]

set_option maxRecDepth 32768 in
def basePrimes0 : List ℕ := [
  3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59,
  61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137,
  139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227,
  229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313,
  317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419,
  421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509,
  521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617,
  619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727]

set_option maxRecDepth 32768 in
def basePrimes128 : List ℕ := [
  733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829,
  839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947,
  953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051,
  1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171,
  1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289,
  1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427,
  1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523,
  1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621]

set_option maxRecDepth 32768 in
def basePrimes256 : List ℕ := [
  1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753,
  1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879,
  1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011,
  2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131,
  2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269,
  2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381,
  2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521,
  2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659]

set_option maxRecDepth 32768 in
def basePrimes384 : List ℕ := [
  2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749,
  2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879,
  2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019,
  3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169,
  3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307,
  3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433,
  3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547,
  3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673]

set_option maxRecDepth 32768 in
def basePrimes512 : List ℕ := [
  3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803,
  3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929,
  3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073,
  4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217,
  4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339,
  4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483,
  4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637,
  4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759]

set_option maxRecDepth 32768 in
def basePrimes640 : List ℕ := [
  4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919,
  4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021,
  5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171,
  5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5323,
  5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449,
  5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581,
  5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717,
  5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851]

set_option maxRecDepth 32768 in
def basePrimes768 : List ℕ := [
  5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987, 6007, 6011,
  6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143,
  6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277,
  6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389,
  6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6529, 6547, 6551, 6553, 6563, 6569,
  6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703,
  6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841,
  6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977]

set_option maxRecDepth 32768 in
def basePrimes896 : List ℕ := [
  6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121, 7127,
  7129, 7151, 7159, 7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283,
  7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459,
  7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561, 7573,
  7577, 7583, 7589, 7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7691, 7699,
  7703, 7717, 7723, 7727, 7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829, 7841, 7853, 7867,
  7873, 7877, 7879, 7883, 7901, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011,
  8017, 8039, 8053, 8059, 8069, 8081, 8087, 8089, 8093, 8101, 8111, 8117, 8123, 8147, 8161, 8167]

set_option maxRecDepth 32768 in
def basePrimes1024 : List ℕ := [
  8171, 8179, 8191, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8291, 8293,
  8297, 8311, 8317, 8329, 8353, 8363, 8369, 8377, 8387, 8389, 8419, 8423, 8429, 8431, 8443, 8447,
  8461, 8467, 8501, 8513, 8521, 8527, 8537, 8539, 8543, 8563, 8573, 8581, 8597, 8599, 8609, 8623,
  8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731, 8737,
  8741, 8747, 8753, 8761, 8779, 8783, 8803, 8807, 8819, 8821, 8831, 8837, 8839, 8849, 8861, 8863,
  8867, 8887, 8893, 8923, 8929, 8933, 8941, 8951, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9013,
  9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9133, 9137, 9151, 9157, 9161, 9173,
  9181, 9187, 9199, 9203, 9209, 9221, 9227, 9239, 9241, 9257, 9277, 9281, 9283, 9293, 9311, 9319]

set_option maxRecDepth 32768 in
def basePrimes1152 : List ℕ := [
  9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397, 9403, 9413, 9419, 9421, 9431, 9433, 9437,
  9439, 9461, 9463, 9467, 9473, 9479, 9491, 9497, 9511, 9521, 9533, 9539, 9547, 9551, 9587, 9601,
  9613, 9619, 9623, 9629, 9631, 9643, 9649, 9661, 9677, 9679, 9689, 9697, 9719, 9721, 9733, 9739,
  9743, 9749, 9767, 9769, 9781, 9787, 9791, 9803, 9811, 9817, 9829, 9833, 9839, 9851, 9857, 9859,
  9871, 9883, 9887, 9901, 9907, 9923, 9929, 9931, 9941, 9949, 9967, 9973, 10007, 10009, 10037, 10039,
  10061, 10067, 10069, 10079, 10091, 10093, 10099, 10103, 10111, 10133, 10139, 10141, 10151, 10159, 10163, 10169,
  10177, 10181, 10193, 10211, 10223, 10243, 10247, 10253, 10259, 10267, 10271, 10273, 10289, 10301, 10303, 10313,
  10321, 10331, 10333, 10337, 10343, 10357, 10369, 10391, 10399, 10427, 10429, 10433, 10453, 10457, 10459, 10463]

set_option maxRecDepth 32768 in
def basePrimes1280 : List ℕ := [
  10477, 10487, 10499, 10501, 10513, 10529, 10531, 10559, 10567, 10589, 10597, 10601, 10607, 10613, 10627, 10631,
  10639, 10651, 10657, 10663, 10667, 10687, 10691, 10709, 10711, 10723, 10729, 10733, 10739, 10753, 10771, 10781,
  10789, 10799, 10831, 10837, 10847, 10853, 10859, 10861, 10867, 10883, 10889, 10891, 10903, 10909, 10937, 10939,
  10949, 10957, 10973, 10979, 10987, 10993, 11003, 11027, 11047, 11057, 11059, 11069, 11071, 11083, 11087, 11093,
  11113, 11117, 11119, 11131, 11149, 11159, 11161, 11171, 11173, 11177, 11197, 11213, 11239, 11243, 11251, 11257,
  11261, 11273, 11279, 11287, 11299, 11311, 11317, 11321, 11329, 11351, 11353, 11369, 11383, 11393, 11399, 11411,
  11423, 11437, 11443, 11447, 11467, 11471, 11483, 11489, 11491, 11497, 11503, 11519, 11527, 11549, 11551, 11579,
  11587, 11593, 11597, 11617, 11621, 11633, 11657, 11677, 11681, 11689, 11699, 11701, 11717, 11719, 11731, 11743]

set_option maxRecDepth 32768 in
def basePrimes1408 : List ℕ := [
  11777, 11779, 11783, 11789, 11801, 11807, 11813, 11821, 11827, 11831, 11833, 11839, 11863, 11867, 11887, 11897,
  11903, 11909, 11923, 11927, 11933, 11939, 11941, 11953, 11959, 11969, 11971, 11981, 11987, 12007, 12011, 12037,
  12041, 12043, 12049, 12071, 12073, 12097, 12101, 12107, 12109, 12113, 12119, 12143, 12149, 12157, 12161, 12163,
  12197, 12203, 12211, 12227, 12239, 12241, 12251, 12253, 12263, 12269, 12277, 12281, 12289, 12301, 12323, 12329,
  12343, 12347, 12373, 12377, 12379, 12391, 12401, 12409, 12413, 12421, 12433, 12437, 12451, 12457, 12473, 12479,
  12487, 12491, 12497, 12503, 12511, 12517, 12527, 12539, 12541, 12547, 12553, 12569, 12577, 12583, 12589, 12601,
  12611, 12613, 12619, 12637, 12641, 12647, 12653, 12659, 12671, 12689, 12697, 12703, 12713, 12721, 12739, 12743,
  12757, 12763, 12781, 12791, 12799, 12809, 12821, 12823, 12829, 12841, 12853, 12889, 12893, 12899, 12907, 12911]

set_option maxRecDepth 32768 in
def basePrimes1536 : List ℕ := [
  12917, 12919, 12923, 12941, 12953, 12959, 12967, 12973, 12979, 12983, 13001, 13003, 13007, 13009, 13033, 13037,
  13043, 13049, 13063, 13093, 13099, 13103, 13109, 13121, 13127, 13147, 13151, 13159, 13163, 13171, 13177, 13183,
  13187, 13217, 13219, 13229, 13241, 13249, 13259, 13267, 13291, 13297, 13309, 13313, 13327, 13331, 13337, 13339,
  13367, 13381, 13397, 13399, 13411, 13417, 13421, 13441, 13451, 13457, 13463, 13469, 13477, 13487, 13499, 13513,
  13523, 13537, 13553, 13567, 13577, 13591, 13597, 13613, 13619, 13627, 13633, 13649, 13669, 13679, 13681, 13687,
  13691, 13693, 13697, 13709, 13711, 13721, 13723, 13729, 13751, 13757, 13759, 13763, 13781, 13789, 13799, 13807,
  13829, 13831, 13841, 13859, 13873, 13877, 13879, 13883, 13901, 13903, 13907, 13913, 13921, 13931, 13933, 13963,
  13967, 13997, 13999, 14009, 14011, 14029, 14033, 14051, 14057, 14071, 14081, 14083, 14087, 14107, 14143, 14149]

set_option maxRecDepth 32768 in
def basePrimes1664 : List ℕ := [
  14153, 14159, 14173, 14177, 14197, 14207, 14221, 14243, 14249, 14251, 14281, 14293, 14303, 14321, 14323, 14327,
  14341, 14347, 14369, 14387, 14389, 14401, 14407, 14411, 14419, 14423, 14431, 14437, 14447, 14449, 14461, 14479,
  14489, 14503, 14519, 14533, 14537, 14543, 14549, 14551, 14557, 14561, 14563, 14591, 14593, 14621, 14627, 14629,
  14633, 14639, 14653, 14657, 14669, 14683, 14699, 14713, 14717, 14723, 14731, 14737, 14741, 14747, 14753, 14759,
  14767, 14771, 14779, 14783, 14797, 14813, 14821, 14827, 14831, 14843, 14851, 14867, 14869, 14879, 14887, 14891,
  14897, 14923, 14929, 14939, 14947, 14951, 14957, 14969, 14983, 15013, 15017, 15031, 15053, 15061, 15073, 15077,
  15083, 15091, 15101, 15107, 15121, 15131, 15137, 15139, 15149, 15161, 15173, 15187, 15193, 15199, 15217, 15227,
  15233, 15241, 15259, 15263, 15269, 15271, 15277, 15287, 15289, 15299, 15307, 15313, 15319, 15329, 15331, 15349]

set_option maxRecDepth 32768 in
def basePrimes1792 : List ℕ := [
  15359, 15361, 15373, 15377, 15383, 15391, 15401, 15413, 15427, 15439, 15443, 15451, 15461, 15467, 15473, 15493,
  15497, 15511, 15527, 15541, 15551, 15559, 15569, 15581, 15583, 15601, 15607, 15619, 15629, 15641, 15643, 15647,
  15649, 15661, 15667, 15671, 15679, 15683, 15727, 15731, 15733, 15737, 15739, 15749, 15761, 15767, 15773, 15787,
  15791, 15797, 15803, 15809, 15817, 15823, 15859, 15877, 15881, 15887, 15889, 15901, 15907, 15913, 15919, 15923,
  15937, 15959, 15971, 15973, 15991, 16001, 16007, 16033, 16057, 16061, 16063, 16067, 16069, 16073, 16087, 16091,
  16097, 16103, 16111, 16127, 16139, 16141, 16183, 16187, 16189, 16193, 16217, 16223, 16229, 16231, 16249, 16253,
  16267, 16273, 16301, 16319, 16333, 16339, 16349, 16361, 16363, 16369, 16381, 16411, 16417, 16421, 16427, 16433,
  16447, 16451, 16453, 16477, 16481, 16487, 16493, 16519, 16529, 16547, 16553, 16561, 16567, 16573, 16603, 16607]

set_option maxRecDepth 32768 in
def basePrimes1920 : List ℕ := [
  16619, 16631, 16633, 16649, 16651, 16657, 16661, 16673, 16691, 16693, 16699, 16703, 16729, 16741, 16747, 16759,
  16763, 16787, 16811, 16823, 16829, 16831, 16843, 16871, 16879, 16883, 16889, 16901, 16903, 16921, 16927, 16931,
  16937, 16943, 16963, 16979, 16981, 16987, 16993, 17011, 17021, 17027, 17029, 17033, 17041, 17047, 17053, 17077,
  17093, 17099, 17107, 17117, 17123, 17137, 17159, 17167, 17183, 17189, 17191, 17203, 17207, 17209, 17231, 17239,
  17257, 17291, 17293, 17299, 17317, 17321, 17327, 17333, 17341, 17351, 17359, 17377, 17383, 17387, 17389, 17393,
  17401, 17417, 17419, 17431]

def basePrimes : List ℕ := basePrimes0 ++ basePrimes128 ++ basePrimes256 ++ basePrimes384 ++ basePrimes512 ++ basePrimes640 ++ basePrimes768 ++ basePrimes896 ++ basePrimes1024 ++ basePrimes1152 ++ basePrimes1280 ++ basePrimes1408 ++ basePrimes1536 ++ basePrimes1664 ++ basePrimes1792 ++ basePrimes1920

end OMA.S_oeis_a379643

namespace OMA.S_oeis_a379643

def natListMask (ps : List ℕ) : ℕ :=
  ps.foldl (fun a p => Nat.lor a (Nat.shiftLeft 1 (p/2))) 0

theorem natListMask_spec (ps : List ℕ) (i : ℕ) :
    (natListMask ps).testBit i = true ↔ ∃ p ∈ ps, p/2 = i := by
  have h (ps : List ℕ) (a : ℕ) :
      (ps.foldl (fun a p => Nat.lor a (Nat.shiftLeft 1 (p/2))) a).testBit i = true ↔
        a.testBit i = true ∨ ∃ p ∈ ps, p/2 = i := by
    induction ps generalizing a with
    | nil => simp
    | cons p ps ih =>
      rw [List.foldl_cons, ih]
      change ((a ||| (1 <<< (p/2))).testBit i = true ∨ ∃ q ∈ ps, q/2 = i) ↔ _
      simp [Nat.testBit_lor, Nat.shiftLeft_eq, Nat.testBit_two_pow, or_assoc, List.mem_cons]
  simpa [natListMask] using h ps 0

set_option maxRecDepth 8192 in
theorem verySmallPrimes_valid : ∀ p ∈ verySmallPrimes, p.Prime ∧ p % 2 = 1 := by
  decide +kernel

def smallOdd (i : Fin 67) : ℕ := 2*i.val+1

set_option maxRecDepth 8192 in
theorem verySmallPrimes_cover_fin :
    ∀ i : Fin 67, (smallOdd i).Prime → smallOdd i ≤ 132 → smallOdd i ∈ verySmallPrimes := by
  decide +kernel

theorem verySmallPrimes_cover (p : ℕ) (hp : p.Prime) (ho : p % 2 = 1) (hle : p ≤ 132) :
    p ∈ verySmallPrimes := by
  have he : smallOdd ⟨p/2, by omega⟩ = p := by simp [smallOdd]; omega
  exact he ▸ verySmallPrimes_cover_fin ⟨p/2, by omega⟩ (he.symm ▸ hp) (he.symm ▸ hle)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem basePrimes_odd_bound : ∀ p ∈ basePrimes, p % 2 = 1 ∧ p ≤ 17437 := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem basePrimes_mask : natListMask basePrimes = primeMask 0 8719 verySmallPrimes := by
  decide +kernel

theorem basePrimes_spec (p : ℕ) :
    p ∈ basePrimes ↔ p.Prime ∧ p % 2 = 1 ∧ p ≤ 17437 := by
  have ha (j : ℕ) (hj : j < 8719) :
      (natListMask basePrimes).testBit j = true ↔ (oddIndex j).Prime := by
    rw [basePrimes_mask]
    simpa only [Nat.zero_add] using testBit_primeMask 0 8719 j 132 verySmallPrimes hj
      (by unfold oddIndex; omega) verySmallPrimes_valid verySmallPrimes_cover
  constructor
  · intro hp
    obtain ⟨ho, hle⟩ := basePrimes_odd_bound p hp
    have he : oddIndex (p/2) = p := by unfold oddIndex; omega
    exact ⟨he ▸ (ha (p/2) (by omega)).mp ((natListMask_spec basePrimes (p/2)).mpr ⟨p,hp,rfl⟩),
      ho,hle⟩
  · rintro ⟨hp, ho, hle⟩
    have he : oddIndex (p/2) = p := by unfold oddIndex; omega
    obtain ⟨q,hq,hq'⟩ := (natListMask_spec basePrimes (p/2)).mp
      ((ha (p/2) (by omega)).mpr (he.symm ▸ hp))
    have ho' := (basePrimes_odd_bound q hq).1
    have hqp : q = p := by omega
    exact hqp ▸ hq

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem basePrimes_chain : basePrimes.IsChain (· < ·) := by decide +kernel

end OMA.S_oeis_a379643

namespace OMA.S_oeis_a379643

open Finset ArithmeticFunction
open scoped Moebius

def parityStep (L width a p : ℕ) : ℕ := Nat.xor a (strikeMask L width p)

def squarefreeStep (L width a p : ℕ) : ℕ :=
  Nat.land a (Nat.xor a (strikeMask L width (Nat.mul p p)))

def roughStep (L width a p : ℕ) : ℕ :=
  Nat.land a (Nat.xor a (strikeMask L width p))

theorem testBit_parityStep (L width a p i : ℕ) (hi : i < width) (hp : p % 2 = 1) :
    (parityStep L width a p).testBit i =
      (a.testBit i ^^ decide (p ∣ oddIndex (L+i))) := by
  change (a ^^^ strikeMask L width p).testBit i = _
  rw [Nat.testBit_xor, testBit_strikeMask _ _ _ _ hi hp]

theorem testBit_roughStep (L width a p i : ℕ) (hi : i < width) (hp : p % 2 = 1) :
    (roughStep L width a p).testBit i =
      (a.testBit i && decide (¬ p ∣ oddIndex (L+i))) := by
  change (a &&& (a ^^^ strikeMask L width p)).testBit i = _
  rw [Nat.testBit_land, Nat.testBit_xor, testBit_strikeMask _ _ _ _ hi hp]
  by_cases h : p ∣ oddIndex (L+i) <;> cases hb : a.testBit i <;> simp [h, hb]

theorem testBit_squarefreeStep (L width a p i : ℕ) (hi : i < width) (hp : p % 2 = 1) :
    (squarefreeStep L width a p).testBit i =
      (a.testBit i && decide (¬ p*p ∣ oddIndex (L+i))) := by
  exact testBit_roughStep L width a (p*p) i hi (by rw [Nat.mul_mod, hp])

theorem parityFold_spec (ps : List ℕ) (L w i a : ℕ)
    (hi : i < w) (hp : ∀ p ∈ ps, p % 2 = 1) :
    ((ps.foldl (parityStep L w) a).testBit i) =
      (a.testBit i ^^ decide (Odd ((ps.filter (fun p => decide (p ∣ oddIndex (L+i)))).length))) := by
  induction ps generalizing a with
  | nil => simp
  | cons p ps ih =>
    rw [List.foldl_cons, ih _ (fun q h => hp q (List.mem_cons_of_mem _ h)),
      testBit_parityStep L w a p i hi (hp p (by simp))]
    by_cases hd : p ∣ oddIndex (L+i)
    · simp only [hd, decide_true, List.filter_cons, if_true, List.length_cons]
      simp only [Nat.odd_add, odd_one]
      by_cases h : Odd (ps.filter (fun p => decide (p ∣ oddIndex (L+i)))).length <;>
        cases hb : a.testBit i <;> simp [h, hb]
    · simp [hd]

theorem squarefreeFold_spec (ps : List ℕ) (L w i a : ℕ)
    (hi : i < w) (hp : ∀ p ∈ ps, p % 2 = 1) :
    ((ps.foldl (squarefreeStep L w) a).testBit i) = true ↔
      a.testBit i = true ∧ ∀ p ∈ ps, ¬ p*p ∣ oddIndex (L+i) := by
  induction ps generalizing a with
  | nil => simp
  | cons p ps ih =>
    rw [List.foldl_cons, ih _ (fun q h => hp q (List.mem_cons_of_mem _ h)),
      testBit_squarefreeStep _ _ _ _ _ hi (hp p (by simp))]
    simp [and_assoc]

theorem roughFold_spec (ps : List ℕ) (L w i a : ℕ)
    (hi : i < w) (hp : ∀ p ∈ ps, p % 2 = 1) :
    ((ps.foldl (roughStep L w) a).testBit i) = true ↔
      a.testBit i = true ∧ ∀ p ∈ ps, ¬ p ∣ oddIndex (L+i) := by
  induction ps generalizing a with
  | nil => simp
  | cons p ps ih =>
    rw [List.foldl_cons, ih _ (fun q h => hp q (List.mem_cons_of_mem _ h)),
      testBit_roughStep _ _ _ _ _ hi (hp p (by simp))]
    simp [and_assoc]

def squarefreeMask (w : ℕ) : ℕ :=
  verySmallPrimes.foldl (squarefreeStep 0 w) (ones w)

def mobiusParityMask (w : ℕ) : ℕ :=
  Nat.land (basePrimes.foldl (parityStep 0 w) 0) (ones w)

theorem squarefreeMask_spec (i : ℕ) (hi : i < 8719) :
    (squarefreeMask 8719).testBit i = true ↔ Squarefree (oddIndex i) := by
  rw [squarefreeMask, squarefreeFold_spec _ _ _ _ _ hi (fun p h => (verySmallPrimes_valid p h).2)]
  rw [ones_eq, Nat.testBit_two_pow_sub_one]
  simp only [hi, decide_true, true_and, Nat.zero_add]
  rw [Nat.squarefree_iff_prime_squarefree]
  constructor
  · intro h p hp hd
    have hpodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd' with he | ho
      · have hd' : p ∣ oddIndex i := (dvd_mul_right p p).trans hd
        rw [he, Nat.dvd_iff_mod_eq_zero] at hd'
        unfold oddIndex at hd'
        omega
      · exact Nat.odd_iff.mp ho
    have hpbound : p ≤ 132 := by
      have hm := Nat.le_of_dvd (show 0 < oddIndex i by simp [oddIndex]) hd
      by_contra! hh
      have hu := Nat.mul_le_mul (show 133 ≤ p by omega) (show 133 ≤ p by omega)
      unfold oddIndex at hm
      omega
    exact h p (verySmallPrimes_cover p hp hpodd hpbound) hd
  · exact fun h p hp => h p (verySmallPrimes_valid p hp).1

theorem squarefree_numFactors (m : ℕ) (hm : Squarefree m) :
    cardFactors m = m.primeFactors.card := by
  rw [cardFactors_apply, ← Nat.toFinset_factors, List.toFinset_card_of_nodup hm.nodup_primeFactorsList]

set_option maxRecDepth 32768 in
theorem mobiusMask_spec (i : ℕ) (hi : i < 8719) :
    (if (squarefreeMask 8719).testBit i then
        (if (mobiusParityMask 8719).testBit i then -1 else 1) else 0 : ℤ) =
      μ (oddIndex i) := by
  have hm0 : 0 < oddIndex i := by simp [oddIndex]
  have ht : (basePrimes.filter (fun p => decide (p ∣ oddIndex i))).toFinset =
      (oddIndex i).primeFactors := by
    ext p
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, basePrimes_spec,
      Nat.mem_primeFactors_of_ne_zero hm0.ne']
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · intro h
      have hle := Nat.le_of_dvd hm0 h.2
      have ho : p % 2 = 1 := by
        rcases h.1.eq_two_or_odd' with he | ho
        · have hd := h.2
          rw [he, Nat.dvd_iff_mod_eq_zero] at hd
          unfold oddIndex at hd
          omega
        · exact Nat.odd_iff.mp ho
      refine ⟨⟨h.1, ho, ?_⟩, h.2⟩
      unfold oddIndex at hle
      omega
  have hnd : (basePrimes.filter (fun p => decide (p ∣ oddIndex i))).Nodup :=
    ((List.isChain_iff_pairwise.mp basePrimes_chain).nodup).filter _
  have hcard := congrArg Finset.card ht
  rw [List.toFinset_card_of_nodup hnd] at hcard
  by_cases hm : Squarefree (oddIndex i)
  · have hs := (squarefreeMask_spec i hi).mpr hm
    rw [if_pos hs, ArithmeticFunction.moebius_apply_of_squarefree hm, squarefree_numFactors _ hm]
    change (if ((basePrimes.foldl (parityStep 0 8719) 0) &&& ones 8719).testBit i then -1 else 1) = _
    rw [Nat.testBit_land, ones_eq, Nat.testBit_two_pow_sub_one]
    simp only [hi, decide_true, Bool.and_true]
    rw [parityFold_spec _ _ _ _ _ hi (fun p hp => (basePrimes_odd_bound p hp).1),
      Nat.zero_testBit, Bool.false_xor, Nat.zero_add, hcard, neg_one_pow_eq_ite]
    by_cases h : Even (oddIndex i).primeFactors.card
    · simp [h, Nat.not_odd_iff_even.mpr h]
    · have ho := Nat.not_even_iff_odd.mp h
      simp [h, ho]
  · have hs : ¬ (squarefreeMask 8719).testBit i = true := fun h => hm ((squarefreeMask_spec i hi).mp h)
    simp [hm, hs]

end OMA.S_oeis_a379643

namespace OMA.S_oeis_a379643

open Finset ArithmeticFunction
open scoped Moebius

theorem weight_even (b : Bool) (m : ℕ) (h : m%2 = 0) : raceWeight b m = 0 := by
  unfold raceWeight
  have hmod := Nat.mod_lt m (by decide : 0 < 8)
  have he : m%8%2=0 := by omega
  interval_cases m%8 <;> simp_all

theorem sum_oddIndex (f : ℕ → ℤ) (w : ℕ) (hf : ∀ m, m % 2 = 0 → f m = 0) :
    (∑ m ∈ range (2*w), f m) = ∑ i ∈ range w, f (oddIndex i) := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [show 2*(w+1) = 2*w+1+1 by omega, sum_range_succ, sum_range_succ, sum_range_succ, ih]
    rw [hf _ (by omega), add_zero, oddIndex]

def maskedOrdinaryTerm (b : Bool) (A B i : ℕ) : ℤ :=
  if A.testBit i then
    let n := oddIndex i
    let v := raceWeight b n * periodicWeight b (5302221931939/n)
    if B.testBit i then -v else v
  else 0

theorem maskedOrdinaryTerm_spec (b : Bool) (i : ℕ) (hi : i < 8719) :
    maskedOrdinaryTerm b (squarefreeMask 8719) (mobiusParityMask 8719) i =
      μ (oddIndex i) * (raceWeight b (oddIndex i) * periodicWeight b (5302221931939/oddIndex i)) := by
  rw [← mobiusMask_spec i hi]
  unfold maskedOrdinaryTerm
  by_cases ha : (squarefreeMask 8719).testBit i = true
  · by_cases hb : (mobiusParityMask 8719).testBit i = true <;> simp [ha,hb]
  · simp [ha]

theorem maskedOrdinaryInterval_spec (b : Bool) :
    checkedInterval (maskedOrdinaryTerm b (squarefreeMask 8719) (mobiusParityMask 8719)) 0 8719 =
      ordinaryWeight b 5302221931939 17437 := by
  rw [checkedInterval_spec, ordinaryWeight_range]
  have h (m : ℕ) (hm : m%2=0) :
      μ m * (raceWeight b m * periodicWeight b (5302221931939/m)) = 0 := by
    simp [weight_even b m hm]
  have hh := sum_oddIndex (fun m => μ m * (raceWeight b m * periodicWeight b (5302221931939/m))) 8719 h
  refine Eq.trans ?_ hh.symm
  refine sum_congr rfl fun i hi => ?_
  simpa only [Nat.zero_add] using maskedOrdinaryTerm_spec b i (mem_range.mp hi)

theorem sum_primesList (b : Bool) (ps : List ℕ) (hn : ps.Nodup) :
    (ps.map (raceWeight b)).sum = ∑ p ∈ ps.toFinset, raceWeight b p := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.nodup_cons] at hn
    simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
    rw [sum_insert (by simpa using hn.1), ← ih hn.2]

theorem basePrimes_sum (b : Bool) :
    (basePrimes.map (raceWeight b)).sum = raceSum b 17437 := by
  classical
  have h : racePrimes 17437 = insert 2 basePrimes.toFinset := by
    ext p
    simp only [mem_racePrimes, mem_insert, List.mem_toFinset, basePrimes_spec]
    constructor
    · rintro ⟨hp, hpr⟩
      rcases hpr.eq_two_or_odd' with he | ho
      · exact Or.inl he
      · exact Or.inr ⟨hpr, Nat.odd_iff.mp ho, hp⟩
    · rintro (rfl | ⟨hp, ho, hle⟩)
      · exact ⟨by decide, Nat.prime_two⟩
      · exact ⟨hle, hp⟩
  rw [sum_primesList _ _ (List.isChain_iff_pairwise.mp basePrimes_chain).nodup, raceSum, h,
    sum_insert (by simp [basePrimes_spec]), weight_even b 2 (by decide), zero_add]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem witnessPrime1 : raceSum false 17437 = -8 := by
  rw [← basePrimes_sum]
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem witnessPrime2 : raceSum true 17437 = -14 := by
  rw [← basePrimes_sum]
  decide +kernel

end OMA.S_oeis_a379643

namespace OMA.S_oeis_a379643

def sqMaskValue : ℕ := 0x6ef739fd7eff7fbfd6efd7fbfdeeff7fb7cfeff3fbbdfcbb5fbedfcff773fdfebf6fbfdfeff7e9f5fef77fbfdbebf7f9fdfefe7dbfde6ff7fbbcfeff4fbfdfef776bf5fefe7bbfdfedf7fbfcdeff7f3fdfeea7fbbddef77fa7dfedd7fbfdfaff77bddfcff4fbfdfe7f7fbe9beff7dbfdfe6f6fbfd7eff7b9fdfefd77bfdeeff7f975feaf3bbfdfcff7f3edfeff77bfdbe9f7fbfdfcfc7ebfdfef77fafdbeff7d9fdf6fe7fafdf6ff3dbbdf6ff5fbdcfeff7fbf5feff7bbfdfedf77bfcf6f77f3b9fefb7fafddedf7fafdfeff7ebfdfaff7fb5d7ebf4fbfdfe7b7fbf9deff7d9fdfeef7fbfd6eff7fbfdfefc7fbfdeeff7f33dfeff3fbfdfcdf7fb6dfeff67bb5febf7fbf5feff7ebfdfab77fbfdbeff7d9fdfefe7bbfcf6ff57bbdfef75fbfdfeff7fbf4feff7bbeddedf7fbdcf6fe7f3fdfefb7fb3dde7f7f8fdfaff7fbfcfaff5fbddfeff6bbedfe777fbf9fe7f7dbfdfeef7b3fd7eff7fbedfeed7fafdeeef7fb75feef3f3fdfcfb7fbedbeff77bfdfebd7f3fdfeef7eafdfef77fbfd96ff7f97dbefe3fbf5f6df7fb9dbeff5fbf9fefd7faf5feff33bfdfedf7fbf8feff7f2fdfedb7fbbddeff7eafcfeff5fbfd72ff7fbd9fedb6fbfdfe7f7f9f9faff3dbfdeeef7ebfd7eff7fbddfefd7f99deeff7fb5dfcff3fbfdfcff6fbedfeff77bf5febf7fbfdfebf6ebfdfe7775bedbeff7f9fcfefe7ebfdf6f77fbb9fe7f5fbd9feff7fbf5deff7bbfdfede7fbfcfefe7f371fefb7fbfddaff7eafdfeff5fbfdfaff7fbcdfeff6dbfd7e7f7fbf9feff79bfdfecf7bbf97efb7fbfd7eed7fbfdeeff7f37dfeff3f9fdbcff7fbedfefd77bfd76af7fafdeeff7ebfdf6f77fbfdbeff3f9fdfefe7fbddb6ff7fbbdfeff5fbfdfeff77bb5feff7bbf9fedd7fbfcfedf7f3fdfcfb7ebfddeff7fafd7eff7fbfdeafb6eb9ddebf6f9fdfe7f7fbf1eeff7dbf57ecf7fb7d7eff7fbbdfefd7fbfdecbf7fb7dfeff2fbfdfcff3ebe5feff75bfdeebf7fbfdbeff7cbfdfef77fbfcbcff779fdfef65fbfdf6ff7fbbdfef75fbfddeff7fbe5fede7bbfddedf7fb7cf6ff7f3fdfaeb7fbfddeff57afddeff7fbedfaff7fbddfe4f6fbfdfe7e7bbf9eebf7dbfdfeef7bbfd7eef7fb7dfafd7f3fdeeff7fb7dbeff3fbfcf8fd7fbedfeff77afdf6bf7fbfdf6ff5ebf9fef73fbfdbedf7f9ddfefe7fbedf4ff7fbbdfef757bfdfeff7fbf1fa7f7abf5fedf7fbfcfeff7e3fdbefb7bbfc5eff7fafdfefb7fbfdfaff7f9ddfeff6f9fdec7f7fbf9feff7dbfdfeef7fbbd7eff7fbfdfcdc7fbfdeeef6f37dfeff3fbf5fcff7bbedfebf77bfdb61f7dbfdfeff7ebfcfef77fbfdbef57f9fdfefe7ebbdf6ff7fbbddeff5fafdfe7e7fbf5feff7bb7dfedf5ebfcf2bf7f3fdfefb5fbfcdeff7faedfedf3fbfdfa7f7fbddfebf6bbfdfe6f7fbd9feff7dbfdfeef7fbf57eff7f3fdfedd7fbfdaeff7fb7cfefd3fbfdfcdf72aedfeff77bfdf6bf7fbfdfeff3ebf9fef77fbdcbedf7f9fdfefe7fbfdf6cf77bbdfeef5fbf9feff7fbf4fedf7abfdfedf7ebfcfef
def signMaskValue : ℕ := 0x7bb9136d0c9ac79d06f249301ab09abfcb9a1b8bc33c1504cd1f6e417e820a9f922ebf880361ec784b087a353405e6e7053a3d32e838591765aa81695b4ea337a421d37156c0e1c1812c5c3d9263e81ca47fc389785ef807e909294e699147b2d9dc36090395fee06db7ffc610aa8bdbbad79b07cd48ccada91c6135eab68699b9d5a407ab261fefb81323e8f6c75a77a11a66f735602c1c0198146fbbe291bee762b9a74862ee8bb5b773b22959f597685181c7fef5689998a359e5aaed8e01403cbfb2cd9092330cd0c705c0fe8c82210f895f234033e0c8a841e133ed3fd3819f48ee5c8bc85bffc369cd27032be55a18a9214215b1964d291977cc050e8132d5d169632b75478443ba3ab98d36ee2808d3d40dfb3afad168fcf654113c565c97ac4b256ec998b143da5de27e125b5d3ff9cdb93e931e471cf568bc22bc3e2543147f65830eb6494fc5c91dffd819033732a84a570bc76f9492b46a0cfbdefa4b8411824d0f19c0514335dc73b044c89ae0dbb3a1bada8aaf08d13ca15e839cf956e84864421f1ad3a1d40ce4cb18d302736a60e770625a3fa3ecc7c002ef469b12f20ec3823968aa6d97d09ac40b93762cc0f40df2408b0546097759cd73ebef228b7d8796bcf6829af8a660ce0978800482c432ab43ec87b6bddae2f69804f53ed395e4516bdac76b6000b745b8ba693ccadd7d3da56904f63ac8e7751838b6deab443c9758058ec23e37a64e9a323f2cc72095ca43c55caeae87a9372573927dddc88b2fa59e545620fcd714492249eece003631634116db16a548c7fd794283bd2300a7ce79342c3c51b9100c6bd1eb8240ff704f94d945d101d4c4ec3ebf16316a0c2eadfcdd779f6bb3d7633055160118349f1f10710e2034ac666c1f182a811d87814c5392866ed5bdbfaf082eeb961ebe15e8823d623235c1a5cf5b57465028b8177f1e035904b1f5439025104c2dff999f6be4c5d9a96d5e7c01e61cce3187b296ccae60aa2244871a0e22d978ef37a656d69e0245dc8ed4f71577ba0c0c38552e80bf8be8bea177c9fccf36140a8d606db5994487f194456a89b0c0d660f706b1e9eb2ba95cdb971d5ad0e9420089d9f6848a9877a09a2b59f2e0ca6cb88d4fa03d38d3119ad59c1a680666739a0051278fe73c7b189345f235e0827599378277efa408c23a72fb09140dea31ec350a1d816fbc453478b825afcc59cacf66fcea2a54ed353094cbc46ba3af69a71408366457532b43e41115ad013a669140eb1810bb7130ce7988c953a746137c19c3d730febfecbb88b155839a047cea101a047332d48935d7f646bf640c5d9774aaf0c7e5328310fb13c27f878c0e61e3d62443e0e41b41dde49c1a8a106928b6c57053c347b44627dde0ea89f862292ff88afab7a18a0459100a98fdbbe1214ecd515346218032559ec0dc34b8ed54a9b953590aa90f40fc187e3462155c8ed8a546251e6f0b3d9b31336241704aaa83d92bc611c5a49d79207a0575c9a39e820f865e4c32d17d139a65b4fb7e

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def squarefree_value : squarefreeMask 8719 = sqMaskValue := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def sign_value : mobiusParityMask 8719 = signMaskValue := by decide +kernel

def ordinaryBlock (L n : ℕ) : ℤ × ℤ :=
  (checkedInterval (maskedOrdinaryTerm false sqMaskValue signMaskValue) L n,
   checkedInterval (maskedOrdinaryTerm true sqMaskValue signMaskValue) L n)

theorem ordinaryBlock_add (L m n : ℕ) (a b c d : ℤ)
    (h₁ : ordinaryBlock L m = (a,b))
    (h₂ : ordinaryBlock (L+m) n = (c,d)) :
    ordinaryBlock L (m+n) = (a+c,b+d) := by
  have h : ordinaryBlock L (m+n) =
    ((ordinaryBlock L m).1 + (ordinaryBlock (L+m) n).1,
     (ordinaryBlock L m).2 + (ordinaryBlock (L+m) n).2) := by
    simp only [ordinaryBlock, checkedInterval_add]
  rw [h, h₁, h₂]


set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def ordinaryEval0 : ordinaryBlock 0 512 = (-7,13) := by decide +kernel

theorem ordinaryAcc512 : ordinaryBlock 0 512 = (-7,13) := ordinaryEval0


set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def ordinaryEval512 : ordinaryBlock 512 512 = (6,20) := by decide +kernel

theorem ordinaryAcc1024 : ordinaryBlock 0 1024 = (-1,33) :=
  ordinaryBlock_add 0 512 512 (-7) (13) (6) (20) ordinaryAcc512 ordinaryEval512


set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def ordinaryEval1024 : ordinaryBlock 1024 512 = (-4,-60) := by decide +kernel

theorem ordinaryAcc1536 : ordinaryBlock 0 1536 = (-5,-27) :=
  ordinaryBlock_add 0 1024 512 (-1) (33) (-4) (-60) ordinaryAcc1024 ordinaryEval1024


set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def ordinaryEval1536 : ordinaryBlock 1536 512 = (-27,-21) := by decide +kernel

theorem ordinaryAcc2048 : ordinaryBlock 0 2048 = (-32,-48) :=
  ordinaryBlock_add 0 1536 512 (-5) (-27) (-27) (-21) ordinaryAcc1536 ordinaryEval1536


set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def ordinaryEval2048 : ordinaryBlock 2048 512 = (-18,12) := by decide +kernel

theorem ordinaryAcc2560 : ordinaryBlock 0 2560 = (-50,-36) :=
  ordinaryBlock_add 0 2048 512 (-32) (-48) (-18) (12) ordinaryAcc2048 ordinaryEval2048


set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def ordinaryEval2560 : ordinaryBlock 2560 512 = (11,7) := by decide +kernel

theorem ordinaryAcc3072 : ordinaryBlock 0 3072 = (-39,-29) :=
  ordinaryBlock_add 0 2560 512 (-50) (-36) (11) (7) ordinaryAcc2560 ordinaryEval2560


set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def ordinaryEval3072 : ordinaryBlock 3072 512 = (-17,41) := by decide +kernel

theorem ordinaryAcc3584 : ordinaryBlock 0 3584 = (-56,12) :=
  ordinaryBlock_add 0 3072 512 (-39) (-29) (-17) (41) ordinaryAcc3072 ordinaryEval3072


set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def ordinaryEval3584 : ordinaryBlock 3584 512 = (19,-15) := by decide +kernel

theorem ordinaryAcc4096 : ordinaryBlock 0 4096 = (-37,-3) :=
  ordinaryBlock_add 0 3584 512 (-56) (12) (19) (-15) ordinaryAcc3584 ordinaryEval3584


set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def ordinaryEval4096 : ordinaryBlock 4096 512 = (20,2) := by decide +kernel

theorem ordinaryAcc4608 : ordinaryBlock 0 4608 = (-17,-1) :=
  ordinaryBlock_add 0 4096 512 (-37) (-3) (20) (2) ordinaryAcc4096 ordinaryEval4096


set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def ordinaryEval4608 : ordinaryBlock 4608 512 = (12,32) := by decide +kernel

theorem ordinaryAcc5120 : ordinaryBlock 0 5120 = (-5,31) :=
  ordinaryBlock_add 0 4608 512 (-17) (-1) (12) (32) ordinaryAcc4608 ordinaryEval4608


set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def ordinaryEval5120 : ordinaryBlock 5120 512 = (-4,8) := by decide +kernel

theorem ordinaryAcc5632 : ordinaryBlock 0 5632 = (-9,39) :=
  ordinaryBlock_add 0 5120 512 (-5) (31) (-4) (8) ordinaryAcc5120 ordinaryEval5120


set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def ordinaryEval5632 : ordinaryBlock 5632 512 = (-2,30) := by decide +kernel

theorem ordinaryAcc6144 : ordinaryBlock 0 6144 = (-11,69) :=
  ordinaryBlock_add 0 5632 512 (-9) (39) (-2) (30) ordinaryAcc5632 ordinaryEval5632


set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def ordinaryEval6144 : ordinaryBlock 6144 512 = (28,-18) := by decide +kernel

theorem ordinaryAcc6656 : ordinaryBlock 0 6656 = (17,51) :=
  ordinaryBlock_add 0 6144 512 (-11) (69) (28) (-18) ordinaryAcc6144 ordinaryEval6144


set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def ordinaryEval6656 : ordinaryBlock 6656 512 = (-7,-15) := by decide +kernel

theorem ordinaryAcc7168 : ordinaryBlock 0 7168 = (10,36) :=
  ordinaryBlock_add 0 6656 512 (17) (51) (-7) (-15) ordinaryAcc6656 ordinaryEval6656


set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def ordinaryEval7168 : ordinaryBlock 7168 512 = (19,-33) := by decide +kernel

theorem ordinaryAcc7680 : ordinaryBlock 0 7680 = (29,3) :=
  ordinaryBlock_add 0 7168 512 (10) (36) (19) (-33) ordinaryAcc7168 ordinaryEval7168


set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def ordinaryEval7680 : ordinaryBlock 7680 512 = (13,-27) := by decide +kernel

theorem ordinaryAcc8192 : ordinaryBlock 0 8192 = (42,-24) :=
  ordinaryBlock_add 0 7680 512 (29) (3) (13) (-27) ordinaryAcc7680 ordinaryEval7680


set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def ordinaryEval8192 : ordinaryBlock 8192 512 = (24,16) := by decide +kernel

theorem ordinaryAcc8704 : ordinaryBlock 0 8704 = (66,-8) :=
  ordinaryBlock_add 0 8192 512 (42) (-24) (24) (16) ordinaryAcc8192 ordinaryEval8192


set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
def ordinaryEval8704 : ordinaryBlock 8704 15 = (5,-1) := by decide +kernel

theorem ordinaryAcc8719 : ordinaryBlock 0 8719 = (71,-9) :=
  ordinaryBlock_add 0 8704 15 (66) (-8) (5) (-1) ordinaryAcc8704 ordinaryEval8704


theorem ordinary_from_masked (b : Bool) (A B : ℕ) (v : ℤ)
    (hA : squarefreeMask 8719 = A) (hB : mobiusParityMask 8719 = B)
    (h : checkedInterval (maskedOrdinaryTerm b A B) 0 8719 = v) :
    ordinaryWeight b 5302221931939 17437 = v := by
  rw [← hA, ← hB, maskedOrdinaryInterval_spec] at h
  exact h

theorem witnessOrd1 : ordinaryWeight false 5302221931939 17437 = 71 := by
  have hv : (ordinaryBlock 0 8719).1 = (71) :=
    congrArg (fun z : ℤ × ℤ => z.1) ordinaryAcc8719
  exact ordinary_from_masked false _ _ _ squarefree_value sign_value hv

theorem witnessOrd2 : ordinaryWeight true 5302221931939 17437 = -9 := by
  have hv : (ordinaryBlock 0 8719).2 = (-9) :=
    congrArg (fun z : ℤ × ℤ => z.2) ordinaryAcc8719
  exact ordinary_from_masked true _ _ _ squarefree_value sign_value hv

end OMA.S_oeis_a379643

namespace OMA.S_oeis_a379643

open Finset

def foldLargeRows (b : Bool) (s : ℕ) : List ℕ → ℤ × ℤ × ℤ
  | [] => (0,0,0)
  | p::ps =>
    let z := foldLargeRows b s ps
    let w := raceWeight b p
    let tail := z.1
    if s < p then
      (tail+w, z.2.1 + w*tail, z.2.2 + w*tail*(tail+w))
    else (tail+w, z.2.1, z.2.2)

theorem foldLargeRows_spec (b : Bool) (s : ℕ) (ps : List ℕ)
    (hs : ps.Pairwise (· < ·)) :
    foldLargeRows b s ps =
      ((∑ p ∈ ps.toFinset, raceWeight b p),
       (∑ p ∈ ps.toFinset.filter (s < ·), raceWeight b p *
         (∑ q ∈ ps.toFinset.filter (p < ·), raceWeight b q)),
       (∑ p ∈ ps.toFinset.filter (s < ·), raceWeight b p *
         (∑ q ∈ ps.toFinset.filter (p < ·), raceWeight b q) *
         (∑ q ∈ ps.toFinset.filter (p ≤ ·), raceWeight b q))) := by
  classical
  induction ps with
  | nil => simp [foldLargeRows]
  | cons p ps ih =>
    rw [List.pairwise_cons] at hs
    have hlt (q : ℕ) (hq : q ∈ ps.toFinset) : p < q := hs.1 _ (List.mem_toFinset.mp hq)
    have hp : p ∉ ps.toFinset := fun hh => (Nat.lt_irrefl p) (hlt p hh)
    have hgt : ps.toFinset.filter (p < ·) = ps.toFinset := filter_true_of_mem hlt
    have hge : ps.toFinset.filter (p ≤ ·) = ps.toFinset :=
      filter_true_of_mem (fun q hq => (hlt q hq).le)
    have hc₁ (q : ℕ) (hq : q ∈ ps.toFinset) :
        (insert p ps.toFinset).filter (q < ·) = ps.toFinset.filter (q < ·) := by
      rw [filter_insert, if_neg (by have h := hlt q hq; omega)]
    have hc₂ (q : ℕ) (hq : q ∈ ps.toFinset) :
        (insert p ps.toFinset).filter (q ≤ ·) = ps.toFinset.filter (q ≤ ·) := by
      rw [filter_insert, if_neg (by have h := hlt q hq; omega)]
    have hmem : p ∉ ps.toFinset.filter (s < ·) := fun h => hp (mem_filter.mp h).1
    have hzero (f g : ℕ → ℤ) (hfg : ∀ q ∈ ps.toFinset, f q = g q) :
        (∑ q ∈ ps.toFinset.filter (s < ·), f q) = ∑ q ∈ ps.toFinset.filter (s < ·), g q :=
      sum_congr rfl fun q hq => hfg q (mem_filter.mp hq).1
    have hA := hzero
      (fun q => raceWeight b q * (∑ r ∈ (insert p ps.toFinset).filter (q < ·), raceWeight b r))
      (fun q => raceWeight b q * (∑ r ∈ ps.toFinset.filter (q < ·), raceWeight b r))
      (fun q hq => by rw [hc₁ q hq])
    have hB := hzero
      (fun q => raceWeight b q * (∑ r ∈ (insert p ps.toFinset).filter (q < ·), raceWeight b r) *
        (∑ r ∈ (insert p ps.toFinset).filter (q ≤ ·), raceWeight b r))
      (fun q => raceWeight b q * (∑ r ∈ ps.toFinset.filter (q < ·), raceWeight b r) *
        (∑ r ∈ ps.toFinset.filter (q ≤ ·), raceWeight b r))
      (fun q hq => by rw [hc₁ q hq, hc₂ q hq])
    rw [foldLargeRows, ih hs.2, List.toFinset_cons, sum_insert hp, filter_insert]
    by_cases hsp : s < p
    · simp only [hsp, if_true, Prod.fst, Prod.snd]
      rw [sum_insert hmem, sum_insert hmem, hA, hB,
        filter_insert, if_neg (Nat.lt_irrefl p), hgt, filter_insert, if_pos le_rfl, hge, sum_insert hp]
      simp only [Prod.mk.injEq]
      constructor
      · ac_rfl
      · constructor <;> (rw [add_comm]; try ring)
    · simp only [hsp, if_false, Prod.fst, Prod.snd]
      rw [hA, hB]
      simp [add_comm]

theorem baseLargeRows_aux (b : Bool) (ps : List ℕ)
    (hps : ∀ p, p ∈ ps ↔ p.Prime ∧ p % 2 = 1 ∧ p ≤ 17437)
    (hs : ps.Pairwise (· < ·)) :
    (foldLargeRows b 132 ps).2 =
      (largeBaseline b 17437 132, largeInterior b 17437 132) := by
  rw [foldLargeRows_spec b 132 ps hs]
  have hmem (s : ℕ) (hs : 2 ≤ s) :
      ps.toFinset.filter (s < ·) = abovePivots 17437 s := by
    ext p
    simp only [mem_filter, List.mem_toFinset, hps, mem_abovePivots]
    constructor
    · exact fun h => ⟨⟨h.1.2.2,h.1.1⟩,h.2⟩
    · rintro ⟨⟨hp,hpr⟩,hsp⟩
      rcases hpr.eq_two_or_odd' with he | ho
      · omega
      · exact ⟨⟨hpr,Nat.odd_iff.mp ho,hp⟩,hsp⟩
  simp only [hmem 132 (by decide)]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst, largeBaseline]
    apply sum_congr rfl
    intro p hp
    have hp₁ := (mem_abovePivots _ _ _).mp hp
    rw [hmem p (by omega), sum_abovePivots b p _ hp₁.1.1]
  · simp only [Prod.snd, largeInterior]
    apply sum_congr rfl
    intro p hp
    have hp₁ := (mem_abovePivots _ _ _).mp hp
    have hp₂ : 2 ≤ p-1 := by omega
    have he : ps.toFinset.filter (p ≤ ·) = racePrimeInterval p 17437 := by
      ext q
      simp only [mem_filter, List.mem_toFinset, hps, racePrimeInterval, mem_racePrimes]
      constructor
      · exact fun h => ⟨⟨h.1.2.2,h.1.1⟩,h.2⟩
      · rintro ⟨⟨hq,hpr⟩,hpq⟩
        rcases hpr.eq_two_or_odd' with he | ho
        · omega
        · exact ⟨⟨hpr,Nat.odd_iff.mp ho,hq⟩,hpq⟩
    rw [hmem p (by omega), sum_abovePivots b p _ hp₁.1.1, he,
      primeInterval_sum b p 17437 (by omega) (by omega)]

theorem baseLargeRows (b : Bool) :
    (foldLargeRows b 132 basePrimes).2 =
      (largeBaseline b 17437 132, largeInterior b 17437 132) :=
  baseLargeRows_aux b basePrimes basePrimes_spec
    (List.isChain_iff_pairwise.mp basePrimes_chain)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem baseLargeRows_true :
    (largeBaseline true 17437 132, largeInterior true 17437 132) = (-902,-728) := by
  rw [← baseLargeRows]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem baseLargeRows_false :
    (largeBaseline false 17437 132, largeInterior false 17437 132) = (-974,-40) := by
  rw [← baseLargeRows]
  decide +kernel

end OMA.S_oeis_a379643

namespace OMA.S_oeis_a379643

def primeBlocks (b : Bool) : ℤ :=
  largeTail b 5302221931939 17437 132 - weightedSemiprime b 5302221931939 17437

def roughBlocks (b : Bool) : ℤ :=
  smallSpecial b 5302221931939 17437 132 + largeComp b 5302221931939 17437 132

end OMA.S_oeis_a379643

namespace OMA.S_oeis_a379643

open Finset ArithmeticFunction
open scoped Moebius

def axisSmall (b : Bool) (x y s : ℕ) (g : ℕ → ℤ) : ℤ :=
  ∑ i ∈ range s,
    if (i+1).Prime then
      ∑ m ∈ squarefreeProducts (abovePivots y (i+1)) y,
        μ m * (if y < (i+1)*m then
          -(raceWeight b ((i+1)*m) * ∑ n ∈ roughSet (racePrimes i) (x/((i+1)*m)), g n)
          else 0)
    else 0

def axisLargeTail (b : Bool) (x y s : ℕ) (g : ℕ → ℤ) : ℤ :=
  ∑ p ∈ abovePivots y s, ∑ q ∈ abovePivots y p,
    raceWeight b (p*q) * ∑ n ∈ abovePivots (x/(p*q)) y, g n

def axisLargeComp (b : Bool) (x y s : ℕ) (g : ℕ → ℤ) : ℤ :=
  ∑ p ∈ abovePivots y s, ∑ q ∈ abovePivots y p,
    raceWeight b (p*q) *
      ∑ n ∈ (roughSet (racePrimes (p-1)) (x/(p*q))).filter (fun n => 1 < n ∧ ¬n.Prime), g n

def axisSemi (b : Bool) (x y : ℕ) (g : ℕ → ℤ) : ℤ :=
    ∑ z ∈ primePairs x y, raceWeight b z.1 * g z.2

def axisCombined (b : Bool) (g : ℕ → ℤ) : ℤ :=
  axisLargeTail b 5302221931939 17437 132 g - axisSemi b 5302221931939 17437 g +
    axisSmall b 5302221931939 17437 132 g + axisLargeComp b 5302221931939 17437 132 g

theorem axisSmall_eq (b : Bool) (x y s : ℕ) :
    axisSmall b x y s (raceWeight b) = smallSpecial b x y s := by
  classical
  unfold axisSmall smallSpecial
  apply sum_congr rfl
  intro i hi
  by_cases hp : (i+1).Prime
  · rw [if_pos hp, special_reindex b x y (i+1) hp, Nat.add_sub_cancel]
    rfl
  · simp [hp, specialAt]

theorem axisSmall_add (b : Bool) (x y s : ℕ) (f g : ℕ → ℤ) :
    axisSmall b x y s (fun n => f n+g n) =
      axisSmall b x y s f + axisSmall b x y s g := by
  classical
  unfold axisSmall
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  by_cases hp : (i+1).Prime
  · simp only [hp, if_true, ← sum_add_distrib]
    refine sum_congr rfl fun m hm => ?_
    by_cases h : y < (i+1)*m
    · simp only [h, if_true, sum_add_distrib]
      ring
    · simp [h]
  · simp [hp]

theorem axisCombined_add (b : Bool) (f g : ℕ → ℤ) :
    axisCombined b (fun n => f n+g n) = axisCombined b f + axisCombined b g := by
  have h₁ :
      axisLargeTail b 5302221931939 17437 132 (fun n => f n+g n) =
        axisLargeTail b 5302221931939 17437 132 f + axisLargeTail b 5302221931939 17437 132 g := by
    simp only [axisLargeTail, sum_add_distrib, mul_add]
  have h₂ :
      axisLargeComp b 5302221931939 17437 132 (fun n => f n+g n) =
        axisLargeComp b 5302221931939 17437 132 f + axisLargeComp b 5302221931939 17437 132 g := by
    simp only [axisLargeComp, sum_add_distrib, mul_add]
  have h₃ :
      axisSemi b 5302221931939 17437 (fun n => f n+g n) =
        axisSemi b 5302221931939 17437 f + axisSemi b 5302221931939 17437 g := by
    simp only [axisSemi, sum_add_distrib, mul_add]
  rw [axisCombined, axisCombined, axisCombined, h₁, h₂, h₃, axisSmall_add]
  ring

theorem axisCombined_eq (b : Bool) :
    axisCombined b (raceWeight b) = primeBlocks b + roughBlocks b := by
  have htail : axisLargeTail b 5302221931939 17437 132 (raceWeight b) =
      largeTail b 5302221931939 17437 132 := by
    unfold axisLargeTail largeTail
    refine sum_congr rfl fun p hp => sum_congr rfl fun q hq => ?_
    have hp' := (mem_abovePivots _ _ _).mp hp
    have hq' := (mem_abovePivots _ _ _).mp hq
    have h : 17437 ≤ 5302221931939/(p*q) := by
      apply (Nat.le_div_iff_mul_le (Nat.mul_pos hp'.1.2.pos hq'.1.2.pos)).2
      exact (Nat.mul_le_mul_left 17437 (Nat.mul_le_mul hp'.1.1 hq'.1.1)).trans (by decide)
    rw [sum_abovePivots _ _ _ h]
  have hc : axisLargeComp b 5302221931939 17437 132 (raceWeight b) =
      largeComp b 5302221931939 17437 132 := rfl
  have hs : axisSemi b 5302221931939 17437 (raceWeight b) =
      weightedSemiprime b 5302221931939 17437 := rfl
  rw [axisCombined, primeBlocks, roughBlocks, axisSmall_eq, htail, hc, hs, add_assoc]

def axisLow (b : Bool) : ℤ :=
  axisCombined b (fun n => if n ≤ 33554432 then raceWeight b n else 0)

def axisHigh (b : Bool) : ℤ :=
  axisCombined b (fun n => if 33554432 < n then raceWeight b n else 0)

theorem axis_low_high (b : Bool) :
    primeBlocks b + roughBlocks b = axisLow b + axisHigh b := by
  have hpoint :
      raceWeight b = fun n =>
        (if n ≤ 33554432 then raceWeight b n else 0) + (if 33554432 < n then raceWeight b n else 0) := by
    funext n
    by_cases h : n ≤ 33554432
    · rw [if_pos h, if_neg (Nat.not_lt_of_ge h), add_zero]
    · rw [if_neg h, if_pos (Nat.lt_of_not_ge h), zero_add]
  calc
    primeBlocks b + roughBlocks b = axisCombined b (raceWeight b) := (axisCombined_eq b).symm
    _ = axisCombined b (fun n =>
        (if n ≤ 33554432 then raceWeight b n else 0) + (if 33554432 < n then raceWeight b n else 0)) :=
      congrArg (axisCombined b) hpoint
    _ = _ := axisCombined_add b _ _

theorem raceWitness_from_axis
    (h₁ : axisLow false + axisHigh false = 4589)
    (h₂ : axisLow true + axisHigh true = 5291) :
    ¬ (¬ ∃ p : ℕ, p.Prime ∧
      (primeCountingMod p 8 3 : ℤ) - primeCountingMod p 8 7 = 0 ∧
      (primeCountingMod p 8 5 : ℤ) - primeCountingMod p 8 1 < 0) := by
  have hu := weightedLMO false 5302221931939 17437 (by decide) (by decide) (by decide)
  have hv := weightedLMO true 5302221931939 17437 (by decide) (by decide) (by decide)
  have hs (b : Bool) := special_cut b 5302221931939 17437 132
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨hB₁,hI₁⟩ := Prod.mk.inj baseLargeRows_false
  obtain ⟨hB₂,hI₂⟩ := Prod.mk.inj baseLargeRows_true
  rw [hs false, witnessOrd1, witnessPrime1, hB₁, hI₁] at hu
  rw [hs true, witnessOrd2, witnessPrime2, hB₂, hI₂] at hv
  rw [← axis_low_high] at h₁ h₂
  unfold primeBlocks roughBlocks at h₁ h₂
  exact disproof_of_raceSums witness_prime (by omega) (by omega)

theorem raceWitness_from_two_axis_lemmas
    (hL : (axisLow false, axisLow true) = (-16319,-17883))
    (hH : (axisHigh false, axisHigh true) = (20908,23174)) :
    ¬ (¬ ∃ p : ℕ, p.Prime ∧
      (primeCountingMod p 8 3 : ℤ) - primeCountingMod p 8 7 = 0 ∧
      (primeCountingMod p 8 5 : ℤ) - primeCountingMod p 8 1 < 0) := by
  obtain ⟨hL₁,hL₂⟩ := Prod.mk.inj hL
  obtain ⟨hH₁,hH₂⟩ := Prod.mk.inj hH
  exact raceWitness_from_axis (by omega) (by omega)

end OMA.S_oeis_a379643

namespace OMA.S_oeis_a379643

open Finset ArithmeticFunction
open scoped Moebius Classical

def witnessX : ℕ := 5302221931939
def cutoffY : ℕ := 17437
def smallPivotCut : ℕ := 132

def beforePivot (p n : ℕ) : Prop :=
  ∀ q ∈ racePrimes (p-1), ¬ q ∣ n

theorem prime_beforePivot (p n : ℕ) (h : p ≤ n) (hn : n.Prime) :
    beforePivot p n := by
  intro q hq hd
  have hq' := mem_racePrimes.mp hq
  have he := (Nat.prime_dvd_prime_iff_eq hq'.2 hn).mp hd
  rw [he] at hq'
  have hp := hq'.2.pos
  omega

theorem beforePivot_composite (p n : ℕ)
    (hn : 1 < n) (hc : ¬ n.Prime) (h : beforePivot p n) :
    p*p ≤ n := by
  have hq : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hlo : p ≤ n.minFac := by
    by_contra! hh
    exact h _ (mem_racePrimes.mpr ⟨by omega, hq⟩) (Nat.minFac_dvd n)
  have hmul := Nat.mul_le_mul hlo hlo
  have hsq := Nat.minFac_sq_le_self (show 0 < n by omega) hc
  simpa only [pow_two] using hmul.trans (by simpa only [pow_two] using hsq)

theorem axisLarge_join (b : Bool) (x y s : ℕ) (hs : y < (s+1)^2) (hy : 1 ≤ y)
    (g : ℕ → ℤ) :
    axisLargeTail b x y s g + axisLargeComp b x y s g =
      ∑ p ∈ abovePivots y s, ∑ q ∈ abovePivots y p, raceWeight b (p*q) *
        ∑ n ∈ (roughSet (racePrimes (p-1)) (x/(p*q))).filter (y < ·), g n := by
  classical
  unfold axisLargeTail axisLargeComp
  rw [← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  rw [← mul_add]
  congr 1
  rw [← sum_union]
  · congr 1
    ext n
    have hp' := (mem_abovePivots _ _ _).mp hp
    have hsq : y < p*p := by
      rw [pow_two] at hs
      exact hs.trans_le (Nat.mul_le_mul (by omega) (by omega))
    simp only [mem_union, mem_abovePivots, mem_filter, roughSet, mem_Icc]
    change ((n ≤ x/(p*q) ∧ n.Prime) ∧ y < n ∨
        ((1 ≤ n ∧ n ≤ x/(p*q)) ∧ beforePivot p n) ∧ 1 < n ∧ ¬n.Prime) ↔
      ((1 ≤ n ∧ n ≤ x/(p*q)) ∧ beforePivot p n) ∧ y < n
    constructor
    · rintro (⟨⟨ht, hprime⟩, hyn⟩ | ⟨⟨⟨hn, ht⟩, hrough⟩, hn', hnp⟩)
      · exact ⟨⟨⟨by omega, ht⟩, prime_beforePivot _ _ (by omega) hprime⟩, hyn⟩
      · exact ⟨⟨⟨hn, ht⟩, hrough⟩, hsq.trans_le (beforePivot_composite _ _ hn' hnp hrough)⟩
    · rintro ⟨⟨⟨hn, ht⟩, hr⟩, hyn⟩
      by_cases hh : n.Prime
      · exact Or.inl ⟨⟨ht, hh⟩, hyn⟩
      · exact Or.inr ⟨⟨⟨hn, ht⟩, hr⟩, by omega, hh⟩
  · simp only [disjoint_left, mem_filter, mem_abovePivots]
    exact fun n hn ht => ht.2.2 hn.1.2

def tileWeight (b : Bool) (L w : ℕ) (n : ℕ) : ℤ :=
  if L ≤ n/2 ∧ n/2 < L+w then raceWeight b n else 0

theorem tileWeight_add (b : Bool) (L m n : ℕ) :
    tileWeight b L (m+n) = fun t => tileWeight b L m t + tileWeight b (L+m) n t := by
  funext t
  by_cases ha : L ≤ t/2 ∧ t/2 < L+m
  · simp [tileWeight, ha.1, ha.2, show t/2 < L+(m+n) by omega,
      show ¬ L+m ≤ t/2 by omega]
  · by_cases hb : L+m ≤ t/2 ∧ t/2 < L+m+n
    · simp [tileWeight, hb.1, hb.2, show L ≤ t/2 by omega,
        show t/2 < L+(m+n) by omega]
    · have ht : ¬ (L ≤ t/2 ∧ t/2 < L+(m+n)) := by omega
      simp [tileWeight, ht, ha, hb]

def axisTile (b : Bool) (L w : ℕ) : ℤ :=
  axisCombined b (tileWeight b L w)

theorem axisTile_add (b : Bool) (L m n : ℕ) :
    axisTile b L (m+n) = axisTile b L m + axisTile b (L+m) n := by
  unfold axisTile
  rw [tileWeight_add, axisCombined_add]

theorem tileWeight_sum (b : Bool) (L w : ℕ) (S : Finset ℕ) :
    (∑ n ∈ S, tileWeight b L w n) =
      ∑ i ∈ range w, if oddIndex (L+i) ∈ S then raceWeight b (oddIndex (L+i)) else 0 := by
  classical
  let P : ℕ → Prop := fun n => L ≤ n/2 ∧ n/2 < L+w ∧ n%2 = 1
  have h₁ : (∑ n ∈ S, tileWeight b L w n) = ∑ n ∈ S.filter P, raceWeight b n := by
    rw [sum_filter P]
    refine sum_congr rfl fun n hn => ?_
    by_cases ho : n%2 = 1
    · simp [tileWeight, P, ho]
    · have hz := weight_even b n (by omega)
      simp [tileWeight, P, ho, hz]
  rw [h₁, ← sum_filter]
  refine sum_bij (fun n _ => n/2-L) ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hS, hL, hH, ho⟩ := mem_filter.mp hn
    apply mem_filter.mpr
    exact ⟨mem_range.mpr (by omega), by
      have h : oddIndex (L+(n/2-L)) = n := by unfold oddIndex; omega
      rwa [h]⟩
  · intro a ha c hc he
    obtain ⟨_, haL, _, haO⟩ := mem_filter.mp ha
    obtain ⟨_, hcL, _, hcO⟩ := mem_filter.mp hc
    change a/2-L = c/2-L at he
    omega
  · intro i hi
    obtain ⟨hi, hS⟩ := mem_filter.mp hi
    have hi' := mem_range.mp hi
    let n := oddIndex (L+i)
    have hn : n/2 = L+i := by unfold n oddIndex; omega
    have ho : n%2 = 1 := by unfold n oddIndex; omega
    exact ⟨n, mem_filter.mpr ⟨hS, by dsimp [P]; omega⟩, by omega⟩
  · intro n hn
    obtain ⟨_, hl, _, ho⟩ := mem_filter.mp hn
    have h : oddIndex (L+(n/2-L)) = n := by unfold oddIndex; omega
    rw [h]

theorem axisLargeTile_spec (b : Bool) (L w : ℕ) :
    axisLargeTail b witnessX cutoffY smallPivotCut (tileWeight b L w) +
    axisLargeComp b witnessX cutoffY smallPivotCut (tileWeight b L w) =
      ∑ p ∈ abovePivots cutoffY smallPivotCut, ∑ q ∈ abovePivots cutoffY p,
        raceWeight b (p*q) *
        ∑ i ∈ range w, if cutoffY < oddIndex (L+i) ∧
            oddIndex (L+i) ≤ witnessX/(p*q) ∧ beforePivot p (oddIndex (L+i))
          then raceWeight b (oddIndex (L+i)) else 0 := by
  classical
  rw [axisLarge_join b _ _ _ (by decide) (by decide)]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  rw [tileWeight_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  have hh : oddIndex (L+i) ∈
      (roughSet (racePrimes (p-1)) (witnessX/(p*q))).filter (cutoffY < ·) ↔
      cutoffY < oddIndex (L+i) ∧ oddIndex (L+i) ≤ witnessX/(p*q) ∧
        beforePivot p (oddIndex (L+i)) := by
    simp only [mem_filter, roughSet, mem_Icc, beforePivot]
    have h : 1 ≤ oddIndex (L+i) := by unfold oddIndex; omega
    constructor
    · intro h'
      exact ⟨h'.2,h'.1.1.2,h'.1.2⟩
    · intro h'
      exact ⟨⟨⟨h,h'.2.1⟩,h'.2.2⟩,h'.1⟩
  by_cases h : cutoffY < oddIndex (L+i) ∧ oddIndex (L+i) ≤ witnessX/(p*q) ∧
      beforePivot p (oddIndex (L+i))
  · rw [if_pos (hh.mpr h), if_pos h]
  · rw [if_neg (mt hh.mp h), if_neg h]

theorem axisSmallTile_spec (b : Bool) (x y s L w : ℕ) :
    axisSmall b x y s (tileWeight b L w) =
      ∑ i ∈ range s,
        if (i+1).Prime then
          ∑ m ∈ squarefreeProducts (abovePivots y (i+1)) y,
            μ m * (if y < (i+1)*m then
              -(raceWeight b ((i+1)*m) *
                ∑ j ∈ range w, if oddIndex (L+j) ≤ x/((i+1)*m) ∧
                    beforePivot (i+1) (oddIndex (L+j))
                  then raceWeight b (oddIndex (L+j)) else 0)
              else 0)
        else 0 := by
  classical
  unfold axisSmall
  apply sum_congr rfl
  intro i hi
  by_cases hp : (i+1).Prime
  · simp only [if_pos hp]
    apply sum_congr rfl
    intro m hm
    by_cases hh : y < (i+1)*m
    · simp only [if_pos hh, tileWeight_sum]
      congr 3
      apply sum_congr rfl
      intro j hj
      have he : oddIndex (L+j) ∈ roughSet (racePrimes i) (x/((i+1)*m)) ↔
          oddIndex (L+j) ≤ x/((i+1)*m) ∧ beforePivot (i+1) (oddIndex (L+j)) := by
        have ht : 1 ≤ oddIndex (L+j) := by unfold oddIndex; omega
        simp only [roughSet, mem_filter, mem_Icc, beforePivot, Nat.add_sub_cancel, ht, true_and]
      by_cases hn : oddIndex (L+j) ≤ x/((i+1)*m) ∧ beforePivot (i+1) (oddIndex (L+j))
      · rw [if_pos (he.mpr hn), if_pos hn]
      · rw [if_neg (mt he.mp hn), if_neg hn]
    · simp [hh]
  · simp [hp]

theorem axisSemi_congr_of_support (b : Bool) (x y : ℕ) (hy : 0 < y)
    (f g : ℕ → ℤ) (he : ∀ n ≤ x/y, f n = g n) :
    axisSemi b x y f = axisSemi b x y g := by
  unfold axisSemi
  refine sum_congr rfl ?_
  intro z hz
  rcases z with ⟨p,q⟩
  obtain ⟨hp, _, _, hprod⟩ := (mem_primePairs x y p q).mp hz
  have ha := (mem_abovePivots _ _ _).mp hp
  have hq : q ≤ x/p := (Nat.le_div_iff_mul_le ha.1.2.pos).2
    (by simpa only [Nat.mul_comm] using hprod)
  change raceWeight b p * f q = raceWeight b p * g q
  rw [he _ (hq.trans (Nat.div_le_div_left ha.2.le hy))]

set_option maxRecDepth 4096 in
theorem axisCombined_congr (b : Bool) (f g : ℕ → ℤ)
    (he : ∀ n ≤ witnessX/cutoffY, f n = g n) :
    axisCombined b f = axisCombined b g := by
  classical
  have bound (m n : ℕ) (hm : cutoffY ≤ m) (hn : n ≤ witnessX/m) :
      n ≤ witnessX/cutoffY := hn.trans (Nat.div_le_div_left hm (by decide))
  have cofactor (p q : ℕ) (hp : p ∈ abovePivots cutoffY smallPivotCut)
      (hq : q ∈ abovePivots cutoffY p) : cutoffY ≤ p*q := by
    have hp' := (mem_abovePivots _ _ _).mp hp
    have hq' := (mem_abovePivots _ _ _).mp hq
    have h := Nat.mul_le_mul (show 133 ≤ p by
      have := hp'.2
      change 132 < p at this
      omega) (show 133 ≤ q by
      have := hp'.2
      change 132 < p at this
      omega)
    exact (show cutoffY ≤ 133*133 by decide).trans h
  have hTail :
      axisLargeTail b witnessX cutoffY smallPivotCut f =
        axisLargeTail b witnessX cutoffY smallPivotCut g := by
    unfold axisLargeTail
    refine sum_congr rfl fun p hp => sum_congr rfl fun q hq => congrArg (_ * ·) ?_
    refine sum_congr rfl fun n hn => he n (bound _ _ (cofactor p q hp hq) ?_)
    exact ((mem_abovePivots _ _ _).mp hn).1.1
  have hComp :
      axisLargeComp b witnessX cutoffY smallPivotCut f =
        axisLargeComp b witnessX cutoffY smallPivotCut g := by
    unfold axisLargeComp
    refine sum_congr rfl fun p hp => sum_congr rfl fun q hq => congrArg (_ * ·) ?_
    refine sum_congr rfl fun n hn => he n (bound _ _ (cofactor p q hp hq) ?_)
    exact (mem_Icc.mp (mem_filter.mp (mem_filter.mp hn).1).1).2
  have hSemi := axisSemi_congr_of_support b witnessX cutoffY (by decide) f g he
  have hSmall :
      axisSmall b witnessX cutoffY smallPivotCut f =
        axisSmall b witnessX cutoffY smallPivotCut g := by
    unfold axisSmall
    refine sum_congr rfl fun i hi => ?_
    split
    · refine sum_congr rfl fun m hm => ?_
      split
      · next h =>
        apply congrArg (_ * ·)
        apply congrArg Neg.neg
        apply congrArg (_ * ·)
        refine sum_congr rfl fun n hn => he n (bound _ _ h.le ?_)
        exact (mem_Icc.mp (mem_filter.mp hn).1).2
      · rfl
    · rfl
  change axisLargeTail b witnessX cutoffY smallPivotCut f - axisSemi b witnessX cutoffY f +
      axisSmall b witnessX cutoffY smallPivotCut f + axisLargeComp b witnessX cutoffY smallPivotCut f = _
  rw [hTail,hSemi,hSmall,hComp]
  rfl

theorem axisLow_eq_tile (b : Bool) :
    axisLow b = axisTile b 0 16777216 := by
  apply axisCombined_congr
  intro n _
  by_cases he : n % 2 = 0
  · simp [tileWeight, weight_even b n he]
  · have h : n ≤ 33554432 ↔ n/2 < 16777216 := by omega
    simp [tileWeight, h]

theorem axisHigh_eq_tile (b : Bool) :
    axisHigh b = axisTile b 16777216 135262181 := by
  apply axisCombined_congr
  intro n hn
  change n ≤ 304078794 at hn
  by_cases he : n % 2 = 0
  · simp [tileWeight, weight_even b n he]
  · have hl : 33554432 < n ↔ 16777216 ≤ n/2 := by omega
    have hh : n/2 < 16777216 + 135262181 := by omega
    simp [tileWeight, hl, hh]

end OMA.S_oeis_a379643

namespace OMA.S_oeis_a379643

def clearStrike (L p mask pattern : ℕ) : ℕ :=
  Nat.xor mask (Nat.land mask (Nat.shiftLeft pattern (phase L p)))

theorem clearStrike_bit (L w p i a : ℕ) (hi : i < w) (hp : p % 2 = 1) :
    (clearStrike L p a (progression p (w/p+1))).testBit i =
      (a.testBit i && decide (¬p ∣ oddIndex (L+i))) := by
  change (a ^^^ (a &&& strikeMask L w p)).testBit i = _
  rw [Nat.testBit_xor, Nat.testBit_land, testBit_strikeMask _ _ _ _ hi hp]
  by_cases hd : p ∣ oddIndex (L+i) <;> cases hb : a.testBit i <;> simp [hd]

def looseSieveStep (L w a p : ℕ) : ℕ :=
  clearStrike L p a (progression p (Nat.add (Nat.div w p) 1))

theorem looseSieve_foldl_bit (L w i a : ℕ) (ps : List ℕ)
    (hi : i < w) (hp : ∀ p ∈ ps, p % 2 = 1) :
    (ps.foldl (looseSieveStep L w) a).testBit i = true ↔
      a.testBit i = true ∧ ∀ p ∈ ps, ¬p ∣ oddIndex (L+i) := by
  induction ps generalizing a with
  | nil => simp
  | cons p ps ih =>
    rw [List.foldl_cons, ih _ (fun q hq => hp q (List.mem_cons_of_mem _ hq))]
    have hclear := clearStrike_bit L w p i a hi (hp p (by simp))
    change (looseSieveStep L w a p).testBit i = _ at hclear
    rw [hclear]
    simp [and_assoc]

theorem takeWhile_eq_filter_of_downward (f : ℕ → Bool) (ps : List ℕ)
    (hs : ps.Pairwise (· < ·)) (hd : ∀ a b, a ≤ b → f b → f a) :
    ps.takeWhile f = ps.filter f := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.pairwise_cons] at hs
    by_cases hp : f p
    · simp [hp, ih hs.2]
    · simp only [List.takeWhile_cons_of_neg hp, List.filter_cons_of_neg hp]
      exact (List.filter_eq_nil_iff.mpr
        fun q hq hq' => hp (hd p q (hs.1 _ hq).le hq')).symm

def sievePrimes (R : ℕ) : List ℕ :=
  basePrimes.takeWhile (fun p => decide (p ≤ R))

theorem sievePrimes_spec (p R : ℕ) (hR : R ≤ 17437) :
    p ∈ sievePrimes R ↔ p.Prime ∧ p % 2 = 1 ∧ p ≤ R := by
  rw [sievePrimes, takeWhile_eq_filter_of_downward _ _ (List.isChain_iff_pairwise.mp basePrimes_chain)]
  · simp only [List.mem_filter, decide_eq_true_eq, basePrimes_spec]
    constructor
    · exact fun ⟨⟨hp,ho,_⟩,hb⟩ => ⟨hp,ho,hb⟩
    · exact fun ⟨hp,ho,hb⟩ => ⟨⟨hp,ho,hb.trans hR⟩,hb⟩
  · intro a b hab
    simp only [decide_eq_true_eq]
    exact hab.trans

end OMA.S_oeis_a379643

namespace OMA.S_oeis_a379643

open Finset ArithmeticFunction
open scoped Moebius

def smallCofactorBits (p : ℕ) : ℕ :=
  let a := (sievePrimes p).foldl (roughStep 0 8719) sqMaskValue
  Nat.xor a (Nat.land a (ones ((17437/p+1)/2)))

theorem smallCofactorBits_spec (p i : ℕ) (hp : p ≤ 17437) (hp₁ : 0 < p) (hi : i < 8719) :
    (smallCofactorBits p).testBit i = true ↔
      oddIndex i ∈ squarefreeProducts (abovePivots 17437 p) 17437 ∧
        17437 < p * oddIndex i := by
  let m := oddIndex i
  have hm : 1 ≤ m := by unfold m oddIndex; omega
  have hy : m ≤ 17437 := by unfold m oddIndex; omega
  have ho : m%2=1 := by unfold m oddIndex; omega
  have h : i < (17437/p+1)/2 ↔ ¬ 17437 < p*m := by
    rw [not_lt, Nat.mul_comm, ← Nat.le_div_iff_mul_le hp₁]
    unfold m oddIndex
    omega
  have hsq : sqMaskValue.testBit i = true ↔ Squarefree m := by
    rw [← squarefree_value]
    exact squarefreeMask_spec i hi
  have hrough : ((sievePrimes p).foldl (roughStep 0 8719) sqMaskValue).testBit i = true ↔
      Squarefree m ∧ ∀ q, q.Prime → q ≤ p → ¬q ∣ m := by
    rw [roughFold_spec _ _ _ _ _ hi (fun q hq => ((sievePrimes_spec q p hp).mp hq).2.1), hsq]
    simp only [Nat.zero_add]
    constructor
    · rintro ⟨hsq, hh⟩
      refine ⟨hsq, fun q hq hqp => ?_⟩
      rcases hq.eq_two_or_odd' with htwo | hodd
      · simpa only [htwo, Nat.dvd_iff_mod_eq_zero, ho] using (by decide : ¬ 1 = 0)
      · exact hh q ((sievePrimes_spec q p hp).mpr ⟨hq,Nat.odd_iff.mp hodd,hqp⟩)
    · rintro ⟨hsq,hh⟩
      exact ⟨hsq,fun q hq => let hq' := (sievePrimes_spec q p hp).mp hq; hh q hq'.1 hq'.2.2⟩
  have hco : m ∈ squarefreeProducts (abovePivots 17437 p) 17437 ↔
      Squarefree m ∧ ∀ q, q.Prime → q ≤ p → ¬ q ∣ m := by
    simp only [squarefreeProducts, mem_filter, mem_Icc]
    constructor
    · rintro ⟨_, hsf, hfac⟩
      refine ⟨hsf, fun q hq hqp hd => ?_⟩
      have hq' : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hq,hd,by omega⟩
      exact (not_lt_of_ge hqp) ((mem_abovePivots _ _ _).mp (hfac hq')).2
    · rintro ⟨hsf, hh⟩
      refine ⟨⟨hm,hy⟩,hsf,fun q hq => ?_⟩
      have hq' := Nat.mem_primeFactors.mp hq
      exact (mem_abovePivots _ _ _).mpr ⟨
        ⟨(Nat.le_of_dvd (by omega) hq'.2.1).trans hy, hq'.1⟩,
        Nat.lt_of_not_ge (fun hqp => hh q hq'.1 hqp hq'.2.1)⟩
  have hbits (a : ℕ) :
      (a ^^^ (a &&& ones ((17437/p+1)/2))).testBit i = true ↔
      a.testBit i = true ∧ 17437 < p*m := by
    rw [Nat.testBit_xor, Nat.testBit_land, ones_eq, Nat.testBit_two_pow_sub_one]
    by_cases hh : 17437 < p*m
    · have hi' : ¬ i < (17437/p+1)/2 := fun H => h.mp H hh
      simp [hh,hi']
    · have hi' : i < (17437/p+1)/2 := h.mpr hh
      cases a.testBit i <;> simp [hh,hi']
  let a := (sievePrimes p).foldl (roughStep 0 8719) sqMaskValue
  have he : smallCofactorBits p = a ^^^ (a &&& ones ((17437/p+1)/2)) := rfl
  rw [he, hbits, hrough, ← hco]

end OMA.S_oeis_a379643

namespace OMA.S_oeis_a379643

open Finset

def radixPack (B : ℕ) (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ j ∈ range n, f j * B ^ j

theorem radixPack_succ (B n : ℕ) (f : ℕ → ℕ) :
    radixPack B (n+1) f = radixPack B n f + f n * B^n := by
  simp [radixPack, sum_range_succ]

theorem radixPack_low (B n : ℕ) (f : ℕ → ℕ) :
    radixPack B (n+1) f = f 0 + B * radixPack B n (fun j => f (j+1)) := by
  unfold radixPack
  rw [sum_range_succ', mul_sum]
  simp only [pow_zero, Nat.mul_one, Nat.pow_succ]
  rw [add_comm]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

theorem radixPack_digit (B n i : ℕ) (f : ℕ → ℕ) (hB : 0 < B)
    (hi : i < n) (hf : ∀ j, j < n → f j < B) :
    radixPack B n f / B^i % B = f i := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    rw [radixPack_low]
    cases i with
    | zero => simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0 (by omega))]
    | succ i =>
      rw [pow_succ, Nat.mul_comm (B^i) B, ← Nat.div_div_eq_div_mul,
        Nat.add_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt (hf 0 (by omega)), add_zero]
      exact ih i (fun j => f (j+1)) (by omega) (fun j h => hf (j+1) (by omega))

theorem prefix_radix_balance (B n : ℕ) (f : ℕ → ℕ) :
    radixPack B n (fun i => ∑ j ∈ range (i+1), f j) * B + radixPack B n f =
      radixPack B n (fun i => ∑ j ∈ range (i+1), f j) + B^n * (∑ j ∈ range n, f j) := by
  induction n with
  | zero => simp [radixPack]
  | succ n ih =>
    simp only [radixPack_succ, pow_succ]
    set P := radixPack B n (fun i => ∑ j ∈ range (i+1), f j)
    set F := radixPack B n f
    set T := ∑ j ∈ range n, f j
    have he : radixPack B n (fun i => ∑ j ∈ range (i+1), f j) * B + radixPack B n f =
      P + B^n * T := ih
    have hsum : ∑ j ∈ range (n+1), f j = T + f n := sum_range_succ f n
    calc
      (P + (∑ j ∈ range (n+1), f j) * B^n) * B + (F + f n * B^n) =
          (P*B+F) + ((∑ j ∈ range (n+1), f j) * B^n) * B + f n * B^n := by ring
      _ = _ := by rw [show P*B+F = P+B^n*T from he, hsum]; ring

theorem radixPack_remainder (B n : ℕ) (f : ℕ → ℕ) (hB : 1 < B) :
    radixPack B n f ≡ (∑ j ∈ range n, f j) [MOD (B-1)] := by
  have hM : B ≡ 1 [MOD (B-1)] := by
    have h : B - 1 + 1 = B := by omega
    have hz : (B-1) * 1 + 1 ≡ 1 [MOD (B-1)] := Nat.ModEq.modulus_mul_add
    simpa only [Nat.mul_one, h] using hz
  induction n with
  | zero => exact Nat.ModEq.rfl
  | succ n ih =>
    rw [radixPack_succ, sum_range_succ]
    apply ih.add
    simpa using (hM.pow n).mul_left (f n)

def makePrefix (B n a : ℕ) : ℕ :=
  Nat.div (Nat.sub (Nat.mul (B^n) (Nat.mod a (B-1))) a) (B-1)

theorem makePrefix_spec (B n : ℕ) (f : ℕ → ℕ) (hB : 1 < B)
    (hf : (∑ j ∈ range n, f j) < B-1) :
    makePrefix B n (radixPack B n f) =
      radixPack B n (fun i => ∑ j ∈ range (i+1), f j) := by
  have h := radixPack_remainder B n f hB
  unfold Nat.ModEq at h
  rw [Nat.mod_eq_of_lt hf] at h
  change (B^n * (radixPack B n f % (B-1)) - radixPack B n f) / (B-1) = _
  rw [h]
  symm
  apply Nat.eq_div_of_mul_eq_left (by omega)
  have hb := prefix_radix_balance B n f
  have he : B-1+1 = B := by omega
  have hb' := calc
    radixPack B n (fun i => ∑ j ∈ range (i+1), f j) * (B-1) +
          radixPack B n (fun i => ∑ j ∈ range (i+1), f j) =
        radixPack B n (fun i => ∑ j ∈ range (i+1), f j) * (B-1+1) := by ring
    _ = _ := by rw [he]
  omega

end OMA.S_oeis_a379643

namespace OMA.S_oeis_a379643

def stripe (d g n : ℕ) : ℕ := Nat.mul (progression d n) (ones g)

theorem stripe_bit (d g n j r : ℕ) (hd : 0 < d) (hg : g ≤ d) (hr : r < d) :
    (stripe d g n).testBit (d*j+r) = decide (j < n ∧ r < g) := by
  induction n generalizing j with
  | zero => simp [stripe, ← geom_eq_progression d _ hd, geom]
  | succ n ih =>
    have h₁ : ones g < 2^d := by
      rw [ones_eq]
      have h₂ : 2^g ≤ 2^d := Nat.pow_le_pow_right (by decide) hg
      have h₃ := Nat.two_pow_pos g
      omega
    have h : stripe d g (n+1) = 2^d * stripe d g n + ones g := by
      unfold stripe
      change progression d (n+1) * ones g = 2^d * (progression d n * ones g) + ones g
      simp only [← geom_eq_progression d _ hd, geom, Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
    rw [h, Nat.testBit_two_pow_mul_add _ h₁]
    cases j with
    | zero => simp [hr, ones_eq]
    | succ j =>
      rw [Nat.mul_succ]
      have he : d*j + d + r - d = d*j+r := by omega
      rw [if_neg (by omega), he, ih]
      simp

def bitLayout (d g n a v : ℕ) : Prop :=
  ∀ j r, r < d*g →
    v.testBit (d*g*j+r) = if j < n ∧ r < g then a.testBit (g*j+r) else false

def divideStripe (d g n v : ℕ) : ℕ :=
  let m := stripe (d*(2*g)) g n
  Nat.lor (Nat.land v m) (Nat.shiftLeft (Nat.land (Nat.shiftRight v g) m) (d*g))

theorem divideStripe_layout (d g n a v : ℕ) (hd : 0 < d) (hg : 0 < g)
    (hv : bitLayout d (2*g) n a v) :
    bitLayout d g (2*n) a (divideStripe d g n v) := by
  intro j r hr
  let D := d*g
  let m := stripe (d*(2*g)) g n
  have hdg : g ≤ D := by
    exact Nat.le_mul_of_pos_left _ hd
  have hd' : d*(2*g) = 2*D := by dsimp [D]; ring
  have hD : 0 < D := Nat.mul_pos hd hg
  have hstripe (l u : ℕ) (hu : u < 2*D) :
      m.testBit (2*D*l+u) = decide (l<n ∧ u<g) := by
    dsimp [m]
    simpa only [hd'] using stripe_bit (d*(2*g)) g n l u (by omega) (by omega) (by omega)
  have hread (l u : ℕ) (hu : u < 2*D) :
      v.testBit (2*D*l+u) = if l<n ∧ u<2*g then a.testBit (2*g*l+u) else false := by
    simpa only [hd'] using hv l u (by omega)
  change ((v &&& m) ||| (((v >>> g) &&& m) <<< D)).testBit (D*j+r) = _
  rw [Nat.testBit_lor, Nat.testBit_land, Nat.testBit_shiftLeft,
    Nat.testBit_land, Nat.testBit_shiftRight]
  have hj : j = 2*(j/2) + j%2 := by omega
  by_cases he : j % 2 = 0
  · have hq : D*j+r = 2*D*(j/2)+r := by
      have h : j = 2*(j/2) := by omega
      calc
        D*j+r = D*(2*(j/2))+r := congrArg (fun t => D*t+r) h
        _ = _ := by ring
    rw [hq, hstripe _ _ (by omega)]
    have hright :
        (decide (2*D*(j/2)+r ≥ D) &&
          (v.testBit (g+(2*D*(j/2)+r-D)) && m.testBit (2*D*(j/2)+r-D))) = false := by
      by_cases hz : j/2 = 0
      · simp [hz, show ¬ r ≥ D by omega]
      · have hh : j/2 = j/2-1+1 := by omega
        have he' : 2*D*(j/2)+r-D = 2*D*(j/2-1)+(D+r) := by
          have h := congrArg (fun z => 2*D*z) hh
          rw [Nat.mul_add, Nat.mul_one] at h
          omega
        rw [he', hstripe _ _ (by omega)]
        simp [show ¬ D+r < g by omega]
    rw [hright, Bool.or_false]
    by_cases hu : j/2<n ∧ r<g
    · have hgg : j/2 < n ∧ r < 2*g := ⟨hu.1, by omega⟩
      have hcond : j<2*n ∧ r<g := ⟨by omega, hu.2⟩
      have he' : g*j+r = 2*g*(j/2)+r := by
        calc
          g*j+r = g*(2*(j/2))+r := congrArg (fun t => g*t+r) (by omega)
          _ = _ := by ring
      rw [hread (j/2) r (by omega)]
      simp [hu, hgg, hcond, he']
    · have hcond : ¬ (j<2*n ∧ r<g) := by omega
      simp [hu, hcond]
  · have hj' : j = 2*(j/2)+1 := by omega
    have hq : D*j+r = 2*D*(j/2)+(D+r) := by
      calc
        D*j+r = D*(2*(j/2)+1)+r := congrArg (fun t => D*t+r) hj'
        _ = _ := by ring
    have hge : D ≤ 2*D*(j/2)+(D+r) := by omega
    have hsub : 2*D*(j/2)+(D+r)-D = 2*D*(j/2)+r := by omega
    have hz : ¬ D+r<g := by omega
    rw [hq, hstripe _ _ (by omega), hsub, hstripe _ _ (by omega)]
    simp only [hz, and_false, decide_false, Bool.and_false, Bool.false_or, hge, decide_true,
      Bool.true_and]
    by_cases hu : j/2<n ∧ r<g
    · have hgg : j/2 < n ∧ r+g < 2*g := ⟨hu.1, by omega⟩
      have ht : r+g < 2*D := by omega
      have hcond : j<2*n ∧ r<g := ⟨by omega, hu.2⟩
      have he' : g*j+r = 2*g*(j/2)+(r+g) := by
        calc
          g*j+r = g*(2*(j/2)+1)+r := congrArg (fun t => g*t+r) hj'
          _ = _ := by ring
      rw [show g+(2*D*(j/2)+r) = 2*D*(j/2)+(r+g) by omega, hread _ _ ht]
      simp [hgg, hu, hcond, he']
    · have hcond : ¬ (j<2*n ∧ r<g) := by omega
      simp [hu, hcond]

def dilate (d : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, v => v
  | k+1, n, v => dilate d k (2*n) (divideStripe d (Nat.shiftLeft 1 k) n v)

theorem dilate_layout (d k n a v : ℕ) (hd : 0 < d)
    (hv : bitLayout d (2^k) n a v) :
    bitLayout d 1 (2^k*n) a (dilate d k n v) := by
  induction k generalizing v n with
  | zero => simpa [dilate] using hv
  | succ k ih =>
    rw [pow_succ, Nat.mul_comm (2^k) 2] at hv ⊢
    rw [dilate]
    have hshift : Nat.shiftLeft 1 k = 2^k := by
      change (1 <<< k) = _
      simp [Nat.shiftLeft_eq]
    rw [hshift]
    simpa only [Nat.mul_assoc, Nat.mul_comm 2 (2^k)] using
      ih (2*n) (divideStripe d (2^k) n v)
        (divideStripe_layout d (2^k) n a v hd (Nat.two_pow_pos _) hv)

theorem dilate_from_bits (d k a : ℕ) (hd : 0 < d) (ha : a < 2^(2^k)) :
    bitLayout d 1 (2^k) a (dilate d k 1 a) := by
  have hinit : bitLayout d (2^k) 1 a a := by
    intro j r hr
    cases j with
    | zero =>
      by_cases h : r < 2^k
      · simp [h]
      · have hpow : 2^(2^k) ≤ 2^r := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt h)
        simpa [h] using Nat.testBit_lt_two_pow (ha.trans_le hpow)
    | succ j =>
      have h : 2^k ≤ d*2^k*(j+1)+r := by
        have h₁ : 2^k ≤ d*2^k := Nat.le_mul_of_pos_left _ hd
        have h₂ : d*2^k ≤ d*2^k*(j+1) := Nat.le_mul_of_pos_right _ (by omega)
        omega
      have hpow : 2^(2^k) ≤ 2^(d*2^k*(j+1)+r) := Nat.pow_le_pow_right (by decide) h
      simpa using Nat.testBit_lt_two_pow (ha.trans_le hpow)
  simpa using dilate_layout d k 1 a a hd hinit

end OMA.S_oeis_a379643

namespace OMA.S_oeis_a379643

theorem radixPack_bound (B n : ℕ) (f : ℕ → ℕ) (hf : ∀ j < n, f j < B) :
    radixPack B n f < B^n := by
  induction n with
  | zero => simp [radixPack]
  | succ n ih =>
    have ih' := ih (fun j hj => hf j (by omega))
    have hn := hf n (by omega)
    calc
      radixPack B (n+1) f = radixPack B n f + f n * B^n := radixPack_succ B n f
      _ < (f n + 1) * B^n := by rw [Nat.add_mul, Nat.one_mul]; omega
      _ ≤ B^(n+1) := by
        rw [pow_succ, Nat.mul_comm]
        exact Nat.mul_le_mul_left (B^n) hn

theorem radixPack_bit (d n j r : ℕ) (f : ℕ → ℕ)
    (hr : r < d) (hf : ∀ j < n, f j < 2^d) :
    (radixPack (2^d) n f).testBit (d*j+r) =
      if j < n then (f j).testBit r else false := by
  by_cases hj : j < n
  · rw [if_pos hj, Nat.add_comm, Nat.testBit_add, pow_mul,
      ← radixPack_digit (2^d) n j f (Nat.two_pow_pos _) hj hf, Nat.testBit_mod_two_pow]
    have ht : (radixPack (2^d) n f / (2^d)^j % 2^d).testBit r =
        (radixPack (2^d) n f / (2^d)^j).testBit r := by simp [hr]
    simp [hr]
  · rw [if_neg hj]
    apply Nat.testBit_lt_two_pow
    have hpack := radixPack_bound (2^d) n f hf
    rw [← pow_mul] at hpack
    have hmul := Nat.mul_le_mul_left d (show n ≤ j by omega)
    exact hpack.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

theorem radixPack_bits (d k a : ℕ) (hd : 0 < d) (ha : a < 2^(2^k)) :
    dilate d k 1 a = radixPack (2^d) (2^k) (fun j => (a.testBit j).toNat) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hq : d*(i/d)+(i%d) = i := by
    have h := Nat.mod_add_div i d
    omega
  have hl := dilate_from_bits d k a hd ha (i/d) (i%d) (by simpa using Nat.mod_lt i hd)
  simp only [Nat.mul_one, one_mul, hq] at hl
  rw [hl]
  conv_rhs => rw [← hq]
  rw [radixPack_bit d (2^k) _ _ _ (Nat.mod_lt _ hd)]
  · by_cases h : i/d < 2^k
    · by_cases hr : i%d = 0
      · cases hb : a.testBit (i/d) <;> simp [h, hr, hb]
      · cases hb : a.testBit (i/d) <;> simp [h, hb, show ¬ i%d < 1 by omega, hr,
          show (1 : ℕ).testBit (i%d) = false by
            apply Nat.testBit_lt_two_pow
            exact one_lt_pow₀ (by decide) hr]
    · simp [h]
  · intro j hj
    cases a.testBit j
    · exact Nat.two_pow_pos _
    · exact one_lt_pow₀ (by decide) (Nat.ne_of_gt hd)

end OMA.S_oeis_a379643

namespace OMA.S_oeis_a379643

open Finset

def maskRankTable (d k a : ℕ) : ℕ :=
  let a' := Nat.land a (ones (Nat.shiftLeft 1 k))
  makePrefix (Nat.shiftLeft 1 d) (Nat.shiftLeft 1 k) (dilate d k 1 a')

def readDigit (d a i : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight a (Nat.mul d i)) (ones d)

theorem readDigit_eq (d a i : ℕ) :
    readDigit d a i = (a / 2^(d*i)) % 2^d := by
  change (a >>> (d*i)) &&& ones d = _
  rw [Nat.shiftRight_eq_div_pow, ones_eq, Nat.and_two_pow_sub_one_eq_mod]

theorem trim_bits_lt (a w : ℕ) : a &&& ones w < 2^w := by
  rw [ones_eq, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem rank_le (a n : ℕ) : (∑ j ∈ range n, (a.testBit j).toNat) ≤ n := by
  calc
    (∑ j ∈ range n, (a.testBit j).toNat) ≤ ∑ _ ∈ range n, (1 : ℕ) :=
      sum_le_sum fun j _ => by cases a.testBit j <;> decide
    _ = n := by simp

theorem maskRankTable_spec (d k a i : ℕ)
    (hd : 2^k < 2^d - 1) (hi : i < 2^k) :
    readDigit d (maskRankTable d k a) i = ∑ j ∈ range (i+1), (a.testBit j).toNat := by
  have hd' : 0 < d := by
    by_contra! h
    have h₀ : d = 0 := by omega
    simp [h₀] at hd
  have hbase : 1 < 2^d := one_lt_pow₀ (by decide) (by omega)
  let M := a &&& ones (2^k)
  let f := fun j : ℕ => (M.testBit j).toNat
  have hm := trim_bits_lt a (2^k)
  have hshift (x : ℕ) : Nat.shiftLeft 1 x = 2^x := by
    change (1 <<< x) = _
    simp [Nat.shiftLeft_eq]
  have htable : maskRankTable d k a = makePrefix (2^d) (2^k) (dilate d k 1 M) := by
    unfold maskRankTable
    rw [hshift, hshift]; rfl
  rw [htable, radixPack_bits d k M hd' hm, makePrefix_spec _ _ f hbase]
  · rw [readDigit_eq, pow_mul, radixPack_digit _ _ i _ (Nat.two_pow_pos _) hi]
    · apply sum_congr rfl
      intro j hj
      have hji := mem_range.mp hj
      have hj' : j < 2^k := by omega
      simp [f, M, ones_eq, Nat.testBit_land, hj']
    · intro j hj
      change (∑ z ∈ range (j+1), (M.testBit z).toNat) < 2^d
      exact ((rank_le M (j+1)).trans hj).trans_lt (hd.trans_le (Nat.sub_le _ _))
  · exact (rank_le M (2^k)).trans_lt hd

def maskPositive (b : Bool) (L k a : ℕ) : ℕ :=
  let period := progression 4 (Nat.add (Nat.div (Nat.shiftLeft 1 k) 4) 1)
  let s₁ := Nat.shiftLeft period (Nat.mod (4 - L%4) 4)
  let s₂ := Nat.shiftLeft period (Nat.mod ((if b then 5 else 7) - L%4) 4)
  Nat.land a (Nat.lor s₁ s₂)

theorem phase_four (L i r : ℕ) (hr : r < 4) :
    (L+i)%4 = r ↔ i%4 = (4+r-L%4)%4 := by omega

theorem fourthMask (L i r W : ℕ) (hi : i < W) (hr : r < 4) :
    (progression 4 (W/4+1) <<< ((4+r-L%4)%4)).testBit i = decide ((L+i)%4=r) := by
  let s := (4+r-L%4)%4
  rw [Nat.testBit_shiftLeft, testBit_progression _ _ _ (by decide)]
  have hm := phase_four L i r hr
  change (decide (i ≥ s) && decide (4 ∣ i-s ∧ i-s < 4*(W/4+1))) = decide ((L+i)%4=r)
  have hs : s < 4 := Nat.mod_lt _ (by decide)
  have ht : i-s < 4*(W/4+1) := by omega
  by_cases h : s ≤ i
  · have hd : 4 ∣ i-s ↔ i%4=s := by rw [Nat.dvd_iff_mod_eq_zero]; omega
    simp [h, ht, hd, hm, s]
  · have h' : i%4 ≠ s := by omega
    simp [h, hm, h', s]

theorem maskPositive_bit (b : Bool) (L k a i : ℕ) (hi : i < 2^k) :
    (maskPositive b L k a).testBit i =
      (a.testBit i && decide (raceWeight b (oddIndex (L+i)) = 1)) := by
  have hshift : Nat.shiftLeft 1 k = 2^k := by
    change (1 <<< k) = 2^k
    simp [Nat.shiftLeft_eq]
  have hp (b : Bool) : raceWeight b (oddIndex (L+i)) = 1 ↔
      (L+i)%4=0 ∨ (L+i)%4=(if b then 1 else 3) := by
    have hr := Nat.mod_lt (L+i) (by decide : 0<4)
    have h' : (oddIndex (L+i))%8=2*((L+i)%4)+1 := by unfold oddIndex; omega
    unfold raceWeight
    rw [h']
    interval_cases (L+i)%4 <;> cases b <;> decide
  unfold maskPositive
  rw [hshift]
  cases b
  · change (a &&& ((progression 4 (2^k/4+1) <<< ((4+0-L%4)%4)) |||
        (progression 4 (2^k/4+1) <<< ((4+3-L%4)%4)))).testBit i = _
    rw [Nat.testBit_land, Nat.testBit_lor, fourthMask _ _ _ _ hi (by decide),
      fourthMask _ _ _ _ hi (by decide)]
    simp [hp, Bool.decide_or]
  · change (a &&& ((progression 4 (2^k/4+1) <<< ((4+0-L%4)%4)) |||
        (progression 4 (2^k/4+1) <<< ((4+1-L%4)%4)))).testBit i = _
    rw [Nat.testBit_land, Nat.testBit_lor, fourthMask _ _ _ _ hi (by decide),
      fourthMask _ _ _ _ hi (by decide)]
    simp [hp, Bool.decide_or]

end OMA.S_oeis_a379643

namespace OMA.S_oeis_a379643

open Finset

theorem radixPack_pairs (w n : ℕ) (f : ℕ → ℕ) :
    radixPack (2^w) (2*n) f =
      radixPack (2^(2*w)) n (fun j => f (2*j) + 2^w * f (2*j+1)) := by
  induction n with
  | zero => simp [radixPack]
  | succ n ih =>
    rw [show 2*(n+1) = (2*n+1)+1 by omega, radixPack_succ, radixPack_succ, radixPack_succ, ih]
    rw [pow_succ, ← pow_mul, ← pow_mul]
    rw [show w*(2*n) = 2*w*n by ring]
    ring

theorem radixPack_add (B n : ℕ) (f g : ℕ → ℕ) :
    radixPack B n f + radixPack B n g = radixPack B n (fun j => f j + g j) := by
  simp only [radixPack, ← sum_add_distrib, add_mul]

def popStage (w n a : ℕ) : ℕ :=
  let m := stripe (Nat.mul 2 w) w n
  Nat.add (Nat.land a m) (Nat.land (Nat.shiftRight a w) m)

theorem popStage_spec (w n : ℕ) (f : ℕ → ℕ) (hw : 0 < w)
    (hf : ∀ j < 2*n, f j < 2^w) :
    popStage w n (radixPack (2^w) (2*n) f) =
      radixPack (2^(2*w)) n (fun j => f (2*j) + f (2*j+1)) := by
  let F := fun j => f (2*j) + 2^w*f (2*j+1)
  let A := radixPack (2^(2*w)) n F
  let m := stripe (2*w) w n
  have hF (j : ℕ) (hj : j<n) : F j < 2^(2*w) := by
    dsimp [F]
    have he := hf (2*j) (by omega)
    have ho := hf (2*j+1) (by omega)
    have hu := Nat.mul_le_mul_left (2^w) ho
    rw [Nat.mul_succ] at hu
    rw [Nat.mul_comm 2 w, pow_mul, pow_two]
    omega
  have hbit (j r : ℕ) (hr : r < 2*w) :
      A.testBit (2*w*j+r) = if j<n then (F j).testBit r else false :=
    radixPack_bit _ _ _ _ _ hr hF
  have hm (j r : ℕ) (hr : r < 2*w) :
      m.testBit (2*w*j+r) = decide (j<n ∧ r<w) :=
    stripe_bit _ _ _ _ _ (by omega) (by omega) hr
  have hh : 2^w ≤ 2^(2*w) := Nat.pow_le_pow_right (by decide) (by omega)
  have hleft : A &&& m = radixPack (2^(2*w)) n (fun j => f (2*j)) := by
    apply Nat.eq_of_testBit_eq
    intro i
    let j := i/(2*w)
    let r := i%(2*w)
    have hr : r<2*w := Nat.mod_lt _ (by omega)
    have he : 2*w*j+r=i := (Nat.add_comm ..).trans (Nat.mod_add_div ..)
    rw [← he, Nat.testBit_land, hbit j r hr, hm j r hr, radixPack_bit _ _ _ _ _ hr]
    · by_cases hj : j < n
      · have hl := hf (2*j) (by omega)
        have h := Nat.testBit_two_pow_mul_add (f (2*j+1)) hl r
        have he' : F j = 2^w * f (2*j+1) + f (2*j) := by simp [F, Nat.add_comm]
        rw [he', h]
        by_cases hr' : r < w
        · simp [hj, hr']
        · have hfz : (f (2*j)).testBit r = false := Nat.testBit_lt_two_pow
            (hl.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hr')))
          simp [hj, hr', hfz]
      · simp [hj]
    · exact fun j hj => (hf _ (by omega)).trans_le hh
  have hright : (A >>> w) &&& m = radixPack (2^(2*w)) n (fun j => f (2*j+1)) := by
    apply Nat.eq_of_testBit_eq
    intro i
    let j := i/(2*w)
    let r := i%(2*w)
    have hr : r<2*w := Nat.mod_lt _ (by omega)
    have he : 2*w*j+r=i := (Nat.add_comm ..).trans (Nat.mod_add_div ..)
    rw [← he, Nat.testBit_land, Nat.testBit_shiftRight, hm j r hr, radixPack_bit _ _ _ _ _ hr]
    · by_cases hj : j < n
      · have hl := hf (2*j) (by omega)
        have ho := hf (2*j+1) (by omega)
        by_cases hr' : r < w
        · have h := Nat.testBit_two_pow_mul_add (f (2*j+1)) hl (r+w)
          have he' : F j = 2^w * f (2*j+1) + f (2*j) := by simp [F, Nat.add_comm]
          rw [show w+(2*w*j+r)=2*w*j+(r+w) by omega,
            hbit j (r+w) (by omega), he', h]
          simp [hj, hr', show ¬r+w<w by omega]
        · have hfz : (f (2*j+1)).testBit r = false := Nat.testBit_lt_two_pow
            (ho.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hr')))
          simp [hj, hr', hfz]
      · simp [hj]
    · exact fun j hj => (hf _ (by omega)).trans_le hh
  rw [radixPack_pairs]
  change (A &&& m) + ((A >>> w) &&& m) = _
  rw [hleft, hright, radixPack_add]

end OMA.S_oeis_a379643

namespace OMA.S_oeis_a379643

def encodeList (d : ℕ) : List ℕ → ℕ
  | [] => 0
  | q::qs => Nat.add q (Nat.shiftLeft (encodeList d qs) d)

theorem encodeList_cons (d q : ℕ) (qs : List ℕ) :
    encodeList d (q::qs) = q + 2^d * encodeList d qs := by
  change q + (encodeList d qs <<< d) = _
  rw [Nat.shiftLeft_eq, Nat.mul_comm (encodeList d qs)]

theorem encodeList_tail (d q : ℕ) (qs : List ℕ) (hq : q < 2^d) :
    Nat.shiftRight (encodeList d (q::qs)) d = encodeList d qs := by
  change (encodeList d (q::qs) >>> d) = _
  rw [Nat.shiftRight_eq_div_pow, encodeList_cons,
    Nat.add_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hq, Nat.add_zero]

theorem encodeList_head (d q : ℕ) (qs : List ℕ) (hq : q < 2^d) :
    Nat.land (encodeList d (q::qs)) (ones d) = q := by
  change (encodeList d (q::qs) &&& ones d) = _
  rw [ones_eq, Nat.and_two_pow_sub_one_eq_mod, encodeList_cons, Nat.add_comm, Nat.mul_add_mod_self_left,
    Nat.mod_eq_of_lt hq]

theorem encodeList_drop (d i : ℕ) (qs : List ℕ) (hq : ∀ q ∈ qs, q < 2^d) :
    Nat.shiftRight (encodeList d qs) (d*i) = encodeList d (qs.drop i) := by
  induction i generalizing qs with
  | zero => change (encodeList d qs >>> (d*0)) = _; simp
  | succ i ih =>
    cases qs with
    | nil => simp [encodeList]
    | cons q qs =>
      change (encodeList d (q::qs) >>> (d*(i+1))) = _
      rw [Nat.mul_succ, Nat.add_comm, Nat.shiftRight_add]
      change Nat.shiftRight (Nat.shiftRight (encodeList d (q::qs)) d) (d*i) = _
      rw [encodeList_tail d q qs (hq _ (by simp)), ih qs (fun a ha => hq a (List.mem_cons_of_mem _ ha))]
      rfl

def foldPacked {α : Type} (d : ℕ) (f : α → ℕ → α) : ℕ → ℕ → α → α
  | 0, _, acc => acc
  | n+1, a, acc =>
    foldPacked d f n (Nat.shiftRight a d) (f acc (Nat.land a (ones d)))

theorem foldPacked_spec {α : Type} (d : ℕ) (f : α → ℕ → α) (n : ℕ) (qs : List ℕ)
    (hq : ∀ q ∈ qs, q < 2^d) (hn : n ≤ qs.length) (acc : α) :
    foldPacked d f n (encodeList d qs) acc = (qs.take n).foldl f acc := by
  induction n generalizing qs acc with
  | zero => simp [foldPacked]
  | succ n ih =>
    cases qs with
    | nil => simp at hn
    | cons q qs =>
      rw [foldPacked, encodeList_head d q qs (hq _ (by simp)),
        encodeList_tail d q qs (hq _ (by simp)), ih]
      · rfl
      · exact fun a ha => hq a (List.mem_cons_of_mem _ ha)
      · simpa using hn

theorem foldPacked_slice {α : Type} (d : ℕ) (f : α → ℕ → α) (i n : ℕ) (qs : List ℕ)
    (hq : ∀ q ∈ qs, q < 2^d) (hn : i+n ≤ qs.length) (acc : α) :
    foldPacked d f n (Nat.shiftRight (encodeList d qs) (d*i)) acc =
      ((qs.drop i).take n).foldl f acc := by
  rw [encodeList_drop d i qs hq, foldPacked_spec d f n (qs.drop i)]
  · intro q hq'
    exact hq q (List.mem_of_mem_drop hq')
  · rw [List.length_drop]
    omega

def accumulatePacked (r L z table : ℕ) (acc q : ℕ) : ℕ :=
  let t := Nat.div z q
  let index := Nat.sub (Nat.shiftRight (Nat.sub t 1) 1) L
  Nat.add acc (readDigit r table index)

theorem packedRow_sum (d r L z table i n : ℕ) (qs : List ℕ)
    (hq : ∀ q ∈ qs, q < 2^d) (hn : i+n ≤ qs.length) :
    foldPacked d (accumulatePacked r L z table) n (Nat.shiftRight (encodeList d qs) (d*i)) 0 =
      (((qs.drop i).take n).map fun q =>
        readDigit r table (((z/q-1)/2)-L)).sum := by
  rw [foldPacked_slice d _ _ _ _ hq hn]
  generalize ((qs.drop i).take n) = ps
  have h (ps : List ℕ) (acc : ℕ) :
      ps.foldl (accumulatePacked r L z table) acc = acc +
        (ps.map (fun q => readDigit r table (((z/q-1)/2)-L))).sum := by
    induction ps generalizing acc with
    | nil => simp
    | cons q ps ih =>
      rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
      have ht : accumulatePacked r L z table acc q =
          acc + readDigit r table (((z/q-1)/2)-L) := by
        change acc + readDigit r table ((((z/q-1) >>> 1))-L) = _
        rw [Nat.shiftRight_eq_div_pow]
      rw [ht, Nat.add_assoc]
  simpa using h ps 0

end OMA.S_oeis_a379643

namespace OMA.S_oeis_a379643




def baseRankFromBits (a : ℕ) : ℕ :=
  Nat.land (Nat.shiftLeft (maskRankTable 16 14 a) 16) (ones (16*8720))

def baseGroupBits (r : ℕ) : ℕ :=
  Nat.land (natListMask basePrimes) (Nat.shiftLeft (progression 4 4096) (r/2))

def baseGroupRow (r : ℕ) : ℕ × ℕ × ℕ :=
  (r, encodeList 16 (basePrimes.filter (fun q => q % 8 == r)),
   baseRankFromBits (baseGroupBits r))

theorem readDigit_trim_high (d w n a : ℕ) (hn : d*(n+1) ≤ w) :
    readDigit d (Nat.land a (ones w)) n = readDigit d a n := by
  apply Nat.eq_of_testBit_eq
  intro i
  change ((((a &&& ones w) >>> (d*n)) &&& ones d).testBit i) =
    (((a >>> (d*n)) &&& ones d).testBit i)
  by_cases hi : i < d
  · have hw : d*n+i < w := by rw [Nat.mul_succ] at hn; omega
    simp [Nat.testBit_shiftRight, ones_eq, hi, hw]
  · simp [Nat.testBit_shiftRight, ones_eq, hi]

theorem readDigit_shift_lane (d n a : ℕ) :
    readDigit d (Nat.shiftLeft a d) (n+1) = readDigit d a n := by
  change ((a <<< d) >>> (d*(n+1))) &&& ones d = (a >>> (d*n)) &&& ones d
  rw [Nat.mul_succ, Nat.add_comm (d*n), Nat.shiftRight_add, Nat.shiftLeft_shiftRight]

open Finset in
theorem baseRankFromBits_spec (a n : ℕ) (hn : n ≤ 8719) :
    readDigit 16 (baseRankFromBits a) n = ∑ i ∈ range n, (a.testBit i).toNat := by
  unfold baseRankFromBits
  rw [readDigit_trim_high _ _ _ _ (by omega)]
  cases n with
  | zero =>
    simp only [range_zero, sum_empty]
    rw [readDigit_eq, Nat.mul_zero, pow_zero, Nat.div_one]
    simp [Nat.shiftLeft_eq, Nat.pow_succ]
  | succ n =>
    rw [readDigit_shift_lane, maskRankTable_spec 16 14 a n (by decide) (by omega)]

def qTbl : Nat := eval% (encodeList 16 basePrimes)
def hTbl : Nat := eval% (baseRankFromBits (natListMask basePrimes))
def groups : List (Nat × Nat × Nat) := eval% ([1,3,5,7].map baseGroupRow)
def negSmall : Nat := eval% (Nat.land sqMaskValue signMaskValue)
def smallMasks : List (Nat × Nat) := eval% ((sievePrimes 132).map fun p => (p,smallCofactorBits p))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def baseAllPacked_data : qTbl = encodeList 16 basePrimes := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def baseAllRank_data : hTbl = baseRankFromBits (natListMask basePrimes) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def baseGroupRows_data : groups = [1,3,5,7].map baseGroupRow := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def smallCofactorMasks_data :
    smallMasks = (sievePrimes 132).map fun p => (p,smallCofactorBits p) := by decide +kernel

def smallCofactorSigns_data :
    negSmall = Nat.land sqMaskValue signMaskValue := by decide +kernel

end OMA.S_oeis_a379643


namespace OMA.S_oeis_a379643

def axisRoughBefore (p L w : ℕ) : ℕ :=
  (sievePrimes (p-1)).foldl (looseSieveStep L w) (ones w)

theorem axisRoughBefore_bit (p L w i : ℕ) (hp : p-1 ≤ 17437) (hi : i < w) :
    (axisRoughBefore p L w).testBit i = true ↔ beforePivot p (oddIndex (L+i)) := by
  rw [axisRoughBefore, looseSieve_foldl_bit _ _ _ _ _ hi
    (fun q hq => ((sievePrimes_spec q (p-1) hp).mp hq).2.1)]
  simp only [ones_eq, Nat.testBit_two_pow_sub_one, hi, decide_true, true_and, beforePivot]
  constructor
  · intro h q hq
    have hq' := mem_racePrimes.mp hq
    rcases hq'.2.eq_two_or_odd' with he | ho
    · have hh : oddIndex (L+i) % 2 = 1 := by unfold oddIndex; omega
      simp [he, Nat.dvd_iff_mod_eq_zero, hh]
    · exact h q ((sievePrimes_spec q (p-1) hp).mpr ⟨hq'.2, Nat.odd_iff.mp ho, hq'.1⟩)
  · intro h q hq
    have hq' := (sievePrimes_spec q (p-1) hp).mp hq
    exact h q (mem_racePrimes.mpr ⟨hq'.2.2,hq'.1⟩)

theorem raceWeight_odd_cases (b : Bool) (n : ℕ) (ho : n%2 = 1) :
    raceWeight b n = if raceWeight b n = 1 then 1 else -1 := by
  unfold raceWeight
  have h : n%8 < 8 := Nat.mod_lt _ (by decide)
  have ho' : (n%8)%2 = 1 := by omega
  interval_cases n%8 <;> norm_num at ho' <;> cases b <;> decide

end OMA.S_oeis_a379643

namespace OMA.S_oeis_a379643

open Finset

def exactStrike (l w p stripe : Nat) : Nat :=
  let sq := Nat.div (Nat.mul p p) 2
  let off := if sq ≤ l then phase l p else Nat.sub sq l
  if off < w then Nat.shiftLeft stripe off else 0

def strideFor (w p : Nat) : Nat :=
  progression p (Nat.add (Nat.div w p) 1)

def takeBase (h : ℕ) : List ℕ :=
  basePrimes.takeWhile (fun p => decide (p*p ≤ h))

def nativeMask (l w : Nat) : Nat :=
  let mask := ones w
  let marked := (takeBase (2*(l+w))).foldl
    (fun a p => Nat.lor a (exactStrike l w p (strideFor w p))) (if l = 0 then 1 else 0)
  Nat.xor mask (Nat.land mask marked)

theorem oddIndex_sq (p : ℕ) (hp : p % 2 = 1) :
    oddIndex (p*p/2) = p*p := by
  have hm : p*p % 2 = 1 := by rw [Nat.mul_mod, hp]
  unfold oddIndex
  omega

theorem exactStrike_bit (l w p i : ℕ) (hp : p%2 = 1) (hi : i < w) :
    (exactStrike l w p (strideFor w p)).testBit i =
      decide (p*p ≤ oddIndex (l+i) ∧ p ∣ oddIndex (l+i)) := by
  let sq := p*p/2
  have he : oddIndex sq = p*p := oddIndex_sq p hp
  have hmono {a b : ℕ} : oddIndex a ≤ oddIndex b ↔ a ≤ b := by unfold oddIndex; omega
  change (if (if sq ≤ l then phase l p else sq-l) < w
    then strideFor w p <<< (if sq ≤ l then phase l p else sq-l) else 0).testBit i = _
  simp only [← he, hmono]
  by_cases h : sq ≤ l
  · simp only [if_pos h, h.trans (Nat.le_add_right _ _), true_and]
    by_cases hph : phase l p < w
    · rw [if_pos hph]
      exact testBit_strikeMask l w p i hi hp
    · simp only [if_neg hph, Nat.zero_testBit, phase_spec l p i hp, Bool.false_eq, decide_eq_false_iff_not]
      exact fun eq => (not_lt.mp hph).not_gt (eq ▸ (Nat.mod_le i p).trans_lt hi)
  · rw [if_neg h]
    by_cases hlo : sq ≤ l+i
    · have hoff : sq-l ≤ i := by omega
      simp only [if_pos (hoff.trans_lt hi), hlo, true_and, Nat.testBit_shiftLeft, hoff, decide_true, Bool.true_and]
      change (progression p (w/p+1)).testBit (i-(sq-l)) = _
      rw [testBit_progression _ _ _ (by omega)]
      have hbig : i-(sq-l) < p*(w/p+1) := by
        have hrem := Nat.mod_lt w (show 0 < p by omega)
        have hsum := Nat.mod_add_div w p
        rw [Nat.mul_succ]
        omega
      simp only [hbig, and_true]
      have hidx : l+i = sq+(i-(sq-l)) := by omega
      have hd (j : ℕ) : p ∣ oddIndex (sq+j) ↔ p ∣ j := by
        have ho : oddIndex (sq+j) = p*p + 2*j := by unfold oddIndex at he ⊢; omega
        have hone : p.Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hp)
        rw [ho, Nat.dvd_add_right (dvd_mul_right p p)]
        exact ⟨hone.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h 2⟩
      simp only [hidx, hd]
    · have hoff : ¬ sq-l ≤ i := by omega
      simp only [hlo, false_and]
      split
      · simp [Nat.testBit_shiftLeft, hoff]
      · simp

theorem takeBase_spec (p h : ℕ) :
    p ∈ takeBase h ↔ p.Prime ∧ p%2=1 ∧ p ≤ 17437 ∧ p*p ≤ h := by
  rw [takeBase, takeWhile_eq_filter_of_downward _ _ (List.isChain_iff_pairwise.mp basePrimes_chain)]
  · simp only [List.mem_filter, decide_eq_true_eq, basePrimes_spec, and_assoc]
  · intro a b hab hb
    exact decide_eq_true (le_trans (Nat.mul_le_mul hab hab) (of_decide_eq_true hb))

theorem marked_bit (l w i : ℕ) (ps : List ℕ) (a : ℕ)
    (hi : i < w) (hp : ∀ p ∈ ps, p%2=1) :
    (ps.foldl (fun a p => Nat.lor a (exactStrike l w p (strideFor w p))) a).testBit i = true ↔
      a.testBit i = true ∨ ∃ p ∈ ps, p*p ≤ oddIndex (l+i) ∧ p ∣ oddIndex (l+i) := by
  induction ps generalizing a with
  | nil => simp
  | cons p ps ih =>
    rw [List.foldl_cons, ih _ (fun q hq => hp q (List.mem_cons_of_mem _ hq))]
    change ((a ||| exactStrike l w p (strideFor w p)).testBit i = true ∨ _) ↔ _
    rw [Nat.testBit_lor, exactStrike_bit _ _ _ _ (hp p (by simp)) hi]
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
    aesop

theorem nativeMask_bit (l w i : ℕ) (hi : i < w) (hbound : 2*(l+w) < 17438^2) :
    (nativeMask l w).testBit i = true ↔ (oddIndex (l+i)).Prime := by
  let n := oddIndex (l+i)
  have hn : 0 < n := by unfold n oddIndex; omega
  have hu : n ≤ 2*(l+w) := by unfold n oddIndex; omega
  have ho : n%2=1 := by unfold n oddIndex; omega
  have hmask : (ones w).testBit i = true := by simp [ones_eq, hi]
  have hstart : (if l = 0 then (1 : ℕ) else 0).testBit i = true ↔ n=1 := by
    have hone : (1 : ℕ).testBit i = decide (0=i) := Nat.testBit_two_pow (n := 0) (m := i)
    by_cases hl : l=0 <;> by_cases hii : i=0 <;> simp [hl, hii, hone, n, oddIndex, eq_comm]
  unfold nativeMask
  change (ones w ^^^ (ones w &&& _)).testBit i = true ↔ _
  rw [Nat.testBit_xor, Nat.testBit_land, hmask]
  simp only [Bool.true_and, Bool.true_xor, Bool.not_eq_true']
  rw [← Bool.not_eq_true, marked_bit _ _ _ _ _ hi
    (fun p hp => (takeBase_spec _ _ |>.mp hp).2.1), hstart]
  change ¬ (n=1 ∨ ∃ p ∈ takeBase (2*(l+w)), p*p ≤ n ∧ p ∣ n) ↔ n.Prime
  constructor
  · intro h
    by_contra hnp
    have hne : n ≠ 1 := fun hh => h (Or.inl hh)
    have hprime := Nat.minFac_prime hne
    have hd : n.minFac ∣ n := Nat.minFac_dvd n
    have hmo : n.minFac%2=1 := by
      rcases hprime.eq_two_or_odd' with ht | ht
      · rw [ht, Nat.dvd_iff_mod_eq_zero, ho] at hd
        contradiction
      · exact Nat.odd_iff.mp ht
    have hs : n.minFac*n.minFac ≤ n := by
      simpa [pow_two] using Nat.minFac_sq_le_self hn hnp
    have hm : n.minFac ≤ 17437 := by
      by_contra! hb
      have hbig := Nat.mul_le_mul (show 17438 ≤ n.minFac by omega)
        (show 17438 ≤ n.minFac by omega)
      have := hbig.trans (hs.trans hu)
      omega
    exact h (Or.inr ⟨n.minFac, (takeBase_spec _ _).mpr ⟨hprime,hmo,hm,hs.trans hu⟩,hs,hd⟩)
  · intro h he
    rcases he with h1 | ⟨p,hp,hp2,hd⟩
    · exact h.ne_one h1
    · have hp' := (takeBase_spec _ _).mp hp
      have hp1 := hp'.1.one_lt
      have hpn := (Nat.prime_dvd_prime_iff_eq hp'.1 h).mp hd
      have hpp : p < p*p := by nlinarith
      omega

end OMA.S_oeis_a379643

namespace OMA.S_oeis_a379643

-- This constructor supplies data to eval%. The kernel verifies the resulting mask separately.
def clearBytes (p : ℕ) : ℕ → ℕ → ByteArray → ByteArray
  | 0, _, bytes => bytes
  | n+1, i, bytes =>
    let byte := Nat.shiftRight i 3
    let bit := UInt8.ofNat (Nat.land i 7)
    let flag := (255 : UInt8) ^^^ ((1 : UInt8) <<< bit)
    clearBytes p n (Nat.add i p) (bytes.set! byte (bytes.get! byte &&& flag))

def bytesWord (bytes : ByteArray) : ℕ → ℕ → UInt64
  | 0, _ => 0
  | n+1, i => (bytes.get! i).toUInt64 ||| (bytesWord bytes n (i+1) <<< 8)

def packPrimeWords (bytes : ByteArray) : ℕ → ℕ → ℕ
  | 0, j => (bytesWord bytes 8 (Nat.shiftLeft j 3)).toNat
  | k+1, j =>
    let half := Nat.shiftLeft 1 k
    Nat.lor (packPrimeWords bytes k j)
      (Nat.shiftLeft (packPrimeWords bytes k (Nat.add j half)) (Nat.shiftLeft half 6))

def reifyPrimeBits (l k : ℕ) : ℕ :=
  let w := Nat.shiftLeft 1 k
  let bytes := ByteArray.mk (Array.replicate (Nat.shiftRight w 3) (255 : UInt8))
  let bytes := if l=0 then bytes.set! 0 254 else bytes
  let bytes := (takeBase (2*(l+w))).foldl (fun bytes p =>
    let sq := Nat.div (Nat.mul p p) 2
    let first := if sq≤l then phase l p else Nat.sub sq l
    if first<w then clearBytes p (Nat.add (Nat.div (Nat.sub (w-1) first) p) 1) first bytes
    else bytes) bytes
  packPrimeWords bytes (k-6) 0

end OMA.S_oeis_a379643

namespace OMA.S_oeis_a379643

def stripeData (w : Nat) (ps : List Nat) : List (Nat × Nat) :=
  ps.map (fun p => (p, strideFor w p))

def checkStripes (w : ℕ) : List ℕ → List (ℕ × ℕ) → Bool
  | [], [] => true
  | p::ps, (q,s)::ss =>
    (p == q) && (p != 0) &&
      (Nat.sub (Nat.shiftLeft s p) s == ones (Nat.mul p (Nat.add (Nat.div w p) 1))) &&
      checkStripes w ps ss
  | _, _ => false

theorem checkStripes_eq (w : ℕ) (ps : List ℕ) (ss : List (ℕ × ℕ))
    (h : checkStripes w ps ss=true) : stripeData w ps=ss := by
  induction ps generalizing ss with
  | nil =>
    cases ss with
    | nil => rfl
    | cons s ss => contradiction
  | cons p ps ih =>
    cases ss with
    | nil => contradiction
    | cons s ss =>
      obtain ⟨q,s⟩ := s
      simp only [checkStripes,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at h
      obtain ⟨⟨⟨rfl,hp⟩,hs⟩,ht⟩ := h
      have hb : 0 < 2^p-1 := by
        have hh := Nat.one_lt_two_pow hp
        omega
      have H : s * (2^p-1) = ones (p*(w/p+1)) := by
        change (s <<< p)-s = _ at hs
        rw [Nat.shiftLeft_eq] at hs
        rw [Nat.mul_sub_left_distrib,Nat.mul_one]
        exact hs
      have he : strideFor w p=s := by
        change ones (p*(w/p+1)) / ones p = s
        rw [← H,ones_eq,Nat.mul_div_cancel _ hb]
      simp only [stripeData,List.map_cons,he]
      rw [show List.map (fun p => (p,strideFor w p)) ps = ss from ih _ ht]

inductive SieveTree where
  | group (lower : Nat) (cached : Bool) (data : List (Nat × Nat))
  | fork (a b : SieveTree)

def expandedStripe (p s : ℕ) : ℕ :=
  let period := Nat.mul p (Nat.add (Nat.div 262144 p) 1)
  let pair := Nat.lor s (Nat.shiftLeft s period)
  Nat.lor pair (Nat.shiftLeft pair (Nat.add period period))

def SieveTree.hits (l w : ℕ) : SieveTree → ℕ
  | .group lower cached data =>
    if l+w ≤ lower then 0
    else data.foldl
      (fun a (p,s) => Nat.lor a (exactStrike l w p (if cached then s else expandedStripe p s))) 0
  | .fork a b => Nat.lor (a.hits l w) (b.hits l w)

def primeCache (plan : SieveTree) (l w : ℕ) : ℕ :=
  let m := ones w
  let h := Nat.lor (if l = 0 then 1 else 0) (plan.hits l w)
  Nat.xor m (Nat.land m h)

def SieveTree.pivots : SieveTree → List ℕ
  | .group _ _ data => data.map Prod.fst
  | .fork a b => a.pivots ++ b.pivots

def SieveTree.valid (w : ℕ) : SieveTree → Prop
  | .group lower cached data =>
    ∀ e ∈ data, e.1%2=1 ∧ lower ≤ e.1*e.1/2 ∧
      ∃ v, e.2 = strideFor v e.1 ∧
        if cached then w ≤ v else v = 262144 ∧ w ≤ 1048576
  | .fork a b => a.valid w ∧ b.valid w

theorem stripe_shift_append (p n m : ℕ) (hp : 0 < p) :
    progression p n ||| (progression p m <<< (p*n)) = progression p (n+m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_lor, Nat.testBit_shiftLeft, testBit_progression _ _ _ hp,
    testBit_progression _ _ _ hp, testBit_progression _ _ _ hp, Nat.mul_add]
  let k := p*n
  have hkd : p ∣ k := dvd_mul_right p n
  by_cases hi : k ≤ i
  · have hd : p ∣ i-k ↔ p ∣ i :=
      ⟨fun h => Nat.sub_add_cancel hi ▸ dvd_add h hkd, fun h => Nat.dvd_sub h hkd⟩
    simp [k] at hi
    simp [hi, hd, k, show ¬i < p*n by simpa [k] using Nat.not_lt_of_ge hi,
      show i-p*n < p*m ↔ i < p*n+p*m by omega]
  · have ht : i < p*n := by omega
    simp [show ¬ p*n ≤ i by omega, ht, show i < p*n+p*m by omega]

theorem stripeSpec (w p i : ℕ) (hp : 0 < p) (hi : i < w) :
    (strideFor w p).testBit i = decide (p ∣ i) := by
  unfold strideFor
  rw [testBit_progression _ _ _ hp]
  have hsum := Nat.mod_add_div w p
  have hm := Nat.mod_lt w hp
  have ht : i < p*(w/p+1) := by rw [Nat.mul_succ]; omega
  change _ = decide (p ∣ i)
  simp only [show i < p*(w.div p+1) from ht, and_true]

theorem expandedStripe_spec (w p i : ℕ) (hp : 0 < p) (hi : i < w) (hw : w ≤ 1048576) :
    (expandedStripe p (strideFor 262144 p)).testBit i = decide (p ∣ i) := by
  let n := 262144/p+1
  change ((progression p n ||| (progression p n <<< (p*n))) |||
    ((progression p n ||| (progression p n <<< (p*n))) <<< (p*n+p*n))).testBit i = _
  rw [stripe_shift_append _ _ _ hp, ← Nat.mul_add, stripe_shift_append _ _ _ hp,
    testBit_progression _ _ _ hp]
  have hsum := Nat.mod_add_div 262144 p
  have hm := Nat.mod_lt 262144 hp
  have ht : 262144 < p*n := by dsimp [n]; rw [Nat.mul_succ]; omega
  have hh : i < p*(n+n+(n+n)) := by simp only [Nat.mul_add]; omega
  simp [hh]

theorem exactStrike_agree (l w p a b i : ℕ) (hi : i < w)
    (h : ∀ j < w, a.testBit j = b.testBit j) :
    (exactStrike l w p a).testBit i = (exactStrike l w p b).testBit i := by
  let off := if p*p/2 ≤ l then phase l p else p*p/2-l
  change (if off < w then a <<< off else 0).testBit i =
    (if off < w then b <<< off else 0).testBit i
  by_cases ho : off < w
  · simp only [ho, if_true, Nat.testBit_shiftLeft, h _ ((Nat.sub_le _ _).trans_lt hi)]
  · simp [ho]

theorem cachedBlock_bits (l w i : ℕ) (cached : Bool) (data : List (ℕ × ℕ))
    (a : ℕ) (hi : i < w)
    (hdata : ∀ e ∈ data, e.1%2=1 ∧
      ∃ v, e.2 = strideFor v e.1 ∧ if cached then w ≤ v else v=262144 ∧ w ≤ 1048576) :
    (data.foldl (fun a (p,s) =>
      Nat.lor a (exactStrike l w p (if cached then s else expandedStripe p s))) a).testBit i = true ↔
      a.testBit i = true ∨ ∃ e ∈ data, e.1*e.1 ≤ oddIndex (l+i) ∧ e.1 ∣ oddIndex (l+i) := by
  induction data generalizing a with
  | nil => simp
  | cons e data ih =>
    rw [List.foldl_cons, ih _ (fun e he => hdata e (List.mem_cons_of_mem _ he))]
    obtain ⟨ho,v,hv,hc⟩ := hdata e (by simp)
    have he (j : ℕ) (hj : j < w) :
        (if cached then e.2 else expandedStripe e.1 e.2).testBit j =
          (strideFor w e.1).testBit j := by
      rw [stripeSpec _ _ _ (by omega) hj, hv]
      cases cached
      · simp only [Bool.false_eq_true, if_false] at hc ⊢
        rw [hc.1]
        exact expandedStripe_spec w e.1 j (by omega) hj hc.2
      · simp only [if_true] at hc ⊢
        exact stripeSpec _ _ _ (by omega) (hj.trans_le hc)
    change ((a ||| exactStrike l w e.1
      (if cached then e.2 else expandedStripe e.1 e.2)).testBit i = true ∨ _) ↔ _
    rw [Nat.testBit_lor]
    rw [exactStrike_agree _ _ _ _ _ _ hi he, exactStrike_bit _ _ _ _ ho hi]
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
    aesop

theorem SieveTree.hits_spec (l w i : ℕ) (t : SieveTree) (hi : i < w) (ht : t.valid w) :
    (t.hits l w).testBit i = true ↔
      ∃ p ∈ t.pivots, p*p ≤ oddIndex (l+i) ∧ p ∣ oddIndex (l+i) := by
  induction t with
  | group lo cached data =>
    unfold SieveTree.hits SieveTree.pivots
    by_cases hl : l+w ≤ lo
    · rw [if_pos hl, Nat.zero_testBit]
      simp only [Bool.false_eq_true, false_iff, not_exists, List.mem_map]
      rintro p ⟨⟨e,he,eq⟩,hp,_⟩
      subst p
      have hb := (ht e he).2.1
      unfold oddIndex at hp
      omega
    · rw [if_neg hl, cachedBlock_bits _ _ _ _ _ _ hi
          (fun e he => ⟨(ht e he).1,(ht e he).2.2⟩)]
      simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_map]
      constructor
      · rintro ⟨e,he,hp,hd⟩
        exact ⟨e.1,⟨e,he,rfl⟩,hp,hd⟩
      · rintro ⟨_,⟨e,he,rfl⟩,hp,hd⟩
        exact ⟨e,he,hp,hd⟩
  | fork a b ia ib =>
    change ((a.hits l w ||| b.hits l w).testBit i = true) ↔ _
    rw [Nat.testBit_lor, Bool.or_eq_true, ia ht.1, ib ht.2]
    simp only [SieveTree.pivots, List.mem_append]
    aesop

theorem primeCache_eq (l w : ℕ) (t : SieveTree) (ht : t.valid w) {limit : ℕ}
    (hc : ∀ p, p ∈ t.pivots ↔ p ∈ basePrimes ∧ p*p ≤ limit)
    (hw : 2*(l+w) ≤ limit) :
    primeCache t l w = nativeMask l w := by
  apply Nat.eq_of_testBit_eq
  intro i
  unfold primeCache nativeMask
  change (ones w ^^^ (ones w &&& (_ ||| _))).testBit i =
    (ones w ^^^ (ones w &&& _)).testBit i
  simp only [Nat.testBit_xor, Nat.testBit_land, Nat.testBit_lor]
  by_cases hi : i < w
  · simp only [ones_eq, Nat.testBit_two_pow_sub_one, hi, decide_true, Bool.true_and]
    congr 1
    apply Bool.eq_iff_iff.mpr
    rw [Bool.or_eq_true, SieveTree.hits_spec _ _ _ _ hi ht,
      marked_bit _ _ _ _ _ hi (fun p hp => (takeBase_spec _ _ |>.mp hp).2.1)]
    apply or_congr_right
    constructor
    · rintro ⟨p,hp,hs,hd⟩
      have hbase := basePrimes_spec p |>.mp (hc p |>.mp hp).1
      have hb : p*p ≤ 2*(l+w) := by unfold oddIndex at hs; omega
      exact ⟨p,(takeBase_spec _ _).mpr ⟨hbase.1,hbase.2.1,hbase.2.2,hb⟩,hs,hd⟩
    · rintro ⟨p,hp,hs,hd⟩
      obtain ⟨hpr,ho,hr,hb⟩ := takeBase_spec _ _ |>.mp hp
      exact ⟨p,(hc p).mpr ⟨(basePrimes_spec p).mpr ⟨hpr,ho,hr⟩,hb.trans hw⟩,hs,hd⟩
  · simp [ones_eq, hi]

end OMA.S_oeis_a379643

namespace OMA.S_oeis_a379643

open Finset

def oddCount (n : ℕ) : ℕ := (n+1)/2

def primeTile (b : Bool) (a w : ℕ) : ℤ :=
  ∑ p ∈ racePrimes (2*(a+w)), tileWeight b a w p

theorem primeTile_spec (b : Bool) (a w : ℕ) :
    primeTile b a w = ∑ i ∈ range w,
      if (oddIndex (a+i)).Prime then raceWeight b (oddIndex (a+i)) else 0 := by
  rw [primeTile, tileWeight_sum]
  refine sum_congr rfl fun i hi => ?_
  have hb : oddIndex (a+i) ≤ 2*(a+w) := by
    have := mem_range.mp hi
    unfold oddIndex
    omega
  simp [mem_racePrimes, hb]

theorem primeTile_add (b : Bool) (a w v : ℕ) :
    primeTile b a (w+v) = primeTile b a w + primeTile b (a+w) v := by
  simp only [primeTile_spec, sum_range_add, Nat.add_assoc]

theorem primeTile_zero (b : Bool) (a : ℕ) : primeTile b a 0 = 0 := by
  simp [primeTile_spec]

theorem primeTile_above (b : Bool) (u v : ℕ) :
    primeTile b (oddCount u) (oddCount v-oddCount u) =
      ∑ p ∈ abovePivots v u, raceWeight b p := by
  by_cases huv : oddCount u ≤ oddCount v
  · rw [primeTile_spec, ← show (∑ p ∈ abovePivots v u,
        tileWeight b (oddCount u) (oddCount v-oddCount u) p) =
        ∑ p ∈ abovePivots v u, raceWeight b p from by
      refine sum_congr rfl fun p hp => ?_
      by_cases h : p%2=0
      · simp [tileWeight, weight_even b p h]
      · obtain ⟨⟨hpv,_⟩,hup⟩ := mem_abovePivots _ _ _ |>.mp hp
        have hi : oddCount u ≤ p/2 ∧ p/2 < oddCount u+(oddCount v-oddCount u) := by
          unfold oddCount at *
          omega
        simp [tileWeight, hi],
      tileWeight_sum]
    refine sum_congr rfl fun i hi => ?_
    have hlt := mem_range.mp hi
    have hle : oddIndex (oddCount u+i) ≤ v := by unfold oddCount oddIndex at *; omega
    have hg : u < oddIndex (oddCount u+i) := by unfold oddCount oddIndex; omega
    simp [mem_abovePivots, hle, hg]
  · have he : abovePivots v u = ∅ := by
      ext p
      have hvu : v ≤ u := by unfold oddCount at huv; omega
      simp only [mem_abovePivots, notMem_empty, iff_false]
      omega
    rw [he, sum_empty, Nat.sub_eq_zero_of_le (by omega), primeTile_zero]

def primeWindow (b : Bool) (base t : ℕ) : ℤ :=
  primeTile b base (t-base)

theorem primeWindow_add (b : Bool) (a m n : ℕ) (hm : a ≤ m) (hn : m ≤ n) :
    primeWindow b a n = primeWindow b a m + primeWindow b m n := by
  unfold primeWindow
  rw [show n-a = (m-a)+(n-m) by omega, primeTile_add, Nat.add_sub_cancel' hm]

theorem primeWindow_cut (b : Bool) (a t l w : ℕ) (ha : a ≤ l) :
    primeWindow b a (min (l+w) t) - primeWindow b a (min l t) =
      primeTile b l (min w (t-l)) := by
  by_cases h : t ≤ l
  · simp [min_eq_right h, min_eq_right (h.trans (Nat.le_add_right l w)),
      Nat.sub_eq_zero_of_le h, primeTile_zero]
  · have hl : l ≤ t := by omega
    have hm : l ≤ min (l+w) t := by omega
    rw [min_eq_left hl, primeWindow_add _ _ _ _ ha hm, add_sub_cancel_left]
    unfold primeWindow
    congr 1
    omega

def closedQueries {α : Type*} (s : Finset α) (q : α → ℕ) (f : α → ℤ)
    (pref : ℕ → ℤ) (l w : ℕ) : ℤ :=
  ∑ z ∈ s.filter (fun z => l < q z ∧ q z ≤ l+w), f z * pref (q z)

def openWeight {α : Type*} (s : Finset α) (q : α → ℕ) (f : α → ℤ) (c : ℕ) : ℤ :=
  ∑ z ∈ s.filter (fun z => c < q z), f z

theorem closedQueries_add {α : Type*} (s : Finset α) (q : α → ℕ) (f : α → ℤ)
    (pref : ℕ → ℤ) (l w v : ℕ) :
    closedQueries s q f pref l (w+v) =
      closedQueries s q f pref l w + closedQueries s q f pref (l+w) v := by
  classical
  simp only [closedQueries, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  by_cases ha : l < q z ∧ q z ≤ l+w
  · simp [ha, show l < q z ∧ q z ≤ l+(w+v) by omega,
      show ¬ l+w < q z by omega]
  · by_cases hb : l+w < q z ∧ q z ≤ l+w+v
    · simp [ha,hb,show l < q z ∧ q z ≤ l+(w+v) by omega]
    · simp [ha,hb,show ¬ (l < q z ∧ q z ≤ l+(w+v)) by omega]

theorem queries_window {α : Type*} (b : Bool) (s : Finset α) (q : α → ℕ) (f : α → ℤ)
    (a l w : ℕ) (ha : a ≤ l) :
    (∑ z ∈ s, f z * primeTile b l (min w (q z-l))) =
      closedQueries s q f (primeWindow b a) l w +
        openWeight s q f (l+w) * primeWindow b a (l+w) -
        openWeight s q f l * primeWindow b a l := by
  classical
  simp only [← primeWindow_cut b a _ l w ha]
  unfold closedQueries openWeight
  rw [sum_mul, sum_mul, sum_filter, sum_filter, sum_filter, ← sum_add_distrib,
    ← sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  by_cases hl : q z ≤ l
  · have hh : q z ≤ l+w := by omega
    simp [hl, hh, Nat.not_lt_of_ge, min_eq_right, min_eq_right hl, min_eq_right hh]
  · by_cases hh : q z ≤ l+w
    · have hh' : l < q z := by omega
      simp [hh, hh', min_eq_left hh'.le, min_eq_right hh, Nat.not_lt_of_ge hh, mul_sub]
    · have hh' : l+w < q z := by omega
      have hl' : l < q z := by omega
      simp [hh, hh',hl', min_eq_left hh'.le, min_eq_left hl'.le, mul_sub]

theorem closedQueries_local {α : Type*} (b : Bool) (s : Finset α) (q : α → ℕ) (f : α → ℤ)
    (a l w : ℕ) (ha : a ≤ l) :
    closedQueries s q f (primeWindow b a) l w =
      ∑ z ∈ s.filter (fun z => l < q z ∧ q z ≤ l+w),
        f z * (primeWindow b a l + primeTile b l (q z-l)) := by
  classical
  refine sum_congr rfl fun z hz => ?_
  rw [primeWindow_add _ _ _ _ ha (mem_filter.mp hz).2.1.le]
  rfl

end OMA.S_oeis_a379643

namespace OMA.S_oeis_a379643

open Finset

def denseBase : ℕ := 8719
def denseEnd : ℕ := 4194304
def semiBase : ℕ := 1151328
def lowEnd : ℕ := 16777216
def tileEnd : ℕ := 152039397

def denseLeaves : Finset (ℕ × ℕ) :=
  ((abovePivots cutoffY smallPivotCut).product (abovePivots cutoffY smallPivotCut)).filter
    (fun z => z.1 < z.2)

def denseBound (z : ℕ × ℕ) : ℕ := oddCount (witnessX/(z.1*z.2))
def denseWeight (b : Bool) (z : ℕ × ℕ) : ℤ := raceWeight b (z.1*z.2)

def semiPivots : Finset ℕ := abovePivots witnessX.sqrt cutoffY
def semiBound (p : ℕ) : ℕ := oddCount (witnessX/p)

set_option maxRecDepth 2048 in
theorem denseLeaves_sum (F : ℕ → ℕ → ℤ) :
    (∑ z ∈ denseLeaves, F z.1 z.2) =
      ∑ p ∈ abovePivots cutoffY smallPivotCut, ∑ q ∈ abovePivots cutoffY p, F p q := by
  rw [denseLeaves, sum_filter]
  change (∑ a ∈ (abovePivots cutoffY smallPivotCut) ×ˢ (abovePivots cutoffY smallPivotCut),
    (if a.1 < a.2 then F a.1 a.2 else 0)) = _
  rw [sum_product]
  refine sum_congr rfl fun p hp => ?_
  rw [← sum_filter]
  apply congrArg (fun s : Finset ℕ => ∑ q ∈ s, F p q)
  ext q
  obtain ⟨_,hsp⟩ := (mem_abovePivots _ _ _).mp hp
  simp only [mem_filter, mem_abovePivots]
  exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,hsp.trans h.2⟩,h.2⟩⟩

theorem tileWeight_above (b : Bool) (t lo l w : ℕ) (hl : oddCount lo ≤ l) :
    (∑ n ∈ abovePivots t lo, tileWeight b l w n) =
      primeTile b l (min w (oddCount t-l)) := by
  rw [tileWeight_sum, primeTile_spec]
  have hh : range (min w (oddCount t-l)) = (range w).filter (fun i => oddIndex (l+i) ≤ t) := by
    ext i
    simp only [mem_range, mem_filter]
    unfold oddCount oddIndex
    omega
  rw [hh, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  have hlo : lo < oddIndex (l+i) := by unfold oddCount oddIndex at *; omega
  by_cases ht : oddIndex (l+i) ≤ t <;> simp [mem_abovePivots, hlo, ht]

theorem dense_axis_window (b : Bool) (l w : ℕ) (hl : denseBase ≤ l) :
    axisLargeTail b witnessX cutoffY smallPivotCut (tileWeight b l w) =
      closedQueries denseLeaves denseBound (denseWeight b) (primeWindow b denseBase) l w +
        openWeight denseLeaves denseBound (denseWeight b) (l+w) * primeWindow b denseBase (l+w) -
        openWeight denseLeaves denseBound (denseWeight b) l * primeWindow b denseBase l := by
  rw [← queries_window b denseLeaves denseBound (denseWeight b) denseBase l w hl]
  change _ = ∑ z ∈ denseLeaves, (fun p q => denseWeight b (p,q) *
    primeTile b l (min w (denseBound (p,q)-l))) z.1 z.2
  rw [denseLeaves_sum (fun p q => denseWeight b (p,q) *
    primeTile b l (min w (denseBound (p,q)-l)))]
  unfold axisLargeTail
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  rw [tileWeight_above b _ cutoffY l w hl]
  rfl

set_option maxRecDepth 2048 in
theorem axisSemi_rows (b : Bool) (f : ℕ → ℤ) :
    axisSemi b witnessX cutoffY f =
      ∑ p ∈ semiPivots, raceWeight b p *
        ∑ q ∈ abovePivots (witnessX/p) (p-1), f q := by
  classical
  unfold axisSemi primePairs
  rw [sum_filter]
  change (∑ a ∈ (abovePivots witnessX cutoffY) ×ˢ (abovePivots witnessX cutoffY),
    (if a.1 ≤ a.2 ∧ a.1*a.2 ≤ witnessX then raceWeight b a.1 * f a.2 else 0)) = _
  rw [sum_product]
  have hpiv : semiPivots = (abovePivots witnessX cutoffY).filter (fun p => p ≤ witnessX.sqrt) := by
    ext p
    have hx : witnessX.sqrt ≤ witnessX := Nat.sqrt_le_self _
    simp only [semiPivots, mem_abovePivots, mem_filter]
    exact ⟨fun h => ⟨⟨⟨h.1.1.trans hx,h.1.2⟩,h.2⟩,h.1.1⟩,
      fun h => ⟨⟨h.2,h.1.1.2⟩,h.1.2⟩⟩
  rw [hpiv, sum_filter]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨⟨hpX,hprime⟩,hpy⟩ := (mem_abovePivots _ _ _).mp hp
  by_cases hs : p ≤ witnessX.sqrt
  · rw [if_pos hs, mul_sum, ← sum_filter]
    apply congrArg (fun s : Finset ℕ => ∑ q ∈ s, raceWeight b p * f q)
    ext q
    have he : q ≤ witnessX / p ↔ p*q ≤ witnessX := by
      rw [Nat.le_div_iff_mul_le hprime.pos, Nat.mul_comm]
    simp only [mem_abovePivots, mem_filter]
    constructor
    · rintro ⟨⟨⟨hq,hqp⟩,hy⟩,hpq,hprod⟩
      exact ⟨⟨he.mpr hprod,hqp⟩,by omega⟩
    · rintro ⟨⟨hq,hqp⟩,hl⟩
      exact ⟨⟨⟨hq.trans (Nat.div_le_self _ _),hqp⟩,by omega⟩,by omega,he.mp hq⟩
  · rw [if_neg hs]
    refine sum_eq_zero fun q _ => ?_
    by_cases ht : p ≤ q ∧ p*q ≤ witnessX
    · exact False.elim (hs (Nat.le_sqrt.mpr ((Nat.mul_le_mul_left p ht.1).trans ht.2)))
    · rw [if_neg ht]

theorem semi_tile_query (b : Bool) (l w : ℕ) (hl : semiBase ≤ l) :
    axisSemi b witnessX cutoffY (tileWeight b l w) =
      ∑ p ∈ semiPivots, raceWeight b p * primeTile b l (min w (semiBound p-l)) := by
  rw [axisSemi_rows]
  refine sum_congr rfl fun p hp => ?_
  have hps := (mem_abovePivots _ _ _).mp hp
  have hbase : oddCount witnessX.sqrt = semiBase := by decide +kernel
  have hlt : oddCount (p-1) ≤ l := by
    have hsub : p-1 ≤ witnessX.sqrt := (Nat.sub_le _ _).trans hps.1.1
    rw [← hbase] at hl
    unfold oddCount at *
    omega
  rw [tileWeight_above b _ (p-1) l w hlt]
  rfl

theorem semi_axis_window (b : Bool) (l w : ℕ) (hl : semiBase ≤ l) :
    axisSemi b witnessX cutoffY (tileWeight b l w) =
      closedQueries semiPivots semiBound (raceWeight b) (primeWindow b semiBase) l w +
        openWeight semiPivots semiBound (raceWeight b) (l+w) * primeWindow b semiBase (l+w) -
        openWeight semiPivots semiBound (raceWeight b) l * primeWindow b semiBase l := by
  rw [semi_tile_query b l w hl, queries_window _ _ _ _ _ _ _ hl]

set_option maxRecDepth 2048 in
theorem semi_base_window (b : Bool) :
    2 * axisSemi b witnessX cutoffY (tileWeight b 0 semiBase) =
      (primeWindow b denseBase semiBase)^2 + (semiPivots.card : ℤ) := by
  classical
  let R := witnessX.sqrt
  have hB : oddCount R = semiBase := by decide +kernel
  have hY : oddCount cutoffY = denseBase := by decide +kernel
  have hYle : cutoffY ≤ R := by decide +kernel
  have h₂ : 2 ≤ cutoffY := by decide +kernel
  have hsplit := semiprime_split b witnessX cutoffY h₂ hYle
  have hparts :
      weightedSemiprime b witnessX cutoffY =
        axisSemi b witnessX cutoffY (tileWeight b 0 semiBase) + semiprimeTail b witnessX cutoffY := by
    change axisSemi b witnessX cutoffY (raceWeight b) = _
    rw [axisSemi_rows, axisSemi_rows, semiprimeTail]
    change _ = (∑ p ∈ semiPivots, _) + ∑ p ∈ semiPivots, _
    rw [← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    have hmem := (mem_abovePivots _ _ _).mp hp
    have hlo : p-1 ≤ R := (Nat.sub_le _ _).trans hmem.1.1
    have ht : R ≤ witnessX/p := Nat.le_div_iff_mul_le hmem.1.2.pos |>.mpr
      ((Nat.mul_le_mul_left R hmem.1.1).trans (Nat.le_sqrt.mp (le_refl R)))
    have htSum := sum_abovePivots b R (witnessX/p) ht
    rw [← htSum, ← mul_add, ← sum_filter_add_sum_filter_not
      (s := abovePivots (witnessX/p) (p-1)) (p := fun q => q ≤ R)]
    apply congrArg (raceWeight b p * ·)
    have htail : (abovePivots (witnessX/p) (p-1)).filter (fun q => ¬q ≤ R) =
        abovePivots (witnessX/p) R := by
      ext q
      simp only [mem_filter, mem_abovePivots, not_le]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,
        fun h => ⟨⟨h.1,hlo.trans_lt h.2⟩,h.2⟩⟩
    rw [htail]
    apply congrArg (· + ∑ q ∈ abovePivots (witnessX/p) R, raceWeight b q)
    rw [sum_filter]
    refine sum_congr rfl fun q hq => ?_
    by_cases ho : q%2=0
    · simp [tileWeight, weight_even b q ho]
    · rw [← hB]
      have h : q ≤ R ↔ q/2 < oddCount R := by unfold oddCount; omega
      simp [tileWeight, h]
  rw [hparts] at hsplit
  have hw : primeWindow b denseBase semiBase = raceSum b R-raceSum b cutoffY := by
    rw [primeWindow, ← hB, ← hY, primeTile_above, sum_abovePivots b _ _ hYle]
  rw [hw]
  change 2 * axisSemi b witnessX cutoffY (tileWeight b 0 semiBase) =
    (raceSum b witnessX.sqrt - raceSum b cutoffY)^2 + (semiPivots.card : ℤ)
  change _ = (raceSum b witnessX.sqrt - raceSum b cutoffY)^2 + (semiPivots.card : ℤ) + _ at hsplit
  linarith only [hsplit]

def roughAxis (b : Bool) (l w : ℕ) (dense : Bool) : ℤ :=
  let g := tileWeight b l w
  axisSmall b witnessX cutoffY smallPivotCut g + axisLargeComp b witnessX cutoffY smallPivotCut g +
    if dense then 0 else axisLargeTail b witnessX cutoffY smallPivotCut g

theorem axisTail_add (b : Bool) (l m n : ℕ) :
    axisLargeTail b witnessX cutoffY smallPivotCut (tileWeight b l (m+n)) =
      axisLargeTail b witnessX cutoffY smallPivotCut (tileWeight b l m) +
      axisLargeTail b witnessX cutoffY smallPivotCut (tileWeight b (l+m) n) := by
  rw [tileWeight_add]
  simp only [axisLargeTail,mul_add,sum_add_distrib]

end OMA.S_oeis_a379643

namespace OMA.S_oeis_a379643

open Finset

theorem shiftOne (k : ℕ) : Nat.shiftLeft 1 k = 2^k := by
  change 1 <<< k = _
  simp [Nat.shiftLeft_eq]

theorem pack_one_bit (a n : ℕ) (ha : a < 2^n) :
    a = radixPack 2 n (fun j => (a.testBit j).toNat) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h := radixPack_bit 1 n i 0 (fun j => (a.testBit j).toNat) (by decide)
    (fun j _ => by cases a.testBit j <;> decide)
  simp only [pow_one, one_mul, Nat.add_zero] at h
  rw [h]
  by_cases hi : i < n
  · cases hb : a.testBit i <;> simp [hb, hi, Nat.testBit_zero]
  · rw [if_neg hi]
    exact Nat.testBit_lt_two_pow (ha.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))

def blockCounts : ℕ → ℕ → ℕ → ℕ
  | 0, _, a => a
  | k+1, n, a => popStage (Nat.shiftLeft 1 k) n (blockCounts k (2*n) a)

theorem blockCounts_spec (k n a : ℕ) (ha : a < 2^(2^k*n)) :
    blockCounts k n a = radixPack (2^(2^k)) n
      (fun j => ∑ r ∈ range (2^k), (a.testBit (2^k*j+r)).toNat) := by
  induction k generalizing n with
  | zero =>
    simp only [blockCounts, pow_zero, pow_one, one_mul, sum_range_one, Nat.add_zero] at ha ⊢
    exact pack_one_bit a n ha
  | succ k ih =>
    rw [blockCounts, shiftOne, ih (2*n)]
    · rw [popStage_spec _ _ _ (Nat.two_pow_pos _)]
      · rw [pow_succ, mul_comm (2^k) 2]
        congr 1
        funext j
        rw [show 2 * 2^k = 2^k + 2^k by omega, sum_range_add]
        congr 1
        · apply sum_congr rfl
          intro r _
          rw [show 2^k*(2*j)+r = (2^k+2^k)*j+r by ring]
        · apply sum_congr rfl
          intro r _
          rw [show 2^k*(2*j+1)+r = (2^k+2^k)*j+(2^k+r) by ring]
      · intro j _
        have hb := rank_le (Nat.shiftRight a (2^k*j)) (2^k)
        change (∑ z ∈ range (2^k), ((a >>> (2^k*j)).testBit z).toNat) ≤ 2^k at hb
        simp only [Nat.testBit_shiftRight] at hb
        have hc : 2^k < 2^(2^k) := Nat.lt_two_pow_self
        exact hb.trans_lt hc
    · rw [pow_succ] at ha
      rwa [← mul_assoc]

theorem collapseLanes (d n : ℕ) (f : ℕ → ℕ) :
    radixPack (2^d) n f % (2^d-1) = (∑ j ∈ range n, f j) % (2^d-1) := by
  induction n with
  | zero => simp [radixPack]
  | succ n ih =>
    rw [radixPack_succ, sum_range_succ]
    have h : (2^d : ℕ) ≡ 1 [MOD 2^d-1] := by
      have h2 := Nat.two_pow_pos d
      have hm : 2^d = (2^d-1)+1 := by omega
      exact ((Nat.modEq_iff_dvd' (show 1 ≤ 2^d from h2)).mpr (dvd_refl _)).symm
    exact (show radixPack (2^d) n f ≡ ∑ j ∈ range n, f j [MOD 2^d-1] from ih).add
      (by simpa using (Nat.ModEq.refl (f n)).mul (h.pow n))

theorem blockCounts_collapse (k n a : ℕ) (ha : a < 2^(2^k*n))
    (hcap : 2^k*n < 2^(2^k)-1) :
    blockCounts k n a % (2^(2^k)-1) = ∑ i ∈ range (2^k*n), (a.testBit i).toNat := by
  rw [blockCounts_spec _ _ _ ha, collapseLanes]
  have hsplit (d n : ℕ) (f : ℕ → ℕ) :
      (∑ j ∈ range n, ∑ r ∈ range d, f (d*j+r)) = ∑ i ∈ range (d*n), f i := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih, Nat.mul_succ, sum_range_add]
  rw [hsplit (2^k) n (fun i => (a.testBit i).toNat), Nat.mod_eq_of_lt ((rank_le _ _).trans_lt hcap)]

end OMA.S_oeis_a379643

namespace OMA.S_oeis_a379643

open Finset

def numField (tab pos bits mask : Nat) : Nat :=
  Nat.land (Nat.shiftRight tab (Nat.mul pos bits)) mask

def channel (b : Bool) (x : ℤ × ℤ) : ℤ := if b then x.2 else x.1

def addPair (a b : ℤ × ℤ) : ℤ × ℤ :=
  (Int.add a.1 b.1, Int.add a.2 b.2)

def mulPair (a b : ℤ × ℤ) : ℤ × ℤ :=
  (Int.mul a.1 b.1, Int.mul a.2 b.2)

def signedPair (n : Nat) (u v : Int) : Int × Int :=
  let j := Nat.land n 7
  ((if j = 3 || j = 5 then Int.neg u else u),
   (if j = 5 || j = 7 then Int.neg v else v))

theorem channel_add (b : Bool) (u v : ℤ × ℤ) :
    channel b (addPair u v) = channel b u + channel b v := by cases b <;> rfl

theorem channel_mul (b : Bool) (u v : ℤ × ℤ) :
    channel b (mulPair u v) = channel b u * channel b v := by cases b <;> rfl

theorem channel_signed (b : Bool) (n : ℕ) (u v : ℤ) (hn : n%2=1) :
    channel b (signedPair n u v) = raceWeight b n * channel b (u,v) := by
  have h : Nat.land n 7 = n%8 := Nat.and_two_pow_sub_one_eq_mod n 3
  have h₁ := Nat.mod_lt n (show 0 < 8 by decide)
  have h₂ : n%8%2=1 := by omega
  unfold signedPair
  rw [h, raceWeight]
  interval_cases n%8 <;> cases b <;> simp_all [channel] <;> rfl

def posMasks (L k : Nat) : Nat × Nat :=
  let period := progression 4 ((1 <<< k)/4+1)
  let a := Nat.shiftLeft period ((4-L%4)%4)
  let b := Nat.shiftLeft period ((5-L%4)%4)
  let e := Nat.shiftLeft period ((7-L%4)%4)
  (Nat.lor a e,Nat.lor a b)

def posBits (b : Bool) (l k : ℕ) : ℕ := if b then (posMasks l k).2 else (posMasks l k).1

theorem land_posBits (b : Bool) (l k a : ℕ) :
    a &&& posBits b l k = maskPositive b l k a := by cases b <;> rfl

theorem numField_eq (d a i : ℕ) : numField a i d (ones d) = readDigit d a i := by
  change (a >>> (i*d)) &&& ones d = (a >>> (d*i)) &&& ones d
  rw [Nat.mul_comm i d]

def tripleCode (r t u v : ℕ) : ℕ := t + 2^r*u + 2^(2*r)*v

def splitCounts (r v : Nat) : Int × Int :=
  let m := ones r
  let a := Int.ofNat (Nat.land v m)
  let u := Int.ofNat (numField v 1 r m)
  let v := Int.ofNat (numField v 2 r m)
  (Int.sub (Int.add u u) a, Int.sub (Int.add v v) a)

theorem tripleCode_mod (r t u v : ℕ) (ht : t < 2^r) :
    tripleCode r t u v % (2^r) = t := by
  unfold tripleCode
  rw [show 2^(2*r) = (2:ℕ)^r * 2^r by rw [← pow_add]; congr 1; omega,
    Nat.mul_assoc, Nat.add_assoc, ← Nat.mul_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]

theorem tripleCode_div (r t u v : ℕ) (ht : t < 2^r) :
    tripleCode r t u v / (2^r) = u+2^r*v := by
  unfold tripleCode
  rw [show 2^(2*r) = (2:ℕ)^r * 2^r by rw [← pow_add]; congr 1; omega,
    Nat.mul_assoc, Nat.add_assoc, ← Nat.mul_add,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ht, zero_add]

theorem splitCounts_code (r t u v : ℕ) (ht : t < 2^r) (hu : u < 2^r) (hv : v < 2^r) :
    splitCounts r (tripleCode r t u v) = (2*(u:ℤ)-t, 2*(v:ℤ)-t) := by
  have h1 : numField (tripleCode r t u v) 1 r (ones r) = u := by
    rw [numField_eq, readDigit_eq, Nat.mul_one, tripleCode_div _ _ _ _ ht,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]
  have h2 : numField (tripleCode r t u v) 2 r (ones r) = v := by
    rw [numField_eq, readDigit_eq, show 2^(r*2) = (2:ℕ)^r * 2^r by rw [← pow_add]; congr 1; omega,
      ← Nat.div_div_eq_div_mul,
      tripleCode_div _ _ _ _ ht, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt hu, zero_add, Nat.mod_eq_of_lt hv]
  dsimp only [splitCounts]
  rw [h1,h2,show Nat.land (tripleCode r t u v) (ones r) = t by
    rw [ones_eq]; exact (Nat.and_two_pow_sub_one_eq_mod _ _).trans (tripleCode_mod _ _ _ _ ht)]
  rw [two_mul, two_mul]
  rfl

theorem tripleCode_lt (r d t u v : ℕ) (hd : 3*r ≤ d)
    (ht : t < 2^r) (hu : u < 2^r) (hv : v < 2^r) : tripleCode r t u v < 2^d := by
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide) hd)
  have he : 2^(3*r) = 2^(2*r) * 2^r := by rw [← pow_add]; congr 1; omega
  have he' : 2^(2*r) = 2^r * 2^r := by rw [← pow_add]; congr 1; omega
  unfold tripleCode
  rw [he]
  have hi := Nat.mul_le_mul_left (2^r) hu
  have hj := Nat.mul_le_mul_left (2^(2*r)) hv
  rw [Nat.mul_succ, ← he'] at hi
  rw [Nat.mul_succ] at hj
  omega

theorem radixPack_mul (B n c : ℕ) (f : ℕ → ℕ) :
    c * radixPack B n f = radixPack B n (fun j => c*f j) := by
  simp only [radixPack, mul_sum, mul_assoc]

theorem tripleCode_pack (r d n : ℕ) (t u v : ℕ → ℕ) :
    tripleCode r (radixPack (2^d) n t) (radixPack (2^d) n u) (radixPack (2^d) n v) =
      radixPack (2^d) n (fun j => tripleCode r (t j) (u j) (v j)) := by
  simp only [tripleCode, radixPack_mul, radixPack_add]

theorem tripleCode_sum {α : Type*} (r : ℕ) (s : Finset α) (t u v : α → ℕ) :
    (∑ j ∈ s, tripleCode r (t j) (u j) (v j)) =
      tripleCode r (∑ j ∈ s, t j) (∑ j ∈ s, u j) (∑ j ∈ s, v j) := by
  simp only [tripleCode, sum_add_distrib, mul_sum]

def counts3 (d r L k bits : Nat) : Nat :=
  let w := Nat.shiftLeft 1 k
  let sw := fun a => dilate d k 1 (Nat.land a (ones w))
  makePrefix (Nat.shiftLeft 1 d) w
    (Nat.add (sw bits) (Nat.add (Nat.shiftLeft (sw (Nat.land bits (posMasks L k).1)) r)
      (Nat.shiftLeft (sw (Nat.land bits (posMasks L k).2)) (2*r))))

theorem counts3_spec (d r L k bits i : ℕ)
    (hr : k+1 < r) (hd : 3*r ≤ d) (hi : i < 2^k) :
    readDigit d (counts3 d r L k bits) i =
      tripleCode r
        (∑ j ∈ range (i+1), (bits.testBit j).toNat)
        (∑ j ∈ range (i+1), ((bits &&& posBits false L k).testBit j).toNat)
        (∑ j ∈ range (i+1), ((bits &&& posBits true L k).testBit j).toNat) := by
  let w := 2^k
  let f (a j : ℕ) := (a.testBit j).toNat
  let f₀ := f bits
  let f₁ := f (bits &&& posBits false L k)
  let f₂ := f (bits &&& posBits true L k)
  let F := fun j => tripleCode r (f₀ j) (f₁ j) (f₂ j)
  have hf (a : ℕ) : dilate d k 1 (a &&& ones w) = radixPack (2^d) w (f a) := by
    rw [radixPack_bits _ _ _ (by omega) (trim_bits_lt a w)]
    apply sum_congr rfl
    intro j hj
    change Bool.toNat ((a &&& ones w).testBit j) * (2^d)^j = f a j * (2^d)^j
    rw [Nat.testBit_land,ones_eq,Nat.testBit_two_pow_sub_one]
    have hj' : j < w := mem_range.mp hj
    simp [f, hj']
  have htab : counts3 d r L k bits = makePrefix (2^d) w (radixPack (2^d) w F) := by
    simp only [counts3, shiftOne]
    change makePrefix (2^d) w (dilate d k 1 (bits &&& ones w) +
      (((dilate d k 1 ((bits &&& posBits false L k) &&& ones w)) <<< r) +
        ((dilate d k 1 ((bits &&& posBits true L k) &&& ones w)) <<< (2*r)))) = _
    rw [hf,hf,hf,Nat.shiftLeft_eq,Nat.shiftLeft_eq]
    congr 1
    rw [Nat.mul_comm _ (2^r), Nat.mul_comm _ (2^(2*r)), ← tripleCode_pack]
    simp [F, f₀, f₁, f₂, tripleCode, Nat.add_assoc]
  have hbound (a n : ℕ) (hn : n ≤ w) : (∑ j ∈ range n, f a j) < 2^r :=
    ((rank_le a n).trans hn).trans_lt (Nat.pow_lt_pow_right (by decide) (show k < r by omega))
  have hsum (n : ℕ) (hn : n ≤ w) : (∑ j ∈ range n, F j) < 2^d := by
    dsimp [F]
    rw [tripleCode_sum]
    exact tripleCode_lt _ _ _ _ _ hd (hbound _ _ hn) (hbound _ _ hn) (hbound _ _ hn)
  have hsum' : (∑ j ∈ range w, F j) < 2^d-1 := by
    dsimp [F]
    rw [tripleCode_sum]
    have hg : (∑ j ∈ range w, f₂ j) ≤ 2^k := rank_le _ _
    have hpow : 2^(k+1) < (2:ℕ)^r := Nat.pow_lt_pow_right (by decide) hr
    rw [pow_succ] at hpow
    have hk := Nat.two_pow_pos k
    have H := tripleCode_lt r d (∑ j ∈ range w, f₀ j) (∑ j ∈ range w, f₁ j)
      (1 + ∑ j ∈ range w, f₂ j) hd
      (hbound bits w le_rfl) (hbound (bits &&& posBits false L k) w le_rfl) (by omega)
    unfold tripleCode at H ⊢
    rw [Nat.mul_add, Nat.mul_one] at H
    have hlarge : 1 ≤ (2:ℕ)^(2*r) := Nat.two_pow_pos _
    omega
  rw [htab, makePrefix_spec _ _ _ (Nat.one_lt_two_pow (by omega)) hsum',
    readDigit_eq, pow_mul, radixPack_digit _ _ _ _ (Nat.two_pow_pos _) hi]
  · exact tripleCode_sum r (range (i+1)) f₀ f₁ f₂
  · exact fun j hj => hsum _ (by omega)

theorem score_eq_sum (b : Bool) (l k a n : ℕ) (hn : n ≤ 2^k) :
    2 * (↑(∑ j ∈ range n, ((a &&& posBits b l k).testBit j).toNat) : ℤ) -
      ↑(∑ j ∈ range n, (a.testBit j).toNat) =
      ∑ j ∈ range n, if a.testBit j then raceWeight b (oddIndex (l+j)) else 0 := by
  rw [land_posBits, Nat.cast_sum, Nat.cast_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [maskPositive_bit _ _ _ _ _ (lt_of_lt_of_le (mem_range.mp hj) hn)]
  by_cases hbit : a.testBit j
  · have hw := raceWeight_odd_cases b (oddIndex (l+j)) (by unfold oddIndex; omega)
    by_cases hsign : raceWeight b (oddIndex (l+j)) = 1
    · simp [hbit,hsign]
    · simpa [hbit,hsign] using hw.symm
  · simp [hbit]

theorem counts3_score (b : Bool) (d r l k a n : ℕ)
    (hr : k+1 < r) (hd : 3*r ≤ d) (hn : n ≤ 2^k) (hn₁ : 0 < n) :
    channel b (splitCounts r (readDigit d (counts3 d r l k a) (n-1))) =
      ∑ j ∈ range n, if a.testBit j then raceWeight b (oddIndex (l+j)) else 0 := by
  have hb (z : ℕ) : (∑ j ∈ range n, (z.testBit j).toNat) < 2^r :=
    ((rank_le z n).trans hn).trans_lt (Nat.pow_lt_pow_right (by decide) (show k < r by omega))
  rw [counts3_spec _ _ _ _ _ _ hr hd (by omega), show n-1+1=n by omega,
    splitCounts_code _ _ _ _ (hb _) (hb _) (hb _)]
  cases b <;> apply score_eq_sum <;> assumption

end OMA.S_oeis_a379643

namespace OMA.S_oeis_a379643

open Finset

def primeCount (n : Nat) : Nat :=
  numField hTbl (Nat.shiftRight (Nat.add n 1) 1) 16 65535

def cofactorGroup (r : ℕ) : List ℕ := basePrimes.filter (fun q => q%8 == r)

theorem basePrimes_nodup : basePrimes.Nodup :=
  (List.isChain_iff_pairwise.mp basePrimes_chain).imp Nat.ne_of_lt

theorem listMask_rank (ps : List ℕ) (n : ℕ)
    (hp : ∀ p ∈ ps, p%2=1) (hn : ps.Nodup) :
    (∑ i ∈ range (oddCount n), ((natListMask ps).testBit i).toNat) =
      (ps.filter (fun p => decide (p ≤ n))).length := by
  classical
  let A := (range (oddCount n)).filter (fun i => (natListMask ps).testBit i = true)
  have ha : (∑ i ∈ range (oddCount n), ((natListMask ps).testBit i).toNat) = A.card := by
    rw [card_eq_sum_ones, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    cases hi : (natListMask ps).testBit i <;> simp [hi]
  let B := ps.filter (fun p => decide (p ≤ n))
  have hb := List.toFinset_card_of_nodup (hn.filter _ : B.Nodup)
  rw [ha, ← hb]
  have he : A.image oddIndex = B.toFinset := by
    ext p
    simp only [A,B,mem_image,mem_filter,mem_range,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    constructor
    · rintro ⟨i,⟨hi,hm⟩,rfl⟩
      obtain ⟨q,hq,he⟩ := (natListMask_spec ps i).mp hm
      have hodd := hp q hq
      have hqi : q = oddIndex i := by unfold oddIndex; omega
      exact ⟨hqi ▸ hq,by unfold oddCount at hi; unfold oddIndex; omega⟩
    · rintro ⟨hp',hle⟩
      have hodd := hp p hp'
      exact ⟨p/2,⟨by unfold oddCount; omega,(natListMask_spec _ _).mpr ⟨p,hp',rfl⟩⟩,
        by unfold oddIndex; omega⟩
  rw [← he, card_image_of_injective]
  intro a b h
  unfold oddIndex at h
  omega

theorem primeCount_spec (n : ℕ) (hn : n ≤ 17437) :
    primeCount n = (basePrimes.filter (fun p => decide (p ≤ n))).length := by
  have he : Nat.shiftRight (n+1) 1 = oddCount n := by
    change (n+1) >>> 1 = _
    rw [Nat.shiftRight_eq_div_pow]
    rfl
  unfold primeCount
  rw [he, baseAllRank_data, show 65535 = ones 16 by decide, numField_eq,
    baseRankFromBits_spec _ _ (by unfold oddCount; omega)]
  exact listMask_rank _ _ (fun p hp => (basePrimes_spec p |>.mp hp).2.1) basePrimes_nodup

theorem baseGroupBits_eq (r : ℕ) (hr : r=1 ∨ r=3 ∨ r=5 ∨ r=7) :
    baseGroupBits r = natListMask (cofactorGroup r) := by
  apply Nat.eq_of_testBit_eq
  intro i
  unfold baseGroupBits
  change ((natListMask basePrimes) &&& (progression 4 4096 <<< (r/2))).testBit i = _
  rw [Nat.testBit_land]
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true, natListMask_spec, natListMask_spec]
  have hr' : r%2=1 ∧ r < 8 := by rcases hr with (rfl|rfl|rfl|rfl) <;> decide
  have bit (p : ℕ) (hp : p ∈ basePrimes) (he : p/2=i) :
      (progression 4 4096 <<< (r/2)).testBit i = true ↔ p%8=r := by
    have hbase := (basePrimes_spec p).mp hp
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, testBit_progression _ _ _ (by decide)]
    simp only [decide_eq_true_eq, Nat.dvd_iff_mod_eq_zero]
    omega
  constructor
  · rintro ⟨⟨p,hp,he⟩,hbit⟩
    exact ⟨p,List.mem_filter.mpr ⟨hp,beq_iff_eq.mpr ((bit p hp he).mp hbit)⟩,he⟩
  · rintro ⟨p,hp,he⟩
    obtain ⟨hp',hrp⟩ := List.mem_filter.mp hp
    exact ⟨⟨p,hp',he⟩,(bit p hp' he).mpr (beq_iff_eq.mp hrp)⟩

theorem groupCount_spec (r n : ℕ) (hr : r∈([1,3,5,7] : List ℕ)) (hn : n ≤ 17437) :
    numField (baseGroupRow r).2.2 (oddCount n) 16 65535 =
      ((cofactorGroup r).filter (fun p => decide (p ≤ n))).length := by
  change numField (baseRankFromBits (baseGroupBits r)) (oddCount n) 16 65535 = _
  rw [show 65535 = ones 16 by decide, numField_eq,
    baseRankFromBits_spec _ _ (by unfold oddCount; omega), baseGroupBits_eq r (by simpa using hr)]
  exact listMask_rank _ _
    (fun p hp => (basePrimes_spec p |>.mp (List.mem_filter.mp hp).1).2.1)
    (basePrimes_nodup.filter _)

theorem filter_prefix (ps : List ℕ) (z : ℕ) (hp : ps.Pairwise (· < ·)) :
    ps.take ((ps.filter (fun p => decide (p ≤ z))).length) =
      ps.filter (fun p => decide (p ≤ z)) := by
  have he := takeWhile_eq_filter_of_downward (fun p => decide (p ≤ z)) ps hp
    (by intro a b hab hb; exact decide_eq_true (hab.trans (of_decide_eq_true hb)))
  rw [← he]
  exact (List.prefix_iff_eq_take.mp (List.takeWhile_prefix _)).symm

theorem filter_slice (ps : List ℕ) (l h : ℕ) (hp : ps.Pairwise (· < ·)) (hle : l ≤ h) :
    let a := (ps.filter (fun p => decide (p ≤ l))).length
    let b := (ps.filter (fun p => decide (p ≤ h))).length
    (ps.drop a).take (b-a) = ps.filter (fun p => decide (l < p ∧ p ≤ h)) := by
  dsimp only []
  let a := (ps.filter (fun p => decide (p ≤ l))).length
  let b := (ps.filter (fun p => decide (p ≤ h))).length
  have hlen : a ≤ b := by
    have hh : (ps.filter (fun p => decide (p ≤ h))).filter (fun p => decide (p ≤ l)) =
        ps.filter (fun p => decide (p ≤ l)) := by
      rw [List.filter_filter]
      apply List.filter_congr
      intro p _
      by_cases hl : p ≤ l <;> first | simp [hl, hl.trans hle] | simp [hl]
    have hsub := (List.filter_sublist (l := ps.filter (fun p => decide (p ≤ h)))
      (p := fun p => decide (p ≤ l))).length_le
    rw [hh] at hsub
    exact hsub
  rw [List.take_drop, show a+(b-a)=b by omega, filter_prefix ps h hp]
  have hpre : ((ps.filter (fun p => decide (p ≤ h))).take a) =
      ps.filter (fun p => decide (p ≤ l)) := by
    rw [← filter_prefix ps h hp, List.take_take, min_eq_left hlen, filter_prefix ps l hp]
  have hi (q : ℕ) (hq : q ∈ (ps.filter (fun p => decide (p ≤ h))).drop a) : l < q := by
    by_contra! hbad
    have hm := List.mem_of_mem_drop hq
    have hmem : q ∈ ps.filter (fun p => decide (p ≤ l)) :=
      List.mem_filter.mpr ⟨(List.mem_filter.mp hm).1,decide_eq_true hbad⟩
    have hnd := (hp.imp Nat.ne_of_lt).filter (fun p => decide (p ≤ h))
    have hh := hmem
    rw [← hpre] at hh
    exact (List.disjoint_take_drop hnd (Nat.le_refl a)) hh hq
  have ht (q : ℕ) (hq : q ∈ (ps.filter (fun p => decide (p ≤ h))).take a) : ¬ l < q := by
    rw [hpre] at hq
    have hq' : decide (q ≤ l) = true := (List.mem_filter.mp hq).2
    exact Nat.not_lt_of_ge (of_decide_eq_true hq')
  have hf : ps.filter (fun p => decide (l < p ∧ p ≤ h)) =
      (ps.filter (fun p => decide (p ≤ h))).filter (fun p => decide (l < p)) := by
    simp only [List.filter_filter, Bool.decide_and, Bool.and_comm]
  rw [hf]
  conv_rhs => rw [← List.take_append_drop a (ps.filter (fun p => decide (p ≤ h)))]
  rw [List.filter_append, List.filter_eq_nil_iff.mpr (fun q hq hqt => ht q hq (of_decide_eq_true hqt)),
    List.nil_append, List.filter_eq_self.mpr (fun q hq => decide_eq_true (hi q hq))]

end OMA.S_oeis_a379643

namespace OMA.S_oeis_a379643

open Finset

def spanPop (a n : ℕ) : ℕ :=
  Nat.mod (blockCounts 5 ((n+31)/32) (Nat.land a (ones n))) 4294967295

theorem spanPop_spec (a n : ℕ) (hn : n ≤ 2097152) :
    spanPop a n = ∑ j ∈ range n, (a.testBit j).toNat := by
  let m := (n+31)/32
  have hnm : n ≤ 32*m := by dsimp [m]; omega
  have hcap : 32*m < 4294967295 := by dsimp [m]; omega
  unfold spanPop
  change blockCounts 5 m (a &&& ones n) % (2^(2^5)-1) = _
  rw [blockCounts_collapse]
  · have he : range n = (range (2^5*m)).filter (· < n) := by
      ext j
      simp only [mem_filter, mem_range]
      change j < n ↔ j < 32*m ∧ j < n
      omega
    rw [he, sum_filter]
    refine sum_congr rfl fun j _ => ?_
    rw [Nat.testBit_land, ones_eq, Nat.testBit_two_pow_sub_one]
    by_cases hj : j < n <;> simp [hj]
  · exact (trim_bits_lt _ _).trans_le (Nat.pow_le_pow_right (by decide) hnm)
  · exact hcap

def spanScore (l k a n : ℕ) : ℤ × ℤ :=
  let t := Int.ofNat (spanPop a n)
  let u := Int.ofNat (spanPop (Nat.land a (posMasks l k).1) n)
  let v := Int.ofNat (spanPop (Nat.land a (posMasks l k).2) n)
  (Int.sub (Int.add u u) t, Int.sub (Int.add v v) t)

theorem spanScore_spec (b : Bool) (l k a n : ℕ) (hn : n ≤ 2^k) (hcap : n ≤ 2097152) :
    channel b (spanScore l k a n) =
      ∑ j ∈ range n, if a.testBit j then raceWeight b (oddIndex (l+j)) else 0 := by
  have h : channel b (spanScore l k a n) =
    2 * (↑(spanPop (a &&& posBits b l k) n) : ℤ) - ↑(spanPop a n) := by
    cases b <;> simp [spanScore, channel, posBits, two_mul] <;> rfl
  rw [h, spanPop_spec _ _ hcap, spanPop_spec _ _ hcap, score_eq_sum _ _ _ _ _ hn]

theorem prime_span (b : Bool) (l k a n : ℕ)
    (hp : ∀ i < 2^k, a.testBit i = true ↔ (oddIndex (l+i)).Prime)
    (hn : n ≤ 2^k) (hc : n ≤ 2097152) :
    channel b (spanScore l k a n) = primeTile b l n := by
  rw [spanScore_spec _ _ _ _ _ hn hc, primeTile_spec]
  apply sum_congr rfl
  intro i hi
  by_cases he : a.testBit i = true
  · simp [he, (hp _ ((mem_range.mp hi).trans_le hn)).mp he]
  · have hnot := mt (hp _ ((mem_range.mp hi).trans_le hn)).mpr he
    simp [he,hnot]

theorem prime_carry_step (b : Bool) (l w base : ℕ) (p s : ℤ)
    (hle : base ≤ l)
    (hp : primeWindow b base l = p) (hs : primeTile b l w = s) :
    primeWindow b base (l+w) = p+s := by
  rw [primeWindow_add _ _ _ _ hle (Nat.le_add_right _ _), hp, primeWindow,
    Nat.add_sub_cancel_left, hs]

def primeCountTile (l w : ℕ) : ℕ :=
  ((range w).filter (fun i => (oddIndex (l+i)).Prime)).card

theorem primeCountTile_spec (l w : ℕ) :
    primeCountTile l w = ∑ i ∈ range w, (decide ((oddIndex (l+i)).Prime)).toNat := by
  rw [primeCountTile, card_eq_sum_ones, sum_filter]
  exact sum_congr rfl fun i _ => by split <;> simp_all

theorem primeCountTile_above (u v : ℕ) (hu : 2 ≤ u) :
    primeCountTile (oddCount u) (oddCount v-oddCount u) = (abovePivots v u).card := by
  classical
  let L := oddCount u
  let w := oddCount v-L
  let f := fun i => oddIndex (L+i)
  have he : ((range w).filter (fun i => (f i).Prime)).image f = abovePivots v u := by
    ext p
    simp only [mem_image, mem_filter, mem_range, mem_abovePivots]
    constructor
    · rintro ⟨i,⟨hi,hp⟩,rfl⟩
      have hv : L+i < oddCount v := by
        have hi' : i < oddCount v-L := hi
        omega
      exact ⟨⟨by unfold f oddIndex oddCount at *; omega,hp⟩,
        by unfold f oddIndex L oddCount; omega⟩
    · rintro ⟨⟨hpv,hp⟩,hpu⟩
      have ho := Nat.odd_iff.mp (hp.eq_two_or_odd'.resolve_left (by omega))
      have hfi : f (p/2-L) = p := by unfold f oddIndex L oddCount; omega
      have hlt : p/2-L < w := by unfold w L oddCount; omega
      exact ⟨p/2-L,⟨hlt,by rwa [hfi]⟩,hfi⟩
  change ((range w).filter (fun i => (f i).Prime)).card = _
  rw [← he, card_image_of_injective]
  intro i j hij
  unfold f oddIndex at hij
  omega

end OMA.S_oeis_a379643

namespace OMA.S_oeis_a379643

open Finset

def popEnd (m w a : ℕ) : ℕ :=
  Nat.land (Nat.add a (Nat.shiftRight a w)) m

theorem radixPack_shift (w m : ℕ) (f : ℕ → ℕ) (hf : ∀ j < m, f j < 2^w) :
    radixPack (2^w) m f >>> w =
      radixPack (2^w) m (fun j => if j+1 < m then f (j+1) else 0) := by
  cases m with
  | zero => simp [radixPack]
  | succ m =>
    rw [radixPack_low,Nat.shiftRight_eq_div_pow,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt (hf 0 (Nat.zero_lt_succ _)),zero_add,radixPack_succ]
    simp only [Nat.lt_irrefl,if_false,zero_mul,add_zero,radixPack]
    exact sum_congr rfl fun j hj => by
      rw [if_pos (Nat.succ_lt_succ (mem_range.mp hj))]

theorem radixPack_maskEven (w n : ℕ) (f : ℕ → ℕ) (hw : 0<w)
    (hf : ∀ j<2*n, f j<2^w) :
    radixPack (2^w) (2*n) f &&& stripe (2*w) w n =
      radixPack (2^(2*w)) n (fun j => f (2*j)) := by
  let F := fun j => f (2*j) + 2^w*f (2*j+1)
  rw [radixPack_pairs]
  change radixPack (2^(2*w)) n F &&& _ = _
  have hF (j : ℕ) (hj : j<n) : F j < 2^(2*w) := by
    have h₀ := hf (2*j) (by omega)
    have h₁ := hf (2*j+1) (by omega)
    have h₂ := Nat.mul_le_mul_left (2^w) h₁
    rw [Nat.mul_succ] at h₂
    rw [Nat.mul_comm 2 w,pow_mul,pow_two]
    unfold F
    omega
  apply Nat.eq_of_testBit_eq
  intro i
  let j := i/(2*w)
  let r := i%(2*w)
  have hr : r<2*w := Nat.mod_lt _ (by omega)
  have hi : 2*w*j+r=i := (Nat.add_comm ..).trans (Nat.mod_add_div ..)
  rw [← hi,Nat.testBit_land,radixPack_bit _ _ _ _ _ hr hF,
    stripe_bit _ _ _ _ _ (by omega) (by omega) hr,radixPack_bit _ _ _ _ _ hr]
  · by_cases hj : j<n
    · have h₀ := hf (2*j) (by omega)
      rw [show F j=2^w*f (2*j+1)+f (2*j) by simp [F,Nat.add_comm],
        Nat.testBit_two_pow_mul_add _ h₀]
      by_cases hr' : r<w
      · simp [hj,hr']
      · have hz := Nat.testBit_lt_two_pow
          (h₀.trans_le (Nat.pow_le_pow_right (by decide) (show w≤r by omega)))
        simp [hj,hr',hz]
    · simp [hj]
  · exact fun j hj => (hf (2*j) (by omega)).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))

theorem popEnd_spec (w n : ℕ) (f : ℕ → ℕ) (hw : 0<w) (hcap : 2*w<2^w)
    (hf : ∀ j<2*n, f j≤w) :
    popEnd (stripe (2*w) w n) w (radixPack (2^w) (2*n) f) =
      popStage w n (radixPack (2^w) (2*n) f) := by
  let g := fun j => if j+1<2*n then f (j+1) else 0
  have hf' (j : ℕ) (hj : j<2*n) : f j<2^w := (hf j hj).trans_lt (by omega)
  have hg (j : ℕ) : g j≤w := by
    by_cases h : j+1<2*n
    · exact (if_pos h).trans_le (hf _ h)
    · exact (if_neg h).trans_le (Nat.zero_le _)
  have hfg (j : ℕ) (hj : j<2*n) : f j+g j<2^w := by
    have := hf j hj
    have := hg j
    omega
  rw [popStage_spec _ _ _ hw hf']
  change (radixPack (2^w) (2*n) f + (radixPack (2^w) (2*n) f >>> w)) &&& _ = _
  rw [radixPack_shift _ _ _ hf',radixPack_add,radixPack_maskEven _ _ _ hw hfg]
  unfold radixPack
  refine sum_congr rfl fun j hj => ?_
  have h : 2*j+1<2*n := by have := mem_range.mp hj; omega
  simp only [g,if_pos h]

theorem popEnd_blockCounts (k n a : ℕ) (ha : a<2^(2^k*(2*n)))
    (hcap : 2*2^k<2^(2^k)) :
    popEnd (stripe (2*2^k) (2^k) n) (2^k) (blockCounts k (2*n) a) =
      blockCounts (k+1) n a := by
  rw [blockCounts,shiftOne]
  have h := blockCounts_spec k (2*n) a ha
  rw [h]
  refine popEnd_spec _ _ _ (Nat.two_pow_pos _) hcap fun j _ => ?_
  have h' := rank_le (a >>> (2^k*j)) (2^k)
  simpa only [Nat.testBit_shiftRight] using h'

end OMA.S_oeis_a379643

namespace OMA.S_oeis_a379643

open Finset

abbrev Masks32 := ℕ × ℕ × ℕ × ℕ × ℕ

def laneMasks32 (n : ℕ) : Masks32 :=
  (stripe 2 1 (16*n), stripe 4 2 (8*n), stripe 8 4 (4*n), stripe 16 8 (2*n), stripe 32 16 n)

def popWithMask (m w a : ℕ) : ℕ :=
  Nat.add (Nat.land a m) (Nat.land (Nat.shiftRight a w) m)

def cachedLanes (ms : Masks32) (a : ℕ) : ℕ :=
  let b := popWithMask ms.1 1 a
  let c := popWithMask ms.2.1 2 b
  let d := popEnd ms.2.2.1 4 c
  let e := popEnd ms.2.2.2.1 8 d
  popEnd ms.2.2.2.2 16 e

def masks32 (n : ℕ) : Masks32 := laneMasks32 (3*n)

def cachedScoreMasked (ms : Masks32) (loc : ℕ × ℕ) (a n : ℕ) : ℤ × ℤ :=
  let w := Nat.shiftLeft (Nat.shiftRight (Nat.add n 31) 5) 5
  let bits := Nat.land a (ones n)
  let u := Nat.land bits loc.1
  let v := Nat.land bits loc.2
  let lanes := cachedLanes ms (Nat.add bits (Nat.shiftLeft (Nat.add u (Nat.shiftLeft v w)) w))
  let lo := ones w
  let t := Int.ofNat (Nat.mod (Nat.land lanes lo) 4294967295)
  let p := Int.ofNat (Nat.mod (Nat.land (Nat.shiftRight lanes w) lo) 4294967295)
  let q := Int.ofNat (Nat.mod (Nat.shiftRight lanes (Nat.add w w)) 4294967295)
  (Int.sub (Int.add p p) t, Int.sub (Int.add q q) t)

def cachedScore (ms : Masks32) (l k a n : ℕ) : ℤ × ℤ :=
  cachedScoreMasked ms (posMasks l k) a n

theorem blockCounts_five (n a : ℕ) (ha : a<2^(32*n)) :
    cachedLanes (laneMasks32 n) a = blockCounts 5 n a := by
  have h₂ : popWithMask (stripe 4 2 (8*n)) 2 (popWithMask (stripe 2 1 (16*n)) 1 a) =
      blockCounts 2 (8*n) a := by
    simp only [blockCounts,shiftOne,popStage,popWithMask]
    rw [show 2*(8*n)=16*n by omega]
    rfl
  have h₃ := popEnd_blockCounts 2 (4*n) a (by
    rw [show 2^2*(2*(4*n))=32*n by ring]; exact ha) (by decide)
  have h₄ := popEnd_blockCounts 3 (2*n) a (by
    rw [show 2^3*(2*(2*n))=32*n by ring]; exact ha) (by decide)
  have h₅ := popEnd_blockCounts 4 n a (by
    rw [show 2^4*(2*n)=32*n by ring]; exact ha) (by decide)
  change popEnd (stripe 32 16 n) 16 (popEnd (stripe 16 8 (2*n)) 8
    (popEnd (stripe 8 4 (4*n)) 4 (popWithMask (stripe 4 2 (8*n)) 2
      (popWithMask (stripe 2 1 (16*n)) 1 a)))) = _
  rw [h₂]
  change popEnd (stripe (2*2^4) (2^4) n) (2^4)
    (popEnd (stripe (2*2^3) (2^3) (2*n)) (2^3)
      (popEnd (stripe (2*2^2) (2^2) (4*n)) (2^2) (blockCounts 2 (8*n) a))) = _
  have he : 8*n=2*(4*n) := by omega
  rw [he,h₃,show 4*n=2*(2*n) by omega,h₄,h₅]

theorem radixPack_append (B n m : ℕ) (f : ℕ → ℕ) :
    radixPack B (n+m) f = radixPack B n f + B^n * radixPack B m (fun i => f (n+i)) := by
  unfold radixPack
  rw [sum_range_add,mul_sum]
  apply congrArg (_ + ·)
  refine sum_congr rfl fun i _ => ?_
  rw [pow_add]
  ring

theorem blockCounts_append (n m a b : ℕ)
    (ha : a < 2^(32*n)) (hb : b < 2^(32*m)) :
    blockCounts 5 (n+m) (a + 2^(32*n)*b) =
      blockCounts 5 n a + 2^(32*n)*blockCounts 5 m b := by
  have he : 2^(32*(n+m)) = (2:ℕ)^(32*n) * 2^(32*m) := by
    rw [Nat.mul_add,pow_add]
  have h := Nat.mul_le_mul_left (2^(32*n)) hb
  rw [Nat.mul_succ] at h
  have hB : a + 2^(32*n)*b < 2^(32*(n+m)) := by omega
  change a + 2^(32*n)*b < 2^(2^5*(n+m)) at hB
  rw [blockCounts_spec _ _ _ hB,blockCounts_spec 5 n a ha,blockCounts_spec 5 m b hb,
    radixPack_append]
  have hP : (2^2^5:ℕ)^n=2^(32*n) := by rw [← pow_mul]; rfl
  rw [hP]
  have hbit (i : ℕ) := Nat.testBit_two_pow_mul_add b ha i
  have hlow : (radixPack (2^2^5) n (fun j =>
      ∑ r ∈ range (2^5), ((a + 2^(32*n)*b).testBit (2^5*j+r)).toNat)) =
      radixPack (2^2^5) n (fun j => ∑ r ∈ range (2^5), (a.testBit (2^5*j+r)).toNat) := by
    unfold radixPack
    refine sum_congr rfl fun j hj => congrArg (fun v : ℕ => v*(2^2^5)^j) ?_
    refine sum_congr rfl fun i hi => ?_
    change ((a + 2^(32*n)*b).testBit (32*j+i)).toNat = _
    have hlt : 32*j+i < 32*n := by have := mem_range.mp hj; have : i<32 := mem_range.mp hi; omega
    rw [Nat.add_comm a, hbit, if_pos hlt]
    rfl
  rw [hlow]
  apply congrArg (_ + ·)
  apply congrArg ((2:ℕ)^(32*n) * ·)
  unfold radixPack
  refine sum_congr rfl fun j _ => congrArg (fun v : ℕ => v*(2^2^5)^j) ?_
  refine sum_congr rfl fun i _ => ?_
  change ((a + 2^(32*n)*b).testBit (32*(n+j)+i)).toNat = (b.testBit (32*j+i)).toNat
  rw [Nat.add_comm a,hbit,if_neg (by omega),show 32*(n+j)+i-32*n=32*j+i by omega]

theorem blockCounts_bound (n a : ℕ) (ha : a < 2^(32*n)) :
    blockCounts 5 n a < 2^(32*n) := by
  rw [blockCounts_spec 5 n a ha]
  have h (j : ℕ) (_ : j<n) : (∑ r ∈ range 32, (a.testBit (32*j+r)).toNat) < 2^32 := by
    have hb := rank_le (a >>> (32*j)) 32
    simp only [Nat.testBit_shiftRight] at hb
    exact hb.trans_lt (by decide)
  change radixPack (2^32) n (fun j => ∑ i ∈ range 32, (a.testBit (32*j+i)).toNat) < 2^(32*n)
  simpa only [← pow_mul] using radixPack_bound (2^32) n
    (fun j => ∑ r ∈ range 32, (a.testBit (32*j+r)).toNat) h

theorem blockCounts_zero (k n : ℕ) : blockCounts k n 0=0 := by
  rw [blockCounts_spec _ _ _ (Nat.two_pow_pos _)]
  simp [radixPack]

theorem blockCounts_grow (n m a : ℕ) (hm : n ≤ m) (ha : a<2^(32*n)) :
    blockCounts 5 m a = blockCounts 5 n a := by
  have h := blockCounts_append n (m-n) a 0 ha (Nat.two_pow_pos _)
  simpa [Nat.add_sub_cancel' hm,blockCounts_zero] using h

theorem packedPop_partial (n a bins : ℕ) (hn : n≤32*bins) (hh : 32*bins≤2097152) :
    blockCounts 5 bins (a &&& ones n) % 4294967295 =
      ∑ j ∈ range n, (a.testBit j).toNat := by
  change blockCounts 5 bins (a &&& ones n) % (2^2^5-1) = _
  rw [blockCounts_collapse]
  · have hs : range n = (range (2^5*bins)).filter (fun i => i<n) := by
      ext i
      simp only [mem_range,mem_filter]
      change i<n ↔ i<32*bins ∧ i<n
      omega
    rw [hs,sum_filter]
    refine sum_congr rfl fun i _ => ?_
    rw [Nat.testBit_land,ones_eq,Nat.testBit_two_pow_sub_one]
    by_cases h : i<n <;> simp [h]
  · exact (trim_bits_lt _ _).trans_le (Nat.pow_le_pow_right (by decide) hn)
  · exact hh.trans_lt (by decide)

def cachedSingle (ms : Masks32) (a n : ℕ) : ℕ :=
  Nat.mod (cachedLanes ms (Nat.land a (ones n))) 4294967295

def cachedScoreSeparate (ms : Masks32) (loc : ℕ × ℕ) (a n : ℕ) : ℤ × ℤ :=
  let t := Int.ofNat (cachedSingle ms a n)
  let u := Int.ofNat (cachedSingle ms (Nat.land a loc.1) n)
  let v := Int.ofNat (cachedSingle ms (Nat.land a loc.2) n)
  (Int.sub (Int.add u u) t, Int.sub (Int.add v v) t)

theorem cachedSingle_spec (w a n : ℕ) (hn : n≤32*w) (hw : 32*w≤2097152) :
    cachedSingle (masks32 w) a n = ∑ j ∈ range n, (a.testBit j).toNat := by
  let bins := (n+31)/32
  have hb : bins≤w := by dsimp [bins]; omega
  have hN : n≤32*bins := by dsimp [bins]; omega
  have h1 : a &&& ones n < 2^(32*bins) :=
    (trim_bits_lt _ _).trans_le (Nat.pow_le_pow_right (by decide) hN)
  have h2 : a &&& ones n < 2^(32*(3*w)) := h1.trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 32 (by omega)))
  change cachedLanes (laneMasks32 (3*w)) (a &&& ones n) % 4294967295 = _
  rw [blockCounts_five _ _ h2,blockCounts_grow bins _ _ (by omega) h1]
  exact packedPop_partial n a bins hN ((Nat.mul_le_mul_left 32 hb).trans hw)

theorem cachedScoreSeparate_spec (b : Bool) (w l k a n : ℕ)
    (hn : n≤2^k) (hw : n≤32*w) (hw' : 32*w≤2097152) :
    channel b (cachedScoreSeparate (masks32 w) (posMasks l k) a n) =
      ∑ j ∈ range n, if a.testBit j then raceWeight b (oddIndex (l+j)) else 0 := by
  have he : channel b (cachedScoreSeparate (masks32 w) (posMasks l k) a n) =
      2*(cachedSingle (masks32 w) (a &&& posBits b l k) n : ℤ) -
        cachedSingle (masks32 w) a n := by
    cases b <;> simp only [cachedScoreSeparate,channel,posBits,two_mul] <;> rfl
  rw [he,cachedSingle_spec _ _ _ hw hw',cachedSingle_spec _ _ _ hw hw']
  exact score_eq_sum _ _ _ _ _ hn

def cachedWholeScore (ms : Masks32) (loc : ℕ × ℕ) (k a n : ℕ) : ℤ × ℤ :=
  if 20≤k then cachedScoreSeparate ms loc a n else cachedScoreMasked ms loc a n

theorem cachedScore_spec (b : Bool) (w l k a n : ℕ)
    (hn : n≤2^k) (hw : n≤32*w) (hw' : 32*w≤2097152) :
    channel b (cachedScore (masks32 w) l k a n) =
      ∑ j ∈ range n, if a.testBit j then raceWeight b (oddIndex (l+j)) else 0 := by
  let bc := (n+31)/32
  let d := 32*bc
  let lo := ones n
  let A := a &&& lo
  let U := (a &&& posBits false l k) &&& lo
  let V := (a &&& posBits true l k) &&& lo
  have hbc : bc≤w := by dsimp [bc]; omega
  have hN : n≤d := by dsimp [d,bc]; omega
  have hd : d≤2097152 := (Nat.mul_le_mul_left 32 hbc).trans hw'
  have hbit (x : ℕ) : (x &&& lo)<2^d :=
    (trim_bits_lt _ _).trans_le (Nat.pow_le_pow_right (by decide) hN)
  let C := A+2^d*(U+2^d*V)
  have hb (u v : ℕ) (hu : u<2^d) (hv : v<2^d) : u+2^d*v < 2^(d+d) := by
    rw [pow_add]
    have hh := Nat.mul_le_mul_left (2^d) hv
    rw [Nat.mul_succ] at hh
    omega
  have hUV : U+2^d*V<2^(32*(bc+bc)) := by
    rw [Nat.mul_add]
    exact hb _ _ (hbit _) (hbit _)
  have hC : C<2^(32*(bc+(bc+bc))) := by
    have h := Nat.mul_le_mul_left (2^d) hUV
    rw [Nat.mul_succ] at h
    have he : 2^(32*(bc+(bc+bc))) = (2:ℕ)^d*2^(32*(bc+bc)) := by
      rw [Nat.mul_add,pow_add]
    have ha := hbit a
    dsimp [C]
    omega
  have hsplit : cachedLanes (masks32 w) C =
      tripleCode d (blockCounts 5 bc A) (blockCounts 5 bc U) (blockCounts 5 bc V) := by
    have hwide : C<2^(32*(3*w)) := hC.trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 32 (by omega)))
    rw [masks32,blockCounts_five _ _ hwide,blockCounts_grow (bc+(bc+bc)) (3*w) C (by omega) hC]
    unfold C
    rw [blockCounts_append bc (bc+bc) A _ (hbit _) hUV,blockCounts_append bc bc U V (hbit _) (hbit _)]
    unfold tripleCode
    rw [show 2^(2*d)=(2:ℕ)^d*2^d by rw [← pow_add]; congr 1; omega]
    ring
  have hA : blockCounts 5 bc A < 2^d := blockCounts_bound _ _ (hbit _)
  have hU : blockCounts 5 bc U < 2^d := blockCounts_bound _ _ (hbit _)
  have hV : blockCounts 5 bc V < 2^d := blockCounts_bound _ _ (hbit _)
  have hin : (Nat.shiftRight (n+31) 5 <<< 5) = d := by
    rw [Nat.shiftLeft_eq]
    have H : Nat.shiftRight (n+31) 5 = bc := by
      change (n+31) >>> 5 = _
      rw [Nat.shiftRight_eq_div_pow]
    rw [H]
    change bc * 32 = 32 * bc
    exact Nat.mul_comm _ _
  have hl (x : ℕ) : (a &&& lo) &&& x = (a &&& x) &&& lo := by ac_rfl
  let T := cachedLanes (masks32 w) C
  have hx : channel b (cachedScore (masks32 w) l k a n) =
    (if b then (2*(↑((T >>> (d+d)) % 4294967295) : ℤ))
     else (2*(↑(((T >>> d) &&& ones d) % 4294967295) : ℤ))) -
      ↑((T &&& ones d) % 4294967295) := by
    have hyd : Nat.shiftLeft (Nat.shiftRight (Nat.add n 31) 5) 5=d := hin
    simp only [cachedScore,cachedScoreMasked,hyd]
    have hin' : Nat.add (Nat.land a (ones n))
        (Nat.shiftLeft (Nat.add (Nat.land (Nat.land a (ones n)) (posMasks l k).1)
          (Nat.shiftLeft (Nat.land (Nat.land a (ones n)) (posMasks l k).2) d)) d) = C := by
      change A + (((A &&& posBits false l k) + ((A &&& posBits true l k) <<< d)) <<< d) = _
      rw [hl,hl,Nat.shiftLeft_eq,Nat.shiftLeft_eq]
      simp [C,U,V, Nat.mul_comm]
    rw [hin']
    cases b <;> simp only [channel,two_mul,Int.ofNat_eq_natCast] <;> rfl
  have ht : T &&& ones d = blockCounts 5 bc A := by
    rw [show T = cachedLanes (masks32 w) C from rfl,hsplit,ones_eq,Nat.and_two_pow_sub_one_eq_mod,tripleCode_mod _ _ _ _ hA]
  have hu : (T >>> d) &&& ones d = blockCounts 5 bc U := by
    rw [show T = cachedLanes (masks32 w) C from rfl,hsplit,Nat.shiftRight_eq_div_pow,tripleCode_div _ _ _ _ hA,ones_eq,
      Nat.and_two_pow_sub_one_eq_mod,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hU]
  have hv : T >>> (d+d) = blockCounts 5 bc V := by
    rw [show T = cachedLanes (masks32 w) C from rfl,hsplit,Nat.shiftRight_eq_div_pow,pow_add,← Nat.div_div_eq_div_mul,
      tripleCode_div _ _ _ _ hA,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt hU,zero_add]
  rw [hx,ht,hu,hv]
  cases b <;> simp only [Bool.false_eq_true,if_false,if_true] <;> 
    rw [packedPop_partial _ _ _ hN hd,packedPop_partial _ _ _ hN hd] <;>
    exact score_eq_sum _ _ _ _ _ hn

theorem cachedWholeScore_spec (b : Bool) (w l k a n : ℕ)
    (hn : n≤2^k) (hw : n≤32*w) (hw' : 32*w≤2097152) :
    channel b (cachedWholeScore (masks32 w) (posMasks l k) k a n) =
      ∑ j ∈ range n, if a.testBit j then raceWeight b (oddIndex (l+j)) else 0 := by
  unfold cachedWholeScore
  split
  · exact cachedScoreSeparate_spec b w l k a n hn hw hw'
  · exact cachedScore_spec b w l k a n hn hw hw'

end OMA.S_oeis_a379643

namespace OMA.S_oeis_a379643

open Finset

def rank64 (k a u v : ℕ) : ℕ :=
  let n := Nat.shiftLeft 1 (k-6)
  let w := Nat.shiftLeft n 6
  let a := Nat.land a (ones w)
  let t := blockCounts 6 n a
  let p := blockCounts 6 n (Nat.land a u)
  let q := blockCounts 6 n (Nat.land a v)
  makePrefix 18446744073709551616 n
    (Nat.add t (Nat.add (Nat.shiftLeft p 21) (Nat.shiftLeft q 42)))

theorem sum_block_ranges (d n : ℕ) (f : ℕ → ℕ) :
    (∑ j ∈ range n, ∑ r ∈ range d, f (d*j+r)) = ∑ i ∈ range (d*n), f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, Nat.mul_succ, sum_range_add]

theorem masked_rank_le (a mask n : ℕ) :
    (∑ i ∈ range n, ((a &&& mask).testBit i).toNat) ≤ 
      ∑ i ∈ range n, (a.testBit i).toNat := by
  refine sum_le_sum fun i _ => ?_
  rw [Nat.testBit_land]
  cases a.testBit i <;> cases mask.testBit i <;> decide

theorem rank_prefix_le (a m n : ℕ) (hm : m ≤ n) :
    (∑ i ∈ range m, (a.testBit i).toNat) ≤ 
      ∑ i ∈ range n, (a.testBit i).toNat :=
  sum_le_sum_of_subset (range_mono hm)

theorem rank_with_mask_le (a x n : ℕ) (h : ∀ i < n, x.testBit i=true → a.testBit i=true) :
    (∑ i ∈ range n, (x.testBit i).toNat) ≤ ∑ i ∈ range n, (a.testBit i).toNat := by
  refine sum_le_sum fun i hi => ?_
  by_cases hx : x.testBit i=true
  · rw [hx,h _ (mem_range.mp hi) hx]
  · have hf : x.testBit i = false := by cases h : x.testBit i <;> simp_all
    rw [hf]; exact Nat.zero_le _

set_option maxHeartbeats 1000000 in
theorem rank64_spec (k a u v j : ℕ) (hk₀ : 6 ≤ k)
    (hcap : (∑ i ∈ range (2^k), (a.testBit i).toNat) < 2^21)
    (hj : j < 2^(k-6)) :
    readDigit 64 (rank64 k a u v) j =
      tripleCode 21
        (∑ i ∈ range (64*(j+1)), (a.testBit i).toNat)
        (∑ i ∈ range (64*(j+1)), ((a &&& u).testBit i).toNat)
        (∑ i ∈ range (64*(j+1)), ((a &&& v).testBit i).toNat) := by
  let n := 2^(k-6)
  let w := 64*n
  have hw : w = 2^k := by
    dsimp [w,n]
    rw [show (64:ℕ)=2^6 by decide,← pow_add,show 6+(k-6)=k by omega]
  let f (x j : ℕ) := ∑ i ∈ range 64, (x.testBit (64*j+i)).toNat
  let t := f a
  let p := f (a &&& u)
  let q := f (a &&& v)
  let F := fun j => tripleCode 21 (t j) (p j) (q j)
  have hblk (x : ℕ) : blockCounts 6 n (x &&& ones w) = radixPack (2^64) n (f x) := by
    rw [blockCounts_spec 6 n _ (trim_bits_lt x w)]
    unfold radixPack
    refine sum_congr rfl fun j hj => ?_
    have he' : (∑ r ∈ range (2^6), ((x &&& ones w).testBit (2^6*j+r)).toNat) = f x j := by
      change (∑ r ∈ range 64, ((x &&& ones w).testBit (64*j+r)).toNat) = _
      dsimp only [f]
      refine sum_congr rfl fun i hi => ?_
      have hJ := mem_range.mp hj
      have hI := mem_range.mp hi
      have hw' : 64*j+i < w := by unfold w; omega
      rw [Nat.testBit_land,ones_eq,Nat.testBit_two_pow_sub_one]
      simp [hw']
    change (_ : ℕ) * (2^64)^j = f x j * (2^64)^j
    exact congrArg (fun x : ℕ => x * (2^64)^j) he'
  have hblkU (x : ℕ) : blockCounts 6 n ((a &&& ones w) &&& x) =
      radixPack (2^64) n (f (a &&& x)) := by
    rw [show (a &&& ones w) &&& x = (a &&& x) &&& ones w by ac_rfl,hblk]
  have htab : rank64 k a u v = makePrefix (2^64) n (radixPack (2^64) n F) := by
    have hn : Nat.shiftLeft 1 (k-6) = n := shiftOne _
    have hs : Nat.shiftLeft n 6 = 64*n := by change n <<< 6 = _; simp [Nat.shiftLeft_eq,Nat.mul_comm]
    simp only [rank64,hn,hs]
    change makePrefix (2^64) n (blockCounts 6 n (a &&& ones w) +
      ((blockCounts 6 n ((a &&& ones w) &&& u) <<< 21) +
        (blockCounts 6 n ((a &&& ones w) &&& v) <<< 42))) = _
    rw [hblk,hblkU,hblkU,Nat.shiftLeft_eq,Nat.shiftLeft_eq,
      Nat.mul_comm _ (2^21),Nat.mul_comm _ (2^42),← tripleCode_pack]
    simp [F,tripleCode,Nat.add_assoc,t,p,q]
  have hsum (m : ℕ) (hm : m ≤ n) : (∑ j ∈ range m, F j) < 2^64-1 := by
    have hb (x : ℕ) (hx : ∀ i, i < w → x.testBit i=true → a.testBit i=true) :
        (∑ j ∈ range m, f x j) < 2^21 := by
      dsimp only [f]
      rw [sum_block_ranges 64 m (fun i => (x.testBit i).toNat)]
      have hm' : 64*m ≤ w := Nat.mul_le_mul_left _ hm
      exact ((rank_with_mask_le _ _ _ (fun i hi => hx i (hi.trans_le hm'))).trans
        (rank_prefix_le _ _ _ (hm'.trans_eq hw))).trans_lt hcap
    have hmask (x i : ℕ) (_ : i < w) : (a &&& x).testBit i=true → a.testBit i=true := by
      rw [Nat.testBit_land,Bool.and_eq_true]; exact And.left
    dsimp only [F]
    rw [tripleCode_sum]
    have hup := tripleCode_lt 21 63 _ _ _ (by decide)
      (hb a (fun _ _ h => h)) (hb (a &&& u) (hmask u)) (hb (a &&& v) (hmask v))
    exact hup.trans_le (by decide)
  rw [htab,makePrefix_spec _ _ _ (by decide) (hsum n le_rfl),readDigit_eq,pow_mul,
    radixPack_digit _ _ _ _ (by decide) hj]
  · dsimp only [F,t,p,q,f]
    rw [tripleCode_sum,
      sum_block_ranges 64 (j+1) (fun i => (a.testBit i).toNat),
      sum_block_ranges 64 (j+1) (fun i => ((a &&& u).testBit i).toNat),
      sum_block_ranges 64 (j+1) (fun i => ((a &&& v).testBit i).toNat)]
  · exact fun j hj => (hsum _ (by omega)).trans_le (Nat.sub_le _ _)

def wordPop (a : ℕ) : ℕ :=
  let b := popWithMask 6148914691236517205 1 a
  let c := popWithMask 3689348814741910323 2 b
  let d := popWithMask 1085102592571150095 4 c
  Nat.mod d 255

theorem wordPop_eq (a : ℕ) : wordPop a = Nat.mod (blockCounts 3 8 a) 255 := by
  simp only [wordPop,blockCounts,shiftOne,popWithMask,popStage]
  rw [show stripe (Nat.mul 2 (2^0)) (2^0) (2*(2*8)) = 6148914691236517205 by decide +kernel,
      show stripe (Nat.mul 2 (2^1)) (2^1) (2*8) = 3689348814741910323 by decide +kernel,
      show stripe (Nat.mul 2 (2^2)) (2^2) 8 = 1085102592571150095 by decide +kernel]
  rfl

theorem wordPop_spec (a n : ℕ) (hn : n ≤ 64) :
    wordPop (a &&& ones n) = ∑ j ∈ range n, (a.testBit j).toNat := by
  rw [wordPop_eq]
  change blockCounts 3 8 (a &&& ones n) % (2^(2^3)-1) = _
  rw [blockCounts_collapse]
  · have hx : range n = (range (2^3*8)).filter (fun i => i < n) := by
      ext i
      simp only [mem_range,mem_filter]
      change i < n ↔ i < 64 ∧ i < n
      omega
    rw [hx,sum_filter]
    refine sum_congr rfl fun i _ => ?_
    rw [Nat.testBit_land,ones_eq,Nat.testBit_two_pow_sub_one]
    by_cases h : i < n <;> simp [h]
  · exact (trim_bits_lt a n).trans_le (Nat.pow_le_pow_right (by decide) hn)
  · decide

def rankHead (tab m : ℕ) : ℕ :=
  if m = 0 then 0 else numField tab (m-1) 64 18446744073709551615

def wordScore (a u v n : ℕ) : ℤ × ℤ :=
  let t := Int.ofNat (wordPop (Nat.land a (ones n)))
  let p := Int.ofNat (wordPop (Nat.land (Nat.land a u) (ones n)))
  let q := Int.ofNat (wordPop (Nat.land (Nat.land a v) (ones n)))
  (Int.sub (Int.add p p) t, Int.sub (Int.add q q) t)

def rankAtFast (a u v tab n : ℕ) : ℤ × ℤ :=
  let m := Nat.shiftRight n 6
  let b := Nat.land n 63
  let h := rankHead tab m
  let frag := Nat.shiftRight a (Nat.shiftLeft m 6)
  addPair (splitCounts 21 h) (wordScore frag u v b)

theorem rankHead_spec (k a u v m : ℕ) (hk₀ : 6 ≤ k)
    (hcap : (∑ i ∈ range (2^k), (a.testBit i).toNat) < 2^21)
    (hm : m ≤ 2^(k-6)) :
    rankHead (rank64 k a u v) m =
      tripleCode 21
        (∑ i ∈ range (64*m), (a.testBit i).toNat)
        (∑ i ∈ range (64*m), ((a &&& u).testBit i).toNat)
        (∑ i ∈ range (64*m), ((a &&& v).testBit i).toNat) := by
  cases m with
  | zero => simp [rankHead,tripleCode]
  | succ m =>
    have h : m < 2^(k-6) := by omega
    simp only [rankHead, Nat.succ_ne_zero, if_false, Nat.succ_sub_one]
    rw [show 18446744073709551615 = ones 64 by decide, numField_eq,
      rank64_spec _ _ _ _ _ hk₀ hcap h]

theorem shifted_weight (b : Bool) (l m i : ℕ) :
    raceWeight b (oddIndex (l+64*m+i)) = raceWeight b (oddIndex (l+i)) := by
  unfold raceWeight
  rw [show oddIndex (l+64*m+i)%8 = oddIndex (l+i)%8 by unfold oddIndex; omega]

set_option maxHeartbeats 1000000 in
theorem rankAtFast_spec (b : Bool) (l k a n : ℕ) (hk₀ : 6 ≤ k)
    (hcap : (∑ i ∈ range (2^k), (a.testBit i).toNat) < 2^21)
    (hn : n ≤ 2^k) :
    channel b (rankAtFast a (posMasks l k).1 (posMasks l k).2
      (rank64 k a (posMasks l k).1 (posMasks l k).2) n) =
      ∑ i ∈ range n, if a.testBit i then raceWeight b (oddIndex (l+i)) else 0 := by
  let m := n/64
  let r := n%64
  let frag := a >>> (64*m)
  have hk : 64*2^(k-6) = 2^k := by
    rw [show (64:ℕ)=2^6 by decide,← pow_add,show 6+(k-6)=k by omega]
  have hmod : 64*m+r=n := (Nat.add_comm ..).trans (Nat.mod_add_div ..)
  have hr : r < 64 := Nat.mod_lt _ (by decide)
  have hm₀ : 64*m ≤ 2^k := by omega
  have hm : m ≤ 2^(k-6) := by rw [← hk] at hm₀; omega
  have hcnt : (∑ i ∈ range (64*m), (a.testBit i).toNat) < 2^21 :=
    (rank_prefix_le _ _ _ hm₀).trans_lt hcap
  have hhead : channel b (splitCounts 21
      (rankHead (rank64 k a (posMasks l k).1 (posMasks l k).2) m)) =
        ∑ i ∈ range (64*m), if a.testBit i then raceWeight b (oddIndex (l+i)) else 0 := by
    rw [rankHead_spec _ _ _ _ _ hk₀ hcap hm, splitCounts_code _ _ _ _ hcnt
      ((masked_rank_le _ _ _).trans_lt hcnt) ((masked_rank_le _ _ _).trans_lt hcnt)]
    cases b
    · exact score_eq_sum false l k a (64*m) hm₀
    · exact score_eq_sum true l k a (64*m) hm₀
  have hlocal : channel b (wordScore frag (posMasks l k).1 (posMasks l k).2 r) =
      2*(↑(∑ j ∈ range r, ((frag &&& posBits b l k).testBit j).toNat) : ℤ) -
        ↑(∑ j ∈ range r, (frag.testBit j).toNat) := by
    have hsmall (x : ℕ) := wordPop_spec x r hr.le
    cases b
    · rw [two_mul]
      change (wordPop ((frag &&& posBits false l k) &&& ones r) : ℤ) +
        (wordPop ((frag &&& posBits false l k) &&& ones r) : ℤ) - wordPop (frag &&& ones r) = _
      rw [hsmall,hsmall]
    · rw [two_mul]
      change (wordPop ((frag &&& posBits true l k) &&& ones r) : ℤ) +
        (wordPop ((frag &&& posBits true l k) &&& ones r) : ℤ) - wordPop (frag &&& ones r) = _
      rw [hsmall,hsmall]
  have hs : Nat.shiftRight n 6 = m := by
    change n >>> 6 = _
    rw [Nat.shiftRight_eq_div_pow]
  have hland : Nat.land n 63 = r := Nat.and_two_pow_sub_one_eq_mod n 6
  have hshift : Nat.shiftLeft m 6 = 64*m := by
    change m <<< 6 = _
    rw [Nat.shiftLeft_eq,Nat.mul_comm]
  unfold rankAtFast
  dsimp only []
  rw [hs,hland,hshift,channel_add]
  change channel b (splitCounts 21 (rankHead (rank64 k a (posMasks l k).1 (posMasks l k).2) m)) +
    channel b (wordScore frag (posMasks l k).1 (posMasks l k).2 r) = _
  rw [hhead,hlocal]
  conv_rhs => rw [← hmod, sum_range_add]
  apply congrArg ((∑ i ∈ range (64*m), if a.testBit i then raceWeight b (oddIndex (l+i)) else 0) + ·)
  rw [Nat.cast_sum,Nat.cast_sum,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [land_posBits,maskPositive_bit _ _ _ _ _ (by have := mem_range.mp hj; omega),
    Nat.testBit_shiftRight,← Nat.add_assoc l (64*m) j,shifted_weight]
  by_cases h : a.testBit (64*m+j)
  · have hodd : oddIndex (l+j)%2=1 := by unfold oddIndex; omega
    have he := raceWeight_odd_cases b (oddIndex (l+j)) hodd
    by_cases hs' : raceWeight b (oddIndex (l+j)) = 1
    · simp [h,hs']
    · simpa [h,hs'] using he.symm
  · simp [h]

end OMA.S_oeis_a379643

namespace OMA.S_oeis_a379643

open Finset

def bitIndices (n a : ℕ) : Finset ℕ := (range n).filter (fun i => a.testBit i = true)

theorem lt_pow_of_high_zero (a n : ℕ) (h : ∀ i, n ≤ i → a.testBit i = false) :
    a < 2^n := by
  by_contra! hle
  have ha : a ≠ 0 := by have := Nat.two_pow_pos n; omega
  exact Bool.noConfusion ((h a.log2 ((Nat.le_log2 ha).mpr hle)).symm.trans (Nat.testBit_log2 ha))

theorem bit_clear_bound (n a : ℕ) (ha : a ≠ 0) (hn : a < 2^(n+1)) :
    a ^^^ (1 <<< a.log2) < 2^n := by
  have hmax := (Nat.log2_lt ha).mpr hn
  apply lt_pow_of_high_zero
  intro j hj
  have he : j=a.log2 ∨ a.log2 < j := by omega
  rw [Nat.testBit_xor, show (1 <<< a.log2) = 2^a.log2 by simp [Nat.shiftLeft_eq], Nat.testBit_two_pow]
  rcases he with rfl | hlt
  · simp [Nat.testBit_log2 ha]
  · have hb : a.testBit j = false := Nat.testBit_lt_two_pow
        (Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) hlt))
    simp only [hb, decide_eq_false hlt.ne, Bool.false_xor]

theorem bitIndices_clear (n a : ℕ) (ha : a ≠ 0) (hn : a < 2^(n+1)) :
    bitIndices n (a ^^^ (1 <<< a.log2)) = (bitIndices (n+1) a).erase a.log2 := by
  have hb := bit_clear_bound n a ha hn
  ext i
  have hpow : (1 <<< a.log2) = 2^a.log2 := by simp [Nat.shiftLeft_eq]
  simp only [bitIndices, mem_filter, mem_range, mem_erase, Nat.testBit_xor, hpow,
    Nat.testBit_two_pow]
  by_cases he : i=a.log2
  · simp [he,Nat.testBit_log2 ha]
  · have hh : ∀ h : a.testBit i = true, i ≠ n := by
      intro h eq
      subst i
      have h₀ := Nat.testBit_lt_two_pow hb
      rw [Nat.testBit_xor, hpow, Nat.testBit_two_pow] at h₀
      simp only [h, decide_eq_false (Ne.symm he), Bool.xor_false, Bool.true_eq_false] at h₀
    simp only [he, Ne.symm he, decide_false, Bool.xor_false, not_false_eq_true, true_and]
    constructor
    · exact fun h => ⟨he,by omega,h.2⟩
    · exact fun h => ⟨by have := hh h.2.2; omega,h.2.2⟩

def msbSearch : Nat → Nat → Nat
  | 0, _ => 0
  | s+1, x =>
    let step := Nat.shiftLeft 1 s
    let hi := Nat.shiftRight x step
    if hi = 0 then msbSearch s x else Nat.add step (msbSearch s hi)

theorem log2_shift (a i : ℕ) (h : (a >>> i)≠0) :
    a.log2 = i+(a >>> i).log2 := by
  have hpos : 0 < a := by
    by_contra! hh
    have ha : a=0 := by omega
    exact h (by simp [ha])
  have hlo : 2^((a >>> i).log2) ≤ a >>> i := Nat.log2_self_le h
  have hhi : a >>> i < 2^((a >>> i).log2+1) := Nat.lt_log2_self
  have hℓ : i+(a >>> i).log2 ≤ a.log2 := by
    apply (Nat.le_log2 hpos.ne').mpr
    rw [Nat.shiftRight_eq_div_pow, Nat.le_div_iff_mul_le (Nat.two_pow_pos _)] at hlo
    simpa [Nat.shiftRight_eq_div_pow,pow_add,Nat.mul_comm] using hlo
  have hh : a.log2 < i+(a >>> i).log2+1 := by
    apply (Nat.log2_lt hpos.ne').mpr
    rw [Nat.shiftRight_eq_div_pow,Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)] at hhi
    simpa [Nat.shiftRight_eq_div_pow,Nat.add_assoc,pow_add,Nat.mul_comm,Nat.mul_left_comm] using hhi
  omega

theorem msbSearch_spec (s x : ℕ) (h : x < 2^(2^s)) : msbSearch s x = x.log2 := by
  induction s generalizing x with
  | zero =>
    change x<2 at h
    interval_cases x <;> decide
  | succ s ih =>
    rw [msbSearch,shiftOne]
    change (if (x >>> 2^s)=0 then _ else _) = _
    by_cases ht : (x >>> 2^s)=0
    · have hlow : x<2^(2^s) := by
        rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff] at ht
        exact ht.resolve_left (Nat.two_pow_pos _).ne'
      rw [if_pos ht,ih x hlow]
    · have hh : (x >>> 2^s)<2^(2^s) := by
        rw [Nat.shiftRight_eq_div_pow,Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),
          ← pow_add,← two_mul, Nat.mul_comm 2 (2^s),← pow_succ]
        exact h
      rw [if_neg ht]
      change 2^s + msbSearch s (x >>> 2^s) = _
      rw [ih _ hh]
      exact (log2_shift _ _ ht).symm

def bitTop (x : ℕ) : ℕ :=
  if x≤18446744073709551615 then msbSearch 6 x else msbSearch 14 x

theorem bitTop_spec (n x : ℕ) (hn : n≤16384) (hx : x<2^n) : bitTop x = x.log2 := by
  unfold bitTop
  split
  · apply msbSearch_spec
    change x<18446744073709551616
    omega
  · exact msbSearch_spec 14 x (hx.trans_le (Nat.pow_le_pow_right (by decide) hn))

def bitFold {α : Type} (f : α → ℕ → α) : ℕ → ℕ → α → α
  | 0, _, a => a
  | fuel+1, bits, a =>
    if bits=0 then a
    else
      let i := bitTop bits
      bitFold f fuel (Nat.xor bits (Nat.shiftLeft 1 i)) (f a i)

theorem bitFold_channel (b : Bool) (f : ℕ → ℤ × ℤ) (n bits : ℕ) (a : ℤ × ℤ)
    (hn : n ≤ 16384) (h : bits < 2^n) :
    channel b (bitFold (fun s i => addPair s (f i)) n bits a) =
      channel b a + ∑ i ∈ bitIndices n bits, channel b (f i) := by
  induction n generalizing a bits with
  | zero => simp [bitFold, bitIndices]
  | succ n ih =>
    by_cases hb : bits=0
    · simp [bitFold, hb, bitIndices]
    · rw [bitFold, if_neg hb]
      dsimp only []
      rw [bitTop_spec _ _ hn h]
      have hn' := bit_clear_bound n bits hb h
      change channel b (bitFold _ n (bits ^^^ (1 <<< bits.log2))
        (addPair a (f bits.log2))) = _
      have hm : bits.log2 ∈ bitIndices (n+1) bits :=
        mem_filter.mpr ⟨mem_range.mpr ((Nat.log2_lt hb).mpr h),Nat.testBit_log2 hb⟩
      rw [ih _ _ (by omega) hn', channel_add, bitIndices_clear n bits hb h, add_assoc,
        add_sum_erase (s := bitIndices (n+1) bits) (f := fun i => channel b (f i)) hm]

def bitFoldWords {α : Type} (f : α → ℕ → α) :
    ℕ → ℕ → ℕ → α → α
  | 0, _, _, s => s
  | n+1, base, bits, s =>
    let w := Nat.land bits 18446744073709551615
    let t := bitFold (fun a j => f a (base+j)) 64 w s
    bitFoldWords f n (base+64) (Nat.shiftRight bits 64) t

theorem bitFoldWords_channel (b : Bool) (f : ℕ → ℤ × ℤ) (n base bits : ℕ) (a : ℤ × ℤ)
    (h : bits < 2^(64*n)) :
    channel b (bitFoldWords (fun s i => addPair s (f i)) n base bits a) =
      channel b a + ∑ i ∈ bitIndices (64*n) bits, channel b (f (base+i)) := by
  induction n generalizing base a bits with
  | zero => simp [bitFoldWords, bitIndices]
  | succ n ih =>
    have hl : bits &&& ones 64 < 2^64 := trim_bits_lt _ _
    have hh : bits >>> 64 < 2^(64*n) := by
      rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add]
      simpa [Nat.mul_succ] using h
    rw [bitFoldWords]
    change channel b (bitFoldWords _ n (base+64) (bits >>> 64)
      (bitFold _ 64 (bits &&& 18446744073709551615) a)) = _
    rw [ih _ _ _ hh, show (18446744073709551615 : ℕ) = ones 64 by decide,
      bitFold_channel _ _ _ _ _ (by decide) hl, add_assoc]
    congr 1
    simp only [bitIndices, sum_filter]
    rw [show 64*(n+1) = 64+64*n by omega, sum_range_add]
    congr 1
    · refine sum_congr rfl fun j hj => ?_
      change (if (bits &&& ones 64).testBit j then _ else _) = _
      rw [Nat.testBit_land,ones_eq,Nat.testBit_two_pow_sub_one]
      simp [mem_range.mp hj]
    · refine sum_congr rfl fun j _ => ?_
      rw [Nat.testBit_shiftRight, Nat.add_assoc]

end OMA.S_oeis_a379643

namespace OMA.S_oeis_a379643

open Finset

def querySpan (l z q : ℕ) : ℕ := Nat.sub (Nat.shiftRight (Nat.add (Nat.div z q) 1) 1) l

def rawGroupFrom (tab lower z d mask : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | n+1, nums, acc =>
    let q := Nat.land nums 65535
    let t := Nat.div z q
    let data := numField tab (Nat.shiftRight (Nat.sub t lower) 1) d mask
    rawGroupFrom tab lower z d mask n (Nat.shiftRight nums 16) (Nat.add acc data)

def rawGroup (tab index z d mask : Nat) : Nat → Nat → Nat → Nat :=
  rawGroupFrom tab (2*index+1) z d mask

theorem rawGroup_index (t i : ℕ) :
    (t-(2*i+1)) >>> 1 = ((t-1)/2)-i := by
  rw [Nat.shiftRight_eq_div_pow]
  simp only [pow_one]
  omega

theorem rawGroup_fold (tab i z d : ℕ) :
    rawGroup tab i z d (ones d) = foldPacked 16 (accumulatePacked d i z tab) := by
  funext n nums acc
  induction n generalizing nums acc with
  | zero => rfl
  | succ n ih =>
    unfold rawGroup at ih ⊢
    rw [rawGroupFrom,foldPacked,ih]
    congr 1
    rw [show 65535 = ones 16 by decide,numField_eq]
    change _ + readDigit d tab ((z/(nums &&& ones 16)-(2*i+1)) >>> 1) = _
    rw [rawGroup_index]
    rfl

theorem span_eq (l z q : ℕ) : querySpan l z q = oddCount (z/q)-l := by
  unfold querySpan
  change ((z/q+1) >>> 1)-l = _
  rw [Nat.shiftRight_eq_div_pow]
  rfl

theorem listSlice_nodup {α : Type*} (ps : List α) (h : ps.Nodup) (i n : ℕ) :
    ((ps.drop i).take n).Nodup :=
  (List.take_sublist _ _).nodup ((List.drop_sublist _ _).nodup h)

def countPack (l k a n : ℕ) (r : ℕ) : ℕ :=
  tripleCode r
    (∑ j ∈ range n, (a.testBit j).toNat)
    (∑ j ∈ range n, ((a &&& posBits false l k).testBit j).toNat)
    (∑ j ∈ range n, ((a &&& posBits true l k).testBit j).toNat)

theorem rawGroup_score (b : Bool) (l k a z : ℕ) (ps : List ℕ) (i n : ℕ)
    (hl : i+n ≤ ps.length) (hq : ∀ q ∈ ps, q < 65536)
    (hnd : ps.Nodup) (hsize : n < 512)
    (ht : ∀ q ∈ (ps.drop i).take n, 0 < querySpan l z q ∧ querySpan l z q ≤ 2^k) :
    let r := k+9
    let tab := counts3 (3*r) r l k a
    channel b (splitCounts r (rawGroup tab l z (3*r) (ones (3*r)) n
      (Nat.shiftRight (encodeList 16 ps) (Nat.shiftLeft i 4)) 0)) =
      ∑ q ∈ ((ps.drop i).take n).toFinset,
        ∑ j ∈ range (querySpan l z q),
          if a.testBit j then raceWeight b (oddIndex (l+j)) else 0 := by
  dsimp only []
  let r := k+9
  let tab := counts3 (3*r) r l k a
  let S := ((ps.drop i).take n).toFinset
  change channel b (splitCounts r (rawGroup tab l z (3*r) (ones (3*r)) n
    ((encodeList 16 ps) >>> (i <<< 4)) 0)) = ∑ q ∈ S, _
  rw [show (i <<< 4) = 16*i by simp [Nat.shiftLeft_eq, Nat.mul_comm],
    rawGroup_fold]
  have he := packedRow_sum 16 (3*r) l z tab i n ps (fun q h => hq q h) hl
  erw [he]
  rw [← List.sum_toFinset _ (listSlice_nodup ps hnd i n)]
  have hread (q : ℕ) (h : q ∈ S) :
      readDigit (3*r) tab (((z/q-1)/2)-l) = countPack l k a (querySpan l z q) r := by
    have hspan := ht q (List.mem_toFinset.mp h)
    have he : ((z/q-1)/2)-l = querySpan l z q-1 := by rw [span_eq]; unfold oddCount; omega
    rw [he, counts3_spec _ _ _ _ _ _ (by dsimp [r]; omega) le_rfl (by omega),
      show querySpan l z q-1+1 = querySpan l z q by omega]
    rfl
  rw [sum_congr rfl hread]
  let t (bits q : ℕ) := ∑ j ∈ range (querySpan l z q), (bits.testBit j).toNat
  change channel b (splitCounts r (∑ q ∈ S, tripleCode r (t a q)
    (t (a &&& posBits false l k) q) (t (a &&& posBits true l k) q))) = _
  have hcard : S.card < 512 := by
    dsimp [S]
    rw [List.toFinset_card_of_nodup (listSlice_nodup ps hnd i n), List.length_take]
    omega
  have hb (bits : ℕ) : ∑ q ∈ S, t bits q < 2^r := by
    have he (q : ℕ) (hq' : q ∈ S) : t bits q ≤ 2^k :=
      (rank_le _ _).trans (ht _ (List.mem_toFinset.mp hq')).2
    have hsum := sum_le_sum he
    rw [sum_const, smul_eq_mul] at hsum
    have hlt : S.card * 2^k < 2^r := by
      dsimp [r]
      rw [pow_add, Nat.mul_comm (2^k)]
      exact Nat.mul_lt_mul_of_pos_right (show S.card < 2^9 by omega) (Nat.two_pow_pos _)
    exact hsum.trans_lt hlt
  rw [tripleCode_sum, splitCounts_code _ _ _ _ (hb _) (hb _) (hb _)]
  cases b <;> simp only [channel, Nat.cast_sum, mul_sum, ← sum_sub_distrib]
  all_goals
    refine sum_congr rfl fun q hq' => ?_
    exact score_eq_sum _ l k a _ (ht _ (List.mem_toFinset.mp hq')).2

def denseGroup (l k tab p lo hi : ℕ) (pre : ℤ × ℤ) (g : ℕ × ℕ × ℕ) : ℤ × ℤ :=
  let a := numField g.2.2 (oddCount lo) 16 65535
  let b := numField g.2.2 (oddCount hi) 16 65535
  if a < b then
    let n := Nat.sub b a
    let nums := Nat.shiftRight g.2.1 (Nat.shiftLeft a 4)
    let r := k+9
    let d := 3*r
    let ww := splitCounts r (rawGroup tab l (Nat.div witnessX p) d (ones d) n nums 0)
    let u := Int.add ww.1 (Int.mul pre.1 (Int.ofNat n))
    let v := Int.add ww.2 (Int.mul pre.2 (Int.ofNat n))
    signedPair (Nat.mul p g.1) u v
  else (0,0)

def denseRow (l k tab p : ℕ) (pre : ℤ × ℤ) : ℤ × ℤ :=
  let z := Nat.div witnessX p
  let upper := 2*l+1
  let lower := upper+2*(Nat.shiftLeft 1 k)
  let lo := max p (Nat.div z lower)
  let hi := min cutoffY (Nat.div z upper)
  if lo < hi then
    groups.foldl (fun acc g => addPair acc (denseGroup l k tab p lo hi pre g)) (0,0)
  else (0,0)

def denseChunk (l k tab a n : ℕ) (pre : ℤ × ℤ) : ℤ × ℤ :=
  foldPacked 16 (fun s p => addPair s (denseRow l k tab p pre)) n
    (Nat.shiftRight qTbl (Nat.shiftLeft a 4)) (0,0)

theorem channel_fold {α : Type*} (b : Bool) (xs : List α) (f : α → ℤ × ℤ) (a : ℤ × ℤ) :
    channel b (xs.foldl (fun s x => addPair s (f x)) a) =
      channel b a + (xs.map (fun x => channel b (f x))).sum := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons, ih, channel_add, List.map_cons, List.sum_cons, add_assoc]

theorem cofactorGroup_sorted (r : ℕ) : (cofactorGroup r).Pairwise (· < ·) :=
  (List.isChain_iff_pairwise.mp basePrimes_chain).filter _

theorem group_encode_field (r : ℕ) :
    (baseGroupRow r).2.1 = encodeList 16 (cofactorGroup r) := rfl

theorem cofactorGroup_odd (r q : ℕ) (hq : q ∈ cofactorGroup r) :
    q.Prime ∧ q%2=1 ∧ q ≤ 17437 ∧ q%8=r := by
  obtain ⟨hp,hr⟩ := List.mem_filter.mp hq
  exact ⟨(basePrimes_spec q |>.mp hp).1,(basePrimes_spec q |>.mp hp).2.1,
    (basePrimes_spec q |>.mp hp).2.2,beq_iff_eq.mp hr⟩

set_option maxRecDepth 32768 in
theorem cofactorGroup_length_bound (r : ℕ) (hr : r ∈ ([1,3,5,7] : List ℕ)) :
    (cofactorGroup r).length < 512 := by
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl <;> decide +kernel

theorem denseGroup_spec (b : Bool) (l k bits p lo hi r₀ : ℕ) (pre : ℤ × ℤ)
    (hr : r₀ ∈ ([1,3,5,7] : List ℕ)) (hp : p%2=1)
    (hl : lo ≤ hi) (hh : hi ≤ 17437)
    (ht : ∀ q ∈ cofactorGroup r₀, lo < q → q ≤ hi →
      0 < querySpan l (witnessX/p) q ∧ querySpan l (witnessX/p) q ≤ 2^k) :
    let r := k+9
    let tab := counts3 (3*r) r l k bits
    channel b (denseGroup l k tab p lo hi pre (baseGroupRow r₀)) =
      ∑ q ∈ ((cofactorGroup r₀).filter (fun x => decide (lo < x ∧ x ≤ hi))).toFinset,
        raceWeight b (p*q) * (channel b pre +
          ∑ j ∈ range (querySpan l (witnessX/p) q),
            if bits.testBit j then raceWeight b (oddIndex (l+j)) else 0) := by
  classical
  dsimp only []
  let ps := cofactorGroup r₀
  let a := (ps.filter (fun q => decide (q ≤ lo))).length
  let e := (ps.filter (fun q => decide (q ≤ hi))).length
  let L := (ps.drop a).take (e-a)
  have hslice : L = ps.filter (fun q => decide (lo < q ∧ q ≤ hi)) :=
    filter_slice ps lo hi (cofactorGroup_sorted r₀) hl
  have he : e ≤ ps.length := List.length_filter_le _ _
  have ha : a ≤ e := by
    have hl' := filter_prefix ps lo (cofactorGroup_sorted r₀)
    have he' := filter_prefix ps hi (cofactorGroup_sorted r₀)
    have hsub : List.Sublist (ps.filter (fun q => decide (q ≤ lo)))
        (ps.filter (fun q => decide (q ≤ hi))) := by
      apply List.Sublist.trans (l₂ := (ps.filter (fun q => decide (q ≤ hi))).filter
        (fun q => decide (q ≤ lo))) _ List.filter_sublist
      simp only [List.filter_filter]
      have hf : ps.filter (fun q => decide (q ≤ lo) && decide (q ≤ hi)) =
          ps.filter (fun q => decide (q ≤ lo)) := by
        apply List.filter_congr
        intro q _
        by_cases h : q ≤ lo
        · simp [h,h.trans hl]
        · simp [h]
      rw [hf]
    exact hsub.length_le
  have hspan (q : ℕ) (hq : q∈L) :
      0 < querySpan l (witnessX/p) q ∧ querySpan l (witnessX/p) q ≤ 2^k := by
    rw [hslice] at hq
    obtain ⟨hmem,hh⟩ := List.mem_filter.mp hq
    exact ht q hmem (of_decide_eq_true hh).1 (of_decide_eq_true hh).2
  have hq (q : ℕ) (hq : q∈ps) : q < 65536 :=
    (cofactorGroup_odd r₀ q hq).2.2.1.trans_lt (by decide)
  have hnd := (cofactorGroup_sorted r₀).imp Nat.ne_of_lt
  have hs₀ : e-a < 512 := ((Nat.sub_le _ _).trans he).trans_lt (cofactorGroup_length_bound r₀ hr)
  rw [← hslice]
  dsimp only [denseGroup]
  rw [groupCount_spec _ _ hr (hl.trans hh), groupCount_spec _ _ hr hh, group_encode_field]
  change channel b (if a < e then _ else (0,0)) = _
  by_cases he' : a < e
  · rw [if_pos he']
    have hprod : p*r₀%2=1 := by
      have hr' : r₀%2=1 := by
        have : r₀=1 ∨ r₀=3 ∨ r₀=5 ∨ r₀=7 := by simpa using hr
        rcases this with (rfl|rfl|rfl|rfl) <;> decide
      rw [Nat.mul_mod,hp,hr']
    change channel b (signedPair (p*r₀) _ _) = _
    rw [channel_signed _ _ _ _ hprod]
    let W := splitCounts (k+9) (rawGroup (counts3 (3*(k+9)) (k+9) l k bits) l (witnessX/p)
      (3*(k+9)) (ones (3*(k+9))) (e-a) (Nat.shiftRight (encodeList 16 ps) (Nat.shiftLeft a 4)) 0)
    have hW : channel b (Int.add W.1 (Int.mul pre.1 (Int.ofNat (e-a))),
        Int.add W.2 (Int.mul pre.2 (Int.ofNat (e-a)))) =
        channel b W + channel b pre * (↑(e-a) : ℤ) := by cases b <;> rfl
    change raceWeight b (p*r₀) * channel b
      (Int.add W.1 (Int.mul pre.1 (Int.ofNat (e-a))),
        Int.add W.2 (Int.mul pre.2 (Int.ofNat (e-a)))) = _
    rw [hW]
    dsimp only [W]
    rw [rawGroup_score b l k bits (witnessX/p) ps a (e-a) (by omega) hq hnd hs₀ hspan]
    have hcard : L.toFinset.card = e-a := by
      rw [List.toFinset_card_of_nodup (listSlice_nodup ps hnd a (e-a))]
      change ((ps.drop a).take (e-a)).length = _
      rw [List.length_take, List.length_drop, min_eq_left (by omega)]
    have hsum : channel b pre * (↑(e-a) : ℤ) = ∑ q ∈ L.toFinset, channel b pre := by
      rw [sum_const,hcard,nsmul_eq_mul, mul_comm]
    rw [hsum]
    change raceWeight b (p*r₀) *
      ((∑ q ∈ L.toFinset, ∑ j ∈ range (querySpan l (witnessX/p) q),
          if bits.testBit j then raceWeight b (oddIndex (l+j)) else 0) +
        ∑ q ∈ L.toFinset, channel b pre) = _
    rw [← sum_add_distrib,mul_sum]
    refine sum_congr rfl fun q hq' => ?_
    have hq₀ := List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_toFinset.mp hq'))
    have hq₁ := (cofactorGroup_odd r₀ q hq₀).2.2.2
    have hw : raceWeight b (p*q) = raceWeight b (p*r₀) := by
      rw [raceWeight_mul, raceWeight_mul, ← raceWeight_mod b q, hq₁]
    rw [hw, add_comm (channel b pre)]
  · rw [if_neg he']
    have hn : e-a=0 := by omega
    change channel b (0,0) = ∑ q ∈ ((ps.drop a).take (e-a)).toFinset, _
    rw [hn]
    cases b <;> simp [channel]

def denseRowLo (l k p : ℕ) : ℕ :=
  max p ((witnessX/p)/(2*(l+2^k)+1))

def denseRowHi (l p : ℕ) : ℕ :=
  min cutoffY ((witnessX/p)/(2*l+1))

theorem querySpan_iff (l w z q : ℕ) (hq : 0 < q) :
    (0 < querySpan l z q ∧ querySpan l z q ≤ w) ↔
      z/(2*(l+w)+1) < q ∧ q ≤ z/(2*l+1) := by
  rw [span_eq]
  have h₁ : l < oddCount (z/q) ↔ 2*l+1 ≤ z/q := by unfold oddCount; omega
  have h₂ : oddCount (z/q) ≤ l+w ↔ z/q < 2*(l+w)+1 := by unfold oddCount; omega
  have h₃ : 2*l+1 ≤ z/q ↔ q ≤ z/(2*l+1) := by
    rw [Nat.le_div_iff_mul_le hq, Nat.le_div_iff_mul_le (by omega), Nat.mul_comm q]
  have h₄ : z/q < 2*(l+w)+1 ↔ z/(2*(l+w)+1) < q := by
    rw [Nat.div_lt_iff_lt_mul hq, Nat.div_lt_iff_lt_mul (by omega), Nat.mul_comm q]
  constructor
  · intro h
    exact ⟨h₄.mp (h₂.mp (by omega)),h₃.mp (h₁.mp (by omega))⟩
  · intro h
    have ha := h₁.mpr (h₃.mpr h.2)
    have hb := h₂.mpr (h₄.mpr h.1)
    omega

theorem raceResidues_four (q : ℕ) (hq : q%2=1) :
    q%8 ∈ ([1,3,5,7] : List ℕ).toFinset := by
  have ht := Nat.mod_lt q (show 0 < 8 by decide)
  have he : q%8%2=1 := by omega
  interval_cases q%8 <;> first | decide | contradiction

set_option maxRecDepth 4096 in
theorem denseRow_spec (b : Bool) (l k bits p : ℕ) (pre : ℤ × ℤ) (hp : p%2=1) (hp₂ : 2 ≤ p) :
    let r := k+9
    let tab := counts3 (3*r) r l k bits
    channel b (denseRow l k tab p pre) =
      ∑ q ∈ abovePivots (denseRowHi l p) (denseRowLo l k p),
        raceWeight b (p*q) * (channel b pre +
          ∑ j ∈ range (querySpan l (witnessX/p) q),
            if bits.testBit j then raceWeight b (oddIndex (l+j)) else 0) := by
  dsimp only []
  let lo := denseRowLo l k p
  let hi := denseRowHi l p
  let r := k+9
  let tab := counts3 (3*r) r l k bits
  let F := fun q => raceWeight b (p*q) * (channel b pre +
          ∑ j ∈ range (querySpan l (witnessX/p) q),
            if bits.testBit j then raceWeight b (oddIndex (l+j)) else 0)
  have hhi : hi ≤ 17437 := Nat.min_le_left _ _
  have he : (2*l+1)+2*Nat.shiftLeft 1 k = 2*(l+2^k)+1 := by rw [shiftOne]; omega
  unfold denseRow
  dsimp only []
  rw [he]
  change channel b (if lo < hi then _ else (0,0)) = ∑ q ∈ abovePivots hi lo, F q
  by_cases hl : lo < hi
  · rw [if_pos hl,baseGroupRows_data,channel_fold]
    have hzero : channel b (0,0) = 0 := by cases b <;> rfl
    rw [hzero,zero_add,List.map_map,← List.sum_toFinset _
      (show ([1,3,5,7] : List ℕ).Nodup by decide)]
    let S := abovePivots hi lo
    rw [← sum_fiberwise_of_maps_to (s := S) (t := ([1,3,5,7] : List ℕ).toFinset)
      (g := fun q => q%8) (fun q hq => by
        obtain ⟨⟨_,hq'⟩,hlo⟩ := (mem_abovePivots _ _ _).mp hq
        have hp' : p ≤ lo := Nat.le_max_left _ _
        exact raceResidues_four q (Nat.odd_iff.mp (hq'.eq_two_or_odd'.resolve_left (by omega)))) F]
    refine sum_congr rfl fun r₀ hr₀ => ?_
    change channel b (denseGroup l k tab p lo hi pre (baseGroupRow r₀)) = _
    rw [denseGroup_spec b l k bits p lo hi r₀ pre (List.mem_toFinset.mp hr₀) hp hl.le hhi]
    · apply congrArg (fun s : Finset ℕ => ∑ q ∈ s, F q)
      ext q
      simp only [List.mem_toFinset,List.mem_filter,decide_eq_true_eq,cofactorGroup,
        beq_iff_eq,mem_filter,mem_abovePivots,S,basePrimes_spec]
      constructor
      · rintro ⟨⟨⟨hpr,_,_⟩,hrq⟩,hlq,hhq⟩
        exact ⟨⟨⟨hhq,hpr⟩,hlq⟩,hrq⟩
      · rintro ⟨⟨⟨hhq,hpr⟩,hlq⟩,hrq⟩
        have hp' : p ≤ lo := Nat.le_max_left _ _
        exact ⟨⟨⟨hpr,Nat.odd_iff.mp (hpr.eq_two_or_odd'.resolve_left (by omega)),hhq.trans hhi⟩,hrq⟩,hlq,hhq⟩
    · intro q hmem hlo hhq
      apply (querySpan_iff l (2^k) (witnessX/p) q (cofactorGroup_odd _ _ hmem).1.pos).mpr
      exact ⟨(Nat.le_max_right _ _).trans_lt hlo,hhq.trans (Nat.min_le_right _ _)⟩
  · rw [if_neg hl]
    have H : abovePivots hi lo = ∅ := by
      ext q
      simp only [mem_abovePivots,notMem_empty,iff_false]
      omega
    rw [H,sum_empty]
    cases b <;> rfl

theorem denseChunk_list (b : Bool) (l k tab a n : ℕ) (pre : ℤ × ℤ)
    (hn : a+n ≤ basePrimes.length) :
    channel b (denseChunk l k tab a n pre) =
      (((basePrimes.drop a).take n).map (fun p => channel b (denseRow l k tab p pre))).sum := by
  rw [denseChunk,baseAllPacked_data,show Nat.shiftLeft a 4=16*a by
      change a <<< 4 = _; simp [Nat.shiftLeft_eq, Nat.mul_comm],
    foldPacked_slice _ _ _ _ _ (fun p hp => ((basePrimes_spec _).mp hp).2.2.trans_lt (by decide)) hn,
    channel_fold]
  cases b <;> simp [channel]

def densePlo (l w : ℕ) : ℕ :=
  max smallPivotCut (witnessX/(cutoffY*(2*(l+w)+1)))

def densePhi (l : ℕ) : ℕ :=
  min cutoffY (Nat.sqrt (witnessX/(2*l+1)))

theorem densePlo_le (l w : ℕ) (hl : denseBase ≤ l) : densePlo l w ≤ 17437 := by
  have ht : 17439 ≤ 2*(l+w)+1 := by change 8719 ≤ l at hl; omega
  have ha : 17437*17439 ≤ cutoffY*(2*(l+w)+1) := Nat.mul_le_mul_left _ ht
  have hdiv : witnessX/(cutoffY*(2*(l+w)+1)) ≤ witnessX/(17437*17439) :=
    Nat.div_le_div_left ha (by decide)
  have hb : witnessX/(17437*17439) ≤ 17437 := by decide +kernel
  exact max_le (by decide) (hdiv.trans hb)

theorem denseRow_bounds (l k p q : ℕ) (hq : q.Prime) :
    q∈abovePivots (denseRowHi l p) (denseRowLo l k p) ↔
      q∈abovePivots cutoffY p ∧ l < denseBound (p,q) ∧ denseBound (p,q) ≤ l+2^k := by
  have h := querySpan_iff l (2^k) (witnessX/p) q hq.pos
  rw [span_eq, Nat.div_div_eq_div_mul] at h
  simp only [mem_abovePivots,denseRowHi,denseRowLo,Nat.max_lt,
    Nat.le_min,denseBound]
  change ((q ≤ cutoffY ∧ q ≤ witnessX/p/(2*l+1)) ∧ q.Prime) ∧
    (p < q ∧ witnessX/p/(2*(l+2^k)+1) < q) ↔ _
  constructor
  · rintro ⟨⟨⟨hqy,hqlo⟩,_⟩,hpq,hqhi⟩
    have H := h.mpr ⟨hqhi,hqlo⟩
    exact ⟨⟨⟨hqy,hq⟩,hpq⟩,by omega,by omega⟩
  · rintro ⟨⟨⟨hqy,_⟩,hpq⟩,hl,hh⟩
    have H := h.mp ⟨by omega,by omega⟩
    exact ⟨⟨⟨hqy,H.2⟩,hq⟩,hpq,H.1⟩

set_option maxRecDepth 65536 in
theorem densePivot_needed (l k p q : ℕ) (hp : p∈abovePivots cutoffY smallPivotCut)
    (hq : q∈abovePivots (denseRowHi l p) (denseRowLo l k p)) :
    densePlo l (2^k) < p ∧ p ≤ densePhi l := by
  obtain ⟨⟨hpy,hprime⟩,hps⟩ := (mem_abovePivots _ _ _).mp hp
  have hq' := (mem_abovePivots _ _ _).mp hq
  have hrow := (denseRow_bounds l k p q hq'.1.2).mp hq
  have hqy : q≤cutoffY := ((mem_abovePivots _ _ _).mp hrow.1).1.1
  have hpq : p<q := ((mem_abovePivots _ _ _).mp hrow.1).2
  have h₁ := hq'.1
  have h₂ := hq'.2
  have hZ : witnessX/p < q*(2*(l+2^k)+1) :=
    (Nat.div_lt_iff_lt_mul (by omega)).mp ((Nat.le_max_right _ _).trans_lt h₂)
  have hlt : witnessX < (q*(2*(l+2^k)+1))*p :=
    (Nat.div_lt_iff_lt_mul hprime.pos).mp hZ
  have hL : witnessX < p*(cutoffY*(2*(l+2^k)+1)) := by
    have h := Nat.mul_le_mul_right p (Nat.mul_le_mul_right (2*(l+2^k)+1) hqy)
    have he := hlt.trans_le h
    simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using he
  have hpL : witnessX/(cutoffY*(2*(l+2^k)+1)) < p :=
    (Nat.div_lt_iff_lt_mul (Nat.mul_pos (by decide : 0 < cutoffY) (by omega))).mpr hL
  have hqH : q*(2*l+1) ≤ witnessX/p :=
    (Nat.le_div_iff_mul_le (by omega)).mp (h₁.1.trans (Nat.min_le_right _ _))
  have hpH : p*p*(2*l+1) ≤ witnessX := by
    have h := (Nat.le_div_iff_mul_le hprime.pos).mp
      ((Nat.mul_le_mul_right _ hpq.le).trans hqH)
    simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h
  have hPhi : p ≤ Nat.sqrt (witnessX/(2*l+1)) :=
    Nat.le_sqrt.mpr ((Nat.le_div_iff_mul_le (Nat.succ_pos (2*l))).mpr hpH)
  change (max smallPivotCut (witnessX/(cutoffY*(2*(l+2^k)+1))) < p) ∧
    p ≤ min cutoffY (Nat.sqrt (witnessX/(2*l+1)))
  exact ⟨max_lt hps hpL,le_min hpy hPhi⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000 in
theorem denseTile_spec (b : Bool) (l k bits : ℕ) (pre : ℤ × ℤ)
    (hl : denseBase ≤ l)
    (hp : ∀ i < 2^k, bits.testBit i = true ↔ (oddIndex (l+i)).Prime)
    (hpre : channel b pre = primeWindow b denseBase l) :
    let r := k+9
    let tab := counts3 (3*r) r l k bits
    let a := primeCount (densePlo l (2^k))
    let e := primeCount (densePhi l)
    channel b (denseChunk l k tab a (e-a) pre) =
      closedQueries denseLeaves denseBound (denseWeight b) (primeWindow b denseBase) l (2^k) := by
  classical
  dsimp only []
  let r := k+9
  let tab := counts3 (3*r) r l k bits
  let lo := densePlo l (2^k)
  let hi := densePhi l
  let a := primeCount lo
  let e := primeCount hi
  let P := abovePivots cutoffY smallPivotCut
  let P' := abovePivots hi lo
  let F := fun p q => denseWeight b (p,q) * (primeWindow b denseBase l +
    primeTile b l (denseBound (p,q)-l))
  let G := fun p => ∑ q ∈ abovePivots (denseRowHi l p) (denseRowLo l k p), F p q
  have ha : a = _ := primeCount_spec lo (densePlo_le _ _ hl)
  have hh : hi ≤ 17437 := Nat.min_le_left _ _
  have he : e = _ := primeCount_spec hi hh
  have hleng : e ≤ basePrimes.length := he.trans_le (List.length_filter_le _ _)
  have ha' : a ≤ basePrimes.length := ha.trans_le (List.length_filter_le _ _)
  have hP' : P' ⊆ P := by
    intro p hp'
    obtain ⟨⟨h₁,h₂⟩,h₃⟩ := (mem_abovePivots _ _ _).mp hp'
    exact (mem_abovePivots _ _ _).mpr
      ⟨⟨h₁.trans (Nat.min_le_left _ _),h₂⟩,(Nat.le_max_left _ _).trans_lt h₃⟩
  rw [closedQueries_local _ _ _ _ _ _ _ hl, sum_filter]
  change channel b (denseChunk l k tab a (e-a) pre) = ∑ z ∈ denseLeaves,
    (fun p q => if l < denseBound (p,q) ∧ denseBound (p,q) ≤ l+2^k
      then F p q else 0) z.1 z.2
  rw [denseLeaves_sum (fun p q => if l < denseBound (p,q) ∧ denseBound (p,q) ≤ l+2^k then F p q else 0)]
  have hRows : (∑ p ∈ P, ∑ q ∈ abovePivots cutoffY p,
      if l < denseBound (p,q) ∧ denseBound (p,q) ≤ l+2^k then F p q else 0) =
      ∑ p ∈ P', G p := by
    calc
      _ = ∑ p ∈ P, G p := by
        refine sum_congr rfl fun p hp' => ?_
        rw [← sum_filter]
        apply congrArg (fun s : Finset ℕ => ∑ q ∈ s, F p q)
        ext q
        by_cases hq : q.Prime
        · rw [mem_filter,denseRow_bounds _ _ _ _ hq]
        · simp [mem_abovePivots,hq]
      _ = _ := by
        symm
        apply sum_subset hP'
        intro p hp hp'
        unfold G
        refine sum_eq_zero fun q hq => ?_
        obtain ⟨hlo,hhi⟩ := densePivot_needed _ _ _ _ hp hq
        exact False.elim (hp' ((mem_abovePivots _ _ _).mpr ⟨⟨hhi,
          ((mem_abovePivots _ _ _).mp hp).1.2⟩,hlo⟩))
  rw [hRows,denseChunk_list _ _ _ _ _ _ _ (by omega)]
  let L := (basePrimes.drop a).take (e-a)
  rw [← List.sum_toFinset _ (listSlice_nodup _ basePrimes_nodup _ _)]
  have hlist : L.toFinset = P' := by
    by_cases hlo : lo ≤ hi
    · have hF : L = basePrimes.filter (fun p => decide (lo < p ∧ p ≤ hi)) := by
        dsimp only [L]; rw [ha,he,filter_slice _ _ _ (List.isChain_iff_pairwise.mp basePrimes_chain) hlo]
      rw [hF]
      ext p
      simp only [P',List.mem_toFinset,List.mem_filter,decide_eq_true_eq,basePrimes_spec,mem_abovePivots]
      constructor
      · exact fun h => ⟨⟨h.2.2,h.1.1⟩,h.2.1⟩
      · rintro ⟨⟨hpi,hpr⟩,hpl⟩
        have hlow : 132 ≤ lo := Nat.le_max_left _ _
        exact ⟨⟨hpr,Nat.odd_iff.mp (hpr.eq_two_or_odd'.resolve_left (by omega)),hpi.trans hh⟩,hpl,hpi⟩
    · have hlen : e ≤ a := by
        have hlow := filter_prefix basePrimes lo (List.isChain_iff_pairwise.mp basePrimes_chain)
        have hhigh := filter_prefix basePrimes hi (List.isChain_iff_pairwise.mp basePrimes_chain)
        have hh' : (basePrimes.filter (fun p => decide (p ≤ lo))).filter (fun p => decide (p ≤ hi)) =
            basePrimes.filter (fun p => decide (p ≤ hi)) := by
          rw [List.filter_filter]
          apply List.filter_congr
          intro p _
          by_cases hp' : p ≤ hi
          · simp [hp',hp'.trans (by omega : hi ≤ lo)]
          · simp [hp']
        have hsub := (List.filter_sublist (l := basePrimes.filter (fun p => decide (p ≤ lo)))
          (p := fun p => decide (p ≤ hi))).length_le
        rw [hh'] at hsub
        exact he.trans_le (hsub.trans_eq ha.symm)
      dsimp only [L]
      rw [Nat.sub_eq_zero_of_le hlen,List.take_zero,List.toFinset_nil]
      ext p
      simp only [P',notMem_empty,mem_abovePivots,false_iff]
      omega
  change (∑ p ∈ L.toFinset, channel b (denseRow l k tab p pre)) = _
  rw [hlist]
  refine sum_congr rfl fun p hp' => ?_
  have hp'' := (mem_abovePivots _ _ _).mp (hP' hp')
  have hodd := Nat.odd_iff.mp (hp''.1.2.eq_two_or_odd'.resolve_left (by
    have hh : smallPivotCut < p := hp''.2
    change 132 < p at hh
    omega))
  rw [denseRow_spec b l k bits p pre hodd hp''.1.2.two_le]
  refine sum_congr rfl fun q hq => ?_
  have hq' := (mem_abovePivots _ _ _).mp hq
  have hspan : querySpan l (witnessX/p) q = denseBound (p,q)-l := by
    rw [span_eq,Nat.div_div_eq_div_mul]; rfl
  obtain ⟨_,hb,hb'⟩ := (denseRow_bounds _ _ _ _ hq'.1.2).mp hq
  rw [hspan,hpre]
  change _ = raceWeight b (p*q) * (primeWindow b denseBase l +
    primeTile b l (denseBound (p,q)-l))
  rw [primeTile_spec]
  apply congrArg (fun v : ℤ => raceWeight b (p*q)*(primeWindow b denseBase l+v))
  refine sum_congr rfl fun i hi => ?_
  have h := lt_of_lt_of_le (mem_range.mp hi) (show denseBound (p,q)-l ≤ 2^k by omega)
  by_cases hz : bits.testBit i = true
  · simp [hz,(hp i h).mp hz]
  · simp [hz,mt (hp i h).mpr hz]

end OMA.S_oeis_a379643

namespace OMA.S_oeis_a379643

open Finset

def primeRanks (l k a : ℕ) : ℕ :=
  if k ≤ 15 then counts3 (3*(k+9)) (k+9) l k a
  else rank64 k a (posMasks l k).1 (posMasks l k).2

def rankLookup (l k a tab n : ℕ) : ℤ × ℤ :=
  if k ≤ 15 then
    let r := k+9
    splitCounts r (numField tab (Nat.sub n 1) (3*r) (ones (3*r)))
  else rankAtFast a (posMasks l k).1 (posMasks l k).2 tab n

theorem rankLookup_spec (b : Bool) (l k a n : ℕ)
    (hcap : (∑ i ∈ range (2^k), (a.testBit i).toNat) < 2^21)
    (hn : n ≤ 2^k) (hn' : 0 < n) :
    channel b (rankLookup l k a (primeRanks l k a) n) =
      ∑ j ∈ range n, if a.testBit j then raceWeight b (oddIndex (l+j)) else 0 := by
  by_cases h : k ≤ 15
  · simp only [primeRanks, rankLookup, h, if_true]
    rw [numField_eq]
    exact counts3_score _ _ _ _ _ _ _ (by omega) le_rfl hn hn'
  · have hk' : 6 ≤ k := by omega
    simp only [primeRanks, rankLookup, h, if_false]
    exact rankAtFast_spec _ _ _ _ _ hk' hcap hn

def semiLo (l w : ℕ) : ℕ :=
  oddCount (max cutoffY (Nat.div witnessX (2*(l+w)+1)))

def semiHi (l : ℕ) : ℕ :=
  oddCount (min 2302655 (Nat.div witnessX (2*l+1)))

def semiFaster (l k a tab pivotBits : ℕ) (pre : ℤ × ℤ) : ℤ × ℤ :=
  let w := Nat.shiftLeft 1 k
  let lo := semiLo l w
  let hi := semiHi l
  let c := Nat.sub hi lo
  if c = 0 then (0,0)
  else
    let pivots := Nat.land (Nat.shiftRight pivotBits lo) (ones c)
    bitFoldWords (fun s i =>
      let p := 2*i+1
      let r := querySpan l witnessX p
      let value := addPair pre (rankLookup l k a tab r)
      addPair s (signedPair p value.1 value.2))
        ((c+63)/64) lo pivots (0,0)

theorem semi_range (l w p : ℕ) (ho : p%2=1) :
    (semiLo l w ≤ p/2 ∧ p/2 < semiHi l) ↔
      cutoffY < p ∧ p ≤ witnessX.sqrt ∧ l < semiBound p ∧ semiBound p ≤ l+w := by
  have hp : 0 < p := by omega
  have hs : witnessX.sqrt = 2302655 := by decide +kernel
  have hspan := querySpan_iff l w witnessX p hp
  rw [span_eq] at hspan
  have he : (semiLo l w ≤ p/2 ∧ p/2 < semiHi l) ↔
      cutoffY < p ∧ p ≤ 2302655 ∧
      witnessX/(2*(l+w)+1) < p ∧ p ≤ witnessX/(2*l+1) := by
    have h : (semiLo l w ≤ p/2 ∧ p/2 < semiHi l) ↔
        max cutoffY (witnessX/(2*(l+w)+1)) < p ∧
          p ≤ min 2302655 (witnessX/(2*l+1)) := by
      let a := max cutoffY (witnessX/(2*(l+w)+1))
      let b := min 2302655 (witnessX/(2*l+1))
      change ((a+1)/2 ≤ p/2 ∧ p/2 < (b+1)/2) ↔ a<p ∧ p≤b
      omega
    rw [h,Nat.max_lt,Nat.le_min]
    tauto
  rw [he,← hs]
  have h : l < semiBound p ∧ semiBound p ≤ l+w ↔
      0 < oddCount (witnessX/p)-l ∧ oddCount (witnessX/p)-l ≤ w := by
    unfold semiBound
    omega
  rw [h,hspan]

set_option maxRecDepth 4096 in
theorem semiFaster_spec (b : Bool) (l k a pivots : ℕ) (pre : ℤ × ℤ)
    (hcap : (∑ i ∈ range (2^k), (a.testBit i).toNat) < 2^21) (hl : semiBase ≤ l)
    (hp : ∀ i < semiBase, pivots.testBit i = true ↔ (oddIndex i).Prime)
    (hprime : ∀ i < 2^k, a.testBit i = true ↔ (oddIndex (l+i)).Prime)
    (hpre : channel b pre = primeWindow b semiBase l) :
    channel b (semiFaster l k a (primeRanks l k a) pivots pre) =
      closedQueries semiPivots semiBound (raceWeight b) (primeWindow b semiBase) l (2^k) := by
  classical
  let w := 2^k
  let lo := semiLo l w
  let hi := semiHi l
  let c := hi-lo
  let S := semiPivots.filter (fun p => l < semiBound p ∧ semiBound p ≤ l+w)
  let bits := (pivots >>> lo) &&& ones c
  let F := fun i =>
    let p := oddIndex i
    let r := querySpan l witnessX p
    let value := addPair pre (rankLookup l k a (primeRanks l k a) r)
    signedPair p value.1 value.2
  have hbound : hi ≤ semiBase := by
    dsimp [hi,semiHi,semiBase,oddCount]
    have := Nat.min_le_left 2302655 (witnessX/(2*l+1))
    omega
  have hsqrt : witnessX.sqrt = 2302655 := by decide +kernel
  have hS (p : ℕ) : p∈S ↔ p.Prime ∧ p%2=1 ∧ lo ≤ p/2 ∧ p/2 < hi := by
    have he : p%2=1 → ((lo ≤ p/2 ∧ p/2 < hi) ↔
        cutoffY < p ∧ p ≤ witnessX.sqrt ∧ l < semiBound p ∧ semiBound p ≤ l+w) :=
      semi_range l w p
    simp only [S,mem_filter,semiPivots,mem_abovePivots]
    constructor
    · rintro ⟨⟨⟨hle,hpr⟩,hlo⟩,h₁,h₂⟩
      have hh : p ≠ 2 := by
        have cp : 2 ≤ cutoffY := by decide
        omega
      have ho := Nat.odd_iff.mp (hpr.eq_two_or_odd'.resolve_left hh)
      exact ⟨hpr,ho,(he ho).mpr ⟨hlo,hle,h₁,h₂⟩⟩
    · rintro ⟨hpr,ho,h₁,h₂⟩
      obtain ⟨hlo,hle,hw₁,hw₂⟩ := (he ho).mp ⟨h₁,h₂⟩
      exact ⟨⟨⟨hle,hpr⟩,hlo⟩,hw₁,hw₂⟩
  rw [closedQueries_local b semiPivots semiBound (raceWeight b) semiBase l w hl]
  change _ = ∑ p ∈ S, raceWeight b p * (primeWindow b semiBase l + primeTile b l (semiBound p-l))
  simp only [semiFaster,shiftOne]
  change channel b (if c=0 then (0,0) else
    bitFoldWords (fun s i => addPair s (F i)) ((c+63)/64) lo bits (0,0)) = _
  by_cases hc : c=0
  · rw [if_pos hc]
    have hnil : S=∅ := by
      ext p
      rw [hS]
      simp only [notMem_empty,iff_false]
      rintro ⟨_,_,h₁,h₂⟩
      dsimp [c] at hc
      omega
    rw [hnil,sum_empty]
    cases b <;> rfl
  · rw [if_neg hc]
    let len := 64*((c+63)/64)
    have hlen : c ≤ len := by dsimp [len]; omega
    have hbits : bits < 2^len :=
      (trim_bits_lt _ _).trans_le (Nat.pow_le_pow_right (by decide) hlen)
    rw [bitFoldWords_channel _ _ _ _ _ _ hbits,show channel b (0,0) = 0 by cases b <;> rfl, zero_add]
    let A := bitIndices len bits
    have hA (i : ℕ) : i∈A ↔ i < c ∧ (oddIndex (lo+i)).Prime := by
      simp only [A,bitIndices,mem_filter,mem_range,bits,Nat.testBit_land,Nat.testBit_shiftRight,
        ones_eq,Nat.testBit_two_pow_sub_one,Bool.and_eq_true,decide_eq_true_eq]
      constructor
      · rintro ⟨_,hbit,hic⟩
        have hh : lo+i < semiBase := by dsimp [c] at hic; omega
        exact ⟨hic,(hp _ hh).mp hbit⟩
      · rintro ⟨hic,hpr⟩
        have hh : lo+i < semiBase := by dsimp [c] at hic; omega
        exact ⟨hic.trans_le hlen,(hp _ hh).mpr hpr,hic⟩
    have himage : A.image (fun i => oddIndex (lo+i)) = S := by
      ext p
      rw [mem_image,hS]
      constructor
      · rintro ⟨i,hi,rfl⟩
        obtain ⟨hi,hpr⟩ := (hA i).mp hi
        have he : oddIndex (lo+i)/2 = lo+i := by unfold oddIndex; omega
        rw [he]
        exact ⟨hpr,by unfold oddIndex; omega,by omega,by dsimp [c] at hi; omega⟩
      · rintro ⟨hpr,ho,h₁,h₂⟩
        have he : oddIndex (lo+(p/2-lo)) = p := by unfold oddIndex; omega
        exact ⟨p/2-lo,(hA _).mpr ⟨by dsimp [c]; omega,by rwa [he]⟩,he⟩
    rw [← himage,sum_image (fun i _ j _ e => by unfold oddIndex at e; omega)]
    refine sum_congr rfl fun i hi => ?_
    have hmem : oddIndex (lo+i)∈S := himage ▸ mem_image_of_mem _ hi
    have hh := (mem_filter.mp hmem).2
    let p := oddIndex (lo+i)
    have hspan : 0 < querySpan l witnessX p ∧ querySpan l witnessX p ≤ w := by
      rw [span_eq]
      change l < oddCount (witnessX/p) ∧ oddCount (witnessX/p) ≤ l+w at hh
      omega
    dsimp only [F]
    rw [channel_signed _ _ _ _ (by unfold oddIndex; omega),channel_add, hpre,
      rankLookup_spec _ _ _ _ _ hcap hspan.2 hspan.1, primeTile_spec]
    rw [show querySpan l witnessX (oddIndex (lo+i)) = semiBound (oddIndex (lo+i))-l from span_eq _ _ _]
    apply congrArg (fun x : ℤ => raceWeight b (oddIndex (lo+i)) * (primeWindow b semiBase l+x))
    refine sum_congr rfl fun j hj => ?_
    have hJ := (mem_range.mp hj).trans_le
      (show semiBound (oddIndex (lo+i))-l ≤ 2^k from by
        simpa only [span_eq,semiBound,p,w] using hspan.2)
    by_cases h : a.testBit j = true
    · simp [h,(hprime _ hJ).mp h]
    · simp [h,mt (hprime _ hJ).mpr h]

end OMA.S_oeis_a379643

namespace OMA.S_oeis_a379643

open Finset

def groupedRoughQuery (f : ℕ → ℤ × ℤ) (lo hi : ℕ) : ℤ × ℤ :=
  groups.foldl (fun total g =>
    let a := numField g.2.2 (oddCount lo) 16 65535
    let e := numField g.2.2 (oddCount hi) 16 65535
    addPair total (if a < e then
      let v := foldPacked 16 (fun s q => addPair s (f q)) (Nat.sub e a)
        (Nat.shiftRight g.2.1 (Nat.shiftLeft a 4)) (0,0)
      signedPair g.1 v.1 v.2
    else (0,0))) (0,0)

theorem groupedRoughQuery_group (b : Bool) (f : ℕ → ℤ × ℤ) (lo hi r : ℕ)
    (hlo : lo ≤ hi) (hhi : hi ≤ 17437) (hr : r ∈ ([1,3,5,7] : List ℕ)) :
    let g := baseGroupRow r
    let a := numField g.2.2 (oddCount lo) 16 65535
    let e := numField g.2.2 (oddCount hi) 16 65535
    channel b (if a < e then
        let v := foldPacked 16 (fun s q => addPair s (f q)) (e-a)
          (Nat.shiftRight g.2.1 (Nat.shiftLeft a 4)) (0,0)
        signedPair g.1 v.1 v.2
      else (0,0)) =
      ∑ q ∈ ((cofactorGroup r).filter (fun q => decide (lo<q ∧ q≤hi))).toFinset,
        raceWeight b q * channel b (f q) := by
  classical
  let ps := cofactorGroup r
  let a := (ps.filter (fun q => decide (q ≤ lo))).length
  let e := (ps.filter (fun q => decide (q ≤ hi))).length
  let L := (ps.drop a).take (e-a)
  have hslice : L = ps.filter (fun q => decide (lo<q ∧ q≤hi)) :=
    filter_slice ps lo hi (cofactorGroup_sorted r) hlo
  have he : e≤ps.length := List.length_filter_le _ _
  have ha : a≤ps.length := List.length_filter_le _ _
  have hq (q : ℕ) (hq : q∈ps) : q<65536 :=
    (cofactorGroup_odd r q hq).2.2.1.trans_lt (by decide)
  have hnd := (cofactorGroup_sorted r).imp Nat.ne_of_lt
  have hr₀ : r%2=1 := by
    have h : r=1 ∨ r=3 ∨ r=5 ∨ r=7 := by simpa using hr
    rcases h with (rfl|rfl|rfl|rfl) <;> decide
  dsimp only []
  rw [groupCount_spec _ _ hr (hlo.trans hhi),groupCount_spec _ _ hr hhi,group_encode_field,← hslice]
  change channel b (if a<e then _ else (0,0)) = _
  by_cases h : a<e
  · rw [if_pos h]
    have hshift : Nat.shiftLeft a 4 = 16*a := by
      change a <<< 4 = _
      simp [Nat.shiftLeft_eq,Nat.mul_comm]
    have hf := foldPacked_slice 16 (fun s q => addPair s (f q)) a (e-a) ps hq
      (show a+(e-a) ≤ ps.length by omega) (0,0)
    change channel b (signedPair r
      (foldPacked 16 (fun s q => addPair s (f q)) (e-a)
        (Nat.shiftRight (encodeList 16 ps) (Nat.shiftLeft a 4)) (0,0)).1 _) = _
    rw [hshift,hf,channel_signed _ _ _ _ hr₀]
    change raceWeight b r * channel b (L.foldl (fun s q => addPair s (f q)) (0,0)) = _
    rw [channel_fold,show channel b (0,0)=0 by cases b <;> rfl,zero_add,
      ← List.sum_toFinset _ (listSlice_nodup _ hnd _ _),mul_sum]
    refine sum_congr rfl fun q hq' => ?_
    have hmem := List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_toFinset.mp hq'))
    rw [← raceWeight_mod b q,(cofactorGroup_odd r q hmem).2.2.2]
  · rw [if_neg h]
    change channel b (0,0) = ∑ q ∈ ((ps.drop a).take (e-a)).toFinset, _
    rw [Nat.sub_eq_zero_of_le (by omega : e≤a)]
    cases b <;> simp [channel]

set_option maxRecDepth 4096 in
theorem groupedRoughQuery_spec (b : Bool) (f : ℕ → ℤ × ℤ) (lo hi : ℕ)
    (hlo : 2≤lo) (h₁ : lo≤hi) (h₂ : hi≤17437) :
    channel b (groupedRoughQuery f lo hi) =
      ∑ q ∈ abovePivots hi lo, raceWeight b q * channel b (f q) := by
  classical
  unfold groupedRoughQuery
  let A : List ℕ := [1,3,5,7]
  let S := abovePivots hi lo
  let P := fun q => raceWeight b q * channel b (f q)
  let F := fun g : ℕ × ℕ × ℕ =>
    let a := numField g.2.2 (oddCount lo) 16 65535
    let e := numField g.2.2 (oddCount hi) 16 65535
    if a<e then
      let v := foldPacked 16 (fun s q => addPair s (f q)) (e-a)
        (Nat.shiftRight g.2.1 (Nat.shiftLeft a 4)) (0,0)
      signedPair g.1 v.1 v.2
    else (0,0)
  have he : channel b (groups.foldl (fun s g => addPair s (F g)) (0,0)) =
      ∑ r ∈ A.toFinset, channel b (F (baseGroupRow r)) := by
    rw [baseGroupRows_data,channel_fold,show channel b (0,0)=0 by cases b <;> rfl,
      zero_add,List.map_map,← List.sum_toFinset _ (by decide : A.Nodup)]
    rfl
  have H (q : ℕ) (hq : q∈S) : q%8∈A.toFinset := by
    obtain ⟨⟨_,hp⟩,hql⟩ := (mem_abovePivots _ _ _).mp hq
    exact raceResidues_four q (Nat.odd_iff.mp (hp.eq_two_or_odd'.resolve_left (by omega)))
  have hsum := sum_fiberwise_of_maps_to H P
  change channel b (groups.foldl (fun s g => addPair s (F g)) (0,0)) = _
  rw [he,← hsum]
  refine sum_congr rfl fun r hr => ?_
  have hr' : r∈([1,3,5,7] : List ℕ) := List.mem_toFinset.mp hr
  have hspec := groupedRoughQuery_group b f lo hi r h₁ h₂ hr'
  dsimp only [] at hspec
  unfold F
  rw [hspec]
  apply congrArg (fun s : Finset ℕ => ∑ q ∈ s, P q)
  ext q
  simp only [S,mem_filter,mem_abovePivots,List.mem_toFinset,List.mem_filter,
    cofactorGroup,decide_eq_true_eq,beq_iff_eq,basePrimes_spec]
  constructor
  · rintro ⟨⟨⟨hp,_,_⟩,hrq⟩,hlq,hqhi⟩
    exact ⟨⟨⟨hqhi,hp⟩,hlq⟩,hrq⟩
  · rintro ⟨⟨⟨hqhi,hp⟩,hlq⟩,hrq⟩
    exact ⟨⟨⟨hp,Nat.odd_iff.mp (hp.eq_two_or_odd'.resolve_left (by omega)),hqhi.trans h₂⟩,hrq⟩,hlq,hqhi⟩

def baseCofactorBits : ℕ := natListMask basePrimes

theorem baseCofactor_bit (i : ℕ) (hi : i<8719) :
    baseCofactorBits.testBit i = true ↔ (oddIndex i).Prime := by
  rw [baseCofactorBits,natListMask_spec]
  constructor
  · rintro ⟨p,hp,he⟩
    have hp' := (basePrimes_spec p).mp hp
    have eq : oddIndex i=p := by unfold oddIndex; omega
    exact eq.symm ▸ hp'.1
  · intro h
    have he : (oddIndex i)%2=1 := by unfold oddIndex; omega
    have hb : oddIndex i≤17437 := by unfold oddIndex; omega
    exact ⟨oddIndex i,(basePrimes_spec _).mpr ⟨h,he,hb⟩,by unfold oddIndex; omega⟩

end OMA.S_oeis_a379643

namespace OMA.S_oeis_a379643

open Finset ArithmeticFunction
open scoped Moebius

abbrev SignedRanks := ℕ × ℕ × ℕ

def signedRanks (a signs : ℕ) : SignedRanks :=
  let u := Nat.xor (posMasks 0 14).1 (Nat.xor signs (ones 16384))
  let v := Nat.xor (posMasks 0 14).2 (Nat.xor signs (ones 16384))
  (baseRankFromBits a, baseRankFromBits (Nat.land a u), baseRankFromBits (Nat.land a v))

def signedRead (t : SignedRanks) (n : ℕ) : ℤ × ℤ :=
  let a := Int.ofNat (numField t.1 n 16 65535)
  let u := Int.ofNat (numField t.2.1 n 16 65535)
  let v := Int.ofNat (numField t.2.2 n 16 65535)
  (Int.sub (Int.add u u) a,Int.sub (Int.add v v) a)

theorem bool_false_of_not (x : Bool) (h : ¬x=true) : x=false := by
  cases x <;> simp_all

def signedWeight (b : Bool) (signs i : ℕ) : ℤ :=
  if signs.testBit i then raceWeight b (oddIndex i) else -raceWeight b (oddIndex i)

set_option maxRecDepth 16384 in
theorem signedRead_spec (b : Bool) (a signs n : ℕ) (hn : n ≤ 8719) :
    channel b (signedRead (signedRanks a signs) n) =
      ∑ i ∈ range n, if a.testBit i then signedWeight b signs i else 0 := by
  let flip := signs ^^^ ones 16384
  let mask := posBits b 0 14 ^^^ flip
  have H : channel b (signedRead (signedRanks a signs) n) =
      2 * (readDigit 16 (baseRankFromBits (a &&& mask)) n : ℤ) -
        readDigit 16 (baseRankFromBits a) n := by
    cases b <;> simp [signedRead,signedRanks,channel,flip,mask,posBits,
      show 65535 = ones 16 by decide,numField_eq,two_mul] <;> rfl
  rw [H,baseRankFromBits_spec _ _ hn,baseRankFromBits_spec _ _ hn,
    Nat.cast_sum,Nat.cast_sum,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hI := mem_range.mp hi
  have hi' : i < 16384 := by omega
  have hmask : (a &&& mask).testBit i =
      (a.testBit i && (decide (raceWeight b (oddIndex i)=1) ^^ !signs.testBit i)) := by
    have hb := maskPositive_bit b 0 14 (ones 16384) i (by omega)
    have hB : (posBits b 0 14).testBit i = decide (raceWeight b (oddIndex i)=1) := by
      have hb' := hb
      rw [← land_posBits, Nat.testBit_land] at hb'
      have hones : (ones 16384).testBit i = true := by simp only [ones_eq,Nat.testBit_two_pow_sub_one,hi',decide_true]
      simpa only [hones,Bool.true_and,Nat.zero_add] using hb'
    clear hb
    rw [Nat.testBit_land]
    congr 1
    change (posBits b 0 14 ^^^ (signs ^^^ ones 16384)).testBit i = _
    rw [Nat.testBit_xor,Nat.testBit_xor,ones_eq,Nat.testBit_two_pow_sub_one]
    simp only [hi',decide_true,Bool.xor_true]
    exact congrArg (fun v => v ^^ !signs.testBit i) hB
  rw [hmask]
  have hw := raceWeight_odd_cases b (oddIndex i) (by unfold oddIndex; omega)
  by_cases ha : a.testBit i
  · by_cases hs : signs.testBit i = true <;> by_cases hsign : raceWeight b (oddIndex i)=1
    · simp [signedWeight,ha,hs,hsign]
    · have he : raceWeight b (oddIndex i) = -1 := hw.trans (if_neg hsign)
      simp [signedWeight,ha,hs,he]
    · simp [signedWeight,ha,bool_false_of_not _ hs,hsign]
    · have he : raceWeight b (oddIndex i) = -1 := hw.trans (if_neg hsign)
      simp [signedWeight,ha,bool_false_of_not _ hs,he]
  · simp [ha]

def subPair (u v : ℤ × ℤ) : ℤ × ℤ := (Int.sub u.1 v.1,Int.sub u.2 v.2)

theorem channel_sub (b : Bool) (u v : ℤ × ℤ) :
    channel b (subPair u v) = channel b u-channel b v := by cases b <;> rfl

def signCofactor (signs i : ℕ) (v : ℤ × ℤ) : ℤ × ℤ :=
  let v := signedPair (2*i+1) v.1 v.2
  if Nat.land (Nat.shiftRight signs i) 1 = 0 then (Int.neg v.1,Int.neg v.2) else v

theorem signCofactor_spec (b : Bool) (signs i : ℕ) (v : ℤ × ℤ) :
    channel b (signCofactor signs i v) = signedWeight b signs i * channel b v := by
  have h : Nat.land (Nat.shiftRight signs i) 1 = (signs.testBit i).toNat := by
    have hs : signs.testBit i = decide (signs / 2^i % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
    rw [hs]
    change ((signs >>> i) &&& 1) = _
    rw [Nat.shiftRight_eq_div_pow]
    rw [show (signs/2^i &&& 1) = signs/2^i%2 from Nat.and_two_pow_sub_one_eq_mod _ 1]
    have hm := Nat.mod_lt (signs/2^i) (show 0 < 2 by decide)
    interval_cases signs/2^i%2 <;> decide
  unfold signCofactor signedWeight
  dsimp only []
  rw [h]
  have he := channel_signed b (2*i+1) v.1 v.2 (by omega)
  by_cases hs : signs.testBit i = true
  · simp only [hs,Bool.toNat_true,one_ne_zero,if_false,if_true]
    exact he
  · simp only [bool_false_of_not _ hs,Bool.toNat_false,if_true,if_false]
    have H (u : ℤ × ℤ) : channel b (Int.neg u.1,Int.neg u.2) = -channel b u := by cases b <;> rfl
    rw [H,he]
    simp only [Bool.false_eq_true,if_false,oddIndex]
    ring

def roughRowFull (l w p floor : ℕ) : ℕ :=
  max floor (oddCount (min cutoffY ((witnessX/p)/(2*(l+w)-1))))

def roughRowCap (l p : ℕ) : ℕ :=
  oddCount (min cutoffY ((witnessX/p)/(2*l+1)))

def roughRowCore (ms : Masks32) (loc : ℕ × ℕ) (l k bits p floor eligible signs : ℕ) (tab : SignedRanks)
    (useRank large : Bool) : ℤ × ℤ :=
  let w := Nat.shiftLeft 1 k
  let z := Nat.div witnessX p
  let full := roughRowFull l w p floor
  let cap := roughRowCap l p
  if floor < cap then
    let pre := if full=floor then (0,0) else subPair (signedRead tab full) (signedRead tab floor)
    let base := if pre.1=0 && pre.2=0 then (0,0) else mulPair pre (cachedWholeScore ms loc k bits w)
    let queries := Nat.shiftRight (Nat.land eligible (ones cap)) full
    let rank := if useRank then rank64 k bits loc.1 loc.2 else 0
    let score := fun m =>
      let n := querySpan l z m
      if useRank then rankAtFast bits loc.1 loc.2 rank n
      else cachedScoreMasked ms loc bits n
    let value := if full=cap then base else if large then
      addPair base (groupedRoughQuery score (2*full-1) (2*cap-1))
      else bitFold (fun s j =>
        let m := 2*(full+j)+1
        addPair s (signCofactor signs (full+j) (score m))) (cap-full) queries base
    signedPair p value.1 value.2
  else (0,0)

def roughRow (ms : Masks32) (l k bits p floor eligible signs : ℕ) (tab : SignedRanks)
    (useRank large : Bool) : ℤ × ℤ :=
  roughRowCore ms (posMasks l k) l k bits p floor eligible signs tab useRank large

theorem rough_cut_full (l w p i : ℕ) (hw : 0 < w) (hp : 0 < p) (hi : i < 8719) :
    i < oddCount (min cutoffY ((witnessX/p)/(2*(l+w)-1))) ↔
      w ≤ querySpan l (witnessX/p) (oddIndex i) := by
  rw [span_eq]
  have h : 2*(l+w)-1 ≤ (witnessX/p)/oddIndex i ↔
      (2*(l+w)-1)*oddIndex i ≤ witnessX/p :=
    Nat.le_div_iff_mul_le (by unfold oddIndex; omega)
  have hd : oddIndex i ≤ (witnessX/p)/(2*(l+w)-1) ↔
      oddIndex i*(2*(l+w)-1) ≤ witnessX/p :=
    Nat.le_div_iff_mul_le (by omega)
  have he : oddIndex i ≤ cutoffY := by change 2*i+1 ≤ 17437; omega
  have hmin : i < oddCount (min cutoffY ((witnessX/p)/(2*(l+w)-1))) ↔
      oddIndex i ≤ (witnessX/p)/(2*(l+w)-1) := by
    unfold oddCount oddIndex cutoffY at *
    omega
  rw [hmin,hd,Nat.mul_comm (oddIndex i),← h]
  unfold oddCount
  omega

theorem rough_cut_cap (l p i : ℕ) (hi : i < 8719) :
    i < roughRowCap l p ↔ 0 < querySpan l (witnessX/p) (oddIndex i) := by
  have h : 2*l+1 ≤ (witnessX/p)/oddIndex i ↔ (2*l+1)*oddIndex i ≤ witnessX/p :=
    Nat.le_div_iff_mul_le (by unfold oddIndex; omega)
  have hd : oddIndex i ≤ (witnessX/p)/(2*l+1) ↔ oddIndex i*(2*l+1) ≤ witnessX/p :=
    Nat.le_div_iff_mul_le (by omega)
  have he : oddIndex i ≤ cutoffY := by change 2*i+1 ≤ 17437; omega
  have hmin : i < roughRowCap l p ↔ oddIndex i ≤ (witnessX/p)/(2*l+1) := by
    unfold roughRowCap oddCount oddIndex cutoffY at *
    omega
  rw [hmin,hd,Nat.mul_comm (oddIndex i),← h,span_eq]
  unfold oddCount
  omega

theorem sum_interval_range (f : ℕ → ℤ) (l h : ℕ) (hl : l ≤ h) :
    (∑ i ∈ Ico l h, f i) = ∑ j ∈ range (h-l), f (l+j) := by
  rw [range_eq_Ico,sum_Ico_add f,zero_add,Nat.sub_add_cancel hl]

def roughRowMath (b : Bool) (l w bits p floor eligible signs : ℕ) : ℤ :=
  raceWeight b p * ∑ i ∈ Ico floor 8719,
    if eligible.testBit i then signedWeight b signs i *
      ∑ j ∈ range (min w (querySpan l (witnessX/p) (oddIndex i))),
        if bits.testBit j then raceWeight b (oddIndex (l+j)) else 0
    else 0

theorem partialRough_grouped (b : Bool) (full cap : ℕ) (f : ℕ → ℤ × ℤ)
    (hf : 2≤full) (hc : full≤cap) (hn : cap≤8719) :
    channel b (groupedRoughQuery f (2*full-1) (2*cap-1)) =
      ∑ j ∈ bitIndices (cap-full) ((baseCofactorBits &&& ones cap) >>> full),
        channel b (signCofactor (ones 16384) (full+j) (f (oddIndex (full+j)))) := by
  classical
  let A := bitIndices (cap-full) ((baseCofactorBits &&& ones cap) >>> full)
  have hA (i : ℕ) : i∈A ↔ i<cap-full ∧ (oddIndex (full+i)).Prime := by
    simp only [A,bitIndices,mem_filter,mem_range,Nat.testBit_shiftRight,Nat.testBit_land,ones_eq,
      Nat.testBit_two_pow_sub_one,Bool.and_eq_true,decide_eq_true_eq]
    by_cases hi : i<cap-full
    · have h : full+i<cap := by omega
      simp [hi,h,baseCofactor_bit _ (h.trans_le hn)]
    · simp [hi]
  have hset : A.image (fun j => oddIndex (full+j)) = abovePivots (2*cap-1) (2*full-1) := by
    ext q
    rw [mem_image,mem_abovePivots]
    constructor
    · rintro ⟨i,hi,rfl⟩
      have hb := (hA i).mp hi
      exact ⟨⟨by unfold oddIndex; omega,hb.2⟩,by unfold oddIndex; omega⟩
    · rintro ⟨⟨hqh,hpr⟩,hql⟩
      have ho := Nat.odd_iff.mp (hpr.eq_two_or_odd'.resolve_left (by omega))
      have he : oddIndex (full+(q/2-full))=q := by unfold oddIndex; omega
      exact ⟨q/2-full,(hA _).mpr ⟨by omega,by rwa [he]⟩,he⟩
  rw [groupedRoughQuery_spec b f _ _ (by omega) (by omega) (by omega),← hset,
    sum_image (fun i _ j _ h => by unfold oddIndex at h; omega)]
  refine sum_congr rfl fun i hi => ?_
  have h := (hA i).mp hi
  rw [signCofactor_spec,signedWeight,if_pos (by simp [ones_eq,show full+i<16384 by omega])]

set_option maxRecDepth 16384 in
theorem roughRow_spec (b : Bool) (l k bits p floor eligible signs nc : ℕ) (useRank large : Bool)
    (hp : p%2=1) (hk : k ≤ 21) (hf : floor ≤ 8719) (hnc : 2^k ≤ 32*nc)
    (hc : 32*nc ≤ 2097152) (hr : useRank = true → 6 ≤ k ∧ k ≤ 20)
    (hLarge : large = true → eligible=baseCofactorBits ∧ signs=ones 16384 ∧ 2≤floor) :
    channel b (roughRow (masks32 nc) l k bits p floor eligible signs (signedRanks eligible signs) useRank large) =
      roughRowMath b l (2^k) bits p floor eligible signs := by
  classical
  let w := 2^k
  let z := witnessX/p
  let full := roughRowFull l w p floor
  let cap := roughRowCap l p
  let W := fun i => if eligible.testBit i then signedWeight b signs i else 0
  let R := fun n => ∑ j ∈ range n, if bits.testBit j then raceWeight b (oddIndex (l+j)) else 0
  let span := fun i => querySpan l z (oddIndex i)
  let F := fun i => W i * R (min w (span i))
  have hcap : cap ≤ 8719 := by
    have ht := Nat.min_le_left cutoffY (z/(2*l+1))
    change min 17437 (z/(2*l+1)) ≤ 17437 at ht
    change (min 17437 (z/(2*l+1))+1)/2 ≤ 8719
    omega
  have hh (i : ℕ) (hi : i < 8719) : i < cap ↔ 0 < span i :=
    rough_cut_cap l p i hi
  have hfull (i : ℕ) (hi : i < 8719) (hif : floor ≤ i) : i < full ↔ w ≤ span i := by
    apply Iff.trans _ (rough_cut_full l w p i (Nat.two_pow_pos _) (by omega) hi)
    dsimp [full,roughRowFull,z]
    omega
  simp only [roughRow,roughRowCore,shiftOne]
  change channel b (if floor < cap then _ else (0,0)) = _
  have hm : roughRowMath b l w bits p floor eligible signs =
      raceWeight b p * ∑ i ∈ Ico floor 8719, F i := by
    unfold roughRowMath
    congr 1
    refine sum_congr rfl fun i _ => ?_
    by_cases h : eligible.testBit i <;> simp [F,W,R,span,z,h]
  rw [hm]
  by_cases hfc : floor < cap
  · rw [if_pos hfc]
    have hff : floor ≤ full := Nat.le_max_left _ _
    have hfc' : full ≤ cap := by
      have hw : 0 < w := Nat.two_pow_pos _
      have ht : 2*l+1 ≤ 2*(l+w)-1 := by omega
      have hdiv : z/(2*(l+w)-1) ≤ z/(2*l+1) :=
        Nat.div_le_div_left ht (show 0 < 2*l+1 by omega)
      change max floor (oddCount (min cutoffY (z/(2*(l+w)-1)))) ≤ 
        oddCount (min cutoffY (z/(2*l+1)))
      exact max_le hfc.le (by unfold oddCount; omega)
    have hful : full ≤ 8719 := hfc'.trans hcap
    let head := if full=floor then (0,0) else
      subPair (signedRead (signedRanks eligible signs) full) (signedRead (signedRanks eligible signs) floor)
    let base := if head.1=0 && head.2=0 then (0,0) else
      mulPair head (cachedWholeScore (masks32 nc) (posMasks l k) k bits w)
    let queries := ((eligible &&& ones cap) >>> full)
    let rank := if useRank then rank64 k bits (posMasks l k).1 (posMasks l k).2 else 0
    let V := fun n => if useRank then rankAtFast bits (posMasks l k).1 (posMasks l k).2 rank n
      else cachedScore (masks32 nc) l k bits n
    let S := fun j => signCofactor signs (full+j) (V (span (full+j)))
    let result := if full=cap then base else if large then
      addPair base (groupedRoughQuery (fun m => V (querySpan l z m)) (2*full-1) (2*cap-1))
      else bitFold (fun s j => addPair s (S j)) (cap-full) queries base
    change channel b (signedPair p result.1 result.2) = _
    rw [channel_signed _ _ _ _ hp]
    change raceWeight b p * channel b result = _
    apply congrArg (raceWeight b p * ·)
    have H : channel b head = ∑ i ∈ Ico floor full, W i := by
      dsimp only [head]
      by_cases h : full=floor
      · rw [if_pos h,h,Ico_self,sum_empty]
        cases b <;> rfl
      · rw [if_neg h,channel_sub,signedRead_spec _ _ _ _ hful,signedRead_spec _ _ _ _ hf,sum_Ico_eq_sub _ hff]
    have Hb : channel b base = ∑ i ∈ Ico floor full, F i := by
      have he : channel b base = channel b head *
          channel b (cachedWholeScore (masks32 nc) (posMasks l k) k bits w) := by
        unfold base
        split
        · rename_i ht
          have ht' : head.1=0 ∧ head.2=0 := by simpa only [Bool.and_eq_true,decide_eq_true_eq] using ht
          cases b <;> simp [channel,ht'.1,ht'.2]
        · exact channel_mul _ _ _
      rw [he,H,cachedWholeScore_spec _ _ _ _ _ _ le_rfl hnc hc,sum_mul]
      refine sum_congr rfl fun i hi => ?_
      obtain ⟨hil,hih⟩ := mem_Ico.mp hi
      have hle := (hfull i (hih.trans_le hful) hil).mp hih
      simp [F,min_eq_left hle,R,w]
    have Hq : queries < 2^(cap-full) := by
      dsimp [queries]
      rw [Nat.shiftRight_eq_div_pow,Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),← pow_add,
        Nat.sub_add_cancel hfc']
      exact trim_bits_lt _ _
    have hresult : channel b result =
        channel b base + ∑ j ∈ bitIndices (cap-full) queries, channel b (S j) := by
      dsimp only [result]
      by_cases h0 : full=cap
      · rw [if_pos h0, h0, Nat.sub_self]
        simp [bitIndices]
      · rw [if_neg h0]
        by_cases hL : large = true
        · obtain ⟨hel,hsig,hfloor⟩ := hLarge hL
          rw [if_pos hL,channel_add,partialRough_grouped _ _ _ _ (hfloor.trans hff) hfc' hcap]
          dsimp only [queries,S,span]
          rw [hel,hsig]
        · rw [if_neg hL,bitFold_channel _ _ _ _ _ (by omega) Hq]
    rw [hresult,Hb]
    have hrest : ∑ i ∈ Ico floor cap, F i = ∑ i ∈ Ico floor 8719, F i := by
      rw [← sum_Ico_consecutive F hfc.le hcap]
      have hz : ∑ i ∈ Ico cap 8719, F i = 0 := by
        refine sum_eq_zero fun i hi => ?_
        obtain ⟨hil,hih⟩ := mem_Ico.mp hi
        have hz : span i=0 := by have H := hh i hih; omega
        simp [F,hz,R]
      rw [hz,add_zero]
    rw [← hrest,← sum_Ico_consecutive F hff hfc']
    apply congrArg ((∑ i ∈ Ico floor full, F i) + ·)
    rw [sum_interval_range F full cap hfc',bitIndices,sum_filter]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    have hi' : full+j < cap := by omega
    have hb : queries.testBit j = eligible.testBit (full+j) := by
      dsimp [queries]
      rw [Nat.testBit_shiftRight,Nat.testBit_land,ones_eq,Nat.testBit_two_pow_sub_one]
      simp [hi']
    rw [hb]
    by_cases hbit : eligible.testBit (full+j)
    · have hq := (hh _ (hi'.trans_le hcap)).mp hi'
      have ht : span (full+j) < w := by
        have hh' := hfull (full+j) (hi'.trans_le hcap) (by omega)
        omega
      have he : channel b (V (span (full+j))) = R (span (full+j)) := by
        unfold V rank R
        by_cases hu : useRank = true
        · simp only [hu,if_true]
          exact rankAtFast_spec _ _ _ _ _ (hr hu).1
            ((rank_le _ _).trans_lt (Nat.pow_lt_pow_right (by decide) (by have := (hr hu).2; omega))) ht.le
        · simp only [hu,if_false]
          exact cachedScore_spec _ _ _ _ _ _ ht.le (ht.le.trans hnc) hc
      simp only [hbit,if_true,S,signCofactor_spec,he,F,W,min_eq_right ht.le]
    · simp [F,W,hbit]
  · rw [if_neg hfc]
    have hzero : ∑ i ∈ Ico floor 8719, F i = 0 := by
      refine sum_eq_zero fun i hi => ?_
      obtain ⟨hil,hih⟩ := mem_Ico.mp hi
      have hz : span i=0 := by have H := hh i hih; omega
      simp [F,hz,R]
    rw [hzero,mul_zero]
    cases b <;> rfl

end OMA.S_oeis_a379643

namespace OMA.S_oeis_a379643

open Finset

structure CutValues : Prop where
  semiOpenPrimePrefix :
    primeTile false 8719 70290 = -51 ∧ primeTile true 8719 70290 = -7
  trianglePrimePrefix :
    primeTile false 8719 1142609 = -77 ∧ primeTile true 8719 1142609 = -143 ∧
      primeCountTile 8719 1142609 = 167697
  denseCutPrimePrefix :
    primeTile false 8719 4185585 = -378 ∧ primeTile true 8719 4185585 = -206
  semiCutPrimePrefix :
    primeTile false 1151328 15625888 = -149 ∧ primeTile true 1151328 15625888 = -43

theorem semiCutWeight (cuts : CutValues) (b : Bool) :
    openWeight semiPivots semiBound (raceWeight b) (2^24) = if b then -7 else -51 := by
  have he : semiPivots.filter (fun p => 2^24 < semiBound p) =
      abovePivots 158018 cutoffY := by
    ext p
    rw [mem_filter]
    change ((p ∈ semiPivots) ∧ 2^24 < oddCount (witnessX/p)) ↔ _
    simp only [semiPivots,mem_abovePivots]
    have hp : 158018 ≤ witnessX.sqrt := by decide +kernel
    by_cases hn : p=0
    · subst p
      simp [cutoffY]
    · have hq : 2^24 < oddCount (witnessX/p) ↔ 33554433 ≤ witnessX/p := by
        unfold oddCount
        omega
      have hh : witnessX/33554433 = 158018 := by decide +kernel
      rw [hq, Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hn), Nat.mul_comm,
        ← Nat.le_div_iff_mul_le (by decide : 0<33554433), hh]
      exact ⟨fun h => ⟨⟨h.2,h.1.1.2⟩,h.1.2⟩,
        fun h => ⟨⟨⟨h.1.1.trans hp,h.1.2⟩,h.2⟩,h.1.1⟩⟩
  unfold openWeight
  rw [he, ← primeTile_above b cutoffY 158018]
  cases b
  · exact cuts.semiOpenPrimePrefix.1
  · exact cuts.semiOpenPrimePrefix.2

theorem semiCutCarry (cuts : CutValues) (b : Bool) :
    openWeight semiPivots semiBound (raceWeight b) (2^24) * primeWindow b semiBase (2^24) =
      if b then 301 else 7599 := by
  rw [semiCutWeight cuts b]
  cases b
  · rw [show primeWindow false semiBase (2^24) = -149 from cuts.semiCutPrimePrefix.1]
    decide
  · rw [show primeWindow true semiBase (2^24) = -43 from cuts.semiCutPrimePrefix.2]
    decide

theorem triangleCert (cuts : CutValues) (b : Bool) :
    axisSemi b witnessX cutoffY (tileWeight b 0 semiBase) =
      if b then 94073 else 86813 := by
  have h := semi_base_window b
  have hcount : semiPivots.card=167697 := by
    rw [semiPivots, ← primeCountTile_above cutoffY witnessX.sqrt (by decide)]
    have he : oddCount witnessX.sqrt = semiBase := by decide +kernel
    rw [he]
    exact cuts.trianglePrimePrefix.2.2
  rw [hcount] at h
  cases b
  · rw [show primeWindow false denseBase semiBase = -77 from cuts.trianglePrimePrefix.1] at h
    norm_num at h ⊢
    omega
  · rw [show primeWindow true denseBase semiBase = -143 from cuts.trianglePrimePrefix.2.1] at h
    norm_num at h ⊢
    omega

def denseOpenValue (b : Bool) : ℤ :=
  let P := (basePrimes.takeWhile (fun p => decide (p≤795))).filter (fun p => decide (132<p))
  let Q (p : ℕ) := (basePrimes.takeWhile (fun q => decide (q≤witnessX/(p*8388609)))).filter
    (fun q => decide (p<q))
  (P.map (fun p => ((Q p).map (fun q => raceWeight b (p*q))).sum)).sum

theorem denseOpen_spec (b : Bool) :
    openWeight denseLeaves denseBound (denseWeight b) (2^22) = denseOpenValue b := by
  classical
  let P := (basePrimes.takeWhile (fun p => decide (p≤795))).filter (fun p => decide (132<p))
  let Q (p : ℕ) := (basePrimes.takeWhile (fun q => decide (q≤witnessX/(p*8388609)))).filter
    (fun q => decide (p<q))
  have hsorted := List.isChain_iff_pairwise.mp basePrimes_chain
  have htake (n : ℕ) :
      basePrimes.takeWhile (fun p => decide (p≤n)) = basePrimes.filter (fun p => decide (p≤n)) :=
    takeWhile_eq_filter_of_downward _ _ hsorted
      (fun a z ha hz => decide_eq_true (ha.trans (of_decide_eq_true hz)))
  have hP (p : ℕ) : p∈P.toFinset ↔ p∈abovePivots cutoffY smallPivotCut ∧ p≤795 := by
    have hp : 795 ≤ cutoffY := by decide
    simp only [P,htake,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,basePrimes_spec,mem_abovePivots]
    constructor
    · rintro ⟨⟨⟨hpr,_,hle⟩,hle'⟩,hlt⟩
      exact ⟨⟨⟨hle,hpr⟩,hlt⟩,hle'⟩
    · rintro ⟨⟨⟨hle,hpr⟩,hlt⟩,hle'⟩
      have hlt' : 132<p := hlt
      exact ⟨⟨⟨hpr,Nat.odd_iff.mp (hpr.eq_two_or_odd'.resolve_left (by omega)),hle⟩,hle'⟩,hlt⟩
  have hbin (p q : ℕ) (hp : 0<p) (hq : 0<q) :
      2^22 < denseBound (p,q) ↔ q≤witnessX/(p*8388609) := by
    have h₁ : 2^22 < oddCount (witnessX/(p*q)) ↔ 8388609 ≤ witnessX/(p*q) := by
      unfold oddCount; omega
    change 2^22 < oddCount (witnessX/(p*q)) ↔ _
    rw [h₁,Nat.le_div_iff_mul_le (Nat.mul_pos hp hq),
      Nat.le_div_iff_mul_le (Nat.mul_pos hp (by decide))]
    rw [show 8388609*(p*q) = q*(p*8388609) by ring]
  have hsmall (p q : ℕ) (hp : 0<p) (hpq : p<q) (hq : q≤witnessX/(p*8388609)) : p≤795 := by
    have H := Nat.le_div_iff_mul_le (Nat.mul_pos hp (by decide : 0<8388609)) |>.mp hq
    have hM : p*(p*8388609) ≤ witnessX := (Nat.mul_le_mul_right _ hpq.le).trans H
    by_contra! hbad
    have hbig : 796*(796*8388609) ≤ p*(p*8388609) :=
      Nat.mul_le_mul hbad (Nat.mul_le_mul_right _ hbad)
    exact (by decide : ¬796*(796*8388609)≤witnessX) (hbig.trans hM)
  unfold openWeight denseOpenValue
  rw [sum_filter]
  change (∑ z ∈ denseLeaves, (fun p q => if 2^22<denseBound (p,q) then
    raceWeight b (p*q) else 0) z.1 z.2) = (P.map fun p => ((Q p).map (raceWeight b ∘ (p*·))).sum).sum
  rw [denseLeaves_sum (fun p q => if 2^22<denseBound (p,q) then raceWeight b (p*q) else 0)]
  have hndP : P.Nodup := by
    dsimp [P]
    rw [htake]
    exact (hsorted.nodup.filter _).filter _
  have hndQ (p : ℕ) : (Q p).Nodup := by
    dsimp [Q]
    rw [htake]
    exact (hsorted.nodup.filter _).filter _
  rw [← List.sum_toFinset _ hndP]
  have hPe : P.toFinset = (abovePivots cutoffY smallPivotCut).filter (fun p => p≤795) := by
    ext p
    rw [mem_filter]
    exact hP p
  rw [hPe, sum_filter]
  refine sum_congr rfl fun p hp => ?_
  have hp' := (mem_abovePivots _ _ _).mp hp
  have hpos := hp'.1.2.pos
  by_cases hsmallP : p≤795
  · rw [if_pos hsmallP, ← List.sum_toFinset _ (hndQ p), ← sum_filter]
    apply congrArg (fun s : Finset ℕ => ∑ q ∈ s, raceWeight b (p*q))
    ext q
    constructor
    · intro hq
      obtain ⟨hq,hbinq⟩ := mem_filter.mp hq
      obtain ⟨⟨hle,hpr⟩,hlt⟩ := (mem_abovePivots _ _ _).mp hq
      have hq2 : q≠2 := by have hh : 132<p := hp'.2; omega
      simp only [Q,htake,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,basePrimes_spec]
      exact ⟨⟨⟨hpr,Nat.odd_iff.mp (hpr.eq_two_or_odd'.resolve_left hq2),hle⟩,
        (hbin p q hpos hpr.pos).mp hbinq⟩,hlt⟩
    · intro hq
      simp only [Q,htake,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,basePrimes_spec] at hq
      exact mem_filter.mpr ⟨(mem_abovePivots _ _ _).mpr ⟨⟨hq.1.1.2.2,hq.1.1.1⟩,hq.2⟩,
        (hbin p q hpos hq.1.1.1.pos).mpr hq.1.2⟩
  · rw [if_neg hsmallP]
    refine sum_eq_zero fun q hq => ?_
    have hq' := (mem_abovePivots _ _ _).mp hq
    exact if_neg (fun h => hsmallP (hsmall p q hpos hq'.2 ((hbin p q hpos hq'.1.2.pos).mp h)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def denseOpenCheck : PLift ((denseOpenValue false,denseOpenValue true) = (-19,-65)) :=
  ⟨by decide +kernel⟩

set_option maxRecDepth 4096 in
theorem denseCutCarry (cuts : CutValues) (b : Bool) :
    openWeight denseLeaves denseBound (denseWeight b) (2^22) * primeWindow b denseBase (2^22) =
      if b then 13390 else 7182 := by
  rw [denseOpen_spec b]
  cases b
  · rw [show denseOpenValue false = -19 from congrArg Prod.fst denseOpenCheck.down,
      show primeWindow false denseBase (2^22) = -378 from cuts.denseCutPrimePrefix.1]
    decide
  · rw [show denseOpenValue true = -65 from congrArg Prod.snd denseOpenCheck.down,
      show primeWindow true denseBase (2^22) = -206 from cuts.denseCutPrimePrefix.2]
    decide

end OMA.S_oeis_a379643

namespace OMA.S_oeis_a379643

open Finset

theorem axisSemi_add (b : Bool) (l m n : ℕ) :
    axisSemi b witnessX cutoffY (tileWeight b l (m+n)) =
      axisSemi b witnessX cutoffY (tileWeight b l m) +
      axisSemi b witnessX cutoffY (tileWeight b (l+m) n) := by
  rw [tileWeight_add]
  simp only [axisSemi,mul_add,sum_add_distrib]

theorem axisTail_below_base (b : Bool) :
    axisLargeTail b witnessX cutoffY smallPivotCut (tileWeight b 0 denseBase) = 0 := by
  unfold axisLargeTail
  refine sum_eq_zero fun p hp => sum_eq_zero fun q hq => ?_
  rw [show (∑ x ∈ abovePivots (witnessX/(p*q)) cutoffY, tileWeight b 0 denseBase x) = 0 from by
    refine sum_eq_zero fun n hn => ?_
    have h := ((mem_abovePivots _ _ _).mp hn).2
    by_cases ho : n%2=0
    · simp [tileWeight,weight_even b n ho]
    · have h' : ¬ n/2 < denseBase := by change 17437 < n at h; change ¬ n/2 < 8719; omega
      simp [tileWeight,h']]
  exact mul_zero _

theorem primeWindow_self (b : Bool) (l : ℕ) : primeWindow b l l = 0 := by
  simp [primeWindow,primeTile_zero]

theorem dense_total (cuts : CutValues) (b : Bool)
    (h : closedQueries denseLeaves denseBound (denseWeight b) (primeWindow b denseBase)
      denseBase (denseEnd-denseBase) = if b then 46585 else 63497) :
    axisLargeTail b witnessX cutoffY smallPivotCut (tileWeight b 0 denseEnd) =
      if b then 59975 else 70679 := by
  have hs := axisTail_add b 0 denseBase (denseEnd-denseBase)
  rw [show 0+denseBase = denseBase by omega, axisTail_below_base, zero_add,
    show denseBase+(denseEnd-denseBase)=denseEnd by decide] at hs
  rw [hs,dense_axis_window _ _ _ le_rfl,h,
    show denseBase+(denseEnd-denseBase)=2^22 by decide,
    denseCutCarry cuts,primeWindow_self,mul_zero,sub_zero]
  cases b <;> decide

theorem semi_open_end (b : Bool) :
    openWeight semiPivots semiBound (raceWeight b) tileEnd = 0 := by
  unfold openWeight
  apply sum_eq_zero
  intro p hp
  obtain ⟨hp,hg⟩ := mem_filter.mp hp
  have h := (mem_abovePivots _ _ _).mp hp
  have hle : witnessX/p ≤ witnessX/cutoffY :=
    Nat.div_le_div_left (show cutoffY ≤ p from h.2.le) (by decide)
  have hb : witnessX/cutoffY = 304078794 := by decide +kernel
  rw [hb] at hle
  have h' : semiBound p ≤ tileEnd := by
    unfold semiBound oddCount tileEnd
    omega
  omega

theorem semi_low_total (cuts : CutValues) (b : Bool)
    (h : closedQueries semiPivots semiBound (raceWeight b) (primeWindow b semiBase)
      semiBase (lowEnd-semiBase) = if b then -24165 else -15829) :
    axisSemi b witnessX cutoffY (tileWeight b 0 lowEnd) = if b then 70209 else 78583 := by
  have hs := axisSemi_add b 0 semiBase (lowEnd-semiBase)
  rw [show 0+semiBase=semiBase by omega,show semiBase+(lowEnd-semiBase)=lowEnd by decide] at hs
  rw [hs,triangleCert cuts,semi_axis_window _ _ _ le_rfl,h,
    show semiBase+(lowEnd-semiBase)=2^24 by decide,semiCutCarry cuts,primeWindow_self,mul_zero,sub_zero]
  cases b <;> decide

theorem semi_high_total (cuts : CutValues) (b : Bool)
    (h : closedQueries semiPivots semiBound (raceWeight b) (primeWindow b semiBase)
      lowEnd (tileEnd-lowEnd) = if b then -18741 else -9009) :
    axisSemi b witnessX cutoffY (tileWeight b lowEnd (tileEnd-lowEnd)) =
      if b then -19042 else -16608 := by
  rw [semi_axis_window _ _ _ (by decide),h,show lowEnd+(tileEnd-lowEnd)=tileEnd by decide,
    semi_open_end,zero_mul,add_zero,show lowEnd=2^24 by decide,semiCutCarry cuts]
  cases b <;> decide

theorem axisLow_finish (cuts : CutValues) (b : Bool)
    (hd : closedQueries denseLeaves denseBound (denseWeight b) (primeWindow b denseBase)
      denseBase (denseEnd-denseBase) = if b then 46585 else 63497)
    (hs : closedQueries semiPivots semiBound (raceWeight b) (primeWindow b semiBase)
      semiBase (lowEnd-semiBase) = if b then -24165 else -15829)
    (hr : roughAxis b 0 denseEnd true = if b then -11237 else -5131)
    (hf : roughAxis b denseEnd (lowEnd-denseEnd) false = if b then 3588 else -3284) :
    axisLow b = if b then -17883 else -16319 := by
  rw [axisLow_eq_tile]
  change axisTile b 0 lowEnd = _
  have hh := axisTile_add b 0 denseEnd (lowEnd-denseEnd)
  rw [show 0+denseEnd=denseEnd by omega,show denseEnd+(lowEnd-denseEnd)=lowEnd by decide] at hh
  rw [hh]
  have hs' := axisSemi_add b 0 denseEnd (lowEnd-denseEnd)
  rw [show 0+denseEnd=denseEnd by omega,show denseEnd+(lowEnd-denseEnd)=lowEnd by decide,
    semi_low_total cuts b hs] at hs'
  have hd' := dense_total cuts b hd
  simp only [roughAxis,if_true,if_false,Bool.false_eq_true,add_zero] at hr hf
  simp only [axisTile,axisCombined]
  let a := tileWeight b 0 denseEnd
  let c := tileWeight b denseEnd (lowEnd-denseEnd)
  change (axisLargeTail b witnessX cutoffY smallPivotCut a - axisSemi b witnessX cutoffY a +
    axisSmall b witnessX cutoffY smallPivotCut a + axisLargeComp b witnessX cutoffY smallPivotCut a) +
    (axisLargeTail b witnessX cutoffY smallPivotCut c - axisSemi b witnessX cutoffY c +
    axisSmall b witnessX cutoffY smallPivotCut c + axisLargeComp b witnessX cutoffY smallPivotCut c) = _
  change _ = axisSemi b witnessX cutoffY a + axisSemi b witnessX cutoffY c at hs'
  change axisSmall b witnessX cutoffY smallPivotCut a + axisLargeComp b witnessX cutoffY smallPivotCut a = _ at hr
  change axisSmall b witnessX cutoffY smallPivotCut c + axisLargeComp b witnessX cutoffY smallPivotCut c +
    axisLargeTail b witnessX cutoffY smallPivotCut c = _ at hf
  change axisLargeTail b witnessX cutoffY smallPivotCut a = _ at hd'
  rw [hd']
  cases b <;> simp only [Bool.false_eq_true,if_false,if_true] at * <;>
    linarith only [hs',hr,hf]

theorem axisHigh_finish (cuts : CutValues) (b : Bool)
    (hs : closedQueries semiPivots semiBound (raceWeight b) (primeWindow b semiBase)
      lowEnd (tileEnd-lowEnd) = if b then -18741 else -9009)
    (hr : roughAxis b lowEnd (tileEnd-lowEnd) false = if b then 4132 else 4300) :
    axisHigh b = if b then 23174 else 20908 := by
  rw [axisHigh_eq_tile]
  change axisTile b lowEnd (tileEnd-lowEnd) = _
  have hs' := semi_high_total cuts b hs
  simp only [axisTile,axisCombined]
  let a := tileWeight b lowEnd (tileEnd-lowEnd)
  change axisLargeTail b witnessX cutoffY smallPivotCut a - axisSemi b witnessX cutoffY a +
    axisSmall b witnessX cutoffY smallPivotCut a + axisLargeComp b witnessX cutoffY smallPivotCut a = _
  change axisSemi b witnessX cutoffY a = _ at hs'
  rw [hs']
  simp only [roughAxis,Bool.false_eq_true,if_false] at hr
  change axisSmall b witnessX cutoffY smallPivotCut a + axisLargeComp b witnessX cutoffY smallPivotCut a +
    axisLargeTail b witnessX cutoffY smallPivotCut a = _ at hr
  cases b <;> simp only [Bool.false_eq_true,if_false,if_true] at * <;> linarith only [hr]

end OMA.S_oeis_a379643

namespace OMA.S_oeis_a379643

open Finset ArithmeticFunction
open scoped Moebius Classical

def baseCofactorRanks : SignedRanks := signedRanks baseCofactorBits (ones 16384)

def smallCofactorRanks : List (ℕ × ℕ × SignedRanks) :=
  smallMasks.map fun (p,a) => (p,a,signedRanks a negSmall)

def roughTop (l w : ℕ) (dense : Bool) : ℕ :=
  if l < denseBase then smallPivotCut
  else
    let s := Nat.sqrt (witnessX/(2*l+1))
    let t := if dense then min (Nat.sqrt (2*(l+w)-1)) s else s
    max smallPivotCut (min cutoffY t)

def roughPrimes (l w : ℕ) (dense : Bool) : List ℕ :=
  sievePrimes (roughTop l w dense)

def roughScoreCore (l k prime : ℕ) (ms : Masks32) (loc : ℕ × ℕ) (baseBits : ℕ) (baseRanks : SignedRanks)
    (small : List (ℕ × ℕ × SignedRanks)) (dense : Bool) (p res : ℕ) : ℤ × ℤ :=
  if p ≤ 132 then
    match small.find? (fun row => row.1 == p) with
    | none => (0,0)
    | some (_,eligible,ranks) => roughRowCore ms loc l k res p 0 eligible negSmall ranks false false
  else
    let bits := if dense then Nat.xor res (Nat.land res prime) else res
    let w := Nat.shiftLeft 1 k
    let cap := roughRowCap l p
    let full := roughRowFull l w p (oddCount p)
    let count := primeCount (2*cap-1) - primeCount (2*full-1)
    let useRank := (if dense then 24 else 12) ≤ count && 6 ≤ k && k ≤ 18
    roughRowCore ms loc l k bits p (oddCount p) baseBits (ones 16384) baseRanks useRank true

def roughScore (l k prime : ℕ) (ms : Masks32) (baseBits : ℕ) (baseRanks : SignedRanks)
    (small : List (ℕ × ℕ × SignedRanks)) (dense : Bool) (p res : ℕ) : ℤ × ℤ :=
  roughScoreCore l k prime ms (posMasks l k) baseBits baseRanks small dense p res

def scoreStages (l w : ℕ) (f : ℕ → ℕ → ℤ × ℤ) :
    List ℕ → ℕ → (ℤ × ℤ) → (ℤ × ℤ) × ℕ
  | [], res, s => (s,res)
  | p::ps, res, s => scoreStages l w f ps (looseSieveStep l w res p) (addPair s (f p res))

def roughEval (l k prime : ℕ) (ms : Masks32) (baseBits : ℕ) (baseRanks : SignedRanks)
    (small : List (ℕ × ℕ × SignedRanks)) (dense : Bool) : ℤ × ℤ :=
  let w := Nat.shiftLeft 1 k
  let loc := posMasks l k
  (scoreStages l w (roughScoreCore l k prime ms loc baseBits baseRanks small dense)
    (roughPrimes l w dense) (ones w) (0,0)).1

theorem stages_sum (b : Bool) (l w : ℕ) (f : ℕ → ℕ → ℤ × ℤ)
    (ps : List ℕ) (res : ℕ) (s : ℤ × ℤ)
    (hs : ps.Pairwise (· < ·)) :
    channel b (scoreStages l w f ps res s).1 = channel b s +
      (ps.map (fun p => channel b (f p
        ((ps.takeWhile (fun q => decide (q < p))).foldl (looseSieveStep l w) res)))).sum := by
  induction ps generalizing res s with
  | nil => simp [scoreStages]
  | cons p ps ih =>
    rw [List.pairwise_cons] at hs
    change channel b (scoreStages l w f ps (looseSieveStep l w res p) (addPair s (f p res))).1 = _
    rw [ih _ _ hs.2,channel_add,List.map_cons,List.sum_cons,List.takeWhile_cons_of_neg (by simp),
      List.foldl_nil,add_assoc]
    apply congrArg (channel b s + ·)
    apply congrArg (channel b (f p res) + ·)
    apply congrArg List.sum
    refine List.map_congr_left fun q hq => ?_
    rw [List.takeWhile_cons_of_pos (p := fun r => decide (r<q)) (decide_eq_true (hs.1 q hq)),List.foldl_cons]

theorem roughTop_le (l w : ℕ) (dense : Bool) : roughTop l w dense ≤ 17437 := by
  unfold roughTop
  split
  · decide
  · exact max_le (by decide) (Nat.min_le_left _ _)

theorem roughTop_small (l w : ℕ) (dense : Bool) : smallPivotCut ≤ roughTop l w dense := by
  unfold roughTop
  split
  · rfl
  · exact Nat.le_max_left _ _

theorem roughPrimes_prefix (l w p : ℕ) (dense : Bool)
    (hp : p ∈ roughPrimes l w dense) :
    (roughPrimes l w dense).takeWhile (fun q => decide (q < p)) = sievePrimes (p-1) := by
  unfold roughPrimes
  have htop := roughTop_le l w dense
  have hp' : p ≤ roughTop l w dense := ((sievePrimes_spec p _ htop).mp hp).2.2
  unfold sievePrimes
  rw [List.takeWhile_takeWhile]
  have hp₀ : 0<p := ((sievePrimes_spec p _ htop).mp hp).1.pos
  have he : (fun q : ℕ => decide (decide (q<p) = true ∧
      decide (q≤roughTop l w dense) = true)) = (fun q => decide (q≤p-1)) := by
    funext q
    simp only [decide_eq_true_eq]
    have hh : (q<p ∧ q≤roughTop l w dense) ↔ q≤p-1 := by omega
    simp only [hh]
  rw [he]

theorem smallCofactorFind (p : ℕ) (hp : p∈sievePrimes 132) :
    smallCofactorRanks.find? (fun row => row.1==p) =
      some (p,smallCofactorBits p,signedRanks (smallCofactorBits p) negSmall) := by
  rw [smallCofactorRanks,smallCofactorMasks_data,List.map_map]
  apply List.find?_eq_some_iff_append.mpr
  obtain ⟨pre,post,hps⟩ := List.append_of_mem hp
  have hs : (sievePrimes 132).Nodup :=
    (List.takeWhile_sublist _).nodup basePrimes_nodup
  refine ⟨by simp, pre.map (fun q => (q,smallCofactorBits q,signedRanks (smallCofactorBits q) negSmall)),
    post.map (fun q => (q,smallCofactorBits q,signedRanks (smallCofactorBits q) negSmall)), ?_, ?_⟩
  · rw [hps,List.map_append,List.map_cons]
    rfl
  · intro row hr
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    have hs' : (pre ++ p :: post).Nodup := hps ▸ hs
    have hne : q ≠ p := fun h => (List.nodup_append.mp hs').2.2 q hq p (by simp) h
    simp [hne]

noncomputable def roughPrefixMath (b : Bool) (l w p m : ℕ) (keep : ℕ → Prop)
 : ℤ :=
  ∑ i ∈ range w, if oddIndex (l+i) ≤ witnessX/(p*m) ∧
      beforePivot p (oddIndex (l+i)) ∧ keep (oddIndex (l+i)) then
    raceWeight b (oddIndex (l+i))
  else 0

theorem roughPrefix_from_mask (b : Bool) (l w p j bits : ℕ) (keep : ℕ → Prop)

    (hb : ∀ i < w, bits.testBit i = true ↔ beforePivot p (oddIndex (l+i)) ∧ keep (oddIndex (l+i))) :
    (∑ i ∈ range (min w (querySpan l (witnessX/p) (oddIndex j))),
      if bits.testBit i then raceWeight b (oddIndex (l+i)) else 0) =
      roughPrefixMath b l w p (oddIndex j) keep := by
  have hs : range (min w (querySpan l (witnessX/p) (oddIndex j))) =
      (range w).filter (fun i => oddIndex (l+i) ≤ witnessX/(p*oddIndex j)) := by
    ext i
    simp only [mem_filter,mem_range,span_eq,Nat.div_div_eq_div_mul]
    unfold oddIndex oddCount
    omega
  unfold roughPrefixMath
  rw [hs,sum_filter]
  refine sum_congr rfl fun i hi => ?_
  by_cases ht : oddIndex (l+i) ≤ witnessX/(p*oddIndex j)
  · by_cases hbit : bits.testBit i = true
    · have hh := (hb i (mem_range.mp hi)).mp hbit
      simp [hbit,ht,hh.1,hh.2]
    · have hh := mt (hb i (mem_range.mp hi)).mpr hbit
      simp [hbit,ht,hh]
  · simp [ht]

noncomputable def smallRoughMath (b : Bool) (l w p : ℕ) : ℤ :=
  ∑ m ∈ squarefreeProducts (abovePivots cutoffY p) cutoffY,
    if cutoffY < p*m then -μ m * raceWeight b (p*m) *
      roughPrefixMath b l w p m (fun _ => True) else 0

noncomputable def largeRoughMath (b : Bool) (l w p : ℕ) (dense : Bool) : ℤ :=
  ∑ q ∈ abovePivots cutoffY p, raceWeight b (p*q) *
    roughPrefixMath b l w p q (fun n => cutoffY < n ∧ (dense = true → ¬n.Prime))

theorem signedWeight_mu (b : Bool) (p i : ℕ) (hp : p ≤ 17437) (hp' : 0 < p) (hi : i < 8719)
    (h : (smallCofactorBits p).testBit i = true) :
    signedWeight b negSmall i = -μ (oddIndex i) * raceWeight b (oddIndex i) := by
  have hm := ((smallCofactorBits_spec p i hp hp' hi).mp h).1
  have hf : Squarefree (oddIndex i) := (mem_filter.mp hm).2.1
  have hsq := (squarefreeMask_spec i hi).mpr hf
  have hmu := mobiusMask_spec i hi
  rw [if_pos hsq,sign_value] at hmu
  have he : negSmall.testBit i = signMaskValue.testBit i := by
    rw [smallCofactorSigns_data]
    change (sqMaskValue &&& signMaskValue).testBit i = _
    rw [Nat.testBit_land,← squarefree_value,hsq,Bool.true_and]
  unfold signedWeight
  rw [he,← hmu]
  split <;> ring

set_option maxRecDepth 4096 in
theorem smallRoughRow_math (b : Bool) (l w p a : ℕ) (hp : p ≤ 17437) (hp' : 0 < p)
    (hb : ∀ i < w, a.testBit i = true ↔ beforePivot p (oddIndex (l+i))) :
    roughRowMath b l w a p 0 (smallCofactorBits p) negSmall = smallRoughMath b l w p := by
  classical
  unfold roughRowMath
  rw [Nat.Ico_zero_eq_range,mul_sum]
  simp only [mul_ite,mul_zero]
  rw [← sum_filter]
  let T := (range 8719).filter (fun i => (smallCofactorBits p).testBit i = true)
  let S := (squarefreeProducts (abovePivots cutoffY p) cutoffY).filter
    (fun m => cutoffY < p*m ∧ m%2=1)
  have hS : T.image oddIndex = S := by
    ext m
    simp only [T,S,mem_image,mem_filter,mem_range]
    constructor
    · rintro ⟨i,⟨hi,hbit⟩,rfl⟩
      obtain ⟨hs,hl⟩ := (smallCofactorBits_spec p i hp hp' hi).mp hbit
      exact ⟨hs,hl,by unfold oddIndex; omega⟩
    · rintro ⟨hm,hh,ho⟩
      have hle : m ≤ 17437 := (mem_Icc.mp (mem_filter.mp hm).1).2
      have he : oddIndex (m/2) = m := by unfold oddIndex; omega
      have hi : m/2 < 8719 := by omega
      refine ⟨m/2,⟨hi,(smallCofactorBits_spec p _ hp hp' hi).mpr ?_⟩,he⟩
      rw [he]
      exact ⟨hm,hh⟩
  have he : smallRoughMath b l w p =
      ∑ m ∈ S, -μ m * raceWeight b (p*m) * roughPrefixMath b l w p m (fun _ => True) := by
    unfold smallRoughMath S
    rw [sum_filter]
    refine sum_congr rfl fun m _ => ?_
    by_cases hh : cutoffY < p*m
    · by_cases ho : m%2=1
      · simp [hh,ho]
      · have hmo : m%2=0 := by omega
        have he : p*m%2=0 := by rw [Nat.mul_mod,hmo,Nat.mul_zero]
        simp [hh,ho,weight_even b _ he]
    · simp [hh]
  rw [he,← hS,sum_image (fun i _ j _ h => by unfold oddIndex at h; omega)]
  change (∑ i ∈ T, raceWeight b p * (signedWeight b negSmall i * _)) = _
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨hib,hbit⟩ := mem_filter.mp hi
  rw [signedWeight_mu b p i hp hp' (mem_range.mp hib) hbit,
    roughPrefix_from_mask b l w p i a (fun _ => True) (by intro j hj; simpa using hb j hj),
    raceWeight_mul]
  ring

set_option maxRecDepth 4096 in
theorem largeRoughRow_math (b : Bool) (l w p a : ℕ) (dense : Bool) (hp : p ≤ 17437)
    (hp₂ : 2 ≤ p)
    (hb : ∀ i < w, a.testBit i = true ↔ beforePivot p (oddIndex (l+i)) ∧
      (cutoffY < oddIndex (l+i) ∧ (dense = true → ¬(oddIndex (l+i)).Prime))) :
    roughRowMath b l w a p (oddCount p) baseCofactorBits (ones 16384) =
      largeRoughMath b l w p dense := by
  classical
  unfold roughRowMath
  rw [mul_sum]
  simp only [mul_ite,mul_zero]
  rw [← sum_filter]
  let T := (Ico (oddCount p) 8719).filter (fun i => baseCofactorBits.testBit i = true)
  have hT : T.image oddIndex = abovePivots cutoffY p := by
    ext m
    simp only [T,mem_image,mem_filter,mem_Ico,mem_abovePivots]
    constructor
    · rintro ⟨i,⟨⟨hli,hhi⟩,hpr⟩,rfl⟩
      refine ⟨⟨?_,(baseCofactor_bit i hhi).mp hpr⟩,?_⟩
      · change 2*i+1 ≤ 17437; omega
      · unfold oddIndex oddCount at *; omega
    · rintro ⟨⟨hhi,hpr⟩,hlo⟩
      have hmo : m%2=1 := by
        rcases hpr.eq_two_or_odd' with he | he
        · exfalso
          omega
        · exact Nat.odd_iff.mp he
      have hi : m/2 < 8719 := by change m ≤ 17437 at hhi; omega
      have he : oddIndex (m/2)=m := by unfold oddIndex; omega
      refine ⟨m/2,⟨⟨by unfold oddCount; omega,hi⟩,
        (baseCofactor_bit _ hi).mpr (by rwa [he])⟩,he⟩
  rw [largeRoughMath,← hT,sum_image (fun i _ j _ h => by unfold oddIndex at h; omega)]
  change (∑ i ∈ T, raceWeight b p * (signedWeight b (ones 16384) i * _)) = _
  refine sum_congr rfl fun i hi => ?_
  have hil := (mem_Ico.mp (mem_filter.mp hi).1).2
  have hone : (ones 16384).testBit i = true := by
    simp [ones_eq,show i < 16384 by omega]
  rw [signedWeight,if_pos hone,← mul_assoc,← raceWeight_mul,
    roughPrefix_from_mask b l w p i a (fun n => cutoffY < n ∧ (dense=true → ¬n.Prime)) hb]

theorem smallPivot_sum (b : Bool) (l w : ℕ) :
    axisSmall b witnessX cutoffY smallPivotCut (tileWeight b l w) =
      ∑ p ∈ abovePivots smallPivotCut 2, smallRoughMath b l w p := by
  classical
  rw [axisSmallTile_spec]
  have hrow (i : ℕ) : (∑ m ∈ squarefreeProducts (abovePivots cutoffY (i+1)) cutoffY,
        μ m * (if cutoffY < (i+1)*m then
          -(raceWeight b ((i+1)*m) *
            ∑ j ∈ range w, if oddIndex (l+j) ≤ witnessX/((i+1)*m) ∧
              beforePivot (i+1) (oddIndex (l+j)) then raceWeight b (oddIndex (l+j)) else 0)
          else 0)) = smallRoughMath b l w (i+1) := by
    unfold smallRoughMath
    refine sum_congr rfl fun m hm => ?_
    unfold roughPrefixMath
    simp only [and_true]
    split <;> ring
  simp only [hrow]
  rw [← sum_filter]
  let S := (range smallPivotCut).filter (fun i => (i+1).Prime ∧ 2 < i+1)
  have hs : ∑ i ∈ (range smallPivotCut).filter (fun i => (i+1).Prime), smallRoughMath b l w (i+1) =
      ∑ i ∈ S, smallRoughMath b l w (i+1) := by
    dsimp [S]
    simp only [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases hp : (i+1).Prime
    · by_cases hl : 2 < i+1
      · simp [hp,hl]
      · have hp2 := hp.two_le
        have hi : i+1=2 := by omega
        rw [hi]
        have hz : smallRoughMath b l w 2 = 0 := by
          unfold smallRoughMath
          refine sum_eq_zero fun m _ => ?_
          have he : 2*m%2=0 := by omega
          simp [weight_even b _ he]
        simp [hz]
    · simp [hp]
  rw [hs]
  have hi : S.image (·+1) = abovePivots smallPivotCut 2 := by
    ext p
    simp only [S,mem_image,mem_filter,mem_range,mem_abovePivots]
    constructor
    · rintro ⟨i,⟨hi,hp,hl⟩,rfl⟩
      exact ⟨⟨by omega,hp⟩,hl⟩
    · rintro ⟨⟨hu,hpr⟩,hl⟩
      refine ⟨p-1,⟨by omega, ?_, by omega⟩,by omega⟩
      rwa [show p-1+1=p by omega]
  rw [← hi,sum_image (fun i _ j _ h => by omega)]

theorem largeComp_sum (b : Bool) (l w : ℕ) :
    axisLargeComp b witnessX cutoffY smallPivotCut (tileWeight b l w) =
      ∑ p ∈ abovePivots cutoffY smallPivotCut, largeRoughMath b l w p true := by
  classical
  unfold axisLargeComp largeRoughMath
  refine sum_congr rfl fun p hp => sum_congr rfl fun q hq => ?_
  rw [tileWeight_sum,roughPrefixMath]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  let n := oddIndex (l+i)
  have hn : 0 < n := by unfold n oddIndex; omega
  have hp' := (mem_abovePivots _ _ _).mp hp
  have hp₃ : 133 ≤ p := hp'.2
  have He :
      n∈(roughSet (racePrimes (p-1)) (witnessX/(p*q))).filter (fun n => 1 < n ∧ ¬n.Prime) ↔
        n ≤ witnessX/(p*q) ∧ beforePivot p n ∧ cutoffY < n ∧ (true = true → ¬n.Prime) := by
    simp only [roughSet,mem_filter,mem_Icc,beforePivot,true_iff]
    constructor
    · rintro ⟨⟨⟨_,h₁⟩,h₂⟩,h₃,h₄⟩
      have hbig := beforePivot_composite p n h₃ h₄ h₂
      have hbig' := (Nat.pow_le_pow_left hp₃ 2).trans (show p^2 ≤ n by simpa [pow_two] using hbig)
      exact ⟨h₁,h₂,(by decide : cutoffY < 133^2).trans_le hbig',fun _ => h₄⟩
    · rintro ⟨h₁,h₂,h₃,h₄⟩
      exact ⟨⟨⟨hn,h₁⟩,h₂⟩,(by decide : 1 ≤ cutoffY).trans_lt h₃,h₄ True.intro⟩
  simp only [n] at He
  simp only [He]

theorem largeFused_sum (b : Bool) (l w : ℕ) :
    axisLargeTail b witnessX cutoffY smallPivotCut (tileWeight b l w) +
    axisLargeComp b witnessX cutoffY smallPivotCut (tileWeight b l w) =
      ∑ p ∈ abovePivots cutoffY smallPivotCut, largeRoughMath b l w p false := by
  classical
  rw [axisLargeTile_spec]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  rw [roughPrefixMath]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  by_cases h₁ : cutoffY < oddIndex (l+i) <;>
    by_cases h₂ : oddIndex (l+i) ≤ witnessX/(p*q) <;>
    by_cases h₃ : beforePivot p (oddIndex (l+i)) <;> simp [h₁,h₂,h₃]

theorem roughAxis_rows (b : Bool) (l w : ℕ) (dense : Bool) :
    roughAxis b l w dense =
      (∑ p ∈ abovePivots smallPivotCut 2, smallRoughMath b l w p) +
      (∑ p ∈ abovePivots cutoffY smallPivotCut, largeRoughMath b l w p dense) := by
  dsimp only [roughAxis]
  rw [smallPivot_sum]
  cases dense
  · have h := largeFused_sum b l w
    simp only [Bool.false_eq_true,if_false]
    rw [← h]
    ring
  · have h := largeComp_sum b l w
    simp only [if_true,add_zero]
    rw [h]

theorem largeRoughMath_zero (b : Bool) (l w p : ℕ) (dense : Bool)
    (hp : p ∈ abovePivots cutoffY smallPivotCut)
    (hregion : l < denseBase → l+w ≤ denseBase)
    (ht : roughTop l w dense < p) :
    largeRoughMath b l w p dense = 0 := by
  classical
  unfold largeRoughMath
  refine sum_eq_zero fun q hq => ?_
  have hq' := (mem_abovePivots _ _ _).mp hq
  have hp' := (mem_abovePivots _ _ _).mp hp
  suffices roughPrefixMath b l w p q
      (fun n => cutoffY < n ∧ (dense = true → ¬n.Prime)) = 0 by rw [this,mul_zero]
  unfold roughPrefixMath
  refine sum_eq_zero fun i hi => ?_
  have hI := mem_range.mp hi
  by_cases h : oddIndex (l+i) ≤ witnessX/(p*q) ∧ beforePivot p (oddIndex (l+i)) ∧
      cutoffY < oddIndex (l+i) ∧ (dense=true → ¬(oddIndex (l+i)).Prime)
  · exfalso
    by_cases hlt : l < denseBase
    · have hu := hregion hlt
      have hb := h.2.2.1
      change 17437 < oddIndex (l+i) at hb
      change l+w ≤ 8719 at hu
      unfold oddIndex at hb
      omega
    · have c : 2*l+1 ≤ oddIndex (l+i) := by unfold oddIndex; omega
      have hle : p*p ≤ witnessX/(2*l+1) := by
        rw [Nat.le_div_iff_mul_le (by omega)]
        have hh : oddIndex (l+i)*(p*q) ≤ witnessX :=
          (Nat.le_div_iff_mul_le (Nat.mul_pos hp'.1.2.pos hq'.1.2.pos)).mp h.1
        have bound := (Nat.mul_le_mul c (Nat.mul_le_mul_left _ hq'.2.le)).trans hh
        simpa [Nat.mul_comm] using bound
      have hs : p ≤ (witnessX/(2*l+1)).sqrt := Nat.le_sqrt.mpr hle
      have hp'' : p ≤ cutoffY := hp'.1.1
      have H : p ≤ roughTop l w dense := by
        simp only [roughTop,hlt,if_false]
        apply (le_min hp'' _).trans (Nat.le_max_right _ _)
        cases dense
        · exact hs
        · simp only [if_true]
          have hmin : p*p ≤ oddIndex (l+i) := by
            have hb := beforePivot_composite p (oddIndex (l+i))
              ((by decide : 1 ≤ cutoffY).trans_lt h.2.2.1) (h.2.2.2 rfl) h.2.1
            simpa [pow_two] using hb
          have hn : oddIndex (l+i) ≤ 2*(l+w)-1 := by unfold oddIndex; omega
          exact le_min (Nat.le_sqrt.mpr (hmin.trans hn)) hs
      exact (not_le_of_gt ht) H
  · rw [if_neg h]

theorem roughScore_math (b : Bool) (l k prime nc p a : ℕ) (dense : Bool)
    (hk : k ≤ 21) (hw : 2^k ≤ 32*nc) (hnc : 32*nc ≤ 2097152)
    (hp : p ∈ roughPrimes l (2^k) dense)
    (has : ∀ i < 2^k, a.testBit i = true ↔ beforePivot p (oddIndex (l+i)))
    (hprime : ∀ i < 2^k, prime.testBit i = true ↔ (oddIndex (l+i)).Prime) :
    channel b (roughScore l k prime (masks32 nc) baseCofactorBits baseCofactorRanks
      smallCofactorRanks dense p a) =
      if p ≤ 132 then smallRoughMath b l (2^k) p else largeRoughMath b l (2^k) p dense := by
  obtain ⟨hpr,ho,hpt⟩ := (sievePrimes_spec _ _ (roughTop_le l (2^k) dense)).mp hp
  have hpy : p ≤ 17437 := hpt.trans (roughTop_le _ _ _)
  have hfloor : oddCount p ≤ 8719 := by unfold oddCount; omega
  unfold roughScore roughScoreCore
  by_cases hps : p ≤ 132
  · rw [if_pos hps,if_pos hps,smallCofactorFind p ((sievePrimes_spec _ _ (by decide)).mpr ⟨hpr,ho,hps⟩)]
    change channel b (roughRow (masks32 nc) l k a p 0 (smallCofactorBits p) negSmall
      (signedRanks (smallCofactorBits p) negSmall) false false) = _
    rw [roughRow_spec _ _ _ _ _ _ _ _ _ _ _ ho hk (by decide) hw hnc (by simp) (by simp)]
    exact smallRoughRow_math _ _ _ _ _ hpy hpr.pos has
  · rw [if_neg hps,if_neg hps]
    have hl : denseBase ≤ l := by
      by_contra! hl
      have H : roughTop l (2^k) dense = smallPivotCut := if_pos hl
      rw [H] at hpt
      exact hps hpt
    dsimp only []
    let a' := if dense then a ^^^ (a &&& prime) else a
    let count := primeCount (2*roughRowCap l p-1) -
      primeCount (2*roughRowFull l (Nat.shiftLeft 1 k) p (oddCount p)-1)
    let r : Bool := (if dense then 24 else 12) ≤ count && 6 ≤ k && k ≤ 18
    change channel b (roughRow (masks32 nc) l k a' p (oddCount p) baseCofactorBits
      (ones 16384) (signedRanks baseCofactorBits (ones 16384)) r true) = _
    rw [roughRow_spec _ _ _ _ _ _ _ _ _ _ _ ho hk hfloor hw hnc]
    · apply largeRoughRow_math _ _ _ _ _ _ hpy hpr.two_le
      intro i hi
      have hly : cutoffY < oddIndex (l+i) := by
        change 8719 ≤ l at hl
        change 17437 < 2*(l+i)+1
        omega
      cases dense
      · simpa [a',hly] using has _ hi
      · change (a ^^^ (a &&& prime)).testBit i = true ↔ _
        rw [Nat.testBit_xor,Nat.testBit_land]
        have hb : (a.testBit i ^^ (a.testBit i && prime.testBit i)) = true ↔
            a.testBit i=true ∧ prime.testBit i=false := by
          cases a.testBit i <;> cases prime.testBit i <;> decide
        rw [hb,has _ hi,← Bool.not_eq_true,hprime _ hi]
        simp [hly]
    · intro hr
      simp only [r,Bool.and_eq_true,decide_eq_true_eq] at hr
      exact ⟨hr.1.2,hr.2.trans (by decide)⟩
    · intro _
      exact ⟨rfl,rfl,by unfold oddCount; omega⟩

set_option maxRecDepth 32768 in
theorem roughEval_spec (b : Bool) (l k prime nc : ℕ) (dense : Bool)
    (hk : k ≤ 21) (hw : 2^k ≤ 32*nc) (hnc : 32*nc ≤ 2097152)
    (hregion : l < denseBase → l+2^k ≤ denseBase)
    (hprime : ∀ i < 2^k, prime.testBit i = true ↔ (oddIndex (l+i)).Prime) :
    channel b (roughEval l k prime (masks32 nc) baseCofactorBits baseCofactorRanks
      smallCofactorRanks dense) = roughAxis b l (2^k) dense := by
  classical
  let w := 2^k
  let A := roughPrimes l w dense
  let f := roughScore l k prime (masks32 nc) baseCofactorBits baseCofactorRanks smallCofactorRanks dense
  have hsort : A.Pairwise (· < ·) :=
    List.Pairwise.sublist (List.takeWhile_sublist _) (List.isChain_iff_pairwise.mp basePrimes_chain)
  simp only [roughEval,shiftOne]
  change channel b (scoreStages l w f A (ones w) (0,0)).1 = _
  rw [stages_sum _ _ _ _ _ _ _ hsort,show channel b (0,0)=0 by cases b <;> rfl,zero_add,
    ← List.sum_toFinset _ hsort.nodup,roughAxis_rows]
  have htop := roughTop_le l w dense
  have hA (p : ℕ) : p∈A.toFinset ↔ p.Prime ∧ p%2=1 ∧ p ≤ roughTop l w dense :=
    List.mem_toFinset.trans (sievePrimes_spec _ _ htop)
  let F := fun p => if p ≤ 132 then smallRoughMath b l w p else largeRoughMath b l w p dense
  have hF : (∑ p ∈ A.toFinset, channel b (f p
        ((A.takeWhile (fun q => decide (q < p))).foldl (looseSieveStep l w) (ones w)))) =
      ∑ p ∈ A.toFinset, F p := by
    refine sum_congr rfl fun p hp => ?_
    rw [roughPrimes_prefix l w p dense (List.mem_toFinset.mp hp)]
    exact roughScore_math b l k prime nc p _ dense hk hw hnc (List.mem_toFinset.mp hp)
      (fun i hi => axisRoughBefore_bit p l w i
        ((Nat.sub_le p 1).trans (((hA p).mp hp).2.2.trans htop)) hi) hprime
  rw [hF]
  have hsmall : A.toFinset.filter (fun p => p ≤ 132) = abovePivots smallPivotCut 2 := by
    ext p
    rw [mem_filter,hA,mem_abovePivots]
    have htop' : 132 ≤ roughTop l w dense := roughTop_small l w dense
    change ((p.Prime ∧ p%2=1 ∧ p ≤ roughTop l w dense) ∧ p ≤ 132) ↔ (p ≤ 132 ∧ p.Prime) ∧ 2 < p
    constructor
    · rintro ⟨⟨hpr,ho,_⟩,hpl⟩
      have := hpr.two_le
      exact ⟨⟨hpl,hpr⟩,by omega⟩
    · rintro ⟨⟨hpl,hpr⟩,h₂⟩
      exact ⟨⟨hpr,Nat.odd_iff.mp (hpr.eq_two_or_odd'.resolve_left (by omega)),hpl.trans htop'⟩,hpl⟩
  have hlarge : A.toFinset.filter (fun p => ¬p ≤ 132) =
      (abovePivots cutoffY smallPivotCut).filter (fun p => p ≤ roughTop l w dense) := by
    ext p
    simp only [mem_filter,hA,mem_abovePivots]
    change ((p.Prime ∧ p%2=1 ∧ p ≤ roughTop l w dense) ∧ ¬p ≤ 132) ↔
      ((p ≤ 17437 ∧ p.Prime) ∧ 132 < p) ∧ p ≤ roughTop l w dense
    constructor
    · rintro ⟨⟨hpr,ho,hpt⟩,hps⟩
      exact ⟨⟨⟨hpt.trans htop,hpr⟩,by omega⟩,hpt⟩
    · rintro ⟨⟨⟨_,hpr⟩,hps⟩,hpt⟩
      exact ⟨⟨hpr,Nat.odd_iff.mp (hpr.eq_two_or_odd'.resolve_left (by omega)),hpt⟩,by omega⟩
  rw [← sum_filter_add_sum_filter_not (s := A.toFinset) (p := fun p => p ≤ 132),
    hsmall,hlarge]
  have hS : (∑ p ∈ abovePivots smallPivotCut 2, F p) =
      ∑ p ∈ abovePivots smallPivotCut 2, smallRoughMath b l w p := by
    refine sum_congr rfl fun p hp => ?_
    have hp' : p≤132 := ((mem_abovePivots _ _ _).mp hp).1.1
    exact if_pos hp'
  have hL : (∑ p ∈ (abovePivots cutoffY smallPivotCut).filter (fun p => p≤roughTop l w dense), F p) =
      ∑ p ∈ abovePivots cutoffY smallPivotCut, largeRoughMath b l w p dense := by
    have hterm :
        (∑ p ∈ (abovePivots cutoffY smallPivotCut).filter (fun p => p≤roughTop l w dense), F p) =
        ∑ p ∈ (abovePivots cutoffY smallPivotCut).filter (fun p => p≤roughTop l w dense),
          largeRoughMath b l w p dense := by
      refine sum_congr rfl fun p hp => ?_
      have h : 132<p := ((mem_abovePivots _ _ _).mp (mem_filter.mp hp).1).2
      exact if_neg (by omega)
    rw [hterm]
    apply sum_subset (filter_subset _ _)
    intro p hp hnot
    exact largeRoughMath_zero b l w p dense hp hregion (by
      exact Nat.lt_of_not_ge (fun ht => hnot (mem_filter.mpr ⟨hp,ht⟩)))
  rw [hS,hL]

end OMA.S_oeis_a379643

namespace OMA.S_oeis_a379643

open Finset

theorem stripeGroup_valid (w W lo : ℕ) (ps : List ℕ) (pairs : List (ℕ × ℕ))
    (hw : w ≤ W) (hp : ps.all (fun p => p%2=1 && lo ≤ p*p/2) = true)
    (h : stripeData W ps = pairs) :
    (SieveTree.group lo true pairs).valid w := by
  rw [← h]
  intro e he
  obtain ⟨p,hp',rfl⟩ := List.mem_map.mp he
  have h' := List.all_eq_true.mp hp p hp'
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h'
  exact ⟨h'.1,h'.2,W,rfl,hw⟩

theorem plan_to_native (l w : ℕ) (t : SieveTree) (ht : t.valid w)
    (hP : t.pivots = takeBase 304078794) (hw : 2*(l+w) ≤ 304078794) :
    primeCache t l w = nativeMask l w := by
  refine primeCache_eq _ _ _ ht (fun p => ?_) hw
  simp only [hP,takeBase_spec,basePrimes_spec,and_assoc]

def primePair (l w : ℕ) : ℤ × ℤ := (primeTile false l w,primeTile true l w)

def prefixPair (base l : ℕ) : ℤ × ℤ :=
    (primeWindow false base l,primeWindow true base l)

def pairFrom (f : Bool → ℤ) : ℤ × ℤ := (f false,f true)

theorem channel_pairFrom (b : Bool) (f : Bool → ℤ) : channel b (pairFrom f) = f b := by
  cases b <;> rfl

theorem pairFrom_of_eval (f : Bool → ℤ) (a r : ℤ × ℤ)
    (h : ∀ b, channel b a = f b) (hr : a=r) : pairFrom f=r := by
  have H : pairFrom f=a := Prod.ext (h false).symm (h true).symm
  exact H.trans hr

def roughPair (l w : ℕ) (dense : Bool) : ℤ × ℤ :=
  pairFrom (fun b => roughAxis b l w dense)

theorem channel_roughPair (b : Bool) (l w : ℕ) (dense : Bool) :
    channel b (roughPair l w dense) = roughAxis b l w dense :=
  channel_pairFrom b (fun b => roughAxis b l w dense)

noncomputable def densePair (l w : ℕ) : ℤ × ℤ :=
  pairFrom (fun b => closedQueries denseLeaves denseBound (denseWeight b) (primeWindow b denseBase) l w)

noncomputable def semiPair (l w : ℕ) : ℤ × ℤ :=
  pairFrom (fun b => closedQueries semiPivots semiBound (raceWeight b) (primeWindow b semiBase) l w)

theorem primePair_add (l m n : ℕ) :
    primePair l (m+n) = addPair (primePair l m) (primePair (l+m) n) := by
  unfold primePair addPair
  rw [primeTile_add,primeTile_add]
  rfl

theorem pairedQueries_add {α : Type*} (s : Finset α) (q : α → ℕ)
    (f g : α → ℤ) (u v : ℕ → ℤ) (l m n : ℕ) :
    (closedQueries s q f u l (m+n),closedQueries s q g v l (m+n)) =
      addPair (closedQueries s q f u l m,closedQueries s q g v l m)
        (closedQueries s q f u (l+m) n,closedQueries s q g v (l+m) n) := by
  exact congrArg₂ Prod.mk (closedQueries_add s q f u l m n) (closedQueries_add s q g v l m n)

theorem densePair_add (l m n : ℕ) :
    densePair l (m+n) = addPair (densePair l m) (densePair (l+m) n) :=
  pairedQueries_add denseLeaves denseBound (denseWeight false) (denseWeight true)
    (primeWindow false denseBase) (primeWindow true denseBase) l m n

theorem semiPair_add (l m n : ℕ) :
    semiPair l (m+n) = addPair (semiPair l m) (semiPair (l+m) n) :=
  pairedQueries_add semiPivots semiBound (raceWeight false) (raceWeight true)
    (primeWindow false semiBase) (primeWindow true semiBase) l m n

theorem roughAxis_add (b : Bool) (l m n : ℕ) (dense : Bool) :
    roughAxis b l (m+n) dense = roughAxis b l m dense + roughAxis b (l+m) n dense := by
  have h : axisLargeComp b witnessX cutoffY smallPivotCut (tileWeight b l (m+n)) =
      axisLargeComp b witnessX cutoffY smallPivotCut (tileWeight b l m) +
      axisLargeComp b witnessX cutoffY smallPivotCut (tileWeight b (l+m) n) := by
    rw [tileWeight_add]
    simp only [axisLargeComp,sum_add_distrib,mul_add]
  unfold roughAxis
  dsimp only []
  rw [h,axisTail_add,show axisSmall b witnessX cutoffY smallPivotCut (tileWeight b l (m+n)) =
      _ from (congrArg (axisSmall b witnessX cutoffY smallPivotCut) (tileWeight_add b l m n)).trans
      (axisSmall_add _ _ _ _ _ _)]
  cases dense <;> simp <;> ring

theorem roughPair_add (l m n : ℕ) (dense : Bool) :
    roughPair l (m+n) dense = addPair (roughPair l m dense) (roughPair (l+m) n dense) :=
  Prod.ext (roughAxis_add false l m n dense) (roughAxis_add true l m n dense)

theorem prefixPair_self (l : ℕ) : prefixPair l l = (0,0) := by
  simp only [prefixPair,primeWindow,Nat.sub_self,primeTile_zero]

theorem prefixPair_step (base l w : ℕ) (u v : ℤ × ℤ)
    (hb : base ≤ l) (h₁ : prefixPair base l = u) (h₂ : primePair l w = v) :
    prefixPair base (l+w) = addPair u v := by
  have h (b : Bool) : primeWindow b base (l+w) =
      channel b u + channel b v := by
    have ha : primeWindow b base l = channel b u := by
      cases b
      · exact congrArg Prod.fst h₁
      · exact congrArg Prod.snd h₁
    have hs : primeTile b l w = channel b v := by
      cases b
      · exact congrArg Prod.fst h₂
      · exact congrArg Prod.snd h₂
    exact prime_carry_step _ _ _ _ _ _ hb ha hs
  exact Prod.ext (h false) (h true)

theorem prefixPair_from_span (base l : ℕ) (u : ℤ × ℤ) (h : primePair base (l-base) = u) :
    prefixPair base l = u := h

theorem channel_prefixPair (b : Bool) (l m : ℕ) :
    channel b (prefixPair l m) = primeWindow b l m := by cases b <;> rfl

theorem channel_densePair (l w : ℕ) (b : Bool) : channel b (densePair l w) =
    closedQueries denseLeaves denseBound (denseWeight b) (primeWindow b denseBase) l w :=
  channel_pairFrom b (fun b => closedQueries denseLeaves denseBound (denseWeight b) (primeWindow b denseBase) l w)

theorem channel_semiPair (l w : ℕ) (b : Bool) : channel b (semiPair l w) =
    closedQueries semiPivots semiBound (raceWeight b) (primeWindow b semiBase) l w :=
  channel_pairFrom b (fun b => closedQueries semiPivots semiBound (raceWeight b) (primeWindow b semiBase) l w)

theorem primeMask_cert (l k bits : ℕ) (h : 2*(l+2^k) < 17438^2) (hs : nativeMask l (2^k) = bits) :
    ∀ i < 2^k, bits.testBit i = true ↔ (oddIndex (l+i)).Prime := by
  intro i hi
  rw [← hs]
  exact nativeMask_bit _ _ _ hi h

theorem primePair_span (l k bits n : ℕ) (hn : n≤2^k) (hcap : n≤2097152)
    (hm : ∀ i < 2^k, bits.testBit i = true ↔ (oddIndex (l+i)).Prime) :
    spanScore l k bits n = primePair l n :=
  Prod.ext (prime_span false l k bits n hm hn hcap) (prime_span true l k bits n hm hn hcap)

theorem primePair_parts (l w : ℕ) (a b : ℤ) (h : primePair l w = (a,b)) :
    primeTile false l w=a ∧ primeTile true l w=b :=
  ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩

theorem primePair_cert (l k bits : ℕ) (u : ℤ × ℤ) (hk : 2^k ≤ 2097152)
    (hm : ∀ i < 2^k, bits.testBit i = true ↔ (oddIndex (l+i)).Prime)
    (h : spanScore l k bits (2^k) = u) :
    primePair l (2^k) = u :=
  (primePair_span l k bits (2^k) le_rfl hk hm).symm.trans h

theorem prime_rank_cap (l k a : ℕ) (hk : k ≤ 21) (hl : 2 ≤ l)
    (hm : ∀ i < 2^k, a.testBit i = true ↔ (oddIndex (l+i)).Prime) :
    (∑ i ∈ range (2^k), (a.testBit i).toNat) < 2^21 := by
  by_cases hk' : k < 21
  · exact (rank_le _ _).trans_lt (Nat.pow_lt_pow_right (by decide) hk')
  · have hk'' : k=21 := by omega
    subst k
    let j := (4-l%3)%3
    have hj : j < 3 := Nat.mod_lt _ (by decide)
    have hq : ¬(oddIndex (l+j)).Prime := by
      intro hp
      have hd : 3 ∣ oddIndex (l+j) := by
        rw [Nat.dvd_iff_mod_eq_zero]
        unfold oddIndex j
        omega
      have he := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp hd
      unfold oddIndex at he
      omega
    have hj' : j < 2^21 := hj.trans (by decide)
    have hf : a.testBit j = false := by
      cases h : a.testBit j
      · rfl
      · exact False.elim (hq ((hm j hj').mp h))
    rw [← add_sum_erase (s := range (2^21)) (f := fun i => (a.testBit i).toNat) (mem_range.mpr hj'),hf]
    simp only [Bool.toNat_false,zero_add]
    have hle : (∑ i ∈ (range (2^21)).erase j, (a.testBit i).toNat) ≤ ((range (2^21)).erase j).card := by
      rw [card_eq_sum_ones]
      exact sum_le_sum fun i _ => by cases a.testBit i <;> decide
    exact hle.trans_lt (by rw [card_erase_of_mem (mem_range.mpr hj'),card_range]; decide)

theorem denseTile_cert (l k a tab : ℕ) (pre r : ℤ × ℤ)
    (hl : denseBase ≤ l) (hk : k ≤ 15)
    (hm : ∀ i < 2^k, a.testBit i = true ↔ (oddIndex (l+i)).Prime)
    (ht : primeRanks l k a = tab) (hp : prefixPair denseBase l = pre)
    (hr : denseChunk l k tab (primeCount (densePlo l (2^k)))
      (primeCount (densePhi l)-primeCount (densePlo l (2^k))) pre = r) :
    densePair l (2^k) = r := by
  have hh : counts3 (3*(k+9)) (k+9) l k a = tab := by
    simpa only [primeRanks,hk,if_true] using ht
  let D := fun t => denseChunk l k t (primeCount (densePlo l (2^k)))
    (primeCount (densePhi l)-primeCount (densePlo l (2^k))) pre
  have hv : D (counts3 (3*(k+9)) (k+9) l k a) = r := (congrArg D hh).trans hr
  have h (b : Bool) : channel b (D (counts3 (3*(k+9)) (k+9) l k a)) =
      closedQueries denseLeaves denseBound (denseWeight b) (primeWindow b denseBase) l (2^k) := by
    have hp' := (congrArg (channel b) hp.symm).trans (channel_prefixPair b denseBase l)
    exact denseTile_spec b l k a pre hl hm hp'
  exact pairFrom_of_eval _ _ _ h hv

theorem semiTile_cert (l k a tab pivots : ℕ) (pre r : ℤ × ℤ)
    (hl : semiBase ≤ l) (hk : k ≤ 21)
    (hpiv : ∀ i < semiBase, pivots.testBit i = true ↔ (oddIndex i).Prime)
    (hm : ∀ i < 2^k, a.testBit i = true ↔ (oddIndex (l+i)).Prime)
    (ht : primeRanks l k a = tab) (hp : prefixPair semiBase l = pre)
    (hr : semiFaster l k a tab pivots pre = r) :
    semiPair l (2^k) = r := by
  have hk' : 2 ≤ l := (by decide : 2 ≤ semiBase).trans hl
  let Q := fun t => semiFaster l k a t pivots pre
  have hv : Q (primeRanks l k a) = r := (congrArg Q ht).trans hr
  have h (b : Bool) : channel b (Q (primeRanks l k a)) =
      closedQueries semiPivots semiBound (raceWeight b) (primeWindow b semiBase) l (2^k) := by
    have hp' := (congrArg (channel b) hp.symm).trans (channel_prefixPair b semiBase l)
    exact semiFaster_spec b l k a pivots pre (prime_rank_cap _ _ _ hk hk' hm) hl hpiv hm hp'
  exact pairFrom_of_eval _ _ _ h hv

theorem roughTile_cert (l k a n : ℕ) (ms : Masks32) (cb : ℕ) (cr : SignedRanks)
    (sm : List (ℕ × ℕ × SignedRanks)) (dense : Bool) (r : ℤ × ℤ)
    (hk : k ≤ 21) (hw : 2^k ≤ 32*n) (hn : 32*n ≤ 2097152)
    (hm : ∀ i < 2^k, a.testBit i = true ↔ (oddIndex (l+i)).Prime)
    (hregion : l < denseBase → l+2^k ≤ denseBase)
    (hc₁ : masks32 n = ms) (hc₂ : baseCofactorBits = cb) (hc₃ : baseCofactorRanks = cr)
    (hc₄ : smallCofactorRanks = sm)
    (hr : roughEval l k a ms cb cr sm dense = r) :
    roughPair l (2^k) dense = r := by
  refine pairFrom_of_eval (fun b => roughAxis b l (2^k) dense)
    (roughEval l k a (masks32 n) baseCofactorBits baseCofactorRanks smallCofactorRanks dense)
    r (fun b => roughEval_spec b l k a n dense hk hw hn hregion hm) ?_
  rw [hc₁,hc₂,hc₃,hc₄]
  exact hr

end OMA.S_oeis_a379643

namespace OMA.S_oeis_a379643

theorem primeCache_single (l w limit : ℕ) (rows : List (ℕ × ℕ))
    (h : checkStripes w (takeBase limit) rows=true) (hl : 2*(l+w)≤limit) :
    primeCache (.group 0 true rows) l w = nativeMask l w := by
  rw [← checkStripes_eq _ _ _ h]
  refine primeCache_eq _ _ _ ?_ (fun p => ?_) hl
  · intro e he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    have hp' := (takeBase_spec p limit).mp hp
    exact ⟨hp'.2.1,Nat.zero_le _,w,rfl,le_rfl⟩
  · simp only [SieveTree.pivots,stripeData,List.map_map,Function.comp_def]
    change p∈(takeBase limit).map id ↔ _
    simp only [List.map_id,takeBase_spec,basePrimes_spec,and_assoc]

end OMA.S_oeis_a379643

namespace OMA.S_oeis_a379643

structure Chapter where
  separateTail : Bool
  denseQueries : Bool
  semiQueries : Bool

structure Block where
  start : ℕ
  width : ℕ
  densePre : ℤ × ℤ
  semiPre : ℤ × ℤ
  prime : ℤ × ℤ
  rough : ℤ × ℤ
  dense : ℤ × ℤ
  semi : ℤ × ℤ
  deriving DecidableEq

def Block.join (a b : Block) : Block :=
  ⟨a.start,a.width+b.width,a.densePre,a.semiPre,
    addPair a.prime b.prime,addPair a.rough b.rough,addPair a.dense b.dense,addPair a.semi b.semi⟩

abbrev Block.fits (c : Chapter) (a b : Block) : Prop :=
  b.start = a.start+a.width ∧
    (c.denseQueries = true → b.densePre = addPair a.densePre a.prime) ∧
    (c.semiQueries = true → b.semiPre = addPair a.semiPre a.prime)

structure BlockSound (c : Chapter) (a : Block) : Prop where
  prime : primePair a.start a.width = a.prime
  rough : roughPair a.start a.width c.separateTail = a.rough
  dense : (if c.denseQueries then prefixPair denseBase a.start = a.densePre →
      densePair a.start a.width = a.dense else a.dense = (0,0))
  semi : (if c.semiQueries then prefixPair semiBase a.start = a.semiPre →
      semiPair a.start a.width = a.semi else a.semi = (0,0))

abbrev Block.shape (c : Chapter) (a : Block) (k : ℕ) : Prop :=
  a.width = 2^k ∧ k ≤ 21 ∧ 2*(a.start+a.width) ≤ 304078794 ∧
  (a.start < denseBase → a.start+a.width ≤ denseBase) ∧
  (c.denseQueries = true → denseBase ≤ a.start ∧ k ≤ 15) ∧
  (c.semiQueries = true → semiBase ≤ a.start)

theorem BlockSound.join {c : Chapter} {a b : Block} (ha : BlockSound c a) (hb : BlockSound c b)
    (hf : a.fits c b)
    (hl : c.denseQueries = true → denseBase ≤ a.start)
    (hs : c.semiQueries = true → semiBase ≤ a.start) :
    BlockSound c (a.join b) := by
  obtain ⟨adj,hd,hs'⟩ := hf
  refine ⟨?_,?_,?_,?_⟩
  · dsimp only [Block.join]
    rw [primePair_add,ha.prime,← adj,hb.prime]
  · dsimp only [Block.join]
    rw [roughPair_add,ha.rough,← adj,hb.rough]
  · by_cases h : c.denseQueries = true
    · have hA := ha.dense
      have hB := hb.dense
      simp only [h,if_true] at hA hB ⊢
      dsimp only [Block.join]
      intro hp
      have hbpre : prefixPair denseBase b.start = b.densePre := by
        rw [adj,prefixPair_step _ _ _ _ _ (hl h) hp ha.prime,hd h]
      rw [densePair_add,hA hp,← adj,hB hbpre]
    · have hA := ha.dense
      have hB := hb.dense
      simp only [h,if_false] at hA hB ⊢
      dsimp only [Block.join]
      rw [hA,hB]
      rfl
  · by_cases h : c.semiQueries = true
    · have hA := ha.semi
      have hB := hb.semi
      simp only [h,if_true] at hA hB ⊢
      dsimp only [Block.join]
      intro hp
      have hbpre : prefixPair semiBase b.start = b.semiPre := by
        rw [adj,prefixPair_step _ _ _ _ _ (hs h) hp ha.prime,hs' h]
      rw [semiPair_add,hA hp,← adj,hB hbpre]
    · have hA := ha.semi
      have hB := hb.semi
      simp only [h,if_false] at hA hB ⊢
      dsimp only [Block.join]
      rw [hA,hB]
      rfl

theorem BlockSound.dense_value {c : Chapter} {a : Block} (h : BlockSound c a)
    (hc : c.denseQueries = true) (hp : prefixPair denseBase a.start = a.densePre) :
    densePair a.start a.width = a.dense := by
  have hx := h.dense
  simp only [hc,if_true] at hx
  exact hx hp

theorem BlockSound.semi_value {c : Chapter} {a : Block} (h : BlockSound c a)
    (hc : c.semiQueries = true) (hp : prefixPair semiBase a.start = a.semiPre) :
    semiPair a.start a.width = a.semi := by
  have hx := h.semi
  simp only [hc,if_true] at hx
  exact hx hp

abbrev Block.joinInfo (c : Chapter) (a b : Block) : Prop :=
  a.fits c b ∧ (c.denseQueries=true → denseBase≤a.start) ∧
    (c.semiQueries=true → semiBase≤a.start)

theorem BlockSound.append {c : Chapter} {a b : Block} (ha : BlockSound c a) (hb : BlockSound c b)
    (h : a.joinInfo c b) : BlockSound c (a.join b) :=
  BlockSound.join ha hb h.1 h.2.1 h.2.2

def denseAt (l k tab : ℕ) (pre : ℤ × ℤ) : ℤ × ℤ :=
  let lo := primeCount (densePlo l (2^k))
  let hi := primeCount (densePhi l)
  denseChunk l k tab lo (hi-lo) pre

theorem BlockSound.ofTile (c : Chapter) (A : Block) (k bits tab n pivots : ℕ)
    (ms : Masks32) (cb : ℕ) (cr : SignedRanks) (sm : List (ℕ × ℕ × SignedRanks))
    (ha : A.shape c k) (hn : 2^k≤32*n ∧ 32*n≤2097152)
    (hms : masks32 n = ms) (hcb : baseCofactorBits=cb) (hcr : baseCofactorRanks=cr)
    (hsm : smallCofactorRanks=sm)
    (hpiv : ∀ i<semiBase, pivots.testBit i=true ↔ (oddIndex i).Prime)
    (hmask : nativeMask A.start (2^k) = bits)
    (hpop : spanScore A.start k bits (2^k) = A.prime)
    (hrough : roughEval A.start k bits ms cb cr sm c.separateTail = A.rough)
    (hrank : (c.denseQueries=true ∨ c.semiQueries=true) → primeRanks A.start k bits = tab)
    (hdense : (if c.denseQueries then denseAt A.start k tab A.densePre else (0,0)) = A.dense)
    (hsemi : (if c.semiQueries then semiFaster A.start k bits tab pivots A.semiPre else (0,0)) = A.semi) :
    BlockSound c A := by
  obtain ⟨hw,hk,hbound,hregion,hd,hs⟩ := ha
  have hm := primeMask_cert A.start k bits (by rw [← hw]; exact hbound.trans_lt (by decide)) hmask
  refine ⟨?_,?_,?_,?_⟩
  · rw [hw]
    exact primePair_cert _ _ _ _ (Nat.pow_le_pow_right (by decide) hk) hm hpop
  · rw [hw]
    exact roughTile_cert _ _ _ _ _ _ _ _ _ _ hk hn.1 hn.2 hm (by simpa [hw] using hregion)
      hms hcb hcr hsm hrough
  · by_cases hc : c.denseQueries = true
    · rw [if_pos hc,hw]
      intro hpre
      rw [if_pos hc] at hdense
      exact denseTile_cert _ _ _ _ _ _ (hd hc).1 (hd hc).2 hm (hrank (Or.inl hc)) hpre hdense
    · rw [if_neg hc]
      rw [if_neg hc] at hdense
      exact hdense.symm
  · by_cases hc : c.semiQueries = true
    · rw [if_pos hc,hw]
      intro hpre
      rw [if_pos hc] at hsemi
      exact semiTile_cert _ _ _ _ _ _ _ (hs hc) hk hpiv hm (hrank (Or.inr hc)) hpre hsemi
    · rw [if_neg hc]
      rw [if_neg hc] at hsemi
      exact hsemi.symm

end OMA.S_oeis_a379643

namespace OMA.S_oeis_a379643

abbrev TileRecord := ℕ × ℕ × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)

abbrev TileEntry := TileRecord × ℕ × ℕ

def recordToBlock (a : TileRecord) : Block :=
  ⟨a.1,2^a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2.1,a.2.2.2.2.2.1,
    a.2.2.2.2.2.2.1,a.2.2.2.2.2.2.2⟩

def foldBlocks (b : Block) (es : List TileEntry) : Block :=
  es.foldl (fun x e => x.join (recordToBlock e.1)) b

def verifiedRun (c : Chapter) (check : TileEntry → Bool) :
    Block → List TileEntry → Bool
  | _, [] => true
  | b, e::es =>
    let a := recordToBlock e.1
    decide (b.joinInfo c a) && (check e && verifiedRun c check (b.join a) es)

theorem runSound (c : Chapter) (check : TileEntry → Bool)
    (hs : ∀ e, check e=true → BlockSound c (recordToBlock e.1))
    (es : List TileEntry) (b : Block) (hb : BlockSound c b)
    (hc : verifiedRun c check b es=true) :
    BlockSound c (foldBlocks b es) := by
  induction es generalizing b with
  | nil => exact hb
  | cons e es ih =>
    have h : b.joinInfo c (recordToBlock e.1) ∧ check e=true ∧
        verifiedRun c check (b.join (recordToBlock e.1)) es=true := by
      simpa only [verifiedRun, Bool.and_eq_true, decide_eq_true_eq] using hc
    exact ih _ (hb.append (hs e h.2.1) h.1) h.2.2

def batchBlock : List TileEntry → Block
  | [] => ⟨0,0,(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)⟩
  | e::es => foldBlocks (recordToBlock e.1) es

def verifyBatch (c : Chapter) (check : TileEntry → Bool) : List TileEntry → Bool
  | [] => false
  | e::es => check e && verifiedRun c check (recordToBlock e.1) es

theorem batchSound (c : Chapter) (check : TileEntry → Bool)
    (hs : ∀ e, check e=true → BlockSound c (recordToBlock e.1))
    (es : List TileEntry) (hc : verifyBatch c check es=true) :
    BlockSound c (batchBlock es) := by
  cases es with
  | nil => contradiction
  | cons e es =>
    simp only [verifyBatch,Bool.and_eq_true] at hc
    exact runSound _ _ hs _ _ (hs e hc.1) hc.2

structure SoundSegment (c : Chapter) where
  block : Block
  sound : BlockSound c block

def stitched {c : Chapter} (a : Block) (ss : List (SoundSegment c)) : Block :=
  ss.foldl (fun b s => b.join s.block) a

def stitchOk {c : Chapter} : Block → List (SoundSegment c) → Bool
  | _, [] => true
  | a, b::ss => decide (a.joinInfo c b.block) && stitchOk (a.join b.block) ss

theorem stitchSound {c : Chapter} (ss : List (SoundSegment c)) (a : Block)
    (ha : BlockSound c a) (h : stitchOk a ss=true) :
    BlockSound c (stitched a ss) := by
  induction ss generalizing a with
  | nil => exact ha
  | cons b ss ih =>
    have h' : a.joinInfo c b.block ∧ stitchOk (a.join b.block) ss=true := by
      simpa only [stitchOk,Bool.and_eq_true,decide_eq_true_eq] using h
    exact ih _ (ha.append b.sound h'.1) h'.2

def chapterBlock {c : Chapter} : List (SoundSegment c) → Block
  | [] => ⟨0,0,(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)⟩
  | b::ss => stitched b.block ss

def chapterFits {c : Chapter} : List (SoundSegment c) → Bool
  | [] => false
  | b::ss => stitchOk b.block ss

theorem chapterSound {c : Chapter} (ss : List (SoundSegment c)) (h : chapterFits ss=true) :
    BlockSound c (chapterBlock ss) := by
  cases ss with
  | nil => contradiction
  | cons b ss => exact stitchSound ss b.block b.sound h

end OMA.S_oeis_a379643

namespace OMA.S_oeis_a379643

open Finset

noncomputable def stripes18_0 : List (ℕ × ℕ) := eval% (stripeData 262144 (basePrimes.drop 0 |>.take 64))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def stripes18_0Ok : PLift (checkStripes 262144 (basePrimes.drop 0 |>.take 64) stripes18_0 = true) := ⟨by decide +kernel⟩

noncomputable def stripes18_1 : List (ℕ × ℕ) := eval% (stripeData 262144 (basePrimes.drop 64 |>.take 64))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def stripes18_1Ok : PLift (checkStripes 262144 (basePrimes.drop 64 |>.take 64) stripes18_1 = true) := ⟨by decide +kernel⟩

noncomputable def stripes18_2 : List (ℕ × ℕ) := eval% (stripeData 262144 (basePrimes.drop 128 |>.take 64))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def stripes18_2Ok : PLift (checkStripes 262144 (basePrimes.drop 128 |>.take 64) stripes18_2 = true) := ⟨by decide +kernel⟩

noncomputable def stripes18_3 : List (ℕ × ℕ) := eval% (stripeData 262144 (basePrimes.drop 192 |>.take 64))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def stripes18_3Ok : PLift (checkStripes 262144 (basePrimes.drop 192 |>.take 64) stripes18_3 = true) := ⟨by decide +kernel⟩

noncomputable def stripes18_4 : List (ℕ × ℕ) := eval% (stripeData 262144 (basePrimes.drop 256 |>.take 64))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def stripes18_4Ok : PLift (checkStripes 262144 (basePrimes.drop 256 |>.take 64) stripes18_4 = true) := ⟨by decide +kernel⟩

noncomputable def stripes18_5 : List (ℕ × ℕ) := eval% (stripeData 262144 (basePrimes.drop 320 |>.take 64))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def stripes18_5Ok : PLift (checkStripes 262144 (basePrimes.drop 320 |>.take 64) stripes18_5 = true) := ⟨by decide +kernel⟩

noncomputable def stripes18_6 : List (ℕ × ℕ) := eval% (stripeData 262144 (basePrimes.drop 384 |>.take 64))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def stripes18_6Ok : PLift (checkStripes 262144 (basePrimes.drop 384 |>.take 64) stripes18_6 = true) := ⟨by decide +kernel⟩

noncomputable def stripes18_7 : List (ℕ × ℕ) := eval% (stripeData 262144 (basePrimes.drop 448 |>.take 64))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def stripes18_7Ok : PLift (checkStripes 262144 (basePrimes.drop 448 |>.take 64) stripes18_7 = true) := ⟨by decide +kernel⟩

noncomputable def stripes18_8 : List (ℕ × ℕ) := eval% (stripeData 262144 (basePrimes.drop 512 |>.take 64))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def stripes18_8Ok : PLift (checkStripes 262144 (basePrimes.drop 512 |>.take 64) stripes18_8 = true) := ⟨by decide +kernel⟩

noncomputable def stripes18_9 : List (ℕ × ℕ) := eval% (stripeData 262144 (basePrimes.drop 576 |>.take 64))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def stripes18_9Ok : PLift (checkStripes 262144 (basePrimes.drop 576 |>.take 64) stripes18_9 = true) := ⟨by decide +kernel⟩

noncomputable def stripes18_10 : List (ℕ × ℕ) := eval% (stripeData 262144 (basePrimes.drop 640 |>.take 64))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def stripes18_10Ok : PLift (checkStripes 262144 (basePrimes.drop 640 |>.take 64) stripes18_10 = true) := ⟨by decide +kernel⟩

noncomputable def stripes18_11 : List (ℕ × ℕ) := eval% (stripeData 262144 (basePrimes.drop 704 |>.take 64))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def stripes18_11Ok : PLift (checkStripes 262144 (basePrimes.drop 704 |>.take 64) stripes18_11 = true) := ⟨by decide +kernel⟩

noncomputable def stripes18_12 : List (ℕ × ℕ) := eval% (stripeData 262144 (basePrimes.drop 768 |>.take 64))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def stripes18_12Ok : PLift (checkStripes 262144 (basePrimes.drop 768 |>.take 64) stripes18_12 = true) := ⟨by decide +kernel⟩

noncomputable def stripes18_13 : List (ℕ × ℕ) := eval% (stripeData 262144 (basePrimes.drop 832 |>.take 64))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def stripes18_13Ok : PLift (checkStripes 262144 (basePrimes.drop 832 |>.take 64) stripes18_13 = true) := ⟨by decide +kernel⟩

noncomputable def stripes18_14 : List (ℕ × ℕ) := eval% (stripeData 262144 (basePrimes.drop 896 |>.take 64))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def stripes18_14Ok : PLift (checkStripes 262144 (basePrimes.drop 896 |>.take 64) stripes18_14 = true) := ⟨by decide +kernel⟩

noncomputable def stripes18_15 : List (ℕ × ℕ) := eval% (stripeData 262144 (basePrimes.drop 960 |>.take 64))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def stripes18_15Ok : PLift (checkStripes 262144 (basePrimes.drop 960 |>.take 64) stripes18_15 = true) := ⟨by decide +kernel⟩

noncomputable def stripes18_16 : List (ℕ × ℕ) := eval% (stripeData 262144 (basePrimes.drop 1024 |>.take 64))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def stripes18_16Ok : PLift (checkStripes 262144 (basePrimes.drop 1024 |>.take 64) stripes18_16 = true) := ⟨by decide +kernel⟩

noncomputable def stripes18_17 : List (ℕ × ℕ) := eval% (stripeData 262144 (basePrimes.drop 1088 |>.take 64))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def stripes18_17Ok : PLift (checkStripes 262144 (basePrimes.drop 1088 |>.take 64) stripes18_17 = true) := ⟨by decide +kernel⟩

noncomputable def stripes18_18 : List (ℕ × ℕ) := eval% (stripeData 262144 (basePrimes.drop 1152 |>.take 64))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def stripes18_18Ok : PLift (checkStripes 262144 (basePrimes.drop 1152 |>.take 64) stripes18_18 = true) := ⟨by decide +kernel⟩

noncomputable def stripes18_19 : List (ℕ × ℕ) := eval% (stripeData 262144 (basePrimes.drop 1216 |>.take 64))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def stripes18_19Ok : PLift (checkStripes 262144 (basePrimes.drop 1216 |>.take 64) stripes18_19 = true) := ⟨by decide +kernel⟩

noncomputable def stripes18_20 : List (ℕ × ℕ) := eval% (stripeData 262144 (basePrimes.drop 1280 |>.take 64))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def stripes18_20Ok : PLift (checkStripes 262144 (basePrimes.drop 1280 |>.take 64) stripes18_20 = true) := ⟨by decide +kernel⟩

noncomputable def stripes18_21 : List (ℕ × ℕ) := eval% (stripeData 262144 (basePrimes.drop 1344 |>.take 64))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def stripes18_21Ok : PLift (checkStripes 262144 (basePrimes.drop 1344 |>.take 64) stripes18_21 = true) := ⟨by decide +kernel⟩

noncomputable def stripes18_22 : List (ℕ × ℕ) := eval% (stripeData 262144 (basePrimes.drop 1408 |>.take 64))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def stripes18_22Ok : PLift (checkStripes 262144 (basePrimes.drop 1408 |>.take 64) stripes18_22 = true) := ⟨by decide +kernel⟩

noncomputable def stripes18_23 : List (ℕ × ℕ) := eval% (stripeData 262144 (basePrimes.drop 1472 |>.take 64))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def stripes18_23Ok : PLift (checkStripes 262144 (basePrimes.drop 1472 |>.take 64) stripes18_23 = true) := ⟨by decide +kernel⟩

noncomputable def stripes18_24 : List (ℕ × ℕ) := eval% (stripeData 262144 (basePrimes.drop 1536 |>.take 64))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def stripes18_24Ok : PLift (checkStripes 262144 (basePrimes.drop 1536 |>.take 64) stripes18_24 = true) := ⟨by decide +kernel⟩

noncomputable def stripes18_25 : List (ℕ × ℕ) := eval% (stripeData 262144 (basePrimes.drop 1600 |>.take 64))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def stripes18_25Ok : PLift (checkStripes 262144 (basePrimes.drop 1600 |>.take 64) stripes18_25 = true) := ⟨by decide +kernel⟩

noncomputable def stripes18_26 : List (ℕ × ℕ) := eval% (stripeData 262144 (basePrimes.drop 1664 |>.take 64))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def stripes18_26Ok : PLift (checkStripes 262144 (basePrimes.drop 1664 |>.take 64) stripes18_26 = true) := ⟨by decide +kernel⟩

noncomputable def stripes18_27 : List (ℕ × ℕ) := eval% (stripeData 262144 (basePrimes.drop 1728 |>.take 64))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def stripes18_27Ok : PLift (checkStripes 262144 (basePrimes.drop 1728 |>.take 64) stripes18_27 = true) := ⟨by decide +kernel⟩

noncomputable def stripes18_28 : List (ℕ × ℕ) := eval% (stripeData 262144 (basePrimes.drop 1792 |>.take 64))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def stripes18_28Ok : PLift (checkStripes 262144 (basePrimes.drop 1792 |>.take 64) stripes18_28 = true) := ⟨by decide +kernel⟩

noncomputable def stripes18_29 : List (ℕ × ℕ) := eval% (stripeData 262144 (basePrimes.drop 1856 |>.take 64))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def stripes18_29Ok : PLift (checkStripes 262144 (basePrimes.drop 1856 |>.take 64) stripes18_29 = true) := ⟨by decide +kernel⟩

noncomputable def stripes18_30 : List (ℕ × ℕ) := eval% (stripeData 262144 (basePrimes.drop 1920 |>.take 64))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def stripes18_30Ok : PLift (checkStripes 262144 (basePrimes.drop 1920 |>.take 64) stripes18_30 = true) := ⟨by decide +kernel⟩

noncomputable def stripes18_31 : List (ℕ × ℕ) := eval% (stripeData 262144 (basePrimes.drop 1984 |>.take 64))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def stripes18_31Ok : PLift (checkStripes 262144 (basePrimes.drop 1984 |>.take 64) stripes18_31 = true) := ⟨by decide +kernel⟩

noncomputable def sieveTree18 : SieveTree := SieveTree.fork (SieveTree.fork (SieveTree.fork (SieveTree.fork (SieveTree.fork (SieveTree.group 4 true stripes18_0) (SieveTree.group 50244 true stripes18_1)) (SieveTree.fork (SieveTree.group 268644 true stripes18_2) (SieveTree.group 697380 true stripes18_3))) (SieveTree.fork (SieveTree.fork (SieveTree.group 1323564 true stripes18_4) (SieveTree.group 2283384 true stripes18_5)) (SieveTree.fork (SieveTree.group 3545784 true stripes18_6) (SieveTree.group 5059380 true stripes18_7)))) (SieveTree.fork (SieveTree.fork (SieveTree.fork (SieveTree.group 6760164 true stripes18_8) (SieveTree.group 8899980 true stripes18_9)) (SieveTree.fork (SieveTree.group 11438544 true stripes18_10) (SieveTree.group 14220444 true stripes18_11))) (SieveTree.fork (SieveTree.fork (SieveTree.group 17152224 true stripes18_12) (SieveTree.group 20460804 true stripes18_13)) (SieveTree.fork (SieveTree.group 24381144 true stripes18_14) (SieveTree.group 28705464 true stripes18_15))))) (SieveTree.fork (SieveTree.fork (SieveTree.fork (SieveTree.fork (SieveTree.group 33382620 true stripes18_16) (SieveTree.group 38202540 true stripes18_17)) (SieveTree.fork (SieveTree.group 43459164 true stripes18_18) (SieveTree.group 48718320 true stripes18_19))) (SieveTree.fork (SieveTree.fork (SieveTree.group 54883764 true stripes18_20) (SieveTree.group 61749384 true stripes18_21)) (SieveTree.fork (SieveTree.group 69348864 true stripes18_22) (SieveTree.group 76174824 true stripes18_23)))) (SieveTree.fork (SieveTree.fork (SieveTree.fork (SieveTree.group 83424444 true stripes18_24) (SieveTree.group 91435764 true stripes18_25)) (SieveTree.fork (SieveTree.group 100153704 true stripes18_26) (SieveTree.group 109032144 true stripes18_27))) (SieveTree.fork (SieveTree.fork (SieveTree.group 117949440 true stripes18_28) (SieveTree.group 126993984 true stripes18_29)) (SieveTree.fork (SieveTree.group 138095580 true stripes18_30) (SieveTree.group 148902024 true stripes18_31)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def sievePivots18 : PLift (sieveTree18.pivots = takeBase 304078794) := ⟨by decide +kernel⟩

set_option maxRecDepth 32768 in
theorem sieveGood18 (w : ℕ) (hw : w≤262144) : sieveTree18.valid w :=
  ⟨⟨⟨⟨⟨stripeGroup_valid w 262144 4 (basePrimes.drop 0 |>.take 64) stripes18_0 hw (by decide +kernel) (checkStripes_eq _ _ _ stripes18_0Ok.down),stripeGroup_valid w 262144 50244 (basePrimes.drop 64 |>.take 64) stripes18_1 hw (by decide +kernel) (checkStripes_eq _ _ _ stripes18_1Ok.down)⟩,⟨stripeGroup_valid w 262144 268644 (basePrimes.drop 128 |>.take 64) stripes18_2 hw (by decide +kernel) (checkStripes_eq _ _ _ stripes18_2Ok.down),stripeGroup_valid w 262144 697380 (basePrimes.drop 192 |>.take 64) stripes18_3 hw (by decide +kernel) (checkStripes_eq _ _ _ stripes18_3Ok.down)⟩⟩,⟨⟨stripeGroup_valid w 262144 1323564 (basePrimes.drop 256 |>.take 64) stripes18_4 hw (by decide +kernel) (checkStripes_eq _ _ _ stripes18_4Ok.down),stripeGroup_valid w 262144 2283384 (basePrimes.drop 320 |>.take 64) stripes18_5 hw (by decide +kernel) (checkStripes_eq _ _ _ stripes18_5Ok.down)⟩,⟨stripeGroup_valid w 262144 3545784 (basePrimes.drop 384 |>.take 64) stripes18_6 hw (by decide +kernel) (checkStripes_eq _ _ _ stripes18_6Ok.down),stripeGroup_valid w 262144 5059380 (basePrimes.drop 448 |>.take 64) stripes18_7 hw (by decide +kernel) (checkStripes_eq _ _ _ stripes18_7Ok.down)⟩⟩⟩,⟨⟨⟨stripeGroup_valid w 262144 6760164 (basePrimes.drop 512 |>.take 64) stripes18_8 hw (by decide +kernel) (checkStripes_eq _ _ _ stripes18_8Ok.down),stripeGroup_valid w 262144 8899980 (basePrimes.drop 576 |>.take 64) stripes18_9 hw (by decide +kernel) (checkStripes_eq _ _ _ stripes18_9Ok.down)⟩,⟨stripeGroup_valid w 262144 11438544 (basePrimes.drop 640 |>.take 64) stripes18_10 hw (by decide +kernel) (checkStripes_eq _ _ _ stripes18_10Ok.down),stripeGroup_valid w 262144 14220444 (basePrimes.drop 704 |>.take 64) stripes18_11 hw (by decide +kernel) (checkStripes_eq _ _ _ stripes18_11Ok.down)⟩⟩,⟨⟨stripeGroup_valid w 262144 17152224 (basePrimes.drop 768 |>.take 64) stripes18_12 hw (by decide +kernel) (checkStripes_eq _ _ _ stripes18_12Ok.down),stripeGroup_valid w 262144 20460804 (basePrimes.drop 832 |>.take 64) stripes18_13 hw (by decide +kernel) (checkStripes_eq _ _ _ stripes18_13Ok.down)⟩,⟨stripeGroup_valid w 262144 24381144 (basePrimes.drop 896 |>.take 64) stripes18_14 hw (by decide +kernel) (checkStripes_eq _ _ _ stripes18_14Ok.down),stripeGroup_valid w 262144 28705464 (basePrimes.drop 960 |>.take 64) stripes18_15 hw (by decide +kernel) (checkStripes_eq _ _ _ stripes18_15Ok.down)⟩⟩⟩⟩,⟨⟨⟨⟨stripeGroup_valid w 262144 33382620 (basePrimes.drop 1024 |>.take 64) stripes18_16 hw (by decide +kernel) (checkStripes_eq _ _ _ stripes18_16Ok.down),stripeGroup_valid w 262144 38202540 (basePrimes.drop 1088 |>.take 64) stripes18_17 hw (by decide +kernel) (checkStripes_eq _ _ _ stripes18_17Ok.down)⟩,⟨stripeGroup_valid w 262144 43459164 (basePrimes.drop 1152 |>.take 64) stripes18_18 hw (by decide +kernel) (checkStripes_eq _ _ _ stripes18_18Ok.down),stripeGroup_valid w 262144 48718320 (basePrimes.drop 1216 |>.take 64) stripes18_19 hw (by decide +kernel) (checkStripes_eq _ _ _ stripes18_19Ok.down)⟩⟩,⟨⟨stripeGroup_valid w 262144 54883764 (basePrimes.drop 1280 |>.take 64) stripes18_20 hw (by decide +kernel) (checkStripes_eq _ _ _ stripes18_20Ok.down),stripeGroup_valid w 262144 61749384 (basePrimes.drop 1344 |>.take 64) stripes18_21 hw (by decide +kernel) (checkStripes_eq _ _ _ stripes18_21Ok.down)⟩,⟨stripeGroup_valid w 262144 69348864 (basePrimes.drop 1408 |>.take 64) stripes18_22 hw (by decide +kernel) (checkStripes_eq _ _ _ stripes18_22Ok.down),stripeGroup_valid w 262144 76174824 (basePrimes.drop 1472 |>.take 64) stripes18_23 hw (by decide +kernel) (checkStripes_eq _ _ _ stripes18_23Ok.down)⟩⟩⟩,⟨⟨⟨stripeGroup_valid w 262144 83424444 (basePrimes.drop 1536 |>.take 64) stripes18_24 hw (by decide +kernel) (checkStripes_eq _ _ _ stripes18_24Ok.down),stripeGroup_valid w 262144 91435764 (basePrimes.drop 1600 |>.take 64) stripes18_25 hw (by decide +kernel) (checkStripes_eq _ _ _ stripes18_25Ok.down)⟩,⟨stripeGroup_valid w 262144 100153704 (basePrimes.drop 1664 |>.take 64) stripes18_26 hw (by decide +kernel) (checkStripes_eq _ _ _ stripes18_26Ok.down),stripeGroup_valid w 262144 109032144 (basePrimes.drop 1728 |>.take 64) stripes18_27 hw (by decide +kernel) (checkStripes_eq _ _ _ stripes18_27Ok.down)⟩⟩,⟨⟨stripeGroup_valid w 262144 117949440 (basePrimes.drop 1792 |>.take 64) stripes18_28 hw (by decide +kernel) (checkStripes_eq _ _ _ stripes18_28Ok.down),stripeGroup_valid w 262144 126993984 (basePrimes.drop 1856 |>.take 64) stripes18_29 hw (by decide +kernel) (checkStripes_eq _ _ _ stripes18_29Ok.down)⟩,⟨stripeGroup_valid w 262144 138095580 (basePrimes.drop 1920 |>.take 64) stripes18_30 hw (by decide +kernel) (checkStripes_eq _ _ _ stripes18_30Ok.down),stripeGroup_valid w 262144 148902024 (basePrimes.drop 1984 |>.take 64) stripes18_31 hw (by decide +kernel) (checkStripes_eq _ _ _ stripes18_31Ok.down)⟩⟩⟩⟩⟩

noncomputable def stripes21_0 : List (ℕ × ℕ) := eval% (stripeData 2097152 (basePrimes.drop 0 |>.take 64))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def stripes21_0Ok : PLift (checkStripes 2097152 (basePrimes.drop 0 |>.take 64) stripes21_0 = true) := ⟨by decide +kernel⟩

noncomputable def stripes21_1 : List (ℕ × ℕ) := eval% (stripeData 2097152 (basePrimes.drop 64 |>.take 64))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def stripes21_1Ok : PLift (checkStripes 2097152 (basePrimes.drop 64 |>.take 64) stripes21_1 = true) := ⟨by decide +kernel⟩

noncomputable def stripes21_2 : List (ℕ × ℕ) := eval% (stripeData 2097152 (basePrimes.drop 128 |>.take 64))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def stripes21_2Ok : PLift (checkStripes 2097152 (basePrimes.drop 128 |>.take 64) stripes21_2 = true) := ⟨by decide +kernel⟩

noncomputable def stripes21_3 : List (ℕ × ℕ) := eval% (stripeData 2097152 (basePrimes.drop 192 |>.take 64))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def stripes21_3Ok : PLift (checkStripes 2097152 (basePrimes.drop 192 |>.take 64) stripes21_3 = true) := ⟨by decide +kernel⟩

noncomputable def stripes21_4 : List (ℕ × ℕ) := eval% (stripeData 2097152 (basePrimes.drop 256 |>.take 64))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def stripes21_4Ok : PLift (checkStripes 2097152 (basePrimes.drop 256 |>.take 64) stripes21_4 = true) := ⟨by decide +kernel⟩

noncomputable def stripes21_5 : List (ℕ × ℕ) := eval% (stripeData 2097152 (basePrimes.drop 320 |>.take 64))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def stripes21_5Ok : PLift (checkStripes 2097152 (basePrimes.drop 320 |>.take 64) stripes21_5 = true) := ⟨by decide +kernel⟩

noncomputable def stripes21_6 : List (ℕ × ℕ) := eval% (stripeData 2097152 (basePrimes.drop 384 |>.take 64))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def stripes21_6Ok : PLift (checkStripes 2097152 (basePrimes.drop 384 |>.take 64) stripes21_6 = true) := ⟨by decide +kernel⟩

noncomputable def stripes21_7 : List (ℕ × ℕ) := eval% (stripeData 2097152 (basePrimes.drop 448 |>.take 64))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def stripes21_7Ok : PLift (checkStripes 2097152 (basePrimes.drop 448 |>.take 64) stripes21_7 = true) := ⟨by decide +kernel⟩

noncomputable def stripes21_8 : List (ℕ × ℕ) := eval% (stripeData 2097152 (basePrimes.drop 512 |>.take 64))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def stripes21_8Ok : PLift (checkStripes 2097152 (basePrimes.drop 512 |>.take 64) stripes21_8 = true) := ⟨by decide +kernel⟩

noncomputable def stripes21_9 : List (ℕ × ℕ) := eval% (stripeData 2097152 (basePrimes.drop 576 |>.take 64))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def stripes21_9Ok : PLift (checkStripes 2097152 (basePrimes.drop 576 |>.take 64) stripes21_9 = true) := ⟨by decide +kernel⟩

noncomputable def stripes21_10 : List (ℕ × ℕ) := eval% (stripeData 2097152 (basePrimes.drop 640 |>.take 64))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def stripes21_10Ok : PLift (checkStripes 2097152 (basePrimes.drop 640 |>.take 64) stripes21_10 = true) := ⟨by decide +kernel⟩

noncomputable def stripes21_11 : List (ℕ × ℕ) := eval% (stripeData 2097152 (basePrimes.drop 704 |>.take 64))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def stripes21_11Ok : PLift (checkStripes 2097152 (basePrimes.drop 704 |>.take 64) stripes21_11 = true) := ⟨by decide +kernel⟩

noncomputable def stripes21_12 : List (ℕ × ℕ) := eval% (stripeData 2097152 (basePrimes.drop 768 |>.take 64))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def stripes21_12Ok : PLift (checkStripes 2097152 (basePrimes.drop 768 |>.take 64) stripes21_12 = true) := ⟨by decide +kernel⟩

noncomputable def stripes21_13 : List (ℕ × ℕ) := eval% (stripeData 2097152 (basePrimes.drop 832 |>.take 64))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def stripes21_13Ok : PLift (checkStripes 2097152 (basePrimes.drop 832 |>.take 64) stripes21_13 = true) := ⟨by decide +kernel⟩

noncomputable def stripes21_14 : List (ℕ × ℕ) := eval% (stripeData 2097152 (basePrimes.drop 896 |>.take 64))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def stripes21_14Ok : PLift (checkStripes 2097152 (basePrimes.drop 896 |>.take 64) stripes21_14 = true) := ⟨by decide +kernel⟩

noncomputable def stripes21_15 : List (ℕ × ℕ) := eval% (stripeData 2097152 (basePrimes.drop 960 |>.take 64))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def stripes21_15Ok : PLift (checkStripes 2097152 (basePrimes.drop 960 |>.take 64) stripes21_15 = true) := ⟨by decide +kernel⟩

noncomputable def stripes21_16 : List (ℕ × ℕ) := eval% (stripeData 2097152 (basePrimes.drop 1024 |>.take 64))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def stripes21_16Ok : PLift (checkStripes 2097152 (basePrimes.drop 1024 |>.take 64) stripes21_16 = true) := ⟨by decide +kernel⟩

noncomputable def stripes21_17 : List (ℕ × ℕ) := eval% (stripeData 2097152 (basePrimes.drop 1088 |>.take 64))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def stripes21_17Ok : PLift (checkStripes 2097152 (basePrimes.drop 1088 |>.take 64) stripes21_17 = true) := ⟨by decide +kernel⟩

noncomputable def stripes21_18 : List (ℕ × ℕ) := eval% (stripeData 2097152 (basePrimes.drop 1152 |>.take 64))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def stripes21_18Ok : PLift (checkStripes 2097152 (basePrimes.drop 1152 |>.take 64) stripes21_18 = true) := ⟨by decide +kernel⟩

noncomputable def stripes21_19 : List (ℕ × ℕ) := eval% (stripeData 2097152 (basePrimes.drop 1216 |>.take 64))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def stripes21_19Ok : PLift (checkStripes 2097152 (basePrimes.drop 1216 |>.take 64) stripes21_19 = true) := ⟨by decide +kernel⟩

noncomputable def stripes21_20 : List (ℕ × ℕ) := eval% (stripeData 2097152 (basePrimes.drop 1280 |>.take 64))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def stripes21_20Ok : PLift (checkStripes 2097152 (basePrimes.drop 1280 |>.take 64) stripes21_20 = true) := ⟨by decide +kernel⟩

noncomputable def stripes21_21 : List (ℕ × ℕ) := eval% (stripeData 2097152 (basePrimes.drop 1344 |>.take 64))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def stripes21_21Ok : PLift (checkStripes 2097152 (basePrimes.drop 1344 |>.take 64) stripes21_21 = true) := ⟨by decide +kernel⟩

noncomputable def stripes21_22 : List (ℕ × ℕ) := eval% (stripeData 2097152 (basePrimes.drop 1408 |>.take 64))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def stripes21_22Ok : PLift (checkStripes 2097152 (basePrimes.drop 1408 |>.take 64) stripes21_22 = true) := ⟨by decide +kernel⟩

noncomputable def stripes21_23 : List (ℕ × ℕ) := eval% (stripeData 2097152 (basePrimes.drop 1472 |>.take 64))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def stripes21_23Ok : PLift (checkStripes 2097152 (basePrimes.drop 1472 |>.take 64) stripes21_23 = true) := ⟨by decide +kernel⟩

noncomputable def stripes21_24 : List (ℕ × ℕ) := eval% (stripeData 2097152 (basePrimes.drop 1536 |>.take 64))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def stripes21_24Ok : PLift (checkStripes 2097152 (basePrimes.drop 1536 |>.take 64) stripes21_24 = true) := ⟨by decide +kernel⟩

noncomputable def stripes21_25 : List (ℕ × ℕ) := eval% (stripeData 2097152 (basePrimes.drop 1600 |>.take 64))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def stripes21_25Ok : PLift (checkStripes 2097152 (basePrimes.drop 1600 |>.take 64) stripes21_25 = true) := ⟨by decide +kernel⟩

noncomputable def stripes21_26 : List (ℕ × ℕ) := eval% (stripeData 2097152 (basePrimes.drop 1664 |>.take 64))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def stripes21_26Ok : PLift (checkStripes 2097152 (basePrimes.drop 1664 |>.take 64) stripes21_26 = true) := ⟨by decide +kernel⟩

noncomputable def stripes21_27 : List (ℕ × ℕ) := eval% (stripeData 2097152 (basePrimes.drop 1728 |>.take 64))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def stripes21_27Ok : PLift (checkStripes 2097152 (basePrimes.drop 1728 |>.take 64) stripes21_27 = true) := ⟨by decide +kernel⟩

noncomputable def stripes21_28 : List (ℕ × ℕ) := eval% (stripeData 2097152 (basePrimes.drop 1792 |>.take 64))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def stripes21_28Ok : PLift (checkStripes 2097152 (basePrimes.drop 1792 |>.take 64) stripes21_28 = true) := ⟨by decide +kernel⟩

noncomputable def stripes21_29 : List (ℕ × ℕ) := eval% (stripeData 2097152 (basePrimes.drop 1856 |>.take 64))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def stripes21_29Ok : PLift (checkStripes 2097152 (basePrimes.drop 1856 |>.take 64) stripes21_29 = true) := ⟨by decide +kernel⟩

noncomputable def stripes21_30 : List (ℕ × ℕ) := eval% (stripeData 2097152 (basePrimes.drop 1920 |>.take 64))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def stripes21_30Ok : PLift (checkStripes 2097152 (basePrimes.drop 1920 |>.take 64) stripes21_30 = true) := ⟨by decide +kernel⟩

noncomputable def stripes21_31 : List (ℕ × ℕ) := eval% (stripeData 2097152 (basePrimes.drop 1984 |>.take 64))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def stripes21_31Ok : PLift (checkStripes 2097152 (basePrimes.drop 1984 |>.take 64) stripes21_31 = true) := ⟨by decide +kernel⟩

noncomputable def sieveTree21 : SieveTree := SieveTree.fork (SieveTree.fork (SieveTree.fork (SieveTree.fork (SieveTree.fork (SieveTree.group 4 true stripes21_0) (SieveTree.group 50244 true stripes21_1)) (SieveTree.fork (SieveTree.group 268644 true stripes21_2) (SieveTree.group 697380 true stripes21_3))) (SieveTree.fork (SieveTree.fork (SieveTree.group 1323564 true stripes21_4) (SieveTree.group 2283384 true stripes21_5)) (SieveTree.fork (SieveTree.group 3545784 true stripes21_6) (SieveTree.group 5059380 true stripes21_7)))) (SieveTree.fork (SieveTree.fork (SieveTree.fork (SieveTree.group 6760164 true stripes21_8) (SieveTree.group 8899980 true stripes21_9)) (SieveTree.fork (SieveTree.group 11438544 true stripes21_10) (SieveTree.group 14220444 true stripes21_11))) (SieveTree.fork (SieveTree.fork (SieveTree.group 17152224 true stripes21_12) (SieveTree.group 20460804 true stripes21_13)) (SieveTree.fork (SieveTree.group 24381144 true stripes21_14) (SieveTree.group 28705464 true stripes21_15))))) (SieveTree.fork (SieveTree.fork (SieveTree.fork (SieveTree.fork (SieveTree.group 33382620 true stripes21_16) (SieveTree.group 38202540 true stripes21_17)) (SieveTree.fork (SieveTree.group 43459164 true stripes21_18) (SieveTree.group 48718320 true stripes21_19))) (SieveTree.fork (SieveTree.fork (SieveTree.group 54883764 true stripes21_20) (SieveTree.group 61749384 true stripes21_21)) (SieveTree.fork (SieveTree.group 69348864 true stripes21_22) (SieveTree.group 76174824 true stripes21_23)))) (SieveTree.fork (SieveTree.fork (SieveTree.fork (SieveTree.group 83424444 true stripes21_24) (SieveTree.group 91435764 true stripes21_25)) (SieveTree.fork (SieveTree.group 100153704 true stripes21_26) (SieveTree.group 109032144 true stripes21_27))) (SieveTree.fork (SieveTree.fork (SieveTree.group 117949440 true stripes21_28) (SieveTree.group 126993984 true stripes21_29)) (SieveTree.fork (SieveTree.group 138095580 true stripes21_30) (SieveTree.group 148902024 true stripes21_31)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def sievePivots21 : PLift (sieveTree21.pivots = takeBase 304078794) := ⟨by decide +kernel⟩

set_option maxRecDepth 32768 in
theorem sieveGood21 (w : ℕ) (hw : w≤2097152) : sieveTree21.valid w :=
  ⟨⟨⟨⟨⟨stripeGroup_valid w 2097152 4 (basePrimes.drop 0 |>.take 64) stripes21_0 hw (by decide +kernel) (checkStripes_eq _ _ _ stripes21_0Ok.down),stripeGroup_valid w 2097152 50244 (basePrimes.drop 64 |>.take 64) stripes21_1 hw (by decide +kernel) (checkStripes_eq _ _ _ stripes21_1Ok.down)⟩,⟨stripeGroup_valid w 2097152 268644 (basePrimes.drop 128 |>.take 64) stripes21_2 hw (by decide +kernel) (checkStripes_eq _ _ _ stripes21_2Ok.down),stripeGroup_valid w 2097152 697380 (basePrimes.drop 192 |>.take 64) stripes21_3 hw (by decide +kernel) (checkStripes_eq _ _ _ stripes21_3Ok.down)⟩⟩,⟨⟨stripeGroup_valid w 2097152 1323564 (basePrimes.drop 256 |>.take 64) stripes21_4 hw (by decide +kernel) (checkStripes_eq _ _ _ stripes21_4Ok.down),stripeGroup_valid w 2097152 2283384 (basePrimes.drop 320 |>.take 64) stripes21_5 hw (by decide +kernel) (checkStripes_eq _ _ _ stripes21_5Ok.down)⟩,⟨stripeGroup_valid w 2097152 3545784 (basePrimes.drop 384 |>.take 64) stripes21_6 hw (by decide +kernel) (checkStripes_eq _ _ _ stripes21_6Ok.down),stripeGroup_valid w 2097152 5059380 (basePrimes.drop 448 |>.take 64) stripes21_7 hw (by decide +kernel) (checkStripes_eq _ _ _ stripes21_7Ok.down)⟩⟩⟩,⟨⟨⟨stripeGroup_valid w 2097152 6760164 (basePrimes.drop 512 |>.take 64) stripes21_8 hw (by decide +kernel) (checkStripes_eq _ _ _ stripes21_8Ok.down),stripeGroup_valid w 2097152 8899980 (basePrimes.drop 576 |>.take 64) stripes21_9 hw (by decide +kernel) (checkStripes_eq _ _ _ stripes21_9Ok.down)⟩,⟨stripeGroup_valid w 2097152 11438544 (basePrimes.drop 640 |>.take 64) stripes21_10 hw (by decide +kernel) (checkStripes_eq _ _ _ stripes21_10Ok.down),stripeGroup_valid w 2097152 14220444 (basePrimes.drop 704 |>.take 64) stripes21_11 hw (by decide +kernel) (checkStripes_eq _ _ _ stripes21_11Ok.down)⟩⟩,⟨⟨stripeGroup_valid w 2097152 17152224 (basePrimes.drop 768 |>.take 64) stripes21_12 hw (by decide +kernel) (checkStripes_eq _ _ _ stripes21_12Ok.down),stripeGroup_valid w 2097152 20460804 (basePrimes.drop 832 |>.take 64) stripes21_13 hw (by decide +kernel) (checkStripes_eq _ _ _ stripes21_13Ok.down)⟩,⟨stripeGroup_valid w 2097152 24381144 (basePrimes.drop 896 |>.take 64) stripes21_14 hw (by decide +kernel) (checkStripes_eq _ _ _ stripes21_14Ok.down),stripeGroup_valid w 2097152 28705464 (basePrimes.drop 960 |>.take 64) stripes21_15 hw (by decide +kernel) (checkStripes_eq _ _ _ stripes21_15Ok.down)⟩⟩⟩⟩,⟨⟨⟨⟨stripeGroup_valid w 2097152 33382620 (basePrimes.drop 1024 |>.take 64) stripes21_16 hw (by decide +kernel) (checkStripes_eq _ _ _ stripes21_16Ok.down),stripeGroup_valid w 2097152 38202540 (basePrimes.drop 1088 |>.take 64) stripes21_17 hw (by decide +kernel) (checkStripes_eq _ _ _ stripes21_17Ok.down)⟩,⟨stripeGroup_valid w 2097152 43459164 (basePrimes.drop 1152 |>.take 64) stripes21_18 hw (by decide +kernel) (checkStripes_eq _ _ _ stripes21_18Ok.down),stripeGroup_valid w 2097152 48718320 (basePrimes.drop 1216 |>.take 64) stripes21_19 hw (by decide +kernel) (checkStripes_eq _ _ _ stripes21_19Ok.down)⟩⟩,⟨⟨stripeGroup_valid w 2097152 54883764 (basePrimes.drop 1280 |>.take 64) stripes21_20 hw (by decide +kernel) (checkStripes_eq _ _ _ stripes21_20Ok.down),stripeGroup_valid w 2097152 61749384 (basePrimes.drop 1344 |>.take 64) stripes21_21 hw (by decide +kernel) (checkStripes_eq _ _ _ stripes21_21Ok.down)⟩,⟨stripeGroup_valid w 2097152 69348864 (basePrimes.drop 1408 |>.take 64) stripes21_22 hw (by decide +kernel) (checkStripes_eq _ _ _ stripes21_22Ok.down),stripeGroup_valid w 2097152 76174824 (basePrimes.drop 1472 |>.take 64) stripes21_23 hw (by decide +kernel) (checkStripes_eq _ _ _ stripes21_23Ok.down)⟩⟩⟩,⟨⟨⟨stripeGroup_valid w 2097152 83424444 (basePrimes.drop 1536 |>.take 64) stripes21_24 hw (by decide +kernel) (checkStripes_eq _ _ _ stripes21_24Ok.down),stripeGroup_valid w 2097152 91435764 (basePrimes.drop 1600 |>.take 64) stripes21_25 hw (by decide +kernel) (checkStripes_eq _ _ _ stripes21_25Ok.down)⟩,⟨stripeGroup_valid w 2097152 100153704 (basePrimes.drop 1664 |>.take 64) stripes21_26 hw (by decide +kernel) (checkStripes_eq _ _ _ stripes21_26Ok.down),stripeGroup_valid w 2097152 109032144 (basePrimes.drop 1728 |>.take 64) stripes21_27 hw (by decide +kernel) (checkStripes_eq _ _ _ stripes21_27Ok.down)⟩⟩,⟨⟨stripeGroup_valid w 2097152 117949440 (basePrimes.drop 1792 |>.take 64) stripes21_28 hw (by decide +kernel) (checkStripes_eq _ _ _ stripes21_28Ok.down),stripeGroup_valid w 2097152 126993984 (basePrimes.drop 1856 |>.take 64) stripes21_29 hw (by decide +kernel) (checkStripes_eq _ _ _ stripes21_29Ok.down)⟩,⟨stripeGroup_valid w 2097152 138095580 (basePrimes.drop 1920 |>.take 64) stripes21_30 hw (by decide +kernel) (checkStripes_eq _ _ _ stripes21_30Ok.down),stripeGroup_valid w 2097152 148902024 (basePrimes.drop 1984 |>.take 64) stripes21_31 hw (by decide +kernel) (checkStripes_eq _ _ _ stripes21_31Ok.down)⟩⟩⟩⟩⟩

noncomputable def narrowRows13 : List (ℕ × ℕ) := eval% (stripeData 8192 (takeBase 1048576))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def narrowRows13Ok : PLift (checkStripes 8192 (takeBase 1048576) narrowRows13=true) := ⟨by decide +kernel⟩

noncomputable def narrowRows14 : List (ℕ × ℕ) := eval% (stripeData 16384 (takeBase 4194304))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def narrowRows14Ok : PLift (checkStripes 16384 (takeBase 4194304) narrowRows14=true) := ⟨by decide +kernel⟩

noncomputable def narrowRows15 : List (ℕ × ℕ) := eval% (stripeData 32768 (takeBase 8388608))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def narrowRows15Ok : PLift (checkStripes 32768 (takeBase 8388608) narrowRows15=true) := ⟨by decide +kernel⟩

def cachedSmall : List (ℕ × ℕ × SignedRanks) := eval% (smallCofactorRanks)

def cachedCofactorBits : ℕ := eval% (baseCofactorBits)

def cachedCofactorRanks : SignedRanks := eval% (baseCofactorRanks)

def cachedPivots : ℕ := eval% (nativeMask 0 1151328)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def smallDataOk : PLift (smallCofactorRanks = cachedSmall) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def cofactorBitsOk : PLift (baseCofactorBits = cachedCofactorBits) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def cofactorRanksOk : PLift (baseCofactorRanks = cachedCofactorRanks) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def pivotBitsOk : PLift (nativeMask 0 1151328 = cachedPivots) := ⟨by decide +kernel⟩

theorem pivots_spec : ∀ i<semiBase, cachedPivots.testBit i = true ↔ (oddIndex i).Prime := by
  intro i hi
  rw [← pivotBitsOk.down]
  simpa only [zero_add] using nativeMask_bit 0 1151328 i hi (by decide)

def useTree18 (k : ℕ) : Bool := 17≤k && k≤18

noncomputable def tileSieve (l k : ℕ) : ℕ :=
  if k=13 ∧ 2*(l+2^k)≤1048576 then primeCache (.group 0 true narrowRows13) l (2^k)
  else if k=14 ∧ 2*(l+2^k)≤4194304 then primeCache (.group 0 true narrowRows14) l (2^k)
  else if k=15 ∧ 2*(l+2^k)≤8388608 then primeCache (.group 0 true narrowRows15) l (2^k)
  else if useTree18 k then primeCache sieveTree18 l (2^k)
  else if 20≤k then primeCache sieveTree21 l (2^k)
  else nativeMask l (2^k)

theorem tileSieve_eq (l k : ℕ) (hk : k≤21) (hw : 2*(l+2^k)≤304078794) :
    tileSieve l k = nativeMask l (2^k) := by
  unfold tileSieve
  split
  · rename_i h
    obtain ⟨rfl,hl⟩ := h
    exact primeCache_single l (2^13) 1048576 narrowRows13 narrowRows13Ok.down hl
  split
  · rename_i h
    obtain ⟨rfl,hl⟩ := h
    exact primeCache_single l (2^14) 4194304 narrowRows14 narrowRows14Ok.down hl
  split
  · rename_i h
    obtain ⟨rfl,hl⟩ := h
    exact primeCache_single l (2^15) 8388608 narrowRows15 narrowRows15Ok.down hl
  split
  · rename_i h
    have hk' : k≤18 :=
      (show 17≤k ∧ k≤18 by simpa only [useTree18,Bool.and_eq_true,decide_eq_true_eq] using h).2
    exact plan_to_native _ _ _ (sieveGood18 _ (Nat.pow_le_pow_right (by decide) hk')) sievePivots18.down hw
  · split
    · exact plan_to_native _ _ _ (sieveGood21 _ (Nat.pow_le_pow_right (by decide) hk)) sievePivots21.down hw
    · rfl

def tileData (l k : ℕ) : ℕ × ℕ :=
  let w := 2^k
  let bits := if 17≤k then reifyPrimeBits l k else nativeMask l w
  let ranks := if denseBase≤l ∧ l<denseEnd ∨ semiBase≤l then primeRanks l k bits else 0
  (bits,ranks)


def localMasks : ℕ → Masks32
  | 0 => eval% (masks32 1)
  | 1 => eval% (masks32 1)
  | 2 => eval% (masks32 1)
  | 3 => eval% (masks32 1)
  | 4 => eval% (masks32 1)
  | 5 => eval% (masks32 1)
  | 6 => eval% (masks32 2)
  | 7 => eval% (masks32 4)
  | 8 => eval% (masks32 8)
  | 9 => eval% (masks32 16)
  | 10 => eval% (masks32 32)
  | 11 => eval% (masks32 64)
  | 12 => eval% (masks32 128)
  | 13 => eval% (masks32 256)
  | 14 => eval% (masks32 512)
  | 15 => eval% (masks32 1024)
  | 16 => eval% (masks32 2048)
  | 17 => eval% (masks32 4096)
  | 18 => eval% (masks32 8192)
  | 19 => eval% (masks32 16384)
  | 20 => eval% (masks32 32768)
  | 21 => eval% (masks32 65536)
  | _ => (0,0,0,0,0)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def maskOk0 : PLift (masks32 1 = localMasks 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def maskOk1 : PLift (masks32 1 = localMasks 1) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def maskOk2 : PLift (masks32 1 = localMasks 2) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def maskOk3 : PLift (masks32 1 = localMasks 3) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def maskOk4 : PLift (masks32 1 = localMasks 4) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def maskOk5 : PLift (masks32 1 = localMasks 5) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def maskOk6 : PLift (masks32 2 = localMasks 6) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def maskOk7 : PLift (masks32 4 = localMasks 7) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def maskOk8 : PLift (masks32 8 = localMasks 8) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def maskOk9 : PLift (masks32 16 = localMasks 9) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def maskOk10 : PLift (masks32 32 = localMasks 10) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def maskOk11 : PLift (masks32 64 = localMasks 11) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def maskOk12 : PLift (masks32 128 = localMasks 12) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def maskOk13 : PLift (masks32 256 = localMasks 13) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def maskOk14 : PLift (masks32 512 = localMasks 14) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def maskOk15 : PLift (masks32 1024 = localMasks 15) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def maskOk16 : PLift (masks32 2048 = localMasks 16) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def maskOk17 : PLift (masks32 4096 = localMasks 17) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def maskOk18 : PLift (masks32 8192 = localMasks 18) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def maskOk19 : PLift (masks32 16384 = localMasks 19) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def maskOk20 : PLift (masks32 32768 = localMasks 20) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def maskOk21 : PLift (masks32 65536 = localMasks 21) := ⟨by decide +kernel⟩

theorem localMasks_ok (k : ℕ) (hk : k≤21) :
    masks32 ((2^k+31)/32) = localMasks k := by
  interval_cases k

  · exact maskOk0.down
  · exact maskOk1.down
  · exact maskOk2.down
  · exact maskOk3.down
  · exact maskOk4.down
  · exact maskOk5.down
  · exact maskOk6.down
  · exact maskOk7.down
  · exact maskOk8.down
  · exact maskOk9.down
  · exact maskOk10.down
  · exact maskOk11.down
  · exact maskOk12.down
  · exact maskOk13.down
  · exact maskOk14.down
  · exact maskOk15.down
  · exact maskOk16.down
  · exact maskOk17.down
  · exact maskOk18.down
  · exact maskOk19.down
  · exact maskOk20.down
  · exact maskOk21.down

abbrev RawTile := ℕ × ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ

def unpackTile : RawTile → TileRecord
  | (l,k,du,dv,su,sv,pu,pv,ru,rv,tu,tv,qu,qv) =>
    (l,k,(du,dv),(su,sv),(pu,pv),(ru,rv),(tu,tv),(qu,qv))

def readTiles (rs : List RawTile) : List TileEntry :=
  rs.map (fun s => let r := unpackTile s; (r, tileData r.1 r.2.1))

abbrev localCheckClaim (c : Chapter) (e : TileEntry) : Prop :=
  let k := e.1.2.1
  let A := recordToBlock e.1
  let ms := localMasks k
  A.shape c k ∧
    (2^k ≤ 32*((2^k+31)/32) ∧ 32*((2^k+31)/32) ≤ 2097152) ∧
    tileSieve A.start k = e.2.1 ∧
    spanScore A.start k e.2.1 (2^k) = A.prime ∧
    roughEval A.start k e.2.1 ms cachedCofactorBits cachedCofactorRanks cachedSmall c.separateTail = A.rough ∧
    ((if c.denseQueries || c.semiQueries then primeRanks A.start k e.2.1 else e.2.2) = e.2.2) ∧
    ((if c.denseQueries then denseAt A.start k e.2.2 A.densePre else (0,0)) = A.dense) ∧
    ((if c.semiQueries then semiFaster A.start k e.2.1 e.2.2 cachedPivots A.semiPre else (0,0)) = A.semi)

noncomputable def checkEntry (c : Chapter) (e : TileEntry) : Bool :=
  let k := e.1.2.1
  let A := recordToBlock e.1
  let ms := localMasks k
  decide (A.shape c k) &&
    decide (2^k ≤ 32*((2^k+31)/32) ∧ 32*((2^k+31)/32) ≤ 2097152) &&
    (tileSieve A.start k == e.2.1) &&
    (spanScore A.start k e.2.1 (2^k) == A.prime) &&
    (roughEval A.start k e.2.1 ms cachedCofactorBits cachedCofactorRanks cachedSmall c.separateTail == A.rough) &&
    ((if c.denseQueries || c.semiQueries then primeRanks A.start k e.2.1 else e.2.2) == e.2.2) &&
    ((if c.denseQueries then denseAt A.start k e.2.2 A.densePre else (0,0)) == A.dense) &&
    ((if c.semiQueries then semiFaster A.start k e.2.1 e.2.2 cachedPivots A.semiPre else (0,0)) == A.semi)

theorem entrySound (c : Chapter) (e : TileEntry) (h : checkEntry c e=true) :
    BlockSound c (recordToBlock e.1) := by
  have hlocal : localCheckClaim c e := by
    simpa only [checkEntry,localCheckClaim,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,and_assoc] using h
  obtain ⟨ha,hn,hm,hp,hrough,ht,hd,hs⟩ := hlocal
  let k := e.1.2.1
  let A := recordToBlock e.1
  have hk : k≤21 := ha.2.1
  have hwidth : A.width=2^k := ha.1
  have he : 2*(A.start+2^k)≤304078794 := by rw [← hwidth]; exact ha.2.2.1
  have hsieve := (tileSieve_eq A.start k hk he).symm.trans hm
  refine BlockSound.ofTile c A k e.2.1 e.2.2 ((2^k+31)/32) cachedPivots
    (localMasks k) cachedCofactorBits cachedCofactorRanks cachedSmall ha hn (localMasks_ok k hk)
    cofactorBitsOk.down cofactorRanksOk.down smallDataOk.down pivots_spec hsieve hp hrough ?_ hd hs
  intro hor
  have hord : (c.denseQueries || c.semiQueries) = true := by simpa only [Bool.or_eq_true] using hor
  simpa only [hord,if_true] using ht


noncomputable def certifiedSegment (c : Chapter) (xs : List TileEntry)
    (h : verifyBatch c (checkEntry c) xs=true) : SoundSegment c :=
  ⟨batchBlock xs,batchSound c (checkEntry c) (entrySound c) xs h⟩

def chapter0 : Chapter := ⟨true,false,false⟩
def chapter1 : Chapter := ⟨true,true,false⟩
def chapter2 : Chapter := ⟨true,true,true⟩
def chapter3 : Chapter := ⟨false,false,true⟩
def chapter4 : Chapter := ⟨false,false,true⟩
noncomputable def tile0_0 : List TileEntry := eval% (readTiles [
  (0,12,0,0,0,0,-13,-13,69,89,0,0,0,0),
  (4096,12,0,0,0,0,4,-4,-221,77,0,0,0,0),
  (8192,9,0,0,0,0,0,2,-125,-51,0,0,0,0)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile0_0Ok : PLift (verifyBatch chapter0 (checkEntry chapter0) tile0_0 = true) := ⟨by decide +kernel⟩

noncomputable def tile0_1 : List TileEntry := eval% (readTiles [
  (8704,3,0,0,0,0,0,2,34,-46,0,0,0,0),
  (8712,2,0,0,0,0,1,-1,-51,39,0,0,0,0),
  (8716,1,0,0,0,0,0,0,38,72,0,0,0,0)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile0_1Ok : PLift (verifyBatch chapter0 (checkEntry chapter0) tile0_1 = true) := ⟨by decide +kernel⟩

noncomputable def tile0_2 : List TileEntry := eval% (readTiles [
  (8718,0,0,0,0,0,0,0,10,-16,0,0,0,0)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile0_2Ok : PLift (verifyBatch chapter0 (checkEntry chapter0) tile0_2 = true) := ⟨by decide +kernel⟩

noncomputable def chapterSegments0 : List (SoundSegment chapter0) := [
  certifiedSegment chapter0 tile0_0 tile0_0Ok.down,
  certifiedSegment chapter0 tile0_1 tile0_1Ok.down,
  certifiedSegment chapter0 tile0_2 tile0_2Ok.down
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chapterSegments0Ok : PLift (chapterFits chapterSegments0=true) := ⟨by decide +kernel⟩

def chapterBlock0 : Block := ⟨0,8719,(0,0),(0,0),(-8,-14),(-246,164),(0,0),(0,0)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chapterSegments0Data : PLift (chapterBlock chapterSegments0=chapterBlock0) := ⟨by decide +kernel⟩

theorem chapterSound0 : BlockSound chapter0 chapterBlock0 :=
  chapterSegments0Data.down ▸ chapterSound chapterSegments0 chapterSegments0Ok.down

noncomputable def tile1_0 : List TileEntry := eval% (readTiles [
  (8719,11,0,0,0,0,-12,14,220,-172,680,-158,0,0),
  (10767,11,-12,14,0,0,-7,-23,5,511,991,-189,0,0),
  (12815,11,-19,-9,0,0,7,3,37,-109,-1184,-120,0,0)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile1_0Ok : PLift (verifyBatch chapter1 (checkEntry chapter1) tile1_0 = true) := ⟨by decide +kernel⟩

noncomputable def tile1_1 : List TileEntry := eval% (readTiles [
  (14863,10,-12,-6,0,0,-2,2,72,4,4704,-48,0,0),
  (15887,8,-14,-4,0,0,-8,0,84,30,-1079,-13,0,0),
  (16143,7,-22,-4,0,0,-1,7,-58,-170,-844,-92,0,0)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile1_1Ok : PLift (verifyBatch chapter1 (checkEntry chapter1) tile1_1 = true) := ⟨by decide +kernel⟩

noncomputable def tile1_2 : List TileEntry := eval% (readTiles [
  (16271,6,-23,3,0,0,-3,5,28,-30,-1259,289,0,0),
  (16335,5,-26,8,0,0,0,-2,80,14,495,1,0,0),
  (16367,4,-26,6,0,0,-1,-1,-24,44,-262,102,0,0)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile1_2Ok : PLift (verifyBatch chapter1 (checkEntry chapter1) tile1_2 = true) := ⟨by decide +kernel⟩

noncomputable def tile1_3 : List TileEntry := eval% (readTiles [
  (16383,0,-27,5,0,0,0,0,-10,-16,-108,0,0,0),
  (16384,11,-27,5,0,0,8,-6,-201,117,898,544,0,0),
  (18432,11,-19,-1,0,0,8,-24,-20,380,1751,-127,0,0)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile1_3Ok : PLift (verifyBatch chapter1 (checkEntry chapter1) tile1_3 = true) := ⟨by decide +kernel⟩

noncomputable def tile1_4 : List TileEntry := eval% (readTiles [
  (20480,11,-11,-25,0,0,-20,14,43,-109,-258,-132,0,0),
  (22528,11,-31,-11,0,0,-5,-7,-93,-237,3022,-872,0,0),
  (24576,11,-36,-18,0,0,17,-5,-8,432,3107,1305,0,0)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile1_4Ok : PLift (verifyBatch chapter1 (checkEntry chapter1) tile1_4 = true) := ⟨by decide +kernel⟩

noncomputable def tile1_5 : List TileEntry := eval% (readTiles [
  (26624,11,-19,-23,0,0,0,-4,-123,-159,1394,-1280,0,0),
  (28672,11,-19,-27,0,0,1,7,135,-61,-1557,839,0,0),
  (30720,11,-18,-20,0,0,11,-9,-13,25,-211,91,0,0)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile1_5Ok : PLift (verifyBatch chapter1 (checkEntry chapter1) tile1_5 = true) := ⟨by decide +kernel⟩

noncomputable def tile1_6 : List TileEntry := eval% (readTiles [
  (32768,11,-7,-29,0,0,-8,20,-105,-209,-86,966,0,0),
  (34816,11,-15,-9,0,0,-11,-19,60,380,723,3877,0,0),
  (36864,11,-26,-28,0,0,8,-8,173,129,3435,-283,0,0)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile1_6Ok : PLift (verifyBatch chapter1 (checkEntry chapter1) tile1_6 = true) := ⟨by decide +kernel⟩

noncomputable def tile1_7 : List TileEntry := eval% (readTiles [
  (38912,11,-18,-36,0,0,14,-8,-339,-89,-9,1001,0,0),
  (40960,11,-4,-44,0,0,-4,4,250,-20,-85,-971,0,0),
  (43008,11,-8,-40,0,0,-18,14,346,-72,-1045,801,0,0)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile1_7Ok : PLift (verifyBatch chapter1 (checkEntry chapter1) tile1_7 = true) := ⟨by decide +kernel⟩

noncomputable def tile1_8 : List TileEntry := eval% (readTiles [
  (45056,11,-26,-26,0,0,24,14,-283,-381,925,-161,0,0),
  (47104,11,-2,-12,0,0,-20,12,-113,-63,-1713,-1145,0,0),
  (49152,11,-22,0,0,0,-10,-2,166,384,1186,288,0,0)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile1_8Ok : PLift (verifyBatch chapter1 (checkEntry chapter1) tile1_8 = true) := ⟨by decide +kernel⟩

noncomputable def tile1_9 : List TileEntry := eval% (readTiles [
  (51200,11,-32,-2,0,0,6,10,-338,-174,2670,146,0,0),
  (53248,11,-26,8,0,0,0,-4,178,-116,-77,943,0,0),
  (55296,11,-26,4,0,0,-3,-9,68,-6,1644,478,0,0)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile1_9Ok : PLift (verifyBatch chapter1 (checkEntry chapter1) tile1_9 = true) := ⟨by decide +kernel⟩

noncomputable def tile1_10 : List TileEntry := eval% (readTiles [
  (57344,11,-29,-5,0,0,-24,6,92,-56,949,161,0,0),
  (59392,11,-53,1,0,0,-14,16,213,-251,-862,1154,0,0),
  (61440,11,-67,17,0,0,4,-16,-100,264,4078,-1740,0,0)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile1_10Ok : PLift (verifyBatch chapter1 (checkEntry chapter1) tile1_10 = true) := ⟨by decide +kernel⟩

noncomputable def tile1_11 : List TileEntry := eval% (readTiles [
  (63488,11,-63,1,0,0,-3,7,-20,-100,1805,461,0,0),
  (65536,11,-66,8,0,0,10,-12,-275,21,1615,-379,0,0),
  (67584,11,-56,-4,0,0,6,-8,52,386,-1596,-508,0,0)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile1_11Ok : PLift (verifyBatch chapter1 (checkEntry chapter1) tile1_11 = true) := ⟨by decide +kernel⟩

noncomputable def tile1_12 : List TileEntry := eval% (readTiles [
  (69632,11,-50,-12,0,0,4,-6,53,341,112,-506,0,0),
  (71680,11,-46,-18,0,0,-6,-12,-6,94,1447,3135,0,0),
  (73728,11,-52,-30,0,0,-5,13,99,83,-4850,-1852,0,0)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile1_12Ok : PLift (verifyBatch chapter1 (checkEntry chapter1) tile1_12 = true) := ⟨by decide +kernel⟩

noncomputable def tile1_13 : List TileEntry := eval% (readTiles [
  (75776,11,-57,-17,0,0,13,5,-162,-202,2090,-932,0,0),
  (77824,11,-44,-12,0,0,9,9,-154,-426,623,541,0,0),
  (79872,11,-35,-3,0,0,-5,-3,97,107,-2940,972,0,0)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile1_13Ok : PLift (verifyBatch chapter1 (checkEntry chapter1) tile1_13 = true) := ⟨by decide +kernel⟩

noncomputable def tile1_14 : List TileEntry := eval% (readTiles [
  (81920,11,-40,-6,0,0,-3,-29,-177,349,4192,-356,0,0),
  (83968,11,-43,-35,0,0,22,24,2,-196,1325,1329,0,0),
  (86016,11,-21,-11,0,0,-5,-11,181,11,-798,-1688,0,0)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile1_14Ok : PLift (verifyBatch chapter1 (checkEntry chapter1) tile1_14 = true) := ⟨by decide +kernel⟩

noncomputable def tile1_15 : List TileEntry := eval% (readTiles [
  (88064,11,-26,-22,0,0,8,-6,80,296,417,1829,0,0),
  (90112,11,-18,-28,0,0,-1,-1,4,42,103,-5,0,0),
  (92160,11,-19,-29,0,0,-4,0,-37,-167,467,-735,0,0)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile1_15Ok : PLift (verifyBatch chapter1 (checkEntry chapter1) tile1_15 = true) := ⟨by decide +kernel⟩

noncomputable def tile1_16 : List TileEntry := eval% (readTiles [
  (94208,11,-23,-29,0,0,7,-3,-221,289,772,-120,0,0),
  (96256,11,-16,-32,0,0,-23,-9,325,57,-423,587,0,0),
  (98304,11,-39,-41,0,0,24,0,-626,324,1477,-1703,0,0)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile1_16Ok : PLift (verifyBatch chapter1 (checkEntry chapter1) tile1_16 = true) := ⟨by decide +kernel⟩

noncomputable def tile1_17 : List TileEntry := eval% (readTiles [
  (100352,11,-15,-41,0,0,-11,-1,182,-92,2719,2365,0,0),
  (102400,11,-26,-42,0,0,11,3,-47,-431,-2479,-749,0,0),
  (104448,11,-15,-39,0,0,-19,5,223,49,1387,525,0,0)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile1_17Ok : PLift (verifyBatch chapter1 (checkEntry chapter1) tile1_17 = true) := ⟨by decide +kernel⟩

noncomputable def tile1_18 : List TileEntry := eval% (readTiles [
  (106496,11,-34,-34,0,0,-1,5,20,30,-1092,1048,0,0),
  (108544,11,-35,-29,0,0,-7,1,-52,76,-1834,-500,0,0),
  (110592,11,-42,-28,0,0,2,4,273,-153,138,-286,0,0)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile1_18Ok : PLift (verifyBatch chapter1 (checkEntry chapter1) tile1_18 = true) := ⟨by decide +kernel⟩

noncomputable def tile1_19 : List TileEntry := eval% (readTiles [
  (112640,11,-40,-24,0,0,-2,6,-291,79,891,299,0,0),
  (114688,11,-42,-18,0,0,0,-10,21,-29,2668,408,0,0),
  (116736,11,-42,-28,0,0,-1,-1,39,-5,-696,-460,0,0)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile1_19Ok : PLift (verifyBatch chapter1 (checkEntry chapter1) tile1_19 = true) := ⟨by decide +kernel⟩

noncomputable def tile1_20 : List TileEntry := eval% (readTiles [
  (118784,11,-43,-29,0,0,3,-7,-197,-179,-105,-775,0,0),
  (120832,11,-40,-36,0,0,-6,-12,221,245,1474,-10,0,0),
  (122880,11,-46,-48,0,0,0,16,239,-75,-4271,355,0,0)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile1_20Ok : PLift (verifyBatch chapter1 (checkEntry chapter1) tile1_20 = true) := ⟨by decide +kernel⟩

noncomputable def tile1_21 : List TileEntry := eval% (readTiles [
  (124928,11,-46,-32,0,0,21,-5,-196,-14,936,-98,0,0),
  (126976,11,-25,-37,0,0,0,12,-180,90,-560,216,0,0),
  (129024,11,-25,-25,0,0,-8,12,297,-251,310,162,0,0)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile1_21Ok : PLift (verifyBatch chapter1 (checkEntry chapter1) tile1_21 = true) := ⟨by decide +kernel⟩

noncomputable def tile1_22 : List TileEntry := eval% (readTiles [
  (131072,12,-33,-13,0,0,-4,-18,-109,277,905,561,0,0),
  (135168,12,-37,-31,0,0,-28,2,-558,-98,2330,0,0,0),
  (139264,12,-65,-29,0,0,39,-13,492,256,-1920,4350,0,0)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile1_22Ok : PLift (verifyBatch chapter1 (checkEntry chapter1) tile1_22 = true) := ⟨by decide +kernel⟩

noncomputable def tile1_23 : List TileEntry := eval% (readTiles [
  (143360,12,-26,-42,0,0,-18,-40,-112,432,1426,-2626,0,0),
  (147456,12,-44,-82,0,0,23,-5,9,-83,-3009,-29,0,0),
  (151552,12,-21,-87,0,0,-11,15,-110,-176,57,87,0,0)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile1_23Ok : PLift (verifyBatch chapter1 (checkEntry chapter1) tile1_23 = true) := ⟨by decide +kernel⟩

noncomputable def tile1_24 : List TileEntry := eval% (readTiles [
  (155648,12,-32,-72,0,0,9,1,267,343,2292,-970,0,0),
  (159744,12,-23,-71,0,0,-3,1,290,176,-189,6151,0,0),
  (163840,12,-26,-70,0,0,-4,12,233,-267,-469,-3403,0,0)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile1_24Ok : PLift (verifyBatch chapter1 (checkEntry chapter1) tile1_24 = true) := ⟨by decide +kernel⟩

noncomputable def tile1_25 : List TileEntry := eval% (readTiles [
  (167936,12,-30,-58,0,0,25,-13,-248,-62,879,-1351,0,0),
  (172032,12,-5,-71,0,0,-28,4,-213,-359,253,6271,0,0),
  (176128,12,-33,-67,0,0,-21,-15,217,441,-3201,-1081,0,0)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile1_25Ok : PLift (verifyBatch chapter1 (checkEntry chapter1) tile1_25 = true) := ⟨by decide +kernel⟩

noncomputable def tile1_26 : List TileEntry := eval% (readTiles [
  (180224,12,-54,-82,0,0,-24,0,-402,-174,1429,3225,0,0),
  (184320,12,-78,-82,0,0,2,-16,7,389,947,-985,0,0),
  (188416,12,-76,-98,0,0,-8,12,-298,-252,-506,-4348,0,0)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile1_26Ok : PLift (verifyBatch chapter1 (checkEntry chapter1) tile1_26 = true) := ⟨by decide +kernel⟩

noncomputable def tile1_27 : List TileEntry := eval% (readTiles [
  (192512,12,-84,-86,0,0,32,-18,59,245,2116,9918,0,0),
  (196608,12,-52,-104,0,0,-4,4,100,-462,1361,-7495,0,0),
  (200704,12,-56,-100,0,0,-30,10,341,413,-248,450,0,0)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile1_27Ok : PLift (verifyBatch chapter1 (checkEntry chapter1) tile1_27 = true) := ⟨by decide +kernel⟩

noncomputable def tile1_28 : List TileEntry := eval% (readTiles [
  (204800,12,-86,-90,0,0,28,18,171,-579,-562,-4238,0,0),
  (208896,12,-58,-72,0,0,2,14,-257,361,-1429,1103,0,0),
  (212992,12,-56,-58,0,0,-6,-4,244,110,863,-3165,0,0)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile1_28Ok : PLift (verifyBatch chapter1 (checkEntry chapter1) tile1_28 = true) := ⟨by decide +kernel⟩

noncomputable def tile1_29 : List TileEntry := eval% (readTiles [
  (217088,12,-62,-62,0,0,-9,-5,-116,34,245,5231,0,0),
  (221184,12,-71,-67,0,0,3,1,-467,367,-4384,1704,0,0),
  (225280,12,-68,-66,0,0,5,-9,123,-461,-3086,-356,0,0)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile1_29Ok : PLift (verifyBatch chapter1 (checkEntry chapter1) tile1_29 = true) := ⟨by decide +kernel⟩

noncomputable def tile1_30 : List TileEntry := eval% (readTiles [
  (229376,12,-63,-75,0,0,-20,42,-399,-443,1443,1567,0,0),
  (233472,12,-83,-33,0,0,5,1,29,387,2647,-1923,0,0),
  (237568,12,-78,-32,0,0,-1,11,100,368,178,1910,0,0)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile1_30Ok : PLift (verifyBatch chapter1 (checkEntry chapter1) tile1_30 = true) := ⟨by decide +kernel⟩

noncomputable def tile1_31 : List TileEntry := eval% (readTiles [
  (241664,12,-79,-21,0,0,31,7,-182,-168,1837,271,0,0),
  (245760,12,-48,-14,0,0,-34,-6,386,982,4453,-787,0,0),
  (249856,12,-82,-20,0,0,5,-21,111,241,294,158,0,0)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile1_31Ok : PLift (verifyBatch chapter1 (checkEntry chapter1) tile1_31 = true) := ⟨by decide +kernel⟩

noncomputable def tile1_32 : List TileEntry := eval% (readTiles [
  (253952,12,-77,-41,0,0,19,5,201,21,-1221,547,0,0),
  (258048,12,-58,-36,0,0,19,25,-667,-559,591,-791,0,0),
  (262144,13,-39,-11,0,0,-8,-38,873,317,-1878,626,0,0)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile1_32Ok : PLift (verifyBatch chapter1 (checkEntry chapter1) tile1_32 = true) := ⟨by decide +kernel⟩

noncomputable def tile1_33 : List TileEntry := eval% (readTiles [
  (270336,13,-47,-49,0,0,-20,-6,-574,-380,1047,1621,0,0),
  (278528,13,-67,-55,0,0,-10,-4,-322,914,2289,239,0,0),
  (286720,13,-77,-59,0,0,-20,16,-187,-1023,1320,-270,0,0)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile1_33Ok : PLift (verifyBatch chapter1 (checkEntry chapter1) tile1_33 = true) := ⟨by decide +kernel⟩

noncomputable def tile1_34 : List TileEntry := eval% (readTiles [
  (294912,13,-97,-43,0,0,5,1,-278,-90,6856,-1350,0,0),
  (303104,13,-92,-42,0,0,4,-10,299,665,-2762,-1082,0,0),
  (311296,13,-88,-52,0,0,-18,24,-387,955,3749,-1535,0,0)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile1_34Ok : PLift (verifyBatch chapter1 (checkEntry chapter1) tile1_34 = true) := ⟨by decide +kernel⟩

noncomputable def tile1_35 : List TileEntry := eval% (readTiles [
  (319488,13,-106,-28,0,0,-29,13,134,-1164,-2385,-341,0,0),
  (327680,13,-135,-15,0,0,19,-3,-558,492,8542,34,0,0),
  (335872,13,-116,-18,0,0,7,9,-134,972,213,529,0,0)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile1_35Ok : PLift (verifyBatch chapter1 (checkEntry chapter1) tile1_35 = true) := ⟨by decide +kernel⟩

noncomputable def tile1_36 : List TileEntry := eval% (readTiles [
  (344064,13,-109,-9,0,0,18,-16,-320,-472,-3235,57,0,0),
  (352256,13,-91,-25,0,0,6,-10,1394,492,-1928,158,0,0),
  (360448,13,-85,-35,0,0,21,-27,-205,167,1770,3652,0,0)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile1_36Ok : PLift (verifyBatch chapter1 (checkEntry chapter1) tile1_36 = true) := ⟨by decide +kernel⟩

noncomputable def tile1_37 : List TileEntry := eval% (readTiles [
  (368640,13,-64,-62,0,0,-14,4,-78,-1144,-1237,-2619,0,0),
  (376832,13,-78,-58,0,0,30,2,-242,286,-1179,-1649,0,0),
  (385024,13,-48,-56,0,0,29,5,201,-1083,-22,704,0,0)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile1_37Ok : PLift (verifyBatch chapter1 (checkEntry chapter1) tile1_37 = true) := ⟨by decide +kernel⟩

noncomputable def tile1_38 : List TileEntry := eval% (readTiles [
  (393216,13,-19,-51,0,0,6,-2,-294,352,358,-830,0,0),
  (401408,13,-13,-53,0,0,-24,30,-110,294,-911,971,0,0),
  (409600,13,-37,-23,0,0,-8,6,494,-592,73,-437,0,0)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile1_38Ok : PLift (verifyBatch chapter1 (checkEntry chapter1) tile1_38 = true) := ⟨by decide +kernel⟩

noncomputable def tile1_39 : List TileEntry := eval% (readTiles [
  (417792,13,-45,-17,0,0,5,15,-154,478,713,667,0,0),
  (425984,13,-40,-2,0,0,29,-11,-231,785,-1322,-206,0,0),
  (434176,13,-11,-13,0,0,-1,1,729,413,478,-400,0,0)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile1_39Ok : PLift (verifyBatch chapter1 (checkEntry chapter1) tile1_39 = true) := ⟨by decide +kernel⟩

noncomputable def tile1_40 : List TileEntry := eval% (readTiles [
  (442368,13,-12,-12,0,0,-18,-14,-36,70,916,-40,0,0),
  (450560,13,-30,-26,0,0,-24,-28,-149,-277,-1059,4127,0,0),
  (458752,13,-54,-54,0,0,2,18,140,-20,-1507,-1075,0,0)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile1_40Ok : PLift (verifyBatch chapter1 (checkEntry chapter1) tile1_40 = true) := ⟨by decide +kernel⟩

noncomputable def tile1_41 : List TileEntry := eval% (readTiles [
  (466944,13,-52,-36,0,0,1,-15,5,565,1237,-1901,0,0),
  (475136,13,-51,-51,0,0,-14,16,-3,-601,-1198,3702,0,0),
  (483328,13,-65,-35,0,0,19,-3,1237,-107,-115,-1189,0,0)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile1_41Ok : PLift (verifyBatch chapter1 (checkEntry chapter1) tile1_41 = true) := ⟨by decide +kernel⟩

noncomputable def tile1_42 : List TileEntry := eval% (readTiles [
  (491520,13,-46,-38,0,0,1,-39,-405,771,992,580,0,0),
  (499712,13,-45,-77,0,0,-7,23,-223,-495,3228,1294,0,0),
  (507904,13,-52,-54,0,0,33,-13,-44,324,-845,557,0,0)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile1_42Ok : PLift (verifyBatch chapter1 (checkEntry chapter1) tile1_42 = true) := ⟨by decide +kernel⟩

noncomputable def tile1_43 : List TileEntry := eval% (readTiles [
  (516096,13,-19,-67,0,0,9,7,-58,-544,-365,-2813,0,0),
  (524288,15,-10,-60,0,0,-21,-39,-578,2286,-362,2682,0,0),
  (557056,15,-31,-99,0,0,-21,29,2606,-300,-602,-2546,0,0)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile1_43Ok : PLift (verifyBatch chapter1 (checkEntry chapter1) tile1_43 = true) := ⟨by decide +kernel⟩

noncomputable def tile1_44 : List TileEntry := eval% (readTiles [
  (589824,15,-52,-70,0,0,-36,-26,-1660,228,4090,3232,0,0),
  (622592,15,-88,-96,0,0,-77,27,-2536,78,-9287,567,0,0),
  (655360,15,-165,-69,0,0,9,-17,-1074,148,12565,-1793,0,0)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile1_44Ok : PLift (verifyBatch chapter1 (checkEntry chapter1) tile1_44 = true) := ⟨by decide +kernel⟩

noncomputable def tile1_45 : List TileEntry := eval% (readTiles [
  (688128,15,-156,-86,0,0,7,5,1800,1302,-11748,-8016,0,0),
  (720896,15,-149,-81,0,0,70,-20,-624,-2852,6037,3705,0,0),
  (753664,15,-79,-101,0,0,-14,4,348,-812,2516,-2138,0,0)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile1_45Ok : PLift (verifyBatch chapter1 (checkEntry chapter1) tile1_45 = true) := ⟨by decide +kernel⟩

noncomputable def tile1_46 : List TileEntry := eval% (readTiles [
  (786432,15,-93,-97,0,0,-73,5,524,2458,-960,9064,0,0),
  (819200,15,-166,-92,0,0,40,-28,152,-1286,2357,4907,0,0),
  (851968,15,-126,-120,0,0,-4,-48,-1345,-79,-3392,572,0,0)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile1_46Ok : PLift (verifyBatch chapter1 (checkEntry chapter1) tile1_46 = true) := ⟨by decide +kernel⟩

noncomputable def tile1_47 : List TileEntry := eval% (readTiles [
  (884736,15,-130,-168,0,0,-25,-29,-447,1635,-1530,-5920,0,0),
  (917504,15,-155,-197,0,0,53,-1,708,-44,1940,6910,0,0),
  (950272,15,-102,-198,0,0,-60,4,-393,-1487,-2280,7958,0,0)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile1_47Ok : PLift (verifyBatch chapter1 (checkEntry chapter1) tile1_47 = true) := ⟨by decide +kernel⟩

noncomputable def tile1_48 : List TileEntry := eval% (readTiles [
  (983040,15,-162,-194,0,0,-27,23,-1389,589,5310,1878,0,0),
  (1015808,15,-189,-171,0,0,71,-15,1124,-468,4310,-3954,0,0),
  (1048576,14,-118,-186,0,0,-25,-9,-671,841,-4841,2665,0,0)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile1_48Ok : PLift (verifyBatch chapter1 (checkEntry chapter1) tile1_48 = true) := ⟨by decide +kernel⟩

noncomputable def tile1_49 : List TileEntry := eval% (readTiles [
  (1064960,14,-143,-195,0,0,30,18,1866,430,3994,-326,0,0),
  (1081344,14,-113,-177,0,0,1,19,-1158,-602,953,189,0,0),
  (1097728,14,-112,-158,0,0,27,13,577,325,-2362,-838,0,0)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile1_49Ok : PLift (verifyBatch chapter1 (checkEntry chapter1) tile1_49 = true) := ⟨by decide +kernel⟩

noncomputable def tile1_50 : List TileEntry := eval% (readTiles [
  (1114112,14,-85,-145,0,0,-25,9,-1871,1033,1107,4577,0,0),
  (1130496,14,-110,-136,0,0,45,-33,1825,-463,279,-145,0,0),
  (1146880,12,-65,-169,0,0,-4,20,-531,-507,-349,-3563,0,0)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile1_50Ok : PLift (verifyBatch chapter1 (checkEntry chapter1) tile1_50 = true) := ⟨by decide +kernel⟩

noncomputable def tile1_51 : List TileEntry := eval% (readTiles [
  (1150976,8,-69,-149,0,0,-14,4,-321,-227,271,7,0,0),
  (1151232,6,-83,-145,0,0,4,2,20,160,-87,149,0,0),
  (1151296,5,-79,-143,0,0,2,0,122,-74,-77,-143,0,0)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile1_51Ok : PLift (verifyBatch chapter1 (checkEntry chapter1) tile1_51 = true) := ⟨by decide +kernel⟩

noncomputable def chapterSegments1 : List (SoundSegment chapter1) := [
  certifiedSegment chapter1 tile1_0 tile1_0Ok.down,
  certifiedSegment chapter1 tile1_1 tile1_1Ok.down,
  certifiedSegment chapter1 tile1_2 tile1_2Ok.down,
  certifiedSegment chapter1 tile1_3 tile1_3Ok.down,
  certifiedSegment chapter1 tile1_4 tile1_4Ok.down,
  certifiedSegment chapter1 tile1_5 tile1_5Ok.down,
  certifiedSegment chapter1 tile1_6 tile1_6Ok.down,
  certifiedSegment chapter1 tile1_7 tile1_7Ok.down,
  certifiedSegment chapter1 tile1_8 tile1_8Ok.down,
  certifiedSegment chapter1 tile1_9 tile1_9Ok.down,
  certifiedSegment chapter1 tile1_10 tile1_10Ok.down,
  certifiedSegment chapter1 tile1_11 tile1_11Ok.down,
  certifiedSegment chapter1 tile1_12 tile1_12Ok.down,
  certifiedSegment chapter1 tile1_13 tile1_13Ok.down,
  certifiedSegment chapter1 tile1_14 tile1_14Ok.down,
  certifiedSegment chapter1 tile1_15 tile1_15Ok.down,
  certifiedSegment chapter1 tile1_16 tile1_16Ok.down,
  certifiedSegment chapter1 tile1_17 tile1_17Ok.down,
  certifiedSegment chapter1 tile1_18 tile1_18Ok.down,
  certifiedSegment chapter1 tile1_19 tile1_19Ok.down,
  certifiedSegment chapter1 tile1_20 tile1_20Ok.down,
  certifiedSegment chapter1 tile1_21 tile1_21Ok.down,
  certifiedSegment chapter1 tile1_22 tile1_22Ok.down,
  certifiedSegment chapter1 tile1_23 tile1_23Ok.down,
  certifiedSegment chapter1 tile1_24 tile1_24Ok.down,
  certifiedSegment chapter1 tile1_25 tile1_25Ok.down,
  certifiedSegment chapter1 tile1_26 tile1_26Ok.down,
  certifiedSegment chapter1 tile1_27 tile1_27Ok.down,
  certifiedSegment chapter1 tile1_28 tile1_28Ok.down,
  certifiedSegment chapter1 tile1_29 tile1_29Ok.down,
  certifiedSegment chapter1 tile1_30 tile1_30Ok.down,
  certifiedSegment chapter1 tile1_31 tile1_31Ok.down,
  certifiedSegment chapter1 tile1_32 tile1_32Ok.down,
  certifiedSegment chapter1 tile1_33 tile1_33Ok.down,
  certifiedSegment chapter1 tile1_34 tile1_34Ok.down,
  certifiedSegment chapter1 tile1_35 tile1_35Ok.down,
  certifiedSegment chapter1 tile1_36 tile1_36Ok.down,
  certifiedSegment chapter1 tile1_37 tile1_37Ok.down,
  certifiedSegment chapter1 tile1_38 tile1_38Ok.down,
  certifiedSegment chapter1 tile1_39 tile1_39Ok.down,
  certifiedSegment chapter1 tile1_40 tile1_40Ok.down,
  certifiedSegment chapter1 tile1_41 tile1_41Ok.down,
  certifiedSegment chapter1 tile1_42 tile1_42Ok.down,
  certifiedSegment chapter1 tile1_43 tile1_43Ok.down,
  certifiedSegment chapter1 tile1_44 tile1_44Ok.down,
  certifiedSegment chapter1 tile1_45 tile1_45Ok.down,
  certifiedSegment chapter1 tile1_46 tile1_46Ok.down,
  certifiedSegment chapter1 tile1_47 tile1_47Ok.down,
  certifiedSegment chapter1 tile1_48 tile1_48Ok.down,
  certifiedSegment chapter1 tile1_49 tile1_49Ok.down,
  certifiedSegment chapter1 tile1_50 tile1_50Ok.down,
  certifiedSegment chapter1 tile1_51 tile1_51Ok.down
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chapterSegments1Ok : PLift (chapterFits chapterSegments1=true) := ⟨by decide +kernel⟩

def chapterBlock1 : Block := ⟨8719,1142609,(0,0),(0,0),(-77,-143),(-2981,6195),(53344,39642),(0,0)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chapterSegments1Data : PLift (chapterBlock chapterSegments1=chapterBlock1) := ⟨by decide +kernel⟩

theorem chapterSound1 : BlockSound chapter1 chapterBlock1 :=
  chapterSegments1Data.down ▸ chapterSound chapterSegments1 chapterSegments1Ok.down

noncomputable def tile2_0 : List TileEntry := eval% (readTiles [
  (1151328,14,-77,-143,0,0,-8,14,997,393,2159,55,-638,-82),
  (1167712,14,-85,-129,-8,14,0,2,-1025,-757,-1224,4354,406,-564),
  (1184096,14,-85,-127,-8,16,28,0,-488,286,365,-417,12,-748)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile2_0Ok : PLift (verifyBatch chapter2 (checkEntry chapter2) tile2_0 = true) := ⟨by decide +kernel⟩

noncomputable def tile2_1 : List TileEntry := eval% (readTiles [
  (1200480,14,-57,-127,20,16,-44,-22,842,-2488,921,1265,0,82),
  (1216864,14,-101,-149,-24,-6,38,-20,2027,2097,-1406,2180,604,-384),
  (1233248,14,-63,-169,14,-26,-60,-14,-1848,1034,1384,3440,-161,-1045)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile2_1Ok : PLift (verifyBatch chapter2 (checkEntry chapter2) tile2_1 = true) := ⟨by decide +kernel⟩

noncomputable def tile2_2 : List TileEntry := eval% (readTiles [
  (1249632,14,-123,-183,-46,-40,-46,-6,630,-1586,695,-5497,166,602),
  (1266016,14,-169,-189,-92,-46,44,-14,-101,585,1714,-398,-2992,892),
  (1282400,14,-125,-203,-48,-60,11,11,-508,-640,1023,-789,278,-1004)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile2_2Ok : PLift (verifyBatch chapter2 (checkEntry chapter2) tile2_2 = true) := ⟨by decide +kernel⟩

noncomputable def tile2_3 : List TileEntry := eval% (readTiles [
  (1298784,14,-114,-192,-37,-49,14,16,-776,-1104,3489,-895,-521,897),
  (1315168,14,-100,-176,-23,-33,-6,-16,-1227,709,-493,6627,-330,-1582),
  (1331552,14,-106,-192,-29,-49,19,11,1141,677,-2855,1969,713,-519)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile2_3Ok : PLift (verifyBatch chapter2 (checkEntry chapter2) tile2_3 = true) := ⟨by decide +kernel⟩

noncomputable def tile2_4 : List TileEntry := eval% (readTiles [
  (1347936,14,-87,-181,-10,-38,20,-30,-205,223,1761,5365,263,-1771),
  (1364320,14,-67,-211,10,-68,-68,50,1064,-2064,-4239,-3065,1285,-1463),
  (1380704,14,-135,-161,-58,-18,16,50,-1214,-968,922,-1454,-861,503)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile2_4Ok : PLift (verifyBatch chapter2 (checkEntry chapter2) tile2_4 = true) := ⟨by decide +kernel⟩

noncomputable def tile2_5 : List TileEntry := eval% (readTiles [
  (1397088,14,-119,-111,-42,32,-28,-10,-295,-1141,-2040,-796,748,-878),
  (1413472,14,-147,-121,-70,22,12,-38,-1058,1126,1725,897,-1407,-295),
  (1429856,14,-135,-159,-58,-16,19,11,-538,-676,2950,-4102,-1036,10)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile2_5Ok : PLift (verifyBatch chapter2 (checkEntry chapter2) tile2_5 = true) := ⟨by decide +kernel⟩

noncomputable def tile2_6 : List TileEntry := eval% (readTiles [
  (1446240,14,-116,-148,-39,-5,-1,-7,834,-332,-1737,-3695,1211,295),
  (1462624,14,-117,-155,-40,-12,12,18,53,-261,1230,3240,-233,-105),
  (1479008,14,-105,-137,-28,6,17,17,144,-1574,-2025,1189,431,63)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile2_6Ok : PLift (verifyBatch chapter2 (checkEntry chapter2) tile2_6 = true) := ⟨by decide +kernel⟩

noncomputable def tile2_7 : List TileEntry := eval% (readTiles [
  (1495392,14,-88,-120,-11,23,-35,-17,-208,252,-151,-187,314,-176),
  (1511776,14,-123,-137,-46,6,-1,19,700,212,-1143,-2881,424,-812),
  (1528160,14,-124,-118,-47,25,-13,9,1861,143,-571,-669,-11,-721)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile2_7Ok : PLift (verifyBatch chapter2 (checkEntry chapter2) tile2_7 = true) := ⟨by decide +kernel⟩

noncomputable def tile2_8 : List TileEntry := eval% (readTiles [
  (1544544,14,-137,-109,-60,34,15,-25,1265,679,-1862,-1384,-155,219),
  (1560928,14,-122,-134,-45,9,11,67,-649,1813,5637,-4825,-1425,-1903),
  (1577312,14,-111,-67,-34,76,6,-12,350,-2718,32,-492,-1470,-296)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile2_8Ok : PLift (verifyBatch chapter2 (checkEntry chapter2) tile2_8 = true) := ⟨by decide +kernel⟩

noncomputable def tile2_9 : List TileEntry := eval% (readTiles [
  (1593696,14,-105,-79,-28,64,-20,2,479,55,-784,1070,543,1753),
  (1610080,14,-125,-77,-48,66,-17,9,-291,1089,-392,2012,402,-106),
  (1626464,14,-142,-68,-65,75,64,14,32,602,-508,-1124,751,-749)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile2_9Ok : PLift (verifyBatch chapter2 (checkEntry chapter2) tile2_9 = true) := ⟨by decide +kernel⟩

noncomputable def tile2_10 : List TileEntry := eval% (readTiles [
  (1642848,14,-78,-54,-1,89,-24,56,-983,563,28,528,569,1743),
  (1659232,14,-102,2,-25,145,-4,42,-467,-929,710,-952,245,2563),
  (1675616,14,-106,44,-29,187,10,4,957,1113,-1830,396,316,-2528)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile2_10Ok : PLift (verifyBatch chapter2 (checkEntry chapter2) tile2_10 = true) := ⟨by decide +kernel⟩

noncomputable def tile2_11 : List TileEntry := eval% (readTiles [
  (1692000,14,-96,48,-19,191,15,-43,-112,-1074,-325,845,-369,-1075),
  (1708384,14,-81,5,-4,148,-39,-7,-621,383,1323,-377,-521,-1523),
  (1724768,14,-120,-2,-43,141,10,-36,2183,-1035,-3993,-151,909,1127)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile2_11Ok : PLift (verifyBatch chapter2 (checkEntry chapter2) tile2_11 = true) := ⟨by decide +kernel⟩

noncomputable def tile2_12 : List TileEntry := eval% (readTiles [
  (1741152,14,-110,-38,-33,105,15,27,193,809,773,645,-105,1961),
  (1757536,14,-95,-11,-18,132,-8,38,-801,301,1683,131,470,-394),
  (1773920,14,-103,27,-26,170,-23,-7,-412,-2442,114,176,-257,123)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile2_12Ok : PLift (verifyBatch chapter2 (checkEntry chapter2) tile2_12 = true) := ⟨by decide +kernel⟩

noncomputable def tile2_13 : List TileEntry := eval% (readTiles [
  (1790304,14,-126,20,-49,163,-18,4,-590,1858,1816,-428,-2042,-1240),
  (1806688,14,-144,24,-67,167,50,8,-176,408,-467,221,-306,-1634),
  (1823072,14,-94,32,-17,175,34,-2,383,-513,1097,-785,110,248)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile2_13Ok : PLift (verifyBatch chapter2 (checkEntry chapter2) tile2_13 = true) := ⟨by decide +kernel⟩

noncomputable def tile2_14 : List TileEntry := eval% (readTiles [
  (1839456,14,-60,30,17,173,0,-2,983,621,778,330,94,2716),
  (1855840,14,-60,28,17,171,-16,-2,-221,781,911,937,171,-5615),
  (1872224,14,-76,26,1,169,2,-48,-26,-226,82,-458,414,-36)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile2_14Ok : PLift (verifyBatch chapter2 (checkEntry chapter2) tile2_14 = true) := ⟨by decide +kernel⟩

noncomputable def tile2_15 : List TileEntry := eval% (readTiles [
  (1888608,14,-74,-22,3,121,-33,-3,84,-1970,1913,17,501,1703),
  (1904992,14,-107,-25,-30,118,-19,-41,924,20,-5164,-792,1706,980),
  (1921376,14,-126,-66,-49,77,20,-28,-156,-200,-3515,1621,1598,800)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile2_15Ok : PLift (verifyBatch chapter2 (checkEntry chapter2) tile2_15 = true) := ⟨by decide +kernel⟩

noncomputable def tile2_16 : List TileEntry := eval% (readTiles [
  (1937760,14,-106,-94,-29,49,8,18,909,461,2128,-38,-744,626),
  (1954144,14,-98,-76,-21,67,-7,-1,-1103,907,454,-1352,-411,-2405),
  (1970528,14,-105,-77,-28,66,-17,7,472,1470,-427,-201,644,840)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile2_16Ok : PLift (verifyBatch chapter2 (checkEntry chapter2) tile2_16 = true) := ⟨by decide +kernel⟩

noncomputable def tile2_17 : List TileEntry := eval% (readTiles [
  (1986912,14,-122,-70,-45,73,2,-30,-401,-3595,2045,-1477,-772,-1252),
  (2003296,14,-120,-100,-43,43,17,-5,-116,388,-698,-2,41,631),
  (2019680,14,-103,-105,-26,38,-22,-14,-198,-918,-4402,-1964,984,-306)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile2_17Ok : PLift (verifyBatch chapter2 (checkEntry chapter2) tile2_17 = true) := ⟨by decide +kernel⟩

noncomputable def tile2_18 : List TileEntry := eval% (readTiles [
  (2036064,14,-125,-119,-48,24,5,-23,168,750,66,4606,1221,-149),
  (2052448,14,-120,-142,-43,1,-27,21,888,-378,799,-1183,31,-213),
  (2068832,14,-147,-121,-70,22,-8,6,-743,823,451,2295,130,934)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile2_18Ok : PLift (verifyBatch chapter2 (checkEntry chapter2) tile2_18 = true) := ⟨by decide +kernel⟩

noncomputable def tile2_19 : List TileEntry := eval% (readTiles [
  (2085216,13,-155,-115,-78,28,42,-32,1349,-1447,-1471,-1831,473,-39),
  (2093408,11,-113,-147,-36,-4,-14,18,-405,-59,-566,910,49,23),
  (2095456,10,-127,-129,-50,14,-8,0,-547,223,-498,250,192,12)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile2_19Ok : PLift (verifyBatch chapter2 (checkEntry chapter2) tile2_19 = true) := ⟨by decide +kernel⟩

noncomputable def tile2_20 : List TileEntry := eval% (readTiles [
  (2096480,9,-135,-129,-58,14,3,3,-587,447,-418,374,326,74),
  (2096992,7,-132,-126,-55,17,3,-3,-44,-66,131,127,-56,-52),
  (2097120,5,-129,-129,-52,14,1,-5,75,127,128,-130,0,0)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile2_20Ok : PLift (verifyBatch chapter2 (checkEntry chapter2) tile2_20 = true) := ⟨by decide +kernel⟩

noncomputable def tile2_21 : List TileEntry := eval% (readTiles [
  (2097152,15,-128,-134,-51,9,-41,-23,1573,-369,707,2507,-1858,-434),
  (2129920,15,-169,-157,-92,-14,35,23,-453,1219,-238,-1364,1640,-290),
  (2162688,15,-134,-134,-57,9,33,-17,423,-529,1566,-130,-857,495)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile2_21Ok : PLift (verifyBatch chapter2 (checkEntry chapter2) tile2_21 = true) := ⟨by decide +kernel⟩

noncomputable def tile2_22 : List TileEntry := eval% (readTiles [
  (2195456,15,-101,-151,-24,-8,3,-39,-220,-966,-1344,-202,153,-325),
  (2228224,15,-98,-190,-21,-47,-7,9,-2348,66,-187,227,766,102),
  (2260992,15,-105,-181,-28,-38,-76,34,1980,1216,2790,5324,-1744,-434)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile2_22Ok : PLift (verifyBatch chapter2 (checkEntry chapter2) tile2_22 = true) := ⟨by decide +kernel⟩

noncomputable def tile2_23 : List TileEntry := eval% (readTiles [
  (2293760,15,-181,-147,-104,-4,-6,52,-925,1087,-1297,-731,144,-852),
  (2326528,15,-187,-95,-110,48,9,-33,1358,38,-3317,-1675,-324,364),
  (2359296,15,-178,-128,-101,15,36,-22,655,-1767,-2442,1480,3354,412)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile2_23Ok : PLift (verifyBatch chapter2 (checkEntry chapter2) tile2_23 = true) := ⟨by decide +kernel⟩

noncomputable def tile2_24 : List TileEntry := eval% (readTiles [
  (2392064,15,-142,-150,-65,-7,14,38,940,-536,958,1240,683,-83),
  (2424832,15,-128,-112,-51,31,-73,19,-1218,-5200,-14,-958,395,-431),
  (2457600,15,-201,-93,-124,50,31,1,-2849,949,-5265,431,1144,644)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile2_24Ok : PLift (verifyBatch chapter2 (checkEntry chapter2) tile2_24 = true) := ⟨by decide +kernel⟩

noncomputable def tile2_25 : List TileEntry := eval% (readTiles [
  (2490368,15,-170,-92,-93,51,30,-12,2645,363,1252,-966,-466,-824),
  (2523136,15,-140,-104,-63,39,15,-71,-626,636,-211,-1049,-513,-545),
  (2555904,15,-125,-175,-48,-32,-82,-70,-2865,-2085,6710,-364,-2918,1662)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile2_25Ok : PLift (verifyBatch chapter2 (checkEntry chapter2) tile2_25 = true) := ⟨by decide +kernel⟩

noncomputable def tile2_26 : List TileEntry := eval% (readTiles [
  (2588672,15,-207,-245,-130,-102,-11,71,2804,1834,-246,1662,-1675,-379),
  (2621440,15,-218,-174,-141,-31,35,9,781,-995,827,511,1233,-531),
  (2654208,15,-183,-165,-106,-22,25,29,-598,1236,1777,-3651,-1176,280)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile2_26Ok : PLift (verifyBatch chapter2 (checkEntry chapter2) tile2_26 = true) := ⟨by decide +kernel⟩

noncomputable def tile2_27 : List TileEntry := eval% (readTiles [
  (2686976,15,-158,-136,-81,7,0,-12,-324,-836,-3430,-2666,-532,124),
  (2719744,15,-158,-148,-81,-5,26,18,-602,662,2229,1821,150,92),
  (2752512,15,-132,-130,-55,13,-36,50,-875,3099,-865,2159,262,570)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile2_27Ok : PLift (verifyBatch chapter2 (checkEntry chapter2) tile2_27 = true) := ⟨by decide +kernel⟩

noncomputable def tile2_28 : List TileEntry := eval% (readTiles [
  (2785280,15,-168,-80,-91,63,0,-14,1894,-4992,2249,-1703,-881,-683),
  (2818048,15,-168,-94,-91,49,-55,3,-3076,-862,-4074,-148,2597,163),
  (2850816,15,-223,-91,-146,52,-6,6,-2522,790,-2153,179,-989,347)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile2_28Ok : PLift (verifyBatch chapter2 (checkEntry chapter2) tile2_28 = true) := ⟨by decide +kernel⟩

noncomputable def tile2_29 : List TileEntry := eval% (readTiles [
  (2883584,15,-229,-85,-152,58,40,-6,3145,1023,1202,-226,620,-934),
  (2916352,15,-189,-91,-112,52,3,79,1022,1782,2192,-124,818,-16),
  (2949120,15,-186,-12,-109,131,41,-63,1643,-691,-3902,-996,2295,-723)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile2_29Ok : PLift (verifyBatch chapter2 (checkEntry chapter2) tile2_29 = true) := ⟨by decide +kernel⟩

noncomputable def tile2_30 : List TileEntry := eval% (readTiles [
  (2981888,15,-145,-75,-68,68,-53,-33,-3664,-3256,1674,-284,-1372,-886),
  (3014656,15,-198,-108,-121,35,-2,-40,-645,-405,-2565,1077,1636,-14),
  (3047424,15,-200,-148,-123,-5,22,18,1524,1258,3776,-776,-328,-182)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile2_30Ok : PLift (verifyBatch chapter2 (checkEntry chapter2) tile2_30 = true) := ⟨by decide +kernel⟩

noncomputable def tile2_31 : List TileEntry := eval% (readTiles [
  (3080192,15,-178,-130,-101,13,-39,-31,-1106,-2394,913,-13,-2801,371),
  (3112960,15,-217,-161,-140,-18,20,52,598,1916,257,1509,-477,721),
  (3145728,15,-197,-109,-120,34,13,73,-515,1423,1819,425,-1202,-658)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile2_31Ok : PLift (verifyBatch chapter2 (checkEntry chapter2) tile2_31 = true) := ⟨by decide +kernel⟩

noncomputable def tile2_32 : List TileEntry := eval% (readTiles [
  (3178496,15,-184,-36,-107,107,-40,-18,-556,-1606,448,-858,1049,-753),
  (3211264,15,-224,-54,-147,89,50,4,3668,338,981,1399,2113,1913),
  (3244032,15,-174,-50,-97,93,-57,29,-3005,3447,-5353,315,1514,936)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile2_32Ok : PLift (verifyBatch chapter2 (checkEntry chapter2) tile2_32 = true) := ⟨by decide +kernel⟩

noncomputable def tile2_33 : List TileEntry := eval% (readTiles [
  (3276800,15,-231,-21,-154,122,-18,-66,-1657,-2805,-525,-483,4102,1100),
  (3309568,15,-249,-87,-172,56,15,5,934,-3394,3247,-1563,-6817,-1031),
  (3342336,15,-234,-82,-157,61,-56,4,-1806,2012,-62,3230,2555,301)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile2_33Ok : PLift (verifyBatch chapter2 (checkEntry chapter2) tile2_33 = true) := ⟨by decide +kernel⟩

noncomputable def tile2_34 : List TileEntry := eval% (readTiles [
  (3375104,15,-290,-78,-213,65,58,-38,1828,-1474,-233,2987,-1668,560),
  (3407872,15,-232,-116,-155,27,-24,-24,16,334,-132,-3520,-796,-430),
  (3440640,15,-256,-140,-179,3,-44,-24,-1507,-955,4728,2312,-2913,-595)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile2_34Ok : PLift (verifyBatch chapter2 (checkEntry chapter2) tile2_34 = true) := ⟨by decide +kernel⟩

noncomputable def tile2_35 : List TileEntry := eval% (readTiles [
  (3473408,15,-300,-164,-223,-21,68,-6,150,468,2768,-1458,-4798,104),
  (3506176,15,-232,-170,-155,-27,-84,-42,-527,-2209,-2313,2763,-258,-528),
  (3538944,15,-316,-212,-239,-69,40,30,493,-1413,328,-2726,1197,-817)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile2_35Ok : PLift (verifyBatch chapter2 (checkEntry chapter2) tile2_35 = true) := ⟨by decide +kernel⟩

noncomputable def tile2_36 : List TileEntry := eval% (readTiles [
  (3571712,15,-276,-182,-199,-39,-68,48,-1852,2538,-309,-403,-668,296),
  (3604480,15,-344,-134,-267,9,34,-26,-453,93,7226,322,-1078,236),
  (3637248,15,-310,-160,-233,-17,-48,28,399,-787,206,-2030,-6032,22)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile2_36Ok : PLift (verifyBatch chapter2 (checkEntry chapter2) tile2_36 = true) := ⟨by decide +kernel⟩

noncomputable def tile2_37 : List TileEntry := eval% (readTiles [
  (3670016,15,-358,-132,-281,11,15,49,-171,5031,-4747,-351,6960,-370),
  (3702784,15,-343,-83,-266,60,-39,-51,1372,-1996,410,348,-390,248),
  (3735552,15,-382,-134,-305,9,-44,28,-520,-744,7752,-58,-3506,192)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile2_37Ok : PLift (verifyBatch chapter2 (checkEntry chapter2) tile2_37 = true) := ⟨by decide +kernel⟩

noncomputable def tile2_38 : List TileEntry := eval% (readTiles [
  (3768320,15,-426,-106,-349,37,6,-70,86,-1678,4222,736,-8501,-91),
  (3801088,15,-420,-176,-343,-33,15,19,-111,121,-118,-1988,-1218,358),
  (3833856,15,-405,-157,-328,-14,48,-6,723,-589,-10865,-2373,5720,-236)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile2_38Ok : PLift (verifyBatch chapter2 (checkEntry chapter2) tile2_38 = true) := ⟨by decide +kernel⟩

noncomputable def tile2_39 : List TileEntry := eval% (readTiles [
  (3866624,15,-357,-163,-280,-20,4,0,-521,-799,7753,4481,-8221,-207),
  (3899392,15,-353,-163,-276,-20,18,-40,-449,-1829,-1626,-2708,4528,24),
  (3932160,15,-335,-203,-258,-60,-29,-23,-807,1497,1601,-397,-5679,-79)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile2_39Ok : PLift (verifyBatch chapter2 (checkEntry chapter2) tile2_39 = true) := ⟨by decide +kernel⟩

noncomputable def tile2_40 : List TileEntry := eval% (readTiles [
  (3964928,15,-364,-226,-287,-83,30,34,976,1294,-1356,-1332,5426,-6),
  (3997696,15,-334,-192,-257,-49,-32,-30,2252,-1058,2977,3665,-4517,325),
  (4030464,15,-366,-222,-289,-79,-23,25,-688,318,4144,-796,-225,-285)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile2_40Ok : PLift (verifyBatch chapter2 (checkEntry chapter2) tile2_40 = true) := ⟨by decide +kernel⟩

noncomputable def tile2_41 : List TileEntry := eval% (readTiles [
  (4063232,15,-389,-197,-312,-54,24,-2,-157,-135,-726,52,362,582),
  (4096000,15,-365,-199,-288,-56,-9,-7,-839,1255,-4349,-937,1136,-1410),
  (4128768,15,-374,-206,-297,-63,44,-10,1198,-1078,-4797,3181,4902,-6)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile2_41Ok : PLift (verifyBatch chapter2 (checkEntry chapter2) tile2_41 = true) := ⟨by decide +kernel⟩

noncomputable def tile2_42 : List TileEntry := eval% (readTiles [
  (4161536,15,-330,-216,-253,-73,-48,10,-774,226,-708,-674,1304,-830)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile2_42Ok : PLift (verifyBatch chapter2 (checkEntry chapter2) tile2_42 = true) := ⟨by decide +kernel⟩

noncomputable def chapterSegments2 : List (SoundSegment chapter2) := [
  certifiedSegment chapter2 tile2_0 tile2_0Ok.down,
  certifiedSegment chapter2 tile2_1 tile2_1Ok.down,
  certifiedSegment chapter2 tile2_2 tile2_2Ok.down,
  certifiedSegment chapter2 tile2_3 tile2_3Ok.down,
  certifiedSegment chapter2 tile2_4 tile2_4Ok.down,
  certifiedSegment chapter2 tile2_5 tile2_5Ok.down,
  certifiedSegment chapter2 tile2_6 tile2_6Ok.down,
  certifiedSegment chapter2 tile2_7 tile2_7Ok.down,
  certifiedSegment chapter2 tile2_8 tile2_8Ok.down,
  certifiedSegment chapter2 tile2_9 tile2_9Ok.down,
  certifiedSegment chapter2 tile2_10 tile2_10Ok.down,
  certifiedSegment chapter2 tile2_11 tile2_11Ok.down,
  certifiedSegment chapter2 tile2_12 tile2_12Ok.down,
  certifiedSegment chapter2 tile2_13 tile2_13Ok.down,
  certifiedSegment chapter2 tile2_14 tile2_14Ok.down,
  certifiedSegment chapter2 tile2_15 tile2_15Ok.down,
  certifiedSegment chapter2 tile2_16 tile2_16Ok.down,
  certifiedSegment chapter2 tile2_17 tile2_17Ok.down,
  certifiedSegment chapter2 tile2_18 tile2_18Ok.down,
  certifiedSegment chapter2 tile2_19 tile2_19Ok.down,
  certifiedSegment chapter2 tile2_20 tile2_20Ok.down,
  certifiedSegment chapter2 tile2_21 tile2_21Ok.down,
  certifiedSegment chapter2 tile2_22 tile2_22Ok.down,
  certifiedSegment chapter2 tile2_23 tile2_23Ok.down,
  certifiedSegment chapter2 tile2_24 tile2_24Ok.down,
  certifiedSegment chapter2 tile2_25 tile2_25Ok.down,
  certifiedSegment chapter2 tile2_26 tile2_26Ok.down,
  certifiedSegment chapter2 tile2_27 tile2_27Ok.down,
  certifiedSegment chapter2 tile2_28 tile2_28Ok.down,
  certifiedSegment chapter2 tile2_29 tile2_29Ok.down,
  certifiedSegment chapter2 tile2_30 tile2_30Ok.down,
  certifiedSegment chapter2 tile2_31 tile2_31Ok.down,
  certifiedSegment chapter2 tile2_32 tile2_32Ok.down,
  certifiedSegment chapter2 tile2_33 tile2_33Ok.down,
  certifiedSegment chapter2 tile2_34 tile2_34Ok.down,
  certifiedSegment chapter2 tile2_35 tile2_35Ok.down,
  certifiedSegment chapter2 tile2_36 tile2_36Ok.down,
  certifiedSegment chapter2 tile2_37 tile2_37Ok.down,
  certifiedSegment chapter2 tile2_38 tile2_38Ok.down,
  certifiedSegment chapter2 tile2_39 tile2_39Ok.down,
  certifiedSegment chapter2 tile2_40 tile2_40Ok.down,
  certifiedSegment chapter2 tile2_41 tile2_41Ok.down,
  certifiedSegment chapter2 tile2_42 tile2_42Ok.down
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chapterSegments2Ok : PLift (chapterFits chapterSegments2=true) := ⟨by decide +kernel⟩

def chapterBlock2 : Block := ⟨1151328,3042976,(-77,-143),(0,0),(-301,-63),(-1904,-17596),(10153,6943),(-13718,-14598)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chapterSegments2Data : PLift (chapterBlock chapterSegments2=chapterBlock2) := ⟨by decide +kernel⟩

theorem chapterSound2 : BlockSound chapter2 chapterBlock2 :=
  chapterSegments2Data.down ▸ chapterSound chapterSegments2 chapterSegments2Ok.down

noncomputable def tile3_0 : List TileEntry := eval% (readTiles [
  (4194304,17,0,0,-301,-63,122,4,-2439,-2643,0,0,3516,-962),
  (4325376,17,0,0,-179,-59,39,-203,-1837,8461,0,0,-103,5767),
  (4456448,17,0,0,-140,-262,72,-40,-1429,-461,0,0,1190,-8408)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile3_0Ok : PLift (verifyBatch chapter3 (checkEntry chapter3) tile3_0 = true) := ⟨by decide +kernel⟩

noncomputable def tile3_1 : List TileEntry := eval% (readTiles [
  (4587520,17,0,0,-68,-302,48,0,-1132,544,0,0,562,-1234),
  (4718592,17,0,0,-20,-302,-41,101,2575,-1177,0,0,612,-1474),
  (4849664,17,0,0,-61,-201,-23,7,2091,-2781,0,0,730,7776)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile3_1Ok : PLift (verifyBatch chapter3 (checkEntry chapter3) tile3_1 = true) := ⟨by decide +kernel⟩

noncomputable def tile3_2 : List TileEntry := eval% (readTiles [
  (4980736,17,0,0,-84,-194,-20,40,-1721,2929,0,0,-1379,-1901),
  (5111808,17,0,0,-104,-154,8,-24,432,196,0,0,-931,843),
  (5242880,17,0,0,-96,-178,30,2,744,758,0,0,1211,5285)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile3_2Ok : PLift (verifyBatch chapter3 (checkEntry chapter3) tile3_2 = true) := ⟨by decide +kernel⟩

noncomputable def tile3_3 : List TileEntry := eval% (readTiles [
  (5373952,17,0,0,-66,-176,102,-78,-723,1815,0,0,-2148,-6164),
  (5505024,17,0,0,36,-254,-1,15,-1187,1641,0,0,2507,847),
  (5636096,17,0,0,35,-239,84,-64,-1420,-1034,0,0,-3541,-14601)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile3_3Ok : PLift (verifyBatch chapter3 (checkEntry chapter3) tile3_3 = true) := ⟨by decide +kernel⟩

noncomputable def tile3_4 : List TileEntry := eval% (readTiles [
  (5767168,17,0,0,119,-303,-102,14,2007,-539,0,0,2440,9228),
  (5898240,17,0,0,17,-289,-35,155,-2,-2494,0,0,-308,-4764),
  (6029312,17,0,0,-18,-134,-4,-52,377,2001,0,0,467,-907)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile3_4Ok : PLift (verifyBatch chapter3 (checkEntry chapter3) tile3_4 = true) := ⟨by decide +kernel⟩

noncomputable def tile3_5 : List TileEntry := eval% (readTiles [
  (6160384,17,0,0,-22,-186,-123,37,1513,-439,0,0,2909,-459),
  (6291456,17,0,0,-145,-149,20,-122,901,1417,0,0,-4572,-2418),
  (6422528,17,0,0,-125,-271,-111,39,-61,265,0,0,1980,-5144)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile3_5Ok : PLift (verifyBatch chapter3 (checkEntry chapter3) tile3_5 = true) := ⟨by decide +kernel⟩

noncomputable def tile3_6 : List TileEntry := eval% (readTiles [
  (6553600,17,0,0,-236,-232,75,7,-686,-566,0,0,1890,196),
  (6684672,17,0,0,-161,-225,-63,45,1950,-608,0,0,-2089,1197),
  (6815744,17,0,0,-224,-180,82,-32,138,866,0,0,-585,753)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile3_6Ok : PLift (verifyBatch chapter3 (checkEntry chapter3) tile3_6 = true) := ⟨by decide +kernel⟩

noncomputable def tile3_7 : List TileEntry := eval% (readTiles [
  (6946816,17,0,0,-142,-212,-34,62,-199,-517,0,0,-3818,-3690),
  (7077888,17,0,0,-176,-150,-6,-82,-1156,208,0,0,4343,4517),
  (7208960,17,0,0,-182,-232,109,47,-860,-868,0,0,1483,13)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile3_7Ok : PLift (verifyBatch chapter3 (checkEntry chapter3) tile3_7 = true) := ⟨by decide +kernel⟩

noncomputable def tile3_8 : List TileEntry := eval% (readTiles [
  (7340032,17,0,0,-73,-185,53,-119,542,570,0,0,953,4585),
  (7471104,17,0,0,-20,-304,-79,131,-349,-831,0,0,4724,1700),
  (7602176,17,0,0,-99,-173,-49,103,1448,-74,0,0,-100,-1212)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile3_8Ok : PLift (verifyBatch chapter3 (checkEntry chapter3) tile3_8 = true) := ⟨by decide +kernel⟩

noncomputable def tile3_9 : List TileEntry := eval% (readTiles [
  (7733248,17,0,0,-148,-70,-61,5,1072,868,0,0,-1872,-1154),
  (7864320,17,0,0,-209,-65,-32,-112,1125,-515,0,0,-208,-1438),
  (7995392,17,0,0,-241,-177,41,49,328,-234,0,0,-2151,401)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile3_9Ok : PLift (verifyBatch chapter3 (checkEntry chapter3) tile3_9 = true) := ⟨by decide +kernel⟩

noncomputable def tile3_10 : List TileEntry := eval% (readTiles [
  (8126464,17,0,0,-200,-128,-33,99,-3390,-540,0,0,3595,1571),
  (8257536,17,0,0,-233,-29,-22,-60,860,-724,0,0,-4116,-308),
  (8388608,17,0,0,-255,-89,32,-38,65,-1793,0,0,1093,1269)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile3_10Ok : PLift (verifyBatch chapter3 (checkEntry chapter3) tile3_10 = true) := ⟨by decide +kernel⟩

noncomputable def tile3_11 : List TileEntry := eval% (readTiles [
  (8519680,17,0,0,-223,-127,-17,-7,242,1312,0,0,3352,-1034),
  (8650752,17,0,0,-240,-134,-89,-3,279,-687,0,0,-2609,-695),
  (8781824,17,0,0,-329,-137,54,54,-1,-975,0,0,-1972,928)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile3_11Ok : PLift (verifyBatch chapter3 (checkEntry chapter3) tile3_11 = true) := ⟨by decide +kernel⟩

noncomputable def tile3_12 : List TileEntry := eval% (readTiles [
  (8912896,17,0,0,-275,-83,23,35,-1329,-145,0,0,407,919),
  (9043968,17,0,0,-252,-48,-121,33,2915,-767,0,0,-1296,556),
  (9175040,17,0,0,-373,-15,15,-41,267,-651,0,0,-355,-367)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile3_12Ok : PLift (verifyBatch chapter3 (checkEntry chapter3) tile3_12 = true) := ⟨by decide +kernel⟩

noncomputable def tile3_13 : List TileEntry := eval% (readTiles [
  (9306112,17,0,0,-358,-56,43,67,-1654,-100,0,0,-4270,314),
  (9437184,17,0,0,-315,11,20,-42,-918,354,0,0,-5051,-315),
  (9568256,17,0,0,-295,-31,29,29,155,-867,0,0,3159,-357)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile3_13Ok : PLift (verifyBatch chapter3 (checkEntry chapter3) tile3_13 = true) := ⟨by decide +kernel⟩

noncomputable def tile3_14 : List TileEntry := eval% (readTiles [
  (9699328,17,0,0,-266,-2,107,57,-483,-1361,0,0,3003,367),
  (9830400,17,0,0,-159,55,-18,-36,-1770,-1068,0,0,-593,-129),
  (9961472,17,0,0,-177,19,-64,20,2416,762,0,0,2334,-488)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile3_14Ok : PLift (verifyBatch chapter3 (checkEntry chapter3) tile3_14 = true) := ⟨by decide +kernel⟩

noncomputable def tile3_15 : List TileEntry := eval% (readTiles [
  (10092544,17,0,0,-241,39,5,-71,-2165,-1269,0,0,-1777,-799),
  (10223616,17,0,0,-236,-32,-60,-42,2785,1143,0,0,1287,-449),
  (10354688,17,0,0,-296,-74,-16,-22,-1555,1595,0,0,-510,370)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile3_15Ok : PLift (verifyBatch chapter3 (checkEntry chapter3) tile3_15 = true) := ⟨by decide +kernel⟩

noncomputable def tile3_16 : List TileEntry := eval% (readTiles [
  (10485760,17,0,0,-312,-96,58,-52,507,1601,0,0,-3201,-915),
  (10616832,17,0,0,-254,-148,-56,-18,1086,-46,0,0,1451,-2433),
  (10747904,17,0,0,-310,-166,-121,61,710,-220,0,0,480,624)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile3_16Ok : PLift (verifyBatch chapter3 (checkEntry chapter3) tile3_16 = true) := ⟨by decide +kernel⟩

noncomputable def tile3_17 : List TileEntry := eval% (readTiles [
  (10878976,17,0,0,-431,-105,-16,14,1453,-781,0,0,-1509,1761),
  (11010048,17,0,0,-447,-91,118,-48,-1712,-418,0,0,-3330,436),
  (11141120,17,0,0,-329,-139,-7,-9,1639,349,0,0,1502,-414)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile3_17Ok : PLift (verifyBatch chapter3 (checkEntry chapter3) tile3_17 = true) := ⟨by decide +kernel⟩

noncomputable def tile3_18 : List TileEntry := eval% (readTiles [
  (11272192,17,0,0,-336,-148,-67,-15,-604,2332,0,0,2320,1050),
  (11403264,17,0,0,-403,-163,46,122,-334,-1730,0,0,425,667),
  (11534336,17,0,0,-357,-41,-37,-65,-22,1628,0,0,2797,-723)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile3_18Ok : PLift (verifyBatch chapter3 (checkEntry chapter3) tile3_18 = true) := ⟨by decide +kernel⟩

noncomputable def tile3_19 : List TileEntry := eval% (readTiles [
  (11665408,17,0,0,-394,-106,71,179,509,-2979,0,0,-6728,-274),
  (11796480,17,0,0,-323,73,42,-56,-1492,1548,0,0,473,769),
  (11927552,17,0,0,-281,17,-117,-43,471,-483,0,0,984,212)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile3_19Ok : PLift (verifyBatch chapter3 (checkEntry chapter3) tile3_19 = true) := ⟨by decide +kernel⟩

noncomputable def tile3_20 : List TileEntry := eval% (readTiles [
  (12058624,17,0,0,-398,-26,-135,-43,1091,1685,0,0,4832,-864),
  (12189696,17,0,0,-533,-69,41,77,232,-1850,0,0,-2919,-51),
  (12320768,17,0,0,-492,8,54,-18,-2506,244,0,0,2816,106)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile3_20Ok : PLift (verifyBatch chapter3 (checkEntry chapter3) tile3_20 = true) := ⟨by decide +kernel⟩

noncomputable def tile3_21 : List TileEntry := eval% (readTiles [
  (12451840,17,0,0,-438,-10,-29,-71,1289,-59,0,0,3511,-699),
  (12582912,17,0,0,-467,-81,8,-28,-55,993,0,0,1304,402),
  (12713984,17,0,0,-459,-109,-67,51,-658,-556,0,0,302,34)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile3_21Ok : PLift (verifyBatch chapter3 (checkEntry chapter3) tile3_21 = true) := ⟨by decide +kernel⟩

noncomputable def tile3_22 : List TileEntry := eval% (readTiles [
  (12845056,17,0,0,-526,-58,-77,-73,971,493,0,0,-6280,1616),
  (12976128,17,0,0,-603,-131,127,161,184,-1144,0,0,2801,79),
  (13107200,17,0,0,-476,30,32,-10,-238,588,0,0,5693,263)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile3_22Ok : PLift (verifyBatch chapter3 (checkEntry chapter3) tile3_22 = true) := ⟨by decide +kernel⟩

noncomputable def tile3_23 : List TileEntry := eval% (readTiles [
  (13238272,17,0,0,-444,20,46,-4,1013,153,0,0,-9964,270),
  (13369344,17,0,0,-398,16,63,133,-750,-272,0,0,2647,-1167),
  (13500416,17,0,0,-335,149,35,-91,-505,-245,0,0,-1338,208)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile3_23Ok : PLift (verifyBatch chapter3 (checkEntry chapter3) tile3_23 = true) := ⟨by decide +kernel⟩

noncomputable def tile3_24 : List TileEntry := eval% (readTiles [
  (13631488,17,0,0,-300,58,-15,21,868,-858,0,0,5012,-366),
  (13762560,17,0,0,-315,79,153,-127,-2531,2043,0,0,1199,-557),
  (13893632,17,0,0,-162,-48,-9,-21,915,-1147,0,0,-2318,410)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile3_24Ok : PLift (verifyBatch chapter3 (checkEntry chapter3) tile3_24 = true) := ⟨by decide +kernel⟩

noncomputable def tile3_25 : List TileEntry := eval% (readTiles [
  (14024704,17,0,0,-171,-69,122,-4,-1313,391,0,0,256,-166),
  (14155776,17,0,0,-49,-73,-118,-84,-641,463,0,0,1825,91),
  (14286848,17,0,0,-167,-157,39,13,126,-90,0,0,-1484,1412)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile3_25Ok : PLift (verifyBatch chapter3 (checkEntry chapter3) tile3_25 = true) := ⟨by decide +kernel⟩

noncomputable def tile3_26 : List TileEntry := eval% (readTiles [
  (14417920,17,0,0,-128,-144,-64,24,-804,2050,0,0,-276,-232),
  (14548992,17,0,0,-192,-120,-43,-29,1975,311,0,0,628,240),
  (14680064,17,0,0,-235,-149,63,45,-2356,-642,0,0,-386,-58)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile3_26Ok : PLift (verifyBatch chapter3 (checkEntry chapter3) tile3_26 = true) := ⟨by decide +kernel⟩

noncomputable def tile3_27 : List TileEntry := eval% (readTiles [
  (14811136,17,0,0,-172,-104,44,96,180,-206,0,0,-1524,-68),
  (14942208,17,0,0,-128,-8,-28,-32,1008,-906,0,0,-314,-306),
  (15073280,17,0,0,-156,-40,52,-118,-1868,1456,0,0,836,2886)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile3_27Ok : PLift (verifyBatch chapter3 (checkEntry chapter3) tile3_27 = true) := ⟨by decide +kernel⟩

noncomputable def tile3_28 : List TileEntry := eval% (readTiles [
  (15204352,17,0,0,-104,-158,-78,-78,1088,-170,0,0,943,-409),
  (15335424,17,0,0,-182,-236,-14,-58,-514,2470,0,0,-1424,-3478),
  (15466496,17,0,0,-196,-294,-24,66,-713,-1385,0,0,82,-426)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile3_28Ok : PLift (verifyBatch chapter3 (checkEntry chapter3) tile3_28 = true) := ⟨by decide +kernel⟩

noncomputable def tile3_29 : List TileEntry := eval% (readTiles [
  (15597568,17,0,0,-220,-228,20,-4,-81,-15,0,0,-6029,-1723),
  (15728640,17,0,0,-200,-232,107,39,138,-1118,0,0,745,-69),
  (15859712,17,0,0,-93,-193,86,28,-1179,-763,0,0,-304,2166)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile3_29Ok : PLift (verifyBatch chapter3 (checkEntry chapter3) tile3_29 = true) := ⟨by decide +kernel⟩

noncomputable def tile3_30 : List TileEntry := eval% (readTiles [
  (15990784,17,0,0,-7,-165,-111,113,1311,1075,0,0,-315,1035),
  (16121856,17,0,0,-118,-52,59,65,-103,-371,0,0,1211,-129),
  (16252928,17,0,0,-59,13,-25,-51,-254,1766,0,0,360,152)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile3_30Ok : PLift (verifyBatch chapter3 (checkEntry chapter3) tile3_30 = true) := ⟨by decide +kernel⟩

noncomputable def tile3_31 : List TileEntry := eval% (readTiles [
  (16384000,17,0,0,-84,-38,-43,-41,1015,-375,0,0,412,528),
  (16515072,17,0,0,-127,-79,-63,25,185,-1343,0,0,-859,-33),
  (16646144,17,0,0,-190,-54,41,11,-776,-856,0,0,-2849,45)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile3_31Ok : PLift (verifyBatch chapter3 (checkEntry chapter3) tile3_31 = true) := ⟨by decide +kernel⟩

noncomputable def chapterSegments3 : List (SoundSegment chapter3) := [
  certifiedSegment chapter3 tile3_0 tile3_0Ok.down,
  certifiedSegment chapter3 tile3_1 tile3_1Ok.down,
  certifiedSegment chapter3 tile3_2 tile3_2Ok.down,
  certifiedSegment chapter3 tile3_3 tile3_3Ok.down,
  certifiedSegment chapter3 tile3_4 tile3_4Ok.down,
  certifiedSegment chapter3 tile3_5 tile3_5Ok.down,
  certifiedSegment chapter3 tile3_6 tile3_6Ok.down,
  certifiedSegment chapter3 tile3_7 tile3_7Ok.down,
  certifiedSegment chapter3 tile3_8 tile3_8Ok.down,
  certifiedSegment chapter3 tile3_9 tile3_9Ok.down,
  certifiedSegment chapter3 tile3_10 tile3_10Ok.down,
  certifiedSegment chapter3 tile3_11 tile3_11Ok.down,
  certifiedSegment chapter3 tile3_12 tile3_12Ok.down,
  certifiedSegment chapter3 tile3_13 tile3_13Ok.down,
  certifiedSegment chapter3 tile3_14 tile3_14Ok.down,
  certifiedSegment chapter3 tile3_15 tile3_15Ok.down,
  certifiedSegment chapter3 tile3_16 tile3_16Ok.down,
  certifiedSegment chapter3 tile3_17 tile3_17Ok.down,
  certifiedSegment chapter3 tile3_18 tile3_18Ok.down,
  certifiedSegment chapter3 tile3_19 tile3_19Ok.down,
  certifiedSegment chapter3 tile3_20 tile3_20Ok.down,
  certifiedSegment chapter3 tile3_21 tile3_21Ok.down,
  certifiedSegment chapter3 tile3_22 tile3_22Ok.down,
  certifiedSegment chapter3 tile3_23 tile3_23Ok.down,
  certifiedSegment chapter3 tile3_24 tile3_24Ok.down,
  certifiedSegment chapter3 tile3_25 tile3_25Ok.down,
  certifiedSegment chapter3 tile3_26 tile3_26Ok.down,
  certifiedSegment chapter3 tile3_27 tile3_27Ok.down,
  certifiedSegment chapter3 tile3_28 tile3_28Ok.down,
  certifiedSegment chapter3 tile3_29 tile3_29Ok.down,
  certifiedSegment chapter3 tile3_30 tile3_30Ok.down,
  certifiedSegment chapter3 tile3_31 tile3_31Ok.down
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chapterSegments3Ok : PLift (chapterFits chapterSegments3=true) := ⟨by decide +kernel⟩

def chapterBlock3 : Block := ⟨4194304,12582912,(0,0),(-301,-63),(152,20),(-3284,3588),(0,0),(-2111,-9567)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chapterSegments3Data : PLift (chapterBlock chapterSegments3=chapterBlock3) := ⟨by decide +kernel⟩

theorem chapterSound3 : BlockSound chapter3 chapterBlock3 :=
  chapterSegments3Data.down ▸ chapterSound chapterSegments3 chapterSegments3Ok.down

noncomputable def tile4_0 : List TileEntry := eval% (readTiles [
  (16777216,18,0,0,-149,-43,-77,-23,524,2134,0,0,1711,-103),
  (17039360,18,0,0,-226,-66,-94,-112,-20,-346,0,0,-1703,767),
  (17301504,18,0,0,-320,-178,44,-10,-259,-483,0,0,-1258,-1722)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_0Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_0 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_1 : List TileEntry := eval% (readTiles [
  (17563648,18,0,0,-276,-188,-17,-33,976,480,0,0,-458,-2870),
  (17825792,18,0,0,-293,-221,-56,78,-967,-479,0,0,1613,-1437),
  (18087936,18,0,0,-349,-143,-2,14,-635,-321,0,0,1245,1629)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_1Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_1 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_2 : List TileEntry := eval% (readTiles [
  (18350080,18,0,0,-351,-129,-12,-106,526,1064,0,0,-1195,2171),
  (18612224,18,0,0,-363,-235,-80,-44,-177,123,0,0,1628,1224),
  (18874368,18,0,0,-443,-279,-157,117,818,-1142,0,0,-670,-1366)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_2Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_2 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_3 : List TileEntry := eval% (readTiles [
  (19136512,18,0,0,-600,-162,-55,1,570,610,0,0,-1007,31),
  (19398656,18,0,0,-655,-161,53,-87,-71,577,0,0,-3341,2041),
  (19660800,18,0,0,-602,-248,97,11,817,-1085,0,0,-4185,1787)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_3Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_3 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_4 : List TileEntry := eval% (readTiles [
  (19922944,18,0,0,-505,-237,-15,-211,97,221,0,0,-1789,2427),
  (20185088,18,0,0,-520,-448,19,211,-578,262,0,0,-1497,-2993),
  (20447232,18,0,0,-501,-237,-3,7,295,-783,0,0,540,246)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_4Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_4 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_5 : List TileEntry := eval% (readTiles [
  (20709376,18,0,0,-504,-230,223,15,-566,184,0,0,2088,186),
  (20971520,18,0,0,-281,-215,-20,-120,965,-657,0,0,767,4593),
  (21233664,18,0,0,-301,-335,74,82,-465,-59,0,0,-1069,2357)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_5Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_5 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_6 : List TileEntry := eval% (readTiles [
  (21495808,18,0,0,-227,-253,-38,120,-83,897,0,0,1943,-3279),
  (21757952,18,0,0,-265,-133,26,-128,230,2798,0,0,1150,756),
  (22020096,18,0,0,-239,-261,76,-30,467,-285,0,0,-426,-4232)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_6Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_6 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_7 : List TileEntry := eval% (readTiles [
  (22282240,18,0,0,-163,-291,23,97,-465,-657,0,0,1693,-1363),
  (22544384,18,0,0,-140,-194,138,50,-576,70,0,0,-226,-1152),
  (22806528,18,0,0,-2,-144,3,25,192,-538,0,0,273,467)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_7Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_7 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_8 : List TileEntry := eval% (readTiles [
  (23068672,18,0,0,1,-119,-4,-66,2022,636,0,0,-267,-2255),
  (23330816,18,0,0,-3,-185,-18,-4,-1150,6,0,0,26,1604),
  (23592960,18,0,0,-21,-189,-75,41,1722,556,0,0,367,1411)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_8Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_8 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_9 : List TileEntry := eval% (readTiles [
  (23855104,18,0,0,-96,-148,-151,213,-332,-312,0,0,-189,561),
  (24117248,18,0,0,-247,65,54,-224,219,-1261,0,0,-1911,527),
  (24379392,18,0,0,-193,-159,-117,15,-64,-1648,0,0,-1013,513)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_9Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_9 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_10 : List TileEntry := eval% (readTiles [
  (24641536,18,0,0,-310,-144,75,-69,-91,1241,0,0,2678,-630),
  (24903680,18,0,0,-235,-213,-148,-2,216,1026,0,0,1411,205),
  (25165824,18,0,0,-383,-215,-60,128,739,-517,0,0,-1332,842)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_10Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_10 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_11 : List TileEntry := eval% (readTiles [
  (25427968,18,0,0,-443,-87,179,-119,59,-367,0,0,-3110,-580),
  (25690112,18,0,0,-264,-206,116,98,-1336,-986,0,0,286,-1448),
  (25952256,18,0,0,-148,-108,10,-116,66,832,0,0,1424,1652)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_11Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_11 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_12 : List TileEntry := eval% (readTiles [
  (26214400,18,0,0,-138,-224,25,-159,155,-181,0,0,-129,1327),
  (26476544,18,0,0,-113,-383,52,-116,215,-441,0,0,-291,-2365),
  (26738688,18,0,0,-61,-499,10,-52,-36,-1478,0,0,409,-3565)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_12Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_12 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_13 : List TileEntry := eval% (readTiles [
  (27000832,18,0,0,-51,-551,-133,-77,-9,675,0,0,-220,-3242),
  (27262976,18,0,0,-184,-628,17,-87,-36,876,0,0,-30,-2520),
  (27525120,18,0,0,-167,-715,40,38,843,465,0,0,3194,-5192)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_13Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_13 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_14 : List TileEntry := eval% (readTiles [
  (27787264,18,0,0,-127,-677,50,-94,-727,821,0,0,-1358,1504),
  (28049408,18,0,0,-77,-771,-30,-94,95,603,0,0,-476,-106),
  (28311552,18,0,0,-107,-865,-105,-103,452,-1212,0,0,-1569,-2297)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_14Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_14 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_15 : List TileEntry := eval% (readTiles [
  (28573696,18,0,0,-212,-968,35,-11,83,191,0,0,1161,-7757),
  (28835840,18,0,0,-177,-979,-170,80,-21,77,0,0,-415,2309),
  (29097984,18,0,0,-347,-899,89,-39,616,808,0,0,-1304,-3782)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_15Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_15 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_16 : List TileEntry := eval% (readTiles [
  (29360128,18,0,0,-258,-938,36,76,-5,-23,0,0,-1991,-5633),
  (29622272,18,0,0,-222,-862,-87,-17,-240,-70,0,0,963,-10275),
  (29884416,18,0,0,-309,-879,23,89,349,103,0,0,52,-1830)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_16Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_16 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_17 : List TileEntry := eval% (readTiles [
  (30146560,18,0,0,-286,-790,-67,-27,-81,37,0,0,2362,280),
  (30408704,18,0,0,-353,-817,43,175,358,402,0,0,3714,3732),
  (30670848,18,0,0,-310,-642,7,-237,-666,-290,0,0,415,7971)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_17Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_17 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_18 : List TileEntry := eval% (readTiles [
  (30932992,18,0,0,-303,-879,-45,67,573,131,0,0,3206,2336),
  (31195136,18,0,0,-348,-812,-78,-126,-472,-152,0,0,-1507,-7409),
  (31457280,18,0,0,-426,-938,36,-10,-661,151,0,0,-3303,3603)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_18Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_18 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_19 : List TileEntry := eval% (readTiles [
  (31719424,18,0,0,-390,-948,-84,-22,-396,-928,0,0,296,-1318),
  (31981568,18,0,0,-474,-970,168,-66,1597,-167,0,0,1460,-3894),
  (32243712,18,0,0,-306,-1036,3,85,-722,662,0,0,-55,-941)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_19Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_19 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_20 : List TileEntry := eval% (readTiles [
  (32505856,18,0,0,-303,-951,-89,23,-1134,-92,0,0,1023,4891),
  (32768000,18,0,0,-392,-928,-65,149,-243,-159,0,0,-2620,-5402),
  (33030144,18,0,0,-457,-779,93,39,1011,-23,0,0,-811,3739)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_20Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_20 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_21 : List TileEntry := eval% (readTiles [
  (33292288,18,0,0,-364,-740,-29,49,-1383,149,0,0,-954,2502),
  (33554432,18,0,0,-393,-691,-39,-155,-415,343,0,0,-1758,-1626),
  (33816576,18,0,0,-432,-846,23,-47,132,90,0,0,-528,34)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_21Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_21 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_22 : List TileEntry := eval% (readTiles [
  (34078720,18,0,0,-409,-893,-64,184,689,-3,0,0,-2805,863),
  (34340864,18,0,0,-473,-709,-4,-92,-106,684,0,0,-2428,570),
  (34603008,18,0,0,-477,-801,-127,51,-16,-34,0,0,-1207,2457)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_22Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_22 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_23 : List TileEntry := eval% (readTiles [
  (34865152,18,0,0,-604,-750,12,-44,650,82,0,0,1907,2461),
  (35127296,18,0,0,-592,-794,96,-14,180,-120,0,0,-216,-56),
  (35389440,18,0,0,-496,-808,59,29,-770,384,0,0,1395,-3765)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_23Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_23 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_24 : List TileEntry := eval% (readTiles [
  (35651584,18,0,0,-437,-779,50,-32,-315,-89,0,0,-245,1755),
  (35913728,18,0,0,-387,-811,-138,170,471,-455,0,0,2424,-1918),
  (36175872,18,0,0,-525,-641,-95,89,1019,353,0,0,5710,3900)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_24Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_24 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_25 : List TileEntry := eval% (readTiles [
  (36438016,18,0,0,-620,-552,-27,27,105,-693,0,0,-1436,4818),
  (36700160,18,0,0,-647,-525,-106,-94,159,-639,0,0,6022,1806),
  (36962304,18,0,0,-753,-619,-57,57,-171,445,0,0,-1267,4113)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_25Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_25 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_26 : List TileEntry := eval% (readTiles [
  (37224448,18,0,0,-810,-562,34,114,-348,-84,0,0,-10245,-1459),
  (37486592,18,0,0,-776,-448,26,54,-314,-30,0,0,-3081,957),
  (37748736,18,0,0,-750,-394,-178,-64,522,-210,0,0,2027,-993)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_26Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_26 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_27 : List TileEntry := eval% (readTiles [
  (38010880,18,0,0,-928,-458,14,118,-105,117,0,0,3707,-2375),
  (38273024,18,0,0,-914,-340,35,-79,-561,-389,0,0,-257,1429),
  (38535168,18,0,0,-879,-419,21,-29,-95,-61,0,0,-216,-690)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_27Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_27 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_28 : List TileEntry := eval% (readTiles [
  (38797312,18,0,0,-858,-448,205,181,13,1073,0,0,-575,-559),
  (39059456,18,0,0,-653,-267,52,-96,361,-637,0,0,4194,-4),
  (39321600,18,0,0,-601,-363,-122,-244,-17,-229,0,0,-1924,-2630)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_28Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_28 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_29 : List TileEntry := eval% (readTiles [
  (39583744,18,0,0,-723,-607,3,-65,-471,611,0,0,4631,-2681),
  (39845888,18,0,0,-720,-672,-76,90,567,-101,0,0,-956,320),
  (40108032,18,0,0,-796,-582,-65,-115,155,-385,0,0,165,-2527)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_29Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_29 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_30 : List TileEntry := eval% (readTiles [
  (40370176,18,0,0,-861,-697,-55,67,107,383,0,0,-2643,599),
  (40632320,18,0,0,-916,-630,-50,46,-202,-8,0,0,945,2543),
  (40894464,18,0,0,-966,-584,33,115,187,-399,0,0,1274,-2586)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_30Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_30 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_31 : List TileEntry := eval% (readTiles [
  (41156608,18,0,0,-933,-469,-91,23,-172,500,0,0,3944,3900),
  (41418752,18,0,0,-1024,-446,88,96,127,199,0,0,-10882,368),
  (41680896,18,0,0,-936,-350,8,34,-186,226,0,0,-3484,-734)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_31Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_31 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_32 : List TileEntry := eval% (readTiles [
  (41943040,18,0,0,-928,-316,19,-37,-279,-317,0,0,779,-1087),
  (42205184,18,0,0,-909,-353,-64,54,13,407,0,0,8102,-1486),
  (42467328,18,0,0,-973,-299,188,128,-175,371,0,0,-9691,-371)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_32Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_32 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_33 : List TileEntry := eval% (readTiles [
  (42729472,18,0,0,-785,-171,-87,-53,515,-529,0,0,3466,1148),
  (42991616,18,0,0,-872,-224,71,-71,141,153,0,0,722,-518),
  (43253760,18,0,0,-801,-295,-131,49,7,449,0,0,-2829,-2535)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_33Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_33 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_34 : List TileEntry := eval% (readTiles [
  (43515904,18,0,0,-932,-246,7,49,222,140,0,0,-2150,1204),
  (43778048,18,0,0,-925,-197,61,-75,384,-146,0,0,-1496,-1032),
  (44040192,18,0,0,-864,-272,140,-18,-212,-234,0,0,-562,1332)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_34Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_34 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_35 : List TileEntry := eval% (readTiles [
  (44302336,18,0,0,-724,-290,-37,-9,329,-151,0,0,4652,-1854),
  (44564480,18,0,0,-761,-299,97,-243,-455,7,0,0,-6495,1973),
  (44826624,18,0,0,-664,-542,-158,-88,138,304,0,0,2688,1316)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_35Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_35 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_36 : List TileEntry := eval% (readTiles [
  (45088768,18,0,0,-822,-630,21,159,44,-56,0,0,3154,4122),
  (45350912,18,0,0,-801,-471,-13,-113,7,723,0,0,-3593,-4639),
  (45613056,18,0,0,-814,-584,21,53,-69,-171,0,0,2328,-438)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_36Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_36 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_37 : List TileEntry := eval% (readTiles [
  (45875200,18,0,0,-793,-531,63,29,-338,366,0,0,-3042,-126),
  (46137344,18,0,0,-730,-502,-12,-76,6,-234,0,0,7150,1396),
  (46399488,18,0,0,-742,-578,-18,44,-406,54,0,0,227,-2325)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_37Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_37 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_38 : List TileEntry := eval% (readTiles [
  (46661632,18,0,0,-760,-534,71,-183,-139,-355,0,0,-3607,6149),
  (46923776,18,0,0,-689,-717,28,178,139,-35,0,0,-4331,1007),
  (47185920,18,0,0,-661,-539,91,-121,96,-496,0,0,1975,-371)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_38Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_38 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_39 : List TileEntry := eval% (readTiles [
  (47448064,18,0,0,-570,-660,195,111,-289,-233,0,0,-221,-1219),
  (47710208,18,0,0,-375,-549,-34,230,155,51,0,0,2,978),
  (47972352,18,0,0,-409,-319,-219,101,524,542,0,0,785,-1143)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_39Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_39 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_40 : List TileEntry := eval% (readTiles [
  (48234496,18,0,0,-628,-218,9,-89,-243,-539,0,0,276,1290),
  (48496640,18,0,0,-619,-307,-62,-68,256,52,0,0,745,-547),
  (48758784,18,0,0,-681,-375,41,137,-340,400,0,0,3413,-329)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_40Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_40 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_41 : List TileEntry := eval% (readTiles [
  (49020928,18,0,0,-640,-238,6,-2,128,-606,0,0,729,-977),
  (49283072,18,0,0,-634,-240,75,-35,-735,-187,0,0,-4136,1238),
  (49545216,18,0,0,-559,-275,-31,-43,-39,115,0,0,-1670,346)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_41Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_41 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_42 : List TileEntry := eval% (readTiles [
  (49807360,18,0,0,-590,-318,7,-7,-167,-95,0,0,3519,1843),
  (50069504,18,0,0,-583,-325,-103,-73,422,362,0,0,-1894,894),
  (50331648,18,0,0,-686,-398,-9,143,-228,-522,0,0,-3512,-318)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_42Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_42 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_43 : List TileEntry := eval% (readTiles [
  (50593792,18,0,0,-695,-255,-47,21,278,214,0,0,510,-2306),
  (50855936,18,0,0,-742,-234,1,113,-468,-232,0,0,1467,-487),
  (51118080,18,0,0,-741,-121,-21,-7,-890,-372,0,0,-125,371)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_43Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_43 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_44 : List TileEntry := eval% (readTiles [
  (51380224,18,0,0,-762,-128,-73,185,332,-518,0,0,-3044,-24),
  (51642368,18,0,0,-835,57,72,-68,654,276,0,0,-2874,166),
  (51904512,18,0,0,-763,-11,52,-16,-88,-560,0,0,-894,-108)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_44Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_44 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_45 : List TileEntry := eval% (readTiles [
  (52166656,18,0,0,-711,-27,-74,-86,-278,186,0,0,1501,67),
  (52428800,18,0,0,-785,-113,25,81,17,365,0,0,-4146,46),
  (52690944,18,0,0,-760,-32,143,-191,285,-359,0,0,-1550,980)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_45Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_45 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_46 : List TileEntry := eval% (readTiles [
  (52953088,18,0,0,-617,-223,-9,121,94,-144,0,0,-2963,1361),
  (53215232,18,0,0,-626,-102,-183,-71,-515,401,0,0,2059,7),
  (53477376,18,0,0,-809,-173,-23,-39,747,-221,0,0,722,-1378)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_46Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_46 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_47 : List TileEntry := eval% (readTiles [
  (53739520,18,0,0,-832,-212,-58,-96,-188,118,0,0,952,-248),
  (54001664,18,0,0,-890,-308,-39,89,-54,322,0,0,1953,-1371),
  (54263808,18,0,0,-929,-219,-14,-114,94,-174,0,0,-3647,1573)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_47Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_47 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_48 : List TileEntry := eval% (readTiles [
  (54525952,18,0,0,-943,-333,-52,4,-189,37,0,0,2015,-633),
  (54788096,18,0,0,-995,-329,40,-68,935,-81,0,0,-1341,-1129),
  (55050240,18,0,0,-955,-397,90,174,-399,279,0,0,157,-373)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_48Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_48 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_49 : List TileEntry := eval% (readTiles [
  (55312384,18,0,0,-865,-223,-66,-232,-614,192,0,0,-2804,870),
  (55574528,18,0,0,-931,-455,197,41,-129,-81,0,0,-1356,8),
  (55836672,18,0,0,-734,-414,63,-99,209,71,0,0,619,1585)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_49Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_49 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_50 : List TileEntry := eval% (readTiles [
  (56098816,18,0,0,-671,-513,267,67,-209,-159,0,0,356,-14),
  (56360960,18,0,0,-404,-446,-50,-82,264,12,0,0,1531,2927),
  (56623104,18,0,0,-454,-528,-95,129,129,249,0,0,-2045,-1871)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_50Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_50 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_51 : List TileEntry := eval% (readTiles [
  (56885248,18,0,0,-549,-399,-52,114,-133,-69,0,0,-1880,1182),
  (57147392,18,0,0,-601,-285,-54,-156,-304,24,0,0,2222,3066),
  (57409536,18,0,0,-655,-441,-84,6,4,12,0,0,7370,-1864)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_51Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_51 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_52 : List TileEntry := eval% (readTiles [
  (57671680,18,0,0,-739,-435,186,-32,-232,-352,0,0,-1524,2064),
  (57933824,18,0,0,-553,-467,-88,-62,-516,708,0,0,1093,-949),
  (58195968,18,0,0,-641,-529,120,20,489,-105,0,0,-64,-2082)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_52Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_52 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_53 : List TileEntry := eval% (readTiles [
  (58458112,18,0,0,-521,-509,22,24,-145,-459,0,0,-1470,502),
  (58720256,18,0,0,-499,-485,174,48,399,-169,0,0,644,108),
  (58982400,18,0,0,-325,-437,-98,-106,-44,706,0,0,1789,685)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_53Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_53 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_54 : List TileEntry := eval% (readTiles [
  (59244544,18,0,0,-423,-543,70,52,-322,-176,0,0,-54,-1948),
  (59506688,18,0,0,-353,-491,16,-2,-105,-301,0,0,1509,471),
  (59768832,18,0,0,-337,-493,-41,-137,322,20,0,0,-412,-700)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_54Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_54 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_55 : List TileEntry := eval% (readTiles [
  (60030976,18,0,0,-378,-630,48,40,195,-47,0,0,581,1619),
  (60293120,18,0,0,-330,-590,-131,7,-213,245,0,0,-173,-1659),
  (60555264,18,0,0,-461,-583,-56,26,152,-66,0,0,-457,-405)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_55Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_55 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_56 : List TileEntry := eval% (readTiles [
  (60817408,18,0,0,-517,-557,-51,85,-116,-388,0,0,597,-1577),
  (61079552,18,0,0,-568,-472,229,23,312,30,0,0,2,720),
  (61341696,18,0,0,-339,-449,-64,54,-160,218,0,0,-339,1997)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_56Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_56 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_57 : List TileEntry := eval% (readTiles [
  (61603840,18,0,0,-403,-395,-112,68,-240,220,0,0,1118,-1046),
  (61865984,18,0,0,-515,-327,163,-123,80,-2,0,0,-1160,3120),
  (62128128,18,0,0,-352,-450,-26,68,-460,-312,0,0,2036,-2274)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_57Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_57 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_58 : List TileEntry := eval% (readTiles [
  (62390272,18,0,0,-378,-382,-86,-42,300,-44,0,0,1359,-1227),
  (62652416,18,0,0,-464,-424,-20,-168,293,505,0,0,2263,-2467),
  (62914560,18,0,0,-484,-592,251,145,-301,249,0,0,165,-25)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_58Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_58 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_59 : List TileEntry := eval% (readTiles [
  (63176704,18,0,0,-233,-447,112,132,-355,101,0,0,-332,1808),
  (63438848,18,0,0,-121,-315,78,116,92,24,0,0,-413,-1293),
  (63700992,18,0,0,-43,-199,29,45,-184,-668,0,0,98,-944)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_59Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_59 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_60 : List TileEntry := eval% (readTiles [
  (63963136,18,0,0,-14,-154,-31,-3,-479,275,0,0,207,605),
  (64225280,18,0,0,-45,-157,-65,-81,240,180,0,0,102,-32),
  (64487424,18,0,0,-110,-238,-88,-94,762,178,0,0,-441,-295)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_60Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_60 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_61 : List TileEntry := eval% (readTiles [
  (64749568,18,0,0,-198,-332,-6,202,-532,-120,0,0,-125,75),
  (65011712,18,0,0,-204,-130,-40,-64,194,180,0,0,1035,5),
  (65273856,18,0,0,-244,-194,-77,125,277,473,0,0,-392,264)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_61Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_61 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_62 : List TileEntry := eval% (readTiles [
  (65536000,18,0,0,-321,-69,-97,27,522,-428,0,0,-449,47),
  (65798144,18,0,0,-418,-42,58,86,62,126,0,0,-320,290),
  (66060288,18,0,0,-360,44,-172,40,-33,-207,0,0,-743,-521)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_62Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_62 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_63 : List TileEntry := eval% (readTiles [
  (66322432,18,0,0,-532,84,-32,16,31,-353,0,0,-584,-234),
  (66584576,18,0,0,-564,100,125,-257,-379,-111,0,0,-2070,518),
  (66846720,18,0,0,-439,-157,-146,0,369,143,0,0,-540,368)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_63Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_63 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_64 : List TileEntry := eval% (readTiles [
  (67108864,21,0,0,-585,-157,227,-361,-29,125,0,0,-668,464)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_64Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_64 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_65 : List TileEntry := eval% (readTiles [
  (69206016,21,0,0,-358,-518,-37,-203,173,-401,0,0,-596,5328)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_65Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_65 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_66 : List TileEntry := eval% (readTiles [
  (71303168,21,0,0,-395,-721,41,-73,32,716,0,0,473,-1551)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_66Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_66 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_67 : List TileEntry := eval% (readTiles [
  (73400320,21,0,0,-354,-794,-313,53,129,-997,0,0,455,-5895)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_67Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_67 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_68 : List TileEntry := eval% (readTiles [
  (75497472,21,0,0,-667,-741,65,315,-116,638,0,0,141,-167)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_68Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_68 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_69 : List TileEntry := eval% (readTiles [
  (77594624,21,0,0,-602,-426,582,-74,80,-354,0,0,-1569,3857)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_69Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_69 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_70 : List TileEntry := eval% (readTiles [
  (79691776,21,0,0,-20,-500,31,271,-34,558,0,0,494,1928)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_70Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_70 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_71 : List TileEntry := eval% (readTiles [
  (81788928,21,0,0,11,-229,-395,179,226,-694,0,0,1153,-483)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_71Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_71 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_72 : List TileEntry := eval% (readTiles [
  (83886080,21,0,0,-384,-50,-153,187,6,-144,0,0,-275,613)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_72Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_72 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_73 : List TileEntry := eval% (readTiles [
  (85983232,21,0,0,-537,137,-34,24,214,444,0,0,1885,23)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_73Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_73 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_74 : List TileEntry := eval% (readTiles [
  (88080384,21,0,0,-571,161,174,-282,283,-199,0,0,981,-389)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_74Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_74 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_75 : List TileEntry := eval% (readTiles [
  (90177536,21,0,0,-397,-121,-288,114,-223,343,0,0,703,681)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_75Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_75 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_76 : List TileEntry := eval% (readTiles [
  (92274688,21,0,0,-685,-7,189,93,-64,296,0,0,4095,271)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_76Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_76 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_77 : List TileEntry := eval% (readTiles [
  (94371840,21,0,0,-496,86,-459,-267,-223,-81,0,0,-3867,627)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_77Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_77 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_78 : List TileEntry := eval% (readTiles [
  (96468992,21,0,0,-955,-181,-120,-128,188,-886,0,0,-4490,-130)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_78Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_78 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_79 : List TileEntry := eval% (readTiles [
  (98566144,21,0,0,-1075,-309,195,-343,-183,397,0,0,-4839,-1455)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_79Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_79 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_80 : List TileEntry := eval% (readTiles [
  (100663296,21,0,0,-880,-652,-292,172,128,192,0,0,-3018,-2816)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_80Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_80 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_81 : List TileEntry := eval% (readTiles [
  (102760448,21,0,0,-1172,-480,162,-104,179,405,0,0,-1821,2573)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_81Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_81 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_82 : List TileEntry := eval% (readTiles [
  (104857600,21,0,0,-1010,-584,94,-256,316,-314,0,0,-686,-1318)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_82Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_82 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_83 : List TileEntry := eval% (readTiles [
  (106954752,21,0,0,-916,-840,68,382,-81,173,0,0,8708,2636)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_83Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_83 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_84 : List TileEntry := eval% (readTiles [
  (109051904,21,0,0,-848,-458,23,25,-221,385,0,0,134,192)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_84Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_84 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_85 : List TileEntry := eval% (readTiles [
  (111149056,21,0,0,-825,-433,92,-124,-226,208,0,0,-3136,530)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_85Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_85 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_86 : List TileEntry := eval% (readTiles [
  (113246208,21,0,0,-733,-557,-139,197,-165,-229,0,0,1978,40)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_86Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_86 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_87 : List TileEntry := eval% (readTiles [
  (115343360,21,0,0,-872,-360,289,-91,436,-70,0,0,4326,482)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_87Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_87 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_88 : List TileEntry := eval% (readTiles [
  (117440512,21,0,0,-583,-451,-504,-34,10,82,0,0,461,4873)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_88Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_88 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_89 : List TileEntry := eval% (readTiles [
  (119537664,21,0,0,-1087,-485,-60,-30,-9,645,0,0,-3193,135)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_89Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_89 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_90 : List TileEntry := eval% (readTiles [
  (121634816,21,0,0,-1147,-515,-28,-4,72,-242,0,0,-1104,-2764)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_90Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_90 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_91 : List TileEntry := eval% (readTiles [
  (123731968,21,0,0,-1175,-519,-270,146,-271,-267,0,0,10155,-439)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_91Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_91 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_92 : List TileEntry := eval% (readTiles [
  (125829120,21,0,0,-1445,-373,220,-252,-207,47,0,0,-5110,-2746)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_92Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_92 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_93 : List TileEntry := eval% (readTiles [
  (127926272,21,0,0,-1225,-625,-34,-208,-98,50,0,0,-2683,461)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_93Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_93 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_94 : List TileEntry := eval% (readTiles [
  (130023424,21,0,0,-1259,-833,125,-75,47,-63,0,0,-2344,62)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_94Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_94 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_95 : List TileEntry := eval% (readTiles [
  (132120576,21,0,0,-1134,-908,347,-153,-101,147,0,0,1117,-4807)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_95Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_95 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_96 : List TileEntry := eval% (readTiles [
  (134217728,21,0,0,-787,-1061,-215,-495,109,-247,0,0,-24,2592)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_96Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_96 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_97 : List TileEntry := eval% (readTiles [
  (136314880,21,0,0,-1002,-1556,6,382,95,61,0,0,7952,4688)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_97Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_97 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_98 : List TileEntry := eval% (readTiles [
  (138412032,21,0,0,-996,-1174,-338,-198,-469,-103,0,0,-69,2935)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_98Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_98 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_99 : List TileEntry := eval% (readTiles [
  (140509184,21,0,0,-1334,-1372,-173,-49,327,-151,0,0,2591,3965)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_99Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_99 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_100 : List TileEntry := eval% (readTiles [
  (142606336,21,0,0,-1507,-1421,99,-57,201,237,0,0,4108,-6890)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_100Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_100 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_101 : List TileEntry := eval% (readTiles [
  (144703488,21,0,0,-1408,-1478,88,-144,-33,163,0,0,-4776,6170)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_101Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_101 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_102 : List TileEntry := eval% (readTiles [
  (146800640,21,0,0,-1320,-1622,-67,-373,42,70,0,0,2132,-2846)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_102Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_102 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_103 : List TileEntry := eval% (readTiles [
  (148897792,21,0,0,-1387,-1995,262,258,174,-122,0,0,-322,-6422)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_103Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_103 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_104 : List TileEntry := eval% (readTiles [
  (150994944,19,0,0,-1125,-1737,102,174,-47,13,0,0,-1084,1726),
  (151519232,18,0,0,-1023,-1563,-149,-5,-26,46,0,0,2206,-3088),
  (151781376,17,0,0,-1172,-1568,-15,127,-10,-44,0,0,0,0)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_104Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_104 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_105 : List TileEntry := eval% (readTiles [
  (151912448,16,0,0,-1187,-1441,-4,20,30,6,0,0,-1207,-1425),
  (151977984,15,0,0,-1191,-1421,-19,13,-12,-8,0,0,1229,-1397),
  (152010752,14,0,0,-1210,-1408,8,-32,0,0,0,0,0,0)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_105Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_105 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_106 : List TileEntry := eval% (readTiles [
  (152027136,13,0,0,-1202,-1440,51,-5,0,0,0,0,0,0),
  (152035328,11,0,0,-1151,-1445,18,8,0,0,0,0,0,0),
  (152037376,10,0,0,-1133,-1437,1,-11,0,0,0,0,0,0)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_106Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_106 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_107 : List TileEntry := eval% (readTiles [
  (152038400,9,0,0,-1132,-1448,-3,1,0,0,0,0,0,0),
  (152038912,8,0,0,-1135,-1447,2,-2,0,0,0,0,0,0),
  (152039168,7,0,0,-1133,-1449,-2,-2,0,0,0,0,0,0)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_107Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_107 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_108 : List TileEntry := eval% (readTiles [
  (152039296,6,0,0,-1135,-1451,1,1,0,0,0,0,0,0),
  (152039360,5,0,0,-1134,-1450,-2,0,0,0,0,0,0,0),
  (152039392,2,0,0,-1136,-1450,-1,1,0,0,0,0,0,0)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_108Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_108 = true) := ⟨by decide +kernel⟩

noncomputable def tile4_109 : List TileEntry := eval% (readTiles [
  (152039396,0,0,0,-1137,-1449,0,0,0,0,0,0,0,0)
])

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def tile4_109Ok : PLift (verifyBatch chapter4 (checkEntry chapter4) tile4_109 = true) := ⟨by decide +kernel⟩

noncomputable def chapterSegments4 : List (SoundSegment chapter4) := [
  certifiedSegment chapter4 tile4_0 tile4_0Ok.down,
  certifiedSegment chapter4 tile4_1 tile4_1Ok.down,
  certifiedSegment chapter4 tile4_2 tile4_2Ok.down,
  certifiedSegment chapter4 tile4_3 tile4_3Ok.down,
  certifiedSegment chapter4 tile4_4 tile4_4Ok.down,
  certifiedSegment chapter4 tile4_5 tile4_5Ok.down,
  certifiedSegment chapter4 tile4_6 tile4_6Ok.down,
  certifiedSegment chapter4 tile4_7 tile4_7Ok.down,
  certifiedSegment chapter4 tile4_8 tile4_8Ok.down,
  certifiedSegment chapter4 tile4_9 tile4_9Ok.down,
  certifiedSegment chapter4 tile4_10 tile4_10Ok.down,
  certifiedSegment chapter4 tile4_11 tile4_11Ok.down,
  certifiedSegment chapter4 tile4_12 tile4_12Ok.down,
  certifiedSegment chapter4 tile4_13 tile4_13Ok.down,
  certifiedSegment chapter4 tile4_14 tile4_14Ok.down,
  certifiedSegment chapter4 tile4_15 tile4_15Ok.down,
  certifiedSegment chapter4 tile4_16 tile4_16Ok.down,
  certifiedSegment chapter4 tile4_17 tile4_17Ok.down,
  certifiedSegment chapter4 tile4_18 tile4_18Ok.down,
  certifiedSegment chapter4 tile4_19 tile4_19Ok.down,
  certifiedSegment chapter4 tile4_20 tile4_20Ok.down,
  certifiedSegment chapter4 tile4_21 tile4_21Ok.down,
  certifiedSegment chapter4 tile4_22 tile4_22Ok.down,
  certifiedSegment chapter4 tile4_23 tile4_23Ok.down,
  certifiedSegment chapter4 tile4_24 tile4_24Ok.down,
  certifiedSegment chapter4 tile4_25 tile4_25Ok.down,
  certifiedSegment chapter4 tile4_26 tile4_26Ok.down,
  certifiedSegment chapter4 tile4_27 tile4_27Ok.down,
  certifiedSegment chapter4 tile4_28 tile4_28Ok.down,
  certifiedSegment chapter4 tile4_29 tile4_29Ok.down,
  certifiedSegment chapter4 tile4_30 tile4_30Ok.down,
  certifiedSegment chapter4 tile4_31 tile4_31Ok.down,
  certifiedSegment chapter4 tile4_32 tile4_32Ok.down,
  certifiedSegment chapter4 tile4_33 tile4_33Ok.down,
  certifiedSegment chapter4 tile4_34 tile4_34Ok.down,
  certifiedSegment chapter4 tile4_35 tile4_35Ok.down,
  certifiedSegment chapter4 tile4_36 tile4_36Ok.down,
  certifiedSegment chapter4 tile4_37 tile4_37Ok.down,
  certifiedSegment chapter4 tile4_38 tile4_38Ok.down,
  certifiedSegment chapter4 tile4_39 tile4_39Ok.down,
  certifiedSegment chapter4 tile4_40 tile4_40Ok.down,
  certifiedSegment chapter4 tile4_41 tile4_41Ok.down,
  certifiedSegment chapter4 tile4_42 tile4_42Ok.down,
  certifiedSegment chapter4 tile4_43 tile4_43Ok.down,
  certifiedSegment chapter4 tile4_44 tile4_44Ok.down,
  certifiedSegment chapter4 tile4_45 tile4_45Ok.down,
  certifiedSegment chapter4 tile4_46 tile4_46Ok.down,
  certifiedSegment chapter4 tile4_47 tile4_47Ok.down,
  certifiedSegment chapter4 tile4_48 tile4_48Ok.down,
  certifiedSegment chapter4 tile4_49 tile4_49Ok.down,
  certifiedSegment chapter4 tile4_50 tile4_50Ok.down,
  certifiedSegment chapter4 tile4_51 tile4_51Ok.down,
  certifiedSegment chapter4 tile4_52 tile4_52Ok.down,
  certifiedSegment chapter4 tile4_53 tile4_53Ok.down,
  certifiedSegment chapter4 tile4_54 tile4_54Ok.down,
  certifiedSegment chapter4 tile4_55 tile4_55Ok.down,
  certifiedSegment chapter4 tile4_56 tile4_56Ok.down,
  certifiedSegment chapter4 tile4_57 tile4_57Ok.down,
  certifiedSegment chapter4 tile4_58 tile4_58Ok.down,
  certifiedSegment chapter4 tile4_59 tile4_59Ok.down,
  certifiedSegment chapter4 tile4_60 tile4_60Ok.down,
  certifiedSegment chapter4 tile4_61 tile4_61Ok.down,
  certifiedSegment chapter4 tile4_62 tile4_62Ok.down,
  certifiedSegment chapter4 tile4_63 tile4_63Ok.down,
  certifiedSegment chapter4 tile4_64 tile4_64Ok.down,
  certifiedSegment chapter4 tile4_65 tile4_65Ok.down,
  certifiedSegment chapter4 tile4_66 tile4_66Ok.down,
  certifiedSegment chapter4 tile4_67 tile4_67Ok.down,
  certifiedSegment chapter4 tile4_68 tile4_68Ok.down,
  certifiedSegment chapter4 tile4_69 tile4_69Ok.down,
  certifiedSegment chapter4 tile4_70 tile4_70Ok.down,
  certifiedSegment chapter4 tile4_71 tile4_71Ok.down,
  certifiedSegment chapter4 tile4_72 tile4_72Ok.down,
  certifiedSegment chapter4 tile4_73 tile4_73Ok.down,
  certifiedSegment chapter4 tile4_74 tile4_74Ok.down,
  certifiedSegment chapter4 tile4_75 tile4_75Ok.down,
  certifiedSegment chapter4 tile4_76 tile4_76Ok.down,
  certifiedSegment chapter4 tile4_77 tile4_77Ok.down,
  certifiedSegment chapter4 tile4_78 tile4_78Ok.down,
  certifiedSegment chapter4 tile4_79 tile4_79Ok.down,
  certifiedSegment chapter4 tile4_80 tile4_80Ok.down,
  certifiedSegment chapter4 tile4_81 tile4_81Ok.down,
  certifiedSegment chapter4 tile4_82 tile4_82Ok.down,
  certifiedSegment chapter4 tile4_83 tile4_83Ok.down,
  certifiedSegment chapter4 tile4_84 tile4_84Ok.down,
  certifiedSegment chapter4 tile4_85 tile4_85Ok.down,
  certifiedSegment chapter4 tile4_86 tile4_86Ok.down,
  certifiedSegment chapter4 tile4_87 tile4_87Ok.down,
  certifiedSegment chapter4 tile4_88 tile4_88Ok.down,
  certifiedSegment chapter4 tile4_89 tile4_89Ok.down,
  certifiedSegment chapter4 tile4_90 tile4_90Ok.down,
  certifiedSegment chapter4 tile4_91 tile4_91Ok.down,
  certifiedSegment chapter4 tile4_92 tile4_92Ok.down,
  certifiedSegment chapter4 tile4_93 tile4_93Ok.down,
  certifiedSegment chapter4 tile4_94 tile4_94Ok.down,
  certifiedSegment chapter4 tile4_95 tile4_95Ok.down,
  certifiedSegment chapter4 tile4_96 tile4_96Ok.down,
  certifiedSegment chapter4 tile4_97 tile4_97Ok.down,
  certifiedSegment chapter4 tile4_98 tile4_98Ok.down,
  certifiedSegment chapter4 tile4_99 tile4_99Ok.down,
  certifiedSegment chapter4 tile4_100 tile4_100Ok.down,
  certifiedSegment chapter4 tile4_101 tile4_101Ok.down,
  certifiedSegment chapter4 tile4_102 tile4_102Ok.down,
  certifiedSegment chapter4 tile4_103 tile4_103Ok.down,
  certifiedSegment chapter4 tile4_104 tile4_104Ok.down,
  certifiedSegment chapter4 tile4_105 tile4_105Ok.down,
  certifiedSegment chapter4 tile4_106 tile4_106Ok.down,
  certifiedSegment chapter4 tile4_107 tile4_107Ok.down,
  certifiedSegment chapter4 tile4_108 tile4_108Ok.down,
  certifiedSegment chapter4 tile4_109 tile4_109Ok.down
]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chapterSegments4Ok : PLift (chapterFits chapterSegments4=true) := ⟨by decide +kernel⟩

def chapterBlock4 : Block := ⟨16777216,135262181,(0,0),(-149,-43),(-988,-1406),(4300,4132),(0,0),(-9009,-18741)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chapterSegments4Data : PLift (chapterBlock chapterSegments4=chapterBlock4) := ⟨by decide +kernel⟩

theorem chapterSound4 : BlockSound chapter4 chapterBlock4 :=
  chapterSegments4Data.down ▸ chapterSound chapterSegments4 chapterSegments4Ok.down


set_option maxRecDepth 65536 in
theorem finalDense : densePair denseBase (denseEnd-denseBase) = (63497,46585) := by
  have h₁ := chapterSound1.dense_value (by decide) (prefixPair_self denseBase)
  have h₂ := chapterSound2.dense_value (by decide)
    (prefixPair_from_span denseBase semiBase _ chapterSound1.prime)
  have hj := densePair_add denseBase (semiBase-denseBase) (denseEnd-semiBase)
  exact hj.trans (congrArg₂ addPair h₁ h₂)

set_option maxRecDepth 65536 in
theorem finalSemiLow : semiPair semiBase (lowEnd-semiBase) = (-15829,-24165) := by
  have h₁ := chapterSound2.semi_value (by decide) (prefixPair_self semiBase)
  have h₂ := chapterSound3.semi_value (by decide)
    (prefixPair_from_span semiBase denseEnd _ chapterSound2.prime)
  exact (semiPair_add semiBase (denseEnd-semiBase) (lowEnd-denseEnd)).trans (congrArg₂ addPair h₁ h₂)

set_option maxRecDepth 65536 in
theorem finalSemiHigh : semiPair lowEnd (tileEnd-lowEnd) = (-9009,-18741) := by
  exact chapterSound4.semi_value (by decide)
    (prefixPair_from_span semiBase lowEnd _
      ((primePair_add semiBase (denseEnd-semiBase) (lowEnd-denseEnd)).trans
        (congrArg₂ addPair chapterSound2.prime chapterSound3.prime)))

set_option maxRecDepth 65536 in
theorem finalRoughDense : roughPair 0 denseEnd true = (-5131,-11237) := by
  have h₁ := roughPair_add 0 denseBase (semiBase-denseBase) true
  have h₂ := roughPair_add 0 semiBase (denseEnd-semiBase) true
  exact h₂.trans (congrArg₂ addPair (h₁.trans (congrArg₂ addPair chapterSound0.rough chapterSound1.rough))
    chapterSound2.rough)

theorem finalRoughLow : roughPair denseEnd (lowEnd-denseEnd) false = (-3284,3588) :=
  chapterSound3.rough

theorem finalRoughHigh : roughPair lowEnd (tileEnd-lowEnd) false = (4300,4132) :=
  chapterSound4.rough

noncomputable def pivotSlice : ℕ := Nat.shiftRight cachedPivots 8719

theorem slicedPivots (k : ℕ) (hk : 8719+2^k ≤ semiBase) :
    ∀ i<2^k, pivotSlice.testBit i=true ↔ (oddIndex (8719+i)).Prime := by
  intro i hi
  change (cachedPivots >>> 8719).testBit i=true ↔ _
  rw [Nat.testBit_shiftRight]
  exact pivots_spec _ (by omega)

def openPivotsOk : PLift (spanScore 8719 17 pivotSlice 70290 = (-51,-7)) := ⟨by decide +kernel⟩
def triangleCountOk : PLift (spanPop pivotSlice 1142609 = 167697) := ⟨by decide +kernel⟩

theorem triangleCountMath : primeCountTile 8719 1142609=167697 := by
  have h : (∑ i ∈ range 1142609, (pivotSlice.testBit i).toNat) = primeCountTile 8719 1142609 := by
    rw [primeCountTile_spec]
    refine sum_congr rfl fun j hj => ?_
    have h'' : 8719+j<semiBase := by
      have H := mem_range.mp hj
      change 8719+j<1151328
      omega
    have hp : pivotSlice.testBit j=true ↔ (oddIndex (8719+j)).Prime := by
      change (cachedPivots >>> 8719).testBit j=true ↔ _
      rw [Nat.testBit_shiftRight]
      exact pivots_spec _ h''
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp [hp]
  rw [← h,← spanPop_spec _ _ (by decide)]
  exact triangleCountOk.down

theorem cutValues : CutValues := by
  have ho : primePair 8719 70290 = (-51,-7) :=
    (primePair_span 8719 17 pivotSlice 70290 (by decide) (by decide)
      (slicedPivots 17 (by decide))).symm.trans openPivotsOk.down
  have ht := primePair_parts 8719 1142609 (-77) (-143) chapterSound1.prime
  have hd : primePair 8719 4185585 = (-378,-206) :=
    (primePair_add 8719 1142609 3042976).trans (congrArg₂ addPair chapterSound1.prime chapterSound2.prime)
  have hs : primePair 1151328 15625888 = (-149,-43) :=
    (primePair_add 1151328 3042976 12582912).trans (congrArg₂ addPair chapterSound2.prime chapterSound3.prime)
  exact ⟨primePair_parts _ _ _ _ ho,⟨ht.1,ht.2,triangleCountMath⟩,
    primePair_parts _ _ _ _ hd,primePair_parts _ _ _ _ hs⟩

theorem axisLow_channel (b : Bool) : axisLow b = if b then -17883 else -16319 :=
  axisLow_finish cutValues b
    ((channel_densePair _ _ b).symm.trans (congrArg (channel b) finalDense))
    ((channel_semiPair _ _ b).symm.trans (congrArg (channel b) finalSemiLow))
    ((channel_roughPair b _ _ _).symm.trans (congrArg (channel b) finalRoughDense))
    ((channel_roughPair b _ _ _).symm.trans (congrArg (channel b) finalRoughLow))

theorem axisLow_cert : (axisLow false,axisLow true) = (-16319,-17883) :=
  Prod.ext (axisLow_channel false) (axisLow_channel true)

theorem axisHigh_channel (b : Bool) : axisHigh b = if b then 23174 else 20908 :=
  axisHigh_finish cutValues b
    ((channel_semiPair _ _ b).symm.trans (congrArg (channel b) finalSemiHigh))
    ((channel_roughPair b _ _ _).symm.trans (congrArg (channel b) finalRoughHigh))

theorem axisHigh_cert : (axisHigh false,axisHigh true) = (20908,23174) :=
  Prod.ext (axisHigh_channel false) (axisHigh_channel true)

end OMA.S_oeis_a379643

namespace OMA.S_oeis_a379643

open Finset

-- Bridge: the grid position of p is the pair of prime-count differences.
theorem step_split (q : ℕ) :
    step q = (raceIndicator 3 q - raceIndicator 7 q, raceIndicator 5 q - raceIndicator 1 q) := by
  unfold step raceIndicator
  have h := Nat.mod_lt q (by decide : 0 < 8)
  interval_cases q % 8 <;> decide

theorem position_split (p : ℕ) :
    position p = ((primeCountingMod p 8 3 : ℤ) - primeCountingMod p 8 7,
      (primeCountingMod p 8 5 : ℤ) - primeCountingMod p 8 1) := by
  have h : position p = ∑ q ∈ racePrimes p, step q := by
    apply sum_subset
    · intro q hq
      simp only [mem_filter, mem_Icc, racePrimes, mem_range] at hq ⊢
      exact ⟨by omega, hq.2⟩
    · intro q hq hn
      simp only [mem_filter, mem_Icc, racePrimes, mem_range] at hq hn
      have h2 := hq.2.two_le
      have h3 : q = 2 := by
        by_contra h3
        exact hn ⟨⟨by omega, by omega⟩, hq.2⟩
      subst h3
      decide
  rw [h]
  ext
  · rw [Prod.fst_sum]
    simp only [step_split, sum_sub_distrib, sum_raceIndicator]
  · rw [Prod.snd_sum]
    simp only [step_split, sum_sub_distrib, sum_raceIndicator]

theorem disproof_of_race
    (h : ¬ (¬ ∃ p : ℕ, p.Prime ∧
      (primeCountingMod p 8 3 : ℤ) - primeCountingMod p 8 7 = 0 ∧
      (primeCountingMod p 8 5 : ℤ) - primeCountingMod p 8 1 < 0)) :
    ¬ (∀ p : ℕ, p.Prime → ¬ ((position p).1 = 0 ∧ (position p).2 < 0)) := by
  intro hm
  apply h
  rintro ⟨p, hp, h1, h2⟩
  apply hm p hp
  rw [position_split]
  exact ⟨h1, h2⟩

end OMA.S_oeis_a379643

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a379643.main) :=
  OMA.S_oeis_a379643.disproof_of_race (OMA.S_oeis_a379643.raceWitness_from_two_axis_lemmas
    OMA.S_oeis_a379643.axisLow_cert OMA.S_oeis_a379643.axisHigh_cert)
