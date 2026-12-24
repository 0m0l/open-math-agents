import OMAReductions.R_CramerConjecture_cramer_conjecture_variants_granville_R1

-- Reduction CramerConjecture.cramer_conjecture.variants.granville.R1.H2.R1 of step CramerConjecture.cramer_conjecture.variants.granville.R1.H2
-- Credit: @nixhound

/-!
# Prime-gap and overcrowding statistics for the Cramér–Granville transfer

For odd K, a window containing a positive number a of points contributes
`-choose (a-1) K` to the truncated alternating sum. An empty window contributes 1.
Counting surviving patterns over independent forbidden residue classes gives an exact
finite average in the Banks–Ford–Tao sieve. Integrating gives its empty mass Z minus
its overcrowding penalty V. In particular its moment is at most x, so d≥1 is settled.

For the primes, the empty mass G is the sum of clipped consecutive gap lengths. The
penalty T is a sum of level counts of windows with more than j+1 primes, with weights
`choose j (K-1)`. Each level count is again an explicit sum over prime positions.
The two sufficient estimates below assign half the error budget to each of the two
statistics on scales with a positive model margin. Both prime estimates remain open.
Reference: W. Banks, K. Ford, T. Tao, Large prime gaps and probabilistic models,
Inventiones Mathematicae 233 (2023).
-/

namespace OMA.R_CramerConjecture_cramer_conjecture_variants_granville_R1_H2_R1


/- Independent finite residue classes realize the truncated local sieve moments. -/

open Finset

theorem residue_avoidance_weight (P S : Finset ℕ) (pos : ∀ p ∈ P, 0<p) :
    let A := Fintype.piFinset fun p : P => range p.val
    let valid (w : P → ℕ) := ∀ j ∈ S, ∀ p : P, j%p.val ≠ w p
    (∏ p ∈ P, (1 - ((S.image (fun j => j%p)).card : ℝ)/p)) =
      (∑ w ∈ A, if valid w then (1:ℝ) else 0) / A.card := by
  classical
  intro A valid
  let B (p : P) := range p.val \ S.image (fun j=>j%p.val)
  have cut : A.filter valid = Fintype.piFinset B := by
    ext w
    simp only [A,valid,B,mem_filter,Fintype.mem_piFinset,mem_sdiff,mem_image,mem_range]
    constructor
    · rintro ⟨hb,ha⟩ p
      refine ⟨hb p,?_⟩
      rintro ⟨j,hj,h⟩
      exact ha j hj p h
    · intro h
      refine ⟨fun p=>(h p).1,?_⟩
      intro j hj p eq
      exact (h p).2 ⟨j,hj,eq⟩
  have cb (p : P) : (B p).card = p.val-(S.image (fun j=>j%p.val)).card := by
    have sub : S.image (fun j=>j%p.val) ⊆ range p.val := by
      intro j hj
      obtain ⟨v,_,rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (Nat.mod_lt _ (pos _ p.property))
    simp [B,card_sdiff_of_subset sub]
  have eq : (∑ w ∈ A, if valid w then (1:ℝ) else 0) = ((A.filter valid).card:ℝ) := by
    rw [←sum_filter]; simp
  rw [eq,cut,Fintype.card_piFinset]
  change _ = _ / ((Fintype.piFinset fun p : P => range p.val).card:ℝ)
  rw [Fintype.card_piFinset]
  simp only [card_range,Nat.cast_prod,←Finset.prod_div_distrib]
  rw [←Finset.prod_coe_sort P]
  apply prod_congr rfl
  intro p _
  have sub : (S.image (fun j=>j%p.val)).card ≤ p.val := by
    apply le_trans (card_le_card (t:=range p.val) ?_) (card_range _).le
    rintro j hj
    obtain ⟨v,_,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (Nat.mod_lt _ (pos _ p.property))
  rw [cb,Nat.cast_sub sub,sub_div,div_self (by exact_mod_cast (pos _ p.property).ne')]

theorem residue_subset_moment (P W : Finset ℕ) (pos : ∀ p ∈ P, 0<p) (k : ℕ) :
    let A := Fintype.piFinset fun p : P => range p.val
    let surv (w : P → ℕ) := W.filter (fun j => ∀ p : P, j%p.val ≠ w p)
    (∑ S ∈ W.powersetCard k, ∏ p ∈ P, (1 - ((S.image (fun j => j%p)).card : ℝ)/p)) =
      (∑ w ∈ A, ((surv w).card.choose k : ℝ)) / A.card := by
  classical
  intro A surv
  let valid (S : Finset ℕ) (w : P → ℕ) := ∀ j ∈ S, ∀ p : P, j%p.val ≠ w p
  have rwS (S : Finset ℕ) : (∏ p ∈ P, (1 - ((S.image (fun j => j%p)).card : ℝ)/p)) =
      (∑ w ∈ A, if valid S w then (1:ℝ) else 0)/A.card := residue_avoidance_weight P S pos
  simp_rw [rwS]
  rw [←sum_div,sum_comm]
  congr 1
  apply sum_congr rfl
  intro w _
  have cut : (W.powersetCard k).filter (fun S => valid S w) = (surv w).powersetCard k := by
    ext S
    simp only [mem_filter,mem_powersetCard,valid,surv]
    constructor
    · rintro ⟨⟨sub,card⟩,ok⟩
      exact ⟨fun j hj => mem_filter.mpr ⟨sub hj,ok j hj⟩,card⟩
    · rintro ⟨sub,card⟩
      exact ⟨⟨fun j hj => (mem_filter.mp (sub hj)).1,card⟩,fun j hj => (mem_filter.mp (sub hj)).2⟩
  rw [←sum_filter,cut]
  simp

theorem residue_odd_truncation (P W : Finset ℕ) (pos : ∀ p ∈ P, 0<p) {K : ℕ} (odd : Odd K) :
    let A := Fintype.piFinset fun p : P => range p.val
    let count (w : P → ℕ) := (W.filter (fun j => ∀ p : P, j%p.val ≠ w p)).card
    (∑ k ∈ range (K+1), (-1:ℝ)^k * ∑ S ∈ W.powersetCard k,
      ∏ p ∈ P, (1 - ((S.image (fun j => j%p)).card : ℝ)/p)) =
    (∑ w ∈ A, if count w=0 then (1:ℝ) else -(((count w-1).choose K):ℝ))/A.card := by
  classical
  intro A count
  have mom (k : ℕ) : (∑ S ∈ W.powersetCard k,
        ∏ p ∈ P, (1 - ((S.image (fun j => j%p)).card : ℝ)/p)) =
        (∑ w ∈ A, ((count w).choose k : ℝ))/A.card := residue_subset_moment P W pos k
  simp_rw [mom,mul_div_assoc',mul_sum]
  rw [←sum_div,sum_comm]
  congr 1
  apply sum_congr rfl
  intro w _
  cases e : count w with
  | zero =>
    rw [sum_eq_single 0]
    · simp
    · intro i _ ne
      simp [Nat.choose_eq_zero_of_lt (by omega : 0 < i)]
    · simp
  | succ a =>
    simp only [Nat.succ_ne_zero,if_false,Nat.add_one_sub_one]
    have heq : (∑ k ∈ range (K+1), (-1:ℝ)^k * ((a+1).choose k:ℝ)) = (-1:ℝ)^K*(a.choose K:ℝ) := by
      exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n:=a) (m:=K))
    simpa [odd.neg_one_pow] using heq

theorem residue_odd_truncation_le_one (P W : Finset ℕ) (pos : ∀ p ∈ P, 0<p) {K : ℕ} (odd : Odd K) :
    (∑ k ∈ range (K+1), (-1:ℝ)^k * ∑ S ∈ W.powersetCard k,
      ∏ p ∈ P, (1 - ((S.image (fun j => j%p)).card : ℝ)/p)) ≤ 1 := by
  classical
  rw [residue_odd_truncation P W pos odd]
  apply div_le_of_le_mul₀ (by positivity) zero_le_one
  rw [one_mul]
  calc
    _ ≤ ∑ _w ∈ Fintype.piFinset (fun p : P => range p.val), (1:ℝ) := by
      apply sum_le_sum
      intro w _
      split <;> first | rfl | positivity | linarith [Nat.cast_nonneg (α:=ℝ) (((W.filter (fun j => ∀ p : P, j%p.val ≠ w p)).card-1).choose K)]
    _ = _ := by simp



/- Integration of truncated sieve moments with a monotone prime cutoff. -/

open Finset MeasureTheory
open scoped Classical

theorem calibrated_prime_cutoff_monotone (h : ℕ → ℝ) :
    Monotone (fun t : ℝ => ((range (Nat.floor t + 1)).filter
      (fun q => q.Prime ∧ h q ≤ Real.log t)).sup id) := by
  intro s t st
  by_cases hs : 0 < s
  · apply Finset.sup_mono
    intro q hq
    obtain ⟨qr,prime,cut⟩ := mem_filter.mp hq
    refine mem_filter.mpr ⟨mem_range.mpr ?_,prime,cut.trans (Real.log_le_log hs st)⟩
    exact (mem_range.mp qr).trans_le (Nat.add_le_add_right (Nat.floor_mono st) 1)
  · have zero := Nat.floor_of_nonpos (not_lt.mp hs)
    simp [zero]

theorem cutoff_profile_integrable {z : ℝ → ℕ} (mono : Monotone z) (f : ℕ → ℝ)
    {a b : ℝ} (ab : a ≤ b) : IntervalIntegrable (fun t => f (z t)) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ab]
  apply Measure.integrableOn_of_bounded (M:=∑ n ∈ range (z b+1), ‖f n‖) measure_Ioc_lt_top.ne
    (((measurable_of_countable f).comp mono.measurable).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Set.Ioc a b) measurableSet_Ioc] with t ht
  exact single_le_sum (fun n _ => norm_nonneg (f n)) (mem_range.mpr (Nat.lt_succ_of_le (mono ht.2)))

theorem cutoff_moment_integral {z : ℝ → ℕ} (mono : Monotone z)
    (F : Finset ℕ → ℕ → ℝ) (y K : ℕ) {a b : ℝ} (ab : a ≤ b) :
    (∑ k ∈ range (K+1), (-1:ℝ)^k * ∑ S ∈ (Icc 1 y).powersetCard k, ∫ t in a..b, F S (z t)) =
      ∫ t in a..b, ∑ k ∈ range (K+1), (-1:ℝ)^k * ∑ S ∈ (Icc 1 y).powersetCard k, F S (z t) := by
  have each (k) : IntervalIntegrable (fun t => (-1:ℝ)^k * ∑ S ∈ (Icc 1 y).powersetCard k, F S (z t)) volume a b :=
    cutoff_profile_integrable mono (fun n => (-1:ℝ)^k * ∑ S ∈ (Icc 1 y).powersetCard k, F S n) ab
  rw [intervalIntegral.integral_finsetSum (fun k _ => each k)]
  apply sum_congr rfl
  intro k hk
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum (fun S _ => cutoff_profile_integrable mono (F S) ab)]

theorem cutoff_moment_upper {z : ℝ → ℕ} (mono : Monotone z)
    (F : Finset ℕ → ℕ → ℝ) (y K : ℕ) {x : ℝ} (hx : 0 ≤ x)
    (bd : ∀ n : ℕ, (∑ k ∈ range (K+1), (-1:ℝ)^k * ∑ S ∈ (Icc 1 y).powersetCard k, F S n) ≤ 1) :
    (∑ k ∈ range (K+1), (-1:ℝ)^k * ∑ S ∈ (Icc 1 y).powersetCard k, ∫ t in x..(2*x), F S (z t)) ≤ x := by
  have ab : x ≤ 2*x := by linarith
  rw [cutoff_moment_integral mono F y K ab]
  calc
    _ ≤ ∫ _t in x..(2*x), (1:ℝ) :=
      intervalIntegral.integral_mono_on ab (cutoff_profile_integrable mono
        (fun n => ∑ k ∈ range (K+1), (-1:ℝ)^k * ∑ S ∈ (Icc 1 y).powersetCard k, F S n) ab)
        intervalIntegrable_const (fun t _ => bd (z t))
    _ = _ := by simp; ring

/- Integrated decomposition and the calibrated model bound. -/

theorem residue_odd_split (P W : Finset ℕ) (pos : ∀ p ∈ P, 0<p) {K : ℕ} (odd : Odd K) :
    let A := Fintype.piFinset fun p : P => range p.val
    let count (w : P → ℕ) := (W.filter (fun j => ∀ p : P, j%p.val ≠ w p)).card
    (∑ k ∈ range (K+1), (-1:ℝ)^k * ∑ S ∈ W.powersetCard k,
      ∏ p ∈ P, (1 - ((S.image (fun j => j%p)).card : ℝ)/p)) =
    (((A.filter fun w => count w=0).card : ℝ)/A.card) -
      (∑ w ∈ A, (((count w-1).choose K):ℝ))/A.card := by
  classical
  intro A count
  rw [residue_odd_truncation P W pos odd,←sub_div]
  congr 1
  have split (w : P → ℕ) : (if count w=0 then (1:ℝ) else -(((count w-1).choose K):ℝ)) =
      (if count w=0 then (1:ℝ) else 0) - (((count w-1).choose K):ℝ) := by
    by_cases h : count w=0
    · simp [h,Nat.choose_eq_zero_of_lt odd.pos]
    · simp [h]
  change (∑ w ∈ A, if count w=0 then (1:ℝ) else -(((count w-1).choose K):ℝ)) = _
  simp_rw [split,sum_sub_distrib]
  congr 1
  rw [←sum_filter]
  simp

theorem integrated_model_decomposition {z : ℝ → ℕ} (mono : Monotone z) (x y K : ℕ) (odd : Odd K) :
    let P (n : ℕ) := (Icc 2 n).filter Nat.Prime
    let A (n : ℕ) := Fintype.piFinset fun p : P n => range p.val
    let count (n : ℕ) (w : P n → ℕ) := ((Icc 1 y).filter (fun j => ∀ p : P n, j%p.val ≠ w p)).card
    let empty (n : ℕ) := (((A n).filter fun w => count n w=0).card : ℝ)/(A n).card
    let penalty (n : ℕ) := (∑ w ∈ A n, (((count n w-1).choose K):ℝ))/(A n).card
    (∑ k ∈ range (K+1), (-1:ℝ)^k * ∑ S ∈ (Icc 1 y).powersetCard k,
      ∫ t in (x:ℝ)..(2*(x:ℝ)), ∏ p ∈ P (z t), (1-((S.image (fun j => j%p)).card : ℝ)/p)) =
    (∫ t in (x:ℝ)..(2*(x:ℝ)), empty (z t)) - (∫ t in (x:ℝ)..(2*(x:ℝ)), penalty (z t)) := by
  classical
  intro P A count empty penalty
  let F (S : Finset ℕ) (n : ℕ) := ∏ p ∈ P n, (1-((S.image (fun j => j%p)).card : ℝ)/p)
  have ab : (x:ℝ) ≤ 2*x := by linarith [Nat.cast_nonneg (α:=ℝ) x]
  rw [cutoff_moment_integral mono F y K ab]
  rw [← intervalIntegral.integral_sub (cutoff_profile_integrable mono empty ab) (cutoff_profile_integrable mono penalty ab)]
  apply intervalIntegral.integral_congr
  intro t _
  apply residue_odd_split (P (z t)) (Icc 1 y) _ odd
  exact fun p hp => (mem_filter.mp hp).2.pos

theorem model_moment_le_x (x y K : ℕ) (odd : Odd K) :
    let z (t : ℝ) := ((range (Nat.floor t + 1)).filter (fun q => q.Prime ∧
      (∏ p ∈ (Icc 2 q).filter Nat.Prime, (1-1/(p:ℝ)))⁻¹ ≤ Real.log t)).sup id
    (∑ k ∈ range (K+1), (-1:ℝ)^k * ∑ S ∈ (Icc 1 y).powersetCard k,
      ∫ t in (x:ℝ)..(2*(x:ℝ)), ∏ p ∈ (Icc 2 (z t)).filter Nat.Prime,
        (1-((S.image (fun j => j%p)).card : ℝ)/p)) ≤ (x:ℝ) := by
  classical
  intro z
  have mono : Monotone z := calibrated_prime_cutoff_monotone _
  apply cutoff_moment_upper mono (fun S n => ∏ p ∈ (Icc 2 n).filter Nat.Prime,
    (1-((S.image (fun j => j%p)).card : ℝ)/p)) y K (Nat.cast_nonneg x)
  intro n
  exact residue_odd_truncation_le_one _ _ (fun p hp => (mem_filter.mp hp).2.pos) odd




open Finset

/-- The odd Bonferroni polynomial evaluates exactly to a point mass at zero
minus the penalty from occupations exceeding the truncation order. -/
lemma odd_moment_exact {α : Type*} (s : Finset α) (a : α → ℕ) {K : ℕ} (hK : Odd K) :
    ∑ k ∈ range (K+1), (-1:ℝ)^k * ∑ m ∈ s, ((a m).choose k : ℝ) =
      ((s.filter fun m => a m = 0).card : ℝ) - ∑ m ∈ s, ((a m-1).choose K : ℝ) := by
  classical
  have point (b : ℕ) : ∑ k ∈ range (K+1), (-1:ℝ)^k * (b.choose k : ℝ) =
      (if b=0 then (1:ℝ) else 0) - ((b-1).choose K : ℝ) := by
    cases b with
    | zero =>
      rw [Finset.sum_range_succ']
      simp [Nat.choose_eq_zero_of_lt hK.pos]
    | succ b =>
      have alt : ∑ k ∈ range (K+1), (-1:ℝ)^k * ((b+1).choose k : ℝ) =
          (-1:ℝ)^K * (b.choose K : ℝ) := by
        exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n:=b) (m:=K))
      simpa [hK.neg_one_pow] using alt
  simp_rw [mul_sum]
  rw [sum_comm]
  simp_rw [point, sum_sub_distrib]
  congr 1
  simp

lemma occupation_penalty_layers {α : Type*} (s : Finset α) (a : α → ℕ) {K y : ℕ}
    (hK : 0 < K) (bound : ∀ m ∈ s, a m ≤ y) :
    ∑ m ∈ s, ((a m-1).choose K : ℝ) =
      ∑ j ∈ range y, (j.choose (K-1) : ℝ) * ((s.filter fun m => j+1<a m).card : ℝ) := by
  classical
  have hockey (q l : ℕ) : ∑ j ∈ range q, j.choose l = q.choose (l+1) := by
    induction q with
    | zero => simp
    | succ q ih => rw [sum_range_succ,ih,Nat.choose_succ_succ]; apply Nat.add_comm
  have single (m : α) (hm : m∈s) : ((a m-1).choose K : ℝ) =
      ∑ j ∈ range y, if j+1<a m then (j.choose (K-1):ℝ) else 0 := by
    rw [← sum_filter]
    have ranges : (range y).filter (fun j => j+1<a m) = range (a m-1) := by
      ext j
      simp only [mem_filter,mem_range]
      have := bound m hm
      omega
    rw [ranges]
    have h := hockey (a m-1) (K-1)
    rw [Nat.sub_add_cancel hK] at h
    exact_mod_cast h.symm
  rw [sum_congr rfl single, sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [←sum_filter]
  simp [mul_comm]

lemma actual_prime_moment_layers (x y K : ℕ) (hK : Odd K) :
    let s := Ioc x (2*x)
    let a (m : ℕ) := ((Icc 1 y).filter fun j => (m+j).Prime).card
    ∑ k ∈ range (K+1), (-1:ℝ)^k * ∑ m ∈ s, ((a m).choose k : ℝ) =
      ((s.filter fun m => a m = 0).card : ℝ) -
      ∑ j ∈ range y, (j.choose (K-1):ℝ) * ((s.filter fun m => j+1<a m).card : ℝ) := by
  intro s a
  rw [odd_moment_exact s a hK,occupation_penalty_layers s a hK.pos]
  intro m _
  exact (Finset.card_filter_le ..).trans (by simp [Nat.card_Icc])

/-- The gap after the n-th prime contributes exactly the starts between the
left prime and the next prime minus the window length, clipped to the x-block. -/
lemma empty_prime_starts_gap_sum (x y : ℕ) (hx : 2 ≤ x) :
    let p := Nat.nth Nat.Prime
    ((Ioc x (2*x)).filter fun m => ((Icc 1 y).filter fun j => (m+j).Prime).card=0).card =
      ∑ n ∈ range (Nat.count Nat.Prime (2*x+1)),
        (min (2*x+1) (p (n+1)-y) - max (x+1) (p n)) := by
  intro p
  let E := (Ioc x (2*x)).filter fun m => ((Icc 1 y).filter fun j => (m+j).Prime).card=0
  let f (m : ℕ) := Nat.count Nat.Prime (m+1)-1
  have inf := Nat.infinite_setOfPred_prime
  have pos (m : ℕ) (hm : 2 ≤ m) : 0 < Nat.count Nat.Prime (m+1) := by
    apply (Nat.lt_nth_iff_count_lt inf).mpr
    rw [Nat.nth_prime_zero_eq_two]; omega
  have toRange (m : ℕ) (hm : m∈E) : f m ∈ range (Nat.count Nat.Prime (2*x+1)) := by
    obtain ⟨mb, _⟩ := mem_filter.mp hm
    obtain ⟨ml,mu⟩ := mem_Ioc.mp mb
    have a := pos m (by omega)
    have b := Nat.count_monotone Nat.Prime (by omega : m+1 ≤ 2*x+1)
    dsimp [f]; exact mem_range.mpr (by omega)
  change E.card = _
  rw [card_eq_sum_card_fiberwise (f:=f) toRange]
  apply sum_congr rfl
  intro n _
  have fiber : E.filter (fun m => f m=n) = Ico (max (x+1) (p n)) (min (2*x+1) (p (n+1)-y)) := by
    ext m
    simp only [E,mem_filter,mem_Ioc,Finset.card_eq_zero,filter_eq_empty_iff,mem_Icc,mem_Ico,
      max_le_iff,lt_min_iff]
    constructor
    · rintro ⟨⟨⟨lx,ux⟩,free⟩,rank⟩
      have pc := pos m (by omega)
      have idx : Nat.count Nat.Prime (m+1) = n+1 := by dsimp [f] at rank; omega
      have lo : p n < m+1 := (Nat.lt_nth_iff_count_lt (p:=Nat.Prime) inf).mp (by omega)
      have hi : m+1 ≤ p (n+1) := (Nat.count_le_iff_le_nth inf).mp idx.le
      have ends : m+y < p (n+1) := by
        by_contra! h
        have bound : 1 ≤ p (n+1)-m ∧ p (n+1)-m ≤ y := by omega
        have prime := Nat.nth_mem_of_infinite inf (n+1)
        exact free bound (show Nat.Prime (m+(p (n+1)-m)) by rwa [show m+(p (n+1)-m)=p (n+1) by omega])
      exact ⟨⟨by omega,by omega⟩,by omega,by omega⟩
    · rintro ⟨⟨lx,lo⟩,ux,hi⟩
      have ends : m+y < p (n+1) := by omega
      have lower : n < Nat.count Nat.Prime (m+1) := (Nat.lt_nth_iff_count_lt inf).mpr (show p n < m+1 by omega)
      have upper : Nat.count Nat.Prime (m+1) ≤ n+1 := (Nat.count_le_iff_le_nth inf).mpr (show m+1 ≤ p (n+1) by omega)
      refine ⟨⟨⟨by omega,by omega⟩,?_⟩,by dsimp [f]; omega⟩
      intro j hj hp
      have z := Nat.le_nth_of_lt_nth_succ (p:=Nat.Prime) (k:=n) (a:=m+j)
        (show m+j < p (n+1) by omega) hp
      change m+j ≤ p n at z
      omega
  rw [fiber,Nat.card_Ico]

lemma prime_window_count_eq (m y : ℕ) :
    Nat.count Nat.Prime (m+y+1) = Nat.count Nat.Prime (m+1) +
      ((Icc 1 y).filter fun j => (m+j).Prime).card := by
  have eqs : ((range y).filter (fun j => (m+1+j).Prime)).image (·+1) =
      (Icc 1 y).filter (fun j => (m+j).Prime) := by
    ext j
    simp only [mem_image,mem_filter,mem_range,mem_Icc]
    constructor
    · rintro ⟨i,⟨iy,ip⟩,rfl⟩
      exact ⟨⟨by omega,by omega⟩,by simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using ip⟩
    · rintro ⟨⟨lo,hi⟩,prime⟩
      exact ⟨j-1,⟨by omega, by rwa [show m+1+(j-1)=m+j by omega]⟩,by omega⟩
  rw [show m+y+1=m+1+y by omega,Nat.count_add,Nat.count_eq_card_filter_range (p:=fun j => (m+1+j).Prime),
    ←eqs,Finset.card_image_of_injective _ (fun i j (e : i+1=j+1) => by omega)]

/-- The window contains at least t+1 primes exactly when the (t+1)-st prime
beyond the start lies at most y places ahead. Grouping by the preceding prime
counts each admissible start once, including windows crossing a dyadic boundary. -/
lemma prime_starts_tail_gap_sum (x y t : ℕ) (hx : 2 ≤ x) :
    let p := Nat.nth Nat.Prime
    ((Ioc x (2*x)).filter fun m => t<((Icc 1 y).filter fun j => (m+j).Prime).card).card =
      ∑ n ∈ range (Nat.count Nat.Prime (2*x+1)), (min (2*x+1) (p (n+1)) -
        max (max (x+1) (p n)) (p (n+t+1)-y)) := by
  intro p
  let E := (Ioc x (2*x)).filter fun m => t<((Icc 1 y).filter fun j => (m+j).Prime).card
  let f (m : ℕ) := Nat.count Nat.Prime (m+1)-1
  have inf := Nat.infinite_setOfPred_prime
  have pos (m : ℕ) (hm : 2 ≤ m) : 0 < Nat.count Nat.Prime (m+1) := by
    apply (Nat.lt_nth_iff_count_lt inf).mpr
    rw [Nat.nth_prime_zero_eq_two]; omega
  have toRange (m : ℕ) (hm : m∈E) : f m ∈ range (Nat.count Nat.Prime (2*x+1)) := by
    obtain ⟨mb, _⟩ := mem_filter.mp hm
    obtain ⟨ml,mu⟩ := mem_Ioc.mp mb
    have a := pos m (by omega)
    have b := Nat.count_monotone Nat.Prime (by omega : m+1 ≤ 2*x+1)
    dsimp [f]; exact mem_range.mpr (by omega)
  change E.card = _
  rw [card_eq_sum_card_fiberwise (f:=f) toRange]
  apply sum_congr rfl
  intro n _
  have fiber : E.filter (fun m => f m=n) = Ico (max (max (x+1) (p n)) (p (n+t+1)-y))
      (min (2*x+1) (p (n+1))) := by
    ext m
    have count := prime_window_count_eq m y
    simp only [E,mem_filter,mem_Ioc,mem_Ico,max_le_iff,lt_min_iff]
    constructor
    · rintro ⟨⟨⟨lx,ux⟩,occ⟩,rank⟩
      have pc := pos m (by omega)
      have idx : Nat.count Nat.Prime (m+1) = n+1 := by dsimp [f] at rank; omega
      have lo : p n < m+1 := (Nat.lt_nth_iff_count_lt (p:=Nat.Prime) inf).mp (by omega)
      have hi : m+1 ≤ p (n+1) := (Nat.count_le_iff_le_nth inf).mp idx.le
      have inWin : p (n+t+1) < m+y+1 := (Nat.lt_nth_iff_count_lt (p:=Nat.Prime) inf).mp (by omega)
      exact ⟨⟨⟨by omega,by omega⟩,by omega⟩,by omega,by omega⟩
    · rintro ⟨⟨⟨lx,lo⟩,win⟩,ux,hi⟩
      have lower : n < Nat.count Nat.Prime (m+1) := (Nat.lt_nth_iff_count_lt inf).mpr (show p n < m+1 by omega)
      have upper : Nat.count Nat.Prime (m+1) ≤ n+1 := (Nat.count_le_iff_le_nth inf).mpr (show m+1 ≤ p (n+1) by omega)
      have nth : n+t+1 < Nat.count Nat.Prime (m+y+1) := (Nat.lt_nth_iff_count_lt inf).mpr
        (show p (n+t+1) < m+y+1 by omega)
      exact ⟨⟨⟨by omega,by omega⟩,by omega⟩,by dsimp [f]; omega⟩
  rw [fiber,Nat.card_Ico]

/-- Upper bound for the deficit of empty prime windows against the random sieve. -/
def H1 : Prop :=
  let P (n : ℕ) := (Icc 2 n).filter Nat.Prime
  let z (t : ℝ) := ((range (Nat.floor t + 1)).filter (fun q => q.Prime ∧
    (∏ p ∈ P q, (1-1/(p:ℝ)))⁻¹ ≤ Real.log t)).sup id
  let A (n : ℕ) := Fintype.piFinset fun p : P n => range p.val
  let count (y n : ℕ) (w : P n → ℕ) := ((Icc 1 y).filter (fun j => ∀ p : P n, j%p.val ≠ w p)).card
  let Z (x y : ℕ) := ∫ t in (x:ℝ)..(2*(x:ℝ)),
    (((A (z t)).filter fun w => count y (z t) w=0).card : ℝ)/(A (z t)).card
  let V (x y K : ℕ) := ∫ t in (x:ℝ)..(2*(x:ℝ)),
    (∑ w ∈ A (z t), (((count y (z t) w-1).choose K):ℝ))/(A (z t)).card
  let p := Nat.nth Nat.Prime
  let G (x y : ℕ) : ℝ := ((∑ n ∈ range (Nat.count Nat.Prime (2*x+1)),
    (min (2*x+1) (p (n+1)-y) - max (x+1) (p n)) : ℕ) : ℝ)
  ∀ c : ℝ, 0<c → c<2*Real.exp (-Real.eulerMascheroniConstant) → ∀ d : ℝ, 0<d → d<1 →
    ∀ D : ℕ, 0<D → ∃ N : ℕ, ∀ x y K : ℕ, N≤x → 3≤x →
    y = Nat.ceil (c*(Real.log (2*(x:ℝ)))^2) →
    K = 2*Nat.ceil ((D:ℝ)*(y:ℝ)/Real.log (x:ℝ))+1 → (x:ℝ)^d < Z x y - V x y K →
    Z x y - G x y ≤ (x:ℝ)^d/2

/-- Upper bound for the excess weighted tail of overcrowded prime windows. -/
def H2 : Prop :=
  let P (n : ℕ) := (Icc 2 n).filter Nat.Prime
  let z (t : ℝ) := ((range (Nat.floor t + 1)).filter (fun q => q.Prime ∧
    (∏ p ∈ P q, (1-1/(p:ℝ)))⁻¹ ≤ Real.log t)).sup id
  let A (n : ℕ) := Fintype.piFinset fun p : P n => range p.val
  let count (y n : ℕ) (w : P n → ℕ) := ((Icc 1 y).filter (fun j => ∀ p : P n, j%p.val ≠ w p)).card
  let Z (x y : ℕ) := ∫ t in (x:ℝ)..(2*(x:ℝ)),
    (((A (z t)).filter fun w => count y (z t) w=0).card : ℝ)/(A (z t)).card
  let V (x y K : ℕ) := ∫ t in (x:ℝ)..(2*(x:ℝ)),
    (∑ w ∈ A (z t), (((count y (z t) w-1).choose K):ℝ))/(A (z t)).card
  let p := Nat.nth Nat.Prime
  let T (x y K : ℕ) : ℝ := ∑ j ∈ range y, (j.choose (K-1):ℝ) *
    ((∑ n ∈ range (Nat.count Nat.Prime (2*x+1)), (min (2*x+1) (p (n+1)) -
      max (max (x+1) (p n)) (p (n+(j+1)+1)-y)) : ℕ) : ℝ)
  ∀ c : ℝ, 0<c → c<2*Real.exp (-Real.eulerMascheroniConstant) → ∀ d : ℝ, 0<d → d<1 →
    ∀ D : ℕ, 0<D → ∃ N : ℕ, ∀ x y K : ℕ, N≤x → 3≤x →
    y = Nat.ceil (c*(Real.log (2*(x:ℝ)))^2) →
    K = 2*Nat.ceil ((D:ℝ)*(y:ℝ)/Real.log (x:ℝ))+1 → (x:ℝ)^d < Z x y - V x y K →
    T x y K - V x y K ≤ (x:ℝ)^d/2

theorem main : H1 → H2 → OMA.R_CramerConjecture_cramer_conjecture_variants_granville_R1.H2 := by
  classical
  intro hgap htail c hc hc' d hd D hD
  let P (n : ℕ) := (Icc 2 n).filter Nat.Prime
  let z (t : ℝ) := ((range (Nat.floor t + 1)).filter (fun q => q.Prime ∧
    (∏ p ∈ P q, (1-1/(p:ℝ)))⁻¹ ≤ Real.log t)).sup id
  let A (n : ℕ) := Fintype.piFinset fun p : P n => range p.val
  let count (y n : ℕ) (w : P n → ℕ) := ((Icc 1 y).filter (fun j => ∀ p : P n, j%p.val ≠ w p)).card
  let Z (x y : ℕ) := ∫ t in (x:ℝ)..(2*(x:ℝ)),
    (((A (z t)).filter fun w => count y (z t) w=0).card : ℝ)/(A (z t)).card
  let V (x y K : ℕ) := ∫ t in (x:ℝ)..(2*(x:ℝ)),
    (∑ w ∈ A (z t), (((count y (z t) w-1).choose K):ℝ))/(A (z t)).card
  let p := Nat.nth Nat.Prime
  let G (x y : ℕ) : ℝ := ((∑ n ∈ range (Nat.count Nat.Prime (2*x+1)),
    (min (2*x+1) (p (n+1)-y) - max (x+1) (p n)) : ℕ) : ℝ)
  let T (x y K : ℕ) : ℝ := ∑ j ∈ range y, (j.choose (K-1):ℝ) *
    ((∑ n ∈ range (Nat.count Nat.Prime (2*x+1)), (min (2*x+1) (p (n+1)) -
      max (max (x+1) (p n)) (p (n+(j+1)+1)-y)) : ℕ) : ℝ)
  let E (x y k : ℕ) := ∑ S ∈ (Icc 1 y).powersetCard k,
    ∫ t in (x:ℝ)..(2*(x:ℝ)), ∏ p ∈ P (z t), (1-((S.image (fun j => j%p)).card : ℝ)/p)
  by_cases small : d < 1
  · obtain ⟨N,hN⟩ := hgap c hc hc' d hd small D hD
    obtain ⟨M,hM⟩ := htail c hc hc' d hd small D hD
    refine ⟨max N M, ?_⟩
    intro x y K late hx hy hK margin
    have odd : Odd K := ⟨_,hK⟩
    have model : (∑ k ∈ range (K+1), (-1:ℝ)^k * E x y k) = Z x y - V x y K :=
      integrated_model_decomposition (z:=z) (calibrated_prime_cutoff_monotone _) x y K odd
    have test : (x:ℝ)^d < Z x y - V x y K := margin.trans_eq model
    have g : Z x y - G x y ≤ (x:ℝ)^d/2 := hN x y K ((le_max_left ..).trans late) hx hy hK test
    have u : T x y K - V x y K ≤ (x:ℝ)^d/2 := hM x y K ((le_max_right ..).trans late) hx hy hK test
    have actual := actual_prime_moment_layers x y K odd
    dsimp only at actual
    rw [empty_prime_starts_gap_sum x y (by omega)] at actual
    simp_rw [prime_starts_tail_gap_sum x y _ (by omega : 2 ≤ x)] at actual
    change _ = G x y - T x y K at actual
    simp_rw [mul_sub,Finset.sum_sub_distrib]
    linarith only [model,actual,g,u]
  · refine ⟨0, ?_⟩
    intro x y K _ hx _ hK margin
    have cap : (∑ k ∈ range (K+1), (-1:ℝ)^k * E x y k) ≤ (x:ℝ) := model_moment_le_x x y K ⟨_,hK⟩
    have pow : (x:ℝ) ≤ (x:ℝ)^d := by
      simpa using Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ x by exact_mod_cast (show 1 ≤ x by omega)) (le_of_not_gt small)
    exact ((not_lt_of_ge (cap.trans pow)) margin).elim

end OMA.R_CramerConjecture_cramer_conjecture_variants_granville_R1_H2_R1
