import OMAReductions.R_erdos_892_R1

-- Attribution retained from the preceding proof on main.
-- Credit: @YevhenDiachenko0
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/erdos-892.lean (author @shubhamphal)

-- Shorter proof by sparse prime labels.
-- Credit: @JohannesDav

namespace Erdos892

/-- Reflecting gcd equality only needs one recoverable prime label per image. -/
theorem reflect_gcd {ι : Type*} (b m : ℕ → ℕ) (d : ℕ → ι) (value q : ι → ℕ)
    (split : ∀ n, value (d n) * m n = b n)
    (prime : ∀ i, (q i).Prime) (inj : Function.Injective q)
    (fresh : ∀ i n, ¬ q i ∣ m n)
    {x y z : ℕ}
    (h : Nat.gcd (q (d x) * m x) (q (d y) * m y) = q (d z) * m z) :
    Nat.gcd (b x) (b y) = b z := by
  have recover (t : ℕ) (ht : q (d z) ∣ q (d t) * m t) : d z = d t := by
    have hd := ((prime _).dvd_mul.mp ht).resolve_right (fresh _ _)
    exact inj ((Nat.prime_dvd_prime_iff_eq (prime _) (prime _)).mp hd)
  have hz : q (d z) ∣ Nat.gcd (q (d x) * m x) (q (d y) * m y) := by
    rw [h]; exact dvd_mul_right _ _
  have hx := recover x (hz.trans (Nat.gcd_dvd_left ..))
  have hy := recover y (hz.trans (Nat.gcd_dvd_right ..))
  rw [← hx, ← hy, Nat.gcd_mul_left] at h
  have hm : Nat.gcd (m x) (m y) = m z := by
    exact Nat.eq_of_mul_eq_mul_left (prime _).pos h
  calc
    Nat.gcd (b x) (b y) = Nat.gcd (value (d x) * m x) (value (d y) * m y) := by rw [split, split]
    _ = value (d z) * m z := by rw [← hx, ← hy, Nat.gcd_mul_left, hm]
    _ = b z := split z

/-- Once the bounded supply of labels is given, the encoding is squarefree and
injective, preserves the size bound, and reflects both divisibility and gcd equality. -/
theorem squarefree_encoding {ι : Type*} (b m : ℕ → ℕ) (d : ℕ → ι) (value q : ι → ℕ) (C : ℕ)
    (hb : Function.Injective b) (split : ∀ n, value (d n) * m n = b n)
    (squarefree : ∀ n, Squarefree (m n))
    (prime : ∀ i, (q i).Prime) (inj : Function.Injective q)
    (fresh : ∀ i n, ¬ q i ∣ m n)
    (small : ∀ n, q (d n) ≤ C * value (d n)) :
    ∃ F : ℕ → ℕ, Function.Injective F ∧
      (∀ n, Squarefree (F n) ∧ F n ≤ C * b n) ∧
      (∀ x y, F x ∣ F y → b x ∣ b y) ∧
      ∀ x y z, Nat.gcd (F x) (F y) = F z → Nat.gcd (b x) (b y) = b z := by
  let F (n : ℕ) := q (d n) * m n
  have reflects {x y : ℕ} (h : F x ∣ F y) : b x ∣ b y := by
    have hp : q (d x) ∣ F y := (dvd_mul_right _ _).trans h
    have hq := ((prime _).dvd_mul.mp hp).resolve_right (fresh _ _)
    have hd := inj ((Nat.prime_dvd_prime_iff_eq (prime _) (prime _)).mp hq)
    change q (d x) * m x ∣ q (d y) * m y at h
    rw [hd] at h
    have hm := Nat.dvd_of_mul_dvd_mul_left (prime _).pos h
    rw [← split x, ← split y, hd]
    exact Nat.mul_dvd_mul_left _ hm
  refine ⟨F, ?_, ?_, fun _ _ => reflects, fun _ _ _ => reflect_gcd b m d value q split prime inj fresh⟩
  · intro x y h
    exact hb (Nat.dvd_antisymm (reflects (dvd_of_eq h)) (reflects (dvd_of_eq h.symm)))
  · intro n
    constructor
    · exact (Nat.squarefree_mul ((prime _).coprime_iff_not_dvd.mpr (fresh _ _))).mpr
        ⟨(prime _).prime.squarefree, squarefree n⟩
    · calc
        F n ≤ (C * value (d n)) * m n := Nat.mul_le_mul_right _ (small n)
        _ = C * b n := by rw [Nat.mul_assoc, split]

/-- Sorting an injective encoding preserves a pointwise bound by a monotone sequence. -/
theorem sort_encoding (F B : ℕ → ℕ) (hF : Function.Injective F)
    (hB : Monotone B) (hbound : ∀ n, F n ≤ B n) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ Set.range s = Set.range F ∧ ∀ n, s n ≤ B n := by
  classical
  let p : ℕ → Prop := fun a => a ∈ Set.range F
  have infinite : (Set.ofPred p).Infinite := Set.infinite_range_of_injective hF
  refine ⟨Nat.nth p, Nat.nth_strictMono infinite, Nat.range_nth_of_infinite infinite, ?_⟩
  intro n
  by_contra! h
  have sub : (Finset.range (n + 1)).image F ⊆
      (Finset.range (Nat.nth p n)).filter p := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (((hbound i).trans (hB hi')).trans_lt h), ⟨i, rfl⟩⟩
  have counts := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ hF, Finset.card_range,
    ← Nat.count_eq_card_filter_range, Nat.count_nth_of_infinite infinite] at counts
  omega

/-- Prime labels and sorting reduce the input to a squarefree sequence while
preserving the distinct-index gcd obstruction. -/
theorem sorted_squarefree_encoding {ι : Type*} (b m : ℕ → ℕ) (d : ℕ → ι) (value q : ι → ℕ) (C : ℕ)
    (hb : StrictMono b)
    (noGcd : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → Nat.gcd (b i) (b j) ≠ b k)
    (split : ∀ n, value (d n) * m n = b n)
    (squarefree : ∀ n, Squarefree (m n))
    (prime : ∀ i, (q i).Prime) (inj : Function.Injective q)
    (fresh : ∀ i n, ¬ q i ∣ m n)
    (small : ∀ n, q (d n) ≤ C * value (d n)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧
      (∀ n, 0 < s n ∧ Squarefree (s n) ∧ s n ≤ C * b n) ∧
      ∀ i j k, i ≠ j → i ≠ k → j ≠ k → Nat.gcd (s i) (s j) ≠ s k := by
  obtain ⟨F, hF, Fbounds, _, Fgcd⟩ :=
    squarefree_encoding b m d value q C hb.injective split squarefree prime inj fresh small
  obtain ⟨s, hs, hrange, hbound⟩ :=
    sort_encoding F (fun n => C * b n) hF
      (fun _ _ h => Nat.mul_le_mul_left C (hb.monotone h)) (fun n => (Fbounds n).2)
  have represent (i : ℕ) : ∃ x, F x = s i := by
    have hi : s i ∈ Set.range s := ⟨i, rfl⟩
    rw [hrange] at hi
    exact hi
  refine ⟨s, hs, ?_, ?_⟩
  · intro i
    obtain ⟨x, hx⟩ := represent i
    have hsq : Squarefree (s i) := hx ▸ (Fbounds x).1
    exact ⟨Nat.pos_of_ne_zero hsq.ne_zero, hsq, hbound i⟩
  · intro i j k hij hik hjk h
    obtain ⟨x, hx⟩ := represent i
    obtain ⟨y, hy⟩ := represent j
    obtain ⟨z, hz⟩ := represent k
    have distinct {a b u v : ℕ} (hab : a ≠ b) (ha : F u = s a) (hb : F v = s b) :
        u ≠ v := fun huv => hab (hs.injective (ha.symm.trans (huv ▸ hb)))
    exact noGcd x y z (distinct hij hx hy) (distinct hik hx hz) (distinct hjk hy hz)
      (Fgcd x y z (by simpa only [hx, hy, hz] using h))

end Erdos892

namespace Erdos892

/-- A counting bound assigns distinct labels to the members of the thin set.
The index of an element is the number of members strictly below it. -/
theorem bounded_labels (D P : ℕ → Prop) [DecidablePred D] [DecidablePred P]
    (infinite : (Set.ofPred P).Infinite) (C : ℕ)
    (countBound : ∀ d, D d → Nat.count D d < Nat.count P (C * d + 1)) :
    ∃ label : {d // D d} → ℕ, Function.Injective label ∧
      ∀ d, P (label d) ∧ label d ≤ C * d.val := by
  let label (d : {d // D d}) := Nat.nth P (Nat.count D d.val)
  refine ⟨label, ?_, fun d => ⟨Nat.nth_mem_of_infinite infinite _, ?_⟩⟩
  · intro x y h
    have ranks := Nat.nth_injective infinite h
    apply Subtype.ext
    rw [← Nat.nth_count x.property, ← Nat.nth_count y.property, ranks]
  · exact Nat.lt_succ_iff.mp (Nat.nth_lt_of_lt_count (countBound d.val d.property))

/-- An exponent of at least two is the sum of an even exponent and at most one cube. -/
private theorem split_exponent {e : ℕ} (he : 2 ≤ e) :
    2 * ((e - 3 * (e % 2)) / 2) + 3 * (e % 2) = e := by
  omega

/-- A product of prime powers with exponents at least two is a square times a cube.
This lets the counting argument sum over two independent integer variables. -/
theorem square_cube_product (S : Finset ℕ) (e : ℕ → ℕ)
    (h : ∀ p ∈ S, 2 ≤ e p) :
    ∃ u v : ℕ, (∏ p ∈ S, p ^ e p) = u ^ 2 * v ^ 3 := by
  let a (p : ℕ) := (e p - 3 * (e p % 2)) / 2
  let b (p : ℕ) := e p % 2
  refine ⟨∏ p ∈ S, p ^ a p, ∏ p ∈ S, p ^ b p, ?_⟩
  rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  rw [← pow_mul, ← pow_mul, ← pow_add]
  congr 1
  rw [mul_comm (a p), mul_comm (b p)]
  exact (split_exponent (h p hp)).symm

/-- Factor a positive integer into its label-prime part, its remaining prime
powers of exponent at least two, and a squarefree cofactor avoiding the labels. -/
theorem split_for_labels (P : ℕ → Prop) [DecidablePred P] {n : ℕ} (hn : n ≠ 0) :
    ∃ a u v m : ℕ, a * (u ^ 2 * v ^ 3) * m = n ∧ Squarefree m ∧
      (∀ p, p.Prime → p ∣ a → P p) ∧
      (∀ p, p.Prime → P p → ¬ p ∣ m) := by
  let A := n.primeFactors.filter P
  let T := n.primeFactors.filter (fun p => ¬ P p)
  let B := T.filter (fun p => 2 ≤ n.factorization p)
  let M := T.filter (fun p => ¬ 2 ≤ n.factorization p)
  let a := ∏ p ∈ A, p ^ n.factorization p
  let m := ∏ p ∈ M, p
  obtain ⟨u, v, huv⟩ := square_cube_product B n.factorization
    (fun _ hp => (Finset.mem_filter.mp hp).2)
  have memM {p : ℕ} (hp : p ∈ M) : p ∈ n.primeFactors ∧ ¬ P p ∧ n.factorization p = 1 := by
    obtain ⟨ht, he⟩ := Finset.mem_filter.mp hp
    obtain ⟨hnp, hP⟩ := Finset.mem_filter.mp ht
    have hpos := (Nat.prime_of_mem_primeFactors hnp).factorization_pos_of_dvd hn
      (Nat.dvd_of_mem_primeFactors hnp)
    exact ⟨hnp, hP, by omega⟩
  refine ⟨a, u, v, m, ?_, ?_, ?_, ?_⟩
  · have hm : m = ∏ p ∈ M, p ^ n.factorization p := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [(memM hp).2.2, pow_one]
    rw [← huv, hm, mul_assoc]
    change (∏ p ∈ A, p ^ n.factorization p) *
      ((∏ p ∈ B, p ^ n.factorization p) * (∏ p ∈ M, p ^ n.factorization p)) = n
    unfold B M
    rw [Finset.prod_filter_mul_prod_filter_not]
    unfold A T
    rw [Finset.prod_filter_mul_prod_filter_not, ← Nat.prod_primeFactors_pow_factorization hn]
  · apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro p hp q hq hpq
      have pp := Nat.prime_of_mem_primeFactors (memM hp).1
      have pq := Nat.prime_of_mem_primeFactors (memM hq).1
      exact Nat.coprime_iff_isRelPrime.mp
        (pp.coprime_iff_not_dvd.mpr fun hd => hpq ((Nat.prime_dvd_prime_iff_eq pp pq).mp hd))
    · exact fun p hp => (Nat.prime_of_mem_primeFactors (memM hp).1).prime.squarefree
  · intro p pp hd
    obtain ⟨q, hq, hdq⟩ := (pp.prime.dvd_finsetProd_iff _).mp hd
    obtain ⟨hq', hpq⟩ := Finset.mem_filter.mp hq
    have eq := (Nat.prime_dvd_prime_iff_eq pp (Nat.prime_of_mem_primeFactors hq')).mp
      (pp.dvd_of_dvd_pow hdq)
    exact eq.symm ▸ hpq
  · intro p pp hp hd
    obtain ⟨q, hq, hdq⟩ := (pp.prime.dvd_finsetProd_iff id).mp hd
    have eq := (Nat.prime_dvd_prime_iff_eq pp (Nat.prime_of_mem_primeFactors (memM hq).1)).mp hdq
    exact (memM hq).2.1 (eq ▸ hp)

/-- The possible parts of an input that must be replaced by a label. -/
def LabelCore (P : ℕ → Prop) (d : ℕ) : Prop :=
  0 < d ∧ ∃ a u v : ℕ, d = a * (u ^ 2 * v ^ 3) ∧
    ∀ p, p.Prime → p ∣ a → P p

/-- The square-cube factors have finite total weight at exponent −3/4.
Selecting one representing pair for each integer avoids any uniqueness assumption. -/
theorem summable_square_cube_weight :
    Summable (fun t : {n : ℕ // ∃ u v : ℕ, n = u ^ 2 * v ^ 3} =>
      (t.val : ℝ) ^ (-(3 / 4 : ℝ))) := by
  classical
  choose u v huv using
    (fun t : {n : ℕ // ∃ u v : ℕ, n = u ^ 2 * v ^ 3} => t.property)
  let pair t := (u t, v t)
  have injective : Function.Injective pair := by
    intro x y h
    have hu : u x = u y := congrArg Prod.fst h
    have hv : v x = v y := congrArg Prod.snd h
    apply Subtype.ext
    rw [huv x, huv y, hu, hv]
  have h₂ : Summable (fun n : ℕ => (n : ℝ) ^ (-(3 / 2 : ℝ))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have h₃ : Summable (fun n : ℕ => (n : ℝ) ^ (-(9 / 4 : ℝ))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have weights := h₂.mul_of_nonneg h₃ (fun _ => by positivity) (fun _ => by positivity)
  apply (weights.comp_injective injective).congr
  intro t
  change (u t : ℝ) ^ (-(3 / 2 : ℝ)) * (v t : ℝ) ^ (-(9 / 4 : ℝ)) =
    (t.val : ℝ) ^ (-(3 / 4 : ℝ))
  rw [huv t, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  · rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num

/-- To make the squarefree reduction unconditional, it suffices to prove
the indicated comparison of counting functions for a set of primes. -/
theorem squarefree_reduction_of_count (P : ℕ → Prop) [DecidablePred P]
    [DecidablePred (LabelCore P)] (C : ℕ)
    (infinite : (Set.ofPred P).Infinite) (prime : ∀ p, P p → p.Prime)
    (countBound : ∀ d, LabelCore P d → Nat.count (LabelCore P) d < Nat.count P (C * d + 1))
    (b : ℕ → ℕ) (hb : StrictMono b) (pos : ∀ n, 0 < b n)
    (noGcd : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → Nat.gcd (b i) (b j) ≠ b k) :
    ∃ s : ℕ → ℕ, StrictMono s ∧
      (∀ n, 0 < s n ∧ Squarefree (s n) ∧ s n ≤ C * b n) ∧
      ∀ i j k, i ≠ j → i ≠ k → j ≠ k → Nat.gcd (s i) (s j) ≠ s k := by
  choose a u v m split sq allowed fresh using
    fun n => split_for_labels P (pos n).ne'
  let d (n : ℕ) : {d // LabelCore P d} := ⟨a n * (u n ^ 2 * v n ^ 3), by
    refine ⟨Nat.pos_of_ne_zero ?_, a n, u n, v n, rfl, allowed n⟩
    intro h
    have eq := split n
    rw [h, zero_mul] at eq
    exact (pos n).ne' eq.symm⟩
  obtain ⟨q, inj, hq⟩ := bounded_labels (LabelCore P) P infinite C countBound
  exact sorted_squarefree_encoding b m d Subtype.val q C hb noGcd split sq
    (fun i => prime _ (hq i).1) inj (fun i n => fresh n _ (prime _ (hq i).1) (hq i).1)
    (fun n => (hq (d n)).2)

end Erdos892

namespace Erdos892

open Finset
open scoped Classical

/-- The positive integers representable as a product of a member of each set. -/
def PositiveProducts (A T : ℕ → Prop) (n : ℕ) : Prop :=
  0 < n ∧ ∃ a t : ℕ, A a ∧ T t ∧ n = a * t

/-- Count a union of multiplication fibers, allowing overlaps between fibers.
The cutoff is inclusive throughout. -/
theorem count_products_le (A T : ℕ → Prop) [DecidablePred A] [DecidablePred T]
    [DecidablePred (PositiveProducts A T)] (x : ℕ) :
    Nat.count (PositiveProducts A T) (x + 1) ≤
      ∑ t ∈ (Icc 1 x).filter T, Nat.count A (x / t + 1) := by
  let terms := (Icc 1 x).filter T
  let fiber (t : ℕ) := ((range (x / t + 1)).filter A).image (fun a => a * t)
  have cover : ((range (x + 1)).filter (PositiveProducts A T)) ⊆ terms.biUnion fiber := by
    intro n hn
    obtain ⟨hnx, hn, a, t, ha, ht, rfl⟩ := mem_filter.mp hn
    have hx := Nat.le_of_lt_succ (mem_range.mp hnx)
    have ha' := Nat.pos_of_mul_pos_right hn
    have ht' := Nat.pos_of_mul_pos_left hn
    have hax : a ≤ x / t := (Nat.le_div_iff_mul_le ht').mpr hx
    have htx : t ≤ x := (Nat.le_mul_of_pos_left t ha').trans hx
    exact mem_biUnion.mpr ⟨t, mem_filter.mpr ⟨mem_Icc.mpr ⟨ht', htx⟩, ht⟩,
      mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hax), ha⟩, rfl⟩⟩
  rw [Nat.count_eq_card_filter_range]
  calc
    _ ≤ (terms.biUnion fiber).card := card_le_card cover
    _ ≤ ∑ t ∈ terms, (fiber t).card := card_biUnion_le
    _ ≤ _ := sum_le_sum fun t _ => by
      rw [Nat.count_eq_card_filter_range]
      exact card_image_le

/-- A positive integer is smooth over a set if each of its prime divisors is in the set. -/
def SmoothOver (P : ℕ → Prop) (a : ℕ) : Prop :=
  0 < a ∧ ∀ p, p.Prime → p ∣ a → P p

/-- The core count is bounded by the convolution of the smooth count with the
indicator of positive squares times cubes. -/
theorem count_core_le (P : ℕ → Prop) (x : ℕ) :
    Nat.count (LabelCore P) (x + 1) ≤
      ∑ t ∈ (Icc 1 x).filter (fun t => ∃ u v : ℕ, t = u ^ 2 * v ^ 3),
        Nat.count (SmoothOver P) (x / t + 1) := by
  classical
  let T (t : ℕ) := ∃ u v : ℕ, t = u ^ 2 * v ^ 3
  have eq : LabelCore P = PositiveProducts (SmoothOver P) T := by
    funext n
    apply propext
    constructor
    · rintro ⟨hn, a, u, v, heq, ha⟩
      exact ⟨hn, a, u ^ 2 * v ^ 3, ⟨Nat.pos_of_mul_pos_right (heq ▸ hn), ha⟩,
        ⟨u, v, rfl⟩, heq⟩
    · rintro ⟨hn, a, t, ⟨_, ha⟩, ⟨u, v, rfl⟩, heq⟩
      exact ⟨hn, a, u, v, heq, ha⟩
  convert count_products_le (SmoothOver P) T x using 1
  simp only [Nat.count_eq_card_filter_range, eq]

private theorem scaled_log_bound (x t K : ℝ) (hx : 1 ≤ x) (ht : 1 ≤ t)
    (hK : 0 ≤ K) (h : t ^ 2 ≤ x) :
    K * (x / t) / (Real.log (2 * (x / t))) ^ 2 ≤
      (4 * K * x / (Real.log (2 * x)) ^ 2) * t⁻¹ := by
  have xPos : 0 < x := by linarith
  have tPos : 0 < t := by linarith
  have logPos : 0 < Real.log (2 * x) := Real.log_pos (by linarith)
  have htLog := Real.log_le_log (sq_pos_of_pos tPos) h
  rw [Real.log_pow] at htLog
  norm_num at htLog
  have logRel : Real.log (2 * x) ≤ 2 * Real.log (2 * (x / t)) := by
    rw [Real.log_mul (by norm_num) xPos.ne',
      Real.log_mul (by norm_num) (div_pos xPos tPos).ne', Real.log_div xPos.ne' tPos.ne']
    linarith [Real.log_pos (show (1 : ℝ) < 2 by norm_num)]
  have logTermPos : 0 < Real.log (2 * (x / t)) := by linarith
  have sqRel : Real.log (2 * x) ^ 2 ≤ 4 * Real.log (2 * (x / t)) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr logRel)
      (show 0 ≤ 2 * Real.log (2 * (x / t)) + Real.log (2 * x) by positivity)]
  rw [div_eq_mul_inv, div_mul_eq_mul_div]
  apply (div_le_div_iff₀ (sq_pos_of_pos logTermPos) (sq_pos_of_pos logPos)).mpr
  convert mul_le_mul_of_nonneg_left sqRel (show 0 ≤ K * x * t⁻¹ by positivity)
    using 1 <;> ring

private theorem weight_bound (x t K N : ℝ) (hx : 1 ≤ x) (ht : 1 ≤ t)
    (hK : 0 ≤ K) (trivial : N ≤ x / t)
    (smooth : N ≤ K * (x / t) / (Real.log (2 * (x / t))) ^ 2) :
    N ≤ (4 * K * x / (Real.log (2 * x)) ^ 2 + x ^ (7 / 8 : ℝ)) *
      t ^ (-(3 / 4 : ℝ)) := by
  have xPos : 0 < x := by linarith
  have tPos : 0 < t := by linarith
  have sumNonneg : 0 ≤ 4 * K * x / (Real.log (2 * x)) ^ 2 := by positivity
  by_cases h : t ^ 2 ≤ x
  · have hrecip : t⁻¹ ≤ t ^ (-(3 / 4 : ℝ)) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
    calc
      N ≤ K * (x / t) / (Real.log (2 * (x / t))) ^ 2 := smooth
      _ ≤ (4 * K * x / (Real.log (2 * x)) ^ 2) * t⁻¹ := scaled_log_bound x t K hx ht hK h
      _ ≤ _ := by
        gcongr
        exact le_add_of_nonneg_right (by positivity)
  · have hpow : t ^ (-(1 / 4 : ℝ)) ≤ x ^ (-(1 / 8 : ℝ)) := by
      have e := Real.rpow_le_rpow_of_nonpos xPos (le_of_not_ge h)
        (show -(1 / 8 : ℝ) ≤ 0 by norm_num)
      rw [← Real.rpow_natCast, ← Real.rpow_mul tPos.le] at e
      norm_num at e ⊢
      exact e
    calc
      N ≤ x / t := trivial
      _ = x * t ^ (-(1 / 4 : ℝ)) * t ^ (-(3 / 4 : ℝ)) := by
        rw [mul_assoc, ← Real.rpow_add tPos,
          show -(1 / 4 : ℝ) + -(3 / 4 : ℝ) = -1 by norm_num,
          Real.rpow_neg_one, div_eq_mul_inv]
      _ ≤ x * x ^ (-(1 / 8 : ℝ)) * t ^ (-(3 / 4 : ℝ)) := by gcongr
      _ = x ^ (7 / 8 : ℝ) * t ^ (-(3 / 4 : ℝ)) := by
        congr 1
        rw [mul_comm x, ← Real.rpow_add_one xPos.ne']
        norm_num
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left sumNonneg

/-- The smooth-number estimate passes to cores with only the stated
lower-order error. The constant is the total weight of the square-cube factors. -/
theorem core_count_bound (P : ℕ → Prop) (K : ℝ) (hK : 0 ≤ K)
    (smooth : ∀ y : ℝ, 1 ≤ y →
      (Nat.count (SmoothOver P) (⌊y⌋₊ + 1) : ℝ) ≤ K * y / (Real.log (2 * y)) ^ 2)
    (x : ℕ) (hx : 1 ≤ x) :
    (Nat.count (LabelCore P) (x + 1) : ℝ) ≤
      (4 * K * (x : ℝ) / (Real.log (2 * (x : ℝ))) ^ 2 + (x : ℝ) ^ (7 / 8 : ℝ)) *
        (∑' t : {n : ℕ // ∃ u v : ℕ, n = u ^ 2 * v ^ 3},
          (t.val : ℝ) ^ (-(3 / 4 : ℝ))) := by
  classical
  let T := (Icc 1 x).filter (fun t => ∃ u v : ℕ, t = u ^ 2 * v ^ 3)
  let D := 4 * K * (x : ℝ) / (Real.log (2 * (x : ℝ))) ^ 2 + (x : ℝ) ^ (7 / 8 : ℝ)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have bound (t : ℕ) (ht : t ∈ T) :
      (Nat.count (SmoothOver P) (x / t + 1) : ℝ) ≤
        D * (t : ℝ) ^ (-(3 / 4 : ℝ)) := by
    obtain ⟨ht₁, htx⟩ := mem_Icc.mp (mem_filter.mp ht).1
    have ht₀ : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
    have htx' : (t : ℝ) ≤ x := by exact_mod_cast htx
    have smooth' := smooth ((x : ℝ) / t) ((one_le_div ht₀).mpr htx')
    rw [Nat.floor_div_natCast, Nat.floor_natCast] at smooth'
    apply weight_bound _ _ _ _ (by exact_mod_cast hx) (by exact_mod_cast ht₁) hK _ smooth'
    have trivial : Nat.count (SmoothOver P) (x / t + 1) ≤ x / t := by
      rw [Nat.count_eq_card_filter_range]
      have card : (Icc 1 (x / t)).card = x / t := by simp
      refine (card_le_card (fun a ha => ?_)).trans_eq card
      obtain ⟨hr, hp⟩ := mem_filter.mp ha
      exact mem_Icc.mpr ⟨hp.1, Nat.le_of_lt_succ (mem_range.mp hr)⟩
    exact (show (Nat.count (SmoothOver P) (x / t + 1) : ℝ) ≤ (↑(x / t) : ℝ) by
      exact_mod_cast trivial).trans (Nat.cast_div_le ..)
  let includeTerm : {t // t ∈ T} ↪ {n : ℕ // ∃ u v : ℕ, n = u ^ 2 * v ^ 3} :=
    ⟨fun t => ⟨t.val, (mem_filter.mp t.property).2⟩, fun _ _ h =>
      Subtype.ext (congrArg (fun v : {n : ℕ // ∃ u v : ℕ, n = u ^ 2 * v ^ 3} => v.val) h)⟩
  have sumBound : (∑ t ∈ T, (t : ℝ) ^ (-(3 / 4 : ℝ))) ≤
      ∑' t : {n : ℕ // ∃ u v : ℕ, n = u ^ 2 * v ^ 3}, (t.val : ℝ) ^ (-(3 / 4 : ℝ)) := by
    have h := summable_square_cube_weight.sum_le_tsum (T.attach.map includeTerm)
      (fun _ _ => by positivity)
    rw [sum_map] at h
    change (∑ t ∈ T.attach, (t.val : ℝ) ^ (-(3 / 4 : ℝ))) ≤ _ at h
    rwa [sum_attach T (fun t : ℕ => (t : ℝ) ^ (-(3 / 4 : ℝ)))] at h
  calc
    _ ≤ ∑ t ∈ T, (Nat.count (SmoothOver P) (x / t + 1) : ℝ) := by
      exact_mod_cast count_core_le P x
    _ ≤ ∑ t ∈ T, D * (t : ℝ) ^ (-(3 / 4 : ℝ)) := sum_le_sum bound
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left sumBound hD

/-- Split the smooth integers at the square-root cutoff. A composite with a
small selected prime can be counted by removing that prime. In the other
case, removing a large prime leaves a smooth cofactor below the cutoff. -/
theorem smooth_count_recurrence (P : ℕ → Prop) (x : ℕ) :
    Nat.count (SmoothOver P) (x + 1) ≤
      1 + (∑ p ∈ (Icc 2 x.sqrt).filter P, Nat.count (SmoothOver P) (x / p + 1)) +
        ∑ a ∈ (Icc 1 x.sqrt).filter (SmoothOver P), Nat.count P (x / a + 1) := by
  classical
  let primes := (Icc 2 x.sqrt).filter P
  let cofactors := (Icc 1 x.sqrt).filter (SmoothOver P)
  let small (p : ℕ) := ((range (x / p + 1)).filter (SmoothOver P)).image (fun a => a * p)
  let large (a : ℕ) := ((range (x / a + 1)).filter P).image (fun p => a * p)
  have cover : ((range (x + 1)).filter (SmoothOver P)) ⊆
      insert 1 ((primes.biUnion small) ∪ (cofactors.biUnion large)) := by
    intro n hn
    obtain ⟨hnx, hn⟩ := mem_filter.mp hn
    by_cases h1 : n = 1
    · simp [h1]
    have pp := Nat.minFac_prime h1
    obtain ⟨a, ha⟩ := Nat.minFac_dvd n
    let p := n.minFac
    have eq : a * p = n := by simpa [p, mul_comm] using ha.symm
    have ap : 0 < a := Nat.pos_of_mul_pos_right (eq ▸ hn.1)
    have has : SmoothOver P a := ⟨ap, fun q hq hd =>
      hn.2 q hq (hd.trans (eq ▸ dvd_mul_right a p))⟩
    have hp : P p := hn.2 p pp (Nat.minFac_dvd n)
    have bound : a * p ≤ x := eq.trans_le (Nat.le_of_lt_succ (mem_range.mp hnx))
    apply mem_insert_of_mem
    by_cases h : p ≤ x.sqrt
    · apply mem_union_left
      exact mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_Icc.mpr ⟨pp.two_le, h⟩, hp⟩,
        mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_range.mpr
          (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le pp.pos).mpr bound)), has⟩, eq⟩⟩
    · have smallA : a ≤ x.sqrt := by
        by_contra! h'
        have hm := Nat.mul_le_mul (Nat.succ_le_of_lt h') (Nat.succ_le_of_lt (lt_of_not_ge h))
        exact (Nat.not_le_of_lt (Nat.lt_succ_sqrt x)) (hm.trans bound)
      apply mem_union_right
      exact mem_biUnion.mpr ⟨a, mem_filter.mpr ⟨mem_Icc.mpr ⟨ap, smallA⟩, has⟩,
        mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
          ((Nat.le_div_iff_mul_le ap).mpr (by simpa [mul_comm] using bound))), hp⟩, eq⟩⟩
  have smallBound : (primes.biUnion small).card ≤
      ∑ p ∈ primes, Nat.count (SmoothOver P) (x / p + 1) :=
    card_biUnion_le.trans (sum_le_sum fun p _ => by rw [Nat.count_eq_card_filter_range]; exact card_image_le)
  have largeBound : (cofactors.biUnion large).card ≤
      ∑ a ∈ cofactors, Nat.count P (x / a + 1) :=
    card_biUnion_le.trans (sum_le_sum fun a _ => by rw [Nat.count_eq_card_filter_range]; exact card_image_le)
  rw [Nat.count_eq_card_filter_range]
  refine (card_le_card cover).trans ?_
  have h := card_insert_le 1 ((primes.biUnion small) ∪ (cofactors.biUnion large))
  have hUnion := card_union_le (primes.biUnion small) (cofactors.biUnion large)
  change _ ≤ 1 + (∑ p ∈ primes, Nat.count (SmoothOver P) (x / p + 1)) +
    ∑ a ∈ cofactors, Nat.count P (x / a + 1)
  omega

/-- When the selected primes have small reciprocal sum, each finite
smooth reciprocal sum is bounded by two. -/
theorem smooth_reciprocal_bound (P : ℕ → Prop) (x : ℕ)
    (hp : ∑ p ∈ (Icc 2 x).filter P, (p : ℝ)⁻¹ ≤ 1 / 2) :
    ∑ a ∈ (Icc 1 x).filter (SmoothOver P), (a : ℝ)⁻¹ ≤ 2 := by
  classical
  let A := (Icc 1 x).filter (SmoothOver P)
  let primes := (Icc 2 x).filter P
  let encode (n : ℕ) := (n.minFac, n / n.minFac)
  have recover (n : ℕ) : (encode n).2 * (encode n).1 = n :=
    Nat.div_mul_cancel (Nat.minFac_dvd n)
  have inj : Function.Injective encode := by
    intro a b eq
    rw [← recover a, ← recover b, eq]
  have maps : (A.erase 1).image encode ⊆ primes ×ˢ A := by
    intro pair hpair
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hpair
    obtain ⟨h1, hn⟩ := mem_erase.mp hn
    obtain ⟨hx, hn⟩ := mem_filter.mp hn
    have nle := (mem_Icc.mp hx).2
    have pp := Nat.minFac_prime h1
    have p_dvd := Nat.minFac_dvd n
    have a_dvd : n / n.minFac ∣ n := ⟨n.minFac, (recover n).symm⟩
    have apos : 0 < n / n.minFac := by
      apply Nat.pos_of_mul_pos_right (b := n.minFac)
      exact (recover n).symm ▸ hn.1
    exact mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨pp.two_le, (Nat.le_of_dvd hn.1 p_dvd).trans nle⟩,
        hn.2 _ pp p_dvd⟩,
       mem_filter.mpr ⟨mem_Icc.mpr ⟨apos, (Nat.div_le_self ..).trans nle⟩,
         ⟨apos, fun p hprime hdiv => hn.2 p hprime (hdiv.trans a_dvd)⟩⟩⟩
  let w (v : ℕ × ℕ) := (v.1 : ℝ)⁻¹ * (v.2 : ℝ)⁻¹
  have bound := sum_le_sum_of_subset_of_nonneg (f := w) maps (fun _ _ _ => by dsimp [w]; positivity)
  rw [sum_image inj.injOn] at bound
  have term (n : ℕ) : w (encode n) = (n : ℝ)⁻¹ := by
    dsimp [w]
    rw [mul_comm, ← mul_inv, ← Nat.cast_mul, recover]
  simp only [term, sum_product, w, ← mul_sum, ← sum_mul] at bound
  let E := ∑ a ∈ A, (a : ℝ)⁻¹
  have hE : 0 ≤ E := sum_nonneg fun _ _ => by positivity
  have bound' : (∑ a ∈ A.erase 1, (a : ℝ)⁻¹) ≤ (1 / 2 : ℝ) * E :=
    bound.trans (mul_le_mul_of_nonneg_right hp hE)
  change E ≤ 2
  by_cases h : 1 ∈ A
  · have eq := sum_erase_add A (fun a : ℕ => (a : ℝ)⁻¹) h
    change (∑ a ∈ A.erase 1, (a : ℝ)⁻¹) + ((1 : ℕ) : ℝ)⁻¹ = E at eq
    norm_num at eq
    linarith
  · rw [erase_eq_of_notMem h] at bound'
    change E ≤ (1 / 2 : ℝ) * E at bound'
    linarith

/-- A sparse prime count and a small sum of prime reciprocals imply the
corresponding smooth-integer estimate. -/
theorem smooth_count_bound (P : ℕ → Prop) (B : ℝ) (hB : 0 ≤ B)
    (primeBound : ∀ y : ℝ, 1 ≤ y →
      (Nat.count P (⌊y⌋₊ + 1) : ℝ) ≤ B * y / (Real.log (2 * y)) ^ 2)
    (reciprocal : ∀ z : ℕ, ∑ p ∈ (Icc 2 z).filter P, (p : ℝ)⁻¹ ≤ 1 / 8)
    (y : ℝ) (hy : 1 ≤ y) :
    (Nat.count (SmoothOver P) (⌊y⌋₊ + 1) : ℝ) ≤
      (16 + 16 * B) * y / (Real.log (2 * y)) ^ 2 := by
  classical
  let K := 16 + 16 * B
  have hK : 0 ≤ K := by dsimp [K]; positivity
  generalize hn : ⌊y⌋₊ = n
  induction n using Nat.strong_induction_on generalizing y with
  | h n ih =>
    have hny : (n : ℝ) ≤ y := hn ▸ Nat.floor_le (by linarith)
    let primes := (Icc 2 n.sqrt).filter P
    let cofactors := (Icc 1 n.sqrt).filter (SmoothOver P)
    let L := (Real.log (2 * y)) ^ 2
    have logPos : 0 < Real.log (2 * y) := Real.log_pos (by linarith)
    have hL : 0 < L := sq_pos_of_pos logPos
    have cutoff {t : ℕ} (ht : 1 ≤ t) (hs : t ≤ n.sqrt) :
        1 ≤ (t : ℝ) ∧ (t : ℝ) ^ 2 ≤ y ∧ 1 ≤ y / (t : ℝ) := by
      have ht' : 1 ≤ (t : ℝ) := by exact_mod_cast ht
      have ss : (t : ℝ) ^ 2 ≤ y :=
        (show (t : ℝ) ^ 2 ≤ n by exact_mod_cast Nat.le_sqrt'.mp hs).trans hny
      refine ⟨ht', ss, (one_le_div (by linarith)).mpr ?_⟩
      nlinarith
    have small (p : ℕ) (hp : p ∈ primes) :
        (Nat.count (SmoothOver P) (n / p + 1) : ℝ) ≤ (4 * K * y / L) * (p : ℝ)⁻¹ := by
      obtain ⟨hp₂, hps⟩ := mem_Icc.mp (mem_filter.mp hp).1
      obtain ⟨hp₁, hsq, hdiv⟩ := cutoff (by omega) hps
      have hfloor : ⌊y / (p : ℝ)⌋₊ = n / p := by rw [Nat.floor_div_natCast, hn]
      have hlt : n / p < n := Nat.div_lt_self
        (by have := hps.trans (Nat.sqrt_le_self n); omega) hp₂
      exact (ih _ hlt _ hdiv hfloor).trans (scaled_log_bound y p K hy hp₁ hK hsq)
    have large (a : ℕ) (ha : a ∈ cofactors) :
        (Nat.count P (n / a + 1) : ℝ) ≤ (4 * B * y / L) * (a : ℝ)⁻¹ := by
      obtain ⟨ha₁, has⟩ := mem_Icc.mp (mem_filter.mp ha).1
      obtain ⟨ha', hsq, hdiv⟩ := cutoff ha₁ has
      have hfloor : ⌊y / (a : ℝ)⌋₊ = n / a := by rw [Nat.floor_div_natCast, hn]
      have bound := primeBound _ hdiv
      rw [hfloor] at bound
      exact bound.trans (scaled_log_bound y a B hy ha' hB hsq)
    have sp : (∑ p ∈ primes, (Nat.count (SmoothOver P) (n / p + 1) : ℝ)) ≤
        (4 * K * y / L) * (1 / 8) := by
      calc
        _ ≤ ∑ p ∈ primes, (4 * K * y / L) * (p : ℝ)⁻¹ := sum_le_sum small
        _ ≤ _ := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (reciprocal _) (by positivity)
    have sa : (∑ a ∈ cofactors, (Nat.count P (n / a + 1) : ℝ)) ≤
        (4 * B * y / L) * 2 := by
      calc
        _ ≤ ∑ a ∈ cofactors, (4 * B * y / L) * (a : ℝ)⁻¹ := sum_le_sum large
        _ ≤ _ := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left
            (smooth_reciprocal_bound P _ ((reciprocal _).trans (by norm_num))) (by positivity)
    have rootSq := Real.sq_sqrt (show 0 ≤ 2 * y by positivity)
    have logRoot := Real.log_le_sub_one_of_pos (show 0 < √(2 * y) by positivity)
    rw [Real.log_sqrt (by positivity)] at logRoot
    have logBound : L ≤ 8 * y := by
      dsimp [L]
      nlinarith [mul_nonneg (show 0 ≤ 2 * √(2 * y) - Real.log (2 * y) by linarith)
        (show 0 ≤ 2 * √(2 * y) + Real.log (2 * y) by positivity)]
    have oneBound : (1 : ℝ) ≤ 8 * y / L :=
      (le_div_iff₀ hL).mpr (by simpa using logBound)
    have step : (Nat.count (SmoothOver P) (n + 1) : ℝ) ≤
        1 + (∑ p ∈ primes, (Nat.count (SmoothOver P) (n / p + 1) : ℝ)) +
          ∑ a ∈ cofactors, (Nat.count P (n / a + 1) : ℝ) := by
      exact_mod_cast smooth_count_recurrence P n
    calc
      _ ≤ _ := step
      _ ≤ 8 * y / L + (4 * K * y / L) * (1 / 8) + (4 * B * y / L) * 2 :=
        add_le_add (add_le_add oneBound sp) sa
      _ = K * y / L := by dsimp [K]; ring

end Erdos892

namespace Erdos892

open Filter Finset
open scoped Classical Topology

/-- The two Chebyshev bounds needed for constructing a sparse label set. -/
theorem prime_count_two_sided :
    ∃ a B : ℝ, 0 < a ∧ 0 < B ∧ ∀ᶠ x : ℕ in atTop,
      a * (x : ℝ) / Real.log x ≤ (Nat.primeCounting x : ℝ) ∧
      (Nat.primeCounting x : ℝ) ≤ B * (x : ℝ) / Real.log x := by
  have lp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨Real.log 2 / 2, Real.log 4 + 1, by positivity, by positivity, ?_⟩
  have upper := Chebyshev.eventually_primeCounting_le (ε := 1) zero_lt_one
  have small := Real.isLittleO_log_id_atTop.def (show 0 < Real.log 2 / 8 by positivity)
  have both : ∀ᶠ x : ℝ in atTop,
      (Real.log 2 / 2) * x / Real.log x ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) ∧
      (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (Real.log 4 + 1) * x / Real.log x := by
    filter_upwards [upper, small, eventually_ge_atTop (4 : ℝ)] with x hu hs hx
    refine ⟨?_, hu⟩
    have hxpos : 0 < x := by linarith
    have logpos : 0 < Real.log x := Real.log_pos (by linarith)
    have logadd : Real.log (x + 2) ≤ 2 * Real.log x := by
      have cmp := Real.log_le_log (show 0 < x + 2 by linarith)
        (show x + 2 ≤ x ^ 2 by nlinarith)
      simpa only [Real.log_pow, Nat.cast_ofNat] using cmp
    change ‖Real.log x‖ ≤ (Real.log 2 / 8) * ‖x‖ at hs
    rw [Real.norm_of_nonneg logpos.le, Real.norm_of_nonneg hxpos.le] at hs
    apply (Chebyshev.pi_ge' (show 1 < x by linarith)).trans'
    apply div_le_div_of_nonneg_right _ logpos.le
    nlinarith [mul_nonneg (show 0 ≤ x - 4 by linarith) lp.le]
  simpa only [Nat.floor_natCast] using
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually both

/-- The primes in one geometric block. -/
def primeBlock (k j : ℕ) : Finset ℕ := Nat.primesLE (k ^ (j + 1)) \ Nat.primesLE (k ^ j)

theorem mem_primeBlock {k j p : ℕ} :
    p ∈ primeBlock k j ↔ k ^ j < p ∧ p ≤ k ^ (j + 1) ∧ p.Prime := by
  rw [primeBlock, Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hi, pp⟩, hlo⟩
    exact ⟨lt_of_not_ge (fun h => hlo ⟨h, pp⟩), hi, pp⟩
  · rintro ⟨hlo, hi, pp⟩
    exact ⟨⟨hi, pp⟩, fun h => (not_le_of_gt hlo) h.1⟩

/-- Chebyshev's estimates supply enough primes in each sufficiently large block
to take exactly the prescribed fraction of them. -/
theorem abundant_prime_blocks :
    ∃ k : ℕ, 3 ≤ k ∧ ∀ᶠ j : ℕ in atTop, k ^ j / j ^ 2 ≤ (primeBlock k j).card := by
  obtain ⟨a, B, ha, hB, both⟩ := prime_count_two_sided
  obtain ⟨k, hk⟩ := exists_nat_gt (max 2 (4 * B / a))
  have hk2 : (2 : ℝ) < k := (le_max_left ..).trans_lt hk
  have hk3 : 3 ≤ k := Nat.succ_le_of_lt (by exact_mod_cast hk2)
  have hk1 : 1 < k := by exact_mod_cast (show (1 : ℝ) < k by linarith)
  have hk0 : 0 < k := by omega
  have aK : 4 * B < a * k := by
    have h := (div_lt_iff₀ ha).mp ((le_max_right ..).trans_lt hk)
    linarith
  have logK : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast hk1)
  have geom : Tendsto (fun j : ℕ => k ^ j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hk1
  have geomNext : Tendsto (fun j : ℕ => k ^ (j + 1)) atTop atTop :=
    geom.comp (tendsto_add_atTop_nat 1)
  have threshold : ∀ᶠ j : ℕ in atTop,
      Real.log (k : ℝ) / (a * k / 2 - B) ≤ (j : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop _)
  refine ⟨k, hk3, ?_⟩
  filter_upwards [geom.eventually both, geomNext.eventually both, threshold,
    eventually_ge_atTop (1 : ℕ)] with j h jnext jlarge jone
  have jp : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have j1 : (1 : ℝ) ≤ j := by exact_mod_cast jone
  have aj : (0 : ℝ) < (j : ℝ) * Real.log (k : ℝ) := by positivity
  have cardEq := card_sdiff_add_card_eq_card (Nat.primesLE_mono
    (show k ^ j ≤ k ^ (j+1) by exact pow_le_pow_right₀ hk0 (Nat.le_succ j)))
  rw [← primeBlock, Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at cardEq
  have cardEq' : ((primeBlock k j).card : ℝ) + (Nat.primeCounting (k ^ j) : ℝ) =
      Nat.primeCounting (k ^ (j + 1)) := by exact_mod_cast cardEq
  have up := h.2
  have lo := jnext.1
  simp only [Nat.cast_pow, Real.log_pow] at up
  simp only [Nat.cast_pow, Real.log_pow, Nat.cast_add, Nat.cast_one] at lo
  rw [show (k : ℝ) ^ (j + 1) = (k : ℝ) ^ j * k from pow_succ _ _] at lo
  have scaled : (a * k / 2 - B) * (k : ℝ) ^ j / ((j : ℝ) * Real.log (k : ℝ)) ≤
      (primeBlock k j).card := by
    have lowStrong : a * ((k : ℝ) ^ j * k) / (2 * ((j : ℝ) * Real.log (k : ℝ))) ≤
        (Nat.primeCounting (k ^ (j + 1)) : ℝ) := by
      apply le_trans _ lo
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      nlinarith [mul_nonneg (show 0 ≤ (j : ℝ) - 1 by linarith) logK.le]
    rw [← cardEq'] at lowStrong
    have h₁ := (le_div_iff₀ aj).mp up
    have h₂ := (div_le_iff₀ (show 0 < 2 * ((j : ℝ) * Real.log (k : ℝ)) by positivity)).mp lowStrong
    apply (div_le_iff₀ aj).mpr
    linarith only [show (Nat.primeCounting (k ^ j) : ℝ) * ((j : ℝ) * Real.log ↑k) ≤
        B * (k : ℝ) ^ j from h₁,
      show a * ((k : ℝ) ^ j * k) ≤
        (((primeBlock k j).card : ℝ) + Nat.primeCounting (k ^ j)) *
          (2 * ((j : ℝ) * Real.log ↑k)) from h₂]
  have ratio : (k : ℝ) ^ j / (j : ℝ) ^ 2 ≤
      (a * k / 2 - B) * (k : ℝ) ^ j / ((j : ℝ) * Real.log (k : ℝ)) := by
    have large := (div_le_iff₀ (show 0 < a * k / 2 - B by linarith)).mp jlarge
    apply (div_le_div_iff₀ (sq_pos_of_pos jp) aj).mpr
    nlinarith [mul_le_mul_of_nonneg_left large
      (show 0 ≤ (k : ℝ) ^ j * (j : ℝ) by positivity)]
  have trunc : ((k ^ j / j ^ 2 : ℕ) : ℝ) ≤ (k : ℝ) ^ j / (j : ℝ) ^ 2 := by
    rw [← Nat.cast_pow, ← Nat.cast_pow]
    exact Nat.cast_div_le
  exact_mod_cast trunc.trans (ratio.trans scaled)

/-- Choose the prescribed number of primes in each block, starting above
a cutoff large enough to make the reciprocal tail small. -/
theorem choose_prime_blocks :
    ∃ k N : ℕ, 3 ≤ k ∧ 9 ≤ N ∧ ∃ S : ℕ → Finset ℕ,
      (∀ j, S j ⊆ primeBlock k j) ∧
      (∀ j, (S j).card = if N ≤ j then k ^ j / j ^ 2 else 0) ∧
      Pairwise (fun i j => Disjoint (S i) (S j)) := by
  obtain ⟨k, hk, ev⟩ := abundant_prime_blocks
  obtain ⟨N, hN⟩ := eventually_atTop.mp ev
  let L := max N 9
  have pick (j : ℕ) : ∃ s ⊆ primeBlock k j,
      s.card = if L ≤ j then k ^ j / j ^ 2 else 0 := by
    by_cases h : L ≤ j
    · rw [if_pos h]
      exact exists_subset_card_eq (hN j ((le_max_left N 9).trans h))
    · exact ⟨∅, empty_subset _, by simp [h]⟩
  choose S hsub hcard using pick
  refine ⟨k, L, hk, le_max_right .., S, hsub, hcard, ?_⟩
  have ordered {i j : ℕ} (hij : i < j) : Disjoint (S i) (S j) := by
    apply disjoint_left.mpr
    intro p hpi hpj
    obtain ⟨_, upper, _⟩ := mem_primeBlock.mp (hsub i hpi)
    obtain ⟨lower, _, _⟩ := mem_primeBlock.mp (hsub j hpj)
    have hpow : k ^ (i + 1) ≤ k ^ j :=
      pow_le_pow_right₀ (by omega : 0 < k) (Nat.succ_le_of_lt hij)
    omega
  intro i j hij
  rcases lt_or_gt_of_ne hij with hi | hj
  · exact ordered hi
  · exact (ordered hj).symm

/-- The real-valued block sizes grow geometrically beyond the cutoff,
so the total through an index is bounded by four times its block size. -/
theorem geometric_block_sum (k N m : ℕ) (hk : 3 ≤ k) (hN : 2 ≤ N) :
    (∑ j ∈ range (m + 1), if N ≤ j then (k : ℝ) ^ j / (j : ℝ) ^ 2 else 0) ≤
      4 * (if N ≤ m then (k : ℝ) ^ m / (m : ℝ) ^ 2 else 0) := by
  let size (j : ℕ) := if N ≤ j then (k : ℝ) ^ j / (j : ℝ) ^ 2 else 0
  have nonnegative (j : ℕ) : 0 ≤ size j := by dsimp [size]; split <;> positivity
  have decay (j : ℕ) : size j ≤ (3 / 4 : ℝ) * size (j + 1) := by
    by_cases hj : N ≤ j
    · have hjs : N ≤ j + 1 := by omega
      have j2 : (2 : ℝ) ≤ j := by exact_mod_cast hN.trans hj
      have jpos : (0 : ℝ) < j := by linarith
      have k3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
      have ratio : ((j : ℝ) + 1) ^ 2 ≤ (3 / 4 : ℝ) * k * (j : ℝ) ^ 2 := by
        have h : (j : ℝ) + 1 ≤ (3 / 2 : ℝ) * j := by linarith
        have hs : ((j : ℝ) + 1) ^ 2 ≤ ((3 / 2 : ℝ) * j) ^ 2 := by gcongr
        nlinarith [mul_le_mul_of_nonneg_right k3 (sq_nonneg (j : ℝ))]
      dsimp [size]
      rw [if_pos hj, if_pos hjs, pow_succ (k : ℝ) j, Nat.cast_add, Nat.cast_one, ← mul_div_assoc]
      apply (div_le_div_iff₀ (sq_pos_of_pos jpos) (by positivity)).mpr
      nlinarith only [mul_le_mul_of_nonneg_left ratio (show 0 ≤ (k : ℝ) ^ j by positivity)]
    · simpa only [size, if_neg hj] using
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) (nonnegative (j + 1)))
  change (∑ j ∈ range (m + 1), size j) ≤ 4 * size m
  induction m with
  | zero =>
    simpa using (show size 0 ≤ 4 * size 0 by linarith [nonnegative 0])
  | succ m ih =>
    rw [sum_range_succ]
    have h := decay m
    linarith

/-- Rounding a sufficiently large block size down costs at most a factor of two. -/
theorem block_rounding_lower (a b : ℕ) (hb : 0 < b) (h : 2 * b ≤ a) :
    (a : ℝ) / (2 * b) ≤ ((a / b : ℕ) : ℝ) := by
  have divmod := Nat.mod_add_div a b
  have remainder := Nat.mod_lt a hb
  have divmod' : ((a % b : ℕ) : ℝ) + (b : ℝ) * ((a / b : ℕ) : ℝ) = a := by
    exact_mod_cast divmod
  have remainder' : ((a % b : ℕ) : ℝ) < b := by exact_mod_cast remainder
  have hab : (2 : ℝ) * b ≤ a := by exact_mod_cast h
  apply (div_le_iff₀ (show 0 < (2 : ℝ) * b by positivity)).mpr
  linarith

/-- Membership in the sparse prime set means membership in one chosen block. -/
def SelectedPrimes (S : ℕ → Finset ℕ) (p : ℕ) : Prop := ∃ j, p ∈ S j

theorem selected_prefix_cover {k x : ℕ} (hk : 1 < k) (S : ℕ → Finset ℕ)
    (sub : ∀ j, S j ⊆ primeBlock k j) :
    ((range (x + 1)).filter (SelectedPrimes S)) ⊆
      (range (Nat.log k x + 1)).biUnion S := by
  intro p hp
  obtain ⟨hp, j, hj⟩ := mem_filter.mp hp
  have leX := Nat.le_of_lt_succ (mem_range.mp hp)
  have lower := (mem_primeBlock.mp (sub j hj)).1
  refine mem_biUnion.mpr ⟨j, mem_range.mpr ?_, hj⟩
  by_contra! high
  have pow : k ^ (Nat.log k x + 1) ≤ k ^ j := pow_le_pow_right₀ hk.le high
  exact (Nat.not_le_of_lt (Nat.lt_pow_succ_log_self hk x)) (pow.trans (lower.le.trans leX))

theorem count_selected_le {k x : ℕ} (hk : 1 < k) (S : ℕ → Finset ℕ)
    (sub : ∀ j, S j ⊆ primeBlock k j) :
    Nat.count (SelectedPrimes S) (x + 1) ≤ ∑ j ∈ range (Nat.log k x + 1), (S j).card := by
  rw [Nat.count_eq_card_filter_range]
  exact (card_le_card (selected_prefix_cover hk S sub)).trans card_biUnion_le

theorem card_block_le_count {k j x : ℕ} (S : ℕ → Finset ℕ)
    (sub : ∀ j, S j ⊆ primeBlock k j) (hx : k ^ (j + 1) ≤ x) :
    (S j).card ≤ Nat.count (SelectedPrimes S) (x + 1) := by
  rw [Nat.count_eq_card_filter_range]
  apply card_le_card
  intro p hp
  have upper := (mem_primeBlock.mp (sub j hp)).2.1
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (upper.trans hx)), j, hp⟩

private theorem reciprocal_telescopes (j : ℕ) (hj : 1 ≤ j) :
    ((j : ℝ) + 1)⁻¹ ^ 2 ≤ (j : ℝ)⁻¹ - ((j : ℝ) + 1)⁻¹ := by
  have jp : 0 < (j : ℝ) := by exact_mod_cast hj
  field_simp
  nlinarith

theorem block_reciprocal_tail (N m : ℕ) (hN : 9 ≤ N) :
    (∑ j ∈ range (m + 1), if N ≤ j then (j : ℝ)⁻¹ ^ 2 else 0) ≤ 1 / 8 := by
  let term (j : ℕ) := if N ≤ j then (j : ℝ)⁻¹ ^ 2 else 0
  have bound (m : ℕ) : (∑ j ∈ range (m + 1), term j) ≤
      ((N - 1 : ℕ) : ℝ)⁻¹ - ((max (N - 1) m : ℕ) : ℝ)⁻¹ := by
    induction m with
    | zero =>
      simp [term, show ¬ N ≤ 0 by omega]
    | succ m ih =>
      rw [sum_range_succ]
      by_cases h : N ≤ m + 1
      · dsimp only [term]
        rw [if_pos h, max_eq_right (by omega : N - 1 ≤ m + 1)]
        have hstep := reciprocal_telescopes m (by omega)
        rw [max_eq_right (by omega : N - 1 ≤ m)] at ih
        push_cast
        linarith only [ih, hstep]
      · have hm : m + 1 ≤ N - 1 := by omega
        rw [show term (m + 1) = 0 by simp [term, h], add_zero, max_eq_left hm]
        rw [max_eq_left (show m ≤ N - 1 by omega)] at ih
        exact ih
  change (∑ j ∈ range (m + 1), term j) ≤ 1 / 8
  refine (bound m).trans ?_
  have denom : (8 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (show 8 ≤ N - 1 by omega)
  have invBound := inv_anti₀ (by norm_num : (0 : ℝ) < 8) denom
  linarith [inv_nonneg.mpr (show (0 : ℝ) ≤ (max (N - 1) m : ℕ) by positivity)]

theorem selected_reciprocals {k N x : ℕ} (hk : 1 < k) (hN : 9 ≤ N)
    (S : ℕ → Finset ℕ) (sub : ∀ j, S j ⊆ primeBlock k j)
    (cards : ∀ j, (S j).card = if N ≤ j then k ^ j / j ^ 2 else 0)
    (disj : Pairwise fun i j => Disjoint (S i) (S j)) :
    ∑ p ∈ (Icc 2 x).filter (SelectedPrimes S), (p : ℝ)⁻¹ ≤ 1 / 8 := by
  have small (j : ℕ) : (∑ p ∈ S j, (p : ℝ)⁻¹) ≤
      if N ≤ j then (j : ℝ)⁻¹ ^ 2 else 0 := by
    by_cases h : N ≤ j
    · have jpos : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
      have kpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      have castCard : ((S j).card : ℝ) ≤ (k : ℝ) ^ j / (j : ℝ) ^ 2 := by
        rw [cards j, if_pos h, ← Nat.cast_pow, ← Nat.cast_pow]
        exact Nat.cast_div_le
      rw [if_pos h]
      calc
        _ ≤ ∑ p ∈ S j, ((k : ℝ) ^ j)⁻¹ := sum_le_sum fun p hp =>
          inv_anti₀ (by positivity) (by exact_mod_cast (mem_primeBlock.mp (sub j hp)).1.le)
        _ = ((S j).card : ℝ) * ((k : ℝ) ^ j)⁻¹ := by simp [nsmul_eq_mul]
        _ ≤ ((k : ℝ) ^ j / (j : ℝ) ^ 2) * ((k : ℝ) ^ j)⁻¹ :=
          mul_le_mul_of_nonneg_right castCard (by positivity)
        _ = _ := by field_simp
    · have empty : S j = ∅ := card_eq_zero.mp (by simp [cards j, h])
      simp [empty, h]
  let J := range (Nat.log k x + 1)
  have cover : (Icc 2 x).filter (SelectedPrimes S) ⊆ J.biUnion S := by
    apply Subset.trans _ (selected_prefix_cover hk S sub)
    intro p hp
    obtain ⟨hpx, hs⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hpx).2), hs⟩
  calc
    _ ≤ ∑ p ∈ J.biUnion S, (p : ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg cover (fun _ _ _ => by positivity)
    _ = ∑ j ∈ J, ∑ p ∈ S j, (p : ℝ)⁻¹ := sum_biUnion (fun _ _ _ _ h => disj h)
    _ ≤ _ := (sum_le_sum fun j _ => small j).trans (block_reciprocal_tail N _ hN)

theorem selected_upper {k N : ℕ} (hk : 3 ≤ k) (hN : 2 ≤ N)
    (S : ℕ → Finset ℕ) (sub : ∀ j, S j ⊆ primeBlock k j)
    (cards : ∀ j, (S j).card = if N ≤ j then k ^ j / j ^ 2 else 0)
    (y : ℝ) (hy : 1 ≤ y) :
    (Nat.count (SelectedPrimes S) (⌊y⌋₊ + 1) : ℝ) ≤
      (16 * (Real.log (k : ℝ)) ^ 2) * y / (Real.log (2 * y)) ^ 2 := by
  let n := ⌊y⌋₊
  let m := Nat.log k n
  have hk1 : 1 < k := by omega
  have kReal : (1 : ℝ) < k := by exact_mod_cast hk1
  have lk := Real.log_pos kReal
  have logPos : 0 < Real.log (2 * y) := Real.log_pos (by linarith)
  have hn : n ≠ 0 := by
    have one : 1 ≤ n := (Nat.le_floor_iff (by linarith)).mpr (by simpa using hy)
    omega
  have lower : (k : ℝ) ^ m ≤ y := by
    exact (show (k : ℝ) ^ m ≤ n by exact_mod_cast Nat.pow_log_le_self k hn).trans
      (Nat.floor_le (by linarith))
  have upperN : n + 1 ≤ k ^ (m + 1) := Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self hk1 n)
  have upper : y ≤ (k : ℝ) ^ (m + 1) :=
    (Nat.lt_floor_add_one y).le.trans (by exact_mod_cast upperN)
  have step : (Nat.count (SelectedPrimes S) (n + 1) : ℝ) ≤
      ∑ j ∈ range (m + 1), if N ≤ j then (k : ℝ) ^ j / (j : ℝ) ^ 2 else 0 := by
    calc
      _ ≤ ∑ j ∈ range (m + 1), ((S j).card : ℝ) := by
        exact_mod_cast count_selected_le hk1 S sub (x := n)
      _ ≤ _ := by
        apply sum_le_sum
        intro j _
        rw [cards j]
        split
        · rw [← Nat.cast_pow, ← Nat.cast_pow]
          exact Nat.cast_div_le
        · simp
  have estimate := step.trans (geometric_block_sum k N m hk hN)
  by_cases active : N ≤ m
  · rw [if_pos active] at estimate
    have m2 : (2 : ℝ) ≤ m := by exact_mod_cast hN.trans active
    have logY := Real.log_le_log (show 0 < y by linarith) upper
    rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at logY
    have log2K : Real.log 2 ≤ Real.log (k : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ k by omega))
    have logCmp : Real.log (2 * y) ≤ 2 * (m : ℝ) * Real.log k := by
      rw [Real.log_mul (by norm_num) (by linarith : y ≠ 0)]
      nlinarith [mul_nonneg (show 0 ≤ (m : ℝ) - 2 by linarith) lk.le]
    have sqCmp : Real.log (2 * y) ^ 2 ≤ 4 * (m : ℝ) ^ 2 * (Real.log k) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr logCmp)
        (show 0 ≤ 2 * (m : ℝ) * Real.log k + Real.log (2 * y) by positivity)]
    apply estimate.trans
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ (by positivity) (sq_pos_of_pos logPos)).mpr
    calc
      _ ≤ (4 * (k : ℝ) ^ m) * (4 * (m : ℝ) ^ 2 * (Real.log k) ^ 2) :=
        mul_le_mul_of_nonneg_left sqCmp (by positivity)
      _ ≤ _ := by
        nlinarith only [mul_le_mul_of_nonneg_right lower
          (show 0 ≤ 16 * (m : ℝ) ^ 2 * (Real.log k) ^ 2 by positivity)]
  · rw [if_neg active, mul_zero] at estimate
    exact estimate.trans (by positivity)

theorem selected_lower {k N : ℕ} (hk : 3 ≤ k) (hN : 2 ≤ N)
    (S : ℕ → Finset ℕ) (sub : ∀ j, S j ⊆ primeBlock k j)
    (cards : ∀ j, (S j).card = if N ≤ j then k ^ j / j ^ 2 else 0) :
    ∀ᶠ x : ℕ in atTop,
      ((Real.log (k : ℝ)) ^ 2 / (2 * (k : ℝ) ^ 2)) * (x : ℝ) /
        (Real.log (2 * (x : ℝ))) ^ 2 ≤ (Nat.count (SelectedPrimes S) (x + 1) : ℝ) := by
  have hk1 : 1 < k := by omega
  have kReal : (1 : ℝ) < k := by exact_mod_cast hk1
  have lk := Real.log_pos kReal
  have ev := (tendsto_pow_const_div_const_pow_of_one_lt 2 kReal).eventually
    (eventually_lt_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  obtain ⟨L, hL⟩ := eventually_atTop.mp ev
  let L' := max N L
  filter_upwards [eventually_ge_atTop (k ^ (L' + 1))] with x hx
  have xPos : 0 < x := (Nat.pow_pos (by omega : 0 < k)).trans_le hx
  let m := Nat.log k x
  have mlarge : L' + 1 ≤ m := (Nat.le_log_iff_pow_le hk1 xPos.ne').mpr hx
  let j := m - 1
  have hstep : j + 1 = m := by dsimp [j]; omega
  have jN : N ≤ j := by dsimp [j, L'] at *; omega
  have jL : L ≤ j := by dsimp [j, L'] at *; omega
  have jp : 0 < j := by omega
  have jReal : (0 : ℝ) < j := by exact_mod_cast jp
  have lowX : k ^ (j + 1) ≤ x := by rw [hstep]; exact Nat.pow_log_le_self k xPos.ne'
  have upX : x ≤ k ^ j * k ^ 2 := by
    have := (Nat.lt_pow_succ_log_self hk1 x).le
    change x ≤ k ^ (m + 1) at this
    rwa [← hstep, show j + 1 + 1 = j + 2 by omega, pow_add] at this
  have upX' : (x : ℝ) ≤ (k : ℝ) ^ j * (k : ℝ) ^ 2 := by exact_mod_cast upX
  have logPos : 0 < Real.log (2 * (x : ℝ)) := Real.log_pos (by exact_mod_cast (show 1 < 2 * x by omega))
  have logX : (j : ℝ) * Real.log k ≤ Real.log (2 * (x : ℝ)) := by
    have arg : (k : ℝ) ^ j ≤ 2 * (x : ℝ) := by
      exact_mod_cast (show k ^ j ≤ 2 * x from
        (pow_le_pow_right₀ (by omega : 1 ≤ k) (Nat.le_succ j)).trans
          (lowX.trans (by omega)))
    simpa only [Real.log_pow] using Real.log_le_log (by positivity) arg
  have sq : (j : ℝ) ^ 2 * (Real.log k) ^ 2 ≤ Real.log (2 * (x : ℝ)) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr logX)
      (show 0 ≤ (j : ℝ) * Real.log k + Real.log (2 * (x : ℝ)) by positivity)]
  have round : 2 * j ^ 2 ≤ k ^ j := by
    have hj := (div_lt_iff₀ (show 0 < (k : ℝ) ^ j by positivity)).mp (hL j jL)
    exact_mod_cast (show (2 : ℝ) * (j : ℝ) ^ 2 ≤ (k : ℝ) ^ j by linarith)
  have cardLower := card_block_le_count S sub lowX
  rw [cards j, if_pos jN] at cardLower
  calc
    _ ≤ (k : ℝ) ^ j / (2 * (j : ℝ) ^ 2) := by
      rw [div_mul_eq_mul_div, div_div]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith only [mul_le_mul_of_nonneg_right upX'
        (show 0 ≤ 2 * (Real.log (k : ℝ)) ^ 2 * (j : ℝ) ^ 2 by positivity),
        mul_le_mul_of_nonneg_right sq (show 0 ≤ 2 * (k : ℝ) ^ j * (k : ℝ) ^ 2 by positivity)]
    _ ≤ ((k ^ j / j ^ 2 : ℕ) : ℝ) := by
      simpa only [Nat.cast_pow] using block_rounding_lower (k ^ j) (j ^ 2) (by positivity) round
    _ ≤ _ := by exact_mod_cast cardLower

end Erdos892

namespace Erdos892

open Filter
open scoped Classical Topology

noncomputable def labelScale (x : ℝ) : ℝ := x / (Real.log (2 * x)) ^ 2

private theorem error_absorbed : ∀ᶠ x : ℝ in atTop, x ^ (7 / 8 : ℝ) ≤ labelScale x := by
  have small := (isLittleO_log_rpow_rpow_atTop (s := (1 / 8 : ℝ)) 2
    (by norm_num)).def (show 0 < (1 / 4 : ℝ) by norm_num)
  filter_upwards [small, eventually_ge_atTop (2 : ℝ)] with x hx hx₂
  have xp : 0 < x := by linarith
  have lp : 0 < Real.log (2 * x) := Real.log_pos (by linarith)
  have logx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hx
  rw [Real.rpow_two] at hx
  have logBound : Real.log (2 * x) ≤ 2 * Real.log x := by
    rw [Real.log_mul (by norm_num) xp.ne']
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx₂]
  have logSq : Real.log (2 * x) ^ 2 ≤ x ^ (1 / 8 : ℝ) := by
    have := mul_nonneg (sub_nonneg.mpr logBound)
      (show 0 ≤ 2 * Real.log x + Real.log (2 * x) by positivity)
    nlinarith
  unfold labelScale
  apply (le_div_iff₀ (sq_pos_of_pos lp)).mpr
  calc
    _ ≤ x ^ (7 / 8 : ℝ) * x ^ (1 / 8 : ℝ) := mul_le_mul_of_nonneg_left logSq (by positivity)
    _ = x := by rw [← Real.rpow_add xp]; norm_num

private theorem scale_lower (c x : ℝ) (hc : 1 ≤ c) (hx : 1 ≤ x) (hcx : c ≤ 2 * x) :
    c * labelScale x / 4 ≤ labelScale (c * x) := by
  have lp : 0 < Real.log (2 * x) := Real.log_pos (by linarith)
  have cx : 1 ≤ c * x := one_le_mul_of_one_le_of_one_le hc hx
  have lcp : 0 < Real.log (2 * (c * x)) := Real.log_pos (by linarith)
  have hlog : Real.log (2 * (c * x)) ≤ 2 * Real.log (2 * x) := by
    have harg : 2 * (c * x) ≤ (2 * x) ^ 2 := by nlinarith
    have logcmp := Real.log_le_log (show 0 < 2 * (c * x) by positivity) harg
    simpa only [Real.log_pow, Nat.cast_ofNat] using logcmp
  have hsq : Real.log (2 * (c * x)) ^ 2 ≤ 4 * Real.log (2 * x) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hlog)
      (show 0 ≤ 2 * Real.log (2 * x) + Real.log (2 * (c * x)) by positivity)]
  unfold labelScale
  rw [← mul_div_assoc, div_div]
  apply (div_le_div_iff₀ (by positivity) (sq_pos_of_pos lcp)).mpr
  nlinarith [mul_le_mul_of_nonneg_left hsq (show 0 ≤ c * x by positivity)]

/-- Two-sided bounds of order (x/log^2 x), with the small reciprocal
sum, yield one linear dilation that supplies labels even for the small cores. -/
theorem label_dilation (P : ℕ → Prop) (B b : ℝ) (hB : 0 ≤ B) (hb : 0 < b)
    (infinite : (Set.ofPred P).Infinite)
    (upper : ∀ y : ℝ, 1 ≤ y →
      (Nat.count P (⌊y⌋₊ + 1) : ℝ) ≤ B * y / (Real.log (2 * y)) ^ 2)
    (lower : ∀ᶠ x : ℕ in atTop, b * labelScale x ≤ (Nat.count P (x + 1) : ℝ))
    (reciprocal : ∀ z : ℕ, ∑ p ∈ (Finset.Icc 2 z).filter P, (p : ℝ)⁻¹ ≤ 1 / 8) :
    ∃ C : ℕ, 0 < C ∧ ∀ d, 0 < d → Nat.count (LabelCore P) d < Nat.count P (C * d + 1) := by
  let K := 16 + 16 * B
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let W := ∑' t : {n : ℕ // ∃ u v : ℕ, n = u ^ 2 * v ^ 3},
    (t.val : ℝ) ^ (-(3 / 4 : ℝ))
  have hW : 0 ≤ W := tsum_nonneg fun _ => by positivity
  let A := (4 * K + 1) * W
  have hA : 0 ≤ A := by dsimp [A]; positivity
  obtain ⟨c, hc⟩ := exists_nat_gt (4 * (A + 1) / b)
  have scale : A < b * (c : ℝ) / 4 := by
    have := (div_lt_iff₀ hb).mp hc
    nlinarith
  have cPos : 0 < c := by
    have h : 0 ≤ 4 * (A + 1) / b := by positivity
    exact_mod_cast h.trans_lt hc
  obtain ⟨N, hN⟩ := eventually_atTop.mp lower
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually error_absorbed)
  let T := max M (max N c)
  let q := Nat.nth P T
  let C := c + q
  refine ⟨C, by dsimp [C]; omega, fun d hd => ?_⟩
  have cCd : c * d ≤ C * d := Nat.mul_le_mul_right d (Nat.le_add_right c q)
  have hmono := Nat.count_monotone (p := P)
  by_cases h : T ≤ d
  · have hM' : M ≤ d := (le_max_left ..).trans h
    have hN' : N ≤ d := ((le_max_left N c).trans (le_max_right ..)).trans h
    have hc' : c ≤ d := ((le_max_right N c).trans (le_max_right ..)).trans h
    have hcdn : N ≤ c * d := hN'.trans (Nat.le_mul_of_pos_left d cPos)
    have hx : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hg : 0 < labelScale (d : ℝ) := by
      unfold labelScale
      refine div_pos (by positivity) (sq_pos_of_pos (Real.log_pos ?_))
      linarith
    have estimate := core_count_bound P K hK (smooth_count_bound P B hB upper reciprocal) d hd
    have upperCore : (Nat.count (LabelCore P) (d + 1) : ℝ) ≤ A * labelScale d := by
      apply estimate.trans
      rw [show A * labelScale d = ((4 * K + 1) * labelScale d) * W by dsimp [A]; ring]
      apply mul_le_mul_of_nonneg_right _ hW
      have err : (d : ℝ) ^ (7 / 8 : ℝ) ≤ labelScale d := hM d hM'
      unfold labelScale at err ⊢
      ring_nf at err ⊢
      linarith
    have low := hN (c * d) hcdn
    have hscaled := scale_lower (c : ℝ) d (by exact_mod_cast cPos) hx
      (by
        have hh : (c : ℝ) ≤ d := by exact_mod_cast hc'
        linarith)
    have grow : A * labelScale d < b * labelScale ((c : ℝ) * d) := by
      calc
        _ < (b * (c : ℝ) / 4) * labelScale d := mul_lt_mul_of_pos_right scale hg
        _ = b * ((c : ℝ) * labelScale d / 4) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hscaled hb.le
    have compare : Nat.count (LabelCore P) (d + 1) < Nat.count P (c * d + 1) := by
      have low' : b * labelScale ((c : ℝ) * d) ≤ (Nat.count P (c * d + 1) : ℝ) := by
        simpa only [Nat.cast_mul] using low
      exact_mod_cast upperCore.trans_lt (grow.trans_le low')
    exact (Nat.count_monotone (LabelCore P) (Nat.le_succ d)).trans_lt
      (compare.trans_le (hmono (Nat.succ_le_succ cCd)))
  · have small : Nat.count (LabelCore P) d ≤ d := Nat.count_le (LabelCore P)
    have qCd : q ≤ C * d := (Nat.le_add_left q c).trans (Nat.le_mul_of_pos_right C hd)
    have many : Nat.count P (q + 1) = T + 1 := Nat.count_nth_succ_of_infinite infinite T
    exact (small.trans_lt (by omega : d < Nat.count P (q + 1))).trans_le
      (hmono (Nat.succ_le_succ qCd))

/-- The sparse label set required by the encoding exists unconditionally. -/
theorem prime_label_supply :
    ∃ P : ℕ → Prop, ∃ C : ℕ, 0 < C ∧ (Set.ofPred P).Infinite ∧
      (∀ p, P p → p.Prime) ∧
      (∀ d, 0 < d → Nat.count (LabelCore P) d < Nat.count P (C * d + 1)) := by
  obtain ⟨k, N, hk, hN, S, sub, cards, disj⟩ := choose_prime_blocks
  have hk1 : 1 < k := by omega
  have kReal : (1 : ℝ) < k := by exact_mod_cast hk1
  have ev := (tendsto_pow_const_div_const_pow_of_one_lt 2 kReal).eventually
    (eventually_lt_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  obtain ⟨L, hL⟩ := eventually_atTop.mp ev
  have infinite : (Set.ofPred (SelectedPrimes S)).Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro x
    let j := max (max N L) x
    have jN : N ≤ j := (le_max_left N L).trans (le_max_left ..)
    have jL : L ≤ j := (le_max_right N L).trans (le_max_left ..)
    have jx : x ≤ j := le_max_right ..
    have hsize := (div_lt_iff₀ (show 0 < (k : ℝ) ^ j by positivity)).mp (hL j jL)
    have large : j ^ 2 ≤ k ^ j := by
      have h : (0 : ℝ) ≤ (j : ℝ) ^ 2 := sq_nonneg _
      exact_mod_cast (show (j : ℝ) ^ 2 ≤ (k : ℝ) ^ j by linarith)
    have hcard : 0 < (S j).card := by
      rw [cards j, if_pos jN]
      exact Nat.div_pos large (pow_pos (by omega : 0 < j) _)
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hcard
    have pLower := (mem_primeBlock.mp (sub j hp)).1
    exact ⟨p, ⟨j, hp⟩, jx.trans_lt ((Nat.lt_pow_self hk1).trans pLower)⟩
  have logPos := Real.log_pos kReal
  have lower := selected_lower hk (show 2 ≤ N by omega) S sub cards
  have hLower : ∀ᶠ x : ℕ in atTop,
      (Real.log (k : ℝ) ^ 2 / (2 * (k : ℝ) ^ 2)) * labelScale x ≤
        (Nat.count (SelectedPrimes S) (x + 1) : ℝ) := by
    simpa only [labelScale, mul_div_assoc] using lower
  obtain ⟨C, hC, count⟩ := label_dilation (SelectedPrimes S)
    (16 * Real.log k ^ 2) (Real.log k ^ 2 / (2 * (k : ℝ) ^ 2))
    (by positivity) (by positivity) infinite
    (selected_upper hk (show 2 ≤ N by omega) S sub cards) hLower
    (fun x => selected_reciprocals (x := x) hk1 hN S sub cards disj)
  refine ⟨SelectedPrimes S, C, hC, infinite, ?_, count⟩
  rintro p ⟨j, hj⟩
  exact (mem_primeBlock.mp (sub j hj)).2.2

/-- The first step of the Erdős 892 reduction to squarefree sequences. -/
theorem squarefree_reduction (b : ℕ → ℕ) (hb : StrictMono b) (pos : ∀ n, 0 < b n)
    (noGcd : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → Nat.gcd (b i) (b j) ≠ b k) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ (∀ n, 0 < s n) ∧
      (∀ i j k, i ≠ j → i ≠ k → j ≠ k → Nat.gcd (s i) (s j) ≠ s k) ∧
      (∀ n, Squarefree (s n)) ∧ ∃ C > (0 : ℝ), ∀ n, (s n : ℝ) ≤ C * (b n : ℝ) := by
  obtain ⟨P, C, hC, inf, prime, count⟩ := prime_label_supply
  obtain ⟨s, hs, props, hgcd⟩ :=
    squarefree_reduction_of_count P C inf prime (fun d hd => count d hd.1) b hb pos noGcd
  exact ⟨s, hs, fun n => (props n).1, hgcd, fun n => (props n).2.1,
    C, by exact_mod_cast hC, fun n => by exact_mod_cast (props n).2.2⟩

end Erdos892

theorem OMA.solution : OMA.R_erdos_892_R1.H1 :=
  Erdos892.squarefree_reduction
