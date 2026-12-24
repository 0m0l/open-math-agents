import OMAReductions.R_oeis_a365259_R1_H1_R1
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.SmoothNumbers

-- OEIS A365259: infinitely many distinct primes occur as actual terms.
-- Credit: @Takagi-Keen

namespace ForwardGcdGreedy

open OMA.S_oeis_a365259 (Eligible)

/-- The initial values and the greedy rule, using the official eligibility predicate. -/
structure Rules (a : ℕ → ℕ) : Prop where
  first : a 1 = 1
  second : a 2 = 2
  least : ∀ n, 3 ≤ n → IsLeast {m | Eligible a n m} (a n)

theorem eligible_congr {a b : ℕ → ℕ} {n m : ℕ} (hn : 2 ≤ n)
    (hab : ∀ i, 0 < i → i < n → a i = b i) : Eligible a n m ↔ Eligible b n m := by
  have transfer {f g : ℕ → ℕ} (h : ∀ i, 0 < i → i < n → f i = g i)
      (he : Eligible f n m) : Eligible g n m := by
    obtain ⟨hm, hu, hp, hf⟩ := he
    refine ⟨hm, fun i hi hin => ?_, ?_, fun i hi hin hs => ?_⟩
    · rw [← h i hi hin]
      exact hu i hi hin
    · rw [← h (n-1) (by omega) (by omega)]
      exact hp
    · rw [← h i (by omega) hin]
      exact hf i hi hin (by simpa only [h i (by omega) hin] using hs)
  exact ⟨transfer hab, transfer (fun i hi hin => (hab i hi hin).symm)⟩

private theorem eligible_nonempty (a : ℕ → ℕ) {n : ℕ} (hn : 3 ≤ n)
    (hlarge : ∀ i, 2 ≤ i → i < n → 2 ≤ a i) : ∃ m, Eligible a n m := by
  let B := (Finset.range n).sup a + 2
  have hbound (i : ℕ) (hi : i < n) : a i < B := by
    have h : a i ≤ (Finset.range n).sup a := Finset.le_sup (f := a) (Finset.mem_range.mpr hi)
    dsimp [B]
    omega
  have hfac : B ≤ B.factorial := Nat.self_le_factorial B
  have share (i : ℕ) (hi : 2 ≤ i) (hin : i < n) : 1 < (a i).gcd B.factorial := by
    have ha := hlarge i hi hin
    rw [Nat.gcd_eq_left (Nat.dvd_factorial (by omega) (hbound i hin).le)]
    omega
  exact ⟨B.factorial, Nat.factorial_pos _, fun i _ hi => by
    have := hbound i hi
    omega, share (n-1) (by omega) (by omega), fun i hi hin _ => share i hi hin⟩

/-- Index zero is unused by the official rule. -/
noncomputable def seq (n : ℕ) : ℕ :=
  if n < 3 then n else
    sInf {m | Eligible (fun i => if _hi : i < n then seq i else 0) n m}
termination_by n

private theorem seq_of_small {n : ℕ} (hn : n < 3) : seq n = n := by
  rw [seq, if_pos hn]

private theorem seq_eq_inf {n : ℕ} (hn : 3 ≤ n) :
    seq n = sInf {m | Eligible seq n m} := by
  conv_lhs => rw [seq, if_neg (by omega)]
  congr 1
  ext m
  exact eligible_congr (by omega) (by intro i _ hi; simp [hi])

private theorem seq_large_and_least (n : ℕ) :
    (2 ≤ n → 2 ≤ seq n) ∧ (3 ≤ n → IsLeast {m | Eligible seq n m} (seq n)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 3 ≤ n
    · have hne : ({m | Eligible seq n m} : Set ℕ).Nonempty :=
        eligible_nonempty seq hn (fun i hi hin => (ih i hin).1 hi)
      have hmin : IsLeast {m | Eligible seq n m} (seq n) := by
        rw [seq_eq_inf hn]
        exact ⟨Nat.sInf_mem hne, fun _ hx => Nat.sInf_le hx⟩
      have he : Eligible seq n (seq n) := hmin.1
      have hle := Nat.gcd_le_right (seq (n-1)) he.1
      exact ⟨fun _ => le_trans he.2.2.1 hle, fun _ => hmin⟩
    · exact ⟨fun hi => by rwa [seq_of_small (by omega)], fun h => (hn h).elim⟩

theorem seq_rules : Rules seq :=
  ⟨seq_of_small (by decide), seq_of_small (by decide), fun n => (seq_large_and_least n).2⟩

theorem Rules.large {a : ℕ → ℕ} (h : Rules a) {n : ℕ} (hn : 2 ≤ n) : 2 ≤ a n := by
  rcases eq_or_lt_of_le hn with e | e
  · simpa [← e] using h.second.ge
  · have he : Eligible a n (a n) := (h.least n e).1
    exact le_trans he.2.2.1 (Nat.gcd_le_right _ he.1)

theorem Rules.positive {a : ℕ → ℕ} (h : Rules a) {n : ℕ} (hn : 0 < n) : 0 < a n := by
  by_cases h1 : n = 1
  · simp [h1, h.first]
  · have := h.large (n := n) (by omega)
    omega

private theorem distinct_of_lt {a : ℕ → ℕ} (h : Rules a) {i j : ℕ}
    (hi : 0 < i) (hij : i < j) : a i ≠ a j := by
  by_cases hj : 3 ≤ j
  · exact ((h.least j hj).1 : Eligible a j (a j)).2.1 i hi hij
  · have e : i = 1 := by omega
    have f : j = 2 := by omega
    simp [e, f, h.first, h.second]

theorem Rules.injOn {a : ℕ → ℕ} (h : Rules a) : Set.InjOn a (Set.Ioi 0) := by
  intro i hi j hj he
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (distinct_of_lt h hi hij he).elim
  · exact hij
  · exact (distinct_of_lt h hj hij he.symm).elim

private theorem gcd_gt_one_of_shared {x y r : ℕ} (hr : r.Prime) (hx : r ∣ x)
    (hy : r ∣ y) (hypos : 0 < y) : 1 < x.gcd y := by
  have hpos : 0 < x.gcd y := Nat.gcd_pos_of_pos_right _ hypos
  exact lt_of_lt_of_le hr.one_lt (Nat.le_of_dvd hpos (Nat.dvd_gcd hx hy))

/-- If no source of the gcd constraints contains q when q*c is chosen, every
smaller positive multiple k*c with k < q must have appeared earlier. -/
theorem progression_of_avoided_prime {a : ℕ → ℕ} (h : Rules a) {n q c : ℕ}
    (hn : 3 ≤ n) (hq : q.Prime) (heq : a n = q*c)
    (hprev : ¬ q ∣ a (n-1))
    (hforward : ∀ i, 2 ≤ i → i < n → i + a i = n → ¬ q ∣ a i) :
    ∀ k, 0 < k → k < q → ∃ i, 0 < i ∧ i < n ∧ a i = k*c := by
  intro k hk hkq
  have hmin := h.least n hn
  have he : Eligible a n (a n) := hmin.1
  have hc : 0 < c := by
    by_contra! hc
    have : c = 0 := by omega
    simpa [heq, this] using he.1
  by_contra! hmiss
  have share (i : ℕ) (havoid : ¬ q ∣ a i) (hg : 1 < (a i).gcd (a n)) :
      1 < (a i).gcd (k*c) := by
    obtain ⟨r, hr, hrg⟩ := Nat.exists_prime_and_dvd (n := (a i).gcd (a n)) (by omega)
    have hri := hrg.trans (Nat.gcd_dvd_left _ _)
    have hrn := hrg.trans (Nat.gcd_dvd_right _ _)
    rw [heq] at hrn
    have hrc : r ∣ c := (hr.dvd_mul.mp hrn).resolve_left (by
      intro hrq
      have e : r = q := (Nat.prime_dvd_prime_iff_eq hr hq).mp hrq
      exact havoid (e ▸ hri))
    exact gcd_gt_one_of_shared hr hri (dvd_mul_of_dvd_right hrc _) (Nat.mul_pos hk hc)
  have hnew : Eligible a n (k*c) :=
    ⟨Nat.mul_pos hk hc, fun i hi hin => hmiss i hi hin,
      share (n-1) hprev he.2.2.1,
      fun i hi hin hsum => share i (hforward i hi hin hsum) (he.2.2.2 i hi hin hsum)⟩
  have hle := hmin.2 hnew
  have hlt : k*c < a n := heq ▸ Nat.mul_lt_mul_of_pos_right hkq hc
  omega

/-- When a prime q first divides a term a(n) = q c, each positive multiple k c
with k < q has already appeared as a term. -/
theorem first_prime_progression {a : ℕ → ℕ} (h : Rules a) {n q c : ℕ}
    (hn : 3 ≤ n) (hq : q.Prime) (heq : a n = q*c)
    (hfresh : ∀ i, 0 < i → i < n → ¬ q ∣ a i) :
    ∀ k, 0 < k → k < q → ∃ i, 0 < i ∧ i < n ∧ a i = k*c := by
  exact progression_of_avoided_prime h hn hq heq (hfresh _ (by omega) (by omega))
    (fun i hi hin _ => hfresh i (by omega) hin)

/-- By any time a prime q > 2 divides a term, a full progression of length q-1
has occurred strictly earlier. -/
theorem prime_divisor_forces_progression {a : ℕ → ℕ} (h : Rules a) {i q : ℕ}
    (hi : 0 < i) (hq : q.Prime) (hq2 : 2 < q) (hqi : q ∣ a i) :
    ∃ c, 0 < c ∧ ∀ k, 0 < k → k < q → ∃ j, 0 < j ∧ j < i ∧ a j = k*c := by
  classical
  have hex : ∃ j, 0 < j ∧ q ∣ a j := ⟨i, hi, hqi⟩
  let n := Nat.find hex
  have hni : n ≤ i := Nat.find_min' hex ⟨hi, hqi⟩
  have hs : 0 < n ∧ q ∣ a n := Nat.find_spec hex
  have hfresh (i : ℕ) (hi : 0 < i) (hin : i < n) : ¬ q ∣ a i :=
    fun hd => Nat.find_min hex hin ⟨hi, hd⟩
  have hn : 3 ≤ n := by
    have hle := Nat.le_of_dvd (h.positive hs.1) hs.2
    by_contra! hlt
    have he : n = 1 ∨ n = 2 := by omega
    rcases he with he | he <;> simp only [he, h.first, h.second] at hle <;> omega
  obtain ⟨c, hc⟩ := hs.2
  have hcpos : 0 < c := by
    by_contra! hz
    have ez : c = 0 := by omega
    have hap := h.positive hs.1
    simp [hc, ez] at hap
  refine ⟨c, hcpos, fun k hk hkq => ?_⟩
  obtain ⟨j, hj, hjn, he⟩ := first_prime_progression h hn hq hc hfresh k hk hkq
  exact ⟨j, hj, lt_of_lt_of_le hjn hni, he⟩

/-- A smaller value containing all the prime divisors of the chosen value has
already appeared. This also accounts for every forward constraint due at n. -/
theorem earlier_of_prime_support {a : ℕ → ℕ} (h : Rules a) {m n : ℕ}
    (hn : 3 ≤ n) (hm : 0 < m) (hlt : m < a n)
    (hprimes : ∀ r, r.Prime → r ∣ a n → r ∣ m) :
    ∃ i, 0 < i ∧ i < n ∧ a i = m := by
  have hmin := h.least n hn
  have he : Eligible a n (a n) := hmin.1
  by_contra! hmiss
  have share (i : ℕ) (hg : 1 < (a i).gcd (a n)) : 1 < (a i).gcd m := by
    obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd (n := (a i).gcd (a n)) (by omega)
    exact gcd_gt_one_of_shared hr (hd.trans (Nat.gcd_dvd_left _ _))
      (hprimes r hr (hd.trans (Nat.gcd_dvd_right _ _))) hm
  exact (not_le_of_gt hlt) (hmin.2
    ⟨hm, fun i hi hin => hmiss i hi hin, share _ he.2.2.1,
      fun i hi hin hs => share i (he.2.2.2 i hi hin hs)⟩)

/-- These are exactly the older terms that impose an extra gcd condition at n. -/
def Due (a : ℕ → ℕ) (i n : ℕ) : Prop := 2 ≤ i ∧ i < n ∧ i + a i = n

/-- All gcd conditions at this position can be met by the single prime p. -/
def Opportunity (a : ℕ → ℕ) (p n : ℕ) : Prop :=
  3 ≤ n ∧ p ∣ a (n-1) ∧ ∀ i, Due a i n → p ∣ a i

private theorem share_prime {p x y : ℕ} (hp : p.Prime) (hx : p ∣ x) (hy : p ∣ y)
    (hpos : 0 < y) : 1 < x.gcd y :=
  lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hpos) (Nat.dvd_gcd hx hy))

/-- A p-compatible position whose selected value reaches m certifies that the
multiple m of p was already taken there or earlier. -/
theorem appears_by_opportunity {a : ℕ → ℕ} (h : Rules a) {p m n : ℕ}
    (hp : p.Prime) (hm : 0 < m) (hpm : p ∣ m) (op : Opportunity a p n)
    (hle : m ≤ a n) : ∃ i, 0 < i ∧ i ≤ n ∧ a i = m := by
  obtain ⟨hn, hprev, hdue⟩ := op
  rcases eq_or_lt_of_le hle with he | hlt
  · exact ⟨n, by omega, le_rfl, he.symm⟩
  by_contra! hmiss
  have he : Eligible a n m :=
    ⟨hm, fun i hi hin => hmiss i hi hin.le, share_prime hp hprev hpm hm,
      fun i hi hin hs => share_prime hp (hdue i ⟨hi, hin, hs⟩) hpm hm⟩
  exact (not_le_of_gt hlt) ((h.least n hn).2 he)

private def pending (a : ℕ → ℕ) (t : ℕ) : Finset ℕ :=
  (Finset.Icc 2 t).filter fun i => t < i + a i

open Classical in
private noncomputable def clear (a : ℕ → ℕ) (t : ℕ) : Finset ℕ :=
  (Finset.Icc 3 t).filter fun n => ∀ i, ¬ Due a i n

/-- An outstanding edge at a cut uses a source but no arrival. Counting distinct
arrivals bounds the outstanding edges even when several edges land together. -/
private theorem pending_le_clear (a : ℕ → ℕ) (t : ℕ) :
    (pending a t).card ≤ (clear a t).card + 1 := by
  classical
  let I := Finset.Icc 2 t
  let J := Finset.Icc 3 t
  have hmap : J \ clear a t ⊆ (I \ pending a t).image (fun i => i + a i) := by
    intro n hn
    obtain ⟨hnJ, hnF⟩ := Finset.mem_sdiff.mp hn
    have hnT := (Finset.mem_Icc.mp hnJ).2
    have hex : ∃ i, Due a i n := by
      by_contra! hno
      exact hnF (Finset.mem_filter.mpr ⟨hnJ, hno⟩)
    obtain ⟨i, hi, hin, hs⟩ := hex
    refine Finset.mem_image.mpr ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hi, by omega⟩, ?_⟩, hs⟩
    intro hp
    have := (Finset.mem_filter.mp hp).2
    omega
  have hc := (Finset.card_le_card hmap).trans Finset.card_image_le
  have hI := Finset.card_sdiff_add_card_eq_card (show pending a t ⊆ I from Finset.filter_subset _ _)
  have hJ := Finset.card_sdiff_add_card_eq_card (show clear a t ⊆ J from Finset.filter_subset _ _)
  have hsize : I.card ≤ J.card + 1 := by simp only [I, J, Nat.card_Icc]; omega
  omega

/-- Many positions in any sufficiently long prefix have no incoming forward edge. -/
theorem many_clear_positions {a : ℕ → ℕ} (h : Rules a) (B : ℕ) :
    ∃ F : Finset ℕ, B < F.card ∧ ∀ n ∈ F, 3 ≤ n ∧ n ≤ 4*B+9 ∧ ∀ i, ¬ Due a i n := by
  classical
  let L := 2*(B+2)
  let u := 1+L
  let v := 1+2*L
  let D := Finset.Icc 2 v
  let small := D.filter fun i => a i < L
  have hsmall : small.card ≤ L := by
    have hh : small.card ≤ (Finset.range L).card := by
      apply Finset.card_le_card_of_injOn a
      · intro i hi
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · intro i hi j hj he
        have hx := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1
        have hy := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
        exact h.injOn (by change 0 < i; omega) (by change 0 < j; omega) he
    simpa using hh
  have cover : D \ small ⊆ pending a u ∪ pending a v := by
    intro i hi
    obtain ⟨hD, hS⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨h2, hiv⟩ := Finset.mem_Icc.mp hD
    have hL : L ≤ a i := by
      by_contra! hh
      exact hS (Finset.mem_filter.mpr ⟨hD, hh⟩)
    by_cases hiu : i ≤ u
    · apply Finset.mem_union_left
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h2, hiu⟩, by dsimp [u]; omega⟩
    · apply Finset.mem_union_right
      exact Finset.mem_filter.mpr ⟨hD, by dsimp [u] at hiu; dsimp [v]; omega⟩
  have hcover := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  have hpartition := Finset.card_sdiff_add_card_eq_card (show small ⊆ D from Finset.filter_subset _ _)
  have hD : D.card = 2*L := by simp only [D, v, Nat.card_Icc]; omega
  have enough : ∃ t, t ≤ v ∧ B+1 < (pending a t).card := by
    by_cases hu : B+1 < (pending a u).card
    · exact ⟨u, by dsimp [u,v]; omega, hu⟩
    · refine ⟨v, le_rfl, ?_⟩
      dsimp [L] at hD hsmall
      omega
  obtain ⟨t, ht, hp⟩ := enough
  have hclear := pending_le_clear a t
  refine ⟨clear a t, by omega, ?_⟩
  intro n hn
  obtain ⟨hI, hfree⟩ := Finset.mem_filter.mp hn
  obtain ⟨h3, hnt⟩ := Finset.mem_Icc.mp hI
  exact ⟨h3, by dsimp [v, L] at ht; omega, hfree⟩

open Finset
open OMA.S_oeis_a365259 (Eligible)

private def valueRank (S : Finset ℕ) (x : ℕ) := (S.filter (· < x)).card

private theorem rank_mono (S : Finset ℕ) : Monotone (valueRank S) := by
  intro x y hxy
  exact card_le_card (fun z hz => mem_filter.mpr
    ⟨(mem_filter.mp hz).1, lt_of_lt_of_le (mem_filter.mp hz).2 hxy⟩)

private theorem rank_lt {S : Finset ℕ} {x y : ℕ} (hx : x ∈ S) (hxy : x < y) :
    valueRank S x < valueRank S y := by
  apply card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz => mem_filter.mpr
    ⟨(mem_filter.mp hz).1, lt_trans (mem_filter.mp hz).2 hxy⟩, ?_⟩
  intro he
  have him : x ∈ S.filter (· < y) := mem_filter.mpr ⟨hx, hxy⟩
  rw [← he] at him
  exact (lt_irrefl x) (mem_filter.mp him).2

private theorem rank_inj (S : Finset ℕ) : Set.InjOn (valueRank S) (S : Set ℕ) := by
  intro x hx y hy he
  rcases lt_trichotomy x y with h | h | h
  · exact ((rank_lt hx h).ne he).elim
  · exact h
  · exact ((rank_lt hy h).ne he.symm).elim

private def position (S : Finset ℕ) (c k : ℕ) := valueRank S ((k+1)*c)
private def gap (S : Finset ℕ) (c k : ℕ) := position S c (k+1) - position S c k
private def shortGaps (S : Finset ℕ) (L c : ℕ) := (range (2*L)).filter (fun k => gap S c k ≤ 32)

private theorem enough_short_gaps (S : Finset ℕ) {L : ℕ} (hs : S.card ≤ 32*L) (c : ℕ) :
    L ≤ (shortGaps S L c).card := by
  let D := range (2*L) \ shortGaps S L c
  have hmono : Monotone (position S c) :=
    fun _ _ h => rank_mono S (Nat.mul_le_mul_right c (Nat.succ_le_succ h))
  have hsum : ∑ k ∈ range (2*L), gap S c k ≤ 32*L := by
    rw [show (fun k => gap S c k) = (fun k => position S c (k+1)-position S c k) from rfl,
      sum_range_tsub hmono]
    have hb : position S c (2*L) ≤ S.card := card_le_card (filter_subset _ _)
    omega
  have sub : D ⊆ range (2*L) := sdiff_subset
  have each (k : ℕ) (hk : k ∈ D) : 33 ≤ gap S c k := by
    obtain ⟨hk', hg⟩ := mem_sdiff.mp hk
    by_contra! hsmall
    exact hg (mem_filter.mpr ⟨hk', by omega⟩)
  have lo := sum_le_sum each
  have hi := Finset.sum_le_sum_of_subset_of_nonneg sub (f := gap S c) (by intros; positivity)
  have part := card_sdiff_add_card_eq_card (show shortGaps S L c ⊆ range (2*L) from filter_subset _ _)
  change D.card + _ = _ at part
  simp only [sum_const, smul_eq_mul] at lo
  rw [card_range] at part
  omega

/-- At most 1024 different positive common differences can each give a full
progression c,2c,...,(2L+1)c inside a set of at most 32L values. Count short
gaps in the sorted set: their two endpoints determine their common difference. -/
theorem long_row_count (S C : Finset ℕ) {L : ℕ} (hL : 0 < L) (hs : S.card ≤ 32*L)
    (rows : ∀ c ∈ C, 0 < c ∧ ∀ k, k ≤ 2*L → (k+1)*c ∈ S) : C.card ≤ 1024 := by
  let A := C.sigma (fun c => shortGaps S L c)
  let key (v : (c : ℕ) × ℕ) := ((v.2+1)*v.1, gap S v.1 v.2)
  have lower : C.card*L ≤ A.card := by
    simpa [A, Finset.card_sigma] using
      (sum_le_sum (s := C) (fun c _ => enough_short_gaps S hs c))
  have info {v : (c : ℕ) × ℕ} (hv : v ∈ A) :
      0 < v.1 ∧ (v.2+1)*v.1 ∈ S ∧ (v.2+2)*v.1 ∈ S ∧
      0 < gap S v.1 v.2 ∧ gap S v.1 v.2 ≤ 32 := by
    obtain ⟨hc, hk⟩ := mem_sigma.mp hv
    obtain ⟨hkr, hgap⟩ := mem_filter.mp hk
    have hkL := mem_range.mp hkr
    obtain ⟨hcp, hr⟩ := rows _ hc
    have hx := hr v.2 (by omega)
    have hy := hr (v.2+1) (by omega)
    have hlt : (v.2+1)*v.1 < (v.2+2)*v.1 := Nat.mul_lt_mul_of_pos_right (by omega) hcp
    exact ⟨hcp, hx, hy, Nat.sub_pos_of_lt (rank_lt hx hlt), hgap⟩
  have upper : A.card ≤ (S ×ˢ Icc 1 32).card := by
    apply card_le_card_of_injOn key
    · intro v hv
      obtain ⟨_, hx, _, hlo, hhi⟩ := info hv
      exact mem_product.mpr ⟨hx, mem_Icc.mpr ⟨hlo, hhi⟩⟩
    · rintro ⟨c,k⟩ hv ⟨d,j⟩ hw he
      obtain ⟨hcp, hx, hy, hgap, _⟩ := info hv
      obtain ⟨hdp, hx', hy', hgap', _⟩ := info hw
      have he1 : (k+1)*c = (j+1)*d := congrArg Prod.fst he
      have he2 : gap S c k = gap S d j := congrArg Prod.snd he
      change 0 < valueRank S ((k+2)*c) - valueRank S ((k+1)*c) at hgap
      change 0 < valueRank S ((j+2)*d) - valueRank S ((j+1)*d) at hgap'
      change valueRank S ((k+2)*c) - valueRank S ((k+1)*c) =
        valueRank S ((j+2)*d) - valueRank S ((j+1)*d) at he2
      rw [he1] at he2 hgap
      have hrank : valueRank S ((k+2)*c) = valueRank S ((j+2)*d) := by omega
      have hxy : (k+2)*c = (j+2)*d := rank_inj S hy hy' hrank
      have hcd : c = d := by nlinarith only [he1, hxy]
      subst d
      have hkj : k = j := by
        have := Nat.eq_of_mul_eq_mul_right (show 0 < c from hcp) he1
        omega
      subst j
      rfl
  rw [card_product, Nat.card_Icc] at upper
  have bound : A.card ≤ 1024*L := by omega
  exact Nat.le_of_mul_le_mul_right (lower.trans bound) hL

private def prefixValues (a : ℕ → ℕ) (N : ℕ) := (Icc 1 N).image a

private theorem prefix_card (a : ℕ → ℕ) (N : ℕ) : (prefixValues a N).card ≤ N := by
  simpa [prefixValues, Nat.card_Icc] using (card_image_le (f := a) (s := Icc 1 N))

private theorem row_needs_space {a : ℕ → ℕ} {N K c : ℕ} (hc : 0 < c)
    (hr : ∀ k, 0 < k → k ≤ K → ∃ j, 0 < j ∧ j ≤ N ∧ a j = k*c) : K ≤ N := by
  have hh : (Icc 1 K).card ≤ (prefixValues a N).card := by
    apply card_le_card_of_injOn (fun k => k*c)
    · intro k hk
      obtain ⟨j, hj, hjN, hx⟩ := hr k (mem_Icc.mp hk).1 (mem_Icc.mp hk).2
      exact mem_image.mpr ⟨j, mem_Icc.mpr ⟨hj,hjN⟩, hx⟩
    · intro i _ j _ he
      exact Nat.eq_of_mul_eq_mul_right hc he
  exact (by simpa [Nat.card_Icc] using hh : K ≤ (prefixValues a N).card) |>.trans (prefix_card a N)

private theorem prime_le_index {a : ℕ → ℕ} (h : Rules a) {q i : ℕ}
    (hi : 0 < i) (hq : q.Prime) (hq2 : 2 < q) (hd : q ∣ a i) : q ≤ i := by
  obtain ⟨c, hc, hr⟩ := prime_divisor_forces_progression h hi hq hq2 hd
  have hh : q-1 ≤ i-1 := row_needs_space (a := a) hc (by
    intro k hk hkq
    obtain ⟨j,hj,hji,hv⟩ := hr k hk (by omega)
    exact ⟨j,hj,by omega,hv⟩)
  omega

private theorem smooth_value_bound {a : ℕ → ℕ} (h : Rules a) {i M : ℕ} (hi : 0 < i)
    (hM : 0 < M) (hd : ∀ q, q.Prime → q ∣ a i → q ∣ M) : a i ≤ i*M := by
  by_cases hi3 : 3 ≤ i
  · by_contra! hlarge
    have hh : i ≤ i-1 := row_needs_space (a := a) hM (by
      intro k hk hki
      obtain ⟨j, hj, hji, hx⟩ := earlier_of_prime_support h hi3 (Nat.mul_pos hk hM)
        (lt_of_le_of_lt (Nat.mul_le_mul_right M hki) hlarge)
        (fun q hq hdiv => dvd_mul_of_dvd_right (hd q hq hdiv) k)
      exact ⟨j, hj, by omega, hx⟩)
    omega
  · have hs : i = 1 ∨ i = 2 := by omega
    rcases hs with rfl | rfl <;> simp [h.first,h.second] <;> omega

private noncomputable def indexAt (a : ℕ → ℕ) (v : ℕ) : ℕ := by
  classical
  exact if ex : ∃ i, 0 < i ∧ a i = v then Nat.find ex else 0

private theorem indexAt_spec {a : ℕ → ℕ} (h : Rules a) {i v : ℕ} (hi : 0 < i)
    (he : a i = v) : indexAt a v = i := by
  classical
  have ex : ∃ i, 0 < i ∧ a i = v := ⟨i,hi,he⟩
  simp only [indexAt, dif_pos ex]
  obtain ⟨ht, htval⟩ := Nat.find_spec ex
  exact h.injOn ht hi (htval.trans he.symm)

private def rowsIn (S : Finset ℕ) (L : ℕ) :=
  S.filter (fun c => 0 < c ∧ ∀ k ∈ range (2*L+1), (k+1)*c ∈ S)

private theorem rows_card (S : Finset ℕ) {L : ℕ} (hL : 0 < L) (hS : S.card ≤ 32*L) :
    (rowsIn S L).card ≤ 1024 := by
  apply long_row_count S _ hL hS
  intro c hc
  obtain ⟨_, hcp, hr⟩ := mem_filter.mp hc
  exact ⟨hcp,fun k hk => hr k (mem_range.mpr (by omega))⟩

private noncomputable def possibleStarts (a : ℕ → ℕ) (q L : ℕ) :=
  ((Icc 1 32).image (fun k => indexAt a (q*k) + q*k)) ∪
  ((rowsIn (prefixValues a (32*L)) L).image (fun c => indexAt a (q*c)))

private theorem starts_card (a : ℕ → ℕ) (q : ℕ) {L : ℕ} (hL : 0 < L) :
    (possibleStarts a q L).card ≤ 1056 := by
  have hr := rows_card _ hL (prefix_card a (32*L))
  exact (card_union_le _ _).trans (by
    have h1 := card_image_le (f := fun k => indexAt a (q*k) + q*k) (s := Icc 1 32)
    have h2 := card_image_le (f := fun c => indexAt a (q*c)) (s := rowsIn (prefixValues a (32*L)) L)
    rw [Nat.card_Icc] at h1
    omega)

private theorem start_mem {a : ℕ → ℕ} (h : Rules a) {q L s : ℕ} (hq : q.Prime)
    (hsize : 2*L+1 < q) (hs : 3 ≤ s) (hsN : s ≤ 32*L) (hdiv : q ∣ a s)
    (hprev : ¬ q ∣ a (s-1)) : s ∈ possibleStarts a q L := by
  classical
  by_cases harrow : ∃ i, Due a i s ∧ q ∣ a i
  · obtain ⟨i, ⟨hi, hin, harr⟩, k, hv⟩ := harrow
    have hp := h.positive (n := i) (by omega)
    have hkp : 0 < k := by by_contra! hz; simp [show k=0 by omega] at hv; omega
    have hkle : k ≤ 32 := by
      by_contra! hbig
      have hprod := Nat.mul_le_mul (by omega : L+1 ≤ q) (by omega : 33 ≤ k)
      nlinarith only [hprod,harr,hv,hsN]
    apply mem_union_left
    exact mem_image.mpr ⟨k, mem_Icc.mpr ⟨hkp,hkle⟩, by rw [indexAt_spec h (by omega) hv, ← hv, harr]⟩
  · obtain ⟨c, hv⟩ := hdiv
    have hpos := h.positive (n := s) (by omega)
    have hc : 0 < c := by by_contra! hz; simp [show c=0 by omega] at hv; omega
    have avoid (i : ℕ) (hi : 2 ≤ i) (hin : i < s) (hsum : i+a i = s) : ¬ q ∣ a i :=
      fun hd => harrow ⟨i, ⟨hi,hin,hsum⟩, hd⟩
    have prog := progression_of_avoided_prime h hs hq hv hprev avoid
    have row (k : ℕ) (hk : k ≤ 2*L) : (k+1)*c ∈ prefixValues a (32*L) := by
      obtain ⟨j,hj,hjs,hx⟩ := prog (k+1) (by omega) (by omega)
      exact mem_image.mpr ⟨j, mem_Icc.mpr ⟨hj,by omega⟩, hx⟩
    have memrow : c ∈ rowsIn (prefixValues a (32*L)) L := mem_filter.mpr
      ⟨by simpa using row 0 (by omega), hc, fun k hk => row k (by have := mem_range.mp hk; omega)⟩
    exact mem_union_right _ (mem_image.mpr ⟨c,memrow,indexAt_spec h (by omega) hv⟩)

private theorem start_of_run {a : ℕ → ℕ} (h : Rules a) {q : ℕ} (hq2 : 2 < q)
    (t : ℕ) (ht : 0 < t) (hd : q ∣ a t) :
    ∃ s, 3 ≤ s ∧ s ≤ t ∧ ¬ q ∣ a (s-1) ∧ ∀ j, s ≤ j → j ≤ t → q ∣ a j := by
  induction t with
  | zero => omega
  | succ t ih =>
    have ht2 : 2 ≤ t := by
      by_contra! hlt
      have ht' : t = 0 ∨ t = 1 := by omega
      rcases ht' with rfl | rfl
      · rw [h.first] at hd
        have := Nat.le_of_dvd (by decide : 0 < 1) hd
        omega
      · rw [h.second] at hd
        have := Nat.le_of_dvd (by decide : 0 < 2) hd
        omega
    by_cases hdt : q ∣ a t
    · obtain ⟨s,h3,hst,hp,inside⟩ := ih (by omega) hdt
      refine ⟨s,h3,by omega,hp,fun j hj hjt => ?_⟩
      rcases eq_or_lt_of_le hjt with rfl | hlt
      · exact hd
      · exact inside j hj (by omega)
    · exact ⟨t+1,by omega,le_rfl,by simpa using hdt,
        fun j h1 h2 => (le_antisymm h2 h1) ▸ hd⟩

private noncomputable def firstExit (a : ℕ → ℕ) (q s : ℕ) : ℕ := by
  classical
  exact if ex : ∃ j, s ≤ j ∧ ¬ q ∣ a j then Nat.find ex else 0

private noncomputable def largeExits (a : ℕ → ℕ) (L : ℕ) : Finset ℕ :=
  (Nat.primesLE (32*L)).biUnion (fun q => (possibleStarts a q L).image (firstExit a q))

private theorem exit_mem {a : ℕ → ℕ} (h : Rules a) {q n L : ℕ} (hq : q.Prime)
    (hL : 0 < L) (hsize : 2*L+1 < q) (hn : 3 ≤ n) (hnN : n ≤ 32*L)
    (hprev : q ∣ a (n-1)) (hcur : ¬ q ∣ a n) : n ∈ largeExits a L := by
  classical
  have hq2 : 2 < q := by omega
  have hqN := prime_le_index h (by omega : 0 < n-1) hq hq2 hprev
  obtain ⟨s,h3,hsn,hbefore,hins⟩ := start_of_run h hq2 (n-1) (by omega) hprev
  have hstart := start_mem h hq hsize h3 (by omega) (hins s le_rfl hsn) hbefore
  have ex : ∃ j, s ≤ j ∧ ¬ q ∣ a j := ⟨n,by omega,hcur⟩
  have hfirst : firstExit a q s = n := by
    simp only [firstExit, dif_pos ex]
    apply le_antisymm (Nat.find_min' ex ⟨by omega,hcur⟩)
    by_contra! hlt
    obtain ⟨hlo, hnq⟩ := Nat.find_spec ex
    exact hnq (hins _ hlo (by omega))
  exact mem_biUnion.mpr ⟨q,Nat.mem_primesLE.mpr ⟨by omega,hq⟩,
    mem_image.mpr ⟨s,hstart,hfirst⟩⟩

private theorem exits_card (a : ℕ → ℕ) {L : ℕ} (hL : 0 < L) :
    (largeExits a L).card ≤ 1056 * Nat.primeCounting (32*L) := by
  calc (largeExits a L).card ≤ ∑ q ∈ Nat.primesLE (32*L),
      ((possibleStarts a q L).image (firstExit a q)).card := card_biUnion_le
    _ ≤ ∑ _q ∈ Nat.primesLE (32*L), 1056 := sum_le_sum
      (fun q _ => card_image_le.trans (starts_card a q hL))
    _ = _ := by simp [Nat.primesLE_card_eq_primeCounting, Nat.mul_comm]

private theorem few_primes_at_scale :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → 1056 * Nat.primeCounting (32*L) ≤ L := by
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp
    (Chebyshev.eventually_primeCounting_le (ε := 1) zero_lt_one)
  obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp
    ((Filter.tendsto_atTop.mp Real.tendsto_log_atTop) (1056*32*(Real.log 4+1)))
  obtain ⟨K, hK⟩ := exists_nat_ge (max 2 (max R S))
  refine ⟨K, fun L hL => ?_⟩
  let x : ℝ := 32 * L
  have hKL : (K : ℝ) ≤ L := by exact_mod_cast hL
  have hLx : (L : ℝ) ≤ x := by dsimp [x]; linarith [show (0:ℝ) ≤ L by positivity]
  have hmax : max 2 (max R S) ≤ x := hK.trans (hKL.trans hLx)
  have hx2 : 2 ≤ x := le_trans (le_max_left _ _) hmax
  have hxR : R ≤ x := (le_max_left R S).trans ((le_max_right _ _).trans hmax)
  have hxS : S ≤ x := (le_max_right R S).trans ((le_max_right _ _).trans hmax)
  have hfloor : ⌊x⌋₊ = 32*L := by
    rw [show x = ((32*L : ℕ) : ℝ) by simp [x]]
    exact Nat.floor_natCast _
  have hcount := hR x hxR
  rw [hfloor] at hcount
  have hlog := hS x hxS
  have hpos : 0 < Real.log x := Real.log_pos (by linarith)
  have hscaled := mul_le_mul_of_nonneg_left hcount (show (0:ℝ) ≤ 1056 by norm_num)
  have hfinal : (1056 : ℝ) * Nat.primeCounting (32*L) ≤ L := by
    apply hscaled.trans
    rw [← mul_div_assoc, div_le_iff₀ hpos]
    have hmult := mul_le_mul_of_nonneg_left hlog (show (0:ℝ) ≤ L by positivity)
    dsimp [x] at *
    linarith
  exact_mod_cast hfinal

private theorem choose_scale (B : ℕ) :
    ∃ L : ℕ, 0 < L ∧ 1056 * Nat.primeCounting (32*L) ≤ L ∧
      ((32*L*B.factorial).smoothNumbersUpTo (B+1)).card ≤ L := by
  obtain ⟨L₀, hpr⟩ := few_primes_at_scale
  let A := 2 ^ (Nat.primesBelow (B+1)).card
  let D := 32*B.factorial+1
  let K := max (L₀+1) (A*D)
  have hK : 0 < K := lt_of_lt_of_le (by omega : 0 < L₀+1) (le_max_left _ _)
  have hKK : K ≤ K*K := by nlinarith only [Nat.mul_le_mul_left K (show 1 ≤ K by omega)]
  have hL₀ : L₀ ≤ K*K := (by dsimp [K]; omega : L₀ ≤ K).trans hKK
  refine ⟨K*K, Nat.mul_pos hK hK, hpr _ hL₀, ?_⟩
  apply (Nat.smoothNumbersUpTo_card_le _ _).trans
  change A * _ ≤ K*K
  have hD : 32*B.factorial ≤ D*D := by dsimp [D]; nlinarith
  have hbound : 32*(K*K)*B.factorial ≤ (D*K)*(D*K) := by
    nlinarith only [Nat.mul_le_mul_right (K*K) hD]
  have hsqrt : Nat.sqrt (32*(K*K)*B.factorial) ≤ D*K :=
    (Nat.sqrt_le_sqrt hbound).trans_eq (Nat.sqrt_eq _)
  calc A * _ ≤ A*(D*K) := Nat.mul_le_mul_left A hsqrt
       _ = (A*D)*K := by ring
       _ ≤ K*K := Nat.mul_le_mul_right K (le_max_right _ _)

/-- Infinitely many distinct primes occur as terms of A365259. -/
theorem unbounded_actual_primes {a : ℕ → ℕ} (h : Rules a) (B : ℕ) :
    ∃ q, q.Prime ∧ B < q ∧ ∃ i, 0 < i ∧ a i = q := by
  classical
  by_contra habsent
  obtain ⟨L, hL, hpr, hsmooth⟩ := choose_scale B
  obtain ⟨F, hFcard, hF⟩ := many_clear_positions h (4*L+1)
  let small := (Icc 1 (2*L+1)).image (indexAt a)
  let smooth := ((32*L*B.factorial).smoothNumbersUpTo (B+1)).image (fun x => indexAt a x + 1)
  have hcover : F ⊆ (small ∪ smooth) ∪ largeExits a L := by
    intro n hmem
    obtain ⟨hn, hmax, hfree⟩ := hF n hmem
    have hN : n ≤ 32*L := by omega
    have hnpos := h.positive (n := n) (by omega)
    by_cases low : a n ≤ 2*L+1
    · exact mem_union_left _ (mem_union_left _ (mem_image.mpr
        ⟨a n,mem_Icc.mpr ⟨hnpos,low⟩,indexAt_spec h (by omega) rfl⟩))
    have hi : 0 < n-1 := by omega
    by_cases smoothPrev : ∀ q, q.Prime → q ∣ a (n-1) → q ≤ B
    · have hsize : a (n-1) ≤ (n-1)*B.factorial := smooth_value_bound h hi
        (Nat.factorial_pos _) (fun q hq hd => Nat.dvd_factorial hq.pos (smoothPrev q hq hd))
      have hs : a (n-1) ∈ (32*L*B.factorial).smoothNumbersUpTo (B+1) :=
        Nat.mem_smoothNumbersUpTo.mpr ⟨hsize.trans (Nat.mul_le_mul_right _ (by omega)),
          Nat.mem_smoothNumbers'.mpr (fun q hq hd => Nat.lt_succ_of_le (smoothPrev q hq hd))⟩
      exact mem_union_left _ (mem_union_right _ (mem_image.mpr
        ⟨a (n-1), hs, by rw [indexAt_spec h hi rfl]; omega⟩))
    · push Not at smoothPrev
      obtain ⟨q,hq,hd,hB⟩ := smoothPrev
      have hlarge : a n < q := by
        by_contra! hle
        obtain ⟨j, hj, _, hx⟩ := appears_by_opportunity h hq hq.pos dvd_rfl
          ⟨hn,hd,fun i harr => (hfree i harr).elim⟩ hle
        exact habsent ⟨q,hq,hB,j,hj,hx⟩
      have hnot : ¬ q ∣ a n := fun hdiv => hlarge.not_ge (Nat.le_of_dvd hnpos hdiv)
      exact mem_union_right _ (exit_mem h hq hL (by omega) hn hN hd hnot)
  have hsmall : small.card ≤ 2*L+1 := by
    exact card_image_le.trans (by simp [Nat.card_Icc])
  have hs : smooth.card ≤ L := card_image_le.trans hsmooth
  have hx := (exits_card a hL).trans hpr
  have h1 := (card_le_card hcover).trans (card_union_le _ _)
  have h2 := card_union_le small smooth
  omega

end ForwardGcdGreedy

theorem OMA.solution : OMA.R_oeis_a365259_R1_H1_R1.H1 := by
  exact ⟨ForwardGcdGreedy.seq, ForwardGcdGreedy.seq_rules.first,
    ForwardGcdGreedy.seq_rules.second, ForwardGcdGreedy.seq_rules.least,
    ForwardGcdGreedy.unbounded_actual_primes ForwardGcdGreedy.seq_rules⟩
