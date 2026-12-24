import OMAReductions.R_OeisA87207_conjecture_R1

/-!
Credit: @MBimrose

Reduction R2 for `OeisA87207.conjecture.R1.H2`.

The target `OMA.R_OeisA87207_conjecture_R1.H2` follows from two hypotheses:

* `H1` (pair hypothesis): every pair state `{0,d}` with `d > 0` terminates,
  and so does the state obtained by adjoining `0` to its `T`-successor.
* `H2` (large-core hypothesis): every state containing `0` with at least
  three bits whose mask is not a perfect power terminates, directly and
  after adjoining `0` to its `T`-successor.

The file is self-contained apart from the imported target module and is
conditional: both hypotheses remain open.
-/

open OeisA87207
open scoped BigOperators

namespace OMA.R_OeisA87207_conjecture_R1_H2_R2

/-- Zero-based index `pi(p) - 1` of a prime `p`. -/
private def ind (p : ℕ) : ℕ := Nat.primeCounting p - 1

/-- Binary mask with set bits `S`. -/
private def mask (S : Finset ℕ) : ℕ := ∑ i ∈ S, 2 ^ i

/-- Set of zero-based prime indices of the prime divisors of `n`. -/
private def idxSet (n : ℕ) : Finset ℕ := n.primeFactors.image ind

/-- Successor on masks: prime indices of the prime divisors of `mask S`. -/
private def T (S : Finset ℕ) : Finset ℕ := idxSet (mask S)

/-- Termination of a mask state under `T`. -/
private def Term (S : Finset ℕ) : Prop := ∃ k : ℕ, (T^[k]) S = ∅

/-- Termination of an integer under `a`. -/
private def Reaches (n : ℕ) : Prop := ∃ k : ℕ, (a^[k]) n = 0

lemma ind_two : ind 2 = 0 := by
  unfold ind
  decide +kernel

lemma ind_inj {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : ind p = ind q) : p = q := by
  unfold ind Nat.primeCounting Nat.primeCounting' at h
  rw [Nat.count_succ_eq_succ_count hp, Nat.count_succ_eq_succ_count hq,
    Nat.add_sub_cancel, Nat.add_sub_cancel] at h
  simpa only [Nat.nth_count hp, Nat.nth_count hq] using
    congrArg (Nat.nth Nat.Prime) h

lemma mask_eq_zero_iff {S : Finset ℕ} : mask S = 0 ↔ S = ∅ := by
  constructor
  · intro h
    by_contra hne
    have hpos : 0 < mask S := by
      unfold mask
      exact Finset.sum_pos (fun i _ => pow_pos (by norm_num) i)
        (Finset.nonempty_iff_ne_empty.mpr hne)
    omega
  · rintro rfl
    simp [mask]

lemma a_mask (S : Finset ℕ) : a (mask S) = mask (T S) := by
  unfold a mask T idxSet
  rw [Nat.support_factorization]
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro p hp
    rfl
  · intro p hp q hq hpq
    exact ind_inj (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq) hpq

lemma a_iter_mask (S : Finset ℕ) (k : ℕ) :
    (a^[k]) (mask S) = mask ((T^[k]) S) := by
  induction k generalizing S with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [ih S, a_mask]

lemma term_iff_reaches (S : Finset ℕ) : Term S ↔ Reaches (mask S) := by
  unfold Term Reaches
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [a_iter_mask, hk, mask]
    simp
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hm : mask ((T^[k]) S) = 0 := by
      rw [← a_iter_mask]
      exact hk
    exact (mask_eq_zero_iff.mp hm)

lemma mask_empty : mask ∅ = 0 := by simp [mask]

lemma mask_singleton (i : ℕ) : mask {i} = 2 ^ i := by simp [mask]

lemma mask_pair {a b : ℕ} (hab : a ≠ b) : mask {a, b} = 2 ^ a + 2 ^ b := by
  rw [mask, Finset.sum_pair hab]

lemma mask_mono_zero {S : Finset ℕ} (hS : S.Nonempty) : 0 < mask S := by
  unfold mask
  exact Finset.sum_pos (fun i _ => pow_pos (by norm_num) i) hS

lemma T_empty : T ∅ = ∅ := by
  simp [T, idxSet, mask, Nat.primeFactors_zero]

lemma T_zero : T {0} = ∅ := by
  simp [T, idxSet, mask, Nat.primeFactors_one]

lemma T_singleton_succ (i : ℕ) : T {i + 1} = {0} := by
  unfold T idxSet
  rw [mask_singleton, Nat.primeFactors_pow_succ, Nat.prime_two.primeFactors]
  simp [ind_two]

lemma term_empty : Term ∅ := ⟨0, rfl⟩

lemma term_of_T {S : Finset ℕ} (h : Term (T S)) : Term S := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩

lemma term_zero : Term {0} := by
  apply term_of_T
  rw [T_zero]
  exact term_empty

lemma term_singleton (i : ℕ) : Term {i} := by
  rcases i with _ | i
  · exact term_zero
  · apply term_of_T
    rw [T_singleton_succ]
    exact term_zero

lemma term_iff_term_T_of_nonempty {S : Finset ℕ} (hS : S.Nonempty) :
    Term S ↔ Term (T S) := by
  constructor
  · rintro ⟨k, hk⟩
    rcases k with _ | k
    · simp at hk
      exact absurd hk hS.ne_empty
    · exact ⟨k, by rw [Function.iterate_succ_apply] at hk; exact hk⟩
  · exact term_of_T

-- ### Shift and pair normalization

/-- Shifting every element of `S` by `c` multiplies the mask by `2 ^ c`. -/
lemma mask_shift (S : Finset ℕ) (c : ℕ) :
    mask (S.image (fun i => i + c)) = 2 ^ c * mask S := by
  unfold mask
  rw [Finset.sum_image (fun x _ y _ h => Nat.add_right_cancel h), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_add]
  ring

/-- For a nonempty `S` and `0 < c`, `T` of the shifted set is the `T`-image
with `0` adjoined (corresponding to the factor `2 ^ c`). -/
lemma T_shift {S : Finset ℕ} (hS : S.Nonempty) (c : ℕ) (hc : 0 < c) :
    T (S.image (fun i => i + c)) = insert 0 (T S) := by
  unfold T idxSet
  rw [mask_shift]
  have h2 : (2 : ℕ) ^ c ≠ 0 := by positivity
  have hm : mask S ≠ 0 := by
    intro h
    exact hS.ne_empty (mask_eq_zero_iff.mp h)
  rw [Nat.primeFactors_mul h2 hm, Nat.primeFactors_pow 2 (by omega),
    Nat.prime_two.primeFactors, Finset.image_union, Finset.image_singleton, ind_two,
    Finset.insert_eq]

/-- A two-element set `{a, b}` with `a < b` has the same `T`-image as the
normalized pair `{0, b}` if `a = 0`, and as `insert 0 (T {0, b - a})`
otherwise. -/
lemma T_pair_shift {a b : ℕ} (hab : a < b) :
    T ({a, b} : Finset ℕ) =
      if a = 0 then T {0, b} else insert 0 (T {0, b - a}) := by
  by_cases ha : a = 0
  · rw [if_pos ha, ha]
  · rw [if_neg ha]
    have hset : ({a, b} : Finset ℕ) = ({0, b - a} : Finset ℕ).image (fun i => i + a) := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
      constructor
      · intro hx
        rcases hx with hx | hx
        · refine ⟨0, Or.inl rfl, ?_⟩
          omega
        · refine ⟨b - a, Or.inr rfl, ?_⟩
          omega
      · rintro ⟨i, hi, hx⟩
        rw [← hx]
        rcases hi with hi | hi
        · left
          omega
        · right
          omega
    rw [hset]
    exact T_shift (S := ({0, b - a} : Finset ℕ)) (by simp) a (by omega)

/-- Termination of a two-element set is invariant under pair normalization. -/
lemma term_pair_shift {a b : ℕ} (hab : a < b) :
    Term ({a, b} : Finset ℕ) ↔
      Term (if a = 0 then T {0, b} else insert 0 (T {0, b - a})) := by
  rw [← T_pair_shift hab]
  exact term_iff_term_T_of_nonempty (by simp : ({a, b} : Finset ℕ).Nonempty)

/-- Termination is invariant under a positive shift, transported to
`insert 0 (T S)`. -/
lemma term_shift_iff {S : Finset ℕ} (hS : S.Nonempty) (c : ℕ) (hc : 0 < c) :
    Term (S.image (fun i => i + c)) ↔ Term (insert 0 (T S)) := by
  have hne : (S.image (fun i => i + c)).Nonempty := by
    obtain ⟨i, hi⟩ := hS
    exact ⟨i + c, Finset.mem_image.mpr ⟨i, hi, rfl⟩⟩
  rw [← T_shift hS c hc]
  exact term_iff_term_T_of_nonempty hne

-- ### All-shifts equivalence for pair masks

/-- Binary mask of a normalized pair `{0, d}` for `d > 0`. -/
lemma mask_pair_zero {d : ℕ} (hd : 0 < d) :
    mask ({0, d} : Finset ℕ) = 1 + 2 ^ d := by
  rw [mask_pair (by omega : (0 : ℕ) ≠ d), pow_zero]

/-- `1 + 2 ^ d` is odd for `d > 0`, so `2` does not divide it. -/
lemma two_not_dvd_one_add_two_pow {d : ℕ} (hd : 0 < d) :
    ¬ (2 : ℕ) ∣ 1 + 2 ^ d := by
  intro h
  have hpow : (2 : ℕ) ∣ 2 ^ d := by
    refine ⟨2 ^ (d - 1), ?_⟩
    have hd' : d = (d - 1) + 1 := by omega
    conv_lhs => rw [hd']
    rw [pow_succ]
    ring
  have h1 : (2 : ℕ) ∣ 1 := (Nat.dvd_add_left hpow).mp h
  norm_num at h1

/-- For prime `p`, `ind p = 0` iff `p = 2`. -/
lemma ind_eq_zero_iff {p : ℕ} (hp : p.Prime) : ind p = 0 ↔ p = 2 := by
  constructor
  · intro h
    exact ind_inj hp Nat.prime_two (by rw [h, ind_two])
  · rintro rfl
    exact ind_two

/-- `0` is not in `T {0, d}` for `d > 0`. -/
lemma zero_not_mem_T_pair {d : ℕ} (hd : 0 < d) :
    (0 : ℕ) ∉ T ({0, d} : Finset ℕ) := by
  intro h
  unfold T idxSet at h
  rw [Finset.mem_image] at h
  obtain ⟨p, hp, hp0⟩ := h
  have hpp : p.Prime := (Nat.mem_primeFactors.mp hp).1
  have hp2 : p = 2 := (ind_eq_zero_iff hpp).mp hp0
  have hdvd : p ∣ mask ({0, d} : Finset ℕ) := (Nat.mem_primeFactors.mp hp).2.1
  rw [hp2, mask_pair_zero hd] at hdvd
  exact two_not_dvd_one_add_two_pow hd hdvd

/-- `a (2 * m) = 1 + a m` when `m` is odd. -/
lemma a_two_mul_of_not_two_dvd {m : ℕ} (hm : ¬ (2 : ℕ) ∣ m) (hm0 : m ≠ 0) :
    a (2 * m) = 1 + a m := by
  have hmf : (2 : ℕ) ∉ m.primeFactors := by
    rw [Nat.mem_primeFactors]
    rintro ⟨-, hdvd, -⟩
    exact hm hdvd
  have hpf : (2 * m).primeFactors = insert 2 m.primeFactors := by
    rw [Nat.primeFactors_mul (by norm_num) hm0, Nat.prime_two.primeFactors, Finset.insert_eq]
  simp only [a, Nat.support_factorization]
  rw [hpf, Finset.sum_insert hmf]
  have h2 : 2 ^ (Nat.primeCounting 2 - 1) = 1 := by
    have h : Nat.primeCounting 2 - 1 = 0 := ind_two
    rw [h, pow_zero]
  rw [h2]

/-- For positive `n`, `n` reaches `0` under `a` iff `a n` does. -/
lemma reaches_iff_reaches_a {n : ℕ} (hn : 0 < n) : Reaches n ↔ Reaches (a n) := by
  constructor
  · rintro ⟨k, hk⟩
    rcases k with _ | k
    · simp at hk
      omega
    · refine ⟨k, ?_⟩
      rw [Function.iterate_succ_apply] at hk
      exact hk
  · rintro ⟨k, hk⟩
    refine ⟨k + 1, ?_⟩
    rw [Function.iterate_succ_apply]
    exact hk

/-- Termination of the shifted pair is equivalent to `Reaches` of
`2 * (1 + 2 ^ d)`. -/
lemma term_insert_zero_T_pair_iff_reaches {d : ℕ} (hd : 0 < d) :
    Term (insert 0 (T ({0, d} : Finset ℕ))) ↔ Reaches (2 * (1 + 2 ^ d)) := by
  rw [term_iff_reaches]
  have hmask : mask (insert 0 (T ({0, d} : Finset ℕ))) = a (2 * (1 + 2 ^ d)) := by
    have hins : mask (insert 0 (T ({0, d} : Finset ℕ))) =
        1 + mask (T ({0, d} : Finset ℕ)) := by
      rw [mask]
      rw [Finset.sum_insert (zero_not_mem_T_pair hd), pow_zero]
      rfl
    rw [hins, ← a_mask, mask_pair_zero hd]
    have hodd : ¬ (2 : ℕ) ∣ 1 + 2 ^ d := two_not_dvd_one_add_two_pow hd
    have hpos : (1 + 2 ^ d) ≠ 0 := by positivity
    exact (a_two_mul_of_not_two_dvd hodd hpos).symm
  rw [hmask]
  exact (reaches_iff_reaches_a (by positivity : 0 < 2 * (1 + 2 ^ d))).symm

/-- Pair-plus-shift criterion: both the pair `{0, d}` and its zero-adjoined
`T`-image terminate iff `1 + 2 ^ d` and `2 * (1 + 2 ^ d)` reach `0`. -/
lemma term_pair_shifts_iff_reaches {d : ℕ} (hd : 0 < d) :
    (Term ({0, d} : Finset ℕ) ∧ Term (insert 0 (T ({0, d} : Finset ℕ)))) ↔
      (Reaches (1 + 2 ^ d) ∧ Reaches (2 * (1 + 2 ^ d))) := by
  rw [term_insert_zero_T_pair_iff_reaches hd]
  have h1 : Term ({0, d} : Finset ℕ) ↔ Reaches (1 + 2 ^ d) := by
    rw [term_iff_reaches, mask_pair_zero hd]
  rw [h1]

/-- Terminating under every shift of the pair `{0, d}` is equivalent to
termination of `{0, d}` and of `insert 0 (T {0, d})`. -/
lemma all_shifts_term_iff (d : ℕ) :
    (∀ c : ℕ, Term (({0, d} : Finset ℕ).image (fun i => i + c))) ↔
      Term ({0, d} : Finset ℕ) ∧ Term (insert 0 (T ({0, d} : Finset ℕ))) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · simpa using h 0
    · exact (term_shift_iff (S := ({0, d} : Finset ℕ)) (by simp) 1 (by omega)).mp (h 1)
  · rintro ⟨h0, h1⟩ c
    rcases Nat.eq_zero_or_pos c with hc | hc
    · subst hc
      simpa using h0
    · exact (term_shift_iff (S := ({0, d} : Finset ℕ)) (by simp) c hc).mpr h1

/-- All shifts of a pair reach `0` iff `1 + 2 ^ d` and `2 * (1 + 2 ^ d)`
reach `0`. -/
lemma all_shifts_reaches_pair_iff {d : ℕ} (hd : 0 < d) :
    (∀ c : ℕ, Reaches (mask (({0, d} : Finset ℕ).image (fun i => i + c)))) ↔
      (Reaches (1 + 2 ^ d) ∧ Reaches (2 * (1 + 2 ^ d))) := by
  have hterm : (∀ c : ℕ, Reaches (mask (({0, d} : Finset ℕ).image (fun i => i + c)))) ↔
      (∀ c : ℕ, Term (({0, d} : Finset ℕ).image (fun i => i + c))) := by
    constructor
    · intro h c
      exact (term_iff_reaches _).mpr (h c)
    · intro h c
      exact (term_iff_reaches _).mp (h c)
  rw [hterm, all_shifts_term_iff d, term_pair_shifts_iff_reaches hd]


lemma term_congr_T {S S' : Finset ℕ} (h : T S = T S')
    (hS : S.Nonempty) (hS' : S'.Nonempty) : Term S ↔ Term S' := by
  have step : ∀ {A B : Finset ℕ}, T A = T B → A.Nonempty → Term A → Term B := by
    intro A B hAB hA ⟨k, hk⟩
    rcases k with _ | k
    · simp at hk
      exact absurd hk hA.ne_empty
    · refine ⟨k + 1, ?_⟩
      rw [Function.iterate_succ_apply, ← hAB]
      rw [Function.iterate_succ_apply] at hk
      exact hk
  exact ⟨step h hS, step h.symm hS'⟩

private def IsPowerMask (S : Finset ℕ) : Prop :=
  ∃ (A : Finset ℕ) (e : ℕ), 2 ≤ e ∧ mask A ≠ 0 ∧ mask S = (mask A) ^ e

/-- Pair hypothesis: all pair states `{0,d}` terminate directly and after
adjoining `0` to their `T`-successor. -/
def H1 : Prop :=
  ∀ d : ℕ, 0 < d →
    Term ({0, d} : Finset ℕ) ∧ Term (insert 0 (T ({0, d} : Finset ℕ)))

/-- Large-core hypothesis: every non-power-mask state containing `0` of
cardinality at least `3` terminates directly and after adjoining `0` to its
`T`-successor. -/
def H2 : Prop :=
  ∀ S : Finset ℕ, 0 ∈ S → 3 ≤ S.card → ¬ IsPowerMask S →
    Term S ∧ Term (insert 0 (T S))

/-- A mask containing bit `0` is odd. -/
lemma mask_odd_of_mem_zero {S : Finset ℕ} (h : 0 ∈ S) : Odd (mask S) := by
  have hsum : 2 ^ 0 + ∑ i ∈ S.erase 0, 2 ^ i = mask S :=
    Finset.add_sum_erase S (fun i => 2 ^ i) h
  rw [← hsum, pow_zero]
  have heven : Even (∑ i ∈ S.erase 0, 2 ^ i) := by
    apply Finset.even_sum
    intro i hi
    have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
    rw [pow_succ]
    exact ⟨2 ^ j, by ring⟩
  exact heven.one_add

/-- A mask not containing bit `0` is even. -/
lemma mask_even_of_not_mem_zero {S : Finset ℕ} (h : 0 ∉ S) : Even (mask S) := by
  unfold mask
  apply Finset.even_sum
  intro i hi
  have hi0 : i ≠ 0 := by
    rintro rfl
    exact h hi
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
  rw [pow_succ]
  exact ⟨2 ^ j, by ring⟩

/-- Raising a nonzero mask to a positive power does not change its
`T`-successor. -/
lemma T_pow_mask_of {S A : Finset ℕ} {e : ℕ} (he : 0 < e) (hA : mask A ≠ 0)
    (h : mask S = (mask A) ^ e) : T S = T A := by
  unfold T idxSet
  have _ := hA
  have _ := he
  rw [h, Nat.primeFactors_pow (mask A) (by omega)]

/-- Raising a nonzero mask to a positive power does not change termination. -/
lemma term_pow_mask_of {S A : Finset ℕ} {e : ℕ} (he : 0 < e) (hA : mask A ≠ 0)
    (h : mask S = (mask A) ^ e) : Term S ↔ Term A := by
  have hT : T S = T A := T_pow_mask_of he hA h
  have hAne : A.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hAe
    exact hA (mask_eq_zero_iff.mpr hAe)
  have hSne : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hSe
    have hzero : mask S = 0 := mask_eq_zero_iff.mpr hSe
    rw [h] at hzero
    exact pow_ne_zero e hA hzero
  exact term_congr_T hT hSne hAne

/-- A nontrivial power of a mask at least `2` is strictly larger than the
base mask. -/
lemma mask_lt_of_isPowerMask {S A : Finset ℕ} {e : ℕ} (he : 2 ≤ e)
    (hA0 : mask A ≠ 0) (hA1 : mask A ≠ 1) (h : mask S = (mask A) ^ e) :
    mask A < mask S := by
  have hApos : 0 < mask A := Nat.pos_of_ne_zero hA0
  have hA2 : 2 ≤ mask A := by omega
  rw [h]
  have hpowe : (mask A) ^ e = (mask A) ^ 2 * (mask A) ^ (e - 2) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpowe]
  have hfac : 0 < (mask A) ^ (e - 2) := pow_pos hApos _
  have hsquare : mask A < (mask A) ^ 2 := by
    rw [sq]
    calc mask A < 2 * mask A := by omega
      _ ≤ mask A * mask A := Nat.mul_le_mul_right (mask A) hA2
  calc mask A < (mask A) ^ 2 := hsquare
    _ ≤ (mask A) ^ 2 * (mask A) ^ (e - 2) := by
      have h1 : 1 ≤ (mask A) ^ (e - 2) := Nat.succ_le_of_lt hfac
      simpa using Nat.mul_le_mul_left ((mask A) ^ 2) h1

/-- If `S` contains `0`, has at least three bits, and its mask is a power of
`mask A` with exponent at least `2`, then `mask A ≠ 1`. -/
lemma not_one_of_mem_zero_card_ge_three {S A : Finset ℕ} {e : ℕ} (h0 : 0 ∈ S)
    (hcard : 3 ≤ S.card) (h : mask S = (mask A) ^ e) (he : 2 ≤ e)
    (hA0 : mask A ≠ 0) : mask A ≠ 1 := by
  have _ := he
  have _ := hA0
  intro hA1
  have hmaskS : mask S = 1 := by rw [h, hA1, one_pow]
  have hnonempty : (S.erase 0).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem h0]
    omega
  obtain ⟨i, hi⟩ := hnonempty
  have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
  have hiS : i ∈ S := (Finset.mem_erase.mp hi).2
  have hle : 2 ^ i ≤ mask S := by
    unfold mask
    exact Finset.single_le_sum (fun j _ => Nat.zero_le _) hiS
  have h2i : 2 ≤ 2 ^ i := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
    rw [pow_succ]
    calc 2 = 1 * 2 := by norm_num
      _ ≤ 2 ^ k * 2 :=
        Nat.mul_le_mul_right 2
          (one_le_pow_of_one_le' (by norm_num : (1 : ℕ) ≤ 2) k)
  omega

/-- Descent for power masks: `0 ∈ A`, `mask A < mask S`, and termination of
`S`/`A` is equivalent both directly and after adjoining `0` to `T`. -/
lemma descend_of_isPowerMask {S A : Finset ℕ} {e : ℕ} (he : 2 ≤ e)
    (hA : mask A ≠ 0) (h : mask S = (mask A) ^ e) (h0S : 0 ∈ S)
    (hA1 : mask A ≠ 1) :
    0 ∈ A ∧ mask A < mask S ∧ (Term S ↔ Term A) ∧
      (Term (insert 0 (T S)) ↔ Term (insert 0 (T A))) := by
  have h0A : 0 ∈ A := by
    by_contra h0A
    have hodd : Odd (mask S) := mask_odd_of_mem_zero h0S
    have hevenA : Even (mask A) := mask_even_of_not_mem_zero h0A
    have hevenS : Even (mask S) := by
      rw [h]
      exact hevenA.pow_of_ne_zero (by omega)
    obtain ⟨k, hk⟩ := hodd
    obtain ⟨m, hm⟩ := hevenS
    omega
  have hlt : mask A < mask S := mask_lt_of_isPowerMask he hA hA1 h
  have hterm : Term S ↔ Term A := term_pow_mask_of (by omega) hA h
  have hT : T S = T A := T_pow_mask_of (by omega) hA h
  exact ⟨h0A, hlt, hterm, by rw [hT]⟩

/-- Strong-induction reduction: pair states plus non-power-mask core states
imply termination of every state containing `0` with at least three bits. -/
theorem Hlarge_of_core (hpair : H1) (hcore : H2) :
    ∀ S : Finset ℕ, 0 ∈ S → 3 ≤ S.card → Term S ∧ Term (insert 0 (T S)) := by
  let P : ℕ → Prop := fun n => ∀ S : Finset ℕ, mask S = n → 0 ∈ S → 3 ≤ S.card →
    Term S ∧ Term (insert 0 (T S))
  have hP : ∀ n, P n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro S hmaskS h0S hcardS
      by_cases hp : IsPowerMask S
      · rcases hp with ⟨A, e, he, hA0, hS⟩
        have hA1 : mask A ≠ 1 :=
          not_one_of_mem_zero_card_ge_three h0S hcardS hS he hA0
        obtain ⟨h0A, hlt, hTerm, hIns⟩ :=
          descend_of_isPowerMask (S := S) (A := A) (e := e) he hA0 hS h0S hA1
        have hAmask : mask A < n := by
          rw [← hmaskS]
          exact hlt
        have hAle : Term A ∧ Term (insert 0 (T A)) := by
          by_cases hcardA0 : A.card = 0
          · exfalso
            have hAempty : A = ∅ := Finset.card_eq_zero.mp hcardA0
            exact hA0 (mask_eq_zero_iff.mpr hAempty)
          · by_cases hcardA1 : A.card = 1
            · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcardA1
              have ha0 : a = 0 := by
                rw [ha] at h0A
                simpa [eq_comm] using h0A
              have hAeq : A = {0} := by rw [ha, ha0]
              rw [hAeq]
              exact ⟨term_zero, by simpa [T_zero] using term_zero⟩
            · by_cases hcardA2 : A.card = 2
              · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcardA2
                simp only [Finset.mem_insert, Finset.mem_singleton] at h0A
                rcases h0A with rfl | rfl
                · have hy : 0 < y := Nat.pos_of_ne_zero hxy.symm
                  exact hpair y hy
                · have hx : 0 < x := Nat.pos_of_ne_zero hxy
                  have hset : ({x, 0} : Finset ℕ) = {0, x} := by
                    ext z
                    simp [or_comm]
                  rw [hset]
                  exact hpair x hx
              · exact ih (mask A) hAmask A rfl h0A (by omega)
        exact ⟨hTerm.mpr hAle.1, hIns.mpr hAle.2⟩
      · exact hcore S h0S hcardS hp
  intro S h0 hcard
  exact hP (mask S) S rfl h0 hcard


/- ## Target reduction from mask hypotheses -/

/-- For a finite set of primes, `a` of their product is the mask of their
zero-based prime indices. -/
private lemma a_prod_primes {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    a (∏ p ∈ s, p) = mask (s.image ind) := by
  unfold a mask
  have hpf : (∏ p ∈ s, p).primeFactors = s := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert p s hp ih =>
      have hpp : p.Prime := hs p (by simp)
      have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (by simp [hq])
      have ih' := ih hs'
      have hprodne : (∏ q ∈ s, q) ≠ 0 := by
        exact Finset.prod_ne_zero_iff.mpr (fun q hq => (hs' q hq).ne_zero)
      rw [Finset.prod_insert hp, Nat.primeFactors_mul hpp.ne_zero hprodne,
        hpp.primeFactors, ih', Finset.insert_eq]
  rw [Nat.support_factorization, hpf]
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro x hx
    rfl
  · intro x hx y hy hxy
    exact ind_inj (hs x hx) (hs y hy) hxy

/-- Mask-level reduction: pair states plus non-perfect-power large core states
imply the full two-prime-gap target statement. -/
private theorem target_of_hypotheses (hpair : H1) (hcore : H2) :
    ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → 2 ≤ s.card →
      (∀ p q, p < q → s = {p, q} → 4 < q.primeCounting - p.primeCounting) →
      ∃ k : ℕ, (a^[k]) (∏ p ∈ s, p) = 0 := by
  have Hlarge : ∀ S : Finset ℕ, 0 ∈ S → 3 ≤ S.card →
      Term S ∧ Term (insert 0 (T S)) :=
    Hlarge_of_core hpair hcore
  intro s hs hcard hgap
  let I : Finset ℕ := s.image ind
  have hInjOn : Set.InjOn ind (s : Set ℕ) := by
    intro p hp q hq hpq
    exact ind_inj (hs p hp) (hs q hq) hpq
  have hIcard : I.card = s.card := Finset.card_image_of_injOn hInjOn
  have hIne : I.Nonempty := by
    rw [← Finset.card_pos, hIcard]
    omega
  let m : ℕ := I.min' hIne
  have hm_mem : m ∈ I := Finset.min'_mem I hIne
  have hm_le : ∀ x ∈ I, m ≤ x := fun x hx => Finset.min'_le I x hx
  let J : Finset ℕ := I.image (fun i => i - m)
  have hJ0 : 0 ∈ J := Finset.mem_image.mpr ⟨m, hm_mem, Nat.sub_self m⟩
  have hJcard_eq : J.card = I.card := by
    dsimp [J]
    exact Finset.card_image_of_injOn (fun x hx y hy hxy => by
      have hx' := hm_le x hx
      have hy' := hm_le y hy
      omega)
  have hJcard : 2 ≤ J.card := by
    rw [hJcard_eq, hIcard]
    exact hcard
  have hIJ : I = J.image (fun j => j + m) := by
    ext x
    constructor
    · intro hx
      refine Finset.mem_image.mpr ⟨x - m, Finset.mem_image.mpr ⟨x, hx, rfl⟩, ?_⟩
      have hxm := hm_le x hx
      omega
    · intro hx
      rw [Finset.mem_image] at hx
      rcases hx with ⟨j, hj, rfl⟩
      rw [Finset.mem_image] at hj
      rcases hj with ⟨x, hx, rfl⟩
      have hxm := hm_le x hx
      rw [show x - m + m = x by omega]
      exact hx
  have hAllNorm : ∀ S : Finset ℕ, 0 ∈ S → 2 ≤ S.card →
      Term S ∧ Term (insert 0 (T S)) := by
    intro S hS0 hScard
    rcases Nat.eq_or_lt_of_le hScard with h2 | h3
    · have hScard2 : S.card = 2 := by omega
      obtain ⟨a, b, hab, hS⟩ := Finset.card_eq_two.mp hScard2
      rw [hS] at hS0 ⊢
      simp only [Finset.mem_insert, Finset.mem_singleton] at hS0
      rcases hS0 with h0a | h0b
      · have ha0 : a = 0 := by omega
        subst a
        have hd : 0 < b := Nat.pos_of_ne_zero (by omega)
        exact hpair b hd
      · have hb0 : b = 0 := by omega
        subst b
        have hd : 0 < a := Nat.pos_of_ne_zero (by omega)
        have hset : ({a, 0} : Finset ℕ) = {0, a} := Finset.pair_comm a 0
        rw [hset]
        exact hpair a hd
    · exact Hlarge S hS0 (by omega)
  have htermI : Term I := by
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · have hJI : J = I := by
        dsimp [J]
        simp [hm0]
      have hTJ : Term J := (hAllNorm J hJ0 hJcard).1
      rwa [hJI] at hTJ
    · have hshift : Term (J.image (fun i => i + m)) ↔ Term (insert 0 (T J)) :=
        term_shift_iff (S := J) ⟨0, hJ0⟩ m hmpos
      have hIns : Term (insert 0 (T J)) := (hAllNorm J hJ0 hJcard).2
      rw [hIJ]
      exact hshift.mpr hIns
  have hReachesMask : Reaches (mask I) := (term_iff_reaches I).mp htermI
  have hprodpos : 0 < ∏ p ∈ s, p :=
    Finset.prod_pos (fun p hp => (hs p hp).pos)
  have haprod : a (∏ p ∈ s, p) = mask I := a_prod_primes hs
  have hReachesA : Reaches (a (∏ p ∈ s, p)) := by
    rw [haprod]
    exact hReachesMask
  exact (reaches_iff_reaches_a hprodpos).mpr hReachesA

theorem main : H1 → H2 → OMA.R_OeisA87207_conjecture_R1.H2 := by
  intro hpair hcore
  exact target_of_hypotheses hpair hcore

end OMA.R_OeisA87207_conjecture_R1_H2_R2
