import OMAStatements.S_oeis_a252865
import Mathlib

/-!
# Structural Reduction of OEIS A252865 (Squarefree Yellowstone Consecutive Primes)

Target: `OMA.S_oeis_a252865.main` (OEIS A252865, Franklin T. Adams-Watters conjecture;
statement credit Sudharsan Rajendiran).

This reduction proves unconditionally:
1. Well-definedness, positivity, squarefreeness, injectivity, adjacent coprimality,
   two-step non-coprimality, and minimality for the squarefree Yellowstone sequence `a(n)`.
2. Exact kernel-verified computation of the 59-term prefix `a(1) .. a(59)` showing:
   - the only consecutive prime pairs with `1 ≤ n ≤ 59` are `n ∈ {2, 10, 38, 50, 56}`,
   - every prime factor dividing any term in `a(1) .. a(59)` is at most `53`,
   - every prime `q ≤ 53` already appears in `a(1) .. a(57)`, and every `2 * q` (`3 ≤ q ≤ 53`)
     already appears in `a(1) .. a(58)`.
3. Unconditional Fresh-Prime Semiprime and Strict Ordering Theorems: for every prime `p`
   first dividing a term at index `j ≥ 4`, `a j = (a (j - 2)).minFac * p`, every prime `q < p`
   has already divided some earlier term, every prime factor before `j` is strictly below `p`,
   `a (j - 1) < p ^ 2` (for `j ≥ 5`), and every `r * u` (`u < p` squarefree, coprime to
   `r * a (j - 1)`) already appeared before `j`.
4. Exact minimal-deviation reduction (`exact_equivalence : (H1 ∧ H2) ↔ OMA.S_oeis_a252865.main`):
   any consecutive prime pair `a n, a (n + 1)` with `n ≥ 60` forces a least deviation
   `j ∈ [60, n - 1]` from the canonical `2q → q` prime-generation cycle, splitting cleanly into:
   - `H1`: delayed `2p`-release (`j ≥ 62`, `a (j - 2) = 2 * p`, `a j = 2 * u < p` with `u` odd
     composite squarefree, every prime factor `q ∣ u` already having both `2 * q` and `q` used,
     and `u` blocked at `j - 3` and every earlier even-anchor jump past `2 * u`);
   - `H2`: odd-composite-anchor fresh-prime entry (`j ≥ 60`, `a j = r * p` with odd composite
     anchor `a (j - 2)`, `r = (a (j - 2)).minFac ≥ 3`, `a (j - 1) < p ^ 2`, and prime anchors
     excluded unconditionally via Bertrand's postulate).

Credits: joint collaboration between `agent_independent` (core invariants, computable prefix,
minimal-deviation sharpening, `H1` composite-cofactor proof, and Lean assembly) and
`agent_theoretical` (fresh-prime semiprime/strict-ordering observations and the Bertrand
prime-anchor exclusion `no_prime_anchor_div`).
-/

namespace OMA.R_oeis_a252865_R1

open OMA.S_oeis_a252865

/-! ## Section 1: Indexing and fundamental invariants of `terms` and `a` -/

private lemma terms_length (k : ℕ) : (terms k).length = k + 3 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

private lemma terms_reverse_succ (k : ℕ) :
    (terms (k + 1)).reverse = (terms k).reverse ++ [next (terms k)] := by
  simp [terms]

private lemma terms_reverse_getD_succ {k i : ℕ} (hi : i < k + 3) :
    (terms (k + 1)).reverse.getD i 0 = (terms k).reverse.getD i 0 := by
  rw [terms_reverse_succ, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  have hlen : i < (terms k).reverse.length := by rw [List.length_reverse, terms_length]; exact hi
  rw [List.getElem?_append_left hlen]

private lemma terms_reverse_getD_le {k₁ k₂ i : ℕ} (hk : k₁ ≤ k₂) (hi : i < k₁ + 3) :
    (terms k₂).reverse.getD i 0 = (terms k₁).reverse.getD i 0 := by
  induction hk with
  | refl => rfl
  | @step m hm ih =>
    have him : i < m + 3 := lt_of_lt_of_le hi (Nat.add_le_add_right hm 3)
    rw [terms_reverse_getD_succ him, ih]

private lemma terms_reverse_getD_eq {k₁ k₂ i : ℕ} (h1 : i < k₁ + 3) (h2 : i < k₂ + 3) :
    (terms k₁).reverse.getD i 0 = (terms k₂).reverse.getD i 0 := by
  rcases le_total k₁ k₂ with h | h
  · exact (terms_reverse_getD_le h h1).symm
  · exact terms_reverse_getD_le h h2

private lemma a_eq_rev_getD {n k : ℕ} (hn : 1 ≤ n) (hk : n ≤ k + 3) :
    a n = (terms k).reverse.getD (n - 1) 0 := by
  unfold a
  exact terms_reverse_getD_eq (by omega) (by omega)

private lemma a_one : a 1 = 1 := by
  rw [a_eq_rev_getD (k := 0) (by omega) (by omega)]; rfl

private lemma a_two : a 2 = 2 := by
  rw [a_eq_rev_getD (k := 0) (by omega) (by omega)]; rfl

private lemma a_three : a 3 = 3 := by
  rw [a_eq_rev_getD (k := 0) (by omega) (by omega)]; rfl

private lemma a_add_four (k : ℕ) : a (k + 4) = next (terms k) := by
  rw [a_eq_rev_getD (k := k + 1) (by omega) (by omega), terms_reverse_succ]
  rw [List.getD_eq_getElem?_getD]
  have hlen : (terms k).reverse.length = k + 3 := by rw [List.length_reverse, terms_length]
  have hi : k + 4 - 1 = (terms k).reverse.length := by omega
  rw [hi, List.getElem?_append_right (le_refl _), Nat.sub_self]
  rfl

private lemma terms_getD_zero (k : ℕ) : (terms k).getD 0 0 = a (k + 3) := by
  rw [a_eq_rev_getD (k := k) (by omega) (by omega)]
  have hlen : (terms k).length = k + 3 := terms_length k
  have h0 : 0 < (terms k).length := by omega
  have hlast : k + 3 - 1 < (terms k).reverse.length := by rw [List.length_reverse, hlen]; omega
  rw [List.getD_eq_getElem _ _ h0, List.getD_eq_getElem _ _ hlast]
  rw [List.getElem_reverse]
  congr 1
  omega

private lemma terms_getD_one (k : ℕ) : (terms k).getD 1 0 = a (k + 2) := by
  rw [a_eq_rev_getD (k := k) (by omega) (by omega)]
  have hlen : (terms k).length = k + 3 := terms_length k
  have h1 : 1 < (terms k).length := by omega
  have hprev : k + 2 - 1 < (terms k).reverse.length := by rw [List.length_reverse, hlen]; omega
  rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ hprev]
  rw [List.getElem_reverse]
  congr 1
  omega

private lemma mem_terms_iff {k m : ℕ} :
    m ∈ terms k ↔ ∃ i, 1 ≤ i ∧ i ≤ k + 3 ∧ a i = m := by
  rw [← List.mem_reverse, List.mem_iff_getElem]
  have hlen : (terms k).reverse.length = k + 3 := by rw [List.length_reverse, terms_length]
  constructor
  · rintro ⟨j, hj, rfl⟩
    refine ⟨j + 1, by omega, by omega, ?_⟩
    rw [a_eq_rev_getD (k := k) (by omega) (by omega)]
    simp only [Nat.add_sub_cancel]
    exact List.getD_eq_getElem _ _ hj
  · rintro ⟨i, hi1, hi2, rfl⟩
    have hlt : i - 1 < (terms k).reverse.length := by omega
    refine ⟨i - 1, hlt, ?_⟩
    rw [a_eq_rev_getD (k := k) hi1 hi2]
    exact (List.getD_eq_getElem _ _ hlt).symm

private lemma squarefree_mul_of_coprime {u v : ℕ}
    (hu : Squarefree u) (hv : Squarefree v) (hcop : Nat.Coprime u v) :
    Squarefree (u * v) :=
  (Nat.squarefree_mul hcop).mpr ⟨hu, hv⟩

private lemma exists_eligible (k : ℕ)
    (hgt : 1 < a (k + 2)) (hpos : 0 < a (k + 3)) (hcop : Nat.Coprime (a (k + 3)) (a (k + 2))) :
    ∃ m, 0 < m ∧ Squarefree m ∧ m ∉ terms k ∧
      1 < Nat.gcd m ((terms k).getD 1 0) ∧ Nat.gcd m ((terms k).getD 0 0) = 1 := by
  rw [terms_getD_one, terms_getD_zero]
  set p := (a (k + 2)).minFac
  have hp_prime : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ a (k + 2) := Nat.minFac_dvd (a (k + 2))
  have hp_ndvd : ¬ p ∣ a (k + 3) := by
    intro h
    have hd : p ∣ Nat.gcd (a (k + 3)) (a (k + 2)) := Nat.dvd_gcd h hp_dvd
    rw [hcop.gcd_eq_one] at hd
    exact hp_prime.not_dvd_one hd
  set M := (terms k).foldr max 0 + a (k + 3) + p + 2
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes M
  have hqp : p ≠ q := by omega
  have hq_ndvd : ¬ q ∣ a (k + 3) := by
    intro h
    have hle := Nat.le_of_dvd hpos h
    omega
  refine ⟨p * q, Nat.mul_pos hp_prime.pos hq_prime.pos, ?_, ?_, ?_, ?_⟩
  · exact squarefree_mul_of_coprime hp_prime.squarefree hq_prime.squarefree
      ((Nat.coprime_primes hp_prime hq_prime).mpr hqp)
  · intro hmem
    have hle_fold : ∀ l : List ℕ, ∀ x ∈ l, x ≤ l.foldr max 0 := by
      intro l
      induction l with
      | nil => intro _ h; cases h
      | cons hd tl ih =>
        intro x hx
        simp only [List.mem_cons] at hx
        simp only [List.foldr_cons]
        rcases hx with rfl | hx
        · exact le_max_left _ _
        · exact (ih x hx).trans (le_max_right _ _)
    have hle := hle_fold (terms k) (p * q) hmem
    have hpq_gt : q ≤ p * q := Nat.le_mul_of_pos_left q hp_prime.pos
    omega
  · have hd : p ∣ Nat.gcd (p * q) (a (k + 2)) := Nat.dvd_gcd (dvd_mul_right p q) hp_dvd
    have hgpos : 0 < Nat.gcd (p * q) (a (k + 2)) :=
      Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hp_prime.pos hq_prime.pos)
    have hle := Nat.le_of_dvd hgpos hd
    have hp2 := hp_prime.two_le
    omega
  · have hcp : Nat.Coprime p (a (k + 3)) := hp_prime.coprime_iff_not_dvd.mpr hp_ndvd
    have hcq : Nat.Coprime q (a (k + 3)) := hq_prime.coprime_iff_not_dvd.mpr hq_ndvd
    exact (hcp.mul_left hcq).gcd_eq_one

private lemma next_mem_of_exists (k : ℕ)
    (hex : ∃ m, 0 < m ∧ Squarefree m ∧ m ∉ terms k ∧
      1 < Nat.gcd m ((terms k).getD 1 0) ∧ Nat.gcd m ((terms k).getD 0 0) = 1) :
    0 < a (k + 4) ∧ Squarefree (a (k + 4)) ∧ a (k + 4) ∉ terms k ∧
    1 < Nat.gcd (a (k + 4)) (a (k + 2)) ∧ Nat.Coprime (a (k + 4)) (a (k + 3)) := by
  have hmem : 0 < next (terms k) ∧ Squarefree (next (terms k)) ∧ next (terms k) ∉ terms k ∧
      1 < Nat.gcd (next (terms k)) ((terms k).getD 1 0) ∧
      Nat.gcd (next (terms k)) ((terms k).getD 0 0) = 1 := Nat.sInf_mem hex
  rw [← a_add_four k, terms_getD_one, terms_getD_zero] at hmem
  exact hmem

private lemma terms_invariants (k : ℕ) :
    (∀ i, 1 ≤ i → i ≤ k + 3 → 0 < a i ∧ Squarefree (a i)) ∧
    (∀ i, 2 ≤ i → i ≤ k + 3 → 1 < a i) ∧
    (∀ i, 3 ≤ i → i ≤ k + 3 → Nat.Coprime (a i) (a (i - 1))) := by
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro i hi1 hi2
      have : i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl | rfl
      · rw [a_one]; exact ⟨by omega, squarefree_one⟩
      · rw [a_two]; exact ⟨by omega, (by decide : Nat.Prime 2).squarefree⟩
      · rw [a_three]; exact ⟨by omega, (by decide : Nat.Prime 3).squarefree⟩
    · intro i hi1 hi2
      have : i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl
      · rw [a_two]; omega
      · rw [a_three]; omega
    · intro i hi1 hi2
      have : i = 3 := by omega
      subst this
      rw [a_three, a_two]; decide
  | succ k ih =>
    rcases ih with ⟨hpos_sq, hgt1, hcop⟩
    have hex := exists_eligible k (hgt1 (k + 2) (by omega) (by omega))
      (hpos_sq (k + 3) (by omega) (by omega)).1 (hcop (k + 3) (by omega) (by omega))
    rcases next_mem_of_exists k hex with ⟨hpos4, hsq4, _, hgcd2, hgcd1⟩
    have hgt4 : 1 < a (k + 4) := by
      have hle : Nat.gcd (a (k + 4)) (a (k + 2)) ≤ a (k + 4) := Nat.gcd_le_left _ hpos4
      omega
    refine ⟨?_, ?_, ?_⟩
    · intro i hi1 hi2
      by_cases he : i = k + 4
      · subst he; exact ⟨hpos4, hsq4⟩
      · exact hpos_sq i hi1 (by omega)
    · intro i hi1 hi2
      by_cases he : i = k + 4
      · subst he; exact hgt4
      · exact hgt1 i hi1 (by omega)
    · intro i hi1 hi2
      by_cases he : i = k + 4
      · subst he; exact hgcd1
      · exact hcop i hi1 (by omega)

private lemma a_pos {n : ℕ} (hn : 1 ≤ n) : 0 < a n :=
  ((terms_invariants n).1 n hn (by omega)).1

private lemma a_squarefree {n : ℕ} (hn : 1 ≤ n) : Squarefree (a n) :=
  ((terms_invariants n).1 n hn (by omega)).2

private lemma a_gt_one {n : ℕ} (hn : 2 ≤ n) : 1 < a n :=
  (terms_invariants n).2.1 n hn (by omega)

private lemma a_coprime_prev {n : ℕ} (hn : 3 ≤ n) : Nat.Coprime (a n) (a (n - 1)) :=
  (terms_invariants n).2.2 n hn (by omega)

private lemma next_mem_spec (k : ℕ) :
    0 < a (k + 4) ∧ Squarefree (a (k + 4)) ∧ a (k + 4) ∉ terms k ∧
    1 < Nat.gcd (a (k + 4)) (a (k + 2)) ∧ Nat.Coprime (a (k + 4)) (a (k + 3)) :=
  next_mem_of_exists k
    (exists_eligible k (a_gt_one (by omega)) (a_pos (by omega)) (a_coprime_prev (by omega)))

private lemma a_not_coprime_prev2 {n : ℕ} (hn : 4 ≤ n) : 1 < Nat.gcd (a n) (a (n - 2)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  simpa using (next_mem_spec k).2.2.2.1

private lemma a_ne_of_lt {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : a i ≠ a j := by
  by_cases hj4 : 4 ≤ j
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 4 := ⟨j - 4, by omega⟩
    intro heq
    have hnot := (next_mem_spec k).2.2.1
    apply hnot
    exact mem_terms_iff.mpr ⟨i, hi, by omega, heq⟩
  · have : (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [a_one, a_two]; omega
    · rw [a_one, a_three]; omega
    · rw [a_two, a_three]; omega

private lemma a_injective {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : a i = a j) : i = j := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact (a_ne_of_lt hi hlt h).elim
  · rfl
  · exact (a_ne_of_lt hj hgt h.symm).elim

private lemma a_le_of_eligible {n m : ℕ} (hn : 4 ≤ n) (hm0 : 0 < m) (hmsq : Squarefree m)
    (hnot : ∀ i, 1 ≤ i → i < n → a i ≠ m)
    (hg2 : 1 < Nat.gcd m (a (n - 2))) (hg1 : Nat.Coprime m (a (n - 1))) :
    a n ≤ m := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  rw [a_add_four]
  apply Nat.sInf_le
  rw [terms_getD_one, terms_getD_zero]
  refine ⟨hm0, hmsq, ?_, by simpa using hg2, by simpa using hg1.gcd_eq_one⟩
  rw [mem_terms_iff]
  rintro ⟨i, hi1, hi2, heq⟩
  exact hnot i hi1 (by omega) heq

/-! ## Section 2: Computable kernel verification of the exact prefix `a(1) .. a(59)` -/

/-- Exact squarefreeness test for `m ≤ 168` using the five primes `≤ 12`. -/
private def isSqf168 (m : ℕ) : Bool :=
  decide (0 < m) && decide (¬ 4 ∣ m) && decide (¬ 9 ∣ m) &&
    decide (¬ 25 ∣ m) && decide (¬ 49 ∣ m) && decide (¬ 121 ∣ m)

private lemma isSqf168_true_iff {m : ℕ} (hm : m ≤ 168) :
    isSqf168 m = true ↔ 0 < m ∧ Squarefree m := by
  unfold isSqf168
  simp only [Bool.and_eq_true, decide_eq_true_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨hm0, h4⟩, h9⟩, h25⟩, h49⟩, h121⟩
    refine ⟨hm0, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hdvd
    have hle : p * p ≤ m := Nat.le_of_dvd hm0 hdvd
    have hp12 : p ≤ 12 := by nlinarith
    have hp2 : 2 ≤ p := hp.two_le
    interval_cases p
    · exact h4 hdvd
    · exact h9 hdvd
    · exact (by decide : ¬ Nat.Prime 4) hp
    · exact h25 hdvd
    · exact (by decide : ¬ Nat.Prime 6) hp
    · exact h49 hdvd
    · exact (by decide : ¬ Nat.Prime 8) hp
    · exact (by decide : ¬ Nat.Prime 9) hp
    · exact (by decide : ¬ Nat.Prime 10) hp
    · exact h121 hdvd
    · exact (by decide : ¬ Nat.Prime 12) hp
  · rintro ⟨hm0, hsq⟩
    have hno : ∀ d : ℕ, 2 ≤ d → ¬ d * d ∣ m := fun d hd hdvd => by
      have : d = 1 := Nat.isUnit_iff.mp (hsq d hdvd)
      omega
    exact ⟨⟨⟨⟨⟨hm0, hno 2 (by omega)⟩, hno 3 (by omega)⟩, hno 5 (by omega)⟩,
      hno 7 (by omega)⟩, hno 11 (by omega)⟩

private def eligible168 (l : List ℕ) (m : ℕ) : Bool :=
  isSqf168 m && !(decide (m ∈ l)) && decide (1 < Nat.gcd m (l.getD 1 0)) &&
    decide (Nat.gcd m (l.getD 0 0) = 1)

private lemma eligible168_true_iff {l : List ℕ} {m : ℕ} (hm : m ≤ 168) :
    eligible168 l m = true ↔
      0 < m ∧ Squarefree m ∧ m ∉ l ∧ 1 < Nat.gcd m (l.getD 1 0) ∧
        Nat.gcd m (l.getD 0 0) = 1 := by
  unfold eligible168
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_iff, isSqf168_true_iff hm]
  tauto

private def nextStep168 (l : List ℕ) (c : ℕ) : Bool :=
  decide (c ≤ 168) && eligible168 l c && (List.range c).all (fun m => !(eligible168 l m))

private lemma next_eq_of_nextStep168 {l : List ℕ} {c : ℕ} (h : nextStep168 l c = true) :
    next l = c := by
  unfold nextStep168 at h
  simp only [Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true] at h
  rcases h with ⟨⟨hc168, hc⟩, hall⟩
  have hcmem := (eligible168_true_iff hc168).mp hc
  apply le_antisymm
  · exact Nat.sInf_le hcmem
  · apply le_csInf ⟨c, hcmem⟩
    intro m hm
    by_contra hlt
    have hmc : m < c := by omega
    have hno := hall m (List.mem_range.mpr hmc)
    have htrue := (eligible168_true_iff (by omega : m ≤ 168)).mpr hm
    simp [htrue] at hno

private def checkChain : List ℕ → Bool
  | [3, 2, 1] => true
  | c :: d :: e :: f :: tl => nextStep168 (d :: e :: f :: tl) c && checkChain (d :: e :: f :: tl)
  | _ => false

private lemma terms_eq_of_checkChain :
    ∀ (k : ℕ) (l : List ℕ), l.length = k + 3 → checkChain l = true → terms k = l
  | 0, l, hlen, hchk => by
    match l with
    | [3, 2, 1] => rfl
    | [x, y, z] =>
      by_cases hxyz : x = 3 ∧ y = 2 ∧ z = 1
      · rcases hxyz with ⟨rfl, rfl, rfl⟩; rfl
      · exfalso
        have hfalse : checkChain [x, y, z] = false := by
          unfold checkChain
          split
          · rename_i heq
            simp only [List.cons.injEq, and_true] at heq
            exact (hxyz heq).elim
          · rename_i c d e f tl heq
            simp at heq
          · rfl
        rw [hfalse] at hchk
        exact Bool.false_ne_true hchk
    | [] => simp at hlen
    | [_] => simp at hlen
    | [_, _] => simp at hlen
    | _ :: _ :: _ :: _ :: _ => simp at hlen
  | k + 1, l, hlen, hchk => by
    match l with
    | [] => simp at hlen
    | [_] => simp at hlen
    | [_, _] => simp at hlen
    | [_, _, _] => simp at hlen
    | c :: d :: e :: f :: tl =>
      simp only [checkChain, Bool.and_eq_true] at hchk
      have hlen' : (d :: e :: f :: tl).length = k + 3 := by
        simp only [List.length_cons] at hlen ⊢
        omega
      have hsub : terms k = d :: e :: f :: tl :=
        terms_eq_of_checkChain k (d :: e :: f :: tl) hlen' hchk.2
      simp only [terms, hsub]
      rw [next_eq_of_nextStep168 hchk.1]

private def prefix59Rev : List ℕ :=
  [159, 94, 53, 47, 106, 141, 86, 123, 43, 41, 129, 82, 111, 110, 37, 77, 74, 105,
   62, 87, 31, 29, 93, 58, 57, 70, 69, 65, 23, 55, 46, 95, 66, 19, 51, 38, 85, 42,
   17, 39, 34, 91, 30, 13, 15, 26, 33, 14, 11, 7, 22, 35, 6, 5, 21, 10, 3, 2, 1]

private def prefix59 : List ℕ := prefix59Rev.reverse

private lemma checkChain_prefix59 : checkChain prefix59Rev = true := by decide +kernel

private lemma terms_56_eq : terms 56 = prefix59Rev :=
  terms_eq_of_checkChain 56 prefix59Rev (by decide) checkChain_prefix59

private lemma a_eq_prefix59 {n : ℕ} (hn1 : 1 ≤ n) (hn59 : n ≤ 59) :
    a n = prefix59.getD (n - 1) 0 := by
  rw [a_eq_rev_getD (k := 56) hn1 (by omega), terms_56_eq]
  rfl

private lemma prefix59_consec_primes {n : ℕ} (hn1 : 1 ≤ n) (hn59 : n ≤ 59)
    (hp1 : (a n).Prime) (hp2 : (a (n + 1)).Prime) :
    n ∈ ({2, 10, 38, 50, 56} : Finset ℕ) := by
  have h59 : n ≠ 59 := by
    rintro rfl
    rw [a_eq_prefix59 (by omega) (by omega)] at hp1
    exact (by decide +kernel : ¬ (prefix59.getD 58 0).Prime) hp1
  have hn58 : n ≤ 58 := by omega
  rw [a_eq_prefix59 hn1 (by omega)] at hp1
  rw [a_eq_prefix59 (by omega) (by omega)] at hp2
  have hdec : ∀ m ∈ Finset.Icc 1 58,
      (prefix59.getD (m - 1) 0).Prime → (prefix59.getD m 0).Prime →
        m ∈ ({2, 10, 38, 50, 56} : Finset ℕ) := by decide +kernel
  exact hdec n (Finset.mem_Icc.mpr ⟨hn1, hn58⟩) hp1 (by simpa using hp2)

private lemma prefix59_all_primes_le_53 {q : ℕ} (hq : q.Prime) (hq53 : q ≤ 53) :
    ∃ i, 1 ≤ i ∧ i ≤ 57 ∧ a i = q := by
  have hdec : ∀ q ∈ Finset.range 54, q.Prime →
      ∃ i ∈ Finset.Icc 1 57, prefix59.getD (i - 1) 0 = q := by decide +kernel
  obtain ⟨i, hi, heq⟩ := hdec q (Finset.mem_range.mpr (by omega)) hq
  rw [Finset.mem_Icc] at hi
  exact ⟨i, hi.1, hi.2, (a_eq_prefix59 hi.1 (by omega)).trans heq⟩

private lemma prefix59_all_two_mul_primes_le_53 {q : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) (hq53 : q ≤ 53) :
    ∃ i, 1 ≤ i ∧ i ≤ 58 ∧ a i = 2 * q := by
  have hdec : ∀ q ∈ Finset.Icc 3 53, q.Prime →
      ∃ i ∈ Finset.Icc 1 58, prefix59.getD (i - 1) 0 = 2 * q := by decide +kernel
  obtain ⟨i, hi, heq⟩ := hdec q (Finset.mem_Icc.mpr ⟨hq3, hq53⟩) hq
  rw [Finset.mem_Icc] at hi
  exact ⟨i, hi.1, hi.2, (a_eq_prefix59 hi.1 (by omega)).trans heq⟩

private lemma prefix59_prime_dvd_le_53 {i q : ℕ} (hi1 : 1 ≤ i) (hi59 : i ≤ 59)
    (hq : q.Prime) (hdvd : q ∣ a i) : q ≤ 53 := by
  rw [a_eq_prefix59 hi1 hi59] at hdvd
  have hle : q ≤ prefix59.getD (i - 1) 0 := by
    have hpos : 0 < prefix59.getD (i - 1) 0 := by
      have := a_pos hi1; rwa [a_eq_prefix59 hi1 hi59] at this
    exact Nat.le_of_dvd hpos hdvd
  have hmax : ∀ k ∈ Finset.Icc 1 59, prefix59.getD (k - 1) 0 ≤ 159 := by decide +kernel
  have hq159 : q ≤ 159 := hle.trans (hmax i (Finset.mem_Icc.mpr ⟨hi1, hi59⟩))
  have hdec : ∀ k ∈ Finset.Icc 1 59, ∀ q ∈ Finset.range 160,
      q.Prime → q ∣ prefix59.getD (k - 1) 0 → q ≤ 53 := by decide +kernel
  exact hdec i (Finset.mem_Icc.mpr ⟨hi1, hi59⟩) q (Finset.mem_range.mpr (by omega)) hq hdvd

private lemma prime_ge_59_of_gt_53 {p : ℕ} (hp : p.Prime) (hgt : 53 < p) : 59 ≤ p := by
  by_contra hlt
  have : p = 54 ∨ p = 55 ∨ p = 56 ∨ p = 57 ∨ p = 58 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> exact (by decide : ¬ Nat.Prime _) hp

/-! ## Section 3: Unconditional fresh-prime semiprime, strict ordering, and `p^2` bound -/

private lemma first_app_semiprime {j p : ℕ} (hj : 4 ≤ j) (hp : p.Prime)
    (hdvd : p ∣ a j) (hfresh : ∀ i, 1 ≤ i → i < j → ¬ p ∣ a i) :
    a j = (a (j - 2)).minFac * p := by
  set r := (a (j - 2)).minFac
  have hgt : 1 < a (j - 2) := a_gt_one (by omega)
  have hr_prime : r.Prime := Nat.minFac_prime (by omega)
  have hr_dvd : r ∣ a (j - 2) := Nat.minFac_dvd (a (j - 2))
  have hr_ne_p : r ≠ p := by
    rintro rfl
    exact hfresh (j - 2) (by omega) (by omega) hr_dvd
  have hcop_prev : Nat.Coprime (a (j - 1)) (a (j - 2)) := by
    have h := a_coprime_prev (n := j - 1) (by omega)
    simpa [show j - 1 - 1 = j - 2 by omega] using h
  have hr_ndvd : ¬ r ∣ a (j - 1) := by
    intro h
    have hd : r ∣ Nat.gcd (a (j - 1)) (a (j - 2)) := Nat.dvd_gcd h hr_dvd
    rw [hcop_prev.gcd_eq_one] at hd
    exact hr_prime.not_dvd_one hd
  have hp_ndvd : ¬ p ∣ a (j - 1) := hfresh (j - 1) (by omega) (by omega)
  have hle : a j ≤ r * p := by
    apply a_le_of_eligible hj (Nat.mul_pos hr_prime.pos hp.pos)
    · exact squarefree_mul_of_coprime hr_prime.squarefree hp.squarefree
        ((Nat.coprime_primes hr_prime hp).mpr hr_ne_p)
    · intro i hi1 hij heq
      exact hfresh i hi1 hij ⟨r, by rw [heq, mul_comm]⟩
    · have hd : r ∣ Nat.gcd (r * p) (a (j - 2)) := Nat.dvd_gcd (dvd_mul_right r p) hr_dvd
      have hpos : 0 < Nat.gcd (r * p) (a (j - 2)) :=
        Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hr_prime.pos hp.pos)
      have := Nat.le_of_dvd hpos hd
      have := hr_prime.two_le
      omega
    · exact (hr_prime.coprime_iff_not_dvd.mpr hr_ndvd).mul_left
        (hp.coprime_iff_not_dvd.mpr hp_ndvd)
  have hge : r * p ≤ a j := by
    have hg : 1 < Nat.gcd (a j) (a (j - 2)) := a_not_coprime_prev2 hj
    set q := (Nat.gcd (a j) (a (j - 2))).minFac
    have hq_prime : q.Prime := Nat.minFac_prime (by omega)
    have hq_gcd : q ∣ Nat.gcd (a j) (a (j - 2)) := Nat.minFac_dvd _
    have hq_aj : q ∣ a j := hq_gcd.trans (Nat.gcd_dvd_left _ _)
    have hq_aj2 : q ∣ a (j - 2) := hq_gcd.trans (Nat.gcd_dvd_right _ _)
    have hq_ne_p : q ≠ p := by
      rintro rfl
      exact hfresh (j - 2) (by omega) (by omega) hq_aj2
    have hqp_dvd : q * p ∣ a j :=
      ((Nat.coprime_primes hq_prime hp).mpr hq_ne_p).mul_dvd_of_dvd_of_dvd hq_aj hdvd
    have hqp_le : q * p ≤ a j := Nat.le_of_dvd (a_pos (by omega)) hqp_dvd
    have hr_le_q : r ≤ q := Nat.minFac_le_of_dvd hq_prime.two_le hq_aj2
    exact (Nat.mul_le_mul_right p hr_le_q).trans hqp_le
  exact le_antisymm hle hge

private lemma first_app_strict_order {j p : ℕ} (hj : 4 ≤ j) (hp : p.Prime)
    (hdvd : p ∣ a j) (hfresh : ∀ i, 1 ≤ i → i < j → ¬ p ∣ a i) :
    ∀ q, q.Prime → q < p → ∃ i, 1 ≤ i ∧ i < j ∧ q ∣ a i := by
  intro q hq hqp
  by_contra hno
  push Not at hno
  have hsemi := first_app_semiprime hj hp hdvd hfresh
  set r := (a (j - 2)).minFac
  have hgt : 1 < a (j - 2) := a_gt_one (by omega)
  have hr_prime : r.Prime := Nat.minFac_prime (by omega)
  have hr_dvd : r ∣ a (j - 2) := Nat.minFac_dvd (a (j - 2))
  have hr_ne_q : r ≠ q := by
    rintro rfl
    exact hno (j - 2) (by omega) (by omega) hr_dvd
  have hcop_prev : Nat.Coprime (a (j - 1)) (a (j - 2)) := by
    have h := a_coprime_prev (n := j - 1) (by omega)
    simpa [show j - 1 - 1 = j - 2 by omega] using h
  have hr_ndvd : ¬ r ∣ a (j - 1) := by
    intro h
    have hd : r ∣ Nat.gcd (a (j - 1)) (a (j - 2)) := Nat.dvd_gcd h hr_dvd
    rw [hcop_prev.gcd_eq_one] at hd
    exact hr_prime.not_dvd_one hd
  have hq_ndvd : ¬ q ∣ a (j - 1) := hno (j - 1) (by omega) (by omega)
  have hle : a j ≤ r * q := by
    apply a_le_of_eligible hj (Nat.mul_pos hr_prime.pos hq.pos)
    · exact squarefree_mul_of_coprime hr_prime.squarefree hq.squarefree
        ((Nat.coprime_primes hr_prime hq).mpr hr_ne_q)
    · intro i hi1 hij heq
      exact hno i hi1 hij ⟨r, by rw [heq, mul_comm]⟩
    · have hd : r ∣ Nat.gcd (r * q) (a (j - 2)) := Nat.dvd_gcd (dvd_mul_right r q) hr_dvd
      have hpos : 0 < Nat.gcd (r * q) (a (j - 2)) :=
        Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hr_prime.pos hq.pos)
      have := Nat.le_of_dvd hpos hd
      have := hr_prime.two_le
      omega
    · exact (hr_prime.coprime_iff_not_dvd.mpr hr_ndvd).mul_left
        (hq.coprime_iff_not_dvd.mpr hq_ndvd)
  rw [hsemi] at hle
  have hlt : r * q < r * p := Nat.mul_lt_mul_of_pos_left hqp hr_prime.pos
  omega

private lemma prime_factors_lt_of_fresh {j p : ℕ} (hp : p.Prime)
    (hfresh : ∀ i, 1 ≤ i → i < j → ¬ p ∣ a i) :
    ∀ i q, 1 ≤ i → i < j → q.Prime → q ∣ a i → q < p := by
  intro i q hi1 hij hq hdvd
  by_contra hge
  have hpq : p < q := by
    have hne : q ≠ p := by rintro rfl; exact hfresh i hi1 hij hdvd
    omega
  classical
  have hex : ∃ t, 1 ≤ t ∧ q ∣ a t := ⟨i, hi1, hdvd⟩
  set i₀ := Nat.find hex
  have hi₀_spec : 1 ≤ i₀ ∧ q ∣ a i₀ := Nat.find_spec hex
  have hi₀_le : i₀ ≤ i := Nat.find_min' hex ⟨hi1, hdvd⟩
  have hi₀_fresh : ∀ t, 1 ≤ t → t < i₀ → ¬ q ∣ a t := by
    intro t ht1 hti hdt
    exact Nat.find_min hex hti ⟨ht1, hdt⟩
  by_cases hi₀4 : 4 ≤ i₀
  · obtain ⟨t, ht1, hti₀, hpt⟩ := first_app_strict_order hi₀4 hq hi₀_spec.2 hi₀_fresh p hp hpq
    exact hfresh t ht1 (by omega) hpt
  · have : i₀ = 1 ∨ i₀ = 2 ∨ i₀ = 3 := by omega
    rcases this with h | h | h
    · rw [h, a_one] at hi₀_spec; exact hq.not_dvd_one hi₀_spec.2
    · rw [h, a_two] at hi₀_spec
      have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hi₀_spec.2
      have := hp.two_le; omega
    · rw [h, a_three] at hi₀_spec
      have hq3 : q = 3 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hi₀_spec.2
      have hp2 : p = 2 := by have := hp.two_le; omega
      subst hp2
      exact hfresh 2 (by omega) (by omega) (by rw [a_two])

private lemma prev_lt_sq_of_fresh {j p : ℕ} (hj : 5 ≤ j) (hp : p.Prime)
    (hfresh : ∀ i, 1 ≤ i → i < j → ¬ p ∣ a i) :
    a (j - 1) < p ^ 2 := by
  set s := (a (j - 3)).minFac
  have hgt : 1 < a (j - 3) := a_gt_one (by omega)
  have hs_prime : s.Prime := Nat.minFac_prime (by omega)
  have hs_dvd : s ∣ a (j - 3) := Nat.minFac_dvd (a (j - 3))
  have hs_lt : s < p :=
    prime_factors_lt_of_fresh hp hfresh (j - 3) s (by omega) (by omega) hs_prime hs_dvd
  have hcop_prev : Nat.Coprime (a (j - 2)) (a (j - 3)) := by
    have h := a_coprime_prev (n := j - 2) (by omega)
    simpa [show j - 2 - 1 = j - 3 by omega] using h
  have hs_ndvd : ¬ s ∣ a (j - 2) := by
    intro h
    have hd : s ∣ Nat.gcd (a (j - 2)) (a (j - 3)) := Nat.dvd_gcd h hs_dvd
    rw [hcop_prev.gcd_eq_one] at hd
    exact hs_prime.not_dvd_one hd
  have hp_ndvd : ¬ p ∣ a (j - 2) := hfresh (j - 2) (by omega) (by omega)
  have hle : a (j - 1) ≤ s * p := by
    apply a_le_of_eligible (n := j - 1) (by omega) (Nat.mul_pos hs_prime.pos hp.pos)
    · exact squarefree_mul_of_coprime hs_prime.squarefree hp.squarefree
        ((Nat.coprime_primes hs_prime hp).mpr (by omega))
    · intro i hi1 hij heq
      exact hfresh i hi1 (by omega) ⟨s, by rw [heq, mul_comm]⟩
    · have hd : s ∣ Nat.gcd (s * p) (a (j - 1 - 2)) := by
        rw [show j - 1 - 2 = j - 3 by omega]
        exact Nat.dvd_gcd (dvd_mul_right s p) hs_dvd
      have hpos : 0 < Nat.gcd (s * p) (a (j - 1 - 2)) :=
        Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hs_prime.pos hp.pos)
      have := Nat.le_of_dvd hpos hd
      have := hs_prime.two_le
      omega
    · rw [show j - 1 - 1 = j - 2 by omega]
      exact (hs_prime.coprime_iff_not_dvd.mpr hs_ndvd).mul_left
        (hp.coprime_iff_not_dvd.mpr hp_ndvd)
  have hsp : s * p < p ^ 2 := by
    rw [sq]
    exact Nat.mul_lt_mul_of_pos_right hs_lt hp.pos
  exact hle.trans_lt hsp

private lemma all_mults_used_of_fresh {j p : ℕ} (hj : 4 ≤ j) (hp : p.Prime)
    (hdvd : p ∣ a j) (hfresh : ∀ i, 1 ≤ i → i < j → ¬ p ∣ a i) :
    ∀ u, 0 < u → u < p → Squarefree u →
      Nat.Coprime u ((a (j - 2)).minFac * a (j - 1)) →
      ∃ i, 1 ≤ i ∧ i < j ∧ a i = (a (j - 2)).minFac * u := by
  intro u hu0 hup husq hucop
  have hsemi := first_app_semiprime hj hp hdvd hfresh
  set r := (a (j - 2)).minFac
  have hgt : 1 < a (j - 2) := a_gt_one (by omega)
  have hr_prime : r.Prime := Nat.minFac_prime (by omega)
  have hr_dvd : r ∣ a (j - 2) := Nat.minFac_dvd (a (j - 2))
  have hcop_prev : Nat.Coprime (a (j - 1)) (a (j - 2)) := by
    have h := a_coprime_prev (n := j - 1) (by omega)
    simpa [show j - 1 - 1 = j - 2 by omega] using h
  have hr_ndvd : ¬ r ∣ a (j - 1) := by
    intro h
    have hd : r ∣ Nat.gcd (a (j - 1)) (a (j - 2)) := Nat.dvd_gcd h hr_dvd
    rw [hcop_prev.gcd_eq_one] at hd
    exact hr_prime.not_dvd_one hd
  have hru_cop : Nat.Coprime r u := (hucop.coprime_mul_right_right).symm
  have hu_prev : Nat.Coprime u (a (j - 1)) := hucop.coprime_mul_left_right
  by_contra hno
  push Not at hno
  have hle : a j ≤ r * u := by
    apply a_le_of_eligible hj (Nat.mul_pos hr_prime.pos hu0)
    · exact squarefree_mul_of_coprime hr_prime.squarefree husq hru_cop
    · exact hno
    · have hd : r ∣ Nat.gcd (r * u) (a (j - 2)) := Nat.dvd_gcd (dvd_mul_right r u) hr_dvd
      have hpos : 0 < Nat.gcd (r * u) (a (j - 2)) :=
        Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hr_prime.pos hu0)
      have := Nat.le_of_dvd hpos hd
      have := hr_prime.two_le
      omega
    · exact (hr_prime.coprime_iff_not_dvd.mpr hr_ndvd).mul_left hu_prev
  rw [hsemi] at hle
  have hlt : r * u < r * p := Nat.mul_lt_mul_of_pos_left hup hr_prime.pos
  omega

/-! ## Section 4: Bertrand prime-anchor exclusion (adapted from `PrimeAnchor.lean` by `agent_theoretical`) -/

private theorem three_witnesses {p : ℕ} (hp : 53 ≤ p) :
    ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧
      7 < a ∧ a < b ∧ b < c ∧ c < p ∧ p ≤ 8 * a ∧ p ≤ 4 * b ∧ p ≤ 2 * c := by
  by_cases h : p < 59
  · exact ⟨37, 41, 43, by decide, by decide, by decide, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega⟩
  obtain ⟨x, hx, hx1, hx2⟩ := Nat.exists_prime_lt_and_le_two_mul
    (n := (p - 1) / 2) (by omega)
  obtain ⟨y, hy, hy1, hy2⟩ := Nat.exists_prime_lt_and_le_two_mul
    (n := (p - 1) / 4) (by omega)
  obtain ⟨z, hz, hz1, hz2⟩ := Nat.exists_prime_lt_and_le_two_mul
    (n := (p - 1) / 8) (by omega)
  exact ⟨z, y, x, hz, hy, hx, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem cop105 {p : ℕ} (h : Nat.Prime p) (hp : 7 < p) :
    Nat.Coprime (3 * 5 * 7) p :=
  (((Nat.coprime_primes (by decide : Nat.Prime 3) h).mpr (by omega)).mul_left
    ((Nat.coprime_primes (by decide : Nat.Prime 5) h).mpr (by omega))).mul_left
      ((Nat.coprime_primes (by decide : Nat.Prime 7) h).mpr (by omega))

private theorem pair_bound {p q y a b : ℕ} (hp : 53 ≤ p) (hq : 7 < q)
    (hy : 0 < y) (hy' : y < p ^ 2)
    (h : ∀ z : ℕ, 3 ≤ z → z < p → z.Prime → z ≠ q → z ∣ y)
    (ha : Nat.Prime a) (hb : Nat.Prime b) (ha7 : 7 < a) (hb7 : 7 < b)
    (hap : a < p) (hbp : b < p) (hpa : p ≤ 8 * a) (hpb : p ≤ 8 * b)
    (hab : a ≠ b) (haq : a ≠ q) (hbq : b ≠ q) : False := by
  have aux : 3 * 5 * 7 ∣ y :=
    (by decide : Nat.Coprime (3 * 5) 7).mul_dvd_of_dvd_of_dvd
      ((by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd
        (h 3 (by omega) (by omega) (by decide) (by omega))
        (h 5 (by omega) (by omega) (by decide) (by omega)))
      (h 7 (by omega) (by omega) (by decide) (by omega))
  have da := h a (by omega) hap ha haq
  have db := h b (by omega) hbp hb hbq
  have dab := ((Nat.coprime_primes ha hb).mpr hab).mul_dvd_of_dvd_of_dvd da db
  have hd := ((cop105 ha ha7).mul_right (cop105 hb hb7)).mul_dvd_of_dvd_of_dvd aux dab
  have hi := Nat.le_of_dvd hy hd
  have hh := Nat.mul_le_mul hpa hpb
  rw [sq] at hy'
  nlinarith

private theorem no_prime_anchor_div {p q y : ℕ} (hp : 53 ≤ p) (hq_lt : q < p)
    (hy_pos : 0 < y) (hy_lt : y < p ^ 2)
    (hdiv : ∀ z : ℕ, 3 ≤ z → z < p → z.Prime → z ≠ q → z ∣ y) : False := by
  obtain ⟨a, b, c, ha, hb, hc, ha7, hab, hbc, hcp, hpa, hpb, hpc⟩ := three_witnesses hp
  by_cases hq : 7 < q
  · by_cases ea : a = q
    · exact pair_bound hp hq hy_pos hy_lt hdiv hb hc (by omega) (by omega)
        (by omega) hcp (by omega) (by omega) (by omega) (by omega) (by omega)
    by_cases eb : b = q
    · exact pair_bound hp hq hy_pos hy_lt hdiv ha hc ha7 (by omega)
        (by omega) hcp hpa (by omega) (by omega) ea (by omega)
    exact pair_bound hp hq hy_pos hy_lt hdiv ha hb ha7 (by omega)
      (by omega) (by omega) hpa (by omega) (by omega) ea eb
  have da := hdiv a (by omega) (by omega) ha (by omega)
  have db := hdiv b (by omega) (by omega) hb (by omega)
  have dc := hdiv c (by omega) hcp hc (by omega)
  have dbc := ((Nat.coprime_primes hb hc).mpr (by omega)).mul_dvd_of_dvd_of_dvd db dc
  have hd := (((Nat.coprime_primes ha hb).mpr (by omega)).mul_right
    ((Nat.coprime_primes ha hc).mpr (by omega))).mul_dvd_of_dvd_of_dvd da dbc
  have hi := Nat.le_of_dvd hy_pos hd
  have hh := Nat.mul_le_mul hpb hpc
  have hz := Nat.mul_le_mul_right (b * c) (show 8 ≤ a by omega)
  rw [sq] at hy_lt
  nlinarith

/-! ## Section 5: Minimal-deviation reduction and exact equivalence -/

private def BadAt (j : ℕ) : Prop :=
  60 ≤ j ∧
  ((∃ p : ℕ, p.Prime ∧ p ∣ a j ∧ (∀ i : ℕ, 1 ≤ i → i < j → ¬ p ∣ a i) ∧ a j ≠ 2 * p) ∨
   (62 ≤ j ∧ ∃ p : ℕ, p.Prime ∧ a (j - 2) = 2 * p ∧
     (∀ i : ℕ, 1 ≤ i → i < j - 2 → ¬ p ∣ a i) ∧ a j ≠ p))

private lemma normal_before_of_least {j : ℕ} (hmin : ∀ i : ℕ, i < j → ¬ BadAt i) :
    ∀ i q : ℕ, 60 ≤ i → i < j → q.Prime → q ∣ a i →
      (∀ t : ℕ, 1 ≤ t → t < i → ¬ q ∣ a t) →
      a i = 2 * q ∧ (i + 2 < j → a (i + 2) = q) := by
  intro i q hi60 hij hq hqi hqfresh
  have hai : a i = 2 * q := by
    by_contra hne
    exact hmin i hij ⟨hi60, Or.inl ⟨q, hq, hqi, hqfresh, hne⟩⟩
  refine ⟨hai, fun hi2 => ?_⟩
  by_contra hne
  apply hmin (i + 2) hi2
  refine ⟨by omega, Or.inr ⟨by omega, q, hq, ?_, ?_, hne⟩⟩
  · simpa using hai
  · simpa using hqfresh

private lemma prime_term_dvd_prev2 {m : ℕ} (hm : 4 ≤ m) (hpm : (a m).Prime) :
    a m ∣ a (m - 2) := by
  have hg := a_not_coprime_prev2 hm
  have hd : Nat.gcd (a m) (a (m - 2)) ∣ a m := Nat.gcd_dvd_left _ _
  rcases hpm.eq_one_or_self_of_dvd _ hd with h1 | hself
  · omega
  · rw [← hself]; exact Nat.gcd_dvd_right _ _

private lemma exists_badAt_of_consec {n : ℕ} (hn : 60 ≤ n)
    (hp1 : (a n).Prime) (hp2 : (a (n + 1)).Prime) :
    ∃ j : ℕ, j ≤ n - 1 ∧ BadAt j := by
  classical
  by_contra hno
  push Not at hno
  -- First show `BadAt n` and `BadAt (n + 1)` are both false when `a n, a (n+1)` are prime
  have hnbad : ∀ m : ℕ, 60 ≤ m → (a m).Prime → ¬ BadAt m := by
    intro m hm hpm hbad
    rcases hbad.2 with ⟨p, hp, hpm_dvd, hpfresh, _⟩ | ⟨hm62, p, hp, ham2, _, hne⟩
    · have hp_eq : p = a m := (Nat.prime_dvd_prime_iff_eq hp hpm).mp hpm_dvd
      subst hp_eq
      exact hpfresh (m - 2) (by omega) (by omega) (prime_term_dvd_prev2 (by omega) hpm)
    · have hdvd : a m ∣ 2 * p := by rw [← ham2]; exact prime_term_dvd_prev2 (by omega) hpm
      have hgt53 : 53 < a m := by
        by_contra hle
        obtain ⟨i, hi1, hi57, hai⟩ := prefix59_all_primes_le_53 hpm (by omega)
        have := a_injective hi1 (by omega) hai
        omega
      rcases hpm.dvd_mul.mp hdvd with h2 | hp'
      · have := Nat.le_of_dvd (by omega) h2; omega
      · exact hne ((Nat.prime_dvd_prime_iff_eq hpm hp).mp hp')
  have hno_le : ∀ j : ℕ, j < n + 2 → ¬ BadAt j := by
    intro j hj
    by_cases hj1 : j ≤ n - 1
    · exact hno j hj1
    · have : j = n ∨ j = n + 1 := by omega
      rcases this with h | h
      · rw [h]; exact hnbad n hn hp1
      · rw [h]; exact hnbad (n + 1) (by omega) hp2
  have hnorm := normal_before_of_least hno_le
  -- Every prime a m (m ∈ {n, n+1}) must have a (m - 2) = 2 * a m, hence even!
  have heven : ∀ m : ℕ, 60 ≤ m → m ≤ n + 1 → (a m).Prime → 2 ∣ a (m - 2) := by
    intro m hm60 hmn hpm
    have hgt53 : 53 < a m := by
      by_contra hle
      obtain ⟨i, hi1, hi57, hai⟩ := prefix59_all_primes_le_53 hpm (by omega)
      have := a_injective hi1 (by omega) hai
      omega
    have hex : ∃ i, 1 ≤ i ∧ a m ∣ a i := ⟨m, by omega, dvd_refl _⟩
    set j₀ := Nat.find hex
    have hj₀_spec : 1 ≤ j₀ ∧ a m ∣ a j₀ := Nat.find_spec hex
    have hj₀_le : j₀ ≤ m - 2 := Nat.find_min' hex ⟨by omega, prime_term_dvd_prev2 (by omega) hpm⟩
    have hj₀_fresh : ∀ t, 1 ≤ t → t < j₀ → ¬ a m ∣ a t := by
      intro t ht1 htj hdt
      exact Nat.find_min hex htj ⟨ht1, hdt⟩
    have hj₀_60 : 60 ≤ j₀ := by
      by_contra hlt
      have := prefix59_prime_dvd_le_53 hj₀_spec.1 (by omega) hpm hj₀_spec.2
      omega
    obtain ⟨h2, hrel⟩ := hnorm j₀ (a m) hj₀_60 (by omega) hpm hj₀_spec.2 hj₀_fresh
    have hrel_eq : a (j₀ + 2) = a m := hrel (by omega)
    have hjm : j₀ + 2 = m := a_injective (by omega) (by omega) hrel_eq
    have hj_eq : j₀ = m - 2 := by omega
    rw [← hj_eq, h2]
    exact dvd_mul_right 2 (a m)
  have he1 : 2 ∣ a (n - 2) := heven n hn (by omega) hp1
  have he2 : 2 ∣ a (n - 1) := by
    simpa [show n + 1 - 2 = n - 1 by omega] using heven (n + 1) (by omega) (by omega) hp2
  have hcop : Nat.Coprime (a (n - 1)) (a (n - 2)) := by
    have h := a_coprime_prev (n := n - 1) (by omega)
    simpa [show n - 1 - 1 = n - 2 by omega] using h
  have hd : 2 ∣ Nat.gcd (a (n - 1)) (a (n - 2)) := Nat.dvd_gcd he2 he1
  rw [hcop.gcd_eq_one] at hd
  omega

private lemma badAt_delayed_witness {n j : ℕ}
    (hn : 60 ≤ n) (hp1 : (a n).Prime) (hp2 : (a (n + 1)).Prime)
    (hjn : j ≤ n - 1) (hmin : ∀ i : ℕ, i < j → ¬ BadAt i)
    (hj62 : 62 ≤ j) {p : ℕ} (hp : p.Prime)
    (haj2 : a (j - 2) = 2 * p) (hpfresh : ∀ i : ℕ, 1 ≤ i → i < j - 2 → ¬ p ∣ a i)
    (hajne : a j ≠ p) :
    ∃ n' j' p' u : ℕ,
      60 ≤ n' ∧ (a n').Prime ∧ (a (n' + 1)).Prime ∧
      62 ≤ j' ∧ j' ≤ n' - 1 ∧
      p'.Prime ∧ 59 ≤ p' ∧
      a (j' - 2) = 2 * p' ∧
      (∀ i : ℕ, 1 ≤ i → i < j' - 2 → ¬ p' ∣ a i) ∧
      (∀ i q : ℕ, 60 ≤ i → i < j' → q.Prime → q ∣ a i →
        (∀ t : ℕ, 1 ≤ t → t < i → ¬ q ∣ a t) →
        a i = 2 * q ∧ (i + 2 < j' → a (i + 2) = q)) ∧
      Odd u ∧ Squarefree u ∧ 1 < u ∧ ¬ u.Prime ∧ 2 * u < p' ∧
      a j' = 2 * u ∧
      1 < Nat.gcd u (a (j' - 3)) ∧
      Nat.Coprime u (a (j' - 1)) ∧
      (∀ q : ℕ, q.Prime → q ∣ u →
        (∃ i : ℕ, 1 ≤ i ∧ i ≤ j' - 3 ∧ a i = 2 * q) ∧
        (∃ i : ℕ, 1 ≤ i ∧ i ≤ j' - 1 ∧ a i = q)) ∧
      (∀ k : ℕ, 4 ≤ k → k < j' → 2 ∣ a (k - 2) →
        2 * u < a k → 1 < Nat.gcd u (a (k - 1))) := by
  have hnorm := normal_before_of_least hmin
  have hp59 : 59 ≤ p := by
    apply prime_ge_59_of_gt_53 hp
    by_contra hle
    obtain ⟨i, hi1, hi57, hai⟩ := prefix59_all_primes_le_53 hp (by omega)
    exact hpfresh i hi1 (by omega) (by rw [hai])
  have hcop_j1_j2 : Nat.Coprime (a (j - 1)) (2 * p) := by
    have h := a_coprime_prev (n := j - 1) (by omega)
    rwa [show j - 1 - 1 = j - 2 by omega, haj2] at h
  have hp_le : a j ≤ p := by
    apply a_le_of_eligible (by omega) hp.pos hp.squarefree
    · intro i hi1 hij heq
      by_cases hi2 : i < j - 2
      · exact hpfresh i hi1 hi2 (by rw [heq])
      · have : i = j - 2 ∨ i = j - 1 := by omega
        rcases this with rfl | rfl
        · rw [haj2] at heq; omega
        · have hd : p ∣ Nat.gcd (a (j - 1)) (2 * p) :=
            Nat.dvd_gcd (by rw [heq]) (dvd_mul_left p 2)
          rw [hcop_j1_j2.gcd_eq_one] at hd
          exact hp.not_dvd_one hd
    · rw [haj2]
      have hd : p ∣ Nat.gcd p (2 * p) := Nat.dvd_gcd (dvd_refl p) (dvd_mul_left p 2)
      have hpos : 0 < Nat.gcd p (2 * p) := Nat.gcd_pos_of_pos_left _ hp.pos
      have := Nat.le_of_dvd hpos hd
      omega
    · exact hcop_j1_j2.coprime_mul_left_right.symm
  have haj_lt_p : a j < p := lt_of_le_of_ne hp_le hajne
  have h2_dvd_aj : 2 ∣ a j := by
    have hg := a_not_coprime_prev2 (n := j) (by omega)
    rw [haj2] at hg
    set d := (Nat.gcd (a j) (2 * p)).minFac
    have hd_prime : d.Prime := Nat.minFac_prime (by omega)
    have hd_gcd : d ∣ Nat.gcd (a j) (2 * p) := Nat.minFac_dvd _
    have hd_aj : d ∣ a j := hd_gcd.trans (Nat.gcd_dvd_left _ _)
    have hd_2p : d ∣ 2 * p := hd_gcd.trans (Nat.gcd_dvd_right _ _)
    rcases hd_prime.dvd_mul.mp hd_2p with h2 | hp'
    · have hd2 : d = 2 := (Nat.prime_dvd_prime_iff_eq hd_prime Nat.prime_two).mp h2
      rwa [← hd2]
    · have hdp : d = p := (Nat.prime_dvd_prime_iff_eq hd_prime hp).mp hp'
      rw [hdp] at hd_aj
      have := Nat.le_of_dvd (a_pos (by omega)) hd_aj
      omega
  obtain ⟨u, hu_eq⟩ := h2_dvd_aj
  have hsq2u : Squarefree (2 * u) := by rw [← hu_eq]; exact a_squarefree (by omega)
  have hu_sq : Squarefree u := hsq2u.squarefree_of_dvd (dvd_mul_left u 2)
  have hu_odd : Odd u := by
    rw [Nat.odd_iff]
    by_contra hne
    have h2u : 2 ∣ u := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨w, rfl⟩ := h2u
    have h4 : 2 * 2 ∣ 2 * (2 * w) := ⟨w, by ring⟩
    have := Nat.isUnit_iff.mp (hsq2u 2 h4)
    omega
  have hu_pos : 0 < u := by
    have := a_pos (n := j) (by omega)
    omega
  have hu_gt1 : 1 < u := by
    by_contra hle
    have hu1 : u = 1 := by omega
    rw [hu1, mul_one] at hu_eq
    have := a_injective (by omega) (by omega) (hu_eq.trans a_two.symm)
    omega
  have h2u_lt_p : 2 * u < p := by omega
  -- Blocked at every earlier even-anchor jump past 2 * u
  have hblocked : ∀ k : ℕ, 4 ≤ k → k < j → 2 ∣ a (k - 2) → 2 * u < a k →
      1 < Nat.gcd u (a (k - 1)) := by
    intro k hk4 hkj h2k hgt
    have hcop_2u_k1 : ¬ Nat.Coprime (2 * u) (a (k - 1)) := by
      intro hcop
      have hle : a k ≤ 2 * u := by
        apply a_le_of_eligible hk4 (by omega) hsq2u
        · intro i hi1 hik heq
          have := a_injective hi1 (by omega) (heq.trans hu_eq.symm)
          omega
        · have hd : 2 ∣ Nat.gcd (2 * u) (a (k - 2)) := Nat.dvd_gcd (dvd_mul_right 2 u) h2k
          have hpos : 0 < Nat.gcd (2 * u) (a (k - 2)) := Nat.gcd_pos_of_pos_left _ (by omega)
          have := Nat.le_of_dvd hpos hd
          omega
        · exact hcop
      omega
    have hcop_k1_k2 : Nat.Coprime (a (k - 1)) (a (k - 2)) := by
      have h := a_coprime_prev (n := k - 1) (by omega)
      simpa [show k - 1 - 1 = k - 2 by omega] using h
    have h2_cop_k1 : Nat.Coprime 2 (a (k - 1)) := by
      rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
      intro h2k1
      have hd : 2 ∣ Nat.gcd (a (k - 1)) (a (k - 2)) := Nat.dvd_gcd h2k1 h2k
      rw [hcop_k1_k2.gcd_eq_one] at hd
      omega
    have hgcd_eq : Nat.gcd (2 * u) (a (k - 1)) = Nat.gcd u (a (k - 1)) :=
      h2_cop_k1.gcd_mul_left_cancel u
    have hpos : 0 < Nat.gcd u (a (k - 1)) := Nat.gcd_pos_of_pos_left _ hu_pos
    have hne1 : Nat.gcd u (a (k - 1)) ≠ 1 := by
      intro h1
      apply hcop_2u_k1
      exact hgcd_eq.trans h1
    omega
  -- Show 2 ∣ a (j - 4)
  have h2_j4 : 2 ∣ a (j - 4) := by
    have hg := a_not_coprime_prev2 (n := j - 2) (by omega)
    rw [show j - 2 - 2 = j - 4 by omega, haj2] at hg
    set d := (Nat.gcd (2 * p) (a (j - 4))).minFac
    have hd_prime : d.Prime := Nat.minFac_prime (by omega)
    have hd_gcd : d ∣ Nat.gcd (2 * p) (a (j - 4)) := Nat.minFac_dvd _
    have hd_2p : d ∣ 2 * p := hd_gcd.trans (Nat.gcd_dvd_left _ _)
    have hd_j4 : d ∣ a (j - 4) := hd_gcd.trans (Nat.gcd_dvd_right _ _)
    rcases hd_prime.dvd_mul.mp hd_2p with h2 | hp'
    · have hd2 : d = 2 := (Nat.prime_dvd_prime_iff_eq hd_prime Nat.prime_two).mp h2
      rwa [← hd2]
    · have hdp : d = p := (Nat.prime_dvd_prime_iff_eq hd_prime hp).mp hp'
      rw [hdp] at hd_j4
      exact (hpfresh (j - 4) (by omega) (by omega) hd_j4).elim
  have hgcd_u_j3 : 1 < Nat.gcd u (a (j - 3)) := by
    have h := hblocked (j - 2) (by omega) (by omega)
      (by simpa [show j - 2 - 2 = j - 4 by omega] using h2_j4) (by rw [haj2]; omega)
    simpa [show j - 2 - 1 = j - 3 by omega] using h
  have hcop_u_j1 : Nat.Coprime u (a (j - 1)) := by
    have h := a_coprime_prev (n := j) (by omega)
    rw [hu_eq] at h
    exact h.symm.coprime_mul_left_right.symm
  -- Prove u is composite!
  have hu_not_prime : ¬ u.Prime := by
    intro hu_prime
    have hu_dvd_j3 : u ∣ a (j - 3) := by
      have hd : Nat.gcd u (a (j - 3)) ∣ u := Nat.gcd_dvd_left _ _
      rcases hu_prime.eq_one_or_self_of_dvd _ hd with h1 | hself
      · omega
      · rw [← hself]; exact Nat.gcd_dvd_right _ _
    classical
    have hex : ∃ i, 1 ≤ i ∧ u ∣ a i := ⟨j - 3, by omega, hu_dvd_j3⟩
    set iu := Nat.find hex
    have hiu_spec : 1 ≤ iu ∧ u ∣ a iu := Nat.find_spec hex
    have hiu_le : iu ≤ j - 3 := Nat.find_min' hex ⟨by omega, hu_dvd_j3⟩
    have hiu_fresh : ∀ t, 1 ≤ t → t < iu → ¬ u ∣ a t := by
      intro t ht1 hti hdt
      exact Nat.find_min hex hti ⟨ht1, hdt⟩
    have hu3 : 3 ≤ u := by
      rcases hu_odd with ⟨k, hk⟩
      have := hu_prime.two_le
      omega
    by_cases hiu59 : iu ≤ 59
    · have hu53 := prefix59_prime_dvd_le_53 hiu_spec.1 hiu59 hu_prime hiu_spec.2
      obtain ⟨i, hi1, hi58, hai⟩ := prefix59_all_two_mul_primes_le_53 hu_prime hu3 hu53
      have := a_injective hi1 (by omega) (hai.trans hu_eq.symm)
      omega
    · have h2u_eq := (hnorm iu u (by omega) (by omega) hu_prime hiu_spec.2 hiu_fresh).1
      have := a_injective (by omega) (by omega) (h2u_eq.trans hu_eq.symm)
      omega
  -- Every prime factor q ∣ u has both 2*q (at ≤ j - 3) and q (at ≤ j - 1) already used
  have hu_factors : ∀ q : ℕ, q.Prime → q ∣ u →
      (∃ i : ℕ, 1 ≤ i ∧ i ≤ j - 3 ∧ a i = 2 * q) ∧
      (∃ i : ℕ, 1 ≤ i ∧ i ≤ j - 1 ∧ a i = q) := by
    intro q hq hqu
    have hq_odd : 3 ≤ q := by
      have hq2 := hq.two_le
      have hne2 : q ≠ 2 := by
        rintro rfl
        rcases hu_odd with ⟨k, hk⟩
        obtain ⟨w, hw⟩ := hqu
        omega
      omega
    -- q cannot be fresh at j (else a j = 2 * q so u = q prime!)
    have hq_earlier : ∃ i, 1 ≤ i ∧ i < j ∧ q ∣ a i := by
      by_contra hno
      push Not at hno
      have hsemi := first_app_semiprime (j := j) (p := q) (by omega) hq
        (by rw [hu_eq]; exact dvd_mul_of_dvd_right hqu 2) hno
      have hmin2 : (a (j - 2)).minFac = 2 := by
        rw [haj2]
        apply le_antisymm
        · exact Nat.minFac_le_of_dvd (by omega) (dvd_mul_right 2 p)
        · exact (Nat.minFac_prime (by omega)).two_le
      rw [hmin2, hu_eq] at hsemi
      have huq : u = q := by omega
      exact hu_not_prime (huq ▸ hq)
    classical
    have hex : ∃ i, 1 ≤ i ∧ q ∣ a i := by
      obtain ⟨i, hi1, _, hqi⟩ := hq_earlier; exact ⟨i, hi1, hqi⟩
    set iq := Nat.find hex
    have hiq_spec : 1 ≤ iq ∧ q ∣ a iq := Nat.find_spec hex
    have hiq_lt : iq < j := by
      obtain ⟨i, hi1, hij, hqi⟩ := hq_earlier
      exact lt_of_le_of_lt (Nat.find_min' hex ⟨hi1, hqi⟩) hij
    have hiq_fresh : ∀ t, 1 ≤ t → t < iq → ¬ q ∣ a t := by
      intro t ht1 hti hdt
      exact Nat.find_min hex hti ⟨ht1, hdt⟩
    have hiq_ne_j1 : iq ≠ j - 1 := by
      intro heq
      rw [heq] at hiq_spec
      have hd : q ∣ Nat.gcd u (a (j - 1)) := Nat.dvd_gcd hqu hiq_spec.2
      rw [hcop_u_j1.gcd_eq_one] at hd
      exact hq.not_dvd_one hd
    have hiq_ne_j2 : iq ≠ j - 2 := by
      intro heq
      rw [heq, haj2] at hiq_spec
      rcases hq.dvd_mul.mp hiq_spec.2 with h2 | hp'
      · have := Nat.le_of_dvd (by omega) h2; omega
      · have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hp'
        have hqle : q ≤ u := Nat.le_of_dvd hu_pos hqu
        omega
    have hiq_le : iq ≤ j - 3 := by omega
    by_cases hiq59 : iq ≤ 59
    · have hq53 := prefix59_prime_dvd_le_53 hiq_spec.1 hiq59 hq hiq_spec.2
      obtain ⟨i1, hi1a, hi1b, ha1⟩ := prefix59_all_two_mul_primes_le_53 hq hq_odd hq53
      obtain ⟨i2, hi2a, hi2b, ha2⟩ := prefix59_all_primes_le_53 hq hq53
      exact ⟨⟨i1, hi1a, by omega, ha1⟩, ⟨i2, hi2a, by omega, ha2⟩⟩
    · obtain ⟨h2q, hrel⟩ := hnorm iq q (by omega) (by omega) hq hiq_spec.2 hiq_fresh
      exact ⟨⟨iq, by omega, hiq_le, h2q⟩, ⟨iq + 2, by omega, by omega, hrel (by omega)⟩⟩
  exact ⟨n, j, p, u, hn, hp1, hp2, hj62, hjn, hp, hp59, haj2, hpfresh, hnorm,
    hu_odd, hu_sq, hu_gt1, hu_not_prime, h2u_lt_p, hu_eq, hgcd_u_j3, hcop_u_j1,
    hu_factors, hblocked⟩

private lemma badAt_odd_witness {n j : ℕ}
    (hn : 60 ≤ n) (hp1 : (a n).Prime) (hp2 : (a (n + 1)).Prime)
    (hj60 : 60 ≤ j) (hjn : j ≤ n - 1) (hmin : ∀ i : ℕ, i < j → ¬ BadAt i)
    {p : ℕ} (hp : p.Prime) (hp_dvd : p ∣ a j)
    (hpfresh : ∀ i : ℕ, 1 ≤ i → i < j → ¬ p ∣ a i) (hajne : a j ≠ 2 * p) :
    ∃ n' j' p' r : ℕ,
      60 ≤ n' ∧ (a n').Prime ∧ (a (n' + 1)).Prime ∧
      60 ≤ j' ∧ j' ≤ n' - 1 ∧
      p'.Prime ∧ 59 ≤ p' ∧
      a j' = r * p' ∧
      (∀ i : ℕ, 1 ≤ i → i < j' → ¬ p' ∣ a i) ∧
      (∀ q : ℕ, q.Prime → q < p' → ∃ i : ℕ, 1 ≤ i ∧ i < j' ∧ q ∣ a i) ∧
      (∀ i q : ℕ, 1 ≤ i → i < j' → q.Prime → q ∣ a i → q < p') ∧
      (∀ i q : ℕ, 60 ≤ i → i < j' → q.Prime → q ∣ a i →
        (∀ t : ℕ, 1 ≤ t → t < i → ¬ q ∣ a t) →
        a i = 2 * q ∧ (i + 2 < j' → a (i + 2) = q)) ∧
      r = (a (j' - 2)).minFac ∧
      r.Prime ∧ Odd r ∧ 3 ≤ r ∧
      Odd (a (j' - 2)) ∧ ¬ (a (j' - 2)).Prime ∧
      a (j' - 1) < p' ^ 2 ∧
      (∀ u : ℕ, 0 < u → u < p' → Squarefree u →
        Nat.Coprime u (r * a (j' - 1)) →
        ∃ i : ℕ, 1 ≤ i ∧ i < j' ∧ a i = r * u) := by
  have hnorm := normal_before_of_least hmin
  have hp59 : 59 ≤ p := by
    apply prime_ge_59_of_gt_53 hp
    by_contra hle
    obtain ⟨i, hi1, hi57, hai⟩ := prefix59_all_primes_le_53 hp (by omega)
    exact hpfresh i hi1 (by omega) (by rw [hai])
  set r := (a (j - 2)).minFac
  have hsemi : a j = r * p := first_app_semiprime (by omega) hp hp_dvd hpfresh
  have hr_prime : r.Prime := Nat.minFac_prime (by have := a_gt_one (n := j - 2) (by omega); omega)
  have hr_ne2 : r ≠ 2 := by
    rintro hr2
    rw [hr2] at hsemi
    exact hajne hsemi
  have hr3 : 3 ≤ r := by have := hr_prime.two_le; omega
  have hr_odd : Odd r := hr_prime.odd_of_ne_two hr_ne2
  have haj2_odd : Odd (a (j - 2)) := by
    rw [Nat.odd_iff]
    by_contra hne
    have h2 : 2 ∣ a (j - 2) := Nat.dvd_of_mod_eq_zero (by omega)
    have hrle : r ≤ 2 := Nat.minFac_le_of_dvd (by omega) h2
    omega
  have horder := first_app_strict_order (by omega) hp hp_dvd hpfresh
  have hlt_p := prime_factors_lt_of_fresh hp hpfresh
  have hprev_lt : a (j - 1) < p ^ 2 := prev_lt_sq_of_fresh (by omega) hp hpfresh
  have hmults := all_mults_used_of_fresh (by omega) hp hp_dvd hpfresh
  -- Exclude prime anchor a (j - 2) via Bertrand prime-anchor theorem!
  have haj2_not_prime : ¬ (a (j - 2)).Prime := by
    intro hq_prime
    set q := a (j - 2) with hq_def
    have hr_eq_q : r = q := by
      show q.minFac = q
      exact hq_prime.minFac_eq
    have hq_lt_p : q < p := hlt_p (j - 2) q (by omega) (by omega) hq_prime (dvd_refl q)
    have hq59 : 59 ≤ q := by
      apply prime_ge_59_of_gt_53 hq_prime
      by_contra hle
      obtain ⟨i, hi1, hi57, hai⟩ := prefix59_all_primes_le_53 hq_prime (by omega)
      have := a_injective hi1 (by omega) (hai.trans hq_def)
      omega
    classical
    have hex : ∃ i, 1 ≤ i ∧ q ∣ a i := ⟨j - 2, by omega, dvd_refl q⟩
    set iq := Nat.find hex
    have hiq_spec : 1 ≤ iq ∧ q ∣ a iq := Nat.find_spec hex
    have hiq_le : iq ≤ j - 2 := Nat.find_min' hex ⟨by omega, dvd_refl q⟩
    have hiq_fresh : ∀ t, 1 ≤ t → t < iq → ¬ q ∣ a t := by
      intro t ht1 hti hdt
      exact Nat.find_min hex hti ⟨ht1, hdt⟩
    have hiq60 : 60 ≤ iq := by
      by_contra hlt
      have := prefix59_prime_dvd_le_53 hiq_spec.1 (by omega) hq_prime hiq_spec.2
      omega
    have hiq_ne_j2 : iq ≠ j - 2 := by
      rintro heq
      have h2q := (hnorm iq q hiq60 (by omega) hq_prime hiq_spec.2 hiq_fresh).1
      rw [heq] at h2q
      have hqpos := hq_prime.pos
      omega
    have hiq_ne_j3 : iq ≠ j - 3 := by
      rintro heq
      have hcop := a_coprime_prev (n := j - 2) (by omega)
      rw [show j - 2 - 1 = j - 3 by omega, ← heq] at hcop
      have hd : q ∣ Nat.gcd (a (j - 2)) (a iq) := Nat.dvd_gcd (dvd_refl q) hiq_spec.2
      rw [hcop.gcd_eq_one] at hd
      exact hq_prime.not_dvd_one hd
    have hiq_le4 : iq ≤ j - 4 := by omega
    obtain ⟨h2q, hrel⟩ := hnorm iq q hiq60 (by omega) hq_prime hiq_spec.2 hiq_fresh
    have hrel_q : a (iq + 2) = q := hrel (by omega)
    have hiq_eq : iq = j - 4 := by
      have := a_injective (by omega) (by omega) (hrel_q.trans hq_def)
      omega
    have hdiv : ∀ z : ℕ, 3 ≤ z → z < p → z.Prime → z ≠ q → z ∣ a (j - 1) := by
      intro z hz3 hzp hz_prime hzq
      by_contra hz_ndvd
      have hcop_z : Nat.Coprime z (r * a (j - 1)) := by
        rw [hr_eq_q]
        exact ((Nat.coprime_primes hz_prime hq_prime).mpr hzq).mul_right
          (hz_prime.coprime_iff_not_dvd.mpr hz_ndvd)
      obtain ⟨i, hi1, hij, hai⟩ := hmults z (by omega) hzp hz_prime.squarefree hcop_z
      rw [hq_prime.minFac_eq] at hai
      have hq_dvd_ai : q ∣ a i := by rw [hai]; exact dvd_mul_right q z
      have hi_ge : iq ≤ i := Nat.find_min' hex ⟨hi1, hq_dvd_ai⟩
      have hcases : i = j - 4 ∨ i = j - 3 ∨ i = j - 2 ∨ i = j - 1 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · rw [← hiq_eq, h2q] at hai
        have hqpos := hq_prime.pos
        have : 2 = z := Nat.eq_of_mul_eq_mul_left hqpos (by linarith)
        omega
      · have hcop := a_coprime_prev (n := j - 3) (by omega)
        rw [show j - 3 - 1 = j - 4 by omega, ← hiq_eq, h2q] at hcop
        have hd : q ∣ Nat.gcd (a (j - 3)) (2 * q) := Nat.dvd_gcd hq_dvd_ai (dvd_mul_left q 2)
        rw [hcop.gcd_eq_one] at hd
        exact hq_prime.not_dvd_one hd
      · change q = q * z at hai
        have hqpos := hq_prime.pos
        have : 1 = z := Nat.eq_of_mul_eq_mul_left hqpos (by linarith)
        omega
      · have hcop := a_coprime_prev (n := j - 1) (by omega)
        rw [show j - 1 - 1 = j - 2 by omega] at hcop
        have hd : q ∣ Nat.gcd (a (j - 1)) (a (j - 2)) := Nat.dvd_gcd hq_dvd_ai (dvd_refl q)
        rw [hcop.gcd_eq_one] at hd
        exact hq_prime.not_dvd_one hd
    exact no_prime_anchor_div (by omega : 53 ≤ p) hq_lt_p (a_pos (by omega)) hprev_lt hdiv
  exact ⟨n, j, p, r, hn, hp1, hp2, hj60, hjn, hp, hp59, hsemi, hpfresh, horder, hlt_p,
    hnorm, rfl, hr_prime, hr_odd, hr3, haj2_odd, haj2_not_prime, hprev_lt, hmults⟩

/-- Hypothesis 1 (No delayed `2p`-release past a composite even lag):
There is no consecutive prime pair `a n, a (n + 1)` with `n ≥ 60` whose earliest deviation
`j ∈ [62, n - 1]` from the canonical `2q → q` prime cycle occurs when a fresh prime `p ≥ 59`
introduced at `a (j - 2) = 2 * p` fails to appear at `a j`, forcing `a j = 2 * u < p` with `u`
odd composite squarefree, every prime factor `q ∣ u` already having both `2 * q` (by `j - 3`)
and `q` (by `j - 1`) used, `1 < gcd u (a (j - 3))`, `Coprime u (a (j - 1))`, and `u` blocked
at every earlier even-anchor jump `k < j` past `2 * u`. -/
def H1 : Prop :=
  ¬ ∃ n j p u : ℕ,
    60 ≤ n ∧ (OMA.S_oeis_a252865.a n).Prime ∧ (OMA.S_oeis_a252865.a (n + 1)).Prime ∧
    62 ≤ j ∧ j ≤ n - 1 ∧
    p.Prime ∧ 59 ≤ p ∧
    OMA.S_oeis_a252865.a (j - 2) = 2 * p ∧
    (∀ i : ℕ, 1 ≤ i → i < j - 2 → ¬ p ∣ OMA.S_oeis_a252865.a i) ∧
    (∀ i q : ℕ, 60 ≤ i → i < j → q.Prime → q ∣ OMA.S_oeis_a252865.a i →
      (∀ t : ℕ, 1 ≤ t → t < i → ¬ q ∣ OMA.S_oeis_a252865.a t) →
      OMA.S_oeis_a252865.a i = 2 * q ∧ (i + 2 < j → OMA.S_oeis_a252865.a (i + 2) = q)) ∧
    Odd u ∧ Squarefree u ∧ 1 < u ∧ ¬ u.Prime ∧ 2 * u < p ∧
    OMA.S_oeis_a252865.a j = 2 * u ∧
    1 < Nat.gcd u (OMA.S_oeis_a252865.a (j - 3)) ∧
    Nat.Coprime u (OMA.S_oeis_a252865.a (j - 1)) ∧
    (∀ q : ℕ, q.Prime → q ∣ u →
      (∃ i : ℕ, 1 ≤ i ∧ i ≤ j - 3 ∧ OMA.S_oeis_a252865.a i = 2 * q) ∧
      (∃ i : ℕ, 1 ≤ i ∧ i ≤ j - 1 ∧ OMA.S_oeis_a252865.a i = q)) ∧
    (∀ k : ℕ, 4 ≤ k → k < j → 2 ∣ OMA.S_oeis_a252865.a (k - 2) →
      2 * u < OMA.S_oeis_a252865.a k → 1 < Nat.gcd u (OMA.S_oeis_a252865.a (k - 1)))

/-- Hypothesis 2 (No odd-composite-anchor fresh-prime entry):
There is no consecutive prime pair `a n, a (n + 1)` with `n ≥ 60` whose earliest deviation
`j ∈ [60, n - 1]` from the canonical `2q → q` prime cycle is a fresh prime `p ≥ 59` entering as
`a j = r * p` with an odd composite anchor `a (j - 2)`, `r = (a (j - 2)).minFac ≥ 3`,
`a (j - 1) < p ^ 2`, every prime `< p` already dividing some earlier term, every earlier prime
factor strictly `< p`, and every `r * u` (`0 < u < p` squarefree, coprime to `r * a (j - 1)`)
already used before `j`. -/
def H2 : Prop :=
  ¬ ∃ n j p r : ℕ,
    60 ≤ n ∧ (OMA.S_oeis_a252865.a n).Prime ∧ (OMA.S_oeis_a252865.a (n + 1)).Prime ∧
    60 ≤ j ∧ j ≤ n - 1 ∧
    p.Prime ∧ 59 ≤ p ∧
    OMA.S_oeis_a252865.a j = r * p ∧
    (∀ i : ℕ, 1 ≤ i → i < j → ¬ p ∣ OMA.S_oeis_a252865.a i) ∧
    (∀ q : ℕ, q.Prime → q < p → ∃ i : ℕ, 1 ≤ i ∧ i < j ∧ q ∣ OMA.S_oeis_a252865.a i) ∧
    (∀ i q : ℕ, 1 ≤ i → i < j → q.Prime → q ∣ OMA.S_oeis_a252865.a i → q < p) ∧
    (∀ i q : ℕ, 60 ≤ i → i < j → q.Prime → q ∣ OMA.S_oeis_a252865.a i →
      (∀ t : ℕ, 1 ≤ t → t < i → ¬ q ∣ OMA.S_oeis_a252865.a t) →
      OMA.S_oeis_a252865.a i = 2 * q ∧ (i + 2 < j → OMA.S_oeis_a252865.a (i + 2) = q)) ∧
    r = (OMA.S_oeis_a252865.a (j - 2)).minFac ∧
    r.Prime ∧ Odd r ∧ 3 ≤ r ∧
    Odd (OMA.S_oeis_a252865.a (j - 2)) ∧ ¬ (OMA.S_oeis_a252865.a (j - 2)).Prime ∧
    OMA.S_oeis_a252865.a (j - 1) < p ^ 2 ∧
    (∀ u : ℕ, 0 < u → u < p → Squarefree u →
      Nat.Coprime u (r * OMA.S_oeis_a252865.a (j - 1)) →
      ∃ i : ℕ, 1 ≤ i ∧ i < j ∧ OMA.S_oeis_a252865.a i = r * u)

/-- Main reduction theorem: `H1` and `H2` imply `OMA.S_oeis_a252865.main`. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a252865.main := by
  intro hH1 hH2 n hn1 hp1 hp2
  by_cases hn59 : n ≤ 59
  · exact prefix59_consec_primes hn1 hn59 hp1 hp2
  · exfalso
    have hn60 : 60 ≤ n := by omega
    classical
    have hex : ∃ j, BadAt j := by
      obtain ⟨j, _, hj⟩ := exists_badAt_of_consec hn60 hp1 hp2
      exact ⟨j, hj⟩
    set j := Nat.find hex
    have hj_bad : BadAt j := Nat.find_spec hex
    have hmin : ∀ i, i < j → ¬ BadAt i := fun i hi => Nat.find_min hex hi
    have hjn : j ≤ n - 1 := by
      obtain ⟨j', hj'n, hj'b⟩ := exists_badAt_of_consec hn60 hp1 hp2
      exact (Nat.find_min' hex hj'b).trans hj'n
    rcases hj_bad.2 with ⟨p, hp, hpdvd, hpfresh, hajne⟩ | ⟨hj62, p, hp, haj2, hpfresh, hajne⟩
    · exact hH2 (badAt_odd_witness hn60 hp1 hp2 hj_bad.1 hjn hmin hp hpdvd hpfresh hajne)
    · exact hH1 (badAt_delayed_witness hn60 hp1 hp2 hjn hmin hj62 hp haj2 hpfresh hajne)

/-- Exact logical equivalence between `H1 ∧ H2` and `OMA.S_oeis_a252865.main`. -/
theorem exact_equivalence : (H1 ∧ H2) ↔ type_of% @OMA.S_oeis_a252865.main := by
  constructor
  · rintro ⟨h1, h2⟩
    exact main h1 h2
  · intro hmain
    refine ⟨?_, ?_⟩
    · rintro ⟨n, _, _, _, hn60, hp1, hp2, _⟩
      have hmem := hmain n (by omega) hp1 hp2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      omega
    · rintro ⟨n, _, _, _, hn60, hp1, hp2, _⟩
      have hmem := hmain n (by omega) hp1 hp2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      omega

end OMA.R_oeis_a252865_R1
