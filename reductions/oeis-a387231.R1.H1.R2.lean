import OMAReductions.R_oeis_a387231_R1

-- Reduction oeis-a387231.R1.H1.R2 of step oeis-a387231.R1.H1
-- Credit: @Cameron-Lyons

/-!
# A387231, a quantitative obstruction to omitting a value

Unconditional result. Every m coprime to 6 with 6m ≤ 7φ(m) occurs.
In particular all prime powers with prime at least seven occur.

For a missing m, sufficiently late arrivals are rises exactly at the
values coprime to m. This observation occurs in @gabrielmontufar's R1 and
in @HoganV's notes. See also @brennanmceachran on prime supports.

The new ingredient is a local obstruction in the ORDER OF VISITS to
6u-4, 6u-3, 6u-2, 6u-1, 6u. If 6u arrives on a rise, one of these
values has a smaller successor. Thus each sufficiently large u coprime
to m needs a separate non-coprime residue below 6u. We obtain extra
disjoint blocks at positive powers of m, giving strictness at 6/7.

The remaining tasks are two fixed divisibility tests and a restriction on
the predecessors of prime powers. The last test only uses powers already
known to occur. None of this addresses the separate fixed-point question.
-/

namespace OMA.R_oeis_a387231_R1_H1_R2

open OMA.S_oeis_a387231

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bcd7669c698799b3fae55970032d646c411dced8/reductions/oeis-a387231.R1.lean#L16-L388 (via LTS Wiki)
-- The sequence API through every_even is due to @gabrielmontufar.
private theorem terms_succ (k : ℕ) : terms (k + 1) = next (terms k) :: terms k := rfl

private theorem length_terms (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms_succ, ih]

private theorem getD_one_cons (x : ℕ) (l : List ℕ) :
    (x :: l).getD 1 0 = l.headD 0 := by
  cases l <;> rfl

private theorem first_in_reverse (k : ℕ) : (terms k).reverse.getD 0 0 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [terms_succ, List.reverse_cons, List.getD_append _ _ _ _ (by simp [length_terms])]
      exact ih

private theorem head_in_reverse {k i : ℕ} (hi : i ≤ k) :
    (terms k).reverse.getD (i + 1) 0 = (terms i).headD 0 := by
  induction k with
  | zero =>
      have he : i = 0 := by omega
      subst i
      rfl
  | succ k ih =>
      rw [terms_succ, List.reverse_cons]
      by_cases h : i ≤ k
      · rw [List.getD_append _ _ _ _ (by simp only [List.length_reverse, length_terms]; omega)]
        exact ih h
      · have he : i = k + 1 := by omega
        subst i
        rw [List.getD_append_right _ _ _ _ (by simp [length_terms]), List.length_reverse,
          length_terms, show k + 1 + 1 = k + 2 by omega, Nat.sub_self] <;> rfl

private theorem a_one : a 1 = 1 := by
  change (terms 1).reverse.getD 0 0 = 1
  exact first_in_reverse 1

private theorem a_head (k : ℕ) : a (k + 2) = (terms k).headD 0 := by
  unfold a
  rw [if_neg (by omega : k + 2 ≠ 0), show k + 2 - 1 = k + 1 by omega]
  exact head_in_reverse (by omega)

private theorem a_next (k : ℕ) : a (k + 3) = next (terms k) := by
  rw [show k + 3 = (k + 1) + 2 by omega, a_head (k + 1), terms_succ k] <;> rfl

private theorem second_at (k : ℕ) : (terms k).getD 1 0 = a (k + 1) := by
  cases k with
  | zero => exact a_one.symm
  | succ k =>
      rw [terms_succ, getD_one_cons]
      exact (a_head k).symm

private theorem head_mem (k : ℕ) : (terms k).headD 0 ∈ terms k := by
  cases k with
  | zero => simp [terms]
  | succ k =>
      change next (terms k) ∈ next (terms k) :: terms k
      simp

private theorem mem_terms (k m : ℕ) :
    m ∈ terms k ↔ ∃ i : ℕ, 1 ≤ i ∧ i ≤ k + 2 ∧ a i = m := by
  induction k with
  | zero =>
      change m ∈ [2, 1] ↔ ∃ i : ℕ, 1 ≤ i ∧ i ≤ 2 ∧ a i = m
      constructor
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro (rfl | rfl)
        · exact ⟨2, by decide, by decide, a_head 0⟩
        · exact ⟨1, by decide, by decide, a_one⟩
      · rintro ⟨i, hi, hi', rfl⟩
        obtain rfl | rfl : i = 1 ∨ i = 2 := by omega
        · simp [a_one]
        · rw [a_head 0]
          decide
  | succ k ih =>
      rw [terms_succ, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨i, hi, hik, he⟩)
        · exact ⟨k + 3, by omega, by omega, a_next k⟩
        · exact ⟨i, hi, by omega, he⟩
      · rintro ⟨i, hi, hik, he⟩
        by_cases h : i ≤ k + 2
        · exact Or.inr ⟨i, hi, h, he⟩
        · have h' : i = k + 3 := by omega
          rw [h', a_next] at he
          exact Or.inl he.symm

private theorem sharing_dvd {d x y : ℕ} (hd : 1 < d) (hx : d ∣ x) (hy : d ∣ y)
    (hypos : 0 < y) : 1 < Nat.gcd x y :=
  hd.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hypos) (Nat.dvd_gcd hx hy))

private theorem next_spec (l : List ℕ) (hx : 1 < l.headD 0)
    (hdiff : l.headD 0 ≠ l.getD 1 0) :
    0 < next l ∧ next l ∉ l ∧
      ((l.getD 1 0 < l.headD 0 ∧ 1 < Nat.gcd (next l) (l.headD 0)) ∨
        (l.headD 0 < l.getD 1 0 ∧ Nat.gcd (next l) (l.headD 0) = 1)) := by
  obtain ⟨B, hB⟩ := (Set.Finite.bddAbove (s := {m : ℕ | m ∈ l}) (by simp))
  let candidates : Set ℕ := {m | 0 < m ∧ m ∉ l ∧
    ((l.getD 1 0 < l.headD 0 ∧ 1 < Nat.gcd m (l.headD 0)) ∨
      (l.headD 0 < l.getD 1 0 ∧ Nat.gcd m (l.headD 0) = 1))}
  change sInf candidates ∈ candidates
  apply Nat.sInf_mem
  rcases lt_or_gt_of_ne hdiff with h | h
  · obtain ⟨q, hqB, hq⟩ := Nat.exists_infinite_primes (max B (l.headD 0) + 1)
    refine ⟨q, hq.pos, ?_, Or.inr ⟨h, ?_⟩⟩
    · intro hmem
      have hl := hB hmem
      change q ≤ B at hl
      have := le_max_left B (l.headD 0)
      omega
    · apply hq.coprime_iff_not_dvd.mpr
      apply Nat.not_dvd_of_pos_of_lt (by omega)
      have := le_max_right B (l.headD 0)
      omega
  · let v := l.headD 0 * (B + 1)
    have hle : B + 1 ≤ v := Nat.le_mul_of_pos_left _ (by omega)
    refine ⟨v, by omega, ?_, Or.inl ⟨h, sharing_dvd hx (dvd_mul_right _ _) dvd_rfl (by omega)⟩⟩
    intro hm
    have hh := hB hm
    change v ≤ B at hh
    omega

private theorem history (k : ℕ) : 1 ∈ terms k ∧ 1 < (terms k).headD 0 ∧
    (terms k).headD 0 ≠ (terms k).getD 1 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
      have hs := next_spec (terms k) ih.2.1 ih.2.2
      rw [terms_succ]
      refine ⟨List.mem_cons_of_mem _ ih.1, ?_, ?_⟩
      · change 1 < next (terms k)
        have hnot : next (terms k) ≠ 1 := fun he => hs.2.1 (he.symm ▸ ih.1)
        omega
      · rw [getD_one_cons]
        change next (terms k) ≠ (terms k).headD 0
        intro he
        apply hs.2.1
        rw [he]
        exact head_mem k

/-- At each index after the two seeds, the term is the least unused positive admissible value. -/
private theorem step {n : ℕ} (hn : 3 ≤ n) :
    (∀ i, 1 ≤ i → i < n → a i ≠ a n) ∧
    ((a (n - 2) < a (n - 1) ∧ 1 < Nat.gcd (a n) (a (n - 1))) ∨
      (a (n - 1) < a (n - 2) ∧ Nat.gcd (a n) (a (n - 1)) = 1)) ∧
    (∀ m, 0 < m → (∀ i, 1 ≤ i → i < n → a i ≠ m) →
      ((a (n - 2) < a (n - 1) ∧ 1 < Nat.gcd m (a (n - 1))) ∨
        (a (n - 1) < a (n - 2) ∧ Nat.gcd m (a (n - 1)) = 1)) → a n ≤ m) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  rw [show k + 3 - 2 = k + 1 by omega, show k + 3 - 1 = k + 2 by omega,
    a_next k, a_head k, ← second_at k]
  have hs := next_spec (terms k) (history k).2.1 (history k).2.2
  refine ⟨?_, hs.2.2, ?_⟩
  · intro i hi hlt h
    exact hs.2.1 ((mem_terms k _).mpr ⟨i, hi, by omega, h⟩)
  · intro m hm fresh eligible
    unfold next
    apply Nat.sInf_le
    refine ⟨hm, ?_, eligible⟩
    intro h
    obtain ⟨i, hi, hlt, he⟩ := (mem_terms k _).mp h
    exact fresh i hi (by omega) he

private theorem a_large {n : ℕ} (hn : 2 ≤ n) : 1 < a n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [a_head]
  exact (history k).2.1

private theorem a_pos {n : ℕ} (hn : 1 ≤ n) : 0 < a n := by
  by_cases h : n = 1
  · rw [h, a_one]
    decide
  · exact lt_trans zero_lt_one (a_large (by omega : 2 ≤ n))

private theorem a_injective : Function.Injective a := by
  have hlt : ∀ i j, i < j → a i ≠ a j := by
    intro i j hij he
    by_cases hi : i = 0
    · have hp := a_pos (show 1 ≤ j by omega)
      rw [hi] at he
      change 0 = a j at he
      omega
    by_cases hj : 3 ≤ j
    · exact (step hj).1 i (by omega) hij he
    · have h1 : i = 1 := by omega
      have ha := a_large (by omega : 2 ≤ j)
      rw [h1, a_one] at he
      omega
  intro i j he
  rcases lt_trichotomy i j with h | h | h
  · exact (hlt i j h he).elim
  · exact h
  · exact (hlt j i h he.symm).elim

private theorem eventually_large (m : ℕ) : ∃ N : ℕ, ∀ n > N, m < a n := by
  obtain ⟨N, hN⟩ := ((Set.finite_Iic m).preimage a_injective.injOn).bddAbove
  refine ⟨N, ?_⟩
  intro n hn
  by_contra! h
  exact (not_le_of_gt hn) (hN (show n ∈ a ⁻¹' Set.Iic m from h))

private theorem common_prime {x y : ℕ} (h : 1 < Nat.gcd x y) :
    ∃ p : ℕ, p.Prime ∧ p ∣ x ∧ p ∣ y := by
  let p := (Nat.gcd x y).minFac
  have hp := Nat.minFac_dvd (Nat.gcd x y)
  exact ⟨p, Nat.minFac_prime (by omega), hp.trans (Nat.gcd_dvd_left _ _),
    hp.trans (Nat.gcd_dvd_right _ _)⟩

private theorem prime_of_share {q y : ℕ} (hq : q.Prime) (h : 1 < Nat.gcd y q) : q ∣ y := by
  rcases (Nat.dvd_prime hq).mp (Nat.gcd_dvd_right y q) with he | he
  · omega
  · simpa only [he] using Nat.gcd_dvd_left y q

private theorem factors_unbounded (B : ℕ) : ∃ n q : ℕ, 1 ≤ n ∧ q.Prime ∧ B < q ∧ q ∣ a n := by
  by_contra habs
  obtain ⟨Q, hQB, hQ⟩ := Nat.exists_infinite_primes (B + 1)
  have hnone {n : ℕ} (hn : 1 ≤ n) : ¬Q ∣ a n := fun h => habs ⟨n, Q, hn, hQ, by omega, h⟩
  obtain ⟨N, hN⟩ := eventually_large ((B + 1) * Q)
  let n := N + 3
  have hn : 3 ≤ n := by dsimp [n]; omega
  have hbig := hN n (by dsimp [n]; omega)
  obtain ⟨_, hcase, hmin⟩ := step hn
  rcases hcase with ⟨hcmp, _⟩ | ⟨hcmp, _⟩
  · let r := (a (n - 1)).minFac
    have hx := a_large (show 2 ≤ n - 1 by omega)
    have hr : r.Prime := Nat.minFac_prime (by omega)
    have hrd : r ∣ a (n - 1) := Nat.minFac_dvd _
    have hrB : r ≤ B := by
      by_contra! h
      exact habs ⟨n - 1, r, by omega, hr, h, hrd⟩
    have hle := hmin (r * Q) (Nat.mul_pos hr.pos hQ.pos) (by
      intro i hi _ he
      exact hnone hi (he.symm ▸ dvd_mul_left Q r))
      (Or.inl ⟨hcmp, sharing_dvd hr.one_lt (dvd_mul_right _ _) hrd (by omega)⟩)
    exact (not_le_of_gt hbig) (hle.trans (Nat.mul_le_mul_right Q (by omega)))
  · have hf : Nat.Coprime Q (a (n - 1)) := hQ.coprime_iff_not_dvd.mpr (hnone (by omega))
    have hle := hmin Q hQ.pos (by
      intro i hi _ he
      exact hnone hi (he.symm ▸ dvd_rfl)) (Or.inr ⟨hcmp, hf⟩)
    exact (not_le_of_gt hbig) (hle.trans (Nat.le_mul_of_pos_left _ (by omega)))

private theorem every_even (m : ℕ) (hm : 1 ≤ m) (heven : Even m) : ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  classical
  by_contra habs
  obtain ⟨N, hN⟩ := eventually_large m
  have missing {i : ℕ} (hi : 1 ≤ i) : a i ≠ m := fun he => habs ⟨i, hi, he⟩
  have rising_coprime {i : ℕ} (hi : N + 2 ≤ i) (hup : a (i - 1) < a i) :
      Nat.Coprime m (a i) := by
    by_contra! h
    have hs := a_large (show 2 ≤ i by omega)
    have hg := Nat.gcd_pos_of_pos_right m (show 0 < a i by omega)
    have hmin := (step (show 3 ≤ i + 1 by omega)).2.2 m hm (fun j hj _ => missing hj)
    rw [show i + 1 - 2 = i - 1 by omega, show i + 1 - 1 = i by omega] at hmin
    exact (not_le_of_gt (hN _ (by omega))) (hmin (Or.inl ⟨hup, by change Nat.gcd m (a i) ≠ 1 at h; omega⟩))
  have coprime_rising {i : ℕ} (hi : N + 2 ≤ i) (hc : Nat.Coprime m (a i)) :
      a (i - 1) < a i := by
    by_contra! h
    have hne : a i ≠ a (i - 1) := by
      intro he
      have := a_injective he
      omega
    have hmin := (step (show 3 ≤ i + 1 by omega)).2.2 m hm (fun j hj _ => missing hj)
    rw [show i + 1 - 2 = i - 1 by omega, show i + 1 - 1 = i by omega] at hmin
    exact (not_le_of_gt (hN _ (by omega))) (hmin (Or.inr ⟨by omega, hc⟩))
  let B := max m (∑ i ∈ Finset.range (N + 4), a i)
  obtain ⟨j, q, hj, hq, hqB, hjq⟩ := factors_unbounded B
  have hqm : m < q := (le_max_left _ _).trans_lt hqB
  have hqcop : Nat.Coprime q m := hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hm hqm)
  have hex : ∃ i, 1 ≤ i ∧ q ∣ a i := ⟨j, hj, hjq⟩
  let t := Nat.find hex
  obtain ⟨ht, htd⟩ : 1 ≤ t ∧ q ∣ a t := Nat.find_spec hex
  have hnot {i : ℕ} (hi : 1 ≤ i) (hit : i < t) : ¬q ∣ a i := fun h => Nat.find_min hex hit ⟨hi, h⟩
  have htlarge : N + 4 ≤ t := by
    by_contra! h
    have hle : a t ≤ ∑ i ∈ Finset.range (N + 4), a i :=
      Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr h)
    exact (not_le_of_gt hqB) ((Nat.le_of_dvd (a_pos ht) htd).trans (hle.trans (le_max_right _ _)))
  have ht3 : 3 ≤ t := by omega
  obtain ⟨fresh, hcase, hmin⟩ := step ht3
  obtain ⟨fresh', hcase', hmin'⟩ := step (show 3 ≤ t + 1 by omega)
  rw [show t + 1 - 2 = t - 1 by omega, show t + 1 - 1 = t by omega] at hcase' hmin'
  have qfresh (i : ℕ) (hi : 1 ≤ i) (hit : i < t) : a i ≠ q := fun he =>
    hnot hi hit (he.symm ▸ dvd_rfl)
  rcases hcase with ⟨hup, hshare⟩ | ⟨hdown, _⟩
  · obtain ⟨r, hr, hrt, hrprev⟩ := common_prime hshare
    have hrq : r ≠ q := fun he => hnot (show 1 ≤ t - 1 by omega) (by omega) (he ▸ hrprev)
    have hrcomp : Nat.Coprime r q := hr.coprime_iff_not_dvd.mpr (fun h =>
      hrq ((Nat.prime_dvd_prime_iff_eq hr hq).mp h))
    have hdiv := hrcomp.mul_dvd_of_dvd_of_dvd hrt htd
    have hminrq := hmin (r * q) (Nat.mul_pos hr.pos hq.pos) (by
      intro i hi hit he
      exact hnot hi hit (he.symm ▸ dvd_mul_left q r))
      (Or.inl ⟨hup, sharing_dvd hr.one_lt (dvd_mul_right _ _) hrprev (a_pos (by omega))⟩)
    have hprod : a t = r * q := le_antisymm hminrq (Nat.le_of_dvd (a_pos ht) hdiv)
    have hmold : Nat.Coprime m (a (t - 1)) := rising_coprime (by omega) (by
      rw [show t - 1 - 1 = t - 2 by omega]; exact hup)
    have hmr : Nat.Coprime m r := (Nat.Coprime.coprime_dvd_left hrprev hmold.symm).symm
    have hmt : Nat.Coprime m (a t) := by rw [hprod]; exact hmr.mul_right hqcop.symm
    have hnewup := coprime_rising (show N + 2 ≤ t by omega) hmt
    have hqsmall : q < a t := by
      rw [hprod]
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hr.one_lt hq.pos
    have hqfresh' (i : ℕ) (hi : 1 ≤ i) (hit : i < t + 1) : a i ≠ q := by
      by_cases hie : i = t
      · rw [hie]; omega
      · exact qfresh i hi (by omega)
    have hsmall := hmin' q hq.pos hqfresh' (Or.inl ⟨hnewup,
      sharing_dvd hq.one_lt dvd_rfl htd (a_pos ht)⟩)
    have hshares : 1 < Nat.gcd (a (t + 1)) (a t) := by
      rcases hcase' with h | h
      · exact h.2
      · omega
    obtain ⟨s, hs, hsnext, hst⟩ := common_prime hshares
    rw [hprod] at hst
    have hfinal : a (t + 1) = q := by
      rcases (hs.dvd_mul).mp hst with hsr | hsq
      · have h := (Nat.prime_dvd_prime_iff_eq hs hr).mp hsr
        have hrnext : r ∣ a (t + 1) := by simpa only [h] using hsnext
        have hle := hmin (a (t + 1)) (a_pos (by omega)) (fun i hi hit => fresh' i hi (by omega))
          (Or.inl ⟨hup, sharing_dvd hr.one_lt hrnext hrprev (a_pos (by omega))⟩)
        omega
      · have he := (Nat.prime_dvd_prime_iff_eq hs hq).mp hsq
        have hh : q ∣ a (t + 1) := by simpa only [he] using hsnext
        exact le_antisymm hsmall (Nat.le_of_dvd (a_pos (by omega)) hh)
    have hc : Nat.Coprime m (a (t + 1)) := by rw [hfinal]; exact hqcop.symm
    have h := coprime_rising (show N + 2 ≤ t + 1 by omega) hc
    rw [show t + 1 - 1 = t by omega, hfinal] at h
    omega
  · have hqprev : Nat.Coprime q (a (t - 1)) := hq.coprime_iff_not_dvd.mpr (hnot (by omega) (by omega))
    have hval : a t = q := le_antisymm (hmin q hq.pos qfresh (Or.inr ⟨hdown, hqprev⟩))
      (Nat.le_of_dvd (a_pos ht) htd)
    have hnewup := coprime_rising (show N + 2 ≤ t by omega) (show Nat.Coprime m (a t) by
      rw [hval]; exact hqcop.symm)
    have hfresh2 (i : ℕ) (hi : 1 ≤ i) (hit : i < t + 1) : a i ≠ 2 * q := by
      intro h
      by_cases h' : i = t
      · rw [h', hval] at h
        have := hq.pos
        omega
      · exact hnot hi (by omega) (h.symm ▸ dvd_mul_left q 2)
    have hshare2 : 1 < Nat.gcd (2 * q) (a t) := sharing_dvd hq.one_lt (dvd_mul_left _ _) htd (a_pos ht)
    have hq2 : 0 < 2 * q := Nat.mul_pos (by decide) hq.pos
    have hle := hmin' (2 * q) hq2 hfresh2 (Or.inl ⟨hnewup, hshare2⟩)
    have hsharenext : 1 < Nat.gcd (a (t + 1)) q := by
      rw [← hval]
      rcases hcase' with h | h
      · exact h.2
      · omega
    obtain ⟨k, hk⟩ := prime_of_share hq hsharenext
    have hk2 : 2 ≤ k := by
      have hp := a_pos (show 1 ≤ t + 1 by omega)
      have hne := fresh' t ht (by omega)
      by_contra! h
      obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      · simp [hk] at hp
      · apply hne
        rwa [hk, mul_one]
    have hge : 2 * q ≤ a (t + 1) := by
      rw [hk, Nat.mul_comm 2 q]
      exact Nat.mul_le_mul_left q hk2
    have hfinal := le_antisymm hle hge
    have hup' : a (t + 1 - 1) < a (t + 1) := by
      rw [show t + 1 - 1 = t by omega, hval, hfinal]
      have := hq.pos
      omega
    have hc := rising_coprime (show N + 2 ≤ t + 1 by omega) hup'
    change Nat.gcd m (a (t + 1)) = 1 at hc
    have htwo : 2 ∣ m := even_iff_two_dvd.mp heven
    have hcontr := sharing_dvd (by decide : 1 < 2) htwo (dvd_mul_right 2 q) hq2
    have hcg : Nat.gcd m (2 * q) = 1 := by simpa only [hfinal] using hc
    omega

private theorem arrive {i : ℕ} (hi : 2 ≤ i) :
    a (i-1) < a i ∨ a i < a (i-1) := by
  have h : a (i-1) ≠ a i := fun e => by have := a_injective e; omega
  omega

private theorem leave {i : ℕ} (hi : 2 ≤ i) :
    (a (i-1) < a i ∧ 1 < Nat.gcd (a (i+1)) (a i)) ∨
    (a i < a (i-1) ∧ Nat.gcd (a (i+1)) (a i) = 1) := by
  have h := (step (show 3 ≤ i+1 by omega)).2.1
  rwa [show i+1-2 = i-1 by omega, show i+1-1 = i by omega] at h

private theorem greedy {i v : ℕ} (hi : 2 ≤ i) (hv : 0 < v)
    (fresh : ∀ j, 1 ≤ j → j ≤ i → a j ≠ v)
    (ok : (a (i-1) < a i ∧ 1 < Nat.gcd v (a i)) ∨
      (a i < a (i-1) ∧ Nat.gcd v (a i) = 1)) : a (i+1) ≤ v := by
  have h := (step (show 3 ≤ i+1 by omega)).2.2 v hv (fun j hj hji => fresh j hj (by omega))
  rw [show i+1-2 = i-1 by omega, show i+1-1 = i by omega] at h
  exact h ok

private theorem later {i j : ℕ} (hi : 2 ≤ i) (hij : i < j)
    (ok : (a (i-1) < a i ∧ 1 < Nat.gcd (a j) (a i)) ∨
      (a i < a (i-1) ∧ Nat.gcd (a j) (a i) = 1)) : a (i+1) ≤ a j :=
  greedy hi (a_pos (by omega)) (fun k _ hk e => by have := a_injective e; omega) ok

/-- Every smaller eligible value has already appeared if the successor is larger. -/
private theorem earlier {i v : ℕ} (hi : 2 ≤ i) (hnext : a i < a (i+1))
    (hv : 1 < v) (hlt : v < a i)
    (ok : (a (i-1) < a i ∧ 1 < Nat.gcd v (a i)) ∨
      (a i < a (i-1) ∧ Nat.gcd v (a i) = 1)) :
    ∃ j : ℕ, 2 ≤ j ∧ j < i ∧ a j = v := by
  by_contra! h
  have hle := greedy hi (show 0 < v by omega) (by
    intro j hj hji he
    rcases lt_or_eq_of_le hji with hj'|rfl
    · rcases eq_or_lt_of_le hj with rfl|hjj
      · rw [a_one] at he; omega
      · exact h j hjj hj' he
    · omega) ok
  omega

private theorem neighbors (t : ℕ) : Nat.gcd (t+1) t = 1 := by
  rw [Nat.gcd_self_add_left, Nat.gcd_one_left]

private theorem odd_plus_two (k : ℕ) : Nat.gcd (6*k+3+2) (6*k+3) = 1 := by
  rw [Nat.gcd_self_add_left, Nat.gcd_rec]
  norm_num [show (6*k+3) % 2 = 1 by omega]

/-- When a rise leads to a second rise, the next available even
integer two units above the first one cannot be skipped. -/
private theorem two_jump {i j : ℕ} (hi : 2 ≤ i) (hij : i < j) (up : a (i-1) < a i)
    (hn : a i < a (i+1)) (he : 2 ∣ a i) (hj : a j = a i + 2) : i+1 = j := by
  have hle := later hi hij (Or.inl ⟨up, sharing_dvd (by decide : 1 < 2)
    (hj.symm ▸ dvd_add he (dvd_refl 2)) he (a_pos (by omega))⟩)
  have hs : 1 < Nat.gcd (a (i+1)) (a i) := (leave hi).resolve_right (by omega) |>.2
  have ne : a (i+1) ≠ a i+1 := by
    intro h
    rw [h, neighbors] at hs
    omega
  exact a_injective (by omega)

/-- At an odd multiple of three, the analogous jump has length three. -/
private theorem three_jump {i j k : ℕ} (hi : 2 ≤ i) (hij : i < j) (up : a (i-1) < a i)
    (hn : a i < a (i+1)) (hx : a i = 6*k+3) (hj : a j = 6*k+6) : i+1 = j := by
  have hle := later hi hij (Or.inl ⟨up, sharing_dvd (by decide : 1 < 3)
    (by omega) (by omega) (a_pos (by omega))⟩)
  have hs : 1 < Nat.gcd (a (i+1)) (a i) := (leave hi).resolve_right (by omega) |>.2
  have ne : a (i+1) ≠ a i+1 := by
    intro h
    rw [h, neighbors] at hs
    omega
  have ne' : a (i+1) ≠ 6*k+3+2 := by
    intro h
    rw [h, hx, odd_plus_two] at hs
    omega
  exact a_injective (by omega)

private theorem one_jump {i j : ℕ} (hi : 2 ≤ i) (hij : i < j) (down : a i < a (i-1))
    (hn : a i < a (i+1)) (hj : a j = a i+1) : i+1 = j := by
  have hle := later hi hij (Or.inr ⟨down, by rw [hj, neighbors]⟩)
  exact a_injective (by omega)

set_option maxHeartbeats 1600000 in
/-- The key local obstruction. If 6k+6 is entered on a rise, some value
from 6k+2 through 6k+6 must be followed by a smaller value. The argument is
about order of occurrence, with no requirement of a consecutive block of terms. -/
private theorem six_block {k j : ℕ} (hj : 2 ≤ j) (hy : a j = 6*k+6)
    (hup : a (j-1) < a j)
    (hn : ∀ i, 2 ≤ i → 6*k+2 ≤ a i → a i ≤ 6*k+6 → a i < a (i+1)) :
    False := by
  have hny := hn j hj (by omega) (by omega)
  obtain ⟨c, hc, hcj, hcv⟩ := earlier hj hny (v := 6*k+4) (by omega) (by omega)
    (Or.inl ⟨hup, sharing_dvd (by decide : 1 < 2) (by omega) (by omega) (by omega)⟩)
  obtain ⟨x, hx, hxj, hxv⟩ := earlier hj hny (v := 6*k+3) (by omega) (by omega)
    (Or.inl ⟨hup, sharing_dvd (by decide : 1 < 3) (by omega) (by omega) (by omega)⟩)
  have hnc := hn c hc (by omega) (by omega)
  have hnx := hn x hx (by omega) (by omega)
  -- The odd multiple of three has to precede 6k+4.
  have hxc : x < c := by
    rcases arrive hc with h|h
    · have := two_jump hc hcj h hnc (by omega) (by omega)
      have hne : x ≠ c := by rintro rfl; omega
      omega
    · have cop : Nat.gcd (a x) (a c) = 1 := by
        rw [show a c = a x+1 by omega, Nat.gcd_comm, neighbors]
      obtain ⟨t, _, ht, hv⟩ := earlier hc hnc (show 1 < a x by omega) (by omega)
        (Or.inr ⟨h, cop⟩)
      have := a_injective hv
      omega
  -- A rise into 6k+3 would go directly to 6k+6. Hence it was a fall.
  have xd : a x < a (x-1) := by
    rcases arrive hx with h|h
    · have := three_jump hx hxj h hnx hxv hy
      omega
    · exact h
  have hsucc := one_jump hx hxc xd hnx (by omega)
  have cu : a (c-1) < a c := by rw [show c-1 = x by omega]; omega
  obtain ⟨b, hb, hbc, hbv⟩ := earlier hc hnc (v := 6*k+2) (by omega) (by omega)
    (Or.inl ⟨cu, sharing_dvd (by decide : 1 < 2) (by omega) (by omega) (by omega)⟩)
  have hnb := hn b hb (by omega) (by omega)
  have hbx : b < x := by
    have hne : b ≠ x := by rintro rfl; omega
    omega
  -- But 6k+2 would go either to 6k+4, or to 6k+3 on a rise.
  rcases arrive hb with h|h
  · have := two_jump hb hbc h hnb (by omega) (by omega)
    omega
  · have := one_jump hb hbx h hnb (by omega)
    rw [show x-1 = b by omega] at xd
    omega

/-- If m is missed, a sufficiently late term is entered on a rise
exactly when it is coprime to m. This is the eligibility test from
@gabrielmontufar's every_even, isolated here for both directions. -/
private theorem classify {m : ℕ} (hm : 0 < m)
    (miss : ∀ j, 1 ≤ j → a j ≠ m) {i : ℕ} (hi : 2 ≤ i) (h : m < a (i+1)) :
    a (i-1) < a i ↔ m.Coprime (a i) := by
  have avoid := greedy (v := m) hi hm (fun j hj _ => miss j hj)
  have hp := Nat.gcd_pos_of_pos_right m (a_pos (show 1 ≤ i by omega))
  change a (i-1) < a i ↔ Nat.gcd m (a i) = 1
  have := arrive hi
  omega

/-- Past this cutoff both the arrival and the next arrival can be
classified. A large value, rather than a large index, suffices. -/
private theorem cutoff {m : ℕ} (hm : 0 < m) (miss : ∀ j, 1 ≤ j → a j ≠ m) :
    ∃ B, ∀ i : ℕ, B < a i →
      3 ≤ i ∧ (a (i-1) < a i ↔ m.Coprime (a i)) ∧
      (a i < a (i+1) ↔ m.Coprime (a (i+1))) ∧
      (a (i-1-1) < a (i-1) ↔ m.Coprime (a (i-1))) := by
  obtain ⟨n, h⟩ := eventually_large m
  refine ⟨∑ j ∈ Finset.range (n+4), a j, ?_⟩
  intro i hi
  have hi' : n+4 ≤ i := by
    by_contra! hlt
    exact (not_le.mpr hi) (Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr hlt))
  refine ⟨by omega, classify hm miss (by omega) (h _ (by omega)), ?_,
    classify hm miss (by omega) (h _ (by omega))⟩
  simpa only [Nat.add_sub_cancel] using
    classify hm miss (show 2 ≤ i+1 by omega) (h _ (by omega))

/-- With a missing m, a multiple of m has to be taken by a rising term.
A falling predecessor would share a factor with m, hence with the multiple. -/
private theorem into_multiple {m j : ℕ} (hj : 3 ≤ j)
    (prior : a (j-1-1) < a (j-1) ↔ m.Coprime (a (j-1))) (md : m ∣ a j) :
    m.Coprime (a (j-1)) ∧ 1 < Nat.gcd (a j) (a (j-1)) := by
  have ht := leave (show 2 ≤ j-1 by omega)
  rw [show j-1+1 = j by omega] at ht
  rcases ht with ⟨hup, hs⟩|⟨hd, hs⟩
  · exact ⟨prior.mp hup, hs⟩
  · have : m.Coprime (a (j-1)) := Nat.Coprime.of_dvd_left md hs
    have := prior.mpr this
    omega

/-- At a multiple of m, the values two or three units below are
coprime to m if m itself is coprime to six. -/
private theorem near_multiple {m y z : ℕ} (hc : m.Coprime 6) (hd : m ∣ y) (_hz : z ≤ y)
    (hdiff : y-z ∣ 6) : m.Coprime z := by
  apply Nat.coprime_of_dvd
  intro p hp hpm hpz
  have hp6 := (Nat.dvd_sub (hpm.trans hd) hpz).trans hdiff
  exact hp.ne_one ((Nat.coprime_self p).mp (hc.of_dvd hpm hp6))

set_option maxHeartbeats 1300000 in
/-- A second family of disjoint blocks, crucial at the endpoint 6/7.
Even if 6u is entered on a fall, for u a positive power of m the preceding
term must be a multiple of two or three. This forces a fall nearby. -/
private theorem power_block {m u B j k : ℕ} (hc : m.Coprime 6) (hu : B < u)
    (he : 6*u = 6*k+6) (pow : ∃ e : ℕ, u = m^(e+1))
    (cut : ∀ i : ℕ, B < a i →
      3 ≤ i ∧ (a (i-1) < a i ↔ m.Coprime (a i)) ∧
      (a i < a (i+1) ↔ m.Coprime (a (i+1))) ∧
      (a (i-1-1) < a (i-1) ↔ m.Coprime (a (i-1))))
    (hy : a j = 6*u)
    (hn : ∀ i, 2 ≤ i → 6*k+2 ≤ a i → a i ≤ 6*k+6 → a i < a (i+1)) :
    False := by
  obtain ⟨hj, _, _, prior⟩ := cut j (by omega)
  obtain ⟨e, hv⟩ := pow
  have md : m ∣ a j := by
    rw [hy, hv, pow_succ]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  obtain ⟨cop, share⟩ := into_multiple hj prior md
  have h23 : 2 ∣ a (j-1) ∨ 3 ∣ a (j-1) := by
    obtain ⟨p, hp, hpj, hpv⟩ := common_prime share
    rw [hy, hv] at hpj
    rcases hp.dvd_mul.mp hpj with h|h
    · obtain rfl|rfl : p = 2 ∨ p = 3 := by
        rw [show 6 = 2*3 by decide] at h
        rcases hp.dvd_mul.mp h with h|h
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
        · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h)
      · exact Or.inl hpv
      · exact Or.inr hpv
    · exact (hp.ne_one ((Nat.coprime_self p).mp (cop.of_dvd (hp.dvd_of_dvd_pow h) hpv))).elim
  have hx (z d : ℕ) (hd : d = 2 ∨ d = 3) (hz : z+d = a j) (hdv : d ∣ a (j-1)) :
      ∃ i, 2 ≤ i ∧ i+1 < j ∧ a i = z ∧ a (i-1) < a i ∧ a i < a (i+1) := by
    have hdz : d ∣ z := by rcases hd with rfl|rfl <;> omega
    have hz1 : 1 < z := by omega
    have ht : 2 ≤ j-1 := by omega
    have ok := sharing_dvd (show 1 < d by omega) hdz hdv (a_pos (by omega))
    have prev := prior.mpr cop
    have earlier_z : ∃ i, 2 ≤ i ∧ i < j-1 ∧ a i = z := by
      by_contra! no
      have hlt : a j < a (j-1) := by
        rcases arrive (show 2 ≤ j by omega) with h|h
        · exact (six_block (k := k) (by omega) (by omega) h hn).elim
        · exact h
      have g := greedy ht (show 0 < z by omega) (by
        intro i hi hi' eq
        rcases eq_or_lt_of_le hi with rfl|hi
        · rw [a_one] at eq; omega
        · rcases lt_or_eq_of_le hi' with hi'|rfl
          · exact no i hi hi' eq
          · omega) (Or.inl ⟨prev, ok⟩)
      rw [show j-1+1 = j by omega] at g
      omega
    obtain ⟨i, hi, hij, hi'⟩ := earlier_z
    have ci : m.Coprime (a i) :=
      near_multiple (y := a j) hc md (by omega) (by
        rw [show a j - a i = d by omega]
        rcases hd with rfl|rfl <;> decide)
    exact ⟨i, hi, by omega, hi', (cut i (by omega)).2.1.mpr ci, hn i hi (by omega) (by omega)⟩
  rcases h23 with h|h
  · obtain ⟨i, hi, hij, hi', up, out⟩ := hx (6*k+4) 2 (Or.inl rfl) (by omega) h
    have := two_jump hi (show i < j by omega) up out (by omega) (by omega)
    omega
  · obtain ⟨i, hi, hij, hi', up, out⟩ := hx (6*k+3) 3 (Or.inr rfl) (by omega) h
    have := three_jump hi (show i < j by omega) up out hi' (by omega)
    omega

/-- A missing m forces one distinct descent for each of the indicated blocks. -/
private theorem many_falls {m : ℕ} (hm : 0 < m) (hc : m.Coprime 6)
    (miss : ∀ j, 1 ≤ j → a j ≠ m) :
    ∃ B : ℕ, ∀ u : ℕ, B < u → (m.Coprime u ∨ ∃ e : ℕ, u = m^(e+1)) →
      ∃ i : ℕ, 6*u ≤ a i+4 ∧ a i ≤ 6*u ∧ a (i+1) < a i ∧ ¬m.Coprime (a (i+1)) := by
  obtain ⟨B, cut⟩ := cutoff hm miss
  refine ⟨B, ?_⟩
  intro u hu hs
  obtain ⟨j, _, hy⟩ := every_even (6*u) (by omega) (even_iff_two_dvd.mpr (by omega))
  obtain ⟨hj, hclass, _, _⟩ := cut j (by omega)
  let k := u-1
  have he : 6*u = 6*k+6 := by dsimp [k]; omega
  by_contra no
  have hn : ∀ i, 2 ≤ i → 6*k+2 ≤ a i → a i ≤ 6*k+6 → a i < a (i+1) := by
    intro i hi hl hr
    have ne : a i ≠ a (i+1) := fun h => by have := a_injective h; omega
    by_contra! h
    exact no ⟨i, by omega, by omega, by omega, fun c => by
      have := (cut i (by omega)).2.2.1.mpr c
      omega⟩
  rcases hs with cu|pow
  · have up := hclass.mpr (by rw [hy]; exact hc.mul_right cu)
    exact six_block (k := k) (by omega) (by omega) up hn
  · exact power_block hc hu he pow cut hy hn

/-- Coprimality runs through L complete periods. -/
private theorem periods (m L : ℕ) :
    ((Finset.range (m*L)).filter fun u => m.Coprime u).card = L*m.totient := by
  rw [← Nat.count_eq_card_filter_range]
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Nat.mul_succ, Nat.count_add, ih, Nat.succ_mul]
    congr 1
    simp only [Nat.count_eq_card_filter_range, Nat.coprime_mul_left_add_right,
      Nat.totient_eq_card_coprime]

/-- Include B+2 positive powers of m to absorb the exceptional prefix
and obtain a strict inequality even at the endpoint. -/
private theorem extra_blocks {m : ℕ} (hm : 1 < m) (B : ℕ) :
    ∃ L : ℕ, ∃ S : Finset ℕ, L*m.totient < S.card ∧
      ∀ u ∈ S, B < u ∧ u < m*L ∧ (m.Coprime u ∨ ∃ e : ℕ, u = m^(e+1)) := by
  classical
  let L := m^(B+2)
  let C := (Finset.range (m*L)).filter fun x => m.Coprime x
  let P := (Finset.range (B+2)).image fun e => m^(e+1)
  have countC : C.card = L*m.totient := periods m L
  have countP : P.card = B+2 := by
    have hi : Function.Injective fun e : ℕ => m^(e+1) := by
      intro i j h
      have := (pow_right_strictMono₀ hm).injective h
      omega
    exact (Finset.card_image_of_injective _ hi).trans (Finset.card_range _)
  have dis : Disjoint C P := by
    rw [Finset.disjoint_left]
    intro u hC hP
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hP
    have cop := (Finset.mem_filter.mp hC).2
    have h := (Nat.coprime_pow_right_iff (Nat.succ_pos e) m m).mp cop
    have := (Nat.coprime_self m).mp h
    omega
  let S := (C ∪ P) \ Finset.range (B+1)
  refine ⟨L, S, ?_, ?_⟩
  · have hsize := Finset.card_union_of_disjoint dis
    have h := Finset.le_card_sdiff (Finset.range (B+1)) (C ∪ P)
    rw [Finset.card_range] at h
    dsimp only [S]
    omega
  · intro u hu
    obtain ⟨mem, big⟩ := Finset.mem_sdiff.mp hu
    have hb := mt Finset.mem_range.mpr big
    refine ⟨by omega, ?_⟩
    rcases Finset.mem_union.mp mem with hc|hp
    · obtain ⟨h, cp⟩ := Finset.mem_filter.mp hc
      exact ⟨Finset.mem_range.mp h, Or.inl cp⟩
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
      have lt := Finset.mem_range.mp he
      refine ⟨?_, Or.inr ⟨e, rfl⟩⟩
      dsimp only [L]
      rw [← pow_succ']
      exact pow_lt_pow_right₀ hm (by omega)

/-- The fall endpoints are distinct non-coprime residues. -/
private theorem count_falls {m L : ℕ} {S : Finset ℕ}
    (falls : ∀ u ∈ S, ∃ i : ℕ, 6*u ≤ a i+4 ∧ a i ≤ 6*u ∧ a (i+1) < a i ∧
      ¬m.Coprime (a (i+1)) ∧ u < m*L) :
    S.card + 6*L*m.totient ≤ 6*L*m := by
  classical
  choose! i hi using falls
  let R := Finset.range (m*(6*L))
  let T := R.filter fun x => ¬m.Coprime x
  have le : S.card ≤ T.card := by
    apply Finset.card_le_card_of_injOn (fun u => a (i u + 1))
    · intro u hu
      obtain ⟨_, h, h', hn, ht⟩ := hi u hu
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hn⟩
      change a (i u+1) < m*(6*L)
      rw [show m*(6*L) = 6*(m*L) by ring]
      omega
    · intro u hu v hv hvu
      obtain ⟨hl, hr, _⟩ := hi u hu
      obtain ⟨hl', hr', _⟩ := hi v hv
      have h : i u = i v := Nat.succ.inj (a_injective hvu)
      rw [h] at hl hr
      omega
  have size := Finset.card_filter_add_card_filter_not (s := R) (fun u => m.Coprime u)
  change (R.filter fun u => m.Coprime u).card + T.card = R.card at size
  unfold R at size
  rw [periods, Finset.card_range, Nat.mul_comm m (6*L)] at size
  omega

/-- Coverage for every m coprime to six with at least six sevenths
of the residue classes coprime to m, including equality. -/
private theorem coverage {m : ℕ} (hm : 0 < m) (hc : m.Coprime 6)
    (hd : 6*m ≤ 7*m.totient) : ∃ i, 1 ≤ i ∧ a i = m := by
  by_contra! miss
  have h1 : 1 < m := by have := miss 1 le_rfl; rw [a_one] at this; omega
  obtain ⟨B, h⟩ := many_falls hm hc miss
  obtain ⟨L, S, hsize, hs⟩ := extra_blocks h1 B
  have hle : S.card + 6*L*m.totient ≤ 6*L*m := by
    apply count_falls
    intro u hu
    obtain ⟨big, small, ok⟩ := hs u hu
    obtain ⟨i, h1, h2, h3, h4⟩ := h u big ok
    exact ⟨i, h1, h2, h3, h4, small⟩
  have hh := Nat.mul_le_mul_left L hd
  rw [show L*(6*m) = 6*L*m by ring, show L*(7*m.totient) = L*m.totient+6*L*m.totient by ring] at hh
  omega

private theorem prime_power_coverage {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (e : ℕ) :
    ∃ i, 1 ≤ i ∧ a i = p^e := by
  cases e with
  | zero => exact ⟨1, le_rfl, by rw [a_one, pow_zero]⟩
  | succ e =>
    have cp := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 6) h7)
    apply coverage (pow_pos hp.pos _) (cp.pow_left _)
    rw [Nat.totient_prime_pow_succ hp, pow_succ]
    have := Nat.mul_le_mul_left (p^e) (show 6*p ≤ 7*(p-1) by omega)
    nlinarith

/-- In the exceptional case the visit to each sufficiently high prime power
is the second of two consecutive falls. Its predecessor must share another
prime factor with m. In particular the exceptional support cannot be a singleton. -/
private theorem forced_pair {m B p e i : ℕ} (hp : p.Prime) (hpm : p ∣ m)
    (he : 0 < e) (hb : B < p^e) (h : a i = p^e)
    (cut : ∀ j : ℕ, B < a j →
      3 ≤ j ∧ (a (j-1) < a j ↔ m.Coprime (a j)) ∧
      (a j < a (j+1) ↔ m.Coprime (a (j+1))) ∧
      (a (j-1-1) < a (j-1) ↔ m.Coprime (a (j-1)))) :
    3 ≤ i ∧ a i < a (i-1) ∧ a (i-1) < a (i-1-1) ∧
      ¬m.Coprime (a (i-1)) ∧ ¬p ∣ a (i-1) := by
  obtain ⟨hi, at_i, _, prior⟩ := cut i (by omega)
  have hd : p ∣ a i := h.symm ▸ dvd_pow_self _ (by omega : e ≠ 0)
  have down : a i < a (i-1) := by
    apply (arrive (show 2 ≤ i by omega)).resolve_left
    intro up
    exact hp.ne_one ((Nat.coprime_self p).mp ((at_i.mp up).of_dvd hpm hd))
  have hstep := leave (show 2 ≤ i-1 by omega)
  rw [show i-1+1 = i by omega] at hstep
  rcases hstep with ⟨up, share⟩ | ⟨fall, cop⟩
  · obtain ⟨q, hq, hqi, hqv⟩ := common_prime share
    rw [h] at hqi
    have hqm := (hq.dvd_of_dvd_pow hqi).trans hpm
    exact (hq.ne_one ((Nat.coprime_self q).mp ((prior.mp up).of_dvd hqm hqv))).elim
  · refine ⟨hi, down, fall, fun c => (not_lt.mpr fall.le) (prior.mpr c), ?_⟩
    intro hpv
    have := sharing_dvd hp.one_lt hd hpv (a_pos (by omega))
    omega

/-- Are arbitrarily large multiples of three entered on a rise? -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ i : ℕ, 2 ≤ i ∧ B < a i ∧ 3 ∣ a i ∧ a (i-1) < a i

/-- Are arbitrarily large multiples of five entered on a rise? -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ i : ℕ, 2 ≤ i ∧ B < a i ∧ 5 ∣ a i ∧ a (i-1) < a i

/-- Among powers of the prime divisors of m, can it happen that eventually
every one is immediately preceded by a larger number sharing a factor with m?
Only m coprime to 30 with more than one seventh non-coprime residues are at issue.
The powers in this test all occur unconditionally by prime_power_coverage. -/
def H3 : Prop :=
  ∀ m : ℕ, 1 < m → m.Coprime 30 → 7*m.totient < 6*m →
    ∀ B : ℕ, ∃ p e : ℕ, p.Prime ∧ p ∣ m ∧ 0 < e ∧ B < p^e ∧
      ∀ i : ℕ, 3 ≤ i → a i = p^e → a (i-1) < a i ∨ m.Coprime (a (i-1))

theorem main : H1 → H2 → H3 → OMA.R_oeis_a387231_R1.H1 := by
  intro h₃ h₅ hrest
  have all_odd (m : ℕ) (hm : 0 < m) (ho : Odd m) : ∃ i, 1 ≤ i ∧ a i = m := by
    by_contra! miss
    have hm' : 1 < m := by have := miss 1 le_rfl; rw [a_one] at this; omega
    obtain ⟨B, cut⟩ := cutoff hm miss
    have hsmall (p : ℕ)
        (vis : ∀ L : ℕ, ∃ i : ℕ, 2 ≤ i ∧ L < a i ∧ p ∣ a i ∧ a (i-1) < a i) :
        m.Coprime p := by
      obtain ⟨i, _, hi, hpi, hu⟩ := vis B
      exact ((cut i hi).2.1.mp hu).of_dvd_right hpi
    have cp2 : m.Coprime 2 := by
      apply Nat.Coprime.symm
      apply Nat.prime_two.coprime_iff_not_dvd.mpr
      obtain ⟨t, ht⟩ := ho
      omega
    have cp3 := hsmall 3 h₃
    have cp5 := hsmall 5 h₅
    have cp6 : m.Coprime 6 := cp2.mul_right cp3
    have cp30 : m.Coprime 30 := cp6.mul_right cp5
    by_cases hd : 6*m ≤ 7*m.totient
    · obtain ⟨i, hi, he⟩ := coverage hm cp6 hd
      exact miss i hi he
    obtain ⟨p, e, hp, hpm, he, hb, test⟩ := hrest m hm' cp30 (by omega) B
    have h7 : 7 ≤ p := by
      by_contra! h
      have hp2 := hp.two_le
      have h30 : p ∣ 30 := by
        interval_cases p <;> first | decide | (exfalso; revert hp; decide)
      exact hp.ne_one ((Nat.coprime_self p).mp (cp30.of_dvd hpm h30))
    obtain ⟨i, _, hi⟩ := prime_power_coverage hp h7 e
    obtain ⟨hi3, down, _, nc, _⟩ := forced_pair hp hpm he hb hi cut
    exact ((test i hi3 hi).elim (not_lt.mpr down.le) nc)

  intro t ht ho
  exact all_odd (t^2) (pow_pos ht 2) ho.pow

end OMA.R_oeis_a387231_R1_H1_R2
