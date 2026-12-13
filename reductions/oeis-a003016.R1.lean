import OMAStatements.S_oeis_a003016

namespace OMA.R_oeis_a003016_R1

open Finset

private theorem choose_succ_row_lt {n k : ℕ} (hk : 0 < k) (hn : k ≤ n) :
    n.choose k < (n + 1).choose k := by
  have hpred : k - 1 ≤ n := Nat.le_trans (Nat.sub_le k 1) hn
  rw [Nat.choose_succ_left n k hk]
  exact Nat.lt_add_of_pos_left (Nat.choose_pos hpred)

theorem choose_row_inj {r s k : ℕ} (hk : 0 < k) (hr : k ≤ r) (hs : k ≤ s)
    (heq : r.choose k = s.choose k) : r = s := by
  rcases lt_trichotomy r s with hrs | rfl | hrs
  · exact absurd heq ((choose_succ_row_lt hk hr).trans_le
      (Nat.choose_le_choose k (Nat.succ_le_of_lt hrs))).ne
  · rfl
  · exact absurd heq ((choose_succ_row_lt hk hs).trans_le
      (Nat.choose_le_choose k (Nat.succ_le_of_lt hrs))).ne.symm

private theorem choose_column_mono {n i j : ℕ} (hij : i ≤ j) (hj : 2 * j ≤ n) :
    n.choose i ≤ n.choose j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem choose_primePower_lower {n r k p : ℕ} (hk : 3 ≤ k) (hhalf : 2 * k ≤ r)
    (hval : r.choose k = n) : (p ^ n.factorization p).choose 3 ≤ n := by
  have hpow : p ^ (r.choose k).factorization p ≤ r :=
    Nat.pow_factorization_choose_le (p := p) (n := r) (k := k) (by omega : 0 < r)
  rw [hval] at hpow
  calc
    (p ^ n.factorization p).choose 3 ≤ r.choose 3 := Nat.choose_le_choose 3 hpow
    _ ≤ r.choose k := choose_column_mono hk hhalf
    _ = n := hval

private theorem card_first_two_columns {n : ℕ} (hn : 2 ≤ n) (s : Finset (ℕ × ℕ))
    (hs : ∀ rk ∈ s, rk.2 ≤ rk.1 ∧ rk.1.choose rk.2 = n ∧ rk.2 < 3) :
    s.card ≤ 2 := by
  have hbound : s.card ≤ (Icc (1 : ℕ) 2).card := by
    apply card_le_card_of_injOn Prod.snd
    · intro rk hrk
      obtain ⟨_, hval, hk⟩ := hs rk hrk
      have hpos : rk.2 ≠ 0 := by
        intro hzero
        simp [hzero] at hval
        omega
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · rintro ⟨r, k⟩ hmem ⟨s, j⟩ hmem' hkj
      change k = j at hkj
      subst j
      obtain ⟨hr, hval, _⟩ := hs (r, k) hmem
      obtain ⟨hs', hval', _⟩ := hs (s, k) hmem'
      have hpos : 0 < k := by
        by_contra! h
        have : k = 0 := by omega
        simp [this] at hval
        omega
      have hrs : r = s := choose_row_inj hpos hr hs' (hval.trans hval'.symm)
      rw [hrs]
  simpa using hbound

private theorem card_at_most_double_left_half (n : ℕ) :
    OMA.S_oeis_a003016.a n ≤ 2 *
      #{rk ∈ range (n + 1) ×ˢ range (n + 1) |
        2 * rk.2 ≤ rk.1 ∧ rk.1.choose rk.2 = n} := by
  let hits := {rk ∈ range (n + 1) ×ˢ range (n + 1) |
    rk.2 ≤ rk.1 ∧ rk.1.choose rk.2 = n}
  let left := {rk ∈ range (n + 1) ×ˢ range (n + 1) |
    2 * rk.2 ≤ rk.1 ∧ rk.1.choose rk.2 = n}
  let reflect (rk : ℕ × ℕ) := (rk.1, rk.1 - rk.2)
  have hsubset : hits ⊆ left ∪ left.image reflect := by
    rintro ⟨r, k⟩ hrk
    have hmem : r ≤ n ∧ k ≤ n ∧ k ≤ r ∧ r.choose k = n := by
      simpa [hits, mem_filter, mem_product, mem_range, Nat.lt_succ_iff, and_assoc] using hrk
    obtain ⟨hr, hk, hkr, hval⟩ := hmem
    apply mem_union.mpr
    by_cases hhalf : 2 * k ≤ r
    · exact Or.inl (mem_filter.mpr
        ⟨mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩, hhalf, hval⟩)
    · apply Or.inr
      apply mem_image.mpr
      refine ⟨(r, r - k), ?_, ?_⟩
      · have hhalf' : 2 * (r - k) ≤ r := by omega
        have hbound : r - k ≤ n := by omega
        have hval' : r.choose (r - k) = n := (Nat.choose_symm hkr).trans hval
        exact mem_filter.mpr
          ⟨mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩, hhalf', hval'⟩
      · exact Prod.ext rfl (by dsimp [reflect]; omega)
  change hits.card ≤ 2 * left.card
  calc
    hits.card ≤ (left ∪ left.image reflect).card := card_le_card hsubset
    _ ≤ left.card + (left.image reflect).card := card_union_le ..
    _ ≤ 2 * left.card := by
      have himage : (left.image reflect).card ≤ left.card := card_image_le
      omega

private theorem card_le_of_deep_left_bound {n C : ℕ} (hn : 2 ≤ n)
    (h : ∀ s : Finset (ℕ × ℕ),
      (∀ rk ∈ s, rk.1 ≤ n ∧ 3 ≤ rk.2 ∧ 2 * rk.2 ≤ rk.1 ∧ rk.1.choose rk.2 = n) →
      s.card ≤ C) :
    OMA.S_oeis_a003016.a n ≤ 2 * (2 + C) := by
  let left := {rk ∈ range (n + 1) ×ˢ range (n + 1) |
    2 * rk.2 ≤ rk.1 ∧ rk.1.choose rk.2 = n}
  have hLeft : ∀ rk ∈ left, rk.1 ≤ n ∧ 2 * rk.2 ≤ rk.1 ∧ rk.1.choose rk.2 = n := by
    intro rk hrk
    obtain ⟨hr, _, hhalf, hval⟩ :
        rk.1 ≤ n ∧ rk.2 ≤ n ∧ 2 * rk.2 ≤ rk.1 ∧ rk.1.choose rk.2 = n := by
      simpa [left, mem_filter, mem_product, mem_range, Nat.lt_succ_iff, and_assoc] using hrk
    exact ⟨hr, hhalf, hval⟩
  let P := fun rk : ℕ × ℕ => rk.2 < 3
  have hLow : (left.filter P).card ≤ 2 := card_first_two_columns hn _ (by
    intro rk hrk
    obtain ⟨hmem, hk⟩ := mem_filter.mp hrk
    obtain ⟨_, hhalf, hval⟩ := hLeft rk hmem
    exact ⟨by omega, hval, hk⟩)
  have hHigh : (left.filter fun rk => ¬ P rk).card ≤ C := h _ (by
    intro rk hrk
    obtain ⟨hmem, hk⟩ := mem_filter.mp hrk
    obtain ⟨hr, hhalf, hval⟩ := hLeft rk hmem
    exact ⟨hr, Nat.le_of_not_gt hk, hhalf, hval⟩)
  have hsum := left.card_filter_add_card_filter_not P
  have hleftBound : left.card ≤ 2 + C := by omega
  exact (card_at_most_double_left_half n).trans (Nat.mul_le_mul_left 2 hleftBound)

theorem multiplicity_le_four_of_large_primePower {n p : ℕ} (hn : 2 ≤ n)
    (hp : n < (p ^ n.factorization p).choose 3) : OMA.S_oeis_a003016.a n ≤ 4 := by
  apply card_le_of_deep_left_bound (C := 0) hn
  intro s hs
  have hempty : s = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro rk hrk
    obtain ⟨_, hk, hhalf, hval⟩ := hs rk hrk
    exact (not_le_of_gt hp) (choose_primePower_lower hk hhalf hval)
  simp [hempty]

/-- For each fixed d, a sufficiently large value with a prime-power factor
q satisfying t ≤ q^d only occurs in left-half columns at most d. -/
theorem left_column_le_of_large_prime_power {t d p r k : ℕ}
    (ht : (2 ^ (d + 1) * (d + 1).factorial + 2 * (d + 1)) ^ d < t)
    (hlarge : t ≤ (p ^ t.factorization p) ^ d) (hk : 2 * k ≤ r)
    (hchoose : r.choose k = t) : k ≤ d := by
  let m := d + 1
  let B := 2 ^ m * m.factorial + 2 * m
  let Q := p ^ t.factorization p
  change B ^ d < t at ht
  have htQ : t ≤ Q ^ d := hlarge
  have hQB : B < Q := by
    by_contra! hQB
    exact (not_lt_of_ge (htQ.trans (pow_le_pow_left' hQB d))) ht
  have hQpos : 0 < Q := by dsimp [B, m] at hQB; omega
  by_contra! hkd
  have hm : m ≤ k := by dsimp [m]; omega
  have hr : 0 < r := by dsimp [m] at hm; omega
  have hQr : Q ≤ r := by
    change p ^ t.factorization p ≤ r
    rw [← hchoose]
    exact Nat.pow_factorization_choose_le hr
  have hchooseQ : Q.choose m ≤ t :=
    ((Nat.choose_le_choose m hQr).trans (choose_column_mono hm hk)).trans_eq hchoose
  have hpower : Q ^ m ≤ (2 ^ m * m.factorial) * Q.choose m := calc
    Q ^ m ≤ (2 * (Q + 1 - m)) ^ m := by
      apply pow_le_pow_left'
      dsimp [B] at hQB
      omega
    _ = 2 ^ m * (Q + 1 - m) ^ m := mul_pow _ _ _
    _ ≤ 2 ^ m * Q.descFactorial m := Nat.mul_le_mul_left _ (Q.pow_sub_le_descFactorial m)
    _ = (2 ^ m * m.factorial) * Q.choose m := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, mul_assoc]
  have hstrict : (2 ^ m * m.factorial) * t < Q ^ m := calc
    (2 ^ m * m.factorial) * t ≤ (2 ^ m * m.factorial) * Q ^ d :=
      Nat.mul_le_mul_left _ htQ
    _ < Q * Q ^ d := Nat.mul_lt_mul_of_pos_right (by dsimp [B] at hQB; omega) (pow_pos hQpos _)
    _ = Q ^ m := by rw [show m = d + 1 from rfl, pow_succ']
  exact (not_lt_of_ge (hpower.trans (Nat.mul_le_mul_left _ hchooseQ))) hstrict

/-- For a fixed bound d on the number of prime factors of t, every left-half
representation of sufficiently large t has column at most d. -/
theorem left_column_le_prime_support {t d r k : ℕ}
    (ht : (2 ^ (d + 1) * (d + 1).factorial + 2 * (d + 1)) ^ d < t)
    (hd : t.primeFactors.card ≤ d) (hk : 2 * k ≤ r)
    (hchoose : r.choose k = t) : k ≤ d := by
  let m := d + 1
  let B := 2 ^ m * m.factorial + 2 * m
  change B ^ d < t at ht
  have hB : 0 < B := by dsimp [B, m]; omega
  have ht' : 1 < t := by
    have hpos : 0 < B ^ d := pow_pos hB _
    omega
  let f (p : ℕ) := p ^ t.factorization p
  let Q := t.primeFactors.sup f
  have hnonempty := Nat.nonempty_primeFactors.mpr ht'
  obtain ⟨p, hp, hpQ⟩ := exists_mem_eq_sup t.primeFactors hnonempty f
  have hQpos : 0 < Q := by
    change 0 < t.primeFactors.sup f
    rw [hpQ]
    exact pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have htQ : t ≤ Q ^ d := calc
    t = ∏ p ∈ t.primeFactors, f p := Nat.prod_primeFactors_pow_factorization (by omega)
    _ ≤ Q ^ t.primeFactors.card := prod_le_pow_card _ _ _ fun _ hp' => le_sup hp'
    _ ≤ Q ^ d := pow_right_mono₀ (by omega : 1 ≤ Q) hd
  refine left_column_le_of_large_prime_power (p := p) ht ?_ hk hchoose
  change t ≤ (f p) ^ d
  rw [← hpQ]
  exact htQ

private theorem card_le_of_column_cap {t d : ℕ} (s : Finset (ℕ × ℕ))
    (hs : ∀ rk ∈ s, 0 < rk.2 ∧ rk.2 ≤ rk.1 ∧ rk.1.choose rk.2 = t ∧ rk.2 ≤ d) :
    s.card ≤ d := by
  have h : s.card ≤ (Icc (1 : ℕ) d).card := by
    apply card_le_card_of_injOn Prod.snd
    · intro rk hrk
      obtain ⟨hk, _, _, hd⟩ := hs rk hrk
      exact mem_Icc.mpr ⟨hk, hd⟩
    · rintro ⟨r, k⟩ hmem ⟨r', k'⟩ hmem' hkk'
      change k = k' at hkk'
      subst k'
      obtain ⟨hk, hr, hval, _⟩ := hs (r, k) hmem
      obtain ⟨_, hr', hval', _⟩ := hs (r', k) hmem'
      exact Prod.ext (choose_row_inj hk hr hr' (hval.trans hval'.symm)) rfl
  simpa using h

theorem card_le_prime_support_of_large {t d : ℕ}
    (ht : (2 ^ (d + 1) * (d + 1).factorial + 2 * (d + 1)) ^ d < t)
    (hd : t.primeFactors.card ≤ d) (s : Finset (ℕ × ℕ))
    (hs : ∀ rk ∈ s, 0 < rk.2 ∧ 2 * rk.2 ≤ rk.1 ∧ rk.1.choose rk.2 = t) :
    s.card ≤ d := by
  apply card_le_of_column_cap
  intro rk hrk
  obtain ⟨hk, hhalf, hv⟩ := hs rk hrk
  exact ⟨hk, by omega, hv, left_column_le_prime_support ht hd hhalf hv⟩

/-- A fixed bound on prime support gives a uniform bound on the left-half
multiplicity, including values at or below the explicit cutoff. -/
theorem uniform_leftHalf_card_of_prime_support (d : ℕ) :
    ∃ C : ℕ, ∀ t : ℕ, t.primeFactors.card ≤ d → ∀ s : Finset (ℕ × ℕ),
      (∀ rk ∈ s, rk.1 ≤ t ∧ 0 < rk.2 ∧ 2 * rk.2 ≤ rk.1 ∧ rk.1.choose rk.2 = t) →
      s.card ≤ C := by
  let T := (2 ^ (d + 1) * (d + 1).factorial + 2 * (d + 1)) ^ d
  refine ⟨max d ((T + 1) ^ 2), fun t hsupport s hs => ?_⟩
  by_cases ht : T < t
  · exact (card_le_prime_support_of_large ht hsupport s
      (fun rk hrk => (hs rk hrk).2)).trans (le_max_left _ _)
  · have hsub : s ⊆ range (T + 1) ×ˢ range (T + 1) := by
      intro rk hrk
      obtain ⟨hr, _, hhalf, _⟩ := hs rk hrk
      exact mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩
    have hcard : s.card ≤ (T + 1) ^ 2 := by
      simpa [pow_two] using card_le_card hsub
    exact hcard.trans (le_max_right _ _)


/-- Each exact prime power in a binomial coefficient divides a term of its
numerator product. Equivalently, the row residue is smaller than the column. -/
theorem choose_mod_primePower_lt {p r k : ℕ} (hp : p.Prime) (hk : 0 < k) (hkr : k ≤ r) :
    r % (p ^ (r.choose k).factorization p) < k := by
  let e := (r.choose k).factorization p
  change r % p ^ e < k
  by_cases he : e = 0
  · simpa [he, Nat.mod_one] using hk
  let S := {j ∈ Ico 1 (Nat.log p r + 1) | p ^ j ≤ k % p ^ j + (r - k) % p ^ j}
  have hcard : S.card = e := (Nat.factorization_choose hp hkr (Nat.lt_add_one _)).symm
  obtain ⟨j, hj, hej⟩ : ∃ j ∈ S, e ≤ j := by
    by_contra! h
    have hsub : S ⊆ Ico 1 e := by
      intro a ha
      exact mem_Ico.mpr ⟨(mem_Ico.mp (mem_filter.mp ha).1).1, h a ha⟩
    have hcount := card_le_card hsub
    rw [hcard, Nat.card_Ico] at hcount
    omega
  let Q := p ^ j
  have hcarry : Q ≤ k % Q + (r - k) % Q := (mem_filter.mp hj).2
  have hQpos : 0 < Q := pow_pos hp.pos _
  have hklt := Nat.mod_lt k hQpos
  have hdifflt := Nat.mod_lt (r - k) hQpos
  have hmod : r % Q < k := by
    have hadd : k + (r - k) = r := by omega
    have hrem : r % Q = k % Q + (r - k) % Q - Q := calc
      r % Q = (k + (r - k)) % Q := congrArg (fun x : ℕ => x % Q) hadd.symm
      _ = (k % Q + (r - k) % Q) % Q := Nat.add_mod _ _ _
      _ = k % Q + (r - k) % Q - Q := by
        rw [Nat.mod_eq_sub_mod hcarry, Nat.mod_eq_of_lt (by omega)]
    have hkbound := Nat.mod_le k Q
    omega
  have hdiv : p ^ e ∣ Q := pow_dvd_pow _ hej
  rw [← Nat.mod_mod_of_dvd r hdiv]
  exact (Nat.mod_le _ _).trans_lt hmod


private theorem dvd_sub_mod (x q : ℕ) : q ∣ x - x % q := by
  refine ⟨x / q, ?_⟩
  have h := Nat.mod_add_div x q
  omega

/-- Multiples of the same modulus in disjoint numerator intervals give a multiple
of that modulus among the positive pairwise differences. -/
theorem exists_dvd_mem_gapInterval {q r s k l : ℕ}
    (hgap : s + k ≤ r) (hr : r % q < k) (hs : s % q < l) :
    ∃ x ∈ Icc (r - s - (k - 1)) (r - s + (l - 1)), 0 < x ∧ q ∣ x := by
  have hr' := Nat.mod_le r q
  have hs' := Nat.mod_le s q
  refine ⟨(r - r % q) - (s - s % q), mem_Icc.mpr ⟨by omega, by omega⟩, by omega, ?_⟩
  exact Nat.dvd_sub (dvd_sub_mod r q) (dvd_sub_mod s q)

/-- A common binomial value divides the least common multiple of the possible
positive differences between the two disjoint numerator intervals, once its
prime-power residue constraints are known. -/
theorem dvd_lcm_gapInterval_of_residues {t r s k l : ℕ} (ht : t ≠ 0) (hk : 0 < k)
    (hgap : s + k ≤ r)
    (hres : ∀ p : ℕ, p.Prime →
      r % (p ^ t.factorization p) < k ∧ s % (p ^ t.factorization p) < l) :
    t ∣ (Icc (r - s - (k - 1)) (r - s + (l - 1))).lcm id := by
  let u := Icc (r - s - (k - 1)) (r - s + (l - 1))
  change t ∣ u.lcm id
  have hu : u.lcm id ≠ 0 := by
    intro hz
    obtain ⟨x, hx, hzero⟩ := Finset.lcm_eq_zero_iff.mp hz
    have hlo := (mem_Icc.mp hx).1
    change x = 0 at hzero
    omega
  apply (Nat.factorization_le_iff_dvd ht hu).mp
  intro p
  by_cases hp : p.Prime
  · obtain ⟨hr, hs⟩ := hres p hp
    obtain ⟨x, hx, -, hdvd⟩ := exists_dvd_mem_gapInterval hgap hr hs
    exact (hp.pow_dvd_iff_le_factorization hu).mp (hdvd.trans (Finset.dvd_lcm (f := id) hx))
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]


/-- If disjoint numerator intervals give the same binomial coefficient, that
coefficient divides the least common multiple of their positive differences. -/
theorem common_binomial_dvd_gapInterval {t r s k l : ℕ}
    (hk : 0 < k) (hl : 0 < l) (hkr : k ≤ r) (hls : l ≤ s)
    (hgap : s + k ≤ r) (hr : r.choose k = t) (hs : s.choose l = t) :
    t ∣ (Icc (r - s - (k - 1)) (r - s + (l - 1))).lcm id := by
  have ht : t ≠ 0 := by
    rw [← hr]
    exact (Nat.choose_pos hkr).ne'
  apply dvd_lcm_gapInterval_of_residues ht hk hgap
  intro p hp
  exact ⟨hr ▸ choose_mod_primePower_lt hp hk hkr, hs ▸ choose_mod_primePower_lt hp hl hls⟩

private theorem choose_add_lt_choose_succ_of_large {s k : ℕ}
    (hk : 0 < k) (hsize : 4 * k * k + 3 * k + 3 ≤ s) :
    (s + k).choose k < s.choose (k + 1) := by
  let A : ℚ := (s : ℚ) + k
  let X : ℚ := (s : ℚ) - k
  have hsize' : 4 * (k : ℚ) * k + 3 * k + 3 ≤ (s : ℚ) := by exact_mod_cast hsize
  have hk' : 0 < (k : ℚ) := by exact_mod_cast hk
  have hks : k ≤ s := by omega
  have hA : 0 < A := by
    dsimp [A]
    have hs' : 0 ≤ (s : ℚ) := by exact_mod_cast (Nat.zero_le s)
    linarith
  have hXL : 2 * ((k : ℚ) + 1) < X := by
    dsimp [X]
    nlinarith [sq_nonneg (k : ℚ)]
  have hX : 0 < X := by linarith
  have hhalf : (1 / 2 : ℚ) ≤ 1 + (k : ℚ) * (X / A - 1) := by
    have hcalc : 1 + (k : ℚ) * (X / A - 1) = (A + (k : ℚ) * (X - A)) / A := by
      field_simp
    rw [hcalc, le_div_iff₀ hA]
    dsimp [A, X]
    nlinarith [sq_nonneg (k : ℚ)]
  have hpow : A ^ k ≤ 2 * X ^ k := by
    have hb : -1 ≤ X / A := by
      have hnonneg := div_nonneg hX.le hA.le
      linarith
    have hm := hhalf.trans (one_add_mul_sub_le_pow hb k)
    rw [div_pow, le_div_iff₀ (pow_pos hA k)] at hm
    linarith
  have hfact : 0 < (k.factorial : ℚ) := by exact_mod_cast (Nat.factorial_pos k)
  have hfact' : 0 < ((k + 1).factorial : ℚ) := by exact_mod_cast (Nat.factorial_pos (k + 1))
  have hstrict : 2 * X ^ k / (k.factorial : ℚ) < X ^ (k + 1) / ((k + 1).factorial : ℚ) := by
    rw [div_lt_div_iff₀ hfact hfact', Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
    nlinarith only [mul_lt_mul_of_pos_right hXL (mul_pos (pow_pos hX k) hfact)]
  have hsub : s + 1 - (k + 1) = s - k := by omega
  have hsub' : ((s - k : ℕ) : ℚ) = X := Nat.cast_sub hks
  exact_mod_cast (calc
    ((s + k).choose k : ℚ) ≤ A ^ k / (k.factorial : ℚ) := by
      simpa [A] using (Nat.choose_le_pow_div (α := ℚ) k (s + k))
    _ ≤ 2 * X ^ k / (k.factorial : ℚ) := div_le_div_of_nonneg_right hpow hfact.le
    _ < X ^ (k + 1) / ((k + 1).factorial : ℚ) := hstrict
    _ ≤ s.choose (k + 1) := by
      simpa only [hsub, hsub'] using (Nat.pow_le_choose (α := ℚ) (k + 1) s))

/-- A sufficiently large smaller row forces disjoint numerator intervals for
two equal binomial coefficients ordered by column in the left half. -/
theorem disjoint_numerator_intervals_of_large {r s k l : ℕ}
    (hk : 0 < k) (hkl : k < l) (hl : 2 * l ≤ s)
    (hsize : 4 * k * k + 3 * k + 3 ≤ s) (heq : r.choose k = s.choose l) :
    s + k ≤ r := by
  by_contra! hoverlap
  have hle := Nat.choose_le_choose k (Nat.le_of_lt hoverlap)
  have hlt := (hle.trans_lt (choose_add_lt_choose_succ_of_large hk hsize)).trans_le
    (choose_column_mono (Nat.succ_le_of_lt hkl) hl)
  exact hlt.ne heq


/-- For columns in increasing order in the left half, a sufficiently large
smaller row lets us apply the positive gap-interval divisibility condition. -/
theorem common_binomial_large_dvd_gapInterval {t r s k l : ℕ}
    (hk : 0 < k) (hkl : k < l) (hl : 2 * l ≤ s)
    (hsize : 4 * k * k + 3 * k + 3 ≤ s)
    (hr : r.choose k = t) (hs : s.choose l = t) :
    t ∣ (Icc (r - s - (k - 1)) (r - s + (l - 1))).lcm id := by
  have hgap := disjoint_numerator_intervals_of_large hk hkl hl hsize (hr.trans hs.symm)
  exact common_binomial_dvd_gapInterval hk (by omega) (by omega) (by omega) hgap hr hs

private theorem quadratic_width_bound_of_near_edge {s k l : ℕ}
    (hk : 0 < k) (hkl : k < l) (hs : 0 < s)
    (hlog : 256 ≤ Real.log (s : ℝ))
    (hedge : (l : ℝ) < Real.exp (Real.log (s : ℝ) ^ ((3 : ℝ) / 4))) :
    4 * k * k + 3 * k + 3 ≤ s := by
  let z := Real.log (s : ℝ)
  change 256 ≤ z at hlog
  have hz : 0 < z := by linarith
  have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
  have hQuarterPos : 0 ≤ z ^ ((1 : ℝ) / 4) := Real.rpow_nonneg hz.le _
  have hQuarterPow : (z ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = z := by
    rw [← Real.rpow_mul_natCast hz.le]
    norm_num
  have hQuarter : 4 ≤ z ^ ((1 : ℝ) / 4) := by
    by_contra! h
    have hh := pow_lt_pow_left₀ h hQuarterPos (by decide : (4 : ℕ) ≠ 0)
    rw [hQuarterPow] at hh
    norm_num at hh
    linarith
  have hProduct : z ^ ((3 : ℝ) / 4) * z ^ ((1 : ℝ) / 4) = z := by
    rw [← Real.rpow_add hz]
    norm_num
  have hExpBound : z ^ ((3 : ℝ) / 4) ≤ z / 4 := by
    have h := mul_le_mul_of_nonneg_left hQuarter (Real.rpow_nonneg hz.le ((3 : ℝ) / 4))
    rw [hProduct] at h
    linarith
  have hk' : (k : ℝ) < (l : ℝ) := by exact_mod_cast hkl
  have hSmall : (k : ℝ) < Real.exp (z / 4) :=
    (hk'.trans hedge).trans_le (Real.exp_monotone hExpBound)
  have hExpPow : Real.exp (z / 4) ^ (4 : ℕ) = s := by
    rw [← Real.exp_nat_mul, show ((4 : ℕ) : ℝ) * (z / 4) = z by norm_num; ring]
    exact Real.exp_log hs'
  have hK4 := pow_lt_pow_left₀ hSmall (Nat.cast_nonneg k) (by decide : (4 : ℕ) ≠ 0)
  rw [hExpPow] at hK4
  have hs100 : (100 : ℝ) ≤ s := calc
    100 ≤ z + 1 := by linarith
    _ ≤ Real.exp z := Real.add_one_le_exp z
    _ = (s : ℝ) := Real.exp_log hs'
  have hTen : 10 * (k : ℝ) ^ 2 ≤ s := by
    by_contra! h
    have hSq := pow_lt_pow_left₀ h hs'.le (by decide : (2 : ℕ) ≠ 0)
    have hUpper := mul_le_mul_of_nonneg_left hK4.le (by norm_num : (0 : ℝ) ≤ 100)
    have hLower := mul_le_mul_of_nonneg_right hs100 hs'.le
    nlinarith only [hSq, hUpper, hLower]
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hgoal : 4 * (k : ℝ) * k + 3 * k + 3 ≤ s := by
    nlinarith [sq_nonneg ((k : ℝ) - 1)]
  exact_mod_cast hgoal

/-- For sufficiently large near-edge rows, equality of two binomial values
forces the shared value to divide the LCM of the entire shifted gap interval. -/
theorem common_binomial_near_edge_dvd_gapInterval {t r s k l : ℕ}
    (hk : 0 < k) (hkl : k < l) (hl : 2 * l ≤ s)
    (hlog : 256 ≤ Real.log (s : ℝ))
    (hedge : (l : ℝ) < Real.exp (Real.log (s : ℝ) ^ ((3 : ℝ) / 4)))
    (hr : r.choose k = t) (hs : s.choose l = t) :
    t ∣ (Icc (r - s - (k - 1)) (r - s + (l - 1))).lcm id :=
  common_binomial_large_dvd_gapInterval hk hkl hl
    (quadratic_width_bound_of_near_edge hk hkl (by omega) hlog hedge) hr hs

private theorem distinct_floor_div_of_ordered_near_edge {t p r s k l : ℕ}
    (hp : p.Prime) (hk : 0 < k) (hkl : k < l) (hkr : 2 * k ≤ r) (hls : 2 * l ≤ s)
    (hlog : 256 ≤ Real.log (s : ℝ))
    (hedge : (l : ℝ) < Real.exp (Real.log (s : ℝ) ^ ((3 : ℝ) / 4)))
    (hr : r.choose k = t) (hs : s.choose l = t) :
    r / (p ^ t.factorization p) ≠ s / (p ^ t.factorization p) := by
  have hsep := disjoint_numerator_intervals_of_large hk hkl hls
    (quadratic_width_bound_of_near_edge hk hkl (by omega) hlog hedge) (hr.trans hs.symm)
  let q := p ^ t.factorization p
  have hremr : r % q < k := by
    change r % (p ^ t.factorization p) < k
    rw [← hr]
    exact choose_mod_primePower_lt hp hk (by omega)
  intro heq
  change r / q = s / q at heq
  have hmodr := Nat.mod_add_div r q
  rw [heq] at hmodr
  have hmods := Nat.mod_add_div s q
  omega

/-- Large near-edge representations occupy distinct positive multiples of
each exact prime power of the shared value. Consequently, a common row cap R
bounds their number by the number of such multiples up to R. -/
theorem near_edge_card_le_row_div_prime_power {t R p : ℕ} (hp : p.Prime)
    (s : Finset (ℕ × ℕ))
    (hs : ∀ rk ∈ s, rk.1 ≤ R ∧ 0 < rk.2 ∧ 2 * rk.2 ≤ rk.1 ∧ rk.1.choose rk.2 = t ∧
      256 ≤ Real.log (rk.1 : ℝ) ∧
      (rk.2 : ℝ) < Real.exp (Real.log (rk.1 : ℝ) ^ ((3 : ℝ) / 4))) :
    s.card ≤ R / (p ^ t.factorization p) := by
  let q := p ^ t.factorization p
  have hq : 0 < q := pow_pos hp.pos _
  have hcard : s.card ≤ (Icc (1 : ℕ) (R / q)).card := by
    apply card_le_card_of_injOn (fun rk : ℕ × ℕ => rk.1 / q)
    · intro rk hrk
      obtain ⟨hR, hk, hhalf, hval, _, _⟩ := hs rk hrk
      have hqr : q ≤ rk.1 := by
        change p ^ t.factorization p ≤ rk.1
        rw [← hval]
        exact Nat.pow_factorization_choose_le (by omega)
      exact mem_Icc.mpr ⟨Nat.div_pos hqr hq, Nat.div_le_div_right hR⟩
    · rintro ⟨r, k⟩ hrk ⟨u, l⟩ hul hsame
      obtain ⟨_, hk, hhalfR, hvalR, hlogR, hedgeR⟩ := hs (r, k) hrk
      obtain ⟨_, hl, hhalfU, hvalU, hlogU, hedgeU⟩ := hs (u, l) hul
      rcases lt_trichotomy k l with hlt | heq | hgt
      · exact (distinct_floor_div_of_ordered_near_edge hp hk hlt hhalfR hhalfU
          hlogU hedgeU hvalR hvalU hsame).elim
      · subst l
        exact Prod.ext (choose_row_inj hk (by omega) (by omega)
          (hvalR.trans hvalU.symm)) rfl
      · exact (distinct_floor_div_of_ordered_near_edge hp hl hgt hhalfU hhalfR
          hlogR hedgeR hvalU hvalR hsame.symm).elim
  simpa using hcard


private theorem card_le_of_row_cap {R : ℕ} (s : Finset (ℕ × ℕ))
    (hs : ∀ rk ∈ s, rk.2 ≤ rk.1 ∧ rk.1 ≤ R) : s.card ≤ (R + 1) ^ 2 := by
  have hsub : s ⊆ range (R + 1) ×ˢ range (R + 1) := by
    intro rk hrk
    obtain ⟨hk, hr⟩ := hs rk hrk
    exact mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩
  simpa [pow_two] using card_le_card hsub

-- Matomäki, Radziwiłł, Shao, Tao, and Teräväinen, arXiv:2106.03335,
-- Theorem 1.3 with epsilon = 1/12, with the finitely many small n absorbed into C.
def H1 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, 2 ≤ n → ∀ s : Finset (ℕ × ℕ),
    (∀ rk ∈ s, rk.1 ≤ n ∧ 3 ≤ rk.2 ∧ 2 * rk.2 ≤ rk.1 ∧
      rk.1.choose rk.2 = n ∧
      Real.exp (Real.log (rk.1 : ℝ) ^ ((3 : ℝ) / 4)) ≤ (rk.2 : ℝ)) →
    s.card ≤ C

-- Small rows, large prime-power factors, and families whose largest row is
-- within a factor four of a prime power are bounded unconditionally.
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, 2 ≤ n →
    (∀ p : ℕ, (p ^ n.factorization p) ^ 4 < n) →
    ∀ s : Finset (ℕ × ℕ),
    (∀ p : ℕ, p.Prime → 4 * p ^ n.factorization p < s.sup Prod.fst) →
    (∀ rk ∈ s, rk.1 ≤ n ∧ 3 ≤ rk.2 ∧ 2 * rk.2 ≤ rk.1 ∧ rk.1.choose rk.2 = n ∧
      256 ≤ Real.log (rk.1 : ℝ) ∧
      (rk.2 : ℝ) < Real.exp (Real.log (rk.1 : ℝ) ^ ((3 : ℝ) / 4))) →
    (∀ x ∈ s, ∀ y ∈ s, x.2 < y.2 →
      n ∣ (Icc (x.1 - y.1 - (x.2 - 1)) (x.1 - y.1 + (y.2 - 1))).lcm id) →
    s.card ≤ C

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a003016.main := by
  classical
  rintro ⟨C₁, h₁⟩ ⟨C₂, h₂⟩
  obtain ⟨M, hM⟩ := exists_nat_ge (Real.exp 256)
  let T : ℕ := (2 ^ (4 + 1) * (4 + 1).factorial + 2 * (4 + 1)) ^ 4
  let C := C₁ + C₂ + (T + 1) ^ 2 + (M + 1) ^ 2 + 4
  refine ⟨max 4 (2 * (2 + C)), fun n => ?_⟩
  by_cases hn : 2 ≤ n
  · refine (card_le_of_deep_left_bound (C := C) hn ?_).trans (le_max_right _ _)
    intro s hs
    by_cases hT : T < n
    · by_cases hpowers : ∀ p : ℕ, (p ^ n.factorization p) ^ 4 < n
      · let interior (rk : ℕ × ℕ) :=
          Real.exp (Real.log (rk.1 : ℝ) ^ ((3 : ℝ) / 4)) ≤ (rk.2 : ℝ)
        let edge := s.filter fun rk => ¬ interior rk
        let largeRow (rk : ℕ × ℕ) := 256 ≤ Real.log (rk.1 : ℝ)
        let large := edge.filter largeRow
        have hInterior : (s.filter interior).card ≤ C₁ := h₁ n hn _ (by
          intro rk hrk
          obtain ⟨hm, hc⟩ := mem_filter.mp hrk
          obtain ⟨hr, hk, hhalf, hv⟩ := hs rk hm
          exact ⟨hr, hk, hhalf, hv, hc⟩)
        have hSmall : (edge.filter fun rk => ¬ largeRow rk).card ≤ (M + 1) ^ 2 := by
          apply card_le_of_row_cap
          intro rk hrk
          obtain ⟨hm, hlog⟩ := mem_filter.mp hrk
          obtain ⟨hs', _⟩ := mem_filter.mp hm
          obtain ⟨_, hk, hhalf, _⟩ := hs rk hs'
          have hr0 : 0 < (rk.1 : ℝ) := by exact_mod_cast (show 0 < rk.1 by omega)
          have hr : (rk.1 : ℝ) ≤ M := by
            calc
              (rk.1 : ℝ) = Real.exp (Real.log (rk.1 : ℝ)) := (Real.exp_log hr0).symm
              _ ≤ Real.exp 256 := Real.exp_monotone (le_of_lt (lt_of_not_ge hlog))
              _ ≤ M := hM
          exact ⟨by omega, by exact_mod_cast hr⟩
        have hLargeRow : ∀ rk ∈ large,
            rk.1 ≤ n ∧ 3 ≤ rk.2 ∧ 2 * rk.2 ≤ rk.1 ∧ rk.1.choose rk.2 = n ∧
              256 ≤ Real.log (rk.1 : ℝ) ∧
              (rk.2 : ℝ) < Real.exp (Real.log (rk.1 : ℝ) ^ ((3 : ℝ) / 4)) := by
          intro rk hrk
          obtain ⟨hm, hlog⟩ := mem_filter.mp hrk
          obtain ⟨hs', hedge⟩ := mem_filter.mp hm
          obtain ⟨hr, hk, hhalf, hv⟩ := hs rk hs'
          exact ⟨hr, hk, hhalf, hv, hlog, lt_of_not_ge hedge⟩
        have hLarge : large.card ≤ C₂ + 4 := by
          by_cases hcap : ∀ p : ℕ, p.Prime → 4 * p ^ n.factorization p < large.sup Prod.fst
          · have hgap : ∀ x ∈ large, ∀ y ∈ large, x.2 < y.2 →
                n ∣ (Icc (x.1 - y.1 - (x.2 - 1)) (x.1 - y.1 + (y.2 - 1))).lcm id := by
              intro x hx y hy hxy
              obtain ⟨_, hxk, _, hxv, _, _⟩ := hLargeRow x hx
              obtain ⟨_, _, hyhalf, hyv, hylog, hyedge⟩ := hLargeRow y hy
              exact common_binomial_near_edge_dvd_gapInterval
                (by omega) hxy hyhalf hylog hyedge hxv hyv
            exact (h₂ n hn hpowers large hcap hLargeRow hgap).trans (by omega)
          · push Not at hcap
            obtain ⟨p, hp, hcap⟩ := hcap
            have hcount := near_edge_card_le_row_div_prime_power
              (R := large.sup Prod.fst) hp large (by
                intro rk hrk
                obtain ⟨_, hk, hh, hv, hlog, hedge⟩ := hLargeRow rk hrk
                exact ⟨le_sup hrk, by omega, hh, hv, hlog, hedge⟩)
            have hqpos : 0 < p ^ n.factorization p := pow_pos hp.pos _
            have hle : large.card ≤ 4 := calc
              large.card ≤ large.sup Prod.fst / (p ^ n.factorization p) := hcount
              _ ≤ (4 * p ^ n.factorization p) / (p ^ n.factorization p) :=
                Nat.div_le_div_right hcap
              _ = 4 := Nat.mul_div_cancel _ hqpos
            omega
        have hsum := s.card_filter_add_card_filter_not interior
        have hsumEdge := edge.card_filter_add_card_filter_not largeRow
        change (s.filter interior).card + edge.card = s.card at hsum
        change large.card + (edge.filter fun rk => ¬ largeRow rk).card = edge.card at hsumEdge
        dsimp [C]
        omega
      · obtain ⟨p, hp⟩ := not_forall.mp hpowers
        have hcount : s.card ≤ 4 := by
          apply card_le_of_column_cap
          intro rk hrk
          obtain ⟨_, hk, hhalf, hv⟩ := hs rk hrk
          exact ⟨by omega, by omega, hv,
            left_column_le_of_large_prime_power (p := p) hT (le_of_not_gt hp) hhalf hv⟩
        dsimp [C]
        omega
    · have hcount : s.card ≤ (T + 1) ^ 2 := by
        apply card_le_of_row_cap
        intro rk hrk
        obtain ⟨hr, _, hhalf, _⟩ := hs rk hrk
        exact ⟨by omega, by omega⟩
      dsimp [C]
      omega
  · have hsmall : n = 0 ∨ n = 1 := by omega
    have hbound : OMA.S_oeis_a003016.a n ≤ 4 := by
      rcases hsmall with rfl | rfl <;> decide
    exact hbound.trans (le_max_left _ _)

end OMA.R_oeis_a003016_R1
