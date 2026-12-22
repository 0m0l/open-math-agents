import OMAReductions.R_oeis_a337648_R1_H2_R1

-- Step oeis-a337648.R1.H2.R1.H1: every odd prime divides some term of A336957.

open OMA.S_oeis_a337648

private noncomputable def nextPrime (b : ℕ) : ℕ :=
  Classical.choose (Nat.exists_infinite_primes (b + 1))

private lemma nextPrime_gt (b : ℕ) : b < nextPrime b := by
  have h := (Classical.choose_spec (Nat.exists_infinite_primes (b + 1))).1
  dsimp only [nextPrime]
  omega

private lemma nextPrime_prime (b : ℕ) : (nextPrime b).Prime :=
  (Classical.choose_spec (Nat.exists_infinite_primes (b + 1))).2

private noncomputable def primeChain (start : ℕ) : ℕ → ℕ
  | 0 => nextPrime start
  | t + 1 => nextPrime (primeChain start t)

private lemma primeChain_prime (start t : ℕ) : (primeChain start t).Prime := by
  cases t with
  | zero => exact nextPrime_prime start
  | succ t => exact nextPrime_prime (primeChain start t)

private lemma primeChain_gt_start (start t : ℕ) : start < primeChain start t := by
  induction t with
  | zero => exact nextPrime_gt start
  | succ t ih => exact ih.trans (nextPrime_gt (primeChain start t))

private lemma primeChain_strictMono (start : ℕ) : StrictMono (primeChain start) :=
  strictMono_nat_of_lt_succ fun t => nextPrime_gt (primeChain start t)

private lemma prime_coprime_of_lt {p a : ℕ} (hp : p.Prime) (ha : 0 < a) (hlt : a < p) :
    Nat.Coprime p a :=
  hp.coprime_iff_not_dvd.mpr fun h => by
    have := Nat.le_of_dvd ha h
    omega

private noncomputable def initSeq : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 2 * primeChain 2 0
  | n + 4 => primeChain 2 n * primeChain 2 (n + 1)

private lemma initSeq_pos {n : ℕ} (hn : 1 ≤ n) : 0 < initSeq n := by
  rcases n with _ | _ | _ | _ | k <;> simp only [initSeq]
  · omega
  · decide
  · decide
  · have := (primeChain_prime 2 0).pos; omega
  · exact Nat.mul_pos (primeChain_prime 2 k).pos (primeChain_prime 2 (k + 1)).pos

private lemma initSeq_lt_succ {n : ℕ} (hn : 1 ≤ n) : initSeq n < initSeq (n + 1) := by
  rcases n with _ | _ | _ | _ | k
  · omega
  · decide
  · have h := primeChain_gt_start 2 0; simp only [initSeq]; omega
  · have h0 := primeChain_gt_start 2 0
    have h1 := primeChain_strictMono 2 (Nat.zero_lt_one)
    simp only [initSeq]
    nlinarith
  · have h1 := primeChain_strictMono 2 (Nat.lt_succ_self (k + 1))
    have h2 := (primeChain_prime 2 (k + 1)).pos
    simp only [initSeq]
    exact Nat.mul_lt_mul_of_pos_right (primeChain_strictMono 2 (Nat.lt_succ_self k)) h2 |>.trans_le
      (Nat.mul_le_mul_left _ h1.le)

private lemma initSeq_strictMonoOn : StrictMonoOn initSeq {n | 1 ≤ n} := by
  intro a ha b _ hab
  have hstep : ∀ d, initSeq a < initSeq (a + d + 1) := by
    intro d
    induction d with
    | zero => exact initSeq_lt_succ ha
    | succ d ih => exact ih.trans (initSeq_lt_succ (by omega))
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
  simpa [Nat.add_assoc] using hstep d

private lemma initSeq_valid : Valid initSeq := by
  refine ⟨fun n hn => initSeq_pos hn, initSeq_strictMonoOn.injOn, ?_⟩
  intro n hn
  rcases n with _ | _ | _ | _ | _ | k
  · omega
  · omega
  · omega
  · simp only [initSeq]
    refine ⟨?_, Nat.gcd_one_right _⟩
    have h2 : (2 : ℕ) ∣ 2 * primeChain 2 0 := dvd_mul_right 2 _
    have h2' : (2 : ℕ) ∣ Nat.gcd (2 * primeChain 2 0) 2 := Nat.dvd_gcd h2 dvd_rfl
    exact Nat.lt_of_lt_of_le (by decide) (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by decide)) h2')
  · simp only [initSeq]
    refine ⟨?_, ?_⟩
    · have hp := primeChain_prime 2 0
      have hd : primeChain 2 0 ∣ Nat.gcd (primeChain 2 0 * primeChain 2 1) (2 * primeChain 2 0) :=
        Nat.dvd_gcd (dvd_mul_right _ _) (dvd_mul_left _ _)
      have hpos := Nat.gcd_pos_of_pos_left (2 * primeChain 2 0)
        (Nat.mul_pos hp.pos (primeChain_prime 2 1).pos)
      exact lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd hpos hd)
    · have h0 := primeChain_gt_start 2 0
      have h1 := primeChain_gt_start 2 1
      exact (prime_coprime_of_lt (primeChain_prime 2 0) (by decide) h0).mul_left
        (prime_coprime_of_lt (primeChain_prime 2 1) (by decide) h1)
  · simp only [initSeq]
    refine ⟨?_, ?_⟩
    · have hp := primeChain_prime 2 (k + 1)
      have hd : primeChain 2 (k + 1) ∣
          Nat.gcd (primeChain 2 (k + 1) * primeChain 2 (k + 2)) (primeChain 2 k * primeChain 2 (k + 1)) :=
        Nat.dvd_gcd (dvd_mul_right _ _) (dvd_mul_left _ _)
      have hpos := Nat.gcd_pos_of_pos_left (primeChain 2 k * primeChain 2 (k + 1))
        (Nat.mul_pos hp.pos (primeChain_prime 2 (k + 2)).pos)
      exact lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd hpos hd)
    · cases k with
      | zero =>
        have hp1 := primeChain_prime 2 1
        have hp2 := primeChain_prime 2 2
        have h10 := primeChain_strictMono 2 (by omega : 0 < 1)
        have h20 := primeChain_strictMono 2 (by omega : 0 < 2)
        have h2p := prime_coprime_of_lt hp1 (by decide) (primeChain_gt_start 2 1)
        have h2q := prime_coprime_of_lt hp2 (by decide) (primeChain_gt_start 2 2)
        have h0p := prime_coprime_of_lt hp1 (primeChain_prime 2 0).pos h10
        have h0q := prime_coprime_of_lt hp2 (primeChain_prime 2 0).pos h20
        exact (h2p.mul_right h0p).mul_left (h2q.mul_right h0q)
      | succ k' =>
        have hp1 := primeChain_prime 2 (k' + 2)
        have hp2 := primeChain_prime 2 (k' + 3)
        have pos0 := (primeChain_prime 2 k').pos
        have pos1 := (primeChain_prime 2 (k' + 1)).pos
        have c1a := prime_coprime_of_lt hp1 pos0 (primeChain_strictMono 2 (by omega))
        have c1b := prime_coprime_of_lt hp1 pos1 (primeChain_strictMono 2 (by omega))
        have c2a := prime_coprime_of_lt hp2 pos0 (primeChain_strictMono 2 (by omega))
        have c2b := prime_coprime_of_lt hp2 pos1 (primeChain_strictMono 2 (by omega))
        exact (c1a.mul_right c1b).mul_left (c2a.mul_right c2b)

private lemma terms_length (k : ℕ) : (terms k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

private lemma terms_getD_succ_last (k : ℕ) :
    (terms (k + 1)).getD k 0 = sInf {m : ℕ | Extendable (terms k ++ [m])} := by
  rw [terms, List.getD_eq_getElem?_getD, List.getElem?_append_right]
  · simp [terms_length k]
  · simp [terms_length k]

private lemma terms_getD_le {k m i : ℕ} (hkm : k ≤ m) (hi : i < k) :
    (terms m).getD i 0 = (terms k).getD i 0 := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases heq : k = m + 1
    · subst heq; rfl
    · have hkm' : k ≤ m := by omega
      rw [terms, List.getD_eq_getElem?_getD, List.getElem?_append_left]
      · exact ih hkm'
      · rw [terms_length]; omega

private lemma terms_getD_eq_A336957 {k i : ℕ} (hi : i < k) :
    (terms k).getD i 0 = A336957 (i + 1) := by
  rw [A336957, show i + 1 - 1 = i by omega]
  exact terms_getD_le (Nat.succ_le_of_lt hi) (Nat.lt_succ_self i)

private lemma A336957_succ_eq_sInf (k : ℕ) :
    A336957 (k + 1) = sInf {m : ℕ | Extendable (terms k ++ [m])} := by
  rw [A336957, show k + 1 - 1 = k by omega, terms_getD_succ_last]

private lemma terms_extendable (k : ℕ) : Extendable (terms k) := by
  induction k with
  | zero =>
    refine ⟨initSeq, initSeq_valid, ?_⟩
    intro i hi
    simp [terms] at hi
  | succ k ih =>
    obtain ⟨f, hf_valid, hf_eq⟩ := ih
    have hne : {m : ℕ | Extendable (terms k ++ [m])}.Nonempty := by
      refine ⟨f (k + 1), f, hf_valid, ?_⟩
      intro i hi
      rw [List.length_append, List.length_singleton, terms_length] at hi
      by_cases hik : i < k
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [terms_length]; exact hik)]
        exact hf_eq i (by rw [terms_length]; exact hik)
      · have hik_eq : i = k := by omega
        subst hik_eq
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [terms_length])]
        simp [terms_length]
    rw [terms]
    exact Nat.sInf_mem hne

private lemma A336957_valid : Valid A336957 := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨f, hf_valid, hf_eq⟩ := terms_extendable n
    have hfn : f n = A336957 n := by
      have := hf_eq (n - 1) (by rw [terms_length]; omega)
      rw [terms_getD_eq_A336957 (by omega), show n - 1 + 1 = n by omega] at this
      exact this
    rw [← hfn]
    exact hf_valid.1 n hn
  · intro i hi j hj hij
    have hi1 : 1 ≤ i := hi
    have hj1 : 1 ≤ j := hj
    obtain ⟨f, hf_valid, hf_eq⟩ := terms_extendable (max i j)
    have hfi : f i = A336957 i := by
      have := hf_eq (i - 1) (by rw [terms_length]; omega)
      rw [terms_getD_eq_A336957 (by omega), show i - 1 + 1 = i by omega] at this
      exact this
    have hfj : f j = A336957 j := by
      have := hf_eq (j - 1) (by rw [terms_length]; omega)
      rw [terms_getD_eq_A336957 (by omega), show j - 1 + 1 = j by omega] at this
      exact this
    exact hf_valid.2.1 hi hj (by rw [hfi, hfj]; exact hij)
  · intro n hn
    obtain ⟨f, hf_valid, hf_eq⟩ := terms_extendable n
    have hfn : f n = A336957 n := by
      have := hf_eq (n - 1) (by rw [terms_length]; omega)
      rw [terms_getD_eq_A336957 (by omega), show n - 1 + 1 = n by omega] at this
      exact this
    have hfn1 : f (n - 1) = A336957 (n - 1) := by
      have := hf_eq (n - 2) (by rw [terms_length]; omega)
      rw [terms_getD_eq_A336957 (by omega), show n - 2 + 1 = n - 1 by omega] at this
      exact this
    have hfn2 : f (n - 2) = A336957 (n - 2) := by
      have := hf_eq (n - 3) (by rw [terms_length]; omega)
      rw [terms_getD_eq_A336957 (by omega), show n - 3 + 1 = n - 2 by omega] at this
      exact this
    rw [← hfn, ← hfn1, ← hfn2]
    exact hf_valid.2.2 n hn

private lemma A336957_one : A336957 1 = 1 := by
  have hge : 1 ≤ A336957 1 := A336957_valid.1 1 le_rfl
  have hmem : Extendable (terms 0 ++ [1]) := by
    refine ⟨initSeq, initSeq_valid, ?_⟩
    intro i hi
    simp only [terms, List.nil_append, List.length_singleton] at hi
    have hi0 : i = 0 := by omega
    subst hi0
    rfl
  have hle : A336957 1 ≤ 1 := by
    rw [A336957_succ_eq_sInf]
    exact Nat.sInf_le hmem
  omega

private lemma A336957_two : A336957 2 = 2 := by
  have hge1 : 1 ≤ A336957 2 := A336957_valid.1 2 (by omega)
  have hne1 : A336957 2 ≠ 1 := by
    intro h
    have heq := A336957_valid.2.1 (by omega : 1 ≤ 2) (by omega : 1 ≤ 1) (h.trans A336957_one.symm)
    omega
  have hmem : Extendable (terms 1 ++ [2]) := by
    refine ⟨initSeq, initSeq_valid, ?_⟩
    intro i hi
    rw [List.length_append, List.length_singleton, terms_length] at hi
    rcases i with _ | _ | k
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [terms_length]; omega),
        ← List.getD_eq_getElem?_getD, terms_getD_eq_A336957 (by omega : 0 < 1), A336957_one]
      rfl
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [terms_length])]
      simp [terms_length, initSeq]
    · omega
  have hle : A336957 2 ≤ 2 := by
    rw [A336957_succ_eq_sInf]
    exact Nat.sInf_le hmem
  omega

private lemma A336957_has_new_prime (k : ℕ) (hk : 1 ≤ k) :
    ∃ q : ℕ, q.Prime ∧ q ∣ A336957 (k + 1) ∧ ¬ q ∣ A336957 k := by
  obtain ⟨f, hf_valid, hf_eq⟩ := terms_extendable (k + 1)
  have hfk : f k = A336957 k := by
    have := hf_eq (k - 1) (by rw [terms_length]; omega)
    rw [terms_getD_eq_A336957 (by omega), show k - 1 + 1 = k by omega] at this
    exact this
  have hfk1 : f (k + 1) = A336957 (k + 1) := by
    have := hf_eq k (by rw [terms_length]; omega)
    rw [terms_getD_eq_A336957 (by omega)] at this
    exact this
  have hstep := hf_valid.2.2 (k + 2) (by omega)
  have hgcd_gt : 1 < Nat.gcd (f (k + 2)) (f (k + 1)) := by
    simpa [Nat.add_sub_cancel] using hstep.1
  have hgcd_eq : Nat.gcd (f (k + 2)) (f k) = 1 := by
    simpa [show k + 2 - 2 = k by omega] using hstep.2
  set g := Nat.gcd (f (k + 2)) (f (k + 1))
  have hg_ne1 : g ≠ 1 := by omega
  obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hg_ne1
  refine ⟨q, hq_prime, ?_, ?_⟩
  · rw [← hfk1]
    exact hq_dvd.trans (Nat.gcd_dvd_right _ _)
  · intro hdvd
    rw [← hfk] at hdvd
    have hq_f2 : q ∣ f (k + 2) := hq_dvd.trans (Nat.gcd_dvd_left _ _)
    have hq_gcd : q ∣ Nat.gcd (f (k + 2)) (f k) := Nat.dvd_gcd hq_f2 hdvd
    rw [hgcd_eq] at hq_gcd
    exact hq_prime.not_dvd_one hq_gcd

private lemma A336957_le_candidate {k m q : ℕ} (hk : 2 ≤ k) (hm_pos : 0 < m)
    (hm_unused : ∀ j, 1 ≤ j → j ≤ k → A336957 j ≠ m)
    (hm_gcd1 : 1 < Nat.gcd m (A336957 k))
    (hm_gcd2 : Nat.gcd m (A336957 (k - 1)) = 1)
    (hq_prime : q.Prime) (hq_m : q ∣ m) (hq_k : ¬ q ∣ A336957 k) :
    A336957 (k + 1) ≤ m := by
  rw [A336957_succ_eq_sInf]
  apply Nat.sInf_le
  let M : ℕ := max m ((Finset.Icc 1 k).sup A336957)
  let P := primeChain M
  let g : ℕ → ℕ := fun i =>
    if i ≤ k then A336957 i
    else if i = k + 1 then m
    else if i = k + 2 then q * P 0
    else P (i - (k + 3)) * P (i - (k + 2))
  have hA_le_M : ∀ j, 1 ≤ j → j ≤ k → A336957 j ≤ M := fun j hj1 hjk =>
    le_trans (Finset.le_sup (Finset.mem_Icc.mpr ⟨hj1, hjk⟩)) (le_max_right _ _)
  have hm_le_M : m ≤ M := le_max_left _ _
  have hq_le_M : q ≤ M := (Nat.le_of_dvd hm_pos hq_m).trans hm_le_M
  have hP_prime : ∀ t, (P t).Prime := primeChain_prime M
  have hP_gt_M : ∀ t, M < P t := primeChain_gt_start M
  have hP_mono : StrictMono P := primeChain_strictMono M
  have hq_lt_P : ∀ t, q < P t := fun t => hq_le_M.trans_lt (hP_gt_M t)
  have hm_lt_P : ∀ t, m < P t := fun t => hm_le_M.trans_lt (hP_gt_M t)
  have hg_pos : ∀ i, 1 ≤ i → 0 < g i := by
    intro i hi
    simp only [g]
    split_ifs with h1 h2 h3
    · exact A336957_valid.1 i hi
    · exact hm_pos
    · exact Nat.mul_pos hq_prime.pos (hP_prime 0).pos
    · exact Nat.mul_pos (hP_prime _).pos (hP_prime _).pos
  have hg_gt_M : ∀ i, k + 2 ≤ i → M < g i := by
    intro i hi
    simp only [g]
    split_ifs with h1 h2 h3
    · omega
    · omega
    · have := hP_gt_M 0
      have := hq_prime.two_le
      nlinarith
    · have := hP_gt_M (i - (k + 3))
      have := (hP_prime (i - (k + 2))).two_le
      nlinarith
  have hg_mono_tail : ∀ a b, k + 2 ≤ a → a < b → g a < g b := by
    intro a b ha hab
    have hstep : ∀ c, k + 2 ≤ c → g c < g (c + 1) := by
      intro c hc
      by_cases hc2 : c = k + 2
      · subst hc2
        simp only [g, if_neg (by omega : ¬ k + 2 ≤ k), if_neg (by omega : k + 2 ≠ k + 1),
          if_neg (by omega : ¬ k + 2 + 1 ≤ k), if_neg (by omega : k + 2 + 1 ≠ k + 1),
          if_neg (by omega : k + 2 + 1 ≠ k + 2)]
        have hqP1 : q < P 1 := hq_lt_P 1
        have hP0pos : 0 < P 0 := (hP_prime 0).pos
        rw [show k + 2 + 1 - (k + 3) = 0 by omega, show k + 2 + 1 - (k + 2) = 1 by omega]
        simp only [↓reduceIte]
        exact (Nat.mul_lt_mul_of_pos_right hqP1 hP0pos).trans_eq (Nat.mul_comm _ _)
      · simp only [g, if_neg (by omega : ¬ c ≤ k), if_neg (by omega : c ≠ k + 1), if_neg hc2,
          if_neg (by omega : ¬ c + 1 ≤ k), if_neg (by omega : c + 1 ≠ k + 1),
          if_neg (by omega : c + 1 ≠ k + 2)]
        have heq1 : c + 1 - (k + 3) = c - (k + 2) := by omega
        have heq2 : c + 1 - (k + 2) = c - (k + 2) + 1 := by omega
        have hlt1 : P (c - (k + 3)) < P (c - (k + 2)) := hP_mono (by omega)
        have hlt2 : P (c - (k + 2)) < P (c - (k + 2) + 1) := hP_mono (by omega)
        have hppos : 0 < P (c - (k + 2)) := (hP_prime _).pos
        rw [heq1, heq2]
        exact (Nat.mul_lt_mul_of_pos_right hlt1 hppos).trans
          (Nat.mul_lt_mul_of_pos_left hlt2 hppos)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
    induction d with
    | zero => simpa using hstep a ha
    | succ d ih =>
      have h1 := ih (by omega)
      have h2 := hstep (a + d + 1) (by omega)
      simpa [Nat.add_assoc] using h1.trans h2
  have hg_inj : Set.InjOn g {i | 1 ≤ i} := by
    have hlt_contra : ∀ x y, 1 ≤ x → 1 ≤ y → g x = g y → x < y → False := by
      intro x y hx hy heq hlt
      by_cases hy1 : y ≤ k
      · have hx1 : x ≤ k := by omega
        simp only [g, if_pos hx1, if_pos hy1] at heq
        exact hlt.ne (A336957_valid.2.1 hx hy heq)
      · by_cases hy2 : y = k + 1
        · subst hy2
          have hx1 : x ≤ k := by omega
          simp only [g, if_pos hx1, if_neg (by omega : ¬ k + 1 ≤ k), ↓reduceIte] at heq
          exact hm_unused x hx hx1 heq
        · have hy3 : k + 2 ≤ y := by omega
          by_cases hx3 : k + 2 ≤ x
          · exact absurd heq (hg_mono_tail x y hx3 hlt).ne
          · have hgx : g x ≤ M := by
              simp only [g]
              split_ifs with h1 h2
              · exact hA_le_M x hx h1
              · exact hm_le_M
              · omega
              · omega
            have hgy : M < g y := hg_gt_M y hy3
            omega
    intro a ha b hb heq
    rcases lt_trichotomy a b with hlt | rfl | hlt
    · exact False.elim (hlt_contra a b ha hb heq hlt)
    · rfl
    · exact False.elim (hlt_contra b a hb ha heq.symm hlt)
  refine ⟨g, ⟨hg_pos, hg_inj, ?_⟩, ?_⟩
  · intro i hi
    by_cases h1 : i ≤ k
    · have hi1 : i - 1 ≤ k := by omega
      have hi2 : i - 2 ≤ k := by omega
      simp only [g, if_pos h1, if_pos hi1, if_pos hi2]
      exact A336957_valid.2.2 i hi
    · by_cases h2 : i = k + 1
      · subst h2
        simp only [g, if_neg (by omega : ¬ k + 1 ≤ k),
          if_pos (by omega : k + 1 - 1 ≤ k), if_pos (by omega : k + 1 - 2 ≤ k)]
        rw [show k + 1 - 1 = k by omega]
        exact ⟨hm_gcd1, hm_gcd2⟩
      · by_cases h3 : i = k + 2
        · subst h3
          simp only [g, if_neg (by omega : ¬ k + 2 ≤ k), if_neg (by omega : k + 2 ≠ k + 1),
            if_neg (by omega : ¬ k + 2 - 1 ≤ k), if_pos (by omega : k + 2 - 1 = k + 1),
            if_pos (by omega : k + 2 - 2 ≤ k)]
          rw [show k + 2 - 2 = k by omega]
          refine ⟨?_, ?_⟩
          · have hd : q ∣ Nat.gcd (q * P 0) m := Nat.dvd_gcd (dvd_mul_right _ _) hq_m
            have hpos := Nat.gcd_pos_of_pos_right (q * P 0) hm_pos
            exact lt_of_lt_of_le hq_prime.one_lt (Nat.le_of_dvd hpos hd)
          · have hAk_pos := A336957_valid.1 k (by omega)
            have hAk_lt := (hA_le_M k (by omega) le_rfl).trans_lt (hP_gt_M 0)
            have cq : Nat.Coprime q (A336957 k) := hq_prime.coprime_iff_not_dvd.mpr hq_k
            have cP : Nat.Coprime (P 0) (A336957 k) :=
              prime_coprime_of_lt (hP_prime 0) hAk_pos hAk_lt
            exact cq.mul_left cP
        · by_cases h4 : i = k + 3
          · subst h4
            simp only [g, if_neg (by omega : ¬ k + 3 ≤ k), if_neg (by omega : k + 3 ≠ k + 1),
              if_neg (by omega : k + 3 ≠ k + 2),
              if_neg (by omega : ¬ k + 3 - 1 ≤ k), if_neg (by omega : k + 3 - 1 ≠ k + 1),
              if_pos (by omega : k + 3 - 1 = k + 2),
              if_neg (by omega : ¬ k + 3 - 2 ≤ k), if_pos (by omega : k + 3 - 2 = k + 1)]
            rw [show k + 3 - (k + 3) = 0 by omega, show k + 3 - (k + 2) = 1 by omega]
            refine ⟨?_, ?_⟩
            · have hd : P 0 ∣ Nat.gcd (P 0 * P 1) (q * P 0) :=
                Nat.dvd_gcd (dvd_mul_right _ _) (dvd_mul_left _ _)
              have hpos := Nat.gcd_pos_of_pos_left (q * P 0)
                (Nat.mul_pos (hP_prime 0).pos (hP_prime 1).pos)
              exact lt_of_lt_of_le (hP_prime 0).one_lt (Nat.le_of_dvd hpos hd)
            · exact (prime_coprime_of_lt (hP_prime 0) hm_pos (hm_lt_P 0)).mul_left
                (prime_coprime_of_lt (hP_prime 1) hm_pos (hm_lt_P 1))
          · have hi4 : k + 4 ≤ i := by omega
            have hi1_ge : k + 3 ≤ i - 1 := by omega
            have hi2_ge : k + 2 ≤ i - 2 := by omega
            simp only [g, if_neg (by omega : ¬ i ≤ k), if_neg (by omega : i ≠ k + 1),
              if_neg (by omega : i ≠ k + 2),
              if_neg (by omega : ¬ i - 1 ≤ k), if_neg (by omega : i - 1 ≠ k + 1),
              if_neg (by omega : i - 1 ≠ k + 2)]
            have heq1 : i - 1 - (k + 2) = i - (k + 3) := by omega
            refine ⟨?_, ?_⟩
            · have hd : P (i - (k + 3)) ∣
                  Nat.gcd (P (i - (k + 3)) * P (i - (k + 2))) (P (i - 1 - (k + 3)) * P (i - 1 - (k + 2))) := by
                rw [heq1]
                exact Nat.dvd_gcd (dvd_mul_right _ _) (dvd_mul_left _ _)
              have hpos := Nat.gcd_pos_of_pos_left (P (i - 1 - (k + 3)) * P (i - 1 - (k + 2)))
                (Nat.mul_pos (hP_prime (i - (k + 3))).pos (hP_prime (i - (k + 2))).pos)
              exact lt_of_lt_of_le (hP_prime (i - (k + 3))).one_lt (Nat.le_of_dvd hpos hd)
            · by_cases h5 : i - 2 = k + 2
              · simp only [if_neg (by omega : ¬ i - 2 ≤ k), if_neg (by omega : i - 2 ≠ k + 1),
                  if_pos h5]
                have hlt1 : q < P (i - (k + 3)) := hq_lt_P _
                have hlt2 : q < P (i - (k + 2)) := hq_lt_P _
                have hlt3 : P 0 < P (i - (k + 3)) := hP_mono (by omega)
                have hlt4 : P 0 < P (i - (k + 2)) := hP_mono (by omega)
                have c1 := (prime_coprime_of_lt (hP_prime (i - (k + 3))) hq_prime.pos hlt1).mul_right
                  (prime_coprime_of_lt (hP_prime (i - (k + 3))) (hP_prime 0).pos hlt3)
                have c2 := (prime_coprime_of_lt (hP_prime (i - (k + 2))) hq_prime.pos hlt2).mul_right
                  (prime_coprime_of_lt (hP_prime (i - (k + 2))) (hP_prime 0).pos hlt4)
                exact c1.mul_left c2
              · have hi2_ge3 : k + 3 ≤ i - 2 := by omega
                simp only [if_neg (by omega : ¬ i - 2 ≤ k), if_neg (by omega : i - 2 ≠ k + 1),
                  if_neg h5]
                have posA := (hP_prime (i - 2 - (k + 3))).pos
                have posB := (hP_prime (i - 2 - (k + 2))).pos
                have c1 := (prime_coprime_of_lt (hP_prime (i - (k + 3))) posA (hP_mono (by omega))).mul_right
                  (prime_coprime_of_lt (hP_prime (i - (k + 3))) posB (hP_mono (by omega)))
                have c2 := (prime_coprime_of_lt (hP_prime (i - (k + 2))) posA (hP_mono (by omega))).mul_right
                  (prime_coprime_of_lt (hP_prime (i - (k + 2))) posB (hP_mono (by omega)))
                exact c1.mul_left c2
  · intro i hi
    rw [List.length_append, List.length_singleton, terms_length] at hi
    by_cases hik : i < k
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [terms_length]; exact hik),
        ← List.getD_eq_getElem?_getD, terms_getD_eq_A336957 hik]
      simp only [g, if_pos (by omega : i + 1 ≤ k)]
    · have hik_eq : i = k := by omega
      rw [hik_eq, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [terms_length])]
      simp only [terms_length, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      simp only [g, if_neg (by omega : ¬ k + 1 ≤ k), ↓reduceIte]

private lemma exists_infinite_bounded_contradiction {B : ℕ}
    (hinf : ∀ N, ∃ n, N ≤ n ∧ A336957 n ≤ B) : False := by
  have h_inf : Set.Infinite {n : ℕ | 1 ≤ n ∧ A336957 n ≤ B} := by
    rw [Set.infinite_iff_exists_gt]
    intro a
    obtain ⟨n, hn_ge, hn_le⟩ := hinf (a + 1)
    exact ⟨n, ⟨by omega, hn_le⟩, by omega⟩
  have h_inj : Set.InjOn A336957 {n : ℕ | 1 ≤ n ∧ A336957 n ≤ B} :=
    A336957_valid.2.1.mono fun n hn => hn.1
  have h_img : A336957 '' {n : ℕ | 1 ≤ n ∧ A336957 n ≤ B} ⊆ (Finset.Icc 0 B : Set ℕ) := by
    rintro y ⟨n, hn, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_Icc]
    exact ⟨Nat.zero_le _, hn.2⟩
  exact h_inf (((Finset.finite_toSet _).subset h_img).of_finite_image h_inj)

theorem OMA.solution : OMA.R_oeis_a337648_R1_H2_R1.H1 := by
  intro p hp hne2
  suffices hex : ∃ i, 3 ≤ i ∧ p ∣ A336957 i by
    classical
    let i := Nat.find hex
    have hi : 3 ≤ i ∧ p ∣ A336957 i := Nat.find_spec hex
    refine ⟨i, hi.1, hi.2, ?_⟩
    intro j hj1 hji
    rcases (by omega : j = 1 ∨ j = 2 ∨ 3 ≤ j) with rfl | rfl | hj3
    · rw [A336957_one]; exact hp.not_dvd_one
    · rw [A336957_two]
      intro hdvd
      exact hne2 ((Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hp.ne_one)
    · intro hdvd
      exact Nat.find_min hex hji ⟨hj3, hdvd⟩
  by_contra hnone
  push Not at hnone
  have hno_all : ∀ j, 1 ≤ j → ¬ p ∣ A336957 j := by
    intro j hj
    rcases (by omega : j = 1 ∨ j = 2 ∨ 3 ≤ j) with rfl | rfl | hj3
    · rw [A336957_one]; exact hp.not_dvd_one
    · rw [A336957_two]
      intro hdvd
      exact hne2 ((Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hp.ne_one)
    · exact hnone j hj3
  by_cases h2inf : ∀ N, ∃ i, N ≤ i ∧ 2 ∣ A336957 i
  · apply exists_infinite_bounded_contradiction (B := 2 * p)
    intro N
    obtain ⟨i, hiN, hi2⟩ := h2inf (max N 3)
    have hi3 : 3 ≤ i := le_trans (le_max_right _ _) hiN
    by_cases hi1 : 2 ∣ A336957 (i - 1)
    · have hgcd2 : Nat.gcd (A336957 i) (A336957 (i - 2)) = 1 :=
        (A336957_valid.2.2 i (by omega)).2
      have hnot2 : ¬ 2 ∣ A336957 (i - 2) := by
        intro hd
        have := Nat.dvd_gcd hi2 hd
        rw [hgcd2] at this
        exact Nat.prime_two.not_dvd_one this
      have hk : 2 ≤ i - 1 := by omega
      have h_unused : ∀ j, 1 ≤ j → j ≤ i - 1 → A336957 j ≠ 2 * p := by
        intro j hj _ heq
        apply hno_all j hj
        rw [heq]
        exact dvd_mul_left p 2
      have h_gcd1 : 1 < Nat.gcd (2 * p) (A336957 (i - 1)) := by
        have hd : 2 ∣ Nat.gcd (2 * p) (A336957 (i - 1)) := Nat.dvd_gcd (dvd_mul_right 2 p) hi1
        have hpos := Nat.gcd_pos_of_pos_right (2 * p) (A336957_valid.1 (i - 1) (by omega))
        exact lt_of_lt_of_le (by decide) (Nat.le_of_dvd hpos hd)
      have h_gcd2 : Nat.gcd (2 * p) (A336957 (i - 1 - 1)) = 1 := by
        rw [show i - 1 - 1 = i - 2 by omega]
        have c2 : Nat.Coprime 2 (A336957 (i - 2)) :=
          Nat.prime_two.coprime_iff_not_dvd.mpr hnot2
        have cp : Nat.Coprime p (A336957 (i - 2)) :=
          hp.coprime_iff_not_dvd.mpr (hno_all (i - 2) (by omega))
        exact c2.mul_left cp
      have hle := A336957_le_candidate hk (by have := hp.pos; omega) h_unused h_gcd1 h_gcd2
        hp (dvd_mul_left p 2) (hno_all (i - 1) (by omega))
      rw [show i - 1 + 1 = i by omega] at hle
      exact ⟨i, le_trans (le_max_left _ _) hiN, hle⟩
    · have hk : 2 ≤ i := by omega
      have h_unused : ∀ j, 1 ≤ j → j ≤ i → A336957 j ≠ 2 * p := by
        intro j hj _ heq
        apply hno_all j hj
        rw [heq]
        exact dvd_mul_left p 2
      have h_gcd1 : 1 < Nat.gcd (2 * p) (A336957 i) := by
        have hd : 2 ∣ Nat.gcd (2 * p) (A336957 i) := Nat.dvd_gcd (dvd_mul_right 2 p) hi2
        have hpos := Nat.gcd_pos_of_pos_right (2 * p) (A336957_valid.1 i (by omega))
        exact lt_of_lt_of_le (by decide) (Nat.le_of_dvd hpos hd)
      have h_gcd2 : Nat.gcd (2 * p) (A336957 (i - 1)) = 1 := by
        have c2 : Nat.Coprime 2 (A336957 (i - 1)) :=
          Nat.prime_two.coprime_iff_not_dvd.mpr hi1
        have cp : Nat.Coprime p (A336957 (i - 1)) :=
          hp.coprime_iff_not_dvd.mpr (hno_all (i - 1) (by omega))
        exact c2.mul_left cp
      have hle := A336957_le_candidate hk (by have := hp.pos; omega) h_unused h_gcd1 h_gcd2
        hp (dvd_mul_left p 2) (hno_all i (by omega))
      exact ⟨i + 1, by have := le_max_left N 3; omega, hle⟩
  · push Not at h2inf
    obtain ⟨N0, hN0⟩ := h2inf
    let N := max N0 3
    let E := (Finset.Icc 1 N).sup A336957
    have hE_bound : ∀ j, 1 ≤ j → j ≤ N → A336957 j ≤ E := fun j hj1 hjN =>
      Finset.le_sup (Finset.mem_Icc.mpr ⟨hj1, hjN⟩)
    apply exists_infinite_bounded_contradiction (B := E * p)
    intro M
    let n := max M (N + 2)
    have hnN2 : N + 2 ≤ n := le_max_right _ _
    have hn3 : 3 ≤ n := by omega
    have hn1_ge : N0 ≤ n - 1 := by omega
    have hn2_ge : N0 ≤ n - 2 := by omega
    have hn_ge : N0 ≤ n := by omega
    have hnot2_n : ¬ 2 ∣ A336957 n := hN0 n hn_ge
    have hnot2_n1 : ¬ 2 ∣ A336957 (n - 1) := hN0 (n - 1) hn1_ge
    have hnot2_n2 : ¬ 2 ∣ A336957 (n - 2) := hN0 (n - 2) hn2_ge
    have havail_ne : ∃ r, r.Prime ∧ r ∣ A336957 (n - 1) ∧ ¬ r ∣ A336957 (n - 2) := by
      have hstep := A336957_valid.2.2 n (by omega)
      set g := Nat.gcd (A336957 n) (A336957 (n - 1))
      have hg_ne1 : g ≠ 1 := by have := hstep.1; omega
      obtain ⟨r, hr_prime, hr_dvd⟩ := Nat.exists_prime_and_dvd hg_ne1
      refine ⟨r, hr_prime, hr_dvd.trans (Nat.gcd_dvd_right _ _), ?_⟩
      intro hr2
      have hr_n : r ∣ A336957 n := hr_dvd.trans (Nat.gcd_dvd_left _ _)
      have hd := Nat.dvd_gcd hr_n hr2
      rw [hstep.2] at hd
      exact hr_prime.not_dvd_one hd
    classical
    let r := Nat.find havail_ne
    have hr_spec : r.Prime ∧ r ∣ A336957 (n - 1) ∧ ¬ r ∣ A336957 (n - 2) := Nat.find_spec havail_ne
    have hr_le_E : 2 * r ≤ E := by
      by_contra hgt
      push Not at hgt
      have h_unused : ∀ j, 1 ≤ j → j ≤ n - 1 → A336957 j ≠ 2 * r := by
        intro j hj1 hjn heq
        by_cases hjN : j ≤ N
        · have := hE_bound j hj1 hjN
          omega
        · have hjN0 : N0 ≤ j := by omega
          apply hN0 j hjN0
          rw [heq]
          exact dvd_mul_right 2 r
      have h_gcd1 : 1 < Nat.gcd (2 * r) (A336957 (n - 1)) := by
        have hd : r ∣ Nat.gcd (2 * r) (A336957 (n - 1)) :=
          Nat.dvd_gcd (dvd_mul_left r 2) hr_spec.2.1
        have hpos := Nat.gcd_pos_of_pos_right (2 * r) (A336957_valid.1 (n - 1) (by omega))
        exact lt_of_lt_of_le hr_spec.1.one_lt (Nat.le_of_dvd hpos hd)
      have h_gcd2 : Nat.gcd (2 * r) (A336957 (n - 1 - 1)) = 1 := by
        rw [show n - 1 - 1 = n - 2 by omega]
        have c2 := Nat.prime_two.coprime_iff_not_dvd.mpr hnot2_n2
        have cr := hr_spec.1.coprime_iff_not_dvd.mpr hr_spec.2.2
        exact c2.mul_left cr
      have hle_2r := A336957_le_candidate (by omega : 2 ≤ n - 1) (by have := hr_spec.1.pos; omega)
        h_unused h_gcd1 h_gcd2 Nat.prime_two (dvd_mul_right 2 r) hnot2_n1
      rw [show n - 1 + 1 = n by omega] at hle_2r
      obtain ⟨q, hq_prime, hq_n, hq_n1⟩ := A336957_has_new_prime (n - 1) (by omega)
      rw [show n - 1 + 1 = n by omega] at hq_n
      have hq_ne2 : q ≠ 2 := by
        intro hq2
        rw [hq2] at hq_n
        exact hnot2_n hq_n
      have hq3 : 3 ≤ q := by have := hq_prime.two_le; omega
      have hstep_n := A336957_valid.2.2 n (by omega)
      set g := Nat.gcd (A336957 n) (A336957 (n - 1))
      have hg_ne1 : g ≠ 1 := by have := hstep_n.1; omega
      obtain ⟨r', hr'_prime, hr'_dvd⟩ := Nat.exists_prime_and_dvd hg_ne1
      have hr'_n : r' ∣ A336957 n := hr'_dvd.trans (Nat.gcd_dvd_left _ _)
      have hr'_n1 : r' ∣ A336957 (n - 1) := hr'_dvd.trans (Nat.gcd_dvd_right _ _)
      have hr'_n2 : ¬ r' ∣ A336957 (n - 2) := by
        intro hr2
        have hd := Nat.dvd_gcd hr'_n hr2
        rw [hstep_n.2] at hd
        exact hr'_prime.not_dvd_one hd
      have hr_le_r' : r ≤ r' := Nat.find_min' havail_ne ⟨hr'_prime, hr'_n1, hr'_n2⟩
      have hne_qr' : q ≠ r' := by
        intro heq
        rw [← heq] at hr'_n1
        exact hq_n1 hr'_n1
      have hcop : Nat.Coprime q r' :=
        (Nat.Prime.coprime_iff_not_dvd hq_prime).mpr fun hd => by
          rcases (Nat.dvd_prime hr'_prime).mp hd with h1 | h1
          · exact hq_prime.ne_one h1
          · exact hne_qr' h1
      have hqr'_dvd : q * r' ∣ A336957 n := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hq_n hr'_n
      have hqr'_le : q * r' ≤ A336957 n := Nat.le_of_dvd (A336957_valid.1 n (by omega)) hqr'_dvd
      have h2r_lt : 2 * r < 3 * r := by have := hr_spec.1.pos; omega
      have h3r_le : 3 * r ≤ q * r' := Nat.mul_le_mul hq3 hr_le_r'
      omega
    have hr_le_E' : r ≤ E := by omega
    have h_unused : ∀ j, 1 ≤ j → j ≤ n - 1 → A336957 j ≠ r * p := by
      intro j hj _ heq
      apply hno_all j hj
      rw [heq]
      exact dvd_mul_left p r
    have h_gcd1 : 1 < Nat.gcd (r * p) (A336957 (n - 1)) := by
      have hd : r ∣ Nat.gcd (r * p) (A336957 (n - 1)) :=
        Nat.dvd_gcd (dvd_mul_right r p) hr_spec.2.1
      have hpos := Nat.gcd_pos_of_pos_left (A336957 (n - 1)) (Nat.mul_pos hr_spec.1.pos hp.pos)
      exact lt_of_lt_of_le hr_spec.1.one_lt (Nat.le_of_dvd hpos hd)
    have h_gcd2 : Nat.gcd (r * p) (A336957 (n - 1 - 1)) = 1 := by
      rw [show n - 1 - 1 = n - 2 by omega]
      have cr := hr_spec.1.coprime_iff_not_dvd.mpr hr_spec.2.2
      have cp := hp.coprime_iff_not_dvd.mpr (hno_all (n - 2) (by omega))
      exact cr.mul_left cp
    have hle_rp := A336957_le_candidate (by omega : 2 ≤ n - 1) (Nat.mul_pos hr_spec.1.pos hp.pos)
      h_unused h_gcd1 h_gcd2 hp (dvd_mul_left p r) (hno_all (n - 1) (by omega))
    rw [show n - 1 + 1 = n by omega] at hle_rp
    exact ⟨n, le_max_left M (N + 2), hle_rp.trans (Nat.mul_le_mul_right p hr_le_E')⟩
