import OMAReductions.R_oeis_a277997_R1

open OMA.S_oeis_a277997

private lemma le_foldr_max {x : ℕ} {l : List ℕ} (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => cases hx
  | cons a as ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact le_max_left _ _
    · exact le_trans (ih hmem) (le_max_right _ _)

private lemma candidate_nonempty (l : List ℕ) (hx : 0 < l.headD 0) :
    {c : ℕ | 0 < c ∧ ¬ c.Prime ∧ c ∉ l ∧ (absDiff c (l.headD 0)).Prime ∧
      absDiff c (l.headD 0) ∉ diffs l}.Nonempty := by
  set x := l.headD 0
  obtain ⟨q, hqx, hq⟩ := Nat.exists_infinite_primes (x + 1)
  have hlt : x < q := by omega
  have hcop : (q - x).Coprime q :=
    (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
  set M := max (l.foldr max 0 + (diffs l).foldr max 0 + 1) q
  obtain ⟨p, hpM, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq M hq.ne_zero hcop
  refine ⟨x + p, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · intro hprime
    have hsum : x + p ≡ 0 [MOD q] := by
      have h1 : x + p ≡ x + (q - x) [MOD q] := Nat.ModEq.add_left x hmod
      have h2 : x + (q - x) = q := by omega
      rw [h2] at h1
      exact h1.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)
    have hdvd : q ∣ x + p := Nat.modEq_zero_iff_dvd.mp hsum
    have hq_lt : q < x + p := by
      have : q ≤ M := le_max_right _ _
      omega
    rcases hprime.eq_one_or_self_of_dvd q hdvd with hq1 | hqeq
    · exact hq.ne_one hq1
    · omega
  · intro hmem
    have h1 := le_foldr_max hmem
    have h2 : l.foldr max 0 + (diffs l).foldr max 0 + 1 ≤ M := le_max_left _ _
    omega
  · have : absDiff (x + p) x = p := by
      unfold absDiff
      omega
    rw [this]
    exact hp
  · have : absDiff (x + p) x = p := by
      unfold absDiff
      omega
    rw [this]
    intro hmem
    have h1 := le_foldr_max hmem
    have h2 : l.foldr max 0 + (diffs l).foldr max 0 + 1 ≤ M := le_max_left _ _
    omega

private lemma next_spec (l : List ℕ) (hx : 0 < l.headD 0) :
    0 < next l ∧ ¬ (next l).Prime ∧ next l ∉ l ∧
      (absDiff (next l) (l.headD 0)).Prime ∧ absDiff (next l) (l.headD 0) ∉ diffs l :=
  Nat.sInf_mem (candidate_nonempty l hx)

private lemma terms_headD_pos (k : ℕ) : 0 < (terms k).headD 0 := by
  induction k with
  | zero => simp [terms]
  | succ k ih =>
    simpa [terms] using (next_spec (terms k) ih).1

private lemma terms_length (k : ℕ) : (terms k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

private lemma reverse_getD_last (l : List ℕ) (h : l ≠ []) :
    l.reverse.getD (l.length - 1) 0 = l.headD 0 := by
  cases l with
  | nil => contradiction
  | cons x xs =>
    simp [List.getD_eq_getElem?_getD, List.reverse_cons]

private lemma a_succ_eq_headD (n : ℕ) : a (n + 1) = (terms n).headD 0 := by
  unfold a
  change ((terms (n + 1)).reverse).getD n 0 = (terms n).headD 0
  have hrev : (terms (n + 1)).reverse = (terms n).reverse ++ [next (terms n)] := by
    simp [terms, List.reverse_cons]
  rw [hrev]
  have hlen : n < (terms n).reverse.length := by
    simp [terms_length]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlen, ← List.getD_eq_getElem?_getD]
  have hne : terms n ≠ [] := by
    intro hnil
    have := terms_length n
    simp [hnil] at this
  have hidx : (terms n).length - 1 = n := by
    rw [terms_length]
    omega
  rw [← reverse_getD_last (terms n) hne, hidx]

theorem OMA.solution : OMA.R_oeis_a277997_R1.H1 := by
  intro x _
  cases x with
  | inl n =>
    change 1 ≤ a (n + 1)
    rw [a_succ_eq_headD]
    exact terms_headD_pos n
  | inr n =>
    change 1 ≤ absDiff (a (n + 2)) (a (n + 1))
    rw [a_succ_eq_headD (n + 1), a_succ_eq_headD n]
    change 1 ≤ absDiff (next (terms n)) ((terms n).headD 0)
    have hp := (next_spec (terms n) (terms_headD_pos n)).2.2.2.1
    exact hp.one_lt.le
