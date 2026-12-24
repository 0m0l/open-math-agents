import OMAReductions.R_oeis_a228730_R1_H1_R1

-- Step oeis-a228730.R1.H1.R1.H2 of reduction oeis-a228730.R1.H1.R1.
-- The body below is the ACCEPTED step proof proofs/oeis-a228730.R1.H1.lean vendored verbatim, with only its
-- final theorem renamed (OMA.solution -> oma_step_oeis_a228730_R1_H1); all credit for that proof goes to its author(s).
-- The step is proved in the tail from that proof's own lemmas.
-- Assembled by @poyih (Claude Code, claude-opus-5-5).

-- Prefix and injectivity lemmas adapted from the merged reduction
-- reductions/oeis-a228730.R1.lean by flash631, Apache-2.0.
-- Source commit: 6c6adff8ce2afc9814f0be29b189fb99b1237e21.
-- The reflection argument follows flash631 board note 587367.

namespace OMAProof228730

open OMA.S_oeis_a228730 (IsPal pre a)

private theorem isPal_of_symmetric_digits (L : List ℕ)
    (hd : ∀ x ∈ L, x < 10) (hl : ∀ h : L ≠ [], L.getLast h ≠ 0)
    (hs : L.reverse = L) : IsPal (Nat.ofDigits 10 L) := by
  unfold IsPal
  rw [Nat.digits_ofDigits 10 (by decide) L hd hl]
  exact hs

private theorem isPal_replicate_nine (k : ℕ) :
    IsPal (Nat.ofDigits 10 (List.replicate (k + 1) 9)) := by
  apply isPal_of_symmetric_digits
  · intro x hx
    have : x = 9 := (List.mem_replicate.mp hx).2
    omega
  · intro h
    simpa only [List.getLast_replicate_succ] using (by decide : (9 : ℕ) ≠ 0)
  · exact List.reverse_replicate

private theorem isPal_sandwich (k d e : ℕ) (hd0 : d ≠ 0) (hd : d < 10)
    (he : e < 10) : IsPal (Nat.ofDigits 10 (d :: (List.replicate k e ++ [d]))) := by
  apply isPal_of_symmetric_digits
  · intro x hx
    simp only [List.mem_cons, List.mem_append, List.mem_replicate, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | (hx | rfl)
    · exact hd
    · simpa only [hx.2] using he
    · exact hd
  · intro h
    change ((d :: List.replicate k e) ++ [d]).getLast _ ≠ 0
    rw [List.getLast_append_singleton]
    exact hd0
  · simp [List.reverse_cons, List.reverse_append]

private theorem ofDigits_replicate_nine (k : ℕ) :
    Nat.ofDigits 10 (List.replicate k 9) + 1 = 10 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, Nat.ofDigits_cons, pow_succ]
    omega

private theorem ofDigits_sandwich (k d e : ℕ) :
    Nat.ofDigits 10 (d :: (List.replicate k e ++ [d])) =
      d + 10 * (Nat.ofDigits 10 (List.replicate k e) + 10 ^ k * d) := by
  simp [Nat.ofDigits_cons, Nat.ofDigits_append]

theorem pal_pairs (d : ℕ) (hd : d = 2 ∨ d = 11) (B : ℕ) :
    ∃ p ≥ B, IsPal p ∧ IsPal (p + d) := by
  rcases hd with rfl | rfl
  · refine ⟨Nat.ofDigits 10 (List.replicate (B + 1) 9), ?_, isPal_replicate_nine B, ?_⟩
    · have h := Nat.sum_le_ofDigits (List.replicate (B + 1) 9) (by decide : 1 ≤ 10)
      simp only [List.sum_replicate, nsmul_eq_mul, Nat.cast_id] at h
      omega
    · have h := ofDigits_replicate_nine (B + 1)
      have he : Nat.ofDigits 10 (List.replicate (B + 1) 9) + 2 =
          Nat.ofDigits 10 (1 :: (List.replicate B 0 ++ [1])) := by
        rw [ofDigits_sandwich]
        simp only [Nat.ofDigits_replicate_zero, zero_add, mul_one]
        rw [pow_succ] at h
        omega
      rw [he]
      exact isPal_sandwich B 1 0 (by decide) (by decide) (by decide)
  · refine ⟨Nat.ofDigits 10 (1 :: (List.replicate B 9 ++ [1])), ?_,
      isPal_sandwich B 1 9 (by decide) (by decide) (by decide), ?_⟩
    · have h := Nat.sum_le_ofDigits (1 :: (List.replicate B 9 ++ [1])) (by decide : 1 ≤ 10)
      simp only [List.sum_cons, List.sum_append, List.sum_replicate, nsmul_eq_mul,
        List.sum_nil, add_zero, Nat.cast_id] at h
      omega
    · have h := ofDigits_replicate_nine B
      have he : Nat.ofDigits 10 (1 :: (List.replicate B 9 ++ [1])) + 11 =
          Nat.ofDigits 10 (2 :: (List.replicate B 0 ++ [2])) := by
        rw [ofDigits_sandwich, ofDigits_sandwich]
        simp only [Nat.ofDigits_replicate_zero, zero_add, mul_one]
        omega
      rw [he]
      exact isPal_sandwich B 2 0 (by decide) (by decide) (by decide)


private theorem isPal_ten_pow_succ_add_one (k : ℕ) : IsPal (10 ^ (k + 1) + 1) := by
  have hd : Nat.digits 10 (10 ^ (k + 1) + 1) = 1 :: (List.replicate k 0 ++ [1]) := by
    rw [Nat.add_comm, pow_succ', Nat.digits_add 10 (by decide) 1 _ (by decide) (Or.inl (by decide))]
    have h := Nat.digits_base_pow_mul (b := 10) (k := k) (m := 1) (by decide) (by decide)
    simpa using h
  unfold IsPal
  rw [hd, List.reverse_cons, List.reverse_append, List.reverse_replicate]
  rfl

private theorem exists_isPal_add_gt (x bound : ℕ) : ∃ m, bound < m ∧ IsPal (x + m) := by
  let k := (Nat.digits 10 (x + bound)).length
  have hpow : x + bound < 10 ^ k := Nat.lt_base_pow_length_digits (by decide)
  have hlarge : x + bound < 10 ^ (k + 1) + 1 := by
    rw [pow_succ]
    omega
  refine ⟨10 ^ (k + 1) + 1 - x, by omega, ?_⟩
  have hsum : x + (10 ^ (k + 1) + 1 - x) = 10 ^ (k + 1) + 1 := by omega
  rw [hsum]
  exact isPal_ten_pow_succ_add_one k

private theorem greedy_candidates_nonempty (p : List ℕ) (x : ℕ) :
    {m : ℕ | m ∉ p ∧ IsPal (x + m)}.Nonempty := by
  obtain ⟨m, hlarge, hpal⟩ := exists_isPal_add_gt x p.sum
  refine ⟨m, ?_, hpal⟩
  intro hm
  have hle : m ≤ p.sum := by
    clear hlarge
    induction p with
    | nil => simp at hm
    | cons b p ih =>
        simp only [List.mem_cons, List.sum_cons] at hm ⊢
        rcases hm with rfl | hm
        · omega
        · have := ih hm
          omega
  exact (not_lt_of_ge hle) hlarge

private theorem pre_succ_eq_append (n : ℕ) : pre (n + 1) = pre n ++ [a (n + 1)] := by
  simp [a, pre]

private theorem a_succ_eq_inf (n : ℕ) :
    a (n + 1) = sInf {m : ℕ | m ∉ pre n ∧ IsPal (a n + m)} := by
  simp [a, pre]

private theorem a_succ_spec (n : ℕ) : a (n + 1) ∉ pre n ∧ IsPal (a n + a (n + 1)) := by
  have hn := greedy_candidates_nonempty (pre n) (a n)
  have h := Nat.sInf_mem hn
  rw [← a_succ_eq_inf n] at h
  exact h

private theorem mem_pre_iff {n m : ℕ} : m ∈ pre n ↔ ∃ i ≤ n, a i = m := by
  induction n with
  | zero => simp [a, pre, eq_comm]
  | succ n ih =>
      rw [pre_succ_eq_append, List.mem_append, ih]
      simp only [List.mem_singleton]
      constructor
      · rintro (⟨i, hi, rfl⟩ | rfl)
        · exact ⟨i, Nat.le_succ_of_le hi, rfl⟩
        · exact ⟨n + 1, le_rfl, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        by_cases heq : i = n + 1
        · subst i
          exact Or.inr rfl
        · exact Or.inl ⟨i, by omega, rfl⟩

private theorem a_mem_pre_of_le {m n : ℕ} (hmn : m ≤ n) : a m ∈ pre n :=
  mem_pre_iff.mpr ⟨m, hmn, rfl⟩

private theorem a_ne_of_lt {m n : ℕ} (hmn : m < n) : a m ≠ a n := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  intro heq
  exact (a_succ_spec n).1 (heq ▸ a_mem_pre_of_le (by omega : m ≤ n))

private theorem a_injective : Function.Injective a := by
  intro m n heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact a_ne_of_lt hlt heq
  · exact a_ne_of_lt hgt heq.symm

private theorem omitted_reflections (F : Finset ℕ)
    (hF : ∀ x ∈ F, ¬ ∃ i : ℕ, a i = x) :
    ∃ T : ℕ, ∀ p ≥ T, IsPal p → ∀ x ∈ F, ¬ ∃ i : ℕ, a i = p - x := by
  classical
  let M := F.sup id
  have hsucc : Function.Injective (fun n : ℕ => a (n + 1)) := by
    intro m n h
    have := a_injective h
    omega
  have hfin : {n : ℕ | a (n + 1) ≤ M}.Finite :=
    Set.Finite.preimage hsucc.injOn (Set.finite_Iic M)
  obtain ⟨T, hT⟩ := (hfin.image a).bddAbove
  refine ⟨T + M + 1, ?_⟩
  intro p hp hpal x hx
  have hxM : x ≤ M := Finset.le_sup (f := id) hx
  have hxp : x ≤ p := by omega
  rintro ⟨i, hi⟩
  have hxpre : x ∉ pre i := by
    intro hmem
    obtain ⟨j, _, hj⟩ := mem_pre_iff.mp hmem
    exact hF x hx ⟨j, hj⟩
  have hsum : IsPal (a i + x) := by
    rw [hi, Nat.sub_add_cancel hxp]
    exact hpal
  have hsmall : a (i + 1) ≤ x := by
    rw [a_succ_eq_inf]
    exact Nat.sInf_le ⟨hxpre, hsum⟩
  have hlarge : a i ≤ T := hT ⟨i, by simpa using hsmall.trans hxM, rfl⟩
  omega

private theorem omitted_translation
    (hPairs : ∀ (d : ℕ), d = 2 ∨ d = 11 → ∀ B : ℕ,
      ∃ p ≥ B, IsPal p ∧ IsPal (p + d))
    (d : ℕ) (hd : d = 2 ∨ d = 11) (F : Finset ℕ)
    (hF : ∀ x ∈ F, ¬ ∃ i : ℕ, a i = x) (B : ℕ) :
    ∃ k ≥ B, ∀ x ∈ F,
      (¬ ∃ i : ℕ, a i = k + x) ∧ (¬ ∃ i : ℕ, a i = k + x + d) := by
  classical
  obtain ⟨T, hT⟩ := omitted_reflections F hF
  obtain ⟨p, hp, hpal⟩ := exists_isPal_add_gt 0 (T + F.sup id)
  have hpal' : IsPal p := by simpa using hpal
  let G := F.image (fun x => p - x)
  have hG : ∀ y ∈ G, ¬ ∃ i : ℕ, a i = y := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact hT p (by omega) hpal' x hx
  obtain ⟨U, hU⟩ := omitted_reflections G hG
  obtain ⟨q, hq, hqp, hqdp⟩ := hPairs d hd (U + p + B)
  refine ⟨q - p, by omega, ?_⟩
  intro x hx
  have hxle : x ≤ F.sup id := Finset.le_sup (f := id) hx
  have hy : p - x ∈ G := Finset.mem_image.mpr ⟨x, hx, rfl⟩
  have hleft := hU q (by omega) hqp (p - x) hy
  have hright := hU (q + d) (by omega) hqdp (p - x) hy
  have heql : q - (p - x) = q - p + x := by omega
  have heqr : q + d - (p - x) = q - p + x + d := by omega
  rw [heql] at hleft
  rw [heqr] at hright
  exact ⟨hleft, hright⟩

end OMAProof228730

theorem oma_step_oeis_a228730_R1_H1 : OMA.R_oeis_a228730_R1.H1 := by
  exact OMAProof228730.omitted_translation OMAProof228730.pal_pairs

/-- `H2` is the accepted `oeis-a228730.R1.H1` (vendored above) at `d = 11`. -/
theorem OMA.solution : OMA.R_oeis_a228730_R1_H1_R1.H2 := by
  have h := oma_step_oeis_a228730_R1_H1
  exact h 11 (Or.inr rfl)
