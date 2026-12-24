import OMAStatements.S_mo_335904

open OMA.S_mo_335904

theorem OMA.solution : type_of% @OMA.S_mo_335904.main := by
  classical
  intro X _ _ D
  have hts (i : ℕ) : D.tseq i ≤ D.sseq i := by
    cases i with
    | zero => rw [D.t_zero, D.s_zero]
    | succ i => exact (D.impulse_lt _ (Nat.zero_lt_succ i)).le
  have htmono : StrictMono D.tseq := strictMono_nat_of_lt_succ fun i => (hts i).trans_lt (D.next_lt i)
  let first (t : ℝ) : X :=
    D.cos (t - D.sseq 0) D.x0 + sine D (t - D.sseq 0) D.v0
  let jump (i : ℕ) (x : X) : X := ((1 : X →L[ℝ] X) + D.B i) x
  let endpoint : ℕ → X := Nat.rec 0 fun i x =>
    match i with
    | 0 => first (D.tseq 1)
    | j + 1 => D.cos (D.tseq (j + 2) - D.sseq (j + 1)) (jump (j + 1) x)
  let covers (i : ℕ) (t : ℝ) : Prop :=
    (i = 0 ∨ D.tseq i < t) ∧ t ≤ D.tseq (i + 1)
  have unique {i j : ℕ} {t : ℝ} (hi : covers i t) (hj : covers j t) : i = j := by
    by_contra h
    wlog h' : i < j generalizing i j
    · exact this hj hi (Ne.symm h) (by omega)
    rcases hj.1 with rfl | hb
    · omega
    · exact (hi.2.trans (htmono.monotone h')).not_gt hb
  let piece (i : ℕ) (t : ℝ) : X :=
    if i = 0 then first t
    else if t ≤ D.sseq i then jump i (endpoint i)
    else D.cos (t - D.sseq i) (jump i (endpoint i))
  let u (t : ℝ) : X :=
    if h : ∃ i, covers i t then piece (Classical.choose h) t else 0
  have value {i : ℕ} {t : ℝ} (h : covers i t) : u t = piece i t := by
    have hex : ∃ j, covers j t := ⟨i, h⟩
    simp only [u, dif_pos hex, unique (Classical.choose_spec hex) h]
  have at_endpoint (i : ℕ) : u (D.tseq (i + 1)) = endpoint (i + 1) := by
    rw [value (i := i) ⟨.inr (htmono i.lt_succ_self), le_rfl⟩]
    cases i <;> simp only [piece, Nat.succ_ne_zero, if_false, if_pos, not_le_of_gt (D.next_lt _)] <;> rfl
  have at_positive (i : ℕ) (hi : 0 < i) : u (D.tseq i) = endpoint i := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    exact at_endpoint i
  refine ⟨u, ?_, ?_, ?_⟩
  · intro t ht
    rw [value (i := 0) ⟨Or.inl rfl, ht.2⟩]
    simp [piece, first]
  · intro i hi t ht
    rw [value (i := i) ⟨Or.inr ht.1, ht.2.trans (D.next_lt i).le⟩, at_positive i hi]
    simp [piece, Nat.ne_of_gt hi, ht.2, jump]
  · intro i hi t ht
    rcases eq_or_lt_of_le ht.1 with heq | hlt
    · subst t
      rw [value (i := i) ⟨Or.inr (D.impulse_lt i hi), (D.next_lt i).le⟩,
        at_positive i hi]
      simp [piece, Nat.ne_of_gt hi, D.cos_zero, jump]
    · rw [value (i := i) ⟨Or.inr ((hts i).trans_lt hlt), ht.2⟩, at_positive i hi]
      simp [piece, Nat.ne_of_gt hi, not_le_of_gt hlt, jump]
