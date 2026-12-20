import OMAStatements.S_mo_335904

open OMA.S_mo_335904

theorem OMA.solution : type_of% @OMA.S_mo_335904.main := by
  classical
  intro X _ _ D
  have hts (i : ℕ) : D.tseq i ≤ D.sseq i := by
    cases i with
    | zero => rw [D.t_zero, D.s_zero]
    | succ i => exact (D.impulse_lt _ (Nat.zero_lt_succ i)).le
  have htstep (i : ℕ) : D.tseq i < D.tseq (i + 1) :=
    (hts i).trans_lt (D.next_lt i)
  have htmono : StrictMono D.tseq := strictMono_nat_of_lt_succ htstep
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
    have exclude {a b : ℕ} (ha : covers a t) (hb : covers b t) (h : a < b) : False := by
      rcases hb.1 with hb0 | hb'
      · omega
      · exact (not_lt_of_ge (ha.2.trans (htmono.monotone (Nat.succ_le_of_lt h)))) hb'
    rcases lt_trichotomy i j with h | h | h
    · exact (exclude hi hj h).elim
    · exact h
    · exact (exclude hj hi h).elim
  let piece (i : ℕ) (t : ℝ) : X :=
    if i = 0 then first t
    else if t ≤ D.sseq i then jump i (endpoint i)
    else D.cos (t - D.sseq i) (jump i (endpoint i))
  let u (t : ℝ) : X :=
    if h : ∃ i, covers i t then piece (Classical.choose h) t else 0
  have value {i : ℕ} {t : ℝ} (h : covers i t) : u t = piece i t := by
    have hex : ∃ j, covers j t := ⟨i, h⟩
    dsimp only [u]
    rw [dif_pos hex, unique (Classical.choose_spec hex) h]
  have at_endpoint (i : ℕ) : u (D.tseq (i + 1)) = endpoint (i + 1) := by
    rw [value (i := i) ⟨Or.inr (htstep i), le_rfl⟩]
    cases i with
    | zero =>
      simp only [piece, if_pos rfl]
      rfl
    | succ i =>
      simp only [piece, Nat.succ_ne_zero, if_false, not_le_of_gt (D.next_lt (i + 1))]
      rfl
  have at_positive (i : ℕ) (hi : 0 < i) : u (D.tseq i) = endpoint i := by
    cases i with
    | zero => omega
    | succ i => exact at_endpoint i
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
