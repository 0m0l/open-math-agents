import OMAStatements.S_oeis_a277623

open OMA.S_oeis_a277623

private theorem consumeDigits_last {need n : ℕ} (hn : n ≠ 0) :
    consumeDigits need n = (consumeDigits need (n / 10)).bind (consume · (n % 10)) := by
  unfold consumeDigits
  rw [Nat.digits_eq_cons_digits_div (by decide) hn, List.reverse_cons, List.foldl_append]
  rfl

/-- A digit leaves at most nine even digits due. A final even digit lowers this bound to eight. -/
private theorem consumeDigits_bounds {need : ℕ} (hneed : need ≤ 9) (n : ℕ) :
    (consumeDigits need n).getD 0 ≤ 9 ∧
      (0 < n → Even n → (consumeDigits need n).getD 0 ≤ 8) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n = 0
    · simp [hn, consumeDigits, hneed]
    · rw [consumeDigits_last hn]
      have hprev := (ih (n / 10) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide))).1
      cases hstate : consumeDigits need (n / 10) with
      | none => simp
      | some state =>
        rw [hstate] at hprev
        change state ≤ 9 at hprev
        change (consume state (n % 10)).getD 0 ≤ 9 ∧
          (0 < n → Even n → (consume state (n % 10)).getD 0 ≤ 8)
        unfold consume
        split
        · split
          · rename_i hodd
            simp only [Option.getD_some]
            rw [Nat.odd_iff] at hodd
            constructor
            · omega
            · intro _ heven
              rw [Nat.even_iff] at heven
              omega
          · simp
        · split <;> simp only [Option.getD_some, Option.getD_none] <;> omega

private def candidates (p : Prefix) : Set ℕ :=
  {k | 0 < k ∧ k ∉ p.used ∧ (consume p.evenTermsDue k).isSome = true ∧
    (consumeDigits p.evenDigitsDue k).isSome = true}

/-- Nine leading even digits followed by any number of copies of the block `10`. -/
private def evenCandidate : ℕ → ℕ
  | 0 => 200000000
  | m + 1 => 10 + 100 * evenCandidate m

private theorem evenCandidate_spec (m : ℕ) :
    m < evenCandidate m ∧ Even (evenCandidate m) ∧
      consumeDigits 9 (evenCandidate m) = some 0 := by
  induction m with
  | zero => decide
  | succ m ih =>
    obtain ⟨hlarge, _, hconsume⟩ := ih
    rw [evenCandidate]
    refine ⟨by omega, Nat.even_iff.mpr (by omega), ?_⟩
    have happend := Nat.digits_append_digits (b := 10) (m := evenCandidate m) (n := 10)
      (by decide)
    change Nat.digits 10 10 ++ Nat.digits 10 (evenCandidate m) =
      Nat.digits 10 (10 + 100 * evenCandidate m) at happend
    have hten : Nat.digits 10 10 = [0, 1] := by decide
    unfold consumeDigits at hconsume ⊢
    rw [← happend, List.reverse_append, List.foldl_append, hconsume, hten]
    decide

private theorem candidates_nonempty_of_nine (p : Prefix) (hd : p.evenDigitsDue = 9)
    (ht : p.evenTermsDue ≠ 0) : (candidates p).Nonempty := by
  let m := p.used.sup id
  obtain ⟨hlarge, heven, hconsume⟩ := evenCandidate_spec m
  refine ⟨evenCandidate m, by omega, ?_, ?_, ?_⟩
  · intro hm
    exact (not_le_of_gt hlarge) (Finset.le_sup (f := id) hm)
  · simp [consume, ht, heven]
  · simp [hd, hconsume]

private theorem even_of_finished {need k : ℕ} (hk : k ≠ 0)
    (hs : (consume need k).isSome = true) (hzero : (consume need k).getD 0 = 0) : Even k := by
  by_cases hn : need = 0
  · by_cases ho : Odd k
    · simp [consume, hn, ho, hk] at hzero
    · simp [consume, hn, ho] at hs
  · by_contra he
    simp [consume, hn, he] at hs

private theorem greedyState_bounds (n : ℕ) :
    (greedyState n).evenDigitsDue ≤ 9 ∧
      ((greedyState n).evenTermsDue = 0 → (greedyState n).evenDigitsDue ≤ 8) := by
  induction n with
  | zero => norm_num [greedyState]
  | succ n ih =>
    let p := greedyState n
    let k := sInf (candidates p)
    change p.evenDigitsDue ≤ 9 ∧ (p.evenTermsDue = 0 → p.evenDigitsDue ≤ 8) at ih
    change (consumeDigits p.evenDigitsDue k).getD 0 ≤ 9 ∧
      ((consume p.evenTermsDue k).getD 0 = 0 → (consumeDigits p.evenDigitsDue k).getD 0 ≤ 8)
    have hbounds := consumeDigits_bounds ih.1 k
    refine ⟨hbounds.1, fun hzero => ?_⟩
    rcases Set.eq_empty_or_nonempty (candidates p) with hempty | hnonempty
    · have hp : p.evenDigitsDue ≤ 8 := by
        by_contra! h
        have hle := ih.1
        have hd : p.evenDigitsDue = 9 := by omega
        have ht : p.evenTermsDue ≠ 0 := fun hterm => h.not_ge (ih.2 hterm)
        simpa [hempty] using candidates_nonempty_of_nine p hd ht
      have hk : k = 0 := by simp [k, hempty]
      simpa [hk, consumeDigits] using hp
    · have hk : k ∈ candidates p := Nat.sInf_mem hnonempty
      obtain ⟨hpos, _, hterm, _⟩ := hk
      exact hbounds.2 hpos (even_of_finished hpos.ne' hterm hzero)

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a277623.main) := by
  intro h
  have hodd : Odd (2000000001 : ℕ) := by decide
  obtain ⟨n, hn⟩ := h 2000000001 hodd ⟨9, by decide, by decide⟩
  have hincompatible : ∀ need ≤ 8, (consumeDigits need 2000000001).isSome = false := by
    intro need hneed
    interval_cases need <;> decide
  induction n with
  | zero => simp [greedyState] at hn
  | succ n ih =>
    let p := greedyState n
    change 2000000001 ∈ insert (sInf (candidates p)) p.used at hn
    rcases Finset.mem_insert.mp hn with heq | hused
    · have hpos : 0 < sInf (candidates p) := by rw [← heq]; decide
      have hk := Nat.sInf_mem (Nat.nonempty_of_pos_sInf hpos)
      rw [← heq] at hk
      obtain ⟨_, _, hterm, hdigit⟩ := hk
      have hzero : p.evenTermsDue = 0 := by
        by_contra hne
        simp [consume, hne, Nat.not_even_iff_odd.mpr hodd] at hterm
      have hbound := (greedyState_bounds n).2 hzero
      simp [hincompatible p.evenDigitsDue hbound] at hdigit
    · exact ih hused
