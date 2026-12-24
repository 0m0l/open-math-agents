import OMAStatements.S_mo_160050
/- References:
David Wihl, Reducing search space by probability, 2014, https://mathoverflow.net/questions/160050
-/
open OMA.S_mo_160050 Finset

lemma probe_gain (key : Sheet) (i : Fin 91) (c : Fin 5) :
    score key (probe none) < score key (probe (some (i,c))) ↔ c.succ = key (question i) := by
  let j := question i
  let hit (p : Probe) (k : Fin 100) : ℕ := if probe p k = key k then 1 else 0
  let p : Probe := some (i,c)
  have same : ∑ k ∈ univ.erase j, hit p k = ∑ k ∈ univ.erase j, hit none k := by
    apply sum_congr rfl
    intro k hk
    have h : k ≠ question i := (mem_erase.mp hk).1
    have heq : probe p k = probe none k := by
      exact Function.update_of_ne h c.succ (fun _ : Fin 100 => (0 : Fin 6))
    unfold hit
    rw [heq]
  change (∑ k, hit none k) < (∑ k, hit p k) ↔ _
  rw [← sum_erase_add univ (hit none) (mem_univ j), ← sum_erase_add univ (hit p) (mem_univ j), same,
    Nat.add_lt_add_iff_left]
  by_cases h : c.succ = key (question i)
  · have hz : (0 : Fin 6) ≠ key (question i) := by
      rw [← h]
      exact (Fin.succ_ne_zero c).symm
    simp [hit, p, j, probe, h, hz]
  · simp [hit, p, j, probe, h]

lemma decode_question (key : Sheet) (i : Fin 91) :
    decode (fun p => score key (probe p)) (question i) = key (question i) := by
  unfold decode
  rw [dif_pos (show (question i).val < 91 from i.isLt)]
  change (if h : (univ.filter (fun c : Fin 5 => score key (probe none) <
      score key (probe (some (i,c))))).Nonempty then _ else _) = _
  split
  next h =>
    exact (probe_gain key i _).mp (mem_filter.mp (min'_mem _ h)).2
  next h =>
    by_contra hn
    obtain ⟨c, hc⟩ := Fin.exists_succ_eq.mpr (Ne.symm hn)
    exact h ⟨c, mem_filter.mpr ⟨mem_univ _, (probe_gain key i c).mpr hc⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_160050.main := by
  constructor
  · simp [Probe]
  · intro key
    change 90 < ∑ j : Fin 100, (if decode (fun p => score key (probe p)) j = key j then 1 else 0 : ℕ)
    rw [Fin.sum_univ_add (a := 91) (b := 9)]
    have h (i : Fin 91) : decode (fun p => score key (probe p)) (Fin.castAdd 9 i) =
        key (Fin.castAdd 9 i) := decode_question key i
    simp only [h, if_true, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    omega
