import OMAReductions.R_oeis_a288424_R1

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-astra)

open OMA.S_oeis_a288424

private def rowStart (n : ℕ) : ℕ := n * (n + 1) / 2

private lemma rowStart_succ (n : ℕ) : rowStart (n + 1) = rowStart n + n + 1 := by
  unfold rowStart
  have h : (n + 1) * (n + 1 + 1) = n * (n + 1) + (n + 1) * 2 := by ring
  rw [h, Nat.add_mul_div_right _ _ (by decide : 0 < 2), Nat.add_assoc]

private lemma pos_in_row {t n : ℕ} (ht : pos t = (n, 0)) (k : ℕ) (hk : k ≤ n) :
    pos (t + k) = (n, k) := by
  induction k with
  | zero => simpa using ht
  | succ k ih =>
    have hlt : k < n := by omega
    rw [Nat.add_succ, pos, ih hlt.le]
    simp [nextPos, hlt]

private lemma pos_rowStart (n : ℕ) : pos (rowStart n) = (n, 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rowStart_succ, pos, pos_in_row ih n le_rfl]
    simp [nextPos]

private lemma earlier_entry {i t : ℕ} (h : i < t) :
    ((pos i).1, (pos i).2, val i) ∈ st t := by
  induction t with
  | zero => omega
  | succ t ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
    · exact List.mem_cons_of_mem _ (ih h)
    · exact List.mem_cons_self

private lemma next_avoids (l : List (ℕ × ℕ × ℕ)) (p : ℕ × ℕ) :
    ∀ e ∈ l, onLine (e.1, e.2.1) p → e.2.2 ≠ next l p := by
  apply Nat.sInf_mem (s := {m : ℕ | ∀ e ∈ l, onLine (e.1, e.2.1) p → e.2.2 ≠ m})
  obtain ⟨m, hm⟩ := (l.map (fun e => e.2.2)).toFinset.exists_notMem
  refine ⟨m, fun e he _ eq => hm ?_⟩
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, he, eq⟩)

private lemma lead_ne_of_lt {i j : ℕ} (h : i < j) : lead i ≠ lead j := by
  have inc : StrictMono rowStart := strictMono_nat_of_lt_succ fun n => by
    rw [rowStart_succ]
    omega
  apply next_avoids (st (rowStart j)) (pos (rowStart j))
    ((pos (rowStart i)).1, (pos (rowStart i)).2, val (rowStart i)) (earlier_entry (inc h))
  simp [pos_rowStart, onLine]

theorem OMA.solution : OMA.R_oeis_a288424_R1.H1 := by
  intro n
  let f : ℕ → ℤ := fun i => lead i
  have inj : Function.Injective f := by
    intro i j h
    have eq : lead i = lead j := Int.ofNat_inj.mp h
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (lead_ne_of_lt hij eq).elim
    · exact hij
    · exact (lead_ne_of_lt hij eq.symm).elim
  -- Distinct nonnegative integers have sum at least the sum of the initial range.
  let entries := (Finset.range (n + 1)).image f
  have lower : ∀ x ∈ entries, (0 : ℤ) ≤ x := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact Int.natCast_nonneg _
  have bound := Finset.sum_range_le_sum lower
  have size : entries.card = n + 1 := by
    rw [Finset.card_image_of_injective _ inj, Finset.card_range]
  rw [size, Finset.sum_image (fun _ _ _ _ h => inj h)] at bound
  simpa [a, b, Finset.sum_sub_distrib, sub_nonneg, f] using bound
