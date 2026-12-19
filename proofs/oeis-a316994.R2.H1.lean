import OMAReductions.R_oeis_a316994_R2

-- Uses the merged oeis-a316994.R2 reduction, Apache-2.0.
open OMA.R_oeis_a316994_R2 OMA.S_oeis_a316994

private def eligible (l : List ℕ) (v : ℕ) : Bool :=
  decide (0 < v ∧ v ∉ l ∧ Nat.digits 2 v <:+: Nat.digits 2 (l.sum + v))

private def certified (l : List ℕ) : List ℕ → Bool
  | [] => decide (49 ≤ l.sum) && l.all (fun v ↦ decide (7 * (v + 1) ≤ l.sum))
  | m :: ms => eligible l m && (List.range m).all (fun v ↦ !eligible l v) &&
      certified (m :: l) ms

private lemma seed (ms : List ℕ) (n : ℕ) (h : certified (terms n) ms = true) :
    ∃ N, 49 ≤ (terms N).sum ∧ ∀ v ∈ terms N, 7 * (v + 1) ≤ (terms N).sum := by
  induction ms generalizing n with
  | nil => exact ⟨n, by simpa [certified, List.all_eq_true] using h⟩
  | cons m ms ih =>
    simp only [certified, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      Bool.not_eq_true'] at h
    have hspec := step_spec n
    have hm := of_decide_eq_true h.1.1
    have he : next (terms n) = m := by
      apply Nat.le_antisymm (hspec.2.2.2 m hm.1 hm.2.1 hm.2.2)
      by_contra! hl
      have hf := h.1.2 _ hl
      have ht : eligible (terms n) (next (terms n)) = true :=
        decide_eq_true ⟨hspec.1, hspec.2.1, hspec.2.2.1⟩
      simp_all
    apply ih (n + 1)
    simpa only [terms, he] using h.2

private lemma bound (n : ℕ) (hs : 49 ≤ (terms n).sum)
    (h : ∀ v ∈ terms n, 7 * (v + 1) ≤ (terms n).sum) :
    7 * next (terms n) ≤ (terms n).sum := by
  let p := (terms n).sum / 7
  have hp : 0 < p := by dsimp [p]; omega
  have hu : p ∉ terms n := by
    intro hm
    have := h p hm
    dsimp [p] at this
    omega
  have hd : ((terms n).sum + p) / 2 ^ 3 = p := by dsimp [p]; omega
  have hx := (step_spec n).2.2.2 p hp hu ((suffix_iff hp).2 ⟨3, hd⟩).isInfix
  dsimp [p] at hx
  omega

theorem OMA.solution : OMA.R_oeis_a316994_R2.H1 := by
  obtain ⟨N, hs, hseed⟩ := seed [1,3,5,10,4,8,11,6,7,18,24,14,16,42,43,12,13,15,36,9,19]
    0 (by decide)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hi : ∀ v ∈ terms n, 7 * (v + 1) ≤ (terms n).sum := by
    induction n, hn using Nat.le_induction with
    | base => exact hseed
    | succ n hn ih =>
      have hs' := hs.trans (strict_sum.monotone hn)
      have hb := bound n hs' ih
      intro v hv
      change v ∈ next (terms n) :: terms n at hv
      rw [sum_succ]
      rcases List.mem_cons.mp hv with rfl | hm
      · omega
      · have := ih v hm
        omega
  have := bound n (hs.trans (strict_sum.monotone hn)) hi
  omega
