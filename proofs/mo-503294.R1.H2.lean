import OMAReductions.R_mo_503294_R1

-- Step mo-503294.R1.H2. Pigeonhole on the length-L windows of c at positions 0, ..., r^L: two of
-- them agree, say at i < j ≤ r^L. Then c is (j - i)-periodic on [i, j + L), and the cyclic word
-- w x = c (i + x) of length p = j - i has every length-(L+1) window equal to c on [i + x, i + x + L].

theorem OMA.solution : OMA.R_mo_503294_R1.H2 := by
  unfold OMA.R_mo_503294_R1.H2
  intro r L c
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr
    exact (c 0).elim0
  have hcard : Fintype.card (Fin L → Fin r) < Fintype.card (Fin (r ^ L + 1)) := by
    simp
  obtain ⟨u, v, huv, hg⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun s : Fin (r ^ L + 1) => fun t : Fin L => c (s.val + t.val)) hcard
  obtain ⟨i, j, hij, hjle, hwin⟩ :
      ∃ i j : ℕ, i < j ∧ j ≤ r ^ L ∧ ∀ t < L, c (i + t) = c (j + t) := by
    have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨u, v, h, Nat.lt_succ_iff.mp v.isLt, fun t ht => congrFun hg ⟨t, ht⟩⟩
    · exact ⟨v, u, h, Nat.lt_succ_iff.mp u.isLt, fun t ht => (congrFun hg ⟨t, ht⟩).symm⟩
  set p := j - i with hpdef
  have hp : 0 < p := by omega
  have hper : ∀ s, s < p + L → c (i + s) = c (i + s % p) := by
    intro s
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro hs
      by_cases hsp : s < p
      · rw [Nat.mod_eq_of_lt hsp]
      · push_neg at hsp
        have h1 : c (i + (s - p)) = c (j + (s - p)) := hwin (s - p) (by omega)
        have h2 : j + (s - p) = i + s := by omega
        rw [h2] at h1
        rw [← h1, ih (s - p) (by omega) (by omega), ← Nat.mod_eq_sub_mod hsp]
  refine ⟨p, hp, by omega, fun x => c (i + x.val), fun x => ⟨i + x.val, ?_, fun t ht => ?_⟩⟩
  · have := x.isLt
    omega
  · show c (i + (x.val + t) % p) = c (i + x.val + t)
    have := x.isLt
    rw [add_assoc, hper (x.val + t) (by omega)]
