import OMAReductions.R_opg_hoand_reed_conjecture_R2

-- Step opg-hoand-reed-conjecture.R2.H1: hypothesis H1 of reduction opg-hoand-reed-conjecture.R2
-- Credit: @ajghergich
-- Choose a successor s v with an arc v → s v. Iterating s from any vertex repeats (pigeonhole),
-- giving a periodic point x. Its minimal period ℓ is at least 2 (no loops), and the orbit
-- x, s x, …, s^[ℓ-1] x is injective, so it is a directed cycle. With one cycle, the overlap
-- condition is vacuous.
-- The same base case is proved independently, by a different argument, in the private lemma
-- `exists_directed_cycle` of reductions/opg-hoand-reed-conjecture.R1.lean.

namespace OMA.HoangReedH1

theorem rot_val (ℓ : ℕ) (hℓ : 0 < ℓ) (i : Fin ℓ) : ((finRotate ℓ i : Fin ℓ) : ℕ) = (i.val + 1) % ℓ := by
  obtain ⟨n, rfl⟩ : ∃ n, ℓ = n + 1 := ⟨ℓ - 1, by omega⟩
  rw [coe_finRotate]
  split_ifs with h
  · subst h
    simp [Fin.val_last]
  · have := Fin.val_lt_last h
    rw [Nat.mod_eq_of_lt (by omega)]

end OMA.HoangReedH1

open Function OMA.HoangReedH1 in
theorem OMA.solution : OMA.R_opg_hoand_reed_conjecture_R2.H1 := by
  intro V _ _ G _ hno hdeg
  classical
  have hs : ∀ v, ∃ w, G.Adj v w := by
    intro v
    have h := hdeg v
    unfold OMA.S_opg_hoand_reed_conjecture.outdegree at h
    obtain ⟨w, hw⟩ := Finset.card_pos.mp h
    exact ⟨w, (Finset.mem_filter.mp hw).2⟩
  choose s hsA using hs
  obtain ⟨v0⟩ := ‹Nonempty V›
  obtain ⟨i, j, hij, hseq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => s^[n] v0)
  have key : ∃ x : V, ∃ p, 0 < p ∧ IsPeriodicPt s p x := by
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · refine ⟨s^[i] v0, j - i, by omega, ?_⟩
      show s^[j - i] (s^[i] v0) = s^[i] v0
      rw [← iterate_add_apply, Nat.sub_add_cancel h.le]
      exact hseq.symm
    · refine ⟨s^[j] v0, i - j, by omega, ?_⟩
      show s^[i - j] (s^[j] v0) = s^[j] v0
      rw [← iterate_add_apply, Nat.sub_add_cancel h.le]
      exact hseq
  obtain ⟨x, p, hp, hper⟩ := key
  have hpos : 0 < minimalPeriod s x := hper.minimalPeriod_pos hp
  have hne1 : minimalPeriod s x ≠ 1 := by
    intro h1
    have hfix : s x = x := minimalPeriod_eq_one_iff_isFixedPt.mp h1
    have h2 := hsA x
    rw [hfix] at h2
    exact hno x h2
  refine ⟨fun _ => minimalPeriod s x, fun _ k => s^[k.val] x, fun _ => ⟨by show 2 ≤ minimalPeriod s x; omega, ?_, ?_⟩, ?_⟩
  · intro a b hab
    exact Fin.ext (iterate_injOn_Iio_minimalPeriod a.isLt b.isLt hab)
  · intro k
    show G.Adj (s^[k.val] x) (s^[(finRotate (minimalPeriod s x) k).val] x)
    rw [rot_val _ hpos k, iterate_mod_minimalPeriod_eq, iterate_succ_apply']
    exact hsA _
  · intro j
    fin_cases j
    simp
