import OMAReductions.R_oeis_a253279_R1

-- Credit: @Cameron-Lyons
-- Source: Vladimir Shevelev's spiral, OEIS A253279, formalized by @max-otc.
-- @pRizz previously reported distinctness in another reduction (receipt 50083).
-- The segment and corner argument through origin below is from @qwe75983,
-- https://github.com/lefttosolve2/open-math-agents/pull/330627 (H1).
-- The invariant adds that all future preset values are still available.

open OMA.S_oeis_a253279

namespace SpiralPrefix

private def corner (m : ℕ) : ℤ × ℤ :=
  let z : ℤ := ↑(m / 4)
  if m % 4 = 0 then (-z, z)
  else if m % 4 = 1 then (z + 1, z)
  else if m % 4 = 2 then (z + 1, -(z + 1))
  else (-(z + 1), -(z + 1))

private theorem segment (m : ℕ) :
    steps (m + 1) = steps m ++ List.replicate ((m + 2) / 2) (dir (m + 1)) := by
  simp [steps, List.range_succ]

private theorem directions (m : ℕ) :
    (m % 4 = 0 ∧ (m + 1) % 4 = 1) ∨ (m % 4 = 1 ∧ (m + 1) % 4 = 2) ∨
    (m % 4 = 2 ∧ (m + 1) % 4 = 3) ∨ (m % 4 = 3 ∧ (m + 1) % 4 = 0) := by omega

private theorem endpoint (m : ℕ) : (steps m).sum = corner m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [segment, List.sum_append, ih, List.sum_replicate]
    rcases directions m with ⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩ <;>
      simp [Prod.ext_iff, dir, corner, h, k] <;> omega

private theorem away (m j : ℕ) (hm : 5 ≤ m) :
    ¬ Adj (0, 0) (corner m + j • dir (m + 1)) := by
  intro h
  let z := corner m + j • dir (m + 1)
  change |(0 : ℤ) - z.1| + |(0 : ℤ) - z.2| = 1 at h
  simp only [zero_sub, abs_neg] at h
  have bounds : -1 ≤ z.1 ∧ z.1 ≤ 1 ∧ -1 ≤ z.2 ∧ z.2 ≤ 1 := by
    have := le_abs_self z.1
    have := le_abs_self z.2
    have := neg_le_abs z.1
    have := neg_le_abs z.2
    omega
  rcases directions m with ⟨e, k⟩ | ⟨e, k⟩ | ⟨e, k⟩ | ⟨e, k⟩ <;>
    simp [z, dir, corner, e, k] at bounds <;> omega

private theorem outside (m k : ℕ) (hm : 5 ≤ m) (hk : 9 ≤ k) :
    ¬ Adj (0, 0) (((steps m).take k).sum) := by
  induction hm with
  | refl =>
    rw [List.take_of_length_le (show (steps 5).length ≤ k from
      (show (steps 5).length ≤ 9 by decide).trans hk)]
    unfold Adj
    decide
  | @step m h ih =>
    rw [segment]
    by_cases b : k ≤ (steps m).length
    · rwa [List.take_append_of_le_length b]
    rw [List.take_append, List.take_of_length_le (by omega : (steps m).length ≤ k),
      List.take_replicate, List.sum_append, List.sum_replicate, endpoint]
    exact away _ _ h

private theorem origin (n : ℕ) (hn : 3 ≤ n) (hp : preset n = 0) :
    ¬ Adj (pos 1) (pos n) := by
  by_cases h : n ≤ 9
  · unfold Adj
    interval_cases n <;> first | decide | exact absurd hp (by decide)
  exact outside n (n - 1) (by omega) (by omega)

private def Safe (l : List ℕ) : Prop :=
  2 ≤ l.length ∧ l.getD 0 0 = 1 ∧ l.Nodup ∧
    ∀ q, l.length < q → preset q ≠ 0 → preset q ∉ l

private theorem separate {i j : ℕ} (h : i < j) (hi : preset i ≠ 0)
    (hj : preset j ≠ 0) : preset i ≠ preset j := by
  unfold preset at *
  split_ifs at * <;> omega

private theorem fresh {l : List ℕ} (hl : Safe l) :
    OMA.S_oeis_a253279.next l ∉ l ∧
    ∀ j, l.length + 1 < j → preset j ≠ 0 → preset j ≠ OMA.S_oeis_a253279.next l := by
  obtain ⟨len, one, hd, reserved⟩ := hl
  unfold OMA.S_oeis_a253279.next
  split
  next hp =>
    exact ⟨reserved _ (by omega) hp, fun j hj hn => (separate hj hp hn).symm⟩
  next hp =>
    have hprev : preset (l.length + 1) = 0 := not_not.mp hp
    have big : l.sum + 5 < (l.sum + 6).factorial := Nat.self_le_factorial _
    have ex : {m : ℕ | 0 < m ∧ m ∉ l ∧ m ≠ 3 ∧ m ≠ 4 ∧ m ≠ 5 ∧
        ∀ q : ℕ, 1 ≤ q → q ≠ l.length + 1 → Adj (pos q) (pos (l.length + 1)) →
          val l q ≠ 0 → 1 < Nat.gcd m (val l q)}.Nonempty := by
      refine ⟨(l.sum + 6).factorial, by omega, ?_, by omega, by omega, by omega, ?_⟩
      · intro hm
        have := List.le_sum_of_mem hm
        omega
      intro q hq _ adj nz
      have bounds : 1 < val l q ∧ val l q ≤ l.sum + 6 := by
        rw [val, if_neg (by omega)] at nz ⊢
        by_cases inList : q ≤ l.length
        · rw [if_pos inList] at nz ⊢
          have b : q - 1 < l.length := by omega
          have h0 : 0 < l.length := by omega
          rw [List.getD_eq_getElem _ 0 b] at nz ⊢
          rw [List.getD_eq_getElem _ 0 h0] at one
          have ne : l[q-1] ≠ 1 := by
            intro he
            have eq := hd.getElem_inj_iff.mp (he.trans one.symm)
            have hq1 : q = 1 := by omega
            subst q
            exact origin _ (by omega) hprev adj
          exact ⟨by omega, (List.le_sum_of_mem (List.getElem_mem b)).trans (Nat.le_add_right _ _)⟩
        · rw [if_neg inList] at nz ⊢
          unfold preset at nz ⊢
          split_ifs at nz ⊢ <;> omega
      rw [Nat.gcd_eq_right (Nat.dvd_factorial (by omega) bounds.2)]
      exact bounds.1
    obtain ⟨_, unused, h3, h4, h5, _⟩ := Nat.sInf_mem ex
    refine ⟨unused, ?_⟩
    intro j _ hj
    unfold preset at hj ⊢
    split_ifs at hj ⊢ <;> first | contradiction | exact Ne.symm h3 | exact Ne.symm h4 | exact Ne.symm h5

private theorem history (n : ℕ) : Safe (build n) ∧ (build n).length = n + 2 := by
  induction n with
  | zero =>
    refine ⟨⟨by decide, rfl, by decide, ?_⟩, rfl⟩
    intro q _ h
    simp only [build, List.mem_cons, List.not_mem_nil, or_false]
    unfold preset at h ⊢
    split_ifs at h ⊢ <;> omega
  | succ n ih =>
    obtain ⟨hl, len⟩ := ih
    obtain ⟨new, later⟩ := fresh hl
    obtain ⟨_, one, hd, reserved⟩ := hl
    rw [build]
    refine ⟨⟨by simp [len], ?_, ?_, ?_⟩, by simp [len]⟩
    · rw [List.getD_append _ _ _ _ (by omega : 0 < (build n).length), one]
    · rw [List.nodup_append_comm]
      exact List.nodup_cons.mpr ⟨new, hd⟩
    · intro j hj hp
      simp only [List.length_append, List.length_singleton] at hj
      simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨reserved j (by omega) hp, later j hj hp⟩

private theorem lookup (i n : ℕ) (h : i ≤ n) : a i = (build n).getD (i - 1) 0 := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have len := (history n).2
    rw [build, List.getD_append _ _ _ _ (by omega : i - 1 < (build n).length), ← ih]

theorem distinct : Set.InjOn a (Set.Ici 1) := by
  intro i hi j hj he
  change 1 ≤ i at hi
  change 1 ≤ j at hj
  obtain ⟨⟨_, _, hd, _⟩, len⟩ := history (i + j)
  rw [lookup i (i+j) (by omega), lookup j (i+j) (by omega),
    List.getD_eq_getElem _ 0 (by omega : i-1 < (build (i+j)).length),
    List.getD_eq_getElem _ 0 (by omega : j-1 < (build (i+j)).length)] at he
  have := hd.getElem_inj_iff.mp he
  omega

end SpiralPrefix

theorem OMA.solution : OMA.R_oeis_a253279_R1.H2 := by
  exact SpiralPrefix.distinct
