import OMAStatements.S_arxiv_2111_01770
import Mathlib

theorem OMA.rs_one (j : ℕ) : OMA.S_arxiv_2111_01770.rightSquare (2 * j + 1) 1 = 0 := by
  unfold OMA.S_arxiv_2111_01770.rightSquare
  rw [if_neg]
  rintro ⟨-, h⟩
  have : 2 * j + 1 - 1 = 2 * j := by omega
  rw [this] at h
  exact (Nat.not_odd_iff_even.mpr (even_two_mul j)) h

theorem OMA.rs_even (j : ℕ) (hj : Even j) : OMA.S_arxiv_2111_01770.rightSquare (2 * j + 1) j = 1 := by
  unfold OMA.S_arxiv_2111_01770.rightSquare
  have e : 2 * j + 1 - j = j + 1 := by omega
  rw [e, if_pos ⟨by omega, hj.add_one⟩, Nat.choose_succ_self_right]
  obtain ⟨t, rfl⟩ := hj
  push_cast
  have h2 : (t : ZMod 2) + t = 2 * t := by ring
  rw [h2, show (2 : ZMod 2) = 0 from rfl]
  simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_01770.main := by
  open OMA.S_arxiv_2111_01770 in
  refine ⟨OMA.rs_one, ?_⟩
  intro j _hj
  rcases Nat.even_or_odd j with he | ho
  · have hr := OMA.rs_even j he
    refine ⟨?_, ?_⟩
    · intro c hc
      have := hc he
      subst this
      refine ⟨fun h => absurd he h, ?_⟩
      simp [towerDifferential, he]
    · intro z _hz hd
      simp only [towerDifferential, if_pos he, hr, one_mul, Prod.mk_eq_zero, true_and] at hd
      refine ⟨0, ⟨fun _ => rfl, z.2, ?_⟩, ?_⟩
      · simp only [towerDifferential, if_pos he, hr, one_mul]
        ext <;> simp [hd]
      · rintro c ⟨hc, -⟩
        exact hc he
  · have hne : ¬ Even j := Nat.not_even_iff_odd.mpr ho
    refine ⟨?_, ?_⟩
    · intro c _hc
      refine ⟨fun _ => rfl, ?_⟩
      simp [towerDifferential, hne]
    · intro z hz _hd
      have hz2 : z.2 = 0 := hz hne
      refine ⟨z.1, ⟨fun h => absurd h hne, 0, ?_⟩, ?_⟩
      · simp only [towerDifferential, if_neg hne]
        ext <;> simp [hz2]
      · rintro c ⟨-, x, hx⟩
        simp only [towerDifferential, if_neg hne] at hx
        rw [hx]
        simp
