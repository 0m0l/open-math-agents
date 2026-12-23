import OMAStatements.S_mo_499695
import Mathlib

open OMA.S_mo_499695 in
theorem OMA.solution : type_of% @OMA.S_mo_499695.main := by
  have hc : Cardinal.mk (Set.univ : Set (ℕ → ℕ)) = Cardinal.continuum := by
    rw [Cardinal.mk_univ, ← Cardinal.power_def]; simp
  have hle : ∀ P : Set (ℕ → ℕ) → Prop, ¬ P Set.univ → characteristic P ≤ Cardinal.continuum := by
    intro P hP
    rw [← hc]
    exact csInf_le' ⟨Set.univ, hP, rfl⟩
  have h1 : ∀ P : Set (ℕ → ℕ) → Prop, ¬ P Set.univ → (Old P ↔ characteristic P = Cardinal.continuum) := by
    intro P hP
    constructor
    · intro hO
      apply le_antisymm (hle P hP)
      apply le_csInf (⟨_, Set.univ, hP, rfl⟩ : Set.Nonempty {k : Cardinal | ∃ X : Set (ℕ → ℕ), ¬ P X ∧ Cardinal.mk X = k})
      rintro k ⟨X, hX, rfl⟩
      by_contra hlt
      exact hX (hO X (not_le.1 hlt))
    · intro he X hX
      by_contra hnP
      have : characteristic P ≤ Cardinal.mk X := csInf_le' ⟨X, hnP, rfl⟩
      rw [he] at this
      exact absurd hX (not_lt.2 this)
  refine ⟨h1, ?_, ?_, ?_⟩
  · intro P Q hP hQ
    have a := h1 P hP
    have b := h1 Q hQ
    have a2 := hle P hP
    have b2 := hle Q hQ
    refine ⟨?_, ?_⟩
    · constructor
      · intro h
        by_cases hp : characteristic P < Cardinal.continuum
        · exact Or.inl hp
        · exact Or.inr (b.1 (h (a.2 (le_antisymm a2 (not_lt.1 hp)))))
      · rintro (h | h) hO
        · exact absurd (a.1 hO) (ne_of_lt h)
        · exact b.2 h
    · intro hpq hO
      apply b.2
      exact le_antisymm b2 ((a.1 hO).symm.le.trans hpq)
  · intro k l hkl hlc
    obtain ⟨Xl, -, hXl⟩ := (Cardinal.le_mk_iff_exists_subset (s := (Set.univ : Set (ℕ → ℕ)))).1 (hc ▸ hlc.le)
    obtain ⟨Xk, -, hXk⟩ := (Cardinal.le_mk_iff_exists_subset (s := (Set.univ : Set (ℕ → ℕ)))).1 (hc ▸ (hkl.trans hlc).le)
    have hch : ∀ m : Cardinal, (∃ X : Set (ℕ → ℕ), Cardinal.mk X = m) →
        characteristic (fun X => Cardinal.mk X < m) = m := by
      rintro m ⟨X, hX⟩
      apply le_antisymm
      · exact csInf_le' ⟨X, by simp [hX], hX⟩
      · apply le_csInf (⟨_, X, by simp [hX], rfl⟩ : Set.Nonempty {k' : Cardinal | ∃ Y : Set (ℕ → ℕ), ¬ (fun X : Set (ℕ → ℕ) => Cardinal.mk X < m) Y ∧ Cardinal.mk Y = k'})
        rintro k' ⟨Y, hY, rfl⟩
        exact not_lt.1 hY
    refine ⟨fun X => Cardinal.mk X < l, fun X => Cardinal.mk X < k, fun X => Iff.rfl, fun X => Iff.rfl,
      by simp only [hc]; exact not_lt.2 hlc.le, by simp only [hc]; exact not_lt.2 (hkl.trans hlc).le,
      hch l ⟨_, hXl⟩, hch k ⟨_, hXk⟩, ?_, ?_⟩
    · intro hO
      exfalso
      have := hO Xl (by rw [hXl]; exact hlc)
      simp only [hXl, lt_self_iff_false] at this
    · rw [hch l ⟨_, hXl⟩, hch k ⟨_, hXk⟩]
      exact not_le.2 hkl
  · apply h1
    rintro ⟨f, hf⟩
    have := hf (fun n => f n + 1) (Set.mem_univ _)
    simp at this
    exact Set.infinite_univ this
