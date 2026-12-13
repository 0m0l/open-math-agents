import OMAStatements.S_arxiv_2103_09177
import Mathlib

open Set

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_09177.main := by
  intro F ι _ classes risk empirical penalty erm chosen hbdd herm hmin hsel best
  refine ⟨fun hdev => ?_, fun hmono hpmono opt hopt hoptmin hdev => ?_⟩
  · refine le_csInf ⟨_, chosen, rfl⟩ ?_
    rintro _ ⟨r, rfl⟩
    have hne : (risk '' classes r).Nonempty := ⟨_, ⟨erm r, herm r, rfl⟩⟩
    have key : risk (erm chosen) - 2 * penalty r ≤ sInf (risk '' classes r) := by
      apply le_csInf hne
      rintro _ ⟨f, hf, rfl⟩
      have h1 := abs_le.mp (hdev chosen (erm chosen) (herm chosen))
      have h2 := abs_le.mp (hdev r f hf)
      have h3 := hsel r
      have h4 := hmin r f hf
      linarith [h1.1, h1.2, h2.1, h2.2]
    simp only
    linarith
  · have hpen : ∀ r, 0 ≤ penalty r := by
      intro r
      have := (hdev r (opt r) (hopt r)).1
      linarith
    refine le_csInf ⟨_, chosen, rfl⟩ ?_
    rintro _ ⟨r, rfl⟩
    have hleast : IsLeast (risk '' classes r) (risk (opt r)) :=
      ⟨⟨opt r, hopt r, rfl⟩, by
        rintro _ ⟨f, hf, rfl⟩
        exact hoptmin r f hf⟩
    simp only
    rw [hleast.csInf_eq]
    have key : risk (erm chosen) ≤ risk (opt r) + 3 * penalty r := by
      rcases le_or_gt chosen r with hcr | hrc
      · have hf : erm chosen ∈ classes r := hmono hcr (herm chosen)
        have A := (hdev r (erm chosen) hf).1
        have S1 := hsel r
        have S2 := hmin r (opt r) (hopt r)
        have P1 := hpen r
        have P2 := hpen chosen
        linarith
      · have hor : opt r ∈ classes chosen := hmono hrc.le (hopt r)
        have A := (hdev chosen (erm chosen) (herm chosen)).1
        have B := (hdev chosen (opt r) hor).2
        have C := hmin chosen (opt chosen) (hopt chosen)
        have D := hoptmin chosen (erm chosen) (herm chosen)
        have E := hoptmin chosen (opt r) hor
        have S1 := hsel r
        have S2 := hmin r (opt r) (hopt r)
        have P1 := hpen r
        have P2 := hpen chosen
        linarith
    linarith
