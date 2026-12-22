import OMAStatements.S_arxiv_2103_09177
import Mathlib

open Set

private lemma oracle {F I : Type} (c : I → Set F) (R : F → ℝ) (p : I → ℝ)
    (i : I) (x b : ℝ) (hne : ∀ r, (c r).Nonempty)
    (h : ∀ r f, f ∈ c r → x ≤ R f + p r) :
    x - b ≤ sInf (range fun r => sInf (R '' c r) - b + p r) := by
  apply le_csInf
  · exact ⟨_, i, rfl⟩
  · rintro _ ⟨r, rfl⟩
    have H : x - p r ≤ sInf (R '' c r) := by
      apply le_csInf
      · exact (hne r).image R
      · rintro _ ⟨f, hf, rfl⟩
        linarith [h r f hf]
    linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_09177.main := by
  intro F I inst c R E p m i hb hm he hs
  dsimp only
  have hn : ∀ r, (c r).Nonempty := fun r => ⟨_, hm r⟩
  constructor
  · intro hd
    apply oracle c R (fun r => 2 * p r) i _ _ hn
    intro r f hf
    linarith [(abs_le.mp (hd i _ (hm i))).2, (abs_le.mp (hd r f hf)).1, he r f hf, hs r]
  · intro hc hp o ho hmin hd
    apply oracle c R (fun r => 3 * p r) i _ _ hn
    intro r f hf
    have pos (j : I) := (hd j _ (ho j)).1
    have sel := hs r
    have cmp := he r _ (ho r)
    have mn := hmin r f hf
    rcases le_total i r with h | h
    · have H := (hd r _ (hc h (hm i))).1
      linarith [pos i, pos r]
    · have H := (hd i _ (hm i)).1
      have G := (hd i _ (hc h (ho r))).2
      linarith [he i _ (ho i), pos i, pos r]
