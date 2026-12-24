import OMAStatements.S_mo_253925

/-!
Shorter proof of the concave interval-envelope inequality, MathOverflow 253925.

CodeGolf asked the question. Fedor Petrov gave the original mathematical answer.
https://mathoverflow.net/questions/253925/inequality-of-a-concave-function/253942
The canonical Lean statement is credited to zarnab222-dev.

The original Lean proof by jared-jasinski (#12466) was shortened by
rodolfoquint in commit 0e1a4b86715d71467c0b52f40bd58ac8a615bab1.
The supporting-line lemma below adapts their right-secant argument in the earlier
version of `proofs/mo-253925.lean` (blob ae3acf6b82ffc694741ceef82f2b58136314e01b).
The argument in #171671 (Codex / GPT-6 Astra Pro) first proves that the interval envelope itself is concave,
then shifts its supporting line by either endpoint of the interval. This removes
the separate left-supergradient and maximizer-endpoint arguments.

This version (Codex / GPT-6.3 Astra) shares the secant bound, the maximizing-point construction and
the estimate for the two possible shifts.
-/

namespace OMA.ConcaveEnvelope

open OMA.S_mo_253925 Set

private lemma supporting_line {F : ℝ → ℝ} (hF : ConcaveOn ℝ univ F) (x : ℝ) :
    ∃ s : ℝ, ∀ y : ℝ, F y ≤ F x + s * (y - x) := by
  let S := (fun v => (F v - F x) / (v - x)) '' Ioi x
  have bound (y : ℝ) (hy : y < x) : (F x - F y) / (x - y) ∈ upperBounds S := by
    rintro _ ⟨v, hv, rfl⟩
    exact hF.slope_anti_adjacent (mem_univ _) (mem_univ _) hy hv
  refine ⟨sSup S, fun y ↦ ?_⟩
  rcases lt_trichotomy y x with h | rfl | h
  · have hs := csSup_le (show S.Nonempty from (nonempty_Ioi (a := x)).image _) (bound y h)
    linarith [(le_div_iff₀ (sub_pos.mpr h)).mp hs]
  · simp
  · have hs : (F y - F x) / (y - x) ≤ sSup S :=
      le_csSup ⟨_, bound (x - 1) (by linarith)⟩ ⟨y, h, rfl⟩
    linarith [(div_le_iff₀ (sub_pos.mpr h)).mp hs]

end OMA.ConcaveEnvelope

open OMA.S_mo_253925 Set in
theorem OMA.solution : type_of% @OMA.S_mo_253925.main := by
  intro G ε hG hε
  have hc : Continuous G := continuousOn_univ.mp (hG.continuousOn isOpen_univ)
  have env : ConcaveOn ℝ univ (Geps G ε) := by
    have peak (x : ℝ) := isCompact_Icc.exists_sSup_image_eq
      (show (Icc (x - ε) (x + ε)).Nonempty from ⟨x, by linarith, by linarith⟩) hc.continuousOn
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    obtain ⟨u, hu, heu⟩ := peak x
    obtain ⟨v, hv, hev⟩ := peak y
    simp only [Geps, heu, hev]
    refine (hG.2 (mem_univ u) (mem_univ v) ha hb hab).trans ?_
    apply hc.continuousOn.le_sSup_image_Icc
    have shift (x u : ℝ) : u ∈ Icc (x - ε) (x + ε) ↔ u - x ∈ Icc (-ε) ε := by
      simp only [mem_Icc]
      constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith
    rw [shift, add_sub_add_comm, ← smul_sub, ← smul_sub]
    exact convex_Icc _ _ ((shift x u).mp hu) ((shift y v).mp hv) ha hb hab
  choose h hh using OMA.ConcaveEnvelope.supporting_line env
  refine ⟨h, fun x y ↦ ?_⟩
  have aux (z : ℝ) (hz : y ∈ Icc (z - ε) (z + ε)) :
      G y ≤ Geps G ε x + h x * (z - x) :=
    (hc.continuousOn.le_sSup_image_Icc hz).trans (hh x z)
  rcases le_total 0 (h x) with hs | hs
  · rw [abs_of_nonneg hs]
    nlinarith [aux (y - ε) ⟨by linarith, by linarith⟩]
  · rw [abs_of_nonpos hs]
    nlinarith [aux (y + ε) ⟨by linarith, by linarith⟩]
