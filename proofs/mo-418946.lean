import OMAStatements.S_mo_418946
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open OMA.S_mo_418946

theorem OMA.solution : type_of% @OMA.S_mo_418946.main := by
  have hmaps_f : Set.MapsTo f (Set.Ico (0 : ℝ) 1) (Set.Ici (0 : ℝ)) := by
    rintro t ⟨ht0, ht1⟩
    exact div_nonneg ht0 (by linarith)
  have hmaps_g : Set.MapsTo g (Set.Ici (0 : ℝ)) (Set.Ico (0 : ℝ) 1) := by
    intro s hs
    rw [Set.mem_Ici] at hs
    have hpos : 0 < 1 + s := by linarith
    refine ⟨div_nonneg hs hpos.le, ?_⟩
    simp only [g]
    rw [div_lt_one hpos]
    linarith
  have hleft : Set.LeftInvOn g f (Set.Ico (0 : ℝ) 1) := by
    rintro t ⟨_, ht1⟩
    have h1 : 1 - t ≠ 0 := by linarith
    simp only [f, g]
    field_simp [h1]
    ring
  have hright : Set.RightInvOn g f (Set.Ici (0 : ℝ)) := by
    intro s hs
    rw [Set.mem_Ici] at hs
    have h1 : 1 + s ≠ 0 := by linarith
    simp only [f, g]
    field_simp [h1]
    ring
  have hinv : Set.InvOn g f (Set.Ico (0 : ℝ) 1) (Set.Ici (0 : ℝ)) := ⟨hleft, hright⟩
  have hbij : Set.BijOn f (Set.Ico (0 : ℝ) 1) (Set.Ici (0 : ℝ)) :=
    hinv.bijOn hmaps_f hmaps_g
  have hmono : StrictMonoOn f (Set.Ico (0 : ℝ) 1) := by
    rintro a ⟨_, ha1⟩ b ⟨_, hb1⟩ hab
    have hpa : 0 < 1 - a := by linarith
    have hpb : 0 < 1 - b := by linarith
    simp only [f]
    rw [div_lt_div_iff₀ hpa hpb]
    nlinarith
  have hdf : ∀ t : ℝ, t < 1 → HasDerivAt f ((1 - t)⁻¹ ^ 2) t := fun t ht => by
    have h1 : 1 - t ≠ 0 := by linarith
    have hnum : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
    have hden : HasDerivAt (fun x : ℝ => 1 - x) (-1) t :=
      ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).congr_deriv (by ring)
    have hd := hnum.div hden h1
    refine hd.congr_deriv ?_
    field_simp [h1]
    ring
  have hdg : ∀ s : ℝ, 0 ≤ s → HasDerivAt g ((1 + s)⁻¹ ^ 2) s := fun s hs => by
    have h1 : 1 + s ≠ 0 := by linarith
    have hnum : HasDerivAt (fun x : ℝ => x) 1 s := hasDerivAt_id s
    have hden : HasDerivAt (fun x : ℝ => 1 + x) 1 s :=
      (hasDerivAt_id s).const_add (1 : ℝ)
    have hd := hnum.div hden h1
    refine hd.congr_deriv ?_
    field_simp [h1]
    ring
  refine ⟨hbij, hinv, hmono, hdf, hdg, fun t ht => ?_⟩
  have hft : 0 ≤ f t := hmaps_f ht
  rw [(hdg (f t) hft).deriv]
  have h1 : 1 - t ≠ 0 := by linarith [ht.2]
  simp only [f]
  field_simp [h1]
  ring
