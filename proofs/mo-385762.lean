import OMAStatements.S_mo_385762

open OMA.S_mo_385762

theorem OMA.solution : type_of% @OMA.S_mo_385762.main := by
  classical
  intro X H _ _ _ feature _ R κ δ η hR hκ S hS Q hQ
  have hval (f : H) (hf : ‖f‖ ≤ R) (x : X) :
      |value feature f x| ≤ κ * R := by
    calc
      |value feature f x| ≤ ‖feature x‖ * ‖f‖ := by
        simpa [value] using (abs_real_inner_le_norm (feature x) f)
      _ ≤ κ * R := mul_le_mul (hκ x) hf (norm_nonneg f)
        (le_trans (norm_nonneg (feature x)) (hκ x))
  have hdiff (f : H) (hf : ‖f‖ ≤ R) (x s : X)
      (hxs : ‖feature x - feature s‖ ≤ δ) :
      |value feature f x - value feature f s| ≤ R * δ := by
    have heq : value feature f x - value feature f s =
        inner ℝ (feature x - feature s) f := by
      simp [value, inner_sub_left]
    rw [heq]
    calc
      |inner ℝ (feature x - feature s) f| ≤
          ‖feature x - feature s‖ * ‖f‖ := abs_real_inner_le_norm _ _
      _ ≤ δ * R := mul_le_mul hxs hf (norm_nonneg f)
        (le_trans (norm_nonneg (feature x - feature s)) hxs)
      _ = R * δ := mul_comm _ _
  let good : (↥S → ↥Q) → H := fun a =>
    if h : ∃ g : H, ‖g‖ ≤ R ∧
        ∀ s : ↥S, |value feature g s - (a s : ℝ)| ≤ η then
      Classical.choose h
    else
      0
  have good_spec (a : ↥S → ↥Q)
      (h : ∃ g : H, ‖g‖ ≤ R ∧
        ∀ s : ↥S, |value feature g s - (a s : ℝ)| ≤ η) :
      ‖good a‖ ≤ R ∧
        ∀ s : ↥S, |value feature (good a) s - (a s : ℝ)| ≤ η := by
    simp only [good, dif_pos h]
    exact Classical.choose_spec h
  have good_norm (a : ↥S → ↥Q) : ‖good a‖ ≤ R := by
    by_cases h : ∃ g : H, ‖g‖ ≤ R ∧
        ∀ s : ↥S, |value feature g s - (a s : ℝ)| ≤ η
    · exact (good_spec a h).1
    · have hgood : good a = 0 := by
        unfold good
        exact dif_neg h
      rw [hgood, norm_zero]
      exact hR
  let centers : Finset H := Finset.univ.image good
  refine ⟨centers, ?_, ?_, ?_⟩
  · calc
      centers.card ≤ (Finset.univ : Finset (↥S → ↥Q)).card := by
        exact Finset.card_image_le
      _ = Q.card ^ S.card := by simp
  · intro g hg
    change g ∈ Finset.univ.image good at hg
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hg
    exact good_norm a
  · intro f hf
    have hq : ∀ s : ↥S, ∃ q : ↥Q,
        |value feature f s - (q : ℝ)| ≤ η := by
      intro s
      obtain ⟨q, hqQ, hq⟩ := hQ (value feature f s) (hval f hf s)
      exact ⟨⟨q, hqQ⟩, hq⟩
    choose a ha using hq
    have hex : ∃ g : H, ‖g‖ ≤ R ∧
        ∀ s : ↥S, |value feature g s - (a s : ℝ)| ≤ η :=
      ⟨f, hf, ha⟩
    refine ⟨good a, ?_, ?_⟩
    · change good a ∈ Finset.univ.image good
      exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
    · intro x
      obtain ⟨s, hs, hxs⟩ := hS x
      have hfx : |value feature f x - value feature f s| ≤ R * δ :=
        hdiff f hf x s hxs
      have hgx : |value feature (good a) x - value feature (good a) s| ≤ R * δ :=
        hdiff (good a) (good_spec a hex).1 x s hxs
      have hfa : |value feature f s - (a ⟨s, hs⟩ : ℝ)| ≤ η :=
        ha ⟨s, hs⟩
      have hga : |value feature (good a) s - (a ⟨s, hs⟩ : ℝ)| ≤ η :=
        (good_spec a hex).2 ⟨s, hs⟩
      apply abs_le.mpr
      have hfx' := abs_le.mp hfx
      have hgx' := abs_le.mp hgx
      have hfa' := abs_le.mp hfa
      have hga' := abs_le.mp hga
      constructor <;> linarith
