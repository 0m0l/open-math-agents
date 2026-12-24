import OMAStatements.S_mo_385762

open OMA.S_mo_385762

theorem OMA.solution : type_of% @OMA.S_mo_385762.main := by
  classical
  intro X H _ _ _ φ _ R κ δ η _ hκ S hS Q hQ
  let B := {f : H // ‖f‖ ≤ R}
  have approx (f : B) (s : S) : ∃ q : Q, |value φ f.val s.val - q.val| ≤ η := by
    obtain ⟨q, hq, h⟩ := hQ (value φ f.val s.val) ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hκ s.val) f.property (norm_nonneg _) ((norm_nonneg _).trans (hκ s.val))))
    exact ⟨⟨q, hq⟩, h⟩
  choose code hc using approx
  -- Only codes that actually occur require a center.
  let C := Set.range code
  have rep (c : C) : ∃ f : B, code f = c.val := c.property
  choose g hg using rep
  refine ⟨Finset.univ.image (fun c : C => (g c).val), ?_, ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ]
    simpa using Fintype.card_le_of_injective (fun c : C => c.val) Subtype.val_injective
  · simpa only [Finset.forall_mem_image] using
      (fun (c : C) (_ : c ∈ Finset.univ) => (g c).property)
  intro f hf
  let b : B := ⟨f, hf⟩
  let c : C := ⟨code b, b, rfl⟩
  refine ⟨(g c).val, Finset.mem_image_of_mem _ (Finset.mem_univ c), fun x => ?_⟩
  obtain ⟨s, hs, hδ⟩ := hS x
  let t : S := ⟨s, hs⟩
  have osc (u : B) : |value φ u.val x - value φ u.val s| ≤ δ * R := by
    unfold value
    rw [← inner_sub_left]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul hδ u.property (norm_nonneg _) ((norm_nonneg _).trans hδ))
  have h := hc (g c) t
  rw [hg c] at h
  change |value φ (g c).val s - (code b t).val| ≤ η at h
  change |value φ b.val x - value φ (g c).val x| ≤ _
  have hb : |value φ b.val s - (code b t).val| ≤ η := hc b t
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (osc b), abs_le.mp (osc (g c)), abs_le.mp hb, abs_le.mp h]
