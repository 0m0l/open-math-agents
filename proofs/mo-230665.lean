import OMAStatements.S_mo_230665
import Mathlib
open OMA.S_mo_230665

private lemma cs (b x) : coord (sheet b x) = x := by by_cases h : x = 0 <;> simp [sheet, h, coord]

theorem OMA.solution : type_of% @OMA.S_mo_230665.main := by
  have inj : ∀ b, Function.Injective (sheet b) := fun b _ _ h => by simpa [cs] using congrArg coord h
  refine ⟨fun G X _ _ _ _ => ⟨fun _ => Iff.rfl, fun U hU => ?_⟩, fun b => ?_, ?_, ?_, ?_⟩
  · change IsOpen (Quotient.mk (MulAction.orbitRel G X) ⁻¹' (Quotient.mk _ '' U))
    convert isOpen_iUnion fun g : G => hU.preimage (continuous_const_smul g)
    ext x; simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    exact ⟨fun ⟨y, hy, h⟩ => let ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 (Quotient.exact h));
      ⟨g, by simpa [hg] using hy⟩,
      fun ⟨g, hg⟩ => ⟨g • x, hg, Quotient.sound (MulAction.orbitRel_apply.2 ⟨g, rfl⟩)⟩⟩
  · refine .of_continuous_injective_isOpenMap (continuous_def.2 fun _ h => h b) (inj b) fun U hU a => ?_
    by_cases hab : a = b
    · subst a; simpa [(inj b).preimage_image] using hU
    · convert hU.inter (isOpen_compl_singleton (x := (0 : ℝ))); ext x
      refine ⟨fun ⟨y, hy, h⟩ => ?_, fun ⟨hx, hn⟩ => ⟨x, hx, by simp [sheet, show x ≠ 0 from hn]⟩⟩
      have : y = x := by simpa [cs] using congrArg coord h
      subst y; exact ⟨hy, fun h0 => by subst x; simp [sheet, Ne.symm hab] at h⟩
  · rintro (⟨x, h⟩ | b)
    · exact ⟨false, x, dif_neg h⟩
    · exact ⟨b, 0, dif_pos rfl⟩
  · exact fun _ _ => ⟨id, contDiff_id, fun _ _ h => by simpa [cs] using congrArg coord h⟩
  · intro h
    obtain ⟨U, V, hU, hV, hu, hv, hd⟩ := t2_separation (show Line.origin false ≠ Line.origin true from fun e => by cases e)
    obtain ⟨x, ⟨hx, hy⟩, hn⟩ := mem_closure_iff.1 (show (0 : ℝ) ∈ closure ({0} : Set ℝ)ᶜ by rw [closure_compl_singleton]; trivial)
      _ ((hU false).inter (hV true)) (by simpa [sheet] using And.intro hu hv)
    exact Set.disjoint_left.1 hd hx (by simpa [Set.mem_preimage, sheet, show x ≠ 0 from hn] using hy)
