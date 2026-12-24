import OMAStatements.S_isospectral_two_point_planar_crystals_are_congruent
import Mathlib

open OMA.S_isospectral_two_point_planar_crystals_are_congruent

namespace SplitPlane

/-- Negation pairs all vectors on a nonzero lattice shell. -/
theorem parity : ∀ (b : Module.Basis (Fin 2) ℝ Plane) (r : ℝ), r ≠ 0 →
  Even {v ∈ lattice b | ‖v‖ = r}.ncard := by
  intro b r hr
  let S := {v ∈ lattice b | ‖v‖ = r}
  change Even S.ncard
  rcases S.finite_or_infinite with hs | hs
  · rw [Set.ncard_eq_toFinset_card _ hs, ← ZMod.natCast_eq_zero_iff_even]
    suffices (∑ _v ∈ hs.toFinset, (1 : ZMod 2)) = 0 by simpa using this
    refine Finset.sum_involution (fun v _ => -v) (fun _ _ => by decide) ?_ ?_
      (fun v _ => neg_neg v)
    · intro v hv _ he
      have : IsAddTorsionFree Plane := .of_isTorsionFree ℝ Plane
      have hz : v = 0 := neg_eq_self.mp he
      have hnorm : ‖v‖ = r := (hs.mem_toFinset.mp hv).2
      exact hr (by rw [← hnorm, hz, norm_zero])
    · intro v hv
      have h := hs.mem_toFinset.mp hv
      exact hs.mem_toFinset.mpr ⟨(Submodule.span ℤ (Set.range b)).neg_mem h.1,
        (norm_neg v).trans h.2⟩
  · rw [hs.ncard]
    exact ⟨0, rfl⟩

/-- Repeated shifted radii put the shift on a perpendicular bisector. -/
theorem collision : ∀ (b : Module.Basis (Fin 2) ℝ Plane) (t : Plane) (r : ℝ),
  2 ≤ {v ∈ lattice b | ‖v + t‖ = r}.ncard →
  ∃ x y : Plane, x ∈ lattice b ∧ y ∈ lattice b ∧ x ≠ y ∧
    ‖x+t‖ = r ∧ ‖y+t‖ = r ∧ 2 * inner ℝ (x-y) t = ‖y‖^2 - ‖x‖^2 := by
  intro b t r h
  have hf := Set.finite_of_ncard_pos (lt_of_lt_of_le (by decide : 0 < (2 : ℕ)) h)
  obtain ⟨x,y,⟨hx,ex⟩,⟨hy,ey⟩,hne⟩ := (Set.one_lt_ncard_iff hf).mp h
  refine ⟨x,y,hx,hy,hne,ex,ey,?_⟩
  have he : ‖x+t‖ ^ 2 = ‖y+t‖ ^ 2 := by rw [ex,ey]
  rw [norm_add_sq_real,norm_add_sq_real] at he
  rw [inner_sub_left]
  linarith only [he]

/-- A linear isometry carries each shifted shell to its counterpart. -/
theorem mapCounts : ∀ (b c : Module.Basis (Fin 2) ℝ Plane) (f : Plane ≃ₗᵢ[ℝ] Plane),
  f '' lattice b = lattice c → ∀ (t : Plane) (r : ℝ),
  {v ∈ lattice c | ‖v + f t‖ = r}.ncard = {v ∈ lattice b | ‖v + t‖ = r}.ncard := by
  intro b c f hf t r
  have he : f ⁻¹' {v : Plane | ‖v + f t‖ = r} = {v | ‖v + t‖ = r} := by
    simp only [Set.preimage_ofPred_eq, ← map_add, f.norm_map]
  change (lattice c ∩ {v : Plane | ‖v + f t‖ = r}).ncard =
    (lattice b ∩ {v : Plane | ‖v + t‖ = r}).ncard
  rw [← hf, ← Set.image_inter_preimage, he, Set.ncard_image_of_injective _ f.injective]

theorem align : ∀ (b c : Module.Basis (Fin 2) ℝ Plane) (f : Plane ≃ₗᵢ[ℝ] Plane),
  f '' lattice b = lattice c → ∀ t : Plane,
  (t ∉ lattice b → f t ∉ lattice c) ∧ f '' crystal b t = crystal c (f t) := by
  intro b c f h t
  constructor
  · rw [← h]
    exact fun ht hft => ht (f.injective.mem_set_image.mp hft)
  · unfold crystal
    rw [Set.image_union, ← h, Set.image_image, Set.image_image]
    simp only [map_add]

end SplitPlane

namespace OMA.R_isospectral_two_point_planar_crystals_are_congruent_R1
open OMA.S_isospectral_two_point_planar_crystals_are_congruent SplitPlane

/-- Rigidity of the unshifted lattice spectrum at fixed area. -/
def H1 : Prop := ∀ b c : Module.Basis (Fin 2) ℝ Plane, covolume b = covolume c →
  (∀ r : ℝ, {v ∈ lattice b | ‖v‖ = r}.ncard = {v ∈ lattice c | ‖v‖ = r}.ncard) →
  ∃ f : Plane ≃ₗᵢ[ℝ] Plane, f '' lattice b = lattice c

/-- Rigidity of the shifted spectrum for a fixed lattice. -/
def H2 : Prop := ∀ (b : Module.Basis (Fin 2) ℝ Plane) (s t : Plane),
  s ∉ lattice b → t ∉ lattice b →
  (∀ r : ℝ, {v ∈ lattice b | ‖v + s‖ = r}.ncard = {v ∈ lattice b | ‖v + t‖ = r}.ncard) →
  ∃ f : Plane ≃ᵢ Plane, f '' crystal b s = crystal b t

/-- The exceptional case where a repeated shifted radius on the first
side accounts for a larger lattice shell on the second side. -/
def H3 : Prop := ∀ (b c : Module.Basis (Fin 2) ℝ Plane) (s t : Plane),
  s ∉ lattice b → t ∉ lattice c → covolume b = covolume c →
  (∀ r : ℝ, multiplicity b s r = multiplicity c t r) →
  ∀ (r : ℝ) (x y : Plane), x ∈ lattice b → y ∈ lattice b → x ≠ y →
    ‖x+s‖ = r → ‖y+s‖ = r → 2 * inner ℝ (x-y) s = ‖y‖^2 - ‖x‖^2 →
    {v ∈ lattice b | ‖v‖ = r}.ncard + 2 ≤ {v ∈ lattice c | ‖v‖ = r}.ncard →
    ∃ f : Plane ≃ᵢ Plane, f '' crystal b s = crystal c t

theorem discrepancy (he : H3) (b c : Module.Basis (Fin 2) ℝ Plane) (s t : Plane)
    (hs : s ∉ lattice b) (ht : t ∉ lattice c) (hd : covolume b = covolume c)
    (hm : ∀ r : ℝ, multiplicity b s r = multiplicity c t r)
    (r : ℝ) (hl : {v ∈ lattice b | ‖v‖ = r}.ncard < {v ∈ lattice c | ‖v‖ = r}.ncard) :
    ∃ f : Plane ≃ᵢ Plane, f '' crystal b s = crystal c t := by
  have hn : r ≠ 0 := by
    intro hr
    subst r
    have hz (a : Module.Basis (Fin 2) ℝ Plane) :
        {v ∈ lattice a | ‖v‖ = 0} = {0} := by
      ext v
      simp [lattice]
      rintro rfl
      exact Submodule.zero_mem _
    rw [hz,hz] at hl
    exact lt_irrefl _ hl
  obtain ⟨u,hu⟩ := parity b r hn
  obtain ⟨v,hv⟩ := parity c r hn
  have h := hm r
  unfold OMA.S_isospectral_two_point_planar_crystals_are_congruent.multiplicity at h
  obtain ⟨x,y,hx,hy,hxy,h1,h2,h3⟩ := collision b s r (by omega)
  exact he b c s t hs ht hd hm r x y hx hy hxy h1 h2 h3 (by omega)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_isospectral_two_point_planar_crystals_are_congruent.main := by
  intro ha hb hc b c s t hs ht hd hm
  by_cases hl : ∀ r : ℝ, {v ∈ lattice b | ‖v‖ = r}.ncard = {v ∈ lattice c | ‖v‖ = r}.ncard
  · obtain ⟨f,hf⟩ := ha b c hd hl
    obtain ⟨hnot,hmap⟩ := align b c f hf s
    obtain ⟨g,hg⟩ := hb c (f s) t (hnot hs) ht (by
      intro r
      rw [mapCounts b c f hf s r]
      have h := hm r
      unfold OMA.S_isospectral_two_point_planar_crystals_are_congruent.multiplicity at h
      rw [hl r] at h
      exact Nat.add_left_cancel h)
    refine ⟨f.toIsometryEquiv.trans g,?_⟩
    change (fun x => g (f x)) '' crystal b s = _
    rw [← Set.image_image, hmap,hg]
  obtain ⟨r,hr⟩ := not_forall.mp hl
  rcases lt_or_gt_of_ne hr with h|h
  · exact discrepancy hc b c s t hs ht hd hm r h
  obtain ⟨f,hf⟩ := discrepancy hc c b t s ht hs hd.symm (fun q => (hm q).symm) r h
  exact ⟨f.symm,by rw [← hf, Set.image_image]; simp⟩

end OMA.R_isospectral_two_point_planar_crystals_are_congruent_R1
