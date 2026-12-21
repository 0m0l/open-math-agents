import OMAStatements.S_mo_103646
import Mathlib

-- Problem: mo-103646
-- Upstream: https://mathoverflow.net/questions/103646
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Metric Set Topology OMA.S_mo_103646
open scoped RealInnerProductSpace ContDiff

namespace OMA.Aux_mo_103646

lemma paths : PathConnectedSpace Direction := by
  apply isPathConnected_iff_pathConnectedSpace.mp
  apply isPathConnected_sphere _ _ zero_le_one
  rw [← Module.finrank_eq_rank]
  norm_num [Space]

lemma connectedQ (s : Setoid Direction) : PathConnectedSpace (Quotient s) := by
  let := paths
  exact Quotient.mk_surjective.pathConnectedSpace continuous_quotient_mk'

lemma sep (s : Setoid Direction) :
    T1Space (Quotient s) ↔ ∀ n : Direction, IsClosed {m | s.r m n} := by
  have eq (n : Direction) :
      {m | s.r m n} = Quotient.mk s ⁻¹' {Quotient.mk s n} := by
    ext m
    exact ⟨Quotient.sound, Quotient.exact⟩
  simp only [eq]
  constructor
  · intro _ n
    exact isClosed_singleton.preimage continuous_quotient_mk'
  · intro h
    constructor
    intro x
    obtain ⟨n, rfl⟩ := Quotient.mk_surjective x
    exact ⟨(h n).isOpen_compl⟩

noncomputable def axis (i : Fin 3) : Direction :=
  ⟨EuclideanSpace.single i 1, by simp⟩

noncomputable def L : Space →L[ℝ] ℝ := innerSL ℝ (axis 0).val

lemma emptyContour (n : Direction) : contour L n = ∅ ↔ L n.val ≠ 0 := by
  unfold contour
  simp only [L.fderiv, image_eq_empty]
  constructor
  · intro h hn
    have hz : (0 : Space) ∈ {x | L x = 0 ∧ L n.val = 0} := ⟨map_zero _, hn⟩
    rw [h] at hz
    exact hz
  · intro hn
    exact eq_empty_of_forall_notMem fun _ h => hn h.2

lemma relate (k : ℕ∞ω) (n m : Direction) (h : L n.val = 0 ↔ L m.val = 0) :
    Quotient.mk (types L k) n = Quotient.mk (types L k) m := by
  let R := (ℝ ∙ (n.val - m.val))ᗮ.reflection
  have hr : R n.val = m.val := by
    apply Submodule.reflection_sub
    simp
  have hi (x : Space) : ⟪m.val, R x⟫ = ⟪n.val, x⟫ := by
    rw [← hr, R.inner_map_map]
  apply Quotient.sound
  refine ⟨R.toHomeomorph, R.toContinuousLinearEquiv.contDiff,
    R.symm.toContinuousLinearEquiv.contDiff, ?_, ?_⟩
  · change R '' plane n = plane m
    ext y
    obtain ⟨x, rfl⟩ := R.surjective y
    rw [R.injective.mem_set_image]
    simp only [plane, mem_ofPred_eq, hi]
  · change R '' contour L n = contour L m
    by_cases hn : L n.val = 0
    · have he : R (axis 0).val = (axis 0).val := by
        apply Submodule.reflection_mem_subspace_eq_self
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_right]
        exact sub_eq_zero.mpr (hn.trans (h.mp hn).symm)
      have hl (x : Space) : L (R x) = L x := by
        change ⟪(axis 0).val, R x⟫ = ⟪(axis 0).val, x⟫
        exact (congrArg (fun z => ⟪z, R x⟫) he.symm).trans (R.inner_map_map _ _)
      have hp (x : Space) : R (project n x) = project m (R x) := by
        simp only [project, map_sub, map_smul, hi, hr]
      simp only [contour, L.fderiv, hn, h.mp hn, and_true]
      ext y
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨R x, (hl x).trans hx, (hp x).symm⟩
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨x, rfl⟩ := R.surjective z
        exact ⟨_, ⟨x, (hl x).symm.trans hz, rfl⟩, hp x⟩
    · rw [(emptyContour n).mpr hn, (emptyContour m).mpr (mt h.mpr hn), image_empty]

end OMA.Aux_mo_103646

open OMA.Aux_mo_103646

theorem OMA.solution : type_of% @OMA.S_mo_103646.main := by
  constructor
  · intro f _ k
    refine ⟨inferInstance, connectedQ _, sep _, ?_⟩
    intro j hj
    have respects : ∀ ⦃n m⦄, (types f k).r n m → (types f j).r n m := by
      rintro n m ⟨e, he, hi, hp, hc⟩
      exact ⟨e, he.of_le hj, hi.of_le hj, hp, hc⟩
    refine ⟨Quotient.map id (sa := types f k) (sb := types f j) respects, ?_, fun _ => rfl⟩
    apply (isQuotientMap_quotient_mk' (s := types f k)).of_comp_isQuotientMap
    exact isQuotientMap_quotient_mk' (s := types f j)
  · have h0 : L (axis 0).val = 1 := by
      change ⟪(axis 0).val, (axis 0).val⟫ = 1
      simp
    have h1 : L (axis 1).val = 0 := by
      change ⟪(axis 0).val, (axis 1).val⟫ = 0
      simp [axis, EuclideanSpace.inner_single_left]
    refine ⟨L, ⟨L.contDiff, ?_⟩, ?_⟩
    · intro x _
      rw [L.fderiv]
      intro y
      exact ⟨y • (axis 0).val, by simp [h0]⟩
    intro k
    let q := Quotient.mk (types L k)
    let a := q (axis 0)
    let b := q (axis 1)
    have ha (n : Direction) : q n = a ↔ contour L n = ∅ := by
      constructor
      · intro he
        obtain ⟨e, _, _, _, hc⟩ := Quotient.exact he
        rw [(emptyContour (axis 0)).mpr (by rw [h0]; exact one_ne_zero)] at hc
        exact image_eq_empty.mp hc
      · intro he
        apply relate
        simp [(emptyContour n).mp he, h0]
    have hab : a ≠ b := by
      intro he
      exact (emptyContour _).mp ((ha _).mp he.symm) h1
    have cover (c : Quotient (types L k)) : c = a ∨ c = b := by
      obtain ⟨n, rfl⟩ := Quotient.mk_surjective c
      by_cases hn : L n.val = 0
      · right
        exact relate k n (axis 1) (by simp [hn, h1])
      · exact Or.inl ((ha n).mpr ((emptyContour n).mpr hn))
    have op : IsOpen ({a} : Set (Quotient (types L k))) := by
      change IsOpen (q ⁻¹' {a})
      have eq : q ⁻¹' {a} = {n : Direction | L n.val ≠ 0} := by
        ext n
        exact (ha n).trans (emptyContour n)
      rw [eq]
      exact isOpen_ne_fun (L.continuous.comp continuous_subtype_val) continuous_const
    refine ⟨a, b, hab, cover, op, ?_, ha⟩
    intro hb
    let := connectedQ (types L k)
    have cl : IsClosed ({a} : Set (Quotient (types L k))) := by
      have eq : ({a} : Set (Quotient (types L k)))ᶜ = {b} := by
        ext c
        exact ⟨fun h => (cover c).resolve_left h, fun h he => hab (he.symm.trans h)⟩
      exact ⟨eq.symm ▸ hb⟩
    have full := (show IsClopen {a} from ⟨cl, op⟩).eq_univ (singleton_nonempty a)
    exact hab (show b ∈ ({a} : Set _) by rw [full]; trivial).symm
