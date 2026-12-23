import OMAStatements.S_mo_368654
import Mathlib

open OMA.S_mo_368654

namespace OMA.P_mo_368654
open Set OMA.S_mo_368654

section
variable {G H I : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [IsTopologicalGroup G] [IsTopologicalGroup H] [T2Space H]

lemma graph_eq {s : I → G} (hs : (Subgroup.closure (range s)).topologicalClosure = ⊤)
    (ρ : G →* H) (hρ : Continuous ρ) :
    closedGraph s (fun i => ρ (s i)) = ((MonoidHom.id G).prod ρ).range := by
  have hφ : Topology.IsClosedEmbedding ((MonoidHom.id G).prod ρ) :=
    ⟨isEmbedding_graph hρ, by
      convert isClosed_eq (hρ.comp continuous_fst) (continuous_snd (X := G))
      aesop⟩
  apply SetLike.coe_injective
  show closure (Subgroup.closure (range ((MonoidHom.id G).prod ρ ∘ s)) : Set (G × H)) = _
  rw [range_comp, ← MonoidHom.map_closure, Subgroup.coe_map, hφ.closure_image_eq,
    ← Subgroup.topologicalClosure_coe, hs]
  simp

lemma uniq {s : I → G} (hs : (Subgroup.closure (range s)).topologicalClosure = ⊤)
    (ρ τ : G →* H) (hρ : Continuous ρ) (hτ : Continuous τ) (h : ∀ i, ρ (s i) = τ (s i)) :
    ρ = τ := by
  ext g
  have : (g, ρ g) ∈ ((MonoidHom.id G).prod τ).range := by
    rw [← graph_eq hs τ hτ, ← funext h, graph_eq hs ρ hρ]
    exact ⟨g, rfl⟩
  obtain ⟨a, ha⟩ := this
  simp [Prod.ext_iff] at ha
  obtain ⟨rfl, ha⟩ := ha
  exact ha.symm

lemma graph_homeo {s : I → G} (hs : (Subgroup.closure (range s)).topologicalClosure = ⊤)
    (ρ : G →* H) (hρ : Continuous ρ) :
    IsHomeomorph (first s (fun i => ρ (s i))) :=
  isHomeomorph_iff_exists_inverse.2 ⟨continuous_fst.comp continuous_subtype_val,
    fun g => ⟨(g, ρ g), graph_eq hs ρ hρ ▸ ⟨g, rfl⟩⟩,
    fun ⟨x, hx⟩ => by
      rw [graph_eq hs ρ hρ] at hx
      obtain ⟨a, rfl⟩ := hx
      rfl,
    fun _ => rfl, (continuous_id.prodMk hρ).subtype_mk _⟩

noncomputable def toRep {s : I → G} {A : I → H} (h : IsHomeomorph (first s A)) : G →* H :=
  (second s A).comp (MulEquiv.ofBijective (first s A) h.bijective).symm.toMonoidHom

lemma toRep_cont {s : I → G} {A : I → H} (h : IsHomeomorph (first s A)) :
    Continuous (toRep h) :=
  (continuous_snd.comp continuous_subtype_val).comp (h.homeomorph _).symm.continuous

lemma toRep_s {s : I → G} {A : I → H} (h : IsHomeomorph (first s A)) (i : I) :
    toRep h (s i) = A i :=
  congrArg (second s A) ((MulEquiv.ofBijective (first s A) h.bijective).symm_apply_apply
    ⟨(s i, A i), Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨i, rfl⟩)⟩)

end

noncomputable def fam (t : ℂ) : FreeGroup Bool →* MatrixUnits 2 ℂ :=
  FreeGroup.lift fun b => Matrix.GeneralLinearGroup.mkOfDetNeZero
    (if b then !![t, 1 - t ^ 2; 1, -t] else !![1, 0; 0, -1])
    (by cases b <;> simp [Matrix.det_fin_two_of]; ring_nf; norm_num)

end OMA.P_mo_368654

open OMA.P_mo_368654 in
theorem OMA.solution : type_of% @OMA.S_mo_368654.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G I k _ _ _ _ _ _ _ n s p hs
    let toT : Reps n s p → Tuples n s p := fun ρ =>
      ⟨fun i => ρ.val (s i), fun i => ρ.2.2 i, graph_homeo hs ρ.1 ρ.2.1⟩
    let toR : Tuples n s p → Reps n s p := fun A =>
      ⟨toRep A.2.2, toRep_cont A.2.2, fun i => by rw [toRep_s]; exact A.2.1 i⟩
    refine ⟨⟨{ toFun := toT
               invFun := toR
               left_inv := fun ρ => Subtype.ext
                  (uniq hs (toRep (toT ρ).2.2) ρ.1 (toRep_cont (toT ρ).2.2) ρ.2.1
                    (fun i => toRep_s (toT ρ).2.2 i))
               right_inv := fun A => Subtype.ext (funext fun i => toRep_s A.2.2 i) },
             fun ρ i => rfl⟩, ?_⟩
    intro ρ τ U
    constructor
    · intro h i
      exact h _
    · intro h g
      exact DFunLike.congr_fun (uniq hs ((MulAut.conj U).toMonoidHom.comp ρ.1) τ.1
        ((continuous_const.mul ρ.2.1).mul continuous_const) τ.2.1 h) g
  · intro k _ d r n R p
    constructor
    · rintro ⟨ρ, hρ⟩
      refine ⟨fun i => ρ (generator R i), hρ, fun j => ?_⟩
      have hcomp : FreeGroup.lift (fun i => ρ (generator R i)) =
          ρ.comp (QuotientGroup.mk' (Subgroup.normalClosure (Set.range R))) := by
        ext i
        simp [generator]
      rw [hcomp, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
        (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure (Set.mem_range_self j)), map_one]
    · rintro ⟨A, hA, hR⟩
      refine ⟨QuotientGroup.lift _ (FreeGroup.lift A) ?_, fun i => ?_⟩
      · apply Subgroup.normalClosure_le_normal
        rintro _ ⟨j, rfl⟩
        exact hR j
      · simp [generator, QuotientGroup.lift_mk, hA]
  · refine ⟨fam, fun t i => ?_, fun s t U h => ?_⟩
    · cases i <;>
        simp [fam, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.charpoly_fin_two,
          Matrix.trace_fin_two, Matrix.det_fin_two_of] <;> ring
    · have key : U * (fam s (FreeGroup.of false) * fam s (FreeGroup.of true)) * U⁻¹ =
          fam t (FreeGroup.of false) * fam t (FreeGroup.of true) := by
        rw [← h false, ← h true]
        group
      have := congrArg (fun V : MatrixUnits 2 ℂ => Matrix.trace V.val) key
      simp only [Units.val_mul] at this
      rw [Matrix.trace_units_conj] at this
      simp [fam, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.trace_fin_two] at this
      linear_combination this / 2
