import OMAStatements.S_mse_2994725

-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)

open OMA.S_mse_2994725
open CategoryTheory CategoryTheory.Limits Subgroup
open scoped OMA.S_mse_2994725 commutatorElement

namespace OMA.P_mse_2994725

universe u

theorem kernel_subgroup {X Q : GrpCat.{u}} (q : X ⟶ Q) (H : Subgroup X)
    (h : q.hom.ker = H) :
    IsKernelInclusion (GrpCat.ofHom H.subtype) q := by
  have w : GrpCat.ofHom H.subtype ≫ q = 0 := by
    apply GrpCat.ext
    intro x
    change q.hom x.val = 1
    exact MonoidHom.mem_ker.mp (h.symm ▸ x.property)
  refine ⟨w, ⟨KernelFork.IsLimit.ofι _ w ?_ ?_ ?_⟩⟩
  · intro W g hg
    exact GrpCat.ofHom (g.hom.codRestrict H fun x => by
      rw [← h]
      exact congrArg (fun f : W ⟶ Q => f.hom x) hg)
  · intro W g hg
    apply GrpCat.ext
    intro x
    rfl
  · intro W g hg m hm
    apply GrpCat.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun f : W ⟶ X => f.hom x) hm

theorem quotient_kernel {K X Q : GrpCat.{u}} {i : K ⟶ X} {q : X ⟶ Q}
    (h : IsKernelInclusion i q) : q.hom.ker ≤ i.hom.range := by
  obtain ⟨w, ⟨l⟩⟩ := h
  let j : GrpCat.of q.hom.ker ⟶ X := GrpCat.ofHom q.hom.ker.subtype
  have hj : j ≫ q = 0 := by
    apply GrpCat.ext
    intro x
    exact x.property
  obtain ⟨m, hm⟩ := KernelFork.IsLimit.lift' l j hj
  intro x hx
  exact ⟨m ⟨x, hx⟩, congrArg (fun f : GrpCat.of q.hom.ker ⟶ X => f.hom ⟨x, hx⟩) hm⟩

theorem solvable_ker {K X Q : GrpCat.{u}} {i : K ⟶ X} {q : X ⟶ Q}
    (h : IsKernelInclusion i q) [Group.IsSolvable K] : Group.IsSolvable q.hom.ker := by
  have ⟨w, _⟩ := h
  let f : K →* q.hom.ker := i.hom.codRestrict _ fun x =>
    congrArg (fun g : K ⟶ Q => g.hom x) w
  apply Group.isSolvable_of_surjective (f := f)
  intro x
  obtain ⟨y, hy⟩ := quotient_kernel h x.property
  exact ⟨y, Subtype.ext hy⟩

theorem cat_to_group {X : GrpCat.{u}} (h : CategoricalSolvable AbelianQuotient X) :
    Group.IsSolvable X := by
  induction h with
  | zero hz =>
    letI := GrpCat.subsingleton_of_isZero hz
    infer_instance
  | extension i q hk he ha _ ih =>
    obtain ⟨A, ⟨e⟩⟩ := ha
    haveI : Group.IsSolvable _ := ih
    haveI : Group.IsSolvable _ := Group.isSolvable_of_surjective
      (f := e.groupIsoToMulEquiv.toMonoidHom) e.groupIsoToMulEquiv.surjective
    exact Group.isSolvable_of_ker_le_range i.hom q.hom (quotient_kernel hk)

theorem derived_commutator_map (X : Type u) [Group X] (n : ℕ) :
    (derivedSeries (commutator X) n).map (commutator X).subtype =
      derivedSeries X (n + 1) := by
  induction n with
  | zero => simp [← MonoidHom.range_eq_map]
  | succ n ih => rw [derivedSeries_succ, map_commutator, ih] <;> rfl

theorem group_to_cat_aux (n : ℕ) (X : GrpCat.{u}) (h : derivedSeries X n = ⊥) :
    CategoricalSolvable AbelianQuotient X := by
  induction n generalizing X with
  | zero =>
    haveI : Subsingleton X := ⟨fun a b => by
      have ht : (⊤ : Subgroup X) = ⊥ := h
      have ha : a = 1 := Subgroup.mem_bot.mp (ht ▸ Subgroup.mem_top a)
      have hb : b = 1 := Subgroup.mem_bot.mp (ht ▸ Subgroup.mem_top b)
      exact ha.trans hb.symm⟩
    exact .zero (GrpCat.isZero_of_subsingleton X)
  | succ n ih =>
    let H := commutator X
    let Q := GrpCat.of (Abelianization X)
    let q : X ⟶ Q := GrpCat.ofHom Abelianization.of
    refine .extension (GrpCat.ofHom H.subtype) q
      (kernel_subgroup q H (Abelianization.ker_of X))
      ((GrpCat.epi_iff_surjective q).mpr (QuotientGroup.mk'_surjective H))
      ⟨CommGrpCat.of (Abelianization X), ⟨Iso.refl Q⟩⟩ (ih (GrpCat.of H) ?_)
    apply map_subtype_inj.mp
    rw [Subgroup.map_bot]
    exact (derived_commutator_map X n).trans h

theorem group_to_cat {X : GrpCat.{u}} (h : Group.IsSolvable X) :
    CategoricalSolvable AbelianQuotient X := by
  obtain ⟨n, hn⟩ := h
  exact group_to_cat_aux n X hn

theorem finite_probe (Q : GrpCat.{u}) : Finite (GroupProbe ⟶ Q) ↔ Finite Q := by
  constructor
  · intro h
    exact Finite.of_injective (fun x : Q => GrpCat.ofHom (FreeGroup.lift (fun _ : PUnit => x)))
      (fun x y e => by
        have he := congrArg (fun f : GroupProbe ⟶ Q => f.hom (FreeGroup.of PUnit.unit)) e
        simpa using he)
  · intro h
    apply Finite.of_injective (fun f : GroupProbe ⟶ Q => f.hom (FreeGroup.of PUnit.unit))
    intro f g e
    apply GrpCat.hom_ext
    apply FreeGroup.lift.symm.injective
    funext a
    cases a
    exact e

end OMA.P_mse_2994725

open OMA.P_mse_2994725

theorem OMA.solution : type_of% @OMA.S_mse_2994725.main := by
  intro X
  refine ⟨⟨cat_to_group, group_to_cat⟩, ?_⟩
  constructor
  · rintro ⟨K, Q, i, q, hk, he, hf, hs⟩
    haveI : Finite Q := (finite_probe Q).mp hf
    haveI : Group.IsSolvable K := cat_to_group hs
    exact ⟨q.hom.ker, inferInstance, solvable_ker hk⟩
  · rintro ⟨H, hf, hs⟩
    let N := H.normalCore
    let Q := GrpCat.of (X ⧸ N)
    let q : X ⟶ Q := GrpCat.ofHom (QuotientGroup.mk' N)
    haveI : Group.IsSolvable H := hs
    have hn : Group.IsSolvable N :=
      Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective H.normalCore_le)
    exact ⟨GrpCat.of N, Q, GrpCat.ofHom N.subtype, q,
      kernel_subgroup q N (QuotientGroup.ker_mk' N),
      (GrpCat.epi_iff_surjective q).mpr (QuotientGroup.mk'_surjective N),
      (finite_probe Q).mpr inferInstance, group_to_cat hn⟩
