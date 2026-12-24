import OMAStatements.S_mo_283395
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Sigma.Basic

open OMA.S_mo_283395

namespace CoverProof

variable {k G Z X Y : Type} [CommRing k] [Group G]
  (D : RegularCoverData G Z X Y) (V : VecBundle k X)

lemma comparison (z : Z) : Function.Bijective (pullbackComparison D V z) := by
  let e := Equiv.ofBijective _ (D.eval_bij z)
  exact (Equiv.piCongrLeft' (fun x : {x // D.f x = D.p z} => V.fiber x.1) e.symm).bijective

noncomputable def project (a : TotalSpace (sumPullback D V)) :
    TotalSpace (pushforward D.f V) :=
  ⟨D.p a.1, (Equiv.ofBijective _ (comparison D V a.1)).symm a.2⟩

lemma project_eval (z : Z) (w : (pushforward D.f V).fiber (D.p z)) :
    project D V ⟨z, pullbackComparison D V z w⟩ = ⟨D.p z, w⟩ :=
  congrArg (Sigma.mk (D.p z)) ((Equiv.ofBijective _ (comparison D V z)).symm_apply_apply w)

lemma project_section (y : Y) (w : (pushforward D.f V).fiber y)
    (z : Z) (hz : D.p z = y) :
    project D V ⟨z, (pushforwardToInvSections D V y w).1 ⟨z, hz⟩⟩ = ⟨y, w⟩ := by
  subst y
  exact project_eval D V z w

lemma invariant (a b : TotalSpace (sumPullback D V))
    (h : (totalSetoid D V).r a b) : project D V a = project D V b := by
  obtain ⟨g, rfl⟩ := h
  obtain ⟨z, v⟩ := a
  obtain ⟨w, rfl⟩ := (comparison D V z).2 v
  rw [project_eval]
  exact (project_section D V (D.p z) w (D.act g z)
    ((D.p_orbit _ _).mpr ⟨g, rfl⟩).symm).symm

lemma sections (y : Y) : Function.Bijective (pushforwardToInvSections D V y) := by
  obtain ⟨z, rfl⟩ := D.p_surj y
  let a : {t // D.p t = D.p z} := ⟨z, rfl⟩
  constructor
  · intro u v h
    apply (comparison D V z).1
    exact congrArg (fun s : invSections D V (D.p z) => s.1 a) h
  · intro s
    obtain ⟨w, hw⟩ := (comparison D V z).2 (s.1 a)
    refine ⟨w, Subtype.ext ?_⟩
    funext b
    obtain ⟨t, ht⟩ := b
    obtain ⟨g, rfl⟩ := (D.p_orbit z t).mp ht.symm
    exact (congrArg (fiberAct D V g z) hw).trans (s.2 g a).symm

lemma separates (a b : TotalSpace (sumPullback D V))
    (h : project D V a = project D V b) : (totalSetoid D V).r a b := by
  obtain ⟨z, v⟩ := a
  obtain ⟨t, u⟩ := b
  have hp : D.p z = D.p t := congrArg Sigma.fst h
  obtain ⟨g, rfl⟩ := (D.p_orbit z t).mp hp
  refine ⟨g, ?_⟩
  have he := (invariant D V ⟨z, v⟩ _ ⟨g, rfl⟩).symm.trans h
  let e := Equiv.ofBijective _ (comparison D V (D.act g z))
  apply congrArg (Sigma.mk (D.act g z))
  apply e.symm.injective
  exact sigma_mk_injective he

end CoverProof

open CoverProof

theorem OMA.solution : type_of% @OMA.S_mo_283395.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k G Z X Y _ _ D V
    let F : QuotientBundle D V → TotalSpace (pushforward D.f V) :=
      Quotient.lift (project D V) (invariant D V)
    refine ⟨F, ⟨?_, ?_⟩, ?_, ?_, project_eval D V⟩
    · intro a b
      refine Quotient.inductionOn₂ a b ?_
      intro u v h
      exact Quotient.sound (separates D V u v h)
    · rintro ⟨y, w⟩
      obtain ⟨z, rfl⟩ := D.p_surj y
      exact ⟨⟦⟨z, pullbackComparison D V z w⟩⟧, project_eval D V z w⟩
    · intro q
      exact Quotient.inductionOn q (fun _ => rfl)
    · intro z v
      obtain ⟨w, rfl⟩ := (comparison D V z).2 v
      exact ⟨w, project_eval D V z w, rfl⟩
  · intro k G Z X Y _ _ D V z
    exact ⟨comparison D V z, fun _ _ => rfl⟩
  · intro k G Z X Y _ _ D V y
    exact sections D V y
  · intro G Z _ act one mul free H
    let S := subgroupOrbitSetoid act one mul H
    let T := groupOrbitSetoid act one mul
    let q := Quotient.mk S
    let p := Quotient.mk T
    let f : Quotient S → Quotient T := Quotient.lift p (by
      intro a b h
      obtain ⟨u, hu⟩ := h
      exact Quotient.sound (s := T) ⟨u.1, hu⟩)
    let L : G → Z → Quotient S := fun g z => q (act g z)
    have cancel (a b : G) (z : Z) (h : act a z = act b z) : a = b := by
      apply inv_mul_eq_one.mp
      apply free _ z
      rw [mul, ← h, ← mul, inv_mul_cancel, one]
    refine ⟨{ act := act
              act_one := one
              act_mul := mul
              p := p
              f := f
              p_surj := ?_
              p_orbit := ?_
              HomSet := Set.range L
              hom_over := ?_
              hom_act_mem := ?_
              eval_bij := ?_ }, rfl, fun _ => rfl, fun _ => rfl⟩
    · intro y
      exact Quotient.inductionOn y (fun z => ⟨z, rfl⟩)
    · intro a b
      exact ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩
    · rintro _ ⟨g, rfl⟩ z
      exact (Quotient.sound (s := T) (a := z) (b := act g z) ⟨g, rfl⟩).symm
    · rintro _ ⟨g, rfl⟩ u
      refine ⟨g * u, ?_⟩
      funext z
      exact congrArg q (mul g u z)
    · intro z
      constructor
      · rintro ⟨_, g, rfl⟩ ⟨_, u, rfl⟩ h
        have he : q (act g z) = q (act u z) := congrArg Subtype.val h
        obtain ⟨v, hv⟩ := Quotient.exact he
        have eq := cancel (v.1 * g) u z ((mul _ _ _).trans hv)
        apply Subtype.ext
        funext t
        exact Quotient.sound (s := S) ⟨v, (mul v.1 g t).symm.trans
          (congrArg (fun a => act a t) eq)⟩
      · rintro ⟨x, hx⟩
        obtain ⟨t, rfl⟩ := Quotient.exists_rep x
        have he : p z = p t := hx.symm
        obtain ⟨g, hg⟩ := Quotient.exact he
        exact ⟨⟨L g, ⟨g, rfl⟩⟩, Subtype.ext (congrArg q hg)⟩
