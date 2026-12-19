import OMAStatements.S_mo_283395
import Mathlib.Tactic

namespace W17P283395
open OMA.S_mo_283395

lemma precomp_bij {α β : Type} (F : β → Type) (e : α → β) (he : Function.Bijective e) :
    Function.Bijective (fun (w : ∀ b, F b) (a : α) => w (e a)) := by
  have h : (fun (w : ∀ b, F b) (a : α) => w (e a)) =
      ⇑(Equiv.piCongrLeft F (Equiv.ofBijective e he)).symm := by
    funext w a
    rw [Equiv.piCongrLeft_symm_apply]
    rfl
  rw [h]
  exact Equiv.bijective _

lemma pc_bij {k G Z X Y : Type} [CommRing k] [Group G]
    (D : RegularCoverData G Z X Y) (V : VecBundle k X) (z : Z) :
    Function.Bijective (pullbackComparison D V z) :=
  precomp_bij (fun x : {x : X // D.f x = D.p z} => V.fiber x.1) _ (D.eval_bij z)

noncomputable def pcEquiv {k G Z X Y : Type} [CommRing k] [Group G]
    (D : RegularCoverData G Z X Y) (V : VecBundle k X) (z : Z) :
    (pushforward D.f V).fiber (D.p z) ≃ (sumPullback D V).fiber z :=
  Equiv.ofBijective _ (pc_bij D V z)

lemma pcEquiv_symm_pc {k G Z X Y : Type} [CommRing k] [Group G]
    (D : RegularCoverData G Z X Y) (V : VecBundle k X) (z : Z)
    (w : (pushforward D.f V).fiber (D.p z)) :
    (pcEquiv D V z).symm (pullbackComparison D V z w) = w :=
  Equiv.ofBijective_symm_apply_apply _ _ _

lemma pc_pcEquiv_symm {k G Z X Y : Type} [CommRing k] [Group G]
    (D : RegularCoverData G Z X Y) (V : VecBundle k X) (z : Z)
    (v : (sumPullback D V).fiber z) :
    pullbackComparison D V z ((pcEquiv D V z).symm v) = v :=
  Equiv.ofBijective_apply_symm_apply _ _ _

lemma sig_eq {k X Y : Type} [CommRing k] (f : X → Y) (V : VecBundle k X) (y₁ y₂ : Y)
    (h : y₁ = y₂) (w : (pushforward f V).fiber y₂) :
    (⟨y₁, (fun x : {x : X // f x = y₁} => w ⟨x.1, x.2.trans h⟩ : (pushforward f V).fiber y₁)⟩ :
      TotalSpace (pushforward f V)) = ⟨y₂, w⟩ := by
  subst h; rfl

lemma pc_equivariant {k G Z X Y : Type} [CommRing k] [Group G]
    (D : RegularCoverData G Z X Y) (V : VecBundle k X) (z : Z) (g : G)
    (w : (pushforward D.f V).fiber (D.p z)) :
    fiberAct D V g z (pullbackComparison D V z w) =
      pullbackComparison D V (D.act g z)
        (fun x => w ⟨x.1, x.2.trans ((D.p_orbit z (D.act g z)).mpr ⟨g, rfl⟩).symm⟩) := rfl

noncomputable def PhiMap {k G Z X Y : Type} [CommRing k] [Group G]
    (D : RegularCoverData G Z X Y) (V : VecBundle k X) :
    QuotientBundle D V → TotalSpace (pushforward D.f V) :=
  Quotient.lift (fun e : TotalSpace (sumPullback D V) =>
      (⟨D.p e.1, (pcEquiv D V e.1).symm e.2⟩ : TotalSpace (pushforward D.f V)))
    (by
      rintro ⟨z, v⟩ _ ⟨g, rfl⟩
      obtain ⟨w, rfl⟩ := (pc_bij D V z).2 v
      show (⟨D.p z, (pcEquiv D V z).symm (pullbackComparison D V z w)⟩ :
          TotalSpace (pushforward D.f V)) =
        ⟨D.p (D.act g z), (pcEquiv D V (D.act g z)).symm
          (fiberAct D V g z (pullbackComparison D V z w))⟩
      rw [pc_equivariant, pcEquiv_symm_pc]
      refine (sig_eq D.f V _ _ ((D.p_orbit z (D.act g z)).mpr ⟨g, rfl⟩).symm w).symm.trans ?_
      exact congrArg (Sigma.mk (D.p (D.act g z))) (pcEquiv_symm_pc D V (D.act g z) _).symm)

lemma phi_mk {k G Z X Y : Type} [CommRing k] [Group G]
    (D : RegularCoverData G Z X Y) (V : VecBundle k X) (z : Z) (v : (sumPullback D V).fiber z) :
    PhiMap D V ⟦⟨z, v⟩⟧ = ⟨D.p z, (pcEquiv D V z).symm v⟩ := rfl

lemma part1 {k G Z X Y : Type} [CommRing k] [Group G]
    (D : RegularCoverData G Z X Y) (V : VecBundle k X) :
    ∃ Φ : QuotientBundle D V → TotalSpace (pushforward D.f V),
        Function.Bijective Φ ∧
        (∀ q : QuotientBundle D V, (Φ q).1 = quotientProj D V q) ∧
        (∀ (z : Z) (v : (sumPullback D V).fiber z),
          ∃ w : (pushforward D.f V).fiber (D.p z),
            Φ ⟦⟨z, v⟩⟧ = ⟨D.p z, w⟩ ∧ pullbackComparison D V z w = v) ∧
        (∀ (z : Z) (w : (pushforward D.f V).fiber (D.p z)),
          Φ ⟦⟨z, pullbackComparison D V z w⟩⟧ = ⟨D.p z, w⟩) := by
  refine ⟨PhiMap D V, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro q₁ q₂ h
    induction q₁ using Quotient.inductionOn with
    | h e₁ =>
    induction q₂ using Quotient.inductionOn with
    | h e₂ =>
    rcases e₁ with ⟨z₁, v₁⟩
    rcases e₂ with ⟨z₂, v₂⟩
    rw [phi_mk, phi_mk] at h
    have hp : D.p z₁ = D.p z₂ := congrArg Sigma.fst h
    obtain ⟨g, rfl⟩ := (D.p_orbit z₁ z₂).mp hp
    have hq : (⟦⟨z₁, v₁⟩⟧ : QuotientBundle D V) = ⟦⟨D.act g z₁, fiberAct D V g z₁ v₁⟩⟧ :=
      Quotient.sound ⟨g, rfl⟩
    have h2 : PhiMap D V ⟦⟨D.act g z₁, fiberAct D V g z₁ v₁⟩⟧ =
        PhiMap D V ⟦⟨D.act g z₁, v₂⟩⟧ := by
      rw [← hq, phi_mk, phi_mk]; exact h
    rw [phi_mk, phi_mk] at h2
    have h3 := eq_of_heq (Sigma.mk.inj h2).2
    have h4 := (pcEquiv D V (D.act g z₁)).symm.injective h3
    rw [hq, h4]
  · rintro ⟨y, w⟩
    obtain ⟨z, rfl⟩ := D.p_surj y
    exact ⟨⟦⟨z, pullbackComparison D V z w⟩⟧, by rw [phi_mk, pcEquiv_symm_pc]⟩
  · intro q
    induction q using Quotient.inductionOn with
    | h e => rfl
  · intro z v
    exact ⟨(pcEquiv D V z).symm v, rfl, pc_pcEquiv_symm D V z v⟩
  · intro z w
    rw [phi_mk, pcEquiv_symm_pc]

lemma part3 {k G Z X Y : Type} [CommRing k] [Group G]
    (D : RegularCoverData G Z X Y) (V : VecBundle k X) (y : Y) :
    Function.Bijective (pushforwardToInvSections D V y) := by
  obtain ⟨z₀, rfl⟩ := D.p_surj y
  constructor
  · intro w₁ w₂ h
    have h1 : pullbackComparison D V z₀ w₁ = pullbackComparison D V z₀ w₂ :=
      congrArg (fun s => s.1 ⟨z₀, rfl⟩) h
    exact (pc_bij D V z₀).1 h1
  · intro s
    refine ⟨(pcEquiv D V z₀).symm (s.1 ⟨z₀, rfl⟩), ?_⟩
    apply Subtype.ext
    funext z h
    obtain ⟨z1, hz1⟩ := z
    obtain ⟨g, rfl⟩ := (D.p_orbit z₀ z1).mp hz1.symm
    have hs := s.2 g ⟨z₀, rfl⟩
    have hs' := congrFun hs h
    have hw := congrFun (pc_pcEquiv_symm D V z₀ (s.1 ⟨z₀, rfl⟩)) (deckAct D h g)
    exact hw.trans hs'.symm


lemma part4 (G Z : Type) [Group G] (act : G → Z → Z)
    (act_one : ∀ z : Z, act 1 z = z)
    (act_mul : ∀ (g₁ g₂ : G) (z : Z), act (g₁ * g₂) z = act g₁ (act g₂ z))
    (hfree : ∀ (g : G) (z : Z), act g z = z → g = 1) (H : Subgroup G) :
    ∃ D : RegularCoverData G Z
          (Quotient (subgroupOrbitSetoid act act_one act_mul H))
          (Quotient (groupOrbitSetoid act act_one act_mul)),
          D.act = act ∧
          (∀ z : Z, D.p z = Quotient.mk (groupOrbitSetoid act act_one act_mul) z) ∧
          (∀ z : Z, D.f (Quotient.mk (subgroupOrbitSetoid act act_one act_mul H) z) = D.p z) := by
  let SH := subgroupOrbitSetoid act act_one act_mul H
  let SG := groupOrbitSetoid act act_one act_mul
  let fq : Quotient SH → Quotient SG := Quotient.lift (fun z => Quotient.mk SG z) (by
      rintro a b ⟨h, rfl⟩
      exact Quotient.sound ⟨h.1, rfl⟩)
  have hfq : ∀ z, fq (Quotient.mk SH z) = Quotient.mk SG z := fun z => rfl
  let HS : Set (Z → Quotient SH) := { h | ∃ g : G, h = fun z => Quotient.mk SH (act g z) }
  have hover : ∀ h ∈ HS, ∀ z : Z, fq (h z) = Quotient.mk SG z := by
    rintro h ⟨g, rfl⟩ z
    rw [hfq]
    exact Quotient.sound ⟨g⁻¹, by rw [← act_mul, inv_mul_cancel, act_one]⟩
  have hmem : ∀ h ∈ HS, ∀ g : G, (fun z => h (act g z)) ∈ HS := by
    rintro h ⟨g', rfl⟩ g
    exact ⟨g' * g, funext fun z => by rw [act_mul]⟩
  refine ⟨{ act := act, act_one := act_one, act_mul := act_mul,
            p := Quotient.mk SG, f := fq,
            p_surj := Quotient.mk_surjective,
            p_orbit := fun z₁ z₂ => ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩,
            HomSet := HS,
            hom_over := hover,
            hom_act_mem := hmem,
            eval_bij := ?_ }, rfl, fun z => rfl, fun z => rfl⟩
  intro z
  constructor
  · rintro ⟨h₁, g₁, rfl⟩ ⟨h₂, g₂, rfl⟩ hh
    have hh' : Quotient.mk SH (act g₁ z) = Quotient.mk SH (act g₂ z) := congrArg Subtype.val hh
    obtain ⟨η, hη⟩ := Quotient.exact hh'
    have h1 : act (g₂⁻¹ * (η.1 * g₁)) z = z := by
      rw [act_mul, act_mul, hη, ← act_mul, inv_mul_cancel, act_one]
    have h2 : η.1 * g₁ = g₂ := by
      have := hfree _ _ h1
      rw [inv_mul_eq_one] at this
      exact this.symm
    apply Subtype.ext
    funext w
    change Quotient.mk SH (act g₁ w) = Quotient.mk SH (act g₂ w)
    rw [← h2, act_mul]
    exact Quotient.sound ⟨η, rfl⟩
  · rintro ⟨xq, hx⟩
    induction xq using Quotient.inductionOn with
    | h z'' =>
    have hx' : Quotient.mk SG z = Quotient.mk SG z'' := hx.symm
    obtain ⟨g, hg⟩ := Quotient.exact hx'
    refine ⟨⟨fun w => Quotient.mk SH (act g w), g, rfl⟩, ?_⟩
    apply Subtype.ext
    change Quotient.mk SH (act g z) = Quotient.mk SH z''
    rw [hg]

end W17P283395

open W17P283395 OMA.S_mo_283395 in
theorem OMA.solution : type_of% @OMA.S_mo_283395.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k G Z X Y _ _ D V
    exact part1 D V
  · intro k G Z X Y _ _ D V z
    exact ⟨pc_bij D V z, fun g w => pc_equivariant D V z g w⟩
  · intro k G Z X Y _ _ D V y
    exact part3 D V y
  · intro G Z _ act act_one act_mul hfree H
    exact part4 G Z act act_one act_mul hfree H
