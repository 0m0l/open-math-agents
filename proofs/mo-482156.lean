import OMAStatements.S_mo_482156

namespace OMA.S_mo_482156

universe u v w x y

variable {T : Type u} {P : Type v} {A : Type w} {G : Type x} {L : Type y}
variable [Group T] [Group P] [Group A] [Group G] [Group L]
variable [TopologicalSpace T] [IsTopologicalGroup T]
variable [TopologicalSpace G] [IsTopologicalGroup G]

private abbrev representationClass {N : Subgroup T} {c : L →* N} (f : Rep N c G) :
    Classes N c G := Quotient.mk (MulAction.orbitRel G (Rep N c G)) f

private theorem classAction_one {N : Subgroup T} [N.Normal] {c : L →* N}
    (hc : PreservesInertia c) (s : Classes N c G) :
    classAction hc 1 s = s := by
  induction s using Quotient.inductionOn with
  | _ f =>
    apply congrArg representationClass
    apply Subtype.ext
    ext a
    change f.1 (MulAut.conjNormal (1 : T)⁻¹ a) = f.1 a
    simp

private theorem classAction_mul {N : Subgroup T} [N.Normal] {c : L →* N}
    (hc : PreservesInertia c) (t u : T) (s : Classes N c G) :
    classAction hc (t * u) s = classAction hc t (classAction hc u s) := by
  induction s using Quotient.inductionOn with
  | _ f =>
    apply congrArg representationClass
    apply Subtype.ext
    ext a
    change f.1 (MulAut.conjNormal (t * u)⁻¹ a) =
      f.1 (MulAut.conjNormal u⁻¹ (MulAut.conjNormal t⁻¹ a))
    rw [mul_inv_rev, map_mul]
    rfl

private theorem fiberActsTrivially {N : Subgroup T} [N.Normal] {c : L →* N}
    (hc : PreservesInertia c) (n : N) (s : Classes N c G) :
    classAction hc n s = s := by
  induction s using Quotient.inductionOn with
  | _ f =>
    apply Quotient.sound
    refine ⟨(f.1 n)⁻¹, ?_⟩
    apply Subtype.ext
    ext a
    change (f.1 n)⁻¹ * f.1 a * ((f.1 n)⁻¹)⁻¹ = f.1 (MulAut.conjNormal ((n : T)⁻¹) a)
    have h : MulAut.conjNormal ((n : T)⁻¹) a = n⁻¹ * a * n := by
      apply Subtype.ext
      simp
    rw [h]
    simp

omit [TopologicalSpace T] [IsTopologicalGroup T] in
private theorem arithmeticSurjective (q : T →* P) (b : P →* A)
    (hA : Function.Surjective (b.comp q)) (hgeom : Function.Surjective (geometricProjection q b)) :
    Function.Surjective q := by
  intro p
  obtain ⟨t, ht⟩ := hA (b p)
  obtain ⟨u, hu⟩ := hgeom ⟨(q t)⁻¹ * p, by
    change b ((q t)⁻¹ * p) = 1
    change b (q t) = b p at ht
    rw [map_mul, map_inv, ht, inv_mul_cancel]⟩
  have hqu : q u = (q t)⁻¹ * p := congrArg Subtype.val hu
  refine ⟨t * (u : T), ?_⟩
  rw [map_mul, hqu, mul_inv_cancel_left]

omit [TopologicalSpace T] [IsTopologicalGroup T] in
private theorem arithmeticKernel (q : T →* P) (b : P →* A) {N : Subgroup T}
    (hN : N ≤ (b.comp q).ker)
    (hex : (fiberInclusion q b hN).range = (geometricProjection q b).ker) :
    q.ker = N := by
  ext t
  constructor
  · intro ht
    have hqt : q t = 1 := ht
    let u : (b.comp q).ker := ⟨t, by simp [MonoidHom.mem_ker, hqt]⟩
    have hu : u ∈ (geometricProjection q b).ker :=
      MonoidHom.mem_ker.mpr (Subtype.ext hqt)
    rw [← hex] at hu
    obtain ⟨n, hn⟩ := hu
    have hv : (n : T) = t := congrArg Subtype.val hn
    exact hv ▸ n.2
  · intro ht
    let u : N := ⟨t, ht⟩
    have hu : fiberInclusion q b hN u ∈ (geometricProjection q b).ker := by
      rw [← hex]
      exact ⟨u, rfl⟩
    exact congrArg Subtype.val (MonoidHom.mem_ker.mp hu)

omit [IsTopologicalGroup G] in
private theorem preconjugateFiberOpen [DiscreteTopology G]
    {N : Subgroup T} [N.Normal] [CompactSpace N] {c : L →* N}
    (hc : PreservesInertia c) (f g : Rep N c G) :
    IsOpen {t : T | preconjugate hc t f = g} := by
  let conjugate (x : T × N) : N := MulAut.conjNormal x.1⁻¹ x.2
  have hconjugate : Continuous conjugate := by
    apply continuous_induced_rng.mpr
    change Continuous (fun x : T × N => ((MulAut.conjNormal x.1⁻¹ x.2 : N) : T))
    simp only [MulAut.conjNormal_apply, inv_inv]
    exact (continuous_fst.inv.mul (continuous_subtype_val.comp continuous_snd)).mul
      continuous_fst
  let eval (x : T × N) : G × G := (f.1 (conjugate x), g.1 x.2)
  have heval : Continuous eval :=
    (f.2.1.comp hconjugate).prodMk (g.2.1.comp continuous_snd)
  let bad : Set (T × N) := {x | (eval x).1 ≠ (eval x).2}
  have hbad : IsClosed bad :=
    (isClosed_discrete {z : G × G | z.1 ≠ z.2}).preimage heval
  have hfiber : {t : T | preconjugate hc t f = g} = (Prod.fst '' bad)ᶜ := by
    ext t
    constructor
    · intro ht hmem
      obtain ⟨⟨_, a⟩, hne, rfl⟩ := hmem
      exact hne (congrArg (fun r : Rep N c G => r.1 a) ht)
    · intro ht
      apply Subtype.ext
      ext a
      by_contra hne
      exact ht ⟨(t, a), hne, rfl⟩
  rw [hfiber]
  exact (isClosedMap_fst_of_compactSpace _ hbad).isOpen_compl

private theorem classActionFiberOpen [DiscreteTopology G]
    {N : Subgroup T} [N.Normal] [CompactSpace N] {c : L →* N}
    (hc : PreservesInertia c) (s s' : Classes N c G) :
    IsOpen {t : T | classAction hc t s = s'} := by
  induction s using Quotient.inductionOn with
  | _ f =>
    rw [isOpen_iff_forall_mem_open]
    intro t ht
    refine ⟨{u | preconjugate hc u f = preconjugate hc t f}, ?_,
      preconjugateFiberOpen hc f (preconjugate hc t f), rfl⟩
    intro u hu
    exact (congrArg representationClass hu).trans ht

private theorem descent [CompactSpace T] [TopologicalSpace P] [T2Space P]
    [DiscreteTopology G] (q : T →* P) (hq : Function.Surjective q)
    (hcontinuous : Continuous q) {N : Subgroup T} [N.Normal]
    (hker : q.ker = N) {c : L →* N} (hc : PreservesInertia c) :
    (∃ e : (T ⧸ N) ≃* P, ∀ t : T, e (QuotientGroup.mk t) = q t) ∧
    ∃! ρ : P →* Equiv.Perm (Classes N c G),
      (∀ (t : T) (s : Classes N c G), ρ (q t) s = classAction hc t s) ∧
      ∀ s s' : Classes N c G, IsOpen {p : P | ρ p s = s'} := by
  have hclosed : IsClosed (N : Set T) := by
    rw [← hker]
    exact isClosed_singleton.preimage hcontinuous
  let : CompactSpace N := isCompact_iff_compactSpace.mp hclosed.isCompact
  have hquotient := hcontinuous.isClosedMap.isQuotientMap hcontinuous hq
  let : MulAction T (Classes N c G) :=
    { smul := classAction hc
      one_smul := classAction_one hc
      mul_smul := classAction_mul hc }
  let α := MulAction.toPermHom T (Classes N c G)
  have hN : N ≤ α.ker := by
    intro t ht
    apply MonoidHom.mem_ker.mpr
    apply Equiv.ext
    exact fiberActsTrivially hc ⟨t, ht⟩
  let e : (T ⧸ N) ≃* P :=
    (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective q hq)
  have he (t : T) : e (QuotientGroup.mk t) = q t := rfl
  have he' (t : T) : e.symm (q t) = QuotientGroup.mk t := by
    rw [← he, MulEquiv.symm_apply_apply]
  let ρ := (QuotientGroup.lift N α hN).comp e.symm.toMonoidHom
  have hρ (t : T) (s : Classes N c G) : ρ (q t) s = classAction hc t s := by
    change (QuotientGroup.lift N α hN) (e.symm (q t)) s = _
    rw [he']
    rfl
  refine ⟨⟨e, he⟩, ρ, ⟨hρ, ?_⟩, ?_⟩
  · intro s s'
    rw [← hquotient.isCoinducing.isOpen_preimage]
    change IsOpen {t : T | ρ (q t) s = s'}
    simp only [hρ]
    exact classActionFiberOpen hc s s'
  · intro σ hσ
    ext p s
    obtain ⟨t, rfl⟩ := hq p
    exact (hσ.1 t s).trans (hρ t s).symm

end OMA.S_mo_482156

open OMA.S_mo_482156 in
theorem OMA.solution : type_of% @OMA.S_mo_482156.main := by
  intro T P A G L _ _ _ _ _ _ _ _ _ _ _ _ _ _ q b hcontinuous N _ hN hA hgeom hex c hc
  obtain ⟨he, hρ⟩ := descent (G := G) q (arithmeticSurjective q b hA hgeom)
    hcontinuous (arithmeticKernel q b hN hex) hc
  exact ⟨he, fiberActsTrivially hc, hρ⟩
