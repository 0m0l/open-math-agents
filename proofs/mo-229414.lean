import OMAStatements.S_mo_229414
import Mathlib

-- Problem: mo-229414
-- Upstream: https://mathoverflow.net/questions/229414
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_229414
open OMA.S_mo_229414 Representation
variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    {ρ : Representation k G V}

lemma crit : IsSemisimpleRepresentation ρ ↔
    ∀ W : Subrepresentation ρ, ∃ f : V →ₗ[k] V, (∀ v, f v ∈ W) ∧
      (∀ w, w ∈ W → f w = w) ∧ ∀ g v, f (ρ g v) = ρ g (f v) := by
  constructor
  · intro h W
    obtain ⟨U, hu⟩ := exists_isCompl W
    have hc : IsCompl W.toSubmodule U.toSubmodule :=
      ⟨disjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hu.inf_eq_bot),
       codisjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hu.sup_eq_top)⟩
    let f := W.toSubmodule.projection U.toSubmodule hc
    have a (v : V) (hv : v ∈ W) : f v = v := Submodule.projection_apply_left hc ⟨v,hv⟩
    have b (v : V) (hv : v ∈ U) : f v = 0 := Submodule.projection_apply_right hc ⟨v,hv⟩
    have d (v : V) : v ∈ W.toSubmodule ⊔ U.toSubmodule := hc.sup_eq_top.symm ▸
      (Submodule.mem_top : v ∈ (⊤ : Submodule k V))
    refine ⟨f, ?_, a, ?_⟩
    · intro v
      obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp (d v)
      rwa [map_add, a x hx, b y hy, add_zero]
    · intro g v
      obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp (d v)
      rw [map_add, map_add, map_add, a x hx, b y hy, a _ (W.apply_mem_toSubmodule g hx),
        b _ (U.apply_mem_toSubmodule g hy), add_zero, add_zero]
  · intro h
    constructor
    intro W
    obtain ⟨f,a,b,c⟩ := h W
    let U : Subrepresentation ρ := ⟨LinearMap.ker f, fun g v hv => by
      change f (ρ g v) = 0
      rw [c, show f v = 0 from hv, map_zero]⟩
    refine ⟨U, disjoint_iff.mpr (Subrepresentation.toSubmodule_injective ?_),
      codisjoint_iff.mpr (Subrepresentation.toSubmodule_injective ?_)⟩
    · apply disjoint_iff.mp
      apply Submodule.disjoint_def.mpr
      intro x hx hy
      exact (b x hx).symm.trans hy
    · apply top_unique
      intro x _
      exact Submodule.mem_sup.mpr ⟨f x,a x,x - f x,show f (x - f x) = 0 by
        rw [map_sub,b _ (a x),sub_self], add_sub_cancel ..⟩

lemma hered (h : IsSemisimpleRepresentation ρ) (W : Subrepresentation ρ) :
    IsSemisimpleRepresentation W.toRepresentation := by
  apply crit.mpr
  intro U
  let A : Subrepresentation ρ := ⟨U.toSubmodule.map W.toSubmodule.subtype, by
    rintro g _ ⟨v,hv,rfl⟩
    exact ⟨_,U.apply_mem_toSubmodule g hv,rfl⟩⟩
  obtain ⟨f,a,b,c⟩ := crit.mp h A
  have d (v : V) : f v ∈ W.toSubmodule := by
    obtain ⟨x,_,hx⟩ := a v
    exact hx ▸ x.property
  refine ⟨(f.codRestrict _ d).comp W.toSubmodule.subtype, ?_, ?_, ?_⟩
  · intro v
    obtain ⟨x,hx,he⟩ := a v
    exact (show x = (f.codRestrict _ d).comp W.toSubmodule.subtype v from
      Subtype.ext he) ▸ hx
  · intro v hv
    exact Subtype.ext (b v ⟨v,hv,rfl⟩)
  · intro g v
    exact Subtype.ext (c g v)

lemma indep (ρ : Representation k G V) : iSupIndep (weightSpace ρ) := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    intro v hv hz
    have e (i) (hi : i ∈ s) : v i = 0 := by
      have ne : i ≠ j := by rintro rfl; contradiction
      obtain ⟨t,ht⟩ : ∃ t, (i t : k) ≠ (j t : k) := by
        by_contra! h
        exact ne (MonoidHom.ext fun t => Units.ext (h t))
      let F := ρ t - (j t : k) • (LinearMap.id : V →ₗ[k] V)
      have fe (l) (hl : l ∈ insert j s) : F (v l) = ((l t : k) - j t) • v l := by
        change ρ t (v l) - (j t : k) • v l = _
        rw [hv l hl t, sub_smul]
      have z := congrArg F hz
      rw [map_sum, map_zero, Finset.sum_insert hj, fe j (by simp), sub_self,
        zero_smul, zero_add] at z
      have r := ih (fun l => F (v l)) (fun l hl => by
        rw [fe l (Finset.mem_insert_of_mem hl)]
        exact (weightSpace ρ l).smul_mem _ (hv l (Finset.mem_insert_of_mem hl))) z i hi
      rw [fe i (Finset.mem_insert_of_mem hi)] at r
      exact (smul_eq_zero.mp r).resolve_left (sub_ne_zero.mpr ht)
    rw [Finset.sum_insert hj, Finset.sum_eq_zero e, add_zero] at hz
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | h
    · exact hz
    · exact e i h

lemma splitWeights (h : IsWeightDecomposable ρ) (hs : IsSemisimpleRepresentation ρ)
    (W : Subrepresentation ρ) :
    W.toSubmodule = ⨆ χ, W.toSubmodule ⊓ weightSpace ρ χ := by
  obtain ⟨f,a,b,c⟩ := crit.mp hs W
  refine le_antisymm ?_ (iSup_le fun _ => inf_le_left)
  have d : (⨆ χ, weightSpace ρ χ) ≤
      (⨆ χ, W.toSubmodule ⊓ weightSpace ρ χ).comap f := by
    refine iSup_le fun χ v hv => Submodule.mem_comap.mpr ?_
    apply Submodule.mem_iSup_of_mem χ
    refine ⟨a v, fun g => ?_⟩
    rw [← c, hv g, map_smul]
  unfold IsWeightDecomposable at h
  rw [h] at d
  intro v hv
  exact b v hv ▸ (Submodule.mem_comap.mp (d (Submodule.mem_top (x := v))))

def res (S : Subgroup G) (W : Subrepresentation ρ) :
    Subrepresentation (ρ.comp S.subtype) :=
  ⟨W.toSubmodule, fun g => W.apply_mem_toSubmodule g⟩

lemma product (ρ : Representation k G V) (T S : Subgroup G) (gen : T ⊔ S = ⊤)
    (comm : ∀ t ∈ T, ∀ s ∈ S, t * s = s * t)
    (hw : IsWeightDecomposable (ρ.comp T.subtype))
    (hs : IsSemisimpleRepresentation (ρ.comp S.subtype)) :
    IsSemisimpleRepresentation ρ := by
  let σ : Representation k S V := ρ.comp S.subtype
  let E := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)
  let D := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := σ)
  have : IsSemisimpleModule (MonoidAlgebra k S) σ.asModule :=
    (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule σ).mp hs
  rw [isSemisimpleRepresentation_iff_isSemisimpleModule_asModule, isSemisimpleModule_iff]
  apply complementedLattice_of_sSup_atoms_eq_top
  let A := sSup {a : Submodule (MonoidAlgebra k G) ρ.asModule | IsAtom a}
  let B := E.symm A
  suffices hh : (⊤ : Submodule k V) ≤ B.toSubmodule from
    top_unique (show (⊤ : Submodule (MonoidAlgebra k G) ρ.asModule) ≤ A from
      fun {x} _ => hh (Submodule.mem_top (x := (show V from x))))
  unfold IsWeightDecomposable at hw
  rw [← hw]
  apply iSup_le
  intro χ
  let P : Subrepresentation σ := ⟨weightSpace (ρ.comp T.subtype) χ, by
    intro s v hv t
    change ρ t (ρ s v) = (χ t : k) • ρ s v
    rw [← Module.End.mul_apply, ← map_mul, comm _ t.property _ s.property, map_mul,
      Module.End.mul_apply, show ρ t v = _ from hv t, map_smul]⟩
  suffices hh : D P ≤ D (res S B) from D.le_iff_le.mp hh
  rw [← sSup_atoms_le_eq (D P)]
  apply sSup_le
  rintro a ⟨ha,hp⟩
  let U := D.symm a
  have au : IsAtom U := (D.symm.isAtom_iff a).mpr ha
  have up : U ≤ P := D.symm_apply_le.mpr hp
  let F (g : G) := ∀ v ∈ U, ρ g v ∈ U
  have fm (x y : G) (hx : F x) (hy : F y) : F (x*y) := by
    intro v hv
    rw [map_mul, Module.End.mul_apply]
    exact hx _ (hy _ hv)
  have base (x : G) (hx : x ∈ T ∨ x ∈ S) : F x := by
    intro v hv
    rcases hx with ht | hS
    · have eq : ρ x v = (χ ⟨x,ht⟩ : k) • v := up hv ⟨x,ht⟩
      rw [eq]
      exact U.toSubmodule.smul_mem _ hv
    · exact U.apply_mem_toSubmodule ⟨x,hS⟩ hv
  have allF (x : G) : F x := by
    have hx : x ∈ Subgroup.closure ((T : Set G) ∪ S) := by
      rw [← Subgroup.sup_eq_closure, gen]
      trivial
    refine (Subgroup.closure_induction (p := fun g _ => F g ∧ F g⁻¹) ?_ ?_ ?_ ?_ hx).1
    · intro g hg
      exact ⟨base g hg, base _ (Or.imp T.inv_mem S.inv_mem hg)⟩
    · simp [F]
    · intro g h _ _ hg hh
      rw [mul_inv_rev]
      exact ⟨fm _ _ hg.1 hh.1, fm _ _ hh.2 hg.2⟩
    · intro g _ hg
      rw [inv_inv]
      exact hg.symm
  let L : Subrepresentation ρ := ⟨U.toSubmodule, fun g _ => allF g _⟩
  have al : IsAtom L := by
    constructor
    · intro he
      exact au.1 (congrArg (res S) he)
    · intro C hc
      have lt : res S C < U := ⟨hc.le, hc.not_ge⟩
      exact Subrepresentation.toSubmodule_injective
        (congrArg (fun Z : Subrepresentation σ => Z.toSubmodule) (au.2 _ lt))
  have lb : L ≤ B := E.le_symm_apply.mpr (le_sSup ((E.isAtom_iff L).mpr al))
  exact D.symm_apply_le.mp (show U ≤ res S B from lb)

lemma torus (h : IsWeightDecomposable ρ) : IsSemisimpleRepresentation ρ := by
  apply product ρ ⊤ ⊥ (by simp) (by simp)
  · apply top_unique
    unfold IsWeightDecomposable at h
    rw [← h]
    refine iSup_le fun χ => le_iSup_of_le (χ.comp (⊤ : Subgroup G).subtype) ?_
    exact fun _ hv t => hv t
  · constructor
    intro W
    obtain ⟨U,hu⟩ := W.toSubmodule.exists_isCompl
    let L : Subrepresentation (ρ.comp (⊥ : Subgroup G).subtype) := ⟨U, by
      intro g v hv
      change ρ g v ∈ U
      rw [show (g : G) = 1 from g.property, map_one]
      exact hv⟩
    exact ⟨L, disjoint_iff.mpr (Subrepresentation.toSubmodule_injective hu.inf_eq_bot),
      codisjoint_iff.mpr (Subrepresentation.toSubmodule_injective hu.sup_eq_top)⟩

lemma average [CharZero k] (ρ : Representation k G V) (N : Subgroup G)
    [N.Normal] [Fintype (G ⧸ N)] (h : IsSemisimpleRepresentation (ρ.comp N.subtype)) :
    IsSemisimpleRepresentation ρ := by
  apply crit.mpr
  intro W
  obtain ⟨f,a,b,c⟩ := crit.mp h (res N W)
  let r (q : G ⧸ N) : G := q.out
  have hr (q : G ⧸ N) : (r q : G ⧸ N) = q := Quotient.out_eq q
  let F (q : G ⧸ N) : V →ₗ[k] V := ρ (r q) ∘ₗ f ∘ₗ ρ (r q)⁻¹
  have mul (x y : G) (v : V) : ρ x (ρ y v) = ρ (x*y) v := by
    rw [map_mul, Module.End.mul_apply]
  have equiv (g : G) (q : G ⧸ N) (v : V) :
      F ((g : G ⧸ N) * q) (ρ g v) = ρ g (F q v) := by
    let y := r ((g : G ⧸ N) * q)
    have hn : y⁻¹ * (g * r q) ∈ N := by
      apply QuotientGroup.eq.mp
      rw [QuotientGroup.mk_mul, hr, hr q]
    let n : N := ⟨_,hn⟩
    have e : y⁻¹ * g = (n : G) * (r q)⁻¹ := by
      change _ = y⁻¹ * (g * r q) * (r q)⁻¹
      group
    have d : y * (n : G) = g * r q := mul_inv_cancel_left _ _
    change ρ y (f (ρ y⁻¹ (ρ g v))) = ρ g (ρ (r q) (f (ρ (r q)⁻¹ v)))
    have cn (u : V) : f (ρ n u) = ρ n (f u) := c n u
    rw [mul, e, ← mul (n : G), cn, mul, d, mul g]
  let m := (Fintype.card (G ⧸ N) : k)
  have hm : m ≠ 0 := by unfold m; exact_mod_cast Fintype.card_ne_zero
  refine ⟨m⁻¹ • ∑ q, F q, ?_, ?_, ?_⟩
  · intro v
    rw [LinearMap.smul_apply, LinearMap.sum_apply]
    exact W.toSubmodule.smul_mem _ (W.toSubmodule.sum_mem fun q _ =>
      W.apply_mem_toSubmodule (r q) (a _))
  · intro v hv
    have fixq (q) : F q v = v := by
      change ρ (r q) (f (ρ (r q)⁻¹ v)) = v
      rw [b _ (W.apply_mem_toSubmodule _ hv), mul, mul_inv_cancel, map_one]
      rfl
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, fixq, Finset.sum_const,
      Finset.card_univ, ← Nat.cast_smul_eq_nsmul k]
    exact inv_smul_smul₀ hm v
  · intro g v
    rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.sum_apply,
      LinearMap.sum_apply, map_smul, map_sum]
    congr 1
    exact (Equiv.sum_comp (Equiv.mulLeft (g : G ⧸ N)) (fun q => F q (ρ g v))).symm.trans
      (Finset.sum_congr rfl fun q _ => equiv g q v)

lemma exampleP (p : ℕ) [Fact (Nat.Prime p)] (k : Type) [Field k] [CharP k p] :
    ∃ (H : Type) (_ : Group H) (_ : Fintype H) (σ : Representation k H (k × k)),
      ¬ IsSemisimpleRepresentation σ := by
  let H := Multiplicative (ZMod p)
  let c : ZMod p →+* k := ZMod.castHom (dvd_refl p) k
  let L (a : k) : (k × k) →ₗ[k] (k × k) :=
    { toFun := fun v => (v.1 + a * v.2, v.2)
      map_add' := by intro x y; ext <;> simp; ring
      map_smul' := by intro x y; ext <;> simp; ring }
  let σ : Representation k H (k × k) :=
    { toFun := fun g => L (c g.toAdd)
      map_one' := by
        apply LinearMap.ext
        intro v
        change (v.1 + c 0 * v.2, v.2) = v
        simp
      map_mul' := by
        intro x y
        apply LinearMap.ext
        intro v
        change (v.1 + c (x.toAdd + y.toAdd) * v.2, v.2) =
          (v.1 + c y.toAdd * v.2 + c x.toAdd * v.2, v.2)
        rw [map_add, add_mul]
        congr 1
        ring }
  refine ⟨H, inferInstance, inferInstance, σ, ?_⟩
  intro hs
  let W : Subrepresentation σ := ⟨LinearMap.ker (LinearMap.snd k k k), fun _ _ h => h⟩
  obtain ⟨f,a,b,d⟩ := crit.mp hs W
  let g : H := Multiplicative.ofAdd 1
  have act (v : k × k) : σ g v = (v.1 + v.2, v.2) := by
    change (v.1 + c 1 * v.2, v.2) = _
    rw [map_one, one_mul]
  have e := d g (0,1)
  have z : (f (0,1)).2 = 0 := a _
  rw [act,act,z,add_zero,zero_add] at e
  have r : ((1,1) : k × k) = (1,0) + (0,1) := by simp
  rw [r,map_add,b (1,0) (by exact rfl)] at e
  have eq := congrArg Prod.fst e
  simp at eq

end OMA.Aux_mo_229414

open OMA.Aux_mo_229414

theorem OMA.solution : type_of% @OMA.S_mo_229414.main := by
  refine ⟨?_, ?_, ?_, exampleP⟩
  · intro k G V _ _ _ _ ρ
    exact ⟨crit, hered⟩
  · intro k T V _ _ _ _ ρ
    exact ⟨indep ρ, fun h => ⟨splitWeights h (torus h), torus h⟩⟩
  · intro k G V _ _ _ _ _ ρ
    refine ⟨average ρ, product ρ, ?_⟩
    intro N _ _ T S gen comm hw hs
    exact average ρ N (product (ρ.comp N.subtype) T S gen comm hw hs)
