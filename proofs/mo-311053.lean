import OMAStatements.S_mo_311053
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Shapiro
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dual.Lemmas

open CategoryTheory CategoryTheory.Limits TateCohomology
namespace OMA.MoAux
open Representation.IntertwiningMap
section
variable {k G : Type} [CommRing k] [Group G]

noncomputable abbrev dual (A : Rep.{0} k G) := Rep.of A.ρ.dual
noncomputable abbrev pair (A B : Rep.{0} k G) : Rep.{0} k G := Rep.of (A.ρ.prod B.ρ)

noncomputable def freeIso : pair (Rep.leftRegular k G) (Rep.leftRegular k G) ≅ Rep.free k G Bool := by
  let A := MonoidAlgebra k G
  let f : A × A →ₗ[k] (Bool →₀ A) := (Finsupp.lsingle false).coprod (Finsupp.lsingle true)
  have hf (x : A × A) (b : Bool) : f x b = Bool.rec x.1 x.2 b := by
    cases b <;> simp [f, LinearMap.coprod_apply]
  have hb : Function.Bijective f := by
    constructor
    · intro x y h
      apply Prod.ext
      · simpa only [hf] using congrArg (fun z : Bool →₀ A => z false) h
      · simpa only [hf] using congrArg (fun z : Bool →₀ A => z true) h
    · intro x
      refine ⟨(x false, x true), Finsupp.ext fun b => ?_⟩
      cases b <;> simp only [hf]
  refine Rep.mkIso (Representation.Equiv.mk (LinearEquiv.ofBijective f hb) ?_)
  intro g
  apply LinearMap.ext
  intro x
  let r := Representation.leftRegular k G
  change Finsupp.single false (r g x.1) + Finsupp.single true (r g x.2) =
    (r.finsupp Bool) g (Finsupp.single false x.1 + Finsupp.single true x.2)
  rw [map_add, Representation.finsupp_single, Representation.finsupp_single]

noncomputable def p₁ (A B : Rep.{0} k G) : pair A B ⟶ A := Rep.ofHom (fst k A.ρ B.ρ)
noncomputable def p₂ (A B : Rep.{0} k G) : pair A B ⟶ B := Rep.ofHom (snd k A.ρ B.ρ)
noncomputable def j₁ (A B : Rep.{0} k G) : A ⟶ pair A B := Rep.ofHom (inl k A.ρ B.ρ)
noncomputable def j₂ (A B : Rep.{0} k G) : B ⟶ pair A B := Rep.ofHom (inr k A.ρ B.ρ)

noncomputable def pairMap {A B C D : Rep.{0} k G} (f : A ⟶ C) (g : B ⟶ D) : pair A B ⟶ pair C D :=
  Rep.ofHom (prod (f.hom.comp (fst k A.ρ B.ρ)) (g.hom.comp (snd k A.ρ B.ρ)))

lemma rext {A B : Rep.{0} k G} {f g : A ⟶ B} (h : ∀ x : A, f.hom x = g.hom x) : f = g := by
  apply Rep.hom_ext
  exact DFunLike.ext _ _ h

lemma pairId (A B : Rep.{0} k G) : p₁ A B ≫ j₁ A B + p₂ A B ≫ j₂ A B = 𝟙 (pair A B) := by
  apply rext
  rintro ⟨x,y⟩
  change (x + 0, 0 + y) = (x,y)
  simp

lemma jp₂ (A B : Rep.{0} k G) : j₂ A B ≫ p₂ A B = 𝟙 B := rext (fun _ => rfl)

noncomputable def pairSwap (A B : Rep.{0} k G) : pair A B ≅ pair B A :=
  Rep.mkIso (Representation.Equiv.mk (LinearEquiv.prodComm k A B) (fun _ => rfl))

noncomputable def pairIso {A B C D : Rep.{0} k G} (e : A ≅ C) (d : B ≅ D) : pair A B ≅ pair C D where
  hom := pairMap e.hom d.hom
  inv := pairMap e.inv d.inv
  hom_inv_id := rext fun x => Prod.ext
    (congrArg (fun f : A ⟶ A => f.hom x.1) e.hom_inv_id)
    (congrArg (fun f : B ⟶ B => f.hom x.2) d.hom_inv_id)
  inv_hom_id := rext fun x => Prod.ext
    (congrArg (fun f : C ⟶ C => f.hom x.1) e.inv_hom_id)
    (congrArg (fun f : D ⟶ D => f.hom x.2) d.inv_hom_id)

noncomputable def dualPair (A B : Rep.{0} k G) : pair (dual A) (dual B) ≅ dual (pair A B) := by
  let e : (Module.Dual k A × Module.Dual k B) ≃ₗ[k] Module.Dual k (A × B) :=
    { toFun := fun f => f.1.coprod f.2
      invFun := fun f => (f.comp (LinearMap.inl k A B), f.comp (LinearMap.inr k A B))
      map_add' := fun f g => by ext x <;> simp
      map_smul' := fun r f => by ext x <;> simp
      left_inv := fun f => by ext x <;> simp
      right_inv := fun f => by
        apply LinearMap.ext
        rintro ⟨x,y⟩
        change f (x,0) + f (0,y) = f (x,y)
        rw [← map_add]
        simp }
  refine Rep.mkIso (Representation.Equiv.mk e ?_)
  intro g
  apply LinearMap.ext
  rintro ⟨f,h⟩
  apply LinearMap.ext
  rintro ⟨x,y⟩
  rfl

noncomputable def dualMap {A B : Rep.{0} k G} (f : A ⟶ B) : dual B ⟶ dual A :=
  Rep.ofHom ⟨f.hom.toLinearMap.dualMap, fun g => by
    apply LinearMap.ext
    intro l
    apply LinearMap.ext
    intro x
    change l (B.ρ g⁻¹ (f.hom x)) = l (f.hom (A.ρ g⁻¹ x))
    rw [Rep.hom_comm_apply]⟩

noncomputable def biDual (A : Rep.{0} k G) [Module.IsReflexive k A] : A ≅ dual (dual A) := by
  refine Rep.mkIso (Representation.Equiv.mk (Module.evalEquiv k A) ?_)
  intro g
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro f
  change f (A.ρ g x) = f (A.ρ g⁻¹⁻¹ x)
  rw [inv_inv]

abbrev Good (S : ShortComplex (Rep.{0} k G)) : Prop :=
  Function.Injective S.f.hom ∧ Function.Surjective S.g.hom ∧
    ∀ x : S.X₂, S.g.hom x = 0 → ∃ y : S.X₁, S.f.hom y = x

lemma repExact {S : ShortComplex (Rep.{0} k G)} (h : Good S) : S.ShortExact := by
  let F := (Rep.equivalenceModuleMonoidAlgebra (k := k) (G := G)).functor
  have he' : (S.map F).Exact := (S.map F).exact_iff_of_hasForget.mpr h.2.2
  exact { exact := (S.exact_map_iff_of_faithful F).mp he'
          mono_f := ConcreteCategory.mono_of_injective S.f h.1
          epi_g := ConcreteCategory.epi_of_surjective S.g h.2.1 }

noncomputable abbrev pairSc (S T : ShortComplex (Rep.{0} k G)) : ShortComplex (Rep.{0} k G) :=
  ShortComplex.mk (pairMap S.f T.f) (pairMap S.g T.g) (by
    apply rext
    intro x
    exact Prod.ext (congrArg (fun f : S.X₁ ⟶ S.X₃ => f.hom x.1) S.zero)
      (congrArg (fun f : T.X₁ ⟶ T.X₃ => f.hom x.2) T.zero))

lemma pairGood {S T : ShortComplex (Rep.{0} k G)} (hs : Good S) (ht : Good T) : Good (pairSc S T) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y h
    exact Prod.ext (hs.1 (congrArg Prod.fst h)) (ht.1 (congrArg Prod.snd h))
  · intro x
    obtain ⟨a, ha⟩ := hs.2.1 x.1
    obtain ⟨b, hb⟩ := ht.2.1 x.2
    exact ⟨(a,b), Prod.ext ha hb⟩
  · intro x hx
    obtain ⟨a, ha⟩ := hs.2.2 x.1 (congrArg Prod.fst hx)
    obtain ⟨b, hb⟩ := ht.2.2 x.2 (congrArg Prod.snd hx)
    exact ⟨(a,b), Prod.ext ha hb⟩

variable [Fintype G]
lemma pairCoh (i : ℤ) (A B : Rep.{0} k G) (x : tateCohomology (pair A B) i) :
    x = ((tateCohomologyFunctor i).map (j₁ A B)).hom (((tateCohomologyFunctor i).map (p₁ A B)).hom x) +
      ((tateCohomologyFunctor i).map (j₂ A B)).hom (((tateCohomologyFunctor i).map (p₂ A B)).hom x) := by
  let H := tateCohomologyFunctor (R := k) (G := G) i
  letI : H.Additive := by unfold H tateCohomologyFunctor; infer_instance
  have he : H.map (p₁ A B ≫ j₁ A B + p₂ A B ≫ j₂ A B) = H.map (𝟙 _) := congrArg (fun f => H.map f) (pairId A B)
  rw [Functor.map_add, Functor.map_comp, Functor.map_comp, H.map_id] at he
  exact (congrArg (fun f : H.obj (pair A B) ⟶ H.obj (pair A B) => f.hom x) he).symm

noncomputable def shiftIso {S : ShortComplex (Rep k G)} (hS : S.ShortExact)
    (i : ℤ) (h₀ : IsZero (tateCohomology S.X₂ i)) (h₁ : IsZero (tateCohomology S.X₂ (i+1))) :
    tateCohomology S.X₃ i ≅ tateCohomology S.X₁ (i+1) := by
  letI : IsIso (TateCohomology.δ hS i) :=
    (map_tateComplexFunctor_shortExact hS).isIso_δ i (i+1) rfl h₀ h₁
  exact asIso (TateCohomology.δ hS i)
end

section
variable {G : Type} [Group G]
noncomputable abbrev reg (G : Type) [Group G] := Rep.leftRegular ℤ G
noncomputable abbrev triv (G : Type) [Group G] := Rep.trivial ℤ G ℤ

noncomputable def aug : reg G ⟶ triv G := (triv G).leftRegularHom 1
noncomputable def sec : ℤ →ₗ[ℤ] MonoidAlgebra ℤ G := MonoidAlgebra.lsingle 1

@[simp] lemma aug_sec (x : ℤ) : (aug (G := G)).hom (sec x) = x := by
  change ((triv G).leftRegularHom 1).hom (MonoidAlgebra.single 1 x) = _
  rw [Rep.leftRegularHom_hom_single]
  change x * 1 = _
  simp

noncomputable abbrev augI : Rep ℤ G :=
  (reg G).subrepresentation (LinearMap.ker (aug (G := G)).hom.toLinearMap) (fun g x hx => by
    change (aug (G := G)).hom ((reg G).ρ g x) = 0
    rw [Rep.hom_comm_apply]
    exact hx)

noncomputable def incl : augI (G := G) ⟶ reg G := (reg G).subtype _ _

noncomputable def augSplit : MonoidAlgebra ℤ G →ₗ[ℤ] augI (G := G) :=
  (LinearMap.id - sec.comp (aug (G := G)).hom.toLinearMap).codRestrict _ (fun x => by
    change (aug (G := G)).hom (x - sec ((aug (G := G)).hom x)) = 0
    rw [map_sub, aug_sec, sub_self])

noncomputable abbrev dualSc : ShortComplex (Rep ℤ G) :=
  ShortComplex.mk (dualMap (aug (G := G))) (dualMap incl) (by
    apply rext
    intro f
    apply LinearMap.ext
    intro x
    change f ((aug (G := G)).hom x.val) = 0
    have hx : (aug (G := G)).hom x.val = 0 := x.property
    rw [hx, map_zero])

lemma dualGood : Good (dualSc (G := G)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y h
    apply LinearMap.ext
    intro t
    have he := congrArg (fun k : Module.Dual ℤ (MonoidAlgebra ℤ G) => k (sec t)) h
    change x ((aug (G := G)).hom (sec t)) = y ((aug (G := G)).hom (sec t)) at he
    rwa [aug_sec] at he
  · intro x
    refine ⟨x.comp augSplit, ?_⟩
    apply LinearMap.ext
    intro y
    change x (augSplit y.val) = x y
    congr 1
    apply Subtype.ext
    have hy : (aug (G := G)).hom y.val = 0 := y.property
    change y.val - sec ((aug (G := G)).hom y.val) = y.val
    simp [hy]
  · intro x hx
    refine ⟨x.comp sec, ?_⟩
    apply LinearMap.ext
    intro y
    change x (sec ((aug (G := G)).hom y)) = x y
    have he := congrArg (fun k : Module.Dual ℤ (augI (G := G)) => k (augSplit y)) hx
    change x (y - sec ((aug (G := G)).hom y)) = 0 at he
    rw [map_sub, sub_eq_zero] at he
    exact he.symm

noncomputable abbrev augSc : ShortComplex (Rep ℤ G) := ShortComplex.mk incl (aug (G := G)) (by
  apply rext
  intro x
  exact x.property)

lemma augGood : Good (augSc (G := G)) := by
  refine ⟨?_, fun x => ⟨sec x, aug_sec x⟩, fun x hx => ⟨⟨x,hx⟩, rfl⟩⟩
  intro x y h
  exact Subtype.ext h

noncomputable def trivDual : triv G ≅ dual (triv G) :=
  Rep.mkIso (Representation.Equiv.mk (LinearMap.ringLmapEquivSelf ℤ ℤ ℤ).symm (fun _ => rfl))

variable [Fintype G]
lemma refI : Module.IsReflexive ℤ (augI (G := G)) := by
  change Module.IsReflexive ℤ ↥(LinearMap.ker (aug (G := G)).hom.toLinearMap)
  infer_instance

noncomputable def coIso : reg G ≅ Rep.coind (⊥ : Subgroup G).subtype (triv (⊥ : Subgroup G)) := by
  classical
  let C := Rep.coind (⊥ : Subgroup G).subtype (triv (⊥ : Subgroup G))
  let d : C := ⟨fun h => if h = 1 then 1 else 0, by
    change ∀ (g : (⊥ : Subgroup G)) (h : G), (if (g : G) * h = 1 then (1 : ℤ) else 0) = _
    intro g h
    have hg : (g : G) = 1 := Subgroup.mem_bot.mp g.property
    change (if (g : G) * h = 1 then (1 : ℤ) else 0) = (if h = 1 then 1 else 0)
    simp [hg]⟩
  let f : reg G ⟶ C := C.leftRegularHom d
  have hf (x : MonoidAlgebra ℤ G) (h : G) : (f.hom x).val h = x.coeff h⁻¹ := by
    induction x using MonoidAlgebra.induction_on with
    | of g =>
      rw [MonoidAlgebra.of_apply]
      change ((C.leftRegularHom d).hom (MonoidAlgebra.single g 1)).val h = _
      rw [Rep.leftRegularHom_hom_single, one_smul]
      change (if h * g = 1 then (1 : ℤ) else 0) = _
      rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
      congr 1
      apply propext
      constructor
      · intro he
        calc
          g = h⁻¹ * (h*g) := by simp
          _ = h⁻¹ := by rw [he,mul_one]
      · rintro rfl
        simp
    | add x y hx hy =>
      rw [map_add, MonoidAlgebra.coeff_add]
      change (f.hom x).val h + (f.hom y).val h = _
      rw [hx, hy]
      rfl
    | smul r x hx =>
      rw [map_smul, MonoidAlgebra.coeff_smul]
      change r • (f.hom x).val h = _
      rw [hx]
      rfl
  have hb : Function.Bijective f.hom := by
    constructor
    · intro x y h
      ext g
      simpa [hf] using congrArg (fun z : C => z.val g⁻¹) h
    · intro y
      let e : (G →₀ ℤ) ≃ₗ[ℤ] (G → ℤ) := Finsupp.linearEquivFunOnFinite ℤ ℤ G
      refine ⟨(MonoidAlgebra.coeffLinearEquiv ℤ).symm (e.symm fun g => y.val g⁻¹), ?_⟩
      apply Subtype.ext
      funext h
      rw [hf]
      change e (e.symm fun g => y.val g⁻¹) h⁻¹ = _
      simp
  exact Rep.mkIso (f.hom.ofBijective hb)

noncomputable def dualReg : reg G ≅ dual (reg G) := by
  classical
  let d : Module.Dual ℤ (MonoidAlgebra ℤ G) := (Finsupp.lapply 1).comp (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap
  let f : reg G ⟶ dual (reg G) := (dual (reg G)).leftRegularHom d
  have hf (x : MonoidAlgebra ℤ G) (h : G) : f.hom x (MonoidAlgebra.single h 1) = x.coeff h := by
    induction x using MonoidAlgebra.induction_on with
    | of g =>
      rw [MonoidAlgebra.of_apply]
      change ((dual (reg G)).leftRegularHom d).hom (MonoidAlgebra.single g 1) _ = _
      rw [Rep.leftRegularHom_hom_single, one_smul]
      change (Representation.leftRegular ℤ G g⁻¹ (MonoidAlgebra.single h 1)).coeff 1 = _
      have hg : g⁻¹ * h = 1 ↔ h = g := by
        constructor
        · intro he
          calc
            h = g * (g⁻¹*h) := by simp
            _ = g := by rw [he,mul_one]
        · rintro rfl
          simp
      simp [MonoidAlgebra.coeff_single, Finsupp.single_apply, smul_eq_mul, hg, eq_comm]
    | add x y hx hy =>
      rw [map_add, MonoidAlgebra.coeff_add]
      change f.hom x _ + f.hom y _ = _
      rw [hx, hy]
      rfl
    | smul r x hx =>
      rw [map_smul, MonoidAlgebra.coeff_smul]
      change r • f.hom x _ = _
      rw [hx]
      rfl
  have hb : Function.Bijective f.hom := by
    constructor
    · intro x y h
      ext g
      rw [← hf, ← hf, h]
    · intro y
      let E := Finsupp.linearEquivFunOnFinite ℤ ℤ G
      let x : MonoidAlgebra ℤ G := (MonoidAlgebra.coeffLinearEquiv ℤ).symm
        (E.symm fun g => y (MonoidAlgebra.single g 1))
      refine ⟨x, ?_⟩
      apply LinearMap.ext
      intro z
      induction z using MonoidAlgebra.induction_on with
      | of g =>
        rw [MonoidAlgebra.of_apply, hf]
        change E (E.symm (fun g => y (MonoidAlgebra.single g 1))) g = _
        simp
      | add a b ha hb => rw [map_add, map_add, ha, hb]
      | smul r z hz => rw [map_zsmul, map_zsmul, hz]
  exact Rep.mkIso (f.hom.ofBijective hb)

lemma regPos (n : ℕ) : IsZero (tateCohomology (reg G) (↑(n+1 : ℕ))) := by
  let e := (isoGroupCohomology (n+1)).app (reg G) ≪≫
    (groupCohomology.functor ℤ G (n+1)).mapIso (coIso (G := G)) ≪≫
    groupCohomology.coindIso (triv (⊥ : Subgroup G)) (n+1)
  exact (isZero_groupCohomology_succ_of_subsingleton _ n).of_iso e

open groupCohomology groupHomology
noncomputable abbrev sc0 (A : Rep ℤ G) : ShortComplex (ModuleCat ℤ) :=
  ShortComplex.mk A.norm.asHom.toModuleCatHom (d₀₁ A) (Rep.norm_comp_d_eq_zero A)

noncomputable abbrev scN (A : Rep ℤ G) : ShortComplex (ModuleCat ℤ) :=
  ShortComplex.mk (d₁₀ A) A.norm.asHom.toModuleCatHom (Rep.comp_eq_zero A)

lemma normComm (A : Rep ℤ G) : (chainsIso₀ A).hom ≫ A.norm.asHom.toModuleCatHom = A.tateNorm ≫ (cochainsIso₀ A).hom := by
  rw [Rep.tateNorm, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

noncomputable def iso0 (A : Rep ℤ G) : tateCohomology A 0 ≅ (sc0 A).homology := by
  let C := tateComplex A
  change C.homology 0 ≅ _
  have h := C.homologyIsoSc' (-1) 0 1 (by rw [CochainComplex.prev]; rfl) (by rw [CochainComplex.next]; rfl)
  exact h ≪≫ ShortComplex.homologyMapIso
    (ShortComplex.isoMk (chainsIso₀ A) (cochainsIso₀ A) (cochainsIso₁ A) (normComm A) (comp_d₀₁_eq A))

noncomputable def isoN (A : Rep ℤ G) : tateCohomology A (-1) ≅ (scN A).homology := by
  let C := tateComplex A
  change C.homology (-1) ≅ _
  have h := C.homologyIsoSc' (-2) (-1) 0 (by rw [CochainComplex.prev]; rfl) (by rw [CochainComplex.next]; rfl)
  exact h ≪≫ ShortComplex.homologyMapIso
    (ShortComplex.isoMk (chainsIso₁ A) (chainsIso₀ A) (cochainsIso₀ A) (comp_d₁₀_eq A) (normComm A))

lemma r0 : IsZero (tateCohomology (reg G) 0) := by
  apply IsZero.of_iso _ (iso0 (reg G))
  apply (sc0 (reg G)).exact_iff_isZero_homology.mp
  classical
  apply (sc0 (reg G)).exact_iff_of_hasForget.mpr
  change ∀ x : MonoidAlgebra ℤ G, (d₀₁ (reg G)).hom x = 0 → ∃ y, (reg G).ρ.norm y = x
  intro x hx
  have hx' (g : G) : (reg G).ρ g x = x := by
    have h := congrFun hx g
    change (reg G).ρ g x - x = 0 at h
    exact sub_eq_zero.mp h
  refine ⟨MonoidAlgebra.single 1 (x.coeff 1), ?_⟩
  ext h
  have hc := congrArg (fun (a : MonoidAlgebra ℤ G) => a.coeff h) (hx' h)
  change (Representation.leftRegular ℤ G h x).coeff h = _ at hc
  rw [Representation.coeff_ofMulAction, smul_eq_mul, inv_mul_cancel] at hc
  change ((Representation.leftRegular ℤ G).norm _).coeff h = _
  simp [Representation.norm, MonoidAlgebra.coeff_single, Finsupp.single_apply, smul_eq_mul, hc]

lemma rN : IsZero (tateCohomology (reg G) (-1)) := by
  apply IsZero.of_iso _ (isoN (reg G))
  apply (scN (reg G)).exact_iff_isZero_homology.mp
  classical
  apply (scN (reg G)).exact_iff_of_hasForget.mpr
  change ∀ x : MonoidAlgebra ℤ G, (reg G).ρ.norm x = 0 → ∃ y, (d₁₀ (reg G)).hom y = x
  intro x hx
  have h := (Representation.leftRegular_norm_eq_zero_iff x).mp hx
  have hsum : ∑ g ∈ x.coeff.support, (MonoidAlgebra.single g (x.coeff g) - MonoidAlgebra.single 1 (x.coeff g)) ∈
      LinearMap.range (d₁₀ (reg G)).hom := by
    apply Submodule.sum_mem
    intro g hg
    refine ⟨Finsupp.single g⁻¹ (MonoidAlgebra.single 1 (x.coeff g)), ?_⟩
    change d₁₀ (reg G) _ = _
    rw [d₁₀_single]
    simp [smul_eq_mul]
  have he : (∑ g ∈ x.coeff.support, (MonoidAlgebra.single g (x.coeff g) - MonoidAlgebra.single 1 (x.coeff g))) = x := by
    rw [Finset.sum_sub_distrib]
    change (∑ g ∈ x.coeff.support, MonoidAlgebra.single g (x.coeff g)) -
      (∑ g ∈ x.coeff.support, sec (x.coeff g)) = x
    rw [← map_sum]
    have hz : ∑ g ∈ x.coeff.support, x.coeff g = 0 := by
      simpa [Finsupp.linearCombination_apply, Finsupp.sum] using h
    simp only [hz, map_zero, sub_zero]
    exact MonoidAlgebra.sum_coeff_single x
  rw [he] at hsum
  exact hsum

lemma t0non (hc : 2 < Fintype.card G) : ∃ x : tateCohomology (triv G) 0, (2 : ℕ) • x ≠ 0 := by
  let S := sc0 (triv G)
  have hg : S.g = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext g
    change x - x = 0
    simp
  let x : LinearMap.ker S.g.hom := ⟨(1 : ℤ), by simp [hg, Submodule.mem_top]⟩
  let e := S.moduleCatLeftHomologyData
  have h : (2 : ℕ) • (e.π x) ≠ 0 := by
    intro hz
    change (2 : ℕ) • S.moduleCatToCycles.range.mkQ x = 0 at hz
    rw [← map_nsmul] at hz
    have hk : (2 : ℕ) • x ∈ LinearMap.ker S.moduleCatToCycles.range.mkQ := hz
    rw [Submodule.ker_mkQ] at hk
    obtain ⟨y, hy⟩ := hk
    have hy' := congrArg Subtype.val hy
    let z : ℤ := y
    change (triv G).ρ.norm z = (2 : ℤ) at hy'
    have hh : (Fintype.card G : ℤ) * z = 2 := by simpa [Representation.norm, nsmul_eq_mul] using hy'
    have hu : (2 : ℤ) < Fintype.card G := by exact_mod_cast hc
    by_cases hp : z ≥ 1
    · nlinarith
    · have hq : z ≤ 0 := by omega
      nlinarith
  let E := iso0 (triv G) ≪≫ e.homologyIso
  refine ⟨E.inv (e.π x), ?_⟩
  intro hz
  apply h
  have he := congrArg E.hom.hom hz
  simp only [map_nsmul, map_zero] at he
  simpa using he

lemma trivH1 (hsq : ∀ g : G, g*g = 1) : IsZero (tateCohomology (triv G) 1) := by
  let e := (isoGroupCohomology 1).app (triv G) ≪≫ groupCohomology.H1IsoOfIsTrivial (triv G)
  apply IsZero.of_iso _ e
  rw [IsZero.iff_id_eq_zero]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  change f = 0
  apply AddMonoidHom.ext
  intro x
  have he : x + x = 0 := hsq x.toMul
  have he' := f.map_add x x
  rw [he, map_zero] at he'
  have hh : (0 : ℤ) = f x + f x := he'
  have hn : (2 : ℤ) * f x = 0 := by rw [two_mul, ← hh]
  exact (mul_eq_zero.mp hn).resolve_left (by decide)
end

section
variable {G : Type} [CommGroup G] [Fintype G]
lemma killH2 (hsq : ∀ g : G, g*g = 1) :
    ∀ x : groupCohomology.H2 (triv G), (2 : ℕ) • x = 0 := by
  intro x
  obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective _).mp (inferInstance : Epi (groupCohomology.H2π (triv G))) x
  let a : G × G → ℤ := c.val
  have h (x y z : G) : a (y,z) - a (x*y,z) + a (x,y*z) - a (x,y) = 0 := by
    have hc := LinearMap.mem_ker.mp c.property
    exact congrFun hc (x,y,z)
  have h1 (x : G) : a (1,x) = a (1,1) := sub_eq_zero.mp (by simpa using h 1 1 x)
  have ht (x y : G) : (Fintype.card G : ℤ) * a (x,y) =
      (∑ z : G, a (y,z)) - (∑ z : G, a (x*y,z)) + (∑ z : G, a (x,z)) := by
    have hh := Finset.sum_eq_zero (s := Finset.univ) (fun z _ => h x y z)
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hh
    have he := Fintype.sum_bijective (y * ·) (Group.mulLeft_bijective y)
      (fun z => a (x,y*z)) (fun z => a (x,z)) (by intro; rfl)
    rw [he] at hh
    exact (sub_eq_zero.mp (by simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hh)).symm
  have hc (x y : G) : a (x,y) = a (y,x) := by
    apply mul_left_cancel₀ (show (Fintype.card G : ℤ) ≠ 0 by exact_mod_cast Fintype.card_ne_zero)
    rw [ht x y, ht y x, mul_comm y x]
    ring
  let b : G → ℤ := fun x => a (x,x) + a (1,1)
  have hb (x y : G) : b y - b (x*y) + b x = 2 * a (x,y) := by
    have hxy := h x y (x*y)
    have hyx := h y y x
    have he : y * (x * y) = x := by rw [mul_comm x y, ← mul_assoc, hsq, one_mul]
    rw [he] at hxy
    rw [hsq, h1, hc y x, mul_comm y x] at hyx
    dsimp [b]
    linarith
  change (2 : ℕ) • (groupCohomology.H2π (triv G)).hom c = 0
  rw [← map_nsmul]
  let S := groupCohomology.shortComplexH2 (triv G)
  apply (ModuleCat.mono_iff_injective (groupCohomology.H2Iso (triv G)).hom).mp inferInstance
  rw [map_zero]
  have he := groupCohomology.π_comp_H2Iso_hom_apply (triv G)
    ((groupCohomology.isoCocycles₂ (triv G)).inv ((2 : ℕ) • c))
  change (groupCohomology.H2Iso (triv G)).hom.hom ((groupCohomology.H2π (triv G)).hom ((2 : ℕ) • c)) = 0
  change (groupCohomology.H2Iso (triv G)).hom.hom ((groupCohomology.H2π (triv G)).hom ((2 : ℕ) • c)) = _ at he
  rw [he]
  change S.moduleCatToCycles.range.mkQ ((groupCohomology.isoCocycles₂ (triv G)).hom
    ((groupCohomology.isoCocycles₂ (triv G)).inv (2 • c))) = 0
  rw [Iso.inv_hom_id_apply]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine ⟨b, ?_⟩
  apply Subtype.ext
  funext p
  exact hb p.1 p.2

lemma notPeriodic (hq : ∀ g : G, g*g = 1) (hc : 2 < Fintype.card G) :
    ¬ Nonempty (tateCohomology (pair (triv G) (dual (augI (G := G)))) 1 ≅
      tateCohomology (pair (triv G) (dual (augI (G := G)))) (-1)) := by
  let T := triv G
  let J := dual (augI (G := G))
  let H (n : ℤ) := tateCohomologyFunctor (R := ℤ) (G := G) n
  have zD (i : ℤ) (h : IsZero (tateCohomology (reg G) i)) : IsZero (tateCohomology (dual (reg G)) i) :=
    h.of_iso ((H i).mapIso dualReg).symm
  let E (i : ℤ) (h₀ : IsZero (tateCohomology (reg G) i)) (h₁ : IsZero (tateCohomology (reg G) (i+1))) :
      tateCohomology J i ≅ tateCohomology T (i+1) :=
    shiftIso (repExact (dualGood (G := G))) i (zD i h₀) (zD (i+1) h₁) ≪≫ ((H (i+1)).mapIso trivDual).symm
  have ht : ∀ x : tateCohomology (pair T J) 1, (2 : ℕ) • x = 0 := by
    intro x
    let e := E 1 (regPos 0) (regPos 1) ≪≫ (isoGroupCohomology 2).app T
    have hx (y : tateCohomology J 1) : (2 : ℕ) • y = 0 := by
      apply (ModuleCat.mono_iff_injective e.hom).mp inferInstance
      change e.hom.hom (2 • y) = e.hom.hom 0
      rw [map_nsmul, map_zero]
      exact killH2 hq _
    have hz := (trivH1 hq).eq_zero_of_tgt ((H 1).map (p₁ T J))
    have he := pairCoh 1 T J x
    rw [hz] at he
    rw [he, ModuleCat.hom_zero, LinearMap.zero_apply, map_zero, zero_add, ← map_nsmul, hx, map_zero]
  rintro ⟨e⟩
  obtain ⟨x, hx⟩ := t0non (G := G) hc
  let i := (H (-1)).map (j₂ T J)
  let p := (H (-1)).map (p₂ T J)
  have hp : i ≫ p = 𝟙 _ := by
    dsimp [i,p]
    rw [← Functor.map_comp, jp₂, (H (-1)).map_id]
  let E' := E (-1) rN r0
  let z := E'.inv.hom x
  have hx' : (2 : ℕ) • i.hom z = 0 := by
    have he := congrArg e.hom.hom (ht (e.inv.hom (i.hom z)))
    simpa using he
  apply hx
  have hpz := congrArg p.hom hx'
  have hpz' : (2 : ℕ) • z = 0 := by
    rw [map_nsmul, map_zero] at hpz
    have h := congrArg (fun f : (H (-1)).obj J ⟶ (H (-1)).obj J => f.hom z) hp
    change p.hom (i.hom z) = z at h
    simpa only [h] using hpz
  have he := congrArg E'.hom.hom hpz'
  simpa [z] using he
end

abbrev VFour := Multiplicative (ZMod 2 × ZMod 2)
lemma fourSq (x : VFour) : x*x = 1 := by
  change x.toAdd + x.toAdd = (0 : ZMod 2 × ZMod 2)
  have h (a : ZMod 2) : a+a=0 := by fin_cases a <;> decide
  exact Prod.ext (h x.toAdd.1) (h x.toAdd.2)

lemma fourCard : 2 < Fintype.card VFour := by
  change 2 < Fintype.card (ZMod 2 × ZMod 2)
  simp
end OMA.MoAux

open OMA.MoAux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_311053.main) := by
  intro H
  let G := VFour
  let R := reg G
  let T := triv G
  let I := augI (G := G)
  let J := dual I
  let M := MoAux.pair T J
  let F := Rep.free ℤ G Bool
  let S := pairSc (augSc (G := G)) (dualSc (G := G))
  haveI : Module.IsReflexive ℤ I := refI
  let e₁ : S.X₁ ≅ dual M := pairSwap I (dual T) ≪≫ pairIso (Iso.refl _) (biDual I) ≪≫ dualPair T J
  let e₂ : S.X₂ ≅ F := pairIso (Iso.refl R) dualReg.symm ≪≫ freeIso
  let f := e₁.inv ≫ S.f ≫ e₂.hom
  let g : F ⟶ M := e₂.inv ≫ S.g
  have h : f ≫ g = 0 := by simp [f,g]
  let U := ShortComplex.mk f g h
  have hf : e₁.hom ≫ f = S.f ≫ e₂.hom := by simp [f]
  have hg : e₂.hom ≫ g = S.g ≫ (Iso.refl M).hom := by
    calc
      e₂.hom ≫ g = S.g := by simp [g]
      _ = _ := (Category.comp_id S.g).symm
  have e : S ≅ U := ShortComplex.isoMk e₁ e₂ (Iso.refl M) hf hg
  have hU : U.ShortExact := ShortComplex.shortExact_of_iso e (repExact (pairGood augGood dualGood))
  have hp := H G M M.ρ Bool f g h hU (-1)
  exact notPeriodic fourSq fourCard hp
