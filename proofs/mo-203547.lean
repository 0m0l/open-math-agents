import OMAStatements.S_mo_203547
import Mathlib
open OMA.S_mo_203547
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry

noncomputable section
namespace Sol

/-- restriction of functions -/
abbrev rs {X : Scheme} {V W : X.Opens} (h : V ≤ W) : Γ(X, W) →+* Γ(X, V) :=
  (X.presheaf.map (homOfLE h).op).hom

/-- restriction of sections -/
abbrev ms {X : Scheme} (M : X.Modules) {V W : X.Opens} (h : V ≤ W) : Γ(M, W) →+ Γ(M, V) :=
  (M.presheaf.map (homOfLE h).op).hom

lemma ms_smul {X : Scheme} (M : X.Modules) {V W : X.Opens} (h : V ≤ W) (r : Γ(X, W)) (x : Γ(M, W)) :
    ms M h (r • x) = rs h r • ms M h x := Scheme.Modules.map_smul M (homOfLE h) r x

lemma ms_ms {X : Scheme} (M : X.Modules) {U V W : X.Opens} (h : V ≤ W) (h' : U ≤ V) (x : Γ(M, W)) :
    ms M h' (ms M h x) = ms M (h'.trans h) x := by
  have := M.presheaf.map_comp (homOfLE h).op (homOfLE h').op
  exact (ConcreteCategory.congr_hom this x).symm

lemma rs_rs {X : Scheme} {U V W : X.Opens} (h : V ≤ W) (h' : U ≤ V) (x : Γ(X, W)) :
    rs h' (rs h x) = rs (h'.trans h) x := by
  have := X.presheaf.map_comp (homOfLE h).op (homOfLE h').op
  exact (ConcreteCategory.congr_hom this x).symm

lemma ms_self {X : Scheme} (M : X.Modules) {W : X.Opens} (h : W ≤ W) (x : Γ(M, W)) : ms M h x = x := by
  have := M.presheaf.map_id (op W)
  exact ConcreteCategory.congr_hom this x

lemma rs_self {X : Scheme} {W : X.Opens} (h : W ≤ W) (x : Γ(X, W)) : rs h x = x := by
  have := X.presheaf.map_id (op W)
  exact ConcreteCategory.congr_hom this x

structure Coord {X : Scheme} (M : X.Modules) (U : X.Opens) (J : Type) where
  e : ∀ W : X.Opens, W ≤ U → (Γ(M, W) ≃ₗ[Γ(X, W)] (J → Γ(X, W)))
  res : ∀ {V W : X.Opens} (h : V ≤ W) (hW : W ≤ U) (s : Γ(M, W)) (j : J),
    e V (h.trans hW) (ms M h s) j = rs h (e W hW s j)

def Coord.mono {X : Scheme} {M : X.Modules} {U U' : X.Opens} {J : Type} (c : Coord M U J)
    (h : U' ≤ U) : Coord M U' J where
  e W hW := c.e W (hW.trans h)
  res h' hW s j := c.res h' (hW.trans h) s j

abbrev unitM (X : Scheme) : X.Modules := SheafOfModules.unit X.ringCatSheaf

/-- projections from the trivial bundle -/
def trivProj (X : Scheme) (r : ℕ) (j : Fin r) : trivialBundle X r ⟶ unitM X :=
  Sigma.desc (f := fun _ : Fin r => unitM X) (fun i => if i = j then 𝟙 _ else 0)

def trivIncl (X : Scheme) (r : ℕ) (j : Fin r) : unitM X ⟶ trivialBundle X r :=
  Sigma.ι (fun _ : Fin r => unitM X) j

lemma trivIncl_proj (X : Scheme) (r : ℕ) (i j : Fin r) :
    trivIncl X r i ≫ trivProj X r j = if i = j then 𝟙 _ else 0 := by
  unfold trivIncl trivProj
  exact Sigma.ι_desc _ _

lemma trivProj_incl (X : Scheme) (r : ℕ) :
    ∑ j, trivProj X r j ≫ trivIncl X r j = 𝟙 (trivialBundle X r) := by
  refine Sigma.hom_ext (f := fun _ : Fin r => unitM X) _ _ fun i => ?_
  change trivIncl X r i ≫ _ = trivIncl X r i ≫ _
  rw [Preadditive.comp_sum]
  simp only [← Category.assoc, trivIncl_proj]
  simp [ite_comp]

end Sol

namespace Sol

/-- sections of the unit module are functions -/
lemma trivCoord_bij {X : Scheme} {M : X.Modules} {r : ℕ} (θ : M ≅ trivialBundle X r) (W : X.Opens) :
    Function.Bijective (fun (s : Γ(M, W)) (j : Fin r) => ((θ.hom ≫ trivProj X r j).app W s : Γ(unitM X, W))) := by
  have key1 : ∀ i j, (trivIncl X r i ≫ θ.inv) ≫ (θ.hom ≫ trivProj X r j) = if i = j then 𝟙 _ else 0 := by
    intro i j; rw [← trivIncl_proj]; simp
  have key2 : ∑ j, (θ.hom ≫ trivProj X r j) ≫ (trivIncl X r j ≫ θ.inv) = 𝟙 M := by
    have := congr(θ.hom ≫ $(trivProj_incl X r) ≫ θ.inv)
    simpa [Preadditive.comp_sum, Preadditive.sum_comp] using this
  have happ : ∀ (s : Γ(M, W)), ∑ j, (trivIncl X r j ≫ θ.inv).app W ((θ.hom ≫ trivProj X r j).app W s) = s := by
    intro s
    have h1 : ∀ (S : Finset (Fin r)), (∑ j ∈ S, (θ.hom ≫ trivProj X r j) ≫ (trivIncl X r j ≫ θ.inv)).app W s
        = ∑ j ∈ S, (trivIncl X r j ≫ θ.inv).app W ((θ.hom ≫ trivProj X r j).app W s) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Scheme.Modules.Hom.add_app, ← ih]
        rfl
    rw [← h1, key2]; rfl
  constructor
  · intro s s' h
    rw [← happ s, ← happ s']
    refine Finset.sum_congr rfl fun j _ => ?_
    exact congrArg _ (congrFun h j)
  · intro a
    refine ⟨∑ i, (trivIncl X r i ≫ θ.inv).app W (a i), ?_⟩
    funext j
    change (θ.hom ≫ trivProj X r j).app W (∑ i, (trivIncl X r i ≫ θ.inv).app W (a i)) = a j
    rw [map_sum]
    have : ∀ i, (θ.hom ≫ trivProj X r j).app W ((trivIncl X r i ≫ θ.inv).app W (a i)) = if i = j then a i else 0 := by
      intro i
      change ((trivIncl X r i ≫ θ.inv) ≫ (θ.hom ≫ trivProj X r j)).app W (a i) = _
      rw [key1]
      split_ifs <;> rfl
    rw [Finset.sum_congr rfl fun i _ => this i]
    simp

def trivCoord {X : Scheme} {M : X.Modules} {r : ℕ} (θ : M ≅ trivialBundle X r) : Coord M ⊤ (Fin r) where
  e W _ := LinearEquiv.ofBijective
    ({ toFun := fun (s : Γ(M, W)) (j : Fin r) => ((θ.hom ≫ trivProj X r j).app W s : Γ(unitM X, W))
       map_add' := fun a b => by funext j; exact map_add _ a b
       map_smul' := fun a b => by funext j; exact Scheme.Modules.Hom.app_smul _ a b } : Γ(M, W) →ₗ[Γ(X, W)] (Fin r → Γ(X, W)))
    (trivCoord_bij θ W)
  res {V W} h hW s j := by
    have := (θ.hom ≫ trivProj X r j).mapPresheaf.naturality (homOfLE h).op
    exact ConcreteCategory.congr_hom this s

/-- coordinates from a local trivialization -/
lemma coord_of_iso {X : Scheme} {M : X.Modules} {r : ℕ} (U : X.Opens)
    (θ : (Scheme.Modules.pullback U.ι).obj M ≅ trivialBundle U.toScheme r) :
    Nonempty (Coord M U (Fin r)) := by
  let c := trivCoord ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app M ≪≫ θ)
  have him : ∀ W : X.Opens, W ≤ U → U.ι ''ᵁ (U.ι ⁻¹ᵁ W) = W := by
    intro W hW
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    exact inf_eq_right.mpr hW
  let α : ∀ W : X.Opens, W ≤ U → (Γ(X, W) ≃+* Γ(U.toScheme, U.ι ⁻¹ᵁ W)) := fun W hW =>
    ((X.presheaf.mapIso (eqToIso (him W hW)).op) ≪≫ U.ι.appIso (U.ι ⁻¹ᵁ W)).commRingCatIsoToRingEquiv
  have hα : ∀ W hW x, α W hW x = (U.ι.appIso (U.ι ⁻¹ᵁ W)).hom (rs (him W hW).le x) := by
    intro W hW x; rfl
  let β : ∀ W : X.Opens, (hW : W ≤ U) → (Γ(M, W) ≃+ Γ(M.restrict U.ι, U.ι ⁻¹ᵁ W)) := fun W hW =>
    (M.presheaf.mapIso (eqToIso (him W hW)).op).addCommGroupIsoToAddEquiv
  have hβ : ∀ W hW x, β W hW x = ms M (him W hW).le x := by
    intro W hW x; rfl
  have hβs : ∀ W hW (a : Γ(X, W)) x, β W hW (a • x) = α W hW a • β W hW x := by
    intro W hW a x
    rw [hβ W hW, hβ W hW, hα W hW, ms_smul]
    change _ = (U.ι.appIso (U.ι ⁻¹ᵁ W)).inv ((U.ι.appIso (U.ι ⁻¹ᵁ W)).hom (rs (him W hW).le a)) • ms M (him W hW).le x
    rw [Iso.hom_inv_id_apply]
  have hres : ∀ {V W : X.Opens} (h : V ≤ W) (hW : W ≤ U) (x : Γ(X, W)),
      α V (h.trans hW) (rs h x) = rs (X := U.toScheme) (show U.ι ⁻¹ᵁ V ≤ U.ι ⁻¹ᵁ W from fun y hy => h hy) (α W hW x) := by
    intro V W h hW x
    have h1 : ∀ (V' : X.Opens) (hV' : V' ≤ U) y, α V' hV' y = U.ι.app V' y := by
      intro V' hV' y
      rw [hα V' hV', Scheme.Hom.appIso_hom']
      have := Scheme.Hom.map_appLE U.ι (U := U.ι ''ᵁ (U.ι ⁻¹ᵁ V')) (V := U.ι ⁻¹ᵁ V') (U' := V')
        (U.ι.preimage_image_eq _).ge (homOfLE (him V' hV').le).op
      refine (ConcreteCategory.congr_hom this y).trans ?_
      rw [Scheme.Hom.app_eq_appLE]
    rw [h1 V (h.trans hW), h1 W hW]
    exact ConcreteCategory.congr_hom (U.ι.naturality (homOfLE h).op) x
  refine ⟨⟨fun W hW => 
    { toFun := fun s j => (α W hW).symm (c.e (U.ι ⁻¹ᵁ W) le_top (β W hW s) j)
      invFun := fun a => (β W hW).symm ((c.e (U.ι ⁻¹ᵁ W) le_top).symm fun j => α W hW (a j))
      left_inv := fun s => by simp
      right_inv := fun a => by simp
      map_add' := fun s s' => by funext j; simp
      map_smul' := fun a s => by funext j; simp [hβs] }, ?_⟩⟩
  intro V W h hW s j
  change (α V (h.trans hW)).symm _ = rs h ((α W hW).symm _)
  rw [RingEquiv.symm_apply_eq, hres h hW, RingEquiv.apply_symm_apply, ← c.res]
  refine congrArg (fun z => c.e (U.ι ⁻¹ᵁ V) le_top z j) ?_
  rw [hβ V (h.trans hW), hβ W hW]
  exact (ms_ms M h _ s).trans (ms_ms M _ (U.ι.image_mono (show U.ι ⁻¹ᵁ V ≤ U.ι ⁻¹ᵁ W from fun y hy => h hy)) s).symm

end Sol

namespace Sol

section core
variable {X : Scheme.{0}} (F : X.Modules) {J : Type}

lemma ms_glue {ι : Type} (U : ι → X.Opens) (V : X.Opens) (hU : ∀ i, U i ≤ V) (hV : V ≤ iSup U)
    (s : ∀ i, Γ(F, U i)) (h : ∀ i j, ms F (inf_le_left : U i ⊓ U j ≤ U i) (s i) = ms F inf_le_right (s j)) :
    ∃ σ : Γ(F, V), ∀ i, ms F (hU i) σ = s i := by
  obtain ⟨σ, hσ, -⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨_, F.isSheaf⟩ U V (fun i => homOfLE (hU i)) hV s h
  exact ⟨σ, hσ⟩

lemma ms_ext {ι : Type} (U : ι → X.Opens) (V : X.Opens) (hU : ∀ i, U i ≤ V) (hV : V ≤ iSup U)
    (s s' : Γ(F, V)) (h : ∀ i, ms F (hU i) s = ms F (hU i) s') : s = s' :=
  TopCat.Sheaf.eq_of_locally_eq' ⟨_, F.isSheaf⟩ U V (fun i => homOfLE (hU i)) hV s s' h

/-- affine charts with coordinates below any open -/
lemma exists_chart (hF : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty (Coord F U J)) (V : X.Opens) (x : X)
    (hx : x ∈ V) : ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧ U ≤ V ∧ Nonempty (Coord F U J) := by
  obtain ⟨U, hxU, ⟨c⟩⟩ := hF x
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWU⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open (show x ∈ U ⊓ V from ⟨hxU, hx⟩) (U ⊓ V).isOpen
  exact ⟨W, hW, hxW, fun y hy => (hWU hy).2, ⟨c.mono fun y hy => (hWU hy).1⟩⟩

variable (t : Γ(X, ⊤))

lemma coe_basic (U : X.Opens) (hU : IsAffineOpen U) :
    IsLocalization.Away (rs le_top t : Γ(X, U)) Γ(X, X.basicOpen (rs le_top t : Γ(X, U))) :=
  hU.isLocalization_basicOpen _

lemma basic_res (U : X.Opens) : X.basicOpen (rs le_top t : Γ(X, U)) = U ⊓ X.basicOpen t :=
  X.basicOpen_res t (homOfLE le_top).op

lemma t_unit {V : X.Opens} (hV : V ≤ X.basicOpen t) : IsUnit (rs le_top t : Γ(X, V)) := by
  have h := RingedSpace.isUnit_res_basicOpen X.toRingedSpace t
  have := h.map (rs hV)
  convert this using 1
  exact (rs_rs (X := X) (X.basicOpen_le t) hV t).symm

lemma ms_inj (hF : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty (Coord F U J))
    (htor : ∀ U : X.Opens, IsAffineOpen U → ∀ a : Γ(X, U), rs le_top t * a = 0 → a = 0)
    (V : X.Opens) (s : Γ(F, V)) (hs : ms F (inf_le_left : V ⊓ X.basicOpen t ≤ V) s = 0) : s = 0 := by
  choose U hUa hxU hUV c using fun x : V => exists_chart F hF V x.1 x.2
  refine ms_ext F U V hUV (fun x hx => TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩) _ _ fun x => ?_
  rw [map_zero]
  obtain ⟨c⟩ := c x
  apply (c.e (U x) le_rfl).injective
  rw [map_zero]
  funext j
  have hle : X.basicOpen (rs le_top t : Γ(X, U x)) ≤ U x := X.basicOpen_le _
  have h0 : rs hle (c.e (U x) le_rfl (ms F (hUV x) s) j) = 0 := by
    rw [← c.res hle le_rfl, ms_ms]
    have h2 : X.basicOpen (rs le_top t : Γ(X, U x)) ≤ V ⊓ X.basicOpen t := by
      rw [basic_res]; exact inf_le_inf_right _ (hUV x)
    rw [← ms_ms F inf_le_left h2, hs, map_zero, map_zero]; rfl
  have := coe_basic t (U x) (hUa x)
  have h1 := (IsLocalization.map_eq_zero_iff (Submonoid.powers (rs le_top t : Γ(X, U x)))
    Γ(X, X.basicOpen (rs le_top t : Γ(X, U x))) (c.e (U x) le_rfl (ms F (hUV x) s) j)).mp h0
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := h1
  change (rs le_top t : Γ(X, U x)) ^ n * _ = 0 at hn
  induction n with
  | zero => simpa using hn
  | succ n ih => exact ih (htor _ (hUa x) _ (by rw [← mul_assoc, ← pow_succ']; exact hn))

lemma ms_tor (hF : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty (Coord F U J))
    (htor : ∀ U : X.Opens, IsAffineOpen U → ∀ a : Γ(X, U), rs le_top t * a = 0 → a = 0)
    (V : X.Opens) (s s' : Γ(F, V)) (hs : (rs le_top t : Γ(X, V)) • s = (rs le_top t : Γ(X, V)) • s') : s = s' := by
  rw [← sub_eq_zero]
  apply ms_inj F t hF htor
  have h1 : ms F (inf_le_left : V ⊓ X.basicOpen t ≤ V) ((rs le_top t : Γ(X, V)) • (s - s')) = 0 := by
    rw [smul_sub, hs, sub_self, map_zero]
  rw [ms_smul, rs_rs] at h1
  exact (t_unit t inf_le_right).smul_eq_zero.mp h1

/-- extension of sections over the basic open set of t, up to a power of t -/
lemma exists_ext [CompactSpace X] [Finite J] (hF : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty (Coord F U J))
    (htor : ∀ U : X.Opens, IsAffineOpen U → ∀ a : Γ(X, U), rs le_top t * a = 0 → a = 0)
    (s : Γ(F, X.basicOpen t)) : ∃ (N : ℕ) (σ : Γ(F, ⊤)),
      ms F le_top σ = (rs le_top t : Γ(X, X.basicOpen t)) ^ N • s := by
  classical
  have := Fintype.ofFinite J
  have hloc : ∀ x : X, ∃ (U : X.Opens) (N : ℕ), x ∈ U ∧ ∀ M ≥ N, ∃ (τ : Γ(F, U)),
      ms F (inf_le_left : U ⊓ X.basicOpen t ≤ U) τ = (rs le_top t : Γ(X, U ⊓ X.basicOpen t)) ^ M • ms F (inf_le_right : U ⊓ X.basicOpen t ≤ X.basicOpen t) s := by
    intro x
    obtain ⟨U, hU, hxU, -, ⟨c⟩⟩ := exists_chart F hF ⊤ x trivial
    have hloc := coe_basic t U hU
    have hle : X.basicOpen (rs le_top t : Γ(X, U)) ≤ U := X.basicOpen_le _
    have hle2 : X.basicOpen (rs le_top t : Γ(X, U)) ≤ X.basicOpen t := by rw [basic_res]; exact inf_le_right
    let f := c.e _ hle (ms F hle2 s)
    have h1 : ∀ j, ∃ (n : ℕ) (g : Γ(X, U)), rs hle g = (rs le_top t) ^ n * f j := by
      intro j
      obtain ⟨⟨g, ⟨_, n, rfl⟩⟩, hg⟩ := IsLocalization.surj (Submonoid.powers (rs le_top t : Γ(X, U))) (f j)
      refine ⟨n, g, ?_⟩
      change _ = rs hle g at hg
      rw [← hg, mul_comm]
      congr 1
      change rs hle ((rs le_top t) ^ n) = _
      rw [map_pow, rs_rs]
    choose n g hg using h1
    refine ⟨U, Finset.univ.sup n, hxU, fun M hM => ?_⟩
    refine ⟨(c.e U le_rfl).symm fun j => (rs le_top t) ^ (M - n j) * g j, ?_⟩
    have key : ms F hle ((c.e U le_rfl).symm fun j => (rs le_top t) ^ (M - n j) * g j) = (rs le_top t : Γ(X, X.basicOpen (rs le_top t : Γ(X, U)))) ^ M • ms F hle2 s := by
      apply (c.e _ hle).injective
      funext j
      rw [c.res hle le_rfl, LinearEquiv.apply_symm_apply, map_mul, map_pow, rs_rs, hg, map_smul, ← mul_assoc, ← pow_add]
      have : M - n j + n j = M := Nat.sub_add_cancel ((Finset.le_sup (Finset.mem_univ j)).trans hM)
      rw [this]; rfl
    have hb : U ⊓ X.basicOpen t ≤ X.basicOpen (rs le_top t : Γ(X, U)) := (basic_res t U).ge
    have := congrArg (ms F hb) key
    rw [ms_ms, ms_smul, ms_ms, map_pow, rs_rs] at this
    exact this
  choose U N hxU hτ using hloc
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover (fun x => (U x : Set X)) (fun x => (U x).isOpen)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hxU x⟩)
  choose τ hτ using fun x : S => hτ x.1 (S.sup N) (Finset.le_sup x.2)
  obtain ⟨σ, hσ⟩ := ms_glue F (fun x : S => U x.1) ⊤ (fun _ => le_top) (by
      intro x _
      obtain ⟨y, hy⟩ := Set.mem_iUnion.mp (hS (Set.mem_univ x))
      obtain ⟨hyS, hxy⟩ := Set.mem_iUnion.mp hy
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨y, hyS⟩, hxy⟩) τ (by
      intro x y
      rw [← sub_eq_zero]
      apply ms_inj F t hF htor
      rw [map_sub, sub_eq_zero, ms_ms, ms_ms]
      have hx := congrArg (ms F (show (U x.1 ⊓ U y.1) ⊓ X.basicOpen t ≤ U x.1 ⊓ X.basicOpen t from inf_le_inf_right _ inf_le_left)) (hτ x)
      have hy := congrArg (ms F (show (U x.1 ⊓ U y.1) ⊓ X.basicOpen t ≤ U y.1 ⊓ X.basicOpen t from inf_le_inf_right _ inf_le_right)) (hτ y)
      rw [ms_ms, ms_smul, ms_ms, map_pow, rs_rs] at hx hy
      rw [hx, hy])
  refine ⟨S.sup N, σ, ?_⟩
  refine ms_ext F (fun x : S => U x.1 ⊓ X.basicOpen t) _ (fun _ => inf_le_right) (by
      intro x hx
      obtain ⟨y, hy⟩ := Set.mem_iUnion.mp (hS (Set.mem_univ x))
      obtain ⟨hyS, hxy⟩ := Set.mem_iUnion.mp hy
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨y, hyS⟩, hxy, hx⟩) _ _ fun x => ?_
  rw [ms_smul, map_pow, rs_rs, ← hτ x, ← hσ x, ms_ms, ms_ms]

end core
end Sol

namespace Sol
section core2
variable {X : Scheme.{0}} (F : X.Modules) {J : Type} (t : Γ(X, ⊤))

/-- a global section whose restriction to the locus t = 0 does not vanish -/
theorem exists_not_dvd [IsLocallyNoetherian X] [CompactSpace X] [Finite J]
    (hF : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty (Coord F U J))
    (htor : ∀ U : X.Opens, IsAffineOpen U → ∀ a : Γ(X, U), rs le_top t * a = 0 → a = 0)
    (s : Γ(F, X.basicOpen t))
    (hs : ∀ (V : X.Opens) (hV : V ≤ X.basicOpen t), ms F hV s = 0 → V = ⊥)
    (x : X) (hx : x ∉ X.basicOpen t) :
    ∃ (σ : Γ(F, ⊤)) (U : X.Opens) (_ : IsAffineOpen U) (c : Coord F U J) (j : J),
      ¬ (rs le_top t : Γ(X, U)) ∣ c.e U le_rfl (ms F le_top σ) j := by
  classical
  by_contra hcon
  push Not at hcon
  have hdiv : ∀ σ : Γ(F, ⊤), ∃ σ' : Γ(F, ⊤), σ = t • σ' := by
    intro σ
    choose U hUa hxU hUV c' using fun x : X => exists_chart F hF ⊤ x trivial
    let c := fun x => Classical.choice (c' x)
    choose g hg using fun x j => hcon σ (U x) (hUa x) (c x) j
    let τ : ∀ x, Γ(F, U x) := fun x => ((c x).e _ le_rfl).symm (g x)
    have hτ : ∀ x, ms F le_top σ = (rs le_top t : Γ(X, U x)) • τ x := by
      intro x
      apply ((c x).e _ le_rfl).injective
      funext j
      rw [map_smul, LinearEquiv.apply_symm_apply]
      exact hg x j
    have hcov : (⊤ : X.Opens) ≤ iSup U := fun x _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hxU x⟩
    obtain ⟨σ', hσ'⟩ := ms_glue F U ⊤ (fun _ => le_top) hcov τ (by
      intro x y
      apply ms_tor F t hF htor
      have h1 := congrArg (ms F (inf_le_left : U x ⊓ U y ≤ U x)) (hτ x)
      have h2 := congrArg (ms F (inf_le_right : U x ⊓ U y ≤ U y)) (hτ y)
      rw [ms_ms, ms_smul, rs_rs] at h1 h2
      rw [← h1, ← h2])
    refine ⟨σ', ms_ext F U ⊤ (fun _ => le_top) hcov _ _ fun x => ?_⟩
    rw [ms_smul, hσ', hτ]
  have hpow : ∀ (n : ℕ) (σ : Γ(F, ⊤)), ∃ σ' : Γ(F, ⊤), σ = t ^ n • σ' := by
    intro n
    induction n with
    | zero => exact fun σ => ⟨σ, by simp⟩
    | succ n ih =>
      intro σ
      obtain ⟨σ1, h1⟩ := ih σ
      obtain ⟨σ2, h2⟩ := hdiv σ1
      exact ⟨σ2, by rw [h1, h2, smul_smul, pow_succ]⟩
  obtain ⟨N, σ, hσ⟩ := exists_ext F t hF htor s
  obtain ⟨U, hU, hxU, -, ⟨c⟩⟩ := exists_chart F hF ⊤ x trivial
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have := Fintype.ofFinite J
  let f : J → Γ(X, U) := c.e U le_rfl (ms F le_top σ)
  have hf : f ∈ (⨅ i : ℕ, (Ideal.span {(rs le_top t : Γ(X, U))}) ^ i • ⊤ : Submodule Γ(X, U) (J → Γ(X, U))) := by
    rw [Submodule.mem_iInf]
    intro n
    obtain ⟨σ', h⟩ := hpow n σ
    have : f = (rs le_top t : Γ(X, U)) ^ n • c.e U le_rfl (ms F le_top σ') := by
      change c.e U le_rfl (ms F le_top σ) = _
      rw [h, ms_smul, map_smul, map_pow]
    rw [this]
    exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) n) trivial
  obtain ⟨⟨r, hr⟩, hrf⟩ := (Ideal.mem_iInf_smul_pow_eq_bot_iff _ f).mp hf
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hr
  change (a * rs le_top t) • f = f at hrf
  -- the open set where 1 - a t is invertible
  have hxW : x ∈ X.basicOpen (1 - a * (rs le_top t : Γ(X, U))) := by
    have hnot : ¬ IsUnit (X.presheaf.germ U x hxU (rs le_top t : Γ(X, U))) := by
      intro h
      have := (X.mem_basicOpen (rs le_top t : Γ(X, U)) x hxU).mpr h
      rw [basic_res] at this
      exact hx this.2
    rw [X.mem_basicOpen _ x hxU, map_sub, map_one, map_mul]
    by_contra h
    have h1 := (IsLocalRing.mem_maximalIdeal _).mpr h
    have h2 := Ideal.mul_mem_left (IsLocalRing.maximalIdeal (X.presheaf.stalk x)) (X.presheaf.germ U x hxU a) ((IsLocalRing.mem_maximalIdeal _).mpr hnot)
    have h3 := Ideal.add_mem _ h1 h2
    rw [sub_add_cancel] at h3
    exact (IsLocalRing.mem_maximalIdeal _).mp h3 isUnit_one
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVW⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hxW (X.basicOpen _).isOpen
  have hVW : V ≤ X.basicOpen (1 - a * (rs le_top t : Γ(X, U))) := hVW
  have hVU : V ≤ U := hVW.trans (X.basicOpen_le _)
  have hσV : ms F (le_top : V ≤ ⊤) σ = 0 := by
    apply (c.e V hVU).injective
    rw [map_zero]
    funext j
    rw [← ms_ms F le_top hVU, c.res hVU le_rfl]
    change rs hVU (f j) = 0
    have hu : IsUnit (rs hVU (1 - a * (rs le_top t : Γ(X, U)))) := by
      have h := (RingedSpace.isUnit_res_basicOpen X.toRingedSpace (1 - a * (rs le_top t : Γ(X, U)))).map (rs hVW)
      convert h using 1
      exact (rs_rs (X := X) (X.basicOpen_le _) hVW _).symm
    refine (hu.mul_right_eq_zero).mp ?_
    rw [← map_mul]
    have := congrFun hrf j
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [sub_mul, one_mul, this, sub_self, map_zero]
  have hbot := hs (V ⊓ X.basicOpen t) inf_le_right (by
    have h1 := congrArg (ms F (inf_le_right : V ⊓ X.basicOpen t ≤ X.basicOpen t)) hσ
    rw [ms_ms, ← ms_ms F le_top (inf_le_left : V ⊓ X.basicOpen t ≤ V), hσV, map_zero, ms_smul, map_pow, rs_rs] at h1
    exact (((t_unit t inf_le_right).pow N).smul_eq_zero.mp h1.symm))
  rw [← basic_res] at hbot
  have hloc := coe_basic t V hV
  have hsub : Subsingleton Γ(X, X.basicOpen (rs le_top t : Γ(X, V))) := by rw [hbot]; infer_instance
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (rs le_top t : Γ(X, V)))
    Γ(X, X.basicOpen (rs le_top t : Γ(X, V))) (1 : Γ(X, V))).mp (Subsingleton.elim _ _)
  have h10 : (1 : Γ(X, V)) = 0 := by
    change (rs le_top t : Γ(X, V)) ^ n * _ = 0 at hn
    induction n with
    | zero => simpa using hn
    | succ n ih => exact ih (htor _ hV _ (by rw [← mul_assoc, ← pow_succ']; exact hn))
  have := congrArg (X.presheaf.germ V x hxV) h10
  rw [map_one, map_zero] at this
  exact one_ne_zero this
end core2
end Sol

namespace Sol

section detect
variable {X Z : Scheme.{0}} (ι : Z ⟶ X) (F : X.Modules) {J : Type} {U : X.Opens} (c : Coord F U J) (j : J)

abbrev detMap (ι : Z ⟶ X) (U : X.Opens) : (ι ⁻¹ᵁ U).toScheme ⟶ X := (ι ⁻¹ᵁ U).ι ≫ ι

lemma detMap_le (ι : Z ⟶ X) (U V : X.Opens) : detMap ι U ⁻¹ᵁ V ≤ detMap ι U ⁻¹ᵁ (V ⊓ U) :=
  fun x hx => ⟨hx, x.2⟩

/-- coordinate function pulled back to the preimage of the chart -/
def psiFun (V : X.Opens) : Γ(F, V) →+ Γ((ι ⁻¹ᵁ U).toScheme, detMap ι U ⁻¹ᵁ V) where
  toFun s := (detMap ι U).appLE (V ⊓ U) _ (detMap_le ι U V) (c.e _ inf_le_right (ms F inf_le_left s) j)
  map_zero' := by rw [map_zero, map_zero, Pi.zero_apply, map_zero]
  map_add' a b := by rw [map_add, map_add, Pi.add_apply, map_add]

abbrev detTarget (ι : Z ⟶ X) (U : X.Opens) : Z.Modules :=
  (Scheme.Modules.pushforward (ι ⁻¹ᵁ U).ι).obj (unitM _)

def psi : F ⟶ (Scheme.Modules.pushforward ι).obj (detTarget ι U) := by
  refine ⟨PresheafOfModules.homMk (M₁ := F.val) (M₂ := ((Scheme.Modules.pushforward ι).obj (detTarget ι U)).val)
    { app := fun V => AddCommGrpCat.ofHom (psiFun ι F c j V.unop)
      naturality := ?_ } ?_⟩
  · intro V W f
    refine ConcreteCategory.hom_ext _ _ fun (s : Γ(F, V.unop)) => ?_
    change psiFun ι F c j W.unop (ms F f.unop.le s) = rs (show detMap ι U ⁻¹ᵁ W.unop ≤ detMap ι U ⁻¹ᵁ V.unop from fun x hx => f.unop.le hx) (psiFun ι F c j V.unop s)
    change (detMap ι U).appLE _ _ _ (c.e _ _ _ j) = rs _ ((detMap ι U).appLE _ _ _ (c.e _ _ _ j))
    have h1 := c.res (inf_le_inf_right U f.unop.le) inf_le_right (ms F (inf_le_left : V.unop ⊓ U ≤ _) s) j
    rw [ms_ms] at h1
    rw [ms_ms, h1]
    have h2 := (detMap ι U).map_appLE (detMap_le ι U W.unop) (homOfLE (inf_le_inf_right U f.unop.le)).op
    have h3 := (detMap ι U).appLE_map (detMap_le ι U V.unop) (homOfLE (show detMap ι U ⁻¹ᵁ W.unop ≤ detMap ι U ⁻¹ᵁ V.unop from fun x hx => f.unop.le hx)).op
    exact (ConcreteCategory.congr_hom h2 _).trans (ConcreteCategory.congr_hom h3 _).symm
  · intro V (r : Γ(X, V.unop)) (s : Γ(F, V.unop))
    change psiFun ι F c j V.unop (r • s) = (detMap ι U).app V.unop r * psiFun ι F c j V.unop s
    change (detMap ι U).appLE _ _ _ (c.e _ _ _ j) = _ * (detMap ι U).appLE _ _ _ (c.e _ _ _ j)
    rw [ms_smul, map_smul, Pi.smul_apply, smul_eq_mul, map_mul]
    congr 1
    have h2 := (detMap ι U).map_appLE (detMap_le ι U V.unop) (homOfLE (inf_le_left : V.unop ⊓ U ≤ _)).op
    refine (ConcreteCategory.congr_hom h2 _).trans ?_
    rw [Scheme.Hom.app_eq_appLE]

lemma detect [hZ : Subsingleton Γ((Scheme.Modules.pullback ι).obj F, ⊤)] (σ : Γ(F, ⊤)) :
    (detMap ι U).appLE U ⊤ (fun x _ => x.2) (c.e U le_rfl (ms F le_top σ) j) = 0 := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction ι
  let θ := (adj.homEquiv _ _).symm (psi ι F c j)
  have h : adj.unit.app F ≫ (Scheme.Modules.pushforward ι).map θ = psi ι F c j := by
    exact ((adj.homEquiv_unit (X := F) (Y := detTarget ι U) (f := θ)).symm).trans (Equiv.apply_symm_apply _ _)
  have h1 : (psi ι F c j).app ⊤ σ = 0 := by
    rw [← h]
    change θ.app ⊤ ((adj.unit.app F).app ⊤ σ) = 0
    have : ((adj.unit.app F).app ⊤ σ : Γ((Scheme.Modules.pullback ι).obj F, ⊤)) = 0 := hZ.elim _ _
    have h0 : θ.app ⊤ (0 : Γ((Scheme.Modules.pullback ι).obj F, ⊤)) = 0 := map_zero _
    exact (congrArg (θ.app ⊤) this).trans h0
  change (detMap ι U).appLE _ _ _ (c.e _ _ _ j) = 0 at h1
  have h2 : X.presheaf.map (homOfLE (inf_le_right : ⊤ ⊓ U ≤ U)).op ≫ (detMap ι U).appLE (⊤ ⊓ U) ⊤ (fun x _ => ⟨trivial, x.2⟩)
    = (detMap ι U).appLE U ⊤ (fun x _ => x.2) := Scheme.Hom.map_appLE _ _ _
  refine (ConcreteCategory.congr_hom h2 _).symm.trans ?_
  refine Eq.trans ?_ h1
  have h3 := c.res (inf_le_right : ⊤ ⊓ U ≤ U) le_rfl (ms F le_top σ) j
  rw [ms_ms] at h3
  exact congrArg ((detMap ι U).appLE (⊤ ⊓ U) ⊤ (fun x _ => ⟨trivial, x.2⟩)) h3.symm
end detect

end Sol

namespace Sol

lemma dvd_of_pull {R k : Type} [CommRing R] [CommRing k] (ρ : R →+* k) (hρ : Function.Surjective ρ) (ϖ : R)
    (hker : ∀ x, ρ x = 0 → ϖ ∣ x) {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of R)) (U : X.Opens) (hU : IsAffineOpen U)
    (f : Γ(X, U))
    (h : (detMap (pullback.fst π (Spec.map (CommRingCat.ofHom ρ))) U).appLE U ⊤ (fun x _ => x.2) f = 0) :
    (rs le_top (π.appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ϖ)) : Γ(X, U)) ∣ f := by
  set t := π.appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ϖ) with ht
  let I : Ideal Γ(X, U) := Ideal.span {(rs le_top t : Γ(X, U))}
  rw [← Ideal.mem_span_singleton]
  change f ∈ I
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  let m : Γ(X, U) ⟶ CommRingCat.of (Γ(X, U) ⧸ I) := CommRingCat.ofHom (Ideal.Quotient.mk I)
  let a : Spec (CommRingCat.of (Γ(X, U) ⧸ I)) ⟶ X := Spec.map m ≫ hU.fromSpec
  let φ : CommRingCat.of R ⟶ CommRingCat.of (Γ(X, U) ⧸ I) :=
    (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ π.appLE ⊤ U le_top ≫ m
  have ha : a ≫ π = Spec.map φ := by
    have h1 := IsAffineOpen.SpecMap_appLE_fromSpec π (isAffineOpen_top (Spec (CommRingCat.of R))) hU le_top
    rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at h1
    simp only [a, φ, Spec.map_comp, Category.assoc]
    rw [← h1]
  have hφ : φ.hom ϖ = 0 := by
    change Ideal.Quotient.mk I (π.appLE ⊤ U le_top ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ϖ)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  let χ : k →+* (Γ(X, U) ⧸ I) := RingHom.liftOfSurjective ρ hρ ⟨φ.hom, by
    intro x hx
    obtain ⟨y, rfl⟩ := hker x hx
    rw [RingHom.mem_ker, map_mul, hφ, zero_mul]⟩
  have hχ : χ.comp ρ = φ.hom := RingHom.liftOfRightInverse_comp _ _ _ _
  have hcomm : a ≫ π = Spec.map (CommRingCat.ofHom χ) ≫ Spec.map (CommRingCat.ofHom ρ) := by
    rw [ha, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hχ]; rfl
  let l := pullback.lift a _ hcomm
  have hl : l ≫ pullback.fst π (Spec.map (CommRingCat.ofHom ρ)) = a := pullback.lift_fst _ _ _
  have hrange : ∀ y, a y ∈ U := by
    intro y
    have : hU.fromSpec (Spec.map m y) ∈ Set.range hU.fromSpec := ⟨_, rfl⟩
    rw [hU.range_fromSpec] at this
    exact this
  let W := (pullback.fst π (Spec.map (CommRingCat.ofHom ρ))) ⁻¹ᵁ U
  let l' : Spec (CommRingCat.of (Γ(X, U) ⧸ I)) ⟶ W.toScheme := IsOpenImmersion.lift W.ι l (by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι]
    change (pullback.fst π (Spec.map (CommRingCat.ofHom ρ))) (l y) ∈ U
    have := hrange y
    rw [← hl] at this
    exact this)
  have hl' : l' ≫ detMap (pullback.fst π (Spec.map (CommRingCat.ofHom ρ))) U = a := by
    have h9 : l' ≫ W.ι = l := IsOpenImmersion.lift_fac _ _ _
    change l' ≫ W.ι ≫ _ = a
    rw [← Category.assoc, h9, hl]
  have h2 : a.appLE U ⊤ (fun y _ => hrange y) f = 0 := by
    have h3 := Scheme.Hom.appLE_comp_appLE l' (detMap (pullback.fst π (Spec.map (CommRingCat.ofHom ρ))) U) U ⊤ ⊤
      (fun x _ => x.2) le_top
    have h4 : (l' ≫ detMap (pullback.fst π (Spec.map (CommRingCat.ofHom ρ))) U).appLE U ⊤ (by rw [hl']; exact fun y _ => hrange y) f = 0 := by
      rw [← h3]
      exact (congrArg (l'.appLE ⊤ ⊤ le_top) h).trans (map_zero _)
    simpa only [hl'] using h4
  have h5 : a.appLE U ⊤ (fun y _ => hrange y) = m ≫ (Scheme.ΓSpecIso _).inv := by
    have h6 := Scheme.Hom.appLE_comp_appLE (Spec.map m) hU.fromSpec U ⊤ ⊤ (by rw [hU.fromSpec_preimage_self]) le_top
    have h7 : hU.fromSpec.appLE U ⊤ (by rw [hU.fromSpec_preimage_self]) = (Scheme.ΓSpecIso Γ(X, U)).inv := by
      rw [Scheme.Hom.appLE, hU.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
      exact (congrArg _ ((Spec Γ(X, U)).presheaf.map_id _)).trans (Category.comp_id _)
    rw [← h6, h7, Scheme.ΓSpecIso_inv_naturality]
    congr 1
  rw [h5] at h2
  have h8 := congrArg (Scheme.ΓSpecIso (CommRingCat.of (Γ(X, U) ⧸ I))).hom h2
  rw [map_zero] at h8
  change ((m ≫ (Scheme.ΓSpecIso _).inv) ≫ (Scheme.ΓSpecIso (CommRingCat.of (Γ(X, U) ⧸ I))).hom) f = 0 at h8
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h8
  exact h8

lemma away_dvr (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (ϖ : R) (hϖ : Irreducible ϖ) :
    IsLocalization.Away ϖ (FractionRing R) := by
  have h0 : ∀ n : ℕ, algebraMap R (FractionRing R) (ϖ ^ n) ≠ 0 := fun n => by
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]; exact pow_ne_zero _ hϖ.ne_zero
  refine { map_units := ?_, surj := ?_, exists_of_eq := ?_ }
  · rintro ⟨_, n, rfl⟩
    exact (h0 n).isUnit
  · intro z
    obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := R) z
    have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hy0 hϖ
    refine ⟨(x * (u⁻¹ : Rˣ), ⟨ϖ ^ n, n, rfl⟩), ?_⟩
    have hy1 : algebraMap R (FractionRing R) y ≠ 0 := by
      rw [Ne, IsFractionRing.to_map_eq_zero_iff]; exact hy0
    change _ * algebraMap R (FractionRing R) (ϖ ^ n) = algebraMap R (FractionRing R) (x * (u⁻¹ : Rˣ))
    rw [div_mul_eq_mul_div, div_eq_iff hy1, ← map_mul, ← map_mul, hu]
    congr 1
    calc x * ϖ ^ n = x * ((u⁻¹ : Rˣ) * u) * ϖ ^ n := by simp
      _ = _ := by ring
  · intro x y h
    exact ⟨1, by rw [IsFractionRing.injective R (FractionRing R) h]⟩

end Sol

namespace Sol

lemma eq_bot_of_one_eq_zero {Z : Scheme.{0}} (V : Z.Opens) (h : (1 : Γ(Z, V)) = 0) : V = ⊥ := by
  ext x
  constructor
  · intro hx
    have := congrArg (Z.presheaf.germ V x hx) h
    rw [map_one, map_zero] at this
    exact (one_ne_zero this).elim
  · intro hx; exact hx.elim

lemma generic_section {X Z : Scheme.{0}} (j : Z ⟶ X) [IsOpenImmersion j] (F : X.Modules) (r : ℕ) (hr : 0 < r)
    (θ : (Scheme.Modules.pullback j).obj F ≅ trivialBundle Z r) (D : X.Opens) (hD : D = j.opensRange) :
    ∃ s : Γ(F, D), ∀ (V : X.Opens) (hV : V ≤ D), ms F hV s = 0 → V = ⊥ := by
  let c := trivCoord ((Scheme.Modules.restrictFunctorIsoPullback j).app F ≪≫ θ)
  let s1 : Γ(F.restrict j, ⊤) := (c.e ⊤ le_rfl).symm (fun _ => 1)
  have hj : D ≤ j ''ᵁ ⊤ := by rw [hD, Scheme.Hom.image_top_eq_opensRange]
  refine ⟨ms F hj (show Γ(F, j ''ᵁ ⊤) from s1), fun V hV h => ?_⟩
  have h1 : ms (F.restrict j) (le_top : j ⁻¹ᵁ V ≤ ⊤) s1 = 0 := by
    have h2 := congrArg (ms F (Scheme.Hom.image_preimage_le j V)) h
    rw [ms_ms, ms_ms, map_zero] at h2
    exact h2
  have h3 := c.res (le_top : j ⁻¹ᵁ V ≤ ⊤) le_rfl s1 ⟨0, hr⟩
  rw [h1, map_zero, LinearEquiv.apply_symm_apply, map_one] at h3
  have h4 := eq_bot_of_one_eq_zero _ h3.symm
  ext x
  constructor
  · intro hx
    have : x ∈ j.opensRange := hD ▸ hV hx
    obtain ⟨z, rfl⟩ := this
    have hz : z ∈ j ⁻¹ᵁ V := hx
    rw [h4] at hz
    exact hz.elim
  · intro hx; exact hx.elim

theorem no_degen (k : Type) [Field k] {X Y : Scheme.{0}} (E : Y.Modules) (hE : Subsingleton Γ(E, ⊤)) (y : Y) (r : ℕ) (hr : 0 < r)
    (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] 
    (e : IsLocalRing.ResidueField R ≃+* k) (π : X ⟶ Spec (CommRingCat.of R)) [Flat π] [IsLocallyNoetherian X] [CompactSpace X]
    (F : X.Modules) (hF : IsVectorBundle F r)
    (hgen : Nonempty ((Scheme.Modules.pullback (pullback.fst π (genericMap R))).obj F ≅
            trivialBundle (pullback π (genericMap R)) r))
    (i : pullback π (specialMap k R e) ≅ Y)
    (hsp : Nonempty ((Scheme.Modules.pullback (pullback.fst π (specialMap k R e))).obj F ≅
              (Scheme.Modules.pullback i.hom).obj E)) : False := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  let t := π.appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ϖ)
  have hcoord : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty (Coord F U (Fin r)) := by
    intro x
    obtain ⟨U, hxU, ⟨θ⟩⟩ := hF x
    exact ⟨U, hxU, coord_of_iso U θ⟩
  have htor : ∀ U : X.Opens, IsAffineOpen U →
      ∀ a : Γ(X, U), rs le_top t * a = 0 → a = 0 := by
    intro U hU a ha
    have hfl := π.flat_appLE (isAffineOpen_top _) hU le_top
    let := (π.appLE ⊤ U le_top).hom.toAlgebra
    have hfl' : Module.Flat Γ(Spec (CommRingCat.of R), ⊤) Γ(X, U) := hfl
    have hdom : IsDomain Γ(Spec (CommRingCat.of R), ⊤) :=
      (Scheme.ΓSpecIso (CommRingCat.of R)).commRingCatIsoToRingEquiv.toMulEquiv.isDomain R
    have hne : (Scheme.ΓSpecIso (CommRingCat.of R)).inv ϖ ≠ 0 := by
      intro h
      have := congrArg (Scheme.ΓSpecIso (CommRingCat.of R)).hom h
      rw [Iso.inv_hom_id_apply, map_zero] at this
      exact hϖ.ne_zero this
    have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := Γ(X, U)) (mem_nonZeroDivisors_of_ne_zero hne)
    apply hreg
    change _ = _ • (0 : Γ(X, U))
    rw [smul_zero]
    exact ha
  have := away_dvr R ϖ hϖ
  have hoi : IsOpenImmersion (genericMap R) := IsOpenImmersion.of_isLocalization ϖ
  have hbo : (Spec (CommRingCat.of R)).basicOpen ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ϖ) = (genericMap R).opensRange := by
    refine (basicOpen_eq_of_affine (R := CommRingCat.of R) ϖ).trans (TopologicalSpace.Opens.ext ?_)
    exact (PrimeSpectrum.localization_away_comap_range (FractionRing R) ϖ).symm
  have hD : Scheme.basicOpen _ t = (pullback.fst π (genericMap R)).opensRange := by
    rw [Scheme.Hom.opensRange_pullbackFst, ← hbo, Scheme.preimage_basicOpen]
    rfl
  obtain ⟨θ⟩ := hgen
  obtain ⟨s0, hs0⟩ := generic_section (pullback.fst π (genericMap R)) F r hr θ _ hD
  let ι := pullback.fst π (specialMap k R e)
  have hρ : ∀ x, (e.toRingHom.comp (IsLocalRing.residue R)) x = 0 → ϖ ∣ x := by
    intro x hx
    have h1 : IsLocalRing.residue R x = 0 := e.injective (hx.trans (map_zero e).symm)
    rw [IsLocalRing.residue_eq_zero_iff, hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at h1
    exact h1
  have hρϖ : (e.toRingHom.comp (IsLocalRing.residue R)) ϖ = 0 := by
    change e (IsLocalRing.residue R ϖ) = 0
    rw [(IsLocalRing.residue_eq_zero_iff ϖ).mpr hϖ.not_isUnit, map_zero]
  have hιt : ι.appTop t = 0 := by
    have h1 : ι ≫ π = pullback.snd π (specialMap k R e) ≫ specialMap k R e := pullback.condition
    have h2 : (ι ≫ π).appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ϖ) = 0 := by
      rw [h1]
      change (pullback.snd π (specialMap k R e)).appTop ((specialMap k R e).appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ϖ)) = 0
      have h3 := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (e.toRingHom.comp (IsLocalRing.residue R)))) ϖ
      change (Scheme.ΓSpecIso (CommRingCat.of k)).inv ((e.toRingHom.comp (IsLocalRing.residue R)) ϖ) = (specialMap k R e).appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ϖ) at h3
      rw [← h3, hρϖ, map_zero, map_zero]
    exact h2
  have hx : ι (i.inv y) ∉ Scheme.basicOpen _ t := by
    intro h
    have h1 : i.inv y ∈ ι ⁻¹ᵁ (Scheme.basicOpen _ t) := h
    rw [Scheme.preimage_basicOpen] at h1
    have h2 : ι.app ⊤ t = 0 := hιt
    rw [h2, Scheme.basicOpen_zero] at h1
    exact h1.elim
  obtain ⟨σ, U, hU, c, j, hnd⟩ := exists_not_dvd F t hcoord htor s0 hs0 _ hx
  apply hnd
  have hZ : Subsingleton Γ((Scheme.Modules.pullback ι).obj F, ⊤) := by
    obtain ⟨θ⟩ := hsp
    let θ' := θ ≪≫ ((Scheme.Modules.restrictFunctorIsoPullback i.hom).app E).symm
    have h1 : Subsingleton Γ(E.restrict i.hom, ⊤) := by
      change Subsingleton Γ(E, i.hom ''ᵁ ⊤)
      have : i.hom ''ᵁ ⊤ = ⊤ := by
        rw [Scheme.Hom.image_top_eq_opensRange]
        exact Scheme.Hom.opensRange_of_isIso _
      rw [this]; exact hE
    refine ⟨fun a b => ?_⟩
    have h2 : ∀ a : Γ((Scheme.Modules.pullback ι).obj F, ⊤), θ'.inv.app ⊤ (θ'.hom.app ⊤ a) = a := by
      intro a
      change (θ'.hom ≫ θ'.inv).app ⊤ a = a
      rw [Iso.hom_inv_id]; rfl
    rw [← h2 a, ← h2 b, h1.elim (θ'.hom.app ⊤ a) (θ'.hom.app ⊤ b)]
  exact dvd_of_pull (e.toRingHom.comp (IsLocalRing.residue R)) (e.surjective.comp IsLocalRing.residue_surjective) ϖ hρ π U hU _
    (detect ι F c j σ)

end Sol

namespace Sol
section conv
variable {X : Scheme.{0}} {M : X.Modules} {U : X.Opens} {J : Type}

lemma img_le (U : X.Opens) (W : U.toScheme.Opens) : U.ι ''ᵁ W ≤ U := by
  have := U.ι.image_le_opensRange W
  rwa [Scheme.Opens.opensRange_ι] at this

lemma appIso_hom_res (U : X.Opens) {V W : U.toScheme.Opens} (h : V ≤ W) (x : Γ(X, U.ι ''ᵁ W)) :
    (U.ι.appIso V).hom (rs (U.ι.image_mono h) x) = rs h ((U.ι.appIso W).hom x) := by
  have h1 : X.presheaf.map (homOfLE (U.ι.image_mono h)).op ≫ (U.ι.appIso V).hom = (U.ι.appIso W).hom ≫ U.toScheme.presheaf.map (homOfLE h).op := by
    rw [Scheme.Hom.appIso_hom', Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
  exact ConcreteCategory.congr_hom h1 x

def coordFun (c : Coord M U J) (j : J) (W : U.toScheme.Opens) : Γ(M, U.ι ''ᵁ W) →+ Γ(U.toScheme, W) where
  toFun s := (U.ι.appIso W).hom (c.e _ (img_le U W) s j)
  map_zero' := by rw [map_zero, Pi.zero_apply, map_zero]
  map_add' a b := by rw [map_add, Pi.add_apply, map_add]

def coordHom (c : Coord M U J) (j : J) : M.restrict U.ι ⟶ unitM U.toScheme := by
  refine ⟨PresheafOfModules.homMk (M₁ := (M.restrict U.ι).val) (M₂ := (unitM U.toScheme).val)
    { app := fun W => AddCommGrpCat.ofHom (coordFun c j W.unop)
      naturality := ?_ } ?_⟩
  · intro V W f
    refine ConcreteCategory.hom_ext _ _ fun (s : Γ(M, U.ι ''ᵁ V.unop)) => ?_
    change (U.ι.appIso W.unop).hom (c.e _ (img_le U W.unop) (ms M (U.ι.image_mono f.unop.le) s) j) =
      rs f.unop.le ((U.ι.appIso V.unop).hom (c.e _ (img_le U V.unop) s j))
    rw [c.res (U.ι.image_mono f.unop.le) (img_le U V.unop), appIso_hom_res]
  · intro W (r : Γ(U.toScheme, W.unop)) (s : Γ(M, U.ι ''ᵁ W.unop))
    change (U.ι.appIso W.unop).hom (c.e _ (img_le U W.unop) ((U.ι.appIso W.unop).inv r • s) j) =
      r * (U.ι.appIso W.unop).hom (c.e _ (img_le U W.unop) s j)
    rw [map_smul, Pi.smul_apply, smul_eq_mul, map_mul, Iso.inv_hom_id_apply]

lemma iso_of_coord {r : ℕ} (c : Coord M U J) (φ : Fin r ≃ J) :
    Nonempty ((Scheme.Modules.pullback U.ι).obj M ≅ trivialBundle U.toScheme r) := by
  let θ : M.restrict U.ι ⟶ trivialBundle U.toScheme r := ∑ j, coordHom c (φ j) ≫ trivIncl _ r j
  have hθ : ∀ j, θ ≫ trivProj _ r j = coordHom c (φ j) := by
    intro j
    simp only [θ, Preadditive.sum_comp, Category.assoc, trivIncl_proj]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; rw [if_neg hb, Limits.comp_zero]
    · simp
  have : IsIso θ := by
    rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
    intro W
    rw [ConcreteCategory.isIso_iff_bijective]
    have hb := trivCoord_bij (Iso.refl (trivialBundle U.toScheme r)) W
    rw [← Function.Bijective.of_comp_iff' hb]
    have h1 : ((fun (s : Γ(trivialBundle U.toScheme r, W)) (j : Fin r) => (((Iso.refl _).hom ≫ trivProj _ r j).app W s : Γ(unitM U.toScheme, W))) ∘ (θ.app W))
        = fun s j => (U.ι.appIso W).hom (c.e _ (img_le U W) s (φ j)) := by
      funext s j
      change (θ ≫ (𝟙 _ ≫ trivProj _ r j)).app W s = _
      rw [Category.id_comp, hθ]
      rfl
    rw [h1]
    let e1 := ((c.e _ (img_le U W)).toEquiv.trans (Equiv.arrowCongr φ.symm (U.ι.appIso W).commRingCatIsoToRingEquiv.toEquiv))
    exact e1.bijective
  exact ⟨((Scheme.Modules.restrictFunctorIsoPullback U.ι).app M).symm ≪≫ asIso θ⟩
end conv
end Sol

namespace Sol
section evs
variable (k : CommRingCat.{0}) [IsDomain k]

abbrev SS := MvPolynomial (Fin (2 + 1)) k
abbrev AA := coordinates k 2
abbrev QQ := FractionRing (SS k)
abbrev PP : Scheme.{0} := projectiveSpace k 2
abbrev DD (i : Fin (2 + 1)) : (PP k).Opens := chartOpen k i

local instance instGr (k : CommRingCat.{0}) (n : ℕ) : GradedAlgebra (coordinates k n) := MvPolynomial.gradedAlgebra

abbrev toQ : SS k →+* QQ k := algebraMap (SS k) (QQ k)
abbrev xx (i : Fin (2 + 1)) : QQ k := toQ k (MvPolynomial.X i)

lemma xx_ne (i : Fin (2 + 1)) : xx k i ≠ 0 := by
  rw [Ne, IsFractionRing.to_map_eq_zero_iff]
  exact MvPolynomial.X_ne_zero i

abbrev idl (q : PP k) : Ideal (SS k) := (ProjectiveSpectrum.asHomogeneousIdeal (𝒜 := AA k) q).toIdeal

instance (q : PP k) : (idl k q).IsPrime := ProjectiveSpectrum.isPrime (𝒜 := AA k) q

def locQ (q : PP k) : Localization.AtPrime (idl k q) →+* QQ k :=
  IsLocalization.lift (M := (idl k q).primeCompl) (g := toQ k) (fun y => by
    have : (y : SS k) ≠ 0 := fun h => y.2 (h ▸ (idl k q).zero_mem)
    exact (by rwa [Ne, IsFractionRing.to_map_eq_zero_iff] : toQ k y ≠ 0).isUnit)

lemma locQ_inj (q : PP k) : Function.Injective (locQ k q) := by
  unfold locQ
  rw [IsLocalization.lift_injective_iff]
  intro x y
  have h1 : (idl k q).primeCompl ≤ nonZeroDivisors (SS k) := Ideal.primeCompl_le_nonZeroDivisors _
  rw [(IsLocalization.injective (Localization.AtPrime (idl k q)) h1).eq_iff, (IsFractionRing.injective (SS k) (QQ k)).eq_iff]

/-- evaluation of a function at a point, in the big fraction field -/
def ev {V : (PP k).Opens} (q : PP k) (hq : q ∈ V) : Γ(PP k, V) →+* QQ k :=
  ((locQ k q).comp (algebraMap (HomogeneousLocalization.AtPrime (AA k) (idl k q)) (Localization.AtPrime (idl k q)))).comp
    (openToLocalization (AA k) V q hq).hom

lemma ev_res {V W : (PP k).Opens} (h : V ≤ W) (q : PP k) (hq : q ∈ V) (f : Γ(PP k, W)) :
    ev k q hq ((PP k).presheaf.map (homOfLE h).op f) = ev k q (h hq) f := rfl

lemma ev_ext {V : (PP k).Opens} (f g : Γ(PP k, V)) (h : ∀ q hq, ev k q hq f = ev k q hq g) : f = g := by
  apply Subtype.ext
  funext ⟨q, hq⟩
  exact HomogeneousLocalization.val_injective _ (locQ_inj k q (h q hq))

/-- a global fraction as a section -/
def fsec (V : (PP k).Opens) (d : ℕ) (a b : SS k) (ha : a ∈ AA k d) (hb : b ∈ AA k d) (h : ∀ q ∈ V, b ∉ idl k q) :
    Γ(PP k, V) :=
  ⟨fun q => HomogeneousLocalization.mk ⟨d, ⟨a, ha⟩, ⟨b, hb⟩, h q.1 q.2⟩,
    fun q => ⟨V, q.2, 𝟙 _, d, ⟨a, ha⟩, ⟨b, hb⟩, fun x => h x.1 x.2, fun _ => rfl⟩⟩

lemma locQ_mk (q : PP k) (c : HomogeneousLocalization.NumDenSameDeg (AA k) (idl k q).primeCompl) :
    locQ k q (HomogeneousLocalization.mk c).val = toQ k c.num / toQ k c.den := by
  rw [HomogeneousLocalization.val_mk, Localization.mk_eq_mk', locQ, IsLocalization.lift_mk'_spec, mul_div_cancel₀]
  rw [Ne, IsFractionRing.to_map_eq_zero_iff]
  exact fun h => c.den_mem (h ▸ (idl k q).zero_mem)

lemma ev_fsec (V : (PP k).Opens) (d : ℕ) (a b : SS k) (ha hb h) (q : PP k) (hq : q ∈ V) :
    ev k q hq (fsec k V d a b ha hb h) = toQ k a / toQ k b := locQ_mk k q _

lemma mem_DD (i : Fin (2 + 1)) (q : PP k) : q ∈ DD k i ↔ (MvPolynomial.X i : SS k) ∉ idl k q := Iff.rfl

lemma ev_away (g : SS k) (z : HomogeneousLocalization.Away (AA k) g) (q : PP k) (hq : q ∈ Proj.basicOpen (AA k) g)
    (c : HomogeneousLocalization.NumDenSameDeg (AA k) (.powers g)) (hc : z = HomogeneousLocalization.mk c) :
    ev k q hq (Proj.awayToSection (AA k) g z) = toQ k c.num / toQ k c.den := by
  subst hc
  have hden : (c.den : SS k) ∉ idl k q := by
    obtain ⟨n, hn⟩ := c.den_mem
    rw [← hn]
    exact fun h => hq ((ProjectiveSpectrum.isPrime (𝒜 := AA k) q).mem_of_pow_mem n h)
  exact locQ_mk k q ⟨c.deg, c.num, c.den, hden⟩

lemma ev_ratio (i j : Fin (2 + 1)) (q : PP k) (hq : q ∈ overlap k i j) :
    ev k q hq (coordinateRatio k i j) = xx k i / xx k j := by
  refine (ev_away k _ _ q hq _ rfl).trans ?_
  change toQ k (MvPolynomial.X i ^ 2) / toQ k ((MvPolynomial.X i * MvPolynomial.X j) ^ 1) = _
  rw [pow_one, map_pow, map_mul]
  have := xx_ne k i
  have := xx_ne k j
  field_simp

lemma sec_DD (i : Fin (2 + 1)) (f : Γ(PP k, DD k i)) : ∃ (n : ℕ) (p : SS k), p ∈ AA k n ∧
    ∀ q hq, ev k q hq f = toQ k p / xx k i ^ n := by
  have hX : (MvPolynomial.X i : SS k) ∈ AA k 1 := MvPolynomial.isHomogeneous_X k i
  obtain ⟨z, rfl⟩ : ∃ z, Proj.awayToSection (AA k) (MvPolynomial.X i) z = f :=
    ⟨(Proj.basicOpenIsoAway (AA k) (MvPolynomial.X i) hX one_pos).inv f, by
      rw [← Proj.basicOpenIsoAway_hom (AA k) (MvPolynomial.X i) hX one_pos, Iso.inv_hom_id_apply]⟩
  obtain ⟨n, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (AA k) hX z
  refine ⟨n, a, by simpa using ha, fun q hq => ?_⟩
  refine (ev_away k _ _ q hq _ rfl).trans ?_
  change toQ k a / toQ k (MvPolynomial.X i ^ n) = _
  rw [map_pow]

/-- the generic point -/
def etaP : PP k := show ProjectiveSpectrum (AA k) from
  ⟨⊥, (by change (⊥ : HomogeneousIdeal (AA k)).toIdeal.IsPrime; rw [HomogeneousIdeal.toIdeal_bot]; exact Ideal.isPrime_bot), by
    intro h
    have h1 : (MvPolynomial.X 0 : SS k) ∈ HomogeneousIdeal.irrelevant (AA k) := by
      rw [HomogeneousIdeal.mem_irrelevant_iff]
      exact DirectSum.decompose_of_mem_ne (AA k) (MvPolynomial.isHomogeneous_X k 0) one_ne_zero
    have h2 := h h1
    exact MvPolynomial.X_ne_zero (R := k) (0 : Fin (2 + 1)) h2⟩

lemma eta_mem (i : Fin (2 + 1)) : etaP k ∈ DD k i := fun h => MvPolynomial.X_ne_zero (R := k) i h

lemma cover (q : PP k) : ∃ i, q ∈ DD k i := by
  by_contra hcon
  push Not at hcon
  have h : ∀ i, (MvPolynomial.X i : SS k) ∈ idl k q := fun i => by
    by_contra h; exact hcon i h
  apply ProjectiveSpectrum.not_irrelevant_le (𝒜 := AA k) q
  intro f hf
  rw [HomogeneousIdeal.mem_irrelevant_iff] at hf
  have h1 : MvPolynomial.coeff 0 f = 0 := by
    have h2 : GradedRing.proj (AA k) 0 f = MvPolynomial.homogeneousComponent 0 f := MvPolynomial.decomposition.decompose'_apply _ _
    have := congrArg (MvPolynomial.coeff 0) (h2.symm.trans hf)
    rwa [MvPolynomial.coeff_homogeneousComponent, if_pos (by simp), MvPolynomial.coeff_zero] at this
  have h3 : f ∈ Ideal.span (Set.range (MvPolynomial.X : Fin (2 + 1) → SS k)) := by
    rw [← Set.image_univ, MvPolynomial.mem_ideal_span_X_image]
    intro m hm
    have : m ≠ 0 := by rintro rfl; exact (MvPolynomial.mem_support_iff.mp hm) h1
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp this
    exact ⟨i, trivial, hi⟩
  exact (Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact h i)) h3
end evs
end Sol

namespace Sol
section bundle
variable (k : CommRingCat.{0}) [IsDomain k]

/-- index set of the summands: none is O(-13), some (a, l) is the l-th O(2) of the a-th block -/
abbrev II := Option (Fin 13 × Fin (2 + 1))
def wt : II → ℤ
  | none => -13
  | some _ => 2

/-- ambient families of functions -/
abbrev Amb (U : (PP k).Opens) := (i : Fin (2 + 1)) → II → Γ(PP k, U ⊓ DD k i)

/-- the sections of the bundle -/
def EE (U : (PP k).Opens) : AddSubgroup (Amb k U) where
  carrier := {s | (∀ i j l q (hi : q ∈ U ⊓ DD k i) (hj : q ∈ U ⊓ DD k j),
      xx k j ^ wt l * ev k q hj (s j l) = xx k i ^ wt l * ev k q hi (s i l)) ∧
    ∀ i a q (hi : q ∈ U ⊓ DD k i), ∑ l : Fin (2 + 1), xx k l ^ 3 * ev k q hi (s i (some (a, l))) = 0}
  zero_mem' := by
    refine ⟨fun i j l q hi hj => ?_, fun i a q hi => ?_⟩
    · simp only [Pi.zero_apply, map_zero, mul_zero]
    · simp only [Pi.zero_apply, map_zero, mul_zero, Finset.sum_const_zero]
  add_mem' := by
    rintro s t ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨fun i j l q hi hj => ?_, fun i a q hi => ?_⟩
    · simp only [Pi.add_apply, map_add, mul_add]
      rw [h1 i j l q hi hj, h3 i j l q hi hj]
    · simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
      rw [h2 i a q hi, h4 i a q hi, add_zero]
  neg_mem' := by
    rintro s ⟨h1, h2⟩
    refine ⟨fun i j l q hi hj => ?_, fun i a q hi => ?_⟩
    · simp only [Pi.neg_apply, map_neg, mul_neg]
      rw [h1 i j l q hi hj]
    · simp only [Pi.neg_apply, map_neg, mul_neg, Finset.sum_neg_distrib]
      rw [h2 i a q hi, neg_zero]

instance EE_smul (U : (PP k).Opens) : SMul Γ(PP k, U) (EE k U) where
  smul r s := ⟨fun i l => rs inf_le_left r * s.1 i l, by
    obtain ⟨h1, h2⟩ := s.2
    refine ⟨fun i j l q hi hj => ?_, fun i a q hi => ?_⟩
    · have e1 : ev k q hj (rs inf_le_left r) = ev k q hi.1 r := rfl
      have e2 : ev k q hi (rs inf_le_left r) = ev k q hi.1 r := rfl
      rw [map_mul, map_mul, e1, e2, mul_left_comm, h1 i j l q hi hj, mul_left_comm]
    · simp only [map_mul, mul_left_comm _ (ev k q hi (rs inf_le_left r))]
      rw [← Finset.mul_sum, h2 i a q hi, mul_zero]⟩

lemma EE_smul_val {U : (PP k).Opens} (r : Γ(PP k, U)) (s : EE k U) (i l) :
    (r • s).1 i l = rs inf_le_left r * s.1 i l := rfl

lemma EE_ext {U : (PP k).Opens} (s t : EE k U) (h : ∀ i l q hq, ev k q hq (s.1 i l) = ev k q hq (t.1 i l)) : s = t := by
  apply Subtype.ext
  funext i l
  exact ev_ext k _ _ (h i l)

instance EE_module (U : (PP k).Opens) : Module Γ(PP k, U) (EE k U) where
  one_smul s := Subtype.ext <| by funext i l; rw [EE_smul_val, map_one, one_mul]
  mul_smul r r' s := Subtype.ext <| by funext i l; simp only [EE_smul_val, map_mul, mul_assoc]
  smul_zero r := Subtype.ext <| by funext i l; rw [EE_smul_val]; exact mul_zero _
  smul_add r s t := Subtype.ext <| by
    funext i l
    rw [EE_smul_val]
    change _ * (s.1 i l + t.1 i l) = rs inf_le_left r * s.1 i l + rs inf_le_left r * t.1 i l
    rw [mul_add]
  add_smul r r' s := Subtype.ext <| by
    funext i l
    rw [EE_smul_val, map_add, add_mul]; rfl
  zero_smul s := Subtype.ext <| by funext i l; rw [EE_smul_val, map_zero, zero_mul]; rfl

def EE_res {U V : (PP k).Opens} (h : V ≤ U) : EE k U →+ EE k V where
  toFun s := ⟨fun i l => rs (inf_le_inf_right _ h) (s.1 i l),
    fun i j l q hi hj => s.2.1 i j l q (inf_le_inf_right _ h hi) (inf_le_inf_right _ h hj),
    fun i a q hi => s.2.2 i a q (inf_le_inf_right _ h hi)⟩
  map_zero' := Subtype.ext <| by funext i l; exact map_zero _
  map_add' s t := Subtype.ext <| by funext i l; exact map_add _ _ _

def EPre : (TopologicalSpace.Opens (PP k))ᵒᵖ ⥤ Ab.{0} where
  obj U := AddCommGrpCat.of (EE k U.unop)
  map f := AddCommGrpCat.ofHom (EE_res k f.unop.le)
  map_id U := by
    refine ConcreteCategory.hom_ext _ _ fun (s : EE k U.unop) => ?_
    exact EE_ext k _ _ fun i l q hq => rfl
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun (s : EE k _) => ?_
    exact EE_ext k _ _ fun i l q hq => rfl

instance (U : (TopologicalSpace.Opens (PP k))ᵒᵖ) : Module ((PP k).ringCatSheaf.obj.obj U) ((EPre k).obj U) :=
  EE_module k U.unop

lemma EE_res_smul {U V : (PP k).Opens} (h : V ≤ U) (r : Γ(PP k, U)) (s : EE k U) :
    EE_res k h (r • s) = rs h r • EE_res k h s := by
  refine EE_ext k _ _ fun i l q hq => ?_
  have h1 : (EE_res k h (r • s)).1 i l = rs (inf_le_inf_right _ h) (rs inf_le_left r * s.1 i l) := rfl
  have h2 : (rs h r • EE_res k h s).1 i l = rs inf_le_left (rs h r) * rs (inf_le_inf_right _ h) (s.1 i l) := rfl
  rw [h1, h2, map_mul, map_mul, map_mul]
  rfl

def EPreMod : PresheafOfModules (PP k).ringCatSheaf.obj :=
  PresheafOfModules.ofPresheaf (EPre k) (fun _ _ f r s => EE_res_smul k f.unop.le r s)

lemma EPre_isSheaf : TopCat.Presheaf.IsSheaf (X := (PP k).toTopCat) (EPre k) := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hsf
  have hcomp : ∀ a b i l q (ha : q ∈ U a ⊓ DD k i) (hb : q ∈ U b ⊓ DD k i),
      ev k q ha ((sf a : EE k (U a)).1 i l) = ev k q hb ((sf b : EE k (U b)).1 i l) := by
    intro a b i l q ha hb
    have h1 : EE_res k (inf_le_left : U a ⊓ U b ≤ U a) (sf a) = EE_res k inf_le_right (sf b) := hsf a b
    have h2 := congrArg (fun s : EE k (U a ⊓ U b) => ev k q (⟨⟨ha.1, hb.1⟩, ha.2⟩ : q ∈ (U a ⊓ U b) ⊓ DD k i) (s.1 i l)) h1
    exact h2
  have hgl : ∀ i l, ∃ g : Γ(PP k, iSup U ⊓ DD k i), ∀ a, rs (inf_le_inf_right _ (le_iSup U a)) g = (sf a : EE k (U a)).1 i l := by
    intro i l
    obtain ⟨g, hg, -⟩ := (PP k).sheaf.existsUnique_gluing' (fun a => U a ⊓ DD k i) (iSup U ⊓ DD k i)
      (fun a => homOfLE (inf_le_inf_right _ (le_iSup U a))) (by rw [iSup_inf_eq])
      (fun a => (sf a : EE k (U a)).1 i l) (by
        intro a b
        refine ev_ext k _ _ fun q hq => ?_
        exact hcomp a b i l q hq.1 hq.2)
    exact ⟨g, hg⟩
  choose g hg using hgl
  have hev : ∀ a i l q (hq : q ∈ U a ⊓ DD k i), ev k q (inf_le_inf_right _ (le_iSup U a) hq) (g i l) = ev k q hq ((sf a : EE k (U a)).1 i l) := by
    intro a i l q hq
    rw [← hg i l a]; rfl
  have hmem : ∀ q ∈ iSup U, ∃ a, q ∈ U a := fun q hq => TopologicalSpace.Opens.mem_iSup.mp hq
  let G : EE k (iSup U) := ⟨g, by
    refine ⟨fun i j l q hi hj => ?_, fun i a q hi => ?_⟩
    · obtain ⟨a, ha⟩ := hmem q hi.1
      rw [hev a i l q ⟨ha, hi.2⟩, hev a j l q ⟨ha, hj.2⟩]
      exact (sf a : EE k (U a)).2.1 i j l q _ _
    · obtain ⟨b, hb⟩ := hmem q hi.1
      rw [Finset.sum_congr rfl fun l _ => by rw [hev b i (some (a, l)) q ⟨hb, hi.2⟩]]
      exact (sf b : EE k (U b)).2.2 i a q _⟩
  refine ⟨G, ?_, ?_⟩
  · intro a
    exact EE_ext k _ _ fun i l q hq => hev a i l q hq
  · intro (G' : EE k (iSup U)) hG'
    refine EE_ext k _ _ fun i l q hq => ?_
    obtain ⟨a, ha⟩ := hmem q hq.1
    have h1 : EE_res k (le_iSup U a) G' = (sf a : EE k (U a)) := hG' a
    have h2 := congrArg (fun s : EE k (U a) => ev k q (⟨ha, hq.2⟩ : q ∈ U a ⊓ DD k i) (s.1 i l)) h1
    exact h2.trans (hev a i l q ⟨ha, hq.2⟩).symm

/-- the counterexample -/
def EMod : (PP k).Modules := ⟨EPreMod k, EPre_isSheaf k⟩

end bundle
end Sol

namespace Sol
section charts
variable (k : CommRingCat.{0}) [IsDomain k]

local instance instGr3 (k : CommRingCat.{0}) (n : ℕ) : GradedAlgebra (coordinates k n) := instGr k n

abbrev JJ := Option (Fin 13 × Fin 2)

def emb (i : Fin (2 + 1)) : JJ → II
  | none => none
  | some (a, m) => some (a, i.succAbove m)

lemma pow_nmem {i : Fin (2 + 1)} {q : PP k} (hq : q ∈ DD k i) (n : ℕ) : (MvPolynomial.X i ^ n : SS k) ∉ idl k q :=
  fun h => hq ((ProjectiveSpectrum.isPrime (𝒜 := AA k) q).mem_of_pow_mem n h)

lemma pow_mem_AA (i : Fin (2 + 1)) (n : ℕ) : (MvPolynomial.X i ^ n : SS k) ∈ AA k n := MvPolynomial.isHomogeneous_X_pow i n

/-- (x_i / x_j) ^ n -/
def rat (V : (PP k).Opens) (i j : Fin (2 + 1)) (n : ℕ) (hV : V ≤ DD k j) : Γ(PP k, V) :=
  fsec k V n (MvPolynomial.X i ^ n) (MvPolynomial.X j ^ n) (pow_mem_AA k i n) (pow_mem_AA k j n)
    (fun _ hq => pow_nmem k (hV hq) n)

lemma ev_rat (V : (PP k).Opens) (i j : Fin (2 + 1)) (n : ℕ) (hV : V ≤ DD k j) (q : PP k) (hq : q ∈ V) :
    ev k q hq (rat k V i j n hV) = xx k i ^ n / xx k j ^ n := by
  rw [rat, ev_fsec, map_pow, map_pow]

/-- the transition function (x_i / x_j) ^ wt l -/
def trans (V : (PP k).Opens) (i j : Fin (2 + 1)) (hi : V ≤ DD k i) (hj : V ≤ DD k j) : II → Γ(PP k, V)
  | none => rat k V j i 13 hi
  | some _ => rat k V i j 2 hj

lemma ev_trans (V : (PP k).Opens) (i j : Fin (2 + 1)) (hi : V ≤ DD k i) (hj : V ≤ DD k j) (l : II) (q : PP k) (hq : q ∈ V) :
    xx k j ^ wt l * ev k q hq (trans k V i j hi hj l) = xx k i ^ wt l := by
  have h1 := xx_ne k i
  have h2 := xx_ne k j
  rcases l with _ | l
  · change xx k j ^ (-13 : ℤ) * ev k q hq (rat k V j i 13 hi) = xx k i ^ (-13 : ℤ)
    rw [ev_rat, zpow_neg, zpow_neg]
    rw [show (13 : ℤ) = ((13 : ℕ) : ℤ) from rfl, zpow_natCast, zpow_natCast]
    field_simp
  · change xx k j ^ (2 : ℤ) * ev k q hq (rat k V i j 2 hj) = xx k i ^ (2 : ℤ)
    rw [ev_rat, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, zpow_natCast]
    field_simp

/-- the local coordinates -/
def chartFun (i : Fin (2 + 1)) (W : (PP k).Opens) (hW : W ≤ DD k i) : EE k W →ₗ[Γ(PP k, W)] (JJ → Γ(PP k, W)) where
  toFun s m := rs (le_inf le_rfl hW) (s.1 i (emb i m))
  map_add' s t := by funext m; exact map_add _ _ _
  map_smul' r s := by
    funext m
    have h1 : rs (le_inf le_rfl hW) ((r • s).1 i (emb i m)) = r * rs (le_inf le_rfl hW) (s.1 i (emb i m)) := by
      rw [EE_smul_val, map_mul, rs_rs, rs_self]
    exact h1

lemma chartFun_ev (i : Fin (2 + 1)) (W : (PP k).Opens) (hW : W ≤ DD k i) (s : EE k W) (m : JJ) (q : PP k) (hq : q ∈ W) :
    ev k q hq (chartFun k i W hW s m) = ev k q (⟨hq, hW hq⟩ : q ∈ W ⊓ DD k i) (s.1 i (emb i m)) := rfl

lemma chartFun_bij (i : Fin (2 + 1)) (W : (PP k).Opens) (hW : W ≤ DD k i) : Function.Bijective (chartFun k i W hW) := by
  have hxi := xx_ne k i
  constructor
  · rw [injective_iff_map_eq_zero]
    intro s hs
    have h0 : ∀ m q (hq : q ∈ W), ev k q (⟨hq, hW hq⟩ : q ∈ W ⊓ DD k i) (s.1 i (emb i m)) = 0 := by
      intro m q hq
      rw [← chartFun_ev k i W hW s m q hq, hs, Pi.zero_apply, map_zero]
    have h1 : ∀ l q (hq : q ∈ W), ev k q (⟨hq, hW hq⟩ : q ∈ W ⊓ DD k i) (s.1 i l) = 0 := by
      intro l q hq
      rcases l with _ | ⟨a, l⟩
      · exact h0 none q hq
      · by_cases hl : l = i
        · subst hl
          have h2 := s.2.2 l a q ⟨hq, hW hq⟩
          rw [Fin.sum_univ_succAbove _ l, Finset.sum_eq_zero, add_zero] at h2
          · exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero _ hxi)
          · intro m _
            rw [show some (a, l.succAbove m) = emb l (some (a, m)) from rfl, h0 _ q hq, mul_zero]
        · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hl
          exact h0 (some (a, m)) q hq
    refine EE_ext k _ _ fun j l q hq => ?_
    have h2 := s.2.1 i j l q ⟨hq.1, hW hq.1⟩ hq
    rw [h1 l q hq.1, mul_zero] at h2
    refine ((mul_eq_zero.mp h2).resolve_left (zpow_ne_zero _ (xx_ne k j))).trans ?_
    exact (map_zero (ev k q hq)).symm
  · intro f
    let F : II → Γ(PP k, W) := fun l => match l with
      | none => f none
      | some (a, l) => Fin.insertNth (α := fun _ => Γ(PP k, W)) i (-∑ m, rat k W (i.succAbove m) i 3 hW * f (some (a, m))) (fun m => f (some (a, m))) l
    have hFs : ∀ a m, F (some (a, i.succAbove m)) = f (some (a, m)) := fun a m => Fin.insertNth_apply_succAbove (α := fun _ => Γ(PP k, W)) i _ _ m
    have hFi : ∀ a, F (some (a, i)) = -∑ m, rat k W (i.succAbove m) i 3 hW * f (some (a, m)) := fun a => Fin.insertNth_apply_same (α := fun _ => Γ(PP k, W)) i _ _
    have hrel : ∀ a q (hq : q ∈ W), ∑ l, xx k l ^ 3 * ev k q hq (F (some (a, l))) = 0 := by
      intro a q hq
      rw [Fin.sum_univ_succAbove _ i, hFi, map_neg, map_sum, mul_neg, Finset.mul_sum]
      simp only [hFs, map_mul, ev_rat]
      rw [neg_add_eq_zero]
      refine Finset.sum_congr rfl fun m _ => ?_
      field_simp
    let s : EE k W := ⟨fun j l => trans k (W ⊓ DD k j) i j (inf_le_left.trans hW) inf_le_right l * rs inf_le_left (F l), by
      refine ⟨fun a b l q ha hb => ?_, fun b a q hb => ?_⟩
      · rw [map_mul, map_mul, ← mul_assoc, ← mul_assoc, ev_trans, ev_trans]; rfl
      · have h3 : ∀ l : Fin (2 + 1), xx k l ^ 3 * ev k q hb (trans k (W ⊓ DD k b) i b (inf_le_left.trans hW) inf_le_right (some (a, l)) * rs inf_le_left (F (some (a, l))))
            = (xx k i ^ 2 / xx k b ^ 2) * (xx k l ^ 3 * ev k q hb.1 (F (some (a, l)))) := by
          intro l
          have h4 : ev k q hb (trans k (W ⊓ DD k b) i b (inf_le_left.trans hW) inf_le_right (some (a, l))) = xx k i ^ 2 / xx k b ^ 2 := ev_rat k (W ⊓ DD k b) i b 2 inf_le_right q hb
          have h5 : ev k q hb (rs inf_le_left (F (some (a, l)))) = ev k q hb.1 (F (some (a, l))) := rfl
          rw [map_mul, h4, h5]; ring
        rw [Finset.sum_congr rfl fun l _ => h3 l, ← Finset.mul_sum, hrel, mul_zero]⟩
    refine Exists.intro s ?_
    funext m
    refine ev_ext k _ _ fun q hq => ?_
    rw [chartFun_ev]
    have h6 := ev_trans k (W ⊓ DD k i) i i (inf_le_left.trans hW) inf_le_right (emb i m) q ⟨hq, hW hq⟩
    have h7 := mul_right_eq_self₀.mp h6
    have h8 := h7.resolve_right (zpow_ne_zero _ hxi)
    change ev k q _ (trans k (W ⊓ DD k i) i i _ _ (emb i m) * rs inf_le_left (F (emb i m))) = _
    rw [map_mul, h8, one_mul]
    change ev k q hq (F (emb i m)) = _
    rcases m with _ | ⟨a, m⟩
    · rfl
    · exact congrArg _ (hFs a m)

def chartCoord (i : Fin (2 + 1)) : Coord (EMod k) (DD k i) JJ where
  e W hW := LinearEquiv.ofBijective (R := Γ(PP k, W)) (M := Γ(EMod k, W)) (chartFun k i W hW) (chartFun_bij k i W hW)
  res h hW s m := rfl

theorem EMod_vb : IsVectorBundle (EMod k) 27 := by
  intro q
  obtain ⟨i, hi⟩ := cover k q
  refine ⟨DD k i, hi, iso_of_coord (chartCoord k i) (Fintype.equivFinOfCardEq ?_).symm⟩
  simp [JJ]
end charts
end Sol

namespace Sol
open MvPolynomial
section rank
variable (k : Type) [Field k]

lemma finrank_hom (d : ℕ) : Module.finrank k (homogeneousSubmodule (Fin 3) k d) = (d + 2).choose 2 := by
  rw [homogeneousSubmodule_eq_finsupp_supported]
  have e := AddMonoidAlgebra.supportedEquivFinsupp (R := k) (S := k) {m : Fin 3 →₀ ℕ | m.degree = d}
  rw [e.finrank_eq]
  have h : {m : Fin 3 →₀ ℕ | m.degree = d} = ↑(Finset.finsuppAntidiag (Finset.univ : Finset (Fin 3)) d) := by
    ext m
    simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
  rw [h]
  rw [Module.finrank_finsupp_self, Fintype.card_eq_nat_card, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_finsuppAntidiag_nat_eq_choose]
  simp only [Finset.card_univ, Fintype.card_fin]
  rw [show 3 + d - 1 = d + 2 by omega]
  exact (Nat.choose_symm_add (a := d) (b := 2))

instance fin_hom (d : ℕ) : Module.Finite k (homogeneousSubmodule (Fin 3) k d) := by
  apply Module.finite_of_finrank_pos
  rw [finrank_hom]
  exact Nat.choose_pos (by omega)

/-- the map (p0,p1,p2) -> sum x_l^3 p_l -/
def cub (d : ℕ) : (Fin 3 → homogeneousSubmodule (Fin 3) k d) →ₗ[k] homogeneousSubmodule (Fin 3) k (d + 3) :=
  LinearMap.codRestrict _ (∑ l : Fin 3, (LinearMap.mulLeft k (X l ^ 3)) ∘ₗ (Submodule.subtype _) ∘ₗ LinearMap.proj l) (by
    intro p
    rw [LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun l _ => ?_
    change (X l ^ 3 * (p l : MvPolynomial (Fin 3) k)).IsHomogeneous (d + 3)
    rw [add_comm]
    exact (isHomogeneous_X_pow l 3).mul (p l).2)

lemma cub_apply (d : ℕ) (p) : (cub k d p : MvPolynomial (Fin 3) k) = ∑ l : Fin 3, X l ^ 3 * (p l : MvPolynomial (Fin 3) k) := by
  change (∑ l : Fin 3, (LinearMap.mulLeft k (X l ^ 3)) ∘ₗ (Submodule.subtype _) ∘ₗ LinearMap.proj l) p = _
  rw [LinearMap.sum_apply]; rfl

lemma cub_surj (d : ℕ) (hd : 4 ≤ d) : Function.Surjective (cub k d) := by
  rw [← LinearMap.range_eq_top, eq_top_iff]
  rintro ⟨f, hf⟩ -
  have hf' : f.IsHomogeneous (d + 3) := hf
  have key : ∀ m ∈ f.support, ∃ p, (cub k d p : MvPolynomial (Fin 3) k) = monomial m (coeff m f) := by
    intro m hm
    have hdeg : m.degree = d + 3 := by
      have := hf' (mem_support_iff.mp hm)
      rwa [Finsupp.degree_eq_weight_one]
    have hsum : m 0 + m 1 + m 2 = d + 3 := by
      rw [← hdeg, Finsupp.degree_eq_sum, Fin.sum_univ_three]
    obtain ⟨l, hl⟩ : ∃ l, 3 ≤ m l := by
      by_contra hcon
      push Not at hcon
      have := hcon 0; have := hcon 1; have := hcon 2
      omega
    have hle : Finsupp.single l 3 ≤ m := by
      rw [Finsupp.single_le_iff]; exact hl
    have hmem : (monomial (m - Finsupp.single l 3) (coeff m f)) ∈ homogeneousSubmodule (Fin 3) k d := by
      apply isHomogeneous_monomial
      have h1 : (m - Finsupp.single l 3).degree + (Finsupp.single l 3).degree = m.degree := by
        rw [← map_add, tsub_add_cancel_of_le hle]
      rw [Finsupp.degree_single] at h1
      omega
    refine ⟨Pi.single l ⟨_, hmem⟩, ?_⟩
    rw [cub_apply, Finset.sum_eq_single l]
    · rw [Pi.single_eq_same, X_pow_eq_monomial, monomial_mul, one_mul, add_tsub_cancel_of_le hle]
    · intro b _ hb
      rw [Pi.single_eq_of_ne hb]; simp
    · simp
  choose! p hp using key
  refine ⟨∑ m ∈ f.support, p m, ?_⟩
  apply Subtype.ext
  rw [map_sum, Submodule.coe_sum]
  rw [Finset.sum_congr rfl fun m hm => hp m hm]
  exact f.support_sum_monomial_coeff

lemma finrank_ker (d : ℕ) (hd : 4 ≤ d) :
    Module.finrank k (LinearMap.ker (cub k d)) + (d + 5).choose 2 = 3 * (d + 2).choose 2 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (cub k d)
  rw [LinearMap.range_eq_top.mpr (cub_surj k d hd), finrank_top, finrank_hom, Module.finrank_pi_fintype] at h1
  simp only [finrank_hom, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
  rw [show d + 3 + 2 = d + 5 by ring] at h1
  omega

/-- tuples giving the twisted sections -/
abbrev Tup (e : ℕ) := homogeneousSubmodule (Fin 3) k e × (Fin 13 → LinearMap.ker (cub k (e + 15)))

lemma rank_tup (e : ℕ) : Module.rank k (Tup k e) = ((27 * Nat.choose (2 + (e + 13)) 2 : ℕ) : Cardinal) := by
  have hfree : Module.Free k (LinearMap.ker (cub k (e + 15))) := @Module.Free.of_divisionRing k _ _ (Submodule.addCommGroup (LinearMap.ker (cub k (e + 15)))) _
  rw [← Module.finrank_eq_rank, Module.finrank_prod, Module.finrank_pi_fintype, finrank_hom]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  congr 1
  have h := finrank_ker k (e + 15) (by omega)
  have c1 := Nat.choose_two_right (e + 2)
  have c : ∀ n : ℕ, 2 * (n + 1).choose 2 = (n + 1) * n := by
    intro n
    rw [Nat.choose_two_right]
    have : 2 ∣ (n + 1) * (n + 1 - 1) := by
      rw [Nat.add_sub_cancel, mul_comm]; exact (Nat.even_mul_succ_self n).two_dvd
    rw [Nat.mul_div_cancel' this, Nat.add_sub_cancel]
  have h1 := c (e + 1)
  have h2 := c (e + 19)
  have h3 := c (e + 16)
  have h4 := c (e + 14)
  rw [show e + 1 + 1 = e + 2 by ring] at h1
  rw [show e + 19 + 1 = e + 15 + 5 by ring] at h2
  rw [show e + 16 + 1 = e + 15 + 2 by ring] at h3
  rw [show e + 14 + 1 = 2 + (e + 13) by ring] at h4
  nlinarith

/-- no global sections: quadrics -/
lemma cub_inj (d : ℕ) (hd : d ≤ 2) (p : Fin 3 → homogeneousSubmodule (Fin 3) k d) (hp : cub k d p = 0) : p = 0 := by
  funext l
  apply Subtype.ext
  ext m
  change coeff m (p l : MvPolynomial (Fin 3) k) = coeff m 0
  rw [coeff_zero]
  by_contra hne
  have hdeg : m.degree = d := by
    have := (p l).2 hne
    rwa [Finsupp.degree_eq_weight_one]
  have hsum : m 0 + m 1 + m 2 = d := by
    rw [← hdeg, Finsupp.degree_eq_sum, Fin.sum_univ_three]
  have h1 := congrArg (coeff (Finsupp.single l 3 + m)) (congrArg Subtype.val hp)
  rw [cub_apply, coeff_sum, Finset.sum_eq_single l] at h1
  · rw [X_pow_eq_monomial, coeff_monomial_mul, one_mul] at h1
    exact hne h1
  · intro b _ hb
    rw [X_pow_eq_monomial, coeff_monomial_mul', if_neg]
    rw [Finsupp.single_le_iff]
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hb, zero_add]
    fin_cases b <;> simp <;> omega
  · simp
end rank
end Sol

namespace Sol
section extract
variable (k : CommRingCat.{0}) [IsDomain k]
open MvPolynomial
local instance instGr4 (k : CommRingCat.{0}) (n : ℕ) : GradedAlgebra (coordinates k n) := instGr k n

/-- an element of the fraction field which is regular of degree D on all charts is a polynomial -/
lemma poly_of (D : ℤ) (w : QQ k) (h : ∀ i : Fin (2 + 1), ∃ (n : ℕ) (p : SS k), p ∈ AA k n ∧
    w = xx k i ^ D * (toQ k p / xx k i ^ n)) :
    ∃ P : SS k, toQ k P = w ∧ ∀ m, coeff m P ≠ 0 → (m.degree : ℤ) = D := by
  have key : ∀ i : Fin (2 + 1), ∃ N0 : ℕ, ∀ N ≥ N0, ∃ a : SS k, toQ k a = xx k i ^ N * w ∧ ∀ m, coeff m a ≠ 0 → (m.degree : ℤ) = D + N := by
    intro i
    obtain ⟨n, p, hp, hw⟩ := h i
    refine ⟨n + D.natAbs, fun N hN => ?_⟩
    obtain ⟨c, hc⟩ : ∃ c : ℕ, (c : ℤ) = D + N - n := ⟨(D + N - n).toNat, by omega⟩
    refine ⟨X i ^ c * p, ?_, ?_⟩
    · have hx := xx_ne k i
      rw [map_mul, map_pow, hw]
      have h1 : xx k i ^ c = xx k i ^ (D + N - n) := by rw [← hc, zpow_natCast]
      change xx k i ^ c * _ = _
      rw [h1, zpow_sub₀ hx, zpow_add₀ hx, zpow_natCast, zpow_natCast]
      field_simp
    · intro m hm
      have h2 : (X i ^ c * p : SS k).IsHomogeneous (c + n) := (isHomogeneous_X_pow i c).mul hp
      have h3 : m.degree = c + n := by
        rw [Finsupp.degree_eq_weight_one]; exact h2 hm
      rw [h3]; push_cast; omega
  obtain ⟨N0, h0⟩ := key 0
  obtain ⟨N1, h1⟩ := key 1
  let N := max N0 N1
  obtain ⟨a, ha, had⟩ := h0 N (le_max_left _ _)
  obtain ⟨b, hb, -⟩ := h1 N (le_max_right _ _)
  have hab : (X 1 ^ N * a : SS k) = X 0 ^ N * b := by
    apply IsFractionRing.injective (SS k) (QQ k)
    rw [map_mul, map_mul, map_pow, map_pow]
    change xx k 1 ^ N * toQ k a = xx k 0 ^ N * toQ k b
    rw [ha, hb]; ring
  have hprime : Prime (X 0 : SS k) := X_prime
  have hnd : ¬ (X 0 : SS k) ∣ X 1 ^ N := by
    intro hd
    have := hprime.dvd_of_dvd_pow hd
    exact absurd (X_dvd_X.mp this) (by decide)
  obtain ⟨P, rfl⟩ : (X 0 ^ N : SS k) ∣ a := hprime.pow_dvd_of_dvd_mul_left N hnd ⟨b, hab⟩
  refine ⟨P, ?_, ?_⟩
  · rw [map_mul, map_pow] at ha
    exact mul_left_cancel₀ (pow_ne_zero N (xx_ne k 0)) ha
  · intro m hm
    have h4 := had (Finsupp.single 0 N + m) (by
      rw [X_pow_eq_monomial, coeff_monomial_mul, one_mul]; exact hm)
    rw [map_add, Finsupp.degree_single] at h4
    push_cast at h4; omega

/-- compatible families come from tuples of polynomials -/
lemma extract (m : ℕ) (s : (i : Fin (2 + 1)) → EE k (DD k i))
    (hs : ∀ i j a l q (hi : q ∈ DD k i ⊓ DD k a) (hj : q ∈ DD k j ⊓ DD k a),
      xx k j ^ m * ev k q hj ((s j).1 a l) = xx k i ^ m * ev k q hi ((s i).1 a l)) :
    ∃ P : II → SS k, (∀ l d, coeff d (P l) ≠ 0 → (d.degree : ℤ) = m + wt l) ∧
      (∀ a, ∑ l : Fin (2 + 1), X l ^ 3 * P (some (a, l)) = 0) ∧
      ∀ i a l q (hq : q ∈ DD k i ⊓ DD k a), xx k i ^ m * (xx k a ^ wt l * ev k q hq ((s i).1 a l)) = toQ k (P l) := by
  have hη := eta_mem k
  let w : II → QQ k := fun l => xx k 0 ^ m * (xx k 0 ^ wt l * ev k (V := DD k 0 ⊓ DD k 0) (etaP k) ⟨hη 0, hη 0⟩ ((s 0).1 0 l))
  -- transition inside one section
  have htr : ∀ i a b l q (ha : q ∈ DD k i ⊓ DD k a) (hb : q ∈ DD k i ⊓ DD k b),
      xx k b ^ wt l * ev k q hb ((s i).1 b l) = xx k a ^ wt l * ev k q ha ((s i).1 a l) :=
    fun i a b l q ha hb => (s i).2.1 a b l q ha hb
  have hw : ∀ i l, w l = xx k i ^ m * (xx k i ^ wt l * ev k (V := DD k i ⊓ DD k i) (etaP k) ⟨hη i, hη i⟩ ((s i).1 i l)) := by
    intro i l
    change xx k 0 ^ m * _ = _
    rw [htr i 0 i l (etaP k) ⟨hη i, hη 0⟩ ⟨hη i, hη i⟩, mul_left_comm, mul_left_comm (xx k i ^ m), hs i 0 0 l (etaP k) ⟨hη i, hη 0⟩ ⟨hη 0, hη 0⟩]
  have hconst : ∀ i l, ∃ (n : ℕ) (p : SS k), p ∈ AA k n ∧
      ∀ q (hq : q ∈ DD k i), ev k (V := DD k i ⊓ DD k i) q ⟨hq, hq⟩ ((s i).1 i l) = toQ k p / xx k i ^ n := by
    intro i l
    exact sec_DD k i (rs (le_inf le_rfl le_rfl) ((s i).1 i l))
  have hpoly : ∀ l, ∃ P : SS k, toQ k P = w l ∧ ∀ d, coeff d P ≠ 0 → (d.degree : ℤ) = m + wt l := by
    intro l
    refine poly_of k _ _ fun i => ?_
    obtain ⟨n, p, hp, h1⟩ := hconst i l
    refine ⟨n, p, hp, ?_⟩
    rw [hw i l, h1 _ (hη i), zpow_add₀ (xx_ne k i), zpow_natCast, mul_assoc]
  choose P hP hPd using hpoly
  refine ⟨P, hPd, fun a => ?_, fun i a l q hq => ?_⟩
  · apply IsFractionRing.injective (SS k) (QQ k)
    rw [map_sum, map_zero]
    have h2 := (s 0).2.2 0 a (etaP k) ⟨hη 0, hη 0⟩
    have h3 : ∀ l : Fin (2 + 1), toQ k (X l ^ 3 * P (some (a, l))) = (xx k 0 ^ m * xx k 0 ^ (2 : ℤ)) * (xx k l ^ 3 * ev k (V := DD k 0 ⊓ DD k 0) (etaP k) ⟨hη 0, hη 0⟩ ((s 0).1 0 (some (a, l)))) := by
      intro l
      rw [map_mul, map_pow, hP]
      change xx k l ^ 3 * (xx k 0 ^ m * (xx k 0 ^ (2 : ℤ) * _)) = _
      ring
    rw [Finset.sum_congr rfl fun l _ => h3 l, ← Finset.mul_sum, h2, mul_zero]
  · obtain ⟨n, p, hp, h1⟩ := hconst i l
    rw [hP, hw i l, htr i i a l q ⟨hq.1, hq.1⟩ hq, h1 _ (hη i), h1 q hq.1]
end extract
end Sol

namespace Sol
section scal
variable (k : CommRingCat.{0}) [IsDomain k]
open MvPolynomial
local instance instGr5 (k : CommRingCat.{0}) (n : ℕ) : GradedAlgebra (coordinates k n) := instGr k n

lemma section_res {X : Scheme.{0}} (B : X.Opens) (φ : X ⟶ B.toScheme) (h : φ ≫ B.ι = 𝟙 X) (hB : ⊤ ≤ B) (g : Γ(X, B)) :
    φ.appTop (B.topIso.inv g) = rs hB g := by
  have h1 : B.topIso.inv = B.ι.appLE B ⊤ (by simp) := by
    rw [Scheme.Opens.topIso_inv, Scheme.Opens.ι_appLE]; rfl
  have h2 := Scheme.Hom.appLE_comp_appLE φ B.ι B ⊤ ⊤ (by simp) le_top
  have h3 : (φ ≫ B.ι).appLE B ⊤ (by rw [h]; exact hB) = X.presheaf.map (homOfLE hB).op := by
    have h5 : ∀ (f : X ⟶ X) (_ : f = 𝟙 X) (e : ⊤ ≤ f ⁻¹ᵁ B), f.appLE B ⊤ e = X.presheaf.map (homOfLE hB).op := by
      rintro _ rfl e
      rw [Scheme.Hom.appLE, Scheme.Hom.id_app]
      exact Category.id_comp _
    exact h5 _ h _
  have h4 : φ.appTop = φ.appLE ⊤ ⊤ le_top := Scheme.Hom.app_eq_appLE _
  rw [h1, h4]
  exact (ConcreteCategory.congr_hom h2 g).trans (ConcreteCategory.congr_hom h3 g)

lemma ev_specZero (c : AA k 0) (q : PP k) :
    ev k q (V := ⊤) trivial ((Proj.toSpecZero (AA k)).appTop ((Scheme.ΓSpecIso (CommRingCat.of (AA k 0))).inv c)) = toQ k c := by
  let φ : PP k ⟶ (Proj.basicOpen (AA k) 1).toScheme := (Scheme.topIso _).inv ≫ (Scheme.isoOfEq _ (Proj.basicOpen_one (AA k))).inv
  have hφ : φ ≫ (Proj.basicOpen (AA k) 1).ι = 𝟙 _ := by
    simp only [φ, Category.assoc, Scheme.isoOfEq_inv_ι, Scheme.toIso_inv_ι]
  let z : HomogeneousLocalization.Away (AA k) 1 := HomogeneousLocalization.fromZeroRingHom (AA k) _ c
  have h1 : (Proj.toSpecZero (AA k)).appTop ((Scheme.ΓSpecIso (CommRingCat.of (AA k 0))).inv c) =
      φ.appTop ((Proj.basicOpen (AA k) 1).topIso.inv (Proj.awayToSection (AA k) 1 z)) := by
    have h2 := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom (AA k) (Submonoid.powers 1)))) c
    have h3 := ConcreteCategory.congr_hom (Proj.basicOpenToSpec_app_top (AA k) 1) ((Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away (AA k) 1))).inv z)
    have h4 : (Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away (AA k) 1))).hom ((Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away (AA k) 1))).inv z) = z :=
      Iso.inv_hom_id_apply _ _
    change φ.appTop ((Proj.basicOpenToSpec (AA k) 1).appTop ((Spec.map _).appTop ((Scheme.ΓSpecIso (CommRingCat.of (AA k 0))).inv c))) = _
    refine congrArg φ.appTop ?_
    refine (congrArg (Proj.basicOpenToSpec (AA k) 1).appTop h2.symm).trans ?_
    refine h3.trans ?_
    exact congrArg (fun y => (Proj.basicOpen (AA k) 1).topIso.inv (Proj.awayToSection (AA k) 1 y)) h4
  rw [h1, section_res _ φ hφ (Proj.basicOpen_one (AA k)).ge]
  have h5 : q ∈ Proj.basicOpen (AA k) 1 := (Proj.basicOpen_one (AA k)).ge trivial
  refine (ev_away k 1 z q h5 ⟨0, c, ⟨1, SetLike.GradedOne.one_mem⟩, one_mem _⟩ rfl).trans ?_
  change toQ k c / toQ k 1 = _
  rw [map_one, div_one]

lemma ev_scalar (U : (PP k).Opens) (c : k) (q : PP k) (hq : q ∈ U) :
    ev k q hq (scalarMap k U c) = toQ k (C c) := by
  have h1 : scalarMap k U c = rs le_top ((Proj.toSpecZero (AA k)).appTop ((Scheme.ΓSpecIso (CommRingCat.of (AA k 0))).inv (algebraMap k (AA k 0) c))) := by
    have h2 := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k (AA k 0)))) c
    exact congrArg (fun y => rs (X := PP k) (le_top : U ≤ ⊤) ((Proj.toSpecZero (AA k)).appTop y)) h2.symm
  rw [h1]
  exact ev_specZero k (algebraMap k (AA k 0) c) q

lemma idl_mul (q : PP k) (a b : SS k) (h : a * b ∈ idl k q) : a ∈ idl k q ∨ b ∈ idl k q :=
  (ProjectiveSpectrum.isPrime (𝒜 := AA k) q).mem_or_mem h
end scal

end Sol

namespace Sol
section param
variable (k : Type) [Field k]
local instance instGr6 (k : CommRingCat.{0}) (n : ℕ) : GradedAlgebra (coordinates k n) := instGr k n
local instance instDom : IsDomain (CommRingCat.of k) := inferInstanceAs (IsDomain k)
open MvPolynomial
abbrev K0 : CommRingCat.{0} := CommRingCat.of k

def tupFun {e : ℕ} (T : Tup k e) : II → SS (K0 k)
  | none => (T.1 : MvPolynomial (Fin 3) k)
  | some (a, l) => (((T.2 a : _) : Fin 3 → homogeneousSubmodule (Fin 3) k (e + 15)) l : MvPolynomial (Fin 3) k)

def tdeg (e : ℕ) : II → ℕ
  | none => e + 13
  | some _ => e + 15

def tnum {e : ℕ} (T : Tup k e) (a : Fin (2 + 1)) : II → SS (K0 k)
  | none => X a ^ 13 * tupFun k T none
  | some x => tupFun k T (some x)

def tden (e : ℕ) (i a : Fin (2 + 1)) : II → SS (K0 k)
  | none => X i ^ (e + 13)
  | some _ => X i ^ (e + 13) * X a ^ 2

lemma tnum_mem {e : ℕ} (T : Tup k e) (a : Fin (2 + 1)) (l : II) : tnum k T a l ∈ AA (K0 k) (tdeg e l) := by
  rcases l with _ | ⟨b, l⟩
  · change (X a ^ 13 * (T.1 : MvPolynomial (Fin 3) k)).IsHomogeneous (e + 13)
    rw [Nat.add_comm e 13]
    exact (isHomogeneous_X_pow a 13).mul T.1.2
  · exact (((T.2 b : _) : Fin 3 → homogeneousSubmodule (Fin 3) k (e + 15)) l).2

lemma tden_mem (e : ℕ) (i a : Fin (2 + 1)) (l : II) : tden k e i a l ∈ AA (K0 k) (tdeg e l) := by
  rcases l with _ | l
  · exact isHomogeneous_X_pow i (e + 13)
  · exact (isHomogeneous_X_pow i (e + 13)).mul (isHomogeneous_X_pow a 2)

lemma tden_nmem (e : ℕ) (i a : Fin (2 + 1)) (l : II) (q : PP (K0 k)) (hq : q ∈ DD (K0 k) i ⊓ DD (K0 k) a) :
    tden k e i a l ∉ idl (K0 k) q := by
  rcases l with _ | l
  · exact pow_nmem (K0 k) hq.1 _
  · intro h
    rcases idl_mul (K0 k) q _ _ h with h | h
    · exact pow_nmem (K0 k) hq.1 _ h
    · exact pow_nmem (K0 k) hq.2 _ h

/-- value of the section attached to a tuple -/
lemma tval {e : ℕ} (T : Tup k e) (i a : Fin (2 + 1)) (l : II) :
    toQ (K0 k) (tnum k T a l) / toQ (K0 k) (tden k e i a l) =
      toQ (K0 k) (tupFun k T l) / (xx (K0 k) i ^ (e + 13) * xx (K0 k) a ^ wt l) := by
  have h1 := xx_ne (K0 k) i
  have h2 := xx_ne (K0 k) a
  rcases l with _ | l
  · change toQ (K0 k) (X a ^ 13 * tupFun k T none) / toQ (K0 k) (X i ^ (e + 13)) = _ / (_ * xx (K0 k) a ^ (-13 : ℤ))
    rw [map_mul, map_pow, map_pow, zpow_neg, show (13 : ℤ) = ((13 : ℕ) : ℤ) from rfl, zpow_natCast]
    field_simp
  · change toQ (K0 k) (tupFun k T (some l)) / toQ (K0 k) (X i ^ (e + 13) * X a ^ 2) = _ / (_ * xx (K0 k) a ^ (2 : ℤ))
    rw [map_mul, map_pow, map_pow, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]

lemma tup_rel {e : ℕ} (T : Tup k e) (a : Fin 13) : ∑ l : Fin (2 + 1), X l ^ 3 * tupFun k T (some (a, l)) = 0 := by
  have h := congrArg Subtype.val (T.2 a).2
  rw [cub_apply] at h
  exact h

/-- the section on the i-th chart attached to a tuple -/
def tsec {e : ℕ} (T : Tup k e) (i : Fin (2 + 1)) : EE (K0 k) (DD (K0 k) i) :=
  ⟨fun a l => fsec (K0 k) (DD (K0 k) i ⊓ DD (K0 k) a) (tdeg e l) (tnum k T a l) (tden k e i a l)
      (tnum_mem k T a l) (tden_mem k e i a l) (fun q hq => tden_nmem k e i a l q hq), by
    refine ⟨fun a b l q ha hb => ?_, fun a b q ha => ?_⟩
    · have h1 := xx_ne (K0 k) a
      have h2 := xx_ne (K0 k) b
      have h3 := xx_ne (K0 k) i
      rw [ev_fsec, ev_fsec, tval, tval]
      field_simp
    · have h3 : ∀ l : Fin (2 + 1), xx (K0 k) l ^ 3 * ev (K0 k) q ha (fsec (K0 k) (DD (K0 k) i ⊓ DD (K0 k) a) (tdeg e (some (b, l))) (tnum k T a (some (b, l))) (tden k e i a (some (b, l)))
          (tnum_mem k T a _) (tden_mem k e i a _) (fun q hq => tden_nmem k e i a _ q hq)) =
          toQ (K0 k) (X l ^ 3 * tupFun k T (some (b, l))) * (xx (K0 k) i ^ (e + 13) * xx (K0 k) a ^ (2 : ℤ))⁻¹ := by
        intro l
        rw [ev_fsec, tval, map_mul, map_pow, div_eq_mul_inv, mul_assoc]; rfl
      rw [Finset.sum_congr rfl fun l _ => h3 l, ← Finset.sum_mul, ← map_sum, tup_rel, map_zero, zero_mul]⟩

lemma ev_tsec {e : ℕ} (T : Tup k e) (i a : Fin (2 + 1)) (l : II) (q) (hq : q ∈ DD (K0 k) i ⊓ DD (K0 k) a) :
    ev (K0 k) q hq ((tsec k T i).1 a l) = toQ (K0 k) (tupFun k T l) / (xx (K0 k) i ^ (e + 13) * xx (K0 k) a ^ wt l) := by
  rw [← tval]; exact ev_fsec (K0 k) _ _ _ _ (tnum_mem k T a l) (tden_mem k e i a l) (fun q hq => tden_nmem k e i a l q hq) q hq
end param
end Sol

namespace Sol
section hzero
variable (k : Type) [Field k]
local instance instDom2 : IsDomain (CommRingCat.of k) := inferInstanceAs (IsDomain k)
open MvPolynomial

lemma mem_of_deg {D : ℤ} {n : ℕ} (hD : D = n) (P : MvPolynomial (Fin 3) k)
    (h : ∀ d, coeff d P ≠ 0 → (d.degree : ℤ) = D) : P ∈ homogeneousSubmodule (Fin 3) k n := by
  intro d hd
  have h0 := h d hd
  have h1 : d.degree = n := by omega
  rw [Finsupp.degree_eq_weight_one] at h1
  exact h1

theorem H0_zero : Subsingleton Γ(EMod (K0 k), ⊤) := by
  have key : ∀ σ : EE (K0 k) ⊤, σ = 0 := by
    intro σ
    obtain ⟨P, hPd, hrel, hval⟩ := extract (K0 k) 0 (fun i => EE_res (K0 k) le_top σ) (by
      intro i j a l q hi hj
      rw [pow_zero, pow_zero]; rfl)
    have hP0 : ∀ l, P l = 0 := by
      intro l
      rcases l with _ | ⟨a, l⟩
      · ext d
        rw [coeff_zero]
        by_contra hne
        have h1 := hPd none d hne
        change (d.degree : ℤ) = ((0 : ℕ) : ℤ) + (-13) at h1
        omega
      · let p : Fin 3 → homogeneousSubmodule (Fin 3) k 2 := fun l => ⟨P (some (a, l)), mem_of_deg k (by rfl) _ (hPd (some (a, l)))⟩
        have h2 : p = 0 := cub_inj k 2 le_rfl p (Subtype.ext ((cub_apply k 2 p).trans (hrel a)))
        exact congrArg Subtype.val (congrFun h2 l)
    refine EE_ext (K0 k) _ _ fun a l q hq => ?_
    have h3 := hval a a l q ⟨hq.2, hq.2⟩
    rw [hP0, map_zero, pow_zero, one_mul] at h3
    have h4 := (mul_eq_zero.mp h3).resolve_left (zpow_ne_zero _ (xx_ne (K0 k) a))
    exact Eq.trans h4 (map_zero (ev (K0 k) q hq)).symm
  exact ⟨fun a b => (key a).trans (key b).symm⟩
end hzero
end Sol

namespace Sol
section hilb
variable (k : Type) [Field k]
local instance instDom3 : IsDomain (CommRingCat.of k) := inferInstanceAs (IsDomain k)
open MvPolynomial
local instance smulK (U : (PP (K0 k)).Opens) : SMul Γ(PP (K0 k), U) (EE (K0 k) U) := EE_smul (K0 k) U

lemma tupFun_add {e : ℕ} (T T' : Tup k e) (l : II) : tupFun k (T + T') l = tupFun k T l + tupFun k T' l := by
  rcases l with _ | ⟨a, l⟩ <;> rfl

lemma tupFun_smul {e : ℕ} (c : k) (T : Tup k e) (l : II) : tupFun k (c • T) l = (C c : MvPolynomial (Fin 3) k) * tupFun k T l := by
  rcases l with _ | ⟨a, l⟩
  · exact smul_eq_C_mul (T.1 : MvPolynomial (Fin 3) k) c
  · exact smul_eq_C_mul (((T.2 a : _) : Fin 3 → homogeneousSubmodule (Fin 3) k (e + 15)) l : MvPolynomial (Fin 3) k) c

lemma tsec_add {e : ℕ} (T T' : Tup k e) (i : Fin (2 + 1)) : tsec k (T + T') i = tsec k T i + tsec k T' i := by
  refine EE_ext (K0 k) _ _ fun a l q hq => ?_
  change _ = ev (K0 k) q hq ((tsec k T i).1 a l + (tsec k T' i).1 a l)
  rw [map_add, ev_tsec, ev_tsec, ev_tsec, tupFun_add, map_add, add_div]

lemma tsec_smul {e : ℕ} (c : k) (T : Tup k e) (i : Fin (2 + 1)) :
    tsec k (c • T) i = scalarMap (K0 k) (DD (K0 k) i) c • tsec k T i := by
  refine EE_ext (K0 k) _ _ fun a l q hq => ?_
  rw [EE_smul_val, map_mul, ev_tsec, ev_tsec, tupFun_smul]
  have h1 : ev (K0 k) q hq (rs inf_le_left (scalarMap (K0 k) (DD (K0 k) i) c)) = toQ (K0 k) (C c) := ev_scalar (K0 k) _ c q hq.1
  rw [h1, ← mul_div_assoc]
  congr 1
  exact map_mul (toQ (K0 k)) _ _

lemma tsec_inj {e : ℕ} (T : Tup k e) (h : ∀ i, tsec k T i = 0) : T = 0 := by
  have h1 : ∀ l, tupFun k T l = 0 := by
    intro l
    have h2 := ev_tsec k T 0 0 l (etaP (K0 k)) ⟨eta_mem _ 0, eta_mem _ 0⟩
    rw [h 0] at h2
    have h3 : (0 : QQ (K0 k)) = toQ (K0 k) (tupFun k T l) / (xx (K0 k) 0 ^ (e + 13) * xx (K0 k) 0 ^ wt l) := (map_zero _).symm.trans h2
    have h4 := (div_eq_zero_iff.mp h3.symm).resolve_right (mul_ne_zero (pow_ne_zero _ (xx_ne (K0 k) 0)) (zpow_ne_zero _ (xx_ne (K0 k) 0)))
    exact (map_eq_zero_iff _ (IsFractionRing.injective (SS (K0 k)) (QQ (K0 k)))).mp h4
  refine Prod.ext (Subtype.ext (h1 none)) ?_
  funext a
  refine Subtype.ext ?_
  funext l
  exact Subtype.ext (h1 (some (a, l)))

lemma tsec_mem {e : ℕ} (T : Tup k e) : (fun i => (tsec k T i : Γ(EMod (K0 k), DD (K0 k) i))) ∈ twistSections (K0 k) (EMod (K0 k)) (e + 13) := by
  intro i j
  have hi : overlap (K0 k) i j ≤ DD (K0 k) i := by simp only [overlap, Proj.basicOpen_mul]; exact inf_le_left
  have hj : overlap (K0 k) i j ≤ DD (K0 k) j := by simp only [overlap, Proj.basicOpen_mul]; exact inf_le_right
  change EE_res (K0 k) hj (tsec k T j) = (coordinateRatio (K0 k) i j) ^ (e + 13) • EE_res (K0 k) hi (tsec k T i)
  refine EE_ext (K0 k) _ _ fun a l q hq => ?_
  rw [EE_smul_val, map_mul]
  have h1 : ev (K0 k) q hq (rs inf_le_left ((coordinateRatio (K0 k) i j) ^ (e + 13))) = (xx (K0 k) i / xx (K0 k) j) ^ (e + 13) := by
    rw [map_pow, map_pow]
    exact congrArg (· ^ (e + 13)) (ev_ratio (K0 k) i j q hq.1)
  have h2 : ev (K0 k) q hq ((EE_res (K0 k) hj (tsec k T j)).1 a l) = _ := ev_tsec k T j a l q ⟨hj hq.1, hq.2⟩
  have h3 : ev (K0 k) q hq ((EE_res (K0 k) hi (tsec k T i)).1 a l) = _ := ev_tsec k T i a l q ⟨hi hq.1, hq.2⟩
  rw [h1, h2, h3, div_pow]
  have hx := xx_ne (K0 k) i
  have hy := xx_ne (K0 k) j
  have hz := zpow_ne_zero (wt l) (xx_ne (K0 k) a)
  field_simp

lemma tsec_surj {e : ℕ} (s : (i : Fin (2 + 1)) → Γ(EMod (K0 k), DD (K0 k) i))
    (hs : s ∈ twistSections (K0 k) (EMod (K0 k)) (e + 13)) : ∃ T : Tup k e, ∀ i, tsec k T i = s i := by
  obtain ⟨P, hPd, hrel, hval⟩ := extract (K0 k) (e + 13) (fun i => (s i : EE (K0 k) (DD (K0 k) i))) (by
    intro i j a l q hq1 hq2
    have hov : q ∈ overlap (K0 k) i j := by
      simp only [overlap, Proj.basicOpen_mul]; exact ⟨hq1.1, hq2.1⟩
    have hi : overlap (K0 k) i j ≤ DD (K0 k) i := by simp only [overlap, Proj.basicOpen_mul]; exact inf_le_left
    have hj : overlap (K0 k) i j ≤ DD (K0 k) j := by simp only [overlap, Proj.basicOpen_mul]; exact inf_le_right
    have h0 : EE_res (K0 k) hj (s j) = (coordinateRatio (K0 k) i j) ^ (e + 13) • EE_res (K0 k) hi (s i) := hs i j
    have h1 := congrArg (fun t : EE (K0 k) (overlap (K0 k) i j) => ev (K0 k) q (⟨hov, hq1.2⟩ : q ∈ overlap (K0 k) i j ⊓ DD (K0 k) a) (t.1 a l)) h0
    have h2 : ev (K0 k) q hq2 ((s j : EE (K0 k) (DD (K0 k) j)).1 a l) = (xx (K0 k) i / xx (K0 k) j) ^ (e + 13) * ev (K0 k) q hq1 ((s i : EE (K0 k) (DD (K0 k) i)).1 a l) := by
      refine Eq.trans h1 ?_
      change ev (K0 k) q _ (rs inf_le_left ((coordinateRatio (K0 k) i j) ^ (e + 13)) * _) = _
      rw [map_mul, map_pow, map_pow]
      exact congrArg₂ (fun x y => x ^ (e + 13) * y) (ev_ratio (K0 k) i j q hov) rfl
    rw [h2, div_pow, ← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ (xx_ne (K0 k) j))])
  let T : Tup k e := (⟨P none, mem_of_deg k (by change ((e + 13 : ℕ) : ℤ) + (-13) = _; push_cast; ring) _ (hPd none)⟩,
    fun a => ⟨fun l => ⟨P (some (a, l)), mem_of_deg k (by change ((e + 13 : ℕ) : ℤ) + 2 = _; push_cast; ring) _ (hPd (some (a, l)))⟩, by
      rw [LinearMap.mem_ker]
      exact Subtype.ext ((cub_apply k (e + 15) _).trans (hrel a))⟩)
  have hT : ∀ l, tupFun k T l = P l := by
    intro l
    rcases l with _ | ⟨a, l⟩ <;> rfl
  refine ⟨T, fun i => EE_ext (K0 k) _ _ fun a l q hq => ?_⟩
  have h5 := hval i a l q hq
  rw [ev_tsec, hT, ← h5]
  have hx := pow_ne_zero (e + 13) (xx_ne (K0 k) i)
  have hz := zpow_ne_zero (wt l) (xx_ne (K0 k) a)
  field_simp

theorem hilb : HasTrivialHilbertPolynomial k 2 27 (EMod (K0 k)) := by
  letI inst : ∀ i : Fin (2 + 1), Module k Γ(EMod (K0 k), chartOpen (CommRingCat.of k) i) :=
    fun i => Module.compHom _ (scalarMap (CommRingCat.of k) (chartOpen (CommRingCat.of k) i))
  refine ⟨13, fun m hm => ?_⟩
  obtain ⟨e, rfl⟩ : ∃ e, m = e + 13 := ⟨m - 13, by omega⟩
  let Φ : Tup k e →ₗ[k] ((i : Fin (2 + 1)) → Γ(EMod (K0 k), chartOpen (CommRingCat.of k) i)) :=
    { toFun := fun T i => tsec k T i
      map_add' := fun T T' => by funext i; exact tsec_add k T T' i
      map_smul' := fun c T => by funext i; exact tsec_smul k c T i }
  have hrange : (LinearMap.range Φ : Set _) = twistSections (CommRingCat.of k) (EMod (K0 k)) (e + 13) := by
    ext s
    constructor
    · rintro ⟨T, rfl⟩; exact tsec_mem k T
    · intro hs
      obtain ⟨T, hT⟩ := tsec_surj k s hs
      exact ⟨T, funext hT⟩
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro T hT
    exact tsec_inj k T fun i => congrFun hT i
  change Module.rank k (Submodule.span k (twistSections (CommRingCat.of k) (EMod (K0 k)) (e + 13))) = _
  rw [← hrange, Submodule.span_eq, ← (LinearEquiv.ofInjective Φ hinj).rank_eq]
  exact rank_tup k e
end hilb
end Sol

namespace Sol
section strmap
variable (k : Type) [Field k]
local instance instGr8 (n : ℕ) : GradedAlgebra (coordinates (CommRingCat.of k) n) := MvPolynomial.gradedAlgebra

lemma surj_zero : Function.Surjective (algebraMap (CommRingCat.of k) (coordinates (CommRingCat.of k) 2 0)) := by
  rintro ⟨p, hp⟩
  have h1 : p.totalDegree = 0 := (MvPolynomial.totalDegree_zero_iff_isHomogeneous _).mpr hp
  exact ⟨MvPolynomial.coeff 0 p, Subtype.ext (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h1).symm⟩

instance tower_AA : IsScalarTower (CommRingCat.of k) (coordinates (CommRingCat.of k) 2 0) (MvPolynomial (Fin (2 + 1)) (CommRingCat.of k)) :=
  IsScalarTower.of_algebraMap_eq (R := CommRingCat.of k) (S := coordinates (CommRingCat.of k) 2 0) (A := MvPolynomial (Fin (2 + 1)) (CommRingCat.of k)) fun _ => rfl

instance ft_AA : Algebra.FiniteType (coordinates (CommRingCat.of k) 2 0) (MvPolynomial (Fin (2 + 1)) (CommRingCat.of k)) :=
  Algebra.FiniteType.of_restrictScalars_finiteType (CommRingCat.of k) _ _

instance lft_str : LocallyOfFiniteType (structureMap (CommRingCat.of k) 2) := by
  have h1 : LocallyOfFiniteType (Proj.toSpecZero (coordinates (CommRingCat.of k) 2)) := inferInstance
  have h2 : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap (CommRingCat.of k) (coordinates (CommRingCat.of k) 2 0)))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.FiniteType.of_surjective _ (surj_zero k)
  unfold structureMap
  infer_instance

instance qc_str : QuasiCompact (structureMap (CommRingCat.of k) 2) := by
  have h1 : QuasiCompact (Proj.toSpecZero (coordinates (CommRingCat.of k) 2)) := inferInstance
  unfold structureMap
  infer_instance

instance flat_str : Flat (structureMap (CommRingCat.of k) 2) := by
  have : Subsingleton (Spec (CommRingCat.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  have : IsDomain (CommRingCat.of k) := inferInstanceAs (IsDomain k)
  infer_instance
end strmap

theorem not_main : ¬ (type_of% @OMA.S_mo_203547.main) := by
  intro h
  have : IsDomain (CommRingCat.of ℚ) := inferInstanceAs (IsDomain ℚ)
  obtain ⟨R, _, _, _, _, e, -, F, hF, hgen, i, -, hsp⟩ := h ℚ 2 27 (EMod (K0 ℚ)) (EMod_vb (K0 ℚ)) (hilb ℚ)
  have : IsNoetherianRing (CommRingCat.of R) := inferInstanceAs (IsNoetherianRing R)
  let s := structureMap (CommRingCat.of ℚ) 2
  let q := Spec.map (CommRingCat.ofHom (algebraMap ℚ R))
  have h1 : Flat (pullback.snd s q) := inferInstance
  have h2 : IsLocallyNoetherian (pullback s q) := inferInstance
  have h3 : CompactSpace (pullback s q : Scheme) := QuasiCompact.compactSpace_of_compactSpace (pullback.snd s q)
  exact no_degen ℚ (EMod (K0 ℚ)) (H0_zero ℚ) (etaP (K0 ℚ)) 27 (by norm_num) R e (pullback.snd s q) F hF hgen i hsp
end Sol

end

open OMA.S_mo_203547 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_203547.main) := Sol.not_main
