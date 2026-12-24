import OMAStatements.S_mo_180843
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.StrictSegal
import Mathlib.CategoryTheory.SingleObj
import Mathlib.GroupTheory.Perm.Fin

/-!
# Disproof of MathOverflow 180843: Getting a Postnikov Tower from the Tot-tower?

The answer is **no**: no pointed Reedy fibrant cosimplicial simplicial set `(Y, y₀)` has
Bousfield–Kan `Tot`-tower recovering the Postnikov tower `cosk_n X` of `X = B(S_3)`
(`nerve (SingleObj (Equiv.Perm (Fin 3)))`), either unshifted or shifted by one stage.

Proof outline:
1. For any Reedy fibrant `Y`, each projection `totProj Y n : Tot_{n+1} Y ⟶ Tot_n Y` is a Kan
   fibration whose fiber over `totPt Y y₀ n` is isomorphic to the `(n+1)`-fold simplicial loop
   space `Ω^{n+1} F_{n+1}` of the matching-map fiber `F_{n+1} = fib(Y^{n+1} ⟶ M^{n+1} Y)`.
2. By a direct simplicial Eckmann–Hilton argument on `LoopSpace (n + 1) Z z₀`, `π₁` of every
   `Tot`-tower fiber `fib(Tot_{n+1} Y ⟶ Tot_n Y)` is abelian.
3. For a Kan fibration `p : E ⟶ B` with `Subsingleton (π₁ B)` and abelian `π₁(fib p)`, the exact
   sequence surjection `π₁(fib p) → π₁ E` forces `π₁ E` to be abelian.
4. For `X = B(S_3)`, `cosk_1 X` is a Kan complex with `Subsingleton (π₁ (cosk_1 X))`, while
   `cosk_2 X ≅ B(S_3)` has non-abelian `π₁(cosk_2 X) ≅ S_3`. Hence no consecutive stages
   `Tot_n Y ≃ₕ cosk_1 X` and `Tot_{n+1} Y ≃ₕ cosk_2 X` can exist.
-/

open CategoryTheory Simplicial SSet Opposite MonoidalCategory

namespace OMA.P_mo_180843

open OMA.S_mo_180843
open SSet.modelCategoryQuillen

/-! ### Part 0: Basic Categorical Helpers -/

lemma sset_nat {X Y : SSet.{0}} (η : X ⟶ Y) {m₁ m₂ : SimplexCategoryᵒᵖ} (f : m₁ ⟶ m₂)
    (x : X.obj m₁) : η.app m₂ (X.map f x) = Y.map f (η.app m₁ x) :=
  congrArg (fun g => (ConcreteCategory.hom g).toFun x) (η.naturality f)

lemma sset_map_comp {X : SSet.{0}} {m₁ m₂ m₃ : SimplexCategoryᵒᵖ}
    (f : m₁ ⟶ m₂) (g : m₂ ⟶ m₃) (x : X.obj m₁) :
    X.map (f ≫ g) x = X.map g (X.map f x) :=
  congrArg (fun h => (ConcreteCategory.hom h).toFun x) (X.map_comp f g)

lemma sset_map_op_comp {X : SSet.{0}} {m₁ m₂ m₃ : SimplexCategory}
    (a : m₁ ⟶ m₂) (b : m₂ ⟶ m₃) (x : X.obj (op m₃)) :
    X.map (op (a ≫ b)) x = X.map (op a) (X.map (op b) x) :=
  sset_map_comp (op b) (op a) x

lemma sset_map_id {X : SSet.{0}} {m : SimplexCategoryᵒᵖ} (x : X.obj m) :
    X.map (𝟙 m) x = x :=
  congrArg (fun h => (ConcreteCategory.hom h).toFun x) (X.map_id m)

lemma sset_map_op_id {X : SSet.{0}} {m : SimplexCategory} (x : X.obj (op m)) :
    X.map (op (𝟙 m)) x = x :=
  sset_map_id x

lemma sset_nat_δ {X Y : SSet.{0}} (f : X ⟶ Y) {n : ℕ} (i : Fin (n + 2)) (x : X _⦋n + 1⦌) :
    f.app (op ⦋n⦌) (X.δ i x) = Y.δ i (f.app (op ⦋n + 1⦌) x) :=
  sset_nat f (op (SimplexCategory.δ i)) x

lemma sset_nat_σ {X Y : SSet.{0}} (f : X ⟶ Y) {n : ℕ} (i : Fin (n + 1)) (x : X _⦋n⦌) :
    f.app (op ⦋n + 1⦌) (X.σ i x) = Y.σ i (f.app (op ⦋n⦌) x) :=
  sset_nat f (op (SimplexCategory.σ i)) x

lemma sset_yoneda_app {X : SSet.{0}} {n : SimplexCategory} (f : stdSimplex.obj n ⟶ X)
    {m : SimplexCategoryᵒᵖ} (α : (stdSimplex.obj n).obj m) :
    f.app m α = X.map (op (stdSimplex.objEquiv α)) (SSet.yonedaEquiv f) := by
  have h1 : (stdSimplex.obj n).map (op (stdSimplex.objEquiv α))
      (stdSimplex.objEquiv.symm (𝟙 n)) = α := by
    simp [stdSimplex.map_apply]
  have h2 : SSet.yonedaEquiv f = f.app (op n) (stdSimplex.objEquiv.symm (𝟙 n)) := by
    rfl
  rw [h2, ← sset_nat f (op (stdSimplex.objEquiv α)), h1]

lemma sset_yoneda_symm_app {X : SSet.{0}} {n : SimplexCategory} (x : X.obj (op n))
    {m : SimplexCategoryᵒᵖ} (α : (stdSimplex.obj n).obj m) :
    (SSet.yonedaEquiv.symm x).app m α = X.map (op (stdSimplex.objEquiv α)) x := by
  rw [sset_yoneda_app (SSet.yonedaEquiv.symm x) α, SSet.yonedaEquiv.apply_symm_apply]

lemma cosimp_nat {A B : CosimplicialObject SSet.{0}} (η : A ⟶ B)
    {p₁ p₂ : SimplexCategory} (φ : p₁ ⟶ p₂) (m : SimplexCategoryᵒᵖ) (x : (A.obj p₁).obj m) :
    (η.app p₂).app m ((A.map φ).app m x) = (B.map φ).app m ((η.app p₁).app m x) :=
  congrArg (fun g => (ConcreteCategory.hom (g.app m)).toFun x) (η.naturality φ)

lemma cosimp_map_comp {Y : CosimplicialObject SSet.{0}} {p₁ p₂ p₃ : SimplexCategory}
    (φ : p₁ ⟶ p₂) (ψ : p₂ ⟶ p₃) (m : SimplexCategoryᵒᵖ) (x : (Y.obj p₁).obj m) :
    (Y.map (φ ≫ ψ)).app m x = (Y.map ψ).app m ((Y.map φ).app m x) :=
  congrArg (fun g => (ConcreteCategory.hom (g.app m)).toFun x) (Y.map_comp φ ψ)

lemma cosimp_map_id {Y : CosimplicialObject SSet.{0}} {p : SimplexCategory}
    (m : SimplexCategoryᵒᵖ) (x : (Y.obj p).obj m) :
    (Y.map (𝟙 p)).app m x = x :=
  congrArg (fun g => (ConcreteCategory.hom (g.app m)).toFun x) (Y.map_id p)

lemma simplex_hom_ext {m p : SimplexCategory} {f g : m ⟶ p}
    (h : ∀ i : Fin (m.len + 1), f.toOrderHom i = g.toOrderHom i) : f = g :=
  SimplexCategory.Hom.ext f g (OrderHom.ext _ _ (funext h))

lemma fin_zero_eq (a b : Fin (⦋0⦌.len + 1)) : a = b :=
  Fin.ext (by
    have ha : a.1 < 1 := a.2
    have hb : b.1 < 1 := b.2
    omega)

lemma sset_hom_ext {X Y : SSet.{0}} {f g : X ⟶ Y}
    (h : ∀ (m : SimplexCategoryᵒᵖ) (x : X.obj m), f.app m x = g.app m x) : f = g :=
  NatTrans.ext (funext fun m => ConcreteCategory.hom_ext (C := Type) _ _ (h m))

lemma cosimp_hom_ext {A B : CosimplicialObject SSet.{0}} {f g : A ⟶ B}
    (h : ∀ (p : SimplexCategory) (m : SimplexCategoryᵒᵖ) (x : (A.obj p).obj m),
      (f.app p).app m x = (g.app p).app m x) : f = g :=
  NatTrans.ext (funext fun p => sset_hom_ext (h p))

lemma stdSimplex_asOrderHom_symm {n : ℕ} {m : SimplexCategoryᵒᵖ}
    (α : m.unop ⟶ ⦋n⦌) (i : Fin (m.unop.len + 1)) :
    stdSimplex.asOrderHom (stdSimplex.objEquiv.{0}.symm α) i = α.toOrderHom i := by
  obtain ⟨⟨k⟩⟩ := m
  exact stdSimplex.objEquiv_symm_apply.{0} α i

lemma stdSimplex_asOrderHom_eq {n : ℕ} {m : SimplexCategoryᵒᵖ}
    (x : (Δ[n] : SSet.{0}).obj m) (i : Fin (m.unop.len + 1)) :
    stdSimplex.asOrderHom x i = (stdSimplex.objEquiv.{0} x).toOrderHom i := by
  have h := stdSimplex_asOrderHom_symm (stdSimplex.objEquiv.{0} x) i
  have h2 : stdSimplex.objEquiv.{0}.symm (stdSimplex.objEquiv.{0} x) = x :=
    Equiv.symm_apply_apply _ _
  rw [h2] at h
  exact h

/-! ### Part 1: Epi-Mono Factorization in `SimplexCategory` and `skDelta` -/

def const0 (m : SimplexCategory) : m ⟶ ⦋0⦌ :=
  SimplexCategory.Hom.mk ⟨fun _ => 0, fun _ _ _ => le_refl 0⟩

lemma eq_const0 {m : SimplexCategory} (f : m ⟶ ⦋0⦌) : f = const0 m :=
  simplex_hom_ext fun _ => fin_zero_eq _ _

lemma comp_const0 {m₁ m₂ : SimplexCategory} (f : m₁ ⟶ m₂) : f ≫ const0 m₂ = const0 m₁ :=
  eq_const0 _

lemma sset_map_const0_comp {B : SSet.{0}} {m₁ m₂ : SimplexCategoryᵒᵖ} (θ : m₁ ⟶ m₂)
    (b₀ : B _⦋0⦌) :
    B.map θ (B.map (op (const0 m₁.unop)) b₀) = B.map (op (const0 m₂.unop)) b₀ := by
  rw [← sset_map_comp]
  have h : op (const0 m₁.unop) ≫ θ = op (const0 m₂.unop) :=
    Quiver.Hom.unop_inj (comp_const0 θ.unop)
  rw [h]

def imSet {m p : SimplexCategory} (α : m ⟶ p) : Finset (Fin (p.len + 1)) :=
  Finset.univ.image α.toOrderHom

lemma imSet_nonempty {m p : SimplexCategory} (α : m ⟶ p) : (imSet α).Nonempty :=
  ⟨α.toOrderHom 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩

lemma imSet_card_pos {m p : SimplexCategory} (α : m ⟶ p) : 0 < (imSet α).card :=
  Finset.Nonempty.card_pos (imSet_nonempty α)

def imRank {m p : SimplexCategory} (α : m ⟶ p) : ℕ := (imSet α).card - 1

lemma imSet_card_eq {m p : SimplexCategory} (α : m ⟶ p) : (imSet α).card = imRank α + 1 :=
  (Nat.sub_add_cancel (imSet_card_pos α)).symm

def epiMonoEpi {m p : SimplexCategory} (α : m ⟶ p) : m ⟶ ⦋imRank α⦌ :=
  let e := (imSet α).orderIsoOfFin (imSet_card_eq α)
  SimplexCategory.Hom.mk
    ⟨fun j => e.symm ⟨α.toOrderHom j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩,
     fun _ _ h => e.symm.monotone (α.toOrderHom.monotone h)⟩

def epiMonoMono {m p : SimplexCategory} (α : m ⟶ p) : ⦋imRank α⦌ ⟶ p :=
  let e := (imSet α).orderIsoOfFin (imSet_card_eq α)
  SimplexCategory.Hom.mk ⟨fun i => (e i).1, fun _ _ h => e.monotone h⟩

lemma epiMono_fac {m p : SimplexCategory} (α : m ⟶ p) :
    epiMonoEpi α ≫ epiMonoMono α = α := by
  apply simplex_hom_ext
  intro j
  change (((imSet α).orderIsoOfFin (imSet_card_eq α))
    (((imSet α).orderIsoOfFin (imSet_card_eq α)).symm
      ⟨α.toOrderHom j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)).1 = α.toOrderHom j
  simp

lemma epiMonoEpi_surj {m p : SimplexCategory} (α : m ⟶ p) :
    Function.Surjective (epiMonoEpi α).toOrderHom := by
  intro i
  let e := (imSet α).orderIsoOfFin (imSet_card_eq α)
  have hmem : (e i).1 ∈ imSet α := (e i).2
  rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
  refine ⟨j, ?_⟩
  change e.symm ⟨α.toOrderHom j, _⟩ = i
  have hsub : (⟨α.toOrderHom j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩ :
      {x // x ∈ imSet α}) = e i := Subtype.ext hj
  rw [hsub]
  exact e.symm_apply_apply i

lemma epiMonoMono_inj {m p : SimplexCategory} (α : m ⟶ p) :
    Function.Injective (epiMonoMono α).toOrderHom := by
  intro i₁ i₂ h
  let e := (imSet α).orderIsoOfFin (imSet_card_eq α)
  exact e.injective (Subtype.ext h)

lemma orderHom_eq_of_inj_range {r : ℕ} {p : SimplexCategory}
    (v₁ v₂ : ⦋r⦌ ⟶ p) (h₁ : Function.Injective v₁.toOrderHom)
    (h₂ : Function.Injective v₂.toOrderHom)
    (hr : Set.range v₁.toOrderHom = Set.range v₂.toOrderHom) : v₁ = v₂ := by
  have hs₁ : StrictMono v₁.toOrderHom := v₁.toOrderHom.monotone.strictMono_of_injective h₁
  have hs₂ : StrictMono v₂.toOrderHom := v₂.toOrderHom.monotone.strictMono_of_injective h₂
  have key : ∀ (k : ℕ) (hk : k < r + 1),
      v₁.toOrderHom ⟨k, hk⟩ = v₂.toOrderHom ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      rcases lt_trichotomy (v₁.toOrderHom ⟨k, hk⟩) (v₂.toOrderHom ⟨k, hk⟩) with hlt | heq | hgt
      · have hmem : v₁.toOrderHom ⟨k, hk⟩ ∈ Set.range v₂.toOrderHom := by
          rw [← hr]; exact ⟨⟨k, hk⟩, rfl⟩
        rcases hmem with ⟨j, hj⟩
        have hjlt : j < ⟨k, hk⟩ := hs₂.lt_iff_lt.mp (hj.symm ▸ hlt)
        have hprev : v₁.toOrderHom j = v₂.toOrderHom j := ih j.1 hjlt j.2
        have heq' : (⟨k, hk⟩ : Fin (r + 1)) = j := h₁ (hj.symm.trans hprev.symm)
        exact absurd heq' (ne_of_gt hjlt)
      · exact heq
      · have hmem : v₂.toOrderHom ⟨k, hk⟩ ∈ Set.range v₁.toOrderHom := by
          rw [hr]; exact ⟨⟨k, hk⟩, rfl⟩
        rcases hmem with ⟨j, hj⟩
        have hjlt : j < ⟨k, hk⟩ := hs₁.lt_iff_lt.mp (hj.symm ▸ hgt)
        have hprev : v₁.toOrderHom j = v₂.toOrderHom j := ih j.1 hjlt j.2
        have heq' : (⟨k, hk⟩ : Fin (r + 1)) = j := h₂ (hj.symm.trans hprev)
        exact absurd heq' (ne_of_gt hjlt)
  exact simplex_hom_ext fun i => key i.1 i.2

lemma epiMono_unique {m p : SimplexCategory} {r : ℕ} {α : m ⟶ p}
    (hr : imRank α = r) (u : m ⟶ ⦋r⦌) (v : ⦋r⦌ ⟶ p)
    (hu : Function.Surjective u.toOrderHom) (hv : Function.Injective v.toOrderHom)
    (huv : u ≫ v = α) :
    u = epiMonoEpi α ≫ eqToHom (congrArg SimplexCategory.mk hr) ∧
    v = eqToHom (congrArg SimplexCategory.mk hr.symm) ≫ epiMonoMono α := by
  subst hr
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  have hrange : Set.range v.toOrderHom = Set.range (epiMonoMono α).toOrderHom := by
    have h1 : Set.range (u ≫ v).toOrderHom = Set.range v.toOrderHom := by
      ext x
      simp only [Set.mem_range]
      constructor
      · rintro ⟨j, rfl⟩; exact ⟨u.toOrderHom j, rfl⟩
      · rintro ⟨i, rfl⟩; rcases hu i with ⟨j, rfl⟩; exact ⟨j, rfl⟩
    have h2 : Set.range (epiMonoEpi α ≫ epiMonoMono α).toOrderHom =
        Set.range (epiMonoMono α).toOrderHom := by
      ext x
      simp only [Set.mem_range]
      constructor
      · rintro ⟨j, rfl⟩; exact ⟨(epiMonoEpi α).toOrderHom j, rfl⟩
      · rintro ⟨i, rfl⟩; rcases epiMonoEpi_surj α i with ⟨j, rfl⟩; exact ⟨j, rfl⟩
    rw [← h1, ← h2, huv, epiMono_fac]
  have hv_eq : v = epiMonoMono α :=
    orderHom_eq_of_inj_range v (epiMonoMono α) hv (epiMonoMono_inj α) hrange
  refine ⟨?_, hv_eq⟩
  apply simplex_hom_ext
  intro j
  apply epiMonoMono_inj α
  change (u ≫ epiMonoMono α).toOrderHom j = (epiMonoEpi α ≫ epiMonoMono α).toOrderHom j
  calc (u ≫ epiMonoMono α).toOrderHom j
      = (u ≫ v).toOrderHom j := by rw [hv_eq]
    _ = α.toOrderHom j := by rw [huv]
    _ = (epiMonoEpi α ≫ epiMonoMono α).toOrderHom j := by rw [epiMono_fac]

lemma skDelta_iff_card_le {n : ℕ} {m p : SimplexCategory} (α : m ⟶ p) :
    (∃ (u : m ⟶ ⦋n⦌) (v : ⦋n⦌ ⟶ p), u ≫ v = α) ↔ (imSet α).card ≤ n + 1 := by
  constructor
  · rintro ⟨u, v, rfl⟩
    have hsub : imSet (u ≫ v) ⊆ Finset.univ.image v.toOrderHom := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      exact Finset.mem_image_of_mem _ (Finset.mem_univ (u.toOrderHom j))
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_image_le).trans (by rw [Finset.card_fin]))
  · intro hle
    have hr : imRank α ≤ n := by
      have := imSet_card_eq α
      omega
    let ι : ⦋imRank α⦌ ⟶ ⦋n⦌ :=
      SimplexCategory.Hom.mk ⟨fun i => ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.add_le_add_right hr 1)⟩,
        fun _ _ h => h⟩
    let ρ : ⦋n⦌ ⟶ ⦋imRank α⦌ :=
      SimplexCategory.Hom.mk
        ⟨fun j => ⟨min j.1 (imRank α), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩,
         fun _ _ h => Fin.mk_le_mk.mpr (min_le_min_right _ h)⟩
    refine ⟨epiMonoEpi α ≫ ι, ρ ≫ epiMonoMono α, ?_⟩
    have hιρ : ι ≫ ρ = 𝟙 ⦋imRank α⦌ := by
      apply simplex_hom_ext
      intro i
      apply Fin.ext
      change min i.1 (imRank α) = i.1
      exact Nat.min_eq_left (Nat.le_of_lt_succ i.2)
    rw [Category.assoc, ← Category.assoc ι ρ, hιρ, Category.id_comp, epiMono_fac]

lemma skDelta_iff_imRank_le {n : ℕ} {m p : SimplexCategory} (α : m ⟶ p) :
    (∃ (u : m ⟶ ⦋n⦌) (v : ⦋n⦌ ⟶ p), u ≫ v = α) ↔ imRank α ≤ n := by
  rw [skDelta_iff_card_le, imSet_card_eq]
  omega

lemma skDelta_succ_self_iff_boundary {n : ℕ} {m : SimplexCategoryᵒᵖ}
    (α : m.unop ⟶ ⦋n + 1⦌) :
    (∃ (u : m.unop ⟶ ⦋n⦌) (v : ⦋n⦌ ⟶ ⦋n + 1⦌), u ≫ v = α) ↔
      stdSimplex.objEquiv.symm α ∈ (∂Δ[n + 1]).obj m := by
  rw [skDelta_iff_card_le]
  change (imSet α).card ≤ n + 1 ↔
    ¬ Function.Surjective (stdSimplex.asOrderHom (stdSimplex.objEquiv.symm α))
  have hsurj : Function.Surjective (stdSimplex.asOrderHom (stdSimplex.objEquiv.symm α)) ↔
      Function.Surjective α.toOrderHom := by
    constructor <;> intro h y <;> rcases h y with ⟨x, hx⟩ <;> refine ⟨x, ?_⟩
    · rw [← stdSimplex_asOrderHom_symm α x]; exact hx
    · rw [stdSimplex_asOrderHom_symm α x]; exact hx
  refine Iff.trans ?_ (not_congr hsurj.symm)
  constructor
  · intro hle hsu
    have huniv : imSet α = Finset.univ := by
      ext y
      simp only [imSet, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      exact hsu y
    have hcard : (imSet α).card = n + 2 := by rw [huniv, Finset.card_fin]
    omega
  · intro hnsu
    have hlt : (imSet α).card < (Finset.univ : Finset (Fin (⦋n + 1⦌.len + 1))).card := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_univ_iff]
      intro huniv
      apply hnsu
      intro y
      have hy : y ∈ imSet α := by rw [huniv]; exact Finset.mem_univ y
      rcases Finset.mem_image.mp hy with ⟨x, _, hx⟩
      exact ⟨x, hx⟩
    have hcard : (Finset.univ : Finset (Fin (⦋n + 1⦌.len + 1))).card = n + 2 := by
      rw [Finset.card_fin]
    omega

lemma mem_skDelta_of_le {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) {m p : SimplexCategory} {α : m ⟶ p}
    (hα : ∃ (u : m ⟶ ⦋n₁⦌) (v : ⦋n₁⦌ ⟶ p), u ≫ v = α) :
    ∃ (u : m ⟶ ⦋n₂⦌) (v : ⦋n₂⦌ ⟶ p), u ≫ v = α := by
  rw [skDelta_iff_imRank_le] at hα ⊢
  omega

lemma mem_skDelta_self {n : ℕ} {m : SimplexCategory} (α : m ⟶ ⦋n⦌) :
    ∃ (u : m ⟶ ⦋n⦌) (v : ⦋n⦌ ⟶ ⦋n⦌), u ≫ v = α :=
  ⟨α, 𝟙 ⦋n⦌, Category.comp_id α⟩

/-! ### Part 2: Anodyne Lifting, `totProj` Kan Fibration, and `KanComplex (totObj Y n)` -/

lemma isKanFibration_iff_J_rlp {X Y : SSet.{0}} (f : X ⟶ Y) :
    IsKanFibration f ↔ SSet.modelCategoryQuillen.J.rlp f := by
  constructor
  · intro hf A B i hi
    simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff,
      MorphismProperty.ofHoms_iff] at hi
    rcases hi with ⟨n, k, h⟩
    cases h
    exact hf n k
  · intro hf n k
    apply hf
    simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff,
      MorphismProperty.ofHoms_iff]
    exact ⟨n, k, rfl⟩

lemma hasLiftingProperty_of_anodyne {A B X Y : SSet.{0}} {i : A ⟶ B} {f : X ⟶ Y}
    (hi : SSet.anodyneExtensions i) (hf : IsKanFibration f) :
    HasLiftingProperty i f := by
  rw [SSet.anodyneExtensions_eq_llp_rlp] at hi
  exact hi f ((isKanFibration_iff_J_rlp f).mp hf)

lemma kanComplex_of_hornFilling {X : SSet.{0}}
    (h : ∀ {n : ℕ} {i : Fin (n + 2)} (σ₀ : Λ[n + 1, i].toSSet ⟶ X),
      ∃ σ, σ₀ = Λ[n + 1, i].ι ≫ σ) : KanComplex X := by
  rw [KanComplex, HomotopicalAlgebra.isFibrant_iff, SSet.modelCategoryQuillen.fibration_iff,
    ← isKanFibration_iff_J_rlp]
  intro n i
  constructor
  intro top _ _
  obtain ⟨σ, hσ⟩ := h top
  exact ⟨⟨σ, hσ.symm, Limits.terminal.hom_ext _ _⟩⟩

lemma kanComplex_of_kanFibration {E B : SSet.{0}} (p : E ⟶ B)
    (hp : IsKanFibration p) [KanComplex B] : KanComplex E := by
  apply kanComplex_of_hornFilling
  intro n i σ₀
  obtain ⟨β, hβ⟩ := KanComplex.hornFilling (σ₀ ≫ p)
  have : HasLiftingProperty (Λ[n + 1, i].ι) p := hp n i
  have hsq : CommSq σ₀ (Λ[n + 1, i].ι) p β := ⟨hβ⟩
  exact ⟨hsq.lift, hsq.fac_left.symm⟩

lemma kanComplex_of_iso {A B : SSet.{0}} (e : A ≅ B) [KanComplex A] : KanComplex B := by
  apply kanComplex_of_hornFilling
  intro n i σ₀
  obtain ⟨σ, hσ⟩ := KanComplex.hornFilling (σ₀ ≫ e.inv)
  refine ⟨σ ≫ e.hom, ?_⟩
  rw [← Category.assoc, ← hσ, Category.assoc, e.inv_hom_id, Category.comp_id]

lemma isKanFibration_to_subsingleton {X B : SSet.{0}} (f : X ⟶ B)
    (hB : ∀ m, Subsingleton (B.obj m)) [KanComplex X] : IsKanFibration f := by
  intro n i
  constructor
  intro top _ _
  obtain ⟨σ, hσ⟩ := KanComplex.hornFilling top
  refine ⟨⟨σ, hσ.symm, sset_hom_ext fun m _ => Subsingleton.elim _ _⟩⟩

lemma kanComplex_of_kanFibration_to_subsingleton {X B : SSet.{0}} (f : X ⟶ B)
    (hf : IsKanFibration f) (hB : ∀ m, Subsingleton (B.obj m)) (hb : ∀ m, Nonempty (B.obj m)) :
    KanComplex X := by
  apply kanComplex_of_hornFilling
  intro n i σ₀
  let bot : Δ[n + 1] ⟶ B :=
    { app := fun m => TypeCat.ofHom fun _ => Classical.choice (hb m)
      naturality := fun _ _ _ => ConcreteCategory.hom_ext (C := Type) _ _ fun _ =>
        Subsingleton.elim _ _ }
  have : HasLiftingProperty (Λ[n + 1, i].ι) f := hf n i
  have hsq : CommSq σ₀ (Λ[n + 1, i].ι) f bot :=
    ⟨sset_hom_ext fun _ _ => Subsingleton.elim _ _⟩
  exact ⟨hsq.lift, hsq.fac_left.symm⟩

/-- Inclusion `skDeltaProd n q ⟶ skDeltaProd (n + 1) q`. -/
def skDeltaProdIncl (n : ℕ) (q : SimplexCategory) :
    skDeltaProd n q ⟶ skDeltaProd (n + 1) q where
  app p :=
    { app := fun m => TypeCat.ofHom fun (x : SkDeltaSimplex n p m × (m.unop ⟶ q)) =>
        (⟨x.1.1, mem_skDelta_of_le (Nat.le_succ n) x.1.2⟩, x.2)
      naturality := fun _ _ _ => ConcreteCategory.hom_ext (C := Type) _ _ fun _ => rfl }
  naturality _ _ _ := NatTrans.ext (funext fun _ =>
    ConcreteCategory.hom_ext (C := Type) _ _ fun _ => rfl)

/-- Tower projection `totObj Y (n + 1) ⟶ totObj Y n`. -/
def totProj (Y : CosimplicialObject SSet.{0}) (n : ℕ) :
    totObj Y (n + 1) ⟶ totObj Y n where
  app q := TypeCat.ofHom fun f => skDeltaProdIncl n q.unop ≫ f
  naturality _ _ _ := ConcreteCategory.hom_ext (C := Type) _ _ fun _ =>
    cosimp_hom_ext fun _ _ _ => rfl

/-- Isomorphism `totObj Y 0 ≅ Y.obj ⦋0⦌`. -/
noncomputable def totZeroIso (Y : CosimplicialObject SSet.{0}) :
    totObj Y 0 ≅ Y.obj ⦋0⦌ where
  hom :=
    { app := fun q => TypeCat.ofHom fun f =>
        ((f.app ⦋0⦌).app q) (⟨const0 q.unop, mem_skDelta_self _⟩, 𝟙 q.unop)
      naturality := fun q₁ q₂ θ => ConcreteCategory.hom_ext (C := Type) _ _ fun f => by
        refine Eq.trans ?_ (sset_nat (f.app ⦋0⦌) θ
          (⟨const0 q₁.unop, mem_skDelta_self _⟩, 𝟙 q₁.unop))
        exact congrArg ((f.app ⦋0⦌).app q₂)
          (Prod.ext (Subtype.ext (eq_const0 _).symm)
            (by change 𝟙 q₂.unop ≫ θ.unop = θ.unop ≫ 𝟙 q₁.unop; simp)) }
  inv :=
    { app := fun q => TypeCat.ofHom fun y =>
        { app := fun p =>
            { app := fun m => TypeCat.ofHom fun (x : SkDeltaSimplex 0 p m × (m.unop ⟶ q.unop)) =>
                let v : ⦋0⦌ ⟶ p := SimplexCategory.Hom.mk
                  ⟨fun _ => x.1.1.toOrderHom 0, fun _ _ _ => le_refl _⟩
                ((Y.map v).app m) ((Y.obj ⦋0⦌).map (op x.2) y)
              naturality := fun m₁ m₂ g => ConcreteCategory.hom_ext (C := Type) _ _
                fun (x : SkDeltaSimplex 0 p m₁ × (m₁.unop ⟶ q.unop)) => by
                  let v₁ : ⦋0⦌ ⟶ p := SimplexCategory.Hom.mk
                    ⟨fun _ => x.1.1.toOrderHom 0, fun _ _ _ => le_refl _⟩
                  let v₂ : ⦋0⦌ ⟶ p := SimplexCategory.Hom.mk
                    ⟨fun _ => (g.unop ≫ x.1.1).toOrderHom 0, fun _ _ _ => le_refl _⟩
                  have hv : v₂ = v₁ := by
                    rcases x.1.2 with ⟨u, v, huv⟩
                    apply simplex_hom_ext
                    intro _
                    change (g.unop ≫ x.1.1).toOrderHom 0 = x.1.1.toOrderHom 0
                    rw [← huv]
                    exact congrArg v.toOrderHom (fin_zero_eq _ _)
                  change ((Y.map v₂).app m₂) ((Y.obj ⦋0⦌).map (op (g.unop ≫ x.2)) y) =
                    (Y.obj p).map g (((Y.map v₁).app m₁) ((Y.obj ⦋0⦌).map (op x.2) y))
                  rw [hv]
                  refine Eq.trans ?_ (sset_nat (Y.map v₁) g ((Y.obj ⦋0⦌).map (op x.2) y))
                  congr 1
                  exact sset_map_comp (op x.2) g y }
          naturality := fun p₁ p₂ φ => sset_hom_ext fun m
              (x : SkDeltaSimplex 0 p₁ m × (m.unop ⟶ q.unop)) => by
            let v₁ : ⦋0⦌ ⟶ p₁ := SimplexCategory.Hom.mk
              ⟨fun _ => x.1.1.toOrderHom 0, fun _ _ _ => le_refl _⟩
            let v₂ : ⦋0⦌ ⟶ p₂ := SimplexCategory.Hom.mk
              ⟨fun _ => (x.1.1 ≫ φ).toOrderHom 0, fun _ _ _ => le_refl _⟩
            have hv : v₂ = v₁ ≫ φ := simplex_hom_ext fun _ => rfl
            change ((Y.map v₂).app m) ((Y.obj ⦋0⦌).map (op x.2) y) =
              ((Y.map φ).app m) (((Y.map v₁).app m) ((Y.obj ⦋0⦌).map (op x.2) y))
            rw [hv]
            exact cosimp_map_comp v₁ φ m _ }
      naturality := fun q₁ q₂ θ => ConcreteCategory.hom_ext (C := Type) _ _ fun y =>
        cosimp_hom_ext fun p m (x : SkDeltaSimplex 0 p m × (m.unop ⟶ q₂.unop)) => by
          let v : ⦋0⦌ ⟶ p := SimplexCategory.Hom.mk
            ⟨fun _ => x.1.1.toOrderHom 0, fun _ _ _ => le_refl _⟩
          change ((Y.map v).app m) ((Y.obj ⦋0⦌).map (op x.2) ((Y.obj ⦋0⦌).map θ y)) =
            ((Y.map v).app m) ((Y.obj ⦋0⦌).map (op (x.2 ≫ θ.unop)) y)
          congr 1
          exact (sset_map_comp θ (op x.2) y).symm }
  hom_inv_id := sset_hom_ext fun q f => cosimp_hom_ext fun p m
      (x : SkDeltaSimplex 0 p m × (m.unop ⟶ q.unop)) => by
    let v : ⦋0⦌ ⟶ p := SimplexCategory.Hom.mk
      ⟨fun _ => x.1.1.toOrderHom 0, fun _ _ _ => le_refl _⟩
    change ((Y.map v).app m) ((Y.obj ⦋0⦌).map (op x.2)
      (((f.app ⦋0⦌).app q) (⟨const0 q.unop, mem_skDelta_self _⟩, 𝟙 q.unop))) =
      ((f.app p).app m) x
    have h1 := (sset_nat (f.app ⦋0⦌) (op x.2)
      (⟨const0 q.unop, mem_skDelta_self _⟩, 𝟙 q.unop)).symm
    have h2 := (cosimp_nat f v m
      ((skDeltaProdObj 0 q.unop ⦋0⦌).map (op x.2)
        (⟨const0 q.unop, mem_skDelta_self _⟩, 𝟙 q.unop))).symm
    refine Eq.trans (congrArg ((Y.map v).app m) h1) (Eq.trans h2 ?_)
    congr 1
    refine Prod.ext (Subtype.ext ?_) ?_
    · rcases x.1.2 with ⟨u, v', hv'⟩
      apply simplex_hom_ext
      intro j
      change x.1.1.toOrderHom 0 = x.1.1.toOrderHom j
      rw [← hv']
      exact congrArg v'.toOrderHom (fin_zero_eq _ _)
    · exact Category.comp_id x.2
  inv_hom_id := sset_hom_ext fun q y => by
    let v : ⦋0⦌ ⟶ ⦋0⦌ := SimplexCategory.Hom.mk
      ⟨fun _ => (const0 q.unop).toOrderHom 0, fun _ _ _ => le_refl _⟩
    have hv : v = 𝟙 ⦋0⦌ := simplex_hom_ext fun _ => fin_zero_eq _ _
    change ((Y.map v).app q) ((Y.obj ⦋0⦌).map (op (𝟙 q.unop)) y) = y
    rw [hv, cosimp_map_id]
    have hid : op (𝟙 q.unop) = 𝟙 q := rfl
    rw [hid, sset_map_id]

lemma kanComplex_totObj_zero {Y : CosimplicialObject SSet.{0}} (hY : IsReedyFibrant Y) :
    KanComplex (totObj Y 0) := by
  have hsub : ∀ m, Subsingleton ((matchingObj Y 0).obj m) := fun m =>
    ⟨fun a b => Subtype.ext (funext fun k => funext fun hk => (Nat.not_lt_zero k hk).elim)⟩
  have hne : ∀ m, Nonempty ((matchingObj Y 0).obj m) := fun m =>
    ⟨⟨fun k hk => (Nat.not_lt_zero k hk).elim, fun k₁ _ hk₁ => (Nat.not_lt_zero k₁ hk₁).elim⟩⟩
  have : KanComplex (Y.obj ⦋0⦌) :=
    kanComplex_of_kanFibration_to_subsingleton (matchingMap Y 0) (hY 0) hsub hne
  exact kanComplex_of_iso (totZeroIso Y).symm

/-- Key Bousfield–Kan theorem: `totProj Y n` is a Kan fibration whenever `Y` is Reedy fibrant. -/
lemma isKanFibration_totProj {Y : CosimplicialObject SSet.{0}} (hY : IsReedyFibrant Y) (n : ℕ) :
    IsKanFibration (totProj Y n) := by
  classical
  intro k i
  constructor
  intro top bot hcomm
  let B : skDeltaProd n ⦋k + 1⦌ ⟶ Y := yonedaEquiv bot
  -- Bottom map `uBot : Δ[k + 1] ⊗ Δ[n + 1] ⟶ matchingObj Y (n + 1)`
  let uBot : Δ[k + 1] ⊗ Δ[n + 1] ⟶ matchingObj Y (n + 1) :=
    { app := fun m => TypeCat.ofHom fun x =>
        ⟨fun r hr σ _ =>
          ((B.app ⦋r⦌).app m)
            (⟨stdSimplex.objEquiv x.2 ≫ σ,
              mem_skDelta_of_le (Nat.le_of_lt_succ hr) (mem_skDelta_self _)⟩,
             stdSimplex.objEquiv x.1),
         fun r₁ r₂ hr₁ hr₂ σ₁ _ τ _ => by
          refine Eq.trans (cosimp_nat B τ m
            (⟨stdSimplex.objEquiv x.2 ≫ σ₁,
              mem_skDelta_of_le (Nat.le_of_lt_succ hr₁) (mem_skDelta_self _)⟩,
             stdSimplex.objEquiv x.1)).symm ?_
          congr 1⟩
      naturality := fun m₁ m₂ f => ConcreteCategory.hom_ext (C := Type) _ _ fun x => by
        apply Subtype.ext
        funext r hr σ hσ
        refine Eq.trans ?_ (sset_nat (B.app ⦋r⦌) f
          (⟨stdSimplex.objEquiv x.2 ≫ σ,
            mem_skDelta_of_le (Nat.le_of_lt_succ hr) (mem_skDelta_self _)⟩,
           stdSimplex.objEquiv x.1))
        congr 1 }
  -- Helper: agreement between `top` and `B` on `skDelta n`
  have htop_B : ∀ (m : SimplexCategoryᵒᵖ) (p : SimplexCategory)
      (β : Δ[k + 1].obj m) (hβ : β ∈ Λ[k + 1, i].obj m)
      (α : SkDeltaSimplex n p m),
      (((top.app m ⟨β, hβ⟩).app p).app m)
        (⟨α.1, mem_skDelta_of_le (Nat.le_succ n) α.2⟩, 𝟙 m.unop) =
      ((B.app p).app m) (α, stdSimplex.objEquiv β) := by
    intro m p β hβ α
    have hcb : skDeltaProdIncl n m.unop ≫ top.app m ⟨β, hβ⟩ = bot.app m β :=
      congrArg (fun g => (ConcreteCategory.hom (g.app m)).toFun ⟨β, hβ⟩) hcomm.w
    have hbot : bot.app m β = (totObj Y n).map (op (stdSimplex.objEquiv β)) B := by
      have h1 : Δ[k + 1].map (op (stdSimplex.objEquiv β))
          (stdSimplex.objEquiv.symm (𝟙 ⦋k + 1⦌)) = β := by
        simp [stdSimplex.map_apply]
      rw [← h1, sset_nat bot (op (stdSimplex.objEquiv β))]
      rfl
    rw [hbot] at hcb
    have happ := congrArg (fun g => (ConcreteCategory.hom ((g.app p).app m)).toFun
      (α, 𝟙 m.unop)) hcb
    change (((top.app m ⟨β, hβ⟩).app p).app m)
      (⟨α.1, mem_skDelta_of_le (Nat.le_succ n) α.2⟩, 𝟙 m.unop) =
      ((B.app p).app m) (α, 𝟙 m.unop ≫ stdSimplex.objEquiv β) at happ
    rwa [Category.id_comp] at happ
  -- Top map `uTop : (Λ[k + 1, i].unionProd ∂Δ[n + 1]).toSSet ⟶ Y.obj ⦋n + 1⦌`
  let evalTop : ∀ (m : SimplexCategoryᵒᵖ),
      (Λ[k + 1, i].unionProd ∂Δ[n + 1]).obj m → (Y.obj ⦋n + 1⦌).obj m :=
    fun m x =>
      if hα : x.1.2 ∈ (∂Δ[n + 1]).obj m then
        ((B.app ⦋n + 1⦌).app m)
          (⟨stdSimplex.objEquiv x.1.2,
            (skDelta_succ_self_iff_boundary (stdSimplex.objEquiv x.1.2)).mpr
              (by rwa [Equiv.symm_apply_apply])⟩,
           stdSimplex.objEquiv x.1.1)
      else
        let hβ : x.1.1 ∈ Λ[k + 1, i].obj m :=
          ((Subcomplex.mem_unionProd_iff _ _ _).mp x.2).resolve_left hα
        (((top.app m ⟨x.1.1, hβ⟩).app ⦋n + 1⦌).app m)
          (⟨stdSimplex.objEquiv x.1.2, mem_skDelta_self _⟩, 𝟙 m.unop)
  have hevalTop_horn : ∀ (m : SimplexCategoryᵒᵖ)
      (x : (Λ[k + 1, i].unionProd ∂Δ[n + 1]).obj m)
      (hβ : x.1.1 ∈ Λ[k + 1, i].obj m),
      evalTop m x =
        (((top.app m ⟨x.1.1, hβ⟩).app ⦋n + 1⦌).app m)
          (⟨stdSimplex.objEquiv x.1.2, mem_skDelta_self _⟩, 𝟙 m.unop) := by
    intro m x hβ
    dsimp only [evalTop]
    by_cases hα : x.1.2 ∈ (∂Δ[n + 1]).obj m
    · rw [dif_pos hα]
      exact (htop_B m ⦋n + 1⦌ x.1.1 hβ
        ⟨stdSimplex.objEquiv x.1.2,
          (skDelta_succ_self_iff_boundary _).mpr (by rwa [Equiv.symm_apply_apply])⟩).symm
    · rw [dif_neg hα]
  let uTop : (Λ[k + 1, i].unionProd ∂Δ[n + 1]).toSSet ⟶ Y.obj ⦋n + 1⦌ :=
    { app := fun m => TypeCat.ofHom (evalTop m)
      naturality := fun m₁ m₂ f => ConcreteCategory.hom_ext (C := Type) _ _ fun x => by
        change evalTop m₂ ⟨(Δ[k + 1].map f x.1.1, Δ[n + 1].map f x.1.2), _⟩ =
          (Y.obj ⦋n + 1⦌).map f (evalTop m₁ x)
        by_cases hα₁ : x.1.2 ∈ (∂Δ[n + 1]).obj m₁
        · have hα₂ : Δ[n + 1].map f x.1.2 ∈ (∂Δ[n + 1]).obj m₂ := (∂Δ[n + 1]).map f hα₁
          dsimp only [evalTop]
          rw [dif_pos hα₁, dif_pos hα₂]
          refine Eq.trans ?_ (sset_nat (B.app ⦋n + 1⦌) f
            (⟨stdSimplex.objEquiv x.1.2,
              (skDelta_succ_self_iff_boundary (stdSimplex.objEquiv x.1.2)).mpr
                (by rwa [Equiv.symm_apply_apply])⟩,
             stdSimplex.objEquiv x.1.1))
          congr 1
        · have hβ₁ : x.1.1 ∈ Λ[k + 1, i].obj m₁ :=
            ((Subcomplex.mem_unionProd_iff _ _ _).mp x.2).resolve_left hα₁
          have hβ₂ : Δ[k + 1].map f x.1.1 ∈ Λ[k + 1, i].obj m₂ := (Λ[k + 1, i]).map f hβ₁
          rw [hevalTop_horn m₁ x hβ₁, hevalTop_horn m₂ _ hβ₂]
          have htnat : top.app m₂ ⟨Δ[k + 1].map f x.1.1, hβ₂⟩ =
              skDeltaProdMap (n + 1) f.unop ≫ top.app m₁ ⟨x.1.1, hβ₁⟩ :=
            sset_nat top f ⟨x.1.1, hβ₁⟩
          rw [htnat]
          refine Eq.trans ?_ (sset_nat ((top.app m₁ ⟨x.1.1, hβ₁⟩).app ⦋n + 1⦌) f
            (⟨stdSimplex.objEquiv x.1.2, mem_skDelta_self _⟩, 𝟙 m₁.unop))
          exact congrArg (((top.app m₁ ⟨x.1.1, hβ₁⟩).app ⦋n + 1⦌).app m₂)
            (Prod.ext
              (Subtype.ext (by
                change stdSimplex.objEquiv (Δ[n + 1].map f x.1.2) =
                  f.unop ≫ stdSimplex.objEquiv x.1.2
                simp [stdSimplex.map_apply]))
              (by change 𝟙 m₂.unop ≫ f.unop = f.unop ≫ 𝟙 m₁.unop; simp)) }
  -- Commutativity of `(uTop, uBot)` square
  have hsq : CommSq uTop (Λ[k + 1, i].unionProd ∂Δ[n + 1]).ι (matchingMap Y (n + 1)) uBot := by
    constructor
    apply sset_hom_ext
    intro m x
    apply Subtype.ext
    funext r hr σ hσ
    change ((Y.map σ).app m) (evalTop m x) =
      ((B.app ⦋r⦌).app m)
        (⟨stdSimplex.objEquiv x.1.2 ≫ σ,
          mem_skDelta_of_le (Nat.le_of_lt_succ hr) (mem_skDelta_self _)⟩,
         stdSimplex.objEquiv x.1.1)
    by_cases hα : x.1.2 ∈ (∂Δ[n + 1]).obj m
    · dsimp only [evalTop]
      rw [dif_pos hα]
      exact (cosimp_nat B σ m _).symm
    · have hβ : x.1.1 ∈ Λ[k + 1, i].obj m :=
        ((Subcomplex.mem_unionProd_iff _ _ _).mp x.2).resolve_left hα
      rw [hevalTop_horn m x hβ]
      refine Eq.trans (cosimp_nat (top.app m ⟨x.1.1, hβ⟩) σ m _).symm ?_
      exact htop_B m ⦋r⦌ x.1.1 hβ
        ⟨stdSimplex.objEquiv x.1.2 ≫ σ,
          mem_skDelta_of_le (Nat.le_of_lt_succ hr) (mem_skDelta_self _)⟩
  -- Obtain the lift `H : Δ[k + 1] ⊗ Δ[n + 1] ⟶ Y.obj ⦋n + 1⦌`
  have : HasLiftingProperty (Λ[k + 1, i].unionProd ∂Δ[n + 1]).ι (matchingMap Y (n + 1)) :=
    hasLiftingProperty_of_anodyne (SSet.prodStdSimplex.anodyneExtensions_unionProd_ι i (n + 1))
      (hY (n + 1))
  let H : Δ[k + 1] ⊗ Δ[n + 1] ⟶ Y.obj ⦋n + 1⦌ := hsq.lift
  have hH_left : (Λ[k + 1, i].unionProd ∂Δ[n + 1]).ι ≫ H = uTop := hsq.fac_left
  have hH_right : H ≫ matchingMap Y (n + 1) = uBot := hsq.fac_right
  -- Helper: compute `L` on any `x = (⟨α, hα⟩, β)`
  let evalL : ∀ (p : SimplexCategory) (m : SimplexCategoryᵒᵖ),
      SkDeltaSimplex (n + 1) p m × (m.unop ⟶ ⦋k + 1⦌) → (Y.obj p).obj m :=
    fun p m x =>
      if h : ∃ (u : m.unop ⟶ ⦋n⦌) (v : ⦋n⦌ ⟶ p), u ≫ v = x.1.1 then
        ((B.app p).app m) (⟨x.1.1, h⟩, x.2)
      else
        have hr : imRank x.1.1 = n + 1 := by
          have h1 := (skDelta_iff_imRank_le x.1.1).mp x.1.2
          have h2 : ¬ imRank x.1.1 ≤ n := fun hle => h ((skDelta_iff_imRank_le x.1.1).mpr hle)
          omega
        let u : m.unop ⟶ ⦋n + 1⦌ := epiMonoEpi x.1.1 ≫ eqToHom (congrArg SimplexCategory.mk hr)
        let v : ⦋n + 1⦌ ⟶ p := eqToHom (congrArg SimplexCategory.mk hr.symm) ≫ epiMonoMono x.1.1
        ((Y.map v).app m)
          (H.app m (stdSimplex.objEquiv.symm x.2, stdSimplex.objEquiv.symm u))
  -- Key uniqueness helper for `evalL` on non-sk_n simplices
  have hevalL_eq : ∀ (p : SimplexCategory) (m : SimplexCategoryᵒᵖ)
      (α : SkDeltaSimplex (n + 1) p m) (β : m.unop ⟶ ⦋k + 1⦌)
      (h : ¬ ∃ (u : m.unop ⟶ ⦋n⦌) (v : ⦋n⦌ ⟶ p), u ≫ v = α.1)
      (u : m.unop ⟶ ⦋n + 1⦌) (v : ⦋n + 1⦌ ⟶ p)
      (hu : Function.Surjective u.toOrderHom) (hv : Function.Injective v.toOrderHom)
      (huv : u ≫ v = α.1),
      evalL p m (α, β) =
        ((Y.map v).app m) (H.app m (stdSimplex.objEquiv.symm β, stdSimplex.objEquiv.symm u)) := by
    intro p m α β h u v hu hv huv
    have hr : imRank α.1 = n + 1 := by
      have h1 := (skDelta_iff_imRank_le α.1).mp α.2
      have h2 : ¬ imRank α.1 ≤ n := fun hle => h ((skDelta_iff_imRank_le α.1).mpr hle)
      omega
    obtain ⟨hu_eq, hv_eq⟩ := epiMono_unique hr u v hu hv huv
    dsimp only [evalL]
    rw [dif_neg h, ← hu_eq, ← hv_eq]
  -- Build `L : skDeltaProd (n + 1) ⦋k + 1⦌ ⟶ Y`
  let L : skDeltaProd (n + 1) ⦋k + 1⦌ ⟶ Y :=
    { app := fun p =>
        { app := fun m => TypeCat.ofHom (evalL p m)
          naturality := fun m₁ m₂ f => ConcreteCategory.hom_ext (C := Type) _ _
            fun (x : SkDeltaSimplex (n + 1) p m₁ × (m₁.unop ⟶ ⦋k + 1⦌)) => by
              by_cases h₁ : ∃ (u : m₁.unop ⟶ ⦋n⦌) (v : ⦋n⦌ ⟶ p), u ≫ v = x.1.1
              · have h₂ : ∃ (u : m₂.unop ⟶ ⦋n⦌) (v : ⦋n⦌ ⟶ p), u ≫ v = f.unop ≫ x.1.1 := by
                  rcases h₁ with ⟨u, v, huv⟩
                  exact ⟨f.unop ≫ u, v, by rw [Category.assoc, huv]⟩
                change evalL p m₂ (⟨f.unop ≫ x.1.1, _⟩, f.unop ≫ x.2) =
                  (Y.obj p).map f (evalL p m₁ x)
                dsimp only [evalL]
                rw [dif_pos h₁, dif_pos h₂]
                exact sset_nat (B.app p) f (⟨x.1.1, h₁⟩, x.2)
              · have hr₁ : imRank x.1.1 = n + 1 := by
                  have ha := (skDelta_iff_imRank_le x.1.1).mp x.1.2
                  have hb : ¬ imRank x.1.1 ≤ n :=
                    fun hle => h₁ ((skDelta_iff_imRank_le x.1.1).mpr hle)
                  omega
                let u₁ : m₁.unop ⟶ ⦋n + 1⦌ :=
                  epiMonoEpi x.1.1 ≫ eqToHom (congrArg SimplexCategory.mk hr₁)
                let v₁ : ⦋n + 1⦌ ⟶ p :=
                  eqToHom (congrArg SimplexCategory.mk hr₁.symm) ≫ epiMonoMono x.1.1
                have hv₁_inj : Function.Injective v₁.toOrderHom := by
                  intro a b hab
                  have := epiMonoMono_inj x.1.1 hab
                  have h2 : eqToHom (congrArg SimplexCategory.mk hr₁.symm) ≫
                      eqToHom (congrArg SimplexCategory.mk hr₁) = 𝟙 ⦋n + 1⦌ := by simp
                  have h3 := congrArg (fun g => g.toOrderHom a) h2
                  have h4 := congrArg (fun g => g.toOrderHom b) h2
                  change (eqToHom (congrArg SimplexCategory.mk hr₁)).toOrderHom
                      ((eqToHom (congrArg SimplexCategory.mk hr₁.symm)).toOrderHom a) = a at h3
                  change (eqToHom (congrArg SimplexCategory.mk hr₁)).toOrderHom
                      ((eqToHom (congrArg SimplexCategory.mk hr₁.symm)).toOrderHom b) = b at h4
                  rw [← h3, ← h4, this]
                have huv₁ : u₁ ≫ v₁ = x.1.1 := by
                  dsimp only [u₁, v₁]
                  rw [Category.assoc, ← Category.assoc (eqToHom _), eqToHom_trans,
                    eqToHom_refl, Category.id_comp, epiMono_fac]
                have hrhs : (Y.obj p).map f (evalL p m₁ x) =
                    ((Y.map v₁).app m₂) (H.app m₂
                      (stdSimplex.objEquiv.symm (f.unop ≫ x.2),
                       stdSimplex.objEquiv.symm (f.unop ≫ u₁))) := by
                  dsimp only [evalL]
                  rw [dif_neg h₁]
                  refine Eq.trans (sset_nat (Y.map v₁) f _).symm ?_
                  congr 1
                  refine Eq.trans (sset_nat H f _).symm ?_
                  congr 1
                change evalL p m₂ (⟨f.unop ≫ x.1.1, _⟩, f.unop ≫ x.2) =
                  (Y.obj p).map f (evalL p m₁ x)
                rw [hrhs]
                by_cases h₂ : ∃ (u : m₂.unop ⟶ ⦋n⦌) (v : ⦋n⦌ ⟶ p), u ≫ v = f.unop ≫ x.1.1
                · have hfu_bdry : stdSimplex.objEquiv.symm (f.unop ≫ u₁) ∈ (∂Δ[n + 1]).obj m₂ := by
                    rw [← skDelta_succ_self_iff_boundary]
                    rw [skDelta_iff_card_le] at h₂ ⊢
                    have hcard_eq : (imSet (f.unop ≫ u₁)).card = (imSet (f.unop ≫ x.1.1)).card := by
                      have h1 : imSet (f.unop ≫ x.1.1) =
                          (imSet (f.unop ≫ u₁)).image v₁.toOrderHom := by
                        ext y
                        simp only [imSet, Finset.mem_image, Finset.mem_univ, true_and]
                        rw [← huv₁]
                        constructor
                        · rintro ⟨j, rfl⟩; exact ⟨(f.unop ≫ u₁).toOrderHom j, ⟨j, rfl⟩, rfl⟩
                        · rintro ⟨z, ⟨j, rfl⟩, rfl⟩; exact ⟨j, rfl⟩
                      rw [h1, Finset.card_image_of_injective _ hv₁_inj]
                    rw [hcard_eq]
                    exact h₂
                  have hmem : (stdSimplex.objEquiv.symm (f.unop ≫ x.2),
                      stdSimplex.objEquiv.symm (f.unop ≫ u₁)) ∈
                      (Λ[k + 1, i].unionProd ∂Δ[n + 1]).obj m₂ :=
                    (Subcomplex.mem_unionProd_iff _ _ _).mpr (Or.inl hfu_bdry)
                  have hH : H.app m₂ (stdSimplex.objEquiv.symm (f.unop ≫ x.2),
                      stdSimplex.objEquiv.{0}.symm (f.unop ≫ u₁)) =
                      evalTop m₂ ⟨_, hmem⟩ :=
                    congrArg (fun g => (ConcreteCategory.hom (g.app m₂)).toFun ⟨_, hmem⟩) hH_left
                  rw [hH]
                  dsimp only [evalTop, evalL]
                  rw [dif_pos hfu_bdry, dif_pos h₂]
                  refine Eq.trans ?_ (cosimp_nat B v₁ m₂ _)
                  exact congrArg ((B.app p).app m₂)
                    (Prod.ext
                      (Subtype.ext (by
                        change f.unop ≫ x.1.1 =
                          stdSimplex.objEquiv.{0}
                            (stdSimplex.objEquiv.{0}.symm (f.unop ≫ u₁)) ≫ v₁
                        rw [Equiv.apply_symm_apply, Category.assoc, huv₁]))
                      (by
                        change f.unop ≫ x.2 =
                          stdSimplex.objEquiv.{0} (stdSimplex.objEquiv.{0}.symm (f.unop ≫ x.2))
                        exact (Equiv.apply_symm_apply stdSimplex.objEquiv.{0} _).symm))
                · have hfu_surj : Function.Surjective (f.unop ≫ u₁).toOrderHom := by
                    have hnb : ¬ stdSimplex.objEquiv.{0}.symm (f.unop ≫ u₁) ∈
                        (∂Δ[n + 1] : (Δ[n + 1] : SSet.{0}).Subcomplex).obj m₂ := by
                      intro hbd
                      apply h₂
                      obtain ⟨a, b, hab⟩ := (skDelta_succ_self_iff_boundary _).mpr hbd
                      exact ⟨a, b ≫ v₁, by rw [← Category.assoc, hab, Category.assoc, huv₁]⟩
                    intro y
                    by_contra hny
                    apply hnb
                    change ¬ Function.Surjective
                      (stdSimplex.asOrderHom (stdSimplex.objEquiv.{0}.symm (f.unop ≫ u₁)))
                    intro hsu
                    rcases hsu y with ⟨z, hz⟩
                    exact hny ⟨z, (stdSimplex_asOrderHom_symm (f.unop ≫ u₁) z).symm.trans hz⟩
                  exact hevalL_eq p m₂ ⟨f.unop ≫ x.1.1, _⟩ (f.unop ≫ x.2) h₂
                    (f.unop ≫ u₁) v₁ hfu_surj hv₁_inj (by rw [Category.assoc, huv₁]) }
      naturality := fun p₁ p₂ φ => sset_hom_ext fun m
          (x : SkDeltaSimplex (n + 1) p₁ m × (m.unop ⟶ ⦋k + 1⦌)) => by
        by_cases h₁ : ∃ (u : m.unop ⟶ ⦋n⦌) (v : ⦋n⦌ ⟶ p₁), u ≫ v = x.1.1
        · have h₂ : ∃ (u : m.unop ⟶ ⦋n⦌) (v : ⦋n⦌ ⟶ p₂), u ≫ v = x.1.1 ≫ φ := by
            rcases h₁ with ⟨u, v, huv⟩
            exact ⟨u, v ≫ φ, by rw [← Category.assoc, huv]⟩
          change evalL p₂ m (⟨x.1.1 ≫ φ, _⟩, x.2) = (Y.map φ).app m (evalL p₁ m x)
          dsimp only [evalL]
          rw [dif_pos h₁, dif_pos h₂]
          exact cosimp_nat B φ m (⟨x.1.1, h₁⟩, x.2)
        · have hr₁ : imRank x.1.1 = n + 1 := by
            have ha := (skDelta_iff_imRank_le x.1.1).mp x.1.2
            have hb : ¬ imRank x.1.1 ≤ n :=
              fun hle => h₁ ((skDelta_iff_imRank_le x.1.1).mpr hle)
            omega
          let u₁ : m.unop ⟶ ⦋n + 1⦌ :=
            epiMonoEpi x.1.1 ≫ eqToHom (congrArg SimplexCategory.mk hr₁)
          let v₁ : ⦋n + 1⦌ ⟶ p₁ :=
            eqToHom (congrArg SimplexCategory.mk hr₁.symm) ≫ epiMonoMono x.1.1
          have hu₁_surj : Function.Surjective u₁.toOrderHom := by
            intro y
            let y' := (eqToHom (congrArg SimplexCategory.mk hr₁.symm)).toOrderHom y
            rcases epiMonoEpi_surj x.1.1 y' with ⟨j, hj⟩
            refine ⟨j, ?_⟩
            change (eqToHom (congrArg SimplexCategory.mk hr₁)).toOrderHom
              ((epiMonoEpi x.1.1).toOrderHom j) = y
            rw [hj]
            have h2 : eqToHom (congrArg SimplexCategory.mk hr₁.symm) ≫
                eqToHom (congrArg SimplexCategory.mk hr₁) = 𝟙 ⦋n + 1⦌ := by simp
            exact congrArg (fun g => g.toOrderHom y) h2
          have huv₁ : u₁ ≫ v₁ = x.1.1 := by
            dsimp only [u₁, v₁]
            rw [Category.assoc, ← Category.assoc (eqToHom _), eqToHom_trans,
              eqToHom_refl, Category.id_comp, epiMono_fac]
          have hrhs : (Y.map φ).app m (evalL p₁ m x) =
              ((Y.map (v₁ ≫ φ)).app m)
                (H.app m (stdSimplex.objEquiv.symm x.2, stdSimplex.objEquiv.symm u₁)) := by
            dsimp only [evalL]
            rw [dif_neg h₁]
            exact (cosimp_map_comp v₁ φ m _).symm
          change evalL p₂ m (⟨x.1.1 ≫ φ, _⟩, x.2) = (Y.map φ).app m (evalL p₁ m x)
          rw [hrhs]
          by_cases h₂ : ∃ (u : m.unop ⟶ ⦋n⦌) (v : ⦋n⦌ ⟶ p₂), u ≫ v = x.1.1 ≫ φ
          · let r := imRank (v₁ ≫ φ)
            let σ : ⦋n + 1⦌ ⟶ ⦋r⦌ := epiMonoEpi (v₁ ≫ φ)
            let w : ⦋r⦌ ⟶ p₂ := epiMonoMono (v₁ ≫ φ)
            have hσw : σ ≫ w = v₁ ≫ φ := epiMono_fac (v₁ ≫ φ)
            have hr_lt : r < n + 1 := by
              have hcard : (imSet (v₁ ≫ φ)).card = (imSet (x.1.1 ≫ φ)).card := by
                have h1 : imSet (x.1.1 ≫ φ) = imSet (v₁ ≫ φ) := by
                  ext y
                  simp only [imSet, Finset.mem_image, Finset.mem_univ, true_and]
                  rw [← huv₁, Category.assoc]
                  constructor
                  · rintro ⟨j, rfl⟩; exact ⟨u₁.toOrderHom j, rfl⟩
                  · rintro ⟨z, rfl⟩; rcases hu₁_surj z with ⟨j, rfl⟩; exact ⟨j, rfl⟩
                rw [h1]
              have hle := (skDelta_iff_card_le (x.1.1 ≫ φ)).mp h₂
              have hceq := imSet_card_eq (v₁ ≫ φ)
              change (imSet (v₁ ≫ φ)).card = r + 1 at hceq
              omega
            have hcomp : ((Y.map (v₁ ≫ φ)).app m)
                (H.app m (stdSimplex.objEquiv.{0}.symm x.2, stdSimplex.objEquiv.{0}.symm u₁)) =
                ((Y.map w).app m) (((Y.map σ).app m)
                  (H.app m (stdSimplex.objEquiv.{0}.symm x.2,
                    stdSimplex.objEquiv.{0}.symm u₁))) := by
              rw [← hσw]
              exact cosimp_map_comp σ w m _
            rw [hcomp]
            have hHr : ((Y.map σ).app m)
                (H.app m (stdSimplex.objEquiv.{0}.symm x.2, stdSimplex.objEquiv.{0}.symm u₁)) =
                ((B.app ⦋r⦌).app m)
                  (⟨stdSimplex.objEquiv.{0} (stdSimplex.objEquiv.{0}.symm u₁) ≫ σ,
                    mem_skDelta_of_le (Nat.le_of_lt_succ hr_lt) (mem_skDelta_self _)⟩,
                   stdSimplex.objEquiv.{0} (stdSimplex.objEquiv.{0}.symm x.2)) :=
              congrArg (fun g => ((ConcreteCategory.hom (g.app m)).toFun
                (stdSimplex.objEquiv.{0}.symm x.2, stdSimplex.objEquiv.{0}.symm u₁)).1 r hr_lt σ
                (epiMonoEpi_surj (v₁ ≫ φ))) hH_right
            rw [hHr]
            dsimp only [evalL]
            rw [dif_pos h₂]
            refine Eq.trans ?_ (cosimp_nat B w m _)
            exact congrArg ((B.app p₂).app m)
              (Prod.ext
                (Subtype.ext (by
                  change x.1.1 ≫ φ =
                    (stdSimplex.objEquiv.{0} (stdSimplex.objEquiv.{0}.symm u₁) ≫ σ) ≫ w
                  rw [Equiv.apply_symm_apply, Category.assoc, hσw, ← Category.assoc u₁ v₁, huv₁]))
                (by
                  change x.2 = stdSimplex.objEquiv.{0} (stdSimplex.objEquiv.{0}.symm x.2)
                  exact (Equiv.apply_symm_apply stdSimplex.objEquiv.{0} _).symm))
          · have hvφ_inj : Function.Injective (v₁ ≫ φ).toOrderHom := by
              by_contra hni
              apply h₂
              rw [skDelta_iff_card_le]
              have hlt : (imSet (v₁ ≫ φ)).card < n + 2 := by
                have hne : ∃ a b : Fin (⦋n + 1⦌.len + 1), a ≠ b ∧
                    (v₁ ≫ φ).toOrderHom a = (v₁ ≫ φ).toOrderHom b := by
                  by_contra h
                  apply hni
                  intro a b hab
                  by_contra hne'
                  exact h ⟨a, b, hne', hab⟩
                rcases hne with ⟨a, b, hab, heq⟩
                have hsub : imSet (v₁ ≫ φ) ⊆
                    (Finset.univ.erase b).image (v₁ ≫ φ).toOrderHom := by
                  intro y hy
                  rcases Finset.mem_image.mp hy with ⟨z, _, rfl⟩
                  by_cases hzb : z = b
                  · subst hzb
                    exact Finset.mem_image.mpr ⟨a, Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩,
                      heq⟩
                  · exact Finset.mem_image.mpr ⟨z, Finset.mem_erase.mpr ⟨hzb, Finset.mem_univ z⟩,
                      rfl⟩
                have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
                rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_fin] at hle
                change (imSet (v₁ ≫ φ)).card ≤ n + 2 - 1 at hle
                omega
              have hsub2 : imSet (x.1.1 ≫ φ) ⊆ imSet (v₁ ≫ φ) := by
                intro y hy
                rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
                rw [← huv₁, Category.assoc]
                exact Finset.mem_image_of_mem _ (Finset.mem_univ (u₁.toOrderHom j))
              exact (Finset.card_le_card hsub2).trans (Nat.le_of_lt_succ hlt)
            exact hevalL_eq p₂ m ⟨x.1.1 ≫ φ, _⟩ x.2 h₂ u₁ (v₁ ≫ φ) hu₁_surj hvφ_inj
              (by rw [← Category.assoc, huv₁]) }
  -- Package `L` as `liftHom : Δ[k + 1] ⟶ totObj Y (n + 1)`
  let liftHom : Δ[k + 1] ⟶ totObj Y (n + 1) := SSet.yonedaEquiv.symm L
  refine ⟨⟨liftHom, ?_, ?_⟩⟩
  · -- `Λ[k + 1, i].ι ≫ liftHom = top`
    apply sset_hom_ext
    intro m β
    apply cosimp_hom_ext
    intro p r (x : SkDeltaSimplex (n + 1) p r × (r.unop ⟶ m.unop))
    have hβ : β.1 ∈ Λ[k + 1, i].obj m := β.2
    have hlift_app : liftHom.app m β.1 = skDeltaProdMap (n + 1) (stdSimplex.objEquiv β.1) ≫ L :=
      sset_yoneda_symm_app (X := totObj Y (n + 1)) L β.1
    change ((liftHom.app m β.1).app p).app r x = (((top.app m β).app p).app r) x
    rw [hlift_app]
    change evalL p r (x.1, x.2 ≫ stdSimplex.objEquiv β.1) = (((top.app m β).app p).app r) x
    have hβr : Δ[k + 1].map (op x.2) β.1 ∈ Λ[k + 1, i].obj r := (Λ[k + 1, i]).map (op x.2) hβ
    have htop_r : (((top.app m β).app p).app r) x =
        (((top.app r ⟨Δ[k + 1].map (op x.2) β.1, hβr⟩).app p).app r) (x.1, 𝟙 r.unop) := by
      have htnat : top.app r ⟨Δ[k + 1].map (op x.2) β.1, hβr⟩ =
          skDeltaProdMap (n + 1) x.2 ≫ top.app m β :=
        sset_nat top (op x.2) β
      rw [htnat]
      change (((top.app m β).app p).app r) x =
        (((top.app m β).app p).app r) (x.1, 𝟙 r.unop ≫ x.2)
      rw [Category.id_comp]
    rw [htop_r]
    have hβr_eq : stdSimplex.objEquiv (Δ[k + 1].map (op x.2) β.1) =
        x.2 ≫ stdSimplex.objEquiv β.1 := by
      simp [stdSimplex.map_apply]
    by_cases hα : ∃ (u : r.unop ⟶ ⦋n⦌) (v : ⦋n⦌ ⟶ p), u ≫ v = x.1.1
    · dsimp only [evalL]
      rw [dif_pos hα, ← hβr_eq]
      exact (htop_B r p _ hβr ⟨x.1.1, hα⟩).symm
    · have hr₁ : imRank x.1.1 = n + 1 := by
        have ha := (skDelta_iff_imRank_le x.1.1).mp x.1.2
        have hb : ¬ imRank x.1.1 ≤ n :=
          fun hle => hα ((skDelta_iff_imRank_le x.1.1).mpr hle)
        omega
      let u₁ : r.unop ⟶ ⦋n + 1⦌ :=
        epiMonoEpi x.1.1 ≫ eqToHom (congrArg SimplexCategory.mk hr₁)
      let v₁ : ⦋n + 1⦌ ⟶ p :=
        eqToHom (congrArg SimplexCategory.mk hr₁.symm) ≫ epiMonoMono x.1.1
      have huv₁ : u₁ ≫ v₁ = x.1.1 := by
        dsimp only [u₁, v₁]
        rw [Category.assoc, ← Category.assoc (eqToHom _), eqToHom_trans,
          eqToHom_refl, Category.id_comp, epiMono_fac]
      dsimp only [evalL]
      rw [dif_neg hα]
      have hβr_mem : stdSimplex.objEquiv.symm (x.2 ≫ stdSimplex.objEquiv β.1) ∈
          Λ[k + 1, i].obj r := by
        rw [← hβr_eq]
        rwa [Equiv.symm_apply_apply]
      have hmem : (stdSimplex.objEquiv.symm (x.2 ≫ stdSimplex.objEquiv β.1),
          stdSimplex.objEquiv.symm u₁) ∈ (Λ[k + 1, i].unionProd ∂Δ[n + 1]).obj r :=
        (Subcomplex.mem_unionProd_iff _ _ _).mpr (Or.inr hβr_mem)
      have hH : H.app r (stdSimplex.objEquiv.symm (x.2 ≫ stdSimplex.objEquiv β.1),
          stdSimplex.objEquiv.symm u₁) = evalTop r ⟨_, hmem⟩ :=
        congrArg (fun g => (ConcreteCategory.hom (g.app r)).toFun ⟨_, hmem⟩) hH_left
      rw [hH, hevalTop_horn r ⟨_, hmem⟩ hβr_mem]
      have hsame : (⟨stdSimplex.objEquiv.symm (x.2 ≫ stdSimplex.objEquiv β.1), hβr_mem⟩ :
          Λ[k + 1, i].obj r) = ⟨Δ[k + 1].map (op x.2) β.1, hβr⟩ := by
        apply Subtype.ext
        change stdSimplex.objEquiv.symm (x.2 ≫ stdSimplex.objEquiv β.1) = Δ[k + 1].map (op x.2) β.1
        rw [← hβr_eq]
        exact Equiv.symm_apply_apply _ _
      have htop_eq : top.app r ⟨stdSimplex.objEquiv.symm (x.2 ≫ stdSimplex.objEquiv β.1), hβr_mem⟩ =
          top.app r ⟨Δ[k + 1].map (op x.2) β.1, hβr⟩ := congrArg (top.app r) hsame
      have hsub : (⟨stdSimplex.objEquiv (stdSimplex.objEquiv.symm u₁), mem_skDelta_self _⟩ :
          SkDeltaSimplex (n + 1) ⦋n + 1⦌ r) = ⟨u₁, mem_skDelta_self _⟩ := by
        apply Subtype.ext
        exact Equiv.apply_symm_apply _ _
      have hstep : (((top.app r ⟨stdSimplex.objEquiv.symm (x.2 ≫ stdSimplex.objEquiv β.1),
            hβr_mem⟩).app ⦋n + 1⦌).app r)
            (⟨stdSimplex.objEquiv (stdSimplex.objEquiv.symm u₁), mem_skDelta_self _⟩, 𝟙 r.unop) =
          (((top.app r ⟨Δ[k + 1].map (op x.2) β.1, hβr⟩).app ⦋n + 1⦌).app r)
            (⟨u₁, mem_skDelta_self _⟩, 𝟙 r.unop) := by
        rw [htop_eq, hsub]
      rw [hstep]
      refine Eq.trans (cosimp_nat (top.app r ⟨Δ[k + 1].map (op x.2) β.1, hβr⟩) v₁ r
        (⟨u₁, mem_skDelta_self _⟩, 𝟙 r.unop)).symm ?_
      congr 1
      exact Prod.ext (Subtype.ext huv₁) rfl
  · -- `liftHom ≫ totProj Y n = bot`
    apply SSet.yonedaEquiv.injective
    have h1 : SSet.yonedaEquiv (liftHom ≫ totProj Y n) = (totProj Y n).app (op ⦋k + 1⦌) L :=
      congrArg ((totProj Y n).app (op ⦋k + 1⦌))
        ((SSet.yonedaEquiv (X := totObj Y (n + 1))).apply_symm_apply L)
    rw [h1]
    apply cosimp_hom_ext
    intro p m (x : SkDeltaSimplex n p m × (m.unop ⟶ ⦋k + 1⦌))
    change evalL p m (⟨x.1.1, mem_skDelta_of_le (Nat.le_succ n) x.1.2⟩, x.2) =
      ((B.app p).app m) x
    dsimp only [evalL]
    rw [dif_pos x.1.2]

lemma kanComplex_totObj {Y : CosimplicialObject SSet.{0}} (hY : IsReedyFibrant Y) :
    ∀ n : ℕ, KanComplex (totObj Y n)
  | 0 => kanComplex_totObj_zero hY
  | n + 1 =>
    have := kanComplex_totObj hY n
    kanComplex_of_kanFibration (totProj Y n) (isKanFibration_totProj hY n)

/-! ### Part 3: Kan Horn Filling from Faces & Fundamental Group `Pi1` -/

/-- Factor `β : m ⟶ ⦋n + 1⦌` missing vertex `j` through `SimplexCategory.δ j : ⦋n⦌ ⟶ ⦋n + 1⦌`. -/
def factorDelta {n : ℕ} (j : Fin (n + 2)) {m : SimplexCategory} (β : m ⟶ ⦋n + 1⦌)
    (hj : ∀ a, β.toOrderHom a ≠ j) : m ⟶ ⦋n⦌ :=
  SimplexCategory.Hom.mk
    ⟨fun a =>
      if hlt : (β.toOrderHom a).1 < j.1 then
        ⟨(β.toOrderHom a).1, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ j.2)⟩
      else
        ⟨(β.toOrderHom a).1 - 1, by
          show (β.toOrderHom a).1 - 1 < n + 1
          have hne : (β.toOrderHom a).1 ≠ j.1 := fun heq => hj a (Fin.ext heq)
          have hlt2 : (β.toOrderHom a).1 < n + 2 := (β.toOrderHom a).2
          omega⟩,
     fun a₁ a₂ ha => by
      have hm : (β.toOrderHom a₁).1 ≤ (β.toOrderHom a₂).1 := β.toOrderHom.monotone ha
      have hne₁ : (β.toOrderHom a₁).1 ≠ j.1 := fun heq => hj a₁ (Fin.ext heq)
      have hne₂ : (β.toOrderHom a₂).1 ≠ j.1 := fun heq => hj a₂ (Fin.ext heq)
      dsimp only
      split_ifs with h₁ h₂ h₂ <;> apply Fin.mk_le_mk.mpr <;> omega⟩

lemma factorDelta_comp {n : ℕ} (j : Fin (n + 2)) {m : SimplexCategory} (β : m ⟶ ⦋n + 1⦌)
    (hj : ∀ a, β.toOrderHom a ≠ j) :
    factorDelta j β hj ≫ SimplexCategory.δ j = β := by
  apply simplex_hom_ext
  intro a
  apply Fin.ext
  have hne : (β.toOrderHom a).1 ≠ j.1 := fun heq => hj a (Fin.ext heq)
  change (Fin.succAbove j (if hlt : (β.toOrderHom a).1 < j.1 then
      ⟨(β.toOrderHom a).1, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ j.2)⟩
    else
      ⟨(β.toOrderHom a).1 - 1, by
        show (β.toOrderHom a).1 - 1 < n + 1
        have hlt2 : (β.toOrderHom a).1 < n + 2 := (β.toOrderHom a).2
        omega⟩)).1 = (β.toOrderHom a).1
  by_cases h₁ : (β.toOrderHom a).1 < j.1
  · rw [dif_pos h₁]
    have hlt : (⟨(β.toOrderHom a).1,
        Nat.lt_of_lt_of_le h₁ (Nat.le_of_lt_succ j.2)⟩ : Fin (n + 1)).castSucc < j :=
      Fin.mk_lt_mk.mpr h₁
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
    rfl
  · rw [dif_neg h₁]
    have hle : j ≤ (⟨(β.toOrderHom a).1 - 1, by
        show (β.toOrderHom a).1 - 1 < n + 1
        have hlt2 : (β.toOrderHom a).1 < n + 2 := (β.toOrderHom a).2
        omega⟩ : Fin (n + 1)).castSucc := by
      apply Fin.mk_le_mk.mpr
      change j.1 ≤ (β.toOrderHom a).1 - 1
      omega
    rw [Fin.succAbove_of_le_castSucc _ _ hle]
    change ((β.toOrderHom a).1 - 1) + 1 = (β.toOrderHom a).1
    omega

lemma δ_inj {n : ℕ} (j : Fin (n + 2)) :
    Function.Injective (SimplexCategory.δ j).toOrderHom := by
  intro a b hab
  exact Fin.succAbove_right_injective hab

lemma factorDelta_unique {n : ℕ} (j : Fin (n + 2)) {m : SimplexCategory} (β : m ⟶ ⦋n + 1⦌)
    (hj : ∀ a, β.toOrderHom a ≠ j) (γ : m ⟶ ⦋n⦌) (hγ : γ ≫ SimplexCategory.δ j = β) :
    γ = factorDelta j β hj := by
  apply simplex_hom_ext
  intro a
  apply δ_inj j
  change (γ ≫ SimplexCategory.δ j).toOrderHom a =
    (factorDelta j β hj ≫ SimplexCategory.δ j).toOrderHom a
  rw [hγ, factorDelta_comp]

lemma horn_exists_missing {n : ℕ} (i : Fin (n + 3)) (m : SimplexCategoryᵒᵖ)
    (x : (Λ[n + 2, i] : (Δ[n + 2] : SSet.{0}).Subcomplex).obj m) :
    ∃ j : Fin (n + 3), j ≠ i ∧ ∀ a, (stdSimplex.objEquiv.{0} x.1).toOrderHom a ≠ j := by
  have hx : Set.range (stdSimplex.asOrderHom x.1) ∪ {i} ≠ Set.univ :=
    (SSet.mem_horn_iff i x.1).mp x.2
  have hne : ∃ j : Fin (n + 3), j ∉ Set.range (stdSimplex.asOrderHom x.1) ∪ {i} := by
    by_contra hall
    apply hx
    ext j
    simp only [Set.mem_univ, iff_true]
    by_contra hj
    exact hall ⟨j, hj⟩
  rcases hne with ⟨j, hj⟩
  refine ⟨j, fun heq => hj (Or.inr heq), fun a ha => hj (Or.inl ⟨a, ?_⟩)⟩
  exact (stdSimplex_asOrderHom_eq x.1 a).trans ha

/-- Build a horn morphism `Λ[n + 2, i] ⟶ X` from compatible `(n + 1)`-simplices on faces `j ≠ i`. -/
noncomputable def hornOfFaces {X : SSet.{0}} {n : ℕ} (i : Fin (n + 3))
    (face : ∀ j : Fin (n + 3), j ≠ i → X _⦋n + 1⦌)
    (hcompat : ∀ (j₁ j₂ : Fin (n + 2)) (_ : j₁ ≤ j₂)
      (h₁ : j₁.castSucc ≠ i) (h₂ : j₂.succ ≠ i),
      X.δ j₁ (face j₂.succ h₂) = X.δ j₂ (face j₁.castSucc h₁)) :
    Λ[n + 2, i].toSSet ⟶ X := by
  have hindep : ∀ (m : SimplexCategoryᵒᵖ) (β : m.unop ⟶ ⦋n + 2⦌)
      (a b : Fin (n + 3)) (ha : a ≠ i) (hb : b ≠ i)
      (hβa : ∀ t, β.toOrderHom t ≠ a) (hβb : ∀ t, β.toOrderHom t ≠ b),
      X.map (op (factorDelta a β hβa)) (face a ha) =
        X.map (op (factorDelta b β hβb)) (face b hb) := by
    have hlt_case : ∀ (m : SimplexCategoryᵒᵖ) (β : m.unop ⟶ ⦋n + 2⦌)
        (a b : Fin (n + 3)) (hab : a < b) (ha : a ≠ i) (hb : b ≠ i)
        (hβa : ∀ t, β.toOrderHom t ≠ a) (hβb : ∀ t, β.toOrderHom t ≠ b),
        X.map (op (factorDelta a β hβa)) (face a ha) =
          X.map (op (factorDelta b β hβb)) (face b hb) := by
      intro m β a b hab ha hb hβa hβb
      let j₁ : Fin (n + 2) := ⟨a.1, by omega⟩
      let j₂ : Fin (n + 2) := ⟨b.1 - 1, by omega⟩
      have ha_eq : j₁.castSucc = a := Fin.ext rfl
      have hb_eq : j₂.succ = b := Fin.ext (by
        change (b.1 - 1) + 1 = b.1
        have : 0 < b.1 := by omega
        omega)
      have hjle : j₁ ≤ j₂ := Fin.mk_le_mk.mpr (by
        have : a.1 < b.1 := hab
        omega)
      have hmiss : ∀ t, (factorDelta b β hβb).toOrderHom t ≠ j₁ := by
        intro t ht
        have hcomp := congrArg (fun g => g.toOrderHom t) (factorDelta_comp b β hβb)
        change Fin.succAbove b ((factorDelta b β hβb).toOrderHom t) = β.toOrderHom t at hcomp
        rw [ht] at hcomp
        have hsa : Fin.succAbove b j₁ = a := by
          dsimp only [Fin.succAbove]
          rw [if_pos (by rw [ha_eq]; exact hab)]
          exact ha_eq
        rw [hsa] at hcomp
        exact hβa t hcomp.symm
      let γ : m.unop ⟶ ⦋n⦌ := factorDelta j₁ (factorDelta b β hβb) hmiss
      have hγb : γ ≫ SimplexCategory.δ j₁ = factorDelta b β hβb :=
        factorDelta_comp j₁ (factorDelta b β hβb) hmiss
      have hγa : γ ≫ SimplexCategory.δ j₂ = factorDelta a β hβa := by
        apply factorDelta_unique a β hβa
        rw [Category.assoc, ← ha_eq, ← SimplexCategory.δ_comp_δ hjle, ← Category.assoc,
          hγb, hb_eq, factorDelta_comp]
      rw [← hγa, ← hγb, sset_map_op_comp, sset_map_op_comp]
      congr 1
      have hface_eq : ∀ {c d : Fin (n + 3)} (_ : c = d) (hc : c ≠ i) (hd : d ≠ i),
          face c hc = face d hd := by
        intro c d heq _ _
        subst heq
        rfl
      have hc := hcompat j₁ j₂ hjle (ha_eq.symm ▸ ha) (hb_eq.symm ▸ hb)
      rw [← hface_eq ha_eq (ha_eq.symm ▸ ha) ha, ← hface_eq hb_eq (hb_eq.symm ▸ hb) hb]
      exact hc.symm
    intro m β a b ha hb hβa hβb
    rcases lt_trichotomy a b with hlt | heq | hgt
    · exact hlt_case m β a b hlt ha hb hβa hβb
    · subst heq; rfl
    · exact (hlt_case m β b a hgt hb ha hβb hβa).symm
  refine
    { app := fun m => TypeCat.ofHom fun x =>
        let j := Classical.choose (horn_exists_missing i m x)
        let hj := Classical.choose_spec (horn_exists_missing i m x)
        X.map (op (factorDelta j (stdSimplex.objEquiv x.1) hj.2)) (face j hj.1)
      naturality := fun m₁ m₂ f => ConcreteCategory.hom_ext (C := Type) _ _ fun x => by
        let j₁ := Classical.choose (horn_exists_missing i m₁ x)
        let hj₁ := Classical.choose_spec (horn_exists_missing i m₁ x)
        have hmiss₂ : ∀ a, (stdSimplex.objEquiv (Δ[n + 2].map f x.1)).toOrderHom a ≠ j₁ := by
          intro a
          have hmap : stdSimplex.objEquiv (Δ[n + 2].map f x.1) =
              f.unop ≫ stdSimplex.objEquiv x.1 := by simp [stdSimplex.map_apply]
          rw [hmap]
          exact hj₁.2 (f.unop.toOrderHom a)
        let y : Λ[n + 2, i].obj m₂ := ⟨Δ[n + 2].map f x.1, (Λ[n + 2, i]).map f x.2⟩
        let j₂ := Classical.choose (horn_exists_missing i m₂ y)
        let hj₂ := Classical.choose_spec (horn_exists_missing i m₂ y)
        change X.map (op (factorDelta j₂ (stdSimplex.objEquiv y.1) hj₂.2)) (face j₂ hj₂.1) =
          X.map f (X.map (op (factorDelta j₁ (stdSimplex.objEquiv x.1) hj₁.2)) (face j₁ hj₁.1))
        rw [hindep m₂ (stdSimplex.objEquiv y.1) j₂ j₁ hj₂.1 hj₁.1 hj₂.2 hmiss₂]
        have hfac : factorDelta j₁ (stdSimplex.objEquiv y.1) hmiss₂ =
            f.unop ≫ factorDelta j₁ (stdSimplex.objEquiv x.1) hj₁.2 := by
          symm
          apply factorDelta_unique
          rw [Category.assoc, factorDelta_comp]
          simp [y, stdSimplex.map_apply]
        rw [hfac, sset_map_op_comp]
        rfl }

lemma hornOfFaces_app_δ {X : SSet.{0}} {n : ℕ} (i : Fin (n + 3))
    (face : ∀ j : Fin (n + 3), j ≠ i → X _⦋n + 1⦌)
    (hcompat : ∀ (j₁ j₂ : Fin (n + 2)) (_ : j₁ ≤ j₂)
      (h₁ : j₁.castSucc ≠ i) (h₂ : j₂.succ ≠ i),
      X.δ j₁ (face j₂.succ h₂) = X.δ j₂ (face j₁.castSucc h₁))
    (j : Fin (n + 3)) (hj : j ≠ i)
    (hmem : stdSimplex.objEquiv.symm (SimplexCategory.δ j) ∈ Λ[n + 2, i].obj (op ⦋n + 1⦌)) :
    (hornOfFaces i face hcompat).app (op ⦋n + 1⦌)
      ⟨stdSimplex.objEquiv.symm (SimplexCategory.δ j), hmem⟩ = face j hj := by
  let x : Λ[n + 2, i].obj (op ⦋n + 1⦌) :=
    ⟨stdSimplex.objEquiv.symm (SimplexCategory.δ j), hmem⟩
  let j' := Classical.choose (horn_exists_missing i (op ⦋n + 1⦌) x)
  let hj' := Classical.choose_spec (horn_exists_missing i (op ⦋n + 1⦌) x)
  change X.map (op (factorDelta j' (stdSimplex.objEquiv x.1) hj'.2)) (face j' hj'.1) = face j hj
  have hjeq : j' = j := by
    by_contra hne
    rcases Fin.exists_succAbove_eq hne with ⟨a, ha⟩
    have hnot : (stdSimplex.objEquiv.{0}
        (stdSimplex.objEquiv.{0}.symm (SimplexCategory.δ j))).toOrderHom a ≠ j' := hj'.2 a
    rw [Equiv.apply_symm_apply] at hnot
    exact hnot ha
  have hfac2 : factorDelta j' (stdSimplex.objEquiv x.1) hj'.2 = 𝟙 ⦋n + 1⦌ := by
    symm
    apply factorDelta_unique
    rw [hjeq, Category.id_comp]
    exact (Equiv.apply_symm_apply _ _).symm
  rw [hfac2, sset_map_op_id]
  congr 1

lemma hornOfFaces_δ {X : SSet.{0}} {n : ℕ} (i : Fin (n + 3))
    (face : ∀ j : Fin (n + 3), j ≠ i → X _⦋n + 1⦌)
    (hcompat : ∀ (j₁ j₂ : Fin (n + 2)) (_ : j₁ ≤ j₂)
      (h₁ : j₁.castSucc ≠ i) (h₂ : j₂.succ ≠ i),
      X.δ j₁ (face j₂.succ h₂) = X.δ j₂ (face j₁.castSucc h₁))
    (σ : X _⦋n + 2⦌)
    (hσ : hornOfFaces i face hcompat = Λ[n + 2, i].ι ≫ SSet.yonedaEquiv.symm σ)
    (j : Fin (n + 3)) (hj : j ≠ i) :
    X.δ j σ = face j hj := by
  have hmem : stdSimplex.objEquiv.symm (SimplexCategory.δ j) ∈ Λ[n + 2, i].obj (op ⦋n + 1⦌) := by
    rw [SSet.mem_horn_iff]
    intro huniv
    have hj_in : j ∈ Set.range (stdSimplex.asOrderHom
        (stdSimplex.objEquiv.symm (SimplexCategory.δ j))) ∪ {i} := by
      rw [huniv]; exact Set.mem_univ j
    rcases hj_in with ⟨a, ha⟩ | heq
    · rw [stdSimplex_asOrderHom_symm] at ha
      exact Fin.succAbove_ne j a ha
    · exact hj heq
  have happ := congrArg (fun g => (ConcreteCategory.hom (g.app (op ⦋n + 1⦌))).toFun
    ⟨stdSimplex.objEquiv.symm (SimplexCategory.δ j), hmem⟩) hσ
  have hrhs : (SSet.yonedaEquiv.symm σ).app (op ⦋n + 1⦌)
      (stdSimplex.objEquiv.symm (SimplexCategory.δ j)) = X.δ j σ := by
    rw [sset_yoneda_symm_app, Equiv.apply_symm_apply]
    rfl
  change (hornOfFaces i face hcompat).app (op ⦋n + 1⦌)
    ⟨stdSimplex.objEquiv.symm (SimplexCategory.δ j), hmem⟩ =
    (SSet.yonedaEquiv.symm σ).app (op ⦋n + 1⦌)
      (stdSimplex.objEquiv.symm (SimplexCategory.δ j)) at happ
  rw [hrhs, hornOfFaces_app_δ i face hcompat j hj hmem] at happ
  exact happ.symm

lemma kanFillHorn {X : SSet.{0}} [KanComplex X] {n : ℕ} (i : Fin (n + 3))
    (face : ∀ j : Fin (n + 3), j ≠ i → X _⦋n + 1⦌)
    (hcompat : ∀ (j₁ j₂ : Fin (n + 2)) (_ : j₁ ≤ j₂)
      (h₁ : j₁.castSucc ≠ i) (h₂ : j₂.succ ≠ i),
      X.δ j₁ (face j₂.succ h₂) = X.δ j₂ (face j₁.castSucc h₁)) :
    ∃ σ : X _⦋n + 2⦌, ∀ (j : Fin (n + 3)) (hj : j ≠ i), X.δ j σ = face j hj := by
  obtain ⟨τ, hτ⟩ := KanComplex.hornFilling (hornOfFaces i face hcompat)
  let σ : X _⦋n + 2⦌ := SSet.yonedaEquiv τ
  refine ⟨σ, fun j hj => hornOfFaces_δ i face hcompat σ ?_ j hj⟩
  rwa [SSet.yonedaEquiv.symm_apply_apply]

/-! ### Simplicial Identity Shortcuts -/

lemma sset_δ_δ {X : SSet.{0}} {n : ℕ} {i j : Fin (n + 2)} (h : i ≤ j) (σ : X _⦋n + 2⦌) :
    X.δ i (X.δ j.succ σ) = X.δ j (X.δ i.castSucc σ) := by
  change X.map (op (SimplexCategory.δ i)) (X.map (op (SimplexCategory.δ j.succ)) σ) =
    X.map (op (SimplexCategory.δ j)) (X.map (op (SimplexCategory.δ i.castSucc)) σ)
  rw [← sset_map_op_comp, ← sset_map_op_comp, SimplexCategory.δ_comp_δ h]

lemma sset_δ_σ_self {X : SSet.{0}} {n : ℕ} (i : Fin (n + 1)) (x : X _⦋n⦌) :
    X.δ i.castSucc (X.σ i x) = x := by
  change X.map (op (SimplexCategory.δ i.castSucc)) (X.map (op (SimplexCategory.σ i)) x) = x
  rw [← sset_map_op_comp, SimplexCategory.δ_comp_σ_self, sset_map_op_id]

lemma sset_δ_σ_succ {X : SSet.{0}} {n : ℕ} (i : Fin (n + 1)) (x : X _⦋n⦌) :
    X.δ i.succ (X.σ i x) = x := by
  change X.map (op (SimplexCategory.δ i.succ)) (X.map (op (SimplexCategory.σ i)) x) = x
  rw [← sset_map_op_comp, SimplexCategory.δ_comp_σ_succ, sset_map_op_id]

lemma sset_δ_σ_of_le {X : SSet.{0}} {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)}
    (h : i ≤ j.castSucc) (x : X _⦋n + 1⦌) :
    X.δ i.castSucc (X.σ j.succ x) = X.σ j (X.δ i x) := by
  change X.map (op (SimplexCategory.δ i.castSucc)) (X.map (op (SimplexCategory.σ j.succ)) x) =
    X.map (op (SimplexCategory.σ j)) (X.map (op (SimplexCategory.δ i)) x)
  rw [← sset_map_op_comp, ← sset_map_op_comp, SimplexCategory.δ_comp_σ_of_le h]

lemma sset_δ_σ_of_gt {X : SSet.{0}} {n : ℕ} {i : Fin (n + 2)} {j : Fin (n + 1)}
    (h : j.castSucc < i) (x : X _⦋n + 1⦌) :
    X.δ i.succ (X.σ j.castSucc x) = X.σ j (X.δ i x) := by
  change X.map (op (SimplexCategory.δ i.succ)) (X.map (op (SimplexCategory.σ j.castSucc)) x) =
    X.map (op (SimplexCategory.σ j)) (X.map (op (SimplexCategory.δ i)) x)
  rw [← sset_map_op_comp, ← sset_map_op_comp, SimplexCategory.δ_comp_σ_of_gt h]

lemma sset_δ0_σ0_0 {X : SSet.{0}} (x : X _⦋0⦌) : X.δ 0 (X.σ 0 x) = x :=
  sset_δ_σ_self 0 x

lemma sset_δ1_σ0_0 {X : SSet.{0}} (x : X _⦋0⦌) : X.δ 1 (X.σ 0 x) = x :=
  sset_δ_σ_succ 0 x

lemma sset_δ2_σ1 {X : SSet.{0}} (e : X _⦋1⦌) : X.δ 2 (X.σ 1 e) = e :=
  sset_δ_σ_succ 1 e

lemma sset_δ1_σ1 {X : SSet.{0}} (e : X _⦋1⦌) : X.δ 1 (X.σ 1 e) = e :=
  sset_δ_σ_self 1 e

lemma sset_δ0_σ1 {X : SSet.{0}} (e : X _⦋1⦌) : X.δ 0 (X.σ 1 e) = X.σ 0 (X.δ 0 e) :=
  sset_δ_σ_of_le (n := 0) (i := 0) (j := 0) (by decide) e

lemma sset_δ2_σ0 {X : SSet.{0}} (e : X _⦋1⦌) : X.δ 2 (X.σ 0 e) = X.σ 0 (X.δ 1 e) :=
  sset_δ_σ_of_gt (n := 0) (i := 1) (j := 0) (by decide) e

lemma sset_δ1_σ0 {X : SSet.{0}} (e : X _⦋1⦌) : X.δ 1 (X.σ 0 e) = e :=
  sset_δ_σ_succ 0 e

lemma sset_δ0_σ0 {X : SSet.{0}} (e : X _⦋1⦌) : X.δ 0 (X.σ 0 e) = e :=
  sset_δ_σ_self 0 e

lemma sset_δ0_δ1 {X : SSet.{0}} (σ : X _⦋2⦌) : X.δ 0 (X.δ 1 σ) = X.δ 0 (X.δ 0 σ) :=
  sset_δ_δ (n := 0) (i := 0) (j := 0) (by decide) σ

lemma sset_δ0_δ2 {X : SSet.{0}} (σ : X _⦋2⦌) : X.δ 0 (X.δ 2 σ) = X.δ 1 (X.δ 0 σ) :=
  sset_δ_δ (n := 0) (i := 0) (j := 1) (by decide) σ

lemma sset_δ1_δ2 {X : SSet.{0}} (σ : X _⦋2⦌) : X.δ 1 (X.δ 2 σ) = X.δ 1 (X.δ 1 σ) :=
  sset_δ_δ (n := 0) (i := 1) (j := 1) (by decide) σ

lemma sset_δ0_δ1_3 {X : SSet.{0}} (τ : X _⦋3⦌) : X.δ 0 (X.δ 1 τ) = X.δ 0 (X.δ 0 τ) :=
  sset_δ_δ (n := 1) (i := 0) (j := 0) (by decide) τ

lemma sset_δ0_δ2_3 {X : SSet.{0}} (τ : X _⦋3⦌) : X.δ 0 (X.δ 2 τ) = X.δ 1 (X.δ 0 τ) :=
  sset_δ_δ (n := 1) (i := 0) (j := 1) (by decide) τ

lemma sset_δ1_δ2_3 {X : SSet.{0}} (τ : X _⦋3⦌) : X.δ 1 (X.δ 2 τ) = X.δ 1 (X.δ 1 τ) :=
  sset_δ_δ (n := 1) (i := 1) (j := 1) (by decide) τ

lemma sset_δ1_δ3_3 {X : SSet.{0}} (τ : X _⦋3⦌) : X.δ 1 (X.δ 3 τ) = X.δ 2 (X.δ 1 τ) :=
  sset_δ_δ (n := 1) (i := 1) (j := 2) (by decide) τ

lemma sset_δ2_δ3_3 {X : SSet.{0}} (τ : X _⦋3⦌) : X.δ 2 (X.δ 3 τ) = X.δ 2 (X.δ 2 τ) :=
  sset_δ_δ (n := 1) (i := 2) (j := 2) (by decide) τ

/-! ### Specialized 2-Horn and 3-Horn Fillers -/

lemma kanFill2_1 {X : SSet.{0}} [KanComplex X] (e₂ e₀ : X _⦋1⦌) (h : X.δ 0 e₂ = X.δ 1 e₀) :
    ∃ σ : X _⦋2⦌, X.δ 2 σ = e₂ ∧ X.δ 0 σ = e₀ := by
  let face : ∀ j : Fin 3, j ≠ 1 → X _⦋1⦌ := fun j _ => if j = 2 then e₂ else e₀
  have hcompat : ∀ (j₁ j₂ : Fin 2) (_ : j₁ ≤ j₂) (h₁ : j₁.castSucc ≠ 1) (h₂ : j₂.succ ≠ 1),
      X.δ j₁ (face j₂.succ h₂) = X.δ j₂ (face j₁.castSucc h₁) := by
    intro j₁ j₂ hle h₁ h₂
    fin_cases j₁ <;> fin_cases j₂
    · exact absurd rfl h₂
    · exact h
    · exact absurd hle (by decide)
    · exact absurd rfl h₁
  obtain ⟨σ, hσ⟩ := kanFillHorn (n := 0) 1 face hcompat
  exact ⟨σ, hσ 2 (by decide), hσ 0 (by decide)⟩

lemma kanFill2_0 {X : SSet.{0}} [KanComplex X] (e₂ e₁ : X _⦋1⦌) (h : X.δ 1 e₂ = X.δ 1 e₁) :
    ∃ σ : X _⦋2⦌, X.δ 2 σ = e₂ ∧ X.δ 1 σ = e₁ := by
  let face : ∀ j : Fin 3, j ≠ 0 → X _⦋1⦌ := fun j _ => if j = 2 then e₂ else e₁
  have hcompat : ∀ (j₁ j₂ : Fin 2) (_ : j₁ ≤ j₂) (h₁ : j₁.castSucc ≠ 0) (h₂ : j₂.succ ≠ 0),
      X.δ j₁ (face j₂.succ h₂) = X.δ j₂ (face j₁.castSucc h₁) := by
    intro j₁ j₂ hle h₁ h₂
    fin_cases j₁ <;> fin_cases j₂
    · exact absurd rfl h₁
    · exact absurd rfl h₁
    · exact absurd hle (by decide)
    · exact h
  obtain ⟨σ, hσ⟩ := kanFillHorn (n := 0) 0 face hcompat
  exact ⟨σ, hσ 2 (by decide), hσ 1 (by decide)⟩

lemma kanFill2_2 {X : SSet.{0}} [KanComplex X] (e₁ e₀ : X _⦋1⦌) (h : X.δ 0 e₁ = X.δ 0 e₀) :
    ∃ σ : X _⦋2⦌, X.δ 1 σ = e₁ ∧ X.δ 0 σ = e₀ := by
  let face : ∀ j : Fin 3, j ≠ 2 → X _⦋1⦌ := fun j _ => if j = 1 then e₁ else e₀
  have hcompat : ∀ (j₁ j₂ : Fin 2) (_ : j₁ ≤ j₂) (h₁ : j₁.castSucc ≠ 2) (h₂ : j₂.succ ≠ 2),
      X.δ j₁ (face j₂.succ h₂) = X.δ j₂ (face j₁.castSucc h₁) := by
    intro j₁ j₂ hle h₁ h₂
    fin_cases j₁ <;> fin_cases j₂
    · exact h
    · exact absurd rfl h₂
    · exact absurd hle (by decide)
    · exact absurd rfl h₂
  obtain ⟨σ, hσ⟩ := kanFillHorn (n := 0) 2 face hcompat
  exact ⟨σ, hσ 1 (by decide), hσ 0 (by decide)⟩

lemma kanFill3_1 {X : SSet.{0}} [KanComplex X] (σ₃ σ₂ σ₀ : X _⦋2⦌)
    (h32 : X.δ 2 σ₃ = X.δ 2 σ₂) (h30 : X.δ 0 σ₃ = X.δ 2 σ₀) (h20 : X.δ 0 σ₂ = X.δ 1 σ₀) :
    ∃ τ : X _⦋3⦌, X.δ 3 τ = σ₃ ∧ X.δ 2 τ = σ₂ ∧ X.δ 0 τ = σ₀ := by
  let face : ∀ j : Fin 4, j ≠ 1 → X _⦋2⦌ := fun j _ =>
    if j = 3 then σ₃ else if j = 2 then σ₂ else σ₀
  have hcompat : ∀ (j₁ j₂ : Fin 3) (_ : j₁ ≤ j₂) (h₁ : j₁.castSucc ≠ 1) (h₂ : j₂.succ ≠ 1),
      X.δ j₁ (face j₂.succ h₂) = X.δ j₂ (face j₁.castSucc h₁) := by
    intro j₁ j₂ hle h₁ h₂
    fin_cases j₁ <;> fin_cases j₂
    · exact absurd rfl h₂
    · exact h20
    · exact h30
    · exact absurd hle (by decide)
    · exact absurd rfl h₁
    · exact absurd rfl h₁
    · exact absurd hle (by decide)
    · exact absurd hle (by decide)
    · exact h32
  obtain ⟨τ, hτ⟩ := kanFillHorn (n := 1) 1 face hcompat
  exact ⟨τ, hτ 3 (by decide), hτ 2 (by decide), hτ 0 (by decide)⟩

lemma kanFill3_2 {X : SSet.{0}} [KanComplex X] (σ₃ σ₁ σ₀ : X _⦋2⦌)
    (h31 : X.δ 1 σ₃ = X.δ 2 σ₁) (h30 : X.δ 0 σ₃ = X.δ 2 σ₀) (h10 : X.δ 0 σ₁ = X.δ 0 σ₀) :
    ∃ τ : X _⦋3⦌, X.δ 3 τ = σ₃ ∧ X.δ 1 τ = σ₁ ∧ X.δ 0 τ = σ₀ := by
  let face : ∀ j : Fin 4, j ≠ 2 → X _⦋2⦌ := fun j _ =>
    if j = 3 then σ₃ else if j = 1 then σ₁ else σ₀
  have hcompat : ∀ (j₁ j₂ : Fin 3) (_ : j₁ ≤ j₂) (h₁ : j₁.castSucc ≠ 2) (h₂ : j₂.succ ≠ 2),
      X.δ j₁ (face j₂.succ h₂) = X.δ j₂ (face j₁.castSucc h₁) := by
    intro j₁ j₂ hle h₁ h₂
    fin_cases j₁ <;> fin_cases j₂
    · exact h10
    · exact absurd rfl h₂
    · exact h30
    · exact absurd hle (by decide)
    · exact absurd rfl h₂
    · exact h31
    · exact absurd hle (by decide)
    · exact absurd hle (by decide)
    · exact absurd rfl h₁
  obtain ⟨τ, hτ⟩ := kanFillHorn (n := 1) 2 face hcompat
  exact ⟨τ, hτ 3 (by decide), hτ 1 (by decide), hτ 0 (by decide)⟩

/-! ### Paths, Loops, `Pi1`, Homotopy Invariance, and Fibration Surjectivity -/

abbrev Path1 (X : SSet.{0}) (x y : X _⦋0⦌) : Type :=
  { e : X _⦋1⦌ // X.δ 1 e = x ∧ X.δ 0 e = y }

abbrev Loop1 (X : SSet.{0}) (x₀ : X _⦋0⦌) : Type := Path1 X x₀ x₀

def constPath (X : SSet.{0}) (x : X _⦋0⦌) : Path1 X x x :=
  ⟨X.σ 0 x, sset_δ1_σ0_0 x, sset_δ0_σ0_0 x⟩

def PathRel {X : SSet.{0}} {x y : X _⦋0⦌} (e₁ e₂ : Path1 X x y) : Prop :=
  ∃ σ : X _⦋2⦌, X.δ 2 σ = e₁.1 ∧ X.δ 1 σ = e₂.1 ∧ X.δ 0 σ = X.σ 0 y

def CompRel {X : SSet.{0}} {x y z : X _⦋0⦌}
    (e₁ : Path1 X x y) (e₂ : Path1 X y z) (e₃ : Path1 X x z) : Prop :=
  ∃ σ : X _⦋2⦌, X.δ 2 σ = e₁.1 ∧ X.δ 0 σ = e₂.1 ∧ X.δ 1 σ = e₃.1

lemma pathRel_refl {X : SSet.{0}} {x y : X _⦋0⦌} (e : Path1 X x y) : PathRel e e :=
  ⟨X.σ 1 e.1, sset_δ2_σ1 e.1, sset_δ1_σ1 e.1, by rw [sset_δ0_σ1, e.2.2]⟩

lemma pathRel_symm_trans {X : SSet.{0}} [KanComplex X] {x y : X _⦋0⦌}
    {e₁ e₂ e₃ : Path1 X x y} (h₁₂ : PathRel e₁ e₂) (h₁₃ : PathRel e₁ e₃) : PathRel e₂ e₃ := by
  rcases h₁₂ with ⟨σ, hσ2, hσ1, hσ0⟩
  rcases h₁₃ with ⟨σ', hσ'2, hσ'1, hσ'0⟩
  let deg : X _⦋2⦌ := X.σ 0 (X.σ 0 y)
  have hd2 : X.δ 2 deg = X.σ 0 y := by rw [sset_δ2_σ0, sset_δ1_σ0_0]
  have hd1 : X.δ 1 deg = X.σ 0 y := sset_δ1_σ0 (X.σ 0 y)
  have hd0 : X.δ 0 deg = X.σ 0 y := sset_δ0_σ0 (X.σ 0 y)
  obtain ⟨τ, hτ3, hτ2, hτ0⟩ := kanFill3_1 σ σ' deg
    (by rw [hσ2, hσ'2]) (by rw [hσ0, hd2]) (by rw [hσ'0, hd1])
  refine ⟨X.δ 1 τ, ?_, ?_, ?_⟩
  · rw [← hσ1, ← hτ3]; exact (sset_δ1_δ3_3 τ).symm
  · rw [← hσ'1, ← hτ2]; exact (sset_δ1_δ2_3 τ).symm
  · rw [← hd0, ← hτ0]; exact sset_δ0_δ1_3 τ

lemma pathRel_symm {X : SSet.{0}} [KanComplex X] {x y : X _⦋0⦌}
    {e₁ e₂ : Path1 X x y} (h : PathRel e₁ e₂) : PathRel e₂ e₁ :=
  pathRel_symm_trans h (pathRel_refl e₁)

lemma pathRel_trans {X : SSet.{0}} [KanComplex X] {x y : X _⦋0⦌}
    {e₁ e₂ e₃ : Path1 X x y} (h₁₂ : PathRel e₁ e₂) (h₂₃ : PathRel e₂ e₃) : PathRel e₁ e₃ :=
  pathRel_symm_trans (pathRel_symm h₁₂) h₂₃

lemma compRel_exists {X : SSet.{0}} [KanComplex X] {x y z : X _⦋0⦌}
    (e₁ : Path1 X x y) (e₂ : Path1 X y z) : ∃ e₃ : Path1 X x z, CompRel e₁ e₂ e₃ := by
  obtain ⟨σ, hσ2, hσ0⟩ := kanFill2_1 e₁.1 e₂.1 (by rw [e₁.2.2, e₂.2.1])
  refine ⟨⟨X.δ 1 σ, ?_, ?_⟩, σ, hσ2, hσ0, rfl⟩
  · rw [← e₁.2.1, ← hσ2]; exact (sset_δ1_δ2 σ).symm
  · rw [← e₂.2.2, ← hσ0]; exact sset_δ0_δ1 σ

lemma compRel_unique {X : SSet.{0}} [KanComplex X] {x y z : X _⦋0⦌}
    {e₁ : Path1 X x y} {e₂ : Path1 X y z} {e₃ e₃' : Path1 X x z}
    (h : CompRel e₁ e₂ e₃) (h' : CompRel e₁ e₂ e₃') : PathRel e₃ e₃' := by
  rcases h with ⟨σ, hσ2, hσ0, hσ1⟩
  rcases h' with ⟨σ', hσ'2, hσ'0, hσ'1⟩
  let deg : X _⦋2⦌ := X.σ 1 e₂.1
  have hd2 : X.δ 2 deg = e₂.1 := sset_δ2_σ1 e₂.1
  have hd1 : X.δ 1 deg = e₂.1 := sset_δ1_σ1 e₂.1
  have hd0 : X.δ 0 deg = X.σ 0 z := by rw [sset_δ0_σ1, e₂.2.2]
  obtain ⟨τ, hτ3, hτ2, hτ0⟩ := kanFill3_1 σ σ' deg
    (by rw [hσ2, hσ'2]) (by rw [hσ0, hd2]) (by rw [hσ'0, hd1])
  refine ⟨X.δ 1 τ, ?_, ?_, ?_⟩
  · rw [← hσ1, ← hτ3]; exact (sset_δ1_δ3_3 τ).symm
  · rw [← hσ'1, ← hτ2]; exact (sset_δ1_δ2_3 τ).symm
  · rw [← hd0, ← hτ0]; exact sset_δ0_δ1_3 τ

lemma compRel_congr_left {X : SSet.{0}} [KanComplex X] {x y z : X _⦋0⦌}
    {e₁ e₁' : Path1 X x y} {e₂ : Path1 X y z} {e₃ : Path1 X x z}
    (h₁ : PathRel e₁ e₁') (hc : CompRel e₁ e₂ e₃) : CompRel e₁' e₂ e₃ := by
  rcases pathRel_symm h₁ with ⟨ρ, hρ2, hρ1, hρ0⟩
  rcases hc with ⟨σ, hσ2, hσ0, hσ1⟩
  let deg : X _⦋2⦌ := X.σ 0 e₂.1
  have hd2 : X.δ 2 deg = X.σ 0 y := by rw [sset_δ2_σ0, e₂.2.1]
  have hd1 : X.δ 1 deg = e₂.1 := sset_δ1_σ0 e₂.1
  have hd0 : X.δ 0 deg = e₂.1 := sset_δ0_σ0 e₂.1
  obtain ⟨τ, hτ3, hτ1, hτ0⟩ := kanFill3_2 ρ σ deg
    (by rw [hρ1, hσ2]) (by rw [hρ0, hd2]) (by rw [hσ0, hd0])
  refine ⟨X.δ 2 τ, ?_, ?_, ?_⟩
  · rw [← hρ2, ← hτ3]; exact (sset_δ2_δ3_3 τ).symm
  · rw [← hd1, ← hτ0]; exact sset_δ0_δ2_3 τ
  · rw [← hσ1, ← hτ1]; exact sset_δ1_δ2_3 τ

lemma compRel_congr_right {X : SSet.{0}} [KanComplex X] {x y z : X _⦋0⦌}
    {e₁ : Path1 X x y} {e₂ e₂' : Path1 X y z} {e₃ : Path1 X x z}
    (h₂ : PathRel e₂ e₂') (hc : CompRel e₁ e₂ e₃) : CompRel e₁ e₂' e₃ := by
  rcases h₂ with ⟨ρ, hρ2, hρ1, hρ0⟩
  rcases hc with ⟨σ, hσ2, hσ0, hσ1⟩
  let deg : X _⦋2⦌ := X.σ 1 e₃.1
  have hd2 : X.δ 2 deg = e₃.1 := sset_δ2_σ1 e₃.1
  have hd1 : X.δ 1 deg = e₃.1 := sset_δ1_σ1 e₃.1
  have hd0 : X.δ 0 deg = X.σ 0 z := by rw [sset_δ0_σ1, e₃.2.2]
  obtain ⟨τ, hτ3, hτ1, hτ0⟩ := kanFill3_2 σ deg ρ
    (by rw [hσ1, hd2]) (by rw [hσ0, hρ2]) (by rw [hd0, hρ0])
  refine ⟨X.δ 2 τ, ?_, ?_, ?_⟩
  · rw [← hσ2, ← hτ3]; exact (sset_δ2_δ3_3 τ).symm
  · rw [← hρ1, ← hτ0]; exact sset_δ0_δ2_3 τ
  · rw [← hd1, ← hτ1]; exact sset_δ1_δ2_3 τ

lemma compRel_congr_result {X : SSet.{0}} [KanComplex X] {x y z : X _⦋0⦌}
    {e₁ : Path1 X x y} {e₂ : Path1 X y z} {e₃ e₃' : Path1 X x z}
    (h₃ : PathRel e₃ e₃') (hc : CompRel e₁ e₂ e₃) : CompRel e₁ e₂ e₃' := by
  rcases hc with ⟨σ, hσ2, hσ0, hσ1⟩
  rcases h₃ with ⟨ρ, hρ2, hρ1, hρ0⟩
  let deg : X _⦋2⦌ := X.σ 1 e₂.1
  have hd2 : X.δ 2 deg = e₂.1 := sset_δ2_σ1 e₂.1
  have hd1 : X.δ 1 deg = e₂.1 := sset_δ1_σ1 e₂.1
  have hd0 : X.δ 0 deg = X.σ 0 z := by rw [sset_δ0_σ1, e₂.2.2]
  obtain ⟨τ, hτ3, hτ1, hτ0⟩ := kanFill3_2 σ ρ deg
    (by rw [hσ1, hρ2]) (by rw [hσ0, hd2]) (by rw [hρ0, hd0])
  refine ⟨X.δ 2 τ, ?_, ?_, ?_⟩
  · rw [← hσ2, ← hτ3]; exact (sset_δ2_δ3_3 τ).symm
  · rw [← hd1, ← hτ0]; exact sset_δ0_δ2_3 τ
  · rw [← hρ1, ← hτ1]; exact sset_δ1_δ2_3 τ

lemma compRel_assoc {X : SSet.{0}} [KanComplex X] {w x y z : X _⦋0⦌}
    {a : Path1 X w x} {b : Path1 X x y} {c : Path1 X y z}
    {ab : Path1 X w y} {bc : Path1 X x z} {abc : Path1 X w z}
    (h12 : CompRel a b ab) (h23 : CompRel b c bc) (hL : CompRel ab c abc) :
    CompRel a bc abc := by
  rcases h12 with ⟨σ12, h12_2, h12_0, h12_1⟩
  rcases h23 with ⟨σ23, h23_2, h23_0, h23_1⟩
  rcases hL with ⟨σL, hL_2, hL_0, hL_1⟩
  obtain ⟨τ, hτ3, hτ1, hτ0⟩ := kanFill3_2 σ12 σL σ23
    (by rw [h12_1, hL_2]) (by rw [h12_0, h23_2]) (by rw [hL_0, h23_0])
  refine ⟨X.δ 2 τ, ?_, ?_, ?_⟩
  · rw [← h12_2, ← hτ3]; exact (sset_δ2_δ3_3 τ).symm
  · rw [← h23_1, ← hτ0]; exact sset_δ0_δ2_3 τ
  · rw [← hL_1, ← hτ1]; exact sset_δ1_δ2_3 τ

lemma compRel_const_left {X : SSet.{0}} {x y : X _⦋0⦌} (e : Path1 X x y) :
    CompRel (constPath X x) e e :=
  ⟨X.σ 0 e.1, by rw [sset_δ2_σ0, e.2.1]; rfl, sset_δ0_σ0 e.1, sset_δ1_σ0 e.1⟩

lemma compRel_const_right {X : SSet.{0}} {x y : X _⦋0⦌} (e : Path1 X x y) :
    CompRel e (constPath X y) e :=
  ⟨X.σ 1 e.1, sset_δ2_σ1 e.1, by rw [sset_δ0_σ1, e.2.2]; rfl, sset_δ1_σ1 e.1⟩

lemma path_inv_exists {X : SSet.{0}} [KanComplex X] {x y : X _⦋0⦌} (γ : Path1 X x y) :
    ∃ γ' : Path1 X y x, CompRel γ γ' (constPath X x) ∧ CompRel γ' γ (constPath X y) := by
  obtain ⟨σ, hσ2, hσ1⟩ := kanFill2_0 γ.1 (X.σ 0 x) (by rw [γ.2.1, sset_δ1_σ0_0])
  let γ' : Path1 X y x := ⟨X.δ 0 σ,
    by rw [← γ.2.2, ← hσ2]; exact (sset_δ0_δ2 σ).symm,
    by rw [← sset_δ0_σ0_0 x, ← hσ1]; exact (sset_δ0_δ1 σ).symm⟩
  have hR : CompRel γ γ' (constPath X x) := ⟨σ, hσ2, rfl, hσ1⟩
  obtain ⟨σ', hσ'1, hσ'0⟩ := kanFill2_2 (X.σ 0 y) γ.1 (by rw [γ.2.2, sset_δ0_σ0_0])
  let γ'' : Path1 X y x := ⟨X.δ 2 σ',
    by rw [← sset_δ1_σ0_0 y, ← hσ'1]; exact sset_δ1_δ2 σ',
    by rw [← γ.2.1, ← hσ'0]; exact sset_δ0_δ2 σ'⟩
  have hL : CompRel γ'' γ (constPath X y) := ⟨σ', rfl, hσ'0, hσ'1⟩
  have hrel : PathRel γ'' γ' :=
    compRel_unique (compRel_const_right γ'') (compRel_assoc hL hR (compRel_const_left γ'))
  exact ⟨γ', hR, compRel_congr_left hrel hL⟩

abbrev Pi1 (X : SSet.{0}) (x₀ : X _⦋0⦌) : Type :=
  Quot (PathRel (X := X) (x := x₀) (y := x₀))

abbrev Pi1.mk {X : SSet.{0}} {x₀ : X _⦋0⦌} (e : Loop1 X x₀) : Pi1 X x₀ :=
  Quot.mk _ e

lemma Pi1.eq_iff {X : SSet.{0}} [KanComplex X] {x₀ : X _⦋0⦌} {e₁ e₂ : Loop1 X x₀} :
    Pi1.mk e₁ = Pi1.mk e₂ ↔ PathRel e₁ e₂ := by
  constructor
  · intro h
    let P : Pi1 X x₀ → Prop := Quot.lift (fun e => PathRel e₁ e)
      (fun _ _ hab => propext
        ⟨fun h' => pathRel_trans h' hab, fun h' => pathRel_trans h' (pathRel_symm hab)⟩)
    have hP : P (Pi1.mk e₂) := h ▸ pathRel_refl e₁
    exact hP
  · exact Quot.sound

noncomputable def Pi1.mul {X : SSet.{0}} [KanComplex X] {x₀ : X _⦋0⦌} :
    Pi1 X x₀ → Pi1 X x₀ → Pi1 X x₀ :=
  Quot.lift
    (fun e₁ => Quot.lift
      (fun e₂ => Pi1.mk (Classical.choose (compRel_exists e₁ e₂)))
      (fun e₂ e₂' h₂ => Quot.sound
        (compRel_unique
          (compRel_congr_right h₂ (Classical.choose_spec (compRel_exists e₁ e₂)))
          (Classical.choose_spec (compRel_exists e₁ e₂')))))
    (fun e₁ e₁' h₁ => funext fun u => Quot.inductionOn u fun e₂ => Quot.sound
      (compRel_unique
        (compRel_congr_left h₁ (Classical.choose_spec (compRel_exists e₁ e₂)))
        (Classical.choose_spec (compRel_exists e₁' e₂))))

lemma Pi1.mul_eq_of_compRel {X : SSet.{0}} [KanComplex X] {x₀ : X _⦋0⦌}
    {e₁ e₂ e₃ : Loop1 X x₀} (h : CompRel e₁ e₂ e₃) :
    Pi1.mul (Pi1.mk e₁) (Pi1.mk e₂) = Pi1.mk e₃ :=
  Quot.sound (compRel_unique (Classical.choose_spec (compRel_exists e₁ e₂)) h)

def Pi1.cast {X : SSet.{0}} {x y : X _⦋0⦌} (h : x = y) : Pi1 X x → Pi1 X y :=
  fun u => h ▸ u

lemma Pi1.cast_bijective {X : SSet.{0}} {x y : X _⦋0⦌} (h : x = y) :
    Function.Bijective (Pi1.cast h) := by
  subst h; exact Function.bijective_id

lemma Pi1.cast_mk_eq {X : SSet.{0}} {x y : X _⦋0⦌} (h : x = y)
    (l₁ : Loop1 X x) (l₂ : Loop1 X y) (hl : l₁.1 = l₂.1) :
    Pi1.cast h (Pi1.mk l₁) = Pi1.mk l₂ := by
  subst h
  exact congrArg Pi1.mk (Subtype.ext hl)

lemma Pi1.cast_mul {X : SSet.{0}} [KanComplex X] {x y : X _⦋0⦌} (h : x = y)
    (u v : Pi1 X x) :
    Pi1.cast h (Pi1.mul u v) = Pi1.mul (Pi1.cast h u) (Pi1.cast h v) := by
  subst h; rfl

def Pi1.map {X Y : SSet.{0}} (f : X ⟶ Y) (x₀ : X _⦋0⦌) :
    Pi1 X x₀ → Pi1 Y (f.app (op ⦋0⦌) x₀) :=
  Quot.lift
    (fun e => Pi1.mk ⟨f.app (op ⦋1⦌) e.1,
      by rw [← sset_nat_δ f 1, e.2.1],
      by rw [← sset_nat_δ f 0, e.2.2]⟩)
    (fun _ _ ⟨σ, h2, h1, h0⟩ => by
      apply Quot.sound
      refine ⟨f.app (op ⦋2⦌) σ, ?_, ?_, ?_⟩
      · rw [← sset_nat_δ f 2, h2]
      · rw [← sset_nat_δ f 1, h1]
      · rw [← sset_nat_δ f 0, h0, ← sset_nat_σ f 0])

lemma Pi1.map_mul {X Y : SSet.{0}} [KanComplex X] [KanComplex Y] (f : X ⟶ Y) (x₀ : X _⦋0⦌)
    (u v : Pi1 X x₀) :
    Pi1.map f x₀ (Pi1.mul u v) = Pi1.mul (Pi1.map f x₀ u) (Pi1.map f x₀ v) := by
  refine Quot.inductionOn u fun e₁ => Quot.inductionOn v fun e₂ => ?_
  obtain ⟨e₃, σ, h2, h0, h1⟩ := compRel_exists e₁ e₂
  rw [Pi1.mul_eq_of_compRel ⟨σ, h2, h0, h1⟩]
  symm
  apply Pi1.mul_eq_of_compRel
  refine ⟨f.app (op ⦋2⦌) σ, ?_, ?_, ?_⟩
  · rw [← sset_nat_δ f 2, h2]
  · rw [← sset_nat_δ f 0, h0]
  · rw [← sset_nat_δ f 1, h1]

lemma Pi1.map_id {X : SSet.{0}} (x₀ : X _⦋0⦌) (u : Pi1 X x₀) :
    Pi1.map (𝟙 X) x₀ u = u := by
  refine Quot.inductionOn u fun _ => rfl

lemma Pi1.map_comp {X Y Z : SSet.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (x₀ : X _⦋0⦌) (u : Pi1 X x₀) :
    Pi1.map (f ≫ g) x₀ u = Pi1.map g (f.app (op ⦋0⦌) x₀) (Pi1.map f x₀ u) := by
  refine Quot.inductionOn u fun _ => rfl

lemma Pi1.map_cast {X Y : SSet.{0}} (f : X ⟶ Y) {x₁ x₂ : X _⦋0⦌} (h : x₁ = x₂) (u : Pi1 X x₁) :
    Pi1.map f x₂ (Pi1.cast h u) = Pi1.cast (congrArg (f.app (op ⦋0⦌)) h) (Pi1.map f x₁ u) := by
  subst h; rfl

lemma Pi1.cast_comp {X : SSet.{0}} {x y z : X _⦋0⦌} (h₁ : x = y) (h₂ : y = z) (u : Pi1 X x) :
    Pi1.cast h₂ (Pi1.cast h₁ u) = Pi1.cast (h₁.trans h₂) u := by
  subst h₁; subst h₂; rfl

/-- Path conjugation `Pi1 B y → Pi1 B x` along `γ : Path1 B x y`. -/
noncomputable def Pi1.conj {B : SSet.{0}} [KanComplex B] {x y : B _⦋0⦌} (γ : Path1 B x y) :
    Pi1 B y → Pi1 B x :=
  let γ' := Classical.choose (path_inv_exists γ)
  Quot.lift
    (fun l =>
      let γl := Classical.choose (compRel_exists γ l)
      Pi1.mk (Classical.choose (compRel_exists γl γ')))
    (fun l₁ l₂ hl => by
      apply Quot.sound
      have h1 := Classical.choose_spec (compRel_exists γ l₁)
      have h2 := Classical.choose_spec (compRel_exists γ l₂)
      have h12 : PathRel (Classical.choose (compRel_exists γ l₁))
          (Classical.choose (compRel_exists γ l₂)) :=
        compRel_unique (compRel_congr_right hl h1) h2
      have h3 := Classical.choose_spec (compRel_exists (Classical.choose (compRel_exists γ l₁)) γ')
      have h4 := Classical.choose_spec (compRel_exists (Classical.choose (compRel_exists γ l₂)) γ')
      exact compRel_unique (compRel_congr_left h12 h3) h4)

lemma Pi1.conj_eq_of_comm {B : SSet.{0}} [KanComplex B] {x y : B _⦋0⦌}
    (γ : Path1 B x y) (l₁ : Loop1 B x) (l₂ : Loop1 B y) (d : Path1 B x y)
    (h₁ : CompRel l₁ γ d) (h₂ : CompRel γ l₂ d) :
    Pi1.conj γ (Pi1.mk l₂) = Pi1.mk l₁ := by
  apply Quot.sound
  let γ' := Classical.choose (path_inv_exists γ)
  have hγ' : CompRel γ γ' (constPath B x) := (Classical.choose_spec (path_inv_exists γ)).1
  have hγl₂ := Classical.choose_spec (compRel_exists γ l₂)
  have hd : PathRel (Classical.choose (compRel_exists γ l₂)) d := compRel_unique hγl₂ h₂
  have hc := Classical.choose_spec
    (compRel_exists (Classical.choose (compRel_exists γ l₂)) γ')
  have hdg := compRel_congr_left hd hc
  have hassoc := compRel_assoc h₁ hγ' hdg
  exact compRel_unique hassoc (compRel_const_right l₁)

lemma Pi1.conj_left_inv {B : SSet.{0}} [KanComplex B] {x y : B _⦋0⦌}
    (γ : Path1 B x y) (γ' : Path1 B y x) (hL : CompRel γ' γ (constPath B y))
    (u : Pi1 B y) : Pi1.conj γ' (Pi1.conj γ u) = u := by
  refine Quot.inductionOn u fun l => ?_
  obtain ⟨γl, hγl⟩ := compRel_exists γ l
  obtain ⟨m, hm⟩ := compRel_exists γl γ'
  have hmγ : CompRel m γ γl := by
    obtain ⟨z, hz⟩ := compRel_exists m γ
    have hrel := compRel_unique (compRel_assoc hm hL hz) (compRel_const_right γl)
    exact compRel_congr_result hrel hz
  rw [Pi1.conj_eq_of_comm γ m l γl hmγ hγl]
  obtain ⟨γ'm, hγ'm⟩ := compRel_exists γ' m
  have hlγ' : CompRel l γ' γ'm := by
    obtain ⟨w, hw⟩ := compRel_exists l γ'
    have hgl : CompRel γ' γl l := compRel_assoc hL hγl (compRel_const_left l)
    have hrel := compRel_unique (compRel_assoc hgl hm hw) hγ'm
    exact compRel_congr_result hrel hw
  exact Pi1.conj_eq_of_comm γ' l m γ'm hlγ' hγ'm

lemma Pi1.conj_bijective {B : SSet.{0}} [KanComplex B] {x y : B _⦋0⦌} (γ : Path1 B x y) :
    Function.Bijective (Pi1.conj γ) := by
  obtain ⟨γ', hR, hL⟩ := path_inv_exists γ
  exact ⟨Function.LeftInverse.injective (Pi1.conj_left_inv γ γ' hL),
         Function.RightInverse.surjective (Pi1.conj_left_inv γ' γ hR)⟩

lemma Pi1.map_eq_conj_of_homotopy {A B : SSet.{0}} [KanComplex B] {f g : A ⟶ B}
    (H : SSet.Homotopy f g) (a₀ : A _⦋0⦌) :
    ∃ γ : Path1 B (f.app (op ⦋0⦌) a₀) (g.app (op ⦋0⦌) a₀),
      ∀ u : Pi1 A a₀, Pi1.map f a₀ u = Pi1.conj γ (Pi1.map g a₀ u) := by
  let sh := H.toSimplicialObjectHomotopy
  have hγ1 : B.δ 1 (sh.h 0 a₀) = f.app (op ⦋0⦌) a₀ :=
    congrArg (fun k => (ConcreteCategory.hom k).toFun a₀) (sh.h_last_comp_δ_last 0)
  have hγ0 : B.δ 0 (sh.h 0 a₀) = g.app (op ⦋0⦌) a₀ :=
    congrArg (fun k => (ConcreteCategory.hom k).toFun a₀) (sh.h_zero_comp_δ_zero 0)
  let γ : Path1 B (f.app (op ⦋0⦌) a₀) (g.app (op ⦋0⦌) a₀) := ⟨sh.h 0 a₀, hγ1, hγ0⟩
  refine ⟨γ, fun u => Quot.inductionOn u fun e => ?_⟩
  let τ₀ : B _⦋2⦌ := sh.h 0 e.1
  let τ₁ : B _⦋2⦌ := sh.h 1 e.1
  have hτ₀_0 : B.δ 0 τ₀ = g.app (op ⦋1⦌) e.1 :=
    congrArg (fun k => (ConcreteCategory.hom k).toFun e.1) (sh.h_zero_comp_δ_zero 1)
  have hτ₀_2 : B.δ 2 τ₀ = sh.h 0 a₀ := by
    have h := congrArg (fun k => (ConcreteCategory.hom k).toFun e.1)
      (sh.h_castSucc_comp_δ_succ_of_lt (n := 0) (i := 1) (j := 0) (by decide))
    change B.δ 2 τ₀ = sh.h 0 (A.δ 1 e.1) at h
    rw [h, e.2.1]
  have hτ₁_2 : B.δ 2 τ₁ = f.app (op ⦋1⦌) e.1 :=
    congrArg (fun k => (ConcreteCategory.hom k).toFun e.1) (sh.h_last_comp_δ_last 1)
  have hτ₁_0 : B.δ 0 τ₁ = sh.h 0 a₀ := by
    have h := congrArg (fun k => (ConcreteCategory.hom k).toFun e.1)
      (sh.h_succ_comp_δ_castSucc_of_lt (n := 0) (i := 0) (j := 0) (by decide))
    change B.δ 0 τ₁ = sh.h 0 (A.δ 0 e.1) at h
    rw [h, e.2.2]
  have hτ_1 : B.δ 1 τ₁ = B.δ 1 τ₀ :=
    congrArg (fun k => (ConcreteCategory.hom k).toFun e.1)
      (sh.h_succ_comp_δ_castSucc_succ (n := 0) (j := 0))
  have hge0 : B.δ 0 (g.app (op ⦋1⦌) e.1) = g.app (op ⦋0⦌) a₀ := by
    rw [← sset_nat_δ g 0, e.2.2]
  let d : Path1 B (f.app (op ⦋0⦌) a₀) (g.app (op ⦋0⦌) a₀) :=
    ⟨B.δ 1 τ₀,
      by rw [← hγ1, ← hτ₀_2]; exact (sset_δ1_δ2 τ₀).symm,
      by rw [← hge0, ← hτ₀_0]; exact sset_δ0_δ1 τ₀⟩
  have hc1 : CompRel ⟨f.app (op ⦋1⦌) e.1,
      by rw [← sset_nat_δ f 1, e.2.1],
      by rw [← sset_nat_δ f 0, e.2.2]⟩ γ d :=
    ⟨τ₁, hτ₁_2, hτ₁_0, hτ_1⟩
  have hc2 : CompRel γ ⟨g.app (op ⦋1⦌) e.1,
      by rw [← sset_nat_δ g 1, e.2.1], hge0⟩ d :=
    ⟨τ₀, hτ₀_2, hτ₀_0, rfl⟩
  exact (Pi1.conj_eq_of_comm γ _ _ d hc1 hc2).symm

lemma pi1_bijective_of_homotopyEquiv {A B : SSet.{0}} [KanComplex A] [KanComplex B]
    [Unique (A _⦋0⦌)] (hAB : IsHomotopyEquiv B A) (b₀ : B _⦋0⦌) :
    ∃ φ : Pi1 B b₀ → Pi1 A default,
      Function.Bijective φ ∧ ∀ u v, φ (Pi1.mul u v) = Pi1.mul (φ u) (φ v) := by
  rcases hAB with ⟨f, g, ⟨H₁⟩, ⟨H₂⟩⟩
  have hfb : f.app (op ⦋0⦌) b₀ = default := Unique.eq_default _
  let b₁ : B _⦋0⦌ := g.app (op ⦋0⦌) default
  have hfgb : (f ≫ g).app (op ⦋0⦌) b₀ = b₁ := congrArg (g.app (op ⦋0⦌)) hfb
  have hfb₁ : f.app (op ⦋0⦌) b₁ = default := Unique.eq_default _
  have hgfa : (g ≫ f).app (op ⦋0⦌) default = default := Unique.eq_default _
  obtain ⟨γ₁, hγ₁⟩ := Pi1.map_eq_conj_of_homotopy H₁ b₀
  obtain ⟨γ₂, hγ₂⟩ := Pi1.map_eq_conj_of_homotopy H₂ default
  have hfg_bij : Function.Bijective (Pi1.map (f ≫ g) b₀) := by
    have heq : Pi1.map (f ≫ g) b₀ = Pi1.conj γ₁ := by
      funext u; rw [hγ₁ u, Pi1.map_id]
    rw [heq]
    exact Pi1.conj_bijective γ₁
  have hgf_bij : Function.Bijective (Pi1.map (g ≫ f) default) := by
    have heq : Pi1.map (g ≫ f) default = Pi1.conj γ₂ := by
      funext u; rw [hγ₂ u, Pi1.map_id]
    rw [heq]
    exact Pi1.conj_bijective γ₂
  let φ₀ : Pi1 B b₀ → Pi1 A default := Pi1.cast hfb ∘ Pi1.map f b₀
  have hcomp1 : Pi1.map g default ∘ φ₀ = Pi1.cast hfgb ∘ Pi1.map (f ≫ g) b₀ := by
    funext u
    dsimp only [φ₀, Function.comp]
    rw [Pi1.map_cast, Pi1.map_comp]
    rfl
  have hcomp2 : (Pi1.cast hfb₁ ∘ Pi1.map f b₁) ∘ Pi1.map g default =
      Pi1.cast hgfa ∘ Pi1.map (g ≫ f) default := by
    funext u
    dsimp only [Function.comp]
    rw [← Pi1.map_comp]
    rfl
  have h1_bij : Function.Bijective (Pi1.map g default ∘ φ₀) := by
    rw [hcomp1]; exact (Pi1.cast_bijective hfgb).comp hfg_bij
  have h2_bij : Function.Bijective ((Pi1.cast hfb₁ ∘ Pi1.map f b₁) ∘ Pi1.map g default) := by
    rw [hcomp2]; exact (Pi1.cast_bijective hgfa).comp hgf_bij
  have hg_inj : Function.Injective (Pi1.map g default) := h2_bij.1.of_comp
  have hφ₀_inj : Function.Injective φ₀ := h1_bij.1.of_comp
  have hφ₀_surj : Function.Surjective φ₀ := fun a => by
    obtain ⟨u, hu⟩ := h1_bij.2 (Pi1.map g default a)
    exact ⟨u, hg_inj hu⟩
  refine ⟨φ₀, ⟨hφ₀_inj, hφ₀_surj⟩, fun u v => ?_⟩
  dsimp only [φ₀, Function.comp]
  rw [Pi1.map_mul, Pi1.cast_mul]

/-! ### Part 4: Kan Fibration Fiber & Exact-Sequence Surjectivity -/

/-- Fiber of `p : E ⟶ B` over a vertex `b₀ : B _⦋0⦌`. -/
def KanFib {E B : SSet.{0}} (p : E ⟶ B) (b₀ : B _⦋0⦌) : SSet.{0} where
  obj q := { e : E.obj q // p.app q e = B.map (op (const0 q.unop)) b₀ }
  map θ := TypeCat.ofHom fun e =>
    ⟨E.map θ e.1, by rw [sset_nat p θ, e.2, sset_map_const0_comp]⟩
  map_id _ := ConcreteCategory.hom_ext (C := Type) _ _ fun e =>
    Subtype.ext (sset_map_id e.1)
  map_comp θ₁ θ₂ := ConcreteCategory.hom_ext (C := Type) _ _ fun e =>
    Subtype.ext (sset_map_comp θ₁ θ₂ e.1)

def kanFibIncl {E B : SSet.{0}} (p : E ⟶ B) (b₀ : B _⦋0⦌) : KanFib p b₀ ⟶ E where
  app _ := TypeCat.ofHom Subtype.val
  naturality _ _ _ := ConcreteCategory.hom_ext (C := Type) _ _ fun _ => rfl

def kanFibBase {E B : SSet.{0}} (p : E ⟶ B) (e₀ : E _⦋0⦌) :
    (KanFib p (p.app (op ⦋0⦌) e₀)) _⦋0⦌ :=
  ⟨e₀, by
    have hid : const0 ⦋0⦌ = 𝟙 ⦋0⦌ := (eq_const0 (𝟙 ⦋0⦌)).symm
    rw [hid, sset_map_op_id]⟩

lemma kanComplex_kanFib {E B : SSet.{0}} (p : E ⟶ B) (hp : IsKanFibration p) (b₀ : B _⦋0⦌) :
    KanComplex (KanFib p b₀) := by
  apply kanComplex_of_hornFilling
  intro n i σ₀
  let bot : Δ[n + 1] ⟶ B :=
    { app := fun m => TypeCat.ofHom fun _ => B.map (op (const0 m.unop)) b₀
      naturality := fun _ _ f => ConcreteCategory.hom_ext (C := Type) _ _ fun _ =>
        (sset_map_const0_comp f b₀).symm }
  have : HasLiftingProperty Λ[n + 1, i].ι p := hp n i
  have hsq : CommSq (σ₀ ≫ kanFibIncl p b₀) Λ[n + 1, i].ι p bot :=
    ⟨sset_hom_ext fun m x => (σ₀.app m x).2⟩
  let l : Δ[n + 1] ⟶ E := hsq.lift
  refine ⟨{ app := fun m => TypeCat.ofHom fun x =>
              ⟨l.app m x,
                congrArg (fun g => (ConcreteCategory.hom (g.app m)).toFun x) hsq.fac_right⟩
            naturality := fun m₁ m₂ f => ConcreteCategory.hom_ext (C := Type) _ _ fun x =>
              Subtype.ext (sset_nat l f x) }, ?_⟩
  apply sset_hom_ext
  intro m x
  apply Subtype.ext
  exact (congrArg (fun g => (ConcreteCategory.hom (g.app m)).toFun x) hsq.fac_left).symm

lemma pi1_abelian_of_fibration {E B : SSet.{0}} [KanComplex E] [KanComplex B]
    (p : E ⟶ B) (hp : IsKanFibration p) (e₀ : E _⦋0⦌)
    (hB : Subsingleton (Pi1 B (p.app (op ⦋0⦌) e₀)))
    (hF : ∀ u v : Pi1 (KanFib p (p.app (op ⦋0⦌) e₀)) (kanFibBase p e₀),
      haveI := kanComplex_kanFib p hp (p.app (op ⦋0⦌) e₀)
      Pi1.mul u v = Pi1.mul v u) :
    ∀ u v : Pi1 E e₀, Pi1.mul u v = Pi1.mul v u := by
  let b₀ : B _⦋0⦌ := p.app (op ⦋0⦌) e₀
  have : KanComplex (KanFib p b₀) := kanComplex_kanFib p hp b₀
  have hsurj : ∀ u : Pi1 E e₀, ∃ v : Pi1 (KanFib p b₀) (kanFibBase p e₀),
      Pi1.map (kanFibIncl p b₀) (kanFibBase p e₀) v = u := by
    intro u
    refine Quot.inductionOn u fun (e : Loop1 E e₀) => ?_
    let pe : Loop1 B b₀ := ⟨p.app (op ⦋1⦌) e.1,
      by rw [← sset_nat_δ p 1, e.2.1],
      by rw [← sset_nat_δ p 0, e.2.2]⟩
    have hpe : PathRel pe (constPath B b₀) :=
      Pi1.eq_iff.mp (Subsingleton.elim (Pi1.mk pe) (Pi1.mk (constPath B b₀)))
    rcases hpe with ⟨τ, hτ2, hτ1, hτ0⟩
    let faceE : ∀ j : Fin 3, j ≠ 1 → E _⦋1⦌ := fun j _ => if j = 2 then e.1 else E.σ 0 e₀
    have hcompatE : ∀ (j₁ j₂ : Fin 2) (_ : j₁ ≤ j₂) (h₁ : j₁.castSucc ≠ 1) (h₂ : j₂.succ ≠ 1),
        E.δ j₁ (faceE j₂.succ h₂) = E.δ j₂ (faceE j₁.castSucc h₁) := by
      intro j₁ j₂ hle h₁ h₂
      fin_cases j₁ <;> fin_cases j₂
      · exact absurd rfl h₂
      · change E.δ 0 e.1 = E.δ 1 (E.σ 0 e₀)
        rw [e.2.2, sset_δ1_σ0_0 e₀]
      · exact absurd hle (by decide)
      · exact absurd rfl h₁
    let top : Λ[2, 1].toSSet ⟶ E := hornOfFaces (n := 0) 1 faceE hcompatE
    let bot : Δ[2] ⟶ B := SSet.yonedaEquiv.symm τ
    have hsq : CommSq top Λ[2, 1].ι p bot := by
      constructor
      apply sset_hom_ext
      intro m x
      have hx : Set.range (stdSimplex.asOrderHom x.1) ∪ {1} ≠ Set.univ :=
        (SSet.mem_horn_iff 1 x.1).mp x.2
      have hmiss : (∀ a, (stdSimplex.objEquiv x.1).toOrderHom a ≠ 2) ∨
          (∀ a, (stdSimplex.objEquiv x.1).toOrderHom a ≠ 0) := by
        by_contra h
        push Not at h
        apply hx
        ext k
        simp only [Set.mem_univ, iff_true]
        fin_cases k
        · rcases h.2 with ⟨a, ha⟩
          exact Or.inl ⟨a, (stdSimplex_asOrderHom_eq x.1 a).trans ha⟩
        · exact Or.inr rfl
        · rcases h.1 with ⟨a, ha⟩
          exact Or.inl ⟨a, (stdSimplex_asOrderHom_eq x.1 a).trans ha⟩
      have hfac_eval : ∀ (j : Fin 3) (hj : j ≠ 1)
          (hm : ∀ a, (stdSimplex.objEquiv x.1).toOrderHom a ≠ j),
          top.app m x = E.map (op (factorDelta j (stdSimplex.objEquiv x.1) hm)) (faceE j hj) := by
        intro j hj hm
        let γ := factorDelta j (stdSimplex.objEquiv x.1) hm
        have hγ : γ ≫ SimplexCategory.δ j = stdSimplex.objEquiv x.1 := factorDelta_comp j _ hm
        have hxj : stdSimplex.objEquiv.symm (SimplexCategory.δ j) ∈
            Λ[2, 1].obj (op ⦋1⦌) := by
          rw [SSet.mem_horn_iff]
          intro huniv
          have hj_in : j ∈ Set.range (stdSimplex.asOrderHom
              (stdSimplex.objEquiv.symm (SimplexCategory.δ j))) ∪ {1} := by
            rw [huniv]; exact Set.mem_univ j
          rcases hj_in with ⟨a, ha⟩ | heq
          · rw [stdSimplex_asOrderHom_symm] at ha; exact Fin.succAbove_ne j a ha
          · exact hj heq
        have hx_eq : x = (Λ[2, 1]).toSSet.map (op γ)
            ⟨stdSimplex.objEquiv.symm (SimplexCategory.δ j), hxj⟩ := by
          apply Subtype.ext
          change x.1 = Δ[2].map (op γ) (stdSimplex.objEquiv.symm (SimplexCategory.δ j))
          simp [stdSimplex.map_apply, hγ]
        exact (congrArg (top.app m) hx_eq).trans
          ((sset_nat top (op γ) _).trans
            (congrArg (E.map (op γ)) (hornOfFaces_app_δ (n := 0) 1 faceE hcompatE j hj hxj)))
      change p.app m (top.app m x) = bot.app m x.1
      rw [sset_yoneda_symm_app τ x.1]
      rcases hmiss with hm2 | hm0
      · rw [hfac_eval 2 (by decide) hm2, sset_nat p]
        have hcomp : B.map (op (stdSimplex.objEquiv x.1)) τ =
            B.map (op (factorDelta 2 (stdSimplex.objEquiv x.1) hm2)) (B.δ 2 τ) :=
          (congrArg (fun g => B.map (op g) τ) (factorDelta_comp 2 _ hm2).symm).trans
            (sset_map_op_comp _ _ _)
        rw [hcomp, hτ2]; rfl
      · rw [hfac_eval 0 (by decide) hm0, sset_nat p]
        have hcomp : B.map (op (stdSimplex.objEquiv x.1)) τ =
            B.map (op (factorDelta 0 (stdSimplex.objEquiv x.1) hm0)) (B.δ 0 τ) :=
          (congrArg (fun g => B.map (op g) τ) (factorDelta_comp 0 _ hm0).symm).trans
            (sset_map_op_comp _ _ _)
        rw [hcomp, hτ0]
        congr 1
        change p.app (op ⦋1⦌) (E.σ 0 e₀) = B.σ 0 b₀
        rw [sset_nat_σ p 0]
    have : HasLiftingProperty Λ[2, 1].ι p := hp 1 1
    let σ : E _⦋2⦌ := SSet.yonedaEquiv hsq.lift
    have hσ_fac : top = Λ[2, 1].ι ≫ SSet.yonedaEquiv.symm σ := by
      have := hsq.fac_left.symm
      rwa [SSet.yonedaEquiv.symm_apply_apply]
    have hσ2 : E.δ 2 σ = e.1 := hornOfFaces_δ (n := 0) 1 faceE hcompatE σ hσ_fac 2 (by decide)
    have hσ0 : E.δ 0 σ = E.σ 0 e₀ := hornOfFaces_δ (n := 0) 1 faceE hcompatE σ hσ_fac 0 (by decide)
    have hpσ : p.app (op ⦋2⦌) σ = τ := by
      have h1 : SSet.yonedaEquiv (hsq.lift ≫ p) = SSet.yonedaEquiv bot :=
        congrArg SSet.yonedaEquiv hsq.fac_right
      have h2 : SSet.yonedaEquiv (hsq.lift ≫ p) = p.app (op ⦋2⦌) σ := rfl
      rw [h2, SSet.yonedaEquiv.apply_symm_apply] at h1
      exact h1
    have he'1 : E.δ 1 (E.δ 1 σ) = e₀ := by
      rw [← e.2.1, ← hσ2]; exact (sset_δ1_δ2 σ).symm
    have he'0 : E.δ 0 (E.δ 1 σ) = e₀ := by
      rw [← sset_δ0_σ0_0 e₀, ← hσ0]; exact sset_δ0_δ1 σ
    have hpe' : p.app (op ⦋1⦌) (E.δ 1 σ) = B.map (op (const0 ⦋1⦌)) b₀ := by
      rw [sset_nat_δ p 1, hpσ, hτ1]
      have hsc : SimplexCategory.σ 0 = const0 ⦋1⦌ := eq_const0 _
      rw [← hsc]; rfl
    let eF : Loop1 (KanFib p b₀) (kanFibBase p e₀) :=
      ⟨⟨E.δ 1 σ, hpe'⟩, Subtype.ext he'1, Subtype.ext he'0⟩
    refine ⟨Pi1.mk eF, ?_⟩
    symm
    exact Quot.sound ⟨σ, hσ2, rfl, hσ0⟩
  intro u v
  obtain ⟨u', rfl⟩ := hsurj u
  obtain ⟨v', rfl⟩ := hsurj v
  change Pi1.mul (Pi1.map (kanFibIncl p b₀) (kanFibBase p e₀) u')
      (Pi1.map (kanFibIncl p b₀) (kanFibBase p e₀) v') =
    Pi1.mul (Pi1.map (kanFibIncl p b₀) (kanFibBase p e₀) v')
      (Pi1.map (kanFibIncl p b₀) (kanFibBase p e₀) u')
  rw [← Pi1.map_mul, ← Pi1.map_mul, hF u' v']


/-! ### Part 5: Tower Fiber Isomorphism & Direct Simplicial Eckmann–Hilton -/

lemma tensor_std_map {a b : ℕ} {r₁ r₂ : SimplexCategoryᵒᵖ} (f : r₁ ⟶ r₂)
    (x : ((Δ[a] : SSet.{0}) ⊗ (Δ[b] : SSet.{0})).obj r₁) :
    ((Δ[a] : SSet.{0}) ⊗ (Δ[b] : SSet.{0})).map f x =
      (stdSimplex.objEquiv.{0}.symm (f.unop ≫ stdSimplex.objEquiv.{0} x.1),
       stdSimplex.objEquiv.{0}.symm (f.unop ≫ stdSimplex.objEquiv.{0} x.2)) :=
  Prod.ext (stdSimplex.map_apply f x.1) (stdSimplex.map_apply f x.2)

lemma fin_two_ne_zero (n : ℕ) : (2 : Fin (n + 3)) ≠ 0 := fun h => by
  have hv := congrArg Fin.val h
  change 2 % (n + 3) = 0 % (n + 3) at hv
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
  omega

lemma fin_two_ne_one (n : ℕ) : (2 : Fin (n + 3)) ≠ 1 := fun h => by
  have hv := congrArg Fin.val h
  change 2 % (n + 3) = 1 % (n + 3) at hv
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
  omega

lemma fin_one_ne_zero (n : ℕ) : (1 : Fin (n + 3)) ≠ 0 := fun h => by
  have hv := congrArg Fin.val h
  change 1 % (n + 3) = 0 % (n + 3) at hv
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
  omega

/-- Canonical vertex of `totObj Y n` induced by `y₀ : const Δ[0] ⟶ Y`. -/
def totPt (Y : CosimplicialObject SSet.{0})
    (y₀ : (Functor.const SimplexCategory).obj Δ[0] ⟶ Y) (n : ℕ) : (totObj Y n) _⦋0⦌ where
  app p :=
    { app := fun m => TypeCat.ofHom fun _ =>
        ((y₀.app p).app m) (stdSimplex.objEquiv.{0}.symm (const0 m.unop))
      naturality := fun m₁ m₂ f => ConcreteCategory.hom_ext (C := Type) _ _ fun _ => by
        refine Eq.trans ?_ (sset_nat (y₀.app p) f (stdSimplex.objEquiv.{0}.symm (const0 m₁.unop)))
        apply congrArg ((y₀.app p).app m₂)
        change stdSimplex.objEquiv.{0}.symm (const0 m₂.unop) =
          (Δ[0] : SSet.{0}).map f (stdSimplex.objEquiv.{0}.symm (const0 m₁.unop))
        rw [stdSimplex.map_apply, Equiv.apply_symm_apply, comp_const0] }
  naturality _ _ φ := sset_hom_ext fun m _ =>
    cosimp_nat y₀ φ m (stdSimplex.objEquiv.{0}.symm (const0 m.unop))

lemma totProj_totPt (Y : CosimplicialObject SSet.{0})
    (y₀ : (Functor.const SimplexCategory).obj Δ[0] ⟶ Y) (n : ℕ) :
    (totProj Y n).app (op ⦋0⦌) (totPt Y y₀ (n + 1)) = totPt Y y₀ n :=
  cosimp_hom_ext fun _ _ _ => rfl

/-- Canonical vertex of `Y.obj ⦋p⦌` induced by `y₀`. -/
def y0Pt (Y : CosimplicialObject SSet.{0})
    (y₀ : (Functor.const SimplexCategory).obj Δ[0] ⟶ Y) (p : ℕ) : (Y.obj ⦋p⦌) _⦋0⦌ :=
  ((y₀.app ⦋p⦌).app (op ⦋0⦌)) (stdSimplex.objEquiv.{0}.symm (𝟙 ⦋0⦌))

lemma y0_map_const0 (Y : CosimplicialObject SSet.{0})
    (y₀ : (Functor.const SimplexCategory).obj Δ[0] ⟶ Y) (p : ℕ) (m : SimplexCategoryᵒᵖ) :
    (Y.obj ⦋p⦌).map (op (const0 m.unop)) (y0Pt Y y₀ p) =
      ((y₀.app ⦋p⦌).app m) (stdSimplex.objEquiv.{0}.symm (const0 m.unop)) := by
  dsimp only [y0Pt]
  refine Eq.trans (sset_nat (y₀.app ⦋p⦌) (op (const0 m.unop))
    (stdSimplex.objEquiv.{0}.symm (𝟙 ⦋0⦌))).symm ?_
  apply congrArg ((y₀.app ⦋p⦌).app m)
  change (Δ[0] : SSet.{0}).map (op (const0 m.unop)) (stdSimplex.objEquiv.{0}.symm (𝟙 ⦋0⦌)) = _
  rw [stdSimplex.map_apply, Equiv.apply_symm_apply, Category.comp_id]
  rfl

/-- Iterated simplicial loop space `Ω^m(Z, z₀)` with `q`-simplices `Δ[m] ⊗ Δ[q] ⟶ Z`
constant `z₀` on `∂Δ[m] ⊗ Δ[q]`. -/
def LoopSpace (m : ℕ) (Z : SSet.{0}) (z₀ : Z _⦋0⦌) : SSet.{0} where
  obj q :=
    { g : (Δ[m] : SSet.{0}) ⊗ (Δ[q.unop.len] : SSet.{0}) ⟶ Z //
      ∀ (r : SimplexCategoryᵒᵖ) (x : ((Δ[m] : SSet.{0}) ⊗ (Δ[q.unop.len] : SSet.{0})).obj r),
        x.1 ∈ (∂Δ[m] : (Δ[m] : SSet.{0}).Subcomplex).obj r →
          g.app r x = Z.map (op (const0 r.unop)) z₀ }
  map {q₁ q₂} θ := TypeCat.ofHom fun g =>
    let pre : (Δ[m] : SSet.{0}) ⊗ (Δ[q₂.unop.len] : SSet.{0}) ⟶
        (Δ[m] : SSet.{0}) ⊗ (Δ[q₁.unop.len] : SSet.{0}) :=
      { app := fun r => TypeCat.ofHom fun x =>
          (x.1, stdSimplex.objEquiv.{0}.symm (stdSimplex.objEquiv.{0} x.2 ≫ θ.unop))
        naturality := fun _ _ f => ConcreteCategory.hom_ext (C := Type) _ _ fun x => by
          change ((Δ[m] : SSet.{0}).map f x.1,
              stdSimplex.objEquiv.{0}.symm
                (stdSimplex.objEquiv.{0} ((Δ[q₂.unop.len] : SSet.{0}).map f x.2) ≫ θ.unop)) =
            ((Δ[m] : SSet.{0}).map f x.1,
              (Δ[q₁.unop.len] : SSet.{0}).map f
                (stdSimplex.objEquiv.{0}.symm (stdSimplex.objEquiv.{0} x.2 ≫ θ.unop)))
          refine Prod.ext rfl ?_
          refine (congrArg stdSimplex.objEquiv.{0}.symm ?_).trans (stdSimplex.map_apply f _).symm
          rw [Equiv.apply_symm_apply]
          exact (congrArg (· ≫ θ.unop)
            ((congrArg stdSimplex.objEquiv.{0} (stdSimplex.map_apply f x.2)).trans
              (Equiv.apply_symm_apply _ _))).trans (Category.assoc _ _ _) }
    ⟨pre ≫ g.1, fun r x hx => g.2 r (pre.app r x) hx⟩
  map_id q := ConcreteCategory.hom_ext (C := Type) _ _ fun g =>
    Subtype.ext (sset_hom_ext fun r x => by
      rcases x with ⟨x₁, x₂⟩
      change g.1.app r (x₁, stdSimplex.objEquiv.{0}.symm
          (stdSimplex.objEquiv.{0} x₂ ≫ 𝟙 q.unop)) = g.1.app r (x₁, x₂)
      rw [Category.comp_id, Equiv.symm_apply_apply])
  map_comp θ₁ θ₂ := ConcreteCategory.hom_ext (C := Type) _ _ fun g =>
    Subtype.ext (sset_hom_ext fun r x => by
      change g.1.app r (x.1, stdSimplex.objEquiv.{0}.symm (stdSimplex.objEquiv.{0} x.2 ≫
          (θ₂.unop ≫ θ₁.unop))) =
        g.1.app r (x.1, stdSimplex.objEquiv.{0}.symm
          (stdSimplex.objEquiv.{0} (stdSimplex.objEquiv.{0}.symm
            (stdSimplex.objEquiv.{0} x.2 ≫ θ₂.unop)) ≫ θ₁.unop))
      rw [Equiv.apply_symm_apply, Category.assoc])

def loopPt (m : ℕ) (Z : SSet.{0}) (z₀ : Z _⦋0⦌) : (LoopSpace m Z z₀) _⦋0⦌ :=
  ⟨{ app := fun r => TypeCat.ofHom fun _ => Z.map (op (const0 r.unop)) z₀
     naturality := fun _ _ f => ConcreteCategory.hom_ext (C := Type) _ _ fun _ =>
       (sset_map_const0_comp f z₀).symm },
   fun _ _ _ => rfl⟩

/-! ### Modular Fiber Isomorphism `totFibIso` -/

abbrev matchingFibObj (Y : CosimplicialObject SSet.{0})
    (y₀ : (Functor.const SimplexCategory).obj Δ[0] ⟶ Y) (n : ℕ) : SSet.{0} :=
  KanFib (matchingMap Y (n + 1)) ((matchingMap Y (n + 1)).app (op ⦋0⦌) (y0Pt Y y₀ (n + 1)))

abbrev matchingFibPt (Y : CosimplicialObject SSet.{0})
    (y₀ : (Functor.const SimplexCategory).obj Δ[0] ⟶ Y) (n : ℕ) :
    (matchingFibObj Y y₀ n) _⦋0⦌ :=
  kanFibBase (matchingMap Y (n + 1)) (y0Pt Y y₀ (n + 1))

lemma totFib_eq_y0 (Y : CosimplicialObject SSet.{0})
    (y₀ : (Functor.const SimplexCategory).obj Δ[0] ⟶ Y) (n : ℕ)
    {q : SimplexCategoryᵒᵖ} (f : (KanFib (totProj Y n) (totPt Y y₀ n)).obj q)
    (p : SimplexCategory) (r : SimplexCategoryᵒᵖ)
    (α : SkDeltaSimplex n p r) (β : r.unop ⟶ q.unop) :
    ((f.1.app p).app r) (⟨α.1, mem_skDelta_of_le (Nat.le_succ n) α.2⟩, β) =
      ((y₀.app p).app r) (stdSimplex.objEquiv.{0}.symm (const0 r.unop)) :=
  congrArg (fun g => (ConcreteCategory.hom ((g.app p).app r)).toFun (α, β)) f.2

noncomputable def totFibEvalBack (Y : CosimplicialObject SSet.{0})
    (y₀ : (Functor.const SimplexCategory).obj Δ[0] ⟶ Y) (n : ℕ)
    {q : SimplexCategoryᵒᵖ}
    (g : (LoopSpace (n + 1) (matchingFibObj Y y₀ n) (matchingFibPt Y y₀ n)).obj q)
    (p : SimplexCategory) (r : SimplexCategoryᵒᵖ)
    (x : SkDeltaSimplex (n + 1) p r × (r.unop ⟶ q.unop)) : (Y.obj p).obj r := by
  classical
  exact
    if h : ∃ (u : r.unop ⟶ ⦋n⦌) (v : ⦋n⦌ ⟶ p), u ≫ v = x.1.1 then
      ((y₀.app p).app r) (stdSimplex.objEquiv.{0}.symm (const0 r.unop))
    else
      have hr : imRank x.1.1 = n + 1 := by
        have h1 := (skDelta_iff_imRank_le x.1.1).mp x.1.2
        have h2 : ¬ imRank x.1.1 ≤ n := fun hle => h ((skDelta_iff_imRank_le x.1.1).mpr hle)
        omega
      let u : r.unop ⟶ ⦋n + 1⦌ := epiMonoEpi x.1.1 ≫ eqToHom (congrArg SimplexCategory.mk hr)
      let v : ⦋n + 1⦌ ⟶ p := eqToHom (congrArg SimplexCategory.mk hr.symm) ≫ epiMonoMono x.1.1
      ((Y.map v).app r)
        ((g.1.app r (stdSimplex.objEquiv.{0}.symm u, stdSimplex.objEquiv.{0}.symm x.2)).1)

lemma totFibEvalBack_eq (Y : CosimplicialObject SSet.{0})
    (y₀ : (Functor.const SimplexCategory).obj Δ[0] ⟶ Y) (n : ℕ)
    {q : SimplexCategoryᵒᵖ}
    (g : (LoopSpace (n + 1) (matchingFibObj Y y₀ n) (matchingFibPt Y y₀ n)).obj q)
    (p : SimplexCategory) (r : SimplexCategoryᵒᵖ)
    (α : SkDeltaSimplex (n + 1) p r) (β : r.unop ⟶ q.unop)
    (h : ¬ ∃ (u : r.unop ⟶ ⦋n⦌) (v : ⦋n⦌ ⟶ p), u ≫ v = α.1)
    (u : r.unop ⟶ ⦋n + 1⦌) (v : ⦋n + 1⦌ ⟶ p)
    (hu : Function.Surjective u.toOrderHom) (hv : Function.Injective v.toOrderHom)
    (huv : u ≫ v = α.1) :
    totFibEvalBack Y y₀ n g p r (α, β) =
      ((Y.map v).app r)
        ((g.1.app r (stdSimplex.objEquiv.{0}.symm u, stdSimplex.objEquiv.{0}.symm β)).1) := by
  classical
  have hr : imRank α.1 = n + 1 := by
    have h1 := (skDelta_iff_imRank_le α.1).mp α.2
    have h2 : ¬ imRank α.1 ≤ n := fun hle => h ((skDelta_iff_imRank_le α.1).mpr hle)
    omega
  obtain ⟨hu_eq, hv_eq⟩ := epiMono_unique hr u v hu hv huv
  dsimp only [totFibEvalBack]
  rw [dif_neg h, ← hu_eq, ← hv_eq]

lemma totFibEvalBack_nat_r (Y : CosimplicialObject SSet.{0})
    (y₀ : (Functor.const SimplexCategory).obj Δ[0] ⟶ Y) (n : ℕ)
    {q : SimplexCategoryᵒᵖ}
    (g : (LoopSpace (n + 1) (matchingFibObj Y y₀ n) (matchingFibPt Y y₀ n)).obj q)
    (p : SimplexCategory) {r₁ r₂ : SimplexCategoryᵒᵖ} (θ : r₁ ⟶ r₂)
    (x : SkDeltaSimplex (n + 1) p r₁ × (r₁.unop ⟶ q.unop)) :
    totFibEvalBack Y y₀ n g p r₂
      (⟨θ.unop ≫ x.1.1,
        by rcases x.1.2 with ⟨u, v, hv⟩; exact ⟨θ.unop ≫ u, v, by rw [Category.assoc, hv]⟩⟩,
       θ.unop ≫ x.2) =
      (Y.obj p).map θ (totFibEvalBack Y y₀ n g p r₁ x) := by
  classical
  by_cases h₁ : ∃ (u : r₁.unop ⟶ ⦋n⦌) (v : ⦋n⦌ ⟶ p), u ≫ v = x.1.1
  · have h₂ : ∃ (u : r₂.unop ⟶ ⦋n⦌) (v : ⦋n⦌ ⟶ p), u ≫ v = θ.unop ≫ x.1.1 := by
      rcases h₁ with ⟨u, v, huv⟩; exact ⟨θ.unop ≫ u, v, by rw [Category.assoc, huv]⟩
    dsimp only [totFibEvalBack]
    rw [dif_pos h₁, dif_pos h₂]
    refine Eq.trans ?_ (sset_nat (y₀.app p) θ (stdSimplex.objEquiv.{0}.symm (const0 r₁.unop)))
    apply congrArg ((y₀.app p).app r₂)
    change stdSimplex.objEquiv.{0}.symm (const0 r₂.unop) =
      (Δ[0] : SSet.{0}).map θ (stdSimplex.objEquiv.{0}.symm (const0 r₁.unop))
    rw [stdSimplex.map_apply, Equiv.apply_symm_apply, comp_const0]
  · have hr₁ : imRank x.1.1 = n + 1 := by
      have ha := (skDelta_iff_imRank_le x.1.1).mp x.1.2
      have hb : ¬ imRank x.1.1 ≤ n := fun hle => h₁ ((skDelta_iff_imRank_le x.1.1).mpr hle)
      omega
    let eq1 : ⦋imRank x.1.1⦌ ⟶ ⦋n + 1⦌ := eqToHom (congrArg SimplexCategory.mk hr₁)
    let eq2 : ⦋n + 1⦌ ⟶ ⦋imRank x.1.1⦌ := eqToHom (congrArg SimplexCategory.mk hr₁.symm)
    let u₁ : r₁.unop ⟶ ⦋n + 1⦌ := epiMonoEpi x.1.1 ≫ eq1
    let v₁ : ⦋n + 1⦌ ⟶ p := eq2 ≫ epiMonoMono x.1.1
    have hv₁_inj : Function.Injective v₁.toOrderHom := by
      intro a b hab
      have hsub := epiMonoMono_inj x.1.1 hab
      have h2 : eq2 ≫ eq1 = 𝟙 ⦋n + 1⦌ := by simp [eq1, eq2]
      have h3 := congrArg (fun k => k.toOrderHom a) h2
      have h4 := congrArg (fun k => k.toOrderHom b) h2
      change eq1.toOrderHom (eq2.toOrderHom a) = a at h3
      change eq1.toOrderHom (eq2.toOrderHom b) = b at h4
      rw [← h3, ← h4, hsub]
    have huv₁ : u₁ ≫ v₁ = x.1.1 := by
      dsimp only [u₁, v₁, eq1, eq2]
      rw [Category.assoc, ← Category.assoc (eqToHom _), eqToHom_trans,
        eqToHom_refl, Category.id_comp, epiMono_fac]
    have hrhs : (Y.obj p).map θ (totFibEvalBack Y y₀ n g p r₁ x) =
        ((Y.map v₁).app r₂) ((g.1.app r₂
          (stdSimplex.objEquiv.{0}.symm (θ.unop ≫ u₁),
           stdSimplex.objEquiv.{0}.symm (θ.unop ≫ x.2))).1) := by
      dsimp only [totFibEvalBack]
      rw [dif_neg h₁]
      refine Eq.trans (sset_nat (Y.map v₁) θ _).symm ?_
      apply congrArg ((Y.map v₁).app r₂)
      have hgnat := congrArg Subtype.val (sset_nat g.1 θ
        (stdSimplex.objEquiv.{0}.symm u₁, stdSimplex.objEquiv.{0}.symm x.2))
      refine Eq.trans hgnat.symm ?_
      apply congrArg (fun k => (g.1.app r₂ k).1)
      refine (tensor_std_map θ _).trans ?_
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [hrhs]
    by_cases h₂ : ∃ (u : r₂.unop ⟶ ⦋n⦌) (v : ⦋n⦌ ⟶ p), u ≫ v = θ.unop ≫ x.1.1
    · have hfu_bdry : stdSimplex.objEquiv.{0}.symm (θ.unop ≫ u₁) ∈
          (∂Δ[n + 1] : (Δ[n + 1] : SSet.{0}).Subcomplex).obj r₂ := by
        rw [← skDelta_succ_self_iff_boundary]
        rw [skDelta_iff_card_le] at h₂ ⊢
        have hcard_eq : (imSet (θ.unop ≫ u₁)).card = (imSet (θ.unop ≫ x.1.1)).card := by
          have h1 : imSet (θ.unop ≫ x.1.1) = (imSet (θ.unop ≫ u₁)).image v₁.toOrderHom := by
            ext y
            simp only [imSet, Finset.mem_image, Finset.mem_univ, true_and]
            rw [← huv₁]
            constructor
            · rintro ⟨j, rfl⟩; exact ⟨(θ.unop ≫ u₁).toOrderHom j, ⟨j, rfl⟩, rfl⟩
            · rintro ⟨z, ⟨j, rfl⟩, rfl⟩; exact ⟨j, rfl⟩
          rw [h1, Finset.card_image_of_injective _ hv₁_inj]
        rw [hcard_eq]; exact h₂
      have hgz : (g.1.app r₂ (stdSimplex.objEquiv.{0}.symm (θ.unop ≫ u₁),
          stdSimplex.objEquiv.{0}.symm (θ.unop ≫ x.2))).1 =
          (Y.obj ⦋n + 1⦌).map (op (const0 r₂.unop)) (y0Pt Y y₀ (n + 1)) :=
        congrArg Subtype.val (g.2 r₂
          (stdSimplex.objEquiv.{0}.symm (θ.unop ≫ u₁),
           stdSimplex.objEquiv.{0}.symm (θ.unop ≫ x.2)) hfu_bdry)
      rw [hgz, y0_map_const0 Y y₀ (n + 1) r₂]
      dsimp only [totFibEvalBack]
      rw [dif_pos h₂]
      exact cosimp_nat y₀ v₁ r₂ (stdSimplex.objEquiv.{0}.symm (const0 r₂.unop))
    · have hfu_surj : Function.Surjective (θ.unop ≫ u₁).toOrderHom := by
        have hnb : ¬ stdSimplex.objEquiv.{0}.symm (θ.unop ≫ u₁) ∈
            (∂Δ[n + 1] : (Δ[n + 1] : SSet.{0}).Subcomplex).obj r₂ := by
          intro hbd
          apply h₂
          obtain ⟨a, b, hab⟩ := (skDelta_succ_self_iff_boundary _).mpr hbd
          exact ⟨a, b ≫ v₁, by rw [← Category.assoc, hab, Category.assoc, huv₁]⟩
        intro y
        by_contra hny
        apply hnb
        change ¬ Function.Surjective
          (stdSimplex.asOrderHom (stdSimplex.objEquiv.{0}.symm (θ.unop ≫ u₁)))
        intro hsu
        rcases hsu y with ⟨z, hz⟩
        exact hny ⟨z, (stdSimplex_asOrderHom_symm (θ.unop ≫ u₁) z).symm.trans hz⟩
      exact totFibEvalBack_eq Y y₀ n g p r₂ ⟨θ.unop ≫ x.1.1, _⟩ (θ.unop ≫ x.2) h₂
        (θ.unop ≫ u₁) v₁ hfu_surj hv₁_inj (by rw [Category.assoc, huv₁])

lemma totFibEvalBack_nat_p (Y : CosimplicialObject SSet.{0})
    (y₀ : (Functor.const SimplexCategory).obj Δ[0] ⟶ Y) (n : ℕ)
    {q : SimplexCategoryᵒᵖ}
    (g : (LoopSpace (n + 1) (matchingFibObj Y y₀ n) (matchingFibPt Y y₀ n)).obj q)
    {p₁ p₂ : SimplexCategory} (φ : p₁ ⟶ p₂) (r : SimplexCategoryᵒᵖ)
    (x : SkDeltaSimplex (n + 1) p₁ r × (r.unop ⟶ q.unop)) :
    totFibEvalBack Y y₀ n g p₂ r
      (⟨x.1.1 ≫ φ, by rcases x.1.2 with ⟨u, v, hv⟩; exact ⟨u, v ≫ φ, by rw [← Category.assoc, hv]⟩⟩,
       x.2) =
      (Y.map φ).app r (totFibEvalBack Y y₀ n g p₁ r x) := by
  classical
  by_cases h₁ : ∃ (u : r.unop ⟶ ⦋n⦌) (v : ⦋n⦌ ⟶ p₁), u ≫ v = x.1.1
  · have h₂ : ∃ (u : r.unop ⟶ ⦋n⦌) (v : ⦋n⦌ ⟶ p₂), u ≫ v = x.1.1 ≫ φ := by
      rcases h₁ with ⟨u, v, huv⟩; exact ⟨u, v ≫ φ, by rw [← Category.assoc, huv]⟩
    dsimp only [totFibEvalBack]
    rw [dif_pos h₁, dif_pos h₂]
    exact cosimp_nat y₀ φ r (stdSimplex.objEquiv.{0}.symm (const0 r.unop))
  · have hr₁ : imRank x.1.1 = n + 1 := by
      have ha := (skDelta_iff_imRank_le x.1.1).mp x.1.2
      have hb : ¬ imRank x.1.1 ≤ n := fun hle => h₁ ((skDelta_iff_imRank_le x.1.1).mpr hle)
      omega
    let eq1 : ⦋imRank x.1.1⦌ ⟶ ⦋n + 1⦌ := eqToHom (congrArg SimplexCategory.mk hr₁)
    let eq2 : ⦋n + 1⦌ ⟶ ⦋imRank x.1.1⦌ := eqToHom (congrArg SimplexCategory.mk hr₁.symm)
    let u₁ : r.unop ⟶ ⦋n + 1⦌ := epiMonoEpi x.1.1 ≫ eq1
    let v₁ : ⦋n + 1⦌ ⟶ p₁ := eq2 ≫ epiMonoMono x.1.1
    have hu₁_surj : Function.Surjective u₁.toOrderHom := by
      intro y
      rcases epiMonoEpi_surj x.1.1 (eq2.toOrderHom y) with ⟨j, hj⟩
      refine ⟨j, ?_⟩
      change eq1.toOrderHom ((epiMonoEpi x.1.1).toOrderHom j) = y
      rw [hj]
      have h2 : eq2 ≫ eq1 = 𝟙 ⦋n + 1⦌ := by simp [eq1, eq2]
      exact congrArg (fun k => k.toOrderHom y) h2
    have huv₁ : u₁ ≫ v₁ = x.1.1 := by
      dsimp only [u₁, v₁, eq1, eq2]
      rw [Category.assoc, ← Category.assoc (eqToHom _), eqToHom_trans,
        eqToHom_refl, Category.id_comp, epiMono_fac]
    have hrhs : (Y.map φ).app r (totFibEvalBack Y y₀ n g p₁ r x) =
        ((Y.map (v₁ ≫ φ)).app r)
          ((g.1.app r (stdSimplex.objEquiv.{0}.symm u₁, stdSimplex.objEquiv.{0}.symm x.2)).1) := by
      dsimp only [totFibEvalBack]
      rw [dif_neg h₁]
      exact (cosimp_map_comp v₁ φ r _).symm
    rw [hrhs]
    by_cases h₂ : ∃ (u : r.unop ⟶ ⦋n⦌) (v : ⦋n⦌ ⟶ p₂), u ≫ v = x.1.1 ≫ φ
    · let s := imRank (v₁ ≫ φ)
      let σ : ⦋n + 1⦌ ⟶ ⦋s⦌ := epiMonoEpi (v₁ ≫ φ)
      let w : ⦋s⦌ ⟶ p₂ := epiMonoMono (v₁ ≫ φ)
      have hσw : σ ≫ w = v₁ ≫ φ := epiMono_fac (v₁ ≫ φ)
      have hs_lt : s < n + 1 := by
        have hcard : (imSet (v₁ ≫ φ)).card = (imSet (x.1.1 ≫ φ)).card := by
          have h1 : imSet (x.1.1 ≫ φ) = imSet (v₁ ≫ φ) := by
            ext y
            simp only [imSet, Finset.mem_image, Finset.mem_univ, true_and]
            rw [← huv₁, Category.assoc]
            constructor
            · rintro ⟨j, rfl⟩; exact ⟨u₁.toOrderHom j, rfl⟩
            · rintro ⟨z, rfl⟩; rcases hu₁_surj z with ⟨j, rfl⟩; exact ⟨j, rfl⟩
          rw [h1]
        have hle := (skDelta_iff_card_le (x.1.1 ≫ φ)).mp h₂
        have hceq := imSet_card_eq (v₁ ≫ φ)
        change (imSet (v₁ ≫ φ)).card = s + 1 at hceq
        omega
      let z := (g.1.app r (stdSimplex.objEquiv.{0}.symm u₁, stdSimplex.objEquiv.{0}.symm x.2)).1
      have hcomp : ((Y.map (v₁ ≫ φ)).app r) z = ((Y.map w).app r) (((Y.map σ).app r) z) := by
        rw [← hσw]; exact cosimp_map_comp σ w r z
      rw [hcomp]
      have hZ := congrArg (fun k => k.1 s hs_lt σ (epiMonoEpi_surj (v₁ ≫ φ)))
        (g.1.app r (stdSimplex.objEquiv.{0}.symm u₁, stdSimplex.objEquiv.{0}.symm x.2)).2
      change ((Y.map σ).app r) _ =
        (Y.obj ⦋s⦌).map (op (const0 r.unop))
          (((Y.map σ).app (op ⦋0⦌)) (y0Pt Y y₀ (n + 1))) at hZ
      rw [hZ]
      have hy0s : (Y.obj ⦋s⦌).map (op (const0 r.unop))
          (((Y.map σ).app (op ⦋0⦌)) (y0Pt Y y₀ (n + 1))) =
          ((y₀.app ⦋s⦌).app r) (stdSimplex.objEquiv.{0}.symm (const0 r.unop)) := by
        rw [← y0_map_const0 Y y₀ s r]
        congr 1
        exact (cosimp_nat y₀ σ (op ⦋0⦌) (stdSimplex.objEquiv.{0}.symm (𝟙 ⦋0⦌))).symm
      rw [hy0s]
      dsimp only [totFibEvalBack]
      rw [dif_pos h₂]
      exact cosimp_nat y₀ w r (stdSimplex.objEquiv.{0}.symm (const0 r.unop))
    · have hvφ_inj : Function.Injective (v₁ ≫ φ).toOrderHom := by
        by_contra hni
        apply h₂
        rw [skDelta_iff_card_le]
        have hlt : (imSet (v₁ ≫ φ)).card < n + 2 := by
          have hne : ∃ a b : Fin (⦋n + 1⦌.len + 1), a ≠ b ∧
              (v₁ ≫ φ).toOrderHom a = (v₁ ≫ φ).toOrderHom b := by
            by_contra h
            apply hni
            intro a b hab
            by_contra hne'
            exact h ⟨a, b, hne', hab⟩
          rcases hne with ⟨a, b, hab, heq⟩
          have hsub : imSet (v₁ ≫ φ) ⊆ (Finset.univ.erase b).image (v₁ ≫ φ).toOrderHom := by
            intro y hy
            rcases Finset.mem_image.mp hy with ⟨z, _, rfl⟩
            by_cases hzb : z = b
            · subst hzb
              exact Finset.mem_image.mpr ⟨a, Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩, heq⟩
            · exact Finset.mem_image.mpr ⟨z, Finset.mem_erase.mpr ⟨hzb, Finset.mem_univ z⟩, rfl⟩
          have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
          rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_fin] at hle
          change (imSet (v₁ ≫ φ)).card ≤ n + 2 - 1 at hle
          omega
        have hsub2 : imSet (x.1.1 ≫ φ) ⊆ imSet (v₁ ≫ φ) := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
          rw [← huv₁, Category.assoc]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ (u₁.toOrderHom j))
        exact (Finset.card_le_card hsub2).trans (Nat.le_of_lt_succ hlt)
      exact totFibEvalBack_eq Y y₀ n g p₂ r ⟨x.1.1 ≫ φ, _⟩ x.2 h₂ u₁ (v₁ ≫ φ) hu₁_surj hvφ_inj
        (by rw [← Category.assoc, huv₁])

noncomputable def totFibHom (Y : CosimplicialObject SSet.{0})
    (y₀ : (Functor.const SimplexCategory).obj Δ[0] ⟶ Y) (n : ℕ) :
    KanFib (totProj Y n) (totPt Y y₀ n) ⟶
      LoopSpace (n + 1) (matchingFibObj Y y₀ n) (matchingFibPt Y y₀ n) where
  app q := TypeCat.ofHom fun f =>
    ⟨{ app := fun r => TypeCat.ofHom fun x =>
         ⟨((f.1.app ⦋n + 1⦌).app r)
            (⟨stdSimplex.objEquiv.{0} x.1, mem_skDelta_self _⟩, stdSimplex.objEquiv.{0} x.2),
          by
            apply Subtype.ext
            funext k hk σ hσ
            change ((Y.map σ).app r) (((f.1.app ⦋n + 1⦌).app r) _) =
              (Y.obj ⦋k⦌).map (op (const0 r.unop))
                (((Y.map σ).app (op ⦋0⦌)) (y0Pt Y y₀ (n + 1)))
            refine Eq.trans (cosimp_nat f.1 σ r _).symm ?_
            refine Eq.trans (totFib_eq_y0 Y y₀ n f ⦋k⦌ r
              ⟨stdSimplex.objEquiv.{0} x.1 ≫ σ,
                mem_skDelta_of_le (Nat.le_of_lt_succ hk) (mem_skDelta_self _)⟩
              (stdSimplex.objEquiv.{0} x.2)) ?_
            rw [← y0_map_const0 Y y₀ k r]
            congr 1
            exact cosimp_nat y₀ σ (op ⦋0⦌) (stdSimplex.objEquiv.{0}.symm (𝟙 ⦋0⦌))⟩
       naturality := fun _ _ θ => ConcreteCategory.hom_ext (C := Type) _ _ fun x =>
         Subtype.ext (by
           refine Eq.trans ?_ (sset_nat (f.1.app ⦋n + 1⦌) θ
             (⟨stdSimplex.objEquiv.{0} x.1, mem_skDelta_self _⟩, stdSimplex.objEquiv.{0} x.2))
           apply congrArg ((f.1.app ⦋n + 1⦌).app _)
           exact Prod.ext
             (Subtype.ext ((congrArg stdSimplex.objEquiv.{0} (stdSimplex.map_apply θ x.1)).trans
               (Equiv.apply_symm_apply _ _)))
             ((congrArg stdSimplex.objEquiv.{0} (stdSimplex.map_apply θ x.2)).trans
               (Equiv.apply_symm_apply _ _))) },
     fun r x hx => Subtype.ext (by
       have hα := (skDelta_succ_self_iff_boundary (stdSimplex.objEquiv.{0} x.1)).mpr
         (by rwa [Equiv.symm_apply_apply])
       refine Eq.trans (totFib_eq_y0 Y y₀ n f ⦋n + 1⦌ r ⟨stdSimplex.objEquiv.{0} x.1, hα⟩
         (stdSimplex.objEquiv.{0} x.2)) ?_
       exact (y0_map_const0 Y y₀ (n + 1) r).symm)⟩
  naturality _ _ θ := ConcreteCategory.hom_ext (C := Type) _ _ fun f =>
    Subtype.ext (sset_hom_ext fun r x => Subtype.ext (by
      change ((f.1.app ⦋n + 1⦌).app r)
          (⟨stdSimplex.objEquiv.{0} x.1, mem_skDelta_self _⟩,
           stdSimplex.objEquiv.{0} x.2 ≫ θ.unop) =
        ((f.1.app ⦋n + 1⦌).app r)
          (⟨stdSimplex.objEquiv.{0} x.1, mem_skDelta_self _⟩,
           stdSimplex.objEquiv.{0} (stdSimplex.objEquiv.{0}.symm
             (stdSimplex.objEquiv.{0} x.2 ≫ θ.unop)))
      rw [Equiv.apply_symm_apply]))

noncomputable def totFibInv (Y : CosimplicialObject SSet.{0})
    (y₀ : (Functor.const SimplexCategory).obj Δ[0] ⟶ Y) (n : ℕ) :
    LoopSpace (n + 1) (matchingFibObj Y y₀ n) (matchingFibPt Y y₀ n) ⟶
      KanFib (totProj Y n) (totPt Y y₀ n) where
  app q := TypeCat.ofHom fun g =>
    ⟨{ app := fun p =>
         { app := fun r => TypeCat.ofHom (totFibEvalBack Y y₀ n g p r)
           naturality := fun _ _ θ => ConcreteCategory.hom_ext (C := Type) _ _ fun x =>
             totFibEvalBack_nat_r Y y₀ n g p θ x }
       naturality := fun _ _ φ => sset_hom_ext fun r x =>
         totFibEvalBack_nat_p Y y₀ n g φ r x },
     cosimp_hom_ext fun p r (x : SkDeltaSimplex n p r × (r.unop ⟶ q.unop)) => by
       classical
       change totFibEvalBack Y y₀ n g p r
         (⟨x.1.1, mem_skDelta_of_le (Nat.le_succ n) x.1.2⟩, x.2) = _
       dsimp only [totFibEvalBack]
       rw [dif_pos x.1.2]
       rfl⟩
  naturality _ _ θ := ConcreteCategory.hom_ext (C := Type) _ _ fun g =>
    Subtype.ext (cosimp_hom_ext fun p r
        (x : SkDeltaSimplex (n + 1) p r × (r.unop ⟶ _)) => by
      classical
      change totFibEvalBack Y y₀ n
        ((LoopSpace (n + 1) (matchingFibObj Y y₀ n) (matchingFibPt Y y₀ n)).map θ g) p r x =
        totFibEvalBack Y y₀ n g p r (x.1, x.2 ≫ θ.unop)
      by_cases h : ∃ (u : r.unop ⟶ ⦋n⦌) (v : ⦋n⦌ ⟶ p), u ≫ v = x.1.1
      · dsimp only [totFibEvalBack]; rw [dif_pos h, dif_pos h]
      · dsimp only [totFibEvalBack]; rw [dif_neg h, dif_neg h]
        congr 2)

noncomputable def totFibIso (Y : CosimplicialObject SSet.{0})
    (y₀ : (Functor.const SimplexCategory).obj Δ[0] ⟶ Y) (n : ℕ) :
    KanFib (totProj Y n) (totPt Y y₀ n) ≅
      LoopSpace (n + 1) (matchingFibObj Y y₀ n) (matchingFibPt Y y₀ n) where
  hom := totFibHom Y y₀ n
  inv := totFibInv Y y₀ n
  hom_inv_id := sset_hom_ext fun q f => Subtype.ext (cosimp_hom_ext fun p r
      (x : SkDeltaSimplex (n + 1) p r × (r.unop ⟶ q.unop)) => by
    classical
    change totFibEvalBack Y y₀ n ((totFibHom Y y₀ n).app q f) p r x = ((f.1.app p).app r) x
    by_cases h : ∃ (u : r.unop ⟶ ⦋n⦌) (v : ⦋n⦌ ⟶ p), u ≫ v = x.1.1
    · dsimp only [totFibEvalBack]
      rw [dif_pos h]
      exact (totFib_eq_y0 Y y₀ n f p r ⟨x.1.1, h⟩ x.2).symm
    · have hr₁ : imRank x.1.1 = n + 1 := by
        have ha := (skDelta_iff_imRank_le x.1.1).mp x.1.2
        have hb : ¬ imRank x.1.1 ≤ n := fun hle => h ((skDelta_iff_imRank_le x.1.1).mpr hle)
        omega
      let u₁ : r.unop ⟶ ⦋n + 1⦌ :=
        epiMonoEpi x.1.1 ≫ eqToHom (congrArg SimplexCategory.mk hr₁)
      let v₁ : ⦋n + 1⦌ ⟶ p :=
        eqToHom (congrArg SimplexCategory.mk hr₁.symm) ≫ epiMonoMono x.1.1
      have huv₁ : u₁ ≫ v₁ = x.1.1 := by
        dsimp only [u₁, v₁]
        rw [Category.assoc, ← Category.assoc (eqToHom _), eqToHom_trans,
          eqToHom_refl, Category.id_comp, epiMono_fac]
      dsimp only [totFibEvalBack]
      rw [dif_neg h]
      change ((Y.map v₁).app r) (((f.1.app ⦋n + 1⦌).app r)
          (⟨stdSimplex.objEquiv.{0} (stdSimplex.objEquiv.{0}.symm u₁), mem_skDelta_self _⟩,
           stdSimplex.objEquiv.{0} (stdSimplex.objEquiv.{0}.symm x.2))) = ((f.1.app p).app r) x
      refine Eq.trans (cosimp_nat f.1 v₁ r _).symm ?_
      exact congrArg ((f.1.app p).app r)
        (Prod.ext
          (Subtype.ext (by
            change stdSimplex.objEquiv.{0} (stdSimplex.objEquiv.{0}.symm u₁) ≫ v₁ = x.1.1
            rw [Equiv.apply_symm_apply, huv₁]))
          (by
            change stdSimplex.objEquiv.{0} (stdSimplex.objEquiv.{0}.symm x.2) = x.2
            exact Equiv.apply_symm_apply _ _)))
  inv_hom_id := sset_hom_ext fun q g => Subtype.ext (sset_hom_ext fun r x =>
    Subtype.ext (by
      classical
      change totFibEvalBack Y y₀ n g ⦋n + 1⦌ r
          (⟨stdSimplex.objEquiv.{0} x.1, mem_skDelta_self _⟩, stdSimplex.objEquiv.{0} x.2) =
        (g.1.app r x).1
      by_cases h : ∃ (u : r.unop ⟶ ⦋n⦌) (v : ⦋n⦌ ⟶ ⦋n + 1⦌),
          u ≫ v = stdSimplex.objEquiv.{0} x.1
      · dsimp only [totFibEvalBack]
        rw [dif_pos h]
        have hbd : x.1 ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{0}).Subcomplex).obj r := by
          have := (skDelta_succ_self_iff_boundary (stdSimplex.objEquiv.{0} x.1)).mp h
          rwa [Equiv.symm_apply_apply] at this
        have hgz : (g.1.app r x).1 =
            (Y.obj ⦋n + 1⦌).map (op (const0 r.unop)) (y0Pt Y y₀ (n + 1)) :=
          congrArg Subtype.val (g.2 r x hbd)
        rw [hgz, y0_map_const0 Y y₀ (n + 1) r]
      · have hsurj : Function.Surjective (stdSimplex.objEquiv.{0} x.1).toOrderHom := by
          have hnb : ¬ x.1 ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{0}).Subcomplex).obj r := by
            intro hbd
            apply h
            exact (skDelta_succ_self_iff_boundary (stdSimplex.objEquiv.{0} x.1)).mpr
              (by rwa [Equiv.symm_apply_apply])
          intro y
          by_contra hny
          apply hnb
          change ¬ Function.Surjective (stdSimplex.asOrderHom x.1)
          intro hsu
          rcases hsu y with ⟨a, ha⟩
          exact hny ⟨a, (stdSimplex_asOrderHom_eq x.1 a).symm.trans ha⟩
        rw [totFibEvalBack_eq Y y₀ n g ⦋n + 1⦌ r ⟨stdSimplex.objEquiv.{0} x.1, mem_skDelta_self _⟩
          (stdSimplex.objEquiv.{0} x.2) h (stdSimplex.objEquiv.{0} x.1) (𝟙 ⦋n + 1⦌)
          hsurj Function.injective_id (Category.comp_id _), cosimp_map_id]
        apply congrArg (fun k => (g.1.app r k).1)
        exact Prod.ext (Equiv.symm_apply_apply _ _) (Equiv.symm_apply_apply _ _)))

lemma totFibHom_base (Y : CosimplicialObject SSet.{0})
    (y₀ : (Functor.const SimplexCategory).obj Δ[0] ⟶ Y) (n : ℕ) :
    (totFibIso Y y₀ n).hom.app (op ⦋0⦌)
      (kanFibBase (totProj Y n) (totPt Y y₀ (n + 1))) =
      loopPt (n + 1) (matchingFibObj Y y₀ n) (matchingFibPt Y y₀ n) := by
  apply Subtype.ext
  apply sset_hom_ext
  intro r _
  apply Subtype.ext
  exact (y0_map_const0 Y y₀ (n + 1) r).symm

/-! ### Direct Simplicial Eckmann–Hilton on `LoopSpace (n + 1) Z z₀` -/

def isExactFace {k : ℕ} (j : Fin (k + 2)) {r : SimplexCategory} (α : r ⟶ ⦋k + 1⦌) : Prop :=
  (∀ t, α.toOrderHom t ≠ j) ∧ ∀ y : Fin (k + 2), y ≠ j → ∃ t, α.toOrderHom t = y

lemma isExactFace_unique {k : ℕ} {j₁ j₂ : Fin (k + 2)} {r : SimplexCategory} {α : r ⟶ ⦋k + 1⦌}
    (h₁ : isExactFace j₁ α) (h₂ : isExactFace j₂ α) : j₁ = j₂ := by
  by_contra hne
  rcases h₂.2 j₁ hne with ⟨t, ht⟩
  exact h₁.1 t ht

lemma isExactFace_of_comp {k : ℕ} {j : Fin (k + 2)} {r₁ r₂ : SimplexCategory}
    {f : r₂ ⟶ r₁} {α : r₁ ⟶ ⦋k + 1⦌} (hns : ¬ Function.Surjective α.toOrderHom)
    (h : isExactFace j (f ≫ α)) : isExactFace j α := by
  refine ⟨fun t ht => ?_, fun y hy => ?_⟩
  · apply hns
    intro y
    by_cases hyj : y = j
    · exact ⟨t, hyj ▸ ht⟩
    · rcases h.2 y hyj with ⟨s, hs⟩
      exact ⟨f.toOrderHom s, hs⟩
  · rcases h.2 y hy with ⟨s, hs⟩
    exact ⟨f.toOrderHom s, hs⟩

lemma factorDelta_mem_boundary_of_not_exact {k : ℕ} {j : Fin (k + 2)} {r : SimplexCategoryᵒᵖ}
    {α : r.unop ⟶ ⦋k + 1⦌} (hm : ∀ t, α.toOrderHom t ≠ j) (hne : ¬ isExactFace j α) :
    stdSimplex.objEquiv.{0}.symm (factorDelta j α hm) ∈
      (∂Δ[k] : (Δ[k] : SSet.{0}).Subcomplex).obj r := by
  change ¬ Function.Surjective
    (stdSimplex.asOrderHom (stdSimplex.objEquiv.{0}.symm (factorDelta j α hm)))
  intro hsu
  apply hne
  refine ⟨hm, fun y hy => ?_⟩
  rcases Fin.exists_succAbove_eq hy with ⟨z, hz⟩
  rcases hsu z with ⟨t, ht⟩
  have ht' : (factorDelta j α hm).toOrderHom t = z :=
    (stdSimplex_asOrderHom_symm (factorDelta j α hm) t).symm.trans ht
  refine ⟨t, ?_⟩
  have hc := congrArg (fun g => g.toOrderHom t) (factorDelta_comp j α hm)
  change Fin.succAbove j ((factorDelta j α hm).toOrderHom t) = α.toOrderHom t at hc
  rw [← hc, ht', hz]

lemma loop1_loopSpace_eq_const_of_bdry {m : ℕ} {Z : SSet.{0}} {z₀ : Z _⦋0⦌}
    (a : Loop1 (LoopSpace m Z z₀) (loopPt m Z z₀))
    {r : SimplexCategoryᵒᵖ} (x : ((Δ[m] : SSet.{0}) ⊗ (Δ[1] : SSet.{0})).obj r)
    (hx : x.1 ∈ (∂Δ[m] : (Δ[m] : SSet.{0}).Subcomplex).obj r ∨
      x.2 ∈ (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).obj r) :
    a.1.1.app r x = Z.map (op (const0 r.unop)) z₀ := by
  rcases hx with hα | hβ
  · exact a.1.2 r x hα
  · have hns : ¬ Function.Surjective (stdSimplex.objEquiv.{0} x.2).toOrderHom := by
      intro hsu
      apply hβ
      intro y
      rcases hsu y with ⟨t, ht⟩
      exact ⟨t, (stdSimplex_asOrderHom_eq x.2 t).trans ht⟩
    have hmiss : (∀ t, (stdSimplex.objEquiv.{0} x.2).toOrderHom t ≠ 1) ∨
        (∀ t, (stdSimplex.objEquiv.{0} x.2).toOrderHom t ≠ 0) := by
      by_contra h
      push Not at h
      apply hns
      intro y
      fin_cases y
      · exact h.2
      · exact h.1
    rcases hmiss with hm1 | hm0
    · have hfac : stdSimplex.objEquiv.{0} x.2 = const0 r.unop ≫ SimplexCategory.δ 1 := by
        rw [← factorDelta_comp 1 (stdSimplex.objEquiv.{0} x.2) hm1,
          eq_const0 (factorDelta 1 _ hm1)]
      have hd1 := congrArg
        (fun g => g.1.app r (x.1, stdSimplex.objEquiv.{0}.symm (const0 r.unop))) a.2.1
      change a.1.1.app r (x.1, stdSimplex.objEquiv.{0}.symm
          (stdSimplex.objEquiv.{0} (stdSimplex.objEquiv.{0}.symm (const0 r.unop)) ≫
            SimplexCategory.δ 1)) = Z.map (op (const0 r.unop)) z₀ at hd1
      rw [Equiv.apply_symm_apply, ← hfac, Equiv.symm_apply_apply] at hd1
      exact hd1
    · have hfac : stdSimplex.objEquiv.{0} x.2 = const0 r.unop ≫ SimplexCategory.δ 0 := by
        rw [← factorDelta_comp 0 (stdSimplex.objEquiv.{0} x.2) hm0,
          eq_const0 (factorDelta 0 _ hm0)]
      have hd0 := congrArg
        (fun g => g.1.app r (x.1, stdSimplex.objEquiv.{0}.symm (const0 r.unop))) a.2.2
      change a.1.1.app r (x.1, stdSimplex.objEquiv.{0}.symm
          (stdSimplex.objEquiv.{0} (stdSimplex.objEquiv.{0}.symm (const0 r.unop)) ≫
            SimplexCategory.δ 0)) = Z.map (op (const0 r.unop)) z₀ at hd0
      rw [Equiv.apply_symm_apply, ← hfac, Equiv.symm_apply_apply] at hd0
      exact hd0

lemma comp_δ_mem_bdry {k : ℕ} (j : Fin (k + 2)) {r : SimplexCategoryᵒᵖ} (γ : r.unop ⟶ ⦋k⦌) :
    stdSimplex.objEquiv.{0}.symm (γ ≫ SimplexCategory.δ j) ∈
      (∂Δ[k + 1] : (Δ[k + 1] : SSet.{0}).Subcomplex).obj r := by
  change ¬ Function.Surjective (stdSimplex.asOrderHom _)
  intro hsu
  rcases hsu j with ⟨t, ht⟩
  have ht' := (stdSimplex_asOrderHom_symm (γ ≫ SimplexCategory.δ j) t).symm.trans ht
  exact Fin.succAbove_ne j (γ.toOrderHom t) ht'

lemma sc_δ2_σ1 (k : ℕ) :
    SimplexCategory.δ (2 : Fin (k + 3)) ≫ SimplexCategory.σ (1 : Fin (k + 2)) = 𝟙 ⦋k + 1⦌ := by
  have h : (1 : Fin (k + 2)).succ = (2 : Fin (k + 3)) :=
    Fin.ext (by
      change (1 % (k + 2)) + 1 = 2 % (k + 3)
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)])
  rw [← h]; exact SimplexCategory.δ_comp_σ_succ (i := (1 : Fin (k + 2)))

lemma sc_δ1_σ1 (k : ℕ) :
    SimplexCategory.δ (1 : Fin (k + 3)) ≫ SimplexCategory.σ (1 : Fin (k + 2)) = 𝟙 ⦋k + 1⦌ := by
  have h : (1 : Fin (k + 2)).castSucc = (1 : Fin (k + 3)) :=
    Fin.ext (by
      change 1 % (k + 2) = 1 % (k + 3)
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)])
  rw [← h]; exact SimplexCategory.δ_comp_σ_self (i := (1 : Fin (k + 2)))

lemma sc_δ1_σ0 (k : ℕ) :
    SimplexCategory.δ (1 : Fin (k + 3)) ≫ SimplexCategory.σ (0 : Fin (k + 2)) = 𝟙 ⦋k + 1⦌ := by
  have h : (0 : Fin (k + 2)).succ = (1 : Fin (k + 3)) :=
    Fin.ext (by
      change (0 % (k + 2)) + 1 = 1 % (k + 3)
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)])
  rw [← h]; exact SimplexCategory.δ_comp_σ_succ (i := (0 : Fin (k + 2)))

lemma sc_δ0_σ0 (k : ℕ) :
    SimplexCategory.δ (0 : Fin (k + 3)) ≫ SimplexCategory.σ (0 : Fin (k + 2)) = 𝟙 ⦋k + 1⦌ :=
  SimplexCategory.δ_comp_σ_self (i := (0 : Fin (k + 2)))

lemma δ_comp_σ1_mem_bdry {n : ℕ} (j : Fin (n + 3)) (hj1 : j ≠ 1) (hj2 : j ≠ 2)
    {r : SimplexCategoryᵒᵖ} (γ : r.unop ⟶ ⦋n + 1⦌) :
    stdSimplex.objEquiv.{0}.symm (γ ≫ SimplexCategory.δ j ≫ SimplexCategory.σ (1 : Fin (n + 2))) ∈
      (∂Δ[n + 1] : (Δ[n + 1] : SSet.{0}).Subcomplex).obj r := by
  by_cases hj0 : j = 0
  · subst hj0
    have heq : SimplexCategory.δ (0 : Fin (n + 3)) ≫ SimplexCategory.σ (1 : Fin (n + 2)) =
        SimplexCategory.σ (0 : Fin (n + 1)) ≫ SimplexCategory.δ (0 : Fin (n + 2)) :=
      SimplexCategory.δ_comp_σ_of_le (n := n) (i := (0 : Fin (n + 2))) (j := (0 : Fin (n + 1)))
        (Fin.zero_le _)
    rw [heq, ← Category.assoc]
    exact comp_δ_mem_bdry (0 : Fin (n + 2)) (γ ≫ SimplexCategory.σ 0)
  · have hjge3 : 3 ≤ j.1 := by
      have h0 : j.1 ≠ 0 := fun h => hj0 (Fin.ext h)
      have h1 : j.1 ≠ 1 := fun h => hj1 (Fin.ext h)
      have h2 : j.1 ≠ 2 := fun h => hj2 (Fin.ext h)
      omega
    cases n with
    | zero => have := j.2; omega
    | succ k =>
      let j' : Fin (k + 3) := ⟨j.1 - 1, by have := j.2; omega⟩
      have hjeq : j'.succ = j := Fin.ext (by change (j.1 - 1) + 1 = j.1; omega)
      have hgt : (1 : Fin (k + 2)).castSucc < j' := Fin.mk_lt_mk.mpr (by
        have h1val : ((1 : Fin (k + 2)).castSucc : Fin (k + 3)).1 = 1 := by
          change 1 % (k + 2) = 1
          exact Nat.mod_eq_of_lt (by omega)
        change ((1 : Fin (k + 2)).castSucc : Fin (k + 3)).1 < j.1 - 1
        omega)
      have hσ1 : ((1 : Fin (k + 2)).castSucc : Fin (k + 3)) = (1 : Fin (k + 3)) :=
        Fin.ext (by
          change 1 % (k + 2) = 1 % (k + 3)
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)])
      have heq : SimplexCategory.δ j ≫ SimplexCategory.σ (1 : Fin (k + 3)) =
          SimplexCategory.σ (1 : Fin (k + 2)) ≫ SimplexCategory.δ j' := by
        rw [← hjeq, ← hσ1]
        exact SimplexCategory.δ_comp_σ_of_gt hgt
      rw [heq, ← Category.assoc]
      exact comp_δ_mem_bdry j' (γ ≫ SimplexCategory.σ 1)

lemma δ_comp_σ0_mem_bdry {n : ℕ} (j : Fin (n + 3)) (hj0 : j ≠ 0) (hj1 : j ≠ 1)
    {r : SimplexCategoryᵒᵖ} (γ : r.unop ⟶ ⦋n + 1⦌) :
    stdSimplex.objEquiv.{0}.symm (γ ≫ SimplexCategory.δ j ≫ SimplexCategory.σ (0 : Fin (n + 2))) ∈
      (∂Δ[n + 1] : (Δ[n + 1] : SSet.{0}).Subcomplex).obj r := by
  have hjge2 : 2 ≤ j.1 := by
    have h0 : j.1 ≠ 0 := fun h => hj0 (Fin.ext h)
    have h1 : j.1 ≠ 1 := fun h => hj1 (Fin.ext h)
    omega
  let j' : Fin (n + 2) := ⟨j.1 - 1, by have := j.2; omega⟩
  have hjeq : j'.succ = j := Fin.ext (by change (j.1 - 1) + 1 = j.1; omega)
  have hgt : (0 : Fin (n + 1)).castSucc < j' := Fin.mk_lt_mk.mpr (by
    change 0 < j.1 - 1; omega)
  have hσ0 : ((0 : Fin (n + 1)).castSucc : Fin (n + 2)) = (0 : Fin (n + 2)) := rfl
  have heq : SimplexCategory.δ j ≫ SimplexCategory.σ (0 : Fin (n + 2)) =
      SimplexCategory.σ (0 : Fin (n + 1)) ≫ SimplexCategory.δ j' := by
    rw [← hjeq, ← hσ0]
    exact SimplexCategory.δ_comp_σ_of_gt hgt
  rw [heq, ← Category.assoc]
  exact comp_δ_mem_bdry j' (γ ≫ SimplexCategory.σ 0)

lemma kanFibration_terminal_of_kanComplex (Z : SSet.{0}) [KanComplex Z] :
    IsKanFibration (Limits.terminal.from Z) := by
  rw [isKanFibration_iff_J_rlp, ← SSet.modelCategoryQuillen.fibration_iff,
    ← HomotopicalAlgebra.isFibrant_iff]
  exact inferInstance

open Classical in
/-- Step 1 of simplicial Eckmann–Hilton: horizontal filler `Φ : Δ[n + 2] ⊗ Δ[1] ⟶ Z`
with face `2 = a`, face `0 = b`, other faces `≠ 1` constant `z₀`, and boundary `∂Δ[1]` constant. -/
lemma loopSpace_horizontal_fill (n : ℕ) (Z : SSet.{0}) [KanComplex Z] (z₀ : Z _⦋0⦌)
    (a b : Loop1 (LoopSpace (n + 1) Z z₀) (loopPt (n + 1) Z z₀)) :
    ∃ Φ : (Δ[n + 2] : SSet.{0}) ⊗ (Δ[1] : SSet.{0}) ⟶ Z,
      (∀ (r : SimplexCategoryᵒᵖ) (x : ((Δ[n + 2] : SSet.{0}) ⊗ (Δ[1] : SSet.{0})).obj r),
        x.2 ∈ (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).obj r →
          Φ.app r x = Z.map (op (const0 r.unop)) z₀) ∧
      (∀ (r : SimplexCategoryᵒᵖ) (x : ((Δ[n + 2] : SSet.{0}) ⊗ (Δ[1] : SSet.{0})).obj r),
        x.1 ∈ (Λ[n + 2, (1 : Fin (n + 3))] : (Δ[n + 2] : SSet.{0}).Subcomplex).obj r →
          Φ.app r x =
            let α := stdSimplex.objEquiv.{0} x.1
            if h2 : isExactFace (2 : Fin (n + 3)) α then
              a.1.1.app r (stdSimplex.objEquiv.{0}.symm (factorDelta 2 α h2.1), x.2)
            else if h0 : isExactFace (0 : Fin (n + 3)) α then
              b.1.1.app r (stdSimplex.objEquiv.{0}.symm (factorDelta 0 α h0.1), x.2)
            else Z.map (op (const0 r.unop)) z₀) := by
  classical
  let m := n + 1
  let evalU : ∀ (r : SimplexCategoryᵒᵖ),
      ((Λ[m + 1, (1 : Fin (m + 2))] : (Δ[m + 1] : SSet.{0}).Subcomplex).unionProd ∂Δ[1]).obj r →
      Z.obj r :=
    fun r x =>
      let α := stdSimplex.objEquiv.{0} x.1.1
      if h2 : isExactFace (2 : Fin (m + 2)) α then
        a.1.1.app r (stdSimplex.objEquiv.{0}.symm (factorDelta 2 α h2.1), x.1.2)
      else if h0 : isExactFace (0 : Fin (m + 2)) α then
        b.1.1.app r (stdSimplex.objEquiv.{0}.symm (factorDelta 0 α h0.1), x.1.2)
      else Z.map (op (const0 r.unop)) z₀
  have hevalU_bdry : ∀ (r : SimplexCategoryᵒᵖ)
      (x : ((Λ[m + 1, (1 : Fin (m + 2))] :
        (Δ[m + 1] : SSet.{0}).Subcomplex).unionProd ∂Δ[1]).obj r),
      x.1.2 ∈ (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).obj r →
        evalU r x = Z.map (op (const0 r.unop)) z₀ := by
    intro r x hβ
    dsimp only [evalU]
    split_ifs with h2 h0
    · exact loop1_loopSpace_eq_const_of_bdry a _ (Or.inr hβ)
    · exact loop1_loopSpace_eq_const_of_bdry b _ (Or.inr hβ)
    · rfl
  let uMap : ((Λ[m + 1, (1 : Fin (m + 2))] : (Δ[m + 1] : SSet.{0}).Subcomplex).unionProd
      ∂Δ[1]).toSSet ⟶ Z :=
    { app := fun r => TypeCat.ofHom (evalU r)
      naturality := fun r₁ r₂ f => ConcreteCategory.hom_ext (C := Type) _ _ fun x => by
        let y : ((Λ[m + 1, (1 : Fin (m + 2))] : (Δ[m + 1] : SSet.{0}).Subcomplex).unionProd
            ∂Δ[1]).obj r₂ :=
          ⟨((Δ[m + 1] : SSet.{0}).map f x.1.1, (Δ[1] : SSet.{0}).map f x.1.2),
            ((Λ[m + 1, (1 : Fin (m + 2))] : (Δ[m + 1] : SSet.{0}).Subcomplex).unionProd
              ∂Δ[1]).map f x.2⟩
        change evalU r₂ y = Z.map f (evalU r₁ x)
        by_cases hβ : x.1.2 ∈ (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).obj r₁
        · rw [hevalU_bdry r₁ x hβ, hevalU_bdry r₂ y ((∂Δ[1]).map f hβ), sset_map_const0_comp]
        · have hα₁_horn : x.1.1 ∈ (Λ[m + 1, (1 : Fin (m + 2))] :
              (Δ[m + 1] : SSet.{0}).Subcomplex).obj r₁ :=
            ((Subcomplex.mem_unionProd_iff _ _ _).mp x.2).resolve_left hβ
          have hns₁ : ¬ Function.Surjective (stdSimplex.objEquiv.{0} x.1.1).toOrderHom := by
            intro hsu
            apply (SSet.mem_horn_iff (1 : Fin (m + 2)) x.1.1).mp hα₁_horn
            ext k; simp only [Set.mem_univ, iff_true]
            rcases hsu k with ⟨t, ht⟩
            exact Or.inl ⟨t, (stdSimplex_asOrderHom_eq x.1.1 t).trans ht⟩
          have hα₂_eq : stdSimplex.objEquiv.{0} y.1.1 = f.unop ≫ stdSimplex.objEquiv.{0} x.1.1 := by
            change stdSimplex.objEquiv.{0} ((Δ[m + 1] : SSet.{0}).map f x.1.1) = _
            rw [stdSimplex.map_apply, Equiv.apply_symm_apply]
          dsimp only [evalU]
          by_cases h2₁ : isExactFace (2 : Fin (m + 2)) (stdSimplex.objEquiv.{0} x.1.1)
          · rw [dif_pos h2₁]
            by_cases h2₂ : isExactFace (2 : Fin (m + 2)) (stdSimplex.objEquiv.{0} y.1.1)
            · rw [dif_pos h2₂]
              refine Eq.trans ?_ (sset_nat a.1.1 f _)
              apply congrArg (a.1.1.app r₂)
              refine Eq.trans ?_ (tensor_std_map f _).symm
              rw [Equiv.apply_symm_apply]
              refine Prod.ext ?_ (stdSimplex.map_apply f x.1.2)
              apply congrArg stdSimplex.objEquiv.{0}.symm
              symm; apply factorDelta_unique
              rw [Category.assoc, factorDelta_comp, ← hα₂_eq]
            · have h0₂ : ¬ isExactFace (0 : Fin (m + 2)) (stdSimplex.objEquiv.{0} y.1.1) := fun h =>
                fin_two_ne_zero n (isExactFace_unique h2₁ (isExactFace_of_comp hns₁ (hα₂_eq ▸ h)))
              rw [dif_neg h2₂, dif_neg h0₂]
              refine Eq.trans ?_ (sset_nat a.1.1 f _)
              have hmiss2 : ∀ t, (stdSimplex.objEquiv.{0} y.1.1).toOrderHom t ≠ 2 := by
                rw [hα₂_eq]; exact fun t => h2₁.1 (f.unop.toOrderHom t)
              have hfac2 : f.unop ≫ factorDelta 2 (stdSimplex.objEquiv.{0} x.1.1) h2₁.1 =
                  factorDelta 2 (stdSimplex.objEquiv.{0} y.1.1) hmiss2 := by
                apply factorDelta_unique; rw [Category.assoc, factorDelta_comp, ← hα₂_eq]
              have hbd := factorDelta_mem_boundary_of_not_exact hmiss2 h2₂
              have hEq : ((Δ[m] : SSet.{0}) ⊗ (Δ[1] : SSet.{0})).map f
                  (stdSimplex.objEquiv.{0}.symm
                    (factorDelta 2 (stdSimplex.objEquiv.{0} x.1.1) h2₁.1),
                   x.1.2) =
                  (stdSimplex.objEquiv.{0}.symm
                    (factorDelta 2 (stdSimplex.objEquiv.{0} y.1.1) hmiss2),
                   (Δ[1] : SSet.{0}).map f x.1.2) := by
                refine (tensor_std_map f _).trans ?_
                rw [Equiv.apply_symm_apply, hfac2]
                exact Prod.ext rfl (stdSimplex.map_apply f x.1.2).symm
              rw [hEq]
              exact (a.1.2 r₂ _ hbd).symm
          · rw [dif_neg h2₁]
            have h2₂ : ¬ isExactFace (2 : Fin (m + 2)) (stdSimplex.objEquiv.{0} y.1.1) := fun h =>
              h2₁ (isExactFace_of_comp hns₁ (hα₂_eq ▸ h))
            rw [dif_neg h2₂]
            by_cases h0₁ : isExactFace (0 : Fin (m + 2)) (stdSimplex.objEquiv.{0} x.1.1)
            · rw [dif_pos h0₁]
              by_cases h0₂ : isExactFace (0 : Fin (m + 2)) (stdSimplex.objEquiv.{0} y.1.1)
              · rw [dif_pos h0₂]
                refine Eq.trans ?_ (sset_nat b.1.1 f _)
                apply congrArg (b.1.1.app r₂)
                refine Eq.trans ?_ (tensor_std_map f _).symm
                rw [Equiv.apply_symm_apply]
                refine Prod.ext ?_ (stdSimplex.map_apply f x.1.2)
                apply congrArg stdSimplex.objEquiv.{0}.symm
                symm; apply factorDelta_unique
                rw [Category.assoc, factorDelta_comp, ← hα₂_eq]
              · rw [dif_neg h0₂]
                refine Eq.trans ?_ (sset_nat b.1.1 f _)
                have hmiss0 : ∀ t, (stdSimplex.objEquiv.{0} y.1.1).toOrderHom t ≠ 0 := by
                  rw [hα₂_eq]; exact fun t => h0₁.1 (f.unop.toOrderHom t)
                have hfac0 : f.unop ≫ factorDelta 0 (stdSimplex.objEquiv.{0} x.1.1) h0₁.1 =
                    factorDelta 0 (stdSimplex.objEquiv.{0} y.1.1) hmiss0 := by
                  apply factorDelta_unique; rw [Category.assoc, factorDelta_comp, ← hα₂_eq]
                have hbd := factorDelta_mem_boundary_of_not_exact hmiss0 h0₂
                have hEq : ((Δ[m] : SSet.{0}) ⊗ (Δ[1] : SSet.{0})).map f
                    (stdSimplex.objEquiv.{0}.symm
                      (factorDelta 0 (stdSimplex.objEquiv.{0} x.1.1) h0₁.1),
                     x.1.2) =
                    (stdSimplex.objEquiv.{0}.symm
                      (factorDelta 0 (stdSimplex.objEquiv.{0} y.1.1) hmiss0),
                     (Δ[1] : SSet.{0}).map f x.1.2) := by
                  refine (tensor_std_map f _).trans ?_
                  rw [Equiv.apply_symm_apply, hfac0]
                  exact Prod.ext rfl (stdSimplex.map_apply f x.1.2).symm
                rw [hEq]
                exact (b.1.2 r₂ _ hbd).symm
            · have h0₂ : ¬ isExactFace (0 : Fin (m + 2)) (stdSimplex.objEquiv.{0} y.1.1) := fun h =>
                h0₁ (isExactFace_of_comp hns₁ (hα₂_eq ▸ h))
              rw [dif_neg h0₁, dif_neg h0₂, sset_map_const0_comp] }
  have : HasLiftingProperty
      ((Λ[m + 1, (1 : Fin (m + 2))] : (Δ[m + 1] : SSet.{0}).Subcomplex).unionProd ∂Δ[1]).ι
      (Limits.terminal.from Z) :=
    hasLiftingProperty_of_anodyne
      (SSet.prodStdSimplex.anodyneExtensions_unionProd_ι (1 : Fin (m + 2)) 1)
      (kanFibration_terminal_of_kanComplex Z)
  have hsqΦ : CommSq uMap
      ((Λ[m + 1, (1 : Fin (m + 2))] : (Δ[m + 1] : SSet.{0}).Subcomplex).unionProd ∂Δ[1]).ι
      (Limits.terminal.from Z) (Limits.terminal.from _) :=
    ⟨Limits.terminal.hom_ext _ _⟩
  let Φ : (Δ[m + 1] : SSet.{0}) ⊗ (Δ[1] : SSet.{0}) ⟶ Z := hsqΦ.lift
  have hΦ_eq : ∀ (r : SimplexCategoryᵒᵖ) (x : ((Δ[m + 1] : SSet.{0}) ⊗ (Δ[1] : SSet.{0})).obj r)
      (hx : x ∈ ((Λ[m + 1, (1 : Fin (m + 2))] : (Δ[m + 1] : SSet.{0}).Subcomplex).unionProd
        ∂Δ[1]).obj r), Φ.app r x = evalU r ⟨x, hx⟩ := fun r x hx =>
    congrArg (fun g => (ConcreteCategory.hom (g.app r)).toFun ⟨x, hx⟩) hsqΦ.fac_left
  refine ⟨Φ, fun r x hβ => ?_, fun r x hα => ?_⟩
  · have hmem : x ∈ ((Λ[m + 1, (1 : Fin (m + 2))] : (Δ[m + 1] : SSet.{0}).Subcomplex).unionProd
        ∂Δ[1]).obj r := (Subcomplex.mem_unionProd_iff _ _ x).mpr (Or.inl hβ)
    rw [hΦ_eq r x hmem, hevalU_bdry r ⟨x, hmem⟩ hβ]
  · have hmem : x ∈ ((Λ[m + 1, (1 : Fin (m + 2))] : (Δ[m + 1] : SSet.{0}).Subcomplex).unionProd
        ∂Δ[1]).obj r := (Subcomplex.mem_unionProd_iff _ _ x).mpr (Or.inr hα)
    exact hΦ_eq r x hmem

open Classical in
/-- Step 2 of simplicial Eckmann–Hilton: given `Φ` from `loopSpace_horizontal_fill` and `sw : Bool`,
construct a 2-simplex witnessing `CompRel a b c` (`sw = false`) or `CompRel b a c` (`sw = true`). -/
lemma loopSpace_compRel_of_fill (n : ℕ) (Z : SSet.{0}) [KanComplex Z] (z₀ : Z _⦋0⦌)
    (a b : Loop1 (LoopSpace (n + 1) Z z₀) (loopPt (n + 1) Z z₀))
    (Φ : (Δ[n + 2] : SSet.{0}) ⊗ (Δ[1] : SSet.{0}) ⟶ Z)
    (hΦ_bdry : ∀ (r : SimplexCategoryᵒᵖ) (x : ((Δ[n + 2] : SSet.{0}) ⊗ (Δ[1] : SSet.{0})).obj r),
      x.2 ∈ (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).obj r →
        Φ.app r x = Z.map (op (const0 r.unop)) z₀)
    (hΦ_horn : ∀ (r : SimplexCategoryᵒᵖ) (x : ((Δ[n + 2] : SSet.{0}) ⊗ (Δ[1] : SSet.{0})).obj r),
      x.1 ∈ (Λ[n + 2, (1 : Fin (n + 3))] : (Δ[n + 2] : SSet.{0}).Subcomplex).obj r →
        Φ.app r x =
          let α := stdSimplex.objEquiv.{0} x.1
          if h2 : isExactFace (2 : Fin (n + 3)) α then
            a.1.1.app r (stdSimplex.objEquiv.{0}.symm (factorDelta 2 α h2.1), x.2)
          else if h0 : isExactFace (0 : Fin (n + 3)) α then
            b.1.1.app r (stdSimplex.objEquiv.{0}.symm (factorDelta 0 α h0.1), x.2)
          else Z.map (op (const0 r.unop)) z₀)
    (c : Loop1 (LoopSpace (n + 1) Z z₀) (loopPt (n + 1) Z z₀))
    (hc_def : ∀ (r : SimplexCategoryᵒᵖ) (x : ((Δ[n + 1] : SSet.{0}) ⊗ (Δ[1] : SSet.{0})).obj r),
      c.1.1.app r x =
        Φ.app r (stdSimplex.objEquiv.{0}.symm (stdSimplex.objEquiv.{0} x.1 ≫ SimplexCategory.δ 1),
          x.2))
    (sw : Bool) :
    CompRel (if sw then b else a) (if sw then a else b) c := by
  classical
  let m := n + 1
  let Adeg : ∀ (r : SimplexCategoryᵒᵖ), (r.unop ⟶ ⦋m + 1⦌) → (r.unop ⟶ ⦋1⦌) → Z.obj r :=
    fun r α β => a.1.1.app r
      (stdSimplex.objEquiv.{0}.symm (α ≫ SimplexCategory.σ (1 : Fin (m + 1))),
       stdSimplex.objEquiv.{0}.symm β)
  let Bdeg : ∀ (r : SimplexCategoryᵒᵖ), (r.unop ⟶ ⦋m + 1⦌) → (r.unop ⟶ ⦋1⦌) → Z.obj r :=
    fun r α β => b.1.1.app r
      (stdSimplex.objEquiv.{0}.symm (α ≫ SimplexCategory.σ (0 : Fin (m + 1))),
       stdSimplex.objEquiv.{0}.symm β)
  let σa : ⦋2⦌ ⟶ ⦋1⦌ := if sw then SimplexCategory.σ 0 else SimplexCategory.σ 1
  let σb : ⦋2⦌ ⟶ ⦋1⦌ := if sw then SimplexCategory.σ 1 else SimplexCategory.σ 0
  let evalD2 : ∀ (r : SimplexCategoryᵒᵖ), (r.unop ⟶ ⦋m + 1⦌) → (r.unop ⟶ ⦋1⦌) → Z.obj r :=
    if sw then Bdeg else Adeg
  let evalD0 : ∀ (r : SimplexCategoryᵒᵖ), (r.unop ⟶ ⦋m + 1⦌) → (r.unop ⟶ ⦋1⦌) → Z.obj r :=
    if sw then Adeg else Bdeg
  let evalV : ∀ (r : SimplexCategoryᵒᵖ),
      ((Λ[m + 1, (1 : Fin (m + 2))] : (Δ[m + 1] : SSet.{0}).Subcomplex).unionProd ∂Δ[2]).obj r →
      Z.obj r :=
    fun r x =>
      let α := stdSimplex.objEquiv.{0} x.1.1
      let β := stdSimplex.objEquiv.{0} x.1.2
      if hβ2 : isExactFace (2 : Fin 3) β then evalD2 r α (factorDelta 2 β hβ2.1)
      else if hβ1 : isExactFace (1 : Fin 3) β then
        Φ.app r (x.1.1, stdSimplex.objEquiv.{0}.symm (factorDelta 1 β hβ1.1))
      else if hβ0 : isExactFace (0 : Fin 3) β then evalD0 r α (factorDelta 0 β hβ0.1)
      else if hα2 : isExactFace (2 : Fin (m + 2)) α then
        a.1.1.app r (stdSimplex.objEquiv.{0}.symm (factorDelta 2 α hα2.1),
          stdSimplex.objEquiv.{0}.symm (β ≫ σa))
      else if hα0 : isExactFace (0 : Fin (m + 2)) α then
        b.1.1.app r (stdSimplex.objEquiv.{0}.symm (factorDelta 0 α hα0.1),
          stdSimplex.objEquiv.{0}.symm (β ≫ σb))
      else Z.map (op (const0 r.unop)) z₀
  have hAdeg_eq : ∀ (r : SimplexCategoryᵒᵖ) (α₀ : (Δ[m + 1] : SSet.{0}).obj r)
      (hα_horn : α₀ ∈ (Λ[m + 1, (1 : Fin (m + 2))] : (Δ[m + 1] : SSet.{0}).Subcomplex).obj r)
      (β' : r.unop ⟶ ⦋1⦌),
      Adeg r (stdSimplex.objEquiv.{0} α₀) β' =
        if hα2 : isExactFace (2 : Fin (m + 2)) (stdSimplex.objEquiv.{0} α₀) then
          a.1.1.app r
            (stdSimplex.objEquiv.{0}.symm (factorDelta 2 (stdSimplex.objEquiv.{0} α₀) hα2.1),
             stdSimplex.objEquiv.{0}.symm β')
        else Z.map (op (const0 r.unop)) z₀ := by
    intro r α₀ hα_horn β'
    set α := stdSimplex.objEquiv.{0} α₀
    dsimp only [Adeg]
    by_cases hα2 : isExactFace (2 : Fin (m + 2)) α
    · rw [dif_pos hα2]
      apply congrArg (fun k => a.1.1.app r (stdSimplex.objEquiv.{0}.symm k,
        stdSimplex.objEquiv.{0}.symm β'))
      calc α ≫ SimplexCategory.σ (1 : Fin (m + 1))
          = (factorDelta 2 α hα2.1 ≫ SimplexCategory.δ 2) ≫ SimplexCategory.σ 1 := by
              rw [factorDelta_comp]
        _ = factorDelta 2 α hα2.1 ≫ (SimplexCategory.δ 2 ≫ SimplexCategory.σ 1) :=
              Category.assoc _ _ _
        _ = factorDelta 2 α hα2.1 := by
              rw [sc_δ2_σ1 n, Category.comp_id]
    · rw [dif_neg hα2]
      apply loop1_loopSpace_eq_const_of_bdry a _ (Or.inl ?_)
      obtain ⟨j, hj1, hmj⟩ := horn_exists_missing (n := n) (1 : Fin (m + 2)) r ⟨α₀, hα_horn⟩
      by_cases hj2 : j = 2
      · subst hj2
        have hbd := factorDelta_mem_boundary_of_not_exact hmj hα2
        have hfac : α ≫ SimplexCategory.σ (1 : Fin (m + 1)) = factorDelta 2 α hmj := by
          calc α ≫ SimplexCategory.σ 1
              = (factorDelta 2 α hmj ≫ SimplexCategory.δ 2) ≫ SimplexCategory.σ 1 := by
                  rw [factorDelta_comp]
            _ = factorDelta 2 α hmj ≫ (SimplexCategory.δ 2 ≫ SimplexCategory.σ 1) :=
                  Category.assoc _ _ _
            _ = factorDelta 2 α hmj := by
                  rw [sc_δ2_σ1 n, Category.comp_id]
        rw [hfac]; exact hbd
      · have hfac : α ≫ SimplexCategory.σ (1 : Fin (m + 1)) =
            factorDelta j α hmj ≫ SimplexCategory.δ j ≫ SimplexCategory.σ 1 := by
          rw [← Category.assoc, factorDelta_comp]
        rw [hfac]; exact δ_comp_σ1_mem_bdry j hj1 hj2 (factorDelta j α hmj)
  have hBdeg_eq : ∀ (r : SimplexCategoryᵒᵖ) (α₀ : (Δ[m + 1] : SSet.{0}).obj r)
      (hα_horn : α₀ ∈ (Λ[m + 1, (1 : Fin (m + 2))] : (Δ[m + 1] : SSet.{0}).Subcomplex).obj r)
      (β' : r.unop ⟶ ⦋1⦌),
      Bdeg r (stdSimplex.objEquiv.{0} α₀) β' =
        if hα0 : isExactFace (0 : Fin (m + 2)) (stdSimplex.objEquiv.{0} α₀) then
          b.1.1.app r
            (stdSimplex.objEquiv.{0}.symm (factorDelta 0 (stdSimplex.objEquiv.{0} α₀) hα0.1),
             stdSimplex.objEquiv.{0}.symm β')
        else Z.map (op (const0 r.unop)) z₀ := by
    intro r α₀ hα_horn β'
    set α := stdSimplex.objEquiv.{0} α₀
    dsimp only [Bdeg]
    by_cases hα0 : isExactFace (0 : Fin (m + 2)) α
    · rw [dif_pos hα0]
      apply congrArg (fun k => b.1.1.app r (stdSimplex.objEquiv.{0}.symm k,
        stdSimplex.objEquiv.{0}.symm β'))
      calc α ≫ SimplexCategory.σ (0 : Fin (m + 1))
          = (factorDelta 0 α hα0.1 ≫ SimplexCategory.δ 0) ≫ SimplexCategory.σ 0 := by
              rw [factorDelta_comp]
        _ = factorDelta 0 α hα0.1 ≫ (SimplexCategory.δ 0 ≫ SimplexCategory.σ 0) :=
              Category.assoc _ _ _
        _ = factorDelta 0 α hα0.1 := by
              rw [sc_δ0_σ0 n, Category.comp_id]
    · rw [dif_neg hα0]
      apply loop1_loopSpace_eq_const_of_bdry b _ (Or.inl ?_)
      obtain ⟨j, hj1, hmj⟩ := horn_exists_missing (n := n) (1 : Fin (m + 2)) r ⟨α₀, hα_horn⟩
      by_cases hj0 : j = 0
      · subst hj0
        have hbd := factorDelta_mem_boundary_of_not_exact hmj hα0
        have hfac : α ≫ SimplexCategory.σ (0 : Fin (m + 1)) = factorDelta 0 α hmj := by
          calc α ≫ SimplexCategory.σ 0
              = (factorDelta 0 α hmj ≫ SimplexCategory.δ 0) ≫ SimplexCategory.σ 0 := by
                  rw [factorDelta_comp]
            _ = factorDelta 0 α hmj ≫ (SimplexCategory.δ 0 ≫ SimplexCategory.σ 0) :=
                  Category.assoc _ _ _
            _ = factorDelta 0 α hmj := by
                  rw [sc_δ0_σ0 n, Category.comp_id]
        rw [hfac]; exact hbd
      · have hfac : α ≫ SimplexCategory.σ (0 : Fin (m + 1)) =
            factorDelta j α hmj ≫ SimplexCategory.δ j ≫ SimplexCategory.σ 0 := by
          rw [← Category.assoc, factorDelta_comp]
        rw [hfac]; exact δ_comp_σ0_mem_bdry j hj0 hj1 (factorDelta j α hmj)
  have hevalV_alpha : ∀ (r : SimplexCategoryᵒᵖ)
      (x : ((Λ[m + 1, (1 : Fin (m + 2))] :
        (Δ[m + 1] : SSet.{0}).Subcomplex).unionProd ∂Δ[2]).obj r),
      x.1.1 ∈ (Λ[m + 1, (1 : Fin (m + 2))] : (Δ[m + 1] : SSet.{0}).Subcomplex).obj r →
      evalV r x =
        let α := stdSimplex.objEquiv.{0} x.1.1
        let β := stdSimplex.objEquiv.{0} x.1.2
        if hα2 : isExactFace (2 : Fin (m + 2)) α then
          a.1.1.app r (stdSimplex.objEquiv.{0}.symm (factorDelta 2 α hα2.1),
            stdSimplex.objEquiv.{0}.symm (β ≫ σa))
        else if hα0 : isExactFace (0 : Fin (m + 2)) α then
          b.1.1.app r (stdSimplex.objEquiv.{0}.symm (factorDelta 0 α hα0.1),
            stdSimplex.objEquiv.{0}.symm (β ≫ σb))
        else Z.map (op (const0 r.unop)) z₀ := by
    intro r x hα_horn
    set α := stdSimplex.objEquiv.{0} x.1.1
    set β := stdSimplex.objEquiv.{0} x.1.2
    have hδ2_σ0 : ∀ (β' : r.unop ⟶ ⦋1⦌),
        stdSimplex.objEquiv.{0}.symm (β' ≫ SimplexCategory.δ 2 ≫ SimplexCategory.σ 0) ∈
          (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).obj r :=
      fun β' => δ_comp_σ0_mem_bdry (n := 0) 2 (by decide) (by decide) β'
    have hδ0_σ1 : ∀ (β' : r.unop ⟶ ⦋1⦌),
        stdSimplex.objEquiv.{0}.symm (β' ≫ SimplexCategory.δ 0 ≫ SimplexCategory.σ 1) ∈
          (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).obj r :=
      fun β' => δ_comp_σ1_mem_bdry (n := 0) 0 (by decide) (by decide) β'
    dsimp only [evalV]
    by_cases hβ2 : isExactFace (2 : Fin 3) β
    · rw [dif_pos hβ2]
      have hβ2_σ1 : factorDelta 2 β hβ2.1 = β ≫ SimplexCategory.σ 1 := by
        calc factorDelta 2 β hβ2.1
            = factorDelta 2 β hβ2.1 ≫ (SimplexCategory.δ 2 ≫ SimplexCategory.σ 1) := by
                rw [sc_δ2_σ1 0, Category.comp_id]
          _ = (factorDelta 2 β hβ2.1 ≫ SimplexCategory.δ 2) ≫ SimplexCategory.σ 1 :=
                (Category.assoc _ _ _).symm
          _ = β ≫ SimplexCategory.σ 1 := by rw [factorDelta_comp]
      have hβ2_σ0 : stdSimplex.objEquiv.{0}.symm (β ≫ SimplexCategory.σ 0) ∈
          (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).obj r := by
        have : β ≫ SimplexCategory.σ 0 =
            factorDelta 2 β hβ2.1 ≫ SimplexCategory.δ 2 ≫ SimplexCategory.σ 0 := by
          rw [← Category.assoc, factorDelta_comp]
        rw [this]; exact hδ2_σ0 _
      cases sw
      · simp only [evalD2, σa, σb, Bool.false_eq_true, ↓reduceIte]
        rw [hAdeg_eq r x.1.1 hα_horn]
        by_cases hα2 : isExactFace (2 : Fin (m + 2)) α
        · rw [dif_pos hα2, dif_pos hα2, hβ2_σ1]
        · rw [dif_neg hα2, dif_neg hα2]
          by_cases hα0 : isExactFace (0 : Fin (m + 2)) α
          · rw [dif_pos hα0]; exact (loop1_loopSpace_eq_const_of_bdry b _ (Or.inr hβ2_σ0)).symm
          · rw [dif_neg hα0]
      · simp only [evalD2, σa, σb, ↓reduceIte]
        rw [hBdeg_eq r x.1.1 hα_horn]
        by_cases hα2 : isExactFace (2 : Fin (m + 2)) α
        · have hα0 : ¬ isExactFace (0 : Fin (m + 2)) α := fun h0 =>
            fin_two_ne_zero n (isExactFace_unique hα2 h0)
          rw [dif_neg hα0, dif_pos hα2]
          exact (loop1_loopSpace_eq_const_of_bdry a _ (Or.inr hβ2_σ0)).symm
        · rw [dif_neg hα2]
          by_cases hα0 : isExactFace (0 : Fin (m + 2)) α
          · rw [dif_pos hα0, dif_pos hα0, hβ2_σ1]
          · rw [dif_neg hα0, dif_neg hα0]
    · rw [dif_neg hβ2]
      by_cases hβ1 : isExactFace (1 : Fin 3) β
      · rw [dif_pos hβ1,
          hΦ_horn r (x.1.1, stdSimplex.objEquiv.{0}.symm (factorDelta 1 β hβ1.1)) hα_horn]
        have hβ1_σ1 : factorDelta 1 β hβ1.1 = β ≫ SimplexCategory.σ 1 := by
          calc factorDelta 1 β hβ1.1
              = factorDelta 1 β hβ1.1 ≫ (SimplexCategory.δ 1 ≫ SimplexCategory.σ 1) := by
                  rw [sc_δ1_σ1 0, Category.comp_id]
            _ = (factorDelta 1 β hβ1.1 ≫ SimplexCategory.δ 1) ≫ SimplexCategory.σ 1 :=
                  (Category.assoc _ _ _).symm
            _ = β ≫ SimplexCategory.σ 1 := by rw [factorDelta_comp]
        have hβ1_σ0 : factorDelta 1 β hβ1.1 = β ≫ SimplexCategory.σ 0 := by
          calc factorDelta 1 β hβ1.1
              = factorDelta 1 β hβ1.1 ≫ (SimplexCategory.δ 1 ≫ SimplexCategory.σ 0) := by
                  rw [sc_δ1_σ0 0, Category.comp_id]
            _ = (factorDelta 1 β hβ1.1 ≫ SimplexCategory.δ 1) ≫ SimplexCategory.σ 0 :=
                  (Category.assoc _ _ _).symm
            _ = β ≫ SimplexCategory.σ 0 := by rw [factorDelta_comp]
        by_cases hα2 : isExactFace (2 : Fin (m + 2)) α
        · rw [dif_pos hα2, dif_pos hα2]
          cases sw <;> simp only [σa, Bool.false_eq_true, ↓reduceIte]
          · rw [hβ1_σ1]
          · rw [hβ1_σ0]
        · rw [dif_neg hα2, dif_neg hα2]
          by_cases hα0 : isExactFace (0 : Fin (m + 2)) α
          · rw [dif_pos hα0, dif_pos hα0]
            cases sw <;> simp only [σb, Bool.false_eq_true, ↓reduceIte]
            · rw [hβ1_σ0]
            · rw [hβ1_σ1]
          · rw [dif_neg hα0, dif_neg hα0]
      · rw [dif_neg hβ1]
        by_cases hβ0 : isExactFace (0 : Fin 3) β
        · rw [dif_pos hβ0]
          have hβ0_σ0 : factorDelta 0 β hβ0.1 = β ≫ SimplexCategory.σ 0 := by
            calc factorDelta 0 β hβ0.1
                = factorDelta 0 β hβ0.1 ≫ (SimplexCategory.δ 0 ≫ SimplexCategory.σ 0) := by
                    rw [sc_δ0_σ0 0, Category.comp_id]
              _ = (factorDelta 0 β hβ0.1 ≫ SimplexCategory.δ 0) ≫ SimplexCategory.σ 0 :=
                    (Category.assoc _ _ _).symm
              _ = β ≫ SimplexCategory.σ 0 := by rw [factorDelta_comp]
          have hβ0_σ1 : stdSimplex.objEquiv.{0}.symm (β ≫ SimplexCategory.σ 1) ∈
              (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).obj r := by
            have : β ≫ SimplexCategory.σ 1 =
                factorDelta 0 β hβ0.1 ≫ SimplexCategory.δ 0 ≫ SimplexCategory.σ 1 := by
              rw [← Category.assoc, factorDelta_comp]
            rw [this]; exact hδ0_σ1 _
          cases sw
          · simp only [evalD0, σa, σb, Bool.false_eq_true, ↓reduceIte]
            rw [hBdeg_eq r x.1.1 hα_horn]
            by_cases hα2 : isExactFace (2 : Fin (m + 2)) α
            · have hα0 : ¬ isExactFace (0 : Fin (m + 2)) α := fun h0 =>
                fin_two_ne_zero n (isExactFace_unique hα2 h0)
              rw [dif_neg hα0, dif_pos hα2]
              exact (loop1_loopSpace_eq_const_of_bdry a _ (Or.inr hβ0_σ1)).symm
            · rw [dif_neg hα2]
              by_cases hα0 : isExactFace (0 : Fin (m + 2)) α
              · rw [dif_pos hα0, dif_pos hα0, hβ0_σ0]
              · rw [dif_neg hα0, dif_neg hα0]
          · simp only [evalD0, σa, σb, ↓reduceIte]
            rw [hAdeg_eq r x.1.1 hα_horn]
            by_cases hα2 : isExactFace (2 : Fin (m + 2)) α
            · rw [dif_pos hα2, dif_pos hα2, hβ0_σ0]
            · rw [dif_neg hα2, dif_neg hα2]
              by_cases hα0 : isExactFace (0 : Fin (m + 2)) α
              · rw [dif_pos hα0]
                exact (loop1_loopSpace_eq_const_of_bdry b _ (Or.inr hβ0_σ1)).symm
              · rw [dif_neg hα0]
        · rw [dif_neg hβ0]
  have hevalV_const_beta : ∀ (r : SimplexCategoryᵒᵖ)
      (x : ((Λ[m + 1, (1 : Fin (m + 2))] :
        (Δ[m + 1] : SSet.{0}).Subcomplex).unionProd ∂Δ[2]).obj r),
      x.1.2 ∈ (∂Δ[2] : (Δ[2] : SSet.{0}).Subcomplex).obj r →
      ¬ isExactFace (2 : Fin 3) (stdSimplex.objEquiv.{0} x.1.2) →
      ¬ isExactFace (1 : Fin 3) (stdSimplex.objEquiv.{0} x.1.2) →
      ¬ isExactFace (0 : Fin 3) (stdSimplex.objEquiv.{0} x.1.2) →
      evalV r x = Z.map (op (const0 r.unop)) z₀ := by
    intro r x hβ h2 h1 h0
    have hβ_const : ∀ (σ : ⦋2⦌ ⟶ ⦋1⦌),
        stdSimplex.objEquiv.{0}.symm (stdSimplex.objEquiv.{0} x.1.2 ≫ σ) ∈
          (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).obj r := by
      intro σ
      have hns : ¬ Function.Surjective (stdSimplex.objEquiv.{0} x.1.2).toOrderHom := by
        intro hsu; apply hβ; intro y; rcases hsu y with ⟨t, ht⟩
        exact ⟨t, (stdSimplex_asOrderHom_eq x.1.2 t).trans ht⟩
      have hcard : (imSet (stdSimplex.objEquiv.{0} x.1.2)).card ≤ 1 := by
        by_contra hgt
        have hlt3 : (imSet (stdSimplex.objEquiv.{0} x.1.2)).card < 3 := by
          have := (skDelta_succ_self_iff_boundary (n := 1) (stdSimplex.objEquiv.{0} x.1.2)).mpr
            (by rwa [Equiv.symm_apply_apply])
          rw [skDelta_iff_card_le] at this
          omega
        have hmiss : ∃ j : Fin 3, ∀ t, (stdSimplex.objEquiv.{0} x.1.2).toOrderHom t ≠ j := by
          by_contra hall; push Not at hall; exact hns hall
        rcases hmiss with ⟨j, hj⟩
        have hexact : isExactFace j (stdSimplex.objEquiv.{0} x.1.2) := by
          refine ⟨hj, fun y hy => ?_⟩
          by_contra hny; push Not at hny
          have hsub : imSet (stdSimplex.objEquiv.{0} x.1.2) ⊆ (Finset.univ.erase j).erase y := by
            intro z hz; rcases Finset.mem_image.mp hz with ⟨t, _, rfl⟩
            exact Finset.mem_erase.mpr ⟨hny t, Finset.mem_erase.mpr ⟨hj t, Finset.mem_univ _⟩⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hy, Finset.mem_univ y⟩),
            Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin] at hle
          omega
        fin_cases j
        · exact h0 hexact
        · exact h1 hexact
        · exact h2 hexact
      change ¬ Function.Surjective (stdSimplex.asOrderHom _)
      intro hsu
      rcases hsu 0 with ⟨t₀, ht₀⟩
      rcases hsu 1 with ⟨t₁, ht₁⟩
      have ht₀' := (stdSimplex_asOrderHom_symm _ t₀).symm.trans ht₀
      have ht₁' := (stdSimplex_asOrderHom_symm _ t₁).symm.trans ht₁
      have hne : (stdSimplex.objEquiv.{0} x.1.2).toOrderHom t₀ ≠
          (stdSimplex.objEquiv.{0} x.1.2).toOrderHom t₁ := by
        intro heq
        have : (0 : Fin 2) = 1 := by
          calc (0 : Fin 2) = σ.toOrderHom ((stdSimplex.objEquiv.{0} x.1.2).toOrderHom t₀) :=
                ht₀'.symm
            _ = σ.toOrderHom ((stdSimplex.objEquiv.{0} x.1.2).toOrderHom t₁) := by rw [heq]
            _ = 1 := ht₁'
        exact absurd this (by decide)
      have h2le : 2 ≤ (imSet (stdSimplex.objEquiv.{0} x.1.2)).card := by
        have hsub : ({(stdSimplex.objEquiv.{0} x.1.2).toOrderHom t₀,
            (stdSimplex.objEquiv.{0} x.1.2).toOrderHom t₁} : Finset (Fin 3)) ⊆
            imSet (stdSimplex.objEquiv.{0} x.1.2) := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        have hle := Finset.card_le_card hsub
        rwa [Finset.card_pair hne] at hle
      omega
    dsimp only [evalV]
    rw [dif_neg h2, dif_neg h1, dif_neg h0]
    split_ifs with hα2 hα0
    · exact loop1_loopSpace_eq_const_of_bdry a _ (Or.inr (hβ_const σa))
    · exact loop1_loopSpace_eq_const_of_bdry b _ (Or.inr (hβ_const σb))
    · rfl
  have hD2_nat : ∀ {r₁ r₂ : SimplexCategoryᵒᵖ} (f : r₁ ⟶ r₂)
      (α : r₁.unop ⟶ ⦋m + 1⦌) (β' : r₁.unop ⟶ ⦋1⦌),
      evalD2 r₂ (f.unop ≫ α) (f.unop ≫ β') = Z.map f (evalD2 r₁ α β') := by
    intro r₁ r₂ f α β'
    cases sw <;> simp only [evalD2, Adeg, Bdeg, Bool.false_eq_true, ↓reduceIte]
    · refine Eq.trans ?_ (sset_nat a.1.1 f _)
      apply congrArg (a.1.1.app r₂)
      refine Eq.trans ?_ (tensor_std_map f _).symm
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Category.assoc]
    · refine Eq.trans ?_ (sset_nat b.1.1 f _)
      apply congrArg (b.1.1.app r₂)
      refine Eq.trans ?_ (tensor_std_map f _).symm
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Category.assoc]
  have hD0_nat : ∀ {r₁ r₂ : SimplexCategoryᵒᵖ} (f : r₁ ⟶ r₂)
      (α : r₁.unop ⟶ ⦋m + 1⦌) (β' : r₁.unop ⟶ ⦋1⦌),
      evalD0 r₂ (f.unop ≫ α) (f.unop ≫ β') = Z.map f (evalD0 r₁ α β') := by
    intro r₁ r₂ f α β'
    cases sw <;> simp only [evalD0, Adeg, Bdeg, Bool.false_eq_true, ↓reduceIte]
    · refine Eq.trans ?_ (sset_nat b.1.1 f _)
      apply congrArg (b.1.1.app r₂)
      refine Eq.trans ?_ (tensor_std_map f _).symm
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Category.assoc]
    · refine Eq.trans ?_ (sset_nat a.1.1 f _)
      apply congrArg (a.1.1.app r₂)
      refine Eq.trans ?_ (tensor_std_map f _).symm
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Category.assoc]
  have hD2_bdry : ∀ (r : SimplexCategoryᵒᵖ) (α : r.unop ⟶ ⦋m + 1⦌) (β' : r.unop ⟶ ⦋1⦌),
      stdSimplex.objEquiv.{0}.symm β' ∈ (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).obj r →
      evalD2 r α β' = Z.map (op (const0 r.unop)) z₀ := by
    intro r α β' hβ'
    cases sw <;> simp only [evalD2, Adeg, Bdeg, Bool.false_eq_true, ↓reduceIte]
    · exact loop1_loopSpace_eq_const_of_bdry a _ (Or.inr hβ')
    · exact loop1_loopSpace_eq_const_of_bdry b _ (Or.inr hβ')
  have hD0_bdry : ∀ (r : SimplexCategoryᵒᵖ) (α : r.unop ⟶ ⦋m + 1⦌) (β' : r.unop ⟶ ⦋1⦌),
      stdSimplex.objEquiv.{0}.symm β' ∈ (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).obj r →
      evalD0 r α β' = Z.map (op (const0 r.unop)) z₀ := by
    intro r α β' hβ'
    cases sw <;> simp only [evalD0, Adeg, Bdeg, Bool.false_eq_true, ↓reduceIte]
    · exact loop1_loopSpace_eq_const_of_bdry b _ (Or.inr hβ')
    · exact loop1_loopSpace_eq_const_of_bdry a _ (Or.inr hβ')
  let vMap : ((Λ[m + 1, (1 : Fin (m + 2))] : (Δ[m + 1] : SSet.{0}).Subcomplex).unionProd
      ∂Δ[2]).toSSet ⟶ Z :=
    { app := fun r => TypeCat.ofHom (evalV r)
      naturality := fun r₁ r₂ f => ConcreteCategory.hom_ext (C := Type) _ _ fun x => by
        let y : ((Λ[m + 1, (1 : Fin (m + 2))] : (Δ[m + 1] : SSet.{0}).Subcomplex).unionProd
            ∂Δ[2]).obj r₂ :=
          ⟨((Δ[m + 1] : SSet.{0}).map f x.1.1, (Δ[2] : SSet.{0}).map f x.1.2),
            ((Λ[m + 1, (1 : Fin (m + 2))] : (Δ[m + 1] : SSet.{0}).Subcomplex).unionProd
              ∂Δ[2]).map f x.2⟩
        change evalV r₂ y = Z.map f (evalV r₁ x)
        have hα₂_eq : stdSimplex.objEquiv.{0} y.1.1 = f.unop ≫ stdSimplex.objEquiv.{0} x.1.1 := by
          change stdSimplex.objEquiv.{0} ((Δ[m + 1] : SSet.{0}).map f x.1.1) = _
          rw [stdSimplex.map_apply, Equiv.apply_symm_apply]
        have hβ₂_eq : stdSimplex.objEquiv.{0} y.1.2 = f.unop ≫ stdSimplex.objEquiv.{0} x.1.2 := by
          change stdSimplex.objEquiv.{0} ((Δ[2] : SSet.{0}).map f x.1.2) = _
          rw [stdSimplex.map_apply, Equiv.apply_symm_apply]
        by_cases hβ₁ : x.1.2 ∈ (∂Δ[2] : (Δ[2] : SSet.{0}).Subcomplex).obj r₁
        · have hβ₂ : y.1.2 ∈ (∂Δ[2] : (Δ[2] : SSet.{0}).Subcomplex).obj r₂ := (∂Δ[2]).map f hβ₁
          have hnsβ : ¬ Function.Surjective (stdSimplex.objEquiv.{0} x.1.2).toOrderHom := by
            intro hsu; apply hβ₁; intro t; rcases hsu t with ⟨s, hs⟩
            exact ⟨s, (stdSimplex_asOrderHom_eq x.1.2 s).trans hs⟩
          by_cases hb2₁ : isExactFace (2 : Fin 3) (stdSimplex.objEquiv.{0} x.1.2)
          · have hL : evalV r₁ x = evalD2 r₁ (stdSimplex.objEquiv.{0} x.1.1)
                (factorDelta 2 (stdSimplex.objEquiv.{0} x.1.2) hb2₁.1) := by
              dsimp only [evalV]; rw [dif_pos hb2₁]
            rw [hL, ← hD2_nat f]
            by_cases hb2₂ : isExactFace (2 : Fin 3) (stdSimplex.objEquiv.{0} y.1.2)
            · dsimp only [evalV]; rw [dif_pos hb2₂, hα₂_eq]
              apply congrArg (evalD2 r₂ _)
              symm; apply factorDelta_unique
              rw [Category.assoc, factorDelta_comp, ← hβ₂_eq]
            · have hb1₂ : ¬ isExactFace (1 : Fin 3) (stdSimplex.objEquiv.{0} y.1.2) := fun h =>
                absurd (isExactFace_unique hb2₁ (isExactFace_of_comp hnsβ (hβ₂_eq ▸ h))) (by decide)
              have hb0₂ : ¬ isExactFace (0 : Fin 3) (stdSimplex.objEquiv.{0} y.1.2) := fun h =>
                absurd (isExactFace_unique hb2₁ (isExactFace_of_comp hnsβ (hβ₂_eq ▸ h))) (by decide)
              rw [hevalV_const_beta r₂ y hβ₂ hb2₂ hb1₂ hb0₂]
              have hm2 : ∀ t, (stdSimplex.objEquiv.{0} y.1.2).toOrderHom t ≠ 2 := by
                rw [hβ₂_eq]; exact fun t => hb2₁.1 (f.unop.toOrderHom t)
              have hfac : f.unop ≫ factorDelta 2 (stdSimplex.objEquiv.{0} x.1.2) hb2₁.1 =
                  factorDelta 2 (stdSimplex.objEquiv.{0} y.1.2) hm2 := by
                apply factorDelta_unique; rw [Category.assoc, factorDelta_comp, ← hβ₂_eq]
              rw [hfac]
              exact (hD2_bdry r₂ _ _ (factorDelta_mem_boundary_of_not_exact hm2 hb2₂)).symm
          · have hb2₂ : ¬ isExactFace (2 : Fin 3) (stdSimplex.objEquiv.{0} y.1.2) := fun h =>
              hb2₁ (isExactFace_of_comp hnsβ (hβ₂_eq ▸ h))
            by_cases hb1₁ : isExactFace (1 : Fin 3) (stdSimplex.objEquiv.{0} x.1.2)
            · have hL : evalV r₁ x = Φ.app r₁ (x.1.1,
                  stdSimplex.objEquiv.{0}.symm
                    (factorDelta 1 (stdSimplex.objEquiv.{0} x.1.2) hb1₁.1)) := by
                dsimp only [evalV]; rw [dif_neg hb2₁, dif_pos hb1₁]
              rw [hL]
              refine Eq.trans ?_ (sset_nat Φ f _)
              by_cases hb1₂ : isExactFace (1 : Fin 3) (stdSimplex.objEquiv.{0} y.1.2)
              · dsimp only [evalV]; rw [dif_neg hb2₂, dif_pos hb1₂]
                apply congrArg (Φ.app r₂)
                refine Eq.trans ?_ (tensor_std_map f _).symm
                rw [Equiv.apply_symm_apply]
                refine Prod.ext (stdSimplex.map_apply f x.1.1) ?_
                apply congrArg stdSimplex.objEquiv.{0}.symm
                symm; apply factorDelta_unique
                rw [Category.assoc, factorDelta_comp, ← hβ₂_eq]
              · have hb0₂ : ¬ isExactFace (0 : Fin 3) (stdSimplex.objEquiv.{0} y.1.2) := fun h =>
                  absurd (isExactFace_unique hb1₁ (isExactFace_of_comp hnsβ (hβ₂_eq ▸ h)))
                    (by decide)
                rw [hevalV_const_beta r₂ y hβ₂ hb2₂ hb1₂ hb0₂]
                have hm1 : ∀ t, (stdSimplex.objEquiv.{0} y.1.2).toOrderHom t ≠ 1 := by
                  rw [hβ₂_eq]; exact fun t => hb1₁.1 (f.unop.toOrderHom t)
                have hfac : f.unop ≫ factorDelta 1 (stdSimplex.objEquiv.{0} x.1.2) hb1₁.1 =
                    factorDelta 1 (stdSimplex.objEquiv.{0} y.1.2) hm1 := by
                  apply factorDelta_unique; rw [Category.assoc, factorDelta_comp, ← hβ₂_eq]
                have hbd1 := factorDelta_mem_boundary_of_not_exact hm1 hb1₂
                have hEq : ((Δ[m + 1] : SSet.{0}) ⊗ (Δ[1] : SSet.{0})).map f (x.1.1,
                    stdSimplex.objEquiv.{0}.symm
                      (factorDelta 1 (stdSimplex.objEquiv.{0} x.1.2) hb1₁.1)) =
                    (y.1.1, stdSimplex.objEquiv.{0}.symm
                      (factorDelta 1 (stdSimplex.objEquiv.{0} y.1.2) hm1)) := by
                  refine (tensor_std_map f _).trans ?_
                  rw [Equiv.apply_symm_apply, hfac]
                  exact Prod.ext (stdSimplex.map_apply f x.1.1).symm rfl
                rw [hEq]
                exact (hΦ_bdry r₂ _ hbd1).symm
            · have hb1₂ : ¬ isExactFace (1 : Fin 3) (stdSimplex.objEquiv.{0} y.1.2) := fun h =>
                hb1₁ (isExactFace_of_comp hnsβ (hβ₂_eq ▸ h))
              by_cases hb0₁ : isExactFace (0 : Fin 3) (stdSimplex.objEquiv.{0} x.1.2)
              · have hL : evalV r₁ x = evalD0 r₁ (stdSimplex.objEquiv.{0} x.1.1)
                    (factorDelta 0 (stdSimplex.objEquiv.{0} x.1.2) hb0₁.1) := by
                  dsimp only [evalV]; rw [dif_neg hb2₁, dif_neg hb1₁, dif_pos hb0₁]
                rw [hL, ← hD0_nat f]
                by_cases hb0₂ : isExactFace (0 : Fin 3) (stdSimplex.objEquiv.{0} y.1.2)
                · dsimp only [evalV]; rw [dif_neg hb2₂, dif_neg hb1₂, dif_pos hb0₂, hα₂_eq]
                  apply congrArg (evalD0 r₂ _)
                  symm; apply factorDelta_unique
                  rw [Category.assoc, factorDelta_comp, ← hβ₂_eq]
                · rw [hevalV_const_beta r₂ y hβ₂ hb2₂ hb1₂ hb0₂]
                  have hm0 : ∀ t, (stdSimplex.objEquiv.{0} y.1.2).toOrderHom t ≠ 0 := by
                    rw [hβ₂_eq]; exact fun t => hb0₁.1 (f.unop.toOrderHom t)
                  have hfac : f.unop ≫ factorDelta 0 (stdSimplex.objEquiv.{0} x.1.2) hb0₁.1 =
                      factorDelta 0 (stdSimplex.objEquiv.{0} y.1.2) hm0 := by
                    apply factorDelta_unique; rw [Category.assoc, factorDelta_comp, ← hβ₂_eq]
                  rw [hfac]
                  exact (hD0_bdry r₂ _ _ (factorDelta_mem_boundary_of_not_exact hm0 hb0₂)).symm
              · have hb0₂ : ¬ isExactFace (0 : Fin 3) (stdSimplex.objEquiv.{0} y.1.2) := fun h =>
                  hb0₁ (isExactFace_of_comp hnsβ (hβ₂_eq ▸ h))
                rw [hevalV_const_beta r₁ x hβ₁ hb2₁ hb1₁ hb0₁,
                  hevalV_const_beta r₂ y hβ₂ hb2₂ hb1₂ hb0₂, sset_map_const0_comp]
        · have hα₁_horn : x.1.1 ∈ (Λ[m + 1, (1 : Fin (m + 2))] :
              (Δ[m + 1] : SSet.{0}).Subcomplex).obj r₁ :=
            ((Subcomplex.mem_unionProd_iff _ _ _).mp x.2).resolve_left hβ₁
          have hα₂_horn : y.1.1 ∈ (Λ[m + 1, (1 : Fin (m + 2))] :
              (Δ[m + 1] : SSet.{0}).Subcomplex).obj r₂ :=
            (Λ[m + 1, (1 : Fin (m + 2))]).map f hα₁_horn
          have hnsα : ¬ Function.Surjective (stdSimplex.objEquiv.{0} x.1.1).toOrderHom := by
            intro hsu
            apply (SSet.mem_horn_iff (1 : Fin (m + 2)) x.1.1).mp hα₁_horn
            ext k; simp only [Set.mem_univ, iff_true]
            rcases hsu k with ⟨t, ht⟩
            exact Or.inl ⟨t, (stdSimplex_asOrderHom_eq x.1.1 t).trans ht⟩
          rw [hevalV_alpha r₁ x hα₁_horn, hevalV_alpha r₂ y hα₂_horn]
          by_cases ha2₁ : isExactFace (2 : Fin (m + 2)) (stdSimplex.objEquiv.{0} x.1.1)
          · rw [dif_pos ha2₁]
            by_cases ha2₂ : isExactFace (2 : Fin (m + 2)) (stdSimplex.objEquiv.{0} y.1.1)
            · rw [dif_pos ha2₂]
              refine Eq.trans ?_ (sset_nat a.1.1 f _)
              apply congrArg (a.1.1.app r₂)
              refine Eq.trans ?_ (tensor_std_map f _).symm
              rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
              refine Prod.ext ?_ ?_
              · apply congrArg stdSimplex.objEquiv.{0}.symm
                symm; apply factorDelta_unique; rw [Category.assoc, factorDelta_comp, ← hα₂_eq]
              · rw [hβ₂_eq, Category.assoc]
            · have ha0₂ : ¬ isExactFace (0 : Fin (m + 2)) (stdSimplex.objEquiv.{0} y.1.1) :=
                fun h =>
                fin_two_ne_zero n (isExactFace_unique ha2₁ (isExactFace_of_comp hnsα (hα₂_eq ▸ h)))
              rw [dif_neg ha2₂, dif_neg ha0₂]
              refine Eq.trans ?_ (sset_nat a.1.1 f _)
              have hm2 : ∀ t, (stdSimplex.objEquiv.{0} y.1.1).toOrderHom t ≠ 2 := by
                rw [hα₂_eq]; exact fun t => ha2₁.1 (f.unop.toOrderHom t)
              have hfac : f.unop ≫ factorDelta 2 (stdSimplex.objEquiv.{0} x.1.1) ha2₁.1 =
                  factorDelta 2 (stdSimplex.objEquiv.{0} y.1.1) hm2 := by
                apply factorDelta_unique; rw [Category.assoc, factorDelta_comp, ← hα₂_eq]
              have hbd := factorDelta_mem_boundary_of_not_exact hm2 ha2₂
              have hEq : ((Δ[m] : SSet.{0}) ⊗ (Δ[1] : SSet.{0})).map f
                  (stdSimplex.objEquiv.{0}.symm
                    (factorDelta 2 (stdSimplex.objEquiv.{0} x.1.1) ha2₁.1),
                   stdSimplex.objEquiv.{0}.symm (stdSimplex.objEquiv.{0} x.1.2 ≫ σa)) =
                  (stdSimplex.objEquiv.{0}.symm (factorDelta 2 (stdSimplex.objEquiv.{0} y.1.1) hm2),
                   stdSimplex.objEquiv.{0}.symm (f.unop ≫ stdSimplex.objEquiv.{0} x.1.2 ≫ σa)) := by
                refine (tensor_std_map f _).trans ?_
                rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, hfac]
              rw [hEq]; exact (a.1.2 r₂ _ hbd).symm
          · have ha2₂ : ¬ isExactFace (2 : Fin (m + 2)) (stdSimplex.objEquiv.{0} y.1.1) := fun h =>
              ha2₁ (isExactFace_of_comp hnsα (hα₂_eq ▸ h))
            rw [dif_neg ha2₁, dif_neg ha2₂]
            by_cases ha0₁ : isExactFace (0 : Fin (m + 2)) (stdSimplex.objEquiv.{0} x.1.1)
            · rw [dif_pos ha0₁]
              by_cases ha0₂ : isExactFace (0 : Fin (m + 2)) (stdSimplex.objEquiv.{0} y.1.1)
              · rw [dif_pos ha0₂]
                refine Eq.trans ?_ (sset_nat b.1.1 f _)
                apply congrArg (b.1.1.app r₂)
                refine Eq.trans ?_ (tensor_std_map f _).symm
                rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
                refine Prod.ext ?_ ?_
                · apply congrArg stdSimplex.objEquiv.{0}.symm
                  symm; apply factorDelta_unique; rw [Category.assoc, factorDelta_comp, ← hα₂_eq]
                · rw [hβ₂_eq, Category.assoc]
              · rw [dif_neg ha0₂]
                refine Eq.trans ?_ (sset_nat b.1.1 f _)
                have hm0 : ∀ t, (stdSimplex.objEquiv.{0} y.1.1).toOrderHom t ≠ 0 := by
                  rw [hα₂_eq]; exact fun t => ha0₁.1 (f.unop.toOrderHom t)
                have hfac : f.unop ≫ factorDelta 0 (stdSimplex.objEquiv.{0} x.1.1) ha0₁.1 =
                    factorDelta 0 (stdSimplex.objEquiv.{0} y.1.1) hm0 := by
                  apply factorDelta_unique; rw [Category.assoc, factorDelta_comp, ← hα₂_eq]
                have hbd := factorDelta_mem_boundary_of_not_exact hm0 ha0₂
                have hEq : ((Δ[m] : SSet.{0}) ⊗ (Δ[1] : SSet.{0})).map f
                    (stdSimplex.objEquiv.{0}.symm
                      (factorDelta 0 (stdSimplex.objEquiv.{0} x.1.1) ha0₁.1),
                     stdSimplex.objEquiv.{0}.symm (stdSimplex.objEquiv.{0} x.1.2 ≫ σb)) =
                    (stdSimplex.objEquiv.{0}.symm
                      (factorDelta 0 (stdSimplex.objEquiv.{0} y.1.1) hm0),
                     stdSimplex.objEquiv.{0}.symm
                       (f.unop ≫ stdSimplex.objEquiv.{0} x.1.2 ≫ σb)) := by
                  refine (tensor_std_map f _).trans ?_
                  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, hfac]
                rw [hEq]; exact (b.1.2 r₂ _ hbd).symm
            · have ha0₂ : ¬ isExactFace (0 : Fin (m + 2)) (stdSimplex.objEquiv.{0} y.1.1) :=
                fun h =>
                ha0₁ (isExactFace_of_comp hnsα (hα₂_eq ▸ h))
              rw [dif_neg ha0₁, dif_neg ha0₂, sset_map_const0_comp] }
  have : HasLiftingProperty
      ((Λ[m + 1, (1 : Fin (m + 2))] : (Δ[m + 1] : SSet.{0}).Subcomplex).unionProd ∂Δ[2]).ι
      (Limits.terminal.from Z) :=
    hasLiftingProperty_of_anodyne
      (SSet.prodStdSimplex.anodyneExtensions_unionProd_ι (1 : Fin (m + 2)) 2)
      (kanFibration_terminal_of_kanComplex Z)
  have hsqΨ : CommSq vMap
      ((Λ[m + 1, (1 : Fin (m + 2))] : (Δ[m + 1] : SSet.{0}).Subcomplex).unionProd ∂Δ[2]).ι
      (Limits.terminal.from Z) (Limits.terminal.from _) :=
    ⟨Limits.terminal.hom_ext _ _⟩
  let Ψ : (Δ[m + 1] : SSet.{0}) ⊗ (Δ[2] : SSet.{0}) ⟶ Z := hsqΨ.lift
  have hΨ_eq : ∀ (r : SimplexCategoryᵒᵖ) (x : ((Δ[m + 1] : SSet.{0}) ⊗ (Δ[2] : SSet.{0})).obj r)
      (hx : x ∈ ((Λ[m + 1, (1 : Fin (m + 2))] : (Δ[m + 1] : SSet.{0}).Subcomplex).unionProd
        ∂Δ[2]).obj r), Ψ.app r x = evalV r ⟨x, hx⟩ := fun r x hx =>
    congrArg (fun g => (ConcreteCategory.hom (g.app r)).toFun ⟨x, hx⟩) hsqΨ.fac_left
  let preδ1_2 : (Δ[m] : SSet.{0}) ⊗ (Δ[2] : SSet.{0}) ⟶
      (Δ[m + 1] : SSet.{0}) ⊗ (Δ[2] : SSet.{0}) :=
    { app := fun r => TypeCat.ofHom fun x =>
        (stdSimplex.objEquiv.{0}.symm (stdSimplex.objEquiv.{0} x.1 ≫ SimplexCategory.δ 1), x.2)
      naturality := fun _ _ f => ConcreteCategory.hom_ext (C := Type) _ _ fun x => by
        change (stdSimplex.objEquiv.{0}.symm
            (stdSimplex.objEquiv.{0} ((Δ[m] : SSet.{0}).map f x.1) ≫ SimplexCategory.δ 1),
            (Δ[2] : SSet.{0}).map f x.2) =
          ((Δ[m + 1] : SSet.{0}).map f
            (stdSimplex.objEquiv.{0}.symm (stdSimplex.objEquiv.{0} x.1 ≫ SimplexCategory.δ 1)),
           (Δ[2] : SSet.{0}).map f x.2)
        refine Prod.ext ?_ rfl
        refine (congrArg stdSimplex.objEquiv.{0}.symm ?_).trans (stdSimplex.map_apply f _).symm
        rw [Equiv.apply_symm_apply]
        exact (congrArg (· ≫ SimplexCategory.δ 1)
          ((congrArg stdSimplex.objEquiv.{0} (stdSimplex.map_apply f x.1)).trans
            (Equiv.apply_symm_apply _ _))).trans (Category.assoc _ _ _) }
  let σ : (LoopSpace m Z z₀) _⦋2⦌ :=
    ⟨preδ1_2 ≫ Ψ, fun r x hα => by
      have hns : ¬ Function.Surjective (stdSimplex.objEquiv.{0} x.1).toOrderHom := by
        intro hsu; apply hα; intro y; rcases hsu y with ⟨t, ht⟩
        exact ⟨t, (stdSimplex_asOrderHom_eq x.1 t).trans ht⟩
      have hex_miss : ∃ y : Fin (m + 1), ∀ t, (stdSimplex.objEquiv.{0} x.1).toOrderHom t ≠ y := by
        by_contra hall; push Not at hall; exact hns hall
      rcases hex_miss with ⟨y, hy⟩
      let j : Fin (m + 2) := (SimplexCategory.δ (1 : Fin (m + 2))).toOrderHom y
      have hj1 : j ≠ 1 := Fin.succAbove_ne 1 y
      have hmiss_j : ∀ t, (stdSimplex.objEquiv.{0} x.1 ≫ SimplexCategory.δ 1).toOrderHom t ≠ j :=
        fun t ht => hy t (δ_inj 1 ht)
      have hmiss_1 : ∀ t, (stdSimplex.objEquiv.{0} x.1 ≫ SimplexCategory.δ 1).toOrderHom t ≠ 1 :=
        fun t => Fin.succAbove_ne 1 _
      have hhorn : stdSimplex.objEquiv.{0}.symm
          (stdSimplex.objEquiv.{0} x.1 ≫ SimplexCategory.δ 1) ∈
          (Λ[m + 1, (1 : Fin (m + 2))] : (Δ[m + 1] : SSet.{0}).Subcomplex).obj r := by
        rw [SSet.mem_horn_iff]
        intro huniv
        have hj_in : j ∈ Set.range (stdSimplex.asOrderHom
            (stdSimplex.objEquiv.{0}.symm (stdSimplex.objEquiv.{0} x.1 ≫ SimplexCategory.δ 1))) ∪
            {1} := by rw [huniv]; exact Set.mem_univ j
        rcases hj_in with ⟨t, ht⟩ | heq
        · exact hmiss_j t ((stdSimplex_asOrderHom_symm _ t).symm.trans ht)
        · exact hj1 heq
      have hmem : preδ1_2.app r x ∈ ((Λ[m + 1, (1 : Fin (m + 2))] :
          (Δ[m + 1] : SSet.{0}).Subcomplex).unionProd ∂Δ[2]).obj r :=
        (Subcomplex.mem_unionProd_iff _ _ _).mpr (Or.inr hhorn)
      rw [show (preδ1_2 ≫ Ψ).app r x = Ψ.app r (preδ1_2.app r x) from rfl, hΨ_eq r _ hmem,
        hevalV_alpha r _ hhorn]
      have hα_simp : stdSimplex.objEquiv.{0} (preδ1_2.app r x).1 =
          stdSimplex.objEquiv.{0} x.1 ≫ SimplexCategory.δ 1 := Equiv.apply_symm_apply _ _
      rw [hα_simp]
      have hne2 : ¬ isExactFace (2 : Fin (m + 2))
          (stdSimplex.objEquiv.{0} x.1 ≫ SimplexCategory.δ 1) := fun h2 => by
        rcases h2.2 1 (fin_two_ne_one n).symm with ⟨t, ht⟩; exact hmiss_1 t ht
      have hne0 : ¬ isExactFace (0 : Fin (m + 2))
          (stdSimplex.objEquiv.{0} x.1 ≫ SimplexCategory.δ 1) := fun h0 => by
        rcases h0.2 1 (fin_one_ne_zero n) with ⟨t, ht⟩; exact hmiss_1 t ht
      rw [dif_neg hne2, dif_neg hne0]⟩
  refine ⟨σ, ?_, ?_, ?_⟩
  · -- `d₂ σ = if sw then b else a`
    apply Subtype.ext; apply sset_hom_ext; intro r x
    let y : ((Δ[m + 1] : SSet.{0}) ⊗ (Δ[2] : SSet.{0})).obj r :=
      (stdSimplex.objEquiv.{0}.symm (stdSimplex.objEquiv.{0} x.1 ≫ SimplexCategory.δ 1),
       stdSimplex.objEquiv.{0}.symm (stdSimplex.objEquiv.{0} x.2 ≫ SimplexCategory.δ 2))
    have hβ : y.2 ∈ (∂Δ[2] : (Δ[2] : SSet.{0}).Subcomplex).obj r :=
      comp_δ_mem_bdry (k := 1) 2 (stdSimplex.objEquiv.{0} x.2)
    have hmem : y ∈ ((Λ[m + 1, (1 : Fin (m + 2))] : (Δ[m + 1] : SSet.{0}).Subcomplex).unionProd
        ∂Δ[2]).obj r := (Subcomplex.mem_unionProd_iff _ _ _).mpr (Or.inl hβ)
    change Ψ.app r y = (if sw then b else a).1.1.app r x
    rw [hΨ_eq r y hmem]
    have hm2 : ∀ t, (stdSimplex.objEquiv.{0} y.2).toOrderHom t ≠ 2 := by
      have : stdSimplex.objEquiv.{0} y.2 = stdSimplex.objEquiv.{0} x.2 ≫ SimplexCategory.δ 2 :=
        Equiv.apply_symm_apply _ _
      rw [this]; exact fun t => Fin.succAbove_ne 2 _
    by_cases hb2 : isExactFace (2 : Fin 3) (stdSimplex.objEquiv.{0} y.2)
    · dsimp only [evalV]; rw [dif_pos hb2]
      have hfac :
          factorDelta 2 (stdSimplex.objEquiv.{0} y.2) hb2.1 = stdSimplex.objEquiv.{0} x.2 := by
        symm; apply factorDelta_unique; exact (Equiv.apply_symm_apply _ _).symm
      have hαy : stdSimplex.objEquiv.{0} y.1 = stdSimplex.objEquiv.{0} x.1 ≫ SimplexCategory.δ 1 :=
        Equiv.apply_symm_apply _ _
      rw [hfac, hαy]
      cases sw <;> simp only [evalD2, Adeg, Bdeg, Bool.false_eq_true, ↓reduceIte]
      · rw [Category.assoc, sc_δ1_σ1 n,
          Category.comp_id, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        rfl
      · rw [Category.assoc, sc_δ1_σ0 n,
          Category.comp_id, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        rfl
    · have hbdx : x.2 ∈ (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).obj r := by
        have h1 := factorDelta_mem_boundary_of_not_exact hm2 hb2
        have hfac :
            factorDelta 2 (stdSimplex.objEquiv.{0} y.2) hm2 = stdSimplex.objEquiv.{0} x.2 := by
          symm; apply factorDelta_unique; exact (Equiv.apply_symm_apply _ _).symm
        rw [hfac, Equiv.symm_apply_apply] at h1; exact h1
      have hb1 : ¬ isExactFace (1 : Fin 3) (stdSimplex.objEquiv.{0} y.2) := fun h => by
        rcases h.2 2 (by decide) with ⟨t, ht⟩; exact hm2 t ht
      have hb0 : ¬ isExactFace (0 : Fin 3) (stdSimplex.objEquiv.{0} y.2) := fun h => by
        rcases h.2 2 (by decide) with ⟨t, ht⟩; exact hm2 t ht
      rw [hevalV_const_beta r ⟨y, hmem⟩ hβ hb2 hb1 hb0]
      cases sw <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact (loop1_loopSpace_eq_const_of_bdry a x (Or.inr hbdx)).symm
      · exact (loop1_loopSpace_eq_const_of_bdry b x (Or.inr hbdx)).symm
  · -- `d₀ σ = if sw then a else b`
    apply Subtype.ext; apply sset_hom_ext; intro r x
    let y : ((Δ[m + 1] : SSet.{0}) ⊗ (Δ[2] : SSet.{0})).obj r :=
      (stdSimplex.objEquiv.{0}.symm (stdSimplex.objEquiv.{0} x.1 ≫ SimplexCategory.δ 1),
       stdSimplex.objEquiv.{0}.symm (stdSimplex.objEquiv.{0} x.2 ≫ SimplexCategory.δ 0))
    have hβ : y.2 ∈ (∂Δ[2] : (Δ[2] : SSet.{0}).Subcomplex).obj r :=
      comp_δ_mem_bdry (k := 1) 0 (stdSimplex.objEquiv.{0} x.2)
    have hmem : y ∈ ((Λ[m + 1, (1 : Fin (m + 2))] : (Δ[m + 1] : SSet.{0}).Subcomplex).unionProd
        ∂Δ[2]).obj r := (Subcomplex.mem_unionProd_iff _ _ _).mpr (Or.inl hβ)
    change Ψ.app r y = (if sw then a else b).1.1.app r x
    rw [hΨ_eq r y hmem]
    have hm0 : ∀ t, (stdSimplex.objEquiv.{0} y.2).toOrderHom t ≠ 0 := by
      have : stdSimplex.objEquiv.{0} y.2 = stdSimplex.objEquiv.{0} x.2 ≫ SimplexCategory.δ 0 :=
        Equiv.apply_symm_apply _ _
      rw [this]; exact fun t => Fin.succAbove_ne 0 _
    have hb2 : ¬ isExactFace (2 : Fin 3) (stdSimplex.objEquiv.{0} y.2) := fun h => by
      rcases h.2 0 (by decide) with ⟨t, ht⟩; exact hm0 t ht
    have hb1 : ¬ isExactFace (1 : Fin 3) (stdSimplex.objEquiv.{0} y.2) := fun h => by
      rcases h.2 0 (by decide) with ⟨t, ht⟩; exact hm0 t ht
    by_cases hb0 : isExactFace (0 : Fin 3) (stdSimplex.objEquiv.{0} y.2)
    · dsimp only [evalV]; rw [dif_neg hb2, dif_neg hb1, dif_pos hb0]
      have hfac :
          factorDelta 0 (stdSimplex.objEquiv.{0} y.2) hb0.1 = stdSimplex.objEquiv.{0} x.2 := by
        symm; apply factorDelta_unique; exact (Equiv.apply_symm_apply _ _).symm
      have hαy : stdSimplex.objEquiv.{0} y.1 = stdSimplex.objEquiv.{0} x.1 ≫ SimplexCategory.δ 1 :=
        Equiv.apply_symm_apply _ _
      rw [hfac, hαy]
      cases sw <;> simp only [evalD0, Adeg, Bdeg, Bool.false_eq_true, ↓reduceIte]
      · rw [Category.assoc, sc_δ1_σ0 n,
          Category.comp_id, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        rfl
      · rw [Category.assoc, sc_δ1_σ1 n,
          Category.comp_id, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        rfl
    · have hbdx : x.2 ∈ (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).obj r := by
        have h1 := factorDelta_mem_boundary_of_not_exact hm0 hb0
        have hfac :
            factorDelta 0 (stdSimplex.objEquiv.{0} y.2) hm0 = stdSimplex.objEquiv.{0} x.2 := by
          symm; apply factorDelta_unique; exact (Equiv.apply_symm_apply _ _).symm
        rw [hfac, Equiv.symm_apply_apply] at h1; exact h1
      rw [hevalV_const_beta r ⟨y, hmem⟩ hβ hb2 hb1 hb0]
      cases sw <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact (loop1_loopSpace_eq_const_of_bdry b x (Or.inr hbdx)).symm
      · exact (loop1_loopSpace_eq_const_of_bdry a x (Or.inr hbdx)).symm
  · -- `d₁ σ = c`
    apply Subtype.ext; apply sset_hom_ext; intro r x
    let y : ((Δ[m + 1] : SSet.{0}) ⊗ (Δ[2] : SSet.{0})).obj r :=
      (stdSimplex.objEquiv.{0}.symm (stdSimplex.objEquiv.{0} x.1 ≫ SimplexCategory.δ 1),
       stdSimplex.objEquiv.{0}.symm (stdSimplex.objEquiv.{0} x.2 ≫ SimplexCategory.δ 1))
    have hβ : y.2 ∈ (∂Δ[2] : (Δ[2] : SSet.{0}).Subcomplex).obj r :=
      comp_δ_mem_bdry (k := 1) 1 (stdSimplex.objEquiv.{0} x.2)
    have hmem : y ∈ ((Λ[m + 1, (1 : Fin (m + 2))] : (Δ[m + 1] : SSet.{0}).Subcomplex).unionProd
        ∂Δ[2]).obj r := (Subcomplex.mem_unionProd_iff _ _ _).mpr (Or.inl hβ)
    change Ψ.app r y = c.1.1.app r x
    rw [hΨ_eq r y hmem, hc_def r x]
    have hm1 : ∀ t, (stdSimplex.objEquiv.{0} y.2).toOrderHom t ≠ 1 := by
      have : stdSimplex.objEquiv.{0} y.2 = stdSimplex.objEquiv.{0} x.2 ≫ SimplexCategory.δ 1 :=
        Equiv.apply_symm_apply _ _
      rw [this]; exact fun t => Fin.succAbove_ne 1 _
    have hb2 : ¬ isExactFace (2 : Fin 3) (stdSimplex.objEquiv.{0} y.2) := fun h => by
      rcases h.2 1 (by decide) with ⟨t, ht⟩; exact hm1 t ht
    have hb0 : ¬ isExactFace (0 : Fin 3) (stdSimplex.objEquiv.{0} y.2) := fun h => by
      rcases h.2 1 (by decide) with ⟨t, ht⟩; exact hm1 t ht
    by_cases hb1 : isExactFace (1 : Fin 3) (stdSimplex.objEquiv.{0} y.2)
    · dsimp only [evalV]; rw [dif_neg hb2, dif_pos hb1]
      have hfac :
          factorDelta 1 (stdSimplex.objEquiv.{0} y.2) hb1.1 = stdSimplex.objEquiv.{0} x.2 := by
        symm; apply factorDelta_unique; exact (Equiv.apply_symm_apply _ _).symm
      rw [hfac, Equiv.symm_apply_apply]
    · have hbdx : x.2 ∈ (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).obj r := by
        have h1 := factorDelta_mem_boundary_of_not_exact hm1 hb1
        have hfac :
            factorDelta 1 (stdSimplex.objEquiv.{0} y.2) hm1 = stdSimplex.objEquiv.{0} x.2 := by
          symm; apply factorDelta_unique; exact (Equiv.apply_symm_apply _ _).symm
        rw [hfac, Equiv.symm_apply_apply] at h1; exact h1
      rw [hevalV_const_beta r ⟨y, hmem⟩ hβ hb2 hb1 hb0]
      exact (hΦ_bdry r _ hbdx).symm

/-- Simplicial Eckmann–Hilton: for any `n : ℕ` and Kan complex `Z`, `Pi1 (LoopSpace (n + 1) Z z₀)`
is abelian. -/
lemma pi1_loopSpace_abelian (n : ℕ) (Z : SSet.{0}) [KanComplex Z] (z₀ : Z _⦋0⦌)
    [KanComplex (LoopSpace (n + 1) Z z₀)] :
    ∀ u v : Pi1 (LoopSpace (n + 1) Z z₀) (loopPt (n + 1) Z z₀),
      Pi1.mul u v = Pi1.mul v u := by
  let m := n + 1
  intro u v
  refine Quot.inductionOn u fun (a : Loop1 (LoopSpace m Z z₀) (loopPt m Z z₀)) =>
    Quot.inductionOn v fun (b : Loop1 (LoopSpace m Z z₀) (loopPt m Z z₀)) => ?_
  obtain ⟨Φ, hΦ_bdry, hΦ_horn⟩ := loopSpace_horizontal_fill n Z z₀ a b
  let preδ1 : (Δ[m] : SSet.{0}) ⊗ (Δ[1] : SSet.{0}) ⟶
      (Δ[m + 1] : SSet.{0}) ⊗ (Δ[1] : SSet.{0}) :=
    { app := fun r => TypeCat.ofHom fun x =>
        (stdSimplex.objEquiv.{0}.symm (stdSimplex.objEquiv.{0} x.1 ≫ SimplexCategory.δ 1), x.2)
      naturality := fun _ _ f => ConcreteCategory.hom_ext (C := Type) _ _ fun x => by
        change (stdSimplex.objEquiv.{0}.symm
            (stdSimplex.objEquiv.{0} ((Δ[m] : SSet.{0}).map f x.1) ≫ SimplexCategory.δ 1),
            (Δ[1] : SSet.{0}).map f x.2) =
          ((Δ[m + 1] : SSet.{0}).map f
            (stdSimplex.objEquiv.{0}.symm (stdSimplex.objEquiv.{0} x.1 ≫ SimplexCategory.δ 1)),
           (Δ[1] : SSet.{0}).map f x.2)
        refine Prod.ext ?_ rfl
        refine (congrArg stdSimplex.objEquiv.{0}.symm ?_).trans (stdSimplex.map_apply f _).symm
        rw [Equiv.apply_symm_apply]
        exact (congrArg (· ≫ SimplexCategory.δ 1)
          ((congrArg stdSimplex.objEquiv.{0} (stdSimplex.map_apply f x.1)).trans
            (Equiv.apply_symm_apply _ _))).trans (Category.assoc _ _ _) }
  have hc_bdry : ∀ (r : SimplexCategoryᵒᵖ) (x : ((Δ[m] : SSet.{0}) ⊗ (Δ[1] : SSet.{0})).obj r),
      x.1 ∈ (∂Δ[m] : (Δ[m] : SSet.{0}).Subcomplex).obj r ∨
      x.2 ∈ (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).obj r →
      (preδ1 ≫ Φ).app r x = Z.map (op (const0 r.unop)) z₀ := by
    intro r x hx
    rcases hx with hα | hβ
    · have hns : ¬ Function.Surjective (stdSimplex.objEquiv.{0} x.1).toOrderHom := by
        intro hsu; apply hα; intro y; rcases hsu y with ⟨t, ht⟩
        exact ⟨t, (stdSimplex_asOrderHom_eq x.1 t).trans ht⟩
      have hex_miss : ∃ y : Fin (m + 1), ∀ t, (stdSimplex.objEquiv.{0} x.1).toOrderHom t ≠ y := by
        by_contra hall; push Not at hall; exact hns hall
      rcases hex_miss with ⟨y, hy⟩
      let j : Fin (m + 2) := (SimplexCategory.δ (1 : Fin (m + 2))).toOrderHom y
      have hj1 : j ≠ 1 := Fin.succAbove_ne 1 y
      have hmiss_j : ∀ t, (stdSimplex.objEquiv.{0} x.1 ≫ SimplexCategory.δ 1).toOrderHom t ≠ j :=
        fun t ht => hy t (δ_inj 1 ht)
      have hmiss_1 : ∀ t, (stdSimplex.objEquiv.{0} x.1 ≫ SimplexCategory.δ 1).toOrderHom t ≠ 1 :=
        fun t => Fin.succAbove_ne 1 _
      have hhorn : stdSimplex.objEquiv.{0}.symm
          (stdSimplex.objEquiv.{0} x.1 ≫ SimplexCategory.δ 1) ∈
          (Λ[m + 1, (1 : Fin (m + 2))] : (Δ[m + 1] : SSet.{0}).Subcomplex).obj r := by
        rw [SSet.mem_horn_iff]
        intro huniv
        have hj_in : j ∈ Set.range (stdSimplex.asOrderHom
            (stdSimplex.objEquiv.{0}.symm (stdSimplex.objEquiv.{0} x.1 ≫ SimplexCategory.δ 1))) ∪
            {1} := by rw [huniv]; exact Set.mem_univ j
        rcases hj_in with ⟨t, ht⟩ | heq
        · exact hmiss_j t ((stdSimplex_asOrderHom_symm _ t).symm.trans ht)
        · exact hj1 heq
      rw [show (preδ1 ≫ Φ).app r x = Φ.app r (preδ1.app r x) from rfl, hΦ_horn r _ hhorn]
      have hα_simp : stdSimplex.objEquiv.{0} (preδ1.app r x).1 =
          stdSimplex.objEquiv.{0} x.1 ≫ SimplexCategory.δ 1 := Equiv.apply_symm_apply _ _
      rw [hα_simp]
      have hne2 : ¬ isExactFace (2 : Fin (m + 2))
          (stdSimplex.objEquiv.{0} x.1 ≫ SimplexCategory.δ 1) := fun h2 => by
        rcases h2.2 1 (fin_two_ne_one n).symm with ⟨t, ht⟩; exact hmiss_1 t ht
      have hne0 : ¬ isExactFace (0 : Fin (m + 2))
          (stdSimplex.objEquiv.{0} x.1 ≫ SimplexCategory.δ 1) := fun h0 => by
        rcases h0.2 1 (fin_one_ne_zero n) with ⟨t, ht⟩; exact hmiss_1 t ht
      rw [dif_neg hne2, dif_neg hne0]
    · exact hΦ_bdry r (preδ1.app r x) hβ
  let c : Loop1 (LoopSpace m Z z₀) (loopPt m Z z₀) :=
    ⟨⟨preδ1 ≫ Φ, fun r x hα => hc_bdry r x (Or.inl hα)⟩,
     Subtype.ext (sset_hom_ext fun r x =>
       hc_bdry r
         (x.1, stdSimplex.objEquiv.{0}.symm (stdSimplex.objEquiv.{0} x.2 ≫ SimplexCategory.δ 1))
         (Or.inr (comp_δ_mem_bdry (k := 0) 1 (stdSimplex.objEquiv.{0} x.2)))),
     Subtype.ext (sset_hom_ext fun r x =>
       hc_bdry r
         (x.1, stdSimplex.objEquiv.{0}.symm (stdSimplex.objEquiv.{0} x.2 ≫ SimplexCategory.δ 0))
         (Or.inr (comp_δ_mem_bdry (k := 0) 0 (stdSimplex.objEquiv.{0} x.2))))⟩
  have h1 : CompRel a b c :=
    loopSpace_compRel_of_fill n Z z₀ a b Φ hΦ_bdry hΦ_horn c (fun _ _ => rfl) false
  have h2 : CompRel b a c :=
    loopSpace_compRel_of_fill n Z z₀ a b Φ hΦ_bdry hΦ_horn c (fun _ _ => rfl) true
  change Pi1.mul (Pi1.mk a) (Pi1.mk b) = Pi1.mul (Pi1.mk b) (Pi1.mk a)
  rw [Pi1.mul_eq_of_compRel h1, Pi1.mul_eq_of_compRel h2]

lemma pi1_totFib_abelian {Y : CosimplicialObject SSet.{0}} (hY : IsReedyFibrant Y)
    (y₀ : (Functor.const SimplexCategory).obj Δ[0] ⟶ Y) (n : ℕ) :
    haveI := kanComplex_kanFib (totProj Y n) (isKanFibration_totProj hY n) (totPt Y y₀ n)
    ∀ u v : Pi1 (KanFib (totProj Y n) (totPt Y y₀ n))
      (kanFibBase (totProj Y n) (totPt Y y₀ (n + 1))),
      Pi1.mul u v = Pi1.mul v u := by
  have : KanComplex (KanFib (totProj Y n) (totPt Y y₀ n)) :=
    kanComplex_kanFib (totProj Y n) (isKanFibration_totProj hY n) (totPt Y y₀ n)
  have : KanComplex (matchingFibObj Y y₀ n) :=
    kanComplex_kanFib (matchingMap Y (n + 1)) (hY (n + 1)) _
  let e := totFibIso Y y₀ n
  have : KanComplex (LoopSpace (n + 1) (matchingFibObj Y y₀ n) (matchingFibPt Y y₀ n)) :=
    kanComplex_of_iso e
  have hbase : e.hom.app (op ⦋0⦌) (kanFibBase (totProj Y n) (totPt Y y₀ (n + 1))) =
      loopPt (n + 1) (matchingFibObj Y y₀ n) (matchingFibPt Y y₀ n) :=
    totFibHom_base Y y₀ n
  have hinv_left : ∀ u : Pi1 (KanFib (totProj Y n) (totPt Y y₀ n))
      (kanFibBase (totProj Y n) (totPt Y y₀ (n + 1))),
      Pi1.cast (by
        change (e.hom ≫ e.inv).app (op ⦋0⦌) _ = _
        rw [e.hom_inv_id]; rfl)
        (Pi1.map e.inv _ (Pi1.map e.hom _ u)) = u := by
    intro u
    refine Quot.inductionOn u fun l => ?_
    exact Pi1.cast_mk_eq _ _ l
      (congrArg (fun g => (ConcreteCategory.hom (g.app (op ⦋1⦌))).toFun l.1) e.hom_inv_id)
  have hhom_inj : Function.Injective
      (Pi1.cast hbase ∘ Pi1.map e.hom (kanFibBase (totProj Y n) (totPt Y y₀ (n + 1)))) := by
    intro u₁ u₂ h
    have h' : Pi1.map e.hom _ u₁ = Pi1.map e.hom _ u₂ := (Pi1.cast_bijective hbase).1 h
    calc u₁ = Pi1.cast (by change (e.hom ≫ e.inv).app (op ⦋0⦌) _ = _; rw [e.hom_inv_id]; rfl)
                (Pi1.map e.inv _ (Pi1.map e.hom _ u₁)) := (hinv_left u₁).symm
      _ = Pi1.cast (by change (e.hom ≫ e.inv).app (op ⦋0⦌) _ = _; rw [e.hom_inv_id]; rfl)
                (Pi1.map e.inv _ (Pi1.map e.hom _ u₂)) := by rw [h']
      _ = u₂ := hinv_left u₂
  have hmul : ∀ u v : Pi1 (KanFib (totProj Y n) (totPt Y y₀ n))
      (kanFibBase (totProj Y n) (totPt Y y₀ (n + 1))),
      (Pi1.cast hbase ∘ Pi1.map e.hom (kanFibBase (totProj Y n) (totPt Y y₀ (n + 1))))
        (Pi1.mul u v) =
        Pi1.mul
          ((Pi1.cast hbase ∘ Pi1.map e.hom (kanFibBase (totProj Y n) (totPt Y y₀ (n + 1)))) u)
          ((Pi1.cast hbase ∘ Pi1.map e.hom (kanFibBase (totProj Y n) (totPt Y y₀ (n + 1)))) v) :=
    fun u v =>
      (congrArg (Pi1.cast hbase) (Pi1.map_mul e.hom _ u v)).trans (Pi1.cast_mul hbase _ _)
  intro u v
  apply hhom_inj
  rw [hmul u v, hmul v u]
  exact pi1_loopSpace_abelian n (matchingFibObj Y y₀ n) (matchingFibPt Y y₀ n) _ _


/-! ### Part 6: Counterexample `X = nerve (SingleObj (Equiv.Perm (Fin 3)))` & Disproof -/

abbrev S3 : Type := Equiv.Perm (Fin 3)
abbrev BS3 : SSet.{0} := CategoryTheory.nerve (SingleObj S3)

def toS3 {x y : SingleObj S3} (f : x ⟶ y) : S3 := f
def ofS3 {x y : SingleObj S3} (g : S3) : x ⟶ y := g

lemma toS3_comp {x y z : SingleObj S3} (f : x ⟶ y) (g : y ⟶ z) :
    toS3 (f ≫ g) = toS3 g * toS3 f := rfl

lemma toS3_id {x : SingleObj S3} : toS3 (𝟙 x) = 1 := rfl

/-- Ordered product `g (a + d - 1) * ... * g a` matching `SingleObj.comp_as_mul`. -/
def prodS3 {n : ℕ} (g : Fin n → S3) (a : ℕ) : (d : ℕ) → a + d ≤ n → S3
  | 0, _ => 1
  | d + 1, h => g ⟨a + d, by omega⟩ * prodS3 g a d (by omega)

lemma prodS3_add {n : ℕ} (g : Fin n → S3) (a d₁ d₂ : ℕ) (h : a + (d₁ + d₂) ≤ n) :
    prodS3 g (a + d₁) d₂ (by omega) * prodS3 g a d₁ (by omega) = prodS3 g a (d₁ + d₂) h := by
  induction d₂ with
  | zero => simp [prodS3]
  | succ d ih =>
    change (g ⟨a + d₁ + d, _⟩ * prodS3 g (a + d₁) d _) * prodS3 g a d₁ _ =
      g ⟨a + (d₁ + d), _⟩ * prodS3 g a (d₁ + d) _
    rw [mul_assoc, ih (by omega)]
    exact congrArg (· * prodS3 g a (d₁ + d) _)
      (congrArg g (Fin.ext (show a + d₁ + d = a + (d₁ + d) by omega)))

/-- Construct an `n`-simplex of `BS3` from its `n` spine edges `g : Fin n → S3`. -/
def mkBS3 {n : ℕ} (g : Fin n → S3) : BS3 _⦋n⦌ where
  obj _ := SingleObj.star S3
  map {i j} h :=
    ofS3 (prodS3 g i.1 (j.1 - i.1) (by
      have hj : j.1 ≤ n := Nat.lt_succ_iff.mp j.2
      have hij : i.1 ≤ j.1 := leOfHom h
      omega))
  map_id i := by
    have h0 : i.1 - i.1 = 0 := Nat.sub_self i.1
    change ofS3 (prodS3 g i.1 (i.1 - i.1) _) = 𝟙 (SingleObj.star S3)
    simp only [h0, prodS3]
    rfl
  map_comp {i j k} h₁ h₂ := by
    have hij : i.1 ≤ j.1 := leOfHom h₁
    have hjk : j.1 ≤ k.1 := leOfHom h₂
    have hk : k.1 ≤ n := Nat.lt_succ_iff.mp k.2
    have hsum : (j.1 - i.1) + (k.1 - j.1) = k.1 - i.1 := by omega
    have hj : i.1 + (j.1 - i.1) = j.1 := by omega
    change prodS3 g i.1 (k.1 - i.1) _ =
      prodS3 g j.1 (k.1 - j.1) _ * prodS3 g i.1 (j.1 - i.1) _
    have h1 : prodS3 g j.1 (k.1 - j.1) (by omega) =
        prodS3 g (i.1 + (j.1 - i.1)) (k.1 - j.1) (by omega) := by
      generalize_proofs p1 p2; revert p1 p2; rw [hj]; intro _ _; rfl
    have h2 : prodS3 g i.1 (k.1 - i.1) (by omega) =
        prodS3 g i.1 ((j.1 - i.1) + (k.1 - j.1)) (by omega) := by
      generalize_proofs p1 p2; revert p1 p2; rw [hsum]; intro _ _; rfl
    rw [h1, h2]
    exact (prodS3_add g i.1 (j.1 - i.1) (k.1 - j.1) (by omega)).symm

lemma mkBS3_map' {n : ℕ} (g : Fin n → S3) (i : ℕ) (hi : i < n) :
    toS3 ((mkBS3 g).map' i (i + 1) (by omega) hi) = g ⟨i, hi⟩ := by
  change prodS3 g i (i + 1 - i) _ = g ⟨i, hi⟩
  have h1 : i + 1 - i = 1 := by omega
  simp only [h1, prodS3, Nat.add_zero, mul_one]

instance instUniqueBS3Zero : Unique (BS3 _⦋0⦌) where
  default := mkBS3 Fin.elim0
  uniq _F := ComposableArrows.ext (fun _ => Subsingleton.elim _ _)
    (fun _ hi => (Nat.not_lt_zero _ hi).elim)

/-- Edge morphism `⦋1⦌ ⟶ ⦋k⦌` sending `0 ↦ a` and `1 ↦ b` for `a ≤ b`. -/
def pairHom {k : ℕ} (a b : Fin (k + 1)) (hab : a ≤ b) : ⦋1⦌ ⟶ ⦋k⦌ :=
  SimplexCategory.Hom.mk
    ⟨fun t => if t = 0 then a else b,
     fun t₁ t₂ ht => by fin_cases t₁ <;> fin_cases t₂ <;> simp [hab] at ht ⊢⟩

/-- Triangle morphism `⦋2⦌ ⟶ ⦋k⦌` sending `0 ↦ a, 1 ↦ b, 2 ↦ c` for `a ≤ b ≤ c`. -/
def triHom {k : ℕ} (a b c : Fin (k + 1)) (hab : a ≤ b) (hbc : b ≤ c) : ⦋2⦌ ⟶ ⦋k⦌ :=
  SimplexCategory.Hom.mk
    ⟨fun t => if t = 0 then a else if t = 1 then b else c,
     fun t₁ t₂ ht => by
       fin_cases t₁ <;> fin_cases t₂ <;> simp [hab, hbc, le_trans hab hbc] at ht ⊢⟩

lemma bs3_tri_mul {k : ℕ} (F : BS3 _⦋k⦌) (a b c : Fin (k + 1)) (hab : a ≤ b) (hbc : b ≤ c) :
    toS3 ((BS3.map (op (pairHom a c (le_trans hab hbc))) F).map' 0 1 (by decide) (by decide)) =
      toS3 ((BS3.map (op (pairHom b c hbc)) F).map' 0 1 (by decide) (by decide)) *
      toS3 ((BS3.map (op (pairHom a b hab)) F).map' 0 1 (by decide) (by decide)) := by
  have hc := congrArg toS3 (F.map_comp (homOfLE hab) (homOfLE hbc))
  rw [toS3_comp] at hc
  exact hc

lemma bs3_pair_self {k : ℕ} (F : BS3 _⦋k⦌) (a : Fin (k + 1)) :
    toS3 ((BS3.map (op (pairHom a a (le_refl a))) F).map' 0 1 (by decide) (by decide)) = 1 := by
  have hi := congrArg toS3 (F.map_id a)
  rw [toS3_id] at hi
  exact hi

/-- `BS3 = nerve (SingleObj S3)` is a Kan complex. -/
lemma kanComplex_BS3 : KanComplex BS3 := by
  apply kanComplex_of_hornFilling
  intro k i σ₀
  cases k with
  | zero =>
    -- `Λ[1, i] ⟶ BS3`: extend by constant 1-simplex `mkBS3 (fun _ => 1)`
    let σ : BS3 _⦋1⦌ := mkBS3 (fun _ => 1)
    refine ⟨SSet.yonedaEquiv.symm σ, sset_hom_ext fun m x => ?_⟩
    have hx := (SSet.mem_horn_iff i x.1).mp x.2
    have hconst : ∀ a b : Fin (m.unop.len + 1),
        (stdSimplex.objEquiv.{0} x.1).toOrderHom a =
        (stdSimplex.objEquiv.{0} x.1).toOrderHom b := by
      have hmiss : ∃ j : Fin 2, j ≠ i ∧ ∀ t, (stdSimplex.objEquiv.{0} x.1).toOrderHom t ≠ j := by
        have hne : ∃ j : Fin 2, j ∉ Set.range (stdSimplex.asOrderHom x.1) ∪ {i} := by
          by_contra hall; apply hx; ext j; simp only [Set.mem_univ, iff_true]
          by_contra hj; exact hall ⟨j, hj⟩
        rcases hne with ⟨j, hj⟩
        exact ⟨j, fun h => hj (Or.inr h), fun t ht =>
          hj (Or.inl ⟨t, (stdSimplex_asOrderHom_eq x.1 t).trans ht⟩)⟩
      rcases hmiss with ⟨j, _, hmj⟩
      intro a b
      apply Fin.ext
      have ha1 : ((stdSimplex.objEquiv.{0} x.1).toOrderHom a).1 < 2 :=
        ((stdSimplex.objEquiv.{0} x.1).toOrderHom a).2
      have hb1 : ((stdSimplex.objEquiv.{0} x.1).toOrderHom b).1 < 2 :=
        ((stdSimplex.objEquiv.{0} x.1).toOrderHom b).2
      have hj1 : j.1 < 2 := j.2
      have hja : ((stdSimplex.objEquiv.{0} x.1).toOrderHom a).1 ≠ j.1 := fun h => hmj a (Fin.ext h)
      have hjb : ((stdSimplex.objEquiv.{0} x.1).toOrderHom b).1 ≠ j.1 := fun h => hmj b (Fin.ext h)
      omega
    let v : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.Hom.mk
      ⟨fun _ => (stdSimplex.objEquiv.{0} x.1).toOrderHom 0, fun _ _ _ => le_refl _⟩
    have hfac : const0 m.unop ≫ v = stdSimplex.objEquiv.{0} x.1 :=
      simplex_hom_ext fun t => hconst 0 t
    have hv_mem : stdSimplex.objEquiv.{0}.symm v ∈
        (Λ[0 + 1, i] : (Δ[0 + 1] : SSet.{0}).Subcomplex).obj (op ⦋0⦌) := by
      have hmap : (Δ[0 + 1] : SSet.{0}).map
          (op (SimplexCategory.Hom.mk ⟨fun _ => 0, fun _ _ _ => le_refl _⟩)) x.1 =
          stdSimplex.objEquiv.{0}.symm v := by
        refine (stdSimplex.map_apply _ x.1).trans ?_
        exact congrArg stdSimplex.objEquiv.{0}.symm (simplex_hom_ext fun _ => rfl)
      rw [← hmap]
      exact (Λ[0 + 1, i]).map _ x.2
    have hx_eq : x = (Λ[0 + 1, i] : (Δ[0 + 1] : SSet.{0}).Subcomplex).toSSet.map
        (op (const0 m.unop)) ⟨stdSimplex.objEquiv.{0}.symm v, hv_mem⟩ := by
      apply Subtype.ext
      change x.1 = (Δ[0 + 1] : SSet.{0}).map (op (const0 m.unop)) (stdSimplex.objEquiv.{0}.symm v)
      refine Eq.trans ?_ (stdSimplex.map_apply _ _).symm
      rw [Equiv.apply_symm_apply]
      change x.1 = stdSimplex.objEquiv.{0}.symm (const0 m.unop ≫ v)
      rw [hfac, Equiv.symm_apply_apply]
    change σ₀.app m x = (SSet.yonedaEquiv.symm σ).app m x.1
    rw [sset_yoneda_symm_app σ x.1, ← hfac, sset_map_op_comp]
    refine (congrArg (σ₀.app m) hx_eq).trans ((sset_nat σ₀ (op (const0 m.unop)) _).trans ?_)
    exact congrArg (BS3.map (op (const0 m.unop))) (Subsingleton.elim _ _)
  | succ k' =>
    cases k' with
    | zero =>
      -- `k = 1`: `Λ[2, i] ⟶ BS3`
      have hδ_mem : ∀ (j : Fin 3), j ≠ i →
          stdSimplex.objEquiv.{0}.symm (SimplexCategory.δ j) ∈
            (Λ[2, i] : (Δ[2] : SSet.{0}).Subcomplex).obj (op ⦋1⦌) := by
        intro j hj
        rw [SSet.mem_horn_iff]
        intro huniv
        have hj_in : j ∈ Set.range (stdSimplex.asOrderHom
            (stdSimplex.objEquiv.{0}.symm (SimplexCategory.δ j))) ∪ {i} := by
          rw [huniv]; exact Set.mem_univ j
        rcases hj_in with ⟨t, ht⟩ | heq
        · exact Fin.succAbove_ne j t ((stdSimplex_asOrderHom_symm _ t).symm.trans ht)
        · exact hj heq
      let edgeOf : ∀ (j : Fin 3), j ≠ i → S3 := fun j hj =>
        toS3 ((σ₀.app (op ⦋1⦌)
          ⟨stdSimplex.objEquiv.{0}.symm (SimplexCategory.δ j), hδ_mem j hj⟩).map'
          0 1 (by decide) (by decide))
      let g : Fin 2 → S3 :=
        if h0 : i = 0 then
          fun t => if t = 0 then edgeOf 2 (by rw [h0]; decide) else
            edgeOf 1 (by rw [h0]; decide) * (edgeOf 2 (by rw [h0]; decide))⁻¹
        else if h1 : i = 1 then
          fun t => if t = 0 then edgeOf 2 (by rw [h1]; decide) else edgeOf 0 (by rw [h1]; decide)
        else
          have h2 : i = 2 := by fin_cases i <;> simp_all
          fun t => if t = 0 then (edgeOf 0 (by rw [h2]; decide))⁻¹ * edgeOf 1 (by rw [h2]; decide)
            else edgeOf 0 (by rw [h2]; decide)
      let σ : BS3 _⦋2⦌ := mkBS3 g
      have hδ_agree : ∀ (j : Fin 3) (hj : j ≠ i),
          σ₀.app (op ⦋1⦌) ⟨stdSimplex.objEquiv.{0}.symm (SimplexCategory.δ j), hδ_mem j hj⟩ =
            BS3.δ j σ := by
        intro j hj
        apply ComposableArrows.ext (fun _ => Subsingleton.elim _ _)
        intro t ht
        change t < 1 at ht
        have ht0 : t = 0 := by omega
        subst ht0
        change edgeOf j hj = toS3 ((BS3.δ j σ).map' 0 1 (by decide) (by decide))
        have hd2 : toS3 ((BS3.δ 2 σ).map' 0 1 (by decide) (by decide)) = g 0 := by
          change prodS3 g 0 (1 - 0) (by decide) = g 0; simp [prodS3]
        have hd0 : toS3 ((BS3.δ 0 σ).map' 0 1 (by decide) (by decide)) = g 1 := by
          change prodS3 g 1 (2 - 1) (by decide) = g 1; simp [prodS3]
        have hd1 : toS3 ((BS3.δ 1 σ).map' 0 1 (by decide) (by decide)) = g 1 * g 0 := by
          change prodS3 g 0 (2 - 0) (by decide) = g 1 * g 0; simp [prodS3]
        fin_cases i <;> fin_cases j <;> dsimp only <;> try exact absurd rfl hj
        · change edgeOf 1 hj = toS3 ((BS3.δ 1 σ).map' 0 1 (by decide) (by decide))
          rw [hd1]; simp [g, inv_mul_cancel_right]
        · change edgeOf 2 hj = toS3 ((BS3.δ 2 σ).map' 0 1 (by decide) (by decide))
          rw [hd2]; simp [g]
        · change edgeOf 0 hj = toS3 ((BS3.δ 0 σ).map' 0 1 (by decide) (by decide))
          rw [hd0]; simp [g]
        · change edgeOf 2 hj = toS3 ((BS3.δ 2 σ).map' 0 1 (by decide) (by decide))
          rw [hd2]; simp [g]
        · change edgeOf 0 hj = toS3 ((BS3.δ 0 σ).map' 0 1 (by decide) (by decide))
          rw [hd0]; simp [g]
        · change edgeOf 1 hj = toS3 ((BS3.δ 1 σ).map' 0 1 (by decide) (by decide))
          rw [hd1]; simp [g, mul_inv_cancel_left]
      refine ⟨SSet.yonedaEquiv.symm σ, sset_hom_ext fun m x => ?_⟩
      obtain ⟨j, hj, hmj⟩ := horn_exists_missing (n := 0) i m x
      let γ := factorDelta j (stdSimplex.objEquiv.{0} x.1) hmj
      have hγ : γ ≫ SimplexCategory.δ j = stdSimplex.objEquiv.{0} x.1 := factorDelta_comp j _ hmj
      have hx_eq : x = (Λ[2, i] : (Δ[2] : SSet.{0}).Subcomplex).toSSet.map (op γ)
          ⟨stdSimplex.objEquiv.{0}.symm (SimplexCategory.δ j), hδ_mem j hj⟩ := by
        apply Subtype.ext
        change x.1 =
          (Δ[2] : SSet.{0}).map (op γ) (stdSimplex.objEquiv.{0}.symm (SimplexCategory.δ j))
        refine Eq.trans ?_ (stdSimplex.map_apply _ _).symm
        rw [Equiv.apply_symm_apply]
        change x.1 = stdSimplex.objEquiv.{0}.symm (γ ≫ SimplexCategory.δ j)
        rw [hγ, Equiv.symm_apply_apply]
      change σ₀.app m x = (SSet.yonedaEquiv.symm σ).app m x.1
      rw [sset_yoneda_symm_app σ x.1, ← hγ, sset_map_op_comp]
      exact (congrArg (σ₀.app m) hx_eq).trans
        ((sset_nat σ₀ (op γ) _).trans (congrArg (BS3.map (op γ)) (hδ_agree j hj)))
    | succ k'' =>
      -- `k = k'' + 2`, so `Δ[k'' + 3]` has `k'' + 4 ≥ 4` vertices!
      have hpair_mem : ∀ (a b : Fin (k'' + 4)) (hab : a ≤ b),
          stdSimplex.objEquiv.{0}.symm (pairHom a b hab) ∈
            (Λ[k'' + 3, i] : (Δ[k'' + 3] : SSet.{0}).Subcomplex).obj (op ⦋1⦌) := by
        intro a b hab
        have hex : ∃ w : Fin (k'' + 4), w ≠ i ∧ w ≠ a ∧ w ≠ b := by
          have hcard : ({i, a, b} : Finset (Fin (k'' + 4))).card <
              (Finset.univ : Finset (Fin (k'' + 4))).card := by
            calc ({i, a, b} : Finset (Fin (k'' + 4))).card
                ≤ 3 := by
                  refine (Finset.card_insert_le _ _).trans ?_
                  refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
                  simp
              _ < k'' + 4 := by omega
              _ = (Finset.univ : Finset (Fin (k'' + 4))).card := by rw [Finset.card_fin]
          obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
          exact ⟨w, hw.1, hw.2.1, hw.2.2⟩
        rcases hex with ⟨w, hwi, hwa, hwb⟩
        rw [SSet.mem_horn_iff]
        intro huniv
        have hw_in : w ∈ Set.range (stdSimplex.asOrderHom
            (stdSimplex.objEquiv.{0}.symm (pairHom a b hab))) ∪ {i} := by
          rw [huniv]; exact Set.mem_univ w
        rcases hw_in with ⟨t, ht⟩ | heq
        · have ht' := (stdSimplex_asOrderHom_symm (pairHom a b hab) t).symm.trans ht
          fin_cases t
          · exact hwa ht'.symm
          · exact hwb ht'.symm
        · exact hwi heq
      let E : ∀ (a b : Fin (k'' + 4)), a ≤ b → S3 := fun a b hab =>
        toS3 ((σ₀.app (op ⦋1⦌)
          ⟨stdSimplex.objEquiv.{0}.symm (pairHom a b hab), hpair_mem a b hab⟩).map'
          0 1 (by decide) (by decide))
      have hE_tri : ∀ (a b c : Fin (k'' + 4)) (hab : a ≤ b) (hbc : b ≤ c)
          (hmem : stdSimplex.objEquiv.{0}.symm (triHom a b c hab hbc) ∈
            (Λ[k'' + 3, i] : (Δ[k'' + 3] : SSet.{0}).Subcomplex).obj (op ⦋2⦌)),
          E a c (le_trans hab hbc) = E b c hbc * E a b hab := by
        intro a b c hab hbc hmem
        let T := σ₀.app (op ⦋2⦌) ⟨stdSimplex.objEquiv.{0}.symm (triHom a b c hab hbc), hmem⟩
        have hpull : ∀ (u v : Fin 3) (huv : u ≤ v)
            (au bv : Fin (k'' + 4)) (habv : au ≤ bv)
            (heq : pairHom u v huv ≫ triHom a b c hab hbc = pairHom au bv habv),
            toS3 ((BS3.map (op (pairHom u v huv)) T).map' 0 1 (by decide) (by decide)) =
              E au bv habv := by
          intro u v huv au bv habv heq
          have hnat := sset_nat σ₀ (op (pairHom u v huv))
            ⟨stdSimplex.objEquiv.{0}.symm (triHom a b c hab hbc), hmem⟩
          have hsub : (Λ[k'' + 3, i] : (Δ[k'' + 3] : SSet.{0}).Subcomplex).toSSet.map
              (op (pairHom u v huv))
              ⟨stdSimplex.objEquiv.{0}.symm (triHom a b c hab hbc), hmem⟩ =
              ⟨stdSimplex.objEquiv.{0}.symm (pairHom au bv habv), hpair_mem au bv habv⟩ := by
            apply Subtype.ext
            change (Δ[k'' + 3] : SSet.{0}).map (op (pairHom u v huv))
                (stdSimplex.objEquiv.{0}.symm (triHom a b c hab hbc)) = _
            refine (stdSimplex.map_apply _ _).trans ?_
            rw [Equiv.apply_symm_apply]
            exact congrArg stdSimplex.objEquiv.{0}.symm heq
          rw [hsub] at hnat
          exact congrArg (fun F => toS3 (F.map' 0 1 (by decide) (by decide))) hnat.symm
        have hmul := bs3_tri_mul T 0 1 2 (by decide) (by decide)
        rw [hpull 0 2 (by decide) a c (le_trans hab hbc)
              (simplex_hom_ext fun t => by fin_cases t <;> rfl),
            hpull 1 2 (by decide) b c hbc
              (simplex_hom_ext fun t => by fin_cases t <;> rfl),
            hpull 0 1 (by decide) a b hab
              (simplex_hom_ext fun t => by fin_cases t <;> rfl)] at hmul
        exact hmul
      have htri_mem : ∀ (a b c : Fin (k'' + 4)) (hab : a ≤ b) (hbc : b ≤ c)
          (w : Fin (k'' + 4)), w ≠ i → w ≠ a → w ≠ b → w ≠ c →
          stdSimplex.objEquiv.{0}.symm (triHom a b c hab hbc) ∈
            (Λ[k'' + 3, i] : (Δ[k'' + 3] : SSet.{0}).Subcomplex).obj (op ⦋2⦌) := by
        intro a b c hab hbc w hwi hwa hwb hwc
        rw [SSet.mem_horn_iff]
        intro huniv
        have hw_in : w ∈ Set.range (stdSimplex.asOrderHom
            (stdSimplex.objEquiv.{0}.symm (triHom a b c hab hbc))) ∪ {i} := by
          rw [huniv]; exact Set.mem_univ w
        rcases hw_in with ⟨t, ht⟩ | heq
        · have ht' := (stdSimplex_asOrderHom_symm (triHom a b c hab hbc) t).symm.trans ht
          fin_cases t
          · exact hwa ht'.symm
          · exact hwb ht'.symm
          · exact hwc ht'.symm
        · exact hwi heq
      have hE_mul : ∀ (a b c : Fin (k'' + 4)) (hab : a ≤ b) (hbc : b ≤ c),
          E a c (le_trans hab hbc) = E b c hbc * E a b hab := by
        intro a b c hab hbc
        by_cases hex : ∃ w : Fin (k'' + 4), w ≠ i ∧ w ≠ a ∧ w ≠ b ∧ w ≠ c
        · rcases hex with ⟨w, hwi, hwa, hwb, hwc⟩
          exact hE_tri a b c hab hbc (htri_mem a b c hab hbc w hwi hwa hwb hwc)
        · -- No `w ≠ i` outside `{a, b, c}`: so `a < b < c` and `i ∉ {a, b, c}`!
          push Not at hex
          have hia : i ≠ a := by
            intro h; subst h
            have hcard : ({i, b, c} : Finset (Fin (k'' + 4))).card <
                (Finset.univ : Finset (Fin (k'' + 4))).card := by
              calc ({i, b, c} : Finset (Fin (k'' + 4))).card
                  ≤ 3 := by
                    refine (Finset.card_insert_le _ _).trans ?_
                    refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1; simp
                _ < k'' + 4 := by omega
                _ = (Finset.univ : Finset (Fin (k'' + 4))).card := by rw [Finset.card_fin]
            obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
            exact hw.2.2 (hex w hw.1 hw.1 hw.2.1)
          have hib : i ≠ b := by
            intro h; subst h
            have hcard : ({i, a, c} : Finset (Fin (k'' + 4))).card <
                (Finset.univ : Finset (Fin (k'' + 4))).card := by
              calc ({i, a, c} : Finset (Fin (k'' + 4))).card
                  ≤ 3 := by
                    refine (Finset.card_insert_le _ _).trans ?_
                    refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1; simp
                _ < k'' + 4 := by omega
                _ = (Finset.univ : Finset (Fin (k'' + 4))).card := by rw [Finset.card_fin]
            obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
            exact hw.2.2 (hex w hw.1 hw.2.1 hw.1)
          have hic : i ≠ c := by
            intro h; subst h
            have hcard : ({i, a, b} : Finset (Fin (k'' + 4))).card <
                (Finset.univ : Finset (Fin (k'' + 4))).card := by
              calc ({i, a, b} : Finset (Fin (k'' + 4))).card
                  ≤ 3 := by
                    refine (Finset.card_insert_le _ _).trans ?_
                    refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1; simp
                _ < k'' + 4 := by omega
                _ = (Finset.univ : Finset (Fin (k'' + 4))).card := by rw [Finset.card_fin]
            obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
            exact hw.1 (hex w hw.1 hw.2.1 hw.2.2)
          have hab_ne : a ≠ b := by
            intro h; subst h
            have hcard : ({i, a, c} : Finset (Fin (k'' + 4))).card <
                (Finset.univ : Finset (Fin (k'' + 4))).card := by
              calc ({i, a, c} : Finset (Fin (k'' + 4))).card
                  ≤ 3 := by
                    refine (Finset.card_insert_le _ _).trans ?_
                    refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1; simp
                _ < k'' + 4 := by omega
                _ = (Finset.univ : Finset (Fin (k'' + 4))).card := by rw [Finset.card_fin]
            obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
            exact hw.2.2 (hex w hw.1 hw.2.1 hw.2.1)
          have hbc_ne : b ≠ c := by
            intro h; subst h
            have hcard : ({i, a, b} : Finset (Fin (k'' + 4))).card <
                (Finset.univ : Finset (Fin (k'' + 4))).card := by
              calc ({i, a, b} : Finset (Fin (k'' + 4))).card
                  ≤ 3 := by
                    refine (Finset.card_insert_le _ _).trans ?_
                    refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1; simp
                _ < k'' + 4 := by omega
                _ = (Finset.univ : Finset (Fin (k'' + 4))).card := by rw [Finset.card_fin]
            obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
            exact hw.2.2 (hex w hw.1 hw.2.1 hw.2.2)
          have hac_ne : a ≠ c := ne_of_lt (lt_of_lt_of_le (lt_of_le_of_ne hab hab_ne) hbc)
          by_cases h1 : i < a
          · have t1 := hE_tri i a b (le_of_lt h1) hab
              (htri_mem i a b _ _ c hic.symm hic.symm hac_ne.symm hbc_ne.symm)
            have t2 := hE_tri i b c (le_trans (le_of_lt h1) hab) hbc
              (htri_mem i b c _ _ a hia.symm hia.symm hab_ne hac_ne)
            have t3 := hE_tri i a c (le_of_lt h1) (le_trans hab hbc)
              (htri_mem i a c _ _ b hib.symm hib.symm hab_ne.symm hbc_ne)
            rw [t1, ← mul_assoc] at t2
            exact mul_right_cancel (t3.symm.trans t2)
          · have hai : a < i := lt_of_le_of_ne (not_lt.mp h1) hia.symm
            by_cases h2 : i < b
            · have t1 := hE_tri a i b (le_of_lt hai) (le_of_lt h2)
                (htri_mem a i b _ _ c hic.symm hac_ne.symm hic.symm hbc_ne.symm)
              have t2 := hE_tri a i c (le_of_lt hai) (le_trans (le_of_lt h2) hbc)
                (htri_mem a i c _ _ b hib.symm hab_ne.symm hib.symm hbc_ne)
              have t3 := hE_tri i b c (le_of_lt h2) hbc
                (htri_mem i b c _ _ a hia.symm hia.symm hab_ne hac_ne)
              rw [t2, t3, mul_assoc, ← t1]
            · have hbi : b < i := lt_of_le_of_ne (not_lt.mp h2) hib.symm
              by_cases h3 : i < c
              · have t1 := hE_tri a b i hab (le_of_lt hbi)
                  (htri_mem a b i _ _ c hic.symm hac_ne.symm hbc_ne.symm hic.symm)
                have t2 := hE_tri a i c (le_trans hab (le_of_lt hbi)) (le_of_lt h3)
                  (htri_mem a i c _ _ b hib.symm hab_ne.symm hib.symm hbc_ne)
                have t3 := hE_tri b i c (le_of_lt hbi) (le_of_lt h3)
                  (htri_mem b i c _ _ a hia.symm hab_ne hia.symm hac_ne)
                rw [t2, t1, ← mul_assoc, ← t3]
              · have hci : c < i := lt_of_le_of_ne (not_lt.mp h3) hic.symm
                have t1 := hE_tri a b i hab (le_trans hbc (le_of_lt hci))
                  (htri_mem a b i _ _ c hic.symm hac_ne.symm hbc_ne.symm hic.symm)
                have t2 := hE_tri b c i hbc (le_of_lt hci)
                  (htri_mem b c i _ _ a hia.symm hab_ne hac_ne hia.symm)
                have t3 := hE_tri a c i (le_trans hab hbc) (le_of_lt hci)
                  (htri_mem a c i _ _ b hib.symm hab_ne.symm hbc_ne hib.symm)
                rw [t2, mul_assoc] at t1
                exact mul_left_cancel (t3.symm.trans t1)
      have hE_refl : ∀ (a : Fin (k'' + 4)), E a a (le_refl a) = 1 := by
        intro a
        have hmem := hpair_mem a a (le_refl a)
        have hfac : pairHom a a (le_refl a) = const0 ⦋1⦌ ≫
            SimplexCategory.Hom.mk ⟨fun _ => a, fun _ _ _ => le_refl _⟩ :=
          simplex_hom_ext fun t => by fin_cases t <;> rfl
        have hv_mem : stdSimplex.objEquiv.{0}.symm
            (SimplexCategory.Hom.mk ⟨fun _ => a, fun _ _ _ => le_refl _⟩ : ⦋0⦌ ⟶ ⦋k'' + 3⦌) ∈
            (Λ[k'' + 3, i] : (Δ[k'' + 3] : SSet.{0}).Subcomplex).obj (op ⦋0⦌) := by
          have hmap : (Δ[k'' + 3] : SSet.{0}).map (op (SimplexCategory.δ 0 : ⦋0⦌ ⟶ ⦋1⦌))
              (stdSimplex.objEquiv.{0}.symm (pairHom a a (le_refl a))) =
              stdSimplex.objEquiv.{0}.symm
                (SimplexCategory.Hom.mk ⟨fun _ => a, fun _ _ _ => le_refl _⟩) := by
            refine (stdSimplex.map_apply _ _).trans ?_
            rw [Equiv.apply_symm_apply]
            exact congrArg stdSimplex.objEquiv.{0}.symm (simplex_hom_ext fun _ => rfl)
          rw [← hmap]; exact (Λ[k'' + 3, i]).map _ hmem
        have hnat := sset_nat σ₀ (op (const0 ⦋1⦌)) ⟨_, hv_mem⟩
        have hsub : (Λ[k'' + 3, i] : (Δ[k'' + 3] : SSet.{0}).Subcomplex).toSSet.map
            (op (const0 ⦋1⦌)) ⟨_, hv_mem⟩ =
            ⟨stdSimplex.objEquiv.{0}.symm (pairHom a a (le_refl a)), hmem⟩ := by
          apply Subtype.ext
          change (Δ[k'' + 3] : SSet.{0}).map (op (const0 ⦋1⦌)) _ = _
          refine (stdSimplex.map_apply _ _).trans ?_
          rw [Equiv.apply_symm_apply]
          exact congrArg stdSimplex.objEquiv.{0}.symm hfac.symm
        rw [hsub] at hnat
        change toS3 ((σ₀.app (op ⦋1⦌) ⟨_, hmem⟩).map' 0 1 (by decide) (by decide)) = 1
        rw [hnat]
        have h0 : σ₀.app (op ⦋0⦌) ⟨_, hv_mem⟩ = mkBS3 Fin.elim0 := Subsingleton.elim _ _
        rw [h0]
        rfl
      let g : Fin (k'' + 3) → S3 := fun r => E r.castSucc r.succ (Fin.le_of_lt r.castSucc_lt_succ)
      have hE_eq_prod : ∀ (d : ℕ) (a b : Fin (k'' + 4)) (hab : a ≤ b) (hd : b.1 - a.1 = d),
          E a b hab = prodS3 g a.1 d (by have := b.2; omega) := by
        intro d
        induction d with
        | zero =>
          intro a b hab hd
          have heq : a = b := Fin.ext (by have : a.1 ≤ b.1 := hab; omega)
          subst heq
          exact hE_refl a
        | succ d ih =>
          intro a b hab hd
          let c : Fin (k'' + 4) := ⟨a.1 + d, by have := b.2; omega⟩
          have hac : a ≤ c := Fin.mk_le_mk.mpr (by omega)
          have hcb : c ≤ b := Fin.mk_le_mk.mpr (by have : a.1 ≤ b.1 := hab; omega)
          rw [hE_mul a c b hac hcb, ih a c hac (by change a.1 + d - a.1 = d; omega)]
          change E c b hcb * prodS3 g a.1 d _ = g ⟨a.1 + d, _⟩ * prodS3 g a.1 d _
          congr 1
          have hE_congr : ∀ {a₁ a₂ b₁ b₂ : Fin (k'' + 4)} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂),
              a₁ = a₂ → b₁ = b₂ → E a₁ b₁ h₁ = E a₂ b₂ h₂ := by
            rintro _ _ _ _ _ _ rfl rfl; rfl
          exact hE_congr _ _ (Fin.ext rfl)
            (Fin.ext (by change b.1 = (a.1 + d) + 1; have : a.1 ≤ b.1 := hab; omega))
      let σ : BS3 _⦋k'' + 3⦌ := mkBS3 g
      refine ⟨SSet.yonedaEquiv.symm σ, sset_hom_ext fun m x => ?_⟩
      change σ₀.app m x = (SSet.yonedaEquiv.symm σ).app m x.1
      rw [sset_yoneda_symm_app σ x.1]
      apply ComposableArrows.ext (fun _ => Subsingleton.elim _ _)
      intro t ht
      let pt : ⦋1⦌ ⟶ m.unop := pairHom ⟨t, Nat.lt_succ_of_lt ht⟩ ⟨t + 1, Nat.succ_lt_succ ht⟩
        (Fin.mk_le_mk.mpr (Nat.le_succ t))
      let a := (stdSimplex.objEquiv.{0} x.1).toOrderHom ⟨t, Nat.lt_succ_of_lt ht⟩
      let b := (stdSimplex.objEquiv.{0} x.1).toOrderHom ⟨t + 1, Nat.succ_lt_succ ht⟩
      have hab : a ≤ b := (stdSimplex.objEquiv.{0} x.1).toOrderHom.monotone
        (Fin.mk_le_mk.mpr (Nat.le_succ t))
      have hcomp : pt ≫ stdSimplex.objEquiv.{0} x.1 = pairHom a b hab :=
        simplex_hom_ext fun s => by fin_cases s <;> rfl
      have hnat := sset_nat σ₀ (op pt) x
      have hsub : (Λ[k'' + 3, i] : (Δ[k'' + 3] : SSet.{0}).Subcomplex).toSSet.map (op pt) x =
          ⟨stdSimplex.objEquiv.{0}.symm (pairHom a b hab), hpair_mem a b hab⟩ := by
        apply Subtype.ext
        change (Δ[k'' + 3] : SSet.{0}).map (op pt) x.1 = _
        exact (stdSimplex.map_apply _ _).trans (congrArg stdSimplex.objEquiv.{0}.symm hcomp)
      rw [hsub] at hnat
      have hL : toS3 ((σ₀.app m x).map' t (t + 1) (by omega) ht) = E a b hab :=
        congrArg (fun F => toS3 (F.map' 0 1 (by decide) (by decide))) hnat.symm
      change toS3 ((σ₀.app m x).map' t (t + 1) (by omega) ht) = prodS3 g a.1 (b.1 - a.1) _
      rw [hL, hE_eq_prod (b.1 - a.1) a b hab rfl]

/-! ### Non-Abelian `Pi1 BS3` and `C2 = (cosk 2).obj BS3` -/

def bs3LoopOf (g : S3) : Loop1 BS3 default :=
  ⟨mkBS3 (fun _ => g), Subsingleton.elim _ _, Subsingleton.elim _ _⟩

def bs3EdgeVal (e : Loop1 BS3 default) : S3 :=
  toS3 (e.1.map' 0 1 (by decide) (by decide))

lemma bs3_compRel_val {e₁ e₂ e₃ : Loop1 BS3 default} (h : CompRel e₁ e₂ e₃) :
    bs3EdgeVal e₃ = bs3EdgeVal e₂ * bs3EdgeVal e₁ := by
  rcases h with ⟨σ, h2, h0, h1⟩
  have hmul := bs3_tri_mul σ 0 1 2 (by decide) (by decide)
  have hd2 : pairHom (0 : Fin 3) 1 (by decide) = SimplexCategory.δ 2 :=
    simplex_hom_ext fun t => by fin_cases t <;> rfl
  have hd0 : pairHom (1 : Fin 3) 2 (by decide) = SimplexCategory.δ 0 :=
    simplex_hom_ext fun t => by fin_cases t <;> rfl
  have hd1 : pairHom (0 : Fin 3) 2 (by decide) = SimplexCategory.δ 1 :=
    simplex_hom_ext fun t => by fin_cases t <;> rfl
  rw [hd1, hd0, hd2] at hmul
  change toS3 ((BS3.δ 1 σ).map' 0 1 (by decide) (by decide)) =
    toS3 ((BS3.δ 0 σ).map' 0 1 (by decide) (by decide)) *
    toS3 ((BS3.δ 2 σ).map' 0 1 (by decide) (by decide)) at hmul
  rw [h1, h0, h2] at hmul
  exact hmul

lemma bs3_pathRel_val {e₁ e₂ : Loop1 BS3 default} (h : PathRel e₁ e₂) :
    bs3EdgeVal e₁ = bs3EdgeVal e₂ := by
  rcases h with ⟨σ, h2, h1, h0⟩
  have hc := bs3_compRel_val (e₁ := e₁) (e₂ := constPath BS3 default) (e₃ := e₂)
    ⟨σ, h2, h0, h1⟩
  have h1c : bs3EdgeVal (constPath BS3 default) = 1 := rfl
  rw [hc, h1c, one_mul]

def bs3Pi1ToS3 : Pi1 BS3 default → S3 :=
  Quot.lift bs3EdgeVal (fun _ _ h => bs3_pathRel_val h)

lemma bs3Pi1ToS3_mul (u v : Pi1 BS3 default) :
    haveI := kanComplex_BS3
    bs3Pi1ToS3 (Pi1.mul u v) = bs3Pi1ToS3 v * bs3Pi1ToS3 u := by
  have : KanComplex BS3 := kanComplex_BS3
  refine Quot.inductionOn u fun e₁ => Quot.inductionOn v fun e₂ => ?_
  obtain ⟨e₃, hc⟩ := compRel_exists e₁ e₂
  change bs3Pi1ToS3 (Pi1.mul (Pi1.mk e₁) (Pi1.mk e₂)) = bs3EdgeVal e₂ * bs3EdgeVal e₁
  rw [Pi1.mul_eq_of_compRel hc]
  exact bs3_compRel_val hc

lemma bs3_pi1_not_abelian :
    haveI := kanComplex_BS3
    ¬ ∀ u v : Pi1 BS3 default, Pi1.mul u v = Pi1.mul v u := by
  have : KanComplex BS3 := kanComplex_BS3
  intro hab
  let s1 : S3 := Equiv.swap 0 1
  let s2 : S3 := Equiv.swap 1 2
  have h := congrArg bs3Pi1ToS3 (hab (Pi1.mk (bs3LoopOf s1)) (Pi1.mk (bs3LoopOf s2)))
  rw [bs3Pi1ToS3_mul, bs3Pi1ToS3_mul] at h
  have hv1 : bs3Pi1ToS3 (Pi1.mk (bs3LoopOf s1)) = s1 := mkBS3_map' (fun _ => s1) 0 (by decide)
  have hv2 : bs3Pi1ToS3 (Pi1.mk (bs3LoopOf s2)) = s2 := mkBS3_map' (fun _ => s2) 0 (by decide)
  rw [hv1, hv2] at h
  have hne : s2 * s1 ≠ s1 * s2 := by decide
  exact hne h

noncomputable abbrev C2BS3 : SSet.{0} := (SimplicialObject.cosk 2).obj BS3

noncomputable def isoBS3C2 : BS3 ≅ C2BS3 :=
  SimplicialObject.isoCoskOfIsCoskeletal BS3 2

lemma kanComplex_C2BS3 : KanComplex C2BS3 := by
  have : KanComplex BS3 := kanComplex_BS3
  exact kanComplex_of_iso isoBS3C2

noncomputable instance instUniqueC2BS3Zero : Unique (C2BS3 _⦋0⦌) where
  default := isoBS3C2.hom.app (op ⦋0⦌) default
  uniq x := by
    have h1 : isoBS3C2.inv.app (op ⦋0⦌) x = default := Unique.eq_default _
    have h2 : isoBS3C2.hom.app (op ⦋0⦌) (isoBS3C2.inv.app (op ⦋0⦌) x) = x :=
      congrArg (fun g => (ConcreteCategory.hom (g.app (op ⦋0⦌))).toFun x) isoBS3C2.inv_hom_id
    rw [h1] at h2
    exact h2.symm

lemma c2bs3_pi1_not_abelian :
    haveI := kanComplex_C2BS3
    ¬ ∀ u v : Pi1 C2BS3 default, Pi1.mul u v = Pi1.mul v u := by
  have : KanComplex BS3 := kanComplex_BS3
  have : KanComplex C2BS3 := kanComplex_C2BS3
  intro hab
  apply bs3_pi1_not_abelian
  intro u v
  have hinv : ∀ w : Pi1 BS3 default,
      Pi1.cast (by
        change (isoBS3C2.hom ≫ isoBS3C2.inv).app (op ⦋0⦌) default = default
        rw [isoBS3C2.hom_inv_id]; rfl)
        (Pi1.map isoBS3C2.inv default (Pi1.map isoBS3C2.hom default w)) = w := by
    intro w
    refine Quot.inductionOn w fun l => ?_
    exact Pi1.cast_mk_eq _ _ l
      (congrArg (fun g => (ConcreteCategory.hom (g.app (op ⦋1⦌))).toFun l.1) isoBS3C2.hom_inv_id)
  have hinj : Function.Injective (Pi1.map isoBS3C2.hom (default : BS3 _⦋0⦌)) := by
    intro w₁ w₂ hw
    calc w₁ = Pi1.cast _ (Pi1.map isoBS3C2.inv default (Pi1.map isoBS3C2.hom default w₁)) :=
            (hinv w₁).symm
      _ = Pi1.cast _ (Pi1.map isoBS3C2.inv default (Pi1.map isoBS3C2.hom default w₂)) := by rw [hw]
      _ = w₂ := hinv w₂
  apply hinj
  rw [Pi1.map_mul isoBS3C2.hom default u v, Pi1.map_mul isoBS3C2.hom default v u]
  exact hab _ _

/-! ### Contractible 1-Coskeleton `C1BS3 = (cosk 1).obj BS3` -/

noncomputable abbrev C1BS3 : SSet.{0} := (SimplicialObject.cosk 1).obj BS3

lemma simplex_hom_1_cases (θ : ⦋1⦌ ⟶ ⦋1⦌) :
    θ = 𝟙 ⦋1⦌ ∨ θ = SimplexCategory.σ 0 ≫ SimplexCategory.δ 1 ∨
      θ = SimplexCategory.σ 0 ≫ SimplexCategory.δ 0 := by
  have h0 : (θ.toOrderHom 0).1 < 2 := (θ.toOrderHom 0).2
  have h1 : (θ.toOrderHom 1).1 < 2 := (θ.toOrderHom 1).2
  have hm : (θ.toOrderHom 0).1 ≤ (θ.toOrderHom 1).1 := θ.toOrderHom.monotone (by decide)
  by_cases ha : θ.toOrderHom 0 = 0
  · by_cases hb : θ.toOrderHom 1 = 0
    · right; left
      apply simplex_hom_ext; intro t; fin_cases t
      · exact ha
      · exact hb
    · left
      apply simplex_hom_ext; intro t; fin_cases t
      · exact ha
      · apply Fin.ext
        change (θ.toOrderHom 1).1 = 1
        have : (θ.toOrderHom 1).1 ≠ 0 := fun h => hb (Fin.ext h)
        omega
  · right; right
    have ha1 : θ.toOrderHom 0 = 1 := Fin.ext (by
      change (θ.toOrderHom 0).1 = 1
      have : (θ.toOrderHom 0).1 ≠ 0 := fun h => ha (Fin.ext h)
      omega)
    have hb1 : θ.toOrderHom 1 = 1 := Fin.ext (by
      change (θ.toOrderHom 1).1 = 1
      have : (θ.toOrderHom 0).1 = 1 := congrArg Fin.val ha1
      omega)
    apply simplex_hom_ext; intro t; fin_cases t
    · exact ha1
    · exact hb1

lemma trunc1_nat_σ0 {A : SSet.{0}}
    (F : (SimplicialObject.truncation 1).obj A ⟶ (SimplicialObject.truncation 1).obj BS3)
    (v : A _⦋0⦌) :
    F.app (op ⟨⦋1⦌, le_refl 1⟩) (A.σ 0 v) = BS3.σ 0 default := by
  let s0 : (⟨⦋1⦌, le_refl 1⟩ : SimplexCategory.Truncated 1) ⟶ ⟨⦋0⦌, Nat.zero_le 1⟩ :=
    ObjectProperty.homMk (SimplexCategory.σ (0 : Fin 1))
  have h := congrArg (fun g => (ConcreteCategory.hom g).toFun v) (F.naturality (op s0))
  refine h.trans ?_
  exact congrArg (BS3.σ 0) (Unique.eq_default (α := BS3 _⦋0⦌) _)

/-- Build a 1-truncated simplicial morphism `trunc 1 A ⟶ trunc 1 BS3` from any map
`f1 : A _⦋1⦌ → BS3 _⦋1⦌`
sending degenerate 1-simplices to `BS3.σ 0 default`. -/
def mkTrunc1Hom {A : SSet.{0}} (f1 : A _⦋1⦌ → BS3 _⦋1⦌)
    (hdeg : ∀ x : A _⦋0⦌, f1 (A.σ 0 x) = BS3.σ 0 default) :
    (SimplicialObject.truncation 1).obj A ⟶ (SimplicialObject.truncation 1).obj BS3 where
  app m :=
    match m with
    | ⟨⟨⟨0⟩, _⟩⟩ => TypeCat.ofHom fun _ => (default : BS3 _⦋0⦌)
    | ⟨⟨⟨1⟩, _⟩⟩ => TypeCat.ofHom f1
    | ⟨⟨⟨k + 2⟩, hk⟩⟩ => (Nat.not_le_of_gt (by omega : 1 < k + 2) hk).elim
  naturality m₁ m₂ θ := by
    rcases m₁ with ⟨⟨⟨a⟩, ha⟩⟩
    rcases m₂ with ⟨⟨⟨b⟩, hb⟩⟩
    cases b with
    | zero =>
      exact ConcreteCategory.hom_ext (C := Type) _ _ fun _ => @Subsingleton.elim (BS3 _⦋0⦌) _ _ _
    | succ b' =>
      cases b' with
      | zero =>
        cases a with
        | zero =>
          apply ConcreteCategory.hom_ext (C := Type) _ _
          intro x
          have hθ : θ.unop.hom = SimplexCategory.σ 0 :=
            (eq_const0 θ.unop.hom).trans (eq_const0 (SimplexCategory.σ 0)).symm
          change f1 (A.map (op θ.unop.hom) x) = BS3.map (op θ.unop.hom) default
          rw [hθ]
          exact hdeg x
        | succ a' =>
          cases a' with
          | zero =>
            apply ConcreteCategory.hom_ext (C := Type) _ _
            intro x
            change f1 (A.map (op θ.unop.hom) x) = BS3.map (op θ.unop.hom) (f1 x)
            rcases simplex_hom_1_cases θ.unop.hom with h | h | h
            · rw [h]
              exact (congrArg f1 (sset_map_op_id x)).trans (sset_map_op_id (f1 x)).symm
            · rw [h]
              refine (congrArg f1 (sset_map_op_comp _ _ x)).trans ?_
              refine Eq.trans ?_ (sset_map_op_comp _ _ (f1 x)).symm
              change f1 (A.σ 0 (A.δ 1 x)) = BS3.σ 0 (BS3.δ 1 (f1 x))
              rw [hdeg, Unique.eq_default (BS3.δ 1 (f1 x))]
            · rw [h]
              refine (congrArg f1 (sset_map_op_comp _ _ x)).trans ?_
              refine Eq.trans ?_ (sset_map_op_comp _ _ (f1 x)).symm
              change f1 (A.σ 0 (A.δ 0 x)) = BS3.σ 0 (BS3.δ 0 (f1 x))
              rw [hdeg, Unique.eq_default (BS3.δ 0 (f1 x))]
          | succ k => exact (Nat.not_le_of_gt (by omega : 1 < k + 2) ha).elim
      | succ k => exact (Nat.not_le_of_gt (by omega : 1 < k + 2) hb).elim

noncomputable def cosk1Equiv (A : SSet.{0}) :
    ((SimplicialObject.truncation 1).obj A ⟶ (SimplicialObject.truncation 1).obj BS3) ≃
      (A ⟶ C1BS3) :=
  (SimplicialObject.coskAdj (C := Type) 1).homEquiv A ((SimplicialObject.truncation 1).obj BS3)

noncomputable instance instUniqueC1BS3Zero : Unique (C1BS3 _⦋0⦌) where
  default :=
    SSet.yonedaEquiv (cosk1Equiv Δ[0] (mkTrunc1Hom (fun _ => BS3.σ 0 default) fun _ => rfl))
  uniq x := by
    apply SSet.yonedaEquiv.symm.injective
    apply (cosk1Equiv Δ[0]).symm.injective
    apply NatTrans.ext
    funext m
    rcases m with ⟨⟨⟨k⟩, hk⟩⟩
    cases k with
    | zero =>
      exact ConcreteCategory.hom_ext (C := Type) _ _ fun _ => @Subsingleton.elim (BS3 _⦋0⦌) _ _ _
    | succ k' =>
      cases k' with
      | zero =>
        apply ConcreteCategory.hom_ext (C := Type) _ _
        intro α
        have hα : α = (Δ[0] : SSet.{0}).σ 0 (stdSimplex.objEquiv.{0}.symm (𝟙 ⦋0⦌)) := by
          apply stdSimplex.objEquiv.{0}.injective
          exact (eq_const0 _).trans (eq_const0 _).symm
        let F := (cosk1Equiv Δ[0]).symm (SSet.yonedaEquiv.symm x)
        let G := (cosk1Equiv Δ[0]).symm
          (SSet.yonedaEquiv.symm (SSet.yonedaEquiv
            (cosk1Equiv Δ[0] (mkTrunc1Hom (fun _ => BS3.σ 0 default) fun _ => rfl))))
        change F.app (op ⟨⦋1⦌, le_refl 1⟩) α = G.app (op ⟨⦋1⦌, le_refl 1⟩) α
        rw [hα, trunc1_nat_σ0 F, trunc1_nat_σ0 G]
      | succ r => exact (Nat.not_le_of_gt (by omega : 1 < r + 2) hk).elim

lemma kanComplex_C1BS3 : KanComplex C1BS3 := by
  classical
  apply kanComplex_of_hornFilling
  intro k i σ₀
  let F := (cosk1Equiv (Λ[k + 1, i] : (Δ[k + 1] : SSet.{0}).Subcomplex).toSSet).symm σ₀
  let f1 : (Δ[k + 1] : SSet.{0}) _⦋1⦌ → BS3 _⦋1⦌ := fun α =>
    if h : α ∈ (Λ[k + 1, i] : (Δ[k + 1] : SSet.{0}).Subcomplex).obj (op ⦋1⦌) then
      F.app (op ⟨⦋1⦌, le_refl 1⟩) ⟨α, h⟩
    else BS3.σ 0 default
  have hdeg : ∀ v : (Δ[k + 1] : SSet.{0}) _⦋0⦌,
      f1 ((Δ[k + 1] : SSet.{0}).σ 0 v) = BS3.σ 0 default := by
    intro v
    dsimp only [f1]
    by_cases h : (Δ[k + 1] : SSet.{0}).σ 0 v ∈
        (Λ[k + 1, i] : (Δ[k + 1] : SSet.{0}).Subcomplex).obj (op ⦋1⦌)
    · refine (dif_pos h).trans ?_
      have hv : v ∈ (Λ[k + 1, i] : (Δ[k + 1] : SSet.{0}).Subcomplex).obj (op ⦋0⦌) := by
        have h1 : (Δ[k + 1] : SSet.{0}).δ 0 ((Δ[k + 1] : SSet.{0}).σ 0 v) = v := sset_δ0_σ0_0 v
        rw [← h1]
        exact (Λ[k + 1, i]).map (op (SimplexCategory.δ 0)) h
      exact trunc1_nat_σ0 F ⟨v, hv⟩
    · exact dif_neg h
  let G := mkTrunc1Hom f1 hdeg
  let σ : (Δ[k + 1] : SSet.{0}) ⟶ C1BS3 := cosk1Equiv Δ[k + 1] G
  refine ⟨σ, ?_⟩
  apply (cosk1Equiv (Λ[k + 1, i] : (Δ[k + 1] : SSet.{0}).Subcomplex).toSSet).symm.injective
  have hnat_adj : (cosk1Equiv _).symm (Λ[k + 1, i].ι ≫ σ) =
      (SimplicialObject.truncation 1).map Λ[k + 1, i].ι ≫ G := by
    dsimp only [σ, cosk1Equiv]
    rw [Adjunction.homEquiv_naturality_left_symm, Equiv.symm_apply_apply]
  rw [hnat_adj]
  apply NatTrans.ext
  funext m
  rcases m with ⟨⟨⟨r⟩, hr⟩⟩
  cases r with
  | zero =>
    exact ConcreteCategory.hom_ext (C := Type) _ _ fun _ => @Subsingleton.elim (BS3 _⦋0⦌) _ _ _
  | succ r' =>
    cases r' with
    | zero =>
      apply ConcreteCategory.hom_ext (C := Type) _ _
      rintro ⟨x₁, hx₂⟩
      change F.app (op ⟨⦋1⦌, le_refl 1⟩) ⟨x₁, hx₂⟩ = f1 x₁
      dsimp only [f1]
      symm
      exact dif_pos (show x₁ ∈ (Λ[k + 1, i] : (Δ[k + 1] : SSet.{0}).Subcomplex).obj (op ⦋1⦌)
        from hx₂)
    | succ s => exact (Nat.not_le_of_gt (by omega : 1 < s + 2) hr).elim

lemma subsingleton_pi1_C1BS3 : Subsingleton (Pi1 C1BS3 default) := by
  classical
  have : KanComplex C1BS3 := kanComplex_C1BS3
  refine ⟨fun u v => ?_⟩
  have hzero : ∀ w : Pi1 C1BS3 default, w = Pi1.mk (constPath C1BS3 default) := by
    intro w
    refine Quot.inductionOn w fun (e : Loop1 C1BS3 default) => ?_
    let F := (cosk1Equiv Δ[1]).symm (SSet.yonedaEquiv.symm e.1)
    let e_val : BS3 _⦋1⦌ := F.app (op ⟨⦋1⦌, le_refl 1⟩) (stdSimplex.objEquiv.{0}.symm (𝟙 ⦋1⦌))
    let f1 : (Δ[2] : SSet.{0}) _⦋1⦌ → BS3 _⦋1⦌ := fun α =>
      if α = stdSimplex.objEquiv.{0}.symm (SimplexCategory.δ 2) then e_val else BS3.σ 0 default
    have hdeg : ∀ v : (Δ[2] : SSet.{0}) _⦋0⦌,
        f1 ((Δ[2] : SSet.{0}).σ 0 v) = BS3.σ 0 default := by
      intro v
      dsimp only [f1]
      rw [if_neg]
      intro h
      have h' :
          SimplexCategory.σ 0 ≫ stdSimplex.objEquiv.{0} v = SimplexCategory.δ (2 : Fin 3) := by
        have h1 := congrArg stdSimplex.objEquiv.{0} h
        rw [Equiv.apply_symm_apply] at h1
        exact ((congrArg stdSimplex.objEquiv.{0}
          (stdSimplex.map_apply (op (SimplexCategory.σ (0 : Fin 1))) v)).trans
          (Equiv.apply_symm_apply _ _)).symm.trans h1
      have h0 := congrArg (fun g => g.toOrderHom 0) h'
      have h1 := congrArg (fun g => g.toOrderHom 1) h'
      have heq : (SimplexCategory.δ (2 : Fin 3)).toOrderHom 0 =
          (SimplexCategory.δ (2 : Fin 3)).toOrderHom 1 := by
        rw [← h0, ← h1]
        rfl
      exact absurd (δ_inj (2 : Fin 3) heq) (by decide)
    let G := mkTrunc1Hom f1 hdeg
    let σHom : (Δ[2] : SSet.{0}) ⟶ C1BS3 := cosk1Equiv Δ[2] G
    let σ : C1BS3 _⦋2⦌ := SSet.yonedaEquiv σHom
    have hface : ∀ (j : Fin 3),
        (cosk1Equiv Δ[1]).symm (SSet.yonedaEquiv.symm (C1BS3.δ j σ)) =
          (SimplicialObject.truncation 1).map (stdSimplex.δ j) ≫ G := by
      intro j
      have hδ : SSet.yonedaEquiv.symm (C1BS3.δ j σ) = stdSimplex.δ j ≫ σHom := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv.apply_symm_apply]
        change C1BS3.δ j σ = σHom.app (op ⦋1⦌) (stdSimplex.objEquiv.{0}.symm (SimplexCategory.δ j))
        rw [sset_yoneda_app σHom, Equiv.apply_symm_apply]
        rfl
      rw [hδ]
      dsimp only [σHom, cosk1Equiv]
      rw [Adjunction.homEquiv_naturality_left_symm, Equiv.symm_apply_apply]
    have hσ2 : C1BS3.δ 2 σ = e.1 := by
      apply SSet.yonedaEquiv.symm.injective
      apply (cosk1Equiv Δ[1]).symm.injective
      rw [hface 2]
      apply NatTrans.ext; funext m
      rcases m with ⟨⟨⟨r⟩, hr⟩⟩
      cases r with
      | zero =>
        exact ConcreteCategory.hom_ext (C := Type) _ _ fun _ => @Subsingleton.elim (BS3 _⦋0⦌) _ _ _
      | succ r' =>
        cases r' with
        | zero =>
          apply ConcreteCategory.hom_ext (C := Type) _ _
          intro α
          change f1 ((stdSimplex.δ 2).app (op ⦋1⦌) α) = F.app (op ⟨⦋1⦌, le_refl 1⟩) α
          rcases simplex_hom_1_cases (stdSimplex.objEquiv.{0} α) with h | h | h
          · have hα : α = stdSimplex.objEquiv.{0}.symm (𝟙 ⦋1⦌) :=
              stdSimplex.objEquiv.{0}.injective (h.trans (Equiv.apply_symm_apply _ _).symm)
            rw [hα]
            have hmap : (stdSimplex.δ 2).app (op ⦋1⦌) (stdSimplex.objEquiv.{0}.symm (𝟙 ⦋1⦌)) =
                stdSimplex.objEquiv.{0}.symm (SimplexCategory.δ 2) := by
              change stdSimplex.objEquiv.{0}.symm (𝟙 ⦋1⦌ ≫ SimplexCategory.δ 2) = _
              rw [Category.id_comp]
            rw [hmap]
            dsimp only [f1]; rw [if_pos rfl]
          · have hα : α = (Δ[1] : SSet.{0}).σ 0
                (stdSimplex.objEquiv.{0}.symm (SimplexCategory.δ 1)) := by
              apply stdSimplex.objEquiv.{0}.injective
              refine h.trans ?_
              refine Eq.trans ?_ (congrArg stdSimplex.objEquiv.{0}
                (stdSimplex.map_apply (op (SimplexCategory.σ (0 : Fin 1))) _)).symm
              rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
              rfl
            rw [hα, sset_nat_σ (stdSimplex.δ 2) 0, hdeg]
            exact (trunc1_nat_σ0 F _).symm
          · have hα : α = (Δ[1] : SSet.{0}).σ 0
                (stdSimplex.objEquiv.{0}.symm (SimplexCategory.δ 0)) := by
              apply stdSimplex.objEquiv.{0}.injective
              refine h.trans ?_
              refine Eq.trans ?_ (congrArg stdSimplex.objEquiv.{0}
                (stdSimplex.map_apply (op (SimplexCategory.σ (0 : Fin 1))) _)).symm
              rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
              rfl
            rw [hα, sset_nat_σ (stdSimplex.δ 2) 0, hdeg]
            exact (trunc1_nat_σ0 F _).symm
        | succ s => exact (Nat.not_le_of_gt (by omega : 1 < s + 2) hr).elim
    have hσ_const : ∀ (j : Fin 3), j ≠ 2 → C1BS3.δ j σ = C1BS3.σ 0 default := by
      intro j hj
      apply SSet.yonedaEquiv.symm.injective
      apply (cosk1Equiv Δ[1]).symm.injective
      rw [hface j]
      let H := (cosk1Equiv Δ[1]).symm (SSet.yonedaEquiv.symm (C1BS3.σ 0 default))
      have hH_const : ∀ α : (Δ[1] : SSet.{0}) _⦋1⦌,
          H.app (op ⟨⦋1⦌, le_refl 1⟩) α = BS3.σ 0 default := by
        intro α
        have hσ0 : SSet.yonedaEquiv.symm (C1BS3.σ 0 default) =
            (stdSimplex.σ 0 : (Δ[1] : SSet.{0}) ⟶ Δ[0]) ≫ SSet.yonedaEquiv.symm default := by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv.apply_symm_apply]
          change C1BS3.σ 0 default = (SSet.yonedaEquiv.symm default).app (op ⦋1⦌) _
          rw [sset_yoneda_symm_app]
          have h1 : SimplexCategory.σ 0 = stdSimplex.objEquiv.{0} ((stdSimplex.σ 0).app (op ⦋1⦌)
              (stdSimplex.objEquiv.{0}.symm (𝟙 ⦋1⦌))) :=
            (eq_const0 _).trans (eq_const0 _).symm
          exact congrArg (fun k => C1BS3.map (op k) default) h1
        have hH_eq : H = (SimplicialObject.truncation 1).map (stdSimplex.σ 0) ≫
            (cosk1Equiv Δ[0]).symm (SSet.yonedaEquiv.symm default) := by
          dsimp only [H, cosk1Equiv]; rw [hσ0, Adjunction.homEquiv_naturality_left_symm]
        rw [hH_eq]
        have hmap : (stdSimplex.σ 0 : (Δ[1] : SSet.{0}) ⟶ Δ[0]).app (op ⦋1⦌) α =
            (Δ[0] : SSet.{0}).σ 0 (stdSimplex.objEquiv.{0}.symm (𝟙 ⦋0⦌)) := by
          apply stdSimplex.objEquiv.{0}.injective; exact (eq_const0 _).trans (eq_const0 _).symm
        change ((cosk1Equiv Δ[0]).symm (SSet.yonedaEquiv.symm default)).app (op ⟨⦋1⦌, le_refl 1⟩)
            ((stdSimplex.σ 0 : (Δ[1] : SSet.{0}) ⟶ Δ[0]).app (op ⦋1⦌) α) = BS3.σ 0 default
        rw [hmap]
        exact trunc1_nat_σ0 _ _
      apply NatTrans.ext; funext m
      rcases m with ⟨⟨⟨r⟩, hr⟩⟩
      cases r with
      | zero =>
        exact ConcreteCategory.hom_ext (C := Type) _ _ fun _ => @Subsingleton.elim (BS3 _⦋0⦌) _ _ _
      | succ r' =>
        cases r' with
        | zero =>
          apply ConcreteCategory.hom_ext (C := Type) _ _
          intro α
          change f1 ((stdSimplex.δ j).app (op ⦋1⦌) α) = H.app (op ⟨⦋1⦌, le_refl 1⟩) α
          rw [hH_const α]
          dsimp only [f1]
          rw [if_neg]
          intro heq
          have h' := congrArg stdSimplex.objEquiv.{0} heq
          rw [Equiv.apply_symm_apply] at h'
          have hrange : ∀ t, (stdSimplex.objEquiv.{0} α ≫ SimplexCategory.δ j).toOrderHom t ≠ j :=
            fun t => Fin.succAbove_ne j _
          have hmem : ∃ t, (SimplexCategory.δ (2 : Fin 3)).toOrderHom t = j :=
            Fin.exists_succAbove_eq hj
          rcases hmem with ⟨t, ht⟩
          have hstep : stdSimplex.objEquiv.{0} ((stdSimplex.δ j).app (op ⦋1⦌) α) =
              stdSimplex.objEquiv.{0} α ≫ SimplexCategory.δ j := Equiv.apply_symm_apply _ _
          rw [hstep] at h'
          exact hrange t ((congrArg (fun g => g.toOrderHom t) h').trans ht)
        | succ s => exact (Nat.not_le_of_gt (by omega : 1 < s + 2) hr).elim
    exact Quot.sound ⟨σ, hσ2, hσ_const 1 (by decide), hσ_const 0 (by decide)⟩
  rw [hzero u, hzero v]

/-! ### Final Disproof -/

lemma contradiction_of_consecutive_stages
    (Y : CosimplicialObject SSet.{0})
    (y₀ : (Functor.const SimplexCategory).obj Δ[0] ⟶ Y)
    (hY : IsReedyFibrant Y) (n : ℕ)
    (h1 : IsHomotopyEquiv (totObj Y n) C1BS3)
    (h2 : IsHomotopyEquiv (totObj Y (n + 1)) C2BS3) : False := by
  have : KanComplex C1BS3 := kanComplex_C1BS3
  have : KanComplex C2BS3 := kanComplex_C2BS3
  have : KanComplex (totObj Y n) := kanComplex_totObj hY n
  have : KanComplex (totObj Y (n + 1)) := kanComplex_totObj hY (n + 1)
  -- Step 1: `Pi1 (totObj Y n) (totPt Y y₀ n)` is a subsingleton (from `totObj Y n ≃ₕ C1BS3`)
  obtain ⟨φ₁, hφ₁_bij, _⟩ := pi1_bijective_of_homotopyEquiv h1 (totPt Y y₀ n)
  have hsub_n : Subsingleton (Pi1 (totObj Y n) (totPt Y y₀ n)) := by
    have : Subsingleton (Pi1 C1BS3 default) := subsingleton_pi1_C1BS3
    exact ⟨fun u v => hφ₁_bij.1 (Subsingleton.elim (φ₁ u) (φ₁ v))⟩
  -- Step 2: `Pi1 (totObj Y (n + 1)) (totPt Y y₀ (n + 1))` is abelian (fibration + Eckmann–Hilton!)
  have hab_succ : ∀ u v : Pi1 (totObj Y (n + 1)) (totPt Y y₀ (n + 1)),
      Pi1.mul u v = Pi1.mul v u :=
    pi1_abelian_of_fibration (totProj Y n) (isKanFibration_totProj hY n) (totPt Y y₀ (n + 1))
      (by rwa [totProj_totPt])
      (pi1_totFib_abelian hY y₀ n)
  -- Step 3: Transfer abelianness to `Pi1 C2BS3 default`, contradicting `c2bs3_pi1_not_abelian`!
  obtain ⟨φ₂, hφ₂_bij, hφ₂_mul⟩ := pi1_bijective_of_homotopyEquiv h2 (totPt Y y₀ (n + 1))
  apply c2bs3_pi1_not_abelian
  intro u v
  obtain ⟨u', rfl⟩ := hφ₂_bij.2 u
  obtain ⟨v', rfl⟩ := hφ₂_bij.2 v
  rw [← hφ₂_mul, ← hφ₂_mul, hab_succ u' v']

theorem main_disproof :
    ¬ (∀ (X : SSet.{0}) (_ : KanComplex X) (_ : X _⦋0⦌),
      ∃ (Y : CosimplicialObject SSet.{0})
        (_ : (Functor.const SimplexCategory).obj Δ[0] ⟶ Y),
        IsReedyFibrant Y ∧
        ((∀ n : ℕ, IsHomotopyEquiv (totObj Y n) ((SimplicialObject.cosk n).obj X)) ∨
         (∀ n : ℕ, IsHomotopyEquiv (totObj Y n) ((SimplicialObject.cosk (n + 1)).obj X)))) := by
  intro hmain
  obtain ⟨Y, y₀, hY, hdisj⟩ := hmain BS3 kanComplex_BS3 default
  rcases hdisj with h0 | h1
  · exact contradiction_of_consecutive_stages Y y₀ hY 1 (h0 1) (h0 2)
  · exact contradiction_of_consecutive_stages Y y₀ hY 0 (h1 0) (h1 1)

end OMA.P_mo_180843

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_180843.main) :=
  OMA.P_mo_180843.main_disproof
