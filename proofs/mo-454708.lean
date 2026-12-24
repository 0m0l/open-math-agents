import OMAStatements.S_mo_454708
import Mathlib

open CategoryTheory Simplicial Opposite

/-! ### Proof development -/

namespace MO454708Proof

open OMA.S_mo_454708

/-! #### Part 1: Simplex-level simplicial & complicial API -/

lemma stdSimplex_monotone {m d : ℕ} (φ : (Δ[m] : SSet.{0}) _⦋d⦌) :
    Monotone (φ : Fin (d + 1) → Fin (m + 1)) :=
  (SSet.stdSimplex.objEquiv φ).toOrderHom.monotone

lemma hom_ext_fun {a b : ℕ} {f g : ⦋a⦌ ⟶ ⦋b⦌}
    (h : ∀ i : Fin (a + 1), f.toOrderHom i = g.toOrderHom i) : f = g :=
  SimplexCategory.Hom.ext_iff.mpr (OrderHom.ext _ _ (funext h))

lemma map_eq_of_fun {X : SSet.{0}} {a b : ℕ} {f g : ⦋a⦌ ⟶ ⦋b⦌} (x : X _⦋b⦌)
    (h : ∀ i : Fin (a + 1), f.toOrderHom i = g.toOrderHom i) :
    X.map f.op x = X.map g.op x := by
  rw [hom_ext_fun h]

lemma map_map {X : SSet.{0}} {a b c : ℕ} (f : ⦋a⦌ ⟶ ⦋b⦌) (g : ⦋b⦌ ⟶ ⦋c⦌) (x : X _⦋c⦌) :
    X.map f.op (X.map g.op x) = X.map (f ≫ g).op x := by
  rw [← comp_apply, ← Functor.map_comp, ← op_comp]

lemma δ_eq_map (X : SSet.{0}) {m : ℕ} (i : Fin (m + 2)) (x : X _⦋m + 1⦌) :
    X.δ i x = X.map (SimplexCategory.δ i).op x := rfl

lemma σ_eq_map (X : SSet.{0}) {m : ℕ} (i : Fin (m + 1)) (x : X _⦋m⦌) :
    X.σ i x = X.map (SimplexCategory.σ i).op x := rfl

lemma yonedaEquiv_symm_app {X : SSet.{0}} {m d : ℕ} (x : X _⦋m⦌) (φ : (Δ[m] : SSet.{0}) _⦋d⦌) :
    (SSet.yonedaEquiv.symm x).app (op ⦋d⦌) φ = X.map (SSet.stdSimplex.objEquiv φ).op x :=
  rfl

lemma map_mem_degenerate_of_not_injective {X : SSet.{0}} {d m : ℕ}
    (φ : ⦋d⦌ ⟶ ⦋m⦌) (hni : ¬ Function.Injective φ.toOrderHom) (x : X _⦋m⦌) :
    X.map φ.op x ∈ X.degenerate d := by
  cases d with
  | zero =>
    exfalso
    apply hni
    intro a b _
    have ha : a.1 = 0 := Nat.lt_one_iff.mp a.2
    have hb : b.1 = 0 := Nat.lt_one_iff.mp b.2
    exact Fin.ext (ha.trans hb.symm)
  | succ d' =>
    obtain ⟨i, θ, rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective φ hni
    refine ⟨d', Nat.lt_succ_self d', SimplexCategory.σ i, X.map θ.op x, ?_⟩
    simp [op_comp]

lemma map_mem_thin_of_not_injective {X : MarkedSSet} {d m : ℕ} (hd : 1 ≤ d)
    (φ : ⦋d⦌ ⟶ ⦋m⦌) (hni : ¬ Function.Injective φ.toOrderHom) (x : X.sset _⦋m⦌) :
    X.sset.map φ.op x ∈ X.thin d hd :=
  X.degenerate_le_thin d hd (map_mem_degenerate_of_not_injective φ hni x)

lemma stdSimplex_degenerate_of_not_injective {m d : ℕ} (φ : (Δ[m] : SSet.{0}) _⦋d⦌)
    (hni : ¬ Function.Injective (φ : Fin (d + 1) → Fin (m + 1))) :
    φ ∈ (Δ[m] : SSet.{0}).degenerate d := by
  have heq : (Δ[m] : SSet.{0}).map (SSet.stdSimplex.objEquiv φ).op
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋m⦌)) = φ := by
    apply SSet.stdSimplex.ext; intro t; rfl
  rw [← heq]
  exact map_mem_degenerate_of_not_injective (SSet.stdSimplex.objEquiv φ) hni _

lemma map_degenerate_mem_degenerate {X Y : SSet.{0}} (f : X ⟶ Y) {d : ℕ}
    {x : X _⦋d⦌} (hx : x ∈ X.degenerate d) :
    f.app (op ⦋d⦌) x ∈ Y.degenerate d := by
  obtain ⟨r, hr, φ, y, rfl⟩ := hx
  refine ⟨r, hr, φ, f.app (op ⦋r⦌) y, ?_⟩
  exact (NatTrans.naturality_apply f φ.op y).symm

lemma thin_of_degenerate_stdSimplex {X : MarkedSSet} {m d : ℕ} (hd : 1 ≤ d)
    (x : X.sset _⦋m⦌) (φ : (Δ[m] : SSet.{0}) _⦋d⦌)
    (hdeg : φ ∈ (Δ[m] : SSet.{0}).degenerate d) :
    X.sset.map (SSet.stdSimplex.objEquiv φ).op x ∈ X.thin d hd := by
  have := map_degenerate_mem_degenerate (SSet.yonedaEquiv.symm x) hdeg
  exact X.degenerate_le_thin d hd this

lemma range_objEquiv_symm_δ {m : ℕ} (k : Fin (m + 2)) :
    Set.range (SSet.stdSimplex.objEquiv.{0}.symm (SimplexCategory.δ k) :
      Fin (m + 1) → Fin (m + 2)) = {k}ᶜ := by
  ext j
  simp only [Set.mem_range, Set.mem_compl_iff, Set.mem_singleton_iff]
  change (∃ y : Fin (m + 1), k.succAbove y = j) ↔ j ≠ k
  exact Set.ext_iff.mp (Fin.range_succAbove k) j

/-- If a simplex `φ : Δ[m + 1] _⦋d⦌` is injective with range `{i}ᶜ`, then `d = m` and
`objEquiv φ = δ i`. -/
lemma eq_δ_of_range_eq_compl_singleton {m d : ℕ} {i : Fin (m + 2)}
    (φ : (Δ[m + 1] : SSet.{0}) _⦋d⦌)
    (hinj : Function.Injective (φ : Fin (d + 1) → Fin (m + 2)))
    (hr : Set.range (φ : Fin (d + 1) → Fin (m + 2)) = {i}ᶜ) :
    ∃ hdm : d = m,
      SSet.stdSimplex.objEquiv φ = eqToHom (congrArg SimplexCategory.mk hdm) ≫
        SimplexCategory.δ i := by
  have hcard : d + 1 = m + 1 := by
    have h1 : (Finset.univ.image (φ : Fin (d + 1) → Fin (m + 2))).card = d + 1 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    have h2 : Finset.univ.image (φ : Fin (d + 1) → Fin (m + 2)) = {i}ᶜ := by
      ext j
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_compl,
        Finset.mem_singleton]
      have := Set.ext_iff.mp hr j
      simpa [Set.mem_range] using this
    rw [h2, Finset.card_compl, Finset.card_singleton, Fintype.card_fin] at h1
    omega
  have hdm : d = m := by omega
  subst hdm
  refine ⟨rfl, ?_⟩
  rw [eqToHom_refl, Category.id_comp]
  have hmono1 : StrictMono (SSet.stdSimplex.objEquiv φ).toOrderHom :=
    (SSet.stdSimplex.objEquiv φ).toOrderHom.monotone.strictMono_of_injective hinj
  have hmono2 : StrictMono (SimplexCategory.δ i).toOrderHom :=
    (SimplexCategory.δ i).toOrderHom.monotone.strictMono_of_injective Fin.succAbove_right_injective
  have hrange : Set.range (SSet.stdSimplex.objEquiv φ).toOrderHom =
      Set.range (SimplexCategory.δ i).toOrderHom := by
    change Set.range (φ : Fin (d + 1) → Fin (d + 2)) = _
    rw [hr]
    ext j
    simp [SimplexCategory.δ]
  exact SimplexCategory.Hom.ext_iff.mpr
    (OrderHom.ext _ _ ((StrictMono.range_inj hmono1 hmono2).mp hrange))

/-- Simplex-level thinness extension from `IsSatComplicialSet.thinness_ext`. -/
lemma thinness_ext_simplex {n m : ℕ} {X : MarkedSSet} (hX : IsSatComplicialSet n X)
    (hm : 1 ≤ m) (k : Fin (m + 2)) (x : X.sset _⦋m + 1⦌)
    (hadj : ∀ (d : ℕ) (hd : 1 ≤ d) (φ : (Δ[m + 1] : SSet.{0}) _⦋d⦌),
      ContainsAdj k φ → X.sset.map (SSet.stdSimplex.objEquiv φ).op x ∈ X.thin d hd)
    (hfaces : ∀ i : Fin (m + 2), i ≠ k → X.sset.δ i x ∈ X.thin m hm) :
    X.sset.δ k x ∈ X.thin m hm := by
  let f : thinExtSrc (m + 1) k ⟶ X :=
    ⟨SSet.yonedaEquiv.symm x, fun d hd φ hφ => by
      dsimp only [thinExtSrc] at φ hφ
      change X.sset.map (SSet.stdSimplex.objEquiv φ).op x ∈ X.thin d hd
      rcases hφ with hdeg | h | ⟨i, hik, hr⟩
      · exact thin_of_degenerate_stdSimplex hd x φ hdeg
      · exact hadj d hd φ h
      · by_cases hinj : Function.Injective (φ : Fin (d + 1) → Fin (m + 2))
        · obtain ⟨rfl, hφ_eq⟩ := eq_δ_of_range_eq_compl_singleton φ hinj hr
          rw [eqToHom_refl, Category.id_comp] at hφ_eq
          rw [hφ_eq]
          exact hfaces i hik
        · exact map_mem_thin_of_not_injective hd _ hinj x⟩
  obtain ⟨g, hg⟩ := hX.thinness_ext (m + 1) (by omega) k f
  let g1 : (Δ[m + 1] : SSet.{0}) ⟶ X.sset := g.1
  have hg_eq : g1 = SSet.yonedaEquiv.symm x := by
    have hval : 𝟙 (Δ[m + 1] : SSet.{0}) ≫ g1 = SSet.yonedaEquiv.symm x :=
      congrArg Subtype.val hg
    rwa [Category.id_comp] at hval
  let φk : (Δ[m + 1] : SSet.{0}) _⦋m⦌ := SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ k)
  have hφk_thin : φk ∈ (thinExtTgt (m + 1) k).thin m hm :=
    Or.inr (Or.inr ⟨k, range_objEquiv_symm_δ k⟩)
  have hres : g1.app (op ⦋m⦌) φk ∈ X.thin m hm := g.2 m hm φk hφk_thin
  rw [hg_eq] at hres
  exact hres

/-- Simplex-level saturation lift from `IsSatComplicialSet.saturated`. -/
lemma saturated_simplex {n p q : ℕ} {X : MarkedSSet} (hX : IsSatComplicialSet n X)
    (x : X.sset _⦋p + q + 3⦌)
    (hsrc : ∀ (d : ℕ) (hd : 1 ≤ d) (φ : (Δ[p + q + 3] : SSet.{0}) _⦋d⦌),
      φ ∈ (satSrc p q).thin d hd →
      X.sset.map (SSet.stdSimplex.objEquiv φ).op x ∈ X.thin d hd)
    {d : ℕ} (hd : 1 ≤ d) (ψ : (Δ[p + q + 3] : SSet.{0}) _⦋d⦌)
    (hψ : 2 ≤ (eqHit ψ).card) :
    X.sset.map (SSet.stdSimplex.objEquiv ψ).op x ∈ X.thin d hd := by
  let f : satSrc p q ⟶ X := ⟨SSet.yonedaEquiv.symm x, hsrc⟩
  obtain ⟨g, hg⟩ := hX.saturated p q f
  let g1 : (Δ[p + q + 3] : SSet.{0}) ⟶ X.sset := g.1
  have hg_eq : g1 = SSet.yonedaEquiv.symm x := by
    have hval : 𝟙 (Δ[p + q + 3] : SSet.{0}) ≫ g1 = SSet.yonedaEquiv.symm x :=
      congrArg Subtype.val hg
    rwa [Category.id_comp] at hval
  have hres : g1.app (op ⦋d⦌) ψ ∈ X.thin d hd := g.2 d hd ψ (Or.inr hψ)
  rw [hg_eq] at hres
  exact hres

/-- Factor any monotone map `φ : ⦋d⦌ ⟶ ⦋m + 1⦌` missing vertex `j` through `δ j`. -/
lemma factor_through_δ {d m : ℕ} (j : Fin (m + 2)) (φ : ⦋d⦌ ⟶ ⦋m + 1⦌)
    (hj : j ∉ Set.range φ.toOrderHom) :
    ∃ ψ : ⦋d⦌ ⟶ ⦋m⦌, ψ ≫ SimplexCategory.δ j = φ := by
  have hne : ∀ t : Fin (d + 1), φ.toOrderHom t ≠ j := fun t ht => hj ⟨t, ht⟩
  let ψ_fun : Fin (d + 1) → Fin (m + 1) := fun t =>
    if hlt : (φ.toOrderHom t).1 < j.1 then
      ⟨(φ.toOrderHom t).1, by omega⟩
    else
      ⟨(φ.toOrderHom t).1 - 1, by
        have hlt2 : (φ.toOrderHom t).1 < m + 2 := (φ.toOrderHom t).2
        have hne' : (φ.toOrderHom t).1 ≠ j.1 := fun h => hne t (Fin.ext h)
        omega⟩
  have hsucc : ∀ t, j.succAbove (ψ_fun t) = φ.toOrderHom t := by
    intro t
    dsimp only [ψ_fun]
    split_ifs with hlt
    · rw [Fin.succAbove_of_castSucc_lt]
      · ext; rfl
      · exact hlt
    · have hne' : (φ.toOrderHom t).1 ≠ j.1 := fun h => hne t (Fin.ext h)
      have hlt2 : (φ.toOrderHom t).1 < m + 2 := (φ.toOrderHom t).2
      rw [Fin.succAbove_of_le_castSucc]
      · ext; dsimp; omega
      · show j.1 ≤ (φ.toOrderHom t).1 - 1; omega
  have hmono : Monotone ψ_fun := by
    intro a b hab
    have h1 := φ.toOrderHom.monotone hab
    rw [← hsucc a, ← hsucc b] at h1
    exact (Fin.strictMono_succAbove j).le_iff_le.mp h1
  refine ⟨SimplexCategory.mkHom ⟨ψ_fun, hmono⟩, hom_ext_fun fun t => ?_⟩
  exact hsucc t

/-- Simplex-level horn filling from `IsSatComplicialSet.horn_filling`. -/
lemma horn_fill_simplex {n m : ℕ} {X : MarkedSSet} (hX : IsSatComplicialSet n X)
    (k : Fin (m + 3))
    (faces : ∀ (j : Fin (m + 3)), j ≠ k → X.sset _⦋m + 1⦌)
    (hcompat : ∀ (a b : Fin (m + 3)) (ha : a ≠ k) (hb : b ≠ k) (hab : a < b),
      X.sset.δ (b.pred (Fin.ne_zero_of_lt hab)) (faces a ha) =
      X.sset.δ (a.castPred (Fin.ne_last_of_lt hab)) (faces b hb))
    (hadm : ∀ (d : ℕ) (hd : 1 ≤ d) (φ : (Δ[m + 2] : SSet.{0}) _⦋d⦌),
      ContainsAdj k φ →
      ∀ (j : Fin (m + 3)) (hj : j ≠ k) (ψ : ⦋d⦌ ⟶ ⦋m + 1⦌),
        SSet.stdSimplex.objEquiv φ = ψ ≫ SimplexCategory.δ j →
        X.sset.map ψ.op (faces j hj) ∈ X.thin d hd) :
    ∃ x : X.sset _⦋m + 2⦌,
      x ∈ X.thin (m + 2) (by omega) ∧
      ∀ (j : Fin (m + 3)) (hj : j ≠ k), X.sset.δ j x = faces j hj := by
  let f : ∀ (j : Fin (m + 3)), j ≠ k → (Δ[m + 1] ⟶ X.sset) :=
    fun j hj => SSet.yonedaEquiv.symm (faces j hj)
  have hf : SSet.horn.IsCompatible f := by
    rw [SSet.horn.isCompatible_iff]
    intro a b ha hb hab
    apply SSet.yonedaEquiv.injective
    exact hcompat a b ha hb hab
  let hmap : (SSet.horn.{0} (m + 2) k).toSSet ⟶ X.sset := hf.desc
  have hhmap_mark : ∀ (d : ℕ) (hd : 1 ≤ d) (u : (SSet.horn.{0} (m + 2) k).toSSet _⦋d⦌),
      u ∈ (admissibleHorn (m + 2) k).thin d hd → hmap.app (op ⦋d⦌) u ∈ X.thin d hd := by
    intro d hd u hu
    rcases hu with hdeg | hadj
    · obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at hdeg
      obtain ⟨i, v, hv⟩ := hdeg
      have hv_mem : v ∈ (SSet.horn.{0} (m + 2) k).obj (op ⦋d'⦌) := by
        rw [SSet.mem_horn_iff_notMem_range]
        obtain ⟨j, hj, hj_not⟩ := (SSet.mem_horn_iff_notMem_range u.1 k).mp u.2
        refine ⟨j, hj, ?_⟩
        intro ⟨t, ht⟩
        apply hj_not
        have hsurj : Function.Surjective (SimplexCategory.σ i).toOrderHom := by
          intro y
          change ∃ s : Fin (d' + 2), i.predAbove s = y
          by_cases hy : y ≤ i
          · exact ⟨y.castSucc, by
              rw [Fin.predAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr hy),
                Fin.castPred_castSucc]⟩
          · exact ⟨y.succ, by
              rw [Fin.predAbove_of_castSucc_lt _ _
                (Fin.castSucc_lt_succ_iff.mpr (le_of_not_ge hy)), Fin.pred_succ]⟩
        obtain ⟨s, hs⟩ := hsurj t
        refine ⟨s, ?_⟩
        have hv' : u.1 = (Δ[m + 2] : SSet.{0}).σ i v := hv.symm
        rw [hv']
        change v ((SimplexCategory.σ i).toOrderHom s) = j
        rw [hs, ht]
      have hu_deg : u ∈ (SSet.horn.{0} (m + 2) k).toSSet.degenerate (d' + 1) := by
        refine ⟨d', Nat.lt_succ_self d', SimplexCategory.σ i, ⟨v, hv_mem⟩, ?_⟩
        exact Subtype.ext hv
      exact X.degenerate_le_thin (d' + 1) hd (map_degenerate_mem_degenerate hmap hu_deg)
    · obtain ⟨j, hj, hj_not⟩ := (SSet.mem_horn_iff_notMem_range u.1 k).mp u.2
      obtain ⟨ψ, hψ⟩ := factor_through_δ j (SSet.stdSimplex.objEquiv u.1) hj_not
      have hu_eq : u = (SSet.horn.ι k j hj).app (op ⦋d⦌) (SSet.stdSimplex.objEquiv.symm ψ) := by
        apply Subtype.ext
        change u.1 = ((SSet.horn.ι k j hj ≫ (SSet.horn.{0} (m + 2) k).ι).app (op ⦋d⦌))
          (SSet.stdSimplex.objEquiv.symm ψ)
        rw [SSet.horn.ι_ι]
        have hcomp : ((SSet.stdSimplex.δ j).app (op ⦋d⦌)) (SSet.stdSimplex.objEquiv.symm ψ) =
            SSet.stdSimplex.objEquiv.symm (ψ ≫ SimplexCategory.δ j) := rfl
        rw [hcomp, hψ]
        exact (SSet.stdSimplex.objEquiv.symm_apply_apply u.1).symm
      rw [hu_eq]
      change (SSet.horn.ι k j hj ≫ hmap).app (op ⦋d⦌) (SSet.stdSimplex.objEquiv.symm ψ) ∈
        X.thin d hd
      rw [SSet.horn.IsCompatible.ι_desc]
      exact hadm d hd u.1 hadj j hj ψ hψ.symm
  obtain ⟨g, hg⟩ := hX.horn_filling (m + 2) (by omega) k ⟨hmap, hhmap_mark⟩
  let g1 : (Δ[m + 2] : SSet.{0}) ⟶ X.sset := g.1
  let x : X.sset _⦋m + 2⦌ := SSet.yonedaEquiv g1
  have hg_eq : g1 = SSet.yonedaEquiv.symm x := (Equiv.symm_apply_apply SSet.yonedaEquiv g1).symm
  refine ⟨x, ?_, ?_⟩
  · let idSimplex : (Δ[m + 2] : SSet.{0}) _⦋m + 2⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋m + 2⦌)
    have hid_thin : idSimplex ∈ (admissibleSimplex (m + 2) k).thin (m + 2) (by omega) :=
      Or.inr (fun j _ => ⟨j, rfl⟩)
    have hres : g1.app (op ⦋m + 2⦌) idSimplex ∈ X.thin (m + 2) (by omega) :=
      g.2 (m + 2) (by omega) idSimplex hid_thin
    rw [hg_eq] at hres
    have hval : (SSet.yonedaEquiv.symm x).app (op ⦋m + 2⦌) idSimplex = x := by
      change X.sset.map (𝟙 ⦋m + 2⦌).op x = x
      simp
    rwa [hval] at hres
  · intro j hj
    have hcomp : (SSet.horn.{0} (m + 2) k).ι ≫ g1 = hmap := congrArg Subtype.val hg
    have hface : SSet.stdSimplex.δ j ≫ g1 = f j hj := by
      rw [← SSet.horn.ι_ι k j hj, Category.assoc, hcomp, SSet.horn.IsCompatible.ι_desc]
    rw [hg_eq] at hface
    have hface' := congrArg SSet.yonedaEquiv hface
    change X.sset.δ j x = SSet.yonedaEquiv (f j hj) at hface'
    simpa [f] using hface'

/-- Construct a 3-simplex of `Δ[m]` from four monotone vertices. -/
def mkQuad {m : ℕ} (i j l p : Fin (m + 1)) (h1 : i ≤ j) (h2 : j ≤ l) (h3 : l ≤ p) :
    (Δ[m] : SSet.{0}) _⦋3⦌ :=
  SSet.stdSimplex.objMk ⟨fun t : Fin 4 =>
    match t.1 with
    | 0 => i
    | 1 => j
    | 2 => l
    | _ => p, fun a b hab => by
    have hab' : a.1 ≤ b.1 := hab
    have ha' : a.1 < 4 := a.2
    have hb' : b.1 < 4 := b.2
    dsimp only
    rcases (by omega : a.1 = 0 ∨ a.1 = 1 ∨ a.1 = 2 ∨ a.1 = 3) with ha | ha | ha | ha <;>
      rcases (by omega : b.1 = 0 ∨ b.1 = 1 ∨ b.1 = 2 ∨ b.1 = 3) with hb | hb | hb | hb <;>
      try omega
    all_goals rw [ha, hb]
    · exact h1
    · exact h1.trans h2
    · exact (h1.trans h2).trans h3
    · exact h2
    · exact h2.trans h3
    · exact h3⟩

lemma δ_val {m : ℕ} (i : Fin (m + 2)) (t : Fin (m + 1)) :
    ((SimplexCategory.δ i).toOrderHom t).1 = if t.1 < i.1 then t.1 else t.1 + 1 := by
  change (i.succAbove t).1 = _
  by_cases h : t.1 < i.1
  · rw [if_pos h, Fin.succAbove_of_castSucc_lt _ _ h]; rfl
  · rw [if_neg h, Fin.succAbove_of_le_castSucc _ _ (by show i.1 ≤ t.1; omega)]; rfl

lemma σ_val {m : ℕ} (j : Fin (m + 1)) (t : Fin (m + 2)) :
    ((SimplexCategory.σ j).toOrderHom t).1 = if t.1 ≤ j.1 then t.1 else t.1 - 1 := by
  change (j.predAbove t).1 = _
  by_cases h : t.1 ≤ j.1
  · rw [if_pos h, Fin.predAbove_of_le_castSucc _ _ h]; rfl
  · rw [if_neg h, Fin.predAbove_of_castSucc_lt _ _ (by show j.1 < t.1; omega)]; rfl

lemma δ_δ_of_lt {S : SSet.{0}} {m : ℕ} {a b : Fin (m + 3)} (hab : a < b) (x : S _⦋m + 2⦌) :
    S.δ (b.pred (Fin.ne_zero_of_lt hab)) (S.δ a x) =
    S.δ (a.castPred (Fin.ne_last_of_lt hab)) (S.δ b x) := by
  rw [δ_eq_map, δ_eq_map, map_map, δ_eq_map, δ_eq_map, map_map]
  have hle : a.castPred (Fin.ne_last_of_lt hab) ≤ b.pred (Fin.ne_zero_of_lt hab) := by
    change a.1 ≤ b.1 - 1; have : a.1 < b.1 := hab; omega
  have h := SimplexCategory.δ_comp_δ hle
  rw [Fin.succ_pred, Fin.castSucc_castPred] at h
  rw [h]

lemma δ_σ_eq_self {S : SSet.{0}} {m : ℕ} (i : Fin (m + 2)) (j : Fin (m + 1))
    (h : i.1 = j.1) (x : S _⦋m⦌) : S.δ i (S.σ j x) = x := by
  have hi : i = j.castSucc := Fin.ext h
  subst hi
  rw [δ_eq_map, σ_eq_map, map_map, SimplexCategory.δ_comp_σ_self]
  simp

lemma δ_σ_eq_succ {S : SSet.{0}} {m : ℕ} (i : Fin (m + 2)) (j : Fin (m + 1))
    (h : i.1 = j.1 + 1) (x : S _⦋m⦌) : S.δ i (S.σ j x) = x := by
  have hi : i = j.succ := Fin.ext h
  subst hi
  rw [δ_eq_map, σ_eq_map, map_map, SimplexCategory.δ_comp_σ_succ]
  simp

lemma eq_id_of_injective_endo {m : ℕ} (φ : ⦋m⦌ ⟶ ⦋m⦌)
    (h : Function.Injective φ.toOrderHom) : φ = 𝟙 ⦋m⦌ := by
  have hmono : StrictMono φ.toOrderHom := φ.toOrderHom.monotone.strictMono_of_injective h
  have hsurj : Function.Surjective φ.toOrderHom := Finite.injective_iff_surjective.mp h
  have hr : Set.range φ.toOrderHom = Set.range (𝟙 ⦋m⦌ : ⦋m⦌ ⟶ ⦋m⦌).toOrderHom := by
    rw [hsurj.range_eq]; ext z; simp
  exact SimplexCategory.Hom.ext_iff.mpr
    (OrderHom.ext _ _ ((StrictMono.range_inj hmono strictMono_id).mp hr))

lemma not_injective_of_lt {a b : ℕ} (φ : ⦋a⦌ ⟶ ⦋b⦌) (h : b < a) :
    ¬ Function.Injective φ.toOrderHom := by
  intro hinj
  have := Fintype.card_le_of_injective _ hinj
  simp at this
  omega

lemma not_injective_comp_of_collapse {d m r : ℕ} (φ : ⦋d⦌ ⟶ ⦋m⦌) (f : ⦋m⦌ ⟶ ⦋r⦌)
    {u v : Fin (m + 1)} (huv : u ≠ v)
    (hu : u ∈ Set.range φ.toOrderHom) (hv : v ∈ Set.range φ.toOrderHom)
    (hfg : f.toOrderHom u = f.toOrderHom v) :
    ¬ Function.Injective (φ ≫ f).toOrderHom := by
  obtain ⟨t1, ht1⟩ := hu
  obtain ⟨t2, ht2⟩ := hv
  intro hinj
  have ht : t1 = t2 := hinj (by
    change f.toOrderHom (φ.toOrderHom t1) = f.toOrderHom (φ.toOrderHom t2)
    rw [ht1, ht2, hfg])
  exact huv (ht1.symm.trans ((congrArg φ.toOrderHom ht).trans ht2))

lemma map_eq_of_δ_eq_of_containsAdj {S : SSet.{0}} {k d : ℕ} (j : Fin (k + 2))
    (σ τ : S _⦋k + 1⦌) (hδ : ∀ i : Fin (k + 2), i ≠ j → S.δ i σ = S.δ i τ)
    (hdk : d < k + 1) (φ : (Δ[k + 1] : SSet.{0}) _⦋d⦌) (hadj : ContainsAdj j φ) :
    S.map (SSet.stdSimplex.objEquiv φ).op σ = S.map (SSet.stdSimplex.objEquiv φ).op τ := by
  have hcard1 : (Finset.univ.image (φ : Fin (d + 1) → Fin (k + 2))).card ≤ d + 1 :=
    Finset.card_image_le.trans (by simp)
  have hcard : (Finset.univ.image (φ : Fin (d + 1) → Fin (k + 2))).card <
      (Finset.univ : Finset (Fin (k + 2))).card :=
    hcard1.trans_lt (by rw [Finset.card_fin]; omega)
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hi_not : i ∉ Set.range (SSet.stdSimplex.objEquiv φ).toOrderHom :=
    fun ⟨t, ht⟩ => hi (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, ht⟩)
  have hij : i ≠ j := by
    rintro rfl
    exact hi_not (hadj i ⟨by omega, by omega⟩)
  obtain ⟨ψ, hψ⟩ := factor_through_δ i (SSet.stdSimplex.objEquiv φ) hi_not
  rw [← hψ, ← map_map, ← map_map, ← δ_eq_map, ← δ_eq_map, hδ i hij]

/-! #### Part 2: Master Comparison Lemma `C(k)` (downward induction from `n + 1` to `2`) -/

/-- Master comparison property `C(k + 2)` in dimension `k + 2` for two saturated `n`-trivial
complicial markings on `S`. -/
def CompProp (S : SSet.{0})
    (thinX thinY : ∀ (m : ℕ), 1 ≤ m → Set (S _⦋m⦌)) (k : ℕ) : Prop :=
  ∀ (j : Fin (k + 3)), 1 ≤ j.1 → j.1 ≤ k + 1 →
  ∀ (σ τ : S _⦋k + 2⦌),
    σ ∈ thinX (k + 2) (by omega) →
    τ ∈ thinY (k + 2) (by omega) →
    (∀ i : Fin (k + 3), i ≠ j → S.δ i σ = S.δ i τ) →
    (∀ (d : ℕ) (hd : 1 ≤ d), d < k + 2 → ∀ (φ : (Δ[k + 2] : SSet.{0}) _⦋d⦌),
      ContainsAdj j φ →
      S.map (SSet.stdSimplex.objEquiv φ).op σ ∈ thinX d hd ∧
      S.map (SSet.stdSimplex.objEquiv φ).op σ ∈ thinY d hd) →
    σ ∈ thinY (k + 2) (by omega) ∧ τ ∈ thinX (k + 2) (by omega)

/-- Symmetry of `CompProp` between `X` and `Y`. -/
lemma compProp_symm {S : SSet.{0}} {thinX thinY : ∀ (m : ℕ), 1 ≤ m → Set (S _⦋m⦌)} {k : ℕ}
    (h : CompProp S thinX thinY k) : CompProp S thinY thinX k := by
  intro j hj1 hj2 σ τ hσ hτ hδ hadj
  have hδ' : ∀ i : Fin (k + 3), i ≠ j → S.δ i τ = S.δ i σ := fun i hi => (hδ i hi).symm
  have hadj' : ∀ (d : ℕ) (hd : 1 ≤ d), d < k + 2 → ∀ (φ : (Δ[k + 2] : SSet.{0}) _⦋d⦌),
      ContainsAdj j φ →
      S.map (SSet.stdSimplex.objEquiv φ).op τ ∈ thinX d hd ∧
      S.map (SSet.stdSimplex.objEquiv φ).op τ ∈ thinY d hd := by
    intro d hd hdk φ hφ
    rw [← map_eq_of_δ_eq_of_containsAdj j σ τ hδ hdk φ hφ]
    exact (hadj d hd hdk φ hφ).symm
  exact (h j hj1 hj2 τ σ hτ hσ hδ' hadj').symm

/-- For `i ∉ {p, p+1, p+2}`, `δ i (σ (p+1) σ) = δ i (σ (p+1) τ)` whenever `σ, τ` agree on all
faces except `p`. -/
lemma δ_σ_agree_of_δ_agree {S : SSet.{0}} {p q : ℕ}
    (σ τ : S _⦋p + q + 1⦌)
    (hδ : ∀ i : Fin (p + q + 2), i ≠ ⟨p, by omega⟩ → S.δ i σ = S.δ i τ)
    (i : Fin (p + q + 3)) (hi0 : i.1 ≠ p) (hi1 : i.1 ≠ p + 1) (hi2 : i.1 ≠ p + 2) :
    S.δ i (S.σ ⟨p + 1, by omega⟩ σ) = S.δ i (S.σ ⟨p + 1, by omega⟩ τ) := by
  by_cases hlt : i.1 < p
  · have hstep : ∀ x : S _⦋p + q + 1⦌,
        S.δ i (S.σ ⟨p + 1, by omega⟩ x) = S.σ ⟨p, by omega⟩ (S.δ ⟨i.1, by omega⟩ x) := fun x => by
      rw [δ_eq_map, σ_eq_map, map_map, σ_eq_map, δ_eq_map, map_map]
      apply map_eq_of_fun; intro t; apply Fin.ext
      simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
        δ_val, σ_val]
      split_ifs <;> omega
    rw [hstep σ, hstep τ,
      hδ ⟨i.1, by omega⟩ (fun h => by have := congrArg Fin.val h; dsimp at this; omega)]
  · have hgt : p + 2 < i.1 := by omega
    have hstep : ∀ x : S _⦋p + q + 1⦌,
        S.δ i (S.σ ⟨p + 1, by omega⟩ x) =
          S.σ ⟨p + 1, by omega⟩ (S.δ ⟨i.1 - 1, by omega⟩ x) := fun x => by
      rw [δ_eq_map, σ_eq_map, map_map, σ_eq_map, δ_eq_map, map_map]
      apply map_eq_of_fun; intro t; apply Fin.ext
      simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
        δ_val, σ_val]
      split_ifs <;> omega
    rw [hstep σ, hstep τ, hδ ⟨i.1 - 1, by omega⟩
      (fun h => by have := congrArg Fin.val h; dsimp at this; omega)]

/-- Helper A (Steps 1 & 2): build a thin `(p + q + 2)`-simplex `P` in `X` filling `Λ[p+q+2, p]`
with `d_{p+1} P = τ` and `d_i P = d_i (σ_{p+1} σ)` for all `i ≠ p, p + 1` (in particular
`d_{p+2} P = σ`). -/
lemma build_P {n p q : ℕ} {S : SSet.{0}}
    {thinX : ∀ (m : ℕ), 1 ≤ m → Set (S _⦋m⦌)}
    {degX : ∀ (m : ℕ) (hm : 1 ≤ m), S.degenerate m ⊆ thinX m hm}
    (hX : IsSatComplicialSet n ⟨S, thinX, degX⟩) (hp : 1 ≤ p)
    (σ τ : S _⦋p + q + 1⦌) (hσ : σ ∈ thinX (p + q + 1) (by omega))
    (hδ : ∀ i : Fin (p + q + 2), i ≠ ⟨p, by omega⟩ → S.δ i σ = S.δ i τ)
    (hadjX : ∀ (d : ℕ) (hd : 1 ≤ d), d < p + q + 1 →
      ∀ (φ : (Δ[p + q + 1] : SSet.{0}) _⦋d⦌),
      ContainsAdj ⟨p, by omega⟩ φ → S.map (SSet.stdSimplex.objEquiv φ).op σ ∈ thinX d hd) :
    ∃ P : S _⦋p + q + 2⦌,
      P ∈ thinX (p + q + 2) (by omega) ∧
      S.δ ⟨p + 1, by omega⟩ P = τ ∧
      ∀ i : Fin (p + q + 3), i.1 ≠ p → i.1 ≠ p + 1 →
        S.δ i P = S.δ i (S.σ ⟨p + 1, by omega⟩ σ) := by
  let degσ : S _⦋p + q + 2⦌ := S.σ ⟨p + 1, by omega⟩ σ
  let j0 : Fin (p + q + 3) := ⟨p, by omega⟩
  let faces : ∀ i : Fin (p + q + 3), i ≠ j0 → S _⦋p + q + 1⦌ := fun i _ =>
    if i.1 = p + 1 then τ else S.δ i degσ
  have hcompat : ∀ (a b : Fin (p + q + 3)) (ha : a ≠ j0) (hb : b ≠ j0) (hab : a < b),
      S.δ (b.pred (Fin.ne_zero_of_lt hab)) (faces a ha) =
      S.δ (a.castPred (Fin.ne_last_of_lt hab)) (faces b hb) := by
    intro a b ha hb hab
    have hab' : a.1 < b.1 := hab
    have ha0 : a.1 ≠ p := fun h => ha (Fin.ext h)
    have hb0 : b.1 ≠ p := fun h => hb (Fin.ext h)
    dsimp only [faces]
    split_ifs with ha1 hb1 hb1
    · omega
    · have hbp : b.pred (Fin.ne_zero_of_lt hab) ≠ ⟨p, by omega⟩ :=
        fun h => by have := congrArg Fin.val h; simp at this; omega
      rw [← hδ _ hbp]
      have hσ_eq : σ = S.δ a degσ := (δ_σ_eq_self a ⟨p + 1, by omega⟩ ha1 σ).symm
      rw [hσ_eq, δ_δ_of_lt hab]
    · have hap : a.castPred (Fin.ne_last_of_lt hab) ≠ ⟨p, by omega⟩ :=
        fun h => by have := congrArg Fin.val h; simp at this; omega
      rw [← hδ _ hap]
      have hσ_eq : σ = S.δ b degσ := (δ_σ_eq_self b ⟨p + 1, by omega⟩ hb1 σ).symm
      rw [hσ_eq, δ_δ_of_lt hab]
    · exact δ_δ_of_lt hab degσ
  have hadm : ∀ (d : ℕ) (hd : 1 ≤ d) (φ : (Δ[p + q + 2] : SSet.{0}) _⦋d⦌),
      ContainsAdj j0 φ →
      ∀ (i : Fin (p + q + 3)) (hi : i ≠ j0) (ψ : ⦋d⦌ ⟶ ⦋p + q + 1⦌),
        SSet.stdSimplex.objEquiv φ = ψ ≫ SimplexCategory.δ i →
        S.map ψ.op (faces i hi) ∈ thinX d hd := by
    intro d hd φ hadj i hi ψ hψ
    have hp1_mem : (⟨p + 1, by omega⟩ : Fin (p + q + 3)) ∈ Set.range φ :=
      hadj ⟨p + 1, by omega⟩ (by dsimp [j0]; constructor <;> omega)
    have hi1 : i.1 ≠ p + 1 := by
      intro heq
      obtain ⟨t, ht⟩ := hp1_mem
      have h1 := congrArg (fun u => u.toOrderHom t) hψ
      change φ t = i.succAbove (ψ.toOrderHom t) at h1
      rw [ht] at h1
      exact Fin.succAbove_ne i (ψ.toOrderHom t) (h1.symm.trans (Fin.ext heq.symm))
    dsimp only [faces, degσ]
    rw [if_neg hi1, δ_eq_map, σ_eq_map, map_map, map_map, ← hψ]
    by_cases hp2_mem : (⟨p + 2, by omega⟩ : Fin (p + q + 3)) ∈ Set.range φ
    · have hni := not_injective_comp_of_collapse (SSet.stdSimplex.objEquiv φ)
        (SimplexCategory.σ ⟨p + 1, by omega⟩)
        (show (⟨p + 1, by omega⟩ : Fin (p + q + 3)) ≠ ⟨p + 2, by omega⟩ by
          intro h; have := congrArg Fin.val h; dsimp at this; omega)
        hp1_mem hp2_mem (by apply Fin.ext; simp [σ_val])
      exact degX d hd (map_mem_degenerate_of_not_injective _ hni σ)
    · obtain ⟨θ, hθ⟩ := factor_through_δ ⟨p + 2, by omega⟩ (SSet.stdSimplex.objEquiv φ) hp2_mem
      have hcomp : SSet.stdSimplex.objEquiv φ ≫ SimplexCategory.σ ⟨p + 1, by omega⟩ = θ := by
        rw [← hθ, Category.assoc]
        have h1 : SimplexCategory.δ ⟨p + 2, by omega⟩ ≫
            SimplexCategory.σ ⟨p + 1, by omega⟩ = 𝟙 ⦋p + q + 1⦌ :=
          hom_ext_fun fun t => by apply Fin.ext; simp [δ_val, σ_val]; split_ifs <;> omega
        rw [h1, Category.comp_id]
      rw [hcomp]
      by_cases hlt : d < p + q + 1
      · apply hadjX d hd hlt (SSet.stdSimplex.objEquiv.symm θ)
        intro z hz
        have hz_lt : z.1 < p + 2 := by dsimp at hz; omega
        have hz_mem : (⟨z.1, by omega⟩ : Fin (p + q + 3)) ∈ Set.range φ :=
          hadj ⟨z.1, by omega⟩ (by dsimp [j0] at hz ⊢; omega)
        obtain ⟨t, ht⟩ := hz_mem
        refine ⟨t, ?_⟩
        have h1 := congrArg (fun u => u.toOrderHom t) hθ
        change (SimplexCategory.δ ⟨p + 2, by omega⟩).toOrderHom (θ.toOrderHom t) = φ t at h1
        have h2 : ((SimplexCategory.δ ⟨p + 2, by omega⟩).toOrderHom (θ.toOrderHom t)).1 = z.1 := by
          rw [h1, ht]
        rw [δ_val] at h2
        dsimp only at h2
        apply Fin.ext
        change (θ.toOrderHom t).1 = z.1
        split_ifs at h2 <;> omega
      · by_cases hinj : Function.Injective θ.toOrderHom
        · have heq_d : d = p + q + 1 := by
            have := Fintype.card_le_of_injective _ hinj
            simp at this; omega
          subst heq_d
          rw [eq_id_of_injective_endo θ hinj]
          simpa using hσ
        · exact degX d hd (map_mem_degenerate_of_not_injective θ hinj σ)
  obtain ⟨P, hP_thin, hP_faces⟩ := horn_fill_simplex (m := p + q) hX j0 faces hcompat hadm
  refine ⟨P, hP_thin, ?_, ?_⟩
  · have h := hP_faces ⟨p + 1, by omega⟩
      (fun h => by have := congrArg Fin.val h; dsimp [j0] at this; omega)
    simpa [faces] using h
  · intro i hi0 hi1
    have h := hP_faces i (fun h => hi0 (congrArg Fin.val h))
    simpa [faces, hi1] using h

/-- Helper B (Steps 3, 4, and second half of Steps 5 & 6): if `Z : S _⦋p + q + 2⦌` is in `thinY`
and all its proper `ContainsAdj (p + 1)` faces are degenerate, then `CompProp (p + q)` upgrades
`Z` into `thinX`! -/
lemma upgrade_at_p_plus_1 {n p q : ℕ} {S : SSet.{0}}
    {thinX thinY : ∀ (m : ℕ), 1 ≤ m → Set (S _⦋m⦌)}
    {degX : ∀ (m : ℕ) (hm : 1 ≤ m), S.degenerate m ⊆ thinX m hm}
    {degY : ∀ (m : ℕ) (hm : 1 ≤ m), S.degenerate m ⊆ thinY m hm}
    (hX : IsSatComplicialSet n ⟨S, thinX, degX⟩)
    (hComp : CompProp S thinX thinY (p + q))
    (Z : S _⦋p + q + 2⦌) (hZ : Z ∈ thinY (p + q + 2) (by omega))
    (hdeg_adj : ∀ (d : ℕ), 1 ≤ d → d < p + q + 2 →
      ∀ (φ : (Δ[p + q + 2] : SSet.{0}) _⦋d⦌),
      ContainsAdj ⟨p + 1, by omega⟩ φ →
      S.map (SSet.stdSimplex.objEquiv φ).op Z ∈ S.degenerate d) :
    Z ∈ thinX (p + q + 2) (by omega) := by
  let j1 : Fin (p + q + 3) := ⟨p + 1, by omega⟩
  let faces : ∀ i : Fin (p + q + 3), i ≠ j1 → S _⦋p + q + 1⦌ := fun i _ => S.δ i Z
  have hcompat : ∀ (a b : Fin (p + q + 3)) (ha : a ≠ j1) (hb : b ≠ j1) (hab : a < b),
      S.δ (b.pred (Fin.ne_zero_of_lt hab)) (faces a ha) =
      S.δ (a.castPred (Fin.ne_last_of_lt hab)) (faces b hb) :=
    fun a b _ _ hab => δ_δ_of_lt hab Z
  have hadm : ∀ (d : ℕ) (hd : 1 ≤ d) (φ : (Δ[p + q + 2] : SSet.{0}) _⦋d⦌),
      ContainsAdj j1 φ →
      ∀ (i : Fin (p + q + 3)) (hi : i ≠ j1) (ψ : ⦋d⦌ ⟶ ⦋p + q + 1⦌),
        SSet.stdSimplex.objEquiv φ = ψ ≫ SimplexCategory.δ i →
        S.map ψ.op (faces i hi) ∈ thinX d hd := by
    intro d hd φ hadj i _ ψ hψ
    dsimp only [faces]
    rw [δ_eq_map, map_map, ← hψ]
    by_cases hlt : d < p + q + 2
    · exact degX d hd (hdeg_adj d hd hlt φ hadj)
    · have hni : ¬ Function.Injective (SSet.stdSimplex.objEquiv φ).toOrderHom := by
        intro hinj
        have hle : d + 1 ≤ p + q + 3 := by
          have := Fintype.card_le_of_injective _ hinj; simp at this; omega
        have heq_d : d = p + q + 2 := by omega
        subst heq_d
        have hid := eq_id_of_injective_endo (SSet.stdSimplex.objEquiv φ) hinj
        have h1 := congrArg (fun u => u.toOrderHom i) (hid.symm.trans hψ)
        exact Fin.succAbove_ne i (ψ.toOrderHom i) h1.symm
      exact degX d hd (map_mem_degenerate_of_not_injective _ hni Z)
  obtain ⟨N, hN_thin, hN_faces⟩ := horn_fill_simplex (m := p + q) hX j1 faces hcompat hadm
  have hN_δ : ∀ i : Fin (p + q + 3), i ≠ j1 → S.δ i N = S.δ i Z := hN_faces
  have hN_adj : ∀ (d : ℕ) (hd : 1 ≤ d), d < p + q + 2 →
      ∀ (φ : (Δ[p + q + 2] : SSet.{0}) _⦋d⦌),
      ContainsAdj j1 φ →
      S.map (SSet.stdSimplex.objEquiv φ).op N ∈ thinX d hd ∧
      S.map (SSet.stdSimplex.objEquiv φ).op N ∈ thinY d hd := by
    intro d hd hdk φ hφ
    rw [map_eq_of_δ_eq_of_containsAdj j1 N Z hN_δ hdk φ hφ]
    have hd_mem := hdeg_adj d hd hdk φ hφ
    exact ⟨degX d hd hd_mem, degY d hd hd_mem⟩
  exact (hComp j1 (by dsimp [j1]; omega) (by dsimp [j1]; omega)
    N Z hN_thin hZ hN_δ hN_adj).2

/-- Helper C (Steps 5 & 6): given `P1, P2 ∈ thinX (p + q + 2)` from `build_P` (for `(σ, τ)` and
`(τ, σ)` respectively), build `Q1 ∈ thinX (p + q + 2)` via `W1` filling `Λ[p+q+3, p]` and
`thinness_ext_simplex` at `p`, with `d_{p+2} Q1 = d_p P1`, `d_{p+1} Q1 = σ_p (d_p σ)`,
`d_p Q1 = d_p P2`, and `d_i Q1 = d_i (δ_p (σ_{p+2} (σ_{p+1} σ)))` for `i ∉ {p, p+1, p+2}`. -/
lemma build_Q {n p q : ℕ} {S : SSet.{0}}
    {thinX : ∀ (m : ℕ), 1 ≤ m → Set (S _⦋m⦌)}
    {degX : ∀ (m : ℕ) (hm : 1 ≤ m), S.degenerate m ⊆ thinX m hm}
    (hX : IsSatComplicialSet n ⟨S, thinX, degX⟩) (hp : 1 ≤ p)
    (σ τ : S _⦋p + q + 1⦌) (hσ : σ ∈ thinX (p + q + 1) (by omega))
    (hδ : ∀ i : Fin (p + q + 2), i ≠ ⟨p, by omega⟩ → S.δ i σ = S.δ i τ)
    (hadjX : ∀ (d : ℕ) (hd : 1 ≤ d), d < p + q + 1 →
      ∀ (φ : (Δ[p + q + 1] : SSet.{0}) _⦋d⦌),
      ContainsAdj ⟨p, by omega⟩ φ → S.map (SSet.stdSimplex.objEquiv φ).op σ ∈ thinX d hd)
    (P1 P2 : S _⦋p + q + 2⦌)
    (hP1_thin : P1 ∈ thinX (p + q + 2) (by omega))
    (hP2_thin : P2 ∈ thinX (p + q + 2) (by omega))
    (hP1_p1 : S.δ ⟨p + 1, by omega⟩ P1 = τ)
    (hP1_other : ∀ i : Fin (p + q + 3), i.1 ≠ p → i.1 ≠ p + 1 →
      S.δ i P1 = S.δ i (S.σ ⟨p + 1, by omega⟩ σ))
    (hP2_p1 : S.δ ⟨p + 1, by omega⟩ P2 = σ)
    (hP2_other : ∀ i : Fin (p + q + 3), i.1 ≠ p → i.1 ≠ p + 1 →
      S.δ i P2 = S.δ i (S.σ ⟨p + 1, by omega⟩ τ)) :
    ∃ Q1 : S _⦋p + q + 2⦌,
      Q1 ∈ thinX (p + q + 2) (by omega) ∧
      S.δ ⟨p + 2, by omega⟩ Q1 = S.δ ⟨p, by omega⟩ P1 ∧
      S.δ ⟨p + 1, by omega⟩ Q1 = S.σ ⟨p, by omega⟩ (S.δ ⟨p, by omega⟩ σ) ∧
      S.δ ⟨p, by omega⟩ Q1 = S.δ ⟨p, by omega⟩ P2 ∧
      ∀ i : Fin (p + q + 3), i.1 ≠ p → i.1 ≠ p + 1 → i.1 ≠ p + 2 →
        S.δ i Q1 = S.δ i (S.δ ⟨p, by omega⟩ (S.σ ⟨p + 2, by omega⟩ (S.σ ⟨p + 1, by omega⟩ σ))) := by
  let deg2 : S _⦋p + q + 3⦌ := S.σ ⟨p + 2, by omega⟩ (S.σ ⟨p + 1, by omega⟩ σ)
  let j0 : Fin (p + q + 4) := ⟨p, by omega⟩
  have hdeg2_p1 : S.δ ⟨p + 1, by omega⟩ deg2 = S.σ ⟨p + 1, by omega⟩ σ := by
    dsimp only [deg2]
    rw [δ_eq_map, σ_eq_map, σ_eq_map, map_map, map_map]
    apply map_eq_of_fun; intro t; apply Fin.ext
    simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
      δ_val, σ_val]
    split_ifs <;> omega
  have hdeg2_p2 : S.δ ⟨p + 2, by omega⟩ deg2 = S.σ ⟨p + 1, by omega⟩ σ :=
    δ_σ_eq_self ⟨p + 2, by omega⟩ ⟨p + 2, by omega⟩ rfl _
  have hdeg2_p3 : S.δ ⟨p + 3, by omega⟩ deg2 = S.σ ⟨p + 1, by omega⟩ σ :=
    δ_σ_eq_succ ⟨p + 3, by omega⟩ ⟨p + 2, by omega⟩ rfl _
  have hP1_p2 : S.δ ⟨p + 2, by omega⟩ P1 = σ := by
    rw [hP1_other ⟨p + 2, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
    exact δ_σ_eq_succ ⟨p + 2, by omega⟩ ⟨p + 1, by omega⟩ rfl σ
  have hP2_p2 : S.δ ⟨p + 2, by omega⟩ P2 = τ := by
    rw [hP2_other ⟨p + 2, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
    exact δ_σ_eq_succ ⟨p + 2, by omega⟩ ⟨p + 1, by omega⟩ rfl τ
  have hP2_eq_deg : ∀ i : Fin (p + q + 3), i.1 ≠ p → i.1 ≠ p + 1 → i.1 ≠ p + 2 →
      S.δ i P2 = S.δ i (S.σ ⟨p + 1, by omega⟩ σ) := fun i h0 h1 h2 =>
    (hP2_other i h0 h1).trans (δ_σ_agree_of_δ_agree σ τ hδ i h0 h1 h2).symm
  let faces : ∀ i : Fin (p + q + 4), i ≠ j0 → S _⦋p + q + 2⦌ := fun i _ =>
    if i.1 = p + 3 then P1
    else if i.1 = p + 1 then P2
    else S.δ i deg2
  have hcompat : ∀ (a b : Fin (p + q + 4)) (ha : a ≠ j0) (hb : b ≠ j0) (hab : a < b),
      S.δ (b.pred (Fin.ne_zero_of_lt hab)) (faces a ha) =
      S.δ (a.castPred (Fin.ne_last_of_lt hab)) (faces b hb) := by
    intro a b ha hb hab
    have hab' : a.1 < b.1 := hab
    have ha0 : a.1 ≠ p := fun h => ha (Fin.ext h)
    have hb0 : b.1 ≠ p := fun h => hb (Fin.ext h)
    dsimp only [faces]
    by_cases ha3 : a.1 = p + 3
    · rw [if_pos ha3, if_neg (by omega), if_neg (by omega)]
      have hbp : (b.pred (Fin.ne_zero_of_lt hab)).1 ≠ p := by simp; omega
      have hbp1 : (b.pred (Fin.ne_zero_of_lt hab)).1 ≠ p + 1 := by simp; omega
      rw [hP1_other _ hbp hbp1, ← hdeg2_p3]
      have ha_eq : (⟨p + 3, by omega⟩ : Fin (p + q + 4)) = a := Fin.ext ha3.symm
      rw [ha_eq]; exact δ_δ_of_lt hab deg2
    · rw [if_neg ha3]
      by_cases ha1 : a.1 = p + 1
      · rw [if_pos ha1]
        by_cases hb3 : b.1 = p + 3
        · rw [if_pos hb3]
          have hbp_eq : b.pred (Fin.ne_zero_of_lt hab) = ⟨p + 2, by omega⟩ :=
            Fin.ext (by simp; omega)
          have hap_eq : a.castPred (Fin.ne_last_of_lt hab) = ⟨p + 1, by omega⟩ :=
            Fin.ext (by simp; omega)
          rw [hbp_eq, hap_eq, hP2_p2, hP1_p1]
        · rw [if_neg hb3, if_neg (by omega)]
          by_cases hb2 : b.1 = p + 2
          · have hbp_eq : b.pred (Fin.ne_zero_of_lt hab) = ⟨p + 1, by omega⟩ :=
              Fin.ext (by simp; omega)
            have hap_eq : a.castPred (Fin.ne_last_of_lt hab) = ⟨p + 1, by omega⟩ :=
              Fin.ext (by simp; omega)
            have hb_eq : b = ⟨p + 2, by omega⟩ := Fin.ext hb2
            rw [hbp_eq, hap_eq, hP2_p1]
            have hdb : S.δ b deg2 = S.σ ⟨p + 1, by omega⟩ σ :=
              (congrArg (fun x => S.δ x deg2) hb_eq).trans hdeg2_p2
            rw [hdb]
            exact (δ_σ_eq_self ⟨p + 1, by omega⟩ ⟨p + 1, by omega⟩ rfl σ).symm
          · have hbp0 : (b.pred (Fin.ne_zero_of_lt hab)).1 ≠ p := by simp; omega
            have hbp1 : (b.pred (Fin.ne_zero_of_lt hab)).1 ≠ p + 1 := by simp; omega
            have hbp2 : (b.pred (Fin.ne_zero_of_lt hab)).1 ≠ p + 2 := by simp; omega
            rw [hP2_eq_deg _ hbp0 hbp1 hbp2, ← hdeg2_p1]
            have ha_eq : (⟨p + 1, by omega⟩ : Fin (p + q + 4)) = a := Fin.ext ha1.symm
            rw [ha_eq]; exact δ_δ_of_lt hab deg2
      · rw [if_neg ha1]
        by_cases hb3 : b.1 = p + 3
        · rw [if_pos hb3]
          by_cases ha2 : a.1 = p + 2
          · have hbp_eq : b.pred (Fin.ne_zero_of_lt hab) = ⟨p + 2, by omega⟩ :=
              Fin.ext (by simp; omega)
            have hap_eq : a.castPred (Fin.ne_last_of_lt hab) = ⟨p + 2, by omega⟩ :=
              Fin.ext (by simp; omega)
            have ha_eq : a = ⟨p + 2, by omega⟩ := Fin.ext ha2
            rw [hbp_eq, hap_eq, hP1_p2]
            have hda : S.δ a deg2 = S.σ ⟨p + 1, by omega⟩ σ :=
              (congrArg (fun x => S.δ x deg2) ha_eq).trans hdeg2_p2
            rw [hda]
            exact δ_σ_eq_succ ⟨p + 2, by omega⟩ ⟨p + 1, by omega⟩ rfl σ
          · have hap0 : (a.castPred (Fin.ne_last_of_lt hab)).1 ≠ p := by simp; omega
            have hap1 : (a.castPred (Fin.ne_last_of_lt hab)).1 ≠ p + 1 := by simp; omega
            rw [hP1_other _ hap0 hap1, ← hdeg2_p3]
            have hb_eq : (⟨p + 3, by omega⟩ : Fin (p + q + 4)) = b := Fin.ext hb3.symm
            rw [hb_eq]; exact δ_δ_of_lt hab deg2
        · rw [if_neg hb3]
          by_cases hb1 : b.1 = p + 1
          · rw [if_pos hb1]
            have hap0 : (a.castPred (Fin.ne_last_of_lt hab)).1 ≠ p := by simp; omega
            have hap1 : (a.castPred (Fin.ne_last_of_lt hab)).1 ≠ p + 1 := by simp; omega
            have hap2 : (a.castPred (Fin.ne_last_of_lt hab)).1 ≠ p + 2 := by simp; omega
            rw [hP2_eq_deg _ hap0 hap1 hap2, ← hdeg2_p1]
            have hb_eq : (⟨p + 1, by omega⟩ : Fin (p + q + 4)) = b := Fin.ext hb1.symm
            rw [hb_eq]; exact δ_δ_of_lt hab deg2
          · rw [if_neg hb1]
            exact δ_δ_of_lt hab deg2
  have hadm : ∀ (d : ℕ) (hd : 1 ≤ d) (φ : (Δ[p + q + 3] : SSet.{0}) _⦋d⦌),
      ContainsAdj j0 φ →
      ∀ (i : Fin (p + q + 4)) (hi : i ≠ j0) (ψ : ⦋d⦌ ⟶ ⦋p + q + 2⦌),
        SSet.stdSimplex.objEquiv φ = ψ ≫ SimplexCategory.δ i →
        S.map ψ.op (faces i hi) ∈ thinX d hd := by
    intro d hd φ hadj i hi ψ hψ
    have hp1_mem : (⟨p + 1, by omega⟩ : Fin (p + q + 4)) ∈ Set.range φ :=
      hadj ⟨p + 1, by omega⟩ (by dsimp [j0]; constructor <;> omega)
    have hi1 : i.1 ≠ p + 1 := by
      intro heq
      obtain ⟨t, ht⟩ := hp1_mem
      have h1 := congrArg (fun u => u.toOrderHom t) hψ
      change φ t = i.succAbove (ψ.toOrderHom t) at h1
      rw [ht] at h1
      exact Fin.succAbove_ne i (ψ.toOrderHom t) (h1.symm.trans (Fin.ext heq.symm))
    dsimp only [faces]
    rw [if_neg hi1]
    split_ifs with hi3
    · by_cases hp2_mem : (⟨p + 2, by omega⟩ : Fin (p + q + 3)) ∈ Set.range ψ.toOrderHom
      · by_cases hinj : Function.Injective ψ.toOrderHom
        · by_cases hlt : d < p + q + 2
          · have hcard1 : (Finset.univ.image ψ.toOrderHom).card ≤ d + 1 :=
              Finset.card_image_le.trans (by simp)
            have hcard : (Finset.univ.image ψ.toOrderHom).card <
                (Finset.univ : Finset (Fin (p + q + 3))).card :=
              hcard1.trans_lt (by rw [Finset.card_fin]; omega)
            obtain ⟨r, _, hr⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
            have hr_not : r ∉ Set.range ψ.toOrderHom :=
              fun ⟨t, ht⟩ => hr (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, ht⟩)
            have hr_mem_of_φ : ∀ v : Fin (p + q + 3), v.1 ≤ p + 1 →
                (⟨v.1, by omega⟩ : Fin (p + q + 4)) ∈ Set.range φ → v ∈ Set.range ψ.toOrderHom := by
              intro v hv ⟨t, ht⟩
              refine ⟨t, ?_⟩
              have h1 := congrArg (fun u => u.toOrderHom t) hψ
              change φ t = i.succAbove (ψ.toOrderHom t) at h1
              rw [ht] at h1
              have h2 : (i.succAbove (ψ.toOrderHom t)).1 = v.1 := h1.symm ▸ rfl
              change ((SimplexCategory.δ i).toOrderHom (ψ.toOrderHom t)).1 = v.1 at h2
              rw [δ_val] at h2
              apply Fin.ext; split_ifs at h2 <;> omega
            have hr0 : r.1 ≠ p := fun h => hr_not (hr_mem_of_φ r (by omega)
              (hadj ⟨r.1, by omega⟩ (by dsimp [j0]; omega)))
            have hr1 : r.1 ≠ p + 1 := fun h => hr_not (hr_mem_of_φ r (by omega)
              (hadj ⟨r.1, by omega⟩ (by dsimp [j0]; omega)))
            obtain ⟨θ, hθ⟩ := factor_through_δ r ψ hr_not
            rw [← hθ, ← map_map, ← δ_eq_map, hP1_other r hr0 hr1, δ_eq_map, σ_eq_map, map_map,
              map_map, hθ]
            have hni := not_injective_comp_of_collapse ψ (SimplexCategory.σ ⟨p + 1, by omega⟩)
              (show (⟨p + 1, by omega⟩ : Fin (p + q + 3)) ≠ ⟨p + 2, by omega⟩ by
                intro h; have := congrArg Fin.val h; dsimp at this; omega)
              (hr_mem_of_φ ⟨p + 1, by omega⟩ (by dsimp; omega) hp1_mem) hp2_mem
              (by apply Fin.ext; simp [σ_val])
            exact degX d hd (map_mem_degenerate_of_not_injective _ hni σ)
          · have heq_d : d = p + q + 2 := by
              have := Fintype.card_le_of_injective _ hinj; simp at this; omega
            subst heq_d
            rw [eq_id_of_injective_endo ψ hinj]; simpa using hP1_thin
        · exact degX d hd (map_mem_degenerate_of_not_injective ψ hinj P1)
      · obtain ⟨θ, hθ⟩ := factor_through_δ ⟨p + 2, by omega⟩ ψ hp2_mem
        rw [← hθ, ← map_map, ← δ_eq_map, hP1_p2]
        by_cases hlt : d < p + q + 1
        · apply hadjX d hd hlt (SSet.stdSimplex.objEquiv.symm θ)
          intro z hz
          have hz_lt : z.1 < p + 2 := by dsimp at hz; omega
          have hz_mem : (⟨z.1, by omega⟩ : Fin (p + q + 4)) ∈ Set.range φ :=
            hadj ⟨z.1, by omega⟩ (by dsimp [j0] at hz ⊢; omega)
          obtain ⟨t, ht⟩ := hz_mem
          refine ⟨t, ?_⟩
          have h1 := congrArg (fun u => u.toOrderHom t) (hψ.trans (by rw [← hθ]))
          change φ t = ((θ ≫ SimplexCategory.δ ⟨p + 2, by omega⟩ ≫
            SimplexCategory.δ i).toOrderHom t) at h1
          have h2 : ((θ ≫ SimplexCategory.δ ⟨p + 2, by omega⟩ ≫
              SimplexCategory.δ i).toOrderHom t).1 = z.1 := by rw [← h1, ht]
          simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
            δ_val] at h2
          apply Fin.ext; change (θ.toOrderHom t).1 = z.1; split_ifs at h2 <;> omega
        · by_cases hinj : Function.Injective θ.toOrderHom
          · have heq_d : d = p + q + 1 := by
              have := Fintype.card_le_of_injective _ hinj; simp at this; omega
            subst heq_d
            rw [eq_id_of_injective_endo θ hinj]; simpa using hσ
          · exact degX d hd (map_mem_degenerate_of_not_injective θ hinj σ)
    · dsimp only [deg2]
      rw [δ_eq_map, σ_eq_map, σ_eq_map, map_map, map_map, map_map, ← hψ]
      let m2 : ⦋p + q + 3⦌ ⟶ ⦋p + q + 1⦌ :=
        SimplexCategory.σ ⟨p + 2, by omega⟩ ≫ SimplexCategory.σ ⟨p + 1, by omega⟩
      have hm2_eq : (SSet.stdSimplex.objEquiv φ ≫ SimplexCategory.σ ⟨p + 2, by omega⟩) ≫
          SimplexCategory.σ ⟨p + 1, by omega⟩ = SSet.stdSimplex.objEquiv φ ≫ m2 :=
        Category.assoc _ _ _
      rw [hm2_eq]
      by_cases hp2_mem : (⟨p + 2, by omega⟩ : Fin (p + q + 4)) ∈ Set.range φ
      · have hni := not_injective_comp_of_collapse (SSet.stdSimplex.objEquiv φ) m2
          (show (⟨p + 1, by omega⟩ : Fin (p + q + 4)) ≠ ⟨p + 2, by omega⟩ by
            intro h; have := congrArg Fin.val h; dsimp at this; omega)
          hp1_mem hp2_mem
          (by apply Fin.ext; simp [m2, σ_val])
        exact degX d hd (map_mem_degenerate_of_not_injective _ hni σ)
      · by_cases hp3_mem : (⟨p + 3, by omega⟩ : Fin (p + q + 4)) ∈ Set.range φ
        · have hni := not_injective_comp_of_collapse (SSet.stdSimplex.objEquiv φ) m2
            (show (⟨p + 1, by omega⟩ : Fin (p + q + 4)) ≠ ⟨p + 3, by omega⟩ by
              intro h; have := congrArg Fin.val h; dsimp at this; omega)
            hp1_mem hp3_mem
            (by apply Fin.ext; simp [m2, σ_val])
          exact degX d hd (map_mem_degenerate_of_not_injective _ hni σ)
        · obtain ⟨ψ1, hψ1⟩ := factor_through_δ ⟨p + 3, by omega⟩
            (SSet.stdSimplex.objEquiv φ) hp3_mem
          have hp2_not : (⟨p + 2, by omega⟩ : Fin (p + q + 3)) ∉ Set.range ψ1.toOrderHom := by
            intro ⟨t, ht⟩
            apply hp2_mem
            refine ⟨t, ?_⟩
            have h1 := congrArg (fun u => u.toOrderHom t) hψ1
            change (SimplexCategory.δ ⟨p + 3, by omega⟩).toOrderHom (ψ1.toOrderHom t) = φ t at h1
            rw [← h1, ht]; apply Fin.ext; simp [δ_val]
          obtain ⟨θ, hθ⟩ := factor_through_δ ⟨p + 2, by omega⟩ ψ1 hp2_not
          have hcomp : SSet.stdSimplex.objEquiv φ ≫ m2 = θ := by
            rw [← hψ1, ← hθ, Category.assoc, Category.assoc]
            have hid : SimplexCategory.δ ⟨p + 2, by omega⟩ ≫
                (SimplexCategory.δ ⟨p + 3, by omega⟩ ≫ m2) = 𝟙 ⦋p + q + 1⦌ :=
              hom_ext_fun fun t => by
                apply Fin.ext
                simp only [m2, SimplexCategory.comp_toOrderHom, OrderHom.comp_coe,
                  Function.comp_apply, δ_val, σ_val, SimplexCategory.id_toOrderHom, OrderHom.id_coe,
                  id_eq]
                split_ifs <;> omega
            rw [hid, Category.comp_id]
          rw [hcomp]
          by_cases hlt : d < p + q + 1
          · apply hadjX d hd hlt (SSet.stdSimplex.objEquiv.symm θ)
            intro z hz
            have hz_lt : z.1 < p + 2 := by dsimp at hz; omega
            have hz_mem : (⟨z.1, by omega⟩ : Fin (p + q + 4)) ∈ Set.range φ :=
              hadj ⟨z.1, by omega⟩ (by dsimp [j0] at hz ⊢; omega)
            obtain ⟨t, ht⟩ := hz_mem
            refine ⟨t, ?_⟩
            have h1 := congrArg (fun u => u.toOrderHom t) (hψ1.symm.trans (by rw [← hθ]))
            have h2 : (((θ ≫ SimplexCategory.δ ⟨p + 2, by omega⟩) ≫
                SimplexCategory.δ ⟨p + 3, by omega⟩).toOrderHom t).1 = z.1 := by
              change φ t = (((θ ≫ SimplexCategory.δ ⟨p + 2, by omega⟩) ≫
                SimplexCategory.δ ⟨p + 3, by omega⟩).toOrderHom t) at h1
              rw [← h1, ht]
            simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
              δ_val] at h2
            apply Fin.ext; change (θ.toOrderHom t).1 = z.1; split_ifs at h2 <;> omega
          · by_cases hinj : Function.Injective θ.toOrderHom
            · have heq_d : d = p + q + 1 := by
                have := Fintype.card_le_of_injective _ hinj; simp at this; omega
              subst heq_d
              rw [eq_id_of_injective_endo θ hinj]; simpa using hσ
            · exact degX d hd (map_mem_degenerate_of_not_injective θ hinj σ)
  obtain ⟨W1, hW1_thin, hW1_faces⟩ := horn_fill_simplex (m := p + q + 1) hX j0 faces hcompat hadm
  have hQ1_thin : S.δ j0 W1 ∈ thinX (p + q + 2) (by omega) := by
    apply thinness_ext_simplex hX (by omega) j0 W1
    · intro d hd φ hφ
      by_cases hlt : d < p + q + 3
      · have hcard1 : (Finset.univ.image (φ : Fin (d + 1) → Fin (p + q + 4))).card ≤ d + 1 :=
          Finset.card_image_le.trans (by simp)
        have hcard : (Finset.univ.image (φ : Fin (d + 1) → Fin (p + q + 4))).card <
            (Finset.univ : Finset (Fin (p + q + 4))).card :=
          hcard1.trans_lt (by rw [Finset.card_fin]; omega)
        obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
        have hi_not : i ∉ Set.range (SSet.stdSimplex.objEquiv φ).toOrderHom :=
          fun ⟨t, ht⟩ => hi (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, ht⟩)
        have hij : i ≠ j0 := by rintro rfl; exact hi_not (hφ j0 ⟨by omega, by omega⟩)
        obtain ⟨ψ, hψ⟩ := factor_through_δ i (SSet.stdSimplex.objEquiv φ) hi_not
        rw [← hψ, ← map_map, ← δ_eq_map, hW1_faces i hij]
        exact hadm d hd φ hφ i hij ψ hψ.symm
      · by_cases hinj : Function.Injective (SSet.stdSimplex.objEquiv φ).toOrderHom
        · have heq_d : d = p + q + 3 := by
            have := Fintype.card_le_of_injective _ hinj; simp at this; omega
          subst heq_d
          rw [eq_id_of_injective_endo (SSet.stdSimplex.objEquiv φ) hinj]
          simpa using hW1_thin
        · exact degX d hd (map_mem_degenerate_of_not_injective _ hinj W1)
    · intro i hi
      rw [hW1_faces i hi]
      dsimp only [faces]
      split_ifs with hi3 hi1
      · exact hP1_thin
      · exact hP2_thin
      · dsimp only [deg2]
        rw [δ_eq_map, σ_eq_map, σ_eq_map, map_map, map_map]
        exact degX (p + q + 2) (by omega)
          (map_mem_degenerate_of_not_injective _ (not_injective_of_lt _ (by omega)) σ)
  refine ⟨S.δ j0 W1, hQ1_thin, ?_, ?_, ?_, ?_⟩
  · have hlt : j0 < ⟨p + 3, by omega⟩ := by change p < p + 3; omega
    have h1 := δ_δ_of_lt hlt W1
    have hbp : (⟨p + 3, by omega⟩ : Fin (p + q + 4)).pred (Fin.ne_zero_of_lt hlt) =
        ⟨p + 2, by omega⟩ := Fin.ext (by simp)
    have hap : j0.castPred (Fin.ne_last_of_lt hlt) = ⟨p, by omega⟩ := Fin.ext rfl
    rw [hbp, hap] at h1
    rw [h1, hW1_faces ⟨p + 3, by omega⟩
      (fun h => by have := congrArg Fin.val h; dsimp [j0] at this; omega)]
    simp [faces]
  · have hlt : j0 < ⟨p + 2, by omega⟩ := by change p < p + 2; omega
    have h1 := δ_δ_of_lt hlt W1
    have hbp : (⟨p + 2, by omega⟩ : Fin (p + q + 4)).pred (Fin.ne_zero_of_lt hlt) =
        ⟨p + 1, by omega⟩ := Fin.ext (by simp)
    have hap : j0.castPred (Fin.ne_last_of_lt hlt) = ⟨p, by omega⟩ := Fin.ext rfl
    rw [hbp, hap] at h1
    rw [h1, hW1_faces ⟨p + 2, by omega⟩
      (fun h => by have := congrArg Fin.val h; dsimp [j0] at this; omega)]
    dsimp only [faces]
    rw [if_neg (by omega), if_neg (by omega), hdeg2_p2]
    rw [δ_eq_map, σ_eq_map, map_map, σ_eq_map, δ_eq_map, map_map]
    apply map_eq_of_fun; intro t; apply Fin.ext
    simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
      δ_val, σ_val]
    split_ifs <;> omega
  · have hlt : j0 < ⟨p + 1, by omega⟩ := by change p < p + 1; omega
    have h1 := δ_δ_of_lt hlt W1
    have hbp : (⟨p + 1, by omega⟩ : Fin (p + q + 4)).pred (Fin.ne_zero_of_lt hlt) =
        ⟨p, by omega⟩ := Fin.ext (by simp)
    have hap : j0.castPred (Fin.ne_last_of_lt hlt) = ⟨p, by omega⟩ := Fin.ext rfl
    rw [hbp, hap] at h1
    rw [h1, hW1_faces ⟨p + 1, by omega⟩
      (fun h => by have := congrArg Fin.val h; dsimp [j0] at this; omega)]
    simp [faces]
  · intro i hi0 hi1 hi2
    by_cases hilt : i.1 < p
    · have hlt : (⟨i.1, by omega⟩ : Fin (p + q + 4)) < j0 := hilt
      have h1 := δ_δ_of_lt hlt W1
      have h2 := δ_δ_of_lt hlt deg2
      have hbp : j0.pred (Fin.ne_zero_of_lt hlt) = ⟨p - 1, by omega⟩ := Fin.ext (by simp [j0])
      have hap : (⟨i.1, by omega⟩ : Fin (p + q + 4)).castPred (Fin.ne_last_of_lt hlt) = i :=
        Fin.ext rfl
      rw [hbp, hap] at h1 h2
      rw [← h1, ← h2, hW1_faces ⟨i.1, by omega⟩
        (fun h => by have := congrArg Fin.val h; dsimp [j0] at this; omega)]
      dsimp only [faces]; rw [if_neg (by omega), if_neg (by omega)]
    · have higt : p + 2 < i.1 := by omega
      have hlt : j0 < ⟨i.1 + 1, by omega⟩ := by change p < i.1 + 1; omega
      have h1 := δ_δ_of_lt hlt W1
      have h2 := δ_δ_of_lt hlt deg2
      have hbp : (⟨i.1 + 1, by omega⟩ : Fin (p + q + 4)).pred (Fin.ne_zero_of_lt hlt) = i :=
        Fin.ext (by simp)
      have hap : j0.castPred (Fin.ne_last_of_lt hlt) = ⟨p, by omega⟩ := Fin.ext rfl
      rw [hbp, hap] at h1 h2
      rw [h1, h2, hW1_faces ⟨i.1 + 1, by omega⟩
        (fun h => by have := congrArg Fin.val h; dsimp [j0] at this; omega)]
      dsimp only [faces]; rw [if_neg (by omega), if_neg (by omega)]

/-- Collapsing map `⦋p + q + 2⦌ ⟶ ⦋p + q + 1⦌` sending `{p, p+1, p+2}` to `p+1`. -/
def mQHom (p q : ℕ) : ⦋p + q + 2⦌ ⟶ ⦋p + q + 1⦌ :=
  SimplexCategory.δ ⟨p, by omega⟩ ≫ SimplexCategory.σ ⟨p + 2, by omega⟩ ≫
    SimplexCategory.σ ⟨p + 1, by omega⟩

lemma mQHom_val (p q : ℕ) (t : Fin (p + q + 3)) :
    ((mQHom p q).toOrderHom t).1 =
      if t.1 < p then t.1 else if t.1 ≤ p + 2 then p + 1 else t.1 - 1 := by
  simp only [mQHom, SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
    δ_val, σ_val]
  split_ifs <;> omega

/-- Collapsing map `⦋p + q + 3⦌ ⟶ ⦋p + q + 1⦌` sending `{p, p+1, p+2, p+3}` to `p+1`. -/
def m3Hom (p q : ℕ) : ⦋p + q + 3⦌ ⟶ ⦋p + q + 1⦌ :=
  SimplexCategory.σ ⟨p + 2, by omega⟩ ≫ mQHom p q

lemma m3Hom_val (p q : ℕ) (t : Fin (p + q + 4)) :
    ((m3Hom p q).toOrderHom t).1 =
      if t.1 < p then t.1 else if t.1 ≤ p + 3 then p + 1 else t.1 - 2 := by
  simp only [m3Hom, SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
    mQHom_val, σ_val]
  split_ifs <;> omega

lemma degQ_eq_map_mQHom {S : SSet.{0}} {p q : ℕ} (u : S _⦋p + q + 1⦌) :
    S.δ ⟨p, by omega⟩ (S.σ ⟨p + 2, by omega⟩ (S.σ ⟨p + 1, by omega⟩ u)) =
      S.map (mQHom p q).op u := by
  rw [δ_eq_map, σ_eq_map, σ_eq_map, map_map, map_map]
  simp [mQHom, Category.assoc]

lemma δ_mQHom_eq_of_δ_eq {S : SSet.{0}} {p q : ℕ} (hp : 1 ≤ p)
    (σ τ : S _⦋p + q + 1⦌)
    (hδ : ∀ i : Fin (p + q + 2), i ≠ ⟨p, by omega⟩ → S.δ i σ = S.δ i τ)
    (i : Fin (p + q + 3)) (hi0 : i.1 ≠ p) (hi1 : i.1 ≠ p + 1) (hi2 : i.1 ≠ p + 2) :
    S.δ i (S.map (mQHom p q).op τ) = S.δ i (S.map (mQHom p q).op σ) := by
  by_cases hilt : i.1 < p
  · let g : ⦋p + q + 1⦌ ⟶ ⦋p + q⦌ :=
      SimplexCategory.δ ⟨p - 1, by omega⟩ ≫ SimplexCategory.σ ⟨p + 1, by omega⟩ ≫
        SimplexCategory.σ ⟨p, by omega⟩
    have hstep : ∀ u : S _⦋p + q + 1⦌,
        S.δ i (S.map (mQHom p q).op u) = S.map g.op (S.δ ⟨i.1, by omega⟩ u) := fun u => by
      rw [δ_eq_map, map_map, δ_eq_map, map_map]
      apply map_eq_of_fun; intro t; apply Fin.ext
      simp only [g, SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
        mQHom_val, δ_val, σ_val]
      split_ifs <;> omega
    rw [hstep τ, hstep σ, hδ ⟨i.1, by omega⟩
      (fun h => by have := congrArg Fin.val h; dsimp at this; omega)]
  · have higt : p + 2 < i.1 := by omega
    let g : ⦋p + q + 1⦌ ⟶ ⦋p + q⦌ :=
      SimplexCategory.δ ⟨p, by omega⟩ ≫ SimplexCategory.σ ⟨p + 2, by omega⟩ ≫
        SimplexCategory.σ ⟨p + 1, by omega⟩
    have hstep : ∀ u : S _⦋p + q + 1⦌,
        S.δ i (S.map (mQHom p q).op u) = S.map g.op (S.δ ⟨i.1 - 1, by omega⟩ u) := fun u => by
      rw [δ_eq_map, map_map, δ_eq_map, map_map]
      apply map_eq_of_fun; intro t; apply Fin.ext
      simp only [g, SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
        mQHom_val, δ_val, σ_val]
      split_ifs <;> omega
    rw [hstep τ, hstep σ, hδ ⟨i.1 - 1, by omega⟩
      (fun h => by have := congrArg Fin.val h; dsimp at this; omega)]

lemma δ_σ_K1_eq_mQHom {S : SSet.{0}} {p q : ℕ} (hp : 1 ≤ p)
    (σ : S _⦋p + q + 1⦌) (P1 : S _⦋p + q + 2⦌)
    (hP1_other : ∀ i : Fin (p + q + 3), i.1 ≠ p → i.1 ≠ p + 1 →
      S.δ i P1 = S.δ i (S.σ ⟨p + 1, by omega⟩ σ))
    (i : Fin (p + q + 3)) (hi0 : i.1 ≠ p) (hi1 : i.1 ≠ p + 1) (hi2 : i.1 ≠ p + 2) :
    S.δ i (S.σ ⟨p + 1, by omega⟩ (S.δ ⟨p, by omega⟩ P1)) = S.δ i (S.map (mQHom p q).op σ) := by
  by_cases hilt : i.1 < p
  · have h1 : S.δ i (S.σ ⟨p + 1, by omega⟩ (S.δ ⟨p, by omega⟩ P1)) =
        S.σ ⟨p, by omega⟩ (S.δ ⟨i.1, by omega⟩ (S.δ ⟨p, by omega⟩ P1)) := by
      generalize S.δ ⟨p, by omega⟩ P1 = x
      rw [δ_eq_map, σ_eq_map, map_map, σ_eq_map, δ_eq_map, map_map]
      apply map_eq_of_fun; intro t; apply Fin.ext
      simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
        δ_val, σ_val]
      split_ifs <;> omega
    have hlt : (⟨i.1, by omega⟩ : Fin (p + q + 3)) < ⟨p, by omega⟩ := hilt
    have h2 := δ_δ_of_lt hlt P1
    have hbp : (⟨p, by omega⟩ : Fin (p + q + 3)).pred (Fin.ne_zero_of_lt hlt) =
        ⟨p - 1, by omega⟩ := Fin.ext (by simp)
    have hap : (⟨i.1, by omega⟩ : Fin (p + q + 3)).castPred (Fin.ne_last_of_lt hlt) =
        ⟨i.1, by omega⟩ := Fin.ext rfl
    rw [hbp, hap] at h2
    rw [h1, ← h2, hP1_other ⟨i.1, by omega⟩ (by omega) (by omega)]
    rw [σ_eq_map, δ_eq_map, δ_eq_map, σ_eq_map, map_map, map_map, map_map, δ_eq_map, map_map]
    apply map_eq_of_fun; intro t; apply Fin.ext
    simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
      mQHom_val, δ_val, σ_val]
    split_ifs <;> omega
  · have higt : p + 2 < i.1 := by omega
    have h1 : S.δ i (S.σ ⟨p + 1, by omega⟩ (S.δ ⟨p, by omega⟩ P1)) =
        S.σ ⟨p + 1, by omega⟩ (S.δ ⟨i.1 - 1, by omega⟩ (S.δ ⟨p, by omega⟩ P1)) := by
      generalize S.δ ⟨p, by omega⟩ P1 = x
      rw [δ_eq_map, σ_eq_map, map_map, σ_eq_map, δ_eq_map, map_map]
      apply map_eq_of_fun; intro t; apply Fin.ext
      simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
        δ_val, σ_val]
      split_ifs <;> omega
    have hlt : (⟨p, by omega⟩ : Fin (p + q + 3)) < ⟨i.1, by omega⟩ := by change p < i.1; omega
    have h2 := δ_δ_of_lt hlt P1
    have hbp : (⟨i.1, by omega⟩ : Fin (p + q + 3)).pred (Fin.ne_zero_of_lt hlt) =
        ⟨i.1 - 1, by omega⟩ := Fin.ext (by simp)
    have hap : (⟨p, by omega⟩ : Fin (p + q + 3)).castPred (Fin.ne_last_of_lt hlt) =
        ⟨p, by omega⟩ := Fin.ext rfl
    rw [hbp, hap] at h2
    rw [h1, h2, hP1_other i hi0 hi1]
    rw [σ_eq_map, δ_eq_map, δ_eq_map, σ_eq_map, map_map, map_map, map_map, δ_eq_map, map_map]
    apply map_eq_of_fun; intro t; apply Fin.ext
    simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
      mQHom_val, δ_val, σ_val]
    split_ifs <;> omega

/-- Step 7a of `comp_step_one_side`: construct `R` in `Y` filling `Λ[p+q+3, p+1]` and extend
thinness to `d_{p+1} R`. -/
lemma build_R_in_Y {n p q : ℕ} {S : SSet.{0}}
    {thinY : ∀ (m : ℕ), 1 ≤ m → Set (S _⦋m⦌)}
    {degY : ∀ (m : ℕ) (hm : 1 ≤ m), S.degenerate m ⊆ thinY m hm}
    (hY : IsSatComplicialSet n ⟨S, thinY, degY⟩) (hp : 1 ≤ p)
    (σ τ : S _⦋p + q + 1⦌)
    (hδ : ∀ i : Fin (p + q + 2), i ≠ ⟨p, by omega⟩ → S.δ i σ = S.δ i τ)
    (P1 P2 Q1 Q2 : S _⦋p + q + 2⦌)
    (hQ1_Y : Q1 ∈ thinY (p + q + 2) (by omega))
    (hQ2_Y : Q2 ∈ thinY (p + q + 2) (by omega))
    (hP1_p1 : S.δ ⟨p + 1, by omega⟩ P1 = τ)
    (hP1_other : ∀ i : Fin (p + q + 3), i.1 ≠ p → i.1 ≠ p + 1 →
      S.δ i P1 = S.δ i (S.σ ⟨p + 1, by omega⟩ σ))
    (hQ1_p2 : S.δ ⟨p + 2, by omega⟩ Q1 = S.δ ⟨p, by omega⟩ P1)
    (hQ1_p0 : S.δ ⟨p, by omega⟩ Q1 = S.δ ⟨p, by omega⟩ P2)
    (hQ1_other : ∀ i : Fin (p + q + 3), i.1 ≠ p → i.1 ≠ p + 1 → i.1 ≠ p + 2 →
      S.δ i Q1 = S.δ i (S.map (mQHom p q).op σ))
    (hQ2_p2 : S.δ ⟨p + 2, by omega⟩ Q2 = S.δ ⟨p, by omega⟩ P2)
    (hQ2_p1 : S.δ ⟨p + 1, by omega⟩ Q2 = S.σ ⟨p, by omega⟩ (S.δ ⟨p, by omega⟩ τ))
    (hQ2_other : ∀ i : Fin (p + q + 3), i.1 ≠ p → i.1 ≠ p + 1 → i.1 ≠ p + 2 →
      S.δ i Q2 = S.δ i (S.map (mQHom p q).op τ))
    (hdeg_Q1 : ∀ (d : ℕ), 1 ≤ d → d < p + q + 2 →
      ∀ (φ : (Δ[p + q + 2] : SSet.{0}) _⦋d⦌),
      ContainsAdj ⟨p + 1, by omega⟩ φ →
      S.map (SSet.stdSimplex.objEquiv φ).op Q1 ∈ S.degenerate d) :
    ∃ R : S _⦋p + q + 3⦌,
      R ∈ thinY (p + q + 3) (by omega) ∧
      S.δ ⟨p + 1, by omega⟩ R ∈ thinY (p + q + 2) (by omega) ∧
      S.δ ⟨p + 3, by omega⟩ R = Q1 ∧
      S.δ ⟨p + 2, by omega⟩ R = S.σ ⟨p + 1, by omega⟩ (S.δ ⟨p, by omega⟩ P1) ∧
      S.δ ⟨p, by omega⟩ R = Q2 ∧
      ∀ i : Fin (p + q + 4), i.1 ≠ p → i.1 ≠ p + 1 → i.1 ≠ p + 2 → i.1 ≠ p + 3 →
        S.δ i R = S.δ i (S.map (m3Hom p q).op σ) := by
  let K1 : S _⦋p + q + 1⦌ := S.δ ⟨p, by omega⟩ P1
  let deg3 : S _⦋p + q + 3⦌ := S.map (m3Hom p q).op σ
  have hdeg3_faces_eq : ∀ r : Fin (p + q + 4), p ≤ r.1 → r.1 ≤ p + 3 →
      S.δ r deg3 = S.map (mQHom p q).op σ := by
    intro r hr1 hr2
    dsimp only [deg3]
    rw [δ_eq_map, map_map]
    apply map_eq_of_fun; intro t; apply Fin.ext
    simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
      m3Hom_val, mQHom_val, δ_val]
    split_ifs <;> omega
  have hQ2_eq_degQ : ∀ i : Fin (p + q + 3), i.1 ≠ p → i.1 ≠ p + 1 → i.1 ≠ p + 2 →
      S.δ i Q2 = S.δ i (S.map (mQHom p q).op σ) := fun i hi0 hi1 hi2 =>
    (hQ2_other i hi0 hi1 hi2).trans (δ_mQHom_eq_of_δ_eq hp σ τ hδ i hi0 hi1 hi2)
  have hσK1_eq_degQ : ∀ i : Fin (p + q + 3), i.1 ≠ p → i.1 ≠ p + 1 → i.1 ≠ p + 2 →
      S.δ i (S.σ ⟨p + 1, by omega⟩ K1) = S.δ i (S.map (mQHom p q).op σ) :=
    δ_σ_K1_eq_mQHom hp σ P1 hP1_other
  have hδp_K1 : S.δ ⟨p, by omega⟩ K1 = S.δ ⟨p, by omega⟩ τ := by
    have hlt : (⟨p, by omega⟩ : Fin (p + q + 3)) < ⟨p + 1, by omega⟩ := by change p < p + 1; omega
    have h1 := δ_δ_of_lt hlt P1
    have hbp : (⟨p + 1, by omega⟩ : Fin (p + q + 3)).pred (Fin.ne_zero_of_lt hlt) =
        ⟨p, by omega⟩ := Fin.ext (by simp)
    have hap : (⟨p, by omega⟩ : Fin (p + q + 3)).castPred (Fin.ne_last_of_lt hlt) =
        ⟨p, by omega⟩ := Fin.ext rfl
    rw [hbp, hap] at h1
    dsimp only [K1]
    rw [h1, hP1_p1]
  let j1' : Fin (p + q + 4) := ⟨p + 1, by omega⟩
  let facesR : ∀ i : Fin (p + q + 4), i ≠ j1' → S _⦋p + q + 2⦌ := fun i _ =>
    if i.1 = p + 3 then Q1
    else if i.1 = p + 2 then S.σ ⟨p + 1, by omega⟩ K1
    else if i.1 = p then Q2
    else S.δ i deg3
  have hcompatR : ∀ (a b : Fin (p + q + 4)) (ha : a ≠ j1') (hb : b ≠ j1') (hab : a < b),
      S.δ (b.pred (Fin.ne_zero_of_lt hab)) (facesR a ha) =
      S.δ (a.castPred (Fin.ne_last_of_lt hab)) (facesR b hb) := by
    intro a b ha hb hab
    have hab' : a.1 < b.1 := hab
    have ha1 : a.1 ≠ p + 1 := fun h => ha (Fin.ext h)
    have hb1 : b.1 ≠ p + 1 := fun h => hb (Fin.ext h)
    dsimp only [facesR]
    by_cases ha3 : a.1 = p + 3
    · rw [if_pos ha3, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      have hbp0 : (b.pred (Fin.ne_zero_of_lt hab)).1 ≠ p := by simp; omega
      have hbp1 : (b.pred (Fin.ne_zero_of_lt hab)).1 ≠ p + 1 := by simp; omega
      have hbp2 : (b.pred (Fin.ne_zero_of_lt hab)).1 ≠ p + 2 := by simp; omega
      rw [hQ1_other _ hbp0 hbp1 hbp2, ← hdeg3_faces_eq a (by omega) (by omega)]
      exact δ_δ_of_lt hab deg3
    · rw [if_neg ha3]
      by_cases ha2 : a.1 = p + 2
      · rw [if_pos ha2]
        by_cases hb3 : b.1 = p + 3
        · rw [if_pos hb3]
          have hbp_eq : b.pred (Fin.ne_zero_of_lt hab) = ⟨p + 2, by omega⟩ :=
            Fin.ext (by simp; omega)
          have hap_eq : a.castPred (Fin.ne_last_of_lt hab) = ⟨p + 2, by omega⟩ :=
            Fin.ext (by simp; omega)
          rw [hbp_eq, hap_eq, hQ1_p2]
          exact δ_σ_eq_succ ⟨p + 2, by omega⟩ ⟨p + 1, by omega⟩ rfl K1
        · rw [if_neg hb3, if_neg (by omega), if_neg (by omega)]
          have hbp0 : (b.pred (Fin.ne_zero_of_lt hab)).1 ≠ p := by simp; omega
          have hbp1 : (b.pred (Fin.ne_zero_of_lt hab)).1 ≠ p + 1 := by simp; omega
          have hbp2 : (b.pred (Fin.ne_zero_of_lt hab)).1 ≠ p + 2 := by simp; omega
          rw [hσK1_eq_degQ _ hbp0 hbp1 hbp2, ← hdeg3_faces_eq a (by omega) (by omega)]
          exact δ_δ_of_lt hab deg3
      · rw [if_neg ha2]
        by_cases ha0 : a.1 = p
        · rw [if_pos ha0]
          by_cases hb3 : b.1 = p + 3
          · rw [if_pos hb3]
            have hbp_eq : b.pred (Fin.ne_zero_of_lt hab) = ⟨p + 2, by omega⟩ :=
              Fin.ext (by simp; omega)
            have hap_eq : a.castPred (Fin.ne_last_of_lt hab) = ⟨p, by omega⟩ :=
              Fin.ext (by simp; omega)
            rw [hbp_eq, hap_eq, hQ2_p2, hQ1_p0]
          · rw [if_neg hb3]
            by_cases hb2 : b.1 = p + 2
            · rw [if_pos hb2]
              have hbp_eq : b.pred (Fin.ne_zero_of_lt hab) = ⟨p + 1, by omega⟩ :=
                Fin.ext (by simp; omega)
              have hap_eq : a.castPred (Fin.ne_last_of_lt hab) = ⟨p, by omega⟩ :=
                Fin.ext (by simp; omega)
              rw [hbp_eq, hap_eq, hQ2_p1, ← hδp_K1]
              rw [δ_eq_map, σ_eq_map, map_map, σ_eq_map, δ_eq_map, map_map]
              apply map_eq_of_fun; intro t; apply Fin.ext
              simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
                δ_val, σ_val]
              split_ifs <;> omega
            · rw [if_neg hb2, if_neg (by omega)]
              have hbp0 : (b.pred (Fin.ne_zero_of_lt hab)).1 ≠ p := by simp; omega
              have hbp1 : (b.pred (Fin.ne_zero_of_lt hab)).1 ≠ p + 1 := by simp; omega
              have hbp2 : (b.pred (Fin.ne_zero_of_lt hab)).1 ≠ p + 2 := by simp; omega
              rw [hQ2_eq_degQ _ hbp0 hbp1 hbp2, ← hdeg3_faces_eq a (by omega) (by omega)]
              exact δ_δ_of_lt hab deg3
        · rw [if_neg ha0]
          by_cases hb3 : b.1 = p + 3
          · rw [if_pos hb3]
            have hap0 : (a.castPred (Fin.ne_last_of_lt hab)).1 ≠ p := by simp; omega
            have hap1 : (a.castPred (Fin.ne_last_of_lt hab)).1 ≠ p + 1 := by simp; omega
            have hap2 : (a.castPred (Fin.ne_last_of_lt hab)).1 ≠ p + 2 := by simp; omega
            rw [hQ1_other _ hap0 hap1 hap2, ← hdeg3_faces_eq b (by omega) (by omega)]
            exact δ_δ_of_lt hab deg3
          · rw [if_neg hb3]
            by_cases hb2 : b.1 = p + 2
            · rw [if_pos hb2]
              have hap0 : (a.castPred (Fin.ne_last_of_lt hab)).1 ≠ p := by simp; omega
              have hap1 : (a.castPred (Fin.ne_last_of_lt hab)).1 ≠ p + 1 := by simp; omega
              have hap2 : (a.castPred (Fin.ne_last_of_lt hab)).1 ≠ p + 2 := by simp; omega
              rw [hσK1_eq_degQ _ hap0 hap1 hap2, ← hdeg3_faces_eq b (by omega) (by omega)]
              exact δ_δ_of_lt hab deg3
            · rw [if_neg hb2]
              by_cases hb0 : b.1 = p
              · rw [if_pos hb0]
                have hap0 : (a.castPred (Fin.ne_last_of_lt hab)).1 ≠ p := by simp; omega
                have hap1 : (a.castPred (Fin.ne_last_of_lt hab)).1 ≠ p + 1 := by simp; omega
                have hap2 : (a.castPred (Fin.ne_last_of_lt hab)).1 ≠ p + 2 := by simp; omega
                rw [hQ2_eq_degQ _ hap0 hap1 hap2, ← hdeg3_faces_eq b (by omega) (by omega)]
                exact δ_δ_of_lt hab deg3
              · rw [if_neg hb0]
                exact δ_δ_of_lt hab deg3
  have hadmR : ∀ (d : ℕ) (hd : 1 ≤ d) (φ : (Δ[p + q + 3] : SSet.{0}) _⦋d⦌),
      ContainsAdj j1' φ →
      ∀ (i : Fin (p + q + 4)) (hi : i ≠ j1') (ψ : ⦋d⦌ ⟶ ⦋p + q + 2⦌),
        SSet.stdSimplex.objEquiv φ = ψ ≫ SimplexCategory.δ i →
        S.map ψ.op (facesR i hi) ∈ thinY d hd := by
    intro d hd φ hφ i hi ψ hψ
    have hnot_miss : ∀ v : Fin (p + q + 4), p ≤ v.1 → v.1 ≤ p + 2 → i ≠ v := by
      intro v hv1 hv2 heq
      subst heq
      obtain ⟨t, ht⟩ := hφ i (by dsimp [j1']; omega)
      have h1 := congrArg (fun u => u.toOrderHom t) hψ
      change φ t = i.succAbove (ψ.toOrderHom t) at h1
      rw [ht] at h1
      exact Fin.succAbove_ne i (ψ.toOrderHom t) h1.symm
    have hi0 : i.1 ≠ p := fun h => hnot_miss ⟨p, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      (Fin.ext h)
    have hi2 : i.1 ≠ p + 2 := fun h => hnot_miss ⟨p + 2, by omega⟩ (by dsimp; omega)
      (by dsimp; omega) (Fin.ext h)
    dsimp only [facesR]
    split_ifs with hi3
    · by_cases hlt : d < p + q + 2
      · apply degY d hd
        apply hdeg_Q1 d hd hlt (SSet.stdSimplex.objEquiv.symm ψ)
        intro z hz
        have hz_lt : z.1 ≤ p + 2 := by dsimp at hz; omega
        have hz_mem : (⟨z.1, by omega⟩ : Fin (p + q + 4)) ∈ Set.range φ :=
          hφ ⟨z.1, by omega⟩ (by dsimp [j1'] at hz ⊢; omega)
        obtain ⟨t, ht⟩ := hz_mem
        refine ⟨t, ?_⟩
        have h1 := congrArg (fun u => u.toOrderHom t) hψ
        change φ t = i.succAbove (ψ.toOrderHom t) at h1
        rw [ht] at h1
        have h2 : ((SimplexCategory.δ i).toOrderHom (ψ.toOrderHom t)).1 = z.1 :=
          congrArg Fin.val h1.symm
        rw [δ_val] at h2
        apply Fin.ext; change (ψ.toOrderHom t).1 = z.1; split_ifs at h2 <;> omega
      · by_cases hinj : Function.Injective ψ.toOrderHom
        · have heq_d : d = p + q + 2 := by
            have := Fintype.card_le_of_injective _ hinj; simp at this; omega
          subst heq_d
          rw [eq_id_of_injective_endo ψ hinj]; simpa using hQ1_Y
        · exact degY d hd (map_mem_degenerate_of_not_injective ψ hinj Q1)
    · dsimp only [deg3]
      rw [δ_eq_map, map_map, map_map, ← hψ]
      have hni := not_injective_comp_of_collapse (SSet.stdSimplex.objEquiv φ) (m3Hom p q)
        (show (⟨p, by omega⟩ : Fin (p + q + 4)) ≠ ⟨p + 1, by omega⟩ by
          intro h; have := congrArg Fin.val h; dsimp at this; omega)
        (hφ ⟨p, by omega⟩ (by dsimp [j1']; omega))
        (hφ ⟨p + 1, by omega⟩ (by dsimp [j1']; omega))
        (by apply Fin.ext; simp [m3Hom_val])
      exact degY d hd (map_mem_degenerate_of_not_injective _ hni σ)
  obtain ⟨R, hR_Y, hR_faces⟩ := horn_fill_simplex (m := p + q + 1) hY j1' facesR hcompatR hadmR
  have hR_p1_Y : S.δ j1' R ∈ thinY (p + q + 2) (by omega) := by
    apply thinness_ext_simplex hY (by omega) j1' R
    · intro d hd φ hφ
      by_cases hlt : d < p + q + 3
      · have hcard1 : (Finset.univ.image (φ : Fin (d + 1) → Fin (p + q + 4))).card ≤ d + 1 :=
          Finset.card_image_le.trans (by simp)
        have hcard : (Finset.univ.image (φ : Fin (d + 1) → Fin (p + q + 4))).card <
            (Finset.univ : Finset (Fin (p + q + 4))).card :=
          hcard1.trans_lt (by rw [Finset.card_fin]; omega)
        obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
        have hi_not : i ∉ Set.range (SSet.stdSimplex.objEquiv φ).toOrderHom :=
          fun ⟨t, ht⟩ => hi (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, ht⟩)
        have hij : i ≠ j1' := by rintro rfl; exact hi_not (hφ j1' ⟨by omega, by omega⟩)
        obtain ⟨ψ, hψ⟩ := factor_through_δ i (SSet.stdSimplex.objEquiv φ) hi_not
        rw [← hψ, ← map_map, ← δ_eq_map, hR_faces i hij]
        exact hadmR d hd φ hφ i hij ψ hψ.symm
      · by_cases hinj : Function.Injective (SSet.stdSimplex.objEquiv φ).toOrderHom
        · have heq_d : d = p + q + 3 := by
            have := Fintype.card_le_of_injective _ hinj; simp at this; omega
          subst heq_d
          rw [eq_id_of_injective_endo (SSet.stdSimplex.objEquiv φ) hinj]; simpa using hR_Y
        · exact degY d hd (map_mem_degenerate_of_not_injective _ hinj R)
    · intro i hi
      rw [hR_faces i hi]
      dsimp only [facesR]
      split_ifs
      · exact hQ1_Y
      · exact degY (p + q + 2) (by omega) (S.σ_mem_degenerate _ K1)
      · exact hQ2_Y
      · dsimp only [deg3]; rw [δ_eq_map, map_map]
        exact degY (p + q + 2) (by omega)
          (map_mem_degenerate_of_not_injective _ (not_injective_of_lt _ (by omega)) σ)
  refine ⟨R, hR_Y, hR_p1_Y, ?_, ?_, ?_, ?_⟩
  · have h := hR_faces ⟨p + 3, by omega⟩
      (fun h => by have := congrArg Fin.val h; dsimp [j1'] at this; omega)
    simpa [facesR] using h
  · have h := hR_faces ⟨p + 2, by omega⟩
      (fun h => by have := congrArg Fin.val h; dsimp [j1'] at this; omega)
    dsimp only [facesR] at h
    rw [if_neg (by omega), if_pos rfl] at h
    exact h
  · have h := hR_faces ⟨p, by omega⟩
      (fun h => by have := congrArg Fin.val h; dsimp [j1'] at this; omega)
    dsimp only [facesR] at h
    rw [if_neg (by omega), if_neg (by omega), if_pos rfl] at h
    exact h
  · intro i hi0 hi1 hi2 hi3
    have h := hR_faces i (fun h => hi1 (congrArg Fin.val h))
    dsimp only [facesR] at h
    rw [if_neg hi3, if_neg hi2, if_neg hi0] at h
    exact h

/-- Step 7b of `comp_step_one_side`: apply `(p, q)` saturation on `R` in `Y` to deduce
`S.δ p P2 ∈ thinY (p + q + 1)`. -/
lemma sat_get_K2 {n p q : ℕ} {S : SSet.{0}}
    {thinY : ∀ (m : ℕ), 1 ≤ m → Set (S _⦋m⦌)}
    {degY : ∀ (m : ℕ) (hm : 1 ≤ m), S.degenerate m ⊆ thinY m hm}
    (hY : IsSatComplicialSet n ⟨S, thinY, degY⟩)
    (σ τ : S _⦋p + q + 1⦌) (P1 P2 Q1 Q2 : S _⦋p + q + 2⦌) (R : S _⦋p + q + 3⦌)
    (hQ1_Y : Q1 ∈ thinY (p + q + 2) (by omega))
    (hQ2_Y : Q2 ∈ thinY (p + q + 2) (by omega))
    (hQ1_p1 : S.δ ⟨p + 1, by omega⟩ Q1 = S.σ ⟨p, by omega⟩ (S.δ ⟨p, by omega⟩ σ))
    (hQ1_p0 : S.δ ⟨p, by omega⟩ Q1 = S.δ ⟨p, by omega⟩ P2)
    (hQ2_p1 : S.δ ⟨p + 1, by omega⟩ Q2 = S.σ ⟨p, by omega⟩ (S.δ ⟨p, by omega⟩ τ))
    (hR_Y : R ∈ thinY (p + q + 3) (by omega))
    (hR_p1_Y : S.δ ⟨p + 1, by omega⟩ R ∈ thinY (p + q + 2) (by omega))
    (hR_p3 : S.δ ⟨p + 3, by omega⟩ R = Q1)
    (hR_p2 : S.δ ⟨p + 2, by omega⟩ R = S.σ ⟨p + 1, by omega⟩ (S.δ ⟨p, by omega⟩ P1))
    (hR_p0 : S.δ ⟨p, by omega⟩ R = Q2)
    (hR_other : ∀ i : Fin (p + q + 4), i.1 ≠ p → i.1 ≠ p + 1 → i.1 ≠ p + 2 → i.1 ≠ p + 3 →
      S.δ i R = S.δ i (S.map (m3Hom p q).op σ)) :
    S.δ ⟨p, by omega⟩ P2 ∈ thinY (p + q + 1) (by omega) := by
  have hR_src : ∀ (d : ℕ) (hd : 1 ≤ d) (φ : (Δ[p + q + 3] : SSet.{0}) _⦋d⦌),
      φ ∈ (satSrc p q).thin d hd →
      S.map (SSet.stdSimplex.objEquiv φ).op R ∈ thinY d hd := by
    intro d hd φ hφ
    rcases hφ with hdeg | hsat
    · exact thin_of_degenerate_stdSimplex (X := ⟨S, thinY, degY⟩) hd R φ hdeg
    · by_cases hinj : Function.Injective (φ : Fin (d + 1) → Fin (p + q + 4))
      · by_cases hmiss : ∃ i : Fin (p + q + 4), i ∉ eqBlock p q ∧ i ∉ Set.range φ
        · obtain ⟨i, hi_blk, hi_not⟩ := hmiss
          have hi_val : i.1 < p ∨ p + 3 < i.1 := by
            simp only [eqBlock, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or,
              not_le] at hi_blk
            omega
          obtain ⟨ψ, hψ⟩ := factor_through_δ i (SSet.stdSimplex.objEquiv φ) hi_not
          rw [← hψ, ← map_map, ← δ_eq_map,
            hR_other i (by omega) (by omega) (by omega) (by omega),
            δ_eq_map, map_map, map_map, hψ]
          have hcard2 : 1 < (@eqHit p q d φ).card := by
            rcases hsat with h3 | h02 | h13
            · omega
            · rw [h02, Finset.card_pair]; · omega
              · intro h; have := congrArg Fin.val h; dsimp at this; omega
            · rw [h13, Finset.card_pair]; · omega
              · intro h; have := congrArg Fin.val h; dsimp at this; omega
          obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hcard2
          simp only [eqHit, eqBlock, Finset.mem_inter, Finset.mem_image, Finset.mem_univ,
            true_and, Finset.mem_filter] at hu hv
          have hni := not_injective_comp_of_collapse (SSet.stdSimplex.objEquiv φ) (m3Hom p q) huv
            hu.1 hv.1 (by
              apply Fin.ext
              simp only [m3Hom_val]
              split_ifs <;> omega)
          exact degY d hd (map_mem_degenerate_of_not_injective _ hni σ)
        · push Not at hmiss
          rcases hsat with h3 | h02 | h13
          · by_cases hsurj : ∀ z : Fin (p + q + 4), z ∈ Set.range φ
            · have heq_d : d = p + q + 3 := by
                have h1 : (Finset.univ.image (φ : Fin (d + 1) → Fin (p + q + 4))).card = d + 1 := by
                  rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
                have h2 : Finset.univ.image (φ : Fin (d + 1) → Fin (p + q + 4)) = Finset.univ := by
                  ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
                  exact hsurj z
                rw [h2, Finset.card_fin] at h1; omega
              subst heq_d
              rw [eq_id_of_injective_endo (SSet.stdSimplex.objEquiv φ) hinj]
              simpa using hR_Y
            · push Not at hsurj
              obtain ⟨r, hr_not⟩ := hsurj
              have hr_blk : r ∈ eqBlock p q := by
                by_contra hn; exact hr_not (hmiss r hn)
              have hblk_card : (eqBlock p q).card = 4 := by
                have heq_blk : eqBlock p q =
                    {⟨p, by omega⟩, ⟨p + 1, by omega⟩, ⟨p + 2, by omega⟩, ⟨p + 3, by omega⟩} := by
                  ext z
                  simp only [eqBlock, Finset.mem_filter, Finset.mem_univ, true_and,
                    Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
                  omega
                rw [heq_blk, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                  Finset.card_insert_of_notMem, Finset.card_singleton] <;>
                  simp [Fin.ext_iff]
              have hsub_er : @eqHit p q d φ ⊆ (eqBlock p q).erase r := by
                intro z hz
                rw [Finset.mem_erase]
                simp only [eqHit, Finset.mem_inter, Finset.mem_image, Finset.mem_univ,
                  true_and] at hz
                exact ⟨fun hzr => hr_not (hzr ▸ hz.1), hz.2⟩
              have heq_er : @eqHit p q d φ = (eqBlock p q).erase r :=
                Finset.eq_of_subset_of_card_le hsub_er
                  (by rw [Finset.card_erase_of_mem hr_blk, hblk_card]; omega)
              have hrange : Set.range (φ : Fin (d + 1) → Fin (p + q + 4)) = {r}ᶜ := by
                ext z
                simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
                constructor
                · intro hz heq; subst heq; exact hr_not hz
                · intro hzr
                  by_cases hz_blk : z ∈ eqBlock p q
                  · have : z ∈ @eqHit p q d φ := by
                      rw [heq_er, Finset.mem_erase]; exact ⟨hzr, hz_blk⟩
                    simp only [eqHit, Finset.mem_inter, Finset.mem_image, Finset.mem_univ,
                      true_and] at this
                    exact this.1
                  · exact hmiss z hz_blk
              obtain ⟨rfl, hφ_eq⟩ := eq_δ_of_range_eq_compl_singleton φ hinj hrange
              rw [eqToHom_refl, Category.id_comp] at hφ_eq
              rw [hφ_eq, ← δ_eq_map]
              simp only [eqBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hr_blk
              rcases (by omega : r.1 = p ∨ r.1 = p + 1 ∨ r.1 = p + 2 ∨ r.1 = p + 3) with
                hr0 | hr1 | hr2 | hr3
              · have hreq : r = ⟨p, by omega⟩ := Fin.ext hr0
                rw [hreq, hR_p0]; exact hQ2_Y
              · have hreq : r = ⟨p + 1, by omega⟩ := Fin.ext hr1
                rw [hreq]; exact hR_p1_Y
              · have hreq : r = ⟨p + 2, by omega⟩ := Fin.ext hr2
                rw [hreq, hR_p2]; exact degY (p + q + 2) (by omega) (S.σ_mem_degenerate _ _)
              · have hreq : r = ⟨p + 3, by omega⟩ := Fin.ext hr3
                rw [hreq, hR_p3]; exact hQ1_Y
          · have hp3_not : (⟨p + 3, by omega⟩ : Fin (p + q + 4)) ∉ Set.range φ := by
              intro h
              have hmem : (⟨p + 3, by omega⟩ : Fin (p + q + 4)) ∈ @eqHit p q d φ := by
                simp only [eqHit, eqBlock, Finset.mem_inter, Finset.mem_image, Finset.mem_univ,
                  true_and, Finset.mem_filter]
                exact ⟨h, by omega⟩
              rw [h02] at hmem
              simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hmem
              omega
            have hp1_not : (⟨p + 1, by omega⟩ : Fin (p + q + 4)) ∉ Set.range φ := by
              intro h
              have hmem : (⟨p + 1, by omega⟩ : Fin (p + q + 4)) ∈ @eqHit p q d φ := by
                simp only [eqHit, eqBlock, Finset.mem_inter, Finset.mem_image, Finset.mem_univ,
                  true_and, Finset.mem_filter]
                exact ⟨h, by omega⟩
              rw [h02] at hmem
              simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hmem
              omega
            have hd_eq : d = p + q + 1 := by
              have h1 : (Finset.univ.image (φ : Fin (d + 1) → Fin (p + q + 4))).card = d + 1 := by
                rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
              have h2 : Finset.univ.image (φ : Fin (d + 1) → Fin (p + q + 4)) =
                  ({⟨p + 1, by omega⟩, ⟨p + 3, by omega⟩} : Finset (Fin (p + q + 4)))ᶜ := by
                ext z
                simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_compl,
                  Finset.mem_insert, Finset.mem_singleton, not_or]
                constructor
                · intro hz; exact ⟨fun h => hp1_not (h ▸ hz), fun h => hp3_not (h ▸ hz)⟩
                · rintro ⟨hn1, hn3⟩
                  by_cases hz_blk : z ∈ eqBlock p q
                  · have hz_in : z ∈ @eqHit p q d φ := by
                      rw [h02]
                      simp only [eqBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hz_blk
                      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
                      have hne1 : z.1 ≠ p + 1 := fun h => hn1 (Fin.ext h)
                      have hne3 : z.1 ≠ p + 3 := fun h => hn3 (Fin.ext h)
                      omega
                    simp only [eqHit, Finset.mem_inter, Finset.mem_image, Finset.mem_univ,
                      true_and] at hz_in
                    exact hz_in.1
                  · exact hmiss z hz_blk
              rw [h2, Finset.card_compl, Finset.card_pair
                (fun h => by have := congrArg Fin.val h; dsimp at this; omega),
                Fintype.card_fin] at h1
              omega
            subst hd_eq
            obtain ⟨ψ1, hψ1⟩ := factor_through_δ ⟨p + 3, by omega⟩
              (SSet.stdSimplex.objEquiv φ) hp3_not
            have hp1_not1 : (⟨p + 1, by omega⟩ : Fin (p + q + 3)) ∉ Set.range ψ1.toOrderHom := by
              intro ⟨t, ht⟩
              apply hp1_not
              refine ⟨t, ?_⟩
              have h1 := congrArg (fun u => u.toOrderHom t) hψ1
              change (SimplexCategory.δ ⟨p + 3, by omega⟩).toOrderHom (ψ1.toOrderHom t) = φ t at h1
              rw [← h1, ht]; apply Fin.ext; simp [δ_val]
            obtain ⟨ψ2, hψ2⟩ := factor_through_δ ⟨p + 1, by omega⟩ ψ1 hp1_not1
            rw [← hψ1, ← hψ2, ← map_map, ← map_map, ← δ_eq_map, ← δ_eq_map, hR_p3, hQ1_p1,
              σ_eq_map, map_map]
            exact degY (p + q + 1) hd
              (map_mem_degenerate_of_not_injective _ (not_injective_of_lt _ (by omega)) _)
          · have hp0_not : (⟨p, by omega⟩ : Fin (p + q + 4)) ∉ Set.range φ := by
              intro h
              have hmem : (⟨p, by omega⟩ : Fin (p + q + 4)) ∈ @eqHit p q d φ := by
                simp only [eqHit, eqBlock, Finset.mem_inter, Finset.mem_image, Finset.mem_univ,
                  true_and, Finset.mem_filter]
                exact ⟨h, by omega⟩
              rw [h13] at hmem
              simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hmem
              omega
            have hp2_not : (⟨p + 2, by omega⟩ : Fin (p + q + 4)) ∉ Set.range φ := by
              intro h
              have hmem : (⟨p + 2, by omega⟩ : Fin (p + q + 4)) ∈ @eqHit p q d φ := by
                simp only [eqHit, eqBlock, Finset.mem_inter, Finset.mem_image, Finset.mem_univ,
                  true_and, Finset.mem_filter]
                exact ⟨h, by omega⟩
              rw [h13] at hmem
              simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hmem
              omega
            have hd_eq : d = p + q + 1 := by
              have h1 : (Finset.univ.image (φ : Fin (d + 1) → Fin (p + q + 4))).card = d + 1 := by
                rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
              have h2 : Finset.univ.image (φ : Fin (d + 1) → Fin (p + q + 4)) =
                  ({⟨p, by omega⟩, ⟨p + 2, by omega⟩} : Finset (Fin (p + q + 4)))ᶜ := by
                ext z
                simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_compl,
                  Finset.mem_insert, Finset.mem_singleton, not_or]
                constructor
                · intro hz; exact ⟨fun h => hp0_not (h ▸ hz), fun h => hp2_not (h ▸ hz)⟩
                · rintro ⟨hn0, hn2⟩
                  by_cases hz_blk : z ∈ eqBlock p q
                  · have hz_in : z ∈ @eqHit p q d φ := by
                      rw [h13]
                      simp only [eqBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hz_blk
                      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
                      have hne0 : z.1 ≠ p := fun h => hn0 (Fin.ext h)
                      have hne2 : z.1 ≠ p + 2 := fun h => hn2 (Fin.ext h)
                      omega
                    simp only [eqHit, Finset.mem_inter, Finset.mem_image, Finset.mem_univ,
                      true_and] at hz_in
                    exact hz_in.1
                  · exact hmiss z hz_blk
              rw [h2, Finset.card_compl, Finset.card_pair
                (fun h => by have := congrArg Fin.val h; dsimp at this; omega),
                Fintype.card_fin] at h1
              omega
            subst hd_eq
            obtain ⟨ψ1, hψ1⟩ := factor_through_δ ⟨p, by omega⟩
              (SSet.stdSimplex.objEquiv φ) hp0_not
            have hp1_not1 : (⟨p + 1, by omega⟩ : Fin (p + q + 3)) ∉ Set.range ψ1.toOrderHom := by
              intro ⟨t, ht⟩
              apply hp2_not
              refine ⟨t, ?_⟩
              have h1 := congrArg (fun u => u.toOrderHom t) hψ1
              change (SimplexCategory.δ ⟨p, by omega⟩).toOrderHom (ψ1.toOrderHom t) = φ t at h1
              rw [← h1, ht]; apply Fin.ext; simp [δ_val]
            obtain ⟨ψ2, hψ2⟩ := factor_through_δ ⟨p + 1, by omega⟩ ψ1 hp1_not1
            rw [← hψ1, ← hψ2, ← map_map, ← map_map, ← δ_eq_map, ← δ_eq_map, hR_p0, hQ2_p1,
              σ_eq_map, map_map]
            exact degY (p + q + 1) hd
              (map_mem_degenerate_of_not_injective _ (not_injective_of_lt _ (by omega)) _)
      · exact degY d hd (map_mem_degenerate_of_not_injective _ hinj R)
  let ψK2 : (Δ[p + q + 3] : SSet.{0}) _⦋p + q + 1⦌ :=
    SSet.stdSimplex.objEquiv.symm
      (SimplexCategory.δ ⟨p, by omega⟩ ≫ SimplexCategory.δ ⟨p + 3, by omega⟩)
  have hψK2_card : 2 ≤ (@eqHit p q (p + q + 1) ψK2).card := by
    have hsub : ({⟨p + 1, by omega⟩, ⟨p + 2, by omega⟩} : Finset (Fin (p + q + 4))) ⊆
        @eqHit p q (p + q + 1) ψK2 := by
      intro z hz
      simp only [eqHit, eqBlock, Finset.mem_inter, Finset.mem_image, Finset.mem_univ,
        true_and, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with rfl | rfl
      · refine ⟨⟨(⟨p, by omega⟩ : Fin (p + q + 2)), ?_⟩, by dsimp; omega⟩
        apply Fin.ext
        change ((SimplexCategory.δ ⟨p, by omega⟩ ≫ SimplexCategory.δ ⟨p + 3, by omega⟩).toOrderHom
          (⟨p, by omega⟩ : Fin (p + q + 2))).1 = p + 1
        simp [δ_val]
      · refine ⟨⟨(⟨p + 1, by omega⟩ : Fin (p + q + 2)), ?_⟩, by dsimp; omega⟩
        apply Fin.ext
        change ((SimplexCategory.δ ⟨p, by omega⟩ ≫ SimplexCategory.δ ⟨p + 3, by omega⟩).toOrderHom
          (⟨p + 1, by omega⟩ : Fin (p + q + 2))).1 = p + 2
        simp [δ_val]
    have hpair : ({⟨p + 1, by omega⟩, ⟨p + 2, by omega⟩} : Finset (Fin (p + q + 4))).card = 2 :=
      Finset.card_pair (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
    exact (le_of_eq hpair.symm).trans (Finset.card_le_card hsub)
  have hsat := saturated_simplex (p := p) (q := q) hY R hR_src (by omega) ψK2 hψK2_card
  have hval : S.map (SSet.stdSimplex.objEquiv ψK2).op R = S.δ ⟨p, by omega⟩ P2 := by
    simp only [ψK2, Equiv.apply_symm_apply]
    rw [← map_map, ← δ_eq_map, ← δ_eq_map, hR_p3, hQ1_p0]
  rwa [hval] at hsat

/-- One-sided inductive step: `CompProp (p + q)` implies `σ ∈ thinY (p + q + 1)`. -/
lemma comp_step_one_side {n p q : ℕ} {S : SSet.{0}}
    {thinX thinY : ∀ (m : ℕ), 1 ≤ m → Set (S _⦋m⦌)}
    {degX : ∀ (m : ℕ) (hm : 1 ≤ m), S.degenerate m ⊆ thinX m hm}
    {degY : ∀ (m : ℕ) (hm : 1 ≤ m), S.degenerate m ⊆ thinY m hm}
    (hX : IsSatComplicialSet n ⟨S, thinX, degX⟩)
    (hY : IsSatComplicialSet n ⟨S, thinY, degY⟩)
    (hComp : CompProp S thinX thinY (p + q))
    (hp : 1 ≤ p)
    (σ τ : S _⦋p + q + 1⦌) (hσ : σ ∈ thinX (p + q + 1) (by omega))
    (hτ : τ ∈ thinY (p + q + 1) (by omega))
    (hδ : ∀ i : Fin (p + q + 2), i ≠ ⟨p, by omega⟩ → S.δ i σ = S.δ i τ)
    (hadj : ∀ (d : ℕ) (hd : 1 ≤ d), d < p + q + 1 →
      ∀ (φ : (Δ[p + q + 1] : SSet.{0}) _⦋d⦌),
      ContainsAdj ⟨p, by omega⟩ φ →
      S.map (SSet.stdSimplex.objEquiv φ).op σ ∈ thinX d hd ∧
      S.map (SSet.stdSimplex.objEquiv φ).op σ ∈ thinY d hd) :
    σ ∈ thinY (p + q + 1) (by omega) := by
  have hδ' : ∀ i : Fin (p + q + 2), i ≠ ⟨p, by omega⟩ → S.δ i τ = S.δ i σ :=
    fun i hi => (hδ i hi).symm
  have hadjX : ∀ (d : ℕ) (hd : 1 ≤ d), d < p + q + 1 →
      ∀ (φ : (Δ[p + q + 1] : SSet.{0}) _⦋d⦌),
      ContainsAdj ⟨p, by omega⟩ φ → S.map (SSet.stdSimplex.objEquiv φ).op σ ∈ thinX d hd :=
    fun d hd hdk φ hφ => (hadj d hd hdk φ hφ).1
  have hadjY : ∀ (d : ℕ) (hd : 1 ≤ d), d < p + q + 1 →
      ∀ (φ : (Δ[p + q + 1] : SSet.{0}) _⦋d⦌),
      ContainsAdj ⟨p, by omega⟩ φ → S.map (SSet.stdSimplex.objEquiv φ).op τ ∈ thinY d hd := by
    intro d hd hdk φ hφ
    rw [← map_eq_of_δ_eq_of_containsAdj ⟨p, by omega⟩ σ τ hδ hdk φ hφ]
    exact (hadj d hd hdk φ hφ).2
  -- Steps 1 & 2: build P1 in X and P2 in Y
  obtain ⟨P1, hP1_X, hP1_p1, hP1_other⟩ := build_P hX hp σ τ hσ hδ hadjX
  obtain ⟨P2, hP2_Y, hP2_p1, hP2_other⟩ := build_P hY hp τ σ hτ hδ' hadjY
  -- Steps 3 & 4: upgrade P2 into X and P1 into Y
  have hdeg_P : ∀ (Z : S _⦋p + q + 2⦌) (u : S _⦋p + q + 1⦌),
      (∀ i : Fin (p + q + 3), i.1 ≠ p → i.1 ≠ p + 1 →
        S.δ i Z = S.δ i (S.σ ⟨p + 1, by omega⟩ u)) →
      ∀ (d : ℕ), 1 ≤ d → d < p + q + 2 →
      ∀ (φ : (Δ[p + q + 2] : SSet.{0}) _⦋d⦌),
      ContainsAdj ⟨p + 1, by omega⟩ φ →
      S.map (SSet.stdSimplex.objEquiv φ).op Z ∈ S.degenerate d := by
    intro Z u hZ_other d _ hdk φ hφ
    have hcard1 : (Finset.univ.image (φ : Fin (d + 1) → Fin (p + q + 3))).card ≤ d + 1 :=
      Finset.card_image_le.trans (by simp)
    have hcard : (Finset.univ.image (φ : Fin (d + 1) → Fin (p + q + 3))).card <
        (Finset.univ : Finset (Fin (p + q + 3))).card :=
      hcard1.trans_lt (by rw [Finset.card_fin]; omega)
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    have hi_not : i ∉ Set.range (SSet.stdSimplex.objEquiv φ).toOrderHom :=
      fun ⟨t, ht⟩ => hi (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, ht⟩)
    have hi0 : i.1 ≠ p := fun h => hi_not (hφ i (by dsimp; omega))
    have hi1 : i.1 ≠ p + 1 := fun h => hi_not (hφ i (by dsimp; omega))
    obtain ⟨ψ, hψ⟩ := factor_through_δ i (SSet.stdSimplex.objEquiv φ) hi_not
    rw [← hψ, ← map_map, ← δ_eq_map, hZ_other i hi0 hi1, δ_eq_map, σ_eq_map, map_map, map_map, hψ]
    have hni := not_injective_comp_of_collapse (SSet.stdSimplex.objEquiv φ)
      (SimplexCategory.σ ⟨p + 1, by omega⟩)
      (show (⟨p + 1, by omega⟩ : Fin (p + q + 3)) ≠ ⟨p + 2, by omega⟩ by
        intro h; have := congrArg Fin.val h; dsimp at this; omega)
      (hφ ⟨p + 1, by omega⟩ (by dsimp; omega)) (hφ ⟨p + 2, by omega⟩ (by dsimp; omega))
      (by apply Fin.ext; simp [σ_val])
    exact map_mem_degenerate_of_not_injective _ hni u
  have hP2_X : P2 ∈ thinX (p + q + 2) (by omega) :=
    upgrade_at_p_plus_1 (degY := degY) hX hComp P2 hP2_Y (hdeg_P P2 τ hP2_other)
  have hP1_Y : P1 ∈ thinY (p + q + 2) (by omega) :=
    upgrade_at_p_plus_1 (degY := degX) hY (compProp_symm hComp) P1 hP1_X (hdeg_P P1 σ hP1_other)
  -- Steps 5 & 6: build Q1 in X, Q2 in Y, and upgrade Q1 into Y
  obtain ⟨Q1, hQ1_X, hQ1_p2, hQ1_p1, hQ1_p0, hQ1_other⟩ :=
    build_Q hX hp σ τ hσ hδ hadjX P1 P2 hP1_X hP2_X hP1_p1 hP1_other hP2_p1 hP2_other
  obtain ⟨Q2, hQ2_Y, hQ2_p2, hQ2_p1, _, hQ2_other⟩ :=
    build_Q hY hp τ σ hτ hδ' hadjY P2 P1 hP2_Y hP1_Y hP2_p1 hP2_other hP1_p1 hP1_other
  have hQ1_other' : ∀ i : Fin (p + q + 3), i.1 ≠ p → i.1 ≠ p + 1 → i.1 ≠ p + 2 →
      S.δ i Q1 = S.δ i (S.map (mQHom p q).op σ) := fun i h0 h1 h2 => by
    rw [hQ1_other i h0 h1 h2, degQ_eq_map_mQHom]
  have hQ2_other' : ∀ i : Fin (p + q + 3), i.1 ≠ p → i.1 ≠ p + 1 → i.1 ≠ p + 2 →
      S.δ i Q2 = S.δ i (S.map (mQHom p q).op τ) := fun i h0 h1 h2 => by
    rw [hQ2_other i h0 h1 h2, degQ_eq_map_mQHom]
  have hdeg_Q : ∀ (Q : S _⦋p + q + 2⦌) (u : S _⦋p + q + 1⦌),
      (∀ i : Fin (p + q + 3), i.1 ≠ p → i.1 ≠ p + 1 → i.1 ≠ p + 2 →
        S.δ i Q = S.δ i (S.map (mQHom p q).op u)) →
      ∀ (d : ℕ), 1 ≤ d → d < p + q + 2 →
      ∀ (φ : (Δ[p + q + 2] : SSet.{0}) _⦋d⦌),
      ContainsAdj ⟨p + 1, by omega⟩ φ →
      S.map (SSet.stdSimplex.objEquiv φ).op Q ∈ S.degenerate d := by
    intro Q u hQ_other d _ hdk φ hφ
    have hcard1 : (Finset.univ.image (φ : Fin (d + 1) → Fin (p + q + 3))).card ≤ d + 1 :=
      Finset.card_image_le.trans (by simp)
    have hcard : (Finset.univ.image (φ : Fin (d + 1) → Fin (p + q + 3))).card <
        (Finset.univ : Finset (Fin (p + q + 3))).card :=
      hcard1.trans_lt (by rw [Finset.card_fin]; omega)
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    have hi_not : i ∉ Set.range (SSet.stdSimplex.objEquiv φ).toOrderHom :=
      fun ⟨t, ht⟩ => hi (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, ht⟩)
    have hi0 : i.1 ≠ p := fun h => hi_not (hφ i (by dsimp; omega))
    have hi1 : i.1 ≠ p + 1 := fun h => hi_not (hφ i (by dsimp; omega))
    have hi2 : i.1 ≠ p + 2 := fun h => hi_not (hφ i (by dsimp; omega))
    obtain ⟨ψ, hψ⟩ := factor_through_δ i (SSet.stdSimplex.objEquiv φ) hi_not
    rw [← hψ, ← map_map, ← δ_eq_map, hQ_other i hi0 hi1 hi2, δ_eq_map, map_map, map_map, hψ]
    have hni := not_injective_comp_of_collapse (SSet.stdSimplex.objEquiv φ) (mQHom p q)
      (show (⟨p + 1, by omega⟩ : Fin (p + q + 3)) ≠ ⟨p + 2, by omega⟩ by
        intro h; have := congrArg Fin.val h; dsimp at this; omega)
      (hφ ⟨p + 1, by omega⟩ (by dsimp; omega)) (hφ ⟨p + 2, by omega⟩ (by dsimp; omega))
      (by apply Fin.ext; simp [mQHom_val])
    exact map_mem_degenerate_of_not_injective _ hni u
  have hQ1_Y : Q1 ∈ thinY (p + q + 2) (by omega) :=
    upgrade_at_p_plus_1 (degY := degX) hY (compProp_symm hComp) Q1 hQ1_X (hdeg_Q Q1 σ hQ1_other')
  -- Step 7: build R in Y and apply (p, q) saturation to get K2 = d_p P2 ∈ thinY
  obtain ⟨R, hR_Y, hR_p1_Y, hR_p3, hR_p2, hR_p0, hR_other⟩ :=
    build_R_in_Y hY hp σ τ hδ P1 P2 Q1 Q2 hQ1_Y hQ2_Y hP1_p1 hP1_other hQ1_p2 hQ1_p0
      hQ1_other' hQ2_p2 hQ2_p1 hQ2_other' (hdeg_Q Q1 σ hQ1_other')
  have hK2_Y : S.δ ⟨p, by omega⟩ P2 ∈ thinY (p + q + 1) (by omega) :=
    sat_get_K2 hY σ τ P1 P2 Q1 Q2 R hQ1_Y hQ2_Y hQ1_p1 hQ1_p0 hQ2_p1 hR_Y hR_p1_Y
      hR_p3 hR_p2 hR_p0 hR_other
  -- Step 8: apply thinness extension at p + 1 to P2 in Y to conclude σ ∈ thinY
  have hσ_Y : S.δ ⟨p + 1, by omega⟩ P2 ∈ thinY (p + q + 1) (by omega) := by
    apply thinness_ext_simplex hY (by omega) ⟨p + 1, by omega⟩ P2
    · intro d hd φ hφ
      by_cases hlt : d < p + q + 2
      · exact degY d hd (hdeg_P P2 τ hP2_other d hd hlt φ hφ)
      · by_cases hinj : Function.Injective (SSet.stdSimplex.objEquiv φ).toOrderHom
        · have heq_d : d = p + q + 2 := by
            have := Fintype.card_le_of_injective _ hinj; simp at this; omega
          subst heq_d
          rw [eq_id_of_injective_endo (SSet.stdSimplex.objEquiv φ) hinj]; simpa using hP2_Y
        · exact degY d hd (map_mem_degenerate_of_not_injective _ hinj P2)
    · intro i hi
      by_cases hi0 : i.1 = p
      · have hi_eq : i = ⟨p, by omega⟩ := Fin.ext hi0
        rw [hi_eq]; exact hK2_Y
      · have hi1 : i.1 ≠ p + 1 := fun h => hi (Fin.ext h)
        rw [hP2_other i hi0 hi1]
        by_cases hi2 : i.1 = p + 2
        · rw [δ_σ_eq_succ i ⟨p + 1, by omega⟩ (by omega)]; exact hτ
        · rw [δ_eq_map, σ_eq_map, map_map]
          have hni : ¬ Function.Injective
              (SimplexCategory.δ i ≫ SimplexCategory.σ ⟨p + 1, by omega⟩).toOrderHom := by
            by_cases hilt : i.1 < p
            · apply not_injective_comp_of_collapse (SimplexCategory.δ i)
                (SimplexCategory.σ ⟨p + 1, by omega⟩)
                (show (⟨p + 1, by omega⟩ : Fin (p + q + 3)) ≠ ⟨p + 2, by omega⟩ by
                  intro h; have := congrArg Fin.val h; dsimp at this; omega)
                ⟨(⟨p, by omega⟩ : Fin (p + q + 2)), by apply Fin.ext; simp [δ_val]; omega⟩
                ⟨(⟨p + 1, by omega⟩ : Fin (p + q + 2)), by apply Fin.ext; simp [δ_val]; omega⟩
                (by apply Fin.ext; simp [σ_val])
            · have higt : p + 2 < i.1 := by omega
              apply not_injective_comp_of_collapse (SimplexCategory.δ i)
                (SimplexCategory.σ ⟨p + 1, by omega⟩)
                (show (⟨p + 1, by omega⟩ : Fin (p + q + 3)) ≠ ⟨p + 2, by omega⟩ by
                  intro h; have := congrArg Fin.val h; dsimp at this; omega)
                ⟨(⟨p + 1, by omega⟩ : Fin (p + q + 2)), by apply Fin.ext; simp [δ_val]; omega⟩
                ⟨(⟨p + 2, by omega⟩ : Fin (p + q + 2)), by apply Fin.ext; simp [δ_val]; omega⟩
                (by apply Fin.ext; simp [σ_val])
          exact degY (p + q + 1) (by omega) (map_mem_degenerate_of_not_injective _ hni τ)
  rwa [hP2_p1] at hσ_Y

/-- Dimension-flexible wrapper around `comp_step_one_side`. -/
lemma comp_step_one_side_dim {n k p q : ℕ} {S : SSet.{0}}
    {thinX thinY : ∀ (r : ℕ), 1 ≤ r → Set (S _⦋r⦌)}
    {degX : ∀ (r : ℕ) (hr : 1 ≤ r), S.degenerate r ⊆ thinX r hr}
    {degY : ∀ (r : ℕ) (hr : 1 ≤ r), S.degenerate r ⊆ thinY r hr}
    (hX : IsSatComplicialSet n ⟨S, thinX, degX⟩)
    (hY : IsSatComplicialSet n ⟨S, thinY, degY⟩)
    (hk : k + 1 = p + q) (hp : 1 ≤ p)
    (hComp : CompProp S thinX thinY (p + q))
    (j : Fin (k + 3)) (hj : j.1 = p)
    (σ τ : S _⦋k + 2⦌) (hσ : σ ∈ thinX (k + 2) (by omega)) (hτ : τ ∈ thinY (k + 2) (by omega))
    (hδ : ∀ i : Fin (k + 3), i ≠ j → S.δ i σ = S.δ i τ)
    (hadj : ∀ (d : ℕ) (hd : 1 ≤ d), d < k + 2 → ∀ (φ : (Δ[k + 2] : SSet.{0}) _⦋d⦌),
      ContainsAdj j φ →
      S.map (SSet.stdSimplex.objEquiv φ).op σ ∈ thinX d hd ∧
      S.map (SSet.stdSimplex.objEquiv φ).op σ ∈ thinY d hd) :
    σ ∈ thinY (k + 2) (by omega) := by
  have hP : ∀ (m : ℕ), m = p + q →
      ∀ (j : Fin (m + 2)), j.1 = p →
      ∀ (σ τ : S _⦋m + 1⦌),
        σ ∈ thinX (m + 1) (Nat.succ_pos m) → τ ∈ thinY (m + 1) (Nat.succ_pos m) →
        (∀ i : Fin (m + 2), i ≠ j → S.δ i σ = S.δ i τ) →
        (∀ (d : ℕ) (hd : 1 ≤ d), d < m + 1 → ∀ (φ : (Δ[m + 1] : SSet.{0}) _⦋d⦌),
          ContainsAdj j φ →
          S.map (SSet.stdSimplex.objEquiv φ).op σ ∈ thinX d hd ∧
          S.map (SSet.stdSimplex.objEquiv φ).op σ ∈ thinY d hd) →
        σ ∈ thinY (m + 1) (Nat.succ_pos m) := by
    rintro _ rfl j hj σ τ hσ hτ hδ hadj
    have hp_lt : p < p + q + 2 := by omega
    have hj_eq : j = ⟨p, hp_lt⟩ := Fin.ext hj
    rw [hj_eq] at hδ hadj
    exact comp_step_one_side hX hY hComp hp σ τ hσ hτ hδ hadj
  exact hP (k + 1) hk j hj σ τ hσ hτ hδ hadj

/-- Master Comparison Lemma `C(k + 2)` holds for every `k : ℕ`. -/
lemma comparison_lemma {n : ℕ} {S : SSet.{0}}
    {thinX thinY : ∀ (m : ℕ), 1 ≤ m → Set (S _⦋m⦌)}
    {degX : ∀ (m : ℕ) (hm : 1 ≤ m), S.degenerate m ⊆ thinX m hm}
    {degY : ∀ (m : ℕ) (hm : 1 ≤ m), S.degenerate m ⊆ thinY m hm}
    (hX : IsSatComplicialSet n ⟨S, thinX, degX⟩)
    (hY : IsSatComplicialSet n ⟨S, thinY, degY⟩) :
    ∀ k : ℕ, CompProp S thinX thinY k := by
  have hbase : ∀ k : ℕ, n < k + 2 → CompProp S thinX thinY k :=
    fun k hk _ _ _ σ τ _ _ _ _ => ⟨hY.n_trivial (k + 2) hk σ, hX.n_trivial (k + 2) hk τ⟩
  have hind : ∀ r : ℕ, ∀ k : ℕ, n - (k + 1) ≤ r → CompProp S thinX thinY k := by
    intro r
    induction r with
    | zero =>
      intro k hk
      exact hbase k (by omega)
    | succ r ih =>
      intro k hk
      by_cases hnk : n < k + 2
      · exact hbase k hnk
      · have hnext : CompProp S thinX thinY (k + 1) := ih (k + 1) (by omega)
        intro j hj1 hj2 σ τ hσ hτ hδ hadj
        have hcomp_pq : CompProp S thinX thinY (j.1 + (k + 1 - j.1)) := by
          have heq : j.1 + (k + 1 - j.1) = k + 1 := by omega
          rwa [heq]
        refine ⟨comp_step_one_side_dim hX hY (p := j.1) (q := k + 1 - j.1) (by omega) hj1
          hcomp_pq j rfl σ τ hσ hτ hδ hadj, ?_⟩
        have hδ' : ∀ i : Fin (k + 3), i ≠ j → S.δ i τ = S.δ i σ := fun i hi => (hδ i hi).symm
        have hadj' : ∀ (d : ℕ) (hd : 1 ≤ d), d < k + 2 → ∀ (φ : (Δ[k + 2] : SSet.{0}) _⦋d⦌),
            ContainsAdj j φ →
            S.map (SSet.stdSimplex.objEquiv φ).op τ ∈ thinY d hd ∧
            S.map (SSet.stdSimplex.objEquiv φ).op τ ∈ thinX d hd := by
          intro d hd hdk φ hφ
          rw [← map_eq_of_δ_eq_of_containsAdj j σ τ hδ hdk φ hφ]
          exact (hadj d hd hdk φ hφ).symm
        exact comp_step_one_side_dim hY hX (p := j.1) (q := k + 1 - j.1) (by omega) hj1
          (compProp_symm hcomp_pq) j rfl τ σ hτ hσ hδ' hadj'
  intro k
  exact hind (n - (k + 1)) k le_rfl

/-! #### Part 3: Uniqueness of saturated markings (`forgetful_obj_injective`) -/

lemma strictMono_eq_of_range_eq {m r : ℕ} (f g : Fin m → Fin r)
    (hf : StrictMono f) (hg : StrictMono g) (hr : Set.range f = Set.range g) : f = g := by
  funext x
  have hmain : ∀ k : ℕ, ∀ (i : Fin m), i.1 < k → f i = g i := by
    intro k
    induction k with
    | zero => intro i hi; omega
    | succ k ih =>
      intro i hi
      by_cases hik : i.1 < k
      · exact ih i hik
      · have hle1 : g i ≤ f i := by
          have hmem : f i ∈ Set.range g := hr ▸ ⟨i, rfl⟩
          obtain ⟨a, ha⟩ := hmem
          by_cases hal : a.1 < i.1
          · exfalso
            have hfa : f a = g a := ih a (by omega)
            have hfi : f a = f i := hfa.trans ha
            have : a = i := hf.injective hfi
            omega
          · exact ha ▸ hg.monotone (show i ≤ a by change i.1 ≤ a.1; omega)
        have hle2 : f i ≤ g i := by
          have hmem : g i ∈ Set.range f := hr.symm ▸ ⟨i, rfl⟩
          obtain ⟨a, ha⟩ := hmem
          by_cases hal : a.1 < i.1
          · exfalso
            have hfa : f a = g a := ih a (by omega)
            have hgi : g a = g i := hfa.symm.trans ha
            have : a = i := hg.injective hgi
            omega
          · exact ha ▸ hf.monotone (show i ≤ a by change i.1 ≤ a.1; omega)
        exact le_antisymm hle2 hle1
  exact hmain (x.1 + 1) x (Nat.lt_succ_self _)

lemma succAbove_val {s : ℕ} (q : Fin (s + 1)) (x : Fin s) :
    (q.succAbove x).1 = if x.1 < q.1 then x.1 else x.1 + 1 := by
  by_cases h : x.1 < q.1
  · rw [if_pos h, Fin.succAbove_of_castSucc_lt _ _ h]; rfl
  · rw [if_neg h, Fin.succAbove_of_le_castSucc _ _ (by show q.1 ≤ x.1; omega)]; rfl

lemma orderEmbOfFin_erase {r s : ℕ} (B : Finset (Fin r)) (hB : B.card = s + 1)
    (q : Fin (s + 1)) (hBe : (B.erase (B.orderEmbOfFin hB q)).card = s) (x : Fin s) :
    (B.erase (B.orderEmbOfFin hB q)).orderEmbOfFin hBe x =
      B.orderEmbOfFin hB (q.succAbove x) := by
  have hsm : StrictMono (q.succAbove : Fin s → Fin (s + 1)) := by
    intro a b hab
    change (q.succAbove a).1 < (q.succAbove b).1
    simp only [succAbove_val]
    have hab' : a.1 < b.1 := hab
    split_ifs <;> omega
  have heq := strictMono_eq_of_range_eq
    ((B.erase (B.orderEmbOfFin hB q)).orderEmbOfFin hBe)
    (fun y : Fin s => B.orderEmbOfFin hB (q.succAbove y))
    ((B.erase (B.orderEmbOfFin hB q)).orderEmbOfFin hBe).strictMono
    ((B.orderEmbOfFin hB).strictMono.comp hsm) (by
      rw [Finset.range_orderEmbOfFin, Finset.coe_erase]
      ext z
      simp only [Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff, Set.mem_range]
      constructor
      · rintro ⟨hzB, hzne⟩
        have hz_range : z ∈ Set.range (B.orderEmbOfFin hB) := by
          rw [Finset.range_orderEmbOfFin]; exact hzB
        obtain ⟨y, rfl⟩ := hz_range
        have hyq : y ≠ q := fun h => hzne (congrArg _ h)
        obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq hyq
        exact ⟨u, rfl⟩
      · rintro ⟨u, rfl⟩
        exact ⟨Finset.orderEmbOfFin_mem B hB _,
          fun h => Fin.succAbove_ne q u ((B.orderEmbOfFin hB).injective h)⟩)
  exact congrFun heq x

lemma orderEmbOfFin_univ {r : ℕ} (hU : (Finset.univ : Finset (Fin r)).card = r) (x : Fin r) :
    (Finset.univ : Finset (Fin r)).orderEmbOfFin hU x = x := by
  have heq := strictMono_eq_of_range_eq
    ((Finset.univ : Finset (Fin r)).orderEmbOfFin hU) id
    ((Finset.univ : Finset (Fin r)).orderEmbOfFin hU).strictMono strictMono_id (by
      rw [Finset.range_orderEmbOfFin]; simp)
  exact congrFun heq x

/-- Simplicial restriction `⦋t' + s + 2⦌ ⟶ ⦋t' + r + 2⦌` keeping `{0, ..., t' + 2}` and
mapping the remaining `s` vertices via `B : Finset (Fin r)`. -/
def restrFull (t' r : ℕ) {s : ℕ} (B : Finset (Fin r)) (hB : B.card = s) :
    ⦋t' + s + 2⦌ ⟶ ⦋t' + r + 2⦌ :=
  let f : Fin (t' + s + 3) →o Fin (t' + r + 3) :=
    ⟨fun x : Fin (t' + s + 3) =>
      if h : x.1 < t' + 3 then ⟨x.1, by omega⟩
      else ⟨t' + 3 + ((B.orderEmbOfFin hB) ⟨x.1 - (t' + 3), by omega⟩).1, by
        have := ((B.orderEmbOfFin hB) ⟨x.1 - (t' + 3), by omega⟩).2; omega⟩,
      fun a b hab => by
        have hab' : a.1 ≤ b.1 := hab
        show (if h : a.1 < t' + 3 then (⟨a.1, by omega⟩ : Fin (t' + r + 3))
              else ⟨t' + 3 + ((B.orderEmbOfFin hB) ⟨a.1 - (t' + 3), by omega⟩).1, by
                have := ((B.orderEmbOfFin hB) ⟨a.1 - (t' + 3), by omega⟩).2; omega⟩).1 ≤
             (if h : b.1 < t' + 3 then (⟨b.1, by omega⟩ : Fin (t' + r + 3))
              else ⟨t' + 3 + ((B.orderEmbOfFin hB) ⟨b.1 - (t' + 3), by omega⟩).1, by
                have := ((B.orderEmbOfFin hB) ⟨b.1 - (t' + 3), by omega⟩).2; omega⟩).1
        split_ifs with ha hb
        · exact hab'
        · dsimp only; omega
        · omega
        · dsimp only
          have hle : ((B.orderEmbOfFin hB) ⟨a.1 - (t' + 3), by omega⟩).1 ≤
              ((B.orderEmbOfFin hB) ⟨b.1 - (t' + 3), by omega⟩).1 :=
            (B.orderEmbOfFin hB).monotone (show (⟨a.1 - (t' + 3), by omega⟩ : Fin s) ≤
              ⟨b.1 - (t' + 3), by omega⟩ by change a.1 - (t' + 3) ≤ b.1 - (t' + 3); omega)
          omega⟩
  SimplexCategory.Hom.mk f

lemma restrFull_val (t' r : ℕ) {s : ℕ} (B : Finset (Fin r)) (hB : B.card = s)
    (x : Fin (t' + s + 3)) :
    ((restrFull t' r B hB).toOrderHom x).1 =
      if h : x.1 < t' + 3 then x.1
      else t' + 3 + ((B.orderEmbOfFin hB) ⟨x.1 - (t' + 3), by omega⟩).1 := by
  change (if h : x.1 < t' + 3 then (⟨x.1, by omega⟩ : Fin (t' + r + 3))
    else ⟨t' + 3 + ((B.orderEmbOfFin hB) ⟨x.1 - (t' + 3), by omega⟩).1, by
      have := ((B.orderEmbOfFin hB) ⟨x.1 - (t' + 3), by omega⟩).2; omega⟩).1 = _
  split_ifs <;> rfl

lemma δ_restrFull_erase (t' r s : ℕ) (B : Finset (Fin r)) (hB : B.card = s + 1)
    (q : Fin (s + 1)) (hBe : (B.erase (B.orderEmbOfFin hB q)).card = s) :
    SimplexCategory.δ ⟨t' + 3 + q.1, by omega⟩ ≫ restrFull t' r B hB =
      restrFull t' r (B.erase (B.orderEmbOfFin hB q)) hBe := by
  apply hom_ext_fun; intro x; apply Fin.ext
  simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
    restrFull_val, δ_val]
  by_cases hx : x.1 < t' + 3
  · have hlt : x.1 < t' + 3 + q.1 := by omega
    simp only [if_pos hlt, dif_pos hx]
  · rw [dif_neg hx]
    have hge : ¬ (if x.1 < t' + 3 + q.1 then x.1 else x.1 + 1) < t' + 3 := by
      split_ifs <;> omega
    rw [dif_neg hge]
    have hidx : (⟨(if x.1 < t' + 3 + q.1 then x.1 else x.1 + 1) - (t' + 3),
        by split_ifs <;> omega⟩ :
        Fin (s + 1)) = q.succAbove ⟨x.1 - (t' + 3), by omega⟩ := by
      apply Fin.ext
      rw [succAbove_val]
      dsimp only
      split_ifs <;> omega
    rw [orderEmbOfFin_erase B hB q hBe ⟨x.1 - (t' + 3), by omega⟩, ← hidx]

lemma restrFull_univ_eq_id (t' r : ℕ)
    (hU : (Finset.univ : Finset (Fin r)).card = r) :
    restrFull t' r Finset.univ hU = 𝟙 ⦋t' + r + 2⦌ := by
  apply hom_ext_fun; intro x; apply Fin.ext
  simp only [restrFull_val, SimplexCategory.id_toOrderHom, OrderHom.id_coe, id_eq]
  split_ifs with hx
  · rfl
  · rw [orderEmbOfFin_univ hU]; dsimp; omega

lemma δ_σ_comm_lt {S : SSet.{0}} {m : ℕ} (a : Fin (m + 3)) (b : Fin (m + 2))
    (hab : a.1 < b.1) (x : S _⦋m + 1⦌) :
    S.δ a (S.σ b x) = S.σ ⟨b.1 - 1, by omega⟩ (S.δ ⟨a.1, by omega⟩ x) := by
  rw [δ_eq_map, σ_eq_map, map_map, σ_eq_map, δ_eq_map, map_map]
  apply map_eq_of_fun; intro t; apply Fin.ext
  simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
    δ_val, σ_val]
  split_ifs <;> omega

lemma δ_σ_comm_gt {S : SSet.{0}} {m : ℕ} (a : Fin (m + 3)) (b : Fin (m + 2))
    (hab : b.1 + 1 < a.1) (x : S _⦋m + 1⦌) :
    S.δ a (S.σ b x) = S.σ ⟨b.1, by omega⟩ (S.δ ⟨a.1 - 1, by omega⟩ x) := by
  rw [δ_eq_map, σ_eq_map, map_map, σ_eq_map, δ_eq_map, map_map]
  apply map_eq_of_fun; intro t; apply Fin.ext
  simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
    δ_val, σ_val]
  split_ifs <;> omega

/-- Upgrade a thin simplex `Z ∈ thinX (m + 2)` to `thinY (m + 2)` via `CompProp m` at inner
index `j` whenever all its proper `ContainsAdj j` faces lie in `thinX ∩ thinY`. -/
lemma upgrade_at_inner {n m : ℕ} {S : SSet.{0}}
    {thinX thinY : ∀ (d : ℕ), 1 ≤ d → Set (S _⦋d⦌)}
    {degY : ∀ (d : ℕ) (hd : 1 ≤ d), S.degenerate d ⊆ thinY d hd}
    (hY : IsSatComplicialSet n ⟨S, thinY, degY⟩)
    (hComp : CompProp S thinX thinY m)
    (j : Fin (m + 3)) (hj1 : 1 ≤ j.1) (hj2 : j.1 < m + 2)
    (Z : S _⦋m + 2⦌) (hZ : Z ∈ thinX (m + 2) (by omega))
    (hadj : ∀ (d : ℕ) (hd : 1 ≤ d), d < m + 2 → ∀ (φ : (Δ[m + 2] : SSet.{0}) _⦋d⦌),
      ContainsAdj j φ →
      S.map (SSet.stdSimplex.objEquiv φ).op Z ∈ thinX d hd ∧
      S.map (SSet.stdSimplex.objEquiv φ).op Z ∈ thinY d hd) :
    Z ∈ thinY (m + 2) (by omega) := by
  let faces : ∀ i : Fin (m + 3), i ≠ j → S _⦋m + 1⦌ := fun i _ => S.δ i Z
  have hcompat : ∀ (a b : Fin (m + 3)) (ha : a ≠ j) (hb : b ≠ j) (hab : a < b),
      S.δ (b.pred (Fin.ne_zero_of_lt hab)) (faces a ha) =
      S.δ (a.castPred (Fin.ne_last_of_lt hab)) (faces b hb) :=
    fun a b _ _ hab => δ_δ_of_lt hab Z
  have hadm : ∀ (d : ℕ) (hd : 1 ≤ d) (φ : (Δ[m + 2] : SSet.{0}) _⦋d⦌),
      ContainsAdj j φ →
      ∀ (i : Fin (m + 3)) (hi : i ≠ j) (ψ : ⦋d⦌ ⟶ ⦋m + 1⦌),
        SSet.stdSimplex.objEquiv φ = ψ ≫ SimplexCategory.δ i →
        S.map ψ.op (faces i hi) ∈ thinY d hd := by
    intro d hd φ hφ i _ ψ hψ
    dsimp only [faces]
    rw [δ_eq_map, map_map, ← hψ]
    by_cases hlt : d < m + 2
    · exact (hadj d hd hlt φ hφ).2
    · have hni : ¬ Function.Injective (SSet.stdSimplex.objEquiv φ).toOrderHom := by
        intro hinj
        have hle : d + 1 ≤ m + 3 := by
          have := Fintype.card_le_of_injective _ hinj; simp at this; omega
        have heq_d : d = m + 2 := by omega
        subst heq_d
        have hid := eq_id_of_injective_endo (SSet.stdSimplex.objEquiv φ) hinj
        have h1 := congrArg (fun u => u.toOrderHom i) (hid.symm.trans hψ)
        exact Fin.succAbove_ne i (ψ.toOrderHom i) h1.symm
      exact degY d hd (map_mem_degenerate_of_not_injective _ hni Z)
  obtain ⟨τ, hτ_Y, hτ_faces⟩ := horn_fill_simplex (m := m) hY j faces hcompat hadm
  exact (hComp j hj1 (by omega) Z τ hZ hτ_Y (fun i hi => (hτ_faces i hi).symm) hadj).1

/-- Inductive pair-collapse condition on `σ : S _⦋m + 2⦌`: every face `S.δ i σ` with `i < t'`
collapses vertices `t' - 1` and `t'` (corresponding to vertices `t'` and `t' + 1` of `σ`). -/
def CollapsePair {S : SSet.{0}} {m : ℕ} (t' : ℕ) (σ : S _⦋m + 2⦌) : Prop :=
  ∀ (i : Fin (m + 3)), i.1 < t' →
    ∃ (h : t' - 1 < m + 1) (u : S _⦋m⦌), S.δ i σ = S.σ ⟨t' - 1, h⟩ u

/-- If `CollapsePair t' σ` holds, `φ : Δ[t' + s + 2] _⦋d⦌` contains `t'` and `t' + 1`, and
`φ` misses some `i < t'`, then `S.map (objEquiv φ ≫ restrFull t' r B hB).op σ` is degenerate. -/
lemma map_restrFull_degenerate_of_collapse {S : SSet.{0}} {t' r s d : ℕ}
    (B : Finset (Fin r)) (hB : B.card = s) (σ : S _⦋t' + r + 2⦌)
    (hcol : CollapsePair t' σ)
    (φ : (Δ[t' + s + 2] : SSet.{0}) _⦋d⦌)
    (ht0 : (⟨t', by omega⟩ : Fin (t' + s + 3)) ∈ Set.range φ)
    (ht1 : (⟨t' + 1, by omega⟩ : Fin (t' + s + 3)) ∈ Set.range φ)
    (i : Fin (t' + s + 3)) (hi : i.1 < t') (hi_not : i ∉ Set.range φ) :
    S.map (SSet.stdSimplex.objEquiv φ ≫ restrFull t' r B hB).op σ ∈ S.degenerate d := by
  let i' : Fin (t' + r + 3) := ⟨i.1, by omega⟩
  have hi'_not : i' ∉ Set.range (SSet.stdSimplex.objEquiv φ ≫ restrFull t' r B hB).toOrderHom := by
    rintro ⟨x, hx⟩
    apply hi_not
    refine ⟨x, ?_⟩
    have h1 : ((restrFull t' r B hB).toOrderHom (φ x)).1 = i.1 := congrArg Fin.val hx
    rw [restrFull_val] at h1
    apply Fin.ext
    split_ifs at h1 <;> omega
  obtain ⟨θ, hθ⟩ := factor_through_δ i' (SSet.stdSimplex.objEquiv φ ≫ restrFull t' r B hB) hi'_not
  rw [← hθ, ← map_map, ← δ_eq_map]
  obtain ⟨hbound, u, hu⟩ := hcol i' hi
  rw [hu, σ_eq_map, map_map]
  have hmem_t0 : (⟨t' - 1, by omega⟩ : Fin (t' + r + 2)) ∈ Set.range θ.toOrderHom := by
    obtain ⟨x, hx⟩ := ht0
    refine ⟨x, ?_⟩
    have h1 := congrArg (fun f => (f.toOrderHom x).1) hθ
    simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
      δ_val, restrFull_val] at h1
    have hφx : ((SSet.stdSimplex.objEquiv φ).toOrderHom x).1 = t' := congrArg Fin.val hx
    have hlt : ((SSet.stdSimplex.objEquiv φ).toOrderHom x).1 < t' + 3 := by omega
    rw [dif_pos hlt, hφx] at h1
    apply Fin.ext; dsimp only [i'] at h1 ⊢; split_ifs at h1 <;> omega
  have hmem_t1 : (⟨t', by omega⟩ : Fin (t' + r + 2)) ∈ Set.range θ.toOrderHom := by
    obtain ⟨x, hx⟩ := ht1
    refine ⟨x, ?_⟩
    have h1 := congrArg (fun f => (f.toOrderHom x).1) hθ
    simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
      δ_val, restrFull_val] at h1
    have hφx : ((SSet.stdSimplex.objEquiv φ).toOrderHom x).1 = t' + 1 := congrArg Fin.val hx
    have hlt : ((SSet.stdSimplex.objEquiv φ).toOrderHom x).1 < t' + 3 := by omega
    rw [dif_pos hlt, hφx] at h1
    apply Fin.ext; dsimp only [i'] at h1 ⊢; split_ifs at h1 <;> omega
  have hni := not_injective_comp_of_collapse θ (SimplexCategory.σ ⟨t' - 1, hbound⟩)
    (show (⟨t' - 1, by omega⟩ : Fin (t' + r + 2)) ≠ ⟨t', by omega⟩ by
      intro h; have := congrArg Fin.val h; dsimp at this; omega)
    hmem_t0 hmem_t1 (by apply Fin.ext; simp only [σ_val]; split_ifs <;> omega)
  exact map_mem_degenerate_of_not_injective _ hni u

/-- Degeneracy of any `ContainsAdj (t' + 1)` face of `G(B)` that factors through `d_i G(B)`
for `i < t'`. -/
lemma map_G_face_lt_degenerate {S : SSet.{0}} {t' r s d : ℕ}
    (B : Finset (Fin r)) (hB : B.card = s) (σ : S _⦋t' + r + 2⦌)
    (hcol : CollapsePair t' σ)
    (φ : (Δ[t' + s + 3] : SSet.{0}) _⦋d⦌)
    (hφ : ContainsAdj ⟨t' + 1, by omega⟩ φ)
    (i : Fin (t' + s + 4)) (hi : i.1 < t')
    (ψ : ⦋d⦌ ⟶ ⦋t' + s + 2⦌) (hψ : SSet.stdSimplex.objEquiv φ = ψ ≫ SimplexCategory.δ i) :
    S.map ψ.op (S.σ ⟨t' + 1, by omega⟩
      (S.δ ⟨i.1, by omega⟩ (S.map (restrFull t' r B hB).op σ))) ∈ S.degenerate d := by
  have hpull : ∀ (v : Fin (t' + s + 3)), i.1 ≤ v.1 →
      (⟨v.1 + 1, by omega⟩ : Fin (t' + s + 4)) ∈ Set.range φ → v ∈ Set.range ψ.toOrderHom := by
    intro v hv ⟨x, hx⟩
    refine ⟨x, ?_⟩
    have h1 := congrArg (fun f => (f.toOrderHom x).1) hψ
    simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
      δ_val] at h1
    have hφx : ((SSet.stdSimplex.objEquiv φ).toOrderHom x).1 = v.1 + 1 := congrArg Fin.val hx
    rw [hφx] at h1
    apply Fin.ext; split_ifs at h1 <;> omega
  by_cases ht3 : (⟨t' + 3, by omega⟩ : Fin (t' + s + 4)) ∈ Set.range φ
  · rw [σ_eq_map, map_map]
    have hm1 := hpull ⟨t' + 1, by omega⟩ (by dsimp; omega) (hφ ⟨t' + 2, by omega⟩ (by dsimp; omega))
    have hm2 := hpull ⟨t' + 2, by omega⟩ (by dsimp; omega) ht3
    have hni := not_injective_comp_of_collapse ψ (SimplexCategory.σ ⟨t' + 1, by omega⟩)
      (show (⟨t' + 1, by omega⟩ : Fin (t' + s + 3)) ≠ ⟨t' + 2, by omega⟩ by
        intro h; have := congrArg Fin.val h; dsimp at this; omega)
      hm1 hm2 (by apply Fin.ext; simp [σ_val])
    exact map_mem_degenerate_of_not_injective _ hni _
  · have hnot : (⟨t' + 2, by omega⟩ : Fin (t' + s + 3)) ∉ Set.range ψ.toOrderHom := by
      rintro ⟨x, hx⟩
      apply ht3
      refine ⟨x, ?_⟩
      have h1 := congrArg (fun f => (f.toOrderHom x).1) hψ
      simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
        δ_val] at h1
      have hψx : (ψ.toOrderHom x).1 = t' + 2 := congrArg Fin.val hx
      rw [hψx, if_neg (by omega)] at h1
      exact Fin.ext h1
    obtain ⟨θ, hθ⟩ := factor_through_δ ⟨t' + 2, by omega⟩ ψ hnot
    rw [← hθ, ← map_map, ← δ_eq_map, δ_σ_eq_succ ⟨t' + 2, by omega⟩ ⟨t' + 1, by omega⟩ rfl,
      δ_eq_map, map_map, map_map]
    let φ' : (Δ[t' + s + 2] : SSet.{0}) _⦋d⦌ :=
      SSet.stdSimplex.objEquiv.symm (θ ≫ SimplexCategory.δ ⟨i.1, by omega⟩)
    have hφ'_eq : SSet.stdSimplex.objEquiv φ' = θ ≫ SimplexCategory.δ ⟨i.1, by omega⟩ :=
      Equiv.apply_symm_apply _ _
    have hθ_pull : ∀ (v : Fin (t' + s + 2)), v.1 < t' + 2 →
        (⟨v.1, by omega⟩ : Fin (t' + s + 3)) ∈ Set.range ψ.toOrderHom →
        v ∈ Set.range θ.toOrderHom := by
      intro v hv ⟨x, hx⟩
      refine ⟨x, ?_⟩
      have h1 := congrArg (fun f => (f.toOrderHom x).1) hθ
      simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
        δ_val] at h1
      have hψx : (ψ.toOrderHom x).1 = v.1 := congrArg Fin.val hx
      rw [hψx] at h1
      apply Fin.ext; split_ifs at h1 <;> omega
    have ht'_eq : (⟨(⟨t' - 1, by omega⟩ : Fin (t' + s + 3)).1 + 1, by omega⟩ :
        Fin (t' + s + 4)) = ⟨t', by omega⟩ := Fin.ext (by dsimp; omega)
    have hψ_t0 := hpull ⟨t' - 1, by omega⟩ (by dsimp; omega)
      (ht'_eq ▸ hφ ⟨t', by omega⟩ (by dsimp; omega))
    have hψ_t1 := hpull ⟨t', by omega⟩ (by dsimp; omega)
      (hφ ⟨t' + 1, by omega⟩ (by dsimp; omega))
    have ht0' : (⟨t', by omega⟩ : Fin (t' + s + 3)) ∈ Set.range φ' := by
      obtain ⟨x, hx⟩ := hθ_pull ⟨t' - 1, by omega⟩ (by dsimp; omega) hψ_t0
      refine ⟨x, ?_⟩
      apply Fin.ext
      change ((θ ≫ SimplexCategory.δ ⟨i.1, by omega⟩).toOrderHom x).1 = t'
      simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
        δ_val, hx]
      split_ifs <;> omega
    have ht1' : (⟨t' + 1, by omega⟩ : Fin (t' + s + 3)) ∈ Set.range φ' := by
      obtain ⟨x, hx⟩ := hθ_pull ⟨t', by omega⟩ (by dsimp; omega) hψ_t1
      refine ⟨x, ?_⟩
      apply Fin.ext
      change ((θ ≫ SimplexCategory.δ ⟨i.1, by omega⟩).toOrderHom x).1 = t' + 1
      simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
        δ_val, hx]
      split_ifs <;> omega
    have hi_not' : (⟨i.1, by omega⟩ : Fin (t' + s + 3)) ∉ Set.range φ' := by
      rintro ⟨x, hx⟩
      change (⟨i.1, by omega⟩ : Fin (t' + s + 3)).succAbove (θ.toOrderHom x) =
        ⟨i.1, by omega⟩ at hx
      exact Fin.succAbove_ne (⟨i.1, by omega⟩ : Fin (t' + s + 3)) (θ.toOrderHom x) hx
    rw [← hφ'_eq]
    exact map_restrFull_degenerate_of_collapse B hB σ hcol φ' ht0' ht1' ⟨i.1, by omega⟩ hi hi_not'

/-- Level-`s` inductive family `(H, G)` over all `s`-element subsets `B ⊆ Fin r`. -/
structure HGFamily {S : SSet.{0}} (thinX thinY : ∀ d, 1 ≤ d → Set (S _⦋d⦌))
    (t' r : ℕ) (σ : S _⦋t' + r + 2⦌) (s : ℕ) where
  H : ∀ (B : Finset (Fin r)), B.card = s → S _⦋t' + s + 2⦌
  G : ∀ (B : Finset (Fin r)), B.card = s → S _⦋t' + s + 3⦌
  H_thin : ∀ B hB, H B hB ∈ thinX (t' + s + 2) (by omega) ∧ H B hB ∈ thinY (t' + s + 2) (by omega)
  H_adj : ∀ B hB (d : ℕ) (hd : 1 ≤ d), d < t' + s + 2 →
    ∀ φ : (Δ[t' + s + 2] : SSet.{0}) _⦋d⦌, ContainsAdj ⟨t' + 1, by omega⟩ φ →
      S.map (SSet.stdSimplex.objEquiv φ).op (H B hB) ∈ thinX d hd ∧
      S.map (SSet.stdSimplex.objEquiv φ).op (H B hB) ∈ thinY d hd
  H_δ_lt : ∀ B hB (i : Fin (t' + s + 3)), i.1 < t' + 1 →
    S.δ i (H B hB) = S.δ i (S.map (restrFull t' r B hB).op σ)
  H_δ_t2 : ∀ B hB,
    S.δ ⟨t' + 2, by omega⟩ (H B hB) = S.δ ⟨t' + 2, by omega⟩ (S.map (restrFull t' r B hB).op σ)
  H_pair : ∀ (B1 B2 : Finset (Fin r)) (h1 : B1.card = s) (h2 : B2.card = s) (q1 q2 : Fin s),
    B1.erase (B1.orderEmbOfFin h1 q1) = B2.erase (B2.orderEmbOfFin h2 q2) →
    S.δ ⟨t' + 3 + q1.1, by omega⟩ (H B1 h1) = S.δ ⟨t' + 3 + q2.1, by omega⟩ (H B2 h2)
  G_thin : ∀ B hB, G B hB ∈ thinX (t' + s + 3) (by omega) ∧ G B hB ∈ thinY (t' + s + 3) (by omega)
  G_adj : ∀ B hB (d : ℕ) (hd : 1 ≤ d), d < t' + s + 3 →
    ∀ φ : (Δ[t' + s + 3] : SSet.{0}) _⦋d⦌, ContainsAdj ⟨t' + 1, by omega⟩ φ →
      S.map (SSet.stdSimplex.objEquiv φ).op (G B hB) ∈ thinX d hd ∧
      S.map (SSet.stdSimplex.objEquiv φ).op (G B hB) ∈ thinY d hd
  G_δ_lt : ∀ B hB (i : Fin (t' + s + 4)) (hi : i.1 < t' + 1),
    S.δ i (G B hB) =
      S.σ ⟨t' + 1, by omega⟩ (S.δ ⟨i.1, by omega⟩ (S.map (restrFull t' r B hB).op σ))
  G_δ_t2 : ∀ B hB,
    S.δ ⟨t' + 2, by omega⟩ (G B hB) = S.map (restrFull t' r B hB).op σ
  G_δ_t3 : ∀ B hB,
    S.δ ⟨t' + 3, by omega⟩ (G B hB) = H B hB
  G_pair : ∀ (B1 B2 : Finset (Fin r)) (h1 : B1.card = s) (h2 : B2.card = s) (q1 q2 : Fin s),
    B1.erase (B1.orderEmbOfFin h1 q1) = B2.erase (B2.orderEmbOfFin h2 q2) →
    S.δ ⟨t' + 4 + q1.1, by omega⟩ (G B1 h1) = S.δ ⟨t' + 4 + q2.1, by omega⟩ (G B2 h2)

lemma build_H_base {n t' r : ℕ} {S : SSet.{0}}
    {thinX thinY : ∀ (d : ℕ), 1 ≤ d → Set (S _⦋d⦌)}
    {degX : ∀ (d : ℕ) (hd : 1 ≤ d), S.degenerate d ⊆ thinX d hd}
    {degY : ∀ (d : ℕ) (hd : 1 ≤ d), S.degenerate d ⊆ thinY d hd}
    (hX : IsSatComplicialSet n ⟨S, thinX, degX⟩)
    (hY : IsSatComplicialSet n ⟨S, thinY, degY⟩)
    (hComp : ∀ m : ℕ, CompProp S thinX thinY m)
    (σ : S _⦋t' + r + 2⦌) (hcol : CollapsePair t' σ)
    (B : Finset (Fin r)) (hB : B.card = 0) :
    ∃ H0 : S _⦋t' + 0 + 2⦌,
      (H0 ∈ thinX (t' + 0 + 2) (by omega) ∧ H0 ∈ thinY (t' + 0 + 2) (by omega)) ∧
      (∀ (d : ℕ) (hd : 1 ≤ d), d < t' + 0 + 2 →
        ∀ φ : (Δ[t' + 0 + 2] : SSet.{0}) _⦋d⦌, ContainsAdj ⟨t' + 1, by omega⟩ φ →
          S.map (SSet.stdSimplex.objEquiv φ).op H0 ∈ thinX d hd ∧
          S.map (SSet.stdSimplex.objEquiv φ).op H0 ∈ thinY d hd) ∧
      (∀ i : Fin (t' + 0 + 3), i.1 < t' + 1 →
        S.δ i H0 = S.δ i (S.map (restrFull t' r B hB).op σ)) ∧
      S.δ ⟨t' + 2, by omega⟩ H0 = S.δ ⟨t' + 2, by omega⟩ (S.map (restrFull t' r B hB).op σ) := by
  let σB : S _⦋t' + 0 + 2⦌ := S.map (restrFull t' r B hB).op σ
  let j0 : Fin (t' + 0 + 3) := ⟨t' + 1, by omega⟩
  let faces : ∀ i : Fin (t' + 0 + 3), i ≠ j0 → S _⦋t' + 0 + 1⦌ := fun i _ => S.δ i σB
  have hcompat : ∀ (a b : Fin (t' + 0 + 3)) (ha : a ≠ j0) (hb : b ≠ j0) (hab : a < b),
      S.δ (b.pred (Fin.ne_zero_of_lt hab)) (faces a ha) =
      S.δ (a.castPred (Fin.ne_last_of_lt hab)) (faces b hb) :=
    fun a b _ _ hab => δ_δ_of_lt hab σB
  have hdeg_face : ∀ (d : ℕ) (φ : (Δ[t' + 0 + 2] : SSet.{0}) _⦋d⦌),
      ContainsAdj j0 φ →
      ∀ (i : Fin (t' + 0 + 3)) (hi : i ≠ j0) (ψ : ⦋d⦌ ⟶ ⦋t' + 0 + 1⦌),
        SSet.stdSimplex.objEquiv φ = ψ ≫ SimplexCategory.δ i →
        S.map ψ.op (faces i hi) ∈ S.degenerate d := by
    intro d φ hφ i hi ψ hψ
    have hi_not : i ∉ Set.range φ := by
      rintro ⟨x, hx⟩
      have h1 := congrArg (fun f => f.toOrderHom x) hψ
      exact Fin.succAbove_ne i (ψ.toOrderHom x) (h1.symm.trans hx)
    have hilt : i.1 < t' := by
      have hn0 : i.1 ≠ t' := fun h => hi_not (hφ i (by dsimp [j0]; omega))
      have hn1 : i.1 ≠ t' + 1 := fun h => hi (Fin.ext h)
      have hn2 : i.1 ≠ t' + 2 := fun h => hi_not (hφ i (by dsimp [j0]; omega))
      omega
    dsimp only [faces, σB]
    rw [δ_eq_map, map_map, map_map, ← hψ]
    exact map_restrFull_degenerate_of_collapse B hB σ hcol φ
      (hφ ⟨t', by omega⟩ (by dsimp [j0]; omega))
      (hφ ⟨t' + 1, by omega⟩ (by dsimp [j0]; omega)) i hilt hi_not
  obtain ⟨H0, hH0_X, hH0_faces⟩ := horn_fill_simplex (m := t' + 0) hX j0 faces hcompat
    (fun d hd φ hφ i hi ψ hψ => degX d hd (hdeg_face d φ hφ i hi ψ hψ))
  have hH0_adj : ∀ (d : ℕ) (hd : 1 ≤ d), d < t' + 0 + 2 →
      ∀ φ : (Δ[t' + 0 + 2] : SSet.{0}) _⦋d⦌, ContainsAdj j0 φ →
        S.map (SSet.stdSimplex.objEquiv φ).op H0 ∈ thinX d hd ∧
        S.map (SSet.stdSimplex.objEquiv φ).op H0 ∈ thinY d hd := by
    intro d hd hlt φ hφ
    have hcard1 : (Finset.univ.image (φ : Fin (d + 1) → Fin (t' + 0 + 3))).card ≤ d + 1 :=
      Finset.card_image_le.trans (by simp)
    have hcard : (Finset.univ.image (φ : Fin (d + 1) → Fin (t' + 0 + 3))).card <
        (Finset.univ : Finset (Fin (t' + 0 + 3))).card :=
      hcard1.trans_lt (by rw [Finset.card_fin]; omega)
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    have hi_not : i ∉ Set.range (SSet.stdSimplex.objEquiv φ).toOrderHom :=
      fun ⟨x, hx⟩ => hi (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, hx⟩)
    have hij : i ≠ j0 := by rintro rfl; exact hi_not (hφ j0 ⟨by omega, by omega⟩)
    obtain ⟨ψ, hψ⟩ := factor_through_δ i (SSet.stdSimplex.objEquiv φ) hi_not
    rw [← hψ, ← map_map, ← δ_eq_map, hH0_faces i hij]
    have hdeg := hdeg_face d φ hφ i hij ψ hψ.symm
    exact ⟨degX d hd hdeg, degY d hd hdeg⟩
  have hH0_Y : H0 ∈ thinY (t' + 0 + 2) (by omega) :=
    upgrade_at_inner hY (hComp (t' + 0)) j0 (by dsimp [j0]; omega) (by dsimp [j0]; omega)
      H0 hH0_X hH0_adj
  refine ⟨H0, ⟨hH0_X, hH0_Y⟩, hH0_adj, ?_, ?_⟩
  · intro i hi
    exact hH0_faces i (fun h => by have := congrArg Fin.val h; dsimp [j0] at this; omega)
  · exact hH0_faces ⟨t' + 2, by omega⟩
      (fun h => by have := congrArg Fin.val h; dsimp [j0] at this; omega)

lemma build_G_base {n t' r : ℕ} {S : SSet.{0}}
    {thinX thinY : ∀ (d : ℕ), 1 ≤ d → Set (S _⦋d⦌)}
    {degX : ∀ (d : ℕ) (hd : 1 ≤ d), S.degenerate d ⊆ thinX d hd}
    {degY : ∀ (d : ℕ) (hd : 1 ≤ d), S.degenerate d ⊆ thinY d hd}
    (hX : IsSatComplicialSet n ⟨S, thinX, degX⟩)
    (hY : IsSatComplicialSet n ⟨S, thinY, degY⟩)
    (hComp : ∀ m : ℕ, CompProp S thinX thinY m)
    (σ : S _⦋t' + r + 2⦌) (hcol : CollapsePair t' σ)
    (B : Finset (Fin r)) (hB : B.card = 0)
    (H0 : S _⦋t' + 0 + 2⦌)
    (hH0_thin : H0 ∈ thinX (t' + 0 + 2) (by omega) ∧ H0 ∈ thinY (t' + 0 + 2) (by omega))
    (hH0_adj : ∀ (d : ℕ) (hd : 1 ≤ d), d < t' + 0 + 2 →
      ∀ φ : (Δ[t' + 0 + 2] : SSet.{0}) _⦋d⦌, ContainsAdj ⟨t' + 1, by omega⟩ φ →
        S.map (SSet.stdSimplex.objEquiv φ).op H0 ∈ thinX d hd ∧
        S.map (SSet.stdSimplex.objEquiv φ).op H0 ∈ thinY d hd)
    (hH0_lt : ∀ i : Fin (t' + 0 + 3), i.1 < t' + 1 →
      S.δ i H0 = S.δ i (S.map (restrFull t' r B hB).op σ))
    (hH0_t2 : S.δ ⟨t' + 2, by omega⟩ H0 =
      S.δ ⟨t' + 2, by omega⟩ (S.map (restrFull t' r B hB).op σ)) :
    ∃ G0 : S _⦋t' + 0 + 3⦌,
      (G0 ∈ thinX (t' + 0 + 3) (by omega) ∧ G0 ∈ thinY (t' + 0 + 3) (by omega)) ∧
      (∀ (d : ℕ) (hd : 1 ≤ d), d < t' + 0 + 3 →
        ∀ φ : (Δ[t' + 0 + 3] : SSet.{0}) _⦋d⦌, ContainsAdj ⟨t' + 1, by omega⟩ φ →
          S.map (SSet.stdSimplex.objEquiv φ).op G0 ∈ thinX d hd ∧
          S.map (SSet.stdSimplex.objEquiv φ).op G0 ∈ thinY d hd) ∧
      (∀ (i : Fin (t' + 0 + 4)) (hi : i.1 < t' + 1),
        S.δ i G0 = S.σ ⟨t' + 1, by omega⟩
          (S.δ ⟨i.1, by omega⟩ (S.map (restrFull t' r B hB).op σ))) ∧
      S.δ ⟨t' + 2, by omega⟩ G0 = S.map (restrFull t' r B hB).op σ ∧
      S.δ ⟨t' + 3, by omega⟩ G0 = H0 := by
  let σB : S _⦋t' + 0 + 2⦌ := S.map (restrFull t' r B hB).op σ
  let j0 : Fin (t' + 0 + 4) := ⟨t' + 1, by omega⟩
  let faces : ∀ i : Fin (t' + 0 + 4), i ≠ j0 → S _⦋t' + 0 + 2⦌ := fun i hi =>
    if h3 : i.1 = t' + 3 then H0
    else if h2 : i.1 = t' + 2 then σB
    else S.σ ⟨t' + 1, by omega⟩ (S.δ ⟨i.1, by
      have : i.1 ≠ t' + 1 := fun h => hi (Fin.ext h); omega⟩ σB)
  have hcompat : ∀ (a b : Fin (t' + 0 + 4)) (ha : a ≠ j0) (hb : b ≠ j0) (hab : a < b),
      S.δ (b.pred (Fin.ne_zero_of_lt hab)) (faces a ha) =
      S.δ (a.castPred (Fin.ne_last_of_lt hab)) (faces b hb) := by
    intro a b ha hb hab
    have hab' : a.1 < b.1 := hab
    have ha1 : a.1 ≠ t' + 1 := fun h => ha (Fin.ext h)
    have hb1 : b.1 ≠ t' + 1 := fun h => hb (Fin.ext h)
    dsimp only [faces]
    rw [dif_neg (by omega)]
    by_cases ha2 : a.1 = t' + 2
    · rw [dif_pos ha2, dif_pos (by omega)]
      have hbp : b.pred (Fin.ne_zero_of_lt hab) = ⟨t' + 2, by omega⟩ := Fin.ext (by simp; omega)
      have hap : a.castPred (Fin.ne_last_of_lt hab) = ⟨t' + 2, by omega⟩ := Fin.ext (by simp; omega)
      rw [hbp, hap, hH0_t2]
    · rw [dif_neg ha2]
      by_cases hb3 : b.1 = t' + 3
      · rw [dif_pos hb3]
        have hbp : b.pred (Fin.ne_zero_of_lt hab) = ⟨t' + 2, by omega⟩ := Fin.ext (by simp; omega)
        have hap : a.castPred (Fin.ne_last_of_lt hab) = ⟨a.1, by omega⟩ := Fin.ext rfl
        rw [hbp, hap, δ_σ_eq_succ ⟨t' + 2, by omega⟩ ⟨t' + 1, by omega⟩ rfl,
          hH0_lt ⟨a.1, by omega⟩ (by dsimp; omega)]
      · rw [dif_neg hb3]
        by_cases hb2 : b.1 = t' + 2
        · rw [dif_pos hb2]
          have hbp : b.pred (Fin.ne_zero_of_lt hab) = ⟨t' + 1, by omega⟩ := Fin.ext (by simp; omega)
          have hap : a.castPred (Fin.ne_last_of_lt hab) = ⟨a.1, by omega⟩ := Fin.ext rfl
          rw [hbp, hap, δ_σ_eq_self ⟨t' + 1, by omega⟩ ⟨t' + 1, by omega⟩ rfl]
        · rw [dif_neg hb2]
          rw [δ_σ_comm_lt _ _ (by simp; omega), δ_σ_comm_lt _ _ (by simp; omega)]
          have hlt : (⟨a.1, by omega⟩ : Fin (t' + 0 + 3)) < ⟨b.1, by omega⟩ := hab'
          have hdd := δ_δ_of_lt hlt σB
          have h1 : (⟨b.1, by omega⟩ : Fin (t' + 0 + 3)).pred (Fin.ne_zero_of_lt hlt) =
              ⟨(b.pred (Fin.ne_zero_of_lt hab)).1, by simp; omega⟩ := Fin.ext (by simp)
          have h2 : (⟨a.1, by omega⟩ : Fin (t' + 0 + 3)).castPred (Fin.ne_last_of_lt hlt) =
              ⟨(a.castPred (Fin.ne_last_of_lt hab)).1, by simp; omega⟩ := Fin.ext (by simp)
          rw [h1, h2] at hdd
          rw [hdd]
  have hadm_both : ∀ (d : ℕ) (hd : 1 ≤ d) (φ : (Δ[t' + 0 + 3] : SSet.{0}) _⦋d⦌),
      ContainsAdj j0 φ →
      ∀ (i : Fin (t' + 0 + 4)) (hi : i ≠ j0) (ψ : ⦋d⦌ ⟶ ⦋t' + 0 + 2⦌),
        SSet.stdSimplex.objEquiv φ = ψ ≫ SimplexCategory.δ i →
        S.map ψ.op (faces i hi) ∈ thinX d hd ∧ S.map ψ.op (faces i hi) ∈ thinY d hd := by
    intro d hd φ hφ i hi ψ hψ
    have hi_not : i ∉ Set.range φ := by
      rintro ⟨x, hx⟩
      have h1 := congrArg (fun f => f.toOrderHom x) hψ
      exact Fin.succAbove_ne i (ψ.toOrderHom x) (h1.symm.trans hx)
    have hi0 : i.1 ≠ t' := fun h => hi_not (hφ i (by dsimp [j0]; omega))
    have hi1 : i.1 ≠ t' + 1 := fun h => hi (Fin.ext h)
    have hi2 : i.1 ≠ t' + 2 := fun h => hi_not (hφ i (by dsimp [j0]; omega))
    dsimp only [faces]
    by_cases hi3 : i.1 = t' + 3
    · rw [dif_pos hi3]
      by_cases hlt : d < t' + 0 + 2
      · apply hH0_adj d hd hlt (SSet.stdSimplex.objEquiv.symm ψ)
        intro z hz
        have hz_lt : z.1 < t' + 3 := by dsimp at hz; omega
        obtain ⟨x, hx⟩ := hφ ⟨z.1, by omega⟩ (by dsimp [j0] at hz ⊢; omega)
        refine ⟨x, ?_⟩
        have h1 := congrArg (fun f => (f.toOrderHom x).1) hψ
        simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
          δ_val] at h1
        have hφx : ((SSet.stdSimplex.objEquiv φ).toOrderHom x).1 = z.1 := congrArg Fin.val hx
        rw [hφx] at h1
        apply Fin.ext; change (ψ.toOrderHom x).1 = z.1; split_ifs at h1 <;> omega
      · by_cases hinj : Function.Injective ψ.toOrderHom
        · have heq_d : d = t' + 0 + 2 := by
            have := Fintype.card_le_of_injective _ hinj; simp at this; omega
          subst heq_d
          rw [eq_id_of_injective_endo ψ hinj]
          have hmap : S.map (𝟙 ⦋t' + 0 + 2⦌).op H0 = H0 := by simp
          rw [hmap]
          exact hH0_thin
        · have hdeg := map_mem_degenerate_of_not_injective ψ hinj H0
          exact ⟨degX d hd hdeg, degY d hd hdeg⟩
    · rw [dif_neg hi3, dif_neg hi2]
      have hdeg := map_G_face_lt_degenerate B hB σ hcol φ hφ i (by omega) ψ hψ
      exact ⟨degX d hd hdeg, degY d hd hdeg⟩
  obtain ⟨G0, hG0_X, hG0_faces⟩ := horn_fill_simplex (m := t' + 0 + 1) hX j0 faces hcompat
    (fun d hd φ hφ i hi ψ hψ => (hadm_both d hd φ hφ i hi ψ hψ).1)
  have hG0_adj : ∀ (d : ℕ) (hd : 1 ≤ d), d < t' + 0 + 3 →
      ∀ φ : (Δ[t' + 0 + 3] : SSet.{0}) _⦋d⦌, ContainsAdj j0 φ →
        S.map (SSet.stdSimplex.objEquiv φ).op G0 ∈ thinX d hd ∧
        S.map (SSet.stdSimplex.objEquiv φ).op G0 ∈ thinY d hd := by
    intro d hd hlt φ hφ
    have hcard1 : (Finset.univ.image (φ : Fin (d + 1) → Fin (t' + 0 + 4))).card ≤ d + 1 :=
      Finset.card_image_le.trans (by simp)
    have hcard : (Finset.univ.image (φ : Fin (d + 1) → Fin (t' + 0 + 4))).card <
        (Finset.univ : Finset (Fin (t' + 0 + 4))).card :=
      hcard1.trans_lt (by rw [Finset.card_fin]; omega)
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    have hi_not : i ∉ Set.range (SSet.stdSimplex.objEquiv φ).toOrderHom :=
      fun ⟨x, hx⟩ => hi (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, hx⟩)
    have hij : i ≠ j0 := by rintro rfl; exact hi_not (hφ j0 ⟨by omega, by omega⟩)
    obtain ⟨ψ, hψ⟩ := factor_through_δ i (SSet.stdSimplex.objEquiv φ) hi_not
    rw [← hψ, ← map_map, ← δ_eq_map, hG0_faces i hij]
    exact hadm_both d hd φ hφ i hij ψ hψ.symm
  have hG0_Y : G0 ∈ thinY (t' + 0 + 3) (by omega) :=
    upgrade_at_inner hY (hComp (t' + 0 + 1)) j0 (by dsimp [j0]; omega) (by dsimp [j0]; omega)
      G0 hG0_X hG0_adj
  refine ⟨G0, ⟨hG0_X, hG0_Y⟩, hG0_adj, ?_, ?_, ?_⟩
  · intro i hi
    have h := hG0_faces i (fun h => by have := congrArg Fin.val h; dsimp [j0] at this; omega)
    dsimp only [faces] at h; rw [dif_neg (by omega), dif_neg (by omega)] at h; exact h
  · have h := hG0_faces ⟨t' + 2, by omega⟩
      (fun h => by have := congrArg Fin.val h; dsimp [j0] at this; omega)
    dsimp only [faces] at h; rw [dif_neg (by omega), dif_pos rfl] at h; exact h
  · have h := hG0_faces ⟨t' + 3, by omega⟩
      (fun h => by have := congrArg Fin.val h; dsimp [j0] at this; omega)
    dsimp only [faces] at h; rw [dif_pos rfl] at h; exact h

lemma build_H_step {n t' r s : ℕ} {S : SSet.{0}}
    {thinX thinY : ∀ (d : ℕ), 1 ≤ d → Set (S _⦋d⦌)}
    {degX : ∀ (d : ℕ) (hd : 1 ≤ d), S.degenerate d ⊆ thinX d hd}
    {degY : ∀ (d : ℕ) (hd : 1 ≤ d), S.degenerate d ⊆ thinY d hd}
    (hX : IsSatComplicialSet n ⟨S, thinX, degX⟩)
    (hY : IsSatComplicialSet n ⟨S, thinY, degY⟩)
    (hComp : ∀ m : ℕ, CompProp S thinX thinY m)
    (σ : S _⦋t' + r + 2⦌) (hcol : CollapsePair t' σ)
    (fam : HGFamily thinX thinY t' r σ s)
    (B : Finset (Fin r)) (hB : B.card = s + 1) :
    ∃ H1 : S _⦋t' + (s + 1) + 2⦌,
      (H1 ∈ thinX (t' + (s + 1) + 2) (by omega) ∧ H1 ∈ thinY (t' + (s + 1) + 2) (by omega)) ∧
      (∀ (d : ℕ) (hd : 1 ≤ d), d < t' + (s + 1) + 2 →
        ∀ φ : (Δ[t' + (s + 1) + 2] : SSet.{0}) _⦋d⦌, ContainsAdj ⟨t' + 1, by omega⟩ φ →
          S.map (SSet.stdSimplex.objEquiv φ).op H1 ∈ thinX d hd ∧
          S.map (SSet.stdSimplex.objEquiv φ).op H1 ∈ thinY d hd) ∧
      (∀ i : Fin (t' + (s + 1) + 3), i.1 < t' + 1 →
        S.δ i H1 = S.δ i (S.map (restrFull t' r B hB).op σ)) ∧
      S.δ ⟨t' + 2, by omega⟩ H1 = S.δ ⟨t' + 2, by omega⟩ (S.map (restrFull t' r B hB).op σ) ∧
      (∀ (q : Fin (s + 1)) (hBe : (B.erase (B.orderEmbOfFin hB q)).card = s),
        S.δ ⟨t' + 3 + q.1, by omega⟩ H1 = fam.H (B.erase (B.orderEmbOfFin hB q)) hBe) := by
  let σB : S _⦋t' + (s + 1) + 2⦌ := S.map (restrFull t' r B hB).op σ
  let j0 : Fin (t' + (s + 1) + 3) := ⟨t' + 1, by omega⟩
  have hcard_er : ∀ q : Fin (s + 1), (B.erase (B.orderEmbOfFin hB q)).card = s := fun q => by
    rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem B hB q), hB]; omega
  let faces : ∀ i : Fin (t' + (s + 1) + 3), i ≠ j0 → S _⦋t' + s + 2⦌ := fun i _ =>
    if h : t' + 3 ≤ i.1 then
      let q : Fin (s + 1) := ⟨i.1 - (t' + 3), by omega⟩
      fam.H (B.erase (B.orderEmbOfFin hB q)) (hcard_er q)
    else S.δ i σB
  have hcompat : ∀ (a b : Fin (t' + (s + 1) + 3)) (ha : a ≠ j0) (hb : b ≠ j0) (hab : a < b),
      S.δ (b.pred (Fin.ne_zero_of_lt hab)) (faces a ha) =
      S.δ (a.castPred (Fin.ne_last_of_lt hab)) (faces b hb) := by
    intro a b ha hb hab
    have hab' : a.1 < b.1 := hab
    have ha1 : a.1 ≠ t' + 1 := fun h => ha (Fin.ext h)
    have hb1 : b.1 ≠ t' + 1 := fun h => hb (Fin.ext h)
    dsimp only [faces]
    by_cases ha3 : t' + 3 ≤ a.1
    · have hb3 : t' + 3 ≤ b.1 := by omega
      rw [dif_pos ha3, dif_pos hb3]
      let qa : Fin (s + 1) := ⟨a.1 - (t' + 3), by omega⟩
      let qb : Fin (s + 1) := ⟨b.1 - (t' + 3), by omega⟩
      have hbp : b.pred (Fin.ne_zero_of_lt hab) = ⟨t' + 3 + (qb.1 - 1), by dsimp [qb]; omega⟩ :=
        Fin.ext (by simp [qb]; omega)
      have hap : a.castPred (Fin.ne_last_of_lt hab) = ⟨t' + 3 + qa.1, by dsimp [qa]; omega⟩ :=
        Fin.ext (by simp [qa]; omega)
      rw [hbp, hap]
      apply fam.H_pair (B.erase (B.orderEmbOfFin hB qa)) (B.erase (B.orderEmbOfFin hB qb))
        (hcard_er qa) (hcard_er qb) ⟨qb.1 - 1, by dsimp [qa, qb]; omega⟩
        ⟨qa.1, by dsimp [qa, qb]; omega⟩
      have he1 : (B.erase (B.orderEmbOfFin hB qa)).orderEmbOfFin (hcard_er qa)
          ⟨qb.1 - 1, by dsimp [qa, qb]; omega⟩ = B.orderEmbOfFin hB qb := by
        rw [orderEmbOfFin_erase B hB qa (hcard_er qa)]
        congr 1; apply Fin.ext
        rw [succAbove_val]; dsimp [qa, qb]; split_ifs <;> omega
      have he2 : (B.erase (B.orderEmbOfFin hB qb)).orderEmbOfFin (hcard_er qb)
          ⟨qa.1, by dsimp [qa, qb]; omega⟩ = B.orderEmbOfFin hB qa := by
        rw [orderEmbOfFin_erase B hB qb (hcard_er qb)]
        congr 1; apply Fin.ext
        rw [succAbove_val]; dsimp [qa, qb]; split_ifs <;> omega
      rw [he1, he2, Finset.erase_right_comm]
    · rw [dif_neg ha3]
      by_cases hb3 : t' + 3 ≤ b.1
      · rw [dif_pos hb3]
        let qb : Fin (s + 1) := ⟨b.1 - (t' + 3), by omega⟩
        have hb_eq : b = ⟨t' + 3 + qb.1, by dsimp [qb]; omega⟩ := Fin.ext (by dsimp [qb]; omega)
        have hdd := δ_δ_of_lt hab σB
        rw [hdd]
        have hσe : S.δ b σB = S.map (restrFull t' r (B.erase (B.orderEmbOfFin hB qb))
            (hcard_er qb)).op σ := by
          dsimp only [σB]; rw [hb_eq, δ_eq_map, map_map, δ_restrFull_erase t' r s B hB qb]
        rw [hσe]
        by_cases ha2 : a.1 = t' + 2
        · have hap : a.castPred (Fin.ne_last_of_lt hab) = ⟨t' + 2, by omega⟩ :=
            Fin.ext (by simp; omega)
          rw [hap, fam.H_δ_t2]
        · rw [fam.H_δ_lt _ _ _ (by simp; omega)]
      · rw [dif_neg hb3]
        exact δ_δ_of_lt hab σB
  have hadm_both : ∀ (d : ℕ) (hd : 1 ≤ d) (φ : (Δ[t' + (s + 1) + 2] : SSet.{0}) _⦋d⦌),
      ContainsAdj j0 φ →
      ∀ (i : Fin (t' + (s + 1) + 3)) (hi : i ≠ j0) (ψ : ⦋d⦌ ⟶ ⦋t' + s + 2⦌),
        SSet.stdSimplex.objEquiv φ = ψ ≫ SimplexCategory.δ i →
        S.map ψ.op (faces i hi) ∈ thinX d hd ∧ S.map ψ.op (faces i hi) ∈ thinY d hd := by
    intro d hd φ hφ i hi ψ hψ
    have hi_not : i ∉ Set.range φ := by
      rintro ⟨x, hx⟩
      have h1 := congrArg (fun f => f.toOrderHom x) hψ
      exact Fin.succAbove_ne i (ψ.toOrderHom x) (h1.symm.trans hx)
    have hi0 : i.1 ≠ t' := fun h => hi_not (hφ i (by dsimp [j0]; omega))
    have hi1 : i.1 ≠ t' + 1 := fun h => hi (Fin.ext h)
    have hi2 : i.1 ≠ t' + 2 := fun h => hi_not (hφ i (by dsimp [j0]; omega))
    dsimp only [faces]
    split_ifs with hi3
    · let q : Fin (s + 1) := ⟨i.1 - (t' + 3), by omega⟩
      by_cases hlt : d < t' + s + 2
      · apply fam.H_adj (B.erase (B.orderEmbOfFin hB q)) (hcard_er q) d hd hlt
          (SSet.stdSimplex.objEquiv.symm ψ)
        intro z hz
        have hz_lt : z.1 < t' + 3 := by dsimp at hz; omega
        obtain ⟨x, hx⟩ := hφ ⟨z.1, by omega⟩ (by dsimp [j0] at hz ⊢; omega)
        refine ⟨x, ?_⟩
        have h1 := congrArg (fun f => (f.toOrderHom x).1) hψ
        simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
          δ_val] at h1
        have hφx : ((SSet.stdSimplex.objEquiv φ).toOrderHom x).1 = z.1 := congrArg Fin.val hx
        rw [hφx] at h1
        apply Fin.ext; change (ψ.toOrderHom x).1 = z.1; split_ifs at h1 <;> omega
      · by_cases hinj : Function.Injective ψ.toOrderHom
        · have heq_d : d = t' + s + 2 := by
            have := Fintype.card_le_of_injective _ hinj; simp at this; omega
          subst heq_d
          rw [eq_id_of_injective_endo ψ hinj]
          have hmap : S.map (𝟙 ⦋t' + s + 2⦌).op
              (fam.H (B.erase (B.orderEmbOfFin hB q)) (hcard_er q)) =
              fam.H (B.erase (B.orderEmbOfFin hB q)) (hcard_er q) := by simp
          rw [hmap]
          exact fam.H_thin _ (hcard_er q)
        · have hdeg := map_mem_degenerate_of_not_injective ψ hinj
            (fam.H (B.erase (B.orderEmbOfFin hB q)) (hcard_er q))
          exact ⟨degX d hd hdeg, degY d hd hdeg⟩
    · dsimp only [σB]
      rw [δ_eq_map, map_map, map_map, ← hψ]
      have hdeg := map_restrFull_degenerate_of_collapse B hB σ hcol φ
        (hφ ⟨t', by omega⟩ (by dsimp [j0]; omega))
        (hφ ⟨t' + 1, by omega⟩ (by dsimp [j0]; omega)) i (by omega) hi_not
      exact ⟨degX d hd hdeg, degY d hd hdeg⟩
  obtain ⟨H1, hH1_X, hH1_faces⟩ := horn_fill_simplex (m := t' + (s + 1)) hX j0 faces hcompat
    (fun d hd φ hφ i hi ψ hψ => (hadm_both d hd φ hφ i hi ψ hψ).1)
  have hH1_adj : ∀ (d : ℕ) (hd : 1 ≤ d), d < t' + (s + 1) + 2 →
      ∀ φ : (Δ[t' + (s + 1) + 2] : SSet.{0}) _⦋d⦌, ContainsAdj j0 φ →
        S.map (SSet.stdSimplex.objEquiv φ).op H1 ∈ thinX d hd ∧
        S.map (SSet.stdSimplex.objEquiv φ).op H1 ∈ thinY d hd := by
    intro d hd hlt φ hφ
    have hcard1 : (Finset.univ.image (φ : Fin (d + 1) → Fin (t' + (s + 1) + 3))).card ≤ d + 1 :=
      Finset.card_image_le.trans (by simp)
    have hcard : (Finset.univ.image (φ : Fin (d + 1) → Fin (t' + (s + 1) + 3))).card <
        (Finset.univ : Finset (Fin (t' + (s + 1) + 3))).card :=
      hcard1.trans_lt (by rw [Finset.card_fin]; omega)
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    have hi_not : i ∉ Set.range (SSet.stdSimplex.objEquiv φ).toOrderHom :=
      fun ⟨x, hx⟩ => hi (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, hx⟩)
    have hij : i ≠ j0 := by rintro rfl; exact hi_not (hφ j0 ⟨by omega, by omega⟩)
    obtain ⟨ψ, hψ⟩ := factor_through_δ i (SSet.stdSimplex.objEquiv φ) hi_not
    rw [← hψ, ← map_map, ← δ_eq_map, hH1_faces i hij]
    exact hadm_both d hd φ hφ i hij ψ hψ.symm
  have hH1_Y : H1 ∈ thinY (t' + (s + 1) + 2) (by omega) :=
    upgrade_at_inner hY (hComp (t' + (s + 1))) j0 (by dsimp [j0]; omega) (by dsimp [j0]; omega)
      H1 hH1_X hH1_adj
  refine ⟨H1, ⟨hH1_X, hH1_Y⟩, hH1_adj, ?_, ?_, ?_⟩
  · intro i hi
    have h := hH1_faces i (fun h => by have := congrArg Fin.val h; dsimp [j0] at this; omega)
    dsimp only [faces] at h; rw [dif_neg (by omega)] at h; exact h
  · have h := hH1_faces ⟨t' + 2, by omega⟩
      (fun h => by have := congrArg Fin.val h; dsimp [j0] at this; omega)
    dsimp only [faces] at h; rw [dif_neg (by omega)] at h; exact h
  · intro q hBe
    have h := hH1_faces ⟨t' + 3 + q.1, by omega⟩
      (fun h => by have := congrArg Fin.val h; dsimp [j0] at this; omega)
    dsimp only [faces] at h; rw [dif_pos (by omega)] at h
    have hq_eq : (⟨t' + 3 + q.1 - (t' + 3), by omega⟩ : Fin (s + 1)) = q :=
      Fin.ext (by dsimp; omega)
    simpa [hq_eq] using h

lemma build_G_step {n t' r s : ℕ} {S : SSet.{0}}
    {thinX thinY : ∀ (d : ℕ), 1 ≤ d → Set (S _⦋d⦌)}
    {degX : ∀ (d : ℕ) (hd : 1 ≤ d), S.degenerate d ⊆ thinX d hd}
    {degY : ∀ (d : ℕ) (hd : 1 ≤ d), S.degenerate d ⊆ thinY d hd}
    (hX : IsSatComplicialSet n ⟨S, thinX, degX⟩)
    (hY : IsSatComplicialSet n ⟨S, thinY, degY⟩)
    (hComp : ∀ m : ℕ, CompProp S thinX thinY m)
    (σ : S _⦋t' + r + 2⦌) (hcol : CollapsePair t' σ)
    (fam : HGFamily thinX thinY t' r σ s)
    (B : Finset (Fin r)) (hB : B.card = s + 1)
    (H1 : S _⦋t' + (s + 1) + 2⦌)
    (hH1_thin : H1 ∈ thinX (t' + (s + 1) + 2) (by omega) ∧ H1 ∈ thinY (t' + (s + 1) + 2) (by omega))
    (hH1_adj : ∀ (d : ℕ) (hd : 1 ≤ d), d < t' + (s + 1) + 2 →
      ∀ φ : (Δ[t' + (s + 1) + 2] : SSet.{0}) _⦋d⦌, ContainsAdj ⟨t' + 1, by omega⟩ φ →
        S.map (SSet.stdSimplex.objEquiv φ).op H1 ∈ thinX d hd ∧
        S.map (SSet.stdSimplex.objEquiv φ).op H1 ∈ thinY d hd)
    (hH1_lt : ∀ i : Fin (t' + (s + 1) + 3), i.1 < t' + 1 →
      S.δ i H1 = S.δ i (S.map (restrFull t' r B hB).op σ))
    (hH1_t2 : S.δ ⟨t' + 2, by omega⟩ H1 =
      S.δ ⟨t' + 2, by omega⟩ (S.map (restrFull t' r B hB).op σ))
    (hH1_er : ∀ (q : Fin (s + 1)) (hBe : (B.erase (B.orderEmbOfFin hB q)).card = s),
      S.δ ⟨t' + 3 + q.1, by omega⟩ H1 = fam.H (B.erase (B.orderEmbOfFin hB q)) hBe) :
    ∃ G1 : S _⦋t' + (s + 1) + 3⦌,
      (G1 ∈ thinX (t' + (s + 1) + 3) (by omega) ∧ G1 ∈ thinY (t' + (s + 1) + 3) (by omega)) ∧
      (∀ (d : ℕ) (hd : 1 ≤ d), d < t' + (s + 1) + 3 →
        ∀ φ : (Δ[t' + (s + 1) + 3] : SSet.{0}) _⦋d⦌, ContainsAdj ⟨t' + 1, by omega⟩ φ →
          S.map (SSet.stdSimplex.objEquiv φ).op G1 ∈ thinX d hd ∧
          S.map (SSet.stdSimplex.objEquiv φ).op G1 ∈ thinY d hd) ∧
      (∀ (i : Fin (t' + (s + 1) + 4)) (hi : i.1 < t' + 1),
        S.δ i G1 = S.σ ⟨t' + 1, by omega⟩
          (S.δ ⟨i.1, by omega⟩ (S.map (restrFull t' r B hB).op σ))) ∧
      S.δ ⟨t' + 2, by omega⟩ G1 = S.map (restrFull t' r B hB).op σ ∧
      S.δ ⟨t' + 3, by omega⟩ G1 = H1 ∧
      (∀ (q : Fin (s + 1)) (hBe : (B.erase (B.orderEmbOfFin hB q)).card = s),
        S.δ ⟨t' + 4 + q.1, by omega⟩ G1 = fam.G (B.erase (B.orderEmbOfFin hB q)) hBe) := by
  let σB : S _⦋t' + (s + 1) + 2⦌ := S.map (restrFull t' r B hB).op σ
  let j0 : Fin (t' + (s + 1) + 4) := ⟨t' + 1, by omega⟩
  have hcard_er : ∀ q : Fin (s + 1), (B.erase (B.orderEmbOfFin hB q)).card = s := fun q => by
    rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem B hB q), hB]; omega
  let faces : ∀ i : Fin (t' + (s + 1) + 4), i ≠ j0 → S _⦋t' + s + 3⦌ := fun i hi =>
    if h : t' + 4 ≤ i.1 then
      let q : Fin (s + 1) := ⟨i.1 - (t' + 4), by omega⟩
      fam.G (B.erase (B.orderEmbOfFin hB q)) (hcard_er q)
    else if h3 : i.1 = t' + 3 then H1
    else if h2 : i.1 = t' + 2 then σB
    else S.σ ⟨t' + 1, by omega⟩ (S.δ ⟨i.1, by
      have : i.1 ≠ t' + 1 := fun h => hi (Fin.ext h); omega⟩ σB)
  have hcompat : ∀ (a b : Fin (t' + (s + 1) + 4)) (ha : a ≠ j0) (hb : b ≠ j0) (hab : a < b),
      S.δ (b.pred (Fin.ne_zero_of_lt hab)) (faces a ha) =
      S.δ (a.castPred (Fin.ne_last_of_lt hab)) (faces b hb) := by
    intro a b ha hb hab
    have hab' : a.1 < b.1 := hab
    have ha1 : a.1 ≠ t' + 1 := fun h => ha (Fin.ext h)
    have hb1 : b.1 ≠ t' + 1 := fun h => hb (Fin.ext h)
    dsimp only [faces]
    by_cases ha4 : t' + 4 ≤ a.1
    · have hb4 : t' + 4 ≤ b.1 := by omega
      rw [dif_pos ha4, dif_pos hb4]
      let qa : Fin (s + 1) := ⟨a.1 - (t' + 4), by omega⟩
      let qb : Fin (s + 1) := ⟨b.1 - (t' + 4), by omega⟩
      have hbp : b.pred (Fin.ne_zero_of_lt hab) = ⟨t' + 4 + (qb.1 - 1), by dsimp [qb]; omega⟩ :=
        Fin.ext (by simp [qb]; omega)
      have hap : a.castPred (Fin.ne_last_of_lt hab) = ⟨t' + 4 + qa.1, by dsimp [qa]; omega⟩ :=
        Fin.ext (by simp [qa]; omega)
      rw [hbp, hap]
      apply fam.G_pair (B.erase (B.orderEmbOfFin hB qa)) (B.erase (B.orderEmbOfFin hB qb))
        (hcard_er qa) (hcard_er qb) ⟨qb.1 - 1, by dsimp [qa, qb]; omega⟩
        ⟨qa.1, by dsimp [qa, qb]; omega⟩
      have he1 : (B.erase (B.orderEmbOfFin hB qa)).orderEmbOfFin (hcard_er qa)
          ⟨qb.1 - 1, by dsimp [qa, qb]; omega⟩ = B.orderEmbOfFin hB qb := by
        rw [orderEmbOfFin_erase B hB qa (hcard_er qa)]
        congr 1; apply Fin.ext
        rw [succAbove_val]; dsimp [qa, qb]; split_ifs <;> omega
      have he2 : (B.erase (B.orderEmbOfFin hB qb)).orderEmbOfFin (hcard_er qb)
          ⟨qa.1, by dsimp [qa, qb]; omega⟩ = B.orderEmbOfFin hB qa := by
        rw [orderEmbOfFin_erase B hB qb (hcard_er qb)]
        congr 1; apply Fin.ext
        rw [succAbove_val]; dsimp [qa, qb]; split_ifs <;> omega
      rw [he1, he2, Finset.erase_right_comm]
    · rw [dif_neg ha4]
      by_cases hb4 : t' + 4 ≤ b.1
      · rw [dif_pos hb4]
        let qb : Fin (s + 1) := ⟨b.1 - (t' + 4), by omega⟩
        by_cases ha3 : a.1 = t' + 3
        · rw [dif_pos ha3]
          have hbp : b.pred (Fin.ne_zero_of_lt hab) = ⟨t' + 3 + qb.1, by dsimp [qb]; omega⟩ :=
            Fin.ext (by simp [qb]; omega)
          have hap : a.castPred (Fin.ne_last_of_lt hab) = ⟨t' + 3, by omega⟩ :=
            Fin.ext (by simp; omega)
          rw [hbp, hap, hH1_er qb (hcard_er qb), fam.G_δ_t3]
        · rw [dif_neg ha3]
          by_cases ha2 : a.1 = t' + 2
          · rw [dif_pos ha2]
            have hbp : b.pred (Fin.ne_zero_of_lt hab) = ⟨t' + 3 + qb.1, by dsimp [qb]; omega⟩ :=
              Fin.ext (by simp [qb]; omega)
            have hap : a.castPred (Fin.ne_last_of_lt hab) = ⟨t' + 2, by omega⟩ :=
              Fin.ext (by simp; omega)
            rw [hbp, hap, fam.G_δ_t2]
            dsimp only [σB]
            rw [δ_eq_map, map_map, δ_restrFull_erase t' r s B hB qb]
          · rw [dif_neg ha2]
            have hap : a.castPred (Fin.ne_last_of_lt hab) = ⟨a.1, by omega⟩ := Fin.ext rfl
            rw [hap, fam.G_δ_lt _ _ _ (by dsimp; omega)]
            rw [δ_σ_comm_gt _ _ (by simp; omega)]
            have hlt : (⟨a.1, by omega⟩ : Fin (t' + (s + 1) + 3)) <
                ⟨t' + 3 + qb.1, by dsimp [qb]; omega⟩ := by
              change a.1 < t' + 3 + qb.1; dsimp [qb]; omega
            have hdd := δ_δ_of_lt hlt σB
            have h1 : (⟨t' + 3 + qb.1, by dsimp [qb]; omega⟩ : Fin (t' + (s + 1) + 3)).pred
                (Fin.ne_zero_of_lt hlt) =
                ⟨(b.pred (Fin.ne_zero_of_lt hab)).1 - 1, by simp; omega⟩ :=
              Fin.ext (by simp [qb]; omega)
            have h2 : (⟨a.1, by omega⟩ : Fin (t' + (s + 1) + 3)).castPred
                (Fin.ne_last_of_lt hlt) = ⟨a.1, by omega⟩ := Fin.ext rfl
            rw [h1, h2] at hdd
            rw [hdd]
            congr 2
            dsimp only [σB]
            rw [δ_eq_map, map_map, δ_restrFull_erase t' r s B hB qb]
      · rw [dif_neg hb4, dif_neg (by omega)]
        by_cases ha2 : a.1 = t' + 2
        · rw [dif_pos ha2, dif_pos (by omega)]
          have hbp : b.pred (Fin.ne_zero_of_lt hab) = ⟨t' + 2, by omega⟩ :=
            Fin.ext (by simp; omega)
          have hap : a.castPred (Fin.ne_last_of_lt hab) = ⟨t' + 2, by omega⟩ :=
            Fin.ext (by simp; omega)
          rw [hbp, hap, hH1_t2]
        · rw [dif_neg ha2]
          by_cases hb3 : b.1 = t' + 3
          · rw [dif_pos hb3]
            have hbp : b.pred (Fin.ne_zero_of_lt hab) = ⟨t' + 2, by omega⟩ :=
              Fin.ext (by simp; omega)
            have hap : a.castPred (Fin.ne_last_of_lt hab) = ⟨a.1, by omega⟩ := Fin.ext rfl
            rw [hbp, hap, δ_σ_eq_succ ⟨t' + 2, by omega⟩ ⟨t' + 1, by omega⟩ rfl,
              hH1_lt ⟨a.1, by omega⟩ (by dsimp; omega)]
          · rw [dif_neg hb3]
            by_cases hb2 : b.1 = t' + 2
            · rw [dif_pos hb2]
              have hbp : b.pred (Fin.ne_zero_of_lt hab) = ⟨t' + 1, by omega⟩ :=
                Fin.ext (by simp; omega)
              have hap : a.castPred (Fin.ne_last_of_lt hab) = ⟨a.1, by omega⟩ := Fin.ext rfl
              rw [hbp, hap, δ_σ_eq_self ⟨t' + 1, by omega⟩ ⟨t' + 1, by omega⟩ rfl]
            · rw [dif_neg hb2]
              rw [δ_σ_comm_lt _ _ (by simp; omega), δ_σ_comm_lt _ _ (by simp; omega)]
              have hlt : (⟨a.1, by omega⟩ : Fin (t' + (s + 1) + 3)) < ⟨b.1, by omega⟩ := hab'
              have hdd := δ_δ_of_lt hlt σB
              have h1 : (⟨b.1, by omega⟩ : Fin (t' + (s + 1) + 3)).pred (Fin.ne_zero_of_lt hlt) =
                  ⟨(b.pred (Fin.ne_zero_of_lt hab)).1, by simp; omega⟩ := Fin.ext (by simp)
              have h2 : (⟨a.1, by omega⟩ : Fin (t' + (s + 1) + 3)).castPred
                  (Fin.ne_last_of_lt hlt) =
                  ⟨(a.castPred (Fin.ne_last_of_lt hab)).1, by simp; omega⟩ := Fin.ext (by simp)
              rw [h1, h2] at hdd
              rw [hdd]
  have hadm_both : ∀ (d : ℕ) (hd : 1 ≤ d) (φ : (Δ[t' + (s + 1) + 3] : SSet.{0}) _⦋d⦌),
      ContainsAdj j0 φ →
      ∀ (i : Fin (t' + (s + 1) + 4)) (hi : i ≠ j0) (ψ : ⦋d⦌ ⟶ ⦋t' + s + 3⦌),
        SSet.stdSimplex.objEquiv φ = ψ ≫ SimplexCategory.δ i →
        S.map ψ.op (faces i hi) ∈ thinX d hd ∧ S.map ψ.op (faces i hi) ∈ thinY d hd := by
    intro d hd φ hφ i hi ψ hψ
    have hi_not : i ∉ Set.range φ := by
      rintro ⟨x, hx⟩
      have h1 := congrArg (fun f => f.toOrderHom x) hψ
      exact Fin.succAbove_ne i (ψ.toOrderHom x) (h1.symm.trans hx)
    have hi0 : i.1 ≠ t' := fun h => hi_not (hφ i (by dsimp [j0]; omega))
    have hi1 : i.1 ≠ t' + 1 := fun h => hi (Fin.ext h)
    have hi2 : i.1 ≠ t' + 2 := fun h => hi_not (hφ i (by dsimp [j0]; omega))
    dsimp only [faces]
    by_cases hi4 : t' + 4 ≤ i.1
    · rw [dif_pos hi4]
      let q : Fin (s + 1) := ⟨i.1 - (t' + 4), by omega⟩
      by_cases hlt : d < t' + s + 3
      · apply fam.G_adj (B.erase (B.orderEmbOfFin hB q)) (hcard_er q) d hd hlt
          (SSet.stdSimplex.objEquiv.symm ψ)
        intro z hz
        have hz_lt : z.1 < t' + 3 := by dsimp at hz; omega
        obtain ⟨x, hx⟩ := hφ ⟨z.1, by omega⟩ (by dsimp [j0] at hz ⊢; omega)
        refine ⟨x, ?_⟩
        have h1 := congrArg (fun f => (f.toOrderHom x).1) hψ
        simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
          δ_val] at h1
        have hφx : ((SSet.stdSimplex.objEquiv φ).toOrderHom x).1 = z.1 := congrArg Fin.val hx
        rw [hφx] at h1
        apply Fin.ext; change (ψ.toOrderHom x).1 = z.1; split_ifs at h1 <;> omega
      · by_cases hinj : Function.Injective ψ.toOrderHom
        · have heq_d : d = t' + s + 3 := by
            have := Fintype.card_le_of_injective _ hinj; simp at this; omega
          subst heq_d
          rw [eq_id_of_injective_endo ψ hinj]
          have hmap : S.map (𝟙 ⦋t' + s + 3⦌).op
              (fam.G (B.erase (B.orderEmbOfFin hB q)) (hcard_er q)) =
              fam.G (B.erase (B.orderEmbOfFin hB q)) (hcard_er q) := by simp
          rw [hmap]
          exact fam.G_thin _ (hcard_er q)
        · have hdeg := map_mem_degenerate_of_not_injective ψ hinj
            (fam.G (B.erase (B.orderEmbOfFin hB q)) (hcard_er q))
          exact ⟨degX d hd hdeg, degY d hd hdeg⟩
    · rw [dif_neg hi4]
      by_cases hi3 : i.1 = t' + 3
      · rw [dif_pos hi3]
        by_cases hlt : d < t' + (s + 1) + 2
        · apply hH1_adj d hd hlt (SSet.stdSimplex.objEquiv.symm ψ)
          intro z hz
          have hz_lt : z.1 < t' + 3 := by dsimp at hz; omega
          obtain ⟨x, hx⟩ := hφ ⟨z.1, by omega⟩ (by dsimp [j0] at hz ⊢; omega)
          refine ⟨x, ?_⟩
          have h1 := congrArg (fun f => (f.toOrderHom x).1) hψ
          simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
            δ_val] at h1
          have hφx : ((SSet.stdSimplex.objEquiv φ).toOrderHom x).1 = z.1 := congrArg Fin.val hx
          rw [hφx] at h1
          apply Fin.ext; change (ψ.toOrderHom x).1 = z.1; split_ifs at h1 <;> omega
        · by_cases hinj : Function.Injective ψ.toOrderHom
          · have heq_d : d = t' + (s + 1) + 2 := by
              have := Fintype.card_le_of_injective _ hinj; simp at this; omega
            subst heq_d
            rw [eq_id_of_injective_endo ψ hinj]
            have hmap : S.map (𝟙 ⦋t' + (s + 1) + 2⦌).op H1 = H1 := by simp
            rw [hmap]
            exact hH1_thin
          · have hdeg := map_mem_degenerate_of_not_injective ψ hinj H1
            exact ⟨degX d hd hdeg, degY d hd hdeg⟩
      · rw [dif_neg hi3, dif_neg hi2]
        have hdeg := map_G_face_lt_degenerate B hB σ hcol φ hφ i (by omega) ψ hψ
        exact ⟨degX d hd hdeg, degY d hd hdeg⟩
  obtain ⟨G1, hG1_X, hG1_faces⟩ := horn_fill_simplex (m := t' + (s + 1) + 1) hX j0 faces hcompat
    (fun d hd φ hφ i hi ψ hψ => (hadm_both d hd φ hφ i hi ψ hψ).1)
  have hG1_adj : ∀ (d : ℕ) (hd : 1 ≤ d), d < t' + (s + 1) + 3 →
      ∀ φ : (Δ[t' + (s + 1) + 3] : SSet.{0}) _⦋d⦌, ContainsAdj j0 φ →
        S.map (SSet.stdSimplex.objEquiv φ).op G1 ∈ thinX d hd ∧
        S.map (SSet.stdSimplex.objEquiv φ).op G1 ∈ thinY d hd := by
    intro d hd hlt φ hφ
    have hcard1 : (Finset.univ.image (φ : Fin (d + 1) → Fin (t' + (s + 1) + 4))).card ≤ d + 1 :=
      Finset.card_image_le.trans (by simp)
    have hcard : (Finset.univ.image (φ : Fin (d + 1) → Fin (t' + (s + 1) + 4))).card <
        (Finset.univ : Finset (Fin (t' + (s + 1) + 4))).card :=
      hcard1.trans_lt (by rw [Finset.card_fin]; omega)
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    have hi_not : i ∉ Set.range (SSet.stdSimplex.objEquiv φ).toOrderHom :=
      fun ⟨x, hx⟩ => hi (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, hx⟩)
    have hij : i ≠ j0 := by rintro rfl; exact hi_not (hφ j0 ⟨by omega, by omega⟩)
    obtain ⟨ψ, hψ⟩ := factor_through_δ i (SSet.stdSimplex.objEquiv φ) hi_not
    rw [← hψ, ← map_map, ← δ_eq_map, hG1_faces i hij]
    exact hadm_both d hd φ hφ i hij ψ hψ.symm
  have hG1_Y : G1 ∈ thinY (t' + (s + 1) + 3) (by omega) :=
    upgrade_at_inner hY (hComp (t' + (s + 1) + 1)) j0 (by dsimp [j0]; omega) (by dsimp [j0]; omega)
      G1 hG1_X hG1_adj
  refine ⟨G1, ⟨hG1_X, hG1_Y⟩, hG1_adj, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have h := hG1_faces i (fun h => by have := congrArg Fin.val h; dsimp [j0] at this; omega)
    dsimp only [faces] at h
    rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)] at h
    exact h
  · have h := hG1_faces ⟨t' + 2, by omega⟩
      (fun h => by have := congrArg Fin.val h; dsimp [j0] at this; omega)
    dsimp only [faces] at h
    rw [dif_neg (by omega), dif_neg (by omega), dif_pos rfl] at h
    exact h
  · have h := hG1_faces ⟨t' + 3, by omega⟩
      (fun h => by have := congrArg Fin.val h; dsimp [j0] at this; omega)
    dsimp only [faces] at h
    rw [dif_neg (by omega), dif_pos rfl] at h
    exact h
  · intro q hBe
    have h := hG1_faces ⟨t' + 4 + q.1, by omega⟩
      (fun h => by have := congrArg Fin.val h; dsimp [j0] at this; omega)
    dsimp only [faces] at h; rw [dif_pos (by omega)] at h
    have hq_eq : (⟨t' + 4 + q.1 - (t' + 4), by omega⟩ : Fin (s + 1)) = q :=
      Fin.ext (by dsimp; omega)
    simpa [hq_eq] using h

lemma build_HG_family {n t' r : ℕ} {S : SSet.{0}}
    {thinX thinY : ∀ (d : ℕ), 1 ≤ d → Set (S _⦋d⦌)}
    {degX : ∀ (d : ℕ) (hd : 1 ≤ d), S.degenerate d ⊆ thinX d hd}
    {degY : ∀ (d : ℕ) (hd : 1 ≤ d), S.degenerate d ⊆ thinY d hd}
    (hX : IsSatComplicialSet n ⟨S, thinX, degX⟩)
    (hY : IsSatComplicialSet n ⟨S, thinY, degY⟩)
    (hComp : ∀ m : ℕ, CompProp S thinX thinY m)
    (σ : S _⦋t' + r + 2⦌) (hcol : CollapsePair t' σ) (s : ℕ) :
    Nonempty (HGFamily thinX thinY t' r σ s) := by
  induction s with
  | zero =>
    let H0 := fun B (hB : B.card = 0) =>
      Classical.choose (build_H_base hX hY hComp σ hcol B hB)
    have hH0 := fun B (hB : B.card = 0) =>
      Classical.choose_spec (build_H_base hX hY hComp σ hcol B hB)
    let G0 := fun B (hB : B.card = 0) =>
      Classical.choose (build_G_base hX hY hComp σ hcol B hB (H0 B hB)
        (hH0 B hB).1 (hH0 B hB).2.1 (hH0 B hB).2.2.1 (hH0 B hB).2.2.2)
    have hG0 := fun B (hB : B.card = 0) =>
      Classical.choose_spec (build_G_base hX hY hComp σ hcol B hB (H0 B hB)
        (hH0 B hB).1 (hH0 B hB).2.1 (hH0 B hB).2.2.1 (hH0 B hB).2.2.2)
    exact ⟨{
      H := H0, G := G0,
      H_thin := fun B hB => (hH0 B hB).1,
      H_adj := fun B hB => (hH0 B hB).2.1,
      H_δ_lt := fun B hB => (hH0 B hB).2.2.1,
      H_δ_t2 := fun B hB => (hH0 B hB).2.2.2,
      H_pair := fun _ _ _ _ q1 => q1.elim0,
      G_thin := fun B hB => (hG0 B hB).1,
      G_adj := fun B hB => (hG0 B hB).2.1,
      G_δ_lt := fun B hB => (hG0 B hB).2.2.1,
      G_δ_t2 := fun B hB => (hG0 B hB).2.2.2.1,
      G_δ_t3 := fun B hB => (hG0 B hB).2.2.2.2,
      G_pair := fun _ _ _ _ q1 => q1.elim0
    }⟩
  | succ s ih =>
    obtain ⟨fam⟩ := ih
    let H1 := fun B (hB : B.card = s + 1) =>
      Classical.choose (build_H_step hX hY hComp σ hcol fam B hB)
    have hH1 := fun B (hB : B.card = s + 1) =>
      Classical.choose_spec (build_H_step hX hY hComp σ hcol fam B hB)
    let G1 := fun B (hB : B.card = s + 1) =>
      Classical.choose (build_G_step hX hY hComp σ hcol fam B hB (H1 B hB)
        (hH1 B hB).1 (hH1 B hB).2.1 (hH1 B hB).2.2.1 (hH1 B hB).2.2.2.1 (hH1 B hB).2.2.2.2)
    have hG1 := fun B (hB : B.card = s + 1) =>
      Classical.choose_spec (build_G_step hX hY hComp σ hcol fam B hB (H1 B hB)
        (hH1 B hB).1 (hH1 B hB).2.1 (hH1 B hB).2.2.1 (hH1 B hB).2.2.2.1 (hH1 B hB).2.2.2.2)
    refine ⟨{
      H := H1, G := G1,
      H_thin := fun B hB => (hH1 B hB).1,
      H_adj := fun B hB => (hH1 B hB).2.1,
      H_δ_lt := fun B hB => (hH1 B hB).2.2.1,
      H_δ_t2 := fun B hB => (hH1 B hB).2.2.2.1,
      H_pair := fun B1 B2 h1 h2 q1 q2 heq => by
        have hc1 : (B1.erase (B1.orderEmbOfFin h1 q1)).card = s := by
          rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem B1 h1 q1), h1]; omega
        have hc2 : (B2.erase (B2.orderEmbOfFin h2 q2)).card = s := by
          rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem B2 h2 q2), h2]; omega
        rw [(hH1 B1 h1).2.2.2.2 q1 hc1, (hH1 B2 h2).2.2.2.2 q2 hc2]
        generalize B1.erase (B1.orderEmbOfFin h1 q1) = E1 at hc1 heq ⊢
        subst heq; rfl,
      G_thin := fun B hB => (hG1 B hB).1,
      G_adj := fun B hB => (hG1 B hB).2.1,
      G_δ_lt := fun B hB => (hG1 B hB).2.2.1,
      G_δ_t2 := fun B hB => (hG1 B hB).2.2.2.1,
      G_δ_t3 := fun B hB => (hG1 B hB).2.2.2.2.1,
      G_pair := fun B1 B2 h1 h2 q1 q2 heq => by
        have hc1 : (B1.erase (B1.orderEmbOfFin h1 q1)).card = s := by
          rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem B1 h1 q1), h1]; omega
        have hc2 : (B2.erase (B2.orderEmbOfFin h2 q2)).card = s := by
          rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem B2 h2 q2), h2]; omega
        rw [(hG1 B1 h1).2.2.2.2.2 q1 hc1, (hG1 B2 h2).2.2.2.2.2 q2 hc2]
        generalize B1.erase (B1.orderEmbOfFin h1 q1) = E1 at hc1 heq ⊢
        subst heq; rfl
    }⟩

/-- Base case `r = 0` of pair-collapse induction: `CollapsePair t' σ` on `σ : S _⦋t' + 2⦌`
upgrades `σ ∈ thinX` to `σ ∈ thinY`. -/
lemma collapse_base {n t' : ℕ} {S : SSet.{0}}
    {thinX thinY : ∀ (d : ℕ), 1 ≤ d → Set (S _⦋d⦌)}
    {degX : ∀ (d : ℕ) (hd : 1 ≤ d), S.degenerate d ⊆ thinX d hd}
    {degY : ∀ (d : ℕ) (hd : 1 ≤ d), S.degenerate d ⊆ thinY d hd}
    (hY : IsSatComplicialSet n ⟨S, thinY, degY⟩)
    (hComp : ∀ m : ℕ, CompProp S thinX thinY m)
    (σ : S _⦋t' + 0 + 2⦌) (hcol : CollapsePair t' σ)
    (hσ : σ ∈ thinX (t' + 0 + 2) (by omega)) :
    σ ∈ thinY (t' + 0 + 2) (by omega) := by
  let j0 : Fin (t' + 0 + 3) := ⟨t' + 1, by omega⟩
  apply upgrade_at_inner hY (hComp (t' + 0)) j0 (by dsimp [j0]; omega) (by dsimp [j0]; omega)
    σ hσ
  intro d hd hlt φ hφ
  have hcard1 : (Finset.univ.image (φ : Fin (d + 1) → Fin (t' + 0 + 3))).card ≤ d + 1 :=
    Finset.card_image_le.trans (by simp)
  have hcard : (Finset.univ.image (φ : Fin (d + 1) → Fin (t' + 0 + 3))).card <
      (Finset.univ : Finset (Fin (t' + 0 + 3))).card :=
    hcard1.trans_lt (by rw [Finset.card_fin]; omega)
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hi_not : i ∉ Set.range φ :=
    fun ⟨x, hx⟩ => hi (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, hx⟩)
  have hilt : i.1 < t' := by
    have hn0 : i.1 ≠ t' := fun h => hi_not (hφ i (by dsimp [j0]; omega))
    have hn1 : i.1 ≠ t' + 1 := fun h => hi_not (hφ i (by dsimp [j0]; omega))
    have hn2 : i.1 ≠ t' + 2 := fun h => hi_not (hφ i (by dsimp [j0]; omega))
    omega
  have hU : (Finset.univ : Finset (Fin 0)).card = 0 := by simp
  have hdeg := map_restrFull_degenerate_of_collapse Finset.univ hU σ hcol φ
    (hφ ⟨t', by omega⟩ (by dsimp [j0]; omega))
    (hφ ⟨t' + 1, by omega⟩ (by dsimp [j0]; omega)) i hilt hi_not
  rw [restrFull_univ_eq_id t' 0 hU, Category.comp_id] at hdeg
  exact ⟨degX d hd hdeg, degY d hd hdeg⟩

/-- Inductive step `r → r + 1` of pair-collapse induction. -/
lemma collapse_step {n t' r : ℕ} {S : SSet.{0}}
    {thinX thinY : ∀ (d : ℕ), 1 ≤ d → Set (S _⦋d⦌)}
    {degX : ∀ (d : ℕ) (hd : 1 ≤ d), S.degenerate d ⊆ thinX d hd}
    {degY : ∀ (d : ℕ) (hd : 1 ≤ d), S.degenerate d ⊆ thinY d hd}
    (hX : IsSatComplicialSet n ⟨S, thinX, degX⟩)
    (hY : IsSatComplicialSet n ⟨S, thinY, degY⟩)
    (hComp : ∀ m : ℕ, CompProp S thinX thinY m)
    (hIH : ∀ σ' : S _⦋t' + (r + 1) + 2⦌, CollapsePair (t' + 1) σ' →
      σ' ∈ thinX (t' + (r + 1) + 2) (by omega) →
      σ' ∈ thinY (t' + (r + 1) + 2) (by omega))
    (σ : S _⦋t' + (r + 1) + 2⦌) (hcol : CollapsePair t' σ)
    (hσ : σ ∈ thinX (t' + (r + 1) + 2) (by omega)) :
    σ ∈ thinY (t' + (r + 1) + 2) (by omega) := by
  obtain ⟨fam⟩ := build_HG_family hX hY hComp σ hcol r
  let hU : (Finset.univ : Finset (Fin (r + 1))).card = r + 1 := by simp
  obtain ⟨H1, hH1_thin, hH1_adj, hH1_lt, hH1_t2, hH1_er⟩ :=
    build_H_step hX hY hComp σ hcol fam Finset.univ hU
  obtain ⟨U, hU_thin, hU_adj, hU_lt, hU_t2, hU_t3, hU_er⟩ :=
    build_G_step hX hY hComp σ hcol fam Finset.univ hU H1 hH1_thin hH1_adj hH1_lt hH1_t2 hH1_er
  have hσU : S.map (restrFull t' (r + 1) Finset.univ hU).op σ = σ := by
    rw [restrFull_univ_eq_id t' (r + 1) hU]; simp
  rw [hσU] at hU_lt hU_t2
  let σ' : S _⦋t' + (r + 1) + 2⦌ := S.δ ⟨t' + 1, by omega⟩ U
  have hU_face_X : ∀ i : Fin (t' + (r + 1) + 4), i ≠ ⟨t' + 1, by omega⟩ →
      S.δ i U ∈ thinX (t' + (r + 1) + 2) (by omega) := by
    intro i hi
    have hi1 : i.1 ≠ t' + 1 := fun h => hi (Fin.ext h)
    by_cases hilt : i.1 < t' + 1
    · rw [hU_lt i hilt]
      exact degX (t' + (r + 1) + 2) (by omega) (S.σ_mem_degenerate _ _)
    · by_cases hi2 : i.1 = t' + 2
      · have heq : i = ⟨t' + 2, by omega⟩ := Fin.ext hi2
        rw [heq, hU_t2]; exact hσ
      · by_cases hi3 : i.1 = t' + 3
        · have heq : i = ⟨t' + 3, by omega⟩ := Fin.ext hi3
          rw [heq, hU_t3]; exact hH1_thin.1
        · let q : Fin (r + 1) := ⟨i.1 - (t' + 4), by omega⟩
          have hc : ((Finset.univ : Finset (Fin (r + 1))).erase
              (Finset.univ.orderEmbOfFin hU q)).card = r := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), hU]; omega
          have heq : i = ⟨t' + 4 + q.1, by dsimp [q]; omega⟩ := Fin.ext (by dsimp [q]; omega)
          rw [heq, hU_er q hc]
          exact (fam.G_thin _ hc).1
  have hσ'_X : σ' ∈ thinX (t' + (r + 1) + 2) (by omega) := by
    apply thinness_ext_simplex hX (by omega) ⟨t' + 1, by omega⟩ U
    · intro d hd φ hφ
      by_cases hlt : d < t' + (r + 1) + 3
      · exact (hU_adj d hd hlt φ hφ).1
      · by_cases hinj : Function.Injective (SSet.stdSimplex.objEquiv φ).toOrderHom
        · have heq_d : d = t' + (r + 1) + 3 := by
            have := Fintype.card_le_of_injective _ hinj; simp at this; omega
          subst heq_d
          rw [eq_id_of_injective_endo (SSet.stdSimplex.objEquiv φ) hinj]; simpa using hU_thin.1
        · exact degX d hd (map_mem_degenerate_of_not_injective _ hinj U)
    · exact hU_face_X
  have hcol' : CollapsePair (t' + 1) σ' := by
    intro i hi
    refine ⟨by omega, S.δ ⟨t', by omega⟩ (S.δ i σ), ?_⟩
    dsimp only [σ']
    have hlt : (⟨i.1, by omega⟩ : Fin (t' + (r + 1) + 4)) < ⟨t' + 1, by omega⟩ := hi
    have hdd := δ_δ_of_lt hlt U
    have hbp : (⟨t' + 1, by omega⟩ : Fin (t' + (r + 1) + 4)).pred (Fin.ne_zero_of_lt hlt) =
        ⟨t', by omega⟩ := Fin.ext (by simp)
    have hap : (⟨i.1, by omega⟩ : Fin (t' + (r + 1) + 4)).castPred (Fin.ne_last_of_lt hlt) =
        i := Fin.ext rfl
    rw [hbp, hap] at hdd
    rw [← hdd, hU_lt ⟨i.1, by omega⟩ hi,
      δ_σ_comm_lt ⟨t', by omega⟩ ⟨t' + 1, by omega⟩ (by dsimp; omega)]
  have hσ'_Y : σ' ∈ thinY (t' + (r + 1) + 2) (by omega) := hIH σ' hcol' hσ'_X
  have hσ_Y : S.δ ⟨t' + 2, by omega⟩ U ∈ thinY (t' + (r + 1) + 2) (by omega) := by
    apply thinness_ext_simplex hY (by omega) ⟨t' + 2, by omega⟩ U
    · intro d hd φ hφ
      by_cases hlt : d < t' + (r + 1) + 3
      · by_cases hmiss : ∃ i : Fin (t' + (r + 1) + 4), i.1 < t' + 1 ∧ i ∉ Set.range φ
        · obtain ⟨i, hi_lt, hi_not⟩ := hmiss
          obtain ⟨ψ, hψ⟩ := factor_through_δ i (SSet.stdSimplex.objEquiv φ) hi_not
          rw [← hψ, ← map_map, ← δ_eq_map, hU_lt i hi_lt, σ_eq_map, map_map]
          have hpull : ∀ (v : Fin (t' + (r + 1) + 3)), i.1 ≤ v.1 →
              (⟨v.1 + 1, by omega⟩ : Fin (t' + (r + 1) + 4)) ∈ Set.range φ →
              v ∈ Set.range ψ.toOrderHom := by
            intro v hv ⟨x, hx⟩
            refine ⟨x, ?_⟩
            have h1 := congrArg (fun f => (f.toOrderHom x).1) hψ
            simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
              δ_val] at h1
            have hφx : ((SSet.stdSimplex.objEquiv φ).toOrderHom x).1 = v.1 + 1 :=
              congrArg Fin.val hx
            rw [hφx] at h1
            apply Fin.ext; split_ifs at h1 <;> omega
          have hm1 := hpull ⟨t' + 1, by omega⟩ (by dsimp; omega)
            (hφ ⟨t' + 2, by omega⟩ (by dsimp; omega))
          have hm2 := hpull ⟨t' + 2, by omega⟩ (by dsimp; omega)
            (hφ ⟨t' + 3, by omega⟩ (by dsimp; omega))
          have hni := not_injective_comp_of_collapse ψ (SimplexCategory.σ ⟨t' + 1, by omega⟩)
            (show (⟨t' + 1, by omega⟩ : Fin (t' + (r + 1) + 3)) ≠ ⟨t' + 2, by omega⟩ by
              intro h; have := congrArg Fin.val h; dsimp at this; omega)
            hm1 hm2 (by apply Fin.ext; simp [σ_val])
          exact degY d hd (map_mem_degenerate_of_not_injective _ hni _)
        · push Not at hmiss
          have hφ' : ContainsAdj ⟨t' + 1, by omega⟩ φ := by
            intro z hz
            dsimp at hz
            by_cases hzt : z.1 = t'
            · exact hmiss z (by omega)
            · exact hφ z (by dsimp; omega)
          exact (hU_adj d hd hlt φ hφ').2
      · by_cases hinj : Function.Injective (SSet.stdSimplex.objEquiv φ).toOrderHom
        · have heq_d : d = t' + (r + 1) + 3 := by
            have := Fintype.card_le_of_injective _ hinj; simp at this; omega
          subst heq_d
          rw [eq_id_of_injective_endo (SSet.stdSimplex.objEquiv φ) hinj]; simpa using hU_thin.2
        · exact degY d hd (map_mem_degenerate_of_not_injective _ hinj U)
    · intro i hi
      have hi2 : i.1 ≠ t' + 2 := fun h => hi (Fin.ext h)
      by_cases hilt : i.1 < t' + 1
      · rw [hU_lt i hilt]
        exact degY (t' + (r + 1) + 2) (by omega) (S.σ_mem_degenerate _ _)
      · by_cases hi1 : i.1 = t' + 1
        · have heq : i = ⟨t' + 1, by omega⟩ := Fin.ext hi1
          rw [heq]; exact hσ'_Y
        · by_cases hi3 : i.1 = t' + 3
          · have heq : i = ⟨t' + 3, by omega⟩ := Fin.ext hi3
            rw [heq, hU_t3]; exact hH1_thin.2
          · let q : Fin (r + 1) := ⟨i.1 - (t' + 4), by omega⟩
            have hc : ((Finset.univ : Finset (Fin (r + 1))).erase
                (Finset.univ.orderEmbOfFin hU q)).card = r := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ _), hU]; omega
            have heq : i = ⟨t' + 4 + q.1, by dsimp [q]; omega⟩ := Fin.ext (by dsimp [q]; omega)
            rw [heq, hU_er q hc]
            exact (fam.G_thin _ hc).2
  rwa [hU_t2] at hσ_Y

lemma collapse_ind {n : ℕ} {S : SSet.{0}}
    {thinX thinY : ∀ (d : ℕ), 1 ≤ d → Set (S _⦋d⦌)}
    {degX : ∀ (d : ℕ) (hd : 1 ≤ d), S.degenerate d ⊆ thinX d hd}
    {degY : ∀ (d : ℕ) (hd : 1 ≤ d), S.degenerate d ⊆ thinY d hd}
    (hX : IsSatComplicialSet n ⟨S, thinX, degX⟩)
    (hY : IsSatComplicialSet n ⟨S, thinY, degY⟩)
    (hComp : ∀ m : ℕ, CompProp S thinX thinY m) :
    ∀ (r t' : ℕ) (σ : S _⦋t' + r + 2⦌),
      CollapsePair t' σ →
      σ ∈ thinX (t' + r + 2) (by omega) →
      σ ∈ thinY (t' + r + 2) (by omega) := by
  intro r
  induction r with
  | zero => exact fun t' σ hcol hσ => collapse_base (degX := degX) hY hComp σ hcol hσ
  | succ r ih =>
    intro t' σ hcol hσ
    have hIH : ∀ σ' : S _⦋t' + (r + 1) + 2⦌, CollapsePair (t' + 1) σ' →
        σ' ∈ thinX (t' + (r + 1) + 2) (by omega) →
        σ' ∈ thinY (t' + (r + 1) + 2) (by omega) := by
      have hP : ∀ (m : ℕ), m = (t' + 1) + r →
          ∀ (σ' : S _⦋m + 2⦌), CollapsePair (t' + 1) σ' →
            σ' ∈ thinX (m + 2) (by omega) → σ' ∈ thinY (m + 2) (by omega) := by
        rintro _ rfl σ' h1 h2
        exact ih (t' + 1) σ' h1 h2
      exact hP (t' + (r + 1)) (by omega)
    exact collapse_step hX hY hComp hIH σ hcol hσ

lemma thin_eq_of_two_le {n : ℕ} {S : SSet.{0}}
    {thinX thinY : ∀ (d : ℕ), 1 ≤ d → Set (S _⦋d⦌)}
    {degX : ∀ (d : ℕ) (hd : 1 ≤ d), S.degenerate d ⊆ thinX d hd}
    {degY : ∀ (d : ℕ) (hd : 1 ≤ d), S.degenerate d ⊆ thinY d hd}
    (hX : IsSatComplicialSet n ⟨S, thinX, degX⟩)
    (hY : IsSatComplicialSet n ⟨S, thinY, degY⟩)
    (m : ℕ) (hm : 2 ≤ m) :
    thinX m (by omega) = thinY m (by omega) := by
  have hComp := comparison_lemma hX hY
  have hComp' : ∀ k, CompProp S thinY thinX k := fun k => compProp_symm (hComp k)
  have hm_eq : 0 + (m - 2) + 2 = m := by omega
  have hsub : ∀ (r : ℕ) (x : S _⦋0 + r + 2⦌),
      x ∈ thinX (0 + r + 2) (by omega) ↔ x ∈ thinY (0 + r + 2) (by omega) := fun r x =>
    ⟨collapse_ind hX hY hComp r 0 x (fun _ hi => absurd hi (Nat.not_lt_zero _)),
     collapse_ind hY hX hComp' r 0 x (fun _ hi => absurd hi (Nat.not_lt_zero _))⟩
  have hset : thinX (0 + (m - 2) + 2) (by omega) = thinY (0 + (m - 2) + 2) (by omega) :=
    Set.ext (hsub (m - 2))
  have hcast : ∀ (a : ℕ) (ha : 2 ≤ a), a = 0 + (m - 2) + 2 →
      thinX a (by omega) = thinY a (by omega) := by
    rintro _ _ rfl; exact hset
  exact hcast m hm hm_eq.symm

lemma sat_zero_zero_apply {n : ℕ} {S : SSet.{0}}
    {thinY : ∀ (d : ℕ), 1 ≤ d → Set (S _⦋d⦌)}
    {degY : ∀ (d : ℕ) (hd : 1 ≤ d), S.degenerate d ⊆ thinY d hd}
    (hY : IsSatComplicialSet n ⟨S, thinY, degY⟩) (Φ : S _⦋3⦌)
    (hΦ_Y : Φ ∈ thinY 3 (by omega))
    (hΦ_all_Y : ∀ i : Fin 4, S.δ i Φ ∈ thinY 2 (by omega))
    (h02_deg : S.δ 1 (S.δ 3 Φ) ∈ S.degenerate 1)
    (h13_deg : S.δ 1 (S.δ 0 Φ) ∈ S.degenerate 1) :
    S.δ 0 (S.δ 3 Φ) ∈ thinY 1 (by omega) := by
  have hsrc : ∀ (d : ℕ) (hd : 1 ≤ d) (φ : (Δ[0 + 0 + 3] : SSet.{0}) _⦋d⦌),
      φ ∈ (satSrc 0 0).thin d hd → S.map (SSet.stdSimplex.objEquiv φ).op Φ ∈ thinY d hd := by
    intro d hd φ hφ
    rcases hφ with hdeg | h3 | h02 | h13
    · exact thin_of_degenerate_stdSimplex (X := ⟨S, thinY, degY⟩) hd Φ φ hdeg
    · by_cases hinj : Function.Injective (φ : Fin (d + 1) → Fin 4)
      · have hle : d ≤ 3 := by
          have := Fintype.card_le_of_injective _ hinj; simp at this; omega
        have hge : 2 ≤ d := by
          have h1 : (Finset.univ.image (φ : Fin (d + 1) → Fin 4)).card ≤ d + 1 :=
            Finset.card_image_le.trans (by simp)
          have h2 : (@eqHit 0 0 d φ).card ≤ (Finset.univ.image (φ : Fin (d + 1) → Fin 4)).card :=
            Finset.card_le_card (Finset.inter_subset_left (s₂ := eqBlock 0 0))
          omega
        rcases (by omega : d = 2 ∨ d = 3) with rfl | rfl
        · have hcard : (Finset.univ.image (φ : Fin 3 → Fin 4)).card <
              (Finset.univ : Finset (Fin 4)).card := by
            have h1 : (Finset.univ.image (φ : Fin 3 → Fin 4)).card ≤ 3 :=
              Finset.card_image_le.trans (by simp)
            exact h1.trans_lt (by decide)
          obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
          have hi_not : i ∉ Set.range (SSet.stdSimplex.objEquiv φ).toOrderHom :=
            fun ⟨t, ht⟩ => hi (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, ht⟩)
          obtain ⟨ψ, hψ⟩ := factor_through_δ i (SSet.stdSimplex.objEquiv φ) hi_not
          have hψ_inj : Function.Injective ψ.toOrderHom := fun a b hab =>
            hinj (by
              change (SSet.stdSimplex.objEquiv φ).toOrderHom a =
                (SSet.stdSimplex.objEquiv φ).toOrderHom b
              have h1 := congrArg (fun u => u.toOrderHom a) hψ
              have h2 := congrArg (fun u => u.toOrderHom b) hψ
              rw [← h1, ← h2]
              exact congrArg (SimplexCategory.δ i).toOrderHom hab)
          rw [← hψ, eq_id_of_injective_endo ψ hψ_inj, Category.id_comp, ← δ_eq_map]
          exact hΦ_all_Y i
        · rw [eq_id_of_injective_endo (SSet.stdSimplex.objEquiv φ) hinj]; simpa using hΦ_Y
      · exact degY d hd (map_mem_degenerate_of_not_injective _ hinj Φ)
    · by_cases hinj : Function.Injective (φ : Fin (d + 1) → Fin 4)
      · have hd1 : d = 1 := by
          have hsub : Finset.univ.image (φ : Fin (d + 1) → Fin 4) ⊆ eqBlock 0 0 := by
            intro z _; simp only [eqBlock, Finset.mem_filter, Finset.mem_univ, true_and]; omega
          have heq : @eqHit 0 0 d φ = Finset.univ.image (φ : Fin (d + 1) → Fin 4) :=
            Finset.inter_eq_left.mpr hsub
          have h1 : (Finset.univ.image (φ : Fin (d + 1) → Fin 4)).card = d + 1 := by
            rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
          rw [← heq, h02, Finset.card_pair (by decide)] at h1
          omega
        subst hd1
        have h0 : (0 : Fin 4) ∈ @eqHit 0 0 1 φ := by rw [h02]; simp
        have h2 : (2 : Fin 4) ∈ @eqHit 0 0 1 φ := by rw [h02]; simp
        simp only [eqHit, Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and] at h0 h2
        obtain ⟨a, ha⟩ := h0.1
        obtain ⟨b, hb⟩ := h2.1
        have h01 : (φ 0).1 ≤ (φ 1).1 := stdSimplex_monotone φ (by decide : (0 : Fin 2) ≤ 1)
        have ha0 : a = 0 := by
          rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1) with rfl | rfl
          · rfl
          · rcases (by fin_cases b <;> simp : b = 0 ∨ b = 1) with rfl | rfl
            · rw [ha, hb] at h01; exact absurd h01 (by decide)
            · exact absurd (ha.symm.trans hb) (by decide)
        have hb1 : b = 1 := by
          rcases (by fin_cases b <;> simp : b = 0 ∨ b = 1) with rfl | rfl
          · rw [ha0] at ha; exact absurd (hb.symm.trans ha) (by decide)
          · rfl
        subst ha0; subst hb1
        have hφ02 : SSet.stdSimplex.objEquiv φ =
            SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4) := by
          apply hom_ext_fun; intro t
          rcases (by fin_cases t <;> simp : t = 0 ∨ t = 1) with rfl | rfl
          · exact ha
          · exact hb
        rw [hφ02, ← map_map, ← δ_eq_map, ← δ_eq_map]
        exact degY 1 (by omega) h02_deg
      · exact degY d hd (map_mem_degenerate_of_not_injective _ hinj Φ)
    · by_cases hinj : Function.Injective (φ : Fin (d + 1) → Fin 4)
      · have hd1 : d = 1 := by
          have hsub : Finset.univ.image (φ : Fin (d + 1) → Fin 4) ⊆ eqBlock 0 0 := by
            intro z _; simp only [eqBlock, Finset.mem_filter, Finset.mem_univ, true_and]; omega
          have heq : @eqHit 0 0 d φ = Finset.univ.image (φ : Fin (d + 1) → Fin 4) :=
            Finset.inter_eq_left.mpr hsub
          have h1 : (Finset.univ.image (φ : Fin (d + 1) → Fin 4)).card = d + 1 := by
            rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
          rw [← heq, h13, Finset.card_pair (by decide)] at h1
          omega
        subst hd1
        have h1 : (1 : Fin 4) ∈ @eqHit 0 0 1 φ := by rw [h13]; simp
        have h3 : (3 : Fin 4) ∈ @eqHit 0 0 1 φ := by rw [h13]; simp
        simp only [eqHit, Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and] at h1 h3
        obtain ⟨a, ha⟩ := h1.1
        obtain ⟨b, hb⟩ := h3.1
        have h01 : (φ 0).1 ≤ (φ 1).1 := stdSimplex_monotone φ (by decide : (0 : Fin 2) ≤ 1)
        have ha0 : a = 0 := by
          rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1) with rfl | rfl
          · rfl
          · rcases (by fin_cases b <;> simp : b = 0 ∨ b = 1) with rfl | rfl
            · rw [ha, hb] at h01; exact absurd h01 (by decide)
            · exact absurd (ha.symm.trans hb) (by decide)
        have hb1 : b = 1 := by
          rcases (by fin_cases b <;> simp : b = 0 ∨ b = 1) with rfl | rfl
          · rw [ha0] at ha; exact absurd (hb.symm.trans ha) (by decide)
          · rfl
        subst ha0; subst hb1
        have hφ13 : SSet.stdSimplex.objEquiv φ =
            SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4) := by
          apply hom_ext_fun; intro t
          rcases (by fin_cases t <;> simp : t = 0 ∨ t = 1) with rfl | rfl
          · exact ha
          · exact hb
        rw [hφ13, ← map_map, ← δ_eq_map, ← δ_eq_map]
        exact degY 1 (by omega) h13_deg
      · exact degY d hd (map_mem_degenerate_of_not_injective _ hinj Φ)
  let ψ12 : (Δ[0 + 0 + 3] : SSet.{0}) _⦋1⦌ :=
    SSet.stdSimplex.objEquiv.symm
      (SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4))
  have hcard12 : 2 ≤ (@eqHit 0 0 1 ψ12).card := by
    have hsub : ({(1 : Fin 4), 2} : Finset (Fin 4)) ⊆ @eqHit 0 0 1 ψ12 := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      simp only [eqHit, eqBlock, Finset.mem_inter, Finset.mem_image, Finset.mem_univ,
        true_and, Finset.mem_filter]
      rcases hz with rfl | rfl
      · exact ⟨⟨0, by decide⟩, by decide⟩
      · exact ⟨⟨1, by decide⟩, by decide⟩
    exact (by decide : 2 ≤ ({(1 : Fin 4), 2} : Finset (Fin 4)).card).trans
      (Finset.card_le_card hsub)
  have hsat := saturated_simplex (p := 0) (q := 0) hY Φ hsrc (by omega) ψ12 hcard12
  have hval : S.map (SSet.stdSimplex.objEquiv ψ12).op Φ = S.δ 0 (S.δ 3 Φ) := by
    simp only [ψ12, Equiv.apply_symm_apply]
    rw [← map_map, ← δ_eq_map, ← δ_eq_map]
  rwa [hval] at hsat

lemma thin_one_subset {n : ℕ} {S : SSet.{0}}
    {thinX thinY : ∀ (d : ℕ), 1 ≤ d → Set (S _⦋d⦌)}
    {degX : ∀ (d : ℕ) (hd : 1 ≤ d), S.degenerate d ⊆ thinX d hd}
    {degY : ∀ (d : ℕ) (hd : 1 ≤ d), S.degenerate d ⊆ thinY d hd}
    (hX : IsSatComplicialSet n ⟨S, thinX, degX⟩)
    (hY : IsSatComplicialSet n ⟨S, thinY, degY⟩)
    (htwo : ∀ (m : ℕ) (hm : 2 ≤ m), thinX m (by omega) = thinY m (by omega))
    (x : S _⦋1⦌) (hx : x ∈ thinX 1 (by omega)) :
    x ∈ thinY 1 (by omega) := by
  let x0 : S _⦋0⦌ := S.δ 1 x
  let x1 : S _⦋0⦌ := S.δ 0 x
  let facesR : ∀ j : Fin 3, j ≠ 0 → S _⦋1⦌ := fun j _ =>
    if j = 2 then x else S.σ 0 x0
  have hcompatR : ∀ (a b : Fin 3) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a < b),
      S.δ (b.pred (Fin.ne_zero_of_lt hab)) (facesR a ha) =
      S.δ (a.castPred (Fin.ne_last_of_lt hab)) (facesR b hb) := by
    intro a b ha hb hab
    fin_cases a <;> fin_cases b <;> try contradiction
    show S.δ 1 (S.σ 0 x0) = x0
    exact δ_σ_eq_succ (1 : Fin 2) (0 : Fin 1) rfl x0
  have hadmR : ∀ (d : ℕ) (hd : 1 ≤ d) (φ : (Δ[2] : SSet.{0}) _⦋d⦌),
      ContainsAdj (0 : Fin 3) φ →
      ∀ (j : Fin 3) (hj : j ≠ 0) (ψ : ⦋d⦌ ⟶ ⦋1⦌),
        SSet.stdSimplex.objEquiv φ = ψ ≫ SimplexCategory.δ j →
        S.map ψ.op (facesR j hj) ∈ thinX d hd := by
    intro d hd φ hadj j hj ψ hψ
    by_cases hd2 : 1 < d
    · exact degX d hd (map_mem_degenerate_of_not_injective ψ (not_injective_of_lt ψ hd2) _)
    · have hd1 : d = 1 := by omega
      subst hd1
      by_cases hinj : Function.Injective ψ.toOrderHom
      · have hψ_id : ψ = 𝟙 ⦋1⦌ := eq_id_of_injective_endo ψ hinj
        subst hψ_id
        have h01 : (1 : Fin 3) ∈ Set.range φ := hadj 1 (by decide)
        have hj2 : j = 2 := by
          fin_cases j
          · contradiction
          · exfalso
            obtain ⟨t, ht⟩ := h01
            have heq := congrArg (fun u => u.toOrderHom t) hψ
            simp only [Category.id_comp] at heq
            have hdt : (SimplexCategory.δ (1 : Fin 3)).toOrderHom t = 1 := heq.symm.trans ht
            fin_cases t <;> revert hdt <;> decide
          · rfl
        subst hj2
        simpa [facesR] using hx
      · exact degX 1 hd (map_mem_degenerate_of_not_injective ψ hinj _)
  obtain ⟨σR, hσR_X, hσR_faces⟩ := horn_fill_simplex (m := 0) hX (0 : Fin 3) facesR hcompatR hadmR
  let facesL : ∀ j : Fin 3, j ≠ 2 → S _⦋1⦌ := fun j _ =>
    if j = 0 then x else S.σ 0 x1
  have hcompatL : ∀ (a b : Fin 3) (ha : a ≠ 2) (hb : b ≠ 2) (hab : a < b),
      S.δ (b.pred (Fin.ne_zero_of_lt hab)) (facesL a ha) =
      S.δ (a.castPred (Fin.ne_last_of_lt hab)) (facesL b hb) := by
    intro a b ha hb hab
    fin_cases a <;> fin_cases b <;> try contradiction
    show x1 = S.δ 0 (S.σ 0 x1)
    exact (δ_σ_eq_self (0 : Fin 2) (0 : Fin 1) rfl x1).symm
  have hadmL : ∀ (d : ℕ) (hd : 1 ≤ d) (φ : (Δ[2] : SSet.{0}) _⦋d⦌),
      ContainsAdj (2 : Fin 3) φ →
      ∀ (j : Fin 3) (hj : j ≠ 2) (ψ : ⦋d⦌ ⟶ ⦋1⦌),
        SSet.stdSimplex.objEquiv φ = ψ ≫ SimplexCategory.δ j →
        S.map ψ.op (facesL j hj) ∈ thinX d hd := by
    intro d hd φ hadj j hj ψ hψ
    by_cases hd2 : 1 < d
    · exact degX d hd (map_mem_degenerate_of_not_injective ψ (not_injective_of_lt ψ hd2) _)
    · have hd1 : d = 1 := by omega
      subst hd1
      by_cases hinj : Function.Injective ψ.toOrderHom
      · have hψ_id : ψ = 𝟙 ⦋1⦌ := eq_id_of_injective_endo ψ hinj
        subst hψ_id
        have h12 : (1 : Fin 3) ∈ Set.range φ := hadj 1 (by decide)
        have hj0 : j = 0 := by
          fin_cases j
          · rfl
          · exfalso
            obtain ⟨t, ht⟩ := h12
            have heq := congrArg (fun u => u.toOrderHom t) hψ
            simp only [Category.id_comp] at heq
            have hdt : (SimplexCategory.δ (1 : Fin 3)).toOrderHom t = 1 := heq.symm.trans ht
            fin_cases t <;> revert hdt <;> decide
          · contradiction
        subst hj0
        simpa [facesL] using hx
      · exact degX 1 hd (map_mem_degenerate_of_not_injective ψ hinj _)
  obtain ⟨σL, hσL_X, hσL_faces⟩ := horn_fill_simplex (m := 0) hX (2 : Fin 3) facesL hcompatL hadmL
  let g' : S _⦋1⦌ := S.δ 2 σL
  let faces3 : ∀ j : Fin 4, j ≠ 1 → S _⦋2⦌ := fun j _ =>
    if j = 3 then σL else if j = 2 then S.σ 1 g' else σR
  have hcompat3 : ∀ (a b : Fin 4) (ha : a ≠ 1) (hb : b ≠ 1) (hab : a < b),
      S.δ (b.pred (Fin.ne_zero_of_lt hab)) (faces3 a ha) =
      S.δ (a.castPred (Fin.ne_last_of_lt hab)) (faces3 b hb) := by
    intro a b ha hb hab
    fin_cases a <;> fin_cases b <;> try contradiction
    · show S.δ 1 σR = S.δ 0 (S.σ 1 g')
      have h1 : S.δ 1 σR = S.σ 0 x0 := by simpa [facesR] using hσR_faces 1 (by decide)
      have h2 : S.δ 0 (S.σ 1 g') = S.σ 0 (S.δ 0 g') :=
        δ_σ_comm_lt (0 : Fin 3) (1 : Fin 2) (by decide) g'
      have h3 : S.δ 0 g' = x0 := by
        dsimp only [g', x0]
        have h0L : S.δ 0 σL = x := by simpa [facesL] using hσL_faces 0 (by decide)
        rw [← h0L, δ_eq_map, δ_eq_map, map_map, δ_eq_map, δ_eq_map, map_map]
        exact map_eq_of_fun σL (fun i => by fin_cases i; decide)
      rw [h1, h2, h3]
    · show S.δ 2 σR = S.δ 0 σL
      have hR2 : S.δ 2 σR = x := by simpa [facesR] using hσR_faces 2 (by decide)
      have hL0 : S.δ 0 σL = x := by simpa [facesL] using hσL_faces 0 (by decide)
      exact hR2.trans hL0.symm
    · show S.δ 2 (S.σ 1 g') = g'
      exact δ_σ_eq_succ (2 : Fin 3) (1 : Fin 2) rfl g'
  have hadm3 : ∀ (d : ℕ) (hd : 1 ≤ d) (φ : (Δ[3] : SSet.{0}) _⦋d⦌),
      ContainsAdj (1 : Fin 4) φ →
      ∀ (j : Fin 4) (hj : j ≠ 1) (ψ : ⦋d⦌ ⟶ ⦋2⦌),
        SSet.stdSimplex.objEquiv φ = ψ ≫ SimplexCategory.δ j →
        S.map ψ.op (faces3 j hj) ∈ thinX d hd := by
    intro d hd φ hadj j hj ψ hψ
    have hj_not : j ∉ Set.range φ := by
      rintro ⟨t, ht⟩
      have h1 := congrArg (fun u => u.toOrderHom t) hψ
      exact Fin.succAbove_ne j (ψ.toOrderHom t) (h1.symm.trans ht)
    have hj3 : j = 3 := by
      fin_cases j
      · exact absurd (hadj 0 (by decide)) hj_not
      · contradiction
      · exact absurd (hadj 2 (by decide)) hj_not
      · rfl
    subst hj3
    by_cases hd2 : d = 2
    · subst hd2
      by_cases hinj : Function.Injective ψ.toOrderHom
      · rw [eq_id_of_injective_endo ψ hinj]; simpa [faces3] using hσL_X
      · exact degX 2 hd (map_mem_degenerate_of_not_injective ψ hinj _)
    · have hgt : 2 < d := by
        have hsub : ({0, 1, 2} : Finset (Fin 4)) ⊆
            Finset.univ.image (φ : Fin (d + 1) → Fin 4) := by
          intro r hr
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr
          obtain ⟨t, ht⟩ := hadj r (by rcases hr with rfl | rfl | rfl <;> decide)
          exact Finset.mem_image.mpr ⟨t, Finset.mem_univ _, ht⟩
        have h1 : 3 ≤ (Finset.univ.image (φ : Fin (d + 1) → Fin 4)).card :=
          (by decide : 3 ≤ ({0, 1, 2} : Finset (Fin 4)).card).trans (Finset.card_le_card hsub)
        have h2 := Finset.card_image_le (f := (φ : Fin (d + 1) → Fin 4)) (s := Finset.univ)
        rw [Finset.card_fin] at h2; omega
      exact degX d hd (map_mem_degenerate_of_not_injective ψ (not_injective_of_lt ψ hgt) _)
  obtain ⟨Φ, hΦ_X, hΦ_faces⟩ := horn_fill_simplex (m := 1) hX (1 : Fin 4) faces3 hcompat3 hadm3
  have hΦ1_X : S.δ (1 : Fin 4) Φ ∈ thinX 2 (by omega) := by
    apply thinness_ext_simplex hX (by omega) (1 : Fin 4) Φ
    · intro d hd φ hφ
      by_cases hlt : d < 3
      · have hcard1 : (Finset.univ.image (φ : Fin (d + 1) → Fin 4)).card ≤ d + 1 :=
          Finset.card_image_le.trans (by simp)
        have hcard : (Finset.univ.image (φ : Fin (d + 1) → Fin 4)).card <
            (Finset.univ : Finset (Fin 4)).card :=
          hcard1.trans_lt (by rw [Finset.card_fin]; omega)
        obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
        have hi_not : i ∉ Set.range (SSet.stdSimplex.objEquiv φ).toOrderHom :=
          fun ⟨t, ht⟩ => hi (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, ht⟩)
        have hi1 : i ≠ 1 := by rintro rfl; exact hi_not (hφ 1 (by decide))
        obtain ⟨ψ, hψ⟩ := factor_through_δ i (SSet.stdSimplex.objEquiv φ) hi_not
        rw [← hψ, ← map_map, ← δ_eq_map, hΦ_faces i hi1]
        exact hadm3 d hd φ hφ i hi1 ψ hψ.symm
      · by_cases hinj : Function.Injective (SSet.stdSimplex.objEquiv φ).toOrderHom
        · have heq_d : d = 3 := by
            have := Fintype.card_le_of_injective _ hinj; simp at this; omega
          subst heq_d
          rw [eq_id_of_injective_endo (SSet.stdSimplex.objEquiv φ) hinj]; simpa using hΦ_X
        · exact degX d hd (map_mem_degenerate_of_not_injective _ hinj Φ)
    · intro i hi
      rw [hΦ_faces i hi]
      fin_cases i
      · simpa [faces3] using hσR_X
      · contradiction
      · simpa [faces3] using degX 2 (by omega) (S.σ_mem_degenerate 1 g')
      · simpa [faces3] using hσL_X
  have hΦ_Y : Φ ∈ thinY 3 (by omega) := (htwo 3 (by omega)) ▸ hΦ_X
  have hΦ_all_Y : ∀ i : Fin 4, S.δ i Φ ∈ thinY 2 (by omega) := by
    intro i
    rw [← htwo 2 (by omega)]
    fin_cases i
    · have h := hΦ_faces 0 (by decide); simpa [faces3] using h ▸ hσR_X
    · exact hΦ1_X
    · have h := hΦ_faces 2 (by decide)
      simpa [faces3] using h ▸ degX 2 (by omega) (S.σ_mem_degenerate 1 g')
    · have h := hΦ_faces 3 (by decide); simpa [faces3] using h ▸ hσL_X
  have hΦ3 : S.δ 3 Φ = σL := by simpa [faces3] using hΦ_faces 3 (by decide)
  have hΦ0 : S.δ 0 Φ = σR := by simpa [faces3] using hΦ_faces 0 (by decide)
  have h02_deg : S.δ 1 (S.δ 3 Φ) ∈ S.degenerate 1 := by
    rw [hΦ3, show S.δ 1 σL = S.σ 0 x1 by simpa [facesL] using hσL_faces 1 (by decide)]
    exact S.σ_mem_degenerate 0 x1
  have h13_deg : S.δ 1 (S.δ 0 Φ) ∈ S.degenerate 1 := by
    rw [hΦ0, show S.δ 1 σR = S.σ 0 x0 by simpa [facesR] using hσR_faces 1 (by decide)]
    exact S.σ_mem_degenerate 0 x0
  have hres := sat_zero_zero_apply hY Φ hΦ_Y hΦ_all_Y h02_deg h13_deg
  have hL0 : S.δ 0 σL = x := by simpa [facesL] using hσL_faces 0 (by decide)
  rwa [hΦ3, hL0] at hres

lemma forgetful_obj_injective (n : ℕ) : Function.Injective (forgetfulFunctor n).obj := by
  rintro ⟨⟨SX, thinX, degX⟩, hX⟩ ⟨⟨SY, thinY, degY⟩, hY⟩ hsset
  dsimp [forgetfulFunctor] at hsset
  subst hsset
  have htwo : ∀ (m : ℕ) (hm : 2 ≤ m), thinX m (by omega) = thinY m (by omega) :=
    thin_eq_of_two_le hX hY
  have hone : thinX 1 (by omega) = thinY 1 (by omega) := Set.ext fun x =>
    ⟨thin_one_subset hX hY htwo x,
     thin_one_subset hY hX (fun m hm => (htwo m hm).symm) x⟩
  have hthin : thinX = thinY := by
    funext m hm
    by_cases hm2 : 2 ≤ m
    · exact htwo m hm2
    · have hm1 : m = 1 := by omega
      subst hm1
      exact hone
  cases hthin
  rfl

/-! #### Part 4: Faithfulness (all n) and Fullness for n ≤ 1 -/

lemma forgetful_faithful (n : ℕ) : (forgetfulFunctor n).Faithful where
  map_injective h := Subtype.ext h

lemma full_of_zero : (forgetfulFunctor 0).Full where
  map_surjective {X Y} f :=
    ⟨⟨f, fun m hm _ _ => Y.2.n_trivial m (by omega) _⟩, rfl⟩

lemma full_of_one : (forgetfulFunctor 1).Full where
  map_surjective {X Y} f := by
    refine ⟨⟨f, fun m hm x hx => ?_⟩, rfl⟩
    by_cases hm2 : 1 < m
    · exact Y.2.n_trivial m hm2 _
    · have hm1 : m = 1 := by omega
      subst hm1
      let x0 : X.1.sset _⦋0⦌ := X.1.sset.δ 1 x
      let x1 : X.1.sset _⦋0⦌ := X.1.sset.δ 0 x
      let facesR : ∀ j : Fin 3, j ≠ 0 → X.1.sset _⦋1⦌ := fun j _ =>
        if j = 2 then x else X.1.sset.σ 0 x0
      have hcompatR : ∀ (a b : Fin 3) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a < b),
          X.1.sset.δ (b.pred (Fin.ne_zero_of_lt hab)) (facesR a ha) =
          X.1.sset.δ (a.castPred (Fin.ne_last_of_lt hab)) (facesR b hb) := by
        intro a b ha hb hab
        fin_cases a <;> fin_cases b <;> try contradiction
        show X.1.sset.δ 1 (X.1.sset.σ 0 x0) = x0
        rw [δ_eq_map, σ_eq_map, map_map]
        have h1 : SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 1) = 𝟙 ⦋0⦌ :=
          hom_ext_fun fun i => by fin_cases i; rfl
        rw [h1]; simp
      have hadmR : ∀ (d : ℕ) (hd : 1 ≤ d) (φ : (Δ[2] : SSet.{0}) _⦋d⦌),
          ContainsAdj (0 : Fin 3) φ →
          ∀ (j : Fin 3) (hj : j ≠ 0) (ψ : ⦋d⦌ ⟶ ⦋1⦌),
            SSet.stdSimplex.objEquiv φ = ψ ≫ SimplexCategory.δ j →
            X.1.sset.map ψ.op (facesR j hj) ∈ X.1.thin d hd := by
        intro d hd φ hadj j hj ψ hψ
        by_cases hd2 : 1 < d
        · exact X.2.n_trivial d hd2 _
        · have hd1 : d = 1 := by omega
          subst hd1
          by_cases hinj : Function.Injective ψ.toOrderHom
          · have hψ_id : ψ = 𝟙 ⦋1⦌ := by
              rcases SimplexCategory.eq_of_one_to_one ψ with ⟨a, rfl⟩ | rfl
              · exfalso
                exact absurd (hinj (by simp :
                  (SimplexCategory.const ⦋1⦌ ⦋1⦌ a).toOrderHom 0 =
                  (SimplexCategory.const ⦋1⦌ ⦋1⦌ a).toOrderHom 1)) (by decide)
              · rfl
            subst hψ_id
            have h01 : (1 : Fin 3) ∈ Set.range φ := hadj 1 (by decide)
            have hj2 : j = 2 := by
              fin_cases j
              · contradiction
              · exfalso
                obtain ⟨t, ht⟩ := h01
                have heq := congrArg (fun u => u.toOrderHom t) hψ
                simp only [Category.id_comp] at heq
                have hdt : (SimplexCategory.δ (1 : Fin 3)).toOrderHom t = 1 := heq.symm.trans ht
                fin_cases t <;> revert hdt <;> decide
              · rfl
            subst hj2
            simpa [facesR] using hx
          · exact map_mem_thin_of_not_injective hd ψ hinj _
      obtain ⟨σR, _, hσR_faces⟩ := horn_fill_simplex X.2 (0 : Fin 3) facesR hcompatR hadmR
      let facesL : ∀ j : Fin 3, j ≠ 2 → X.1.sset _⦋1⦌ := fun j _ =>
        if j = 0 then x else X.1.sset.σ 0 x1
      have hcompatL : ∀ (a b : Fin 3) (ha : a ≠ 2) (hb : b ≠ 2) (hab : a < b),
          X.1.sset.δ (b.pred (Fin.ne_zero_of_lt hab)) (facesL a ha) =
          X.1.sset.δ (a.castPred (Fin.ne_last_of_lt hab)) (facesL b hb) := by
        intro a b ha hb hab
        fin_cases a <;> fin_cases b <;> try contradiction
        show x1 = X.1.sset.δ 0 (X.1.sset.σ 0 x1)
        rw [δ_eq_map, σ_eq_map, map_map]
        have h1 : SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 1) = 𝟙 ⦋0⦌ :=
          hom_ext_fun fun i => by fin_cases i; rfl
        rw [h1]; simp
      have hadmL : ∀ (d : ℕ) (hd : 1 ≤ d) (φ : (Δ[2] : SSet.{0}) _⦋d⦌),
          ContainsAdj (2 : Fin 3) φ →
          ∀ (j : Fin 3) (hj : j ≠ 2) (ψ : ⦋d⦌ ⟶ ⦋1⦌),
            SSet.stdSimplex.objEquiv φ = ψ ≫ SimplexCategory.δ j →
            X.1.sset.map ψ.op (facesL j hj) ∈ X.1.thin d hd := by
        intro d hd φ hadj j hj ψ hψ
        by_cases hd2 : 1 < d
        · exact X.2.n_trivial d hd2 _
        · have hd1 : d = 1 := by omega
          subst hd1
          by_cases hinj : Function.Injective ψ.toOrderHom
          · have hψ_id : ψ = 𝟙 ⦋1⦌ := by
              rcases SimplexCategory.eq_of_one_to_one ψ with ⟨a, rfl⟩ | rfl
              · exfalso
                exact absurd (hinj (by simp :
                  (SimplexCategory.const ⦋1⦌ ⦋1⦌ a).toOrderHom 0 =
                  (SimplexCategory.const ⦋1⦌ ⦋1⦌ a).toOrderHom 1)) (by decide)
              · rfl
            subst hψ_id
            have h12 : (1 : Fin 3) ∈ Set.range φ := hadj 1 (by decide)
            have hj0 : j = 0 := by
              fin_cases j
              · rfl
              · exfalso
                obtain ⟨t, ht⟩ := h12
                have heq := congrArg (fun u => u.toOrderHom t) hψ
                simp only [Category.id_comp] at heq
                have hdt : (SimplexCategory.δ (1 : Fin 3)).toOrderHom t = 1 := heq.symm.trans ht
                fin_cases t <;> revert hdt <;> decide
              · contradiction
            subst hj0
            simpa [facesL] using hx
          · exact map_mem_thin_of_not_injective hd ψ hinj _
      obtain ⟨σL, _, hσL_faces⟩ := horn_fill_simplex X.2 (2 : Fin 3) facesL hcompatL hadmL
      let g' : X.1.sset _⦋1⦌ := X.1.sset.δ 2 σL
      let faces3 : ∀ j : Fin 4, j ≠ 1 → X.1.sset _⦋2⦌ := fun j _ =>
        if j = 3 then σL else if j = 2 then X.1.sset.σ 1 g' else σR
      have hcompat3 : ∀ (a b : Fin 4) (ha : a ≠ 1) (hb : b ≠ 1) (hab : a < b),
          X.1.sset.δ (b.pred (Fin.ne_zero_of_lt hab)) (faces3 a ha) =
          X.1.sset.δ (a.castPred (Fin.ne_last_of_lt hab)) (faces3 b hb) := by
        intro a b ha hb hab
        fin_cases a <;> fin_cases b <;> try contradiction
        · show X.1.sset.δ 1 σR = X.1.sset.δ 0 (X.1.sset.σ 1 g')
          have h1 : X.1.sset.δ 1 σR = X.1.sset.σ 0 x0 := by
            simpa [facesR] using hσR_faces 1 (by decide)
          have h2 : X.1.sset.δ 0 (X.1.sset.σ 1 g') = X.1.sset.σ 0 (X.1.sset.δ 0 g') := by
            rw [δ_eq_map, σ_eq_map, map_map, σ_eq_map, δ_eq_map, map_map]
            exact map_eq_of_fun g' (fun i => by fin_cases i <;> decide)
          have h3 : X.1.sset.δ 0 g' = x0 := by
            dsimp only [g', x0]
            have h0L : X.1.sset.δ 0 σL = x := by simpa [facesL] using hσL_faces 0 (by decide)
            rw [← h0L, δ_eq_map, δ_eq_map, map_map, δ_eq_map, δ_eq_map, map_map]
            exact map_eq_of_fun σL (fun i => by fin_cases i; decide)
          rw [h1, h2, h3]
        · show X.1.sset.δ 2 σR = X.1.sset.δ 0 σL
          have hR2 : X.1.sset.δ 2 σR = x := by simpa [facesR] using hσR_faces 2 (by decide)
          have hL0 : X.1.sset.δ 0 σL = x := by simpa [facesL] using hσL_faces 0 (by decide)
          exact hR2.trans hL0.symm
        · show X.1.sset.δ 2 (X.1.sset.σ 1 g') = g'
          rw [δ_eq_map, σ_eq_map, map_map]
          have hid : SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) = 𝟙 ⦋1⦌ :=
            hom_ext_fun fun i => by fin_cases i <;> decide
          rw [hid]; simp
      have hadm3 : ∀ (d : ℕ) (hd : 1 ≤ d) (φ : (Δ[3] : SSet.{0}) _⦋d⦌),
          ContainsAdj (1 : Fin 4) φ →
          ∀ (j : Fin 4) (hj : j ≠ 1) (ψ : ⦋d⦌ ⟶ ⦋2⦌),
            SSet.stdSimplex.objEquiv φ = ψ ≫ SimplexCategory.δ j →
            X.1.sset.map ψ.op (faces3 j hj) ∈ X.1.thin d hd := by
        intro d hd φ hadj j hj ψ _
        have hd2 : 1 < d := by
          have hcard : 3 ≤ (Finset.univ.image (φ : Fin (d + 1) → Fin 4)).card := by
            have hsub : ({0, 1, 2} : Finset (Fin 4)) ⊆
                Finset.univ.image (φ : Fin (d + 1) → Fin 4) := by
              intro r hr
              simp only [Finset.mem_insert, Finset.mem_singleton] at hr
              have hmem : r ∈ Set.range φ :=
                hadj r (by rcases hr with rfl | rfl | rfl <;> decide)
              obtain ⟨t, ht⟩ := hmem
              exact Finset.mem_image.mpr ⟨t, Finset.mem_univ _, ht⟩
            exact (by decide : 3 ≤ ({0, 1, 2} : Finset (Fin 4)).card).trans
              (Finset.card_le_card hsub)
          have := (Finset.card_image_le (f := (φ : Fin (d + 1) → Fin 4)) (s := Finset.univ))
          rw [Finset.card_fin] at this
          omega
        exact X.2.n_trivial d hd2 _
      obtain ⟨Φ, _, hΦ_faces⟩ := horn_fill_simplex X.2 (1 : Fin 4) faces3 hcompat3 hadm3
      let f1 : X.1.sset ⟶ Y.1.sset := f
      let Φ0 : X.1.sset _⦋3⦌ := Φ
      let Φ' : Y.1.sset _⦋3⦌ := f1.app (op ⦋3⦌) Φ0
      have hsrc : ∀ (d : ℕ) (hd : 1 ≤ d) (φ : (Δ[0 + 0 + 3] : SSet.{0}) _⦋d⦌),
          φ ∈ (satSrc 0 0).thin d hd →
          Y.1.sset.map (SSet.stdSimplex.objEquiv φ).op Φ' ∈ Y.1.thin d hd := by
        intro d hd φ hφ
        by_cases hd2 : 1 < d
        · exact Y.2.n_trivial d hd2 _
        · have hd1 : d = 1 := by omega
          subst hd1
          rcases hφ with hdeg | h3 | h02 | h13
          · exact thin_of_degenerate_stdSimplex hd Φ' φ hdeg
          · exfalso
            have hle : (@eqHit 0 0 1 φ).card ≤ 2 :=
              (Finset.card_le_card (Finset.inter_subset_left (s₂ := eqBlock 0 0))).trans
                (Finset.card_image_le.trans (by simp))
            omega
          · have hφ02 : SSet.stdSimplex.objEquiv φ =
                SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4) := by
              have h0 : (0 : Fin 4) ∈ @eqHit 0 0 1 φ := by rw [h02]; simp
              have h2 : (2 : Fin 4) ∈ @eqHit 0 0 1 φ := by rw [h02]; simp
              simp only [eqHit, Finset.mem_inter, Finset.mem_image, Finset.mem_univ,
                true_and] at h0 h2
              obtain ⟨a, ha⟩ := h0.1
              obtain ⟨b, hb⟩ := h2.1
              have h01 : φ 0 ≤ φ 1 := stdSimplex_monotone φ (by decide : (0 : Fin 2) ≤ 1)
              have ha0 : a = 0 := by
                by_contra hne
                have ha1 : a = 1 := Fin.ext (by
                  have := a.2; have : a.1 ≠ 0 := fun h => hne (Fin.ext h); change a.1 = 1; omega)
                rw [ha1] at ha
                by_cases hb0 : b = 0
                · rw [hb0] at hb; rw [ha, hb] at h01; exact absurd h01 (by decide)
                · have hb1 : b = 1 := Fin.ext (by
                    have := b.2; have : b.1 ≠ 0 := fun h => hb0 (Fin.ext h); change b.1 = 1; omega)
                  rw [hb1] at hb; rw [ha] at hb; exact absurd hb (by decide)
              have hb1 : b = 1 := by
                by_contra hne
                have hb0 : b = 0 := Fin.ext (by
                  have := b.2; have : b.1 ≠ 1 := fun h => hne (Fin.ext h); change b.1 = 0; omega)
                rw [ha0] at ha; rw [hb0] at hb; rw [ha] at hb; exact absurd hb (by decide)
              subst ha0; subst hb1
              exact hom_ext_fun fun i => by fin_cases i <;> simp [ha, hb] <;> decide
            rw [hφ02]
            have hstep : Y.1.sset.map (SimplexCategory.δ 1 ≫ SimplexCategory.δ 3).op Φ' =
                f1.app (op ⦋1⦌) (X.1.sset.δ 1 (X.1.sset.δ 3 Φ0)) := by
              dsimp only [Φ']
              rw [← NatTrans.naturality_apply f1, ← map_map, δ_eq_map, δ_eq_map]
            rw [hstep]
            have h3Φ : X.1.sset.δ 3 Φ0 = σL := by simpa [faces3] using hΦ_faces 3 (by decide)
            have h1L : X.1.sset.δ 1 σL = X.1.sset.σ 0 x1 := by
              simpa [facesL] using hσL_faces 1 (by decide)
            rw [h3Φ, h1L]
            exact Y.1.degenerate_le_thin 1 hd
              (map_degenerate_mem_degenerate f1 (X.1.sset.σ_mem_degenerate 0 x1))
          · have hφ13 : SSet.stdSimplex.objEquiv φ =
                SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4) := by
              have h1 : (1 : Fin 4) ∈ @eqHit 0 0 1 φ := by rw [h13]; simp
              have h3 : (3 : Fin 4) ∈ @eqHit 0 0 1 φ := by rw [h13]; simp
              simp only [eqHit, Finset.mem_inter, Finset.mem_image, Finset.mem_univ,
                true_and] at h1 h3
              obtain ⟨a, ha⟩ := h1.1
              obtain ⟨b, hb⟩ := h3.1
              have h01 : φ 0 ≤ φ 1 := stdSimplex_monotone φ (by decide : (0 : Fin 2) ≤ 1)
              have ha0 : a = 0 := by
                by_contra hne
                have ha1 : a = 1 := Fin.ext (by
                  have := a.2; have : a.1 ≠ 0 := fun h => hne (Fin.ext h); change a.1 = 1; omega)
                rw [ha1] at ha
                by_cases hb0 : b = 0
                · rw [hb0] at hb; rw [ha, hb] at h01; exact absurd h01 (by decide)
                · have hb1 : b = 1 := Fin.ext (by
                    have := b.2; have : b.1 ≠ 0 := fun h => hb0 (Fin.ext h); change b.1 = 1; omega)
                  rw [hb1] at hb; rw [ha] at hb; exact absurd hb (by decide)
              have hb1 : b = 1 := by
                by_contra hne
                have hb0 : b = 0 := Fin.ext (by
                  have := b.2; have : b.1 ≠ 1 := fun h => hne (Fin.ext h); change b.1 = 0; omega)
                rw [ha0] at ha; rw [hb0] at hb; rw [ha] at hb; exact absurd hb (by decide)
              subst ha0; subst hb1
              exact hom_ext_fun fun i => by fin_cases i <;> simp [ha, hb] <;> decide
            rw [hφ13]
            have hstep : Y.1.sset.map (SimplexCategory.δ 1 ≫ SimplexCategory.δ 0).op Φ' =
                f1.app (op ⦋1⦌) (X.1.sset.δ 1 (X.1.sset.δ 0 Φ0)) := by
              dsimp only [Φ']
              rw [← NatTrans.naturality_apply f1, ← map_map, δ_eq_map, δ_eq_map]
            rw [hstep]
            have h0Φ : X.1.sset.δ 0 Φ0 = σR := by simpa [faces3] using hΦ_faces 0 (by decide)
            have h1R : X.1.sset.δ 1 σR = X.1.sset.σ 0 x0 := by
              simpa [facesR] using hσR_faces 1 (by decide)
            rw [h0Φ, h1R]
            exact Y.1.degenerate_le_thin 1 hd
              (map_degenerate_mem_degenerate f1 (X.1.sset.σ_mem_degenerate 0 x0))
      let ψ : (Δ[0 + 0 + 3] : SSet.{0}) _⦋1⦌ :=
        SSet.stdSimplex.objEquiv.symm
          (SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4))
      have hψ_card : 2 ≤ (@eqHit 0 0 1 ψ).card := by
        have hsub : ({1, 2} : Finset (Fin 4)) ⊆ @eqHit 0 0 1 ψ := by
          intro z hz
          simp only [eqHit, eqBlock, Finset.mem_inter, Finset.mem_image, Finset.mem_univ,
            true_and, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
          rcases hz with rfl | rfl
          · exact ⟨⟨0, by decide⟩, by decide⟩
          · exact ⟨⟨1, by decide⟩, by decide⟩
        exact (by decide : 2 ≤ ({1, 2} : Finset (Fin 4)).card).trans (Finset.card_le_card hsub)
      have hsat := saturated_simplex (p := 0) (q := 0) Y.2 Φ' hsrc (le_refl 1) ψ hψ_card
      have hψ_val : Y.1.sset.map (SSet.stdSimplex.objEquiv ψ).op Φ' = f1.app (op ⦋1⦌) x := by
        simp only [ψ, Equiv.apply_symm_apply, Φ']
        rw [← NatTrans.naturality_apply f1, ← map_map, ← δ_eq_map, ← δ_eq_map]
        have h3Φ : X.1.sset.δ 3 Φ0 = σL := by simpa [faces3] using hΦ_faces 3 (by decide)
        have h0L : X.1.sset.δ 0 σL = x := by simpa [facesL] using hσL_faces 0 (by decide)
        rw [h3Φ, h0L]
      rw [← hψ_val]
      exact hsat

/-! #### Part 5: Non-fullness for n ≥ 2 via `Δ[2]` and `N_2(B² ℕ)` -/

/-- A 2-cocycle on `Δ[m]` with values in `(ℕ, +)`. -/
structure Cocycle2 (m : ℕ) where
  val : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → ℕ
  zero_of_not_strict : ∀ i j k, ¬ (i < j ∧ j < k) → val i j k = 0
  cocycle : ∀ i j k l, i ≤ j → j ≤ k → k ≤ l →
    val j k l + val i j l = val i k l + val i j k

lemma Cocycle2.ext {m : ℕ} {c₁ c₂ : Cocycle2 m}
    (h : ∀ i j k, c₁.val i j k = c₂.val i j k) : c₁ = c₂ := by
  cases c₁; cases c₂
  congr 1
  funext i j k
  exact h i j k

/-- The simplicial set `N_2(B² ℕ)` of ℕ-valued 2-cocycles. -/
def b2NatSSet : SSet.{0} where
  obj m := Cocycle2 m.unop.len
  map f := TypeCat.ofHom fun c =>
    { val := fun i j k => c.val (f.unop.toOrderHom i) (f.unop.toOrderHom j) (f.unop.toOrderHom k)
      zero_of_not_strict := fun i j k h => by
        apply c.zero_of_not_strict
        intro ⟨h1, h2⟩
        apply h
        exact ⟨lt_of_not_ge fun hle => not_lt_of_ge (f.unop.toOrderHom.monotone hle) h1,
               lt_of_not_ge fun hle => not_lt_of_ge (f.unop.toOrderHom.monotone hle) h2⟩
      cocycle := fun i j k l h1 h2 h3 =>
        c.cocycle _ _ _ _ (f.unop.toOrderHom.monotone h1)
          (f.unop.toOrderHom.monotone h2) (f.unop.toOrderHom.monotone h3) }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The marked simplicial set `N_2(B² ℕ)` with only `0` marked in dimension 2 and
everything marked in all other positive dimensions. -/
def b2NatMarked : MarkedSSet where
  sset := b2NatSSet
  thin m _ := if h : m = 2 then
    {c : b2NatSSet _⦋m⦌ | (c : Cocycle2 m).val ⟨0, by dsimp; omega⟩
      ⟨1, by dsimp; omega⟩ ⟨2, by dsimp; omega⟩ = 0}
  else Set.univ
  degenerate_le_thin m _ c hc := by
    split_ifs with hm
    · subst hm
      obtain ⟨r, hr, f, y, rfl⟩ := hc
      change (y : Cocycle2 r).val (f.toOrderHom 0) (f.toOrderHom 1) (f.toOrderHom 2) = 0
      apply (y : Cocycle2 r).zero_of_not_strict
      intro ⟨h1, h2⟩
      have h0 : (f.toOrderHom 0).1 < (f.toOrderHom 1).1 := h1
      have h12 : (f.toOrderHom 1).1 < (f.toOrderHom 2).1 := h2
      have h2lt : (f.toOrderHom 2).1 < r + 1 := (f.toOrderHom 2).2
      omega
    · trivial

lemma mem_b2NatMarked_thin_two_iff (c : b2NatSSet _⦋2⦌) :
    c ∈ b2NatMarked.thin 2 (by omega) ↔ (c : Cocycle2 2).val 0 1 2 = 0 := by
  dsimp [b2NatMarked]
  exact Iff.rfl

/-- The zero 2-cocycle. -/
def cocycle2Zero (m : ℕ) : Cocycle2 m where
  val _ _ _ := 0
  zero_of_not_strict _ _ _ _ := rfl
  cocycle _ _ _ _ _ _ _ := rfl

/-- The non-zero 2-cocycle `1` on `Δ[2]`. -/
def cocycle2One : Cocycle2 2 where
  val i j k := if i = 0 ∧ j = 1 ∧ k = 2 then 1 else 0
  zero_of_not_strict i j k h := by
    split_ifs with h1
    · exfalso; apply h; rcases h1 with ⟨rfl, rfl, rfl⟩; decide
    · rfl
  cocycle i j k l h1 h2 h3 := by
    rcases eq_or_lt_of_le h1 with rfl | h1'
    · have hne : ∀ z : Fin 3, ¬ (i = 0 ∧ i = 1 ∧ z = 2) := by
        rintro z ⟨rfl, h, _⟩; exact absurd h (by decide)
      simp [hne]
    · rcases eq_or_lt_of_le h2 with rfl | h2'
      · have hne1 : ∀ z : Fin 3, ¬ (j = 0 ∧ j = 1 ∧ z = 2) := by
          rintro z ⟨rfl, h, _⟩; exact absurd h (by decide)
        have hne2 : ∀ z : Fin 3, ¬ (z = 0 ∧ j = 1 ∧ j = 2) := by
          rintro z ⟨_, rfl, h⟩; exact absurd h (by decide)
        simp [hne1, hne2]
      · rcases eq_or_lt_of_le h3 with rfl | h3'
        · have hne : ∀ z : Fin 3, ¬ (z = 0 ∧ k = 1 ∧ k = 2) := by
            rintro z ⟨_, rfl, h⟩; exact absurd h (by decide)
          simp [hne]
        · omega

/-- Helper: a 1-simplex of `Δ[2]` is degenerate iff its two vertices are equal. -/
lemma delta2_degenerate_one_iff (x : (Δ[2] : SSet.{0}) _⦋1⦌) :
    x ∈ (Δ[2] : SSet.{0}).degenerate 1 ↔ x 0 = x 1 := by
  constructor
  · rintro ⟨r, hr, φ, y, rfl⟩
    have hr0 : r = 0 := by omega
    subst hr0
    change y (φ.toOrderHom 0) = y (φ.toOrderHom 1)
    have h0 : (φ.toOrderHom 0).1 = 0 := Nat.lt_one_iff.mp (φ.toOrderHom 0).2
    have h1 : (φ.toOrderHom 1).1 = 0 := Nat.lt_one_iff.mp (φ.toOrderHom 1).2
    rw [Fin.ext (h0.trans h1.symm)]
  · intro h
    refine ⟨0, Nat.zero_lt_one, SimplexCategory.const ⦋1⦌ ⦋0⦌ 0,
      SSet.stdSimplex.objMk (OrderHom.const _ (x 0)), ?_⟩
    apply SSet.stdSimplex.ext
    intro i
    fin_cases i
    · rfl
    · change x 0 = x 1; exact h

/-- The standard 2-simplex `Δ[2]` with all simplices of dimension `≥ 2` marked (and only
degenerate 1-simplices marked). -/
def delta2Marked : MarkedSSet where
  sset := Δ[2]
  thin m _ := if m = 1 then (Δ[2] : SSet.{0}).degenerate m else Set.univ
  degenerate_le_thin m _ x hx := by
    split_ifs
    · exact hx
    · trivial

lemma delta2Marked_isSatComplicial (n : ℕ) (hn : 2 ≤ n) :
    IsSatComplicialSet n delta2Marked where
  n_trivial m hm _ := by
    simp only [delta2Marked]
    split_ifs with h
    · omega
    · exact Set.mem_univ _
  horn_filling m hm k f := by
    have hmem0 : ∀ i : Fin (m + 1),
        SSet.stdSimplex.objMk (n := ⦋m⦌) (m := op ⦋0⦌) (OrderHom.const _ i) ∈
          (SSet.horn.{0} m k).obj (op ⦋0⦌) := by
      intro i
      rw [SSet.mem_horn_iff_notMem_range]
      have hcard : ({k, i} : Finset (Fin (m + 1))).card <
          (Finset.univ : Finset (Fin (m + 1))).card := by
        have := Finset.card_le_two (a := k) (b := i)
        rw [Finset.card_fin]; omega
      obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      exact ⟨j, hj.1, by rintro ⟨t, ht⟩; exact hj.2 ht.symm⟩
    let v : Fin (m + 1) → Fin 3 := fun i =>
      let w : (Δ[2] : SSet.{0}) _⦋0⦌ :=
        f.1.app (op ⦋0⦌) ⟨SSet.stdSimplex.objMk (OrderHom.const _ i), hmem0 i⟩
      w 0
    have hedge_val : ∀ (a b : Fin (m + 1)) (hab : a ≤ b)
        (hmem : SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkOfLe a b hab) ∈
          (SSet.horn.{0} m k).obj (op ⦋1⦌)),
        let e : (Δ[2] : SSet.{0}) _⦋1⦌ :=
          f.1.app (op ⦋1⦌) ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkOfLe a b hab), hmem⟩
        e 0 = v a ∧ e 1 = v b := by
      intro a b hab hmem
      let u : (SSet.horn.{0} m k).toSSet _⦋1⦌ :=
        ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkOfLe a b hab), hmem⟩
      constructor
      · have hnat := NatTrans.naturality_apply f.1 (SimplexCategory.δ (1 : Fin 2)).op u
        have harg : (admissibleHorn m k).sset.map (SimplexCategory.δ (1 : Fin 2)).op u =
            ⟨SSet.stdSimplex.objMk (OrderHom.const _ a), hmem0 a⟩ := by
          apply Subtype.ext; apply SSet.stdSimplex.ext; intro t; fin_cases t; rfl
        rw [harg] at hnat
        exact congrArg (fun w : (Δ[2] : SSet.{0}) _⦋0⦌ => w 0) hnat.symm
      · have hnat := NatTrans.naturality_apply f.1 (SimplexCategory.δ (0 : Fin 2)).op u
        have harg : (admissibleHorn m k).sset.map (SimplexCategory.δ (0 : Fin 2)).op u =
            ⟨SSet.stdSimplex.objMk (OrderHom.const _ b), hmem0 b⟩ := by
          apply Subtype.ext; apply SSet.stdSimplex.ext; intro t; fin_cases t; rfl
        rw [harg] at hnat
        exact congrArg (fun w : (Δ[2] : SSet.{0}) _⦋0⦌ => w 0) hnat.symm
    have hedge_le : ∀ (a b : Fin (m + 1)) (hab : a ≤ b),
        SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkOfLe a b hab) ∈
          (SSet.horn.{0} m k).obj (op ⦋1⦌) → v a ≤ v b := by
      intro a b hab hmem
      obtain ⟨h0, h1⟩ := hedge_val a b hab hmem
      let e : (Δ[2] : SSet.{0}) _⦋1⦌ :=
        f.1.app (op ⦋1⦌) ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkOfLe a b hab), hmem⟩
      have hle : e 0 ≤ e 1 := stdSimplex_monotone e (by decide : (0 : Fin 2) ≤ 1)
      exact (le_of_eq h0.symm).trans (hle.trans (le_of_eq h1))
    have hedge_eq : ∀ (a b : Fin (m + 1)) (hab : a ≤ b)
        (hmem : SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkOfLe a b hab) ∈
          (SSet.horn.{0} m k).obj (op ⦋1⦌)),
        ContainsAdj k (SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkOfLe a b hab)) →
        v a = v b := by
      intro a b hab hmem hadj
      obtain ⟨h0, h1⟩ := hedge_val a b hab hmem
      let e : (Δ[2] : SSet.{0}) _⦋1⦌ :=
        f.1.app (op ⦋1⦌) ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkOfLe a b hab), hmem⟩
      have hthin : e ∈ delta2Marked.thin 1 (le_refl 1) :=
        f.2 1 (le_refl 1) _ (Or.inr hadj)
      simp only [delta2Marked, ↓reduceIte] at hthin
      have he : e 0 = e 1 := (delta2_degenerate_one_iff e).mp hthin
      exact h0.symm.trans (he.trans h1)
    have hv_mono : Monotone v := by
      intro a b hab
      by_cases hm3 : 3 ≤ m
      · apply hedge_le a b hab
        rw [SSet.mem_horn_iff_notMem_range]
        have hcard : ({k, a, b} : Finset (Fin (m + 1))).card <
            (Finset.univ : Finset (Fin (m + 1))).card := by
          have := Finset.card_le_three (a := k) (b := a) (c := b)
          rw [Finset.card_fin]; omega
        obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        refine ⟨j, hj.1, ?_⟩
        rintro ⟨t, ht⟩
        fin_cases t
        · exact hj.2.1 ht.symm
        · exact hj.2.2 ht.symm
      · have hm2 : m = 2 := by omega
        subst hm2
        have ha3 : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
        have hb3 : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> simp
        fin_cases k
        · have h01_mem : SSet.stdSimplex.objEquiv.symm
              (SimplexCategory.mkOfLe (0 : Fin 3) 1 (by decide)) ∈
              (SSet.horn.{0} 2 0).obj (op ⦋1⦌) := by
            rw [SSet.mem_horn_iff_notMem_range]
            exact ⟨2, by decide, by rintro ⟨t, ht⟩; fin_cases t <;> revert ht <;> decide⟩
          have h02_mem : SSet.stdSimplex.objEquiv.symm
              (SimplexCategory.mkOfLe (0 : Fin 3) 2 (by decide)) ∈
              (SSet.horn.{0} 2 0).obj (op ⦋1⦌) := by
            rw [SSet.mem_horn_iff_notMem_range]
            exact ⟨1, by decide, by rintro ⟨t, ht⟩; fin_cases t <;> revert ht <;> decide⟩
          have h01 : v 0 = v 1 := hedge_eq 0 1 (by decide) h01_mem fun j hj => by
            fin_cases j
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
            · exfalso; revert hj; decide
          have h02 : v 0 ≤ v 2 := hedge_le 0 2 (by decide) h02_mem
          have h01' : (v 0).1 = (v 1).1 := congrArg Fin.val h01
          have h02' : (v 0).1 ≤ (v 2).1 := h02
          rcases ha3 with rfl | rfl | rfl <;> rcases hb3 with rfl | rfl | rfl <;>
            (try exact absurd hab (by decide)) <;> simp only [Fin.le_def] <;> omega
        · have h01 : v 0 ≤ v 1 := hedge_le 0 1 (by decide) (by
            rw [SSet.mem_horn_iff_notMem_range]
            exact ⟨2, by decide, by rintro ⟨t, ht⟩; fin_cases t <;> revert ht <;> decide⟩)
          have h12 : v 1 ≤ v 2 := hedge_le 1 2 (by decide) (by
            rw [SSet.mem_horn_iff_notMem_range]
            exact ⟨0, by decide, by rintro ⟨t, ht⟩; fin_cases t <;> revert ht <;> decide⟩)
          have h01' : (v 0).1 ≤ (v 1).1 := h01
          have h12' : (v 1).1 ≤ (v 2).1 := h12
          rcases ha3 with rfl | rfl | rfl <;> rcases hb3 with rfl | rfl | rfl <;>
            (try exact absurd hab (by decide)) <;> simp only [Fin.le_def] <;> omega
        · have h12_mem : SSet.stdSimplex.objEquiv.symm
              (SimplexCategory.mkOfLe (1 : Fin 3) 2 (by decide)) ∈
              (SSet.horn.{0} 2 2).obj (op ⦋1⦌) := by
            rw [SSet.mem_horn_iff_notMem_range]
            exact ⟨0, by decide, by rintro ⟨t, ht⟩; fin_cases t <;> revert ht <;> decide⟩
          have h02_mem : SSet.stdSimplex.objEquiv.symm
              (SimplexCategory.mkOfLe (0 : Fin 3) 2 (by decide)) ∈
              (SSet.horn.{0} 2 2).obj (op ⦋1⦌) := by
            rw [SSet.mem_horn_iff_notMem_range]
            exact ⟨1, by decide, by rintro ⟨t, ht⟩; fin_cases t <;> revert ht <;> decide⟩
          have h12 : v 1 = v 2 := hedge_eq 1 2 (by decide) h12_mem fun j hj => by
            fin_cases j
            · exfalso; revert hj; decide
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
          have h02 : v 0 ≤ v 2 := hedge_le 0 2 (by decide) h02_mem
          have h12' : (v 1).1 = (v 2).1 := congrArg Fin.val h12
          have h02' : (v 0).1 ≤ (v 2).1 := h02
          rcases ha3 with rfl | rfl | rfl <;> rcases hb3 with rfl | rfl | rfl <;>
            (try exact absurd hab (by decide)) <;> simp only [Fin.le_def] <;> omega
    let g_hom : (Δ[m] : SSet.{0}) ⟶ Δ[2] :=
      SSet.yonedaEquiv.symm (SSet.stdSimplex.objMk ⟨v, hv_mono⟩)
    refine ⟨⟨g_hom, fun d hd x hx => ?_⟩, ?_⟩
    · dsimp only [admissibleSimplex] at x hx
      simp only [delta2Marked]
      split_ifs with hd1
      · subst hd1
        rcases hx with hdeg | hadj
        · exact map_degenerate_mem_degenerate g_hom hdeg
        · have hx_mem : x ∈ (SSet.horn.{0} m k).obj (op ⦋1⦌) := by
            rw [SSet.mem_horn_iff_notMem_range]
            have hk_in : k ∈ Set.range x := hadj k ⟨by omega, by omega⟩
            have hcard : (Finset.univ.image (x : Fin 2 → Fin (m + 1))).card ≤ 2 :=
              Finset.card_image_le.trans (by simp)
            have hlt : (Finset.univ.image (x : Fin 2 → Fin (m + 1))).card <
                (Finset.univ : Finset (Fin (m + 1))).card := by
              rw [Finset.card_fin]; omega
            obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
            have hjk : j ≠ k := by
              rintro rfl
              obtain ⟨t, ht⟩ := hk_in
              exact hj (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, ht⟩)
            exact ⟨j, hjk, fun ⟨t, ht⟩ => hj (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, ht⟩)⟩
          have hle : x 0 ≤ x 1 := stdSimplex_monotone x (by decide : (0 : Fin 2) ≤ 1)
          have hx_eq : x = SSet.stdSimplex.objEquiv.symm
              (SimplexCategory.mkOfLe (x 0) (x 1) hle) := by
            apply SSet.stdSimplex.ext; intro t; fin_cases t <;> rfl
          rw [hx_eq] at hx_mem hadj
          exact (delta2_degenerate_one_iff (g_hom.app (op ⦋1⦌) x)).mpr
            (hedge_eq (x 0) (x 1) hle hx_mem hadj)
      · exact Set.mem_univ _
    · apply Subtype.ext
      ext ⟨⟨d⟩⟩ u
      apply SSet.stdSimplex.ext
      intro t
      have hnat := NatTrans.naturality_apply f.1 (SimplexCategory.const ⦋0⦌ ⦋d⦌ t).op u
      have harg : (admissibleHorn m k).sset.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ t).op u =
          ⟨SSet.stdSimplex.objMk (OrderHom.const _ (u.1 t)), hmem0 (u.1 t)⟩ := by
        apply Subtype.ext; apply SSet.stdSimplex.ext; intro s; fin_cases s; rfl
      rw [harg] at hnat
      let fu : (Δ[2] : SSet.{0}) _⦋d⦌ := f.1.app (op ⦋d⦌) u
      have hval : fu t = v (u.1 t) :=
        congrArg (fun w : (Δ[2] : SSet.{0}) _⦋0⦌ => w 0) hnat.symm
      exact hval.symm
  thinness_ext m hm k f := by
    refine ⟨⟨f.1, fun d hd x hx => ?_⟩, Subtype.ext (Category.id_comp f.1)⟩
    dsimp only [thinExtTgt] at x hx
    simp only [delta2Marked]
    split_ifs with hd1
    · subst hd1
      rcases hx with hdeg | hadj | ⟨i, hr⟩
      · exact map_degenerate_mem_degenerate f.1 hdeg
      · exact f.2 1 hd x (Or.inr (Or.inl hadj))
      · rcases eq_or_ne i k with rfl | hik
        · by_cases hinj : Function.Injective (x : Fin 2 → Fin (m + 1))
          · have hm2 : m = 2 := by
              have h1 : (Finset.univ.image (x : Fin 2 → Fin (m + 1))).card = 2 := by
                rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
              have h2 : Finset.univ.image (x : Fin 2 → Fin (m + 1)) = {i}ᶜ := by
                ext j
                simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_compl,
                  Finset.mem_singleton]
                simpa [Set.mem_range] using Set.ext_iff.mp hr j
              rw [h2, Finset.card_compl, Finset.card_singleton, Fintype.card_fin] at h1
              omega
            subst hm2
            let y : (Δ[2] : SSet.{0}) _⦋2⦌ := SSet.yonedaEquiv f.1
            have hf_eq : f.1 = SSet.yonedaEquiv.symm y :=
              (Equiv.symm_apply_apply SSet.yonedaEquiv f.1).symm
            have hface_eq : ∀ j : Fin 3, j ≠ i →
                let fj : (Δ[2] : SSet.{0}) _⦋1⦌ :=
                  f.1.app (op ⦋1⦌) (SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ j))
                fj 0 = fj 1 := by
              intro j hji
              have hthin : f.1.app (op ⦋1⦌)
                  (SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ j)) ∈
                  delta2Marked.thin 1 (le_refl 1) :=
                f.2 1 (le_refl 1) _ (Or.inr (Or.inr ⟨j, hji, range_objEquiv_symm_δ j⟩))
              simp only [delta2Marked, ↓reduceIte] at hthin
              exact (delta2_degenerate_one_iff _).mp hthin
            have h01 : y 0 = y 1 ∧ y 1 = y 2 := by
              fin_cases i
              · have h1 := hface_eq 1 (by decide)
                have h2 := hface_eq 2 (by decide)
                dsimp only at h1 h2; rw [hf_eq] at h1 h2
                exact ⟨h2, h2.symm.trans h1⟩
              · have h0 := hface_eq 0 (by decide)
                have h2 := hface_eq 2 (by decide)
                dsimp only at h0 h2; rw [hf_eq] at h0 h2
                exact ⟨h2, h0⟩
              · have h0 := hface_eq 0 (by decide)
                have h1 := hface_eq 1 (by decide)
                dsimp only at h0 h1; rw [hf_eq] at h0 h1
                exact ⟨h1.trans h0.symm, h0⟩
            have hall : ∀ r : Fin 3, y r = y 0 := fun r => by
              rcases (by fin_cases r <;> simp : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl
              · rfl
              · exact h01.1.symm
              · exact (h01.1.trans h01.2).symm
            let fx : (Δ[2] : SSet.{0}) _⦋1⦌ := f.1.app (op ⦋1⦌) x
            have hgoal : fx 0 = fx 1 := by
              dsimp only [fx]
              rw [hf_eq]; change y (x 0) = y (x 1); rw [hall (x 0), hall (x 1)]
            exact (delta2_degenerate_one_iff fx).mpr hgoal
          · exact map_degenerate_mem_degenerate f.1
              (stdSimplex_degenerate_of_not_injective x hinj)
        · have hthin := f.2 1 hd x (Or.inr (Or.inr ⟨i, hik, hr⟩))
          simp only [delta2Marked, ↓reduceIte] at hthin
          exact hthin
    · exact Set.mem_univ _
  saturated p q f := by
    refine ⟨⟨f.1, fun d hd x hx => ?_⟩, Subtype.ext (Category.id_comp f.1)⟩
    dsimp only [satTgt] at x hx
    simp only [delta2Marked]
    split_ifs with hd1
    · subst hd1
      rcases hx with hdeg | hcard
      · exact map_degenerate_mem_degenerate f.1 hdeg
      · let y : (Δ[2] : SSet.{0}) _⦋p + q + 3⦌ := SSet.yonedaEquiv f.1
        have hf_eq : f.1 = SSet.yonedaEquiv.symm y :=
          (Equiv.symm_apply_apply SSet.yonedaEquiv f.1).symm
        let v0 : Fin (p + q + 4) := ⟨p, by omega⟩
        let v1 : Fin (p + q + 4) := ⟨p + 1, by omega⟩
        let v2 : Fin (p + q + 4) := ⟨p + 2, by omega⟩
        let v3 : Fin (p + q + 4) := ⟨p + 3, by omega⟩
        have hy02 : y v0 = y v2 := by
          let e02 : (Δ[p + q + 3] : SSet.{0}) _⦋1⦌ :=
            SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkOfLe v0 v2 (by show p ≤ p + 2; omega))
          have hthin : f.1.app (op ⦋1⦌) e02 ∈ delta2Marked.thin 1 (le_refl 1) := by
            apply f.2 1 (le_refl 1) e02
            right; right; left
            ext j
            simp only [eqHit, eqBlock, Finset.mem_inter, Finset.mem_image, Finset.mem_univ,
              true_and, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨⟨t, ht⟩, _⟩
              fin_cases t
              · left; exact ht.symm
              · right; exact ht.symm
            · rintro (rfl | rfl)
              · exact ⟨⟨0, rfl⟩, by dsimp [v0]; omega⟩
              · exact ⟨⟨1, rfl⟩, by dsimp [v2]; omega⟩
          simp only [delta2Marked, ↓reduceIte] at hthin
          have := (delta2_degenerate_one_iff _).mp hthin
          rw [hf_eq] at this
          exact this
        have hy13 : y v1 = y v3 := by
          let e13 : (Δ[p + q + 3] : SSet.{0}) _⦋1⦌ :=
            SSet.stdSimplex.objEquiv.symm
              (SimplexCategory.mkOfLe v1 v3 (by show p + 1 ≤ p + 3; omega))
          have hthin : f.1.app (op ⦋1⦌) e13 ∈ delta2Marked.thin 1 (le_refl 1) := by
            apply f.2 1 (le_refl 1) e13
            right; right; right
            ext j
            simp only [eqHit, eqBlock, Finset.mem_inter, Finset.mem_image, Finset.mem_univ,
              true_and, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨⟨t, ht⟩, _⟩
              fin_cases t
              · left; exact ht.symm
              · right; exact ht.symm
            · rintro (rfl | rfl)
              · exact ⟨⟨0, rfl⟩, by dsimp [v1]; omega⟩
              · exact ⟨⟨1, rfl⟩, by dsimp [v3]; omega⟩
          simp only [delta2Marked, ↓reduceIte] at hthin
          have := (delta2_degenerate_one_iff _).mp hthin
          rw [hf_eq] at this
          exact this
        have hy_const : ∀ j : Fin (p + q + 4), j ∈ eqBlock p q → y j = y v0 := by
          intro j hj
          simp only [eqBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have h01 : y v0 ≤ y v1 := stdSimplex_monotone y (by show p ≤ p + 1; omega)
          have h12 : y v1 ≤ y v2 := stdSimplex_monotone y (by show p + 1 ≤ p + 2; omega)
          have h23 : y v2 ≤ y v3 := stdSimplex_monotone y (by show p + 2 ≤ p + 3; omega)
          have heq1 : y v1 = y v0 := le_antisymm (h12.trans (le_of_eq hy02.symm)) h01
          have heq3 : y v3 = y v0 := hy13.symm.trans heq1
          have hj_le : y v0 ≤ y j := stdSimplex_monotone y hj.1
          have hj_ge : y j ≤ y v3 := stdSimplex_monotone y hj.2
          exact le_antisymm (hj_ge.trans (le_of_eq heq3)) hj_le
        have hsub : @eqHit p q 1 x ⊆ Finset.univ.image (x : Fin 2 → Fin (p + q + 4)) :=
          Finset.inter_subset_left
        have hcard_eq : (@eqHit p q 1 x).card =
            (Finset.univ.image (x : Fin 2 → Fin (p + q + 4))).card :=
          le_antisymm (Finset.card_le_card hsub)
            ((Finset.card_image_le.trans (by simp)).trans hcard)
        have heq_set : @eqHit p q 1 x = Finset.univ.image (x : Fin 2 → Fin (p + q + 4)) :=
          Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
        have hx0_in : x 0 ∈ eqBlock p q := by
          have : x 0 ∈ @eqHit p q 1 x := by
            rw [heq_set]; exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
          exact (Finset.mem_inter.mp this).2
        have hx1_in : x 1 ∈ eqBlock p q := by
          have : x 1 ∈ @eqHit p q 1 x := by
            rw [heq_set]; exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩
          exact (Finset.mem_inter.mp this).2
        let fx : (Δ[2] : SSet.{0}) _⦋1⦌ := f.1.app (op ⦋1⦌) x
        have hgoal : fx 0 = fx 1 := by
          dsimp only [fx]
          rw [hf_eq]; change y (x 0) = y (x 1); rw [hy_const (x 0) hx0_in, hy_const (x 1) hx1_in]
        exact (delta2_degenerate_one_iff fx).mpr hgoal
    · exact Set.mem_univ _

lemma b2NatMarked_isSatComplicial (n : ℕ) (hn : 2 ≤ n) :
    IsSatComplicialSet n b2NatMarked where
  n_trivial m hm _ := by
    simp only [b2NatMarked]
    split_ifs with h
    · omega
    · exact Set.mem_univ _
  horn_filling m hm k f := by
    by_cases hm2 : m = 2
    · subst hm2
      let g_hom : (Δ[2] : SSet.{0}) ⟶ b2NatSSet := SSet.yonedaEquiv.symm (cocycle2Zero 2)
      refine ⟨⟨g_hom, fun d hd x _ => ?_⟩, ?_⟩
      · simp only [b2NatMarked]
        split_ifs with hd2
        · subst hd2; rfl
        · exact Set.mem_univ _
      · apply Subtype.ext
        ext ⟨⟨d⟩⟩ u
        apply Cocycle2.ext
        intro a b e
        change (cocycle2Zero 2).val (u.1 a) (u.1 b) (u.1 e) =
          (f.1.app (op ⦋d⦌) u : Cocycle2 d).val a b e
        dsimp only [cocycle2Zero]
        symm
        by_cases hstrict : a < b ∧ b < e
        · obtain ⟨r, _, hr⟩ := (SSet.mem_horn_iff_notMem_range u.1 k).mp u.2
          have hcard : (Finset.univ.image (u.1 : Fin (d + 1) → Fin 3)).card ≤ 2 := by
            have hsub : Finset.univ.image (u.1 : Fin (d + 1) → Fin 3) ⊆
                ({r}ᶜ : Finset (Fin 3)) := by
              intro z hz
              simp only [Finset.mem_compl, Finset.mem_singleton]
              obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hz
              intro heq; exact hr ⟨t, heq⟩
            exact (Finset.card_le_card hsub).trans
              (by simp [Finset.card_compl, Fintype.card_fin])
          have hnot : ¬ (u.1 a < u.1 b ∧ u.1 b < u.1 e) := by
            intro ⟨h1, h2⟩
            have h3 : ({u.1 a, u.1 b, u.1 e} : Finset (Fin 3)) ⊆
                Finset.univ.image (u.1 : Fin (d + 1) → Fin 3) := by
              intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl <;>
                exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
            have h3c : ({u.1 a, u.1 b, u.1 e} : Finset (Fin 3)).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
              · simp [ne_of_lt h2]
              · simp [ne_of_lt h1, ne_of_lt (h1.trans h2)]
            have := (Finset.card_le_card h3).trans hcard
            omega
          let φ : ⦋2⦌ ⟶ ⦋d⦌ :=
            SimplexCategory.mkOfLeComp a b e (le_of_lt hstrict.1) (le_of_lt hstrict.2)
          have hnat := NatTrans.naturality_apply f.1 φ.op u
          have hval : (f.1.app (op ⦋d⦌) u : Cocycle2 d).val a b e =
              (f.1.app (op ⦋2⦌) ((admissibleHorn 2 k).sset.map φ.op u) : Cocycle2 2).val 0 1 2 :=
            congrArg (fun w : Cocycle2 2 => w.val 0 1 2) hnat.symm
          rw [hval]
          have hdeg : ((admissibleHorn 2 k).sset.map φ.op u).1 ∈
              (Δ[2] : SSet.{0}).degenerate 2 := by
            apply stdSimplex_degenerate_of_not_injective
            intro hinj
            apply hnot
            have hsm := (stdSimplex_monotone
              ((admissibleHorn 2 k).sset.map φ.op u).1).strictMono_of_injective hinj
            exact ⟨hsm (by decide : (0 : Fin 3) < 1), hsm (by decide : (1 : Fin 3) < 2)⟩
          have hthin := f.2 2 (by omega) ((admissibleHorn 2 k).sset.map φ.op u) (Or.inl hdeg)
          exact (mem_b2NatMarked_thin_two_iff _).mp hthin
        · exact (f.1.app (op ⦋d⦌) u : Cocycle2 d).zero_of_not_strict a b e hstrict
    · by_cases hm3 : m = 3
      · subst hm3
        let vFace (r : Fin 4) (hr : r ≠ k) : ℕ :=
          (f.1.app (op ⦋2⦌) ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ r),
            (SSet.objEquiv_symm_δ_mem_horn_iff r k).mpr hr⟩ : Cocycle2 2).val 0 1 2
        have hthin_face : ∀ (r : Fin 4) (hr : r ≠ k),
            ContainsAdj k (SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ r)) →
            vFace r hr = 0 := by
          intro r hr hadj
          have hthin := f.2 2 (by omega) ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ r),
            (SSet.objEquiv_symm_δ_mem_horn_iff r k).mpr hr⟩ (Or.inr hadj)
          exact (mem_b2NatMarked_thin_two_iff _).mp hthin
        have hex : ∃ a : Fin 4 → ℕ, a 0 + a 2 = a 1 + a 3 ∧ ∀ r (hr : r ≠ k), a r = vFace r hr := by
          fin_cases k
          · have h2 : vFace 2 (by decide) = 0 := hthin_face 2 (by decide) fun j hj => by
              fin_cases j
              · exact ⟨0, by decide⟩
              · exact ⟨1, by decide⟩
              · exfalso; revert hj; decide
              · exfalso; revert hj; decide
            have h3 : vFace 3 (by decide) = 0 := hthin_face 3 (by decide) fun j hj => by
              fin_cases j
              · exact ⟨0, by decide⟩
              · exact ⟨1, by decide⟩
              · exfalso; revert hj; decide
              · exfalso; revert hj; decide
            let aFun : Fin 4 → ℕ := fun t =>
              if t = 0 then vFace 1 (by decide) else if t = 1 then vFace 1 (by decide) else 0
            refine ⟨aFun, by simp [aFun], fun r hr => ?_⟩
            rcases (by fin_cases r <;> simp : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with
              rfl | rfl | rfl | rfl
            · exact absurd rfl hr
            · rfl
            · exact h2.symm
            · exact h3.symm
          · have h3 : vFace 3 (by decide) = 0 := hthin_face 3 (by decide) fun j hj => by
              fin_cases j
              · exact ⟨0, by decide⟩
              · exact ⟨1, by decide⟩
              · exact ⟨2, by decide⟩
              · exfalso; revert hj; decide
            let aFun : Fin 4 → ℕ := fun t =>
              if t = 0 then vFace 0 (by decide)
              else if t = 1 then vFace 0 (by decide) + vFace 2 (by decide)
              else if t = 2 then vFace 2 (by decide)
              else 0
            refine ⟨aFun, by simp [aFun], fun r hr => ?_⟩
            rcases (by fin_cases r <;> simp : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with
              rfl | rfl | rfl | rfl
            · rfl
            · exact absurd rfl hr
            · rfl
            · exact h3.symm
          · have h0 : vFace 0 (by decide) = 0 := hthin_face 0 (by decide) fun j hj => by
              fin_cases j
              · exfalso; revert hj; decide
              · exact ⟨0, by decide⟩
              · exact ⟨1, by decide⟩
              · exact ⟨2, by decide⟩
            let aFun : Fin 4 → ℕ := fun t =>
              if t = 0 then 0
              else if t = 1 then vFace 1 (by decide)
              else if t = 2 then vFace 1 (by decide) + vFace 3 (by decide)
              else vFace 3 (by decide)
            refine ⟨aFun, by simp [aFun], fun r hr => ?_⟩
            rcases (by fin_cases r <;> simp : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with
              rfl | rfl | rfl | rfl
            · exact h0.symm
            · rfl
            · exact absurd rfl hr
            · rfl
          · have h0 : vFace 0 (by decide) = 0 := hthin_face 0 (by decide) fun j hj => by
              fin_cases j
              · exfalso; revert hj; decide
              · exfalso; revert hj; decide
              · exact ⟨1, by decide⟩
              · exact ⟨2, by decide⟩
            have h1 : vFace 1 (by decide) = 0 := hthin_face 1 (by decide) fun j hj => by
              fin_cases j
              · exfalso; revert hj; decide
              · exfalso; revert hj; decide
              · exact ⟨1, by decide⟩
              · exact ⟨2, by decide⟩
            let aFun : Fin 4 → ℕ := fun t =>
              if t = 0 then 0
              else if t = 1 then 0
              else if t = 2 then vFace 2 (by decide)
              else vFace 2 (by decide)
            refine ⟨aFun, by simp [aFun], fun r hr => ?_⟩
            rcases (by fin_cases r <;> simp : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with
              rfl | rfl | rfl | rfl
            · exact h0.symm
            · exact h1.symm
            · rfl
            · exact absurd rfl hr
        obtain ⟨a, ha_eq, ha_face⟩ := hex
        let c3val : Fin 4 → Fin 4 → Fin 4 → ℕ := fun i j l =>
          if i = 1 ∧ j = 2 ∧ l = 3 then a 0
          else if i = 0 ∧ j = 2 ∧ l = 3 then a 1
          else if i = 0 ∧ j = 1 ∧ l = 3 then a 2
          else if i = 0 ∧ j = 1 ∧ l = 2 then a 3
          else 0
        have hc3z : ∀ i j l : Fin 4, ¬ (i < j ∧ j < l) → c3val i j l = 0 := by
          intro i j l h
          dsimp only [c3val]
          split_ifs with h0 h1 h2 h3
          · exfalso; apply h; rcases h0 with ⟨rfl, rfl, rfl⟩; decide
          · exfalso; apply h; rcases h1 with ⟨rfl, rfl, rfl⟩; decide
          · exfalso; apply h; rcases h2 with ⟨rfl, rfl, rfl⟩; decide
          · exfalso; apply h; rcases h3 with ⟨rfl, rfl, rfl⟩; decide
          · rfl
        let c3 : Cocycle2 3 :=
          { val := c3val
            zero_of_not_strict := hc3z
            cocycle := fun i j l p h1 h2 h3 => by
              rcases eq_or_lt_of_le h1 with rfl | h1'
              · rw [hc3z i i p (by omega), hc3z i i l (by omega)]
              · rcases eq_or_lt_of_le h2 with rfl | h2'
                · rw [hc3z j j p (by omega), hc3z i j j (by omega), zero_add, add_zero]
                · rcases eq_or_lt_of_le h3 with rfl | h3'
                  · rw [hc3z j l l (by omega), hc3z i l l (by omega)]
                  · have h1'' : i.1 < j.1 := h1'
                    have h2'' : j.1 < l.1 := h2'
                    have h3'' : l.1 < p.1 := h3'
                    have hp' : p.1 < 4 := p.2
                    have hi : i = 0 := Fin.ext (by change i.1 = 0; omega)
                    have hj : j = 1 := Fin.ext (by change j.1 = 1; omega)
                    have hl : l = 2 := Fin.ext (by change l.1 = 2; omega)
                    have hp : p = 3 := Fin.ext (by change p.1 = 3; omega)
                    subst hi; subst hj; subst hl; subst hp
                    simpa [c3val] using ha_eq }
        let g_hom : (Δ[3] : SSet.{0}) ⟶ b2NatSSet := SSet.yonedaEquiv.symm c3
        refine ⟨⟨g_hom, fun d hd x hx => ?_⟩, ?_⟩
        · dsimp only [admissibleSimplex] at x hx
          by_cases hd2 : d = 2
          · subst hd2
            apply (mem_b2NatMarked_thin_two_iff _).mpr
            rcases hx with hdeg | hadj
            · exact (mem_b2NatMarked_thin_two_iff _).mp
                (b2NatMarked.degenerate_le_thin 2 (by omega)
                  (map_degenerate_mem_degenerate g_hom hdeg))
            · by_cases hinj : Function.Injective (x : Fin 3 → Fin 4)
              · have hcard : (Finset.univ.image (x : Fin 3 → Fin 4))ᶜ.card = 1 := by
                  rw [Finset.card_compl, Finset.card_image_of_injective _ hinj,
                    Finset.card_fin, Fintype.card_fin]
                obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hcard
                have hr_range : Set.range (x : Fin 3 → Fin 4) = {r}ᶜ := by
                  ext z
                  have := Finset.ext_iff.mp hr z
                  simp only [Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and,
                    Finset.mem_singleton] at this
                  simp only [Set.mem_range, Set.mem_compl_iff, Set.mem_singleton_iff]
                  tauto
                obtain ⟨_, hx_eq⟩ := eq_δ_of_range_eq_compl_singleton x hinj hr_range
                rw [eqToHom_refl, Category.id_comp] at hx_eq
                have hrk : r ≠ k := by
                  rintro rfl
                  obtain ⟨t, ht⟩ := hadj r ⟨by omega, by omega⟩
                  have := Set.ext_iff.mp hr_range r
                  exact (this.mp ⟨t, ht⟩) rfl
                change c3.val (x 0) (x 1) (x 2) = 0
                have h0 : x 0 = r.succAbove 0 := congrArg (fun u => u.toOrderHom 0) hx_eq
                have h1 : x 1 = r.succAbove 1 := congrArg (fun u => u.toOrderHom 1) hx_eq
                have h2 : x 2 = r.succAbove 2 := congrArg (fun u => u.toOrderHom 2) hx_eq
                rw [h0, h1, h2]
                have hzero : a r = 0 := by
                  rw [ha_face r hrk]
                  apply hthin_face r hrk
                  intro z hz
                  obtain ⟨t, ht⟩ := hadj z hz
                  refine ⟨t, ?_⟩
                  have := congrArg (fun u => u.toOrderHom t) hx_eq
                  exact this.symm.trans ht
                fin_cases r <;> exact hzero
              · exact (mem_b2NatMarked_thin_two_iff _).mp
                  (b2NatMarked.degenerate_le_thin 2 (by omega)
                    (map_mem_degenerate_of_not_injective (X := b2NatSSet)
                      (SSet.stdSimplex.objEquiv x) hinj c3))
          · simp only [b2NatMarked, hd2, ↓reduceDIte]
            exact Set.mem_univ _
        · apply Subtype.ext
          apply SSet.horn.hom_ext'
          intro r hr
          apply SSet.yonedaEquiv.injective
          let f1 : (SSet.horn.{0} 3 k).toSSet ⟶ b2NatSSet := f.1
          have hL : SSet.yonedaEquiv (SSet.horn.ι k r hr ≫ (SSet.horn.{0} 3 k).ι ≫ g_hom) =
              b2NatSSet.δ r c3 := by
            rw [← Category.assoc, SSet.horn.ι_ι]
            rfl
          have hR : SSet.yonedaEquiv (SSet.horn.ι k r hr ≫ f1) =
              f1.app (op ⦋2⦌) ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ r),
                (SSet.objEquiv_symm_δ_mem_horn_iff r k).mpr hr⟩ := by
            rw [SSet.yonedaEquiv_comp, SSet.horn.yonedaEquiv_ι]
            rfl
          change SSet.yonedaEquiv (SSet.horn.ι k r hr ≫ (SSet.horn.{0} 3 k).ι ≫ g_hom) =
            SSet.yonedaEquiv (SSet.horn.ι k r hr ≫ f1)
          rw [hL, hR]
          apply Cocycle2.ext
          intro i j l
          by_cases hst : i < j ∧ j < l
          · have h1 : i.1 < j.1 := hst.1
            have h2 : j.1 < l.1 := hst.2
            have hl' : l.1 < 3 := l.2
            have hi : i = 0 := Fin.ext (by change i.1 = 0; omega)
            have hj : j = 1 := Fin.ext (by change j.1 = 1; omega)
            have hl : l = 2 := Fin.ext (by change l.1 = 2; omega)
            subst hi; subst hj; subst hl
            have : (b2NatSSet.δ r c3 : Cocycle2 2).val 0 1 2 = a r := by
              fin_cases r <;> rfl
            rw [this, ha_face r hr]
            rfl
          · rw [(b2NatSSet.δ r c3 : Cocycle2 2).zero_of_not_strict i j l hst]
            exact ((f1.app (op ⦋2⦌) _ : Cocycle2 2).zero_of_not_strict i j l hst).symm
      · have hm4 : 4 ≤ m := by omega
        have hmem_triple : ∀ (i j l : Fin (m + 1)) (hij : i ≤ j) (hjl : j ≤ l),
            SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkOfLeComp i j l hij hjl) ∈
              (SSet.horn.{0} m k).obj (op ⦋2⦌) := by
          intro i j l hij hjl
          rw [SSet.mem_horn_iff_notMem_range]
          have hcard : ({k, i, j, l} : Finset (Fin (m + 1))).card <
              (Finset.univ : Finset (Fin (m + 1))).card := by
            have h1 : ({k, i, j, l} : Finset (Fin (m + 1))).card ≤ 4 :=
              (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_three 1)
            rw [Finset.card_fin]; omega
          obtain ⟨r, _, hr⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
          refine ⟨r, hr.1, ?_⟩
          rintro ⟨t, ht⟩
          fin_cases t
          · exact hr.2.1 ht.symm
          · exact hr.2.2.1 ht.symm
          · exact hr.2.2.2 ht.symm
        let vVal (i j l : Fin (m + 1)) : ℕ :=
          if h : i < j ∧ j < l then
            (f.1.app (op ⦋2⦌) ⟨SSet.stdSimplex.objEquiv.symm
              (SimplexCategory.mkOfLeComp i j l (le_of_lt h.1) (le_of_lt h.2)),
              hmem_triple i j l (le_of_lt h.1) (le_of_lt h.2)⟩ : Cocycle2 2).val 0 1 2
          else 0
        have hvVal_eq_of_face : ∀ {d : ℕ} (u : (SSet.horn.{0} m k).toSSet _⦋d⦌)
            (a b e : Fin (d + 1)),
            (f.1.app (op ⦋d⦌) u : Cocycle2 d).val a b e = vVal (u.1 a) (u.1 b) (u.1 e) := by
          intro d u a b e
          by_cases hst : a < b ∧ b < e
          · let φ : ⦋2⦌ ⟶ ⦋d⦌ :=
              SimplexCategory.mkOfLeComp a b e (le_of_lt hst.1) (le_of_lt hst.2)
            have hnat := NatTrans.naturality_apply f.1 φ.op u
            have h1 : (f.1.app (op ⦋d⦌) u : Cocycle2 d).val a b e =
                (f.1.app (op ⦋2⦌) ((admissibleHorn m k).sset.map φ.op u) : Cocycle2 2).val 0 1 2 :=
              congrArg (fun w : Cocycle2 2 => w.val 0 1 2) hnat.symm
            rw [h1]
            dsimp only [vVal]
            split_ifs with h2
            · congr 2
              apply Subtype.ext; apply SSet.stdSimplex.ext; intro t; fin_cases t <;> rfl
            · have hdeg : ((admissibleHorn m k).sset.map φ.op u).1 ∈
                  (Δ[m] : SSet.{0}).degenerate 2 := by
                apply stdSimplex_degenerate_of_not_injective
                intro hinj
                apply h2
                have hsm := (stdSimplex_monotone
                  ((admissibleHorn m k).sset.map φ.op u).1).strictMono_of_injective hinj
                exact ⟨hsm (by decide : (0 : Fin 3) < 1), hsm (by decide : (1 : Fin 3) < 2)⟩
              have hthin := f.2 2 (by omega) ((admissibleHorn m k).sset.map φ.op u) (Or.inl hdeg)
              exact (mem_b2NatMarked_thin_two_iff _).mp hthin
          · rw [(f.1.app (op ⦋d⦌) u : Cocycle2 d).zero_of_not_strict a b e hst]
            dsimp only [vVal]
            split_ifs with h2
            · exfalso
              apply hst
              exact ⟨lt_of_not_ge fun hle => not_lt_of_ge (stdSimplex_monotone u.1 hle) h2.1,
                     lt_of_not_ge fun hle => not_lt_of_ge (stdSimplex_monotone u.1 hle) h2.2⟩
            · rfl
        have hvVal_cocycle : ∀ (i j l p : Fin (m + 1)), i ≤ j → j ≤ l → l ≤ p →
            vVal j l p + vVal i j p = vVal i l p + vVal i j l := by
          intro i j l p hij hjl hlp
          by_cases hst : i < j ∧ j < l ∧ l < p
          · let τ : (Δ[m] : SSet.{0}) _⦋3⦌ := mkQuad i j l p hij hjl hlp
            by_cases hmem : τ ∈ (SSet.horn.{0} m k).obj (op ⦋3⦌)
            · have hc := (f.1.app (op ⦋3⦌) ⟨τ, hmem⟩ : Cocycle2 3).cocycle 0 1 2 3
                (by decide) (by decide) (by decide)
              have hv := hvVal_eq_of_face ⟨τ, hmem⟩
              rw [hv, hv, hv, hv] at hc
              exact hc
            · have hnot_in : k ∉ Set.range τ := by
                intro hk
                apply hmem
                rw [SSet.mem_horn_iff_notMem_range]
                have hcard1 : (Finset.univ.image (τ : Fin 4 → Fin (m + 1))).card ≤ 4 :=
                  Finset.card_image_le.trans (by simp)
                have hcard : (Finset.univ.image (τ : Fin 4 → Fin (m + 1))).card <
                    (Finset.univ : Finset (Fin (m + 1))).card :=
                  hcard1.trans_lt (by rw [Finset.card_fin]; omega)
                obtain ⟨r, _, hr⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
                have hrk : r ≠ k := by
                  rintro rfl
                  obtain ⟨t, ht⟩ := hk
                  exact hr (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, ht⟩)
                exact ⟨r, hrk, fun ⟨t, ht⟩ => hr (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, ht⟩)⟩
              have h4 : ∀ (a b e q : Fin (m + 1)), a ≤ b → b ≤ e → e ≤ q →
                  (∃ r : Fin (m + 1), r ≠ k ∧ r ≠ a ∧ r ≠ b ∧ r ≠ e ∧ r ≠ q) →
                  vVal b e q + vVal a b q = vVal a e q + vVal a b e := by
                intro a b e q h1 h2 h3 ⟨r, hrk, hra, hrb, hre, hrq⟩
                let σ4 : (Δ[m] : SSet.{0}) _⦋3⦌ := mkQuad a b e q h1 h2 h3
                have hmem4 : σ4 ∈ (SSet.horn.{0} m k).obj (op ⦋3⦌) := by
                  rw [SSet.mem_horn_iff_notMem_range]
                  refine ⟨r, hrk, ?_⟩
                  rintro ⟨t, ht⟩
                  fin_cases t
                  · exact hra ht.symm
                  · exact hrb ht.symm
                  · exact hre ht.symm
                  · exact hrq ht.symm
                have hc := (f.1.app (op ⦋3⦌) ⟨σ4, hmem4⟩ : Cocycle2 3).cocycle 0 1 2 3
                  (by decide) (by decide) (by decide)
                have hv := hvVal_eq_of_face ⟨σ4, hmem4⟩
                rw [hv, hv, hv, hv] at hc
                exact hc
              have hki : k ≠ i := fun h => hnot_in ⟨0, h.symm⟩
              have hkj : k ≠ j := fun h => hnot_in ⟨1, h.symm⟩
              have hkl : k ≠ l := fun h => hnot_in ⟨2, h.symm⟩
              have hkp : k ≠ p := fun h => hnot_in ⟨3, h.symm⟩
              rcases lt_or_gt_of_ne hki with hlt_i | hgt_i
              · have e1 := h4 k j l p (le_of_lt (hlt_i.trans hst.1)) hjl hlp
                  ⟨i, hki.symm, hki.symm, ne_of_lt hst.1, ne_of_lt (hst.1.trans hst.2.1),
                    ne_of_lt ((hst.1.trans hst.2.1).trans hst.2.2)⟩
                have e2 := h4 k i l p (le_of_lt hlt_i) (hij.trans hjl) hlp
                  ⟨j, hkj.symm, hkj.symm, ne_of_gt hst.1, ne_of_lt hst.2.1,
                    ne_of_lt (hst.2.1.trans hst.2.2)⟩
                have e3 := h4 k i j p (le_of_lt hlt_i) hij (hjl.trans hlp)
                  ⟨l, hkl.symm, hkl.symm, ne_of_gt (hst.1.trans hst.2.1), ne_of_gt hst.2.1,
                    ne_of_lt hst.2.2⟩
                have e4 := h4 k i j l (le_of_lt hlt_i) hij hjl
                  ⟨p, hkp.symm, hkp.symm, ne_of_gt ((hst.1.trans hst.2.1).trans hst.2.2),
                    ne_of_gt (hst.2.1.trans hst.2.2), ne_of_gt hst.2.2⟩
                omega
              · rcases lt_or_gt_of_ne hkj with hlt_j | hgt_j
                · have e1 := h4 k j l p (le_of_lt hlt_j) hjl hlp
                    ⟨i, hki.symm, hki.symm, ne_of_lt hst.1, ne_of_lt (hst.1.trans hst.2.1),
                      ne_of_lt ((hst.1.trans hst.2.1).trans hst.2.2)⟩
                  have e2 := h4 i k l p (le_of_lt hgt_i) (le_of_lt (hlt_j.trans hst.2.1)) hlp
                    ⟨j, hkj.symm, ne_of_gt hst.1, hkj.symm, ne_of_lt hst.2.1,
                      ne_of_lt (hst.2.1.trans hst.2.2)⟩
                  have e3 := h4 i k j p (le_of_lt hgt_i) (le_of_lt hlt_j) (hjl.trans hlp)
                    ⟨l, hkl.symm, ne_of_gt (hst.1.trans hst.2.1), hkl.symm, ne_of_gt hst.2.1,
                      ne_of_lt hst.2.2⟩
                  have e4 := h4 i k j l (le_of_lt hgt_i) (le_of_lt hlt_j) hjl
                    ⟨p, hkp.symm, ne_of_gt ((hst.1.trans hst.2.1).trans hst.2.2), hkp.symm,
                      ne_of_gt (hst.2.1.trans hst.2.2), ne_of_gt hst.2.2⟩
                  omega
                · rcases lt_or_gt_of_ne hkl with hlt_l | hgt_l
                  · have e1 := h4 j k l p (le_of_lt hgt_j) (le_of_lt hlt_l) hlp
                      ⟨i, hki.symm, ne_of_lt hst.1, hki.symm, ne_of_lt (hst.1.trans hst.2.1),
                        ne_of_lt ((hst.1.trans hst.2.1).trans hst.2.2)⟩
                    have e2 := h4 i k l p (le_of_lt hgt_i) (le_of_lt hlt_l) hlp
                      ⟨j, hkj.symm, ne_of_gt hst.1, hkj.symm, ne_of_lt hst.2.1,
                        ne_of_lt (hst.2.1.trans hst.2.2)⟩
                    have e3 := h4 i j k p hij (le_of_lt hgt_j) (le_of_lt (hlt_l.trans hst.2.2))
                      ⟨l, hkl.symm, ne_of_gt (hst.1.trans hst.2.1), ne_of_gt hst.2.1, hkl.symm,
                        ne_of_lt hst.2.2⟩
                    have e4 := h4 i j k l hij (le_of_lt hgt_j) (le_of_lt hlt_l)
                      ⟨p, hkp.symm, ne_of_gt ((hst.1.trans hst.2.1).trans hst.2.2),
                        ne_of_gt (hst.2.1.trans hst.2.2), hkp.symm, ne_of_gt hst.2.2⟩
                    omega
                  · rcases lt_or_gt_of_ne hkp with hlt_p | hgt_p
                    · have e1 := h4 j l k p hjl (le_of_lt hgt_l) (le_of_lt hlt_p)
                        ⟨i, hki.symm, ne_of_lt hst.1, ne_of_lt (hst.1.trans hst.2.1), hki.symm,
                          ne_of_lt ((hst.1.trans hst.2.1).trans hst.2.2)⟩
                      have e2 := h4 i l k p (hij.trans hjl) (le_of_lt hgt_l) (le_of_lt hlt_p)
                        ⟨j, hkj.symm, ne_of_gt hst.1, ne_of_lt hst.2.1, hkj.symm,
                          ne_of_lt (hst.2.1.trans hst.2.2)⟩
                      have e3 := h4 i j k p hij (le_of_lt hgt_j) (le_of_lt hlt_p)
                        ⟨l, hkl.symm, ne_of_gt (hst.1.trans hst.2.1), ne_of_gt hst.2.1, hkl.symm,
                          ne_of_lt hst.2.2⟩
                      have e4 := h4 i j l k hij hjl (le_of_lt hgt_l)
                        ⟨p, hkp.symm, ne_of_gt ((hst.1.trans hst.2.1).trans hst.2.2),
                          ne_of_gt (hst.2.1.trans hst.2.2), ne_of_gt hst.2.2, hkp.symm⟩
                      omega
                    · have e1 := h4 j l p k hjl hlp (le_of_lt hgt_p)
                        ⟨i, hki.symm, ne_of_lt hst.1, ne_of_lt (hst.1.trans hst.2.1),
                          ne_of_lt ((hst.1.trans hst.2.1).trans hst.2.2), hki.symm⟩
                      have e2 := h4 i l p k (hij.trans hjl) hlp (le_of_lt hgt_p)
                        ⟨j, hkj.symm, ne_of_gt hst.1, ne_of_lt hst.2.1,
                          ne_of_lt (hst.2.1.trans hst.2.2), hkj.symm⟩
                      have e3 := h4 i j p k hij (hjl.trans hlp) (le_of_lt hgt_p)
                        ⟨l, hkl.symm, ne_of_gt (hst.1.trans hst.2.1), ne_of_gt hst.2.1,
                          ne_of_lt hst.2.2, hkl.symm⟩
                      have e4 := h4 i j l k hij hjl (le_of_lt hgt_l)
                        ⟨p, hkp.symm, ne_of_gt ((hst.1.trans hst.2.1).trans hst.2.2),
                          ne_of_gt (hst.2.1.trans hst.2.2), ne_of_gt hst.2.2, hkp.symm⟩
                      omega
          · rcases eq_or_lt_of_le hij with rfl | h1
            · simp [vVal]
            · rcases eq_or_lt_of_le hjl with rfl | h2
              · simp [vVal]
              · rcases eq_or_lt_of_le hlp with rfl | h3
                · simp [vVal]
                · exact absurd ⟨h1, h2, h3⟩ hst
        let cm : Cocycle2 m :=
          { val := vVal
            zero_of_not_strict := fun i j l h => by simp [vVal, h]
            cocycle := hvVal_cocycle }
        let g_hom : (Δ[m] : SSet.{0}) ⟶ b2NatSSet := SSet.yonedaEquiv.symm cm
        refine ⟨⟨g_hom, fun d hd x hx => ?_⟩, ?_⟩
        · dsimp only [admissibleSimplex] at x hx
          by_cases hd2 : d = 2
          · subst hd2
            apply (mem_b2NatMarked_thin_two_iff _).mpr
            have hx_mem : x ∈ (SSet.horn.{0} m k).obj (op ⦋2⦌) := by
              have hle1 : x 0 ≤ x 1 := stdSimplex_monotone x (by decide : (0 : Fin 3) ≤ 1)
              have hle2 : x 1 ≤ x 2 := stdSimplex_monotone x (by decide : (1 : Fin 3) ≤ 2)
              have hxeq : x = SSet.stdSimplex.objEquiv.symm
                  (SimplexCategory.mkOfLeComp (x 0) (x 1) (x 2) hle1 hle2) := by
                apply SSet.stdSimplex.ext; intro t; fin_cases t <;> rfl
              rw [hxeq]; exact hmem_triple (x 0) (x 1) (x 2) hle1 hle2
            have hthin := f.2 2 (by omega) ⟨x, hx_mem⟩ hx
            change vVal (x 0) (x 1) (x 2) = 0
            exact (hvVal_eq_of_face ⟨x, hx_mem⟩ 0 1 2).symm.trans
              ((mem_b2NatMarked_thin_two_iff _).mp hthin)
          · simp only [b2NatMarked, hd2, ↓reduceDIte]
            exact Set.mem_univ _
        · apply Subtype.ext
          ext ⟨⟨d⟩⟩ u
          apply Cocycle2.ext
          intro a b e
          exact (hvVal_eq_of_face u a b e).symm
  thinness_ext m hm k f := by
    refine ⟨⟨f.1, fun d hd x hx => ?_⟩, Subtype.ext (Category.id_comp f.1)⟩
    dsimp only [thinExtTgt] at x hx
    by_cases hd2 : d = 2
    · subst hd2
      apply (mem_b2NatMarked_thin_two_iff _).mpr
      rcases hx with hdeg | hadj | ⟨i, hr⟩
      · exact (mem_b2NatMarked_thin_two_iff _).mp
          (b2NatMarked.degenerate_le_thin 2 (by omega) (map_degenerate_mem_degenerate f.1 hdeg))
      · exact (mem_b2NatMarked_thin_two_iff _).mp (f.2 2 hd x (Or.inr (Or.inl hadj)))
      · rcases eq_or_ne i k with rfl | hik
        · by_cases hinj : Function.Injective (x : Fin 3 → Fin (m + 1))
          · have hm3 : m = 3 := by
              have h1 : (Finset.univ.image (x : Fin 3 → Fin (m + 1))).card = 3 := by
                rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
              have h2 : Finset.univ.image (x : Fin 3 → Fin (m + 1)) = {i}ᶜ := by
                ext j
                simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_compl,
                  Finset.mem_singleton]
                simpa [Set.mem_range] using Set.ext_iff.mp hr j
              rw [h2, Finset.card_compl, Finset.card_singleton, Fintype.card_fin] at h1
              omega
            subst hm3
            let c : Cocycle2 3 := SSet.yonedaEquiv f.1
            have hf_eq : f.1 = SSet.yonedaEquiv.symm c :=
              (Equiv.symm_apply_apply SSet.yonedaEquiv f.1).symm
            have hface0 : ∀ j : Fin 4, j ≠ i →
                (b2NatSSet.δ j c : Cocycle2 2).val 0 1 2 = 0 := by
              intro j hji
              have hthin := f.2 2 (by omega) (SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ j))
                (Or.inr (Or.inr ⟨j, hji, range_objEquiv_symm_δ j⟩))
              have hthin' := (mem_b2NatMarked_thin_two_iff _).mp hthin
              rw [hf_eq] at hthin'
              exact hthin'
            have hcoc := c.cocycle 0 1 2 3 (by decide) (by decide) (by decide)
            obtain ⟨_, hx_eq⟩ := eq_δ_of_range_eq_compl_singleton x hinj hr
            rw [eqToHom_refl, Category.id_comp] at hx_eq
            rw [hf_eq]
            change c.val (x 0) (x 1) (x 2) = 0
            have h0 : x 0 = i.succAbove 0 := congrArg (fun u => u.toOrderHom 0) hx_eq
            have h1 : x 1 = i.succAbove 1 := congrArg (fun u => u.toOrderHom 1) hx_eq
            have h2 : x 2 = i.succAbove 2 := congrArg (fun u => u.toOrderHom 2) hx_eq
            rw [h0, h1, h2]
            fin_cases i
            · have e1 := hface0 1 (by decide)
              have e2 := hface0 2 (by decide)
              have e3 := hface0 3 (by decide)
              change c.val 0 2 3 = 0 at e1
              change c.val 0 1 3 = 0 at e2
              change c.val 0 1 2 = 0 at e3
              change c.val 1 2 3 = 0; omega
            · have e0 := hface0 0 (by decide)
              have e2 := hface0 2 (by decide)
              have e3 := hface0 3 (by decide)
              change c.val 1 2 3 = 0 at e0
              change c.val 0 1 3 = 0 at e2
              change c.val 0 1 2 = 0 at e3
              change c.val 0 2 3 = 0; omega
            · have e0 := hface0 0 (by decide)
              have e1 := hface0 1 (by decide)
              have e3 := hface0 3 (by decide)
              change c.val 1 2 3 = 0 at e0
              change c.val 0 2 3 = 0 at e1
              change c.val 0 1 2 = 0 at e3
              change c.val 0 1 3 = 0; omega
            · have e0 := hface0 0 (by decide)
              have e1 := hface0 1 (by decide)
              have e2 := hface0 2 (by decide)
              change c.val 1 2 3 = 0 at e0
              change c.val 0 2 3 = 0 at e1
              change c.val 0 1 3 = 0 at e2
              change c.val 0 1 2 = 0; omega
          · exact (mem_b2NatMarked_thin_two_iff _).mp
              (b2NatMarked.degenerate_le_thin 2 (by omega)
                (map_degenerate_mem_degenerate f.1
                  (stdSimplex_degenerate_of_not_injective x hinj)))
        · exact (mem_b2NatMarked_thin_two_iff _).mp (f.2 2 hd x (Or.inr (Or.inr ⟨i, hik, hr⟩)))
    · simp only [b2NatMarked, hd2, ↓reduceDIte]
      exact Set.mem_univ _
  saturated p q f := by
    refine ⟨⟨f.1, fun d hd x hx => ?_⟩, Subtype.ext (Category.id_comp f.1)⟩
    dsimp only [satTgt] at x hx
    by_cases hd2 : d = 2
    · subst hd2
      apply (mem_b2NatMarked_thin_two_iff _).mpr
      rcases hx with hdeg | hcard
      · exact (mem_b2NatMarked_thin_two_iff _).mp
          (b2NatMarked.degenerate_le_thin 2 (by omega) (map_degenerate_mem_degenerate f.1 hdeg))
      · have hcard' : 2 ≤ (@eqHit p q 2 x).card := hcard
        let c : Cocycle2 (p + q + 3) := SSet.yonedaEquiv f.1
        have hf_eq : f.1 = SSet.yonedaEquiv.symm c :=
          (Equiv.symm_apply_apply SSet.yonedaEquiv f.1).symm
        rw [hf_eq]
        change c.val (x 0) (x 1) (x 2) = 0
        by_cases hst : x 0 < x 1 ∧ x 1 < x 2
        · let v0 : Fin (p + q + 4) := ⟨p, by omega⟩
          let v1 : Fin (p + q + 4) := ⟨p + 1, by omega⟩
          let v2 : Fin (p + q + 4) := ⟨p + 2, by omega⟩
          let v3 : Fin (p + q + 4) := ⟨p + 3, by omega⟩
          have hsrc_zero : ∀ (a b e : Fin (p + q + 4)) (hab : a ≤ b) (hbe : b ≤ e),
              (SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkOfLeComp a b e hab hbe) :
                (Δ[p + q + 3] : SSet.{0}) _⦋2⦌) ∈ (satSrc p q).thin 2 (by omega) →
              c.val a b e = 0 := by
            intro a b e hab hbe hmem
            have hthin := f.2 2 (by omega) _ hmem
            simp only [b2NatMarked, ↓reduceDIte, hf_eq] at hthin
            exact hthin
          have h012 : c.val v0 v1 v2 = 0 := hsrc_zero v0 v1 v2 (by show p ≤ p + 1; omega)
            (by show p + 1 ≤ p + 2; omega) (Or.inr (Or.inl (by
              have hsub : ({v0, v1, v2} : Finset (Fin (p + q + 4))) ⊆ @eqHit p q 2
                  (SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkOfLeComp v0 v1 v2
                    (by show p ≤ p + 1; omega) (by show p + 1 ≤ p + 2; omega))) := by
                intro z hz
                simp only [eqHit, eqBlock, Finset.mem_inter, Finset.mem_image, Finset.mem_univ,
                  true_and, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
                rcases hz with rfl | rfl | rfl
                · exact ⟨⟨0, rfl⟩, by dsimp [v0]; omega⟩
                · exact ⟨⟨1, rfl⟩, by dsimp [v1]; omega⟩
                · exact ⟨⟨2, rfl⟩, by dsimp [v2]; omega⟩
              have hc3 : ({v0, v1, v2} : Finset (Fin (p + q + 4))).card = 3 := by
                rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                  Finset.card_singleton]
                · simp [Fin.ext_iff, v1, v2]
                · simp [Fin.ext_iff, v0, v1, v2]
              exact (le_of_eq hc3.symm).trans (Finset.card_le_card hsub))))
          have h123 : c.val v1 v2 v3 = 0 := hsrc_zero v1 v2 v3 (by show p + 1 ≤ p + 2; omega)
            (by show p + 2 ≤ p + 3; omega) (Or.inr (Or.inl (by
              have hsub : ({v1, v2, v3} : Finset (Fin (p + q + 4))) ⊆ @eqHit p q 2
                  (SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkOfLeComp v1 v2 v3
                    (by show p + 1 ≤ p + 2; omega) (by show p + 2 ≤ p + 3; omega))) := by
                intro z hz
                simp only [eqHit, eqBlock, Finset.mem_inter, Finset.mem_image, Finset.mem_univ,
                  true_and, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
                rcases hz with rfl | rfl | rfl
                · exact ⟨⟨0, rfl⟩, by dsimp [v1]; omega⟩
                · exact ⟨⟨1, rfl⟩, by dsimp [v2]; omega⟩
                · exact ⟨⟨2, rfl⟩, by dsimp [v3]; omega⟩
              have hc3 : ({v1, v2, v3} : Finset (Fin (p + q + 4))).card = 3 := by
                rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                  Finset.card_singleton]
                · simp [Fin.ext_iff, v2, v3]
                · simp [Fin.ext_iff, v1, v2, v3]
              exact (le_of_eq hc3.symm).trans (Finset.card_le_card hsub))))
          have h013 : c.val v0 v1 v3 = 0 := hsrc_zero v0 v1 v3 (by show p ≤ p + 1; omega)
            (by show p + 1 ≤ p + 3; omega) (Or.inr (Or.inl (by
              have hsub : ({v0, v1, v3} : Finset (Fin (p + q + 4))) ⊆ @eqHit p q 2
                  (SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkOfLeComp v0 v1 v3
                    (by show p ≤ p + 1; omega) (by show p + 1 ≤ p + 3; omega))) := by
                intro z hz
                simp only [eqHit, eqBlock, Finset.mem_inter, Finset.mem_image, Finset.mem_univ,
                  true_and, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
                rcases hz with rfl | rfl | rfl
                · exact ⟨⟨0, rfl⟩, by dsimp [v0]; omega⟩
                · exact ⟨⟨1, rfl⟩, by dsimp [v1]; omega⟩
                · exact ⟨⟨2, rfl⟩, by dsimp [v3]; omega⟩
              have hc3 : ({v0, v1, v3} : Finset (Fin (p + q + 4))).card = 3 := by
                rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                  Finset.card_singleton]
                · simp [Fin.ext_iff, v1, v3]
                · simp [Fin.ext_iff, v0, v1, v3]
              exact (le_of_eq hc3.symm).trans (Finset.card_le_card hsub))))
          by_cases h3 : 3 ≤ (@eqHit p q 2 x).card
          · have hthin := f.2 2 (by omega) x (Or.inr (Or.inl h3))
            simp only [b2NatMarked, ↓reduceDIte, hf_eq] at hthin
            exact hthin
          · have h0_lt : (x 0).1 < (x 1).1 := hst.1
            have h1_lt : (x 1).1 < (x 2).1 := hst.2
            by_cases hx0 : (x 0).1 < p
            · have hx1_in : p ≤ (x 1).1 ∧ (x 1).1 ≤ p + 3 := by
                by_contra hn1
                have hle : (@eqHit p q 2 x).card ≤ 1 := by
                  have hsub : @eqHit p q 2 x ⊆ {x 2} := by
                    intro z hz
                    simp only [eqHit, eqBlock, Finset.mem_inter, Finset.mem_image,
                      Finset.mem_univ, true_and, Finset.mem_filter] at hz
                    obtain ⟨⟨t, rfl⟩, hzt⟩ := hz
                    rcases (by fin_cases t <;> simp : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl
                    · omega
                    · exact absurd hzt hn1
                    · simp
                  exact (Finset.card_le_card hsub).trans (by simp)
                omega
              have hx2_in : p ≤ (x 2).1 ∧ (x 2).1 ≤ p + 3 := by
                by_contra hn2
                have hle : (@eqHit p q 2 x).card ≤ 1 := by
                  have hsub : @eqHit p q 2 x ⊆ {x 1} := by
                    intro z hz
                    simp only [eqHit, eqBlock, Finset.mem_inter, Finset.mem_image,
                      Finset.mem_univ, true_and, Finset.mem_filter] at hz
                    obtain ⟨⟨t, rfl⟩, hzt⟩ := hz
                    rcases (by fin_cases t <;> simp : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl
                    · omega
                    · simp
                    · exact absurd hzt hn2
                  exact (Finset.card_le_card hsub).trans (by simp)
                omega
              let a := x 0
              have ha02 : c.val a v0 v2 = 0 := hsrc_zero a v0 v2 (by show (x 0).1 ≤ p; omega)
                (by show p ≤ p + 2; omega) (Or.inr (Or.inr (Or.inl (by
                  ext z
                  simp only [eqHit, eqBlock, Finset.mem_inter, Finset.mem_image, Finset.mem_univ,
                    true_and, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · rintro ⟨⟨t, rfl⟩, hzt⟩
                    fin_cases t
                    · change p ≤ (x 0).1 ∧ _ at hzt; omega
                    · left; rfl
                    · right; rfl
                  · rintro (rfl | rfl)
                    · exact ⟨⟨1, rfl⟩, by dsimp [v0]; omega⟩
                    · exact ⟨⟨2, rfl⟩, by dsimp [v2]; omega⟩))))
              have ha13 : c.val a v1 v3 = 0 := hsrc_zero a v1 v3 (by show (x 0).1 ≤ p + 1; omega)
                (by show p + 1 ≤ p + 3; omega) (Or.inr (Or.inr (Or.inr (by
                  ext z
                  simp only [eqHit, eqBlock, Finset.mem_inter, Finset.mem_image, Finset.mem_univ,
                    true_and, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · rintro ⟨⟨t, rfl⟩, hzt⟩
                    fin_cases t
                    · change p ≤ (x 0).1 ∧ _ at hzt; omega
                    · left; rfl
                    · right; rfl
                  · rintro (rfl | rfl)
                    · exact ⟨⟨1, rfl⟩, by dsimp [v1]; omega⟩
                    · exact ⟨⟨2, rfl⟩, by dsimp [v3]; omega⟩))))
              have e1 := c.cocycle a v0 v1 v2 (by show (x 0).1 ≤ p; omega)
                (by show p ≤ p + 1; omega) (by show p + 1 ≤ p + 2; omega)
              have e2 := c.cocycle a v1 v2 v3 (by show (x 0).1 ≤ p + 1; omega)
                (by show p + 1 ≤ p + 2; omega) (by show p + 2 ≤ p + 3; omega)
              have e3 := c.cocycle a v0 v1 v3 (by show (x 0).1 ≤ p; omega)
                (by show p ≤ p + 1; omega) (by show p + 1 ≤ p + 3; omega)
              have hvals : (x 1 = v0 ∧ x 2 = v1) ∨ (x 1 = v0 ∧ x 2 = v2) ∨
                  (x 1 = v0 ∧ x 2 = v3) ∨ (x 1 = v1 ∧ x 2 = v2) ∨
                  (x 1 = v1 ∧ x 2 = v3) ∨ (x 1 = v2 ∧ x 2 = v3) := by
                have : (x 1).1 = p ∨ (x 1).1 = p + 1 ∨ (x 1).1 = p + 2 := by omega
                rcases this with h1 | h1 | h1
                · have : (x 2).1 = p + 1 ∨ (x 2).1 = p + 2 ∨ (x 2).1 = p + 3 := by omega
                  rcases this with h2 | h2 | h2
                  · left; exact ⟨Fin.ext h1, Fin.ext h2⟩
                  · right; left; exact ⟨Fin.ext h1, Fin.ext h2⟩
                  · right; right; left; exact ⟨Fin.ext h1, Fin.ext h2⟩
                · have : (x 2).1 = p + 2 ∨ (x 2).1 = p + 3 := by omega
                  rcases this with h2 | h2
                  · right; right; right; left; exact ⟨Fin.ext h1, Fin.ext h2⟩
                  · right; right; right; right; left; exact ⟨Fin.ext h1, Fin.ext h2⟩
                · have h2 : (x 2).1 = p + 3 := by omega
                  right; right; right; right; right; exact ⟨Fin.ext h1, Fin.ext h2⟩
              change c.val a (x 1) (x 2) = 0
              rcases hvals with ⟨r1, r2⟩ | ⟨r1, r2⟩ | ⟨r1, r2⟩ | ⟨r1, r2⟩ | ⟨r1, r2⟩ | ⟨r1, r2⟩ <;>
                rw [r1, r2] <;> omega
            · have hx2_gt : p + 3 < (x 2).1 := by
                by_contra hle
                have h3' : 3 ≤ (@eqHit p q 2 x).card := by
                  have hsub : ({x 0, x 1, x 2} : Finset (Fin (p + q + 4))) ⊆ @eqHit p q 2 x := by
                    intro z hz
                    simp only [eqHit, eqBlock, Finset.mem_inter, Finset.mem_image, Finset.mem_univ,
                      true_and, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
                    rcases hz with rfl | rfl | rfl
                    · exact ⟨⟨0, rfl⟩, by omega⟩
                    · exact ⟨⟨1, rfl⟩, by omega⟩
                    · exact ⟨⟨2, rfl⟩, by omega⟩
                  have hc3 : ({x 0, x 1, x 2} : Finset (Fin (p + q + 4))).card = 3 := by
                    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                      Finset.card_singleton]
                    · simp [ne_of_lt hst.2]
                    · simp [ne_of_lt hst.1, ne_of_lt (hst.1.trans hst.2)]
                  exact (le_of_eq hc3.symm).trans (Finset.card_le_card hsub)
                exact h3 h3'
              have hx0_in : p ≤ (x 0).1 ∧ (x 0).1 ≤ p + 3 := by
                by_contra hn0
                have hle : (@eqHit p q 2 x).card ≤ 1 := by
                  have hsub : @eqHit p q 2 x ⊆ {x 1} := by
                    intro z hz
                    simp only [eqHit, eqBlock, Finset.mem_inter, Finset.mem_image,
                      Finset.mem_univ, true_and, Finset.mem_filter] at hz
                    obtain ⟨⟨t, rfl⟩, hzt⟩ := hz
                    rcases (by fin_cases t <;> simp : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl
                    · exact absurd hzt hn0
                    · simp
                    · omega
                  exact (Finset.card_le_card hsub).trans (by simp)
                omega
              have hx1_in : p ≤ (x 1).1 ∧ (x 1).1 ≤ p + 3 := by
                by_contra hn1
                have hle : (@eqHit p q 2 x).card ≤ 1 := by
                  have hsub : @eqHit p q 2 x ⊆ {x 0} := by
                    intro z hz
                    simp only [eqHit, eqBlock, Finset.mem_inter, Finset.mem_image,
                      Finset.mem_univ, true_and, Finset.mem_filter] at hz
                    obtain ⟨⟨t, rfl⟩, hzt⟩ := hz
                    rcases (by fin_cases t <;> simp : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl
                    · simp
                    · exact absurd hzt hn1
                    · omega
                  exact (Finset.card_le_card hsub).trans (by simp)
                omega
              let a := x 2
              have h02a : c.val v0 v2 a = 0 := hsrc_zero v0 v2 a (by show p ≤ p + 2; omega)
                (by show p + 2 ≤ (x 2).1; omega) (Or.inr (Or.inr (Or.inl (by
                  ext z
                  simp only [eqHit, eqBlock, Finset.mem_inter, Finset.mem_image, Finset.mem_univ,
                    true_and, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · rintro ⟨⟨t, rfl⟩, hzt⟩
                    fin_cases t
                    · left; rfl
                    · right; rfl
                    · change _ ∧ (x 2).1 ≤ p + 3 at hzt; omega
                  · rintro (rfl | rfl)
                    · exact ⟨⟨0, rfl⟩, by dsimp [v0]; omega⟩
                    · exact ⟨⟨1, rfl⟩, by dsimp [v2]; omega⟩))))
              have h13a : c.val v1 v3 a = 0 := hsrc_zero v1 v3 a (by show p + 1 ≤ p + 3; omega)
                (by show p + 3 ≤ (x 2).1; omega) (Or.inr (Or.inr (Or.inr (by
                  ext z
                  simp only [eqHit, eqBlock, Finset.mem_inter, Finset.mem_image, Finset.mem_univ,
                    true_and, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · rintro ⟨⟨t, rfl⟩, hzt⟩
                    fin_cases t
                    · left; rfl
                    · right; rfl
                    · change _ ∧ (x 2).1 ≤ p + 3 at hzt; omega
                  · rintro (rfl | rfl)
                    · exact ⟨⟨0, rfl⟩, by dsimp [v1]; omega⟩
                    · exact ⟨⟨1, rfl⟩, by dsimp [v3]; omega⟩))))
              have e1 := c.cocycle v0 v1 v2 a (by show p ≤ p + 1; omega)
                (by show p + 1 ≤ p + 2; omega) (by show p + 2 ≤ (x 2).1; omega)
              have e2 := c.cocycle v1 v2 v3 a (by show p + 1 ≤ p + 2; omega)
                (by show p + 2 ≤ p + 3; omega) (by show p + 3 ≤ (x 2).1; omega)
              have e3 := c.cocycle v0 v1 v3 a (by show p ≤ p + 1; omega)
                (by show p + 1 ≤ p + 3; omega) (by show p + 3 ≤ (x 2).1; omega)
              have hvals : (x 0 = v0 ∧ x 1 = v1) ∨ (x 0 = v0 ∧ x 1 = v2) ∨
                  (x 0 = v0 ∧ x 1 = v3) ∨ (x 0 = v1 ∧ x 1 = v2) ∨
                  (x 0 = v1 ∧ x 1 = v3) ∨ (x 0 = v2 ∧ x 1 = v3) := by
                have : (x 0).1 = p ∨ (x 0).1 = p + 1 ∨ (x 0).1 = p + 2 := by omega
                rcases this with h0 | h0 | h0
                · have : (x 1).1 = p + 1 ∨ (x 1).1 = p + 2 ∨ (x 1).1 = p + 3 := by omega
                  rcases this with h1 | h1 | h1
                  · left; exact ⟨Fin.ext h0, Fin.ext h1⟩
                  · right; left; exact ⟨Fin.ext h0, Fin.ext h1⟩
                  · right; right; left; exact ⟨Fin.ext h0, Fin.ext h1⟩
                · have : (x 1).1 = p + 2 ∨ (x 1).1 = p + 3 := by omega
                  rcases this with h1 | h1
                  · right; right; right; left; exact ⟨Fin.ext h0, Fin.ext h1⟩
                  · right; right; right; right; left; exact ⟨Fin.ext h0, Fin.ext h1⟩
                · have h1 : (x 1).1 = p + 3 := by omega
                  right; right; right; right; right; exact ⟨Fin.ext h0, Fin.ext h1⟩
              change c.val (x 0) (x 1) a = 0
              rcases hvals with ⟨r0, r1⟩ | ⟨r0, r1⟩ | ⟨r0, r1⟩ | ⟨r0, r1⟩ | ⟨r0, r1⟩ | ⟨r0, r1⟩ <;>
                rw [r0, r1] <;> omega
        · exact c.zero_of_not_strict (x 0) (x 1) (x 2) hst
    · simp only [b2NatMarked, hd2, ↓reduceDIte]
      exact Set.mem_univ _

lemma not_full_of_two_le (n : ℕ) (hn : 2 ≤ n) : ¬ (forgetfulFunctor n).Full := by
  intro hfull
  let X : SatComplicialSet n := ⟨delta2Marked, delta2Marked_isSatComplicial n hn⟩
  let Y : SatComplicialSet n := ⟨b2NatMarked, b2NatMarked_isSatComplicial n hn⟩
  let f : (forgetfulFunctor n).obj X ⟶ (forgetfulFunctor n).obj Y :=
    SSet.yonedaEquiv.symm cocycle2One
  obtain ⟨g, hg⟩ := hfull.map_surjective f
  have hthin : (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋2⦌) : (Δ[2] : SSet.{0}) _⦋2⦌) ∈
      X.1.thin 2 (by omega) := by
    simp only [X, delta2Marked, OfNat.ofNat_ne_one, ↓reduceIte]
    exact Set.mem_univ _
  have hmap := g.2 2 (by omega) _ hthin
  have hg_eq : g.1 = f := hg
  rw [hg_eq] at hmap
  simp only [Y, b2NatMarked, ↓reduceDIte, f] at hmap
  change cocycle2One.val 0 1 2 = 0 at hmap
  simp [cocycle2One] at hmap

theorem main_proof :
    (∀ n : ℕ, IsEmbedding (forgetfulFunctor n)) ∧
    (∀ n : ℕ, IsFullEmbedding (forgetfulFunctor n) ↔ n ≤ 1) := by
  refine ⟨fun n => ⟨forgetful_faithful n, forgetful_obj_injective n⟩, fun n => ?_⟩
  constructor
  · intro hfull
    by_contra hgt
    exact not_full_of_two_le n (by omega) hfull.1
  · intro hn
    refine ⟨?_, forgetful_faithful n, forgetful_obj_injective n⟩
    rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
    · exact full_of_zero
    · exact full_of_one

end MO454708Proof

theorem OMA.solution : type_of% @OMA.S_mo_454708.main :=
  MO454708Proof.main_proof
