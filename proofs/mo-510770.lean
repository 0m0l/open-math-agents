import OMAStatements.S_mo_510770

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MO510770Proof

open OMA.S_mo_510770

/-! ### Part 1: Standard `ℤ²` bond percolation model, symmetries, finite energy, ergodicity, FKG -/

abbrev Grid := ℤ × ℤ
/-- A bond of `ℤ²`: `((a, b), false)` is horizontal `(a,b)-(a+1,b)`;
    `((a, b), true)` is vertical `(a,b)-(a,b+1)`. -/
abbrev Bond := Grid × Bool
abbrev Config := Bond → Bool

lemma coin_singleton (b : Bool) : coin {b} = (1 / 2 : ℝ≥0∞) := by
  rw [coin, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton b)]
  simp [PMF.uniformOfFintype_apply]

instance : IsProbabilityMeasure coin := by
  rw [coin]
  infer_instance

noncomputable def nu : Measure Config := Measure.infinitePi (fun _ : Bond => coin)

instance : IsProbabilityMeasure nu := by
  dsimp [nu]
  infer_instance

noncomputable def muOrig : Measure (Grid → Bool) := Measure.infinitePi (fun _ : Grid => coin)

instance : IsProbabilityMeasure muOrig := by
  dsimp [muOrig]
  infer_instance

lemma coin_map_not : coin.map Bool.not = coin := by
  ext s hs
  rw [Measure.map_apply (measurable_of_finite Bool.not) hs]
  have h0 : ∀ b : Bool, coin {b} = (1 / 2 : ℝ≥0∞) := coin_singleton
  have hs_cases : s = ∅ ∨ s = {false} ∨ s = {true} ∨ s = Set.univ := by
    by_cases hf : false ∈ s <;> by_cases ht : true ∈ s
    · right; right; right; ext x; cases x <;> simp [hf, ht]
    · right; left; ext x; cases x <;> simp [hf, ht]
    · right; right; left; ext x; cases x <;> simp [hf, ht]
    · left; ext x; cases x <;> simp [hf, ht]
  rcases hs_cases with rfl | rfl | rfl | rfl
  · simp
  · have : Bool.not ⁻¹' {false} = {true} := by ext x; cases x <;> simp
    rw [this, h0, h0]
  · have : Bool.not ⁻¹' {true} = {false} := by ext x; cases x <;> simp
    rw [this, h0, h0]
  · rw [Set.preimage_univ]

/-- Bijection between bonds of the rotated `ℤ²` lattice and unit-square coin sites `ℤ × ℤ`. -/
def siteOfBond (e : Bond) : Grid :=
  if e.2 = false then (e.1.1 + e.1.2, e.1.1 - e.1.2)
  else (e.1.1 + e.1.2, e.1.1 - e.1.2 - 1)

def bondOfSite (p : Grid) : Bond :=
  if (p.1 + p.2) % 2 = 0 then (((p.1 + p.2) / 2, (p.1 - p.2) / 2), false)
  else (((p.1 + p.2 + 1) / 2, (p.1 - p.2 - 1) / 2), true)

def siteEquiv : Bond ≃ Grid where
  toFun := siteOfBond
  invFun := bondOfSite
  left_inv e := by
    rcases e with ⟨⟨a, b⟩, d⟩
    cases d <;> simp only [siteOfBond, bondOfSite, ↓reduceIte, Bool.true_eq_false]
    · have h1 : (a + b + (a - b)) % 2 = 0 := by omega
      simp only [h1, ↓reduceIte, Prod.mk.injEq, and_true]
      omega
    · have h1 : (a + b + (a - b - 1)) % 2 ≠ 0 := by omega
      simp only [h1, ↓reduceIte, Prod.mk.injEq, and_true]
      omega
  right_inv p := by
    rcases p with ⟨i, j⟩
    by_cases h : (i + j) % 2 = 0
    · simp only [bondOfSite, h, ↓reduceIte, siteOfBond, Prod.mk.injEq]
      omega
    · simp only [bondOfSite, h, ↓reduceIte, siteOfBond, Bool.true_eq_false, Prod.mk.injEq]
      omega

/-- Map from coin outcomes `ω : ℤ × ℤ → Bool` to standard bond percolation `Config`. -/
def toBond (ω : Grid → Bool) : Config :=
  fun e => if e.2 = false then ω (siteEquiv e) else !(ω (siteEquiv e))

lemma measurable_toBond : Measurable toBond := by
  refine measurable_pi_lambda _ fun e => ?_
  by_cases h : e.2 = false
  · simp only [toBond, h, ↓reduceIte]
    exact measurable_pi_apply (siteEquiv e)
  · simp only [toBond, h]
    exact (measurable_of_finite Bool.not).comp (measurable_pi_apply (siteEquiv e))

lemma measurePreserving_toBond : MeasurePreserving toBond muOrig nu := by
  refine ⟨measurable_toBond, ?_⟩
  let e1 : (Grid → Bool) → (Bond → Bool) := fun ω e => ω (siteEquiv e)
  let e2 : (Bond → Bool) → (Bond → Bool) := fun η e => if e.2 = false then η e else !(η e)
  have hcomp : toBond = e2 ∘ e1 := rfl
  have he1_meas : Measurable e1 := measurable_pi_lambda _ fun e => measurable_pi_apply (siteEquiv e)
  have he2_meas : Measurable e2 := measurable_pi_lambda _ fun e => by
    by_cases h : e.2 = false
    · simp only [e2, h, ↓reduceIte]; exact measurable_pi_apply e
    · simp only [e2, h]
      exact (measurable_of_finite Bool.not).comp (measurable_pi_apply e)
  rw [hcomp, ← Measure.map_map he2_meas he1_meas]
  have hmap1 : muOrig.map e1 = nu := by
    have h := Measure.infinitePi_map_piCongrLeft (X := fun _ : Bond => Bool)
      (fun _ : Bond => coin) siteEquiv.symm
    have hfn : (⇑(MeasurableEquiv.piCongrLeft (fun _ : Bond => Bool) siteEquiv.symm)) = e1 := by
      funext ω e
      simpa [e1, MeasurableEquiv.piCongrLeft] using
        Equiv.piCongrLeft_apply (fun _ : Bond => Bool) siteEquiv.symm ω e
    rw [hfn] at h
    exact h
  rw [hmap1]
  have hmap2 : nu.map e2 = nu := by
    have h := Measure.infinitePi_map_pi (μ := fun _ : Bond => coin)
      (f := fun (e : Bond) (b : Bool) => if e.2 = false then b else !b)
      (fun e => measurable_of_finite (fun b : Bool => if e.2 = false then b else !b))
    rw [nu, h]
    congr 1; funext e
    by_cases he : e.2 = false
    · simp [he]
    · simp [he, coin_map_not]
  exact hmap2

/-- Reindexing `nu` by any bijection `Bond ≃ Bond` preserves `nu`. -/
lemma measurePreserving_reindex (σ : Bond ≃ Bond) :
    MeasurePreserving (fun η : Config => fun e => η (σ e)) nu nu := by
  refine ⟨measurable_pi_lambda _ fun e => measurable_pi_apply (σ e), ?_⟩
  have h := Measure.infinitePi_map_piCongrLeft (X := fun _ : Bond => Bool)
    (fun _ : Bond => coin) σ.symm
  have hfn : (⇑(MeasurableEquiv.piCongrLeft (fun _ : Bond => Bool) σ.symm)) =
      (fun (η : Config) (e : Bond) => η (σ e)) := by
    funext η e
    simpa [MeasurableEquiv.piCongrLeft] using
      Equiv.piCongrLeft_apply (fun _ : Bond => Bool) σ.symm η e
  rw [hfn] at h
  exact h

/-- Flipping all bits preserves `nu`. -/
lemma measurePreserving_flip :
    MeasurePreserving (fun η : Config => fun e => !(η e)) nu nu := by
  refine ⟨measurable_pi_lambda _ fun e =>
    (measurable_of_finite Bool.not).comp (measurable_pi_apply e), ?_⟩
  have h := Measure.infinitePi_map_pi (μ := fun _ : Bond => coin)
    (f := fun (_ : Bond) (b : Bool) => !b) (fun _ => measurable_of_finite Bool.not)
  rw [nu, h]
  congr 1; funext e; exact coin_map_not

/-- Translation of bonds by `(dx, dy) : Grid`. -/
def shiftBond (d : Grid) : Bond ≃ Bond where
  toFun e := ((e.1.1 + d.1, e.1.2 + d.2), e.2)
  invFun e := ((e.1.1 - d.1, e.1.2 - d.2), e.2)
  left_inv e := by rcases e with ⟨⟨a, b⟩, dir⟩; simp
  right_inv e := by rcases e with ⟨⟨a, b⟩, dir⟩; simp

def shiftCfg (d : Grid) (η : Config) : Config := fun e => η (shiftBond d e)

lemma measurePreserving_shiftCfg (d : Grid) : MeasurePreserving (shiftCfg d) nu nu :=
  measurePreserving_reindex (shiftBond d)

/-- 90-degree counterclockwise rotation on primal bonds: `(a,b) ↦ (-b, a)`. -/
def rotBond : Bond ≃ Bond where
  toFun e := if e.2 = false then ((-e.1.2, e.1.1), true) else ((-e.1.2 - 1, e.1.1), false)
  invFun e := if e.2 = true then ((e.1.2, -e.1.1), false) else ((e.1.2, -e.1.1 - 1), true)
  left_inv e := by
    rcases e with ⟨⟨a, b⟩, d⟩
    cases d <;> simp [sub_eq_add_neg]
  right_inv e := by
    rcases e with ⟨⟨a, b⟩, d⟩
    cases d <;> simp [sub_eq_add_neg]

def rotCfg (η : Config) : Config := fun e => η (rotBond e)

lemma measurePreserving_rotCfg : MeasurePreserving rotCfg nu nu :=
  measurePreserving_reindex rotBond

/-- Duality bijection on bonds. -/
def dualBond : Bond ≃ Bond where
  toFun e := if e.2 = false then ((e.1.1 + 1, e.1.2), true) else ((e.1.1, e.1.2 + 1), false)
  invFun e := if e.2 = true then ((e.1.1 - 1, e.1.2), false) else ((e.1.1, e.1.2 - 1), true)
  left_inv e := by rcases e with ⟨⟨a, b⟩, d⟩; cases d <;> simp
  right_inv e := by rcases e with ⟨⟨a, b⟩, d⟩; cases d <;> simp

def dualCfg (η : Config) : Config := fun e => !(η (dualBond e))

lemma measurePreserving_dualCfg : MeasurePreserving dualCfg nu nu :=
  measurePreserving_flip.comp (measurePreserving_reindex dualBond)

/-! #### Cylinder helper & product splitting of `nu` over a finite set of bonds `F` -/

/-- Cylinder event in `Config = Bond → Bool` with support finset `F`. -/
def cyl (F : Finset Bond) (S : Set (F → Bool)) : Set Config :=
  cylinder (α := fun _ : Bond => Bool) F S

lemma mem_cyl {F : Finset Bond} {S : Set (F → Bool)} {η : Config} :
    η ∈ cyl F S ↔ (fun i : F => η i.1) ∈ S := Iff.rfl

lemma measurableSet_cyl (F : Finset Bond) (S : Set (F → Bool)) : MeasurableSet (cyl F S) :=
  (measurable_pi_lambda _ fun i : F => measurable_pi_apply i.1) MeasurableSet.of_discrete

lemma nu_cyl (F : Finset Bond) (S : Set (F → Bool)) :
    nu (cyl F S) = (Measure.pi fun _ : F => coin) S :=
  Measure.infinitePi_cylinder (μ := fun _ : Bond => coin) (s := F) MeasurableSet.of_discrete

lemma nu_restrict_singleton {ι : Type*} (F : Finset ι) (c : F → Bool) :
    (Measure.pi fun _ : F => coin) {c} = (1 / 2 : ℝ≥0∞) ^ F.card := by
  have hpi : ({c} : Set (F → Bool)) = Set.univ.pi fun e => {c e} := by
    ext x; simp [funext_iff]
  rw [hpi, Measure.pi_pi]
  simp [coin_singleton]

lemma pi_coin_eq_card {ι : Type*} (F : Finset ι) (S : Set (F → Bool)) :
    (Measure.pi fun _ : F => coin) S =
      (1 / 2 : ℝ≥0∞) ^ F.card * (S.toFinite.toFinset.card : ℝ≥0∞) := by
  have hS_u : S = ⋃ x ∈ S.toFinite.toFinset, ({x} : Set (F → Bool)) := by
    ext x; simp
  conv_lhs => rw [hS_u]
  rw [measure_biUnion_finset (fun x _ y _ hxy => Set.disjoint_singleton.mpr hxy)
    (fun x _ => MeasurableSet.singleton x)]
  simp_rw [nu_restrict_singleton]
  simp [mul_comm]

lemma nu_map_split (F : Finset Bond) :
    nu.map (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Bond => Bool) (· ∈ F)) =
      (Measure.pi fun _ : F => coin).prod
        (Measure.infinitePi fun _ : {e : Bond // e ∉ F} => coin) := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Bond => Bool) (· ∈ F)
  let μ₁ : Measure (F → Bool) := Measure.pi fun _ => coin
  let μ₂ : Measure ({b : Bond // b ∉ F} → Bool) := Measure.infinitePi fun _ => coin
  have : IsProbabilityMeasure μ₁ := by dsimp [μ₁]; infer_instance
  have : IsProbabilityMeasure μ₂ := by dsimp [μ₂]; infer_instance
  symm
  refine Measure.prod_eq fun s t hs ht => ?_
  rw [Measure.map_apply e.measurable (hs.prod ht)]
  have hs_fin : s.Finite := Set.toFinite s
  let sFin : Finset (F → Bool) := hs_fin.toFinset
  have hs_eq : s = ⋃ c ∈ sFin, ({c} : Set (F → Bool)) := by
    ext x; simp [sFin]
  have h_one : ∀ c : F → Bool,
      nu (e ⁻¹' (({c} : Set _) ×ˢ t)) = μ₁ {c} * μ₂ t := by
    intro c
    let mL : Measure ({b : Bond // b ∉ F} → Bool) :=
      (nu.restrict (e ⁻¹' (({c} : Set _) ×ˢ Set.univ))).map (Prod.snd ∘ e)
    let mR : Measure ({b : Bond // b ∉ F} → Bool) := μ₁ {c} • μ₂
    have hmL_eq : ∀ u : Set ({b : Bond // b ∉ F} → Bool), MeasurableSet u →
        mL u = nu (e ⁻¹' (({c} : Set _) ×ˢ u)) := by
      intro u hu
      rw [Measure.map_apply (measurable_snd.comp e.measurable) hu,
        Measure.restrict_apply ((measurable_snd.comp e.measurable) hu)]
      congr 1; ext η
      simp [Set.mem_preimage, Set.mem_prod, and_comm]
    have h_meas_eq : mL = mR := by
      refine Measure.ext_of_generateFrom_of_iUnion
        (measurableCylinders (fun _ : {b : Bond // b ∉ F} => Bool))
        (fun _ => Set.univ)
        generateFrom_measurableCylinders.symm
        isPiSystem_measurableCylinders
        (by ext x; simp)
        (fun _ => univ_mem_measurableCylinders _)
        (fun _ => by
          rw [hmL_eq Set.univ MeasurableSet.univ]
          exact measure_ne_top _ _)
        (fun u hu => ?_)
      rw [mem_measurableCylinders] at hu
      rcases hu with ⟨I, S, hS, rfl⟩
      have hcyl_meas : MeasurableSet (cylinder (α := fun _ : {b : Bond // b ∉ F} => Bool) I S) :=
        (measurable_pi_lambda _ fun i : I => measurable_pi_apply i.1) hS
      rw [hmL_eq _ hcyl_meas]
      dsimp [mR]
      rw [Measure.infinitePi_cylinder _ hS]
      let I' : Finset Bond := I.map (Function.Embedding.subtype _)
      have hdisj : Disjoint F I' := by
        rw [Finset.disjoint_left]
        intro b hb hI'
        rcases Finset.mem_map.mp hI' with ⟨⟨b', hb'⟩, _, rfl⟩
        exact hb' hb
      let J : Finset Bond := F ∪ I'
      let S_J : Set (J → Bool) :=
        {x | (∀ j : F, x ⟨j.1, Finset.mem_union_left I' j.2⟩ = c j) ∧
          (fun i : I => x ⟨i.1.1, Finset.mem_union_right F (Finset.mem_map.mpr ⟨i.1, i.2, rfl⟩)⟩) ∈ S}
      have hpre : e ⁻¹' (({c} : Set _) ×ˢ cylinder (α := fun _ : {b : Bond // b ∉ F} => Bool) I S) =
          cyl J S_J := by
        ext η
        change ((fun j : F => η j.1) = c ∧ (fun i : I => η i.1.1) ∈ S) ↔
          ((∀ j : F, η j.1 = c j) ∧ (fun i : I => η i.1.1) ∈ S)
        simp [funext_iff]
      rw [hpre, nu_cyl, pi_coin_eq_card J S_J, pi_coin_eq_card I S, nu_restrict_singleton]
      have hJ_card : J.card = F.card + I.card := by
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_map]
      rw [hJ_card, pow_add, mul_assoc]
      congr 2
      have hbij : S_J.toFinite.toFinset.card = S.toFinite.toFinset.card := by
        refine Finset.card_bij
          (fun x _ => fun i : I =>
            x ⟨i.1.1, Finset.mem_union_right F (Finset.mem_map.mpr ⟨i.1, i.2, rfl⟩)⟩)
          ?_ ?_ ?_
        · intro x hx
          rw [Set.Finite.mem_toFinset] at hx ⊢
          exact hx.2
        · intro x₁ hx₁ x₂ hx₂ heq
          rw [Set.Finite.mem_toFinset] at hx₁ hx₂
          funext ⟨b, hb⟩
          rcases Finset.mem_union.mp hb with hbF | hbI'
          · rw [hx₁.1 ⟨b, hbF⟩, hx₂.1 ⟨b, hbF⟩]
          · rcases Finset.mem_map.mp hbI' with ⟨⟨b', hb'⟩, hI, rfl⟩
            exact congrFun heq ⟨⟨b', hb'⟩, hI⟩
        · intro y hy
          rw [Set.Finite.mem_toFinset] at hy
          let x : J → Bool := fun j =>
            if hj : j.1 ∈ F then c ⟨j.1, hj⟩
            else y ⟨⟨j.1, hj⟩, by
              rcases Finset.mem_union.mp j.2 with h1 | h2
              · exact absurd h1 hj
              · rcases Finset.mem_map.mp h2 with ⟨⟨b', hb'⟩, hI, hEq⟩
                cases hEq; exact hI⟩
          refine ⟨x, ?_, ?_⟩
          · rw [Set.Finite.mem_toFinset]
            refine ⟨fun j => by simp [x, j.2], ?_⟩
            convert hy using 1
            funext ⟨⟨b, hb⟩, hI⟩
            simp [x, hb]
          · funext ⟨⟨b, hb⟩, hI⟩
            simp [x, hb]
      rw [hbij]
    have h_app := congrArg (fun m : Measure _ => m t) h_meas_eq
    rw [hmL_eq t ht] at h_app
    simpa [mR, Measure.smul_apply, smul_eq_mul] using h_app
  have hunion : e ⁻¹' (s ×ˢ t) = ⋃ c ∈ sFin, e ⁻¹' (({c} : Set _) ×ˢ t) := by
    ext η; simp [sFin]
  rw [hunion, measure_biUnion_finset]
  · simp_rw [h_one]
    rw [← Finset.sum_mul]
    congr 1
    conv_rhs => rw [hs_eq]
    rw [measure_biUnion_finset (fun x _ y _ hxy => Set.disjoint_singleton.mpr hxy)
      (fun x _ => MeasurableSet.singleton x)]
  · intro x _ y _ hxy
    change Disjoint (e ⁻¹' (({x} : Set _) ×ˢ t)) (e ⁻¹' (({y} : Set _) ×ˢ t))
    rw [Set.disjoint_left]
    intro η h1 h2
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff] at h1 h2
    exact hxy (h1.1.symm.trans h2.1)
  · intro c _
    exact e.measurable ((MeasurableSet.singleton c).prod ht)

/-- Modify a configuration on a finite set `F` of bonds. -/
def setOn (F : Finset Bond) (c : F → Bool) (η : Config) : Config :=
  fun e => if h : e ∈ F then c ⟨e, h⟩ else η e

/-- Finite-energy inequality: forcing `F` to take values `c` costs at most `(1/2)^|F|`. -/
lemma nu_finite_energy (F : Finset Bond) (c : F → Bool) {A B : Set Config}
    (hA : MeasurableSet A) (_hB : MeasurableSet B)
    (hAB : ∀ η ∈ A, setOn F c η ∈ B) :
    (1 / 2 : ℝ≥0∞) ^ F.card * nu A ≤ nu B := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Bond => Bool) (· ∈ F)
  let μ₁ : Measure (F → Bool) := Measure.pi fun _ => coin
  let μ₂ : Measure ({b : Bond // b ∉ F} → Bool) := Measure.infinitePi fun _ => coin
  have : IsProbabilityMeasure μ₁ := by dsimp [μ₁]; infer_instance
  have : IsProbabilityMeasure μ₂ := by dsimp [μ₂]; infer_instance
  let P : Set ({b : Bond // b ∉ F} → Bool) :=
    ⋃ s : F → Bool, {y | e.symm (s, y) ∈ A}
  have hP_meas : MeasurableSet P := by
    refine MeasurableSet.iUnion fun s => ?_
    exact (e.symm.measurable.comp (measurable_const.prodMk measurable_id)) hA
  have hA_sub : A ⊆ e ⁻¹' (Set.univ ×ˢ P) := by
    intro η hη
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and, P, Set.mem_iUnion,
      Set.mem_ofPred_eq]
    refine ⟨(e η).1, ?_⟩
    simpa [Prod.mk.eta] using hη
  have hB_sup : e ⁻¹' (({c} : Set _) ×ˢ P) ⊆ B := by
    intro η hη
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff, P, Set.mem_iUnion,
      Set.mem_ofPred_eq] at hη
    rcases hη with ⟨hc, s, hs⟩
    have hset : setOn F c (e.symm (s, (e η).2)) = η := by
      funext b
      by_cases hb : b ∈ F
      · simp only [setOn, hb, ↓reduceDIte]
        exact (congrFun hc ⟨b, hb⟩).symm
      · simp only [setOn, hb, ↓reduceDIte]
        have := congrFun (congrArg Prod.snd (e.apply_symm_apply (s, (e η).2))) ⟨b, hb⟩
        exact this
    rw [← hset]
    exact hAB _ hs
  have h1 : nu A ≤ μ₂ P := by
    calc nu A ≤ nu (e ⁻¹' (Set.univ ×ˢ P)) := measure_mono hA_sub
      _ = (nu.map e) (Set.univ ×ˢ P) :=
          (Measure.map_apply e.measurable (MeasurableSet.univ.prod hP_meas)).symm
      _ = (μ₁.prod μ₂) (Set.univ ×ˢ P) := by rw [nu_map_split F]
      _ = μ₁ Set.univ * μ₂ P := Measure.prod_prod _ _
      _ = μ₂ P := by simp
  have h2 : (1 / 2 : ℝ≥0∞) ^ F.card * μ₂ P ≤ nu B := by
    calc (1 / 2 : ℝ≥0∞) ^ F.card * μ₂ P
        = μ₁ {c} * μ₂ P := by rw [nu_restrict_singleton]
      _ = (μ₁.prod μ₂) ({c} ×ˢ P) := (Measure.prod_prod _ _).symm
      _ = (nu.map e) ({c} ×ˢ P) := by rw [nu_map_split F]
      _ = nu (e ⁻¹' ({c} ×ˢ P)) := Measure.map_apply e.measurable ((MeasurableSet.singleton c).prod hP_meas)
      _ ≤ nu B := measure_mono hB_sup
  exact le_trans (mul_le_mul_right h1 _) h2

/-- Disjoint cylinders are independent under `nu`. -/
lemma nu_cyl_inter_of_disjoint {F₁ F₂ : Finset Bond} (hdisj : Disjoint F₁ F₂)
    (S₁ : Set (F₁ → Bool)) (S₂ : Set (F₂ → Bool)) :
    nu (cyl F₁ S₁ ∩ cyl F₂ S₂) = nu (cyl F₁ S₁) * nu (cyl F₂ S₂) := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Bond => Bool) (· ∈ F₁)
  let μ₁ : Measure (F₁ → Bool) := Measure.pi fun _ => coin
  let μ₂ : Measure ({b : Bond // b ∉ F₁} → Bool) := Measure.infinitePi fun _ => coin
  have : IsProbabilityMeasure μ₁ := by dsimp [μ₁]; infer_instance
  have : IsProbabilityMeasure μ₂ := by dsimp [μ₂]; infer_instance
  let F₂' : Finset {b : Bond // b ∉ F₁} :=
    F₂.attach.map ⟨fun x => ⟨x.1, Finset.disjoint_right.mp hdisj x.2⟩,
      fun x y h => by simpa using congrArg Subtype.val h⟩
  let S₂' : Set (F₂' → Bool) :=
    {y | (fun x : F₂ => y ⟨⟨x.1, Finset.disjoint_right.mp hdisj x.2⟩,
      Finset.mem_map.mpr ⟨x, Finset.mem_attach _ x, rfl⟩⟩) ∈ S₂}
  let C₂' : Set ({b : Bond // b ∉ F₁} → Bool) :=
    cylinder (α := fun _ : {b : Bond // b ∉ F₁} => Bool) F₂' S₂'
  have h1 : cyl F₁ S₁ ∩ cyl F₂ S₂ = e ⁻¹' (S₁ ×ˢ C₂') := by
    ext η; rfl
  have h2 : cyl F₂ S₂ = e ⁻¹' (Set.univ ×ˢ C₂') := by
    ext η
    change (fun i : F₂ => η i.1) ∈ S₂ ↔ True ∧ (fun i : F₂ => η i.1) ∈ S₂
    simp
  have hS₁ : MeasurableSet S₁ := MeasurableSet.of_discrete
  have hC₂' : MeasurableSet C₂' :=
    (measurable_pi_lambda _ fun i : F₂' => measurable_pi_apply i.1) MeasurableSet.of_discrete
  rw [h1, ← Measure.map_apply e.measurable (hS₁.prod hC₂'), nu_map_split F₁, Measure.prod_prod]
  rw [nu_cyl]
  rw [h2, ← Measure.map_apply e.measurable (MeasurableSet.univ.prod hC₂'), nu_map_split F₁,
    Measure.prod_prod, measure_univ, one_mul]

/-- Union of two cylinders is a cylinder on the union of their support finsets. -/
lemma cyl_union (F₁ F₂ : Finset Bond) (S₁ : Set (F₁ → Bool)) (S₂ : Set (F₂ → Bool)) :
    ∃ S : Set ((F₁ ∪ F₂ : Finset Bond) → Bool),
      cyl F₁ S₁ ∪ cyl F₂ S₂ = cyl (F₁ ∪ F₂) S := by
  classical
  refine ⟨{x | (fun i : F₁ => x ⟨i.1, Finset.mem_union_left F₂ i.2⟩) ∈ S₁ ∨
    (fun i : F₂ => x ⟨i.1, Finset.mem_union_right F₁ i.2⟩) ∈ S₂}, ?_⟩
  ext η; rfl

/-- Every measurable event in `Config` is approximated in symmetric difference by a cylinder. -/
lemma exists_cyl_approx {A : Set Config} (hA : MeasurableSet A) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ (F : Finset Bond) (S : Set (F → Bool)),
      nu (symmDiff A (cyl F S)) < ε := by
  classical
  let 𝒞 : Set (Set Config) :=
    {E | MeasurableSet E ∧ ∀ δ : ℝ≥0∞, 0 < δ →
      ∃ (F : Finset Bond) (S : Set (F → Bool)), nu (symmDiff E (cyl F S)) < δ}
  have h_empty : ∅ ∈ 𝒞 := ⟨MeasurableSet.empty, fun δ hδ => ⟨∅, ∅, by simp [cyl, cylinder, hδ]⟩⟩
  have h_compl : ∀ E ∈ 𝒞, Eᶜ ∈ 𝒞 := fun E ⟨hEm, hE⟩ =>
    ⟨hEm.compl, fun δ hδ => by
      rcases hE δ hδ with ⟨F, S, hFS⟩
      refine ⟨F, Sᶜ, ?_⟩
      have hc : cyl F Sᶜ = (cyl F S)ᶜ := by ext x; rfl
      have hsd : symmDiff Eᶜ (cyl F S)ᶜ = symmDiff E (cyl F S) := by
        ext x; simp [Set.mem_symmDiff]
      rw [hc, hsd]
      exact hFS⟩
  have h_iUnion : ∀ f : ℕ → Set Config, (∀ n, f n ∈ 𝒞) → (⋃ n, f n) ∈ 𝒞 := fun f hf => by
    have hfm : ∀ n, MeasurableSet (f n) := fun n => (hf n).1
    refine ⟨MeasurableSet.iUnion hfm, fun δ hδ => ?_⟩
    have hfin : nu (⋃ n, f n) ≠ ⊤ := measure_ne_top _ _
    have h_lim : Tendsto (fun N => nu (⋃ n < N, f n)) atTop (𝓝 (nu (⋃ n, f n))) := by
      have hU : (⋃ N : ℕ, ⋃ n < N, f n) = ⋃ n, f n := by
        ext x; simp only [Set.mem_iUnion, exists_prop]
        exact ⟨fun ⟨_, n, _, h⟩ => ⟨n, h⟩, fun ⟨n, h⟩ => ⟨n + 1, n, Nat.lt_succ_self n, h⟩⟩
      rw [← hU]
      refine tendsto_measure_iUnion_atTop ?_
      intro m n hmn x hx
      simp only [Set.mem_iUnion, exists_prop] at hx ⊢
      rcases hx with ⟨k, hk, hxk⟩
      exact ⟨k, lt_of_lt_of_le hk hmn, hxk⟩
    set η := min (δ / 3) 1
    have hη_pos : 0 < η := lt_min (ENNReal.div_pos hδ.ne' (by norm_num)) zero_lt_one
    have hη_ne_top : η ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    have hη2 : η + η < δ := by
      have h1 : η ≤ δ / 3 := min_le_left _ _
      by_cases hδ_top : δ = ⊤
      · subst hδ_top; exact ENNReal.add_lt_top.mpr ⟨hη_ne_top.lt_top, hη_ne_top.lt_top⟩
      · have hd3_pos : (0 : ℝ≥0∞) < δ / 3 := ENNReal.div_pos hδ.ne' (by norm_num)
        have hd3_ne : δ / 3 ≠ ⊤ := ENNReal.div_ne_top hδ_top (by norm_num)
        have hlt23 : (2 : ℝ≥0∞) * (δ / 3) < 3 * (δ / 3) := by
          rw [mul_comm (2 : ℝ≥0∞), mul_comm (3 : ℝ≥0∞)]
          exact ENNReal.mul_lt_mul_right hd3_pos.ne' hd3_ne (by norm_num)
        calc η + η ≤ δ / 3 + δ / 3 := add_le_add h1 h1
          _ = 2 * (δ / 3) := (two_mul (δ / 3)).symm
          _ < 3 * (δ / 3) := hlt23
          _ = δ := ENNReal.mul_div_cancel (by norm_num) (by norm_num)
    have h_ev : ∃ N : ℕ, nu ((⋃ n, f n) \ (⋃ n < N, f n)) < η := by
      by_cases h0 : nu (⋃ n, f n) = 0
      · refine ⟨0, lt_of_le_of_lt (le_trans (measure_mono Set.sdiff_subset) h0.le) hη_pos⟩
      · have hlt : nu (⋃ n, f n) - η < nu (⋃ n, f n) :=
          ENNReal.sub_lt_self hfin h0 hη_pos.ne'
        rcases (h_lim.eventually (Ioi_mem_nhds hlt)).exists with ⟨N, hN⟩
        refine ⟨N, ?_⟩
        have hsub : (⋃ n < N, f n) ⊆ ⋃ n, f n := by
          intro x hx; simp only [Set.mem_iUnion, exists_prop] at hx ⊢
          rcases hx with ⟨k, _, hk⟩; exact ⟨k, hk⟩
        have hmN : MeasurableSet (⋃ n < N, f n) :=
          MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => hfm n
        rw [measure_sdiff hsub hmN.nullMeasurableSet (measure_ne_top _ _)]
        have hN_ne : nu (⋃ n < N, f n) ≠ ⊤ := measure_ne_top _ _
        have h1 : nu (⋃ n, f n) < nu (⋃ n < N, f n) + η := by
          by_cases hle : η ≤ nu (⋃ n, f n)
          · calc nu (⋃ n, f n) = nu (⋃ n, f n) - η + η := (tsub_add_cancel_of_le hle).symm
              _ < nu (⋃ n < N, f n) + η := ENNReal.add_lt_add_right hη_ne_top hN
          · have hlt' : nu (⋃ n, f n) < η := lt_of_not_ge hle
            exact lt_of_lt_of_le hlt' le_add_self
        exact ENNReal.sub_lt_of_lt_add (measure_mono hsub) (by rwa [add_comm])
    rcases h_ev with ⟨N, hN⟩
    have hstep : 0 < η / ((N : ℝ≥0∞) + 1) :=
      ENNReal.div_pos hη_pos.ne' (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top N, ENNReal.one_ne_top⟩)
    choose F S hFS using fun n => (hf n).2 (η / ((N : ℝ≥0∞) + 1)) hstep
    have h_fin_cyl : ∀ M : ℕ, ∃ (G : Finset Bond) (T : Set (G → Bool)),
        (⋃ n < M, cyl (F n) (S n)) = cyl G T := by
      intro M
      induction M with
      | zero => exact ⟨∅, ∅, by simp [cyl, cylinder]⟩
      | succ M ih =>
        rcases ih with ⟨G, T, hGT⟩
        rcases cyl_union G (F M) T (S M) with ⟨T', hT'⟩
        refine ⟨G ∪ F M, T', ?_⟩
        rw [← hT', ← hGT]
        ext x; simp only [Set.mem_iUnion, Set.mem_union, exists_prop]
        constructor
        · rintro ⟨n, hn, hx⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
          · exact Or.inl ⟨n, hlt, hx⟩
          · exact Or.inr hx
        · rintro (⟨n, hlt, hx⟩ | hx)
          · exact ⟨n, Nat.lt_succ_of_lt hlt, hx⟩
          · exact ⟨M, Nat.lt_succ_self M, hx⟩
    rcases h_fin_cyl N with ⟨G, T, hGT⟩
    refine ⟨G, T, ?_⟩
    have hsd_sub : symmDiff (⋃ n, f n) (cyl G T) ⊆
        ((⋃ n, f n) \ (⋃ n < N, f n)) ∪ (⋃ n ∈ Finset.range N, symmDiff (f n) (cyl (F n) (S n))) := by
      intro x hx
      rw [← hGT] at hx
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · by_cases hxN : x ∈ ⋃ n < N, f n
        · right
          simp only [Set.mem_iUnion, exists_prop] at hxN h2
          rcases hxN with ⟨n, hn, hxn⟩
          refine Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr hn, Or.inl ⟨hxn, ?_⟩⟩⟩
          intro hxc; exact h2 ⟨n, hn, hxc⟩
        · exact Or.inl ⟨h1, hxN⟩
      · right
        simp only [Set.mem_iUnion, exists_prop] at h1
        rcases h1 with ⟨n, hn, hxn⟩
        refine Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr hn, Or.inr ⟨hxn, ?_⟩⟩⟩
        intro hxf; exact h2 (Set.mem_iUnion.mpr ⟨n, hxf⟩)
    have hsum_lt : nu (⋃ n ∈ Finset.range N, symmDiff (f n) (cyl (F n) (S n))) < η := by
      calc nu (⋃ n ∈ Finset.range N, symmDiff (f n) (cyl (F n) (S n)))
          ≤ ∑ n ∈ Finset.range N, nu (symmDiff (f n) (cyl (F n) (S n))) := measure_biUnion_finset_le _ _
        _ ≤ ∑ _n ∈ Finset.range N, (η / ((N : ℝ≥0∞) + 1)) := Finset.sum_le_sum fun n _ => (hFS n).le
        _ = (N : ℝ≥0∞) * (η / ((N : ℝ≥0∞) + 1)) := by simp
        _ < ((N : ℝ≥0∞) + 1) * (η / ((N : ℝ≥0∞) + 1)) := by
            rw [mul_comm (N : ℝ≥0∞), mul_comm ((N : ℝ≥0∞) + 1)]
            exact ENNReal.mul_lt_mul_right hstep.ne'
              (ENNReal.div_ne_top hη_ne_top (by simp))
              (ENNReal.lt_add_right (ENNReal.natCast_ne_top N) one_ne_zero)
        _ = η := ENNReal.mul_div_cancel (by simp)
              (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top N, ENNReal.one_ne_top⟩)
    calc nu (symmDiff (⋃ n, f n) (cyl G T))
        ≤ nu (((⋃ n, f n) \ (⋃ n < N, f n)) ∪
            (⋃ n ∈ Finset.range N, symmDiff (f n) (cyl (F n) (S n)))) := measure_mono hsd_sub
      _ ≤ nu ((⋃ n, f n) \ (⋃ n < N, f n)) +
            nu (⋃ n ∈ Finset.range N, symmDiff (f n) (cyl (F n) (S n))) := measure_union_le _ _
      _ < η + η := ENNReal.add_lt_add hN hsum_lt
      _ < δ := hη2
  let m𝒞 : MeasurableSpace Config :=
    { MeasurableSet' := fun E => E ∈ 𝒞
      measurableSet_empty := h_empty
      measurableSet_compl := h_compl
      measurableSet_iUnion := h_iUnion }
  have hle : (MeasurableSpace.pi : MeasurableSpace Config) ≤ m𝒞 := by
    rw [← @generateFrom_measurableCylinders Bond (fun _ => Bool) _]
    refine MeasurableSpace.generateFrom_le fun E hE => ?_
    rw [mem_measurableCylinders] at hE
    rcases hE with ⟨F, S, _, rfl⟩
    exact ⟨measurableSet_cyl F S, fun δ hδ => ⟨F, S, by simp [cyl, hδ]⟩⟩
  exact (hle A hA).2 ε hε

/-- Shift-ergodicity: any measurable event invariant under horizontal shift `(1, 0)` has measure `0` or `1`. -/
lemma nu_shift_ergodic {A : Set Config} (hA : MeasurableSet A)
    (hinv : shiftCfg (1, 0) ⁻¹' A = A) : nu A = 0 ∨ nu A = 1 := by
  have hinv_iter : ∀ k : ℕ, shiftCfg ((k : ℤ), 0) ⁻¹' A = A := by
    intro k
    induction k with
    | zero =>
      ext η
      have h0 : shiftCfg (0, 0) η = η := by
        funext ⟨⟨a, b⟩, d⟩; simp [shiftCfg, shiftBond]
      simp [h0]
    | succ k ih =>
      have hcomp : shiftCfg (((k + 1 : ℕ) : ℤ), 0) = shiftCfg (1, 0) ∘ shiftCfg ((k : ℤ), 0) := by
        funext η ⟨⟨a, b⟩, d⟩
        simp only [shiftCfg, shiftBond, Function.comp_apply, Equiv.coe_fn_mk, Nat.cast_add, Nat.cast_one]
        congr 2; ring
      rw [hcomp, Set.preimage_comp, hinv, ih]
  have hsq : nu A = nu A * nu A := by
    have hreal : (nu A).toReal = (nu A).toReal * (nu A).toReal := by
      refine eq_of_forall_dist_le fun ε hε => ?_
      have hδ_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 4) :=
        ENNReal.ofReal_pos.mpr (by linarith)
      rcases exists_cyl_approx hA (ENNReal.ofReal (ε / 4)) hδ_pos with ⟨F, S, hFS⟩
      let maxX : ℕ := F.sup fun e => e.1.1.natAbs
      let k : ℕ := 2 * maxX + 1
      let F' : Finset Bond := F.map (shiftBond ((k : ℤ), 0)).toEmbedding
      have hdisj : Disjoint F F' := by
        rw [Finset.disjoint_left]
        intro e he he'
        rcases Finset.mem_map.mp he' with ⟨e₀, he₀, hEq⟩
        have h1 : e.1.1.natAbs ≤ maxX := Finset.le_sup (f := fun x : Bond => x.1.1.natAbs) he
        have h2 : e₀.1.1.natAbs ≤ maxX := Finset.le_sup (f := fun x : Bond => x.1.1.natAbs) he₀
        have hx : e₀.1.1 + (k : ℤ) = e.1.1 := by
          have := congrArg (fun b : Bond => b.1.1) hEq
          simpa [shiftBond] using this
        omega
      let S' : Set (F' → Bool) :=
        {y | (fun i : F => y ⟨shiftBond ((k : ℤ), 0) i.1,
          Finset.mem_map.mpr ⟨i.1, i.2, rfl⟩⟩) ∈ S}
      have hshift_cyl : shiftCfg ((k : ℤ), 0) ⁻¹' (cyl F S) = cyl F' S' := by
        ext η; rfl
      have hindep : nu (cyl F S ∩ shiftCfg ((k : ℤ), 0) ⁻¹' (cyl F S)) =
          nu (cyl F S) * nu (cyl F S) := by
        rw [hshift_cyl, nu_cyl_inter_of_disjoint hdisj, ← hshift_cyl,
          (measurePreserving_shiftCfg ((k : ℤ), 0)).measure_preimage
            (measurableSet_cyl F S).nullMeasurableSet]
      have hdiff_real : ∀ {X Y : Set Config}, MeasurableSet X → MeasurableSet Y →
          |(nu X).toReal - (nu Y).toReal| ≤ (nu (symmDiff X Y)).toReal := by
        intro X Y _ _
        have h1 : nu X ≤ nu Y + nu (symmDiff X Y) := by
          calc nu X ≤ nu (Y ∪ symmDiff X Y) := measure_mono fun x hx => by
                by_cases hy : x ∈ Y
                · exact Or.inl hy
                · exact Or.inr (Or.inl ⟨hx, hy⟩)
            _ ≤ nu Y + nu (symmDiff X Y) := measure_union_le _ _
        have h2 : nu Y ≤ nu X + nu (symmDiff X Y) := by
          calc nu Y ≤ nu (X ∪ symmDiff X Y) := measure_mono fun x hx => by
                by_cases hx' : x ∈ X
                · exact Or.inl hx'
                · exact Or.inr (Or.inr ⟨hx, hx'⟩)
            _ ≤ nu X + nu (symmDiff X Y) := measure_union_le _ _
        have h1r := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) h1
        have h2r := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) h2
        rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h1r h2r
        exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      let C := cyl F S
      let C' := shiftCfg ((k : ℤ), 0) ⁻¹' C
      have hC_meas : MeasurableSet C := measurableSet_cyl F S
      have hC'_meas : MeasurableSet C' := (measurePreserving_shiftCfg _).measurable hC_meas
      have hsd_le : (nu (symmDiff A C)).toReal ≤ ε / 4 := by
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hFS.le
        simpa [ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ ε / 4)] using this
      have hsd_inter : nu (symmDiff (A ∩ shiftCfg ((k : ℤ), 0) ⁻¹' A) (C ∩ C')) ≤
          nu (symmDiff A C) + nu (symmDiff A C) := by
        have hsub : symmDiff (A ∩ shiftCfg ((k : ℤ), 0) ⁻¹' A) (C ∩ C') ⊆
            symmDiff A C ∪ shiftCfg ((k : ℤ), 0) ⁻¹' (symmDiff A C) := by
          intro x hx
          rcases hx with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩
          · by_cases hxC : x ∈ C
            · right; exact Or.inl ⟨h2, fun hc' => h3 ⟨hxC, hc'⟩⟩
            · left; exact Or.inl ⟨h1, hxC⟩
          · by_cases hxA : x ∈ A
            · right; exact Or.inr ⟨h2, fun ha' => h3 ⟨hxA, ha'⟩⟩
            · left; exact Or.inr ⟨h1, hxA⟩
        calc nu (symmDiff (A ∩ shiftCfg ((k : ℤ), 0) ⁻¹' A) (C ∩ C'))
            ≤ nu (symmDiff A C ∪ shiftCfg ((k : ℤ), 0) ⁻¹' (symmDiff A C)) := measure_mono hsub
          _ ≤ nu (symmDiff A C) + nu (shiftCfg ((k : ℤ), 0) ⁻¹' (symmDiff A C)) := measure_union_le _ _
          _ = nu (symmDiff A C) + nu (symmDiff A C) := by
              rw [(measurePreserving_shiftCfg ((k : ℤ), 0)).measure_preimage
                (hA.symmDiff hC_meas).nullMeasurableSet]
      have hA_eq : A ∩ shiftCfg ((k : ℤ), 0) ⁻¹' A = A := by rw [hinv_iter k, Set.inter_self]
      have hd1 : |(nu A).toReal - (nu C).toReal * (nu C).toReal| ≤ ε / 2 := by
        have htr : (nu (C ∩ C')).toReal = (nu C).toReal * (nu C).toReal := by
          rw [hindep, ENNReal.toReal_mul]
        rw [← htr, ← hA_eq]
        calc |(nu (A ∩ shiftCfg ((k : ℤ), 0) ⁻¹' A)).toReal - (nu (C ∩ C')).toReal|
            ≤ (nu (symmDiff (A ∩ shiftCfg ((k : ℤ), 0) ⁻¹' A) (C ∩ C'))).toReal :=
              hdiff_real (hA.inter ((measurePreserving_shiftCfg _).measurable hA)) (hC_meas.inter hC'_meas)
          _ ≤ (nu (symmDiff A C) + nu (symmDiff A C)).toReal :=
              ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hsd_inter
          _ = (nu (symmDiff A C)).toReal + (nu (symmDiff A C)).toReal :=
              ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)
          _ ≤ ε / 4 + ε / 4 := add_le_add hsd_le hsd_le
          _ = ε / 2 := by ring
      have hd2 : |(nu C).toReal - (nu A).toReal| ≤ ε / 4 := by
        rw [abs_sub_comm]
        exact le_trans (hdiff_real hA hC_meas) hsd_le
      have hA_le1 : (nu A).toReal ≤ 1 := by
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := nu) (s := A))
      have hC_le1 : (nu C).toReal ≤ 1 := by
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := nu) (s := C))
      have hd3 : |(nu C).toReal * (nu C).toReal - (nu A).toReal * (nu A).toReal| ≤ ε / 2 := by
        have hfac : (nu C).toReal * (nu C).toReal - (nu A).toReal * (nu A).toReal =
            ((nu C).toReal - (nu A).toReal) * ((nu C).toReal + (nu A).toReal) := by ring
        rw [hfac, abs_mul]
        have hsum_le : |(nu C).toReal + (nu A).toReal| ≤ 2 := by
          rw [abs_of_nonneg (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
          linarith
        calc |(nu C).toReal - (nu A).toReal| * |(nu C).toReal + (nu A).toReal|
            ≤ (ε / 4) * 2 := mul_le_mul hd2 hsum_le (abs_nonneg _) (by linarith)
          _ = ε / 2 := by ring
      rw [Real.dist_eq]
      calc |(nu A).toReal - (nu A).toReal * (nu A).toReal|
          = |((nu A).toReal - (nu C).toReal * (nu C).toReal) +
              ((nu C).toReal * (nu C).toReal - (nu A).toReal * (nu A).toReal)| := by
                congr 1; ring
        _ ≤ |(nu A).toReal - (nu C).toReal * (nu C).toReal| +
              |(nu C).toReal * (nu C).toReal - (nu A).toReal * (nu A).toReal| := abs_add_le _ _
        _ ≤ ε / 2 + ε / 2 := add_le_add hd1 hd3
        _ = ε := by ring
    have hmul_ne : nu A * nu A ≠ ⊤ := ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) hmul_ne, ENNReal.toReal_mul]
    exact hreal
  have hreal_sq : (nu A).toReal * ((nu A).toReal - 1) = 0 := by
    have h1 := congrArg ENNReal.toReal hsq
    rw [ENNReal.toReal_mul] at h1
    linarith
  rcases mul_eq_zero.mp hreal_sq with h0 | h1
  · left
    exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (measure_ne_top _ _)
  · right
    have h1' : (nu A).toReal = 1 := sub_eq_zero.mp h1
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.one_ne_top]
    simpa using h1'

/-! #### Finite-box Harris / FKG inequality -/

def IsIncreasing {ι : Type*} (f : (ι → Bool) → ℝ) : Prop :=
  ∀ x y : ι → Bool, (∀ i, x i = true → y i = true) → f x ≤ f y

lemma fkg_fin (n : ℕ) (f g : (Fin n → Bool) → ℝ)
    (hf : IsIncreasing f) (hg : IsIncreasing g) :
    (∑ x : Fin n → Bool, f x) * (∑ x : Fin n → Bool, g x) ≤
      (2 : ℝ) ^ n * ∑ x : Fin n → Bool, f x * g x := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    let e : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) :=
      { toFun := fun x => (x 0, fun i => x i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun x => by funext i; refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun ⟨b, y⟩ => by ext <;> simp }
    let f0 : (Fin n → Bool) → ℝ := fun y => f (Fin.cons false y)
    let f1 : (Fin n → Bool) → ℝ := fun y => f (Fin.cons true y)
    let g0 : (Fin n → Bool) → ℝ := fun y => g (Fin.cons false y)
    let g1 : (Fin n → Bool) → ℝ := fun y => g (Fin.cons true y)
    have hf0 : IsIncreasing f0 := fun x y hxy => hf _ _ fun i => Fin.cases (by simp) hxy i
    have hf1 : IsIncreasing f1 := fun x y hxy => hf _ _ fun i => Fin.cases (by simp) hxy i
    have hg0 : IsIncreasing g0 := fun x y hxy => hg _ _ fun i => Fin.cases (by simp) hxy i
    have hg1 : IsIncreasing g1 := fun x y hxy => hg _ _ fun i => Fin.cases (by simp) hxy i
    have hf01 : ∀ y, f0 y ≤ f1 y := fun y => hf _ _ fun i => Fin.cases (by simp) (fun _ h => h) i
    have hg01 : ∀ y, g0 y ≤ g1 y := fun y => hg _ _ fun i => Fin.cases (by simp) (fun _ h => h) i
    have hsplit : ∀ h : (Fin (n + 1) → Bool) → ℝ,
        ∑ x : Fin (n + 1) → Bool, h x =
          (∑ y : Fin n → Bool, h (Fin.cons false y)) +
          (∑ y : Fin n → Bool, h (Fin.cons true y)) := fun h => by
      rw [← Equiv.sum_comp e.symm]
      simp [e, Fintype.sum_prod_type, add_comm]
    have hS0 := ih f0 g0 hf0 hg0
    have hS1 := ih f1 g1 hf1 hg1
    have hF_le : ∑ y, f0 y ≤ ∑ y, f1 y := Finset.sum_le_sum fun y _ => hf01 y
    have hG_le : ∑ y, g0 y ≤ ∑ y, g1 y := Finset.sum_le_sum fun y _ => hg01 y
    have hprod_nonneg : 0 ≤ (∑ y, f1 y - ∑ y, f0 y) * (∑ y, g1 y - ∑ y, g0 y) :=
      mul_nonneg (sub_nonneg.mpr hF_le) (sub_nonneg.mpr hG_le)
    rw [hsplit f, hsplit g, hsplit (fun x => f x * g x)]
    change (∑ y, f0 y + ∑ y, f1 y) * (∑ y, g0 y + ∑ y, g1 y) ≤
      2 ^ (n + 1) * (∑ y, f0 y * g0 y + ∑ y, f1 y * g1 y)
    rw [pow_succ']
    nlinarith

lemma nu_fkg_cyl (F : Finset Bond) (S₁ S₂ : Set (F → Bool))
    (h₁ : ∀ x y : F → Bool, (∀ i, x i = true → y i = true) → x ∈ S₁ → y ∈ S₁)
    (h₂ : ∀ x y : F → Bool, (∀ i, x i = true → y i = true) → x ∈ S₂ → y ∈ S₂) :
    nu (cyl F S₁) * nu (cyl F S₂) ≤ nu (cyl F S₁ ∩ cyl F S₂) := by
  classical
  have hinter : cyl F S₁ ∩ cyl F S₂ = cyl F (S₁ ∩ S₂) := by
    ext η; rfl
  rw [hinter, nu_cyl, nu_cyl, nu_cyl]
  let eF : Fin F.card ≃ F := F.equivFin.symm
  let f : (Fin F.card → Bool) → ℝ := fun x => if (fun i : F => x (eF.symm i)) ∈ S₁ then 1 else 0
  let g : (Fin F.card → Bool) → ℝ := fun x => if (fun i : F => x (eF.symm i)) ∈ S₂ then 1 else 0
  have hf : IsIncreasing f := fun x y hxy => by
    dsimp [f]; split_ifs with hx hy
    · exact le_rfl
    · exact absurd (h₁ _ _ (fun i hi => hxy _ hi) hx) hy
    · norm_num
    · exact le_rfl
  have hg : IsIncreasing g := fun x y hxy => by
    dsimp [g]; split_ifs with hx hy
    · exact le_rfl
    · exact absurd (h₂ _ _ (fun i hi => hxy _ hi) hx) hy
    · norm_num
    · exact le_rfl
  have hsum_eq : ∀ T : Set (F → Bool),
      (∑ x : Fin F.card → Bool, if (fun i : F => x (eF.symm i)) ∈ T then (1 : ℝ) else 0) =
        (T.toFinite.toFinset.card : ℝ) := fun T => by
    let eqv : (Fin F.card → Bool) ≃ (F → Bool) := Equiv.piCongrLeft' (fun _ => Bool) eF
    have h1 : ∀ x : Fin F.card → Bool, (fun i : F => x (eF.symm i)) = eqv x := fun _ => rfl
    simp_rw [h1]
    rw [Equiv.sum_comp eqv (fun y => if y ∈ T then (1 : ℝ) else 0)]
    simp [Finset.sum_boole]
  have hfg_sum : ∑ x : Fin F.card → Bool, f x * g x = ((S₁ ∩ S₂).toFinite.toFinset.card : ℝ) := by
    have : ∀ x, f x * g x = if (fun i : F => x (eF.symm i)) ∈ S₁ ∩ S₂ then (1 : ℝ) else 0 := fun x => by
      dsimp [f, g]
      by_cases hx1 : (fun i : F => x (eF.symm i)) ∈ S₁ <;>
        by_cases hx2 : (fun i : F => x (eF.symm i)) ∈ S₂ <;>
        simp [hx1, hx2]
    simp_rw [this]
    convert hsum_eq (S₁ ∩ S₂)
  have hfkg := fkg_fin F.card f g hf hg
  rw [hsum_eq S₁, hsum_eq S₂, hfg_sum] at hfkg
  rw [pi_coin_eq_card F S₁, pi_coin_eq_card F S₂, pi_coin_eq_card F (S₁ ∩ S₂)]
  rw [← ENNReal.toReal_le_toReal
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top (by simp)) (ENNReal.natCast_ne_top _))
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top (by simp)) (ENNReal.natCast_ne_top _)))
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top (by simp)) (ENNReal.natCast_ne_top _))]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast,
    ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ F.card := pow_pos (by norm_num) F.card
  have hinv : (1 / 2 : ℝ) ^ F.card = ((2 : ℝ) ^ F.card)⁻¹ := by rw [one_div, inv_pow]
  rw [hinv]
  have hmul := mul_le_mul_of_nonneg_left hfkg (inv_nonneg.mpr (pow_nonneg h2pos.le 2))
  field_simp [h2pos.ne'] at hmul ⊢
  linarith

lemma nu_fkg_cyl_dec (F : Finset Bond) (S₁ S₂ : Set (F → Bool))
    (h₁ : ∀ x y : F → Bool, (∀ i, x i = true → y i = true) → y ∈ S₁ → x ∈ S₁)
    (h₂ : ∀ x y : F → Bool, (∀ i, x i = true → y i = true) → y ∈ S₂ → x ∈ S₂) :
    nu (cyl F S₁) * nu (cyl F S₂) ≤ nu (cyl F S₁ ∩ cyl F S₂) := by
  let fl : (F → Bool) → (F → Bool) := fun x i => !(x i)
  let S₁' : Set (F → Bool) := fl ⁻¹' S₁
  let S₂' : Set (F → Bool) := fl ⁻¹' S₂
  have hflip_mono : ∀ x y : F → Bool, (∀ i, x i = true → y i = true) →
      ∀ i, fl y i = true → fl x i = true := by
    intro x y hxy i hyi
    cases hxi : x i with
    | false => simp [fl, hxi]
    | true =>
      have := hxy i hxi
      simp [fl, this] at hyi
  have h₁' : ∀ x y : F → Bool, (∀ i, x i = true → y i = true) → x ∈ S₁' → y ∈ S₁' :=
    fun x y hxy hx => h₁ (fl y) (fl x) (hflip_mono x y hxy) hx
  have h₂' : ∀ x y : F → Bool, (∀ i, x i = true → y i = true) → x ∈ S₂' → y ∈ S₂' :=
    fun x y hxy hx => h₂ (fl y) (fl x) (hflip_mono x y hxy) hx
  have hpre : ∀ S : Set (F → Bool),
      (fun η : Config => fun e => !(η e)) ⁻¹' (cyl F S) = cyl F (fl ⁻¹' S) := fun S => by
    ext η; rfl
  have h1 := nu_fkg_cyl F S₁' S₂' h₁' h₂'
  rw [← hpre S₁, ← hpre S₂, ← Set.preimage_inter] at h1
  rw [measurePreserving_flip.measure_preimage (measurableSet_cyl F S₁).nullMeasurableSet,
    measurePreserving_flip.measure_preimage (measurableSet_cyl F S₂).nullMeasurableSet,
    measurePreserving_flip.measure_preimage
      ((measurableSet_cyl F S₁).inter (measurableSet_cyl F S₂)).nullMeasurableSet] at h1
  exact h1

/-! ### Part 2: Primal/dual graphs, winding number, cycle peeling, and surrounding cycles -/

/-- Adjacency in standard `ℤ²` bond percolation `η`. -/
def primalAdj (η : Config) (u v : Grid) : Prop :=
  (v = (u.1 + 1, u.2) ∧ η (u, false) = true) ∨
  (u = (v.1 + 1, v.2) ∧ η (v, false) = true) ∨
  (v = (u.1, u.2 + 1) ∧ η (u, true) = true) ∨
  (u = (v.1, v.2 + 1) ∧ η (v, true) = true)

def primalGraph (η : Config) : SimpleGraph Grid where
  Adj := primalAdj η
  symm := ⟨fun _ _ h => by
    rcases h with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
      have := congrArg Prod.fst h <;> have := congrArg Prod.snd h <;> omega⟩

/-- Dual bond percolation graph on faces `ℤ × ℤ`. -/
def dualGraph (η : Config) : SimpleGraph Grid := primalGraph (dualCfg η)

/-- Embedding of rotated `ℤ²` into the even-parity sublattice of `ℤ²`. -/
def ev (p : Grid) : Grid := (p.1 + p.2, p.1 - p.2)

lemma ev_injective : Function.Injective ev := by
  intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  simp only [ev, Prod.mk.injEq] at h ⊢
  omega

lemma primalAdj_to_coinGraph (ω : Grid → Bool) {u v : Grid}
    (h : (primalGraph (toBond ω)).Adj u v) : (coinGraph ω).Adj (ev u) (ev v) := by
  have hne : ev u ≠ ev v := fun heq => (primalGraph _).ne_of_adj h (ev_injective heq)
  rw [coinGraph, SimpleGraph.fromEdgeSet_adj]
  refine ⟨?_, hne⟩
  rcases h with ⟨rfl, ho⟩ | ⟨rfl, ho⟩ | ⟨rfl, ho⟩ | ⟨rfl, ho⟩
  · left
    refine ⟨u.1 + u.2, u.1 - u.2, ?_, ?_⟩
    · simpa [toBond, siteEquiv, siteOfBond] using ho
    · simp only [ev]; congr 2 <;> omega
  · left
    refine ⟨v.1 + v.2, v.1 - v.2, ?_, ?_⟩
    · simpa [toBond, siteEquiv, siteOfBond] using ho
    · rw [Sym2.eq_swap]; simp only [ev]; congr 2 <;> omega
  · right
    refine ⟨u.1 + u.2, u.1 - u.2 - 1, ?_, ?_⟩
    · have : !(ω (u.1 + u.2, u.1 - u.2 - 1)) = true := by
        simpa [toBond, siteEquiv, siteOfBond] using ho
      simpa using this
    · simp only [ev]; congr 2 <;> omega
  · right
    refine ⟨v.1 + v.2, v.1 - v.2 - 1, ?_, ?_⟩
    · have : !(ω (v.1 + v.2, v.1 - v.2 - 1)) = true := by
        simpa [toBond, siteEquiv, siteOfBond] using ho
      simpa using this
    · rw [Sym2.eq_swap]; simp only [ev]; congr 2 <;> omega

/-- Embedding of `ℤ²` into `ℂ`. -/
def toC (v : Grid) : ℂ := (v.1 : ℝ) + (v.2 : ℝ) * Complex.I

/-- Signed angle subtended by directed segment `u → v` as seen from `z`. -/
noncomputable def segAngle (z u v : ℂ) : ℝ := Complex.arg ((v - z) / (u - z))

lemma div_mem_slitPlane_of_not_mem_segment {z u v : ℂ} (hz : z ∉ segment ℝ u v) :
    (v - z) / (u - z) ∈ Complex.slitPlane := by
  have hu : u - z ≠ 0 := fun h => by
    have huz : u = z := sub_eq_zero.mp h
    exact hz (huz ▸ left_mem_segment ℝ u v)
  rw [Complex.mem_slitPlane_iff]
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hre, him⟩
  set r : ℝ := -((v - z) / (u - z)).re
  have hr : 0 ≤ r := by linarith
  have hval : (v - z) / (u - z) = (-r : ℂ) := by
    apply Complex.ext
    · simp [r]
    · simp [him]
  have hmul : v - z = (-r : ℂ) * (u - z) := by
    rw [← hval, div_mul_cancel₀ _ hu]
  have hpos : (0 : ℝ) < 1 + r := by linarith
  have hz_mem : z ∈ segment ℝ u v := by
    refine ⟨r / (1 + r), 1 / (1 + r), div_nonneg hr hpos.le, div_nonneg zero_le_one hpos.le,
      by field_simp [hpos.ne']; ring, ?_⟩
    rw [Complex.real_smul, Complex.real_smul]
    have h1 : (1 + (r : ℂ)) * z = (r : ℂ) * u + v := by linear_combination -hmul
    have hposC : (1 + (r : ℂ)) ≠ 0 := by exact_mod_cast hpos.ne'
    apply mul_left_cancel₀ hposC
    push_cast
    field_simp [hposC]
    linear_combination -h1
  exact hz hz_mem

lemma segAngle_swap {z u v : ℂ} (hz : z ∉ segment ℝ u v) :
    segAngle z v u = -segAngle z u v := by
  have hsp : (v - z) / (u - z) ∈ Complex.slitPlane := div_mem_slitPlane_of_not_mem_segment hz
  have hne_pi : ((v - z) / (u - z)).arg ≠ Real.pi := by
    intro hpi
    rw [Complex.arg_eq_pi_iff] at hpi
    rw [Complex.mem_slitPlane_iff] at hsp
    rcases hsp with hre | him
    · linarith [hpi.1]
    · exact him hpi.2
  have hinv : (u - z) / (v - z) = ((v - z) / (u - z))⁻¹ := (inv_div _ _).symm
  rw [segAngle, segAngle, hinv, Complex.arg_inv]
  simp [hne_pi]

lemma continuousAt_segAngle {z u v : ℂ} (hz : z ∉ segment ℝ u v) :
    ContinuousAt (fun w => segAngle w u v) z := by
  have hu : u - z ≠ 0 := fun h => by
    have huz : u = z := sub_eq_zero.mp h
    exact hz (huz ▸ left_mem_segment ℝ u v)
  have hsp : (v - z) / (u - z) ∈ Complex.slitPlane := div_mem_slitPlane_of_not_mem_segment hz
  have hdiv : ContinuousAt (fun w : ℂ => (v - w) / (u - w)) z :=
    (continuousAt_const.sub continuousAt_id).div (continuousAt_const.sub continuousAt_id) hu
  exact ContinuousAt.comp (g := Complex.arg) (f := fun w : ℂ => (v - w) / (u - w))
    (Complex.continuousAt_arg hsp) hdiv

lemma exp_segAngle_mul_I {z u v : ℂ} (hu : u ≠ z) (hv : v ≠ z) :
    Complex.exp ((segAngle z u v : ℂ) * Complex.I) =
      ((v - z) / (u - z)) / (‖(v - z) / (u - z)‖ : ℂ) := by
  have hne : (v - z) / (u - z) ≠ 0 := div_ne_zero (sub_ne_zero.mpr hv) (sub_ne_zero.mpr hu)
  have hnorm : (‖(v - z) / (u - z)‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hne
  have h := Complex.norm_mul_exp_arg_mul_I ((v - z) / (u - z))
  exact eq_div_of_mul_eq hnorm (by rw [mul_comm]; exact h)

/-- Winding angle of a closed walk on `Grid` around `z : ℂ`. -/
noncomputable def walkWind {G : SimpleGraph Grid} {v₀ : Grid} (w : G.Walk v₀ v₀) (z : ℂ) : ℝ :=
  (w.darts.map fun d => segAngle z (toC d.fst) (toC d.snd)).sum

/-- Drawing of a walk in `ℂ` (in rotated `(a, b)`-coordinates). -/
def walkDrawingC {G : SimpleGraph Grid} {u v : Grid} (w : G.Walk u v) : Set ℂ :=
  ⋃ d ∈ w.darts, segment ℝ (toC d.fst) (toC d.snd)

/-- Clean version for closed walks: `walkWind w z` is always an integer multiple of `2π`. -/
lemma walkWind_mem_two_pi_int {G : SimpleGraph Grid} {v₀ : Grid} (w : G.Walk v₀ v₀) {z : ℂ}
    (hz : z ∉ walkDrawingC w) :
    ∃ k : ℤ, walkWind w z = (k : ℝ) * (2 * Real.pi) := by
  have hexp_walk : ∀ {a b : Grid} (p : G.Walk a b), z ∉ walkDrawingC p →
      (toC a ≠ z → toC b ≠ z →
        Complex.exp (((p.darts.map fun d => segAngle z (toC d.fst) (toC d.snd)).sum : ℝ) * Complex.I) =
          ((toC b - z) / (toC a - z)) / (‖(toC b - z) / (toC a - z)‖ : ℂ)) := by
    intro a b p
    induction p with
    | nil =>
      intro _ ha _
      have hne : toC _ - z ≠ 0 := sub_ne_zero.mpr ha
      simp [div_self hne]
    | @cons a b c hadj p' ih =>
      intro hnot ha hc
      have hseg : z ∉ segment ℝ (toC a) (toC b) := fun h =>
        hnot (Set.mem_iUnion₂.mpr ⟨⟨(a, b), hadj⟩, by simp, h⟩)
      have hb : toC b ≠ z := fun h => hseg (h ▸ right_mem_segment ℝ (toC a) (toC b))
      have hnot' : z ∉ walkDrawingC p' := fun h => by
        rw [walkDrawingC, Set.mem_iUnion₂] at h
        rcases h with ⟨d, hd, hzd⟩
        exact hnot (Set.mem_iUnion₂.mpr ⟨d, by simp [hd], hzd⟩)
      simp only [SimpleGraph.Walk.darts_cons, List.map_cons, List.sum_cons, Complex.ofReal_add,
        add_mul, Complex.exp_add]
      rw [exp_segAngle_mul_I ha hb, ih hnot' hb hc]
      have hb' : toC b - z ≠ 0 := sub_ne_zero.mpr hb
      have h1 : ((toC b - z) / (toC a - z)) * ((toC c - z) / (toC b - z)) =
          (toC c - z) / (toC a - z) := by
        rw [mul_comm, div_mul_div_cancel₀ hb']
      have h2 : (‖(toC b - z) / (toC a - z)‖ : ℂ) * (‖(toC c - z) / (toC b - z)‖ : ℂ) =
          (‖(toC c - z) / (toC a - z)‖ : ℂ) := by
        rw [← Complex.ofReal_mul, ← norm_mul, h1]
      rw [div_mul_div_comm, h1, h2]
  cases w with
  | nil =>
    exact ⟨0, by simp [walkWind]⟩
  | @cons _ b _ hadj p' =>
    have hseg : z ∉ segment ℝ (toC v₀) (toC b) := fun h =>
      hz (Set.mem_iUnion₂.mpr ⟨⟨(v₀, b), hadj⟩, by simp, h⟩)
    have hv₀ : toC v₀ ≠ z := fun h => hseg (h ▸ left_mem_segment ℝ (toC v₀) (toC b))
    have hexp := hexp_walk (.cons hadj p') hz hv₀ hv₀
    have hne : toC v₀ - z ≠ 0 := sub_ne_zero.mpr hv₀
    rw [div_self hne, norm_one, Complex.ofReal_one, div_one] at hexp
    rcases Complex.exp_eq_one_iff.mp hexp with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    have h1 : (walkWind (.cons hadj p') z : ℂ) = ((k : ℝ) * (2 * Real.pi) : ℂ) := by
      apply mul_right_cancel₀ hI
      simpa [walkWind, mul_assoc] using hk
    exact_mod_cast h1

lemma continuousOn_walkWind {G : SimpleGraph Grid} {v₀ : Grid} (w : G.Walk v₀ v₀) :
    ContinuousOn (walkWind w) (walkDrawingC w)ᶜ := by
  intro z hz
  have hnot : ∀ d ∈ w.darts, z ∉ segment ℝ (toC d.fst) (toC d.snd) := fun d hd h =>
    hz (Set.mem_biUnion hd h)
  have hL : ∀ (L : List G.Dart),
      (∀ d ∈ L, z ∉ segment ℝ (toC d.fst) (toC d.snd)) →
      ContinuousAt (fun q => (L.map fun d => segAngle q (toC d.fst) (toC d.snd)).sum) z := by
    intro L
    induction L with
    | nil => intro _; exact continuousAt_const
    | cons d ds ih =>
      intro hds
      simp only [List.map_cons, List.sum_cons]
      exact (continuousAt_segAngle (hds d (by simp))).add
        (ih fun d' hd' => hds d' (by simp [hd']))
  exact (hL w.darts hnot).continuousWithinAt

/-- `walkWind w` is constant on any connected subset of `(walkDrawingC w)ᶜ`. -/
lemma walkWind_const_on_connected {G : SimpleGraph Grid} {v₀ : Grid} (w : G.Walk v₀ v₀)
    {S : Set ℂ} (hS : IsConnected S) (hsub : S ⊆ (walkDrawingC w)ᶜ) {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ S) (hz₂ : z₂ ∈ S) : walkWind w z₁ = walkWind w z₂ := by
  have hcont : ContinuousOn (walkWind w) S := (continuousOn_walkWind w).mono hsub
  have himg_conn : IsPreconnected (walkWind w '' S) := hS.isPreconnected.image _ hcont
  have hdisc : ∀ y ∈ walkWind w '' S, ∃ k : ℤ, y = (k : ℝ) * (2 * Real.pi) := by
    rintro _ ⟨z, hz, rfl⟩
    exact walkWind_mem_two_pi_int w (hsub hz)
  rcases hdisc _ ⟨z₁, hz₁, rfl⟩ with ⟨k₁, hk₁⟩
  set y₀ := walkWind w z₁
  let U : Set ℝ := Set.Ioo (y₀ - Real.pi) (y₀ + Real.pi)
  let V : Set ℝ := Set.Iio (y₀ - Real.pi) ∪ Set.Ioi (y₀ + Real.pi)
  have hU_open : IsOpen U := isOpen_Ioo
  have hV_open : IsOpen V := isOpen_Iio.union isOpen_Ioi
  have hcover : walkWind w '' S ⊆ U ∪ V := by
    intro y hy
    rcases hdisc y hy with ⟨k, rfl⟩
    by_cases hkeq : k = k₁
    · left
      subst hkeq
      exact ⟨by linarith [Real.pi_pos, hk₁], by linarith [Real.pi_pos, hk₁]⟩
    · right
      rcases lt_or_gt_of_ne hkeq with hlt | hgt
      · left
        have hk_le : (k : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast hlt
        change (k : ℝ) * (2 * Real.pi) < y₀ - Real.pi
        nlinarith [Real.pi_pos, hk₁]
      · right
        have hk_ge : (k₁ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hgt
        change y₀ + Real.pi < (k : ℝ) * (2 * Real.pi)
        nlinarith [Real.pi_pos, hk₁]
  have hdisj : Disjoint U V := by
    rw [Set.disjoint_left]
    rintro y ⟨h1, h2⟩ (h3 | h4)
    · rw [Set.mem_Iio] at h3; linarith
    · rw [Set.mem_Ioi] at h4; linarith
  have hneU : ((walkWind w '' S) ∩ U).Nonempty :=
    ⟨y₀, ⟨z₁, hz₁, rfl⟩, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩
  have hnotV : ¬ ((walkWind w '' S) ∩ V).Nonempty := by
    intro hneV
    rcases himg_conn U V hU_open hV_open hcover hneU hneV with ⟨y, _, hyU, hyV⟩
    exact Set.disjoint_left.mp hdisj hyU hyV
  have hy₂_in_U : walkWind w z₂ ∈ U := by
    rcases hcover ⟨z₂, hz₂, rfl⟩ with hU | hV
    · exact hU
    · exact absurd ⟨walkWind w z₂, ⟨z₂, hz₂, rfl⟩, hV⟩ hnotV
  rcases hdisc _ ⟨z₂, hz₂, rfl⟩ with ⟨k₂, hk₂⟩
  have hkeq : k₁ = k₂ := by
    rcases hy₂_in_U with ⟨h1, h2⟩
    have hlt1 : ((k₁ : ℝ) - (k₂ : ℝ)) * (2 * Real.pi) < Real.pi := by linarith
    have hlt2 : ((k₂ : ℝ) - (k₁ : ℝ)) * (2 * Real.pi) < Real.pi := by linarith
    have h1' : (k₁ : ℝ) - (k₂ : ℝ) < 1 / 2 := by nlinarith [Real.pi_pos]
    have h2' : (k₂ : ℝ) - (k₁ : ℝ) < 1 / 2 := by nlinarith [Real.pi_pos]
    have h1'' : (k₁ : ℝ) < (k₂ : ℝ) + 1 := by linarith
    have h2'' : (k₂ : ℝ) < (k₁ : ℝ) + 1 := by linarith
    have hi1 : k₁ < k₂ + 1 := by exact_mod_cast h1''
    have hi2 : k₂ < k₁ + 1 := by exact_mod_cast h2''
    omega
  rw [hk₁, hk₂, hkeq]

/-- Bound `|arg w| ≤ π * ‖w - 1‖` whenever `‖w - 1‖ ≤ 1/2`. -/
lemma abs_arg_le_of_norm_sub_one {w : ℂ} (hw : ‖w - 1‖ ≤ 1 / 2) :
    |Complex.arg w| ≤ Real.pi * ‖w - 1‖ := by
  have hre_ge : (1 / 2 : ℝ) ≤ w.re := by
    have h1 : |w.re - 1| ≤ ‖w - 1‖ := by
      simpa [Complex.sub_re, Complex.one_re] using Complex.abs_re_le_norm (w - 1)
    linarith [(abs_le.mp h1).1]
  have hnorm_ge : (1 / 2 : ℝ) ≤ ‖w‖ := le_trans hre_ge (Complex.re_le_norm w)
  have hne : w ≠ 0 := norm_pos_iff.mp (by linarith)
  have harg_bd : |w.arg| ≤ Real.pi / 2 := by
    have hcos : 0 < Real.cos w.arg := by
      rw [Complex.cos_arg hne]
      exact div_pos (by linarith) (by linarith)
    rw [abs_le]
    have hpi := Complex.neg_pi_lt_arg w
    have hpi' := Complex.arg_le_pi w
    constructor
    · by_contra hlt; push Not at hlt
      have : Real.cos w.arg ≤ 0 := by
        have h1 : Real.cos (-w.arg) ≤ 0 :=
          Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [Real.pi_pos])
        simpa [Real.cos_neg] using h1
      linarith
    · by_contra hlt; push Not at hlt
      have : Real.cos w.arg ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [hpi', Real.pi_pos])
      linarith
  have hsin_le : |Real.sin w.arg| ≤ 2 * ‖w - 1‖ := by
    rw [Complex.sin_arg, abs_div, abs_of_pos (by linarith : (0 : ℝ) < ‖w‖)]
    have him : |w.im| ≤ ‖w - 1‖ := by
      simpa [Complex.sub_im, Complex.one_im] using Complex.abs_im_le_norm (w - 1)
    calc |w.im| / ‖w‖ ≤ ‖w - 1‖ / (1 / 2) :=
          div_le_div₀ (norm_nonneg _) him (by norm_num) hnorm_ge
      _ = 2 * ‖w - 1‖ := by ring
  -- On `[0, π/2]`, `2/π * t ≤ sin t` (`Real.mul_le_sin`)
  have hlin : (2 / Real.pi) * |w.arg| ≤ Real.sin |w.arg| :=
    Real.mul_le_sin (abs_nonneg _) harg_bd
  have hsin_abs : Real.sin |w.arg| = |Real.sin w.arg| := by
    rcases le_or_gt 0 w.arg with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h
        (le_trans (le_of_eq (abs_of_nonneg h).symm |>.trans harg_bd) (by linarith [Real.pi_pos])))]
    · rw [abs_of_neg h, Real.sin_neg, abs_of_neg (Real.sin_neg_of_neg_of_neg_pi_lt h (Complex.neg_pi_lt_arg w))]
  rw [hsin_abs] at hlin
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have h2 : (2 / Real.pi) * |w.arg| ≤ 2 * ‖w - 1‖ := le_trans hlin hsin_le
  have h3 := mul_le_mul_of_nonneg_left h2 (div_nonneg hpi_pos.le (by norm_num : (0 : ℝ) ≤ 2))
  field_simp [hpi_pos.ne'] at h3 ⊢
  linarith

/-- For `‖z‖` sufficiently large, `walkWind w z = 0`. -/
lemma exists_bound_walkWind_eq_zero {G : SimpleGraph Grid} {v₀ : Grid} (w : G.Walk v₀ v₀) :
    ∃ M : ℝ, 0 < M ∧ ∀ z : ℂ, M < ‖z‖ → z ∉ walkDrawingC w ∧ walkWind w z = 0 := by
  -- Bound `R` on `‖toC v‖` for all vertices `v ∈ w.support`
  let R : ℝ := 1 + (w.support.map fun v => ‖toC v‖).foldr max 0
  have hR_pos : 0 < R := by
    have hfold : ∀ L : List Grid, 0 ≤ (L.map fun v => ‖toC v‖).foldr max 0 := fun L => by
      induction L with
      | nil => simp
      | cons a l ih => simp [le_max_of_le_right ih]
    linarith [hfold w.support]
  have hR_ge : ∀ v ∈ w.support, ‖toC v‖ ≤ R := by
    have hfold : ∀ (L : List Grid) (v : Grid), v ∈ L →
        ‖toC v‖ ≤ (L.map fun u => ‖toC u‖).foldr max 0 := fun L => by
      induction L with
      | nil => intro v hv; cases hv
      | cons a l ih =>
        intro v hv
        simp only [List.map_cons, List.foldr_cons]
        rcases List.mem_cons.mp hv with rfl | hl
        · exact le_max_left _ _
        · exact le_max_of_le_right (ih v hl)
    intro v hv
    linarith [hfold w.support v hv]
  let M : ℝ := R + 4 * ((w.length : ℝ) + 1) * R + 1
  refine ⟨M, by positivity, fun z hz => ?_⟩
  have hnot : z ∉ walkDrawingC w := by
    intro hmem
    rw [walkDrawingC, Set.mem_iUnion₂] at hmem
    rcases hmem with ⟨d, hd, hzd⟩
    rcases hzd with ⟨a, b, ha, hb, hab, rfl⟩
    have hf : ‖toC d.fst‖ ≤ R := hR_ge d.fst (w.dart_fst_mem_support_of_mem_darts hd)
    have hs : ‖toC d.snd‖ ≤ R := hR_ge d.snd (w.dart_snd_mem_support_of_mem_darts hd)
    have hnorm : ‖a • toC d.fst + b • toC d.snd‖ ≤ R := by
      calc ‖a • toC d.fst + b • toC d.snd‖
          ≤ ‖a • toC d.fst‖ + ‖b • toC d.snd‖ := norm_add_le _ _
        _ = a * ‖toC d.fst‖ + b * ‖toC d.snd‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        _ ≤ a * R + b * R := add_le_add (mul_le_mul_of_nonneg_left hf ha) (mul_le_mul_of_nonneg_left hs hb)
        _ = R := by rw [← add_mul, hab, one_mul]
    have hRM : R < M := by dsimp [M]; nlinarith
    linarith
  refine ⟨hnot, ?_⟩
  rcases walkWind_mem_two_pi_int w hnot with ⟨k, hk⟩
  -- Bound `|walkWind w z| < 2π`
  have habs_lt : |walkWind w z| < 2 * Real.pi := by
    have hdart_bd : ∀ d ∈ w.darts, |segAngle z (toC d.fst) (toC d.snd)| ≤
        Real.pi / (2 * ((w.length : ℝ) + 1)) := by
      intro d hd
      have hf : ‖toC d.fst‖ ≤ R := hR_ge d.fst (w.dart_fst_mem_support_of_mem_darts hd)
      have hs : ‖toC d.snd‖ ≤ R := hR_ge d.snd (w.dart_snd_mem_support_of_mem_darts hd)
      have hden : 4 * ((w.length : ℝ) + 1) * R < ‖toC d.fst - z‖ := by
        have htri : ‖z‖ - ‖toC d.fst‖ ≤ ‖toC d.fst - z‖ := by
          rw [norm_sub_rev]; exact norm_sub_norm_le _ _
        dsimp [M] at hz
        linarith
      have hden_pos : 0 < ‖toC d.fst - z‖ := lt_of_le_of_lt (by positivity) hden
      have hnum : ‖toC d.snd - toC d.fst‖ ≤ 2 * R := by
        calc ‖toC d.snd - toC d.fst‖ ≤ ‖toC d.snd‖ + ‖toC d.fst‖ := norm_sub_le _ _
          _ ≤ R + R := add_le_add hs hf
          _ = 2 * R := by ring
      have hsub1 : (toC d.snd - z) / (toC d.fst - z) - 1 =
          (toC d.snd - toC d.fst) / (toC d.fst - z) := by
        have hne : toC d.fst - z ≠ 0 := norm_pos_iff.mp hden_pos
        field_simp [hne]; ring
      have hnorm1 : ‖(toC d.snd - z) / (toC d.fst - z) - 1‖ ≤ 1 / (2 * ((w.length : ℝ) + 1)) := by
        rw [hsub1, norm_div]
        have hLpos : (0 : ℝ) < 2 * ((w.length : ℝ) + 1) := by positivity
        rw [div_le_div_iff₀ hden_pos hLpos]
        nlinarith
      have hle_half : ‖(toC d.snd - z) / (toC d.fst - z) - 1‖ ≤ 1 / 2 :=
        le_trans hnorm1 (by
          rw [one_div, one_div, inv_le_inv₀ (by positivity) (by norm_num)]
          linarith [Nat.cast_nonneg (α := ℝ) w.length])
      calc |segAngle z (toC d.fst) (toC d.snd)|
          ≤ Real.pi * ‖(toC d.snd - z) / (toC d.fst - z) - 1‖ := abs_arg_le_of_norm_sub_one hle_half
        _ ≤ Real.pi * (1 / (2 * ((w.length : ℝ) + 1))) := mul_le_mul_of_nonneg_left hnorm1 Real.pi_pos.le
        _ = Real.pi / (2 * ((w.length : ℝ) + 1)) := by ring
    have hsum_le : ∀ (L : List G.Dart),
        (∀ d ∈ L, |segAngle z (toC d.fst) (toC d.snd)| ≤ Real.pi / (2 * ((w.length : ℝ) + 1))) →
        |(L.map fun d => segAngle z (toC d.fst) (toC d.snd)).sum| ≤
          (L.length : ℝ) * (Real.pi / (2 * ((w.length : ℝ) + 1))) := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons d ds ih =>
        intro hL
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        calc |segAngle z (toC d.fst) (toC d.snd) + (ds.map fun d => segAngle z (toC d.fst) (toC d.snd)).sum|
            ≤ |segAngle z (toC d.fst) (toC d.snd)| +
                |(ds.map fun d => segAngle z (toC d.fst) (toC d.snd)).sum| := abs_add_le _ _
          _ ≤ Real.pi / (2 * ((w.length : ℝ) + 1)) +
                (ds.length : ℝ) * (Real.pi / (2 * ((w.length : ℝ) + 1))) :=
              add_le_add (hL d (by simp)) (ih fun d' hd' => hL d' (by simp [hd']))
          _ = ((ds.length : ℝ) + 1) * (Real.pi / (2 * ((w.length : ℝ) + 1))) := by ring
    have h1 := hsum_le w.darts hdart_bd
    rw [SimpleGraph.Walk.length_darts] at h1
    have hlt : (w.length : ℝ) * (Real.pi / (2 * ((w.length : ℝ) + 1))) < Real.pi / 2 := by
      have hLpos : (0 : ℝ) < (w.length : ℝ) + 1 := by positivity
      have hpi : 0 < Real.pi := Real.pi_pos
      rw [show (w.length : ℝ) * (Real.pi / (2 * ((w.length : ℝ) + 1))) =
        ((w.length : ℝ) / ((w.length : ℝ) + 1)) * (Real.pi / 2) by field_simp [hLpos.ne']]
      have hfrac : (w.length : ℝ) / ((w.length : ℝ) + 1) < 1 := (div_lt_one hLpos).mpr (by linarith)
      nlinarith
    calc |walkWind w z| ≤ (w.length : ℝ) * (Real.pi / (2 * ((w.length : ℝ) + 1))) := h1
      _ < Real.pi / 2 := hlt
      _ < 2 * Real.pi := by linarith [Real.pi_pos]
  rw [hk, abs_mul, abs_of_pos (by linarith [Real.pi_pos] : (0 : ℝ) < 2 * Real.pi)] at habs_lt
  have hk_lt : |(k : ℝ)| < 1 := by nlinarith [Real.pi_pos]
  have hk0 : k = 0 := by
    have h1 : |k| < 1 := by exact_mod_cast hk_lt
    rw [abs_lt] at h1
    omega
  rw [hk, hk0]; simp

/-- If `z₀ ∉ walkDrawingC w` and `walkWind w z₀ ≠ 0`, then `connectedComponentIn (walkDrawingC w)ᶜ z₀` is bounded. -/
lemma isBounded_connectedComponentIn_of_walkWind_ne_zero {G : SimpleGraph Grid} {v₀ : Grid}
    (w : G.Walk v₀ v₀) {z₀ : ℂ} (hz₀ : z₀ ∉ walkDrawingC w) (hne : walkWind w z₀ ≠ 0) :
    Bornology.IsBounded (connectedComponentIn (walkDrawingC w)ᶜ z₀) := by
  rcases exists_bound_walkWind_eq_zero w with ⟨M, _, hM⟩
  refine Metric.isBounded_closedBall (x := (0 : ℂ)) (r := M) |>.subset ?_
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt
  push Not at hgt
  have hconn : IsConnected (connectedComponentIn (walkDrawingC w)ᶜ z₀) :=
    isConnected_connectedComponentIn_iff.mpr hz₀
  have hsub : connectedComponentIn (walkDrawingC w)ᶜ z₀ ⊆ (walkDrawingC w)ᶜ :=
    connectedComponentIn_subset _ _
  have heq := walkWind_const_on_connected w hconn hsub
    (mem_connectedComponentIn hz₀) hz
  rw [(hM z hgt).2] at heq
  exact hne heq

/-! #### Single-square winding, boundary darts `bdyDarts`, Eulerian cycle peeling -/

lemma arg_lt_pi_div_two_of_re_pos {w : ℂ} (hw : 0 < w.re) :
    -Real.pi / 2 < w.arg ∧ w.arg < Real.pi / 2 := by
  have hne : w ≠ 0 := fun h => by rw [h] at hw; simp at hw
  have hcos : 0 < Real.cos w.arg := by
    rw [Complex.cos_arg hne]
    exact div_pos hw (norm_pos_iff.mpr hne)
  have h1 := Complex.neg_pi_lt_arg w
  have h2 := Complex.arg_le_pi w
  constructor
  · by_contra hle; push Not at hle
    have : Real.cos (-w.arg) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [Real.pi_pos])
    rw [Real.cos_neg] at this; linarith
  · by_contra hle; push Not at hle
    have : Real.cos w.arg ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [h2, Real.pi_pos])
    linarith

lemma segAngle_eq_arg_sub_of_re_pos {z u v c : ℂ} (hc : c ≠ 0)
    (hu : 0 < (c * (u - z)).re) (hv : 0 < (c * (v - z)).re) :
    segAngle z u v = (c * (v - z)).arg - (c * (u - z)).arg := by
  have hu0 : c * (u - z) ≠ 0 := fun h => by rw [h] at hu; simp at hu
  have hv0 : c * (v - z) ≠ 0 := fun h => by rw [h] at hv; simp at hv
  have hdiv : (v - z) / (u - z) = (c * (v - z)) * (c * (u - z))⁻¹ := by
    rw [← div_eq_mul_inv, mul_div_mul_left _ _ hc]
  have harg_u := arg_lt_pi_div_two_of_re_pos hu
  have harg_v := arg_lt_pi_div_two_of_re_pos hv
  have hne_pi : (c * (u - z)).arg ≠ Real.pi := by linarith [Real.pi_pos]
  have hinv_arg : ((c * (u - z))⁻¹).arg = -(c * (u - z)).arg := by
    rw [Complex.arg_inv]; simp [hne_pi]
  rw [segAngle, hdiv, Complex.arg_mul hv0 (inv_ne_zero hu0)]
  · rw [hinv_arg]; ring
  · rw [hinv_arg]; constructor <;> linarith

lemma segAngle_pos_of_im_pos {z u v : ℂ} (him : 0 < ((v - z) / (u - z)).im) :
    0 < segAngle z u v := by
  rw [segAngle]
  have hne : (v - z) / (u - z) ≠ 0 := fun h => by rw [h] at him; simp at him
  have hsin : 0 < Real.sin ((v - z) / (u - z)).arg := by
    rw [Complex.sin_arg]
    exact div_pos him (norm_pos_iff.mpr hne)
  by_contra hle; push Not at hle
  have hneg_pi := Complex.neg_pi_lt_arg ((v - z) / (u - z))
  have hsin_le : Real.sin ((v - z) / (u - z)).arg ≤ 0 := by
    rcases eq_or_lt_of_le hle with h0 | hlt
    · rw [h0, Real.sin_zero]
    · exact (Real.sin_neg_of_neg_of_neg_pi_lt hlt hneg_pi).le
  linarith

/-- The 4 counterclockwise directed boundary edges of unit square face `f = (a, b)`. -/
def faceEdges (f : Grid) : List (Grid × Grid) :=
  [(f, (f.1 + 1, f.2)),
   ((f.1 + 1, f.2), (f.1 + 1, f.2 + 1)),
   ((f.1 + 1, f.2 + 1), (f.1, f.2 + 1)),
   ((f.1, f.2 + 1), f)]

def faceEdgesFinset (f : Grid) : Finset (Grid × Grid) :=
  {(f, (f.1 + 1, f.2)),
   ((f.1 + 1, f.2), (f.1 + 1, f.2 + 1)),
   ((f.1 + 1, f.2 + 1), (f.1, f.2 + 1)),
   ((f.1, f.2 + 1), f)}

lemma mem_faceEdgesFinset {f : Grid} {d : Grid × Grid} :
    d ∈ faceEdgesFinset f ↔
      d = (f, (f.1 + 1, f.2)) ∨
      d = ((f.1 + 1, f.2), (f.1 + 1, f.2 + 1)) ∨
      d = ((f.1 + 1, f.2 + 1), (f.1, f.2 + 1)) ∨
      d = ((f.1, f.2 + 1), f) := by
  simp [faceEdgesFinset]

lemma sum_faceEdgesFinset (f : Grid) (g : Grid × Grid → ℝ) :
    ∑ d ∈ faceEdgesFinset f, g d =
      g (f, (f.1 + 1, f.2)) +
      g ((f.1 + 1, f.2), (f.1 + 1, f.2 + 1)) +
      g ((f.1 + 1, f.2 + 1), (f.1, f.2 + 1)) +
      g ((f.1, f.2 + 1), f) := by
  have h1 : (f, (f.1 + 1, f.2)) ∉ ({((f.1 + 1, f.2), (f.1 + 1, f.2 + 1)),
      ((f.1 + 1, f.2 + 1), (f.1, f.2 + 1)), ((f.1, f.2 + 1), f)} : Finset (Grid × Grid)) := by
    simp [Prod.ext_iff]
  have h2 : ((f.1 + 1, f.2), (f.1 + 1, f.2 + 1)) ∉ ({((f.1 + 1, f.2 + 1), (f.1, f.2 + 1)),
      ((f.1, f.2 + 1), f)} : Finset (Grid × Grid)) := by
    simp [Prod.ext_iff]
  have h3 : ((f.1 + 1, f.2 + 1), (f.1, f.2 + 1)) ∉ ({((f.1, f.2 + 1), f)} : Finset (Grid × Grid)) := by
    simp [Prod.ext_iff]
  unfold faceEdgesFinset
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton]
  ring

noncomputable def faceWind (z : ℂ) (f : Grid) : ℝ :=
  ∑ d ∈ faceEdgesFinset f, segAngle z (toC d.1) (toC d.2)

/-- Each directed unit edge uniquely determines the face to its left. -/
lemma faceEdgesFinset_disjoint {f₁ f₂ : Grid} (hne : f₁ ≠ f₂) :
    Disjoint (faceEdgesFinset f₁) (faceEdgesFinset f₂) := by
  rw [Finset.disjoint_left]
  intro d hd₁ hd₂
  rw [mem_faceEdgesFinset] at hd₁ hd₂
  rcases f₁ with ⟨a₁, b₁⟩; rcases f₂ with ⟨a₂, b₂⟩
  rcases hd₁ with rfl | rfl | rfl | rfl <;>
    rcases hd₂ with h | h | h | h <;>
    simp only [Prod.mk.injEq] at h <;>
    exact hne (by ext <;> omega)

lemma faceWind_eq_zero_of_outside {z : ℂ} {f : Grid}
    (hout : z.re < (f.1 : ℝ) ∨ (f.1 : ℝ) + 1 < z.re ∨ z.im < (f.2 : ℝ) ∨ (f.2 : ℝ) + 1 < z.im) :
    faceWind z f = 0 := by
  unfold faceWind
  rw [sum_faceEdgesFinset]
  have htel : ∀ c : ℂ, c ≠ 0 →
      0 < (c * (toC f - z)).re →
      0 < (c * (toC (f.1 + 1, f.2) - z)).re →
      0 < (c * (toC (f.1 + 1, f.2 + 1) - z)).re →
      0 < (c * (toC (f.1, f.2 + 1) - z)).re →
      segAngle z (toC f) (toC (f.1 + 1, f.2)) +
      segAngle z (toC (f.1 + 1, f.2)) (toC (f.1 + 1, f.2 + 1)) +
      segAngle z (toC (f.1 + 1, f.2 + 1)) (toC (f.1, f.2 + 1)) +
      segAngle z (toC (f.1, f.2 + 1)) (toC f) = 0 := by
    intro c hc h1 h2 h3 h4
    rw [segAngle_eq_arg_sub_of_re_pos hc h1 h2,
      segAngle_eq_arg_sub_of_re_pos hc h2 h3,
      segAngle_eq_arg_sub_of_re_pos hc h3 h4,
      segAngle_eq_arg_sub_of_re_pos hc h4 h1]
    ring
  rcases hout with h | h | h | h
  · exact htel 1 one_ne_zero (by simp [toC]; linarith) (by simp [toC]; linarith)
      (by simp [toC]; linarith) (by simp [toC]; linarith)
  · exact htel (-1) (by norm_num) (by simp [toC]; linarith) (by simp [toC]; linarith)
      (by simp [toC]; linarith) (by simp [toC]; linarith)
  · exact htel (-Complex.I) (by simp) (by simp [toC]; linarith) (by simp [toC]; linarith)
      (by simp [toC]; linarith) (by simp [toC]; linarith)
  · exact htel Complex.I Complex.I_ne_zero (by simp [toC]; linarith) (by simp [toC]; linarith)
      (by simp [toC]; linarith) (by simp [toC]; linarith)

lemma div_im_pos_of_cross_pos {u v : ℂ} (hcross : 0 < u.re * v.im - u.im * v.re) :
    0 < (v / u).im := by
  have hu : u ≠ 0 := fun h => by rw [h] at hcross; simp at hcross
  rw [Complex.div_im]
  have hns : 0 < Complex.normSq u := Complex.normSq_pos.mpr hu
  rw [← sub_div]
  exact div_pos (by linarith) hns

lemma faceWind_pos_of_inside {z : ℂ} {f : Grid}
    (hx1 : (f.1 : ℝ) < z.re) (hx2 : z.re < (f.1 : ℝ) + 1)
    (hy1 : (f.2 : ℝ) < z.im) (hy2 : z.im < (f.2 : ℝ) + 1) :
    0 < faceWind z f := by
  unfold faceWind
  rw [sum_faceEdgesFinset]
  have h1 : 0 < segAngle z (toC f) (toC (f.1 + 1, f.2)) :=
    segAngle_pos_of_im_pos (div_im_pos_of_cross_pos (by simp [toC]; nlinarith))
  have h2 : 0 < segAngle z (toC (f.1 + 1, f.2)) (toC (f.1 + 1, f.2 + 1)) :=
    segAngle_pos_of_im_pos (div_im_pos_of_cross_pos (by simp [toC]; nlinarith))
  have h3 : 0 < segAngle z (toC (f.1 + 1, f.2 + 1)) (toC (f.1, f.2 + 1)) :=
    segAngle_pos_of_im_pos (div_im_pos_of_cross_pos (by simp [toC]; nlinarith))
  have h4 : 0 < segAngle z (toC (f.1, f.2 + 1)) (toC f) :=
    segAngle_pos_of_im_pos (div_im_pos_of_cross_pos (by simp [toC]; nlinarith))
  linarith

/-- Any grid segment avoids `z` when neither `z.re` nor `z.im` is an integer. -/
lemma not_mem_segment_of_nonint {z : ℂ} (hre : ∀ n : ℤ, z.re ≠ (n : ℝ))
    (him : ∀ n : ℤ, z.im ≠ (n : ℝ)) {u v : Grid} (haxis : u.1 = v.1 ∨ u.2 = v.2) :
    z ∉ segment ℝ (toC u) (toC v) := by
  rintro ⟨a, b, _, _, hab, hzv⟩
  rcases haxis with hx | hy
  · have := congrArg Complex.re hzv
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, toC, Complex.I_re, mul_zero, add_zero] at this
    rw [hx] at this
    have : z.re = (v.1 : ℝ) := by linear_combination -this + (v.1 : ℝ) * hab
    exact hre v.1 this
  · have := congrArg Complex.im hzv
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, toC, Complex.I_im, mul_one] at this
    rw [hy] at this
    have : z.im = (v.2 : ℝ) := by linear_combination -this + (v.2 : ℝ) * hab
    exact him v.2 this

/-- All directed edges of faces in `K`. -/
def allDarts (K : Finset Grid) : Finset (Grid × Grid) :=
  K.biUnion faceEdgesFinset

/-- Boundary directed edges of `K`: edges of faces in `K` whose opposite is not in `allDarts K`. -/
def bdyDarts (K : Finset Grid) : Finset (Grid × Grid) :=
  (allDarts K).filter fun d => (d.2, d.1) ∉ allDarts K

lemma bdyDarts_axis {K : Finset Grid} {d : Grid × Grid} (hd : d ∈ allDarts K) :
    d.1.1 = d.2.1 ∨ d.1.2 = d.2.2 := by
  rcases Finset.mem_biUnion.mp hd with ⟨f, _, hdf⟩
  rw [mem_faceEdgesFinset] at hdf
  rcases hdf with rfl | rfl | rfl | rfl <;> simp

lemma bdyDarts_no_opp {K : Finset Grid} {d : Grid × Grid} (hd : d ∈ bdyDarts K) :
    (d.2, d.1) ∉ bdyDarts K := by
  intro hopp
  rw [bdyDarts, Finset.mem_filter] at hd hopp
  exact hd.2 hopp.1

lemma sum_bdyDarts_segAngle (K : Finset Grid) {z : ℂ}
    (hre : ∀ n : ℤ, z.re ≠ (n : ℝ)) (him : ∀ n : ℤ, z.im ≠ (n : ℝ)) :
    ∑ d ∈ bdyDarts K, segAngle z (toC d.1) (toC d.2) = ∑ f ∈ K, faceWind z f := by
  have hsum_all : ∑ d ∈ allDarts K, segAngle z (toC d.1) (toC d.2) = ∑ f ∈ K, faceWind z f := by
    rw [allDarts, Finset.sum_biUnion (fun f₁ _ f₂ _ hne => faceEdgesFinset_disjoint hne)]
    rfl
  rw [← hsum_all]
  let intD : Finset (Grid × Grid) := (allDarts K).filter fun d => (d.2, d.1) ∈ allDarts K
  have hsplit := (Finset.sum_filter_add_sum_filter_not (allDarts K)
    (fun d => (d.2, d.1) ∈ allDarts K) (fun d => segAngle z (toC d.1) (toC d.2))).symm
  have hint_zero : ∑ d ∈ intD, segAngle z (toC d.1) (toC d.2) = 0 := by
    have hinv : ∑ d ∈ intD, segAngle z (toC d.1) (toC d.2) =
        ∑ d ∈ intD, segAngle z (toC d.2) (toC d.1) := by
      refine Finset.sum_bij (fun d _ => (d.2, d.1)) ?_ ?_ ?_ ?_
      · intro d hd
        rw [Finset.mem_filter] at hd ⊢
        exact ⟨hd.2, hd.1⟩
      · intro d₁ _ d₂ _ h
        exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro d hd
        refine ⟨(d.2, d.1), ?_, Prod.ext rfl rfl⟩
        rw [Finset.mem_filter] at hd ⊢
        exact ⟨hd.2, hd.1⟩
      · intro d _; rfl
    have hneg : ∑ d ∈ intD, segAngle z (toC d.2) (toC d.1) =
        -(∑ d ∈ intD, segAngle z (toC d.1) (toC d.2)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd_all : d ∈ allDarts K := (Finset.mem_filter.mp hd).1
      exact segAngle_swap (not_mem_segment_of_nonint hre him (bdyDarts_axis hd_all))
    linarith
  change ∑ d ∈ bdyDarts K, segAngle z (toC d.1) (toC d.2) =
    ∑ d ∈ allDarts K, segAngle z (toC d.1) (toC d.2)
  rw [hsplit]
  change ∑ d ∈ bdyDarts K, segAngle z (toC d.1) (toC d.2) =
    ∑ d ∈ intD, segAngle z (toC d.1) (toC d.2) +
    ∑ d ∈ bdyDarts K, segAngle z (toC d.1) (toC d.2)
  rw [hint_zero, zero_add]

lemma bdyDarts_balanced (K : Finset Grid) (v : Grid) :
    ((bdyDarts K).filter fun d => d.1 = v).card =
      ((bdyDarts K).filter fun d => d.2 = v).card := by
  suffices h : (∑ d ∈ bdyDarts K, ((if d.1 = v then (1 : ℤ) else 0) -
      if d.2 = v then 1 else 0)) = 0 by
    simp only [Finset.sum_sub_distrib, Finset.sum_boole] at h
    omega
  let g : Grid × Grid → ℤ := fun d => (if d.1 = v then 1 else 0) - (if d.2 = v then 1 else 0)
  have hface_zero : ∀ f : Grid, ∑ d ∈ faceEdgesFinset f, g d = 0 := by
    intro f
    have h1 : (f, (f.1 + 1, f.2)) ∉ ({((f.1 + 1, f.2), (f.1 + 1, f.2 + 1)),
        ((f.1 + 1, f.2 + 1), (f.1, f.2 + 1)), ((f.1, f.2 + 1), f)} : Finset (Grid × Grid)) := by
      simp [Prod.ext_iff]
    have h2 : ((f.1 + 1, f.2), (f.1 + 1, f.2 + 1)) ∉ ({((f.1 + 1, f.2 + 1), (f.1, f.2 + 1)),
        ((f.1, f.2 + 1), f)} : Finset (Grid × Grid)) := by
      simp [Prod.ext_iff]
    have h3 : ((f.1 + 1, f.2 + 1), (f.1, f.2 + 1)) ∉ ({((f.1, f.2 + 1), f)} : Finset (Grid × Grid)) := by
      simp [Prod.ext_iff]
    unfold faceEdgesFinset
    rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton]
    dsimp [g]; ring
  have hall_zero : ∑ d ∈ allDarts K, g d = 0 := by
    rw [allDarts, Finset.sum_biUnion (fun f₁ _ f₂ _ hne => faceEdgesFinset_disjoint hne)]
    simp [hface_zero]
  let intD : Finset (Grid × Grid) := (allDarts K).filter fun d => (d.2, d.1) ∈ allDarts K
  have hint_zero : ∑ d ∈ intD, g d = 0 := by
    have hinv : ∑ d ∈ intD, g d = ∑ d ∈ intD, g (d.2, d.1) := by
      refine Finset.sum_bij (fun d _ => (d.2, d.1))
        (fun d hd => by rw [Finset.mem_filter] at hd ⊢; exact ⟨hd.2, hd.1⟩)
        (fun d₁ _ d₂ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        (fun d hd => ⟨(d.2, d.1), by rw [Finset.mem_filter] at hd ⊢; exact ⟨hd.2, hd.1⟩, Prod.ext rfl rfl⟩)
        (fun _ _ => rfl)
    have hneg : ∑ d ∈ intD, g (d.2, d.1) = -(∑ d ∈ intD, g d) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      dsimp [g]; ring
    omega
  have hsplit := Finset.sum_filter_add_sum_filter_not (allDarts K)
    (fun d => (d.2, d.1) ∈ allDarts K) g
  change ∑ d ∈ intD, g d + ∑ d ∈ bdyDarts K, g d = ∑ d ∈ allDarts K, g d at hsplit
  rw [hint_zero, zero_add, hall_zero] at hsplit
  exact hsplit

/-- If `K` is closed under `dualGraph η` adjacency, every dart in `bdyDarts K` is open in `primalGraph η`. -/
lemma bdyDarts_adj_primal {η : Config} {K : Finset Grid}
    (hclosed : ∀ f ∈ K, ∀ f', (dualGraph η).Adj f f' → f' ∈ K)
    {d : Grid × Grid} (hd : d ∈ bdyDarts K) :
    (primalGraph η).Adj d.1 d.2 := by
  rw [bdyDarts, Finset.mem_filter] at hd
  rcases Finset.mem_biUnion.mp hd.1 with ⟨f, hfK, hdf⟩
  have hnot_face : ∀ f', (d.2, d.1) ∈ faceEdgesFinset f' → f' ∉ K := fun f' h1 h2 =>
    hd.2 (Finset.mem_biUnion.mpr ⟨f', h2, h1⟩)
  rw [mem_faceEdgesFinset] at hdf
  rcases f with ⟨a, b⟩
  rcases hdf with rfl | rfl | rfl | rfl
  · -- Bottom edge `(a,b) → (a+1,b)`: opposite face is `(a, b - 1)`
    have hf' : (a, b - 1) ∉ K := hnot_face (a, b - 1) (by
      rw [mem_faceEdgesFinset]; right; right; left; simp)
    have hnad : ¬ (dualGraph η).Adj (a, b) (a, b - 1) := fun had => hf' (hclosed _ hfK _ had)
    have hopen : η ((a, b), false) = true := by
      by_contra hne
      have hf0 : η ((a, b), false) = false := by cases h : η ((a, b), false) <;> simp_all
      apply hnad
      right; right; right
      refine ⟨by simp, ?_⟩
      simp [dualCfg, dualBond, hf0]
    exact Or.inl ⟨rfl, hopen⟩
  · -- Right edge `(a+1,b) → (a+1,b+1)`: opposite face is `(a + 1, b)`
    have hf' : (a + 1, b) ∉ K := hnot_face (a + 1, b) (by
      rw [mem_faceEdgesFinset]; right; right; right; simp)
    have hnad : ¬ (dualGraph η).Adj (a, b) (a + 1, b) := fun had => hf' (hclosed _ hfK _ had)
    have hopen : η ((a + 1, b), true) = true := by
      by_contra hne
      have hf0 : η ((a + 1, b), true) = false := by cases h : η ((a + 1, b), true) <;> simp_all
      apply hnad
      left
      refine ⟨rfl, ?_⟩
      simp [dualCfg, dualBond, hf0]
    exact Or.inr (Or.inr (Or.inl ⟨rfl, hopen⟩))
  · -- Top edge `(a+1,b+1) → (a,b+1)`: opposite face is `(a, b + 1)`
    have hf' : (a, b + 1) ∉ K := hnot_face (a, b + 1) (by
      rw [mem_faceEdgesFinset]; left; simp)
    have hnad : ¬ (dualGraph η).Adj (a, b) (a, b + 1) := fun had => hf' (hclosed _ hfK _ had)
    have hopen : η ((a, b + 1), false) = true := by
      by_contra hne
      have hf0 : η ((a, b + 1), false) = false := by cases h : η ((a, b + 1), false) <;> simp_all
      apply hnad
      right; right; left
      refine ⟨rfl, ?_⟩
      simp [dualCfg, dualBond, hf0]
    exact Or.inr (Or.inl ⟨rfl, hopen⟩)
  · -- Left edge `(a,b+1) → (a,b)`: opposite face is `(a - 1, b)`
    have hf' : (a - 1, b) ∉ K := hnot_face (a - 1, b) (by
      rw [mem_faceEdgesFinset]; right; left; simp)
    have hnad : ¬ (dualGraph η).Adj (a, b) (a - 1, b) := fun had => hf' (hclosed _ hfK _ had)
    have hopen : η ((a, b), true) = true := by
      by_contra hne
      have hf0 : η ((a, b), true) = false := by cases h : η ((a, b), true) <;> simp_all
      apply hnad
      right; left
      refine ⟨by simp, ?_⟩
      simp [dualCfg, dualBond, hf0]
    exact Or.inr (Or.inr (Or.inr ⟨rfl, hopen⟩))

/-- Extract a simple cycle from any nonempty balanced directed edge set with no opposite pairs. -/
lemma exists_cycle_in_balanced {G : SimpleGraph Grid} {D : Finset (Grid × Grid)}
    (hne : D.Nonempty) (hadj : ∀ d ∈ D, G.Adj d.1 d.2)
    (hno_opp : ∀ d ∈ D, (d.2, d.1) ∉ D)
    (hbal : ∀ v, (D.filter fun d => d.1 = v).card = (D.filter fun d => d.2 = v).card) :
    ∃ (v : Grid) (w : G.Walk v v), w.IsCycle ∧ ∀ d ∈ w.darts, (d.fst, d.snd) ∈ D := by
  classical
  -- Every vertex with an incoming dart in `D` has an outgoing dart in `D`
  have hout : ∀ u : Grid, (∃ d ∈ D, d.1 = u ∨ d.2 = u) → ∃ w : Grid, (u, w) ∈ D := by
    rintro u ⟨⟨d1, d2⟩, hd, rfl | rfl⟩
    · exact ⟨d2, hd⟩
    · have hpos : 0 < (D.filter fun e => e.2 = d2).card :=
        Finset.card_pos.mpr ⟨(d1, d2), Finset.mem_filter.mpr ⟨hd, rfl⟩⟩
      rw [← hbal d2] at hpos
      rcases Finset.card_pos.mp hpos with ⟨⟨e1, e2⟩, he⟩
      rw [Finset.mem_filter] at he
      rcases he with ⟨heD, rfl⟩
      exact ⟨e2, heD⟩
  rcases hne with ⟨d₀, hd₀⟩
  -- Build an infinite sequence `seq : ℕ → Grid` following darts of `D`
  have hstep : ∀ u : Grid, ∃ w : Grid, (∃ d ∈ D, d.1 = u ∨ d.2 = u) → (u, w) ∈ D := by
    intro u
    by_cases h : ∃ d ∈ D, d.1 = u ∨ d.2 = u
    · rcases hout u h with ⟨w, hw⟩; exact ⟨w, fun _ => hw⟩
    · exact ⟨u, fun h' => absurd h' h⟩
  choose nxt hnxt using hstep
  let seq : ℕ → Grid := fun n => Nat.rec d₀.1 (fun _ u => nxt u) n
  have hseq_dart : ∀ n : ℕ, (seq n, seq (n + 1)) ∈ D := by
    intro n
    induction n with
    | zero => exact hnxt d₀.1 ⟨d₀, hd₀, Or.inl rfl⟩
    | succ n ih => exact hnxt (seq (n + 1)) ⟨(seq n, seq (n + 1)), ih, Or.inr rfl⟩
  -- Every `seq n` lies in `D.image Prod.fst`, so there exist `i < j` with `seq i = seq j`
  have hrep : ∃ m : ℕ, 0 < m ∧ ∃ i : ℕ, seq i = seq (i + m) := by
    let V : Finset Grid := D.image Prod.fst
    have hmem : ∀ n, seq n ∈ V := fun n =>
      Finset.mem_image.mpr ⟨(seq n, seq (n + 1)), hseq_dart n, rfl⟩
    have hlt : V.card < (Finset.range (V.card + 1)).card := by simp
    rcases Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt (fun n _ => hmem n) with
      ⟨a, _, b, _, hab, heq⟩
    rcases lt_or_gt_of_ne hab with hlt' | hgt'
    · exact ⟨b - a, Nat.sub_pos_of_lt hlt', a, by rwa [Nat.add_sub_of_le hlt'.le]⟩
    · exact ⟨a - b, Nat.sub_pos_of_lt hgt', b, by rw [Nat.add_sub_of_le hgt'.le]; exact heq.symm⟩
  -- Pick minimal positive period `m`
  let m := @Nat.find (fun n => 0 < n ∧ ∃ i : ℕ, seq i = seq (i + n)) (Classical.decPred _) hrep
  have hm_spec : 0 < m ∧ ∃ i : ℕ, seq i = seq (i + m) :=
    @Nat.find_spec (fun n => 0 < n ∧ ∃ i : ℕ, seq i = seq (i + n)) (Classical.decPred _) hrep
  have hm_min : ∀ m' < m, ¬ (0 < m' ∧ ∃ i : ℕ, seq i = seq (i + m')) := fun m' hlt =>
    @Nat.find_min (fun n => 0 < n ∧ ∃ i : ℕ, seq i = seq (i + n)) (Classical.decPred _) hrep m' hlt
  rcases hm_spec.2 with ⟨i, hi⟩
  -- Vertices `seq (i + k)` for `0 ≤ k < m` are pairwise distinct
  have hdist : ∀ a b : ℕ, a < m → b < m → a ≠ b → seq (i + a) ≠ seq (i + b) := by
    intro a b ha hb hab heq
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact hm_min (b - a) (by omega) ⟨by omega, i + a, by
        rw [show i + a + (b - a) = i + b by omega]; exact heq⟩
    · exact hm_min (a - b) (by omega) ⟨by omega, i + b, by
        rw [show i + b + (a - b) = i + a by omega]; exact heq.symm⟩
  -- Build walk of length `k` from `seq a` to `seq (a + k)`
  let mkWalk : ∀ (a k : ℕ), G.Walk (seq a) (seq (a + k)) := fun a k =>
    Nat.rec (motive := fun k => G.Walk (seq a) (seq (a + k)))
      SimpleGraph.Walk.nil
      (fun k w => w.append (.cons (hadj _ (hseq_dart (a + k))) .nil)) k
  have hmk_supp : ∀ a k, (mkWalk a k).support = (List.range (k + 1)).map (fun t => seq (a + t)) := by
    intro a k
    induction k with
    | zero => simp [mkWalk]
    | succ k ih =>
      simp only [mkWalk, SimpleGraph.Walk.support_append, ih, SimpleGraph.Walk.support_cons,
        SimpleGraph.Walk.support_nil, List.tail_cons, List.range_succ, List.map_append,
        List.map_singleton, Nat.add_assoc]
  have hmk_darts : ∀ a k, (mkWalk a k).darts.map (fun d => (d.fst, d.snd)) =
      (List.range k).map (fun t => (seq (a + t), seq (a + t + 1))) := by
    intro a k
    induction k with
    | zero => simp [mkWalk]
    | succ k ih =>
      simp only [mkWalk, SimpleGraph.Walk.darts_append, List.map_append, ih,
        SimpleGraph.Walk.darts_cons, SimpleGraph.Walk.darts_nil, List.map_cons, List.map_nil,
        List.range_succ]
  have hmk_len : ∀ a k, (mkWalk a k).length = k := by
    intro a k
    induction k with
    | zero => simp [mkWalk]
    | succ k ih => simp [mkWalk, ih]
  let w0 : G.Walk (seq i) (seq (i + m)) := mkWalk i m
  let w : G.Walk (seq i) (seq i) := w0.copy rfl hi.symm
  refine ⟨seq i, w, ?_, ?_⟩
  · -- Prove `w.IsCycle`
    rw [SimpleGraph.Walk.isCycle_def]
    have hw_ne : w ≠ .nil := by
      intro hnil
      have := congrArg SimpleGraph.Walk.length hnil
      simp only [w, w0, SimpleGraph.Walk.length_copy, hmk_len, SimpleGraph.Walk.length_nil] at this
      omega
    have hw_supp : w.support = (List.range (m + 1)).map (fun t => seq (i + t)) := by
      simp [w, w0, hmk_supp]
    have hw_tail_nodup : w.support.tail.Nodup := by
      rw [hw_supp]
      have hrange : List.range (m + 1) = 0 :: (List.range m).map Nat.succ := by
        rw [List.range_succ_eq_map]
      rw [hrange, List.map_cons, List.tail_cons, List.map_map]
      rw [List.nodup_map_iff_inj_on List.nodup_range]
      intro a ha b hb heq
      rw [List.mem_range] at ha hb
      by_contra hne
      -- Both `a + 1, b + 1 ∈ {1, ..., m}`; if either is `m`, replace `seq (i + m)` by `seq (i + 0)`
      have h1 : ∀ t < m, seq (i + (t + 1)) = seq (i + ((t + 1) % m)) := by
        intro t ht
        rcases eq_or_lt_of_le (show t + 1 ≤ m by omega) with hEq | hLt
        · rw [hEq, Nat.mod_self, add_zero]; exact hi.symm
        · rw [Nat.mod_eq_of_lt hLt]
      have ha' := h1 a ha
      have hb' := h1 b hb
      have heq' : seq (i + ((a + 1) % m)) = seq (i + ((b + 1) % m)) := by
        simpa [Function.comp_apply, ha', hb'] using heq
      have hmod_ne : (a + 1) % m ≠ (b + 1) % m := by
        intro hmod
        rcases eq_or_lt_of_le (show a + 1 ≤ m by omega) with ha_m | ha_lt <;>
          rcases eq_or_lt_of_le (show b + 1 ≤ m by omega) with hb_m | hb_lt
        · omega
        · rw [ha_m, Nat.mod_self, Nat.mod_eq_of_lt hb_lt] at hmod; omega
        · rw [hb_m, Nat.mod_self, Nat.mod_eq_of_lt ha_lt] at hmod; omega
        · rw [Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at hmod; omega
      exact hdist _ _ (Nat.mod_lt _ hm_spec.1) (Nat.mod_lt _ hm_spec.1) hmod_ne heq'
    have hw_trail : w.IsTrail := by
      rw [SimpleGraph.Walk.isTrail_def, SimpleGraph.Walk.edges]
      have h1 : (w.darts.map fun d => d.edge) =
          (List.range m).map (fun t => s(seq (i + t), seq (i + t + 1))) := by
        have hdm : w.darts.map (fun d => (d.fst, d.snd)) =
            (List.range m).map (fun t => (seq (i + t), seq (i + t + 1))) := by
          simp [w, w0, hmk_darts]
        have := congrArg (List.map fun p : Grid × Grid => s(p.1, p.2)) hdm
        simpa [List.map_map, Function.comp_def, SimpleGraph.Dart.edge] using this
      rw [h1, List.nodup_map_iff_inj_on List.nodup_range]
      intro a ha b hb heq
      rw [List.mem_range] at ha hb
      by_contra hne
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact hdist a b ha hb hne h1
      · have hd1 : (seq (i + a), seq (i + a + 1)) ∈ D := hseq_dart (i + a)
        have hd2 : (seq (i + b), seq (i + b + 1)) ∈ D := hseq_dart (i + b)
        rw [h1, h2] at hd1
        exact hno_opp _ hd2 hd1
    exact ⟨hw_trail, hw_ne, hw_tail_nodup⟩
  · intro d hd
    have hdm : w.darts.map (fun d => (d.fst, d.snd)) =
        (List.range m).map (fun t => (seq (i + t), seq (i + t + 1))) := by
      simp [w, w0, hmk_darts]
    have hmem : (d.fst, d.snd) ∈ (List.range m).map (fun t => (seq (i + t), seq (i + t + 1))) := by
      rw [← hdm]; exact List.mem_map.mpr ⟨d, hd, rfl⟩
    rcases List.mem_map.mp hmem with ⟨t, _, ht⟩
    rw [← ht]
    exact hseq_dart (i + t)

/-- Peeling lemma: from any balanced directed edge set with nonzero weight sum, extract a simple cycle
    with nonzero weight sum. -/
lemma peel_cycle_of_balanced {G : SimpleGraph Grid} (φ : Grid × Grid → ℝ) :
    ∀ n : ℕ, ∀ D : Finset (Grid × Grid), D.card ≤ n →
      (∀ d ∈ D, G.Adj d.1 d.2) →
      (∀ d ∈ D, (d.2, d.1) ∉ D) →
      (∀ v, (D.filter fun d => d.1 = v).card = (D.filter fun d => d.2 = v).card) →
      (∑ d ∈ D, φ d) ≠ 0 →
      ∃ (v : Grid) (w : G.Walk v v), w.IsCycle ∧
        (∀ d ∈ w.darts, (d.fst, d.snd) ∈ D) ∧
        (w.darts.map fun d => φ (d.fst, d.snd)).sum ≠ 0 := by
  classical
  intro n
  induction n with
  | zero =>
    intro D hcard _ _ _ hne
    have hD0 : D = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    subst hD0; simp at hne
  | succ n ih =>
    intro D hcard hadj hno_opp hbal hne
    have hDne : D.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty.mp h] at hne
      simp at hne
    rcases exists_cycle_in_balanced hDne hadj hno_opp hbal with ⟨v, w, hcyc, hwD⟩
    by_cases hwφ : (w.darts.map fun d => φ (d.fst, d.snd)).sum ≠ 0
    · exact ⟨v, w, hcyc, hwD, hwφ⟩
    push Not at hwφ
    let L : List (Grid × Grid) := w.darts.map fun d => (d.fst, d.snd)
    have hL_nodup : L.Nodup := by
      have hdn : w.darts.Nodup := List.Nodup.of_map SimpleGraph.Dart.edge hcyc.isTrail.edges_nodup
      refine hdn.map ?_
      intro d₁ d₂ h
      cases d₁; cases d₂
      simp only [Prod.mk.injEq] at h
      exact SimpleGraph.Dart.ext _ _ (Prod.ext h.1 h.2)
    let E : Finset (Grid × Grid) := L.toFinset
    have hE_sub : E ⊆ D := by
      intro p hp
      rw [List.mem_toFinset] at hp
      rcases List.mem_map.mp hp with ⟨d, hd, rfl⟩
      exact hwD d hd
    have hE_ne : E.Nonempty := by
      have hwnil : w ≠ .nil := hcyc.ne_nil
      have hdn : w.darts ≠ [] := by
        intro h
        cases w with
        | nil => exact hwnil rfl
        | cons _ _ => simp at h
      rcases List.exists_mem_of_ne_nil w.darts hdn with ⟨d, hd⟩
      exact ⟨(d.fst, d.snd), List.mem_toFinset.mpr (List.mem_map.mpr ⟨d, hd, rfl⟩)⟩
    have hE_sum : ∑ p ∈ E, φ p = 0 := by
      rw [List.sum_toFinset _ hL_nodup]
      simpa [L, List.map_map, Function.comp_def] using hwφ
    -- `E` is balanced at every vertex `u` since `w` is a closed walk
    have hE_bal : ∀ u : Grid, (E.filter fun d => d.1 = u).card = (E.filter fun d => d.2 = u).card := by
      intro u
      suffices h : (∑ d ∈ E, ((if d.1 = u then (1 : ℤ) else 0) - if d.2 = u then 1 else 0)) = 0 by
        simp only [Finset.sum_sub_distrib, Finset.sum_boole] at h
        omega
      rw [List.sum_toFinset _ hL_nodup]
      have hwalk_bal : ∀ {a b : Grid} (p : G.Walk a b),
          ((p.darts.map fun d => (if d.fst = u then (1 : ℤ) else 0) - if d.snd = u then 1 else 0).sum) =
            (if a = u then (1 : ℤ) else 0) - (if b = u then 1 else 0) := by
        intro a b p
        induction p with
        | nil => simp
        | cons _ p' ih' => simp only [SimpleGraph.Walk.darts_cons, List.map_cons, List.sum_cons, ih']; ring
      have h1 := hwalk_bal w
      simp only [sub_self] at h1
      simpa [L, List.map_map, Function.comp_def] using h1
    let D' : Finset (Grid × Grid) := D \ E
    have hD'_card : D'.card ≤ n := by
      have h1 : D'.card + E.card = D.card := by
        rw [Finset.card_sdiff_add_card_eq_card hE_sub]
      have h2 : 1 ≤ E.card := Finset.one_le_card.mpr hE_ne
      omega
    have hD'_bal : ∀ u : Grid, (D'.filter fun d => d.1 = u).card = (D'.filter fun d => d.2 = u).card := by
      intro u
      have h1 : ((D'.filter fun d => d.1 = u).card : ℤ) + ((E.filter fun d => d.1 = u).card : ℤ) =
          ((D.filter fun d => d.1 = u).card : ℤ) := by
        have hdisj : Disjoint (D'.filter fun d => d.1 = u) (E.filter fun d => d.1 = u) :=
          Finset.disjoint_filter_filter Finset.sdiff_disjoint
        have hunion : (D'.filter fun d => d.1 = u) ∪ (E.filter fun d => d.1 = u) =
            D.filter fun d => d.1 = u := by
          rw [← Finset.filter_union, Finset.sdiff_union_of_subset hE_sub]
        exact_mod_cast (by rw [← Finset.card_union_of_disjoint hdisj, hunion])
      have h2 : ((D'.filter fun d => d.2 = u).card : ℤ) + ((E.filter fun d => d.2 = u).card : ℤ) =
          ((D.filter fun d => d.2 = u).card : ℤ) := by
        have hdisj : Disjoint (D'.filter fun d => d.2 = u) (E.filter fun d => d.2 = u) :=
          Finset.disjoint_filter_filter Finset.sdiff_disjoint
        have hunion : (D'.filter fun d => d.2 = u) ∪ (E.filter fun d => d.2 = u) =
            D.filter fun d => d.2 = u := by
          rw [← Finset.filter_union, Finset.sdiff_union_of_subset hE_sub]
        exact_mod_cast (by rw [← Finset.card_union_of_disjoint hdisj, hunion])
      have hb1 := hbal u
      have hb2 := hE_bal u
      omega
    have hD'_sum : ∑ d ∈ D', φ d ≠ 0 := by
      have hsum_eq : ∑ d ∈ D', φ d + ∑ d ∈ E, φ d = ∑ d ∈ D, φ d :=
        Finset.sum_sdiff hE_sub
      rw [hE_sum, add_zero] at hsum_eq
      rw [hsum_eq]; exact hne
    rcases ih D' hD'_card (fun d hd => hadj d (Finset.sdiff_subset hd))
      (fun d hd hopp => hno_opp d (Finset.sdiff_subset hd) (Finset.sdiff_subset hopp))
      hD'_bal hD'_sum with ⟨v', w', hcyc', hw'D', hw'φ⟩
    exact ⟨v', w', hcyc', fun d hd => Finset.sdiff_subset (hw'D' d hd), hw'φ⟩

/-- Linear homeomorphism between `ℂ` (rotated `(a, b)`-plane) and `ℝ × ℝ` (original `(x, y)`-plane):
    `(a, b) ↦ (a + b, a - b)`. -/
noncomputable def planeHomeo : ℂ ≃ₜ ℝ × ℝ where
  toFun z := (z.re + z.im, z.re - z.im)
  invFun p := ((p.1 + p.2) / 2 : ℝ) + (((p.1 - p.2) / 2 : ℝ) * Complex.I)
  left_inv z := by
    apply Complex.ext <;> simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
      Complex.add_im, Complex.mul_im, zero_add] <;> ring
  right_inv p := by
    ext <;> simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, zero_add] <;> ring
  continuous_toFun := (Complex.continuous_re.add Complex.continuous_im).prodMk
    (Complex.continuous_re.sub Complex.continuous_im)
  continuous_invFun :=
    (Complex.continuous_ofReal.comp ((continuous_fst.add continuous_snd).div_const 2)).add
    ((Complex.continuous_ofReal.comp ((continuous_fst.sub continuous_snd).div_const 2)).mul continuous_const)

lemma planeHomeo_toC (v : Grid) : planeHomeo (toC v) = toPlane (ev v) := by
  simp [planeHomeo, toC, toPlane, ev]

lemma planeHomeo_z0 : planeHomeo ((1 / 4 : ℝ) + (-1 / 4 : ℝ) * Complex.I) = target := by
  ext <;> simp [planeHomeo, target] <;> norm_num

lemma planeHomeo_segment (u v : ℂ) :
    planeHomeo '' segment ℝ u v = segment ℝ (planeHomeo u) (planeHomeo v) := by
  ext p
  constructor
  · rintro ⟨z, ⟨a, b, ha, hb, hab, rfl⟩, rfl⟩
    refine ⟨a, b, ha, hb, hab, ?_⟩
    ext <;> simp [planeHomeo, Complex.real_smul] <;> ring
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨a • u + b • v, ⟨a, b, ha, hb, hab, rfl⟩, ?_⟩
    ext <;> simp [planeHomeo, Complex.real_smul] <;> ring

/-- If the dual cluster of face `(0, -1)` in `dualGraph (toBond ω)` is finite, then `ω ∈ surroundingCycleEvent`. -/
lemma surroundingCycle_of_finite_dual_cluster (ω : Grid → Bool)
    (hfin : {f : Grid | (dualGraph (toBond ω)).Reachable (0, -1) f}.Finite) :
    ω ∈ surroundingCycleEvent := by
  classical
  let η := toBond ω
  let K : Finset Grid := hfin.toFinset
  have hf₀K : (0, -1) ∈ K := by
    rw [Set.Finite.mem_toFinset]
    exact SimpleGraph.Reachable.refl _
  have hclosed : ∀ f ∈ K, ∀ f', (dualGraph η).Adj f f' → f' ∈ K := by
    intro f hf f' hadj
    rw [Set.Finite.mem_toFinset] at hf ⊢
    exact hf.trans hadj.reachable
  let z₀ : ℂ := (1 / 4 : ℝ) + (-1 / 4 : ℝ) * Complex.I
  have hz₀_re : ∀ n : ℤ, z₀.re ≠ (n : ℝ) := by
    intro n h
    simp only [z₀, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero] at h
    have h4 : (1 : ℝ) = 4 * (n : ℝ) := by linarith
    have hi : (1 : ℤ) = 4 * n := by exact_mod_cast h4
    omega
  have hz₀_im : ∀ n : ℤ, z₀.im ≠ (n : ℝ) := by
    intro n h
    simp only [z₀, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add] at h
    have h4 : (-1 : ℝ) = 4 * (n : ℝ) := by linarith
    have hi : (-1 : ℤ) = 4 * n := by exact_mod_cast h4
    omega
  have hz₀_re_val : z₀.re = 1 / 4 := by simp [z₀]
  have hz₀_im_val : z₀.im = -1 / 4 := by simp [z₀]
  have hsum_pos : 0 < ∑ d ∈ bdyDarts K, segAngle z₀ (toC d.1) (toC d.2) := by
    rw [sum_bdyDarts_segAngle K hz₀_re hz₀_im]
    have hother : ∀ f ∈ K, f ≠ (0, -1) → faceWind z₀ f = 0 := by
      intro f _ hne
      apply faceWind_eq_zero_of_outside
      rw [hz₀_re_val, hz₀_im_val]
      rcases f with ⟨a, b⟩
      dsimp only
      by_cases ha1 : 1 ≤ a
      · left
        have h1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
        linarith
      · by_cases ha0 : a + 1 ≤ 0
        · right; left
          have h1 : (a : ℝ) + 1 ≤ 0 := by exact_mod_cast ha0
          linarith
        · have ha_eq : a = 0 := by omega
          by_cases hb0 : 0 ≤ b
          · right; right; left
            have h1 : (0 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb0
            linarith
          · by_cases hb2 : b + 1 ≤ -1
            · right; right; right
              have h1 : (b : ℝ) + 1 ≤ -1 := by exact_mod_cast hb2
              linarith
            · exact absurd (Prod.ext ha_eq (by omega : b = -1)) hne
    rw [Finset.sum_eq_single (0, -1) hother (fun h => absurd hf₀K h)]
    apply faceWind_pos_of_inside <;> simp [z₀] <;> norm_num
  rcases peel_cycle_of_balanced (G := primalGraph η) (fun d => segAngle z₀ (toC d.1) (toC d.2))
    (bdyDarts K).card (bdyDarts K) le_rfl
    (fun d hd => bdyDarts_adj_primal hclosed hd)
    (fun d hd => bdyDarts_no_opp hd)
    (fun v => bdyDarts_balanced K v)
    hsum_pos.ne' with ⟨v₀, w, hcyc, hwD, hwind⟩
  let φHom : primalGraph η →g coinGraph ω :=
    ⟨ev, fun h => primalAdj_to_coinGraph ω h⟩
  let w' : (coinGraph ω).Walk (ev v₀) (ev v₀) := w.map φHom
  have hw'_cyc : w'.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_def]
    refine ⟨?_, ?_, ?_⟩
    · rw [SimpleGraph.Walk.isTrail_def, SimpleGraph.Walk.edges_map]
      exact hcyc.isTrail.edges_nodup.map (Sym2.map.injective ev_injective)
    · intro hnil
      have hlen : w.length = 0 := by
        have := congrArg SimpleGraph.Walk.length hnil
        simpa [w'] using this
      cases w with
      | nil => exact hcyc.ne_nil rfl
      | cons _ _ => simp at hlen
    · rw [SimpleGraph.Walk.support_map, ← List.map_tail]
      exact hcyc.support_nodup.map ev_injective
  have hz₀_not : z₀ ∉ walkDrawingC w := by
    intro hmem
    rw [walkDrawingC, Set.mem_iUnion₂] at hmem
    rcases hmem with ⟨d, hd, hzd⟩
    exact not_mem_segment_of_nonint hz₀_re hz₀_im
      (bdyDarts_axis (Finset.mem_filter.mp (hwD d hd)).1) hzd
  have hdraw_eq : planeHomeo '' walkDrawingC w = drawing w' := by
    ext p
    simp only [Set.mem_image, walkDrawingC, drawing, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨z, ⟨d, hd, hzd⟩, rfl⟩
      refine ⟨φHom.mapDart d, ?_, ?_⟩
      · rw [SimpleGraph.Walk.darts_map]
        exact List.mem_map.mpr ⟨d, hd, rfl⟩
      · have hseg := planeHomeo_segment (toC d.fst) (toC d.snd)
        have hmem : planeHomeo z ∈ planeHomeo '' segment ℝ (toC d.fst) (toC d.snd) := ⟨z, hzd, rfl⟩
        rw [hseg, planeHomeo_toC, planeHomeo_toC] at hmem
        exact hmem
    · rintro ⟨d', hd', hp⟩
      rw [SimpleGraph.Walk.darts_map] at hd'
      rcases List.mem_map.mp hd' with ⟨d, hd, rfl⟩
      have hseg := planeHomeo_segment (toC d.fst) (toC d.snd)
      rw [planeHomeo_toC, planeHomeo_toC] at hseg
      have hp' : p ∈ segment ℝ (toPlane (ev d.fst)) (toPlane (ev d.snd)) := hp
      rw [← hseg] at hp'
      rcases hp' with ⟨z, hzd, rfl⟩
      exact ⟨z, ⟨d, hd, hzd⟩, rfl⟩
  have hbd_C : Bornology.IsBounded (connectedComponentIn (walkDrawingC w)ᶜ z₀) :=
    isBounded_connectedComponentIn_of_walkWind_ne_zero w hz₀_not hwind
  refine ⟨ev v₀, w', hw'_cyc, ?_, ?_⟩
  · intro hp
    rw [← hdraw_eq, ← planeHomeo_z0] at hp
    rcases hp with ⟨z, hz, heq⟩
    have hzz : z = z₀ := planeHomeo.injective heq
    rw [hzz] at hz
    exact hz₀_not hz
  · have hcomp_eq : connectedComponentIn (drawing w')ᶜ target =
        planeHomeo '' connectedComponentIn (walkDrawingC w)ᶜ z₀ := by
      rw [← hdraw_eq, ← planeHomeo_z0]
      have hcompl : (planeHomeo '' walkDrawingC w)ᶜ = planeHomeo '' (walkDrawingC w)ᶜ :=
        (Set.image_compl_eq planeHomeo.bijective).symm
      rw [hcompl]
      have hz₀_img : planeHomeo z₀ ∈ planeHomeo '' (walkDrawingC w)ᶜ := ⟨z₀, hz₀_not, rfl⟩
      ext y
      constructor
      · intro hy
        refine ⟨planeHomeo.symm y, ?_, planeHomeo.apply_symm_apply y⟩
        have hsub : planeHomeo.symm '' connectedComponentIn (planeHomeo '' (walkDrawingC w)ᶜ) (planeHomeo z₀) ⊆
            (walkDrawingC w)ᶜ := by
          rintro z ⟨x, hx, rfl⟩
          have hx' := connectedComponentIn_subset _ _ hx
          rcases hx' with ⟨u, hu, rfl⟩
          simpa using hu
        have hconn : IsConnected (planeHomeo.symm ''
            connectedComponentIn (planeHomeo '' (walkDrawingC w)ᶜ) (planeHomeo z₀)) :=
          (isConnected_connectedComponentIn_iff.mpr hz₀_img).image _
            planeHomeo.symm.continuous.continuousOn
        have hmem0 : z₀ ∈ planeHomeo.symm ''
            connectedComponentIn (planeHomeo '' (walkDrawingC w)ᶜ) (planeHomeo z₀) :=
          ⟨planeHomeo z₀, mem_connectedComponentIn hz₀_img, planeHomeo.symm_apply_apply z₀⟩
        exact hconn.isPreconnected.subset_connectedComponentIn hmem0 hsub ⟨y, hy, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        have hsub : planeHomeo '' connectedComponentIn (walkDrawingC w)ᶜ z₀ ⊆
            planeHomeo '' (walkDrawingC w)ᶜ :=
          Set.image_mono (connectedComponentIn_subset _ _)
        have hconn : IsConnected (planeHomeo '' connectedComponentIn (walkDrawingC w)ᶜ z₀) :=
          (isConnected_connectedComponentIn_iff.mpr hz₀_not).image _
            planeHomeo.continuous.continuousOn
        have hmem0 : planeHomeo z₀ ∈ planeHomeo '' connectedComponentIn (walkDrawingC w)ᶜ z₀ :=
          ⟨z₀, mem_connectedComponentIn hz₀_not, rfl⟩
        exact hconn.isPreconnected.subset_connectedComponentIn hmem0 hsub ⟨z, hz, rfl⟩
    rw [hcomp_eq]
    rcases hbd_C.subset_closedBall (0 : ℂ) with ⟨R, hR⟩
    refine Metric.isBounded_closedBall (x := ((0 : ℝ), (0 : ℝ))) (r := 2 * max R 0) |>.subset ?_
    rintro _ ⟨z, hz, rfl⟩
    have hzn : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hz
    have hre : |z.re| ≤ R := le_trans (Complex.abs_re_le_norm z) hzn
    have him : |z.im| ≤ R := le_trans (Complex.abs_im_le_norm z) hzn
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h0 : ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) := rfl
    rw [h0, sub_zero, Prod.norm_def]
    simp only [planeHomeo, Real.norm_eq_abs, max_le_iff]
    constructor
    · calc |z.re + z.im| ≤ |z.re| + |z.im| := abs_add_le _ _
        _ ≤ R + R := add_le_add hre him
        _ ≤ 2 * max R 0 := by linarith [le_max_left R 0]
    · calc |z.re - z.im| ≤ |z.re| + |z.im| := abs_sub _ _
        _ ≤ R + R := add_le_add hre him
        _ ≤ 2 * max R 0 := by linarith [le_max_left R 0]

/-! ### Part 3: Burton–Keane uniqueness of the infinite cluster (`nu (AtLeastKInf 2) = 0`) -/

noncomputable section

/-- The `[-R, R] × [-R, R]` integer box. -/
def boxVerts (R : ℕ) : Finset Grid :=
  Finset.Icc (-(R : ℤ)) (R : ℤ) ×ˢ Finset.Icc (-(R : ℤ)) (R : ℤ)

lemma mem_boxVerts {R : ℕ} {v : Grid} :
    v ∈ boxVerts R ↔ -(R : ℤ) ≤ v.1 ∧ v.1 ≤ (R : ℤ) ∧ -(R : ℤ) ≤ v.2 ∧ v.2 ≤ (R : ℤ) := by
  simp [boxVerts, and_assoc]

lemma mem_boxVerts_iff_max {R : ℕ} {v : Grid} :
    v ∈ boxVerts R ↔ max |v.1| |v.2| ≤ (R : ℤ) := by
  rw [mem_boxVerts, max_le_iff, abs_le, abs_le]
  tauto

lemma card_boxVerts (R : ℕ) : (boxVerts R).card = (2 * R + 1) ^ 2 := by
  simp only [boxVerts, Finset.card_product, Int.card_Icc]
  have h : ((R : ℤ) + 1 - -(R : ℤ)).toNat = 2 * R + 1 := by omega
  rw [h, sq]

/-- Boundary vertices of `boxVerts R`: `max |x| |y| = R`. -/
def bdyVerts (R : ℕ) : Finset Grid :=
  (boxVerts R).filter fun v => max |v.1| |v.2| = (R : ℤ)

lemma card_bdyVerts_le (R : ℕ) : (bdyVerts R).card ≤ 8 * R + 4 := by
  let I : Finset ℤ := Finset.Icc (-(R : ℤ)) (R : ℤ)
  have hI : I.card = 2 * R + 1 := by
    simp only [I, Int.card_Icc]; omega
  let S₁ : Finset Grid := I.image fun y => ((R : ℤ), y)
  let S₂ : Finset Grid := I.image fun y => (-(R : ℤ), y)
  let S₃ : Finset Grid := I.image fun x => (x, (R : ℤ))
  let S₄ : Finset Grid := I.image fun x => (x, -(R : ℤ))
  have hsub : bdyVerts R ⊆ (S₁ ∪ S₂) ∪ (S₃ ∪ S₄) := by
    intro ⟨a, b⟩ h
    rw [bdyVerts, Finset.mem_filter, mem_boxVerts] at h
    rcases h with ⟨⟨ha1, ha2, hb1, hb2⟩, hmax⟩
    have hcases : a = (R : ℤ) ∨ a = -(R : ℤ) ∨ b = (R : ℤ) ∨ b = -(R : ℤ) := by
      rcases max_choice |a| |b| with hm | hm <;> rw [hm] at hmax
      · rcases eq_or_eq_neg_of_abs_eq hmax with h1 | h1
        · exact Or.inl h1
        · exact Or.inr (Or.inl h1)
      · rcases eq_or_eq_neg_of_abs_eq hmax with h1 | h1
        · exact Or.inr (Or.inr (Or.inl h1))
        · exact Or.inr (Or.inr (Or.inr h1))
    simp only [Finset.mem_union, S₁, S₂, S₃, S₄, Finset.mem_image, I, Finset.mem_Icc]
    rcases hcases with rfl | rfl | rfl | rfl
    · left; left; exact ⟨b, ⟨hb1, hb2⟩, rfl⟩
    · left; right; exact ⟨b, ⟨hb1, hb2⟩, rfl⟩
    · right; left; exact ⟨a, ⟨ha1, ha2⟩, rfl⟩
    · right; right; exact ⟨a, ⟨ha1, ha2⟩, rfl⟩
  calc (bdyVerts R).card ≤ ((S₁ ∪ S₂) ∪ (S₃ ∪ S₄)).card := Finset.card_le_card hsub
    _ ≤ (S₁ ∪ S₂).card + (S₃ ∪ S₄).card := Finset.card_union_le _ _
    _ ≤ (S₁.card + S₂.card) + (S₃.card + S₄.card) :=
        add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)
    _ ≤ (I.card + I.card) + (I.card + I.card) := by
        gcongr <;> exact Finset.card_image_le
    _ = 8 * R + 4 := by omega

/-- A vertex `v` belongs to an infinite cluster of `primalGraph η`. -/
def InInf (η : Config) (v : Grid) : Prop :=
  ∀ R : ℕ, ∃ u : Grid, (R : ℤ) < max |u.1| |u.2| ∧ (primalGraph η).Reachable v u

lemma inInf_iff_infinite (η : Config) (v : Grid) :
    InInf η v ↔ {u : Grid | (primalGraph η).Reachable v u}.Infinite := by
  constructor
  · intro hinf hfin
    let S : Finset Grid := hfin.toFinset
    let R : ℕ := S.sup fun u => max u.1.natAbs u.2.natAbs
    rcases hinf R with ⟨u, huR, hreach⟩
    have huS : u ∈ S := (Set.Finite.mem_toFinset hfin).mpr hreach
    have hle : max u.1.natAbs u.2.natAbs ≤ R := Finset.le_sup (f := fun x : Grid => max x.1.natAbs x.2.natAbs) huS
    have h1 : |u.1| ≤ (R : ℤ) := by
      have : u.1.natAbs ≤ R := le_trans (le_max_left _ _) hle
      rw [abs_le]; omega
    have h2 : |u.2| ≤ (R : ℤ) := by
      have : u.2.natAbs ≤ R := le_trans (le_max_right _ _) hle
      rw [abs_le]; omega
    have : max |u.1| |u.2| ≤ (R : ℤ) := max_le h1 h2
    omega
  · intro hinf R
    by_contra h
    push Not at h
    have hsub : {u : Grid | (primalGraph η).Reachable v u} ⊆ (boxVerts R : Set Grid) := by
      intro u hu
      rw [Finset.mem_coe, mem_boxVerts_iff_max]
      by_contra hlt
      push Not at hlt
      exact h u hlt hu
    exact hinf ((boxVerts R).finite_toSet.subset hsub)

/-- Measurability of reachability in any graph whose edge predicates are measurable. -/
lemma measurableSet_reachable_of_adj {G : Config → SimpleGraph Grid}
    (hadj : ∀ u v : Grid, MeasurableSet {η | (G η).Adj u v}) (u v : Grid) :
    MeasurableSet {η | (G η).Reachable u v} := by
  let pathGood (L : List Grid) : Set Config :=
    {η | L.head? = some u ∧ L.getLast? = some v ∧
      ∀ i : Fin (L.length - 1), (G η).Adj L[i.1] L[i.1 + 1]}
  have hEq : {η | (G η).Reachable u v} = ⋃ L : List Grid, pathGood L := by
    ext η
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, pathGood]
    constructor
    · rintro ⟨w⟩
      refine ⟨w.support, ?_, ?_, ?_⟩
      · cases w <;> simp
      · induction w with
        | nil => simp
        | cons _ w' ih =>
          rw [SimpleGraph.Walk.support_cons]
          have hne : w'.support ≠ [] := SimpleGraph.Walk.support_ne_nil _
          cases hsupp : w'.support with
          | nil => exact absurd hsupp hne
          | cons a l =>
            rw [hsupp] at ih
            simpa [List.getLast?_cons_cons] using ih
      · intro ⟨i, hi⟩
        have hlen : w.support.length = w.length + 1 := SimpleGraph.Walk.length_support w
        have hi' : i < w.length := by omega
        have h := w.adj_getVert_succ hi'
        rwa [SimpleGraph.Walk.getVert_eq_support_getElem w (by omega),
          SimpleGraph.Walk.getVert_eq_support_getElem w (by omega)] at h
    · rintro ⟨L, hhead, hlast, hstep⟩
      have hbuild : ∀ (M : List Grid) (a b : Grid),
          M.head? = some a → M.getLast? = some b →
          (∀ i : Fin (M.length - 1), (G η).Adj M[i.1] M[i.1 + 1]) →
          (G η).Reachable a b := by
        intro M
        induction M with
        | nil => intro a b h; simp at h
        | cons x xs ih =>
          intro a b hh hl hs
          simp only [List.head?_cons, Option.some.injEq] at hh
          subst hh
          cases xs with
          | nil =>
            simp only [List.getLast?_singleton, Option.some.injEq] at hl
            subst hl; exact SimpleGraph.Reachable.refl _
          | cons y ys =>
            have hxy : (G η).Adj x y := hs ⟨0, by simp⟩
            have hlast' : (y :: ys).getLast? = some b := by simpa [List.getLast?_cons_cons] using hl
            have hrec := ih y b rfl hlast' (fun ⟨i, hi⟩ => hs ⟨i + 1, by simp at hi ⊢; omega⟩)
            exact hxy.reachable.trans hrec
      exact hbuild L u v hhead hlast hstep
  rw [hEq]
  refine MeasurableSet.iUnion fun L => ?_
  have h1 : MeasurableSet {η : Config | L.head? = some u} := MeasurableSet.const _
  have h2 : MeasurableSet {η : Config | L.getLast? = some v} := MeasurableSet.const _
  have h3 : MeasurableSet {η : Config | ∀ i : Fin (L.length - 1),
      (G η).Adj L[i.1] L[i.1 + 1]} := by
    have : {η : Config | ∀ i : Fin (L.length - 1),
        (G η).Adj L[i.1] L[i.1 + 1]} =
        ⋂ i : Fin (L.length - 1), {η : Config |
          (G η).Adj L[i.1] L[i.1 + 1]} := by
      ext η; simp
    rw [this]
    exact MeasurableSet.iInter fun i => hadj _ _
  exact h1.inter (h2.inter h3)

lemma measurableSet_primalAdj (u v : Grid) : MeasurableSet {η : Config | (primalGraph η).Adj u v} := by
  have hb : ∀ e : Bond, MeasurableSet {η : Config | η e = true} := fun e =>
    show MeasurableSet ((fun η : Config => η e) ⁻¹' {true}) from
      measurable_pi_apply e (MeasurableSet.singleton true)
  change MeasurableSet {η : Config |
    (v = (u.1 + 1, u.2) ∧ η (u, false) = true) ∨
    (u = (v.1 + 1, v.2) ∧ η (v, false) = true) ∨
    (v = (u.1, u.2 + 1) ∧ η (u, true) = true) ∨
    (u = (v.1, v.2 + 1) ∧ η (v, true) = true)}
  exact ((MeasurableSet.const _).inter (hb _)).union
    (((MeasurableSet.const _).inter (hb _)).union
      (((MeasurableSet.const _).inter (hb _)).union
        ((MeasurableSet.const _).inter (hb _))))

lemma measurableSet_InInf (v : Grid) : MeasurableSet {η : Config | InInf η v} := by
  have hEq : {η : Config | InInf η v} =
      ⋂ R : ℕ, ⋃ u : Grid, {η | (R : ℤ) < max |u.1| |u.2|} ∩ {η | (primalGraph η).Reachable v u} := by
    ext η; simp [InInf]
  rw [hEq]
  exact MeasurableSet.iInter fun R => MeasurableSet.iUnion fun u =>
    (MeasurableSet.const _).inter (measurableSet_reachable_of_adj measurableSet_primalAdj v u)

/-- Event that `primalGraph η` has at least `k` pairwise-disconnected infinite clusters. -/
def AtLeastKInf (k : ℕ) : Set Config :=
  {η | ∃ f : Fin k → Grid, (∀ i, InInf η (f i)) ∧
    ∀ i j, i ≠ j → ¬ (primalGraph η).Reachable (f i) (f j)}

lemma measurableSet_AtLeastKInf (k : ℕ) : MeasurableSet (AtLeastKInf k) := by
  have hEq : AtLeastKInf k =
      ⋃ f : Fin k → Grid, (⋂ i : Fin k, {η | InInf η (f i)}) ∩
        (⋂ i : Fin k, ⋂ j : Fin k, {η | i ≠ j → ¬ (primalGraph η).Reachable (f i) (f j)}) := by
    ext η; simp [AtLeastKInf]
  rw [hEq]
  refine MeasurableSet.iUnion fun f =>
    (MeasurableSet.iInter fun i => measurableSet_InInf (f i)).inter
      (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_)
  by_cases hij : i = j
  · subst hij; simp
  · have : {η : Config | i ≠ j → ¬ (primalGraph η).Reachable (f i) (f j)} =
        {η : Config | (primalGraph η).Reachable (f i) (f j)}ᶜ := by
      ext η; simp [hij]
    rw [this]
    exact (measurableSet_reachable_of_adj measurableSet_primalAdj (f i) (f j)).compl

lemma shift_primalAdj (d : Grid) (η : Config) (u v : Grid) :
    (primalGraph (shiftCfg d η)).Adj u v ↔
      (primalGraph η).Adj (u.1 + d.1, u.2 + d.2) (v.1 + d.1, v.2 + d.2) := by
  change primalAdj (shiftCfg d η) u v ↔ primalAdj η (u.1 + d.1, u.2 + d.2) (v.1 + d.1, v.2 + d.2)
  simp only [primalAdj, shiftCfg, shiftBond, Equiv.coe_fn_mk, Prod.ext_iff]
  constructor
  · rintro (⟨⟨h1, h2⟩, ho⟩ | ⟨⟨h1, h2⟩, ho⟩ | ⟨⟨h1, h2⟩, ho⟩ | ⟨⟨h1, h2⟩, ho⟩)
    · exact Or.inl ⟨⟨by omega, by omega⟩, ho⟩
    · exact Or.inr (Or.inl ⟨⟨by omega, by omega⟩, ho⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨⟨by omega, by omega⟩, ho⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨⟨by omega, by omega⟩, ho⟩))
  · rintro (⟨⟨h1, h2⟩, ho⟩ | ⟨⟨h1, h2⟩, ho⟩ | ⟨⟨h1, h2⟩, ho⟩ | ⟨⟨h1, h2⟩, ho⟩)
    · exact Or.inl ⟨⟨by omega, by omega⟩, ho⟩
    · exact Or.inr (Or.inl ⟨⟨by omega, by omega⟩, ho⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨⟨by omega, by omega⟩, ho⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨⟨by omega, by omega⟩, ho⟩))

lemma shift_reachable (d : Grid) (η : Config) (u v : Grid) :
    (primalGraph (shiftCfg d η)).Reachable u v ↔
      (primalGraph η).Reachable (u.1 + d.1, u.2 + d.2) (v.1 + d.1, v.2 + d.2) := by
  let φ : primalGraph (shiftCfg d η) ≃g primalGraph η :=
    { toFun := fun p => (p.1 + d.1, p.2 + d.2)
      invFun := fun p => (p.1 - d.1, p.2 - d.2)
      left_inv := fun ⟨a, b⟩ => by simp
      right_inv := fun ⟨a, b⟩ => by simp
      map_rel_iff' := fun {a b} => (shift_primalAdj d η a b).symm }
  constructor
  · rintro ⟨w⟩; exact ⟨w.map φ.toHom⟩
  · rintro ⟨w⟩
    exact ⟨(w.map φ.symm.toHom).copy (φ.left_inv u) (φ.left_inv v)⟩

lemma shift_InInf (d : Grid) (η : Config) (v : Grid) :
    InInf (shiftCfg d η) v ↔ InInf η (v.1 + d.1, v.2 + d.2) := by
  constructor
  · intro h R
    rcases h (R + d.1.natAbs + d.2.natAbs) with ⟨u, hu, hr⟩
    refine ⟨(u.1 + d.1, u.2 + d.2), ?_, (shift_reachable d η v u).mp hr⟩
    have hd1 : |d.1| ≤ (d.1.natAbs : ℤ) := by rw [abs_le]; omega
    have hd2 : |d.2| ≤ (d.2.natAbs : ℤ) := by rw [abs_le]; omega
    have h1 : |u.1| ≤ max |u.1 + d.1| |u.2 + d.2| + |d.1| + |d.2| := by
      have ha : |u.1| ≤ |u.1 + d.1| + |d.1| := by
        simpa [add_sub_cancel_right] using abs_sub (u.1 + d.1) d.1
      linarith [le_max_left |u.1 + d.1| |u.2 + d.2|, abs_nonneg d.2]
    have h2 : |u.2| ≤ max |u.1 + d.1| |u.2 + d.2| + |d.1| + |d.2| := by
      have ha : |u.2| ≤ |u.2 + d.2| + |d.2| := by
        simpa [add_sub_cancel_right] using abs_sub (u.2 + d.2) d.2
      linarith [le_max_right |u.1 + d.1| |u.2 + d.2|, abs_nonneg d.1]
    have hmax : max |u.1| |u.2| ≤ max |u.1 + d.1| |u.2 + d.2| + |d.1| + |d.2| := max_le h1 h2
    simp only [Nat.cast_add] at hu
    linarith
  · intro h R
    rcases h (R + d.1.natAbs + d.2.natAbs) with ⟨u, hu, hr⟩
    refine ⟨(u.1 - d.1, u.2 - d.2), ?_, (shift_reachable d η v (u.1 - d.1, u.2 - d.2)).mpr (by simpa using hr)⟩
    have hd1 : |d.1| ≤ (d.1.natAbs : ℤ) := by rw [abs_le]; omega
    have hd2 : |d.2| ≤ (d.2.natAbs : ℤ) := by rw [abs_le]; omega
    have h1 : |u.1| ≤ max |u.1 - d.1| |u.2 - d.2| + |d.1| + |d.2| := by
      have ha : |u.1| ≤ |u.1 - d.1| + |d.1| := by
        simpa [sub_add_cancel] using abs_add_le (u.1 - d.1) d.1
      linarith [le_max_left |u.1 - d.1| |u.2 - d.2|, abs_nonneg d.2]
    have h2 : |u.2| ≤ max |u.1 - d.1| |u.2 - d.2| + |d.1| + |d.2| := by
      have ha : |u.2| ≤ |u.2 - d.2| + |d.2| := by
        simpa [sub_add_cancel] using abs_add_le (u.2 - d.2) d.2
      linarith [le_max_right |u.1 - d.1| |u.2 - d.2|, abs_nonneg d.1]
    have hmax : max |u.1| |u.2| ≤ max |u.1 - d.1| |u.2 - d.2| + |d.1| + |d.2| := max_le h1 h2
    simp only [Nat.cast_add] at hu
    linarith

lemma shift_AtLeastKInf (d : Grid) (k : ℕ) :
    shiftCfg d ⁻¹' AtLeastKInf k = AtLeastKInf k := by
  ext η
  constructor
  · rintro ⟨f, hinf, hdisj⟩
    refine ⟨fun i => ((f i).1 + d.1, (f i).2 + d.2),
      fun i => (shift_InInf d η (f i)).mp (hinf i),
      fun i j hij hr => hdisj i j hij ((shift_reachable d η (f i) (f j)).mpr hr)⟩
  · rintro ⟨f, hinf, hdisj⟩
    refine ⟨fun i => ((f i).1 - d.1, (f i).2 - d.2),
      fun i => (shift_InInf d η _).mpr (by simpa using hinf i),
      fun i j hij hr => hdisj i j hij (by simpa using (shift_reachable d η _ _).mp hr)⟩

/-- All bonds with both endpoints in `boxVerts R`. -/
def boxBonds (R : ℕ) : Finset Bond :=
  ((Finset.Icc (-(R : ℤ)) ((R : ℤ) - 1) ×ˢ Finset.Icc (-(R : ℤ)) (R : ℤ)).image fun p => (p, false)) ∪
  ((Finset.Icc (-(R : ℤ)) (R : ℤ) ×ˢ Finset.Icc (-(R : ℤ)) ((R : ℤ) - 1)).image fun p => (p, true))

/-- If all bonds in `boxBonds R` are open, every two vertices in `boxVerts R` are reachable. -/
lemma boxVerts_reachable_of_all_open (R : ℕ) {η : Config}
    (hall : ∀ e ∈ boxBonds R, η e = true) {u v : Grid}
    (hu : u ∈ boxVerts R) (hv : v ∈ boxVerts R) :
    (primalGraph η).Reachable u v := by
  have hstepX : ∀ a b : ℤ, -(R : ℤ) ≤ a → a < (R : ℤ) → -(R : ℤ) ≤ b → b ≤ (R : ℤ) →
      (primalGraph η).Adj (a, b) (a + 1, b) := fun a b ha1 ha2 hb1 hb2 =>
    Or.inl ⟨rfl, hall ((a, b), false) (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, by omega⟩,
        Finset.mem_Icc.mpr ⟨hb1, hb2⟩⟩, rfl⟩))⟩
  have hstepY : ∀ a b : ℤ, -(R : ℤ) ≤ a → a ≤ (R : ℤ) → -(R : ℤ) ≤ b → b < (R : ℤ) →
      (primalGraph η).Adj (a, b) (a, b + 1) := fun a b ha1 ha2 hb1 hb2 =>
    Or.inr (Or.inr (Or.inl ⟨rfl, hall ((a, b), true) (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, ha2⟩,
        Finset.mem_Icc.mpr ⟨hb1, by omega⟩⟩, rfl⟩))⟩))
  -- Reach `(0, 0)` from any `(a, b) ∈ boxVerts R`
  have hto0 : ∀ p ∈ boxVerts R, (primalGraph η).Reachable p (0, 0) := by
    intro ⟨a, b⟩ hp
    rw [mem_boxVerts] at hp
    have hY : ∀ k : ℕ, ∀ b' : ℤ, b'.natAbs = k → -(R : ℤ) ≤ b' → b' ≤ (R : ℤ) →
        (primalGraph η).Reachable (a, b') (a, 0) := by
      intro k
      induction k with
      | zero =>
        intro b' hk _ _
        have hb0 : b' = 0 := by omega
        subst hb0; exact .refl _
      | succ k ih =>
        intro b' hk hb1 hb2
        by_cases hpos : 0 < b'
        · have heq : (a, b' - 1 + 1) = (a, b') := by ext <;> simp
          rw [← heq]
          exact ((hstepY a (b' - 1) hp.1 hp.2.1 (by omega) (by omega)).symm.reachable).trans
            (ih (b' - 1) (by omega) (by omega) (by omega))
        · exact ((hstepY a b' hp.1 hp.2.1 hb1 (by omega)).reachable).trans
            (ih (b' + 1) (by omega) (by omega) (by omega))
    have hX : ∀ k : ℕ, ∀ a' : ℤ, a'.natAbs = k → -(R : ℤ) ≤ a' → a' ≤ (R : ℤ) →
        (primalGraph η).Reachable (a', 0) (0, 0) := by
      intro k
      induction k with
      | zero =>
        intro a' hk _ _
        have ha0 : a' = 0 := by omega
        subst ha0; exact .refl _
      | succ k ih =>
        intro a' hk ha1 ha2
        by_cases hpos : 0 < a'
        · have heq : (a' - 1 + 1, (0 : ℤ)) = (a', 0) := by ext <;> simp
          rw [← heq]
          exact ((hstepX (a' - 1) 0 (by omega) (by omega) (by omega) (by omega)).symm.reachable).trans
            (ih (a' - 1) (by omega) (by omega) (by omega))
        · exact ((hstepX a' 0 ha1 (by omega) (by omega) (by omega)).reachable).trans
            (ih (a' + 1) (by omega) (by omega) (by omega))
    exact (hY b.natAbs b rfl hp.2.2.1 hp.2.2.2).trans (hX a.natAbs a rfl hp.1 hp.2.1)
  exact (hto0 u hu).trans (hto0 v hv).symm

/-- Any walk in `setOn F c η` from `v` to a far point reaches some vertex in `insert v (boxVerts (R + 2))`
    which is in an infinite cluster of `primalGraph η`. -/
lemma exists_inf_in_orig_of_setOn {F : Finset Bond} (R : ℕ)
    (hF : ∀ e ∈ F, e.1 ∈ boxVerts R) (c : F → Bool) (η : Config)
    (v : Grid) (hinf : InInf (setOn F c η) v) :
    ∃ w : Grid, (primalGraph (setOn F c η)).Reachable v w ∧ InInf η w := by
  let S : Finset Grid := insert v (boxVerts (R + 2))
  have htrans : ∀ {x y : Grid} (r : (primalGraph (setOn F c η)).Walk x y),
      (∀ z ∈ r.support, z ∉ boxVerts (R + 1)) → (primalGraph η).Reachable x y := by
    intro x y r
    induction r with
    | nil => intro _; exact .refl _
    | @cons x y z hxy r' ihr =>
      intro hsup
      have hx_out : x ∉ boxVerts (R + 1) := hsup x (by simp)
      have hy_out : y ∉ boxVerts (R + 1) := hsup y (by simp)
      have hnotF : ∀ e : Bond, e.1 = x ∨ e.1 = y → e ∉ F := fun e he hmem => by
        have hbox := hF e hmem
        rw [mem_boxVerts] at hbox
        rcases he with rfl | rfl
        · exact hx_out (mem_boxVerts.mpr (by omega))
        · exact hy_out (mem_boxVerts.mpr (by omega))
      have hxy' : (primalGraph η).Adj x y := by
        rcases hxy with ⟨rfl, ho⟩ | ⟨rfl, ho⟩ | ⟨rfl, ho⟩ | ⟨rfl, ho⟩
        · exact Or.inl ⟨rfl, by simpa [setOn, hnotF (x, false) (Or.inl rfl)] using ho⟩
        · exact Or.inr (Or.inl ⟨rfl, by simpa [setOn, hnotF (y, false) (Or.inr rfl)] using ho⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, by simpa [setOn, hnotF (x, true) (Or.inl rfl)] using ho⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, by simpa [setOn, hnotF (y, true) (Or.inr rfl)] using ho⟩))
      exact hxy'.reachable.trans (ihr fun z' hz' => hsup z' (by simp [hz']))
  have hstep_out : ∀ M : ℕ, R + 2 ≤ M →
      ∃ w ∈ S, (primalGraph (setOn F c η)).Reachable v w ∧
        ∃ u : Grid, (M : ℤ) < max |u.1| |u.2| ∧ (primalGraph η).Reachable w u := by
    intro M hM
    rcases hinf M with ⟨u, huM, ⟨p⟩⟩
    have hex : ∀ {a b : Grid} (q : (primalGraph (setOn F c η)).Walk a b),
        (M : ℤ) < max |b.1| |b.2| →
        (∃ w ∈ boxVerts (R + 2), (primalGraph (setOn F c η)).Reachable a w ∧ (primalGraph η).Reachable w b) ∨
        (∀ x ∈ q.support, x ∉ boxVerts (R + 1)) := by
      intro a b q hbM
      induction q with
      | nil =>
        right
        intro x hx
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
        subst hx
        rw [mem_boxVerts_iff_max]; omega
      | @cons a b' c' hadj q' ih =>
        rcases ih hbM with ⟨w, hwS, hbw, hwc⟩ | hall_out
        · left; exact ⟨w, hwS, hadj.reachable.trans hbw, hwc⟩
        · by_cases ha : a ∈ boxVerts (R + 1)
          · left
            have hb'_S : b' ∈ boxVerts (R + 2) := by
              rw [mem_boxVerts] at ha ⊢
              rcases hadj with ⟨rfl, _⟩ | ⟨h, _⟩ | ⟨rfl, _⟩ | ⟨h, _⟩ <;>
                simp only [Prod.ext_iff] at * <;> omega
            exact ⟨b', hb'_S, hadj.reachable, htrans q' hall_out⟩
          · right
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact ha
            · exact hall_out x hx'
    rcases hex p huM with ⟨w, hwS, hvw, hwu⟩ | hall_out
    · exact ⟨w, Finset.mem_insert_of_mem hwS, hvw, u, huM, hwu⟩
    · exact ⟨v, Finset.mem_insert_self v _, .refl _, u, huM, htrans p hall_out⟩
  by_contra hnone
  push Not at hnone
  have hbd : ∀ w ∈ S, ∃ M_w : ℕ, (primalGraph (setOn F c η)).Reachable v w →
      ∀ u : Grid, (primalGraph η).Reachable w u → max |u.1| |u.2| ≤ (M_w : ℤ) := by
    intro w _
    by_cases hr : (primalGraph (setOn F c η)).Reachable v w
    · have hnotinf := hnone w hr
      unfold InInf at hnotinf
      push Not at hnotinf
      rcases hnotinf with ⟨Mw, hMw⟩
      exact ⟨Mw, fun _ u hu => by by_contra hlt; push Not at hlt; exact hMw u hlt hu⟩
    · exact ⟨0, fun h => absurd h hr⟩
  choose M_w hMw using hbd
  let Mmax : ℕ := R + 2 + S.attach.sup fun w => M_w w.1 w.2
  rcases hstep_out Mmax (by omega) with ⟨w, hwS, hvw, u, huM, hwu⟩
  have hle1 : max |u.1| |u.2| ≤ (M_w w hwS : ℤ) := hMw w hwS hvw u hwu
  have hle2 : M_w w hwS ≤ S.attach.sup fun x => M_w x.1 x.2 :=
    Finset.le_sup (f := fun x : {x // x ∈ S} => M_w x.1 x.2) (Finset.mem_attach S ⟨w, hwS⟩)
  omega

/-- Step 3a: `nu (AtLeastKInf 2) = 1 → nu (AtLeastKInf 3) = 1`. -/
lemma nu_atLeast3_of_atLeast2 (h2 : nu (AtLeastKInf 2) = 1) : nu (AtLeastKInf 3) = 1 := by
  rcases nu_shift_ergodic (measurableSet_AtLeastKInf 3) (shift_AtLeastKInf (1, 0) 3) with h30 | h31
  · exfalso
    -- So `nu (AtLeastKInf 2 \ AtLeastKInf 3) = 1`
    have hdiff : nu (AtLeastKInf 2 \ AtLeastKInf 3) = 1 := by
      have hsub : AtLeastKInf 2 ⊆ (AtLeastKInf 2 \ AtLeastKInf 3) ∪ AtLeastKInf 3 := fun x hx => by
        by_cases h : x ∈ AtLeastKInf 3
        · exact Or.inr h
        · exact Or.inl ⟨hx, h⟩
      have h1 : (1 : ℝ≥0∞) ≤ nu (AtLeastKInf 2 \ AtLeastKInf 3) := by
        calc (1 : ℝ≥0∞) = nu (AtLeastKInf 2) := h2.symm
          _ ≤ nu ((AtLeastKInf 2 \ AtLeastKInf 3) ∪ AtLeastKInf 3) := measure_mono hsub
          _ ≤ nu (AtLeastKInf 2 \ AtLeastKInf 3) + nu (AtLeastKInf 3) := measure_union_le _ _
          _ = nu (AtLeastKInf 2 \ AtLeastKInf 3) := by rw [h30, add_zero]
      exact le_antisymm prob_le_one h1
    let A (R : ℕ) : Set Config :=
      (AtLeastKInf 2 \ AtLeastKInf 3) ∩
        {η | ∃ u ∈ boxVerts R, ∃ v ∈ boxVerts R,
          InInf η u ∧ InInf η v ∧ ¬ (primalGraph η).Reachable u v}
    have hcov : AtLeastKInf 2 \ AtLeastKInf 3 ⊆ ⋃ R : ℕ, A R := by
      intro η ⟨⟨f, hinf, hdisj⟩, hnot3⟩
      let R : ℕ := max (max (f 0).1.natAbs (f 0).2.natAbs) (max (f 1).1.natAbs (f 1).2.natAbs)
      refine Set.mem_iUnion.mpr ⟨R, ⟨⟨f, hinf, hdisj⟩, hnot3⟩, f 0, ?_, f 1, ?_, hinf 0, hinf 1,
        hdisj 0 1 (by decide)⟩
      · rw [mem_boxVerts]; omega
      · rw [mem_boxVerts]; omega
    have hpos_ex : ∃ R : ℕ, 0 < nu (A R) := by
      by_contra hall
      push Not at hall
      have h0 : ∀ R, nu (A R) = 0 := fun R => le_antisymm (hall R) zero_le
      have : nu (AtLeastKInf 2 \ AtLeastKInf 3) = 0 :=
        le_antisymm (le_trans (measure_mono hcov) (le_trans (measure_iUnion_le A) (by simp [h0])))
          zero_le
      rw [hdiff] at this; exact one_ne_zero this
    rcases hpos_ex with ⟨R, hAR_pos⟩
    have hAR_meas : MeasurableSet (A R) := by
      refine ((measurableSet_AtLeastKInf 2).diff (measurableSet_AtLeastKInf 3)).inter ?_
      have hEq : {η : Config | ∃ u ∈ boxVerts R, ∃ v ∈ boxVerts R,
          InInf η u ∧ InInf η v ∧ ¬ (primalGraph η).Reachable u v} =
          ⋃ u ∈ boxVerts R, ⋃ v ∈ boxVerts R,
            ({η | InInf η u} ∩ {η | InInf η v} ∩ {η | (primalGraph η).Reachable u v}ᶜ) := by
        ext η
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_compl_iff]
        constructor
        · rintro ⟨u, hu, v, hv, h1, h2, h3⟩; exact ⟨u, hu, v, hv, ⟨h1, h2⟩, h3⟩
        · rintro ⟨u, hu, v, hv, ⟨h1, h2⟩, h3⟩; exact ⟨u, hu, v, hv, h1, h2, h3⟩
      rw [hEq]
      exact Finset.measurableSet_biUnion _ fun u _ => Finset.measurableSet_biUnion _ fun v _ =>
        ((measurableSet_InInf u).inter (measurableSet_InInf v)).inter
          (measurableSet_reachable_of_adj measurableSet_primalAdj u v).compl
    -- Setting all bonds in `boxBonds R` to `true` maps `A R` into `(AtLeastKInf 2)ᶜ`!
    have hmap : ∀ η ∈ A R, setOn (boxBonds R) (fun _ => true) η ∈ (AtLeastKInf 2)ᶜ := by
      intro η ⟨⟨_, hnot3⟩, u₀, hu₀, v₀, hv₀, hu₀_inf, hv₀_inf, huv_disj⟩
      set η' := setOn (boxBonds R) (fun _ => true) η
      have hmono : ∀ a b, (primalGraph η).Adj a b → (primalGraph η').Adj a b := by
        intro a b hab
        have hopen : ∀ e : Bond, η e = true → η' e = true := fun e he => by
          dsimp [η', setOn]; split_ifs <;> [rfl; exact he]
        rcases hab with ⟨rfl, ho⟩ | ⟨rfl, ho⟩ | ⟨rfl, ho⟩ | ⟨rfl, ho⟩
        · exact Or.inl ⟨rfl, hopen _ ho⟩
        · exact Or.inr (Or.inl ⟨rfl, hopen _ ho⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, hopen _ ho⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, hopen _ ho⟩))
      have hmono_reach : ∀ a b, (primalGraph η).Reachable a b → (primalGraph η').Reachable a b := by
        intro a b ⟨w⟩
        exact ⟨w.map ⟨id, fun h => hmono _ _ h⟩⟩
      have hall_open : ∀ e ∈ boxBonds R, η' e = true := fun e he => by simp [η', setOn, he]
      have hbox_conn : (primalGraph η').Reachable u₀ v₀ :=
        boxVerts_reachable_of_all_open R hall_open hu₀ hv₀
      have hF_in : ∀ e ∈ boxBonds R, e.1 ∈ boxVerts R := by
        intro e he
        rw [boxBonds, Finset.mem_union] at he
        rcases he with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨p, hp, rfl⟩
          rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
          rw [mem_boxVerts]; dsimp only; omega
        · rcases Finset.mem_image.mp h2 with ⟨p, hp, rfl⟩
          rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
          rw [mem_boxVerts]; dsimp only; omega
      -- Every `x` with `InInf η' x` is reachable in `η'` to `u₀`!
      have hto_u0 : ∀ x : Grid, InInf η' x → (primalGraph η').Reachable x u₀ := by
        intro x hx_inf
        rcases exists_inf_in_orig_of_setOn R hF_in (fun _ => true) η x hx_inf with ⟨w, hxw, hw_inf⟩
        -- Since `η ∉ AtLeastKInf 3`, `w` must be reachable in `η` to `u₀` or `v₀`!
        have hor : (primalGraph η).Reachable w u₀ ∨ (primalGraph η).Reachable w v₀ := by
          by_contra hneither
          push Not at hneither
          apply hnot3
          refine ⟨![u₀, v₀, w], ?_, ?_⟩
          · intro i; fin_cases i <;> [exact hu₀_inf; exact hv₀_inf; exact hw_inf]
          · intro i j hij hr
            fin_cases i <;> fin_cases j <;> simp at hij hr
            · exact huv_disj hr
            · exact hneither.1 hr.symm
            · exact huv_disj hr.symm
            · exact hneither.2 hr.symm
            · exact hneither.1 hr
            · exact hneither.2 hr
        rcases hor with hwu | hwv
        · exact hxw.trans (hmono_reach _ _ hwu)
        · exact (hxw.trans (hmono_reach _ _ hwv)).trans hbox_conn.symm
      rintro ⟨f, hinf, hdisj⟩
      exact hdisj 0 1 (by decide) ((hto_u0 (f 0) (hinf 0)).trans (hto_u0 (f 1) (hinf 1)).symm)
    have hfe := nu_finite_energy (boxBonds R) (fun _ => true) hAR_meas
      (measurableSet_AtLeastKInf 2).compl hmap
    have hpos : (0 : ℝ≥0∞) < nu (AtLeastKInf 2)ᶜ :=
      lt_of_lt_of_le (ENNReal.mul_pos (pow_ne_zero _ (by simp)) hAR_pos.ne') hfe
    have hcompl0 : nu (AtLeastKInf 2)ᶜ = 0 := by
      rw [measure_compl (measurableSet_AtLeastKInf 2) (measure_ne_top _ _), measure_univ, h2, tsub_self]
    rw [hcompl0] at hpos
    exact lt_irrefl _ hpos
  · exact h31

/-! #### Laminar 3-partition combinatorial theorem (Burton–Keane counting core) -/

/-- A family `ℱ` of pairwise-compatible `≥ 3`-part partitions of a finite set `S` satisfies `|ℱ| + 2 ≤ |S|`. -/
lemma card_laminar_three_partitions {α : Type*} [DecidableEq α] :
    ∀ n : ℕ, ∀ (S : Finset α) (ℱ : Finset (Finset (Finset α))),
      ℱ.card ≤ n →
      (∀ p ∈ ℱ, 3 ≤ p.card ∧ (∀ A ∈ p, A.Nonempty) ∧
        (∀ A ∈ p, ∀ B ∈ p, A ≠ B → Disjoint A B) ∧ p.biUnion id = S) →
      (∀ p ∈ ℱ, ∀ q ∈ ℱ, p ≠ q → ∃ A ∈ p, ∃ B ∈ q, S \ A ⊆ B) →
      ℱ.Nonempty → ℱ.card + 2 ≤ S.card := by
  intro n
  induction n with
  | zero =>
    intro S ℱ hcard _ _ hne
    have h0 : ℱ.card = 0 := Nat.le_zero.mp hcard
    exact absurd (Finset.card_eq_zero.mp h0) (Finset.nonempty_iff_ne_empty.mp hne)
  | succ n ih =>
    intro S ℱ hcard hpart hcomp hne
    by_cases h1 : ℱ.card = 1
    · rcases hne with ⟨p, hp⟩
      rcases hpart p hp with ⟨hp3, hneA, hdisj, hunion⟩
      have hSc : S.card = ∑ A ∈ p, A.card := by
        rw [← hunion]
        exact Finset.card_biUnion (fun A hA B hB hne => hdisj A hA B hB hne)
      have hsum : p.card ≤ ∑ A ∈ p, A.card := by
        calc p.card = ∑ _A ∈ p, 1 := by simp
          _ ≤ ∑ A ∈ p, A.card := Finset.sum_le_sum fun A hA => Finset.one_le_card.mpr (hneA A hA)
      omega
    · -- `ℱ.card ≥ 2`: pick `(p₀, A₀)` with `p₀ ∈ ℱ, A₀ ∈ p₀` maximizing `A₀.card`
      let pairs : Finset (Finset (Finset α) × Finset α) :=
        ℱ.biUnion fun p => p.image fun A => (p, A)
      have hpairs_ne : pairs.Nonempty := by
        rcases hne with ⟨p, hp⟩
        have hp3 : 3 ≤ p.card := (hpart p hp).1
        rcases Finset.card_pos.mp (by omega : 0 < p.card) with ⟨A, hA⟩
        exact ⟨(p, A), Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image.mpr ⟨A, hA, rfl⟩⟩⟩
      rcases Finset.exists_max_image pairs (fun x => x.2.card) hpairs_ne with ⟨⟨p₀, A₀⟩, hp₀A₀, hmax⟩
      rcases Finset.mem_biUnion.mp hp₀A₀ with ⟨p₀', hp₀', hmem⟩
      rcases Finset.mem_image.mp hmem with ⟨A₀', hA₀', hEq⟩
      cases hEq
      have hmax_all : ∀ p ∈ ℱ, ∀ A ∈ p, A.card ≤ A₀.card := fun p hp A hA =>
        hmax (p, A) (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image.mpr ⟨A, hA, rfl⟩⟩)
      -- For every `q ∈ ℱ \ {p₀}`, compatibility MUST pair `A₀` with some `B_q ∈ q`, so `S \ A₀ ⊆ B_q`!
      have hcomp_p0 : ∀ q ∈ ℱ.erase p₀, ∃ B ∈ q, S \ A₀ ⊆ B := by
        intro q hq
        have hqF : q ∈ ℱ := Finset.mem_of_mem_erase hq
        have hqp0 : p₀ ≠ q := (Finset.ne_of_mem_erase hq).symm
        rcases hcomp p₀ hp₀' q hqF hqp0 with ⟨A, hA, B, hB, hSA_B⟩
        by_cases hAA0 : A = A₀
        · subst hAA0; exact ⟨B, hB, hSA_B⟩
        · -- `A ≠ A₀` implies `A₀ ⊆ S \ A ⊆ B`, so `A₀ = B` by maximality, contradicting `|p₀| ≥ 3`!
          exfalso
          rcases hpart p₀ hp₀' with ⟨hp03, hne0, hdisj0, hunion0⟩
          have hA0_sub_S : A₀ ⊆ S := by
            rw [← hunion0]; exact Finset.subset_biUnion_of_mem id hA₀'
          have hA0_sub_SA : A₀ ⊆ S \ A := by
            intro x hx
            exact Finset.mem_sdiff.mpr ⟨hA0_sub_S hx, Finset.disjoint_left.mp (hdisj0 A₀ hA₀' A hA (Ne.symm hAA0)) hx⟩
          have hA0_sub_B : A₀ ⊆ B := hA0_sub_SA.trans hSA_B
          have hB_le : B.card ≤ A₀.card := hmax_all q hqF B hB
          have hA0_eq_B : A₀ = B := Finset.eq_of_subset_of_card_le hA0_sub_B hB_le
          -- Since `|p₀| ≥ 3`, pick a third part `C ∈ p₀` distinct from `A` and `A₀`
          have hC_ex : ∃ C ∈ p₀, C ≠ A ∧ C ≠ A₀ := by
            have hlt : ({A, A₀} : Finset (Finset α)).card < p₀.card :=
              lt_of_le_of_lt (Finset.card_le_two) (by omega)
            rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨C, hCp, hCnot⟩
            exact ⟨C, hCp, fun h => hCnot (by simp [h]), fun h => hCnot (by simp [h])⟩
          rcases hC_ex with ⟨C, hC, hCA, hCA0⟩
          rcases hne0 C hC with ⟨x, hxC⟩
          have hxS : x ∈ S := by rw [← hunion0]; exact Finset.mem_biUnion.mpr ⟨C, hC, hxC⟩
          have hx_notA : x ∉ A := Finset.disjoint_left.mp (hdisj0 C hC A hA hCA) hxC
          have hxB : x ∈ B := hSA_B (Finset.mem_sdiff.mpr ⟨hxS, hx_notA⟩)
          rw [← hA0_eq_B] at hxB
          exact Finset.disjoint_left.mp (hdisj0 C hC A₀ hA₀' hCA0) hxC hxB
      -- `S \ A₀` has size ≥ 2 (union of ≥ 2 nonempty disjoint parts of `p₀`!)
      have hSA0_ge2 : 2 ≤ (S \ A₀).card := by
        rcases hpart p₀ hp₀' with ⟨hp03, hne0, hdisj0, hunion0⟩
        have hlt : 2 ≤ (p₀.erase A₀).card := by rw [Finset.card_erase_of_mem hA₀']; omega
        rcases Finset.one_lt_card.mp (by omega : 1 < (p₀.erase A₀).card) with ⟨C₁, hC₁, C₂, hC₂, hCne⟩
        have hC₁p := Finset.mem_of_mem_erase hC₁
        have hC₂p := Finset.mem_of_mem_erase hC₂
        rcases hne0 C₁ hC₁p with ⟨x₁, hx₁⟩
        rcases hne0 C₂ hC₂p with ⟨x₂, hx₂⟩
        have hxne : x₁ ≠ x₂ := fun h => by
          subst h; exact Finset.disjoint_left.mp (hdisj0 C₁ hC₁p C₂ hC₂p hCne) hx₁ hx₂
        have hx₁_in : x₁ ∈ S \ A₀ := Finset.mem_sdiff.mpr
          ⟨by rw [← hunion0]; exact Finset.mem_biUnion.mpr ⟨C₁, hC₁p, hx₁⟩,
           Finset.disjoint_left.mp (hdisj0 C₁ hC₁p A₀ hA₀' (Finset.ne_of_mem_erase hC₁)) hx₁⟩
        have hx₂_in : x₂ ∈ S \ A₀ := Finset.mem_sdiff.mpr
          ⟨by rw [← hunion0]; exact Finset.mem_biUnion.mpr ⟨C₂, hC₂p, hx₂⟩,
           Finset.disjoint_left.mp (hdisj0 C₂ hC₂p A₀ hA₀' (Finset.ne_of_mem_erase hC₂)) hx₂⟩
        have hsub : ({x₁, x₂} : Finset α) ⊆ S \ A₀ := by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
        have hc2 : ({x₁, x₂} : Finset α).card = 2 := Finset.card_pair hxne
        linarith [Finset.card_le_card hsub]
      rcases Finset.card_pos.mp (by omega : 0 < (S \ A₀).card) with ⟨z, hz⟩
      have hzS : z ∈ S := (Finset.mem_sdiff.mp hz).1
      have hz_notA0 : z ∉ A₀ := (Finset.mem_sdiff.mp hz).2
      let S' : Finset α := insert z A₀
      have hA0_sub_S : A₀ ⊆ S := by
        rw [← (hpart p₀ hp₀').2.2.2]; exact Finset.subset_biUnion_of_mem id hA₀'
      have hS'_card : S'.card + 1 ≤ S.card := by
        have h1 : (S \ A₀).card + A₀.card = S.card := Finset.card_sdiff_add_card_eq_card hA0_sub_S
        have h2 : S'.card = A₀.card + 1 := Finset.card_insert_of_notMem hz_notA0
        omega
      let shrink : Finset (Finset α) → Finset (Finset α) := fun q => q.image fun C => C ∩ S'
      let ℱ' : Finset (Finset (Finset α)) := (ℱ.erase p₀).image shrink
      have hshrink_inj : Set.InjOn shrink (ℱ.erase p₀ : Set (Finset (Finset α))) := by
        intro q₁ hq₁ q₂ hq₂ hEq
        have hq₁' : q₁ ∈ ℱ.erase p₀ := hq₁
        have hq₂' : q₂ ∈ ℱ.erase p₀ := hq₂
        rcases hcomp_p0 q₁ hq₁' with ⟨B₁, hB₁, hSB₁⟩
        rcases hcomp_p0 q₂ hq₂' with ⟨B₂, hB₂, hSB₂⟩
        have hq₁p := hpart q₁ (Finset.mem_of_mem_erase hq₁')
        have hq₂p := hpart q₂ (Finset.mem_of_mem_erase hq₂')
        -- Every `C ∈ q_i` with `C ≠ B_i` satisfies `C ⊆ A₀` hence `C ∩ S' = C` and `z ∉ C ∩ S'`
        have hother_eq : ∀ q ∈ ℱ.erase p₀, ∀ B ∈ q, S \ A₀ ⊆ B → ∀ C ∈ q, C ≠ B →
            C ∩ S' = C ∧ z ∉ C ∩ S' := by
          intro q hq B hB hSB C hC hCB
          have hqp := hpart q (Finset.mem_of_mem_erase hq)
          have hCS : C ⊆ S := by rw [← hqp.2.2.2]; exact Finset.subset_biUnion_of_mem id hC
          have hCA0 : C ⊆ A₀ := fun x hx => by
            by_contra hnot
            exact Finset.disjoint_left.mp (hqp.2.2.1 C hC B hB hCB) hx
              (hSB (Finset.mem_sdiff.mpr ⟨hCS hx, hnot⟩))
          have hCS' : C ⊆ S' := hCA0.trans (Finset.subset_insert z A₀)
          exact ⟨Finset.inter_eq_left.mpr hCS', fun hz' => hz_notA0 (hCA0 (Finset.mem_inter.mp hz').1)⟩
        have hzB₁ : z ∈ B₁ ∩ S' := Finset.mem_inter.mpr ⟨hSB₁ hz, Finset.mem_insert_self z A₀⟩
        have hzB₂ : z ∈ B₂ ∩ S' := Finset.mem_inter.mpr ⟨hSB₂ hz, Finset.mem_insert_self z A₀⟩
        -- Therefore `q₁.erase B₁ = q₂.erase B₂` (the parts not containing `z` in `shrink q_i`)!
        have herase_eq : q₁.erase B₁ = q₂.erase B₂ := by
          ext C
          constructor
          · intro hC
            have hCq₁ := Finset.mem_of_mem_erase hC
            have hCB₁ := Finset.ne_of_mem_erase hC
            rcases hother_eq q₁ hq₁' B₁ hB₁ hSB₁ C hCq₁ hCB₁ with ⟨hCS', hzC⟩
            have hC_in : C ∈ shrink q₂ := by
              rw [← hEq]; exact Finset.mem_image.mpr ⟨C, hCq₁, hCS'⟩
            rcases Finset.mem_image.mp hC_in with ⟨D, hDq₂, hDC⟩
            have hDB₂ : D ≠ B₂ := fun h => by
              subst h; rw [hCS', ← hDC] at hzC; exact hzC hzB₂
            rcases hother_eq q₂ hq₂' B₂ hB₂ hSB₂ D hDq₂ hDB₂ with ⟨hDS', _⟩
            rw [hDS'] at hDC; subst hDC
            exact Finset.mem_erase.mpr ⟨hDB₂, hDq₂⟩
          · intro hC
            have hCq₂ := Finset.mem_of_mem_erase hC
            have hCB₂ := Finset.ne_of_mem_erase hC
            rcases hother_eq q₂ hq₂' B₂ hB₂ hSB₂ C hCq₂ hCB₂ with ⟨hCS', hzC⟩
            have hC_in : C ∈ shrink q₁ := by
              rw [hEq]; exact Finset.mem_image.mpr ⟨C, hCq₂, hCS'⟩
            rcases Finset.mem_image.mp hC_in with ⟨D, hDq₁, hDC⟩
            have hDB₁ : D ≠ B₁ := fun h => by
              subst h; rw [hCS', ← hDC] at hzC; exact hzC hzB₁
            rcases hother_eq q₁ hq₁' B₁ hB₁ hSB₁ D hDq₁ hDB₁ with ⟨hDS', _⟩
            rw [hDS'] at hDC; subst hDC
            exact Finset.mem_erase.mpr ⟨hDB₁, hDq₁⟩
        -- Since `B_i = S \ (q_i.erase B_i).biUnion id`, `B₁ = B₂` and hence `q₁ = q₂`!
        have hBeq : B₁ = B₂ := by
          have hB_eq_sdiff : ∀ q ∈ ℱ.erase p₀, ∀ B ∈ q, B = S \ (q.erase B).biUnion id := by
            intro q hq B hB
            have hqp := hpart q (Finset.mem_of_mem_erase hq)
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_erase, id_eq, not_exists, not_and]
            constructor
            · intro hxB
              exact ⟨by rw [← hqp.2.2.2]; exact Finset.mem_biUnion.mpr ⟨B, hB, hxB⟩,
                fun C hC hxC => Finset.disjoint_left.mp (hqp.2.2.1 B hB C hC.2 hC.1.symm) hxB hxC⟩
            · rintro ⟨hxS, hnot⟩
              rw [← hqp.2.2.2] at hxS
              rcases Finset.mem_biUnion.mp hxS with ⟨C, hCq, hxC⟩
              by_cases hCB : C = B
              · rwa [← hCB]
              · exact absurd hxC (hnot C ⟨hCB, hCq⟩)
          rw [hB_eq_sdiff q₁ hq₁' B₁ hB₁, hB_eq_sdiff q₂ hq₂' B₂ hB₂, herase_eq]
        rw [← Finset.insert_erase hB₁, ← Finset.insert_erase hB₂, herase_eq, hBeq]
      have hℱ'_card : ℱ'.card = ℱ.card - 1 := by
        rw [Finset.card_image_of_injOn hshrink_inj, Finset.card_erase_of_mem hp₀']
      have hℱ'_ne : ℱ'.Nonempty := Finset.card_pos.mp (by
        have hpos : 0 < ℱ.card := Finset.card_pos.mpr hne
        omega)
      have hℱ'_part : ∀ p' ∈ ℱ', 3 ≤ p'.card ∧ (∀ A ∈ p', A.Nonempty) ∧
          (∀ A ∈ p', ∀ B ∈ p', A ≠ B → Disjoint A B) ∧ p'.biUnion id = S' := by
        intro p' hp'
        rcases Finset.mem_image.mp hp' with ⟨q, hq, rfl⟩
        rcases hcomp_p0 q hq with ⟨B₀, hB₀, hSB₀⟩
        rcases hpart q (Finset.mem_of_mem_erase hq) with ⟨hq3, hqne, hqdisj, hqunion⟩
        have hinj_q : Set.InjOn (fun C => C ∩ S') (q : Set (Finset α)) := by
          intro C₁ hC₁ C₂ hC₂ hEq
          by_contra hneC
          have hd : Disjoint (C₁ ∩ S') (C₂ ∩ S') :=
            (hqdisj C₁ hC₁ C₂ hC₂ hneC).mono Finset.inter_subset_left Finset.inter_subset_left
          dsimp only at hEq
          rw [hEq, Finset.disjoint_self_iff_empty] at hd
          -- Every `C ∈ q` has `(C ∩ S').Nonempty`
          have hne_inter : (C₂ ∩ S').Nonempty := by
            by_cases hCB : C₂ = B₀
            · subst hCB; exact ⟨z, Finset.mem_inter.mpr ⟨hSB₀ hz, Finset.mem_insert_self z A₀⟩⟩
            · rcases hqne C₂ hC₂ with ⟨x, hx⟩
              have hxS : x ∈ S := by rw [← hqunion]; exact Finset.mem_biUnion.mpr ⟨C₂, hC₂, hx⟩
              have hxA0 : x ∈ A₀ := by
                by_contra hnot
                exact Finset.disjoint_left.mp (hqdisj C₂ hC₂ B₀ hB₀ hCB) hx
                  (hSB₀ (Finset.mem_sdiff.mpr ⟨hxS, hnot⟩))
              exact ⟨x, Finset.mem_inter.mpr ⟨hx, Finset.mem_insert_of_mem hxA0⟩⟩
          exact Finset.nonempty_iff_ne_empty.mp hne_inter hd
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [Finset.card_image_of_injOn hinj_q]; exact hq3
        · intro A hA
          rcases Finset.mem_image.mp hA with ⟨C, hC, rfl⟩
          by_cases hCB : C = B₀
          · subst hCB; exact ⟨z, Finset.mem_inter.mpr ⟨hSB₀ hz, Finset.mem_insert_self z A₀⟩⟩
          · rcases hqne C hC with ⟨x, hx⟩
            have hxS : x ∈ S := by rw [← hqunion]; exact Finset.mem_biUnion.mpr ⟨C, hC, hx⟩
            have hxA0 : x ∈ A₀ := by
              by_contra hnot
              exact Finset.disjoint_left.mp (hqdisj C hC B₀ hB₀ hCB) hx
                (hSB₀ (Finset.mem_sdiff.mpr ⟨hxS, hnot⟩))
            exact ⟨x, Finset.mem_inter.mpr ⟨hx, Finset.mem_insert_of_mem hxA0⟩⟩
        · intro A₁ hA₁ A₂ hA₂ hneA
          rcases Finset.mem_image.mp hA₁ with ⟨C₁, hC₁, rfl⟩
          rcases Finset.mem_image.mp hA₂ with ⟨C₂, hC₂, rfl⟩
          have hCne : C₁ ≠ C₂ := fun h => hneA (by rw [h])
          exact (hqdisj C₁ hC₁ C₂ hC₂ hCne).mono Finset.inter_subset_left Finset.inter_subset_left
        · ext x
          simp only [shrink, Finset.mem_biUnion, Finset.mem_image, id_eq]
          constructor
          · rintro ⟨_, ⟨C, _, rfl⟩, hx⟩; exact (Finset.mem_inter.mp hx).2
          · intro hxS'
            have hxS : x ∈ S := by
              rcases Finset.mem_insert.mp hxS' with rfl | hxA0
              · exact hzS
              · exact hA0_sub_S hxA0
            rw [← hqunion] at hxS
            rcases Finset.mem_biUnion.mp hxS with ⟨C, hC, hxC⟩
            exact ⟨C ∩ S', ⟨C, hC, rfl⟩, Finset.mem_inter.mpr ⟨hxC, hxS'⟩⟩
      have hℱ'_comp : ∀ p' ∈ ℱ', ∀ q' ∈ ℱ', p' ≠ q' → ∃ A ∈ p', ∃ B ∈ q', S' \ A ⊆ B := by
        intro p' hp' q' hq' hne'
        rcases Finset.mem_image.mp hp' with ⟨p, hp, rfl⟩
        rcases Finset.mem_image.mp hq' with ⟨q, hq, rfl⟩
        have hpq : p ≠ q := fun h => hne' (by rw [h])
        rcases hcomp p (Finset.mem_of_mem_erase hp) q (Finset.mem_of_mem_erase hq) hpq with
          ⟨A, hA, B, hB, hSAB⟩
        refine ⟨A ∩ S', Finset.mem_image.mpr ⟨A, hA, rfl⟩, B ∩ S', Finset.mem_image.mpr ⟨B, hB, rfl⟩, ?_⟩
        intro x hx
        rw [Finset.mem_sdiff] at hx
        have hxS : x ∈ S := by
          rcases Finset.mem_insert.mp hx.1 with rfl | hxA0
          · exact hzS
          · exact hA0_sub_S hxA0
        have hx_notA : x ∉ A := fun hxA => hx.2 (Finset.mem_inter.mpr ⟨hxA, hx.1⟩)
        exact Finset.mem_inter.mpr ⟨hSAB (Finset.mem_sdiff.mpr ⟨hxS, hx_notA⟩), hx.1⟩
      have hih := ih S' ℱ' (by omega) hℱ'_part hℱ'_comp hℱ'_ne
      omega

/-! #### Trifurcations, explicit comb-tree median, and `nu (AtLeastKInf 2) = 0` -/

/-- Graph obtained from `primalGraph η` by deleting vertex `x`. -/
def delGraph (η : Config) (x : Grid) : SimpleGraph Grid where
  Adj u v := (primalGraph η).Adj u v ∧ u ≠ x ∧ v ≠ x
  symm := ⟨fun _ _ ⟨h, h1, h2⟩ => ⟨h.symm, h2, h1⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => (primalGraph η).loopless.irrefl _ h⟩

lemma measurableSet_delAdj (x u v : Grid) : MeasurableSet {η : Config | (delGraph η x).Adj u v} :=
  (measurableSet_primalAdj u v).inter ((MeasurableSet.const _).inter (MeasurableSet.const _))

/-- Vertex `v` is in an infinite component of `delGraph η x`. -/
def InInfDel (η : Config) (x v : Grid) : Prop :=
  ∀ R : ℕ, ∃ u : Grid, (R : ℤ) < max |u.1| |u.2| ∧ (delGraph η x).Reachable v u

lemma measurableSet_InInfDel (x v : Grid) : MeasurableSet {η : Config | InInfDel η x v} := by
  have hEq : {η : Config | InInfDel η x v} =
      ⋂ R : ℕ, ⋃ u : Grid, {η | (R : ℤ) < max |u.1| |u.2|} ∩ {η | (delGraph η x).Reachable v u} := by
    ext η; simp [InInfDel]
  rw [hEq]
  exact MeasurableSet.iInter fun R => MeasurableSet.iUnion fun u =>
    (MeasurableSet.const _).inter (measurableSet_reachable_of_adj (measurableSet_delAdj x) v u)

/-- `x` is a trifurcation in `η`: it has 3 neighbors in pairwise-disconnected infinite components
    of `delGraph η x`. -/
def IsTrif (η : Config) (x : Grid) : Prop :=
  ∃ v₁ v₂ v₃ : Grid,
    (primalGraph η).Adj x v₁ ∧ (primalGraph η).Adj x v₂ ∧ (primalGraph η).Adj x v₃ ∧
    InInfDel η x v₁ ∧ InInfDel η x v₂ ∧ InInfDel η x v₃ ∧
    ¬ (delGraph η x).Reachable v₁ v₂ ∧
    ¬ (delGraph η x).Reachable v₂ v₃ ∧
    ¬ (delGraph η x).Reachable v₁ v₃

lemma measurableSet_IsTrif (x : Grid) : MeasurableSet {η : Config | IsTrif η x} := by
  have hEq : {η : Config | IsTrif η x} =
      ⋃ v₁ : Grid, ⋃ v₂ : Grid, ⋃ v₃ : Grid,
        ({η | (primalGraph η).Adj x v₁} ∩ {η | (primalGraph η).Adj x v₂} ∩
          {η | (primalGraph η).Adj x v₃} ∩
          {η | InInfDel η x v₁} ∩ {η | InInfDel η x v₂} ∩ {η | InInfDel η x v₃} ∩
          {η | (delGraph η x).Reachable v₁ v₂}ᶜ ∩
          {η | (delGraph η x).Reachable v₂ v₃}ᶜ ∩
          {η | (delGraph η x).Reachable v₁ v₃}ᶜ) := by
    ext η; simp [IsTrif, and_assoc]
  rw [hEq]
  refine MeasurableSet.iUnion fun v₁ => MeasurableSet.iUnion fun v₂ => MeasurableSet.iUnion fun v₃ => ?_
  exact ((((((((measurableSet_primalAdj x v₁).inter (measurableSet_primalAdj x v₂)).inter
    (measurableSet_primalAdj x v₃)).inter
    (measurableSet_InInfDel x v₁)).inter
    (measurableSet_InInfDel x v₂)).inter
    (measurableSet_InInfDel x v₃)).inter
    (measurableSet_reachable_of_adj (measurableSet_delAdj x) v₁ v₂).compl).inter
    (measurableSet_reachable_of_adj (measurableSet_delAdj x) v₂ v₃).compl).inter
    (measurableSet_reachable_of_adj (measurableSet_delAdj x) v₁ v₃).compl

lemma shift_delReach (d : Grid) (η : Config) (x u v : Grid) :
    (delGraph (shiftCfg d η) x).Reachable u v ↔
      (delGraph η (x.1 + d.1, x.2 + d.2)).Reachable (u.1 + d.1, u.2 + d.2) (v.1 + d.1, v.2 + d.2) := by
  let φ : delGraph (shiftCfg d η) x ≃g delGraph η (x.1 + d.1, x.2 + d.2) :=
    { toFun := fun p => (p.1 + d.1, p.2 + d.2)
      invFun := fun p => (p.1 - d.1, p.2 - d.2)
      left_inv := fun ⟨a, b⟩ => by simp
      right_inv := fun ⟨a, b⟩ => by simp
      map_rel_iff' := fun {a b} => by
        change ((primalGraph η).Adj _ _ ∧ _ ∧ _) ↔ ((primalGraph (shiftCfg d η)).Adj a b ∧ a ≠ x ∧ b ≠ x)
        rw [shift_primalAdj d η a b]
        have h1 : (a.1 + d.1, a.2 + d.2) ≠ (x.1 + d.1, x.2 + d.2) ↔ a ≠ x := by
          simp [Prod.ext_iff]
        have h2 : (b.1 + d.1, b.2 + d.2) ≠ (x.1 + d.1, x.2 + d.2) ↔ b ≠ x := by
          simp [Prod.ext_iff]
        dsimp only [Equiv.coe_fn_mk]
        rw [h1, h2] }
  constructor
  · rintro ⟨w⟩; exact ⟨w.map φ.toHom⟩
  · rintro ⟨w⟩; exact ⟨(w.map φ.symm.toHom).copy (φ.left_inv u) (φ.left_inv v)⟩

lemma shift_InInfDel (d : Grid) (η : Config) (x v : Grid) :
    InInfDel (shiftCfg d η) x v ↔ InInfDel η (x.1 + d.1, x.2 + d.2) (v.1 + d.1, v.2 + d.2) := by
  constructor
  · intro h R
    rcases h (R + d.1.natAbs + d.2.natAbs) with ⟨u, hu, hr⟩
    refine ⟨(u.1 + d.1, u.2 + d.2), ?_, (shift_delReach d η x v u).mp hr⟩
    have hd1 : |d.1| ≤ (d.1.natAbs : ℤ) := by rw [abs_le]; omega
    have hd2 : |d.2| ≤ (d.2.natAbs : ℤ) := by rw [abs_le]; omega
    have h1 : |u.1| ≤ max |u.1 + d.1| |u.2 + d.2| + |d.1| + |d.2| := by
      have ha : |u.1| ≤ |u.1 + d.1| + |d.1| := by
        simpa [add_sub_cancel_right] using abs_sub (u.1 + d.1) d.1
      linarith [le_max_left |u.1 + d.1| |u.2 + d.2|, abs_nonneg d.2]
    have h2 : |u.2| ≤ max |u.1 + d.1| |u.2 + d.2| + |d.1| + |d.2| := by
      have ha : |u.2| ≤ |u.2 + d.2| + |d.2| := by
        simpa [add_sub_cancel_right] using abs_sub (u.2 + d.2) d.2
      linarith [le_max_right |u.1 + d.1| |u.2 + d.2|, abs_nonneg d.1]
    have hmax : max |u.1| |u.2| ≤ max |u.1 + d.1| |u.2 + d.2| + |d.1| + |d.2| := max_le h1 h2
    simp only [Nat.cast_add] at hu
    linarith
  · intro h R
    rcases h (R + d.1.natAbs + d.2.natAbs) with ⟨u, hu, hr⟩
    refine ⟨(u.1 - d.1, u.2 - d.2), ?_,
      (shift_delReach d η x v (u.1 - d.1, u.2 - d.2)).mpr (by simpa using hr)⟩
    have hd1 : |d.1| ≤ (d.1.natAbs : ℤ) := by rw [abs_le]; omega
    have hd2 : |d.2| ≤ (d.2.natAbs : ℤ) := by rw [abs_le]; omega
    have h1 : |u.1| ≤ max |u.1 - d.1| |u.2 - d.2| + |d.1| + |d.2| := by
      have ha : |u.1| ≤ |u.1 - d.1| + |d.1| := by
        simpa [sub_add_cancel] using abs_add_le (u.1 - d.1) d.1
      linarith [le_max_left |u.1 - d.1| |u.2 - d.2|, abs_nonneg d.2]
    have h2 : |u.2| ≤ max |u.1 - d.1| |u.2 - d.2| + |d.1| + |d.2| := by
      have ha : |u.2| ≤ |u.2 - d.2| + |d.2| := by
        simpa [sub_add_cancel] using abs_add_le (u.2 - d.2) d.2
      linarith [le_max_right |u.1 - d.1| |u.2 - d.2|, abs_nonneg d.1]
    have hmax : max |u.1| |u.2| ≤ max |u.1 - d.1| |u.2 - d.2| + |d.1| + |d.2| := max_le h1 h2
    simp only [Nat.cast_add] at hu
    linarith

lemma shift_IsTrif (d : Grid) (η : Config) (x : Grid) :
    IsTrif (shiftCfg d η) x ↔ IsTrif η (x.1 + d.1, x.2 + d.2) := by
  constructor
  · rintro ⟨v₁, v₂, v₃, ha1, ha2, ha3, hi1, hi2, hi3, hd12, hd23, hd13⟩
    exact ⟨(v₁.1 + d.1, v₁.2 + d.2), (v₂.1 + d.1, v₂.2 + d.2), (v₃.1 + d.1, v₃.2 + d.2),
      (shift_primalAdj d η x v₁).mp ha1, (shift_primalAdj d η x v₂).mp ha2,
      (shift_primalAdj d η x v₃).mp ha3, (shift_InInfDel d η x v₁).mp hi1,
      (shift_InInfDel d η x v₂).mp hi2, (shift_InInfDel d η x v₃).mp hi3,
      fun hr => hd12 ((shift_delReach d η x v₁ v₂).mpr hr),
      fun hr => hd23 ((shift_delReach d η x v₂ v₃).mpr hr),
      fun hr => hd13 ((shift_delReach d η x v₁ v₃).mpr hr)⟩
  · rintro ⟨v₁, v₂, v₃, ha1, ha2, ha3, hi1, hi2, hi3, hd12, hd23, hd13⟩
    refine ⟨(v₁.1 - d.1, v₁.2 - d.2), (v₂.1 - d.1, v₂.2 - d.2), (v₃.1 - d.1, v₃.2 - d.2),
      (shift_primalAdj d η x _).mpr (by simpa using ha1),
      (shift_primalAdj d η x _).mpr (by simpa using ha2),
      (shift_primalAdj d η x _).mpr (by simpa using ha3),
      (shift_InInfDel d η x _).mpr (by simpa using hi1),
      (shift_InInfDel d η x _).mpr (by simpa using hi2),
      (shift_InInfDel d η x _).mpr (by simpa using hi3),
      fun hr => hd12 (by simpa using (shift_delReach d η x _ _).mp hr),
      fun hr => hd23 (by simpa using (shift_delReach d η x _ _).mp hr),
      fun hr => hd13 (by simpa using (shift_delReach d η x _ _).mp hr)⟩

lemma nu_IsTrif_eq (x : Grid) : nu {η | IsTrif η x} = nu {η | IsTrif η (0, 0)} := by
  have hpre : shiftCfg x ⁻¹' {η | IsTrif η (0, 0)} = {η | IsTrif η x} := by
    ext η
    simp [shift_IsTrif]
  rw [← hpre, (measurePreserving_shiftCfg x).measure_preimage
    (measurableSet_IsTrif (0, 0)).nullMeasurableSet]

/-- Counting bound: for any `η` and `n ≥ 2`, the number of trifurcations in `boxVerts (n - 1)` is `≤ |bdyVerts n|`. -/
lemma card_trif_le_bdyVerts (η : Config) (n : ℕ) (hn : 2 ≤ n) [DecidablePred (IsTrif η)] :
    ((boxVerts (n - 1)).filter fun x => IsTrif η x).card ≤ (bdyVerts n).card := by
  classical
  -- Helper: any vertex `v ∈ boxVerts n` with `InInfDel η x v` (for `x ∈ boxVerts (n - 1)`) reaches `bdyVerts n` in `delGraph η x`!
  have hreach_bdy : ∀ x ∈ boxVerts (n - 1), ∀ v ∈ boxVerts n, InInfDel η x v →
      ∃ b ∈ bdyVerts n, (delGraph η x).Reachable v b := by
    intro x _ v hv hinf
    rcases hinf n with ⟨u, hu, ⟨w⟩⟩
    have hex : ∀ {a c : Grid} (p : (delGraph η x).Walk a c),
        a ∈ boxVerts n → (n : ℤ) < max |c.1| |c.2| →
        ∃ b ∈ bdyVerts n, (delGraph η x).Reachable a b := by
      intro a c p
      induction p with
      | nil => intro ha hc; rw [mem_boxVerts_iff_max] at ha; omega
      | @cons a b' c' hadj p' ih =>
        intro ha hc
        by_cases hbd : max |a.1| |a.2| = (n : ℤ)
        · exact ⟨a, Finset.mem_filter.mpr ⟨ha, hbd⟩, .refl _⟩
        · have hb' : b' ∈ boxVerts n := by
            rw [mem_boxVerts_iff_max] at ha
            rw [mem_boxVerts]
            have h1 : max |a.1| |a.2| ≤ (n : ℤ) - 1 := by omega
            rw [max_le_iff, abs_le, abs_le] at h1
            have hab := hadj.1
            rcases hab with ⟨rfl, _⟩ | ⟨h, _⟩ | ⟨rfl, _⟩ | ⟨h, _⟩ <;>
              simp only [Prod.ext_iff] at * <;> omega
          rcases ih hb' hc with ⟨b, hb, hr⟩
          exact ⟨b, hb, hadj.reachable.trans hr⟩
    exact hex w hv hu
  -- Also `delGraph η x ≤ primalGraph η`
  have hdel_le : ∀ x u v, (delGraph η x).Reachable u v → (primalGraph η).Reachable u v :=
    fun x u v ⟨w⟩ => ⟨w.map (⟨id, fun h => h.1⟩ : delGraph η x →g primalGraph η)⟩
  let T : Finset Grid := (boxVerts (n - 1)).filter fun x => IsTrif η x
  let clBdy (x : Grid) : Finset Grid := (bdyVerts n).filter fun b => (primalGraph η).Reachable x b
  -- Group `T` by `S = clBdy x`
  let clusters : Finset (Finset Grid) := T.image clBdy
  have hdisj_cl : ∀ S₁ ∈ clusters, ∀ S₂ ∈ clusters, S₁ ≠ S₂ → Disjoint S₁ S₂ := by
    intro S₁ hS₁ S₂ hS₂ hne
    rcases Finset.mem_image.mp hS₁ with ⟨x₁, _, rfl⟩
    rcases Finset.mem_image.mp hS₂ with ⟨x₂, _, rfl⟩
    rw [Finset.disjoint_left]
    intro b hb₁ hb₂
    apply hne
    have hr1 : (primalGraph η).Reachable x₁ b := (Finset.mem_filter.mp hb₁).2
    have hr2 : (primalGraph η).Reachable x₂ b := (Finset.mem_filter.mp hb₂).2
    ext y
    simp only [clBdy, Finset.mem_filter]
    exact ⟨fun ⟨hy, h⟩ => ⟨hy, hr2.trans (hr1.symm.trans h)⟩,
      fun ⟨hy, h⟩ => ⟨hy, hr1.trans (hr2.symm.trans h)⟩⟩
  -- For each `S ∈ clusters`, bound `(T.filter fun x => clBdy x = S).card ≤ S.card` via `card_laminar_three_partitions`
  have hper_cl : ∀ S ∈ clusters, (T.filter fun x => clBdy x = S).card ≤ S.card := by
    intro S hS
    let Tx : Finset Grid := T.filter fun x => clBdy x = S
    by_cases hTx_empty : Tx = ∅
    · change Tx.card ≤ S.card; rw [hTx_empty]; simp
    have hTx_ne : Tx.Nonempty := Finset.nonempty_iff_ne_empty.mpr hTx_empty
    -- For each `x ∈ Tx`, partition `S` by `(delGraph η x).Reachable`
    let partOf (x : Grid) : Finset (Finset Grid) :=
      S.image fun b => S.filter fun b' => (delGraph η x).Reachable b b'
    -- Every `x ∈ Tx` has `partOf x` a valid `≥ 3`-part partition of `S`
    have hpart_valid : ∀ x ∈ Tx,
        3 ≤ (partOf x).card ∧
        (∀ A ∈ partOf x, A.Nonempty) ∧
        (∀ A ∈ partOf x, ∀ B ∈ partOf x, A ≠ B → Disjoint A B) ∧
        (partOf x).biUnion id = S := by
      intro x hx
      have hxT := (Finset.mem_filter.mp hx).1
      have hxS : clBdy x = S := (Finset.mem_filter.mp hx).2
      have hxBox : x ∈ boxVerts (n - 1) := (Finset.mem_filter.mp hxT).1
      have hxTrif : IsTrif η x := (Finset.mem_filter.mp hxT).2
      have hnb_box : ∀ v, (primalGraph η).Adj x v → v ∈ boxVerts n := by
        intro v hadj
        rw [mem_boxVerts] at hxBox ⊢
        rcases hadj with ⟨rfl, _⟩ | ⟨h, _⟩ | ⟨rfl, _⟩ | ⟨h, _⟩ <;>
          simp only [Prod.ext_iff] at * <;> omega
      rcases hxTrif with ⟨v₁, v₂, v₃, ha1, ha2, ha3, hi1, hi2, hi3, hd12, hd23, hd13⟩
      rcases hreach_bdy x hxBox v₁ (hnb_box v₁ ha1) hi1 with ⟨b₁, hb₁, hrb₁⟩
      rcases hreach_bdy x hxBox v₂ (hnb_box v₂ ha2) hi2 with ⟨b₂, hb₂, hrb₂⟩
      rcases hreach_bdy x hxBox v₃ (hnb_box v₃ ha3) hi3 with ⟨b₃, hb₃, hrb₃⟩
      have hb₁S : b₁ ∈ S := by rw [← hxS]; exact Finset.mem_filter.mpr ⟨hb₁, ha1.reachable.trans (hdel_le x _ _ hrb₁)⟩
      have hb₂S : b₂ ∈ S := by rw [← hxS]; exact Finset.mem_filter.mpr ⟨hb₂, ha2.reachable.trans (hdel_le x _ _ hrb₂)⟩
      have hb₃S : b₃ ∈ S := by rw [← hxS]; exact Finset.mem_filter.mpr ⟨hb₃, ha3.reachable.trans (hdel_le x _ _ hrb₃)⟩
      let A₁ := S.filter fun b' => (delGraph η x).Reachable b₁ b'
      let A₂ := S.filter fun b' => (delGraph η x).Reachable b₂ b'
      let A₃ := S.filter fun b' => (delGraph η x).Reachable b₃ b'
      have hA12 : A₁ ≠ A₂ := fun h => by
        have : b₂ ∈ A₁ := by rw [h]; exact Finset.mem_filter.mpr ⟨hb₂S, .refl _⟩
        exact hd12 (hrb₁.trans ((Finset.mem_filter.mp this).2.trans hrb₂.symm))
      have hA23 : A₂ ≠ A₃ := fun h => by
        have : b₃ ∈ A₂ := by rw [h]; exact Finset.mem_filter.mpr ⟨hb₃S, .refl _⟩
        exact hd23 (hrb₂.trans ((Finset.mem_filter.mp this).2.trans hrb₃.symm))
      have hA13 : A₁ ≠ A₃ := fun h => by
        have : b₃ ∈ A₁ := by rw [h]; exact Finset.mem_filter.mpr ⟨hb₃S, .refl _⟩
        exact hd13 (hrb₁.trans ((Finset.mem_filter.mp this).2.trans hrb₃.symm))
      have h3 : 3 ≤ (partOf x).card := by
        have hsub : ({A₁, A₂, A₃} : Finset (Finset Grid)) ⊆ partOf x := by
          intro A hA; simp only [Finset.mem_insert, Finset.mem_singleton] at hA
          rcases hA with rfl | rfl | rfl
          · exact Finset.mem_image.mpr ⟨b₁, hb₁S, rfl⟩
          · exact Finset.mem_image.mpr ⟨b₂, hb₂S, rfl⟩
          · exact Finset.mem_image.mpr ⟨b₃, hb₃S, rfl⟩
        have hc3 : ({A₁, A₂, A₃} : Finset (Finset Grid)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hA12, hA13]), Finset.card_pair hA23]
        linarith [Finset.card_le_card hsub]
      refine ⟨h3, ?_, ?_, ?_⟩
      · intro A hA
        rcases Finset.mem_image.mp hA with ⟨b, hbS, rfl⟩
        exact ⟨b, Finset.mem_filter.mpr ⟨hbS, .refl _⟩⟩
      · intro A hA B hB hne
        rcases Finset.mem_image.mp hA with ⟨a, _, rfl⟩
        rcases Finset.mem_image.mp hB with ⟨b, _, rfl⟩
        rw [Finset.disjoint_left]
        intro c hcA hcB
        apply hne
        have hra := (Finset.mem_filter.mp hcA).2
        have hrb := (Finset.mem_filter.mp hcB).2
        ext d; simp only [Finset.mem_filter]
        exact ⟨fun ⟨hd, h⟩ => ⟨hd, hrb.trans (hra.symm.trans h)⟩,
          fun ⟨hd, h⟩ => ⟨hd, hra.trans (hrb.symm.trans h)⟩⟩
      · ext b
        simp only [partOf, Finset.mem_biUnion, Finset.mem_image, id_eq]
        exact ⟨fun ⟨_, ⟨_, _, rfl⟩, hb⟩ => (Finset.mem_filter.mp hb).1,
          fun hbS => ⟨S.filter fun b' => (delGraph η x).Reachable b b',
            ⟨b, hbS, rfl⟩, Finset.mem_filter.mpr ⟨hbS, .refl _⟩⟩⟩
    -- Key compatibility + injectivity lemma for `x ≠ y ∈ Tx`:
    -- There exist `A ∈ partOf x, B ∈ partOf y` with `S \ A ⊆ B` AND `partOf x ≠ partOf y`!
    have hxy_prop : ∀ x ∈ Tx, ∀ y ∈ Tx, x ≠ y →
        (∃ A ∈ partOf x, ∃ B ∈ partOf y, S \ A ⊆ B) ∧ partOf x ≠ partOf y := by
      intro x hx y hy hne
      have hxT := (Finset.mem_filter.mp hx).1
      have hyT := (Finset.mem_filter.mp hy).1
      have hxS : clBdy x = S := (Finset.mem_filter.mp hx).2
      have hyS : clBdy y = S := (Finset.mem_filter.mp hy).2
      -- First `x` and `y` are reachable in `primalGraph η` (since `S` is nonempty)
      have hS_ne : S.Nonempty := by
        rcases hpart_valid x hx with ⟨h3, hneA, _, hunion⟩
        rcases Finset.card_pos.mp (by omega : 0 < (partOf x).card) with ⟨A, hA⟩
        rcases hneA A hA with ⟨b, hb⟩
        exact ⟨b, by rw [← hunion]; exact Finset.mem_biUnion.mpr ⟨A, hA, hb⟩⟩
      rcases hS_ne with ⟨b₀, hb₀⟩
      have hxy_reach : (primalGraph η).Reachable x y := by
        have h1 : (primalGraph η).Reachable x b₀ := (Finset.mem_filter.mp (hxS.symm ▸ hb₀)).2
        have h2 : (primalGraph η).Reachable y b₀ := (Finset.mem_filter.mp (hyS.symm ▸ hb₀)).2
        exact h1.trans h2.symm
      -- Key helper: any `s ∈ S` is reachable from `x` in `primalGraph η`; taking a simple path from `x` to `s`
      -- avoids `x` after the first step; if `¬ (delGraph η x).Reachable s y`, that path avoids `y` too!
      have havoid : ∀ {u v z : Grid}, u ≠ v → u ≠ z → v ≠ z →
          (primalGraph η).Reachable u z → ¬ (delGraph η u).Reachable z v →
          (delGraph η v).Reachable z u := by
        intro u v z huv huz hvz ⟨p⟩ hnot
        -- Convert `p` to a simple path `q` from `u` to `z`
        let q := p.toPath
        have hq_path := q.property
        -- `q.val` starts at `u` and ends at `z`; since `u ≠ z`, `q.val = .cons hadj q'` where `u ∉ q'.support`
        cases hqv : q.val with
        | nil => exact absurd rfl huz
        | @cons _ u₁ _ hadj q' =>
          have hnodup : (u :: q'.support).Nodup := by
            have := hq_path.support_nodup
            rwa [hqv, SimpleGraph.Walk.support_cons] at this
          have hu_not : u ∉ q'.support := (List.nodup_cons.mp hnodup).1
          -- If `v ∈ q'.support`, then `q'` connects `v` to `z` avoiding `u`, so `(delGraph η u).Reachable z v`!
          have hv_not : v ∉ q'.support := by
            intro hv_mem
            -- Take suffix of `q'` from `v` to `z`
            have hsuf : ∀ {a b : Grid} (r : (primalGraph η).Walk a b),
                u ∉ r.support → v ∈ r.support → (delGraph η u).Reachable v b := by
              intro a b r
              induction r with
              | nil =>
                intro _ hv; simp at hv; subst hv; exact .refl _
              | @cons a b' c hadj' r' ihr =>
                intro hu' hv'
                have ha_ne : a ≠ u := fun h => hu' (by simp [h])
                have hb'_ne : b' ≠ u := fun h =>
                  hu' (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ (h ▸ r'.start_mem_support))
                have hu'' : u ∉ r'.support := fun h => hu' (by simp [h])
                rcases List.mem_cons.mp hv' with rfl | hv''
                · have hwalk : ∀ {a₁ b₁ : Grid} (s : (primalGraph η).Walk a₁ b₁),
                      u ∉ s.support → (delGraph η u).Reachable a₁ b₁ := by
                    intro a₁ b₁ s
                    induction s with
                    | nil => intro _; exact .refl _
                    | @cons a₁ b₂ c₁ ha' s' ihs =>
                      intro hus
                      have h1 : a₁ ≠ u := fun h => hus (by simp [h])
                      have h2 : b₂ ≠ u := fun h =>
                        hus (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ (h ▸ s'.start_mem_support))
                      exact (SimpleGraph.Adj.reachable (G := delGraph η u) ⟨ha', h1, h2⟩).trans
                        (ihs fun h => hus (by simp [h]))
                  exact hwalk (.cons hadj' r') hu'
                · exact ihr hu'' hv''
            exact hnot (hsuf q' hu_not hv_mem).symm
          -- Hence `v ∉ (u :: q'.support)`, so `q.val` is a walk in `delGraph η v`!
          have hv_not_all : v ∉ q.val.support := by
            rw [hqv, SimpleGraph.Walk.support_cons]
            intro h; rcases List.mem_cons.mp h with h1 | h2
            · exact huv h1.symm
            · exact hv_not h2
          have hwalk_v : ∀ {a₁ b₁ : Grid} (s : (primalGraph η).Walk a₁ b₁),
              v ∉ s.support → (delGraph η v).Reachable a₁ b₁ := by
            intro a₁ b₁ s
            induction s with
            | nil => intro _; exact .refl _
            | @cons a₁ b₂ c₁ ha' s' ihs =>
              intro hvs
              have h1 : a₁ ≠ v := fun h => hvs (by simp [h])
              have h2 : b₂ ≠ v := fun h =>
                hvs (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ (h ▸ s'.start_mem_support))
              exact (SimpleGraph.Adj.reachable (G := delGraph η v) ⟨ha', h1, h2⟩).trans
                (ihs fun h => hvs (by simp [h]))
          exact (hwalk_v q.val hv_not_all).symm
      -- Pick a boundary vertex `s_y ∈ S` in the component of `y` in `delGraph η x`, AND
      -- a boundary vertex `s_x ∈ S` in the component of `x` in `delGraph η y`!
      -- Even better: `y` is a trifurcation, so `y` has 3 neighbors in 3 distinct infinite components of `delGraph η y`;
      -- at most ONE of those 3 components can contain `x`, so at least TWO do NOT contain `x`,
      -- giving TWO boundary vertices `c₁, c₂ ∈ S` in DIFFERENT parts of `partOf y` that are BOTH reachable to `y` in `delGraph η x`!
      have hxBox : x ∈ boxVerts (n - 1) := (Finset.mem_filter.mp hxT).1
      have hyBox : y ∈ boxVerts (n - 1) := (Finset.mem_filter.mp hyT).1
      have hx_not_bdy : ∀ s ∈ S, s ≠ x := by
        intro s hs hEq
        subst hEq
        have hsB := (Finset.mem_filter.mp (hxS.symm ▸ hs)).1
        have h1 := (Finset.mem_filter.mp hsB).2
        rw [mem_boxVerts_iff_max] at hxBox; omega
      have hy_not_bdy : ∀ s ∈ S, s ≠ y := by
        intro s hs hEq
        subst hEq
        have hsB := (Finset.mem_filter.mp (hyS.symm ▸ hs)).1
        have h1 := (Finset.mem_filter.mp hsB).2
        rw [mem_boxVerts_iff_max] at hyBox; omega
      -- Find `c₁, c₂ ∈ S` with `(delGraph η x).Reachable c₁ y`, `(delGraph η x).Reachable c₂ y`,
      -- and `¬ (delGraph η y).Reachable c₁ c₂`!
      have hc_ex : ∃ c₁ ∈ S, ∃ c₂ ∈ S,
          (delGraph η x).Reachable c₁ y ∧ (delGraph η x).Reachable c₂ y ∧
          ¬ (delGraph η y).Reachable c₁ c₂ := by
        rcases (Finset.mem_filter.mp hyT).2 with ⟨v₁, v₂, v₃, ha1, ha2, ha3, hi1, hi2, hi3, hd12, hd23, hd13⟩
        have hnb_box : ∀ v, (primalGraph η).Adj y v → v ∈ boxVerts n := by
          intro v hadj
          rw [mem_boxVerts] at hyBox ⊢
          rcases hadj with ⟨rfl, _⟩ | ⟨h, _⟩ | ⟨rfl, _⟩ | ⟨h, _⟩ <;>
            simp only [Prod.ext_iff] at * <;> omega
        rcases hreach_bdy y hyBox v₁ (hnb_box v₁ ha1) hi1 with ⟨b₁, hb₁, hrb₁⟩
        rcases hreach_bdy y hyBox v₂ (hnb_box v₂ ha2) hi2 with ⟨b₂, hb₂, hrb₂⟩
        rcases hreach_bdy y hyBox v₃ (hnb_box v₃ ha3) hi3 with ⟨b₃, hb₃, hrb₃⟩
        have hb₁S : b₁ ∈ S := by rw [← hyS]; exact Finset.mem_filter.mpr ⟨hb₁, ha1.reachable.trans (hdel_le y _ _ hrb₁)⟩
        have hb₂S : b₂ ∈ S := by rw [← hyS]; exact Finset.mem_filter.mpr ⟨hb₂, ha2.reachable.trans (hdel_le y _ _ hrb₂)⟩
        have hb₃S : b₃ ∈ S := by rw [← hyS]; exact Finset.mem_filter.mpr ⟨hb₃, ha3.reachable.trans (hdel_le y _ _ hrb₃)⟩
        have h12 : ¬ (delGraph η y).Reachable b₁ b₂ := fun h => hd12 (hrb₁.trans (h.trans hrb₂.symm))
        have h23 : ¬ (delGraph η y).Reachable b₂ b₃ := fun h => hd23 (hrb₂.trans (h.trans hrb₃.symm))
        have h13 : ¬ (delGraph η y).Reachable b₁ b₃ := fun h => hd13 (hrb₁.trans (h.trans hrb₃.symm))
        -- Among `b₁, b₂, b₃`, at most one can satisfy `(delGraph η y).Reachable b_i x`!
        by_cases hx1 : (delGraph η y).Reachable b₁ x
        · have hx2 : ¬ (delGraph η y).Reachable b₂ x := fun h => h12 (hx1.trans h.symm)
          have hx3 : ¬ (delGraph η y).Reachable b₃ x := fun h => h13 (hx1.trans h.symm)
          exact ⟨b₂, hb₂S, b₃, hb₃S,
            havoid hne.symm (hy_not_bdy b₂ hb₂S).symm (hx_not_bdy b₂ hb₂S).symm
              (ha2.reachable.trans (hdel_le y _ _ hrb₂)) hx2,
            havoid hne.symm (hy_not_bdy b₃ hb₃S).symm (hx_not_bdy b₃ hb₃S).symm
              (ha3.reachable.trans (hdel_le y _ _ hrb₃)) hx3, h23⟩
        · by_cases hx2 : (delGraph η y).Reachable b₂ x
          · have hx3 : ¬ (delGraph η y).Reachable b₃ x := fun h => h23 (hx2.trans h.symm)
            exact ⟨b₁, hb₁S, b₃, hb₃S,
              havoid hne.symm (hy_not_bdy b₁ hb₁S).symm (hx_not_bdy b₁ hb₁S).symm
                (ha1.reachable.trans (hdel_le y _ _ hrb₁)) hx1,
              havoid hne.symm (hy_not_bdy b₃ hb₃S).symm (hx_not_bdy b₃ hb₃S).symm
                (ha3.reachable.trans (hdel_le y _ _ hrb₃)) hx3, h13⟩
          · exact ⟨b₁, hb₁S, b₂, hb₂S,
              havoid hne.symm (hy_not_bdy b₁ hb₁S).symm (hx_not_bdy b₁ hb₁S).symm
                (ha1.reachable.trans (hdel_le y _ _ hrb₁)) hx1,
              havoid hne.symm (hy_not_bdy b₂ hb₂S).symm (hx_not_bdy b₂ hb₂S).symm
                (ha2.reachable.trans (hdel_le y _ _ hrb₂)) hx2, h12⟩
      -- Symmetrically, find `d₁ ∈ S` with `(delGraph η y).Reachable d₁ x`!
      have hd_ex : ∃ d₁ ∈ S, (delGraph η y).Reachable d₁ x := by
        rcases (Finset.mem_filter.mp hxT).2 with ⟨v₁, v₂, _, ha1, ha2, _, hi1, hi2, _, hd12, _, _⟩
        have hnb_box : ∀ v, (primalGraph η).Adj x v → v ∈ boxVerts n := by
          intro v hadj
          rw [mem_boxVerts] at hxBox ⊢
          rcases hadj with ⟨rfl, _⟩ | ⟨h, _⟩ | ⟨rfl, _⟩ | ⟨h, _⟩ <;>
            simp only [Prod.ext_iff] at * <;> omega
        rcases hreach_bdy x hxBox v₁ (hnb_box v₁ ha1) hi1 with ⟨b₁, hb₁, hrb₁⟩
        rcases hreach_bdy x hxBox v₂ (hnb_box v₂ ha2) hi2 with ⟨b₂, hb₂, hrb₂⟩
        have hb₁S : b₁ ∈ S := by rw [← hxS]; exact Finset.mem_filter.mpr ⟨hb₁, ha1.reachable.trans (hdel_le x _ _ hrb₁)⟩
        have hb₂S : b₂ ∈ S := by rw [← hxS]; exact Finset.mem_filter.mpr ⟨hb₂, ha2.reachable.trans (hdel_le x _ _ hrb₂)⟩
        have h12 : ¬ (delGraph η x).Reachable b₁ b₂ := fun h => hd12 (hrb₁.trans (h.trans hrb₂.symm))
        by_cases hy1 : (delGraph η x).Reachable b₁ y
        · have hy2 : ¬ (delGraph η x).Reachable b₂ y := fun h => h12 (hy1.trans h.symm)
          exact ⟨b₂, hb₂S, havoid hne (hx_not_bdy b₂ hb₂S).symm (hy_not_bdy b₂ hb₂S).symm
            (ha2.reachable.trans (hdel_le x _ _ hrb₂)) hy2⟩
        · exact ⟨b₁, hb₁S, havoid hne (hx_not_bdy b₁ hb₁S).symm (hy_not_bdy b₁ hb₁S).symm
            (ha1.reachable.trans (hdel_le x _ _ hrb₁)) hy1⟩
      rcases hc_ex with ⟨c₁, hc₁S, c₂, hc₂S, hc₁y, hc₂y, hc12⟩
      rcases hd_ex with ⟨d₁, hd₁S, hd₁x⟩
      let A : Finset Grid := S.filter fun b => (delGraph η x).Reachable c₁ b
      let B : Finset Grid := S.filter fun b => (delGraph η y).Reachable d₁ b
      refine ⟨⟨A, Finset.mem_image.mpr ⟨c₁, hc₁S, rfl⟩, B, Finset.mem_image.mpr ⟨d₁, hd₁S, rfl⟩, ?_⟩, ?_⟩
      · intro s hs
        rw [Finset.mem_sdiff] at hs
        have hs_noty : ¬ (delGraph η x).Reachable s y := fun hsy =>
          hs.2 (Finset.mem_filter.mpr ⟨hs.1, hc₁y.trans hsy.symm⟩)
        have hs_rx : (primalGraph η).Reachable x s := (Finset.mem_filter.mp (hxS.symm ▸ hs.1)).2
        have hsy_x : (delGraph η y).Reachable s x :=
          havoid hne (hx_not_bdy s hs.1).symm (hy_not_bdy s hs.1).symm hs_rx hs_noty
        exact Finset.mem_filter.mpr ⟨hs.1, hd₁x.trans hsy_x.symm⟩
      · -- `partOf x ≠ partOf y` because `c₁, c₂ ∈ A ∈ partOf x` yet `¬ (delGraph η y).Reachable c₁ c₂`!
        intro hEq
        have hA_in_y : A ∈ partOf y := hEq ▸ Finset.mem_image.mpr ⟨c₁, hc₁S, rfl⟩
        rcases Finset.mem_image.mp hA_in_y with ⟨b, _, hbA⟩
        have hc₁A : c₁ ∈ A := Finset.mem_filter.mpr ⟨hc₁S, .refl _⟩
        have hc₂A : c₂ ∈ A := Finset.mem_filter.mpr ⟨hc₂S, hc₁y.trans hc₂y.symm⟩
        rw [← hbA] at hc₁A hc₂A
        exact hc12 ((Finset.mem_filter.mp hc₁A).2.symm.trans (Finset.mem_filter.mp hc₂A).2)
    let ℱ : Finset (Finset (Finset Grid)) := Tx.image partOf
    have hinj : Set.InjOn partOf (Tx : Set Grid) := fun x hx y hy hEq => by
      by_contra hne
      exact (hxy_prop x hx y hy hne).2 hEq
    have hℱ_card : ℱ.card = Tx.card := Finset.card_image_of_injOn hinj
    have hℱ_part : ∀ p ∈ ℱ, 3 ≤ p.card ∧ (∀ A ∈ p, A.Nonempty) ∧
        (∀ A ∈ p, ∀ B ∈ p, A ≠ B → Disjoint A B) ∧ p.biUnion id = S := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
      exact hpart_valid x hx
    have hℱ_comp : ∀ p ∈ ℱ, ∀ q ∈ ℱ, p ≠ q → ∃ A ∈ p, ∃ B ∈ q, S \ A ⊆ B := by
      intro p hp q hq hne
      rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp hq with ⟨y, hy, rfl⟩
      have hxy : x ≠ y := fun h => hne (by rw [h])
      exact (hxy_prop x hx y hy hxy).1
    have hℱ_ne : ℱ.Nonempty := hTx_ne.image partOf
    have hbound := card_laminar_three_partitions ℱ.card S ℱ le_rfl hℱ_part hℱ_comp hℱ_ne
    change Tx.card ≤ S.card
    omega
  -- Sum over all clusters `S ∈ clusters`
  have hT_eq : T.card = ∑ S ∈ clusters, (T.filter fun x => clBdy x = S).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_filter, clusters, Finset.mem_image]
      exact ⟨fun hx => ⟨clBdy x, ⟨x, hx, rfl⟩, hx, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
    · intro S₁ _ S₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
  have hS_sub : clusters.biUnion id ⊆ bdyVerts n := by
    intro b hb
    rcases Finset.mem_biUnion.mp hb with ⟨S, hS, hbS⟩
    rcases Finset.mem_image.mp hS with ⟨x, _, rfl⟩
    exact (Finset.mem_filter.mp hbS).1
  calc T.card = ∑ S ∈ clusters, (T.filter fun x => clBdy x = S).card := hT_eq
    _ ≤ ∑ S ∈ clusters, S.card := Finset.sum_le_sum hper_cl
    _ = (clusters.biUnion id).card := (Finset.card_biUnion hdisj_cl).symm
    _ ≤ (bdyVerts n).card := Finset.card_le_card hS_sub

/-- Therefore `nu {η | IsTrif η (0, 0)} = 0` (contradicting quadratic vs linear growth in `n`). -/
lemma nu_IsTrif_zero : nu {η | IsTrif η (0, 0)} = 0 := by
  by_contra hne
  set δ : ℝ≥0∞ := nu {η | IsTrif η (0, 0)}
  have hδ_pos : 0 < δ := pos_iff_ne_zero.mpr hne
  have hδ_real_pos : 0 < δ.toReal := ENNReal.toReal_pos hδ_pos.ne' (measure_ne_top _ _)
  -- For every `n ≥ 2`, `(2n - 1)^2 * δ ≤ 8n + 4`
  have hbound : ∀ n : ℕ, 2 ≤ n → (((2 * (n - 1) + 1) ^ 2 : ℕ) : ℝ) * δ.toReal ≤ (8 * n + 4 : ℝ) := by
    intro n hn
    have hsum : (∑ x ∈ boxVerts (n - 1), nu {η | IsTrif η x}) ≤ ((bdyVerts n).card : ℝ≥0∞) := by
      have hind : ∀ x ∈ boxVerts (n - 1),
          nu {η | IsTrif η x} = ∫⁻ η, Set.indicator {η | IsTrif η x} (fun _ => (1 : ℝ≥0∞)) η ∂nu := by
        intro x _
        rw [lintegral_indicator (measurableSet_IsTrif x), lintegral_one, Measure.restrict_apply_univ]
      calc ∑ x ∈ boxVerts (n - 1), nu {η | IsTrif η x}
          = ∑ x ∈ boxVerts (n - 1), ∫⁻ η, Set.indicator {η | IsTrif η x} (fun _ => (1 : ℝ≥0∞)) η ∂nu :=
            Finset.sum_congr rfl hind
        _ = ∫⁻ η, (∑ x ∈ boxVerts (n - 1), Set.indicator {η | IsTrif η x} (fun _ => (1 : ℝ≥0∞)) η) ∂nu :=
            (lintegral_finsetSum _ fun x _ =>
              measurable_const.indicator (measurableSet_IsTrif x)).symm
        _ ≤ ∫⁻ _η, ((bdyVerts n).card : ℝ≥0∞) ∂nu := by
            refine lintegral_mono fun η => ?_
            classical
            have hpt : (∑ x ∈ boxVerts (n - 1),
                Set.indicator {η | IsTrif η x} (fun _ => (1 : ℝ≥0∞)) η) =
                (((boxVerts (n - 1)).filter fun x => IsTrif η x).card : ℝ≥0∞) := by
              rw [Finset.card_filter, Nat.cast_sum]
              refine Finset.sum_congr rfl fun x _ => ?_
              by_cases hx : IsTrif η x <;> simp [Set.indicator, hx]
            rw [hpt]
            exact Nat.cast_le.mpr (card_trif_le_bdyVerts η n hn)
        _ = ((bdyVerts n).card : ℝ≥0∞) := by simp
    simp_rw [nu_IsTrif_eq] at hsum
    rw [Finset.sum_const, nsmul_eq_mul, card_boxVerts] at hsum
    have hle := le_trans hsum (Nat.cast_le.mpr (card_bdyVerts_le n))
    have htr := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at htr
    push_cast at htr ⊢
    exact htr
  -- Pick `n` large enough that `(2*(n-1)+1)^2 * δ.toReal > 8*n + 4`
  rcases exists_nat_gt (10 / δ.toReal + 4) with ⟨n, hn⟩
  have hn2 : 2 ≤ n := by
    have : (2 : ℝ) < (n : ℝ) := by linarith [div_pos (by norm_num : (0 : ℝ) < 10) hδ_real_pos]
    exact_mod_cast this.le
  have hb := hbound n hn2
  have hn_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    simpa using (Nat.cast_sub (R := ℝ) (by omega : 1 ≤ n))
  push_cast at hb
  rw [hn_cast] at hb
  have h1 : (n : ℝ) > 10 / δ.toReal + 4 := hn
  have h2 : (n : ℝ) * δ.toReal > 10 + 4 * δ.toReal := by
    have := mul_lt_mul_of_pos_right h1 hδ_real_pos
    field_simp [hδ_real_pos.ne'] at this
    linarith
  have h3 : (2 * ((n : ℝ) - 1) + 1) ^ 2 ≥ (n : ℝ) * (n : ℝ) := by nlinarith
  have h4 : ((n : ℝ) * (n : ℝ)) * δ.toReal ≤ 8 * (n : ℝ) + 4 := by
    calc (n : ℝ) * (n : ℝ) * δ.toReal ≤ (2 * ((n : ℝ) - 1) + 1) ^ 2 * δ.toReal :=
          mul_le_mul_of_nonneg_right h3 hδ_real_pos.le
      _ ≤ 8 * (n : ℝ) + 4 := hb
  have h5 : (n : ℝ) ≥ 4 := by linarith [div_pos (by norm_num : (0 : ℝ) < 10) hδ_real_pos]
  nlinarith

/-! #### Explicit comb-tree construction: `nu (AtLeastKInf 3) = 1 → 0 < nu {η | IsTrif η (0, 0)}` -/

/-- Bonds with at least one endpoint in `boxVerts (R - 1)` (for `R ≥ 2`). -/
def innerBonds (R : ℕ) : Finset Bond :=
  ((Finset.Icc (-(R : ℤ)) ((R : ℤ) - 1) ×ˢ Finset.Icc (-(R : ℤ) + 1) ((R : ℤ) - 1)).image fun p => (p, false)) ∪
  ((Finset.Icc (-(R : ℤ) + 1) ((R : ℤ) - 1) ×ˢ Finset.Icc (-(R : ℤ)) ((R : ℤ) - 1)).image fun p => (p, true))

/-- Non-corner boundary vertices of `boxVerts R` (`R ≥ 2`). -/
def sideBdy (R : ℕ) : Finset Grid :=
  (bdyVerts R).filter fun v => min |v.1| |v.2| ≤ (R : ℤ) - 1

/-- Unique inward neighbor in `boxVerts (R - 1)` of `v ∈ sideBdy R`. -/
def inward (R : ℕ) (v : Grid) : Grid :=
  if v.1 = (R : ℤ) then (v.1 - 1, v.2)
  else if v.1 = -(R : ℤ) then (v.1 + 1, v.2)
  else if v.2 = (R : ℤ) then (v.1, v.2 - 1)
  else (v.1, v.2 + 1)

/-- Unique spoke bond in `innerBonds R` connecting `v ∈ sideBdy R` to `inward R v`. -/
def spoke (R : ℕ) (v : Grid) : Bond :=
  if v.1 = (R : ℤ) then ((v.1 - 1, v.2), false)
  else if v.1 = -(R : ℤ) then ((v.1, v.2), false)
  else if v.2 = (R : ℤ) then ((v.1, v.2 - 1), true)
  else ((v.1, v.2), true)

/-- Comb spanning tree bonds on `boxVerts (R - 1)`: all vertical bonds inside `boxVerts (R - 1)`
    plus horizontal bonds on `y = 0`. -/
def combBonds (R : ℕ) : Finset Bond :=
  ((Finset.Icc (-(R : ℤ) + 1) ((R : ℤ) - 1) ×ˢ Finset.Icc (-(R : ℤ) + 1) ((R : ℤ) - 2)).image fun p => (p, true)) ∪
  ((Finset.Icc (-(R : ℤ) + 1) ((R : ℤ) - 2)).image fun a => ((a, 0), false))

/-- Outer graph using ONLY bonds outside `innerBonds R`. -/
def outGraph (R : ℕ) (η : Config) : SimpleGraph Grid where
  Adj u v :=
    (v = (u.1 + 1, u.2) ∧ (u, false) ∉ innerBonds R ∧ η (u, false) = true) ∨
    (u = (v.1 + 1, v.2) ∧ (v, false) ∉ innerBonds R ∧ η (v, false) = true) ∨
    (v = (u.1, u.2 + 1) ∧ (u, true) ∉ innerBonds R ∧ η (u, true) = true) ∨
    (u = (v.1, v.2 + 1) ∧ (v, true) ∉ innerBonds R ∧ η (v, true) = true)
  symm := ⟨fun _ _ h => by
    rcases h with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
      have := congrArg Prod.fst h <;> have := congrArg Prod.snd h <;> omega⟩

def InInfOut (R : ℕ) (η : Config) (v : Grid) : Prop :=
  ∀ M : ℕ, ∃ u : Grid, (M : ℤ) < max |u.1| |u.2| ∧ (outGraph R η).Reachable v u

lemma measurableSet_outAdj (R : ℕ) (u v : Grid) : MeasurableSet {η : Config | (outGraph R η).Adj u v} := by
  have hb : ∀ e : Bond, MeasurableSet {η : Config | η e = true} := fun e =>
    show MeasurableSet ((fun η : Config => η e) ⁻¹' {true}) from
      measurable_pi_apply e (MeasurableSet.singleton true)
  change MeasurableSet {η : Config |
    (v = (u.1 + 1, u.2) ∧ (u, false) ∉ innerBonds R ∧ η (u, false) = true) ∨
    (u = (v.1 + 1, v.2) ∧ (v, false) ∉ innerBonds R ∧ η (v, false) = true) ∨
    (v = (u.1, u.2 + 1) ∧ (u, true) ∉ innerBonds R ∧ η (u, true) = true) ∨
    (u = (v.1, v.2 + 1) ∧ (v, true) ∉ innerBonds R ∧ η (v, true) = true)}
  exact ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter (hb _))).union
    (((MeasurableSet.const _).inter ((MeasurableSet.const _).inter (hb _))).union
      (((MeasurableSet.const _).inter ((MeasurableSet.const _).inter (hb _))).union
        ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter (hb _)))))

lemma measurableSet_InInfOut (R : ℕ) (v : Grid) : MeasurableSet {η : Config | InInfOut R η v} := by
  have hEq : {η : Config | InInfOut R η v} =
      ⋂ M : ℕ, ⋃ u : Grid, {η | (M : ℤ) < max |u.1| |u.2|} ∩ {η | (outGraph R η).Reachable v u} := by
    ext η; simp [InInfOut]
  rw [hEq]
  exact MeasurableSet.iInter fun M => MeasurableSet.iUnion fun u =>
    (MeasurableSet.const _).inter (measurableSet_reachable_of_adj (measurableSet_outAdj R) v u)

/-- Parent map on `boxVerts (R - 1) ∪ sideBdy R` toward `(0, 0)` along the comb tree + spokes. -/
def treePar (R : ℕ) (v : Grid) : Grid :=
  if v ∈ sideBdy R then inward R v
  else if 0 < v.2 then (v.1, v.2 - 1)
  else if v.2 < 0 then (v.1, v.2 + 1)
  else if 0 < v.1 then (v.1 - 1, 0)
  else if v.1 < 0 then (v.1 + 1, 0)
  else (0, 0)

def gridDepth (v : Grid) : ℕ := v.1.natAbs + v.2.natAbs

lemma inward_mem_box {R : ℕ} (hR : 2 ≤ R) {v : Grid} (hv : v ∈ sideBdy R) :
    inward R v ∈ boxVerts (R - 1) := by
  rw [sideBdy, Finset.mem_filter, bdyVerts, Finset.mem_filter, mem_boxVerts] at hv
  rcases hv with ⟨⟨⟨h1, h2, h3, h4⟩, hmax⟩, hmin⟩
  rw [mem_boxVerts]
  unfold inward
  split_ifs with c1 c2 c3
  · have ha1 : |v.1| = (R : ℤ) := by rw [c1, abs_of_nonneg (by omega)]
    rw [ha1] at hmin
    have hle : |v.2| ≤ (R : ℤ) - 1 := by omega
    rw [abs_le] at hle; omega
  · have ha1 : |v.1| = (R : ℤ) := by rw [c2, abs_neg, abs_of_nonneg (by omega)]
    rw [ha1] at hmin
    have hle : |v.2| ≤ (R : ℤ) - 1 := by omega
    rw [abs_le] at hle; omega
  · have ha2 : |v.2| = (R : ℤ) := by rw [c3, abs_of_nonneg (by omega)]
    rw [ha2] at hmin
    have hle : |v.1| ≤ (R : ℤ) - 1 := by omega
    rw [abs_le] at hle; omega
  · have hv2 : v.2 = -(R : ℤ) := by
      rcases max_choice |v.1| |v.2| with hm | hm <;> rw [hm] at hmax
      · rcases eq_or_eq_neg_of_abs_eq hmax with h | h <;> contradiction
      · rcases eq_or_eq_neg_of_abs_eq hmax with h | h
        · exact absurd h c3
        · exact h
    have ha2 : |v.2| = (R : ℤ) := by rw [hv2, abs_neg, abs_of_nonneg (by omega)]
    rw [ha2] at hmin
    have hle : |v.1| ≤ (R : ℤ) - 1 := by omega
    rw [abs_le] at hle; omega

lemma gridDepth_treePar_lt {R : ℕ} (hR : 2 ≤ R) {v : Grid}
    (_hv : v ∈ boxVerts (R - 1) ∨ v ∈ sideBdy R) (hne : v ≠ (0, 0)) :
    gridDepth (treePar R v) < gridDepth v := by
  unfold treePar gridDepth
  by_cases hs : v ∈ sideBdy R
  · simp only [hs, ↓reduceIte]
    rw [sideBdy, Finset.mem_filter, bdyVerts, Finset.mem_filter, mem_boxVerts] at hs
    rcases hs with ⟨⟨⟨h1, h2, h3, h4⟩, hmax⟩, hmin⟩
    unfold inward
    split_ifs with c1 c2 c3
    · omega
    · omega
    · omega
    · have hv2 : v.2 = -(R : ℤ) := by
        rcases max_choice |v.1| |v.2| with hm | hm <;> rw [hm] at hmax
        · rcases eq_or_eq_neg_of_abs_eq hmax with h | h <;> contradiction
        · rcases eq_or_eq_neg_of_abs_eq hmax with h | h
          · exact absurd h c3
          · exact h
      omega
  · simp only [hs, ↓reduceIte]
    split_ifs <;> simp_all [Prod.ext_iff] <;> omega

lemma treePar_mem_box {R : ℕ} (hR : 2 ≤ R) {v : Grid}
    (hv : v ∈ boxVerts (R - 1) ∨ v ∈ sideBdy R) :
    treePar R v ∈ boxVerts (R - 1) := by
  unfold treePar
  by_cases hs : v ∈ sideBdy R
  · simp only [hs, ↓reduceIte]; exact inward_mem_box hR hs
  · simp only [hs, ↓reduceIte]
    have hbox : v ∈ boxVerts (R - 1) := hv.resolve_right hs
    rw [mem_boxVerts] at hbox ⊢
    split_ifs <;> simp_all <;> omega

/-- List of iterates `v, treePar R v, ...` up to `gridDepth v` steps (ending at `(0, 0)`). -/
def ancFinset (R : ℕ) (v : Grid) : Finset Grid :=
  (Finset.range (gridDepth v + 1)).image fun k => (treePar R)^[k] v

lemma treePar_iter_zero {R : ℕ} (hR : 2 ≤ R) :
    ∀ d : ℕ, ∀ v : Grid, gridDepth v ≤ d →
      (v ∈ boxVerts (R - 1) ∨ v ∈ sideBdy R) →
      (treePar R)^[d] v = (0, 0) := by
  intro d
  induction d with
  | zero =>
    intro v hd _
    have h0 : v.1 = 0 ∧ v.2 = 0 := by unfold gridDepth at hd; omega
    exact Prod.ext h0.1 h0.2
  | succ d ih =>
    intro v hd hv
    by_cases h0 : v = (0, 0)
    · subst h0
      have hfix : treePar R (0, 0) = (0, 0) := by
        have hnot : (0, 0) ∉ sideBdy R := by
          rw [sideBdy, Finset.mem_filter, bdyVerts, Finset.mem_filter]
          intro h; simp at h; omega
        simp [treePar, hnot]
      rw [Function.iterate_succ_apply, hfix]
      exact ih (0, 0) (by simp [gridDepth]) (Or.inl (mem_boxVerts.mpr (by omega)))
    · rw [Function.iterate_succ_apply]
      have hlt := gridDepth_treePar_lt hR hv h0
      exact ih (treePar R v) (by omega) (Or.inl (treePar_mem_box hR hv))

lemma mem_ancFinset_iff {R : ℕ} (hR : 2 ≤ R) {v : Grid}
    (hv : v ∈ boxVerts (R - 1) ∨ v ∈ sideBdy R) (u : Grid) :
    u ∈ ancFinset R v ↔ ∃ k : ℕ, (treePar R)^[k] v = u := by
  constructor
  · intro h
    rcases Finset.mem_image.mp h with ⟨k, _, rfl⟩
    exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    by_cases hk : k ≤ gridDepth v
    · exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
    · have h0 : (treePar R)^[k] v = (0, 0) := treePar_iter_zero hR k v (by omega) hv
      have h0' : (treePar R)^[gridDepth v] v = (0, 0) := treePar_iter_zero hR (gridDepth v) v le_rfl hv
      rw [h0, ← h0']
      exact Finset.mem_image.mpr ⟨gridDepth v, Finset.mem_range.mpr (by omega), rfl⟩

/-- Branch of `v` relative to vertex `x` (`v ≠ x`):
    `none` if `x ∉ ancFinset R v`; `some c` where `c` is the child of `x` on the path from `v` to `x`. -/
def branchOf (R : ℕ) (x v : Grid) : Option Grid :=
  if _h : x ∈ ancFinset R v ∧ v ≠ x then
    some ((treePar R)^[gridDepth v - gridDepth x - 1] v)
  else none

lemma gridDepth_treePar_eq {R : ℕ} (hR : 2 ≤ R) {v : Grid}
    (_hv : v ∈ boxVerts (R - 1) ∨ v ∈ sideBdy R) (hne : v ≠ (0, 0)) :
    gridDepth (treePar R v) + 1 = gridDepth v := by
  unfold treePar gridDepth
  by_cases hs : v ∈ sideBdy R
  · simp only [hs, ↓reduceIte]
    rw [sideBdy, Finset.mem_filter, bdyVerts, Finset.mem_filter, mem_boxVerts] at hs
    rcases hs with ⟨⟨⟨h1, h2, h3, h4⟩, hmax⟩, hmin⟩
    unfold inward
    split_ifs with c1 c2 c3
    · omega
    · omega
    · omega
    · have hv2 : v.2 = -(R : ℤ) := by
        rcases max_choice |v.1| |v.2| with hm | hm <;> rw [hm] at hmax
        · rcases eq_or_eq_neg_of_abs_eq hmax with h | h <;> contradiction
        · rcases eq_or_eq_neg_of_abs_eq hmax with h | h
          · exact absurd h c3
          · exact h
      omega
  · simp only [hs, ↓reduceIte]
    split_ifs <;> simp_all [Prod.ext_iff] <;> omega

lemma gridDepth_iter_eq {R : ℕ} (hR : 2 ≤ R) :
    ∀ k : ℕ, ∀ v : Grid, k ≤ gridDepth v → (v ∈ boxVerts (R - 1) ∨ v ∈ sideBdy R) →
      gridDepth ((treePar R)^[k] v) + k = gridDepth v ∧
      ((treePar R)^[k] v ∈ boxVerts (R - 1) ∨ (treePar R)^[k] v ∈ sideBdy R) := by
  intro k
  induction k with
  | zero => intro v _ hv; exact ⟨by simp, hv⟩
  | succ k ih =>
    intro v hk hv
    have h0 : v ≠ (0, 0) := fun h => by subst h; simp [gridDepth] at hk
    have h1 := gridDepth_treePar_eq hR hv h0
    have h2 := treePar_mem_box hR hv
    rcases ih (treePar R v) (by omega) (Or.inl h2) with ⟨hd, hmem⟩
    rw [Function.iterate_succ_apply]
    exact ⟨by omega, hmem⟩

lemma anc_step_eq {R : ℕ} (hR : 2 ≤ R) {v x : Grid}
    (hv : v ∈ boxVerts (R - 1) ∨ v ∈ sideBdy R) (hx : x ∈ ancFinset R v) :
    gridDepth x ≤ gridDepth v ∧ (treePar R)^[gridDepth v - gridDepth x] v = x := by
  rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
  rw [Finset.mem_range] at hk
  have h1 := (gridDepth_iter_eq hR k v (by omega) hv).1
  refine ⟨by omega, ?_⟩
  congr 1; omega

lemma branchOf_treePar_eq {R : ℕ} (hR : 2 ≤ R) {x v : Grid}
    (hv : v ∈ boxVerts (R - 1) ∨ v ∈ sideBdy R) (hvx : v ≠ x) (hpvx : treePar R v ≠ x) :
    branchOf R x (treePar R v) = branchOf R x v := by
  have hmem_iff : x ∈ ancFinset R (treePar R v) ↔ x ∈ ancFinset R v := by
    rw [mem_ancFinset_iff hR (Or.inl (treePar_mem_box hR hv)), mem_ancFinset_iff hR hv]
    constructor
    · rintro ⟨k, hk⟩; exact ⟨k + 1, by rwa [Function.iterate_succ_apply]⟩
    · rintro ⟨k, hk⟩
      cases k with
      | zero => exact absurd (by simpa using hk) hvx
      | succ k => exact ⟨k, by simpa [Function.iterate_succ_apply] using hk⟩
  by_cases hanc : x ∈ ancFinset R v
  · have hanc' : x ∈ ancFinset R (treePar R v) := hmem_iff.mpr hanc
    have hv0 : v ≠ (0, 0) := by
      intro h; subst h
      have hxle := (anc_step_eq hR hv hanc).1
      have h0 : x = (0, 0) := by unfold gridDepth at hxle; ext <;> omega
      exact hvx h0.symm
    have hdv := gridDepth_treePar_eq hR hv hv0
    have hdx_lt : gridDepth x < gridDepth (treePar R v) := by
      rcases anc_step_eq hR (Or.inl (treePar_mem_box hR hv)) hanc' with ⟨hle, heq⟩
      by_contra hge
      have hEq : gridDepth (treePar R v) - gridDepth x = 0 := by omega
      rw [hEq] at heq
      exact hpvx heq
    unfold branchOf
    simp only [hanc, hvx, hanc', hpvx, and_self, ne_eq, not_false_eq_true, ↓reduceDIte,
      Option.some.injEq]
    have hsub : gridDepth v - gridDepth x - 1 = (gridDepth (treePar R v) - gridDepth x - 1) + 1 := by omega
    rw [hsub, Function.iterate_succ_apply]
  · have hanc' : x ∉ ancFinset R (treePar R v) := fun h => hanc (hmem_iff.mp h)
    unfold branchOf
    simp [hanc, hanc']

/-- Three boundary vertices `w₁, w₂, w₃ ∈ sideBdy R` with pairwise-disconnected infinite clusters in `outGraph R η`. -/
def GoodTriple (R : ℕ) (w₁ w₂ w₃ : Grid) : Set Config :=
  {η | InInfOut R η w₁ ∧ InInfOut R η w₂ ∧ InInfOut R η w₃ ∧
    ¬ (outGraph R η).Reachable w₁ w₂ ∧
    ¬ (outGraph R η).Reachable w₂ w₃ ∧
    ¬ (outGraph R η).Reachable w₁ w₃}

/-- Any vertex `u ∈ boxVerts (R - 1)` in an infinite primal cluster connects to some `w ∈ sideBdy R` with `InInfOut R η w`. -/
lemma exists_exit_sideBdy {R : ℕ} (hR2 : 2 ≤ R) {η : Config} {u : Grid}
    (hu : u ∈ boxVerts (R - 1)) (hu_inf : InInf η u) :
    ∃ w ∈ sideBdy R, (primalGraph η).Reachable u w ∧ InInfOut R η w := by
  have hstep : ∀ M : ℕ, R ≤ M →
      ∃ w ∈ sideBdy R, (primalGraph η).Reachable u w ∧
        ∃ z : Grid, (M : ℤ) < max |z.1| |z.2| ∧ (outGraph R η).Reachable w z := by
    intro M hM
    rcases hu_inf M with ⟨z, hzM, ⟨p⟩⟩
    have hex : ∀ {a b : Grid} (q : (primalGraph η).Walk a b),
        (M : ℤ) < max |b.1| |b.2| →
        (∃ w ∈ sideBdy R, (primalGraph η).Reachable a w ∧ (outGraph R η).Reachable w b) ∨
        (∀ x ∈ q.support, x ∉ boxVerts (R - 1)) := by
      intro a b q hbM
      induction q with
      | nil =>
        right; intro x hx; simp at hx; subst hx; rw [mem_boxVerts_iff_max]; omega
      | @cons a b' c' hadj q' ih =>
        rcases ih hbM with ⟨w, hw, hbw, hwc⟩ | hall
        · left; exact ⟨w, hw, hadj.reachable.trans hbw, hwc⟩
        · by_cases ha : a ∈ boxVerts (R - 1)
          · left
            have hb'_not : b' ∉ boxVerts (R - 1) := hall b' (by simp)
            have hb'_side : b' ∈ sideBdy R := by
              rw [sideBdy, Finset.mem_filter, bdyVerts, Finset.mem_filter, mem_boxVerts]
              rw [mem_boxVerts] at ha hb'_not
              have hbox_cond : -(R : ℤ) ≤ b'.1 ∧ b'.1 ≤ (R : ℤ) ∧ -(R : ℤ) ≤ b'.2 ∧ b'.2 ≤ (R : ℤ) := by
                rcases hadj with ⟨rfl, _⟩ | ⟨h, _⟩ | ⟨rfl, _⟩ | ⟨h, _⟩ <;>
                  simp only [Prod.ext_iff] at * <;> omega
              have haxis_side : (|b'.1| = (R : ℤ) ∧ |b'.2| ≤ (R : ℤ) - 1) ∨
                  (|b'.2| = (R : ℤ) ∧ |b'.1| ≤ (R : ℤ) - 1) := by
                rcases hadj with ⟨rfl, _⟩ | ⟨h, _⟩ | ⟨rfl, _⟩ | ⟨h, _⟩
                · left; dsimp only at hb'_not ⊢
                  have h1 : a.1 + 1 = (R : ℤ) := by omega
                  exact ⟨by rw [h1, abs_of_nonneg (by omega)], abs_le.mpr ⟨by omega, by omega⟩⟩
                · left; simp only [Prod.ext_iff] at h
                  have h1 : b'.1 = -(R : ℤ) := by omega
                  exact ⟨by rw [h1, abs_neg, abs_of_nonneg (by omega)], abs_le.mpr ⟨by omega, by omega⟩⟩
                · right; dsimp only at hb'_not ⊢
                  have h2 : a.2 + 1 = (R : ℤ) := by omega
                  exact ⟨by rw [h2, abs_of_nonneg (by omega)], abs_le.mpr ⟨by omega, by omega⟩⟩
                · right; simp only [Prod.ext_iff] at h
                  have h2 : b'.2 = -(R : ℤ) := by omega
                  exact ⟨by rw [h2, abs_neg, abs_of_nonneg (by omega)], abs_le.mpr ⟨by omega, by omega⟩⟩
              rcases haxis_side with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact ⟨⟨hbox_cond, by omega⟩, by omega⟩
              · exact ⟨⟨hbox_cond, by omega⟩, by omega⟩
            have hq'_out : (outGraph R η).Reachable b' c' := by
              have htr : ∀ {x y : Grid} (r : (primalGraph η).Walk x y),
                  (∀ z' ∈ r.support, z' ∉ boxVerts (R - 1)) → (outGraph R η).Reachable x y := by
                intro x y r
                induction r with
                | nil => intro _; exact .refl _
                | @cons x y z'' hxy r' ihr =>
                  intro hsup
                  have hx_out : x ∉ boxVerts (R - 1) := hsup x (by simp)
                  have hy_out : y ∉ boxVerts (R - 1) := hsup y (by simp)
                  have hxy_out : (outGraph R η).Adj x y := by
                    have hnotI : ∀ e : Bond, ((e.2 = false ∧ ((e.1 = x ∧ y = (x.1 + 1, x.2)) ∨ (e.1 = y ∧ x = (y.1 + 1, y.2)))) ∨
                        (e.2 = true ∧ ((e.1 = x ∧ y = (x.1, x.2 + 1)) ∨ (e.1 = y ∧ x = (y.1, y.2 + 1))))) →
                        e ∉ innerBonds R := by
                      intro e he hmem
                      rw [innerBonds, Finset.mem_union] at hmem
                      rcases hmem with h1 | h2
                      · rcases Finset.mem_image.mp h1 with ⟨p, hp, rfl⟩
                        rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
                        rcases he with ⟨_, ⟨hpx, rfl⟩ | ⟨hpy, rfl⟩⟩ | ⟨h, _⟩
                        · dsimp only at hpx; subst hpx
                          by_cases hle : -(R : ℤ) + 1 ≤ p.1
                          · exact hx_out (mem_boxVerts.mpr (by omega))
                          · exact hy_out (mem_boxVerts.mpr (by dsimp only; omega))
                        · dsimp only at hpy; subst hpy
                          by_cases hle : -(R : ℤ) + 1 ≤ p.1
                          · exact hy_out (mem_boxVerts.mpr (by omega))
                          · exact hx_out (mem_boxVerts.mpr (by dsimp only; omega))
                        · exact Bool.noConfusion h
                      · rcases Finset.mem_image.mp h2 with ⟨p, hp, rfl⟩
                        rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
                        rcases he with ⟨h, _⟩ | ⟨_, ⟨hpx, rfl⟩ | ⟨hpy, rfl⟩⟩
                        · exact Bool.noConfusion h
                        · dsimp only at hpx; subst hpx
                          by_cases hle : -(R : ℤ) + 1 ≤ p.2
                          · exact hx_out (mem_boxVerts.mpr (by omega))
                          · exact hy_out (mem_boxVerts.mpr (by dsimp only; omega))
                        · dsimp only at hpy; subst hpy
                          by_cases hle : -(R : ℤ) + 1 ≤ p.2
                          · exact hy_out (mem_boxVerts.mpr (by omega))
                          · exact hx_out (mem_boxVerts.mpr (by dsimp only; omega))
                    rcases hxy with ⟨rfl, ho⟩ | ⟨rfl, ho⟩ | ⟨rfl, ho⟩ | ⟨rfl, ho⟩
                    · exact Or.inl ⟨rfl, hnotI _ (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩), ho⟩
                    · exact Or.inr (Or.inl ⟨rfl, hnotI _ (Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩), ho⟩)
                    · exact Or.inr (Or.inr (Or.inl ⟨rfl, hnotI _ (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩), ho⟩))
                    · exact Or.inr (Or.inr (Or.inr ⟨rfl, hnotI _ (Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩), ho⟩))
                  exact hxy_out.reachable.trans (ihr fun z' hz' => hsup z' (by simp [hz']))
              exact htr q' hall
            exact ⟨b', hb'_side, hadj.reachable, hq'_out⟩
          · right
            intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
            · exact ha
            · exact hall x hx'
    rcases hex p hzM with ⟨w, hw, huw, hwz⟩ | hall
    · exact ⟨w, hw, huw, z, hzM, hwz⟩
    · exact absurd hu (hall u (by simp))
  by_contra hnone; push Not at hnone
  have hbd : ∀ w ∈ sideBdy R, ∃ M_w : ℕ, (primalGraph η).Reachable u w →
      ∀ z, (outGraph R η).Reachable w z → max |z.1| |z.2| ≤ (M_w : ℤ) := by
    intro w hw
    by_cases hr : (primalGraph η).Reachable u w
    · have hni := hnone w hw hr
      unfold InInfOut at hni; push Not at hni
      rcases hni with ⟨Mw, hMw⟩
      exact ⟨Mw, fun _ z hz => by by_contra hlt; push Not at hlt; exact hMw z hlt hz⟩
    · exact ⟨0, fun h => absurd h hr⟩
  choose M_w hMw using hbd
  let Mmax : ℕ := R + (sideBdy R).attach.sup fun w => M_w w.1 w.2
  rcases hstep Mmax (by omega) with ⟨w, hw, huw, z, hzM, hwz⟩
  have h1 := hMw w hw huw z hwz
  have h2 : M_w w hw ≤ (sideBdy R).attach.sup fun x => M_w x.1 x.2 :=
    Finset.le_sup (f := fun x : {x // x ∈ sideBdy R} => M_w x.1 x.2) (Finset.mem_attach _ ⟨w, hw⟩)
  omega

lemma atLeast3_subset_iUnion_goodTriple :
    AtLeastKInf 3 ⊆ ⋃ R : ℕ, ⋃ (_ : 2 ≤ R),
      ⋃ w₁ ∈ sideBdy R, ⋃ w₂ ∈ sideBdy R, ⋃ w₃ ∈ sideBdy R,
        {_η | w₁ ≠ w₂ ∧ w₂ ≠ w₃ ∧ w₁ ≠ w₃} ∩ GoodTriple R w₁ w₂ w₃ := by
  intro η ⟨f, hinf, hdisj⟩
  let m0 := max (f 0).1.natAbs (f 0).2.natAbs
  let m1 := max (f 1).1.natAbs (f 1).2.natAbs
  let m2 := max (f 2).1.natAbs (f 2).2.natAbs
  let R : ℕ := max 2 (1 + max m0 (max m1 m2))
  have hR2 : 2 ≤ R := le_max_left _ _
  have hR_ge : ∀ m, m ≤ max m0 (max m1 m2) → m ≤ R - 1 := fun m hm => by
    have : 1 + max m0 (max m1 m2) ≤ R := le_max_right _ _
    omega
  have hmem_of : ∀ p : Grid, max p.1.natAbs p.2.natAbs ≤ R - 1 → p ∈ boxVerts (R - 1) := by
    intro p hp
    have h1 : p.1.natAbs ≤ R - 1 := le_trans (le_max_left _ _) hp
    have h2 : p.2.natAbs ≤ R - 1 := le_trans (le_max_right _ _) hp
    rw [mem_boxVerts]; omega
  have hf0 : f 0 ∈ boxVerts (R - 1) := hmem_of (f 0) (hR_ge m0 (le_max_left _ _))
  have hf1 : f 1 ∈ boxVerts (R - 1) := hmem_of (f 1) (hR_ge m1 (le_trans (le_max_left _ _) (le_max_right _ _)))
  have hf2 : f 2 ∈ boxVerts (R - 1) := hmem_of (f 2) (hR_ge m2 (le_trans (le_max_right _ _) (le_max_right _ _)))
  rcases exists_exit_sideBdy hR2 hf0 (hinf 0) with ⟨w₁, hw₁, hr₁, ho₁⟩
  rcases exists_exit_sideBdy hR2 hf1 (hinf 1) with ⟨w₂, hw₂, hr₂, ho₂⟩
  rcases exists_exit_sideBdy hR2 hf2 (hinf 2) with ⟨w₃, hw₃, hr₃, ho₃⟩
  have hout_le : ∀ a b, (outGraph R η).Reachable a b → (primalGraph η).Reachable a b := fun a b ⟨w⟩ =>
    ⟨w.map ⟨id, fun h => by
      rcases h with ⟨h1, _, h2⟩ | ⟨h1, _, h2⟩ | ⟨h1, _, h2⟩ | ⟨h1, _, h2⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))⟩⟩
  have h12 : ¬ (outGraph R η).Reachable w₁ w₂ := fun h =>
    hdisj 0 1 (by decide) (hr₁.trans ((hout_le _ _ h).trans hr₂.symm))
  have h23 : ¬ (outGraph R η).Reachable w₂ w₃ := fun h =>
    hdisj 1 2 (by decide) (hr₂.trans ((hout_le _ _ h).trans hr₃.symm))
  have h13 : ¬ (outGraph R η).Reachable w₁ w₃ := fun h =>
    hdisj 0 2 (by decide) (hr₁.trans ((hout_le _ _ h).trans hr₃.symm))
  have hne12 : w₁ ≠ w₂ := fun h => h12 (h ▸ .refl _)
  have hne23 : w₂ ≠ w₃ := fun h => h23 (h ▸ .refl _)
  have hne13 : w₁ ≠ w₃ := fun h => h13 (h ▸ .refl _)
  exact Set.mem_iUnion.mpr ⟨R, Set.mem_iUnion.mpr ⟨hR2,
    Set.mem_iUnion.mpr ⟨w₁, Set.mem_iUnion.mpr ⟨hw₁,
    Set.mem_iUnion.mpr ⟨w₂, Set.mem_iUnion.mpr ⟨hw₂,
    Set.mem_iUnion.mpr ⟨w₃, Set.mem_iUnion.mpr ⟨hw₃,
    ⟨⟨hne12, hne23, hne13⟩, ho₁, ho₂, ho₃, h12, h23, h13⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- Positive iterates of `treePar R` always land in `boxVerts (R - 1)`. -/
lemma treePar_iter_mem_box {R : ℕ} (hR2 : 2 ≤ R) :
    ∀ k : ℕ, 1 ≤ k → ∀ v : Grid, (v ∈ boxVerts (R - 1) ∨ v ∈ sideBdy R) →
      (treePar R)^[k] v ∈ boxVerts (R - 1) := by
  intro k hk
  cases k with
  | zero => omega
  | succ k =>
    clear hk
    induction k with
    | zero => intro v hv; simpa using treePar_mem_box hR2 hv
    | succ k ih =>
      intro v hv
      rw [Function.iterate_succ_apply]
      exact ih (treePar R v) (Or.inl (treePar_mem_box hR2 hv))

/-- Any 3 distinct vertices `w₁, w₂, w₃ ∈ sideBdy R` have a median `x ∈ boxVerts (R - 1)` separating their branches. -/
lemma exists_median_branches {R : ℕ} (hR2 : 2 ≤ R) {w₁ w₂ w₃ : Grid}
    (hw₁ : w₁ ∈ sideBdy R) (hw₂ : w₂ ∈ sideBdy R) (hw₃ : w₃ ∈ sideBdy R)
    (hne12 : w₁ ≠ w₂) (hne23 : w₂ ≠ w₃) (hne13 : w₁ ≠ w₃) :
    ∃ x ∈ boxVerts (R - 1),
      branchOf R x w₁ ≠ branchOf R x w₂ ∧
      branchOf R x w₂ ≠ branchOf R x w₃ ∧
      branchOf R x w₁ ≠ branchOf R x w₃ := by
  have hside_not_box : ∀ v ∈ sideBdy R, v ∉ boxVerts (R - 1) := by
    intro v hv hbox
    rw [sideBdy, Finset.mem_filter, bdyVerts, Finset.mem_filter] at hv
    rw [mem_boxVerts_iff_max] at hbox; omega
  have hlca : ∀ a b : Grid, a ∈ sideBdy R → b ∈ sideBdy R → a ≠ b →
      ∃ l ∈ boxVerts (R - 1), l ∈ ancFinset R a ∧ l ∈ ancFinset R b ∧
        ∀ z ∈ ancFinset R a ∩ ancFinset R b, gridDepth z ≤ gridDepth l := by
    intro a b ha hb hab
    have hne : (ancFinset R a ∩ ancFinset R b).Nonempty := by
      refine ⟨(0, 0), Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
      · exact (mem_ancFinset_iff hR2 (Or.inr ha) _).mpr
          ⟨gridDepth a, treePar_iter_zero hR2 (gridDepth a) a le_rfl (Or.inr ha)⟩
      · exact (mem_ancFinset_iff hR2 (Or.inr hb) _).mpr
          ⟨gridDepth b, treePar_iter_zero hR2 (gridDepth b) b le_rfl (Or.inr hb)⟩
    rcases Finset.exists_max_image (ancFinset R a ∩ ancFinset R b) gridDepth hne with ⟨l, hl, hlmax⟩
    rw [Finset.mem_inter] at hl
    have hl_box : l ∈ boxVerts (R - 1) := by
      rcases (mem_ancFinset_iff hR2 (Or.inr ha) l).mp hl.1 with ⟨k₁, hk₁⟩
      rcases (mem_ancFinset_iff hR2 (Or.inr hb) l).mp hl.2 with ⟨k₂, hk₂⟩
      by_cases hk1 : k₁ = 0
      · subst hk1; simp only [Function.iterate_zero, id_eq] at hk₁; subst hk₁
        by_cases hk2 : k₂ = 0
        · subst hk2; simp only [Function.iterate_zero, id_eq] at hk₂; exact absurd hk₂.symm hab
        · rw [← hk₂]; exact treePar_iter_mem_box hR2 k₂ (by omega) b (Or.inr hb)
      · rw [← hk₁]; exact treePar_iter_mem_box hR2 k₁ (by omega) a (Or.inr ha)
    exact ⟨l, hl_box, hl.1, hl.2, hlmax⟩
  rcases hlca w₁ w₂ hw₁ hw₂ hne12 with ⟨l₁₂, hl₁₂_box, hl₁₂_1, hl₁₂_2, hl₁₂_max⟩
  rcases hlca w₂ w₃ hw₂ hw₃ hne23 with ⟨l₂₃, hl₂₃_box, hl₂₃_2, hl₂₃_3, hl₂₃_max⟩
  rcases hlca w₁ w₃ hw₁ hw₃ hne13 with ⟨l₁₃, hl₁₃_box, hl₁₃_1, hl₁₃_3, hl₁₃_max⟩
  let x : Grid :=
    if gridDepth l₂₃ ≤ gridDepth l₁₂ ∧ gridDepth l₁₃ ≤ gridDepth l₁₂ then l₁₂
    else if gridDepth l₁₃ ≤ gridDepth l₂₃ then l₂₃
    else l₁₃
  have hx_box : x ∈ boxVerts (R - 1) := by dsimp only [x]; split_ifs <;> assumption
  have hx_ge12 : gridDepth l₁₂ ≤ gridDepth x := by dsimp only [x]; split_ifs <;> omega
  have hx_ge23 : gridDepth l₂₃ ≤ gridDepth x := by dsimp only [x]; split_ifs <;> omega
  have hx_ge13 : gridDepth l₁₃ ≤ gridDepth x := by dsimp only [x]; split_ifs <;> omega
  have hx_in_pair : (x ∈ ancFinset R w₁ ∨ x ∈ ancFinset R w₂) ∧
      (x ∈ ancFinset R w₂ ∨ x ∈ ancFinset R w₃) ∧
      (x ∈ ancFinset R w₁ ∨ x ∈ ancFinset R w₃) := by
    dsimp only [x]; split_ifs
    · exact ⟨Or.inl hl₁₂_1, Or.inl hl₁₂_2, Or.inl hl₁₂_1⟩
    · exact ⟨Or.inr hl₂₃_2, Or.inl hl₂₃_2, Or.inr hl₂₃_3⟩
    · exact ⟨Or.inl hl₁₃_1, Or.inr hl₁₃_3, Or.inl hl₁₃_1⟩
  have hbr_ne : ∀ a b l : Grid, a ∈ sideBdy R → b ∈ sideBdy R →
      (∀ z ∈ ancFinset R a ∩ ancFinset R b, gridDepth z ≤ gridDepth l) →
      gridDepth l ≤ gridDepth x →
      (x ∈ ancFinset R a ∨ x ∈ ancFinset R b) →
      branchOf R x a ≠ branchOf R x b := by
    intro a b l ha hb hlmax hge hor heq
    have hax : a ≠ x := fun h => hside_not_box a ha (h ▸ hx_box)
    have hbx : b ≠ x := fun h => hside_not_box b hb (h ▸ hx_box)
    unfold branchOf at heq
    by_cases hxa : x ∈ ancFinset R a <;> by_cases hxb : x ∈ ancFinset R b
    · simp only [hxa, hax, hxb, hbx, and_self, ne_eq, not_false_eq_true, ↓reduceDIte,
        Option.some.injEq] at heq
      let c := (treePar R)^[gridDepth a - gridDepth x - 1] a
      have hda := anc_step_eq hR2 (Or.inr ha) hxa
      have hda_lt : gridDepth x < gridDepth a := by
        by_contra hle
        have h0 : gridDepth a - gridDepth x = 0 := by omega
        rw [h0] at hda; exact hax hda.2
      have hca : c ∈ ancFinset R a := (mem_ancFinset_iff hR2 (Or.inr ha) c).mpr ⟨_, rfl⟩
      have hcb : c ∈ ancFinset R b := (mem_ancFinset_iff hR2 (Or.inr hb) c).mpr ⟨_, heq.symm⟩
      have hdc : gridDepth c = gridDepth x + 1 := by
        have h1 := (gridDepth_iter_eq hR2 (gridDepth a - gridDepth x - 1) a (by omega) (Or.inr ha)).1
        dsimp only [c]; omega
      have hle := hlmax c (Finset.mem_inter.mpr ⟨hca, hcb⟩)
      omega
    · simp [hxa, hax, hxb] at heq
    · simp [hxa, hxb, hbx] at heq
    · rcases hor with h | h <;> contradiction
  exact ⟨x, hx_box,
    hbr_ne w₁ w₂ l₁₂ hw₁ hw₂ hl₁₂_max hx_ge12 hx_in_pair.1,
    hbr_ne w₂ w₃ l₂₃ hw₂ hw₃ hl₂₃_max hx_ge23 hx_in_pair.2.1,
    hbr_ne w₁ w₃ l₁₃ hw₁ hw₃ hl₁₃_max hx_ge13 hx_in_pair.2.2⟩

/-- Forcing the comb tree + 3 spokes inside `innerBonds R` creates a trifurcation at median `x`. -/
lemma isTrif_of_goodTriple {R : ℕ} (hR2 : 2 ≤ R) {w₁ w₂ w₃ x : Grid}
    (hw₁ : w₁ ∈ sideBdy R) (hw₂ : w₂ ∈ sideBdy R) (hw₃ : w₃ ∈ sideBdy R)
    (hx_box : x ∈ boxVerts (R - 1))
    (hb12 : branchOf R x w₁ ≠ branchOf R x w₂)
    (hb23 : branchOf R x w₂ ≠ branchOf R x w₃)
    (hb13 : branchOf R x w₁ ≠ branchOf R x w₃)
    {η : Config} (hη : η ∈ GoodTriple R w₁ w₂ w₃) :
    IsTrif (setOn (innerBonds R) (fun e => decide (e.1 ∈ combBonds R ∪ {spoke R w₁, spoke R w₂, spoke R w₃})) η) x := by
  classical
  have hside_not_box : ∀ v ∈ sideBdy R, v ∉ boxVerts (R - 1) := by
    intro v hv hbox
    rw [sideBdy, Finset.mem_filter, bdyVerts, Finset.mem_filter] at hv
    rw [mem_boxVerts_iff_max] at hbox; omega
  have hiter_box := treePar_iter_mem_box hR2
  let treeBonds : Finset Bond := combBonds R ∪ {spoke R w₁, spoke R w₂, spoke R w₃}
  let c : innerBonds R → Bool := fun e => decide (e.1 ∈ treeBonds)
  have hcomb_sub : combBonds R ⊆ innerBonds R := by
    intro e he
    rw [combBonds, Finset.mem_union] at he
    rw [innerBonds, Finset.mem_union]
    rcases he with h1 | h2
    · right
      rcases Finset.mem_image.mp h1 with ⟨p, hp, rfl⟩
      rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
      exact Finset.mem_image.mpr ⟨p, Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, rfl⟩
    · left
      rcases Finset.mem_image.mp h2 with ⟨a, ha, rfl⟩
      rw [Finset.mem_Icc] at ha
      exact Finset.mem_image.mpr ⟨(a, 0), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, rfl⟩
  have hspoke_mem : ∀ w ∈ sideBdy R, spoke R w ∈ innerBonds R := by
    intro w hw
    rw [sideBdy, Finset.mem_filter, bdyVerts, Finset.mem_filter, mem_boxVerts] at hw
    rcases hw with ⟨⟨⟨h1, h2, h3, h4⟩, hmax⟩, hmin⟩
    rw [innerBonds, Finset.mem_union]
    unfold spoke
    split_ifs with c1 c2 c3
    · have ha1 : |w.1| = (R : ℤ) := by rw [c1, abs_of_nonneg (by omega)]
      rw [ha1] at hmin
      have hle : |w.2| ≤ (R : ℤ) - 1 := by omega
      rw [abs_le] at hle
      left; exact Finset.mem_image.mpr ⟨(w.1 - 1, w.2), Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, rfl⟩
    · have ha1 : |w.1| = (R : ℤ) := by rw [c2, abs_neg, abs_of_nonneg (by omega)]
      rw [ha1] at hmin
      have hle : |w.2| ≤ (R : ℤ) - 1 := by omega
      rw [abs_le] at hle
      left; exact Finset.mem_image.mpr ⟨(w.1, w.2), Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, rfl⟩
    · have ha2 : |w.2| = (R : ℤ) := by rw [c3, abs_of_nonneg (by omega)]
      rw [ha2] at hmin
      have hle : |w.1| ≤ (R : ℤ) - 1 := by omega
      rw [abs_le] at hle
      right; exact Finset.mem_image.mpr ⟨(w.1, w.2 - 1), Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, rfl⟩
    · right
      have hw2 : w.2 = -(R : ℤ) := by
        rcases max_choice |w.1| |w.2| with hm | hm <;> rw [hm] at hmax
        · rcases eq_or_eq_neg_of_abs_eq hmax with h | h <;> contradiction
        · rcases eq_or_eq_neg_of_abs_eq hmax with h | h
          · exact absurd h c3
          · exact h
      have ha2 : |w.2| = (R : ℤ) := by rw [hw2, abs_neg, abs_of_nonneg (by omega)]
      rw [ha2] at hmin
      have hle : |w.1| ≤ (R : ℤ) - 1 := by omega
      rw [abs_le] at hle
      exact Finset.mem_image.mpr ⟨(w.1, w.2), Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, rfl⟩
  rcases hη with ⟨ho₁, ho₂, ho₃, hno12, hno23, hno13⟩
  let η' := setOn (innerBonds R) c η
  change IsTrif η' x
  -- Basic adjacency properties of `η'`
  have hη'_in : ∀ e ∈ innerBonds R, η' e = decide (e ∈ treeBonds) := by
    intro e he; simp [η', setOn, he, c]
  have hη'_out : ∀ e, e ∉ innerBonds R → η' e = η e := by
    intro e he; simp [η', setOn, he]
  -- `outGraph R η` edges have neither endpoint in `boxVerts (R - 1)` and lie in `delGraph η' x`!
  have hnot_in_of_out : ∀ {u v : Grid}, (outGraph R η).Adj u v →
      u ∉ boxVerts (R - 1) ∧ v ∉ boxVerts (R - 1) := by
    intro u v hadj
    have hbox_bond : ∀ (p q : Grid), (p ∈ boxVerts (R - 1) ∨ q ∈ boxVerts (R - 1)) →
        ((q = (p.1 + 1, p.2) → (p, false) ∈ innerBonds R) ∧
         (q = (p.1, p.2 + 1) → (p, true) ∈ innerBonds R)) := by
      intro p q hpq
      constructor
      · intro hq; subst hq; rw [innerBonds, Finset.mem_union]; left
        refine Finset.mem_image.mpr ⟨p, Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ?_, Finset.mem_Icc.mpr ?_⟩, rfl⟩
        · rcases hpq with hp | hq' <;> (rw [mem_boxVerts] at *; exact ⟨by omega, by omega⟩)
        · rcases hpq with hp | hq' <;> (rw [mem_boxVerts] at *; exact ⟨by omega, by omega⟩)
      · intro hq; subst hq; rw [innerBonds, Finset.mem_union]; right
        refine Finset.mem_image.mpr ⟨p, Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ?_, Finset.mem_Icc.mpr ?_⟩, rfl⟩
        · rcases hpq with hp | hq' <;> (rw [mem_boxVerts] at *; exact ⟨by omega, by omega⟩)
        · rcases hpq with hp | hq' <;> (rw [mem_boxVerts] at *; exact ⟨by omega, by omega⟩)
    rcases hadj with ⟨rfl, hni, _⟩ | ⟨rfl, hni, _⟩ | ⟨rfl, hni, _⟩ | ⟨rfl, hni, _⟩
    · exact ⟨fun h => hni ((hbox_bond _ _ (Or.inl h)).1 rfl), fun h => hni ((hbox_bond _ _ (Or.inr h)).1 rfl)⟩
    · exact ⟨fun h => hni ((hbox_bond _ _ (Or.inr h)).1 rfl), fun h => hni ((hbox_bond _ _ (Or.inl h)).1 rfl)⟩
    · exact ⟨fun h => hni ((hbox_bond _ _ (Or.inl h)).2 rfl), fun h => hni ((hbox_bond _ _ (Or.inr h)).2 rfl)⟩
    · exact ⟨fun h => hni ((hbox_bond _ _ (Or.inr h)).2 rfl), fun h => hni ((hbox_bond _ _ (Or.inl h)).2 rfl)⟩
  have hout_to_del : ∀ {u v : Grid}, (outGraph R η).Adj u v → (delGraph η' x).Adj u v := by
    intro u v hadj
    rcases hnot_in_of_out hadj with ⟨hu, hv⟩
    refine ⟨?_, fun h => hu (h ▸ hx_box), fun h => hv (h ▸ hx_box)⟩
    rcases hadj with ⟨rfl, hni, ho⟩ | ⟨rfl, hni, ho⟩ | ⟨rfl, hni, ho⟩ | ⟨rfl, hni, ho⟩
    · exact Or.inl ⟨rfl, by rwa [hη'_out _ hni]⟩
    · exact Or.inr (Or.inl ⟨rfl, by rwa [hη'_out _ hni]⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, by rwa [hη'_out _ hni]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, by rwa [hη'_out _ hni]⟩))
  have hout_reach_del : ∀ {u v : Grid}, (outGraph R η).Reachable u v → (delGraph η' x).Reachable u v :=
    fun ⟨p⟩ => ⟨p.map ⟨id, fun h => hout_to_del h⟩⟩
  -- Every non-origin `v ∈ boxVerts (R - 1)` is adjacent to `treePar R v` in `primalGraph η'`
  have hmem_comb : ∀ e ∈ combBonds R, η' e = true := fun e he => by
    rw [hη'_in e (hcomb_sub he)]; simp [treeBonds, he]
  have hpar_adj_box_gen : ∀ (η₁ : Config), (∀ e ∈ combBonds R, η₁ e = true) →
      ∀ v ∈ boxVerts (R - 1), v ≠ (0, 0) → (primalGraph η₁).Adj v (treePar R v) := by
    intro η₁ hopen v hv hv0
    have hns : v ∉ sideBdy R := fun hs => hside_not_box v hs hv
    rw [mem_boxVerts] at hv
    unfold treePar; simp only [hns, ↓reduceIte]
    by_cases c1 : 0 < v.2
    · simp only [c1, ↓reduceIte]
      right; right; right
      refine ⟨by ext <;> simp, hopen _ ?_⟩
      rw [combBonds, Finset.mem_union]; left
      exact Finset.mem_image.mpr ⟨(v.1, v.2 - 1), Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, rfl⟩
    · simp only [c1, ↓reduceIte]
      by_cases c2 : v.2 < 0
      · simp only [c2, ↓reduceIte]
        right; right; left
        refine ⟨rfl, hopen _ ?_⟩
        rw [combBonds, Finset.mem_union]; left
        exact Finset.mem_image.mpr ⟨v, Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, rfl⟩
      · simp only [c2, ↓reduceIte]
        have hv2 : v.2 = 0 := by omega
        by_cases c3 : 0 < v.1
        · simp only [c3, ↓reduceIte]
          right; left
          refine ⟨by ext <;> simp; omega, hopen _ ?_⟩
          rw [combBonds, Finset.mem_union]; right
          exact Finset.mem_image.mpr ⟨v.1 - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
        · simp only [c3, ↓reduceIte]
          by_cases c4 : v.1 < 0
          · simp only [c4, ↓reduceIte]
            left
            refine ⟨by ext <;> simp; omega, hopen _ ?_⟩
            rw [combBonds, Finset.mem_union]; right
            exact Finset.mem_image.mpr ⟨v.1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
              Prod.ext (Prod.ext rfl hv2.symm) rfl⟩
          · exfalso; exact hv0 (Prod.ext (by omega) (by omega))
  have hpar_adj_box : ∀ v ∈ boxVerts (R - 1), v ≠ (0, 0) → (primalGraph η').Adj v (treePar R v) :=
    hpar_adj_box_gen η' hmem_comb
  -- Every `w ∈ {w₁, w₂, w₃}` is adjacent to `treePar R w` in `primalGraph η'`
  have hpar_adj_spoke : ∀ w, (w = w₁ ∨ w = w₂ ∨ w = w₃) → (primalGraph η').Adj w (treePar R w) := by
    intro w hw_or
    have hw : w ∈ sideBdy R := by rcases hw_or with rfl | rfl | rfl <;> assumption
    have hsp_open : η' (spoke R w) = true := by
      rw [hη'_in _ (hspoke_mem w hw)]
      have : spoke R w ∈ treeBonds := by
        dsimp only [treeBonds]; rw [Finset.mem_union]; right
        rcases hw_or with rfl | rfl | rfl <;> simp
      simp [this]
    unfold treePar; simp only [hw, ↓reduceIte]
    unfold inward
    unfold spoke at hsp_open
    split_ifs at hsp_open ⊢ with c1 c2 c3
    · right; left; exact ⟨by ext <;> simp, hsp_open⟩
    · left; exact ⟨by ext <;> simp, hsp_open⟩
    · right; right; right; exact ⟨by ext <;> simp, hsp_open⟩
    · right; right; left; exact ⟨by ext <;> simp, hsp_open⟩
  -- Characterization of EVERY edge of `delGraph η' x` via the edge-invariant coloring `color`!
  let b₁ := branchOf R x w₁
  let b₂ := branchOf R x w₂
  let b₃ := branchOf R x w₃
  let color (v : Grid) : Option (Fin 3) :=
    if v ∈ boxVerts (R - 1) then
      if branchOf R x v = b₁ then some 0
      else if branchOf R x v = b₂ then some 1
      else if branchOf R x v = b₃ then some 2
      else none
    else
      if (outGraph R η).Reachable w₁ v then some 0
      else if (outGraph R η).Reachable w₂ v then some 1
      else if (outGraph R η).Reachable w₃ v then some 2
      else none
  have hcolor_w1 : color w₁ = some 0 := by
    simp [color, hside_not_box w₁ hw₁]
  have hcolor_w2 : color w₂ = some 1 := by
    simp [color, hside_not_box w₂ hw₂, hno12]
  have hcolor_w3 : color w₃ = some 2 := by
    simp [color, hside_not_box w₃ hw₃, hno13, hno23]
  have hcolor_edge : ∀ {u v : Grid}, (delGraph η' x).Adj u v → color u = color v := by
    -- Prove for directed bond `(p, dir)` connecting `p` to `q` (using symmetry)
    have hdir : ∀ (p q : Grid) (dir : Bool),
        (dir = false ∧ q = (p.1 + 1, p.2) ∨ dir = true ∧ q = (p.1, p.2 + 1)) →
        η' (p, dir) = true → p ≠ x → q ≠ x → color p = color q := by
      intro p q dir hrel hopen hpx hqx
      by_cases hin : (p, dir) ∈ innerBonds R
      · rw [hη'_in _ hin, decide_eq_true_eq] at hopen
        dsimp only [treeBonds] at hopen
        rw [Finset.mem_union] at hopen
        rcases hopen with hcomb | hsp
        · -- Comb bond: both `p, q ∈ boxVerts (R - 1)` and `q = treePar R p ∨ p = treePar R q`
          rw [combBonds, Finset.mem_union] at hcomb
          have hpq : p ∈ boxVerts (R - 1) ∧ q ∈ boxVerts (R - 1) ∧
              (q = treePar R p ∨ p = treePar R q) := by
            rcases hcomb with hv | hh
            · rcases Finset.mem_image.mp hv with ⟨p', hp', hEq⟩
              rcases Prod.mk.inj hEq.symm with ⟨rfl, hdir_eq⟩; subst hdir_eq
              rcases hrel with ⟨h, _⟩ | ⟨_, rfl⟩
              · exact Bool.noConfusion h
              · rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp'
                have hpB : p ∈ boxVerts (R - 1) := mem_boxVerts.mpr (by omega)
                have hqB : (p.1, p.2 + 1) ∈ boxVerts (R - 1) := mem_boxVerts.mpr (by simp; omega)
                refine ⟨hpB, hqB, ?_⟩
                have hnp : p ∉ sideBdy R := fun h => hside_not_box p h hpB
                have hnq : (p.1, p.2 + 1) ∉ sideBdy R := fun h => hside_not_box _ h hqB
                by_cases h0 : 0 ≤ p.2
                · right; unfold treePar; simp only [hnq, ↓reduceIte]
                  have : (0 : ℤ) < p.2 + 1 := by omega
                  simp [this]
                · left; unfold treePar; simp only [hnp, ↓reduceIte]
                  have h1 : ¬ (0 : ℤ) < p.2 := by omega
                  have h2 : p.2 < 0 := by omega
                  simp [h1, h2]
            · rcases Finset.mem_image.mp hh with ⟨a, ha, hEq⟩
              rcases Prod.mk.inj hEq.symm with ⟨rfl, hdir_eq⟩; subst hdir_eq
              rcases hrel with ⟨_, rfl⟩ | ⟨h, _⟩
              · rw [Finset.mem_Icc] at ha
                have hpB : (a, (0 : ℤ)) ∈ boxVerts (R - 1) := mem_boxVerts.mpr (by simp; omega)
                have hqB : (a + 1, (0 : ℤ)) ∈ boxVerts (R - 1) := mem_boxVerts.mpr (by simp; omega)
                refine ⟨hpB, hqB, ?_⟩
                have hnp : (a, (0 : ℤ)) ∉ sideBdy R := fun h => hside_not_box _ h hpB
                have hnq : (a + 1, (0 : ℤ)) ∉ sideBdy R := fun h => hside_not_box _ h hqB
                by_cases h0 : 0 ≤ a
                · right; unfold treePar; simp only [hnq, ↓reduceIte]
                  have : (0 : ℤ) < a + 1 := by omega
                  simp [this]
                · left; unfold treePar; simp only [hnp, ↓reduceIte]
                  have h1 : ¬ (0 : ℤ) < a := by omega
                  have h2 : a < 0 := by omega
                  simp [h1, h2]
              · exact Bool.noConfusion h
          rcases hpq with ⟨hpB, hqB, hor⟩
          have hbr_eq : branchOf R x p = branchOf R x q := by
            rcases hor with rfl | rfl
            · exact (branchOf_treePar_eq hR2 (Or.inl hpB) hpx hqx).symm
            · exact branchOf_treePar_eq hR2 (Or.inl hqB) hqx hpx
          simp [color, hpB, hqB, hbr_eq]
        · -- Spoke bond `{spoke R w₁, spoke R w₂, spoke R w₃}`: `{p, q} = {w_i, treePar R w_i}`!
          have hspoke_end : ∀ w ∈ sideBdy R, (p, dir) = spoke R w →
              (p = w ∧ q = treePar R w) ∨ (q = w ∧ p = treePar R w) := by
            intro w hw hEq
            unfold treePar; simp only [hw, ↓reduceIte]
            unfold inward
            unfold spoke at hEq
            split_ifs at hEq ⊢ with c1 c2 c3
            · rcases Prod.mk.inj hEq with ⟨rfl, hdir_eq⟩; subst hdir_eq
              rcases hrel with ⟨_, rfl⟩ | ⟨h, _⟩
              · right; exact ⟨by ext <;> simp, rfl⟩
              · exact Bool.noConfusion h
            · rcases Prod.mk.inj hEq with ⟨rfl, hdir_eq⟩; subst hdir_eq
              rcases hrel with ⟨_, rfl⟩ | ⟨h, _⟩
              · left; exact ⟨rfl, rfl⟩
              · exact Bool.noConfusion h
            · rcases Prod.mk.inj hEq with ⟨rfl, hdir_eq⟩; subst hdir_eq
              rcases hrel with ⟨h, _⟩ | ⟨_, rfl⟩
              · exact Bool.noConfusion h
              · right; exact ⟨by ext <;> simp, rfl⟩
            · rcases Prod.mk.inj hEq with ⟨rfl, hdir_eq⟩; subst hdir_eq
              rcases hrel with ⟨h, _⟩ | ⟨_, rfl⟩
              · exact Bool.noConfusion h
              · left; exact ⟨rfl, rfl⟩
          have hcol_par : ∀ w ∈ sideBdy R, w ≠ x → treePar R w ≠ x →
              (color w = some 0 ∧ branchOf R x w = b₁ ∨
               color w = some 1 ∧ branchOf R x w = b₂ ∨
               color w = some 2 ∧ branchOf R x w = b₃) →
              color w = color (treePar R w) := by
            intro w hw hwx hpwx hcase
            have hbox := treePar_mem_box hR2 (Or.inr hw)
            have hbr := branchOf_treePar_eq hR2 (Or.inr hw) hwx hpwx
            rcases hcase with ⟨hcw, hbw⟩ | ⟨hcw, hbw⟩ | ⟨hcw, hbw⟩
            · rw [hcw]; simp [color, hbox, hbr, hbw]
            · rw [hcw]; simp [color, hbox, hbr, hbw, b₁, b₂, hb12.symm]
            · rw [hcw]; simp [color, hbox, hbr, hbw, b₁, b₂, b₃, hb13.symm, hb23.symm]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hsp
          rcases hsp with hsp1 | hsp2 | hsp3
          · rcases hspoke_end w₁ hw₁ hsp1 with ⟨hpw, hqw⟩ | ⟨hqw, hpw⟩
            · rw [hpw, hqw]; exact hcol_par w₁ hw₁ (hpw ▸ hpx) (hqw ▸ hqx) (Or.inl ⟨hcolor_w1, rfl⟩)
            · rw [hpw, hqw]; exact (hcol_par w₁ hw₁ (hqw ▸ hqx) (hpw ▸ hpx) (Or.inl ⟨hcolor_w1, rfl⟩)).symm
          · rcases hspoke_end w₂ hw₂ hsp2 with ⟨hpw, hqw⟩ | ⟨hqw, hpw⟩
            · rw [hpw, hqw]; exact hcol_par w₂ hw₂ (hpw ▸ hpx) (hqw ▸ hqx) (Or.inr (Or.inl ⟨hcolor_w2, rfl⟩))
            · rw [hpw, hqw]; exact (hcol_par w₂ hw₂ (hqw ▸ hqx) (hpw ▸ hpx) (Or.inr (Or.inl ⟨hcolor_w2, rfl⟩))).symm
          · rcases hspoke_end w₃ hw₃ hsp3 with ⟨hpw, hqw⟩ | ⟨hqw, hpw⟩
            · rw [hpw, hqw]; exact hcol_par w₃ hw₃ (hpw ▸ hpx) (hqw ▸ hqx) (Or.inr (Or.inr ⟨hcolor_w3, rfl⟩))
            · rw [hpw, hqw]; exact (hcol_par w₃ hw₃ (hqw ▸ hqx) (hpw ▸ hpx) (Or.inr (Or.inr ⟨hcolor_w3, rfl⟩))).symm
      · -- Outer bond `(p, dir) ∉ innerBonds R`: `(outGraph R η).Adj p q`, neither in `boxVerts (R - 1)`!
        rw [hη'_out _ hin] at hopen
        have hout_adj : (outGraph R η).Adj p q := by
          rcases hrel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, hin, hopen⟩
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, hin, hopen⟩))
        rcases hnot_in_of_out hout_adj with ⟨hp_out, hq_out⟩
        have hr_iff : ∀ w, (outGraph R η).Reachable w p ↔ (outGraph R η).Reachable w q := fun w =>
          ⟨fun h => h.trans hout_adj.reachable, fun h => h.trans hout_adj.symm.reachable⟩
        simp [color, hp_out, hq_out, hr_iff]
    intro u v ⟨hadj, hux, hvx⟩
    rcases hadj with ⟨rfl, ho⟩ | ⟨rfl, ho⟩ | ⟨rfl, ho⟩ | ⟨rfl, ho⟩
    · exact hdir _ _ false (Or.inl ⟨rfl, rfl⟩) ho hux hvx
    · exact (hdir _ _ false (Or.inl ⟨rfl, rfl⟩) ho hvx hux).symm
    · exact hdir _ _ true (Or.inr ⟨rfl, rfl⟩) ho hux hvx
    · exact (hdir _ _ true (Or.inr ⟨rfl, rfl⟩) ho hvx hux).symm
  have hcolor_reach : ∀ {u v : Grid}, (delGraph η' x).Reachable u v → color u = color v := by
    intro u v ⟨p⟩
    induction p with
    | nil => rfl
    | cons hadj _ ih => exact (hcolor_edge hadj).trans ih
  -- Build the 3 neighbors `u₁, u₂, u₃` of `x`, each reachable from `w_i` in `delGraph η' x`!
  have hbuild_nb : ∀ w, (w = w₁ ∨ w = w₂ ∨ w = w₃) →
      ∃ u : Grid, (primalGraph η').Adj x u ∧ (delGraph η' x).Reachable w u := by
    intro w hw_or
    have hw : w ∈ sideBdy R := by rcases hw_or with rfl | rfl | rfl <;> assumption
    have hwx : w ≠ x := fun h => hside_not_box w hw (h ▸ hx_box)
    -- Helper: `k` steps of `treePar R` from `v` stay in `delGraph η' x` if none of the steps hits `x`
    have hwalk_par : ∀ k : ℕ, ∀ v : Grid, (v ∈ boxVerts (R - 1) ∨ v = w₁ ∨ v = w₂ ∨ v = w₃) →
        k ≤ gridDepth v →
        (∀ j ≤ k, (treePar R)^[j] v ≠ x) →
        (delGraph η' x).Reachable v ((treePar R)^[k] v) := by
      intro k
      induction k with
      | zero => intro v _ _ _; exact .refl _
      | succ k ih =>
        intro v hv hk hno
        have hv0 : v ≠ (0, 0) := fun h => by subst h; simp [gridDepth] at hk
        have hv_or : v ∈ boxVerts (R - 1) ∨ v ∈ sideBdy R := by
          rcases hv with h | rfl | rfl | rfl
          · exact Or.inl h
          · exact Or.inr hw₁
          · exact Or.inr hw₂
          · exact Or.inr hw₃
        have hadj : (primalGraph η').Adj v (treePar R v) := by
          rcases hv with h | h
          · exact hpar_adj_box v h hv0
          · exact hpar_adj_spoke v h
        have hstep : (delGraph η' x).Adj v (treePar R v) :=
          ⟨hadj, hno 0 (by omega), hno 1 (by omega)⟩
        have hdv := gridDepth_treePar_eq hR2 hv_or hv0
        rw [Function.iterate_succ_apply]
        exact hstep.reachable.trans (ih (treePar R v) (Or.inl (treePar_mem_box hR2 hv_or))
          (by omega) fun j hj => by
            have := hno (j + 1) (by omega)
            rwa [Function.iterate_succ_apply] at this)
    by_cases hanc : x ∈ ancFinset R w
    · rcases anc_step_eq hR2 (Or.inr hw) hanc with ⟨hdle, hiter_eq⟩
      have hdlt : gridDepth x < gridDepth w := by
        by_contra hge
        have h0 : gridDepth w - gridDepth x = 0 := by omega
        rw [h0] at hiter_eq; exact hwx hiter_eq
      let k := gridDepth w - gridDepth x - 1
      let u := (treePar R)^[k] w
      have hpu : treePar R u = x := by
        dsimp only [u]
        rw [← Function.iterate_succ_apply' (treePar R) k w]
        have : k.succ = gridDepth w - gridDepth x := by omega
        rw [this]; exact hiter_eq
      have hdu : gridDepth u = gridDepth x + 1 := by
        have := (gridDepth_iter_eq hR2 k w (by omega) (Or.inr hw)).1
        dsimp only [u, k] at this ⊢; omega
      have hu_adj : (primalGraph η').Adj x u := by
        rw [← hpu]
        refine SimpleGraph.Adj.symm ?_
        by_cases hk0 : k = 0
        · have : u = w := by simp [u, hk0]
          rw [this]; exact hpar_adj_spoke w hw_or
        · exact hpar_adj_box u (hiter_box k (by omega) w (Or.inr hw))
            (fun h0 => by rw [h0] at hdu; simp [gridDepth] at hdu)
      have hreach : (delGraph η' x).Reachable w u := by
        refine hwalk_par k w (Or.inr hw_or) (by omega) fun j hj heq => ?_
        have h1 := (gridDepth_iter_eq hR2 j w (by omega) (Or.inr hw)).1
        rw [heq] at h1; omega
      exact ⟨u, hu_adj, hreach⟩
    · -- `x ∉ ancFinset R w`: so `x ≠ (0, 0)`, take `u = treePar R x`, walk `w →* (0, 0) ←* u`!
      have hx0 : x ≠ (0, 0) := by
        intro h0; subst h0
        exact hanc ((mem_ancFinset_iff hR2 (Or.inr hw) (0, 0)).mpr
          ⟨gridDepth w, treePar_iter_zero hR2 (gridDepth w) w le_rfl (Or.inr hw)⟩)
      let u := treePar R x
      have hu_adj : (primalGraph η').Adj x u := hpar_adj_box x hx_box hx0
      have hw_to_0 : (delGraph η' x).Reachable w (0, 0) := by
        rw [← treePar_iter_zero hR2 (gridDepth w) w le_rfl (Or.inr hw)]
        refine hwalk_par (gridDepth w) w (Or.inr hw_or) le_rfl fun j _ heq => ?_
        exact hanc ((mem_ancFinset_iff hR2 (Or.inr hw) x).mpr ⟨j, heq⟩)
      have hu_box : u ∈ boxVerts (R - 1) := treePar_mem_box hR2 (Or.inl hx_box)
      have hdu_lt : gridDepth u < gridDepth x := gridDepth_treePar_lt hR2 (Or.inl hx_box) hx0
      have hu_to_0 : (delGraph η' x).Reachable u (0, 0) := by
        rw [← treePar_iter_zero hR2 (gridDepth u) u le_rfl (Or.inl hu_box)]
        refine hwalk_par (gridDepth u) u (Or.inl hu_box) le_rfl fun j hj heq => ?_
        have h1 := (gridDepth_iter_eq hR2 j u hj (Or.inl hu_box)).1
        rw [heq] at h1; omega
      exact ⟨u, hu_adj, hw_to_0.trans hu_to_0.symm⟩
  rcases hbuild_nb w₁ (Or.inl rfl) with ⟨u₁, ha₁, hr₁⟩
  rcases hbuild_nb w₂ (Or.inr (Or.inl rfl)) with ⟨u₂, ha₂, hr₂⟩
  rcases hbuild_nb w₃ (Or.inr (Or.inr rfl)) with ⟨u₃, ha₃, hr₃⟩
  have hinf_del : ∀ w u, InInfOut R η w → (delGraph η' x).Reachable w u → InInfDel η' x u := by
    intro w u hwo hwu M
    rcases hwo M with ⟨z, hzM, hwz⟩
    exact ⟨z, hzM, hwu.symm.trans (hout_reach_del hwz)⟩
  have hc1 : color u₁ = some 0 := (hcolor_reach hr₁).symm.trans hcolor_w1
  have hc2 : color u₂ = some 1 := (hcolor_reach hr₂).symm.trans hcolor_w2
  have hc3 : color u₃ = some 2 := (hcolor_reach hr₃).symm.trans hcolor_w3
  exact ⟨u₁, u₂, u₃, ha₁, ha₂, ha₃,
    hinf_del w₁ u₁ ho₁ hr₁, hinf_del w₂ u₂ ho₂ hr₂, hinf_del w₃ u₃ ho₃ hr₃,
    fun h => by have := (hc1.symm.trans (hcolor_reach h)).trans hc2; simp at this,
    fun h => by have := (hc2.symm.trans (hcolor_reach h)).trans hc3; simp at this,
    fun h => by have := (hc1.symm.trans (hcolor_reach h)).trans hc3; simp at this⟩

/-- Step 3b + 3c combined: `nu (AtLeastKInf 2) = 0` (Burton–Keane uniqueness!). -/
lemma nu_atLeastTwoInf_eq_zero : nu (AtLeastKInf 2) = 0 := by
  rcases nu_shift_ergodic (measurableSet_AtLeastKInf 2) (shift_AtLeastKInf (1, 0) 2) with h20 | h21
  · exact h20
  · exfalso
    have h31 : nu (AtLeastKInf 3) = 1 := nu_atLeast3_of_atLeast2 h21
    have hex_pos : ∃ R : ℕ, 2 ≤ R ∧ ∃ w₁ ∈ sideBdy R, ∃ w₂ ∈ sideBdy R, ∃ w₃ ∈ sideBdy R,
        w₁ ≠ w₂ ∧ w₂ ≠ w₃ ∧ w₁ ≠ w₃ ∧ 0 < nu (GoodTriple R w₁ w₂ w₃) := by
      by_contra hall; push Not at hall
      have h0 : ∀ R (hR : 2 ≤ R), ∀ w₁ ∈ sideBdy R, ∀ w₂ ∈ sideBdy R, ∀ w₃ ∈ sideBdy R,
          nu ({η | w₁ ≠ w₂ ∧ w₂ ≠ w₃ ∧ w₁ ≠ w₃} ∩ GoodTriple R w₁ w₂ w₃) = 0 := by
        intro R hR w₁ hw₁ w₂ hw₂ w₃ hw₃
        by_cases hne : w₁ ≠ w₂ ∧ w₂ ≠ w₃ ∧ w₁ ≠ w₃
        · exact le_antisymm (le_trans (measure_mono Set.inter_subset_right)
            (hall R hR w₁ hw₁ w₂ hw₂ w₃ hw₃ hne.1 hne.2.1 hne.2.2)) zero_le
        · have : {η : Config | w₁ ≠ w₂ ∧ w₂ ≠ w₃ ∧ w₁ ≠ w₃} = ∅ := by ext; simp [hne]
          simp [this]
      have hU0 : nu (⋃ R : ℕ, ⋃ (_ : 2 ≤ R),
          ⋃ w₁ ∈ sideBdy R, ⋃ w₂ ∈ sideBdy R, ⋃ w₃ ∈ sideBdy R,
            {η | w₁ ≠ w₂ ∧ w₂ ≠ w₃ ∧ w₁ ≠ w₃} ∩ GoodTriple R w₁ w₂ w₃) = 0 := by
        refine le_antisymm (le_trans (measure_iUnion_le _) (le_of_eq ?_)) zero_le
        rw [ENNReal.tsum_eq_zero]; intro R
        by_cases hR : 2 ≤ R
        · simp only [hR, Set.iUnion_true]
          refine le_antisymm (le_trans (measure_biUnion_finset_le _ _) (le_of_eq ?_)) zero_le
          rw [Finset.sum_eq_zero]; intro w₁ hw₁
          refine le_antisymm (le_trans (measure_biUnion_finset_le _ _) (le_of_eq ?_)) zero_le
          rw [Finset.sum_eq_zero]; intro w₂ hw₂
          refine le_antisymm (le_trans (measure_biUnion_finset_le _ _) (le_of_eq ?_)) zero_le
          rw [Finset.sum_eq_zero]; intro w₃ hw₃
          exact h0 R hR w₁ hw₁ w₂ hw₂ w₃ hw₃
        · simp only [hR, Set.iUnion_of_empty, measure_empty]
      have : nu (AtLeastKInf 3) = 0 :=
        le_antisymm (le_trans (measure_mono atLeast3_subset_iUnion_goodTriple) hU0.le) zero_le
      rw [h31] at this; exact one_ne_zero this
    rcases hex_pos with ⟨R, hR2, w₁, hw₁, w₂, hw₂, w₃, hw₃, hne12, hne23, hne13, hG_pos⟩
    have hG_meas : MeasurableSet (GoodTriple R w₁ w₂ w₃) :=
      (((((measurableSet_InInfOut R w₁).inter (measurableSet_InInfOut R w₂)).inter
        (measurableSet_InInfOut R w₃)).inter
        (measurableSet_reachable_of_adj (measurableSet_outAdj R) w₁ w₂).compl).inter
        (measurableSet_reachable_of_adj (measurableSet_outAdj R) w₂ w₃).compl).inter
        (measurableSet_reachable_of_adj (measurableSet_outAdj R) w₁ w₃).compl |> fun h => by
          convert h using 1; ext η; simp [GoodTriple, and_assoc]
    rcases exists_median_branches hR2 hw₁ hw₂ hw₃ hne12 hne23 hne13 with ⟨x, hx_box, hb12, hb23, hb13⟩
    let c : innerBonds R → Bool :=
      fun e => decide (e.1 ∈ combBonds R ∪ {spoke R w₁, spoke R w₂, spoke R w₃})
    have hfe : ((1 / 2 : ENNReal) ^ (innerBonds R).card) * nu (GoodTriple R w₁ w₂ w₃) ≤
        nu {η | IsTrif η x} :=
      nu_finite_energy (innerBonds R) c hG_meas (measurableSet_IsTrif x)
        (fun _ hη => isTrif_of_goodTriple hR2 hw₁ hw₂ hw₃ hx_box hb12 hb23 hb13 hη)
    rw [nu_IsTrif_eq x, nu_IsTrif_zero] at hfe
    have hpos_lhs : 0 < ((1 / 2 : ENNReal) ^ (innerBonds R).card) * nu (GoodTriple R w₁ w₂ w₃) :=
      ENNReal.mul_pos (ENNReal.pow_ne_zero (by norm_num) _) hG_pos.ne'
    exact not_lt.mpr (le_trans hfe (le_refl 0)) hpos_lhs

/-! ### Part 4: Zhang's argument (`nu (AtLeastKInf 1) = 0`) and `OMA.solution` -/

/-! #### 4A: Four-way FKG for antitone intersections of increasing cylinders -/

lemma nu_fkg_four_antitone {F : ℕ → Finset Bond}
    (S₁ S₂ S₃ S₄ : ∀ M : ℕ, Set (F M → Bool))
    (hinc₁ : ∀ M (x y : F M → Bool), (∀ i, x i = true → y i = true) → x ∈ S₁ M → y ∈ S₁ M)
    (hinc₂ : ∀ M (x y : F M → Bool), (∀ i, x i = true → y i = true) → x ∈ S₂ M → y ∈ S₂ M)
    (hinc₃ : ∀ M (x y : F M → Bool), (∀ i, x i = true → y i = true) → x ∈ S₃ M → y ∈ S₃ M)
    (hinc₄ : ∀ M (x y : F M → Bool), (∀ i, x i = true → y i = true) → x ∈ S₄ M → y ∈ S₄ M)
    (hant₁ : Antitone fun M => cyl (F M) (S₁ M))
    (hant₂ : Antitone fun M => cyl (F M) (S₂ M))
    (hant₃ : Antitone fun M => cyl (F M) (S₃ M))
    (hant₄ : Antitone fun M => cyl (F M) (S₄ M)) :
    (nu (⋂ M, cyl (F M) (S₁ M))ᶜ).toReal * (nu (⋂ M, cyl (F M) (S₂ M))ᶜ).toReal *
    (nu (⋂ M, cyl (F M) (S₃ M))ᶜ).toReal * (nu (⋂ M, cyl (F M) (S₄ M))ᶜ).toReal ≤
      (nu ((⋂ M, cyl (F M) (S₁ M)) ∪ (⋂ M, cyl (F M) (S₂ M)) ∪
        (⋂ M, cyl (F M) (S₃ M)) ∪ (⋂ M, cyl (F M) (S₄ M)))ᶜ).toReal := by
  let U₁ (M : ℕ) : Set Config := (cyl (F M) (S₁ M))ᶜ
  let U₂ (M : ℕ) : Set Config := (cyl (F M) (S₂ M))ᶜ
  let U₃ (M : ℕ) : Set Config := (cyl (F M) (S₃ M))ᶜ
  let U₄ (M : ℕ) : Set Config := (cyl (F M) (S₄ M))ᶜ
  have hmono₁ : Monotone U₁ := fun _ _ h => Set.compl_subset_compl.mpr (hant₁ h)
  have hmono₂ : Monotone U₂ := fun _ _ h => Set.compl_subset_compl.mpr (hant₂ h)
  have hmono₃ : Monotone U₃ := fun _ _ h => Set.compl_subset_compl.mpr (hant₃ h)
  have hmono₄ : Monotone U₄ := fun _ _ h => Set.compl_subset_compl.mpr (hant₄ h)
  have hmonoI : Monotone fun M => U₁ M ∩ U₂ M ∩ U₃ M ∩ U₄ M := fun _ _ h =>
    Set.inter_subset_inter (Set.inter_subset_inter
      (Set.inter_subset_inter (hmono₁ h) (hmono₂ h)) (hmono₃ h)) (hmono₄ h)
  have hstep : ∀ M : ℕ,
      (nu (U₁ M)).toReal * (nu (U₂ M)).toReal * (nu (U₃ M)).toReal * (nu (U₄ M)).toReal ≤
        (nu (U₁ M ∩ U₂ M ∩ U₃ M ∩ U₄ M)).toReal := by
    intro M
    have hcyl_c : ∀ S : Set (F M → Bool), (cyl (F M) S)ᶜ = cyl (F M) Sᶜ := fun S => by ext η; rfl
    have hdec : ∀ S : Set (F M → Bool),
        (∀ x y : F M → Bool, (∀ i, x i = true → y i = true) → x ∈ S → y ∈ S) →
        (∀ x y : F M → Bool, (∀ i, x i = true → y i = true) → y ∈ Sᶜ → x ∈ Sᶜ) :=
      fun _ h x y hxy hy hx => hy (h x y hxy hx)
    have hd1 := hdec (S₁ M) (hinc₁ M)
    have hd2 := hdec (S₂ M) (hinc₂ M)
    have hd3 := hdec (S₃ M) (hinc₃ M)
    have hd4 := hdec (S₄ M) (hinc₄ M)
    have hd12 : ∀ x y : F M → Bool, (∀ i, x i = true → y i = true) → y ∈ (S₁ M)ᶜ ∩ (S₂ M)ᶜ → x ∈ (S₁ M)ᶜ ∩ (S₂ M)ᶜ :=
      fun x y hxy ⟨h1, h2⟩ => ⟨hd1 x y hxy h1, hd2 x y hxy h2⟩
    have hd123 : ∀ x y : F M → Bool, (∀ i, x i = true → y i = true) →
        y ∈ ((S₁ M)ᶜ ∩ (S₂ M)ᶜ) ∩ (S₃ M)ᶜ → x ∈ ((S₁ M)ᶜ ∩ (S₂ M)ᶜ) ∩ (S₃ M)ᶜ :=
      fun x y hxy ⟨h12, h3⟩ => ⟨hd12 x y hxy h12, hd3 x y hxy h3⟩
    have h12 := nu_fkg_cyl_dec (F M) (S₁ M)ᶜ (S₂ M)ᶜ hd1 hd2
    have h123 := nu_fkg_cyl_dec (F M) ((S₁ M)ᶜ ∩ (S₂ M)ᶜ) (S₃ M)ᶜ hd12 hd3
    have h1234 := nu_fkg_cyl_dec (F M) (((S₁ M)ᶜ ∩ (S₂ M)ᶜ) ∩ (S₃ M)ᶜ) (S₄ M)ᶜ hd123 hd4
    have hcI : ∀ A B : Set (F M → Bool), cyl (F M) A ∩ cyl (F M) B = cyl (F M) (A ∩ B) := fun _ _ => by ext; rfl
    have hall : nu (U₁ M) * nu (U₂ M) * nu (U₃ M) * nu (U₄ M) ≤ nu (U₁ M ∩ U₂ M ∩ U₃ M ∩ U₄ M) := by
      simp only [U₁, U₂, U₃, U₄, hcyl_c]
      calc nu (cyl (F M) (S₁ M)ᶜ) * nu (cyl (F M) (S₂ M)ᶜ) * nu (cyl (F M) (S₃ M)ᶜ) * nu (cyl (F M) (S₄ M)ᶜ)
          ≤ nu (cyl (F M) ((S₁ M)ᶜ ∩ (S₂ M)ᶜ)) * nu (cyl (F M) (S₃ M)ᶜ) * nu (cyl (F M) (S₄ M)ᶜ) := by
            rw [← hcI]; gcongr
        _ ≤ nu (cyl (F M) (((S₁ M)ᶜ ∩ (S₂ M)ᶜ) ∩ (S₃ M)ᶜ)) * nu (cyl (F M) (S₄ M)ᶜ) := by
            rw [← hcI]; exact mul_le_mul_left h123 _
        _ ≤ nu (cyl (F M) (((S₁ M)ᶜ ∩ (S₂ M)ᶜ) ∩ (S₃ M)ᶜ) ∩ cyl (F M) (S₄ M)ᶜ) := h1234
        _ = nu (cyl (F M) (S₁ M)ᶜ ∩ cyl (F M) (S₂ M)ᶜ ∩ cyl (F M) (S₃ M)ᶜ ∩ cyl (F M) (S₄ M)ᶜ) := by
            simp only [hcI]
    have htr := ENNReal.toReal_mono (measure_ne_top _ _) hall
    simp only [ENNReal.toReal_mul] at htr
    exact htr
  have ht1 : Filter.Tendsto (fun M => (nu (U₁ M)).toReal) Filter.atTop (nhds (nu (⋃ M, U₁ M)).toReal) :=
    (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp (MeasureTheory.tendsto_measure_iUnion_atTop hmono₁)
  have ht2 : Filter.Tendsto (fun M => (nu (U₂ M)).toReal) Filter.atTop (nhds (nu (⋃ M, U₂ M)).toReal) :=
    (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp (MeasureTheory.tendsto_measure_iUnion_atTop hmono₂)
  have ht3 : Filter.Tendsto (fun M => (nu (U₃ M)).toReal) Filter.atTop (nhds (nu (⋃ M, U₃ M)).toReal) :=
    (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp (MeasureTheory.tendsto_measure_iUnion_atTop hmono₃)
  have ht4 : Filter.Tendsto (fun M => (nu (U₄ M)).toReal) Filter.atTop (nhds (nu (⋃ M, U₄ M)).toReal) :=
    (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp (MeasureTheory.tendsto_measure_iUnion_atTop hmono₄)
  have htI : Filter.Tendsto (fun M => (nu (U₁ M ∩ U₂ M ∩ U₃ M ∩ U₄ M)).toReal) Filter.atTop
      (nhds (nu (⋃ M, U₁ M ∩ U₂ M ∩ U₃ M ∩ U₄ M)).toReal) :=
    (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp (MeasureTheory.tendsto_measure_iUnion_atTop hmonoI)
  have hlim := le_of_tendsto_of_tendsto (((ht1.mul ht2).mul ht3).mul ht4) htI (Filter.Eventually.of_forall hstep)
  have huEq : ∀ (f : ℕ → Set Config), (⋃ M, (f M)ᶜ) = (⋂ M, f M)ᶜ := fun f => by ext x; simp
  have hUI_eq : (⋃ M, U₁ M ∩ U₂ M ∩ U₃ M ∩ U₄ M) =
      ((⋂ M, cyl (F M) (S₁ M)) ∪ (⋂ M, cyl (F M) (S₂ M)) ∪
        (⋂ M, cyl (F M) (S₃ M)) ∪ (⋂ M, cyl (F M) (S₄ M)))ᶜ := by
    ext η
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_union,
      Set.mem_iInter, U₁, U₂, U₃, U₄, not_or, not_forall]
    constructor
    · rintro ⟨M, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩
      exact ⟨⟨⟨⟨M, h1⟩, ⟨M, h2⟩⟩, ⟨M, h3⟩⟩, ⟨M, h4⟩⟩
    · rintro ⟨⟨⟨⟨M₁, h1⟩, ⟨M₂, h2⟩⟩, ⟨M₃, h3⟩⟩, ⟨M₄, h4⟩⟩
      let M := max (max M₁ M₂) (max M₃ M₄)
      exact ⟨M, ⟨⟨⟨hmono₁ (le_trans (le_max_left _ _) (le_max_left _ _)) h1,
        hmono₂ (le_trans (le_max_right _ _) (le_max_left _ _)) h2⟩,
        hmono₃ (le_trans (le_max_left _ _) (le_max_right _ _)) h3⟩,
        hmono₄ (le_trans (le_max_right _ _) (le_max_right _ _)) h4⟩⟩
  rw [huEq, huEq, huEq, huEq, hUI_eq] at hlim
  exact hlim

/-! #### 4B: Exterior primal & dual arm events and four-way rotation symmetry -/

/-- Exterior primal graph using ONLY bonds outside `boxBonds N`. -/
def extPrimal (N : ℕ) (η : Config) : SimpleGraph Grid where
  Adj u v :=
    (v = (u.1 + 1, u.2) ∧ (u, false) ∉ boxBonds N ∧ η (u, false) = true) ∨
    (u = (v.1 + 1, v.2) ∧ (v, false) ∉ boxBonds N ∧ η (v, false) = true) ∨
    (v = (u.1, u.2 + 1) ∧ (u, true) ∉ boxBonds N ∧ η (u, true) = true) ∨
    (u = (v.1, v.2 + 1) ∧ (v, true) ∉ boxBonds N ∧ η (v, true) = true)
  symm := ⟨fun _ _ h => by
    rcases h with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
      have := congrArg Prod.fst h <;> have := congrArg Prod.snd h <;> omega⟩

/-- Finite-box cutoff of `extPrimal N η` using ONLY bonds in `boxBonds M \ boxBonds N`. -/
def extPrimalBox (N M : ℕ) (η : Config) : SimpleGraph Grid where
  Adj u v :=
    (v = (u.1 + 1, u.2) ∧ (u, false) ∈ boxBonds M ∧ (u, false) ∉ boxBonds N ∧ η (u, false) = true) ∨
    (u = (v.1 + 1, v.2) ∧ (v, false) ∈ boxBonds M ∧ (v, false) ∉ boxBonds N ∧ η (v, false) = true) ∨
    (v = (u.1, u.2 + 1) ∧ (u, true) ∈ boxBonds M ∧ (u, true) ∉ boxBonds N ∧ η (u, true) = true) ∨
    (u = (v.1, v.2 + 1) ∧ (v, true) ∈ boxBonds M ∧ (v, true) ∉ boxBonds N ∧ η (v, true) = true)
  symm := ⟨fun _ _ h => by
    rcases h with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
      have := congrArg Prod.fst h <;> have := congrArg Prod.snd h <;> omega⟩

def InInfExtPrimal (N : ℕ) (η : Config) (v : Grid) : Prop :=
  ∀ M : ℕ, ∃ u : Grid, (M : ℤ) < max |u.1| |u.2| ∧ (extPrimal N η).Reachable v u

def SideW (N : ℕ) : Finset Grid := (bdyVerts N).filter fun v => v.1 = -(N : ℤ)
def SideE (N : ℕ) : Finset Grid := (bdyVerts N).filter fun v => v.1 = (N : ℤ)
def SideN (N : ℕ) : Finset Grid := (bdyVerts N).filter fun v => v.2 = (N : ℤ)
def SideS (N : ℕ) : Finset Grid := (bdyVerts N).filter fun v => v.2 = -(N : ℤ)

def PrimalArm (N : ℕ) (S : Finset Grid) : Set Config :=
  {η | ∃ w ∈ S, InInfExtPrimal N η w}

/-- Dual box `[-N, N - 1] × [-N, N - 1]` strictly inside the primal box `[-N, N] × [-N, N]`. -/
def dualBox (N : ℕ) : Finset Grid :=
  Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1) ×ˢ Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1)

/-- Dual bonds whose primal counterpart lies in `boxBonds N`. -/
def dualInnerBonds (N : ℕ) : Finset Bond :=
  (boxBonds N).image dualBond.symm

lemma mem_dualInnerBonds_iff (N : ℕ) (e : Bond) :
    e ∈ dualInnerBonds N ↔ dualBond e ∈ boxBonds N := by
  rw [dualInnerBonds, Finset.mem_image]
  constructor
  · rintro ⟨b, hb, rfl⟩; simpa using hb
  · intro h; exact ⟨dualBond e, h, dualBond.left_inv e⟩

/-- Exterior dual graph (evaluated on a config `ξ`, to be applied to `ξ = dualCfg η`):
    uses ONLY bonds `e ∉ dualInnerBonds N`. -/
def extDualGraph (N : ℕ) (ξ : Config) : SimpleGraph Grid where
  Adj u v :=
    (v = (u.1 + 1, u.2) ∧ (u, false) ∉ dualInnerBonds N ∧ ξ (u, false) = true) ∨
    (u = (v.1 + 1, v.2) ∧ (v, false) ∉ dualInnerBonds N ∧ ξ (v, false) = true) ∨
    (v = (u.1, u.2 + 1) ∧ (u, true) ∉ dualInnerBonds N ∧ ξ (u, true) = true) ∨
    (u = (v.1, v.2 + 1) ∧ (v, true) ∉ dualInnerBonds N ∧ ξ (v, true) = true)
  symm := ⟨fun _ _ h => by
    rcases h with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
      have := congrArg Prod.fst h <;> have := congrArg Prod.snd h <;> omega⟩

def extDualBox (N M : ℕ) (ξ : Config) : SimpleGraph Grid where
  Adj u v :=
    (v = (u.1 + 1, u.2) ∧ (u, false) ∈ boxBonds M ∧ (u, false) ∉ dualInnerBonds N ∧ ξ (u, false) = true) ∨
    (u = (v.1 + 1, v.2) ∧ (v, false) ∈ boxBonds M ∧ (v, false) ∉ dualInnerBonds N ∧ ξ (v, false) = true) ∨
    (v = (u.1, u.2 + 1) ∧ (u, true) ∈ boxBonds M ∧ (u, true) ∉ dualInnerBonds N ∧ ξ (u, true) = true) ∨
    (u = (v.1, v.2 + 1) ∧ (v, true) ∈ boxBonds M ∧ (v, true) ∉ dualInnerBonds N ∧ ξ (v, true) = true)
  symm := ⟨fun _ _ h => by
    rcases h with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
      have := congrArg Prod.fst h <;> have := congrArg Prod.snd h <;> omega⟩

def InInfExtDual (N : ℕ) (ξ : Config) (v : Grid) : Prop :=
  ∀ M : ℕ, ∃ u : Grid, (M : ℤ) < max |u.1| |u.2| ∧ (extDualGraph N ξ).Reachable v u

def DualSideN (N : ℕ) : Finset Grid := (Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1)).image fun a => (a, (N : ℤ))
def DualSideS (N : ℕ) : Finset Grid := (Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1)).image fun a => (a, -(N : ℤ) - 1)
def DualSideE (N : ℕ) : Finset Grid := (Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1)).image fun b => ((N : ℤ), b)
def DualSideW (N : ℕ) : Finset Grid := (Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1)).image fun b => (-(N : ℤ) - 1, b)

def DualArm (N : ℕ) (S : Finset Grid) : Set Config :=
  {ξ | ∃ g ∈ S, InInfExtDual N ξ g}

/-- Membership characterization of `boxBonds N`. -/
lemma mem_boxBonds_iff (N : ℕ) (e : Bond) :
    e ∈ boxBonds N ↔
      (e.2 = false ∧ -(N : ℤ) ≤ e.1.1 ∧ e.1.1 ≤ (N : ℤ) - 1 ∧ -(N : ℤ) ≤ e.1.2 ∧ e.1.2 ≤ (N : ℤ)) ∨
      (e.2 = true ∧ -(N : ℤ) ≤ e.1.1 ∧ e.1.1 ≤ (N : ℤ) ∧ -(N : ℤ) ≤ e.1.2 ∧ e.1.2 ≤ (N : ℤ) - 1) := by
  rcases e with ⟨⟨a, b⟩, d⟩
  simp only [boxBonds, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_Icc,
    Prod.mk.injEq]
  cases d
  · simp [and_assoc]
  · simp [and_assoc]

/-- Characterization of `dualInnerBonds N`: bonds with at least one endpoint in `dualBox N`. -/
lemma mem_dualInnerBonds_coords (N : ℕ) (e : Bond) :
    e ∈ dualInnerBonds N ↔
      (e.2 = false ∧ -(N : ℤ) - 1 ≤ e.1.1 ∧ e.1.1 ≤ (N : ℤ) - 1 ∧ -(N : ℤ) ≤ e.1.2 ∧ e.1.2 ≤ (N : ℤ) - 1) ∨
      (e.2 = true ∧ -(N : ℤ) ≤ e.1.1 ∧ e.1.1 ≤ (N : ℤ) - 1 ∧ -(N : ℤ) - 1 ≤ e.1.2 ∧ e.1.2 ≤ (N : ℤ) - 1) := by
  rw [mem_dualInnerBonds_iff, mem_boxBonds_iff]
  rcases e with ⟨⟨a, b⟩, d⟩
  cases d <;> simp [dualBond]

lemma rotBond_mem_boxBonds (N : ℕ) (e : Bond) : rotBond e ∈ boxBonds N ↔ e ∈ boxBonds N := by
  rw [mem_boxBonds_iff, mem_boxBonds_iff]
  rcases e with ⟨⟨a, b⟩, d⟩
  cases d <;> simp [rotBond] <;> omega

lemma rot_extPrimal_adj (N : ℕ) (η : Config) (u v : Grid) :
    (extPrimal N (rotCfg η)).Adj u v ↔ (extPrimal N η).Adj (-u.2, u.1) (-v.2, v.1) := by
  have h1 : ∀ e, e ∉ boxBonds N ↔ rotBond e ∉ boxBonds N := fun e => (rotBond_mem_boxBonds N e).not.symm
  change ((v = (u.1 + 1, u.2) ∧ (u, false) ∉ boxBonds N ∧ η (rotBond (u, false)) = true) ∨
      (u = (v.1 + 1, v.2) ∧ (v, false) ∉ boxBonds N ∧ η (rotBond (v, false)) = true) ∨
      (v = (u.1, u.2 + 1) ∧ (u, true) ∉ boxBonds N ∧ η (rotBond (u, true)) = true) ∨
      (u = (v.1, v.2 + 1) ∧ (v, true) ∉ boxBonds N ∧ η (rotBond (v, true)) = true)) ↔
    (((-v.2, v.1) = (-u.2 + 1, u.1) ∧ ((-u.2, u.1), false) ∉ boxBonds N ∧ η ((-u.2, u.1), false) = true) ∨
      ((-u.2, u.1) = (-v.2 + 1, v.1) ∧ ((-v.2, v.1), false) ∉ boxBonds N ∧ η ((-v.2, v.1), false) = true) ∨
      ((-v.2, v.1) = (-u.2, u.1 + 1) ∧ ((-u.2, u.1), true) ∉ boxBonds N ∧ η ((-u.2, u.1), true) = true) ∨
      ((-u.2, u.1) = (-v.2, v.1 + 1) ∧ ((-v.2, v.1), true) ∉ boxBonds N ∧ η ((-v.2, v.1), true) = true))
  constructor
  · rintro (⟨rfl, hni, ho⟩ | ⟨rfl, hni, ho⟩ | ⟨rfl, hni, ho⟩ | ⟨rfl, hni, ho⟩)
    · right; right; left; exact ⟨rfl, (h1 _).mp hni, ho⟩
    · right; right; right; exact ⟨rfl, (h1 _).mp hni, ho⟩
    · right; left
      have hnb : ((-u.2 - 1, u.1), false) = ((- (u.2 + 1), u.1), false) := by ext <;> simp; omega
      exact ⟨by ext <;> simp, hnb ▸ (h1 _).mp hni, hnb ▸ ho⟩
    · left
      have hnb : ((-v.2 - 1, v.1), false) = ((-(v.2 + 1), v.1), false) := by ext <;> simp; omega
      exact ⟨by ext <;> simp, hnb ▸ (h1 _).mp hni, hnb ▸ ho⟩
  · rintro (⟨heq, hni, ho⟩ | ⟨heq, hni, ho⟩ | ⟨heq, hni, ho⟩ | ⟨heq, hni, ho⟩)
    · rcases Prod.mk.inj heq with ⟨hx, hy⟩
      have huv : u = (v.1, v.2 + 1) := by ext <;> omega
      right; right; right
      have hnb : rotBond (v, true) = ((-u.2, u.1), false) := by
        simp only [rotBond]; ext <;> simp <;> omega
      exact ⟨huv, (h1 _).mpr (hnb.symm ▸ hni), hnb.symm ▸ ho⟩
    · rcases Prod.mk.inj heq with ⟨hx, hy⟩
      have hvu : v = (u.1, u.2 + 1) := by ext <;> omega
      right; right; left
      have hnb : rotBond (u, true) = ((-v.2, v.1), false) := by
        simp only [rotBond]; ext <;> simp <;> omega
      exact ⟨hvu, (h1 _).mpr (hnb.symm ▸ hni), hnb.symm ▸ ho⟩
    · rcases Prod.mk.inj heq with ⟨hx, hy⟩
      have hvu : v = (u.1 + 1, u.2) := by ext <;> omega
      left
      exact ⟨hvu, (h1 _).mpr hni, ho⟩
    · rcases Prod.mk.inj heq with ⟨hx, hy⟩
      have huv : u = (v.1 + 1, v.2) := by ext <;> omega
      right; left
      exact ⟨huv, (h1 _).mpr hni, ho⟩

lemma rot_InInfExtPrimal (N : ℕ) (η : Config) (v : Grid) :
    InInfExtPrimal N (rotCfg η) v ↔ InInfExtPrimal N η (-v.2, v.1) := by
  let φ : extPrimal N (rotCfg η) ≃g extPrimal N η :=
    { toFun := fun p => (-p.2, p.1)
      invFun := fun p => (p.2, -p.1)
      left_inv := fun ⟨a, b⟩ => by simp
      right_inv := fun ⟨a, b⟩ => by simp
      map_rel_iff' := fun {a b} => (rot_extPrimal_adj N η a b).symm }
  have hreach : ∀ u w, (extPrimal N (rotCfg η)).Reachable u w ↔
      (extPrimal N η).Reachable (-u.2, u.1) (-w.2, w.1) := fun u w =>
    ⟨fun ⟨p⟩ => ⟨p.map φ.toHom⟩, fun ⟨p⟩ => ⟨(p.map φ.symm.toHom).copy (φ.left_inv u) (φ.left_inv w)⟩⟩
  constructor
  · intro h M; rcases h M with ⟨u, hu, hr⟩
    refine ⟨(-u.2, u.1), ?_, (hreach v u).mp hr⟩
    simp only [abs_neg, max_comm]; exact hu
  · intro h M; rcases h M with ⟨u, hu, hr⟩
    refine ⟨(u.2, -u.1), ?_, (hreach v (u.2, -u.1)).mpr (by simpa using hr)⟩
    simp only [abs_neg, max_comm]; exact hu

lemma nu_primalArm_sides_eq (N : ℕ) :
    nu (PrimalArm N (SideE N)) = nu (PrimalArm N (SideN N)) ∧
    nu (PrimalArm N (SideN N)) = nu (PrimalArm N (SideW N)) ∧
    nu (PrimalArm N (SideW N)) = nu (PrimalArm N (SideS N)) := by
  have hmeas : ∀ S : Finset Grid, MeasurableSet (PrimalArm N S) := by
    intro S
    have hEq : PrimalArm N S = ⋃ w ∈ S, ⋂ M : ℕ, ⋃ u : Grid,
        {η | (M : ℤ) < max |u.1| |u.2|} ∩ {η | (extPrimal N η).Reachable w u} := by
      ext η; simp [PrimalArm, InInfExtPrimal]
    rw [hEq]
    have hadj : ∀ u v : Grid, MeasurableSet {η : Config | (extPrimal N η).Adj u v} := by
      intro u v
      have hb : ∀ e : Bond, MeasurableSet {η : Config | η e = true} := fun e =>
        show MeasurableSet ((fun η : Config => η e) ⁻¹' {true}) from
          measurable_pi_apply e (MeasurableSet.singleton true)
      change MeasurableSet {η : Config |
        (v = (u.1 + 1, u.2) ∧ (u, false) ∉ boxBonds N ∧ η (u, false) = true) ∨
        (u = (v.1 + 1, v.2) ∧ (v, false) ∉ boxBonds N ∧ η (v, false) = true) ∨
        (v = (u.1, u.2 + 1) ∧ (u, true) ∉ boxBonds N ∧ η (u, true) = true) ∨
        (u = (v.1, v.2 + 1) ∧ (v, true) ∉ boxBonds N ∧ η (v, true) = true)}
      exact ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter (hb _))).union
        (((MeasurableSet.const _).inter ((MeasurableSet.const _).inter (hb _))).union
          (((MeasurableSet.const _).inter ((MeasurableSet.const _).inter (hb _))).union
            ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter (hb _)))))
    exact Finset.measurableSet_biUnion S fun w _ =>
      MeasurableSet.iInter fun M => MeasurableSet.iUnion fun u =>
        (MeasurableSet.const _).inter (measurableSet_reachable_of_adj hadj w u)
  have hrot_pre : ∀ S₁ S₂ : Finset Grid,
      (∀ w, w ∈ S₁ ↔ (-w.2, w.1) ∈ S₂) →
      rotCfg ⁻¹' PrimalArm N S₁ = PrimalArm N S₂ := by
    intro S₁ S₂ hbij
    ext η
    simp only [Set.mem_preimage, PrimalArm, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w, hw, hinf⟩
      exact ⟨(-w.2, w.1), (hbij w).mp hw, (rot_InInfExtPrimal N η w).mp hinf⟩
    · rintro ⟨w, hw, hinf⟩
      exact ⟨(w.2, -w.1), (hbij _).mpr (by simpa using hw),
        (rot_InInfExtPrimal N η _).mpr (by simpa using hinf)⟩
  have hstep : ∀ S₁ S₂ : Finset Grid, (∀ w, w ∈ S₁ ↔ (-w.2, w.1) ∈ S₂) →
      nu (PrimalArm N S₁) = nu (PrimalArm N S₂) := fun S₁ S₂ hbij => by
    rw [← hrot_pre S₁ S₂ hbij,
      measurePreserving_rotCfg.measure_preimage (hmeas S₁).nullMeasurableSet]
  refine ⟨hstep _ _ ?_, hstep _ _ ?_, hstep _ _ ?_⟩
  · intro ⟨a, b⟩; simp [SideE, SideN, bdyVerts, mem_boxVerts, max_comm]; omega
  · intro ⟨a, b⟩; simp [SideN, SideW, bdyVerts, mem_boxVerts, max_comm]; omega
  · intro ⟨a, b⟩; simp [SideW, SideS, bdyVerts, mem_boxVerts, max_comm]; omega

/-- Finite-box cutoff representation of `PrimalArm N S` as an antitone intersection of increasing cylinders. -/
lemma primalArm_eq_iInter_cyl (N : ℕ) (S : Finset Grid) (hS : S ⊆ bdyVerts N) :
    ∃ (T : ∀ M : ℕ, Set (boxBonds (N + 1 + M) → Bool)),
      (∀ M (x y : boxBonds (N + 1 + M) → Bool), (∀ i, x i = true → y i = true) → x ∈ T M → y ∈ T M) ∧
      Antitone (fun M => cyl (boxBonds (N + 1 + M)) (T M)) ∧
      PrimalArm N S = ⋂ M : ℕ, cyl (boxBonds (N + 1 + M)) (T M) := by
  let extM (M : ℕ) (η : Config) : Prop :=
    ∃ w ∈ S, ∃ z ∈ bdyVerts (N + 1 + M), (extPrimalBox N (N + 1 + M) η).Reachable w z
  let T (M : ℕ) : Set (boxBonds (N + 1 + M) → Bool) :=
    {x | extM M (fun e => if h : e ∈ boxBonds (N + 1 + M) then x ⟨e, h⟩ else false)}
  have hcyl_eq : ∀ M η, η ∈ cyl (boxBonds (N + 1 + M)) (T M) ↔ extM M η := by
    intro M η
    have hgraph_eq : extPrimalBox N (N + 1 + M)
        (fun e => if h : e ∈ boxBonds (N + 1 + M) then η e else false) = extPrimalBox N (N + 1 + M) η := by
      ext u v
      simp only [extPrimalBox]
      constructor
      · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
        · exact Or.inl ⟨h1, h2, h3, by simpa [h2] using h4⟩
        · exact Or.inr (Or.inl ⟨h1, h2, h3, by simpa [h2] using h4⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, by simpa [h2] using h4⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, by simpa [h2] using h4⟩))
      · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
        · exact Or.inl ⟨h1, h2, h3, by simpa [h2] using h4⟩
        · exact Or.inr (Or.inl ⟨h1, h2, h3, by simpa [h2] using h4⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, by simpa [h2] using h4⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, by simpa [h2] using h4⟩))
    simp only [mem_cyl, T, Set.mem_ofPred_eq, extM, hgraph_eq]
  have hcut : ∀ {K : ℕ} {η : Config} {a b : Grid} (p : (extPrimal N η).Walk a b),
      N + 1 ≤ K → a ∈ boxVerts K → (K : ℤ) ≤ max |b.1| |b.2| →
      ∃ z ∈ bdyVerts K, (extPrimalBox N K η).Reachable a z := by
    intro K η a b p hK ha hb
    induction p with
    | nil =>
      rw [mem_boxVerts_iff_max] at ha
      exact ⟨_, Finset.mem_filter.mpr ⟨mem_boxVerts_iff_max.mpr ha, le_antisymm ha hb⟩, .refl _⟩
    | @cons a b' c' hadj p' ih =>
      by_cases hbd : max |a.1| |a.2| = (K : ℤ)
      · exact ⟨a, Finset.mem_filter.mpr ⟨ha, hbd⟩, .refl _⟩
      · rw [mem_boxVerts_iff_max] at ha
        have hlt : max |a.1| |a.2| ≤ (K : ℤ) - 1 := by omega
        rw [max_le_iff, abs_le, abs_le] at hlt
        have hb' : b' ∈ boxVerts K := by
          rw [mem_boxVerts]
          rcases hadj with ⟨rfl, _⟩ | ⟨h, _⟩ | ⟨rfl, _⟩ | ⟨h, _⟩ <;>
            simp only [Prod.ext_iff] at * <;> omega
        have hadjK : (extPrimalBox N K η).Adj a b' := by
          rcases hadj with ⟨rfl, hni, ho⟩ | ⟨rfl, hni, ho⟩ | ⟨rfl, hni, ho⟩ | ⟨rfl, hni, ho⟩
          · exact Or.inl ⟨rfl, (mem_boxBonds_iff K (a, false)).mpr
              (Or.inl ⟨rfl, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩), hni, ho⟩
          · exact Or.inr (Or.inl ⟨rfl, (mem_boxBonds_iff K (b', false)).mpr
              (Or.inl ⟨rfl, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩), hni, ho⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, (mem_boxBonds_iff K (a, true)).mpr
              (Or.inr ⟨rfl, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩), hni, ho⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨rfl, (mem_boxBonds_iff K (b', true)).mpr
              (Or.inr ⟨rfl, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩), hni, ho⟩))
        rcases ih hb' hb with ⟨z, hz, hr⟩
        exact ⟨z, hz, hadjK.reachable.trans hr⟩
  have hbox_le_ext : ∀ M η a b, (extPrimalBox N M η).Reachable a b → (extPrimal N η).Reachable a b := by
    intro M η a b ⟨w⟩
    exact ⟨w.map ⟨id, fun h => by
      rcases h with ⟨h1, _, h2, h3⟩ | ⟨h1, _, h2, h3⟩ | ⟨h1, _, h2, h3⟩ | ⟨h1, _, h2, h3⟩
      · exact Or.inl ⟨h1, h2, h3⟩
      · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3⟩))⟩⟩
  refine ⟨T, ?_, ?_, ?_⟩
  · intro M x y hxy ⟨w, hw, z, hz, ⟨p⟩⟩
    refine ⟨w, hw, z, hz, ⟨p.map ⟨id, fun h => ?_⟩⟩⟩
    have hmo : ∀ e (he : e ∈ boxBonds (N + 1 + M)),
        (if h : e ∈ boxBonds (N + 1 + M) then x ⟨e, h⟩ else false) = true →
        (if h : e ∈ boxBonds (N + 1 + M) then y ⟨e, h⟩ else false) = true := fun e he hx => by
      simp only [he, ↓reduceDIte] at hx ⊢; exact hxy ⟨e, he⟩ hx
    rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · exact Or.inl ⟨h1, h2, h3, hmo _ h2 h4⟩
    · exact Or.inr (Or.inl ⟨h1, h2, h3, hmo _ h2 h4⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, hmo _ h2 h4⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, hmo _ h2 h4⟩))
  · intro M₁ M₂ hle η hη
    rw [hcyl_eq] at hη ⊢
    rcases hη with ⟨w, hw, z, hz, hr⟩
    have hwB : w ∈ boxVerts (N + 1 + M₁) := by
      have := (Finset.mem_filter.mp (hS hw)).1
      rw [mem_boxVerts] at this ⊢; omega
    have hzM : ((N + 1 + M₁ : ℕ) : ℤ) ≤ max |z.1| |z.2| := by
      have := (Finset.mem_filter.mp hz).2; omega
    rcases hbox_le_ext _ _ _ _ hr with ⟨p⟩
    rcases hcut p (by omega) hwB hzM with ⟨z', hz', hr'⟩
    exact ⟨w, hw, z', hz', hr'⟩
  · ext η
    simp only [PrimalArm, Set.mem_ofPred_eq, Set.mem_iInter, hcyl_eq, extM]
    constructor
    · rintro ⟨w, hw, hinf⟩ M
      rcases hinf (N + 1 + M) with ⟨u, hu, ⟨p⟩⟩
      have hwB : w ∈ boxVerts (N + 1 + M) := by
        have := (Finset.mem_filter.mp (hS hw)).1
        rw [mem_boxVerts] at this ⊢; omega
      rcases hcut p (by omega) hwB (by omega) with ⟨z, hz, hr⟩
      exact ⟨w, hw, z, hz, hr⟩
    · intro hall
      by_contra hnone; push Not at hnone
      have hbd : ∀ w ∈ S, ∃ K_w : ℕ, ∀ z, (extPrimal N η).Reachable w z → max |z.1| |z.2| ≤ (K_w : ℤ) := by
        intro w hw
        have hni := hnone w hw
        unfold InInfExtPrimal at hni; push Not at hni
        rcases hni with ⟨Kw, hKw⟩
        exact ⟨Kw, fun z hz => by by_contra hlt; push Not at hlt; exact hKw z hlt hz⟩
      choose K_w hKw using hbd
      let M : ℕ := S.attach.sup fun w => K_w w.1 w.2
      rcases hall M with ⟨w, hw, z, hz, hr⟩
      have h1 := hKw w hw z (hbox_le_ext _ _ _ _ hr)
      have h2 : K_w w hw ≤ M :=
        Finset.le_sup (f := fun x : {x // x ∈ S} => K_w x.1 x.2) (Finset.mem_attach S ⟨w, hw⟩)
      have hz_eq := (Finset.mem_filter.mp hz).2
      omega

/-- Any `u ∈ boxVerts N` with `InInf η u` exits `boxVerts N` at some `w ∈ bdyVerts N` with `InInfExtPrimal N η w`. -/
lemma exists_exit_bdyVerts {N : ℕ} {η : Config} {u : Grid}
    (hu : u ∈ boxVerts N) (hu_inf : InInf η u) :
    ∃ w ∈ bdyVerts N, InInfExtPrimal N η w := by
  have hstep : ∀ M : ℕ, N ≤ M →
      ∃ w ∈ bdyVerts N, ∃ z : Grid, (M : ℤ) < max |z.1| |z.2| ∧ (extPrimal N η).Reachable w z := by
    intro M hM
    rcases hu_inf M with ⟨z, hzM, ⟨p⟩⟩
    have hex : ∀ {a b : Grid} (q : (primalGraph η).Walk a b),
        (M : ℤ) < max |b.1| |b.2| →
        (∃ w ∈ bdyVerts N, (extPrimal N η).Reachable w b) ∨
        (∀ x ∈ q.support, x ∉ boxVerts N) := by
      intro a b q hbM
      induction q with
      | nil => right; intro x hx; simp at hx; subst hx; rw [mem_boxVerts_iff_max]; omega
      | @cons a b' c' hadj q' ih =>
        rcases ih hbM with ⟨w, hw, hwb⟩ | hall
        · left; exact ⟨w, hw, hwb⟩
        · by_cases ha : a ∈ boxVerts N
          · left
            have hb'_out : b' ∉ boxVerts N := hall b' (by simp)
            have ha_bdy : a ∈ bdyVerts N := by
              rw [bdyVerts, Finset.mem_filter]
              refine ⟨ha, ?_⟩
              rw [mem_boxVerts_iff_max] at ha hb'_out
              by_contra hne
              have hlt : max |a.1| |a.2| ≤ (N : ℤ) - 1 := by omega
              rw [max_le_iff, abs_le, abs_le] at hlt
              apply hb'_out; rw [max_le_iff, abs_le, abs_le]
              rcases hadj with ⟨rfl, _⟩ | ⟨h, _⟩ | ⟨rfl, _⟩ | ⟨h, _⟩ <;>
                simp only [Prod.ext_iff] at * <;> exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
            have hstep_ext : ∀ {x y : Grid}, (primalGraph η).Adj x y →
                (x ∉ boxVerts N ∨ y ∉ boxVerts N) → (extPrimal N η).Adj x y := by
              intro x y hxy hout
              have hnotB : ∀ e : Bond,
                  ((e.2 = false ∧ ((e.1 = x ∧ y = (x.1 + 1, x.2)) ∨ (e.1 = y ∧ x = (y.1 + 1, y.2)))) ∨
                   (e.2 = true ∧ ((e.1 = x ∧ y = (x.1, x.2 + 1)) ∨ (e.1 = y ∧ x = (y.1, y.2 + 1))))) →
                  e ∉ boxBonds N := by
                intro e he hmem
                rw [mem_boxBonds_iff] at hmem
                rcases hmem with ⟨hd, h1, h2, h3, h4⟩ | ⟨hd, h1, h2, h3, h4⟩
                · rcases he with ⟨_, ⟨hpx, rfl⟩ | ⟨hpy, rfl⟩⟩ | ⟨h, _⟩
                  · rw [hpx] at h1 h2 h3 h4
                    rcases hout with hx | hy
                    · exact hx (mem_boxVerts.mpr (by omega))
                    · exact hy (mem_boxVerts.mpr (by dsimp only; omega))
                  · rw [hpy] at h1 h2 h3 h4
                    rcases hout with hx | hy
                    · exact hx (mem_boxVerts.mpr (by dsimp only; omega))
                    · exact hy (mem_boxVerts.mpr (by omega))
                  · rw [hd] at h; exact Bool.noConfusion h
                · rcases he with ⟨h, _⟩ | ⟨_, ⟨hpx, rfl⟩ | ⟨hpy, rfl⟩⟩
                  · rw [hd] at h; exact Bool.noConfusion h
                  · rw [hpx] at h1 h2 h3 h4
                    rcases hout with hx | hy
                    · exact hx (mem_boxVerts.mpr (by omega))
                    · exact hy (mem_boxVerts.mpr (by dsimp only; omega))
                  · rw [hpy] at h1 h2 h3 h4
                    rcases hout with hx | hy
                    · exact hx (mem_boxVerts.mpr (by dsimp only; omega))
                    · exact hy (mem_boxVerts.mpr (by omega))
              rcases hxy with ⟨rfl, ho⟩ | ⟨rfl, ho⟩ | ⟨rfl, ho⟩ | ⟨rfl, ho⟩
              · exact Or.inl ⟨rfl, hnotB _ (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩), ho⟩
              · exact Or.inr (Or.inl ⟨rfl, hnotB _ (Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩), ho⟩)
              · exact Or.inr (Or.inr (Or.inl ⟨rfl, hnotB _ (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩), ho⟩))
              · exact Or.inr (Or.inr (Or.inr ⟨rfl, hnotB _ (Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩), ho⟩))
            have hq'_ext : (extPrimal N η).Reachable b' c' := by
              have htr : ∀ {x y : Grid} (r : (primalGraph η).Walk x y),
                  (∀ z' ∈ r.support, z' ∉ boxVerts N) → (extPrimal N η).Reachable x y := by
                intro x y r
                induction r with
                | nil => intro _; exact .refl _
                | @cons x y _ hxy r' ihr =>
                  intro hsup
                  exact (hstep_ext hxy (Or.inl (hsup x (by simp)))).reachable.trans
                    (ihr fun z' hz' => hsup z' (by simp [hz']))
              exact htr q' hall
            exact ⟨a, ha_bdy, (hstep_ext hadj (Or.inr hb'_out)).reachable.trans hq'_ext⟩
          · right
            intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
            · exact ha
            · exact hall x hx'
    rcases hex p hzM with ⟨w, hw, hwz⟩ | hall
    · exact ⟨w, hw, z, hzM, hwz⟩
    · exact absurd hu (hall u (by simp))
  by_contra hnone; push Not at hnone
  have hbd : ∀ w ∈ bdyVerts N, ∃ Kw : ℕ, ∀ z, (extPrimal N η).Reachable w z → max |z.1| |z.2| ≤ (Kw : ℤ) := by
    intro w hw
    have hni := hnone w hw
    unfold InInfExtPrimal at hni; push Not at hni
    rcases hni with ⟨Kw, hKw⟩
    exact ⟨Kw, fun z hz => by by_contra hlt; push Not at hlt; exact hKw z hlt hz⟩
  choose Kw hKw using hbd
  let Mmax : ℕ := N + (bdyVerts N).attach.sup fun w => Kw w.1 w.2
  rcases hstep Mmax (by omega) with ⟨w, hw, z, hzM, hwz⟩
  have h1 := hKw w hw z hwz
  have h2 : Kw w hw ≤ (bdyVerts N).attach.sup fun x => Kw x.1 x.2 :=
    Finset.le_sup (f := fun x : {x // x ∈ bdyVerts N} => Kw x.1 x.2) (Finset.mem_attach _ ⟨w, hw⟩)
  omega

/-- Dual rotation symmetry `(a, b) ↦ (-1 - b, a)` preserves `extDualGraph N` and `nu`. -/
def dualRotCfg (ξ : Config) : Config := rotCfg (shiftCfg (-1, 0) ξ)

lemma measurePreserving_dualRotCfg : MeasurePreserving dualRotCfg nu nu :=
  measurePreserving_rotCfg.comp (measurePreserving_shiftCfg (-1, 0))

lemma dualRot_mem_dualInnerBonds (N : ℕ) (e : Bond) :
    shiftBond (-1, 0) (rotBond e) ∈ dualInnerBonds N ↔ e ∈ dualInnerBonds N := by
  rw [mem_dualInnerBonds_coords, mem_dualInnerBonds_coords]
  rcases e with ⟨⟨a, b⟩, d⟩
  cases d <;> simp [rotBond, shiftBond] <;> omega

lemma dualRot_extDual_adj (N : ℕ) (ξ : Config) (u v : Grid) :
    (extDualGraph N (dualRotCfg ξ)).Adj u v ↔
      (extDualGraph N ξ).Adj (-u.2 - 1, u.1) (-v.2 - 1, v.1) := by
  have h1 : ∀ e, e ∉ dualInnerBonds N ↔ shiftBond (-1, 0) (rotBond e) ∉ dualInnerBonds N :=
    fun e => (dualRot_mem_dualInnerBonds N e).not.symm
  change ((v = (u.1 + 1, u.2) ∧ (u, false) ∉ dualInnerBonds N ∧ ξ (shiftBond (-1, 0) (rotBond (u, false))) = true) ∨
      (u = (v.1 + 1, v.2) ∧ (v, false) ∉ dualInnerBonds N ∧ ξ (shiftBond (-1, 0) (rotBond (v, false))) = true) ∨
      (v = (u.1, u.2 + 1) ∧ (u, true) ∉ dualInnerBonds N ∧ ξ (shiftBond (-1, 0) (rotBond (u, true))) = true) ∨
      (u = (v.1, v.2 + 1) ∧ (v, true) ∉ dualInnerBonds N ∧ ξ (shiftBond (-1, 0) (rotBond (v, true))) = true)) ↔
    (((-v.2 - 1, v.1) = (-u.2 - 1 + 1, u.1) ∧ ((-u.2 - 1, u.1), false) ∉ dualInnerBonds N ∧ ξ ((-u.2 - 1, u.1), false) = true) ∨
      ((-u.2 - 1, u.1) = (-v.2 - 1 + 1, v.1) ∧ ((-v.2 - 1, v.1), false) ∉ dualInnerBonds N ∧ ξ ((-v.2 - 1, v.1), false) = true) ∨
      ((-v.2 - 1, v.1) = (-u.2 - 1, u.1 + 1) ∧ ((-u.2 - 1, u.1), true) ∉ dualInnerBonds N ∧ ξ ((-u.2 - 1, u.1), true) = true) ∨
      ((-u.2 - 1, u.1) = (-v.2 - 1, v.1 + 1) ∧ ((-v.2 - 1, v.1), true) ∉ dualInnerBonds N ∧ ξ ((-v.2 - 1, v.1), true) = true))
  constructor
  · rintro (⟨rfl, hni, ho⟩ | ⟨rfl, hni, ho⟩ | ⟨rfl, hni, ho⟩ | ⟨rfl, hni, ho⟩)
    · right; right; left
      have hnb : shiftBond (-1, 0) (rotBond (u, false)) = ((-u.2 - 1, u.1), true) := by
        simp [shiftBond, rotBond]; ring
      exact ⟨rfl, hnb ▸ (h1 _).mp hni, hnb ▸ ho⟩
    · right; right; right
      have hnb : shiftBond (-1, 0) (rotBond (v, false)) = ((-v.2 - 1, v.1), true) := by
        simp [shiftBond, rotBond]; ring
      exact ⟨rfl, hnb ▸ (h1 _).mp hni, hnb ▸ ho⟩
    · right; left
      have hnb : shiftBond (-1, 0) (rotBond (u, true)) = ((-(u.2 + 1) - 1, u.1), false) := by
        simp [shiftBond, rotBond]; ring
      exact ⟨by ext <;> simp; omega, hnb ▸ (h1 _).mp hni, hnb ▸ ho⟩
    · left
      have hnb : shiftBond (-1, 0) (rotBond (v, true)) = ((-(v.2 + 1) - 1, v.1), false) := by
        simp [shiftBond, rotBond]; ring
      exact ⟨by ext <;> simp; omega, hnb ▸ (h1 _).mp hni, hnb ▸ ho⟩
  · rintro (⟨heq, hni, ho⟩ | ⟨heq, hni, ho⟩ | ⟨heq, hni, ho⟩ | ⟨heq, hni, ho⟩)
    · rcases Prod.mk.inj heq with ⟨hx, hy⟩
      have huv : u = (v.1, v.2 + 1) := by ext <;> omega
      right; right; right
      have hnb : shiftBond (-1, 0) (rotBond (v, true)) = ((-u.2 - 1, u.1), false) := by
        simp only [shiftBond, rotBond]; ext <;> simp <;> omega
      exact ⟨huv, (h1 _).mpr (hnb.symm ▸ hni), hnb.symm ▸ ho⟩
    · rcases Prod.mk.inj heq with ⟨hx, hy⟩
      have hvu : v = (u.1, u.2 + 1) := by ext <;> omega
      right; right; left
      have hnb : shiftBond (-1, 0) (rotBond (u, true)) = ((-v.2 - 1, v.1), false) := by
        simp only [shiftBond, rotBond]; ext <;> simp <;> omega
      exact ⟨hvu, (h1 _).mpr (hnb.symm ▸ hni), hnb.symm ▸ ho⟩
    · rcases Prod.mk.inj heq with ⟨hx, hy⟩
      have hvu : v = (u.1 + 1, u.2) := by ext <;> omega
      left
      have hnb : shiftBond (-1, 0) (rotBond (u, false)) = ((-u.2 - 1, u.1), true) := by
        simp only [shiftBond, rotBond]; ext <;> simp; omega
      exact ⟨hvu, (h1 _).mpr (hnb.symm ▸ hni), hnb.symm ▸ ho⟩
    · rcases Prod.mk.inj heq with ⟨hx, hy⟩
      have huv : u = (v.1 + 1, v.2) := by ext <;> omega
      right; left
      have hnb : shiftBond (-1, 0) (rotBond (v, false)) = ((-v.2 - 1, v.1), true) := by
        simp only [shiftBond, rotBond]; ext <;> simp; omega
      exact ⟨huv, (h1 _).mpr (hnb.symm ▸ hni), hnb.symm ▸ ho⟩

lemma dualRot_InInfExtDual (N : ℕ) (ξ : Config) (v : Grid) :
    InInfExtDual N (dualRotCfg ξ) v ↔ InInfExtDual N ξ (-v.2 - 1, v.1) := by
  let φ : extDualGraph N (dualRotCfg ξ) ≃g extDualGraph N ξ :=
    { toFun := fun p => (-p.2 - 1, p.1)
      invFun := fun p => (p.2, -p.1 - 1)
      left_inv := fun ⟨a, b⟩ => by ext <;> simp
      right_inv := fun ⟨a, b⟩ => by ext <;> simp
      map_rel_iff' := fun {a b} => (dualRot_extDual_adj N ξ a b).symm }
  have hreach : ∀ u w, (extDualGraph N (dualRotCfg ξ)).Reachable u w ↔
      (extDualGraph N ξ).Reachable (-u.2 - 1, u.1) (-w.2 - 1, w.1) := fun u w =>
    ⟨fun ⟨p⟩ => ⟨p.map φ.toHom⟩, fun ⟨p⟩ => ⟨(p.map φ.symm.toHom).copy (φ.left_inv u) (φ.left_inv w)⟩⟩
  constructor
  · intro h M; rcases h (M + 1) with ⟨u, hu, hr⟩
    refine ⟨(-u.2 - 1, u.1), ?_, (hreach v u).mp hr⟩
    have h1 : |u.2| ≤ |-u.2 - 1| + 1 := by
      have := abs_add_le (-u.2 - 1) 1
      simpa using this
    have h2 : |u.1| ≤ max |-u.2 - 1| |u.1| := le_max_right _ _
    have h3 : |-u.2 - 1| ≤ max |-u.2 - 1| |u.1| := le_max_left _ _
    have h4 : max |u.1| |u.2| ≤ max |-u.2 - 1| |u.1| + 1 := max_le (by linarith) (by linarith)
    simp only [Nat.cast_add, Nat.cast_one] at hu
    linarith
  · intro h M; rcases h (M + 1) with ⟨u, hu, hr⟩
    refine ⟨(u.2, -u.1 - 1), ?_, (hreach v (u.2, -u.1 - 1)).mpr (by
      have heq : (-(-u.1 - 1) - 1, u.2) = u := by ext <;> simp
      rwa [heq])⟩
    have h1 : |u.1| ≤ |-u.1 - 1| + 1 := by
      have := abs_add_le (-u.1 - 1) 1
      simpa using this
    have h2 : |u.2| ≤ max |u.2| |-u.1 - 1| := le_max_left _ _
    have h3 : |-u.1 - 1| ≤ max |u.2| |-u.1 - 1| := le_max_right _ _
    have h4 : max |u.1| |u.2| ≤ max |u.2| |-u.1 - 1| + 1 := max_le (by linarith) (by linarith)
    simp only [Nat.cast_add, Nat.cast_one] at hu
    linarith

lemma nu_dualArm_sides_eq (N : ℕ) :
    nu (DualArm N (DualSideE N)) = nu (DualArm N (DualSideN N)) ∧
    nu (DualArm N (DualSideN N)) = nu (DualArm N (DualSideW N)) ∧
    nu (DualArm N (DualSideW N)) = nu (DualArm N (DualSideS N)) := by
  have hmeas : ∀ S : Finset Grid, MeasurableSet (DualArm N S) := by
    intro S
    have hEq : DualArm N S = ⋃ g ∈ S, ⋂ M : ℕ, ⋃ u : Grid,
        {ξ | (M : ℤ) < max |u.1| |u.2|} ∩ {ξ | (extDualGraph N ξ).Reachable g u} := by
      ext ξ; simp [DualArm, InInfExtDual]
    rw [hEq]
    have hadj : ∀ u v : Grid, MeasurableSet {ξ : Config | (extDualGraph N ξ).Adj u v} := by
      intro u v
      have hb : ∀ e : Bond, MeasurableSet {ξ : Config | ξ e = true} := fun e =>
        show MeasurableSet ((fun ξ : Config => ξ e) ⁻¹' {true}) from
          measurable_pi_apply e (MeasurableSet.singleton true)
      change MeasurableSet {ξ : Config |
        (v = (u.1 + 1, u.2) ∧ (u, false) ∉ dualInnerBonds N ∧ ξ (u, false) = true) ∨
        (u = (v.1 + 1, v.2) ∧ (v, false) ∉ dualInnerBonds N ∧ ξ (v, false) = true) ∨
        (v = (u.1, u.2 + 1) ∧ (u, true) ∉ dualInnerBonds N ∧ ξ (u, true) = true) ∨
        (u = (v.1, v.2 + 1) ∧ (v, true) ∉ dualInnerBonds N ∧ ξ (v, true) = true)}
      exact ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter (hb _))).union
        (((MeasurableSet.const _).inter ((MeasurableSet.const _).inter (hb _))).union
          (((MeasurableSet.const _).inter ((MeasurableSet.const _).inter (hb _))).union
            ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter (hb _)))))
    exact Finset.measurableSet_biUnion S fun g _ =>
      MeasurableSet.iInter fun M => MeasurableSet.iUnion fun u =>
        (MeasurableSet.const _).inter (measurableSet_reachable_of_adj hadj g u)
  have hrot_pre : ∀ S₁ S₂ : Finset Grid,
      (∀ w, w ∈ S₁ ↔ (-w.2 - 1, w.1) ∈ S₂) →
      dualRotCfg ⁻¹' DualArm N S₁ = DualArm N S₂ := by
    intro S₁ S₂ hbij
    ext ξ
    simp only [Set.mem_preimage, DualArm, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w, hw, hinf⟩
      exact ⟨(-w.2 - 1, w.1), (hbij w).mp hw, (dualRot_InInfExtDual N ξ w).mp hinf⟩
    · rintro ⟨w, hw, hinf⟩
      have heq : (-(-w.1 - 1) - 1, w.2) = w := by ext <;> simp
      exact ⟨(w.2, -w.1 - 1), (hbij _).mpr (by simpa [heq] using hw),
        (dualRot_InInfExtDual N ξ _).mpr (by simpa [heq] using hinf)⟩
  have hstep : ∀ S₁ S₂ : Finset Grid, (∀ w, w ∈ S₁ ↔ (-w.2 - 1, w.1) ∈ S₂) →
      nu (DualArm N S₁) = nu (DualArm N S₂) := fun S₁ S₂ hbij => by
    rw [← hrot_pre S₁ S₂ hbij,
      measurePreserving_dualRotCfg.measure_preimage (hmeas S₁).nullMeasurableSet]
  refine ⟨hstep _ _ ?_, hstep _ _ ?_, hstep _ _ ?_⟩
  · intro ⟨a, b⟩
    simp only [DualSideE, DualSideN, Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq]
    constructor
    · rintro ⟨y, ⟨h1, h2⟩, rfl, rfl⟩; exact ⟨-y - 1, ⟨by omega, by omega⟩, by omega, rfl⟩
    · rintro ⟨x, ⟨h1, h2⟩, hx, ha⟩; exact ⟨b, ⟨by omega, by omega⟩, ha, rfl⟩
  · intro ⟨a, b⟩
    simp only [DualSideN, DualSideW, Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq]
    constructor
    · rintro ⟨x, ⟨h1, h2⟩, rfl, rfl⟩; exact ⟨x, ⟨h1, h2⟩, by omega, rfl⟩
    · rintro ⟨y, ⟨h1, h2⟩, hb, ha⟩; exact ⟨a, ⟨by omega, by omega⟩, rfl, by omega⟩
  · intro ⟨a, b⟩
    simp only [DualSideW, DualSideS, Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq]
    constructor
    · rintro ⟨y, ⟨h1, h2⟩, rfl, rfl⟩; exact ⟨-y - 1, ⟨by omega, by omega⟩, by omega, rfl⟩
    · rintro ⟨x, ⟨h1, h2⟩, hx, ha⟩; exact ⟨b, ⟨by omega, by omega⟩, ha, rfl⟩

lemma dualArm_eq_iInter_cyl (N : ℕ) (S : Finset Grid) (hS : S ⊆ boxVerts (N + 1)) :
    ∃ (T : ∀ M : ℕ, Set (boxBonds (N + 2 + M) → Bool)),
      (∀ M (x y : boxBonds (N + 2 + M) → Bool), (∀ i, x i = true → y i = true) → x ∈ T M → y ∈ T M) ∧
      Antitone (fun M => cyl (boxBonds (N + 2 + M)) (T M)) ∧
      DualArm N S = ⋂ M : ℕ, cyl (boxBonds (N + 2 + M)) (T M) := by
  let extM (M : ℕ) (ξ : Config) : Prop :=
    ∃ g ∈ S, ∃ z ∈ bdyVerts (N + 2 + M), (extDualBox N (N + 2 + M) ξ).Reachable g z
  let T (M : ℕ) : Set (boxBonds (N + 2 + M) → Bool) :=
    {x | extM M (fun e => if h : e ∈ boxBonds (N + 2 + M) then x ⟨e, h⟩ else false)}
  have hcyl_eq : ∀ M ξ, ξ ∈ cyl (boxBonds (N + 2 + M)) (T M) ↔ extM M ξ := by
    intro M ξ
    have hgraph_eq : extDualBox N (N + 2 + M)
        (fun e => if h : e ∈ boxBonds (N + 2 + M) then ξ e else false) = extDualBox N (N + 2 + M) ξ := by
      ext u v
      simp only [extDualBox]
      constructor
      · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
        · exact Or.inl ⟨h1, h2, h3, by simpa [h2] using h4⟩
        · exact Or.inr (Or.inl ⟨h1, h2, h3, by simpa [h2] using h4⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, by simpa [h2] using h4⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, by simpa [h2] using h4⟩))
      · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
        · exact Or.inl ⟨h1, h2, h3, by simpa [h2] using h4⟩
        · exact Or.inr (Or.inl ⟨h1, h2, h3, by simpa [h2] using h4⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, by simpa [h2] using h4⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, by simpa [h2] using h4⟩))
    simp only [mem_cyl, T, Set.mem_ofPred_eq, extM, hgraph_eq]
  have hcut : ∀ {K : ℕ} {ξ : Config} {a b : Grid} (p : (extDualGraph N ξ).Walk a b),
      N + 2 ≤ K → a ∈ boxVerts K → (K : ℤ) ≤ max |b.1| |b.2| →
      ∃ z ∈ bdyVerts K, (extDualBox N K ξ).Reachable a z := by
    intro K ξ a b p hK ha hb
    induction p with
    | nil =>
      rw [mem_boxVerts_iff_max] at ha
      exact ⟨_, Finset.mem_filter.mpr ⟨mem_boxVerts_iff_max.mpr ha, le_antisymm ha hb⟩, .refl _⟩
    | @cons a b' c' hadj p' ih =>
      by_cases hbd : max |a.1| |a.2| = (K : ℤ)
      · exact ⟨a, Finset.mem_filter.mpr ⟨ha, hbd⟩, .refl _⟩
      · rw [mem_boxVerts_iff_max] at ha
        have hlt : max |a.1| |a.2| ≤ (K : ℤ) - 1 := by omega
        rw [max_le_iff, abs_le, abs_le] at hlt
        have hb' : b' ∈ boxVerts K := by
          rw [mem_boxVerts]
          rcases hadj with ⟨rfl, _⟩ | ⟨h, _⟩ | ⟨rfl, _⟩ | ⟨h, _⟩ <;>
            simp only [Prod.ext_iff] at * <;> omega
        have hadjK : (extDualBox N K ξ).Adj a b' := by
          rcases hadj with ⟨rfl, hni, ho⟩ | ⟨rfl, hni, ho⟩ | ⟨rfl, hni, ho⟩ | ⟨rfl, hni, ho⟩
          · exact Or.inl ⟨rfl, (mem_boxBonds_iff K (a, false)).mpr
              (Or.inl ⟨rfl, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩), hni, ho⟩
          · exact Or.inr (Or.inl ⟨rfl, (mem_boxBonds_iff K (b', false)).mpr
              (Or.inl ⟨rfl, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩), hni, ho⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, (mem_boxBonds_iff K (a, true)).mpr
              (Or.inr ⟨rfl, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩), hni, ho⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨rfl, (mem_boxBonds_iff K (b', true)).mpr
              (Or.inr ⟨rfl, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩), hni, ho⟩))
        rcases ih hb' hb with ⟨z, hz, hr⟩
        exact ⟨z, hz, hadjK.reachable.trans hr⟩
  have hbox_le_ext : ∀ M ξ a b, (extDualBox N M ξ).Reachable a b → (extDualGraph N ξ).Reachable a b := by
    intro M ξ a b ⟨w⟩
    exact ⟨w.map ⟨id, fun h => by
      rcases h with ⟨h1, _, h2, h3⟩ | ⟨h1, _, h2, h3⟩ | ⟨h1, _, h2, h3⟩ | ⟨h1, _, h2, h3⟩
      · exact Or.inl ⟨h1, h2, h3⟩
      · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3⟩))⟩⟩
  refine ⟨T, ?_, ?_, ?_⟩
  · intro M x y hxy ⟨g, hg, z, hz, ⟨p⟩⟩
    refine ⟨g, hg, z, hz, ⟨p.map ⟨id, fun h => ?_⟩⟩⟩
    have hmo : ∀ e (he : e ∈ boxBonds (N + 2 + M)),
        (if h : e ∈ boxBonds (N + 2 + M) then x ⟨e, h⟩ else false) = true →
        (if h : e ∈ boxBonds (N + 2 + M) then y ⟨e, h⟩ else false) = true := fun e he hx => by
      simp only [he, ↓reduceDIte] at hx ⊢; exact hxy ⟨e, he⟩ hx
    rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · exact Or.inl ⟨h1, h2, h3, hmo _ h2 h4⟩
    · exact Or.inr (Or.inl ⟨h1, h2, h3, hmo _ h2 h4⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, hmo _ h2 h4⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, hmo _ h2 h4⟩))
  · intro M₁ M₂ hle ξ hξ
    rw [hcyl_eq] at hξ ⊢
    rcases hξ with ⟨g, hg, z, hz, hr⟩
    have hgB : g ∈ boxVerts (N + 2 + M₁) := by
      have := hS hg; rw [mem_boxVerts] at this ⊢; omega
    have hzM : ((N + 2 + M₁ : ℕ) : ℤ) ≤ max |z.1| |z.2| := by
      have := (Finset.mem_filter.mp hz).2; omega
    rcases hbox_le_ext _ _ _ _ hr with ⟨p⟩
    rcases hcut p (by omega) hgB hzM with ⟨z', hz', hr'⟩
    exact ⟨g, hg, z', hz', hr'⟩
  · ext ξ
    simp only [DualArm, Set.mem_ofPred_eq, Set.mem_iInter, hcyl_eq, extM]
    constructor
    · rintro ⟨g, hg, hinf⟩ M
      rcases hinf (N + 2 + M) with ⟨u, hu, ⟨p⟩⟩
      have hgB : g ∈ boxVerts (N + 2 + M) := by
        have := hS hg; rw [mem_boxVerts] at this ⊢; omega
      rcases hcut p (by omega) hgB (by omega) with ⟨z, hz, hr⟩
      exact ⟨g, hg, z, hz, hr⟩
    · intro hall
      by_contra hnone; push Not at hnone
      have hbd : ∀ g ∈ S, ∃ Kg : ℕ, ∀ z, (extDualGraph N ξ).Reachable g z → max |z.1| |z.2| ≤ (Kg : ℤ) := by
        intro g hg
        have hni := hnone g hg
        unfold InInfExtDual at hni; push Not at hni
        rcases hni with ⟨Kg, hKg⟩
        exact ⟨Kg, fun z hz => by by_contra hlt; push Not at hlt; exact hKg z hlt hz⟩
      choose Kg hKg using hbd
      let M : ℕ := S.attach.sup fun g => Kg g.1 g.2
      rcases hall M with ⟨g, hg, z, hz, hr⟩
      have h1 := hKg g hg z (hbox_le_ext _ _ _ _ hr)
      have h2 : Kg g hg ≤ M :=
        Finset.le_sup (f := fun x : {x // x ∈ S} => Kg x.1 x.2) (Finset.mem_attach S ⟨g, hg⟩)
      have hz_eq := (Finset.mem_filter.mp hz).2
      omega

/-- Any `f ∈ dualBox N` with `InInf ξ f` exits `dualBox N` into `DualSideN ∪ DualSideS ∪ DualSideE ∪ DualSideW`. -/
lemma exists_exit_dualSide {N : ℕ} {ξ : Config} {f : Grid}
    (hf : f ∈ dualBox N) (hf_inf : InInf ξ f) :
    ∃ g ∈ (DualSideN N ∪ DualSideS N) ∪ (DualSideE N ∪ DualSideW N), InInfExtDual N ξ g := by
  let S : Finset Grid := (DualSideN N ∪ DualSideS N) ∪ (DualSideE N ∪ DualSideW N)
  have hstep : ∀ M : ℕ, N + 1 ≤ M →
      ∃ g ∈ S, ∃ z : Grid, (M : ℤ) < max |z.1| |z.2| ∧ (extDualGraph N ξ).Reachable g z := by
    intro M hM
    rcases hf_inf M with ⟨z, hzM, ⟨p⟩⟩
    have hex : ∀ {a b : Grid} (q : (primalGraph ξ).Walk a b),
        (M : ℤ) < max |b.1| |b.2| →
        (∃ g ∈ S, (extDualGraph N ξ).Reachable g b) ∨
        (∀ x ∈ q.support, x ∉ dualBox N) := by
      intro a b q hbM
      induction q with
      | nil =>
        right; intro x hx; simp at hx; subst hx
        rw [dualBox, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        intro h
        have hle : max |x.1| |x.2| ≤ (N : ℤ) := by
          rw [max_le_iff, abs_le, abs_le]; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
        omega
      | @cons a b' c' hadj q' ih =>
        rcases ih hbM with ⟨g, hg, hgb⟩ | hall
        · left; exact ⟨g, hg, hgb⟩
        · by_cases ha : a ∈ dualBox N
          · left
            have hb'_out : b' ∉ dualBox N := hall b' (by simp)
            rw [dualBox, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at ha hb'_out
            have hb'_S : b' ∈ S := by
              simp only [S, Finset.mem_union, DualSideN, DualSideS, DualSideE, DualSideW,
                Finset.mem_image, Finset.mem_Icc]
              rcases hadj with ⟨rfl, _⟩ | ⟨h, _⟩ | ⟨rfl, _⟩ | ⟨h, _⟩
              · right; left; exact ⟨a.2, ⟨ha.2.1, ha.2.2⟩, Prod.ext (by omega) rfl⟩
              · right; right; rcases Prod.mk.inj h with ⟨h1, h2⟩
                exact ⟨b'.2, ⟨by omega, by omega⟩, Prod.ext (by omega) rfl⟩
              · left; left; exact ⟨a.1, ⟨ha.1.1, ha.1.2⟩, Prod.ext rfl (by omega)⟩
              · left; right; rcases Prod.mk.inj h with ⟨h1, h2⟩
                exact ⟨b'.1, ⟨by omega, by omega⟩, Prod.ext rfl (by omega)⟩
            have hq'_ext : (extDualGraph N ξ).Reachable b' c' := by
              have htr : ∀ {x y : Grid} (r : (primalGraph ξ).Walk x y),
                  (∀ z' ∈ r.support, z' ∉ dualBox N) → (extDualGraph N ξ).Reachable x y := by
                intro x y r
                induction r with
                | nil => intro _; exact .refl _
                | @cons x y _ hxy r' ihr =>
                  intro hsup
                  have hx_out : x ∉ dualBox N := hsup x (by simp)
                  have hy_out : y ∉ dualBox N := hsup y (by simp)
                  rw [dualBox, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hx_out hy_out
                  have hnotD : ∀ e : Bond,
                      ((e.2 = false ∧ ((e.1 = x ∧ y = (x.1 + 1, x.2)) ∨ (e.1 = y ∧ x = (y.1 + 1, y.2)))) ∨
                       (e.2 = true ∧ ((e.1 = x ∧ y = (x.1, x.2 + 1)) ∨ (e.1 = y ∧ x = (y.1, y.2 + 1))))) →
                      e ∉ dualInnerBonds N := by
                    intro e he hmem
                    rw [mem_dualInnerBonds_coords] at hmem
                    rcases hmem with ⟨hd, h1, h2, h3, h4⟩ | ⟨hd, h1, h2, h3, h4⟩
                    · rcases he with ⟨_, ⟨hpx, rfl⟩ | ⟨hpy, rfl⟩⟩ | ⟨h, _⟩
                      · rw [hpx] at h1 h2 h3 h4
                        by_cases hle : -(N : ℤ) ≤ x.1
                        · exact hx_out ⟨⟨hle, h2⟩, ⟨h3, h4⟩⟩
                        · exact hy_out ⟨⟨by omega, by omega⟩, ⟨h3, h4⟩⟩
                      · rw [hpy] at h1 h2 h3 h4
                        by_cases hle : -(N : ℤ) ≤ y.1
                        · exact hy_out ⟨⟨hle, h2⟩, ⟨h3, h4⟩⟩
                        · exact hx_out ⟨⟨by omega, by omega⟩, ⟨h3, h4⟩⟩
                      · rw [hd] at h; exact Bool.noConfusion h
                    · rcases he with ⟨h, _⟩ | ⟨_, ⟨hpx, rfl⟩ | ⟨hpy, rfl⟩⟩
                      · rw [hd] at h; exact Bool.noConfusion h
                      · rw [hpx] at h1 h2 h3 h4
                        by_cases hle : -(N : ℤ) ≤ x.2
                        · exact hx_out ⟨⟨h1, h2⟩, ⟨hle, h4⟩⟩
                        · exact hy_out ⟨⟨h1, h2⟩, ⟨by omega, by omega⟩⟩
                      · rw [hpy] at h1 h2 h3 h4
                        by_cases hle : -(N : ℤ) ≤ y.2
                        · exact hy_out ⟨⟨h1, h2⟩, ⟨hle, h4⟩⟩
                        · exact hx_out ⟨⟨h1, h2⟩, ⟨by omega, by omega⟩⟩
                  have hxy_d : (extDualGraph N ξ).Adj x y := by
                    rcases hxy with ⟨rfl, ho⟩ | ⟨rfl, ho⟩ | ⟨rfl, ho⟩ | ⟨rfl, ho⟩
                    · exact Or.inl ⟨rfl, hnotD _ (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩), ho⟩
                    · exact Or.inr (Or.inl ⟨rfl, hnotD _ (Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩), ho⟩)
                    · exact Or.inr (Or.inr (Or.inl ⟨rfl, hnotD _ (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩), ho⟩))
                    · exact Or.inr (Or.inr (Or.inr ⟨rfl, hnotD _ (Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩), ho⟩))
                  exact hxy_d.reachable.trans (ihr fun z' hz' => hsup z' (by simp [hz']))
              exact htr q' hall
            exact ⟨b', hb'_S, hq'_ext⟩
          · right
            intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
            · exact ha
            · exact hall x hx'
    rcases hex p hzM with ⟨g, hg, hgz⟩ | hall
    · exact ⟨g, hg, z, hzM, hgz⟩
    · exact absurd hf (hall f (by simp))
  by_contra hnone; push Not at hnone
  have hbd : ∀ g ∈ S, ∃ Kg : ℕ, ∀ z, (extDualGraph N ξ).Reachable g z → max |z.1| |z.2| ≤ (Kg : ℤ) := by
    intro g hg
    have hni := hnone g hg
    unfold InInfExtDual at hni; push Not at hni
    rcases hni with ⟨Kg, hKg⟩
    exact ⟨Kg, fun z hz => by by_contra hlt; push Not at hlt; exact hKg z hlt hz⟩
  choose Kg hKg using hbd
  let Mmax : ℕ := N + 1 + S.attach.sup fun g => Kg g.1 g.2
  rcases hstep Mmax (by omega) with ⟨g, hg, z, hzM, hgz⟩
  have h1 := hKg g hg z hgz
  have h2 : Kg g hg ≤ S.attach.sup fun x => Kg x.1 x.2 :=
    Finset.le_sup (f := fun x : {x // x ∈ S} => Kg x.1 x.2) (Finset.mem_attach S ⟨g, hg⟩)
  omega

/-! #### 4C: Winding-number separation lemma (Zhang's crossing obstruction) -/

/-- Complete unit-step graph on `Grid = ℤ × ℤ`. -/
def gridGraph : SimpleGraph Grid where
  Adj u v :=
    v = (u.1 + 1, u.2) ∨ u = (v.1 + 1, v.2) ∨ v = (u.1, u.2 + 1) ∨ u = (v.1, v.2 + 1)
  symm := ⟨fun _ _ h => by
    rcases h with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))⟩
  loopless := ⟨fun _ h => by
    rcases h with h | h | h | h <;>
      have := congrArg Prod.fst h <;> have := congrArg Prod.snd h <;> omega⟩

/-- Complex coordinates of dual vertex `(a, b)` = center of unit square `[a, a+1] × [b, b+1]`. -/
def dualC (u : Grid) : ℂ :=
  ((u.1 : ℝ) + 1 / 2 : ℝ) + ((u.2 : ℝ) + 1 / 2 : ℝ) * Complex.I

lemma dualC_re (u : Grid) : (dualC u).re = (u.1 : ℝ) + 1 / 2 := by
  simp [dualC]

lemma dualC_im (u : Grid) : (dualC u).im = (u.2 : ℝ) + 1 / 2 := by
  simp [dualC]

lemma toC_re (u : Grid) : (toC u).re = (u.1 : ℝ) := by
  simp [toC]

lemma toC_im (u : Grid) : (toC u).im = (u.2 : ℝ) := by
  simp [toC]

/-- A dual segment `dualC u -- dualC v` and a primal segment `toC a -- toC b` are disjoint
    whenever their underlying bonds `e_d, e_p` satisfy `dualBond e_d ≠ e_p`. -/
lemma dualSeg_disjoint_primalSeg {u v a b : Grid} {e_d e_p : Bond}
    (hd : (e_d = (u, false) ∧ v = (u.1 + 1, u.2)) ∨ (e_d = (v, false) ∧ u = (v.1 + 1, v.2)) ∨
          (e_d = (u, true) ∧ v = (u.1, u.2 + 1)) ∨ (e_d = (v, true) ∧ u = (v.1, v.2 + 1)))
    (hp : (e_p = (a, false) ∧ b = (a.1 + 1, a.2)) ∨ (e_p = (b, false) ∧ a = (b.1 + 1, b.2)) ∨
          (e_p = (a, true) ∧ b = (a.1, a.2 + 1)) ∨ (e_p = (b, true) ∧ a = (b.1, b.2 + 1)))
    (hne : dualBond e_d ≠ e_p) :
    Disjoint (segment ℝ (dualC u) (dualC v)) (segment ℝ (toC a) (toC b)) := by
  rw [Set.disjoint_left]
  intro z hzd hzp
  -- Extract coordinate bounds from `z ∈ segment ℝ p q`
  have hseg_coords : ∀ {p q : ℂ}, z ∈ segment ℝ p q →
      min p.re q.re ≤ z.re ∧ z.re ≤ max p.re q.re ∧
      min p.im q.im ≤ z.im ∧ z.im ≤ max p.im q.im := by
    rintro p q ⟨s, t, hs, ht, hst, rfl⟩
    have hre : (s • p + t • q).re = s * p.re + t * q.re := by simp
    have him : (s • p + t • q).im = s * p.im + t * q.im := by simp
    rw [hre, him]
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc min p.re q.re = (s + t) * min p.re q.re := by rw [hst, one_mul]
        _ = s * min p.re q.re + t * min p.re q.re := add_mul _ _ _
        _ ≤ s * p.re + t * q.re := add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hs)
            (mul_le_mul_of_nonneg_left (min_le_right _ _) ht)
    · calc s * p.re + t * q.re ≤ s * max p.re q.re + t * max p.re q.re :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hs)
              (mul_le_mul_of_nonneg_left (le_max_right _ _) ht)
        _ = (s + t) * max p.re q.re := (add_mul _ _ _).symm
        _ = max p.re q.re := by rw [hst, one_mul]
    · calc min p.im q.im = (s + t) * min p.im q.im := by rw [hst, one_mul]
        _ = s * min p.im q.im + t * min p.im q.im := add_mul _ _ _
        _ ≤ s * p.im + t * q.im := add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hs)
            (mul_le_mul_of_nonneg_left (min_le_right _ _) ht)
    · calc s * p.im + t * q.im ≤ s * max p.im q.im + t * max p.im q.im :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hs)
              (mul_le_mul_of_nonneg_left (le_max_right _ _) ht)
        _ = (s + t) * max p.im q.im := (add_mul _ _ _).symm
        _ = max p.im q.im := by rw [hst, one_mul]
  have hno_half : ∀ m n : ℤ, (m : ℝ) ≠ (n : ℝ) + 1 / 2 := by
    intro m n h
    have h2 : (2 * m : ℝ) = (2 * n + 1 : ℝ) := by linarith
    have h2i : (2 * m : ℤ) = 2 * n + 1 := by exact_mod_cast h2
    omega
  have hbetween : ∀ m n : ℤ, (n : ℝ) + 1 / 2 ≤ (m : ℝ) → (m : ℝ) ≤ (n : ℝ) + 3 / 2 → m = n + 1 := by
    intro m n h1 h2
    have h1i : 2 * n + 1 ≤ 2 * m := by
      have : ((2 * n + 1 : ℤ) : ℝ) ≤ ((2 * m : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have h2i : 2 * m ≤ 2 * n + 3 := by
      have : ((2 * m : ℤ) : ℝ) ≤ ((2 * n + 3 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  have hbetween2 : ∀ m n : ℤ, (m : ℝ) ≤ (n : ℝ) + 1 / 2 → (n : ℝ) + 1 / 2 ≤ (m : ℝ) + 1 → m = n := by
    intro m n h1 h2
    have h1i : 2 * m ≤ 2 * n + 1 := by
      have : ((2 * m : ℤ) : ℝ) ≤ ((2 * n + 1 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have h2i : 2 * n + 1 ≤ 2 * m + 2 := by
      have : ((2 * n + 1 : ℤ) : ℝ) ≤ ((2 * m + 2 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  have hd_bounds : ∀ p : Grid,
      (e_d = (p, false) ∧ (p.1 : ℝ) + 1 / 2 ≤ z.re ∧ z.re ≤ (p.1 : ℝ) + 3 / 2 ∧ z.im = (p.2 : ℝ) + 1 / 2) ∨
      (e_d = (p, true) ∧ z.re = (p.1 : ℝ) + 1 / 2 ∧ (p.2 : ℝ) + 1 / 2 ≤ z.im ∧ z.im ≤ (p.2 : ℝ) + 3 / 2) →
      ∀ q : Grid,
      (e_p = (q, false) ∧ (q.1 : ℝ) ≤ z.re ∧ z.re ≤ (q.1 : ℝ) + 1 ∧ z.im = (q.2 : ℝ)) ∨
      (e_p = (q, true) ∧ z.re = (q.1 : ℝ) ∧ (q.2 : ℝ) ≤ z.im ∧ z.im ≤ (q.2 : ℝ) + 1) →
      False := by
    intro p hdp q hpq
    rcases hdp with ⟨rfl, hx1, hx2, hy⟩ | ⟨rfl, hx, hy1, hy2⟩
    · rcases hpq with ⟨rfl, _, _, hy'⟩ | ⟨rfl, hx', hy1', hy2'⟩
      · exact hno_half q.2 p.2 (hy'.symm.trans hy)
      · have hq1 : q.1 = p.1 + 1 := hbetween q.1 p.1 (hx' ▸ hx1) (hx' ▸ hx2)
        have hq2 : q.2 = p.2 := hbetween2 q.2 p.2 (hy ▸ hy1') (hy ▸ hy2')
        apply hne; simp [dualBond, Prod.ext_iff, hq1, hq2]
    · rcases hpq with ⟨rfl, hx1', hx2', hy'⟩ | ⟨rfl, hx', _, _⟩
      · have hq1 : q.1 = p.1 := hbetween2 q.1 p.1 (hx ▸ hx1') (hx ▸ hx2')
        have hq2 : q.2 = p.2 + 1 := hbetween q.2 p.2 (hy' ▸ hy1) (hy' ▸ hy2)
        apply hne; simp [dualBond, Prod.ext_iff, hq1, hq2]
      · exact hno_half q.1 p.1 (hx'.symm.trans hx)
  have h1 := hseg_coords hzd
  have h2 := hseg_coords hzp
  have hdp_ex : ∃ p : Grid,
      (e_d = (p, false) ∧ (p.1 : ℝ) + 1 / 2 ≤ z.re ∧ z.re ≤ (p.1 : ℝ) + 3 / 2 ∧ z.im = (p.2 : ℝ) + 1 / 2) ∨
      (e_d = (p, true) ∧ z.re = (p.1 : ℝ) + 1 / 2 ∧ (p.2 : ℝ) + 1 / 2 ≤ z.im ∧ z.im ≤ (p.2 : ℝ) + 3 / 2) := by
    rcases hd with ⟨he, rfl⟩ | ⟨he, rfl⟩ | ⟨he, rfl⟩ | ⟨he, rfl⟩
    · refine ⟨u, Or.inl ⟨he, ?_, ?_, ?_⟩⟩ <;>
        simp only [dualC_re, dualC_im, Int.cast_add, Int.cast_one] at h1
      · linarith [min_eq_left (show (u.1 : ℝ) + 1 / 2 ≤ (u.1 : ℝ) + 1 + 1 / 2 by linarith)]
      · linarith [max_eq_right (show (u.1 : ℝ) + 1 / 2 ≤ (u.1 : ℝ) + 1 + 1 / 2 by linarith)]
      · simp at h1; linarith
    · refine ⟨v, Or.inl ⟨he, ?_, ?_, ?_⟩⟩ <;>
        simp only [dualC_re, dualC_im, Int.cast_add, Int.cast_one] at h1
      · linarith [min_eq_right (show (v.1 : ℝ) + 1 / 2 ≤ (v.1 : ℝ) + 1 + 1 / 2 by linarith)]
      · linarith [max_eq_left (show (v.1 : ℝ) + 1 / 2 ≤ (v.1 : ℝ) + 1 + 1 / 2 by linarith)]
      · simp at h1; linarith
    · refine ⟨u, Or.inr ⟨he, ?_, ?_, ?_⟩⟩ <;>
        simp only [dualC_re, dualC_im, Int.cast_add, Int.cast_one] at h1
      · simp at h1; linarith
      · linarith [min_eq_left (show (u.2 : ℝ) + 1 / 2 ≤ (u.2 : ℝ) + 1 + 1 / 2 by linarith)]
      · linarith [max_eq_right (show (u.2 : ℝ) + 1 / 2 ≤ (u.2 : ℝ) + 1 + 1 / 2 by linarith)]
    · refine ⟨v, Or.inr ⟨he, ?_, ?_, ?_⟩⟩ <;>
        simp only [dualC_re, dualC_im, Int.cast_add, Int.cast_one] at h1
      · simp at h1; linarith
      · linarith [min_eq_right (show (v.2 : ℝ) + 1 / 2 ≤ (v.2 : ℝ) + 1 + 1 / 2 by linarith)]
      · linarith [max_eq_left (show (v.2 : ℝ) + 1 / 2 ≤ (v.2 : ℝ) + 1 + 1 / 2 by linarith)]
  have hpq_ex : ∃ q : Grid,
      (e_p = (q, false) ∧ (q.1 : ℝ) ≤ z.re ∧ z.re ≤ (q.1 : ℝ) + 1 ∧ z.im = (q.2 : ℝ)) ∨
      (e_p = (q, true) ∧ z.re = (q.1 : ℝ) ∧ (q.2 : ℝ) ≤ z.im ∧ z.im ≤ (q.2 : ℝ) + 1) := by
    rcases hp with ⟨he, rfl⟩ | ⟨he, rfl⟩ | ⟨he, rfl⟩ | ⟨he, rfl⟩
    · refine ⟨a, Or.inl ⟨he, ?_, ?_, ?_⟩⟩ <;>
        simp only [toC_re, toC_im, Int.cast_add, Int.cast_one] at h2
      · linarith [min_eq_left (show (a.1 : ℝ) ≤ (a.1 : ℝ) + 1 by linarith)]
      · linarith [max_eq_right (show (a.1 : ℝ) ≤ (a.1 : ℝ) + 1 by linarith)]
      · simp at h2; linarith
    · refine ⟨b, Or.inl ⟨he, ?_, ?_, ?_⟩⟩ <;>
        simp only [toC_re, toC_im, Int.cast_add, Int.cast_one] at h2
      · linarith [min_eq_right (show (b.1 : ℝ) ≤ (b.1 : ℝ) + 1 by linarith)]
      · linarith [max_eq_left (show (b.1 : ℝ) ≤ (b.1 : ℝ) + 1 by linarith)]
      · simp at h2; linarith
    · refine ⟨a, Or.inr ⟨he, ?_, ?_, ?_⟩⟩ <;>
        simp only [toC_re, toC_im, Int.cast_add, Int.cast_one] at h2
      · simp at h2; linarith
      · linarith [min_eq_left (show (a.2 : ℝ) ≤ (a.2 : ℝ) + 1 by linarith)]
      · linarith [max_eq_right (show (a.2 : ℝ) ≤ (a.2 : ℝ) + 1 by linarith)]
    · refine ⟨b, Or.inr ⟨he, ?_, ?_, ?_⟩⟩ <;>
        simp only [toC_re, toC_im, Int.cast_add, Int.cast_one] at h2
      · simp at h2; linarith
      · linarith [min_eq_right (show (b.2 : ℝ) ≤ (b.2 : ℝ) + 1 by linarith)]
      · linarith [max_eq_left (show (b.2 : ℝ) ≤ (b.2 : ℝ) + 1 by linarith)]
  rcases hdp_ex with ⟨p, hdp⟩
  rcases hpq_ex with ⟨q, hpq⟩
  exact hd_bounds p hdp q hpq

/-- Walk along column `x` from `(x, y₁)` to `(x, y₂)` in `gridGraph`. -/
def vertWalkUp (x y : ℤ) : ∀ k : ℕ, gridGraph.Walk (x, y) (x, y + k)
  | 0 => .copy .nil rfl (by simp)
  | k + 1 =>
    .cons (show gridGraph.Adj (x, y) (x, y + 1) from Or.inr (Or.inr (Or.inl rfl)))
      ((vertWalkUp x (y + 1) k).copy rfl (by ext <;> simp; omega))

def vertWalkDown (x y : ℤ) : ∀ k : ℕ, gridGraph.Walk (x, y + k) (x, y)
  | 0 => .copy .nil (by simp) rfl
  | k + 1 =>
    .cons (show gridGraph.Adj (x, y + (k + 1 : ℕ)) (x, y + k) from
        Or.inr (Or.inr (Or.inr (by ext <;> simp; omega))))
      (vertWalkDown x y k)

def horizWalkLeft (y a : ℤ) : ∀ k : ℕ, gridGraph.Walk (a + k, y) (a, y)
  | 0 => .copy .nil (by simp) rfl
  | k + 1 =>
    .cons (show gridGraph.Adj (a + (k + 1 : ℕ), y) (a + k, y) from
        Or.inr (Or.inl (by ext <;> simp; omega)))
      (horizWalkLeft y a k)

lemma vertWalkUp_darts (x y : ℤ) : ∀ (k : ℕ) (d : gridGraph.Dart),
    d ∈ (vertWalkUp x y k).darts →
    d.fst.1 = x ∧ d.snd.1 = x ∧ d.snd.2 = d.fst.2 + 1 ∧ y ≤ d.fst.2 ∧ d.fst.2 + 1 ≤ y + k := by
  intro k
  induction k generalizing y with
  | zero => intro d hd; simp [vertWalkUp] at hd
  | succ k ih =>
    intro d hd
    dsimp only [vertWalkUp] at hd
    rw [SimpleGraph.Walk.darts_cons, List.mem_cons] at hd
    rcases hd with rfl | hd'
    · dsimp only; exact ⟨rfl, rfl, rfl, le_rfl, by omega⟩
    · rw [SimpleGraph.Walk.darts_copy] at hd'
      rcases ih (y + 1) d hd' with ⟨h1, h2, h3, h4, h5⟩
      exact ⟨h1, h2, h3, by omega, by omega⟩

lemma vertWalkDown_darts (x y : ℤ) : ∀ (k : ℕ) (d : gridGraph.Dart),
    d ∈ (vertWalkDown x y k).darts →
    d.fst.1 = x ∧ d.snd.1 = x ∧ d.fst.2 = d.snd.2 + 1 ∧ y ≤ d.snd.2 ∧ d.snd.2 + 1 ≤ y + k := by
  intro k
  induction k with
  | zero => intro d hd; simp [vertWalkDown] at hd
  | succ k ih =>
    intro d hd
    dsimp only [vertWalkDown] at hd
    rw [SimpleGraph.Walk.darts_cons, List.mem_cons] at hd
    rcases hd with rfl | hd'
    · dsimp only; exact ⟨rfl, rfl, by omega, by omega, by omega⟩
    · rcases ih d hd' with ⟨h1, h2, h3, h4, h5⟩
      exact ⟨h1, h2, h3, h4, by omega⟩

lemma horizWalkLeft_darts (y a : ℤ) : ∀ (k : ℕ) (d : gridGraph.Dart),
    d ∈ (horizWalkLeft y a k).darts →
    d.fst.2 = y ∧ d.snd.2 = y ∧ d.fst.1 = d.snd.1 + 1 ∧ a ≤ d.snd.1 ∧ d.snd.1 + 1 ≤ a + k := by
  intro k
  induction k with
  | zero => intro d hd; simp [horizWalkLeft] at hd
  | succ k ih =>
    intro d hd
    dsimp only [horizWalkLeft] at hd
    rw [SimpleGraph.Walk.darts_cons, List.mem_cons] at hd
    rcases hd with rfl | hd'
    · dsimp only; exact ⟨rfl, rfl, by omega, by omega, by omega⟩
    · rcases ih d hd' with ⟨h1, h2, h3, h4, h5⟩
      exact ⟨h1, h2, h3, h4, by omega⟩

/-- Closing walk along `x = N` from `wE ∈ SideE N` to `(N, 0)` in `gridGraph`. -/
def zhangQR (N : ℕ) (wE : Grid) (hwE : wE.1 = (N : ℤ) ∧ -(N : ℤ) ≤ wE.2 ∧ wE.2 ≤ (N : ℤ)) :
    gridGraph.Walk wE ((N : ℤ), 0) :=
  if h : 0 ≤ wE.2 then
    (vertWalkDown (N : ℤ) 0 wE.2.toNat).copy (Prod.ext hwE.1.symm (by omega)) rfl
  else
    (vertWalkUp (N : ℤ) wE.2 (-wE.2).toNat).copy (Prod.ext hwE.1.symm rfl) (Prod.ext rfl (by omega))

/-- Closing walk along `x = -N` from `(-N, 0)` to `wW ∈ SideW N` in `gridGraph`. -/
def zhangQL (N : ℕ) (wW : Grid) (hwW : wW.1 = -(N : ℤ) ∧ -(N : ℤ) ≤ wW.2 ∧ wW.2 ≤ (N : ℤ)) :
    gridGraph.Walk (-(N : ℤ), 0) wW :=
  if h : 0 ≤ wW.2 then
    (vertWalkUp (-(N : ℤ)) 0 wW.2.toNat).copy rfl (Prod.ext hwW.1.symm (by omega))
  else
    (vertWalkDown (-(N : ℤ)) wW.2 (-wW.2).toNat).copy (Prod.ext rfl (by omega)) (Prod.ext hwW.1.symm rfl)

def zhangH1 (N : ℕ) (hN : 2 ≤ N) : gridGraph.Walk ((N : ℤ), 0) (1, 0) :=
  (horizWalkLeft 0 1 (N - 1)).copy (Prod.ext (by omega) rfl) rfl

def zhangMid : gridGraph.Walk (1, 0) (0, 0) :=
  .cons (show gridGraph.Adj (1, 0) (0, 0) from Or.inr (Or.inl (by simp))) .nil

def zhangDetour : gridGraph.Walk (1, 0) (0, 0) :=
  .cons (show gridGraph.Adj (1, 0) (1, 1) from Or.inr (Or.inr (Or.inl rfl)))
    (.cons (show gridGraph.Adj (1, 1) (0, 1) from Or.inr (Or.inl (by simp)))
      (.cons (show gridGraph.Adj (0, 1) (0, 0) from Or.inr (Or.inr (Or.inr (by simp)))) .nil))

def zhangH2 (N : ℕ) : gridGraph.Walk (0, 0) (-(N : ℤ), 0) :=
  (horizWalkLeft 0 (-(N : ℤ)) N).copy (Prod.ext (by omega) rfl) rfl

def zhangPg {η' : Config} {wW wE : Grid} (P : (primalGraph η').Walk wW wE) :
    gridGraph.Walk wW wE :=
  P.map ⟨id, fun {u v} h => by
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h1))
    · exact Or.inr (Or.inr (Or.inr h1))⟩

def zhangLoop (N : ℕ) (hN : 2 ≤ N) {η' : Config} {wW wE : Grid}
    (hwW : wW.1 = -(N : ℤ) ∧ -(N : ℤ) ≤ wW.2 ∧ wW.2 ≤ (N : ℤ))
    (hwE : wE.1 = (N : ℤ) ∧ -(N : ℤ) ≤ wE.2 ∧ wE.2 ≤ (N : ℤ))
    (P : (primalGraph η').Walk wW wE) : gridGraph.Walk wW wW :=
  (zhangPg P).append ((zhangQR N wE hwE).append
    ((zhangH1 N hN).append (zhangMid.append ((zhangH2 N).append (zhangQL N wW hwW)))))

def zhangLoopDetour (N : ℕ) (hN : 2 ≤ N) {η' : Config} {wW wE : Grid}
    (hwW : wW.1 = -(N : ℤ) ∧ -(N : ℤ) ≤ wW.2 ∧ wW.2 ≤ (N : ℤ))
    (hwE : wE.1 = (N : ℤ) ∧ -(N : ℤ) ≤ wE.2 ∧ wE.2 ≤ (N : ℤ))
    (P : (primalGraph η').Walk wW wE) : gridGraph.Walk wW wW :=
  (zhangPg P).append ((zhangQR N wE hwE).append
    ((zhangH1 N hN).append (zhangDetour.append ((zhangH2 N).append (zhangQL N wW hwW)))))

lemma zhangQR_darts (N : ℕ) (wE : Grid) (hwE : wE.1 = (N : ℤ) ∧ -(N : ℤ) ≤ wE.2 ∧ wE.2 ≤ (N : ℤ))
    (d : gridGraph.Dart) (hd : d ∈ (zhangQR N wE hwE).darts) :
    d.fst.1 = (N : ℤ) ∧ d.snd.1 = (N : ℤ) ∧
      ((d.snd.2 = d.fst.2 + 1 ∧ -(N : ℤ) ≤ d.fst.2 ∧ d.fst.2 ≤ (N : ℤ) - 1) ∨
       (d.fst.2 = d.snd.2 + 1 ∧ -(N : ℤ) ≤ d.snd.2 ∧ d.snd.2 ≤ (N : ℤ) - 1)) := by
  dsimp only [zhangQR] at hd
  split_ifs at hd with h
  · rw [SimpleGraph.Walk.darts_copy] at hd
    rcases vertWalkDown_darts (N : ℤ) 0 wE.2.toNat d hd with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, Or.inr ⟨h3, by omega, by omega⟩⟩
  · rw [SimpleGraph.Walk.darts_copy] at hd
    rcases vertWalkUp_darts (N : ℤ) wE.2 (-wE.2).toNat d hd with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, Or.inl ⟨h3, by omega, by omega⟩⟩

lemma zhangQL_darts (N : ℕ) (wW : Grid) (hwW : wW.1 = -(N : ℤ) ∧ -(N : ℤ) ≤ wW.2 ∧ wW.2 ≤ (N : ℤ))
    (d : gridGraph.Dart) (hd : d ∈ (zhangQL N wW hwW).darts) :
    d.fst.1 = -(N : ℤ) ∧ d.snd.1 = -(N : ℤ) ∧
      ((d.snd.2 = d.fst.2 + 1 ∧ -(N : ℤ) ≤ d.fst.2 ∧ d.fst.2 ≤ (N : ℤ) - 1) ∨
       (d.fst.2 = d.snd.2 + 1 ∧ -(N : ℤ) ≤ d.snd.2 ∧ d.snd.2 ≤ (N : ℤ) - 1)) := by
  dsimp only [zhangQL] at hd
  split_ifs at hd with h
  · rw [SimpleGraph.Walk.darts_copy] at hd
    rcases vertWalkUp_darts (-(N : ℤ)) 0 wW.2.toNat d hd with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, Or.inl ⟨h3, by omega, by omega⟩⟩
  · rw [SimpleGraph.Walk.darts_copy] at hd
    rcases vertWalkDown_darts (-(N : ℤ)) wW.2 (-wW.2).toNat d hd with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, Or.inr ⟨h3, by omega, by omega⟩⟩

lemma zhangLoop_dart_bond {N : ℕ} (hN : 2 ≤ N) {η' : Config} {wW wE : Grid}
    (hwW : wW.1 = -(N : ℤ) ∧ -(N : ℤ) ≤ wW.2 ∧ wW.2 ≤ (N : ℤ))
    (hwE : wE.1 = (N : ℤ) ∧ -(N : ℤ) ≤ wE.2 ∧ wE.2 ≤ (N : ℤ))
    (P : (primalGraph η').Walk wW wE) (d : gridGraph.Dart)
    (hd : d ∈ (zhangLoop N hN hwW hwE P).darts) :
    ∃ e_p : Bond,
      ((e_p = (d.fst, false) ∧ d.snd = (d.fst.1 + 1, d.fst.2)) ∨
       (e_p = (d.snd, false) ∧ d.fst = (d.snd.1 + 1, d.snd.2)) ∨
       (e_p = (d.fst, true) ∧ d.snd = (d.fst.1, d.fst.2 + 1)) ∨
       (e_p = (d.snd, true) ∧ d.fst = (d.snd.1, d.snd.2 + 1))) ∧
      (η' e_p = true ∨ (e_p ∈ boxBonds N ∧ (e_p.2 = true ∨ e_p.1.2 = 0))) := by
  simp only [zhangLoop, SimpleGraph.Walk.darts_append, List.mem_append] at hd
  rcases hd with hP | hQR | hH1 | hM | hH2 | hQL
  · dsimp only [zhangPg] at hP
    rw [SimpleGraph.Walk.darts_map] at hP
    rcases List.mem_map.mp hP with ⟨d', _, rfl⟩
    have hadj : (primalGraph η').Adj d'.fst d'.snd := d'.adj
    rcases hadj with ⟨h1, ho⟩ | ⟨h1, ho⟩ | ⟨h1, ho⟩ | ⟨h1, ho⟩
    · exact ⟨(d'.fst, false), Or.inl ⟨rfl, h1⟩, Or.inl ho⟩
    · exact ⟨(d'.snd, false), Or.inr (Or.inl ⟨rfl, h1⟩), Or.inl ho⟩
    · exact ⟨(d'.fst, true), Or.inr (Or.inr (Or.inl ⟨rfl, h1⟩)), Or.inl ho⟩
    · exact ⟨(d'.snd, true), Or.inr (Or.inr (Or.inr ⟨rfl, h1⟩)), Or.inl ho⟩
  · rcases zhangQR_darts N wE hwE d hQR with ⟨h1, h2, ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩⟩
    · refine ⟨(d.fst, true), Or.inr (Or.inr (Or.inl ⟨rfl, Prod.ext (by omega) h3⟩)),
        Or.inr ⟨(mem_boxBonds_iff N _).mpr (Or.inr ⟨rfl, by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩), Or.inl rfl⟩⟩
    · refine ⟨(d.snd, true), Or.inr (Or.inr (Or.inr ⟨rfl, Prod.ext (by omega) h3⟩)),
        Or.inr ⟨(mem_boxBonds_iff N _).mpr (Or.inr ⟨rfl, by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩), Or.inl rfl⟩⟩
  · dsimp only [zhangH1] at hH1; rw [SimpleGraph.Walk.darts_copy] at hH1
    rcases horizWalkLeft_darts 0 1 (N - 1) d hH1 with ⟨h1, h2, h3, h4, h5⟩
    refine ⟨(d.snd, false), Or.inr (Or.inl ⟨rfl, Prod.ext h3 (by omega)⟩),
      Or.inr ⟨(mem_boxBonds_iff N _).mpr (Or.inl ⟨rfl, by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩), Or.inr h2⟩⟩
  · simp only [zhangMid, SimpleGraph.Walk.darts_cons, SimpleGraph.Walk.darts_nil, List.mem_singleton] at hM
    subst hM
    refine ⟨((0, 0), false), Or.inr (Or.inl ⟨rfl, by simp⟩),
      Or.inr ⟨(mem_boxBonds_iff N _).mpr (Or.inl ⟨rfl, by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩), Or.inr rfl⟩⟩
  · dsimp only [zhangH2] at hH2; rw [SimpleGraph.Walk.darts_copy] at hH2
    rcases horizWalkLeft_darts 0 (-(N : ℤ)) N d hH2 with ⟨h1, h2, h3, h4, h5⟩
    refine ⟨(d.snd, false), Or.inr (Or.inl ⟨rfl, Prod.ext h3 (by omega)⟩),
      Or.inr ⟨(mem_boxBonds_iff N _).mpr (Or.inl ⟨rfl, by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩), Or.inr h2⟩⟩
  · rcases zhangQL_darts N wW hwW d hQL with ⟨h1, h2, ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩⟩
    · refine ⟨(d.fst, true), Or.inr (Or.inr (Or.inl ⟨rfl, Prod.ext (by omega) h3⟩)),
        Or.inr ⟨(mem_boxBonds_iff N _).mpr (Or.inr ⟨rfl, by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩), Or.inl rfl⟩⟩
    · refine ⟨(d.snd, true), Or.inr (Or.inr (Or.inr ⟨rfl, Prod.ext (by omega) h3⟩)),
        Or.inr ⟨(mem_boxBonds_iff N _).mpr (Or.inr ⟨rfl, by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩), Or.inl rfl⟩⟩

lemma zhangLoop_rect_disj {N : ℕ} (hN : 2 ≤ N) {η' : Config}
    (hclosed : ∀ e ∈ boxBonds N, η' e = false) {wW wE : Grid}
    (hwW : wW.1 = -(N : ℤ) ∧ -(N : ℤ) ≤ wW.2 ∧ wW.2 ≤ (N : ℤ))
    (hwE : wE.1 = (N : ℤ) ∧ -(N : ℤ) ≤ wE.2 ∧ wE.2 ≤ (N : ℤ))
    (P : (primalGraph η').Walk wW wE)
    (z : ℂ) (hx1 : -(N : ℝ) < z.re) (hx2 : z.re < (N : ℝ))
    (hy1 : -(N : ℝ) < z.im) (hy2 : z.im < (N : ℝ)) (hy0 : z.im ≠ 0) :
    z ∉ walkDrawingC (zhangLoop N hN hwW hwE P) := by
  intro hmem
  rw [walkDrawingC, Set.mem_iUnion₂] at hmem
  rcases hmem with ⟨d, hd, ⟨s, t, hs, ht, hst, hzeq⟩⟩
  have hzre : z.re = s * (d.fst.1 : ℝ) + t * (d.snd.1 : ℝ) := by
    have := congrArg Complex.re hzeq; simp [toC] at this; linarith
  have hzim : z.im = s * (d.fst.2 : ℝ) + t * (d.snd.2 : ℝ) := by
    have := congrArg Complex.im hzeq; simp [toC] at this; linarith
  simp only [zhangLoop, SimpleGraph.Walk.darts_append, List.mem_append] at hd
  rcases hd with hP | hQR | hH1 | hM | hH2 | hQL
  · dsimp only [zhangPg] at hP
    rw [SimpleGraph.Walk.darts_map] at hP
    rcases List.mem_map.mp hP with ⟨d', _, rfl⟩
    dsimp [SimpleGraph.Hom.mapDart] at hzre hzim
    have hadj : (primalGraph η').Adj d'.fst d'.snd := d'.adj
    have hnotB : ∀ e, η' e = true → e ∉ boxBonds N := fun e ho hin => by
      rw [hclosed _ hin] at ho; exact Bool.noConfusion ho
    rcases hadj with ⟨hdb, ho⟩ | ⟨hdb, ho⟩ | ⟨hdb, ho⟩ | ⟨hdb, ho⟩
    · apply hnotB _ ho; rw [mem_boxBonds_iff]; left
      refine ⟨rfl, ?_, ?_, ?_, ?_⟩
      · have : z.re ≤ (d'.fst.1 : ℝ) + 1 := by rw [hdb] at hzre; push_cast at hzre; nlinarith
        have hi : -(N : ℤ) < d'.fst.1 + 1 := by exact_mod_cast (show -(N : ℝ) < (d'.fst.1 : ℝ) + 1 by linarith)
        dsimp; omega
      · have : (d'.fst.1 : ℝ) ≤ z.re := by rw [hdb] at hzre; push_cast at hzre; nlinarith
        have hi : d'.fst.1 < (N : ℤ) := by exact_mod_cast (show (d'.fst.1 : ℝ) < (N : ℝ) by linarith)
        dsimp; omega
      · have : z.im = (d'.fst.2 : ℝ) := by rw [hdb] at hzim; nlinarith
        have hi : -(N : ℤ) < d'.fst.2 := by exact_mod_cast (show -(N : ℝ) < (d'.fst.2 : ℝ) by linarith)
        dsimp; omega
      · have : z.im = (d'.fst.2 : ℝ) := by rw [hdb] at hzim; nlinarith
        have hi : d'.fst.2 < (N : ℤ) := by exact_mod_cast (show (d'.fst.2 : ℝ) < (N : ℝ) by linarith)
        dsimp; omega
    · apply hnotB _ ho; rw [mem_boxBonds_iff]; left
      refine ⟨rfl, ?_, ?_, ?_, ?_⟩
      · have : z.re ≤ (d'.snd.1 : ℝ) + 1 := by rw [hdb] at hzre; push_cast at hzre; nlinarith
        have hi : -(N : ℤ) < d'.snd.1 + 1 := by exact_mod_cast (show -(N : ℝ) < (d'.snd.1 : ℝ) + 1 by linarith)
        dsimp; omega
      · have : (d'.snd.1 : ℝ) ≤ z.re := by rw [hdb] at hzre; push_cast at hzre; nlinarith
        have hi : d'.snd.1 < (N : ℤ) := by exact_mod_cast (show (d'.snd.1 : ℝ) < (N : ℝ) by linarith)
        dsimp; omega
      · have : z.im = (d'.snd.2 : ℝ) := by rw [hdb] at hzim; nlinarith
        have hi : -(N : ℤ) < d'.snd.2 := by exact_mod_cast (show -(N : ℝ) < (d'.snd.2 : ℝ) by linarith)
        dsimp; omega
      · have : z.im = (d'.snd.2 : ℝ) := by rw [hdb] at hzim; nlinarith
        have hi : d'.snd.2 < (N : ℤ) := by exact_mod_cast (show (d'.snd.2 : ℝ) < (N : ℝ) by linarith)
        dsimp; omega
    · apply hnotB _ ho; rw [mem_boxBonds_iff]; right
      refine ⟨rfl, ?_, ?_, ?_, ?_⟩
      · have : z.re = (d'.fst.1 : ℝ) := by rw [hdb] at hzre; nlinarith
        have hi : -(N : ℤ) < d'.fst.1 := by exact_mod_cast (show -(N : ℝ) < (d'.fst.1 : ℝ) by linarith)
        dsimp; omega
      · have : z.re = (d'.fst.1 : ℝ) := by rw [hdb] at hzre; nlinarith
        have hi : d'.fst.1 < (N : ℤ) := by exact_mod_cast (show (d'.fst.1 : ℝ) < (N : ℝ) by linarith)
        dsimp; omega
      · have : z.im ≤ (d'.fst.2 : ℝ) + 1 := by rw [hdb] at hzim; push_cast at hzim; nlinarith
        have hi : -(N : ℤ) < d'.fst.2 + 1 := by exact_mod_cast (show -(N : ℝ) < (d'.fst.2 : ℝ) + 1 by linarith)
        dsimp; omega
      · have : (d'.fst.2 : ℝ) ≤ z.im := by rw [hdb] at hzim; push_cast at hzim; nlinarith
        have hi : d'.fst.2 < (N : ℤ) := by exact_mod_cast (show (d'.fst.2 : ℝ) < (N : ℝ) by linarith)
        dsimp; omega
    · apply hnotB _ ho; rw [mem_boxBonds_iff]; right
      refine ⟨rfl, ?_, ?_, ?_, ?_⟩
      · have : z.re = (d'.snd.1 : ℝ) := by rw [hdb] at hzre; nlinarith
        have hi : -(N : ℤ) < d'.snd.1 := by exact_mod_cast (show -(N : ℝ) < (d'.snd.1 : ℝ) by linarith)
        dsimp; omega
      · have : z.re = (d'.snd.1 : ℝ) := by rw [hdb] at hzre; nlinarith
        have hi : d'.snd.1 < (N : ℤ) := by exact_mod_cast (show (d'.snd.1 : ℝ) < (N : ℝ) by linarith)
        dsimp; omega
      · have : z.im ≤ (d'.snd.2 : ℝ) + 1 := by rw [hdb] at hzim; push_cast at hzim; nlinarith
        have hi : -(N : ℤ) < d'.snd.2 + 1 := by exact_mod_cast (show -(N : ℝ) < (d'.snd.2 : ℝ) + 1 by linarith)
        dsimp; omega
      · have : (d'.snd.2 : ℝ) ≤ z.im := by rw [hdb] at hzim; push_cast at hzim; nlinarith
        have hi : d'.snd.2 < (N : ℤ) := by exact_mod_cast (show (d'.snd.2 : ℝ) < (N : ℝ) by linarith)
        dsimp; omega
  · rcases zhangQR_darts N wE hwE d hQR with ⟨h1, h2, _⟩; rw [h1, h2] at hzre; push_cast at hzre; nlinarith
  · dsimp only [zhangH1] at hH1; rw [SimpleGraph.Walk.darts_copy] at hH1
    rcases horizWalkLeft_darts 0 1 (N - 1) d hH1 with ⟨h1, h2, _⟩; rw [h1, h2] at hzim; simp at hzim; exact hy0 hzim
  · simp only [zhangMid, SimpleGraph.Walk.darts_cons, SimpleGraph.Walk.darts_nil, List.mem_singleton] at hM
    subst hM; simp at hzim; exact hy0 hzim
  · dsimp only [zhangH2] at hH2; rw [SimpleGraph.Walk.darts_copy] at hH2
    rcases horizWalkLeft_darts 0 (-(N : ℤ)) N d hH2 with ⟨h1, h2, _⟩; rw [h1, h2] at hzim; simp at hzim; exact hy0 hzim
  · rcases zhangQL_darts N wW hwW d hQL with ⟨h1, h2, _⟩; rw [h1, h2] at hzre; push_cast at hzre; nlinarith

lemma zhangLoopDetour_seg_disj {N : ℕ} (hN : 2 ≤ N) {η' : Config}
    (hclosed : ∀ e ∈ boxBonds N, η' e = false) {wW wE : Grid}
    (hwW : wW.1 = -(N : ℤ) ∧ -(N : ℤ) ≤ wW.2 ∧ wW.2 ≤ (N : ℤ))
    (hwE : wE.1 = (N : ℤ) ∧ -(N : ℤ) ≤ wE.2 ∧ wE.2 ≤ (N : ℤ))
    (P : (primalGraph η').Walk wW wE) :
    segment ℝ ((1 / 2 : ℝ) + (-1 / 2 : ℝ) * Complex.I) ((1 / 2 : ℝ) + (1 / 2 : ℝ) * Complex.I) ⊆
      (walkDrawingC (zhangLoopDetour N hN hwW hwE P))ᶜ := by
  let zP : ℂ := (1 / 2 : ℝ) + (1 / 2 : ℝ) * Complex.I
  let zM : ℂ := (1 / 2 : ℝ) + (-1 / 2 : ℝ) * Complex.I
  have hN_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rintro z ⟨s, t, hs, ht, hst, rfl⟩ hmem
  have hzre : (s • zM + t • zP).re = 1 / 2 := by
    simp only [zM, zP, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero]
    nlinarith
  set y : ℝ := s * (-1 / 2) + t * (1 / 2) with hy_def
  have hzim_bd : -(1 / 2 : ℝ) ≤ y ∧ y ≤ 1 / 2 := ⟨by rw [hy_def]; nlinarith, by rw [hy_def]; nlinarith⟩
  rw [walkDrawingC, Set.mem_iUnion₂] at hmem
  rcases hmem with ⟨d, hd, ⟨s', t', hs', ht', hst', hzeq⟩⟩
  have hdre : (1 / 2 : ℝ) = s' * (d.fst.1 : ℝ) + t' * (d.snd.1 : ℝ) := by
    have := congrArg Complex.re hzeq; rw [hzre] at this; simp [toC] at this; linarith
  have hdim : y = s' * (d.fst.2 : ℝ) + t' * (d.snd.2 : ℝ) := by
    have := congrArg Complex.im hzeq; simp [toC] at this; rw [hy_def]; linarith
  simp only [zhangLoopDetour, SimpleGraph.Walk.darts_append, List.mem_append] at hd
  rcases hd with hP | hQR | hH1 | hDet | hH2 | hQL
  · dsimp only [zhangPg] at hP
    rw [SimpleGraph.Walk.darts_map] at hP
    rcases List.mem_map.mp hP with ⟨d', _, rfl⟩
    dsimp [SimpleGraph.Hom.mapDart] at hdre hdim
    have hadj : (primalGraph η').Adj d'.fst d'.snd := d'.adj
    have hnotB : ∀ e, η' e = true → e ∉ boxBonds N := fun e ho hin => by
      rw [hclosed _ hin] at ho; exact Bool.noConfusion ho
    have hno_half : ∀ m : ℤ, (m : ℝ) ≠ 1 / 2 := fun m h => by
      have h2 : ((2 * m : ℤ) : ℝ) = (1 : ℝ) := by push_cast; linarith
      have h2i : (2 * m : ℤ) = 1 := by exact_mod_cast h2
      omega
    rcases hadj with ⟨h1, ho⟩ | ⟨h1, ho⟩ | ⟨h1, ho⟩ | ⟨h1, ho⟩
    · apply hnotB _ ho; rw [mem_boxBonds_iff]; left
      rw [h1] at hdre hdim; dsimp only at hdre hdim; push_cast at hdre
      have hx1 : (d'.fst.1 : ℝ) ≤ 1 / 2 ∧ 1 / 2 ≤ (d'.fst.1 : ℝ) + 1 := ⟨by nlinarith, by nlinarith⟩
      have hy : y = (d'.fst.2 : ℝ) := by nlinarith
      have hx_i : -(N : ℤ) ≤ d'.fst.1 ∧ d'.fst.1 ≤ (N : ℤ) - 1 := by
        have hi1 : (-1 : ℤ) < d'.fst.1 := by exact_mod_cast (show -(1 : ℝ) < (d'.fst.1 : ℝ) by linarith)
        have hi2 : d'.fst.1 < (1 : ℤ) := by exact_mod_cast (show (d'.fst.1 : ℝ) < 1 by linarith)
        omega
      have hy_i : -(N : ℤ) ≤ d'.fst.2 ∧ d'.fst.2 ≤ (N : ℤ) := by
        have hi1 : (-1 : ℤ) < d'.fst.2 := by exact_mod_cast (show -(1 : ℝ) < (d'.fst.2 : ℝ) by linarith)
        have hi2 : d'.fst.2 < (1 : ℤ) := by exact_mod_cast (show (d'.fst.2 : ℝ) < 1 by linarith)
        omega
      exact ⟨rfl, hx_i.1, hx_i.2, hy_i.1, hy_i.2⟩
    · apply hnotB _ ho; rw [mem_boxBonds_iff]; left
      rw [h1] at hdre hdim; dsimp only at hdre hdim; push_cast at hdre
      have hx1 : (d'.snd.1 : ℝ) ≤ 1 / 2 ∧ 1 / 2 ≤ (d'.snd.1 : ℝ) + 1 := ⟨by nlinarith, by nlinarith⟩
      have hy : y = (d'.snd.2 : ℝ) := by nlinarith
      have hx_i : -(N : ℤ) ≤ d'.snd.1 ∧ d'.snd.1 ≤ (N : ℤ) - 1 := by
        have hi1 : (-1 : ℤ) < d'.snd.1 := by exact_mod_cast (show -(1 : ℝ) < (d'.snd.1 : ℝ) by linarith)
        have hi2 : d'.snd.1 < (1 : ℤ) := by exact_mod_cast (show (d'.snd.1 : ℝ) < 1 by linarith)
        omega
      have hy_i : -(N : ℤ) ≤ d'.snd.2 ∧ d'.snd.2 ≤ (N : ℤ) := by
        have hi1 : (-1 : ℤ) < d'.snd.2 := by exact_mod_cast (show -(1 : ℝ) < (d'.snd.2 : ℝ) by linarith)
        have hi2 : d'.snd.2 < (1 : ℤ) := by exact_mod_cast (show (d'.snd.2 : ℝ) < 1 by linarith)
        omega
      exact ⟨rfl, hx_i.1, hx_i.2, hy_i.1, hy_i.2⟩
    · rw [h1] at hdre; exact hno_half d'.fst.1 (by nlinarith)
    · rw [h1] at hdre; exact hno_half d'.snd.1 (by nlinarith)
  · rcases zhangQR_darts N wE hwE d hQR with ⟨h1, h2, _⟩; rw [h1, h2] at hdre; push_cast at hdre; nlinarith
  · dsimp only [zhangH1] at hH1; rw [SimpleGraph.Walk.darts_copy] at hH1
    rcases horizWalkLeft_darts 0 1 (N - 1) d hH1 with ⟨_, _, h3, h4, _⟩
    have : (1 : ℝ) ≤ (d.snd.1 : ℝ) := by exact_mod_cast h4
    have : (d.fst.1 : ℝ) = (d.snd.1 : ℝ) + 1 := by exact_mod_cast h3
    nlinarith
  · simp only [zhangDetour, SimpleGraph.Walk.darts_cons, SimpleGraph.Walk.darts_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hDet
    rcases hDet with rfl | rfl | rfl
    · change (1 / 2 : ℝ) = s' * ((1 : ℤ) : ℝ) + t' * ((1 : ℤ) : ℝ) at hdre; norm_num at hdre; linarith
    · change y = s' * ((1 : ℤ) : ℝ) + t' * ((1 : ℤ) : ℝ) at hdim; norm_num at hdim; linarith
    · change (1 / 2 : ℝ) = s' * ((0 : ℤ) : ℝ) + t' * ((0 : ℤ) : ℝ) at hdre; norm_num at hdre
  · dsimp only [zhangH2] at hH2; rw [SimpleGraph.Walk.darts_copy] at hH2
    rcases horizWalkLeft_darts 0 (-(N : ℤ)) N d hH2 with ⟨_, _, h3, _, h5⟩
    have : (d.snd.1 : ℝ) + 1 ≤ 0 := by exact_mod_cast (show d.snd.1 + 1 ≤ 0 by omega)
    have : (d.fst.1 : ℝ) = (d.snd.1 : ℝ) + 1 := by exact_mod_cast h3
    nlinarith
  · rcases zhangQL_darts N wW hwW d hQL with ⟨h1, h2, _⟩; rw [h1, h2] at hdre; push_cast at hdre; nlinarith

/-- Core Zhang crossing obstruction via winding numbers:
    if `boxBonds N` are all closed in `η'` and top/bottom dual arms exist in `extDualGraph N (dualCfg η')`,
    then no primal path in `primalGraph η'` can connect `SideW N` to `SideE N`. -/
lemma not_primal_reachable_of_dual_arms {N : ℕ} (hN : 2 ≤ N) {η' : Config}
    (hclosed : ∀ e ∈ boxBonds N, η' e = false)
    {wW wE fN fS : Grid}
    (hwW : wW ∈ SideW N) (hwE : wE ∈ SideE N)
    (hfN : fN ∈ DualSideN N) (hfS : fS ∈ DualSideS N)
    (hinfN : InInfExtDual N (dualCfg η') fN)
    (hinfS : InInfExtDual N (dualCfg η') fS) :
    ¬ (primalGraph η').Reachable wW wE := by
  rintro ⟨P⟩
  have hwW_c : wW.1 = -(N : ℤ) ∧ -(N : ℤ) ≤ wW.2 ∧ wW.2 ≤ (N : ℤ) := by
    rw [SideW, Finset.mem_filter, bdyVerts, Finset.mem_filter, mem_boxVerts] at hwW
    exact ⟨hwW.2, hwW.1.1.2.2.1, hwW.1.1.2.2.2⟩
  have hwE_c : wE.1 = (N : ℤ) ∧ -(N : ℤ) ≤ wE.2 ∧ wE.2 ≤ (N : ℤ) := by
    rw [SideE, Finset.mem_filter, bdyVerts, Finset.mem_filter, mem_boxVerts] at hwE
    exact ⟨hwE.2, hwE.1.1.2.2.1, hwE.1.1.2.2.2⟩
  rcases Finset.mem_image.mp hfN with ⟨aN, haN, hfN_eq⟩
  rw [Finset.mem_Icc] at haN
  rcases Finset.mem_image.mp hfS with ⟨aS, haS, hfS_eq⟩
  rw [Finset.mem_Icc] at haS
  let C : gridGraph.Walk wW wW := zhangLoop N hN hwW_c hwE_c P
  let C' : gridGraph.Walk wW wW := zhangLoopDetour N hN hwW_c hwE_c P
  have hextDual_disj_C : ∀ {u v : Grid}, (extDualGraph N (dualCfg η')).Adj u v →
      segment ℝ (dualC u) (dualC v) ⊆ (walkDrawingC C)ᶜ := by
    intro u v hadj z hz hmem
    rw [walkDrawingC, Set.mem_iUnion₂] at hmem
    rcases hmem with ⟨d, hd, hzd⟩
    rcases zhangLoop_dart_bond hN hwW_c hwE_c P d hd with ⟨e_p, hp, hcase⟩
    have hed : ∃ e_d : Bond,
        ((e_d = (u, false) ∧ v = (u.1 + 1, u.2)) ∨ (e_d = (v, false) ∧ u = (v.1 + 1, v.2)) ∨
         (e_d = (u, true) ∧ v = (u.1, u.2 + 1)) ∨ (e_d = (v, true) ∧ u = (v.1, v.2 + 1))) ∧
        e_d ∉ dualInnerBonds N ∧ (dualCfg η') e_d = true := by
      rcases hadj with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact ⟨(u, false), Or.inl ⟨rfl, h1⟩, h2, h3⟩
      · exact ⟨(v, false), Or.inr (Or.inl ⟨rfl, h1⟩), h2, h3⟩
      · exact ⟨(u, true), Or.inr (Or.inr (Or.inl ⟨rfl, h1⟩)), h2, h3⟩
      · exact ⟨(v, true), Or.inr (Or.inr (Or.inr ⟨rfl, h1⟩)), h2, h3⟩
    rcases hed with ⟨e_d, hd_rel, hnotD, hopenD⟩
    have hne : dualBond e_d ≠ e_p := by
      intro hEq
      rcases hcase with ho | ⟨hin, _⟩
      · simp [dualCfg, hEq, ho] at hopenD
      · exact hnotD ((mem_dualInnerBonds_iff N e_d).mpr (hEq ▸ hin))
    exact Set.disjoint_left.mp (dualSeg_disjoint_primalSeg hd_rel hp hne) hz hzd
  have hreach_comp : ∀ {g₀ g : Grid}, dualC g₀ ∉ walkDrawingC C →
      (extDualGraph N (dualCfg η')).Reachable g₀ g →
      dualC g ∈ connectedComponentIn (walkDrawingC C)ᶜ (dualC g₀) := by
    intro g₀ g hg₀ ⟨p⟩
    induction p with
    | nil => exact mem_connectedComponentIn hg₀
    | @cons a b c hadj p' ih =>
      have hseg : segment ℝ (dualC a) (dualC b) ⊆ (walkDrawingC C)ᶜ := hextDual_disj_C hadj
      have hb_not : dualC b ∉ walkDrawingC C := hseg (right_mem_segment ℝ _ _)
      have hbc : dualC c ∈ connectedComponentIn (walkDrawingC C)ᶜ (dualC b) := ih hb_not
      have hab : dualC b ∈ connectedComponentIn (walkDrawingC C)ᶜ (dualC a) :=
        (convex_segment (dualC a) (dualC b)).isPreconnected.subset_connectedComponentIn
          (left_mem_segment ℝ _ _) hseg (right_mem_segment ℝ _ _)
      have hEq := connectedComponentIn_eq hab
      rwa [hEq]
  have hentryN_disj : segment ℝ (dualC (aN, (N : ℤ) - 1)) (dualC fN) ⊆ (walkDrawingC C)ᶜ := by
    intro z hz hmem
    rw [walkDrawingC, Set.mem_iUnion₂] at hmem
    rcases hmem with ⟨d, hd, hzd⟩
    rcases zhangLoop_dart_bond hN hwW_c hwE_c P d hd with ⟨e_p, hp, hcase⟩
    have hne : dualBond ((aN, (N : ℤ) - 1), true) ≠ e_p := by
      intro hEq
      have hdb : dualBond ((aN, (N : ℤ) - 1), true) = ((aN, (N : ℤ)), false) := by simp [dualBond]
      rw [hdb] at hEq; subst hEq
      rcases hcase with ho | ⟨_, htrue | hy0⟩
      · have hin : ((aN, (N : ℤ)), false) ∈ boxBonds N :=
          (mem_boxBonds_iff N _).mpr (Or.inl ⟨rfl, by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩)
        rw [hclosed _ hin] at ho; exact Bool.noConfusion ho
      · exact Bool.noConfusion htrue
      · dsimp at hy0; omega
    exact Set.disjoint_left.mp (dualSeg_disjoint_primalSeg
      (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [← hfN_eq]; ext <;> simp⟩))) hp hne) hz hzd
  have hentryS_disj : segment ℝ (dualC (aS, -(N : ℤ))) (dualC fS) ⊆ (walkDrawingC C)ᶜ := by
    intro z hz hmem
    rw [walkDrawingC, Set.mem_iUnion₂] at hmem
    rcases hmem with ⟨d, hd, hzd⟩
    rcases zhangLoop_dart_bond hN hwW_c hwE_c P d hd with ⟨e_p, hp, hcase⟩
    have hne : dualBond ((aS, -(N : ℤ) - 1), true) ≠ e_p := by
      intro hEq
      have hdb : dualBond ((aS, -(N : ℤ) - 1), true) = ((aS, -(N : ℤ)), false) := by simp [dualBond]
      rw [hdb] at hEq; subst hEq
      rcases hcase with ho | ⟨_, htrue | hy0⟩
      · have hin : ((aS, -(N : ℤ)), false) ∈ boxBonds N :=
          (mem_boxBonds_iff N _).mpr (Or.inl ⟨rfl, by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩)
        rw [hclosed _ hin] at ho; exact Bool.noConfusion ho
      · exact Bool.noConfusion htrue
      · dsimp at hy0; omega
    rw [← hfS_eq] at hz
    exact Set.disjoint_left.mp (dualSeg_disjoint_primalSeg (u := (aS, -(N : ℤ))) (v := (aS, -(N : ℤ) - 1))
      (Or.inr (Or.inr (Or.inr ⟨rfl, by ext <;> simp⟩))) hp hne) hz hzd
  have hwind_zero_of_unb : ∀ (z₀ : ℂ) (f : Grid),
      segment ℝ z₀ (dualC f) ⊆ (walkDrawingC C)ᶜ →
      InInfExtDual N (dualCfg η') f → walkWind C z₀ = 0 := by
    intro z₀ f hseg hinf
    have hz₀ : z₀ ∉ walkDrawingC C := hseg (left_mem_segment ℝ _ _)
    have hf_not : dualC f ∉ walkDrawingC C := hseg (right_mem_segment ℝ _ _)
    by_contra hne
    have hbd := isBounded_connectedComponentIn_of_walkWind_ne_zero C hz₀ hne
    rcases hbd.subset_closedBall (0 : ℂ) with ⟨R, hR⟩
    rcases exists_nat_gt (max R 0 + 2) with ⟨M, hM⟩
    rcases hinf M with ⟨g, hgM, hrg⟩
    have hmem_f : dualC f ∈ connectedComponentIn (walkDrawingC C)ᶜ z₀ :=
      (convex_segment z₀ (dualC f)).isPreconnected.subset_connectedComponentIn
        (left_mem_segment ℝ _ _) hseg (right_mem_segment ℝ _ _)
    have hmem_g : dualC g ∈ connectedComponentIn (walkDrawingC C)ᶜ z₀ := by
      rw [connectedComponentIn_eq hmem_f]; exact hreach_comp hf_not hrg
    have hnorm : ‖dualC g‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem_g
    have hre : |(g.1 : ℝ) + 1 / 2| ≤ R := by rw [← dualC_re]; exact le_trans (Complex.abs_re_le_norm _) hnorm
    have him : |(g.2 : ℝ) + 1 / 2| ≤ R := by rw [← dualC_im]; exact le_trans (Complex.abs_im_le_norm _) hnorm
    have h1 : |(g.1 : ℝ)| ≤ R + 1 / 2 := by
      have := abs_sub ((g.1 : ℝ) + 1 / 2) (1 / 2)
      simp only [add_sub_cancel_right] at this
      linarith [abs_of_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
    have h2 : |(g.2 : ℝ)| ≤ R + 1 / 2 := by
      have := abs_sub ((g.2 : ℝ) + 1 / 2) (1 / 2)
      simp only [add_sub_cancel_right] at this
      linarith [abs_of_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
    have hM_lt : (M : ℝ) < max |(g.1 : ℝ)| |(g.2 : ℝ)| := by exact_mod_cast hgM
    have hmax_le : max |(g.1 : ℝ)| |(g.2 : ℝ)| ≤ R + 1 / 2 := max_le h1 h2
    linarith [le_max_left R 0]
  have hwN : walkWind C (dualC (aN, (N : ℤ) - 1)) = 0 := hwind_zero_of_unb _ fN hentryN_disj hinfN
  have hwS : walkWind C (dualC (aS, -(N : ℤ))) = 0 := hwind_zero_of_unb _ fS hentryS_disj hinfS
  let zP : ℂ := (1 / 2 : ℝ) + (1 / 2 : ℝ) * Complex.I
  let zM : ℂ := (1 / 2 : ℝ) + (-1 / 2 : ℝ) * Complex.I
  have hseg_rect : ∀ (z₁ z₂ : ℂ),
      (-(N : ℝ) < z₁.re ∧ z₁.re < (N : ℝ) ∧ -(N : ℝ) < z₂.re ∧ z₂.re < (N : ℝ)) →
      ((0 < z₁.im ∧ z₁.im < (N : ℝ) ∧ 0 < z₂.im ∧ z₂.im < (N : ℝ)) ∨
       (-(N : ℝ) < z₁.im ∧ z₁.im < 0 ∧ -(N : ℝ) < z₂.im ∧ z₂.im < 0)) →
      walkWind C z₁ = walkWind C z₂ := by
    intro z₁ z₂ ⟨hx1, hx2, hx3, hx4⟩ hy
    refine walkWind_const_on_connected C
      ⟨⟨z₁, left_mem_segment ℝ _ _⟩, (convex_segment z₁ z₂).isPreconnected⟩ ?_
      (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    rintro z ⟨s, t, hs, ht, hst, rfl⟩
    have hre : (s • z₁ + t • z₂).re = s * z₁.re + t * z₂.re := by simp
    have him : (s • z₁ + t • z₂).im = s * z₁.im + t * z₂.im := by simp
    have hcvx : ∀ a b L U : ℝ, L < a → a < U → L < b → b < U →
        L < s * a + t * b ∧ s * a + t * b < U := by
      intro a b L U hLa haU hLb hbU
      rcases eq_or_lt_of_le hs with rfl | hs'
      · have ht1 : t = 1 := by linarith
        subst ht1; simp [hLb, hbU]
      · constructor
        · calc L = (s + t) * L := by rw [hst, one_mul]
            _ = s * L + t * L := add_mul s t L
            _ < s * a + t * b := add_lt_add_of_lt_of_le
                (mul_lt_mul_of_pos_left hLa hs') (mul_le_mul_of_nonneg_left hLb.le ht)
        · calc s * a + t * b < s * U + t * U := add_lt_add_of_lt_of_le
                (mul_lt_mul_of_pos_left haU hs') (mul_le_mul_of_nonneg_left hbU.le ht)
            _ = (s + t) * U := (add_mul s t U).symm
            _ = U := by rw [hst, one_mul]
    have hxr := hcvx z₁.re z₂.re (-(N : ℝ)) (N : ℝ) hx1 hx2 hx3 hx4
    rcases hy with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · have hyr := hcvx z₁.im z₂.im 0 (N : ℝ) h1 h2 h3 h4
      exact zhangLoop_rect_disj hN hclosed hwW_c hwE_c P _ (by rw [hre]; exact hxr.1)
        (by rw [hre]; exact hxr.2) (by rw [him]; linarith) (by rw [him]; exact hyr.2) (by rw [him]; linarith)
    · have hyr := hcvx z₁.im z₂.im (-(N : ℝ)) 0 h1 h2 h3 h4
      exact zhangLoop_rect_disj hN hclosed hwW_c hwE_c P _ (by rw [hre]; exact hxr.1)
        (by rw [hre]; exact hxr.2) (by rw [him]; exact hyr.1) (by rw [him]; linarith) (by rw [him]; linarith)
  have hN_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have haN_r : -(N : ℝ) ≤ (aN : ℝ) ∧ (aN : ℝ) ≤ (N : ℝ) - 1 :=
    ⟨by exact_mod_cast haN.1, by exact_mod_cast haN.2⟩
  have haS_r : -(N : ℝ) ≤ (aS : ℝ) ∧ (aS : ℝ) ≤ (N : ℝ) - 1 :=
    ⟨by exact_mod_cast haS.1, by exact_mod_cast haS.2⟩
  have hwP : walkWind C zP = 0 := by
    rw [← hwN]
    refine (hseg_rect _ _ ?_ (Or.inl ?_)).symm
    · simp only [dualC_re, zP, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, mul_zero]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · simp only [dualC_im, Int.cast_sub, Int.cast_natCast, Int.cast_one, zP, Complex.add_im,
        Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one,
        mul_zero, add_zero, zero_add]
      exact ⟨by linarith, by linarith, by norm_num, by linarith⟩
  have hwM : walkWind C zM = 0 := by
    rw [← hwS]
    refine (hseg_rect _ _ ?_ (Or.inr ?_)).symm
    · simp only [dualC_re, zM, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, mul_zero]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · simp only [dualC_im, Int.cast_neg, Int.cast_natCast, zM, Complex.add_im, Complex.ofReal_im,
        Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero,
        add_zero, zero_add]
      exact ⟨by linarith, by linarith, by linarith, by norm_num⟩
  have hC'_wind : ∀ z : ℂ, z.im ≠ 0 → walkWind C' z = walkWind C z + faceWind z (0, 0) := by
    intro z hzim
    have hnot_seg : z ∉ segment ℝ (toC (0, 0)) (toC (1, 0)) := by
      rintro ⟨s, t, _, _, _, hzeq⟩
      have := congrArg Complex.im hzeq
      simp [toC] at this
      exact hzim this.symm
    have hswap := segAngle_swap hnot_seg
    have hfw : faceWind z (0, 0) =
        segAngle z (toC (0, 0)) (toC (1, 0)) + segAngle z (toC (1, 0)) (toC (1, 1)) +
        segAngle z (toC (1, 1)) (toC (0, 1)) + segAngle z (toC (0, 1)) (toC (0, 0)) := by
      unfold faceWind; rw [sum_faceEdgesFinset]; norm_num
    simp only [C, C', zhangLoop, zhangLoopDetour, walkWind, SimpleGraph.Walk.darts_append,
      List.map_append, List.sum_append]
    have hqm : (zhangMid.darts.map fun d => segAngle z (toC d.fst) (toC d.snd)).sum =
        segAngle z (toC (1, 0)) (toC (0, 0)) := by simp [zhangMid]
    have hqd : (zhangDetour.darts.map fun d => segAngle z (toC d.fst) (toC d.snd)).sum =
        segAngle z (toC (1, 0)) (toC (1, 1)) + segAngle z (toC (1, 1)) (toC (0, 1)) +
        segAngle z (toC (0, 1)) (toC (0, 0)) := by simp [zhangDetour, add_assoc]
    linarith
  have hconst : walkWind C' zM = walkWind C' zP :=
    walkWind_const_on_connected C'
      ⟨⟨zM, left_mem_segment ℝ _ _⟩, (convex_segment zM zP).isPreconnected⟩
      (zhangLoopDetour_seg_disj hN hclosed hwW_c hwE_c P)
      (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  have hzP_im : zP.im ≠ 0 := by simp [zP]
  have hzM_im : zM.im ≠ 0 := by simp [zM]
  rw [hC'_wind zM hzM_im, hC'_wind zP hzP_im, hwM, hwP, zero_add, zero_add] at hconst
  have hpos : 0 < faceWind zP (0, 0) := by
    apply faceWind_pos_of_inside <;> simp [zP] <;> norm_num
  have hzero : faceWind zM (0, 0) = 0 := by
    apply faceWind_eq_zero_of_outside; right; right; left; simp [zM]; norm_num
  linarith

/-! #### 4D: Zhang's theorem `nu (AtLeastKInf 1) = 0` and final theorem `OMA.solution` -/

lemma nu_hasInfCluster_eq_zero : nu (AtLeastKInf 1) = 0 := by
  rcases nu_shift_ergodic (measurableSet_AtLeastKInf 1) (shift_AtLeastKInf (1, 0) 1) with h10 | h11
  · exact h10
  · exfalso
    -- Express `AtLeastKInf 1` as monotone union of `{η | ∃ v ∈ boxVerts (N - 1), InInf η v}`!
    let B (N : ℕ) : Set Config := {η | ∃ v ∈ boxVerts N, InInf η v}
    have hB_mono : Monotone B := fun N₁ N₂ hle η ⟨v, hv, hi⟩ =>
      ⟨v, mem_boxVerts.mpr (by rw [mem_boxVerts] at hv; omega), hi⟩
    have hB_union : (⋃ N : ℕ, B N) = AtLeastKInf 1 := by
      ext η
      simp only [Set.mem_iUnion, B, AtLeastKInf, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨N, v, _, hv⟩
        exact ⟨fun _ => v, fun _ => hv, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
      · rintro ⟨f, hf, _⟩
        refine ⟨max (f 0).1.natAbs (f 0).2.natAbs, f 0, ?_, hf 0⟩
        rw [mem_boxVerts]; omega
    have htB : Filter.Tendsto (fun N => (nu (B N)).toReal) Filter.atTop (nhds (1 : ℝ)) := by
      have h1 := (ENNReal.continuousAt_toReal (measure_ne_top nu (⋃ N, B N))).tendsto.comp
        (MeasureTheory.tendsto_measure_iUnion_atTop hB_mono)
      rw [hB_union, h11, ENNReal.toReal_one] at h1
      exact h1
    have hlt1 : (1 - (1 / 10 : ℝ) ^ 4) < (1 : ℝ) := by norm_num
    have hev := (tendsto_order.mp htB).1 (1 - (1 / 10 : ℝ) ^ 4) hlt1
    rcases Filter.eventually_atTop.mp hev with ⟨N₀, hN₀⟩
    let N : ℕ := max 2 (N₀ + 1)
    have hN2 : 2 ≤ N := le_max_left _ _
    have hB_large : 1 - (1 / 10 : ℝ) ^ 4 < (nu (B (N - 1))).toReal := hN₀ (N - 1) (by omega)
    -- Both `{η | ∃ v ∈ boxVerts N, InInf η v}` and `{η | ∃ f ∈ dualBox N, InInf η f}` contain `B (N - 1)`!
    have hB_sub_primal : B (N - 1) ⊆
        PrimalArm N (SideE N) ∪ PrimalArm N (SideN N) ∪ PrimalArm N (SideW N) ∪ PrimalArm N (SideS N) := by
      intro η ⟨v, hv, hv_inf⟩
      have hvN : v ∈ boxVerts N := mem_boxVerts.mpr (by rw [mem_boxVerts] at hv; omega)
      rcases exists_exit_bdyVerts hvN hv_inf with ⟨w, hw, hw_inf⟩
      have hwb := Finset.mem_filter.mp hw
      have hwc : w.1 = (N : ℤ) ∨ w.1 = -(N : ℤ) ∨ w.2 = (N : ℤ) ∨ w.2 = -(N : ℤ) := by
        rcases max_choice |w.1| |w.2| with hm | hm <;> rw [hm] at hwb
        · rcases eq_or_eq_neg_of_abs_eq hwb.2 with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · rcases eq_or_eq_neg_of_abs_eq hwb.2 with h | h
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
      rcases hwc with h | h | h | h
      · left; left; left; exact ⟨w, Finset.mem_filter.mpr ⟨hw, h⟩, hw_inf⟩
      · left; right; exact ⟨w, Finset.mem_filter.mpr ⟨hw, h⟩, hw_inf⟩
      · left; left; right; exact ⟨w, Finset.mem_filter.mpr ⟨hw, h⟩, hw_inf⟩
      · right; exact ⟨w, Finset.mem_filter.mpr ⟨hw, h⟩, hw_inf⟩
    have hB_sub_dual : B (N - 1) ⊆
        DualArm N (DualSideE N) ∪ DualArm N (DualSideN N) ∪ DualArm N (DualSideW N) ∪ DualArm N (DualSideS N) := by
      intro ξ ⟨f, hf, hf_inf⟩
      have hfD : f ∈ dualBox N := by
        rw [mem_boxVerts] at hf
        rw [dualBox, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]; omega
      rcases exists_exit_dualSide hfD hf_inf with ⟨g, hg, hg_inf⟩
      simp only [Finset.mem_union] at hg
      rcases hg with (h | h) | (h | h)
      · left; left; right; exact ⟨g, h, hg_inf⟩
      · right; exact ⟨g, h, hg_inf⟩
      · left; left; left; exact ⟨g, h, hg_inf⟩
      · left; right; exact ⟨g, h, hg_inf⟩
    -- Helper: `(nu Aᶜ).toReal = 1 - (nu A).toReal`
    have hcompl_real : ∀ A : Set Config, MeasurableSet A → (nu Aᶜ).toReal = 1 - (nu A).toReal := by
      intro A hA
      rw [measure_compl hA (measure_ne_top _ _), measure_univ,
        ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
    have hB_meas : MeasurableSet (B (N - 1)) := by
      have : B (N - 1) = ⋃ v ∈ boxVerts (N - 1), {η | InInf η v} := by ext η; simp [B]
      rw [this]; exact Finset.measurableSet_biUnion _ fun v _ => measurableSet_InInf v
    -- 4-way FKG + symmetry for primal arms: `nu (PrimalArm N (SideW N))ᶜ < 1/10` and `SideE N`!
    rcases primalArm_eq_iInter_cyl N (SideE N) (Finset.filter_subset _ _) with ⟨TE, hTE_inc, hTE_ant, hTE_eq⟩
    rcases primalArm_eq_iInter_cyl N (SideN N) (Finset.filter_subset _ _) with ⟨TN, hTN_inc, hTN_ant, hTN_eq⟩
    rcases primalArm_eq_iInter_cyl N (SideW N) (Finset.filter_subset _ _) with ⟨TW, hTW_inc, hTW_ant, hTW_eq⟩
    rcases primalArm_eq_iInter_cyl N (SideS N) (Finset.filter_subset _ _) with ⟨TS, hTS_inc, hTS_ant, hTS_eq⟩
    have hfkg_P := nu_fkg_four_antitone TE TN TW TS hTE_inc hTN_inc hTW_inc hTS_inc hTE_ant hTN_ant hTW_ant hTS_ant
    rw [← hTE_eq, ← hTN_eq, ← hTW_eq, ← hTS_eq] at hfkg_P
    rcases nu_primalArm_sides_eq N with ⟨hEN, hNW, hWS⟩
    have hmeas_P : ∀ S, S ⊆ bdyVerts N → MeasurableSet (PrimalArm N S) := by
      intro S hS
      rcases primalArm_eq_iInter_cyl N S hS with ⟨T, _, _, hEq⟩
      rw [hEq]; exact MeasurableSet.iInter fun M => measurableSet_cyl _ _
    have hc_eq_P : (nu (PrimalArm N (SideE N))ᶜ).toReal = (nu (PrimalArm N (SideW N))ᶜ).toReal ∧
        (nu (PrimalArm N (SideN N))ᶜ).toReal = (nu (PrimalArm N (SideW N))ᶜ).toReal ∧
        (nu (PrimalArm N (SideS N))ᶜ).toReal = (nu (PrimalArm N (SideW N))ᶜ).toReal := by
      rw [hcompl_real _ (hmeas_P (SideE N) (Finset.filter_subset _ _)),
        hcompl_real _ (hmeas_P (SideN N) (Finset.filter_subset _ _)),
        hcompl_real _ (hmeas_P (SideW N) (Finset.filter_subset _ _)),
        hcompl_real _ (hmeas_P (SideS N) (Finset.filter_subset _ _)), hEN, hNW, hWS]
      exact ⟨rfl, rfl, rfl⟩
    have hP_lt : (nu (PrimalArm N (SideW N))ᶜ).toReal < 1 / 10 := by
      have hmono := ENNReal.toReal_mono (measure_ne_top nu _) (measure_mono (Set.compl_subset_compl.mpr hB_sub_primal))
      rw [hcompl_real _ hB_meas] at hmono
      set p := (nu (PrimalArm N (SideW N))ᶜ).toReal
      have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
      have hpow : p ^ 4 < (1 / 10 : ℝ) ^ 4 := by
        have h4 : p ^ 4 = p * p * p * p := by ring
        rw [h4]
        rw [hc_eq_P.1, hc_eq_P.2.1, hc_eq_P.2.2] at hfkg_P
        linarith
      by_contra hge; push Not at hge
      have : (1 / 10 : ℝ) ^ 4 ≤ p ^ 4 := pow_le_pow_left₀ (by norm_num) hge 4
      linarith
    have hPE_lt : (nu (PrimalArm N (SideE N))ᶜ).toReal < 1 / 10 := by rwa [hc_eq_P.1]
    -- 4-way FKG + symmetry for dual arms: `nu (DualArm N (DualSideN N))ᶜ < 1/10` and `DualSideS N`!
    have hDS_sub : ∀ S, S ∈ ({DualSideE N, DualSideN N, DualSideW N, DualSideS N} : Finset (Finset Grid)) →
        S ⊆ boxVerts (N + 1) := by
      intro S hS v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with rfl | rfl | rfl | rfl <;>
        (rcases Finset.mem_image.mp hv with ⟨a, ha, rfl⟩; rw [Finset.mem_Icc] at ha;
         rw [mem_boxVerts]; dsimp; omega)
    rcases dualArm_eq_iInter_cyl N (DualSideE N) (hDS_sub _ (by simp)) with ⟨DE, hDE_inc, hDE_ant, hDE_eq⟩
    rcases dualArm_eq_iInter_cyl N (DualSideN N) (hDS_sub _ (by simp)) with ⟨DN, hDN_inc, hDN_ant, hDN_eq⟩
    rcases dualArm_eq_iInter_cyl N (DualSideW N) (hDS_sub _ (by simp)) with ⟨DW, hDW_inc, hDW_ant, hDW_eq⟩
    rcases dualArm_eq_iInter_cyl N (DualSideS N) (hDS_sub _ (by simp)) with ⟨DS, hDS_inc, hDS_ant, hDS_eq⟩
    have hfkg_D := nu_fkg_four_antitone DE DN DW DS hDE_inc hDN_inc hDW_inc hDS_inc hDE_ant hDN_ant hDW_ant hDS_ant
    rw [← hDE_eq, ← hDN_eq, ← hDW_eq, ← hDS_eq] at hfkg_D
    rcases nu_dualArm_sides_eq N with ⟨hDEN, hDNW, hDWS⟩
    have hmeas_D : ∀ S, S ⊆ boxVerts (N + 1) → MeasurableSet (DualArm N S) := by
      intro S hS
      rcases dualArm_eq_iInter_cyl N S hS with ⟨T, _, _, hEq⟩
      rw [hEq]; exact MeasurableSet.iInter fun M => measurableSet_cyl _ _
    have hc_eq_D : (nu (DualArm N (DualSideE N))ᶜ).toReal = (nu (DualArm N (DualSideN N))ᶜ).toReal ∧
        (nu (DualArm N (DualSideW N))ᶜ).toReal = (nu (DualArm N (DualSideN N))ᶜ).toReal ∧
        (nu (DualArm N (DualSideS N))ᶜ).toReal = (nu (DualArm N (DualSideN N))ᶜ).toReal := by
      rw [hcompl_real _ (hmeas_D (DualSideE N) (hDS_sub _ (by simp))),
        hcompl_real _ (hmeas_D (DualSideN N) (hDS_sub _ (by simp))),
        hcompl_real _ (hmeas_D (DualSideW N) (hDS_sub _ (by simp))),
        hcompl_real _ (hmeas_D (DualSideS N) (hDS_sub _ (by simp))), hDEN, hDNW, hDWS]
      exact ⟨rfl, rfl, rfl⟩
    have hDN_lt : (nu (DualArm N (DualSideN N))ᶜ).toReal < 1 / 10 := by
      have hmono := ENNReal.toReal_mono (measure_ne_top nu _) (measure_mono (Set.compl_subset_compl.mpr hB_sub_dual))
      rw [hcompl_real _ hB_meas] at hmono
      set q := (nu (DualArm N (DualSideN N))ᶜ).toReal
      have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
      have hpow : q ^ 4 < (1 / 10 : ℝ) ^ 4 := by
        have h4 : q ^ 4 = q * q * q * q := by ring
        rw [h4]
        rw [hc_eq_D.1, hc_eq_D.2.1, hc_eq_D.2.2] at hfkg_D
        linarith
      by_contra hge; push Not at hge
      have : (1 / 10 : ℝ) ^ 4 ≤ q ^ 4 := pow_le_pow_left₀ (by norm_num) hge 4
      linarith
    have hDS_lt : (nu (DualArm N (DualSideS N))ᶜ).toReal < 1 / 10 := by rwa [hc_eq_D.2.2]
    -- Combine the 4 events: `E := PrimalArm W ∩ PrimalArm E ∩ (dualCfg ⁻¹' DualArm N) ∩ (dualCfg ⁻¹' DualArm S)`!
    let E₁ := PrimalArm N (SideW N)
    let E₂ := PrimalArm N (SideE N)
    let E₃ := dualCfg ⁻¹' DualArm N (DualSideN N)
    let E₄ := dualCfg ⁻¹' DualArm N (DualSideS N)
    let E := E₁ ∩ E₂ ∩ E₃ ∩ E₄
    have hE₁_m : MeasurableSet E₁ := hmeas_P _ (Finset.filter_subset _ _)
    have hE₂_m : MeasurableSet E₂ := hmeas_P _ (Finset.filter_subset _ _)
    have hE₃_m : MeasurableSet E₃ := measurePreserving_dualCfg.measurable (hmeas_D _ (hDS_sub _ (by simp)))
    have hE₄_m : MeasurableSet E₄ := measurePreserving_dualCfg.measurable (hmeas_D _ (hDS_sub _ (by simp)))
    have hE_m : MeasurableSet E := ((hE₁_m.inter hE₂_m).inter hE₃_m).inter hE₄_m
    have hE₃_c : (nu E₃ᶜ).toReal < 1 / 10 := by
      have hpre : E₃ᶜ = dualCfg ⁻¹' (DualArm N (DualSideN N))ᶜ := rfl
      rw [hpre, measurePreserving_dualCfg.measure_preimage
        (hmeas_D _ (hDS_sub _ (by simp))).compl.nullMeasurableSet]
      exact hDN_lt
    have hE₄_c : (nu E₄ᶜ).toReal < 1 / 10 := by
      have hpre : E₄ᶜ = dualCfg ⁻¹' (DualArm N (DualSideS N))ᶜ := rfl
      rw [hpre, measurePreserving_dualCfg.measure_preimage
        (hmeas_D _ (hDS_sub _ (by simp))).compl.nullMeasurableSet]
      exact hDS_lt
    have hE_pos : 0 < nu E := by
      have hsub : Eᶜ ⊆ E₁ᶜ ∪ E₂ᶜ ∪ E₃ᶜ ∪ E₄ᶜ := by
        intro η hη; simp only [E, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_union] at hη ⊢
        tauto
      have hle : nu Eᶜ ≤ nu E₁ᶜ + nu E₂ᶜ + nu E₃ᶜ + nu E₄ᶜ := by
        calc nu Eᶜ ≤ nu (E₁ᶜ ∪ E₂ᶜ ∪ E₃ᶜ ∪ E₄ᶜ) := measure_mono hsub
          _ ≤ nu (E₁ᶜ ∪ E₂ᶜ ∪ E₃ᶜ) + nu E₄ᶜ := measure_union_le _ _
          _ ≤ (nu (E₁ᶜ ∪ E₂ᶜ) + nu E₃ᶜ) + nu E₄ᶜ := by gcongr; exact measure_union_le _ _
          _ ≤ ((nu E₁ᶜ + nu E₂ᶜ) + nu E₃ᶜ) + nu E₄ᶜ := by gcongr; exact measure_union_le _ _
      have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
        ⟨ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩, measure_ne_top _ _⟩,
        measure_ne_top _ _⟩) hle
      rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩,
          measure_ne_top _ _⟩) (measure_ne_top _ _),
        ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) (measure_ne_top _ _),
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hcompl_real E hE_m] at htr
      have hpos_r : 0 < (nu E).toReal := by linarith
      exact ENNReal.toReal_pos_iff.mp hpos_r |>.1
    -- Forcing `boxBonds N` to `false` maps `E` into `AtLeastKInf 2`!
    have hmap : ∀ η ∈ E, setOn (boxBonds N) (fun _ => false) η ∈ AtLeastKInf 2 := by
      intro η ⟨⟨⟨⟨wW, hwW, hW_inf⟩, ⟨wE, hwE, hE_inf⟩⟩, ⟨fN, hfN, hN_inf⟩⟩, ⟨fS, hfS, hS_inf⟩⟩
      let η' := setOn (boxBonds N) (fun _ => false) η
      have hcl : ∀ e ∈ boxBonds N, η' e = false := fun e he => by simp [η', setOn, he]
      have hout_eq : extPrimal N η' = extPrimal N η := by
        ext u v
        simp only [extPrimal]
        have h1 : ∀ e, e ∉ boxBonds N → η' e = η e := fun e he => by simp [η', setOn, he]
        constructor <;> (rintro (⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩))
        · exact Or.inl ⟨h2, h3, by rwa [h1 _ h3] at h4⟩
        · exact Or.inr (Or.inl ⟨h2, h3, by rwa [h1 _ h3] at h4⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨h2, h3, by rwa [h1 _ h3] at h4⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨h2, h3, by rwa [h1 _ h3] at h4⟩))
        · exact Or.inl ⟨h2, h3, by rwa [h1 _ h3]⟩
        · exact Or.inr (Or.inl ⟨h2, h3, by rwa [h1 _ h3]⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨h2, h3, by rwa [h1 _ h3]⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨h2, h3, by rwa [h1 _ h3]⟩))
      have hdout_eq : extDualGraph N (dualCfg η') = extDualGraph N (dualCfg η) := by
        ext u v
        simp only [extDualGraph]
        have h1 : ∀ e, e ∉ dualInnerBonds N → dualCfg η' e = dualCfg η e := fun e he => by
          have hnb : dualBond e ∉ boxBonds N := fun h => he ((mem_dualInnerBonds_iff N e).mpr h)
          simp [dualCfg, η', setOn, hnb]
        constructor <;> (rintro (⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩))
        · exact Or.inl ⟨h2, h3, by rwa [h1 _ h3] at h4⟩
        · exact Or.inr (Or.inl ⟨h2, h3, by rwa [h1 _ h3] at h4⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨h2, h3, by rwa [h1 _ h3] at h4⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨h2, h3, by rwa [h1 _ h3] at h4⟩))
        · exact Or.inl ⟨h2, h3, by rwa [h1 _ h3]⟩
        · exact Or.inr (Or.inl ⟨h2, h3, by rwa [h1 _ h3]⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨h2, h3, by rwa [h1 _ h3]⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨h2, h3, by rwa [h1 _ h3]⟩))
      have hW_inf' : InInf η' wW := fun M => by
        rcases hW_inf M with ⟨u, hu, ⟨p⟩⟩
        rw [← hout_eq] at p
        exact ⟨u, hu, ⟨p.map ⟨id, fun h => by
          rcases h with ⟨h1, _, h2⟩ | ⟨h1, _, h2⟩ | ⟨h1, _, h2⟩ | ⟨h1, _, h2⟩
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr (Or.inl ⟨h1, h2⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))⟩⟩⟩
      have hE_inf' : InInf η' wE := fun M => by
        rcases hE_inf M with ⟨u, hu, ⟨p⟩⟩
        rw [← hout_eq] at p
        exact ⟨u, hu, ⟨p.map ⟨id, fun h => by
          rcases h with ⟨h1, _, h2⟩ | ⟨h1, _, h2⟩ | ⟨h1, _, h2⟩ | ⟨h1, _, h2⟩
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr (Or.inl ⟨h1, h2⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))⟩⟩⟩
      have hN_inf' : InInfExtDual N (dualCfg η') fN := by
        unfold InInfExtDual at hN_inf ⊢; rwa [hdout_eq]
      have hS_inf' : InInfExtDual N (dualCfg η') fS := by
        unfold InInfExtDual at hS_inf ⊢; rwa [hdout_eq]
      have hdisj : ¬ (primalGraph η').Reachable wW wE :=
        not_primal_reachable_of_dual_arms hN2 hcl hwW hwE hfN hfS hN_inf' hS_inf'
      refine ⟨![wW, wE], ?_, ?_⟩
      · intro i; fin_cases i <;> [exact hW_inf'; exact hE_inf']
      · intro i j hij hr
        fin_cases i <;> fin_cases j <;> simp at hij hr
        · exact hdisj hr
        · exact hdisj hr.symm
    have hfe := nu_finite_energy (boxBonds N) (fun _ => false) hE_m (measurableSet_AtLeastKInf 2) hmap
    rw [nu_atLeastTwoInf_eq_zero] at hfe
    have hpos_lhs : 0 < (1 / 2 : ℝ≥0∞) ^ (boxBonds N).card * nu E :=
      ENNReal.mul_pos (ENNReal.pow_ne_zero (by norm_num) _) hE_pos.ne'
    exact not_lt.mpr (le_trans hfe (le_refl 0)) hpos_lhs

/-- Final proof of `OMA.S_mo_510770.main`: the dual cluster of `(0, -1)` is a.s. finite,
    so a finite surrounding cycle exists with probability `1`. -/
lemma main_proof : Measure.infinitePi (fun _ : ℤ × ℤ => coin) surroundingCycleEvent = 1 := by
  have h0 : nu {η | InInf η (0, -1)} = 0 := by
    have hsub : {η | InInf η (0, -1)} ⊆ AtLeastKInf 1 := fun η hη =>
      ⟨fun _ => (0, -1), fun _ => hη, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
    exact le_antisymm (le_trans (measure_mono hsub) nu_hasInfCluster_eq_zero.le) zero_le
  have hdual0 : nu {η | InInf (dualCfg η) (0, -1)} = 0 := by
    have hpre : dualCfg ⁻¹' {η | InInf η (0, -1)} = {η | InInf (dualCfg η) (0, -1)} := rfl
    rw [← hpre, measurePreserving_dualCfg.measure_preimage (measurableSet_InInf (0, -1)).nullMeasurableSet, h0]
  have horig0 : muOrig {ω | InInf (dualCfg (toBond ω)) (0, -1)} = 0 := by
    have hpre : toBond ⁻¹' {η | InInf (dualCfg η) (0, -1)} = {ω | InInf (dualCfg (toBond ω)) (0, -1)} := rfl
    have hm : MeasurableSet {η | InInf (dualCfg η) (0, -1)} :=
      measurePreserving_dualCfg.measurable (measurableSet_InInf (0, -1))
    rw [← hpre, measurePreserving_toBond.measure_preimage hm.nullMeasurableSet, hdual0]
  have hfin_sub : {ω | InInf (dualCfg (toBond ω)) (0, -1)}ᶜ ⊆ surroundingCycleEvent := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hω
    have hfin : {f : Grid | (dualGraph (toBond ω)).Reachable (0, -1) f}.Finite := by
      by_contra hinf
      exact hω ((inInf_iff_infinite (dualCfg (toBond ω)) (0, -1)).mpr hinf)
    exact surroundingCycle_of_finite_dual_cluster ω hfin
  have hm_orig : MeasurableSet {ω | InInf (dualCfg (toBond ω)) (0, -1)} :=
    measurePreserving_toBond.measurable (measurePreserving_dualCfg.measurable (measurableSet_InInf (0, -1)))
  have hcompl1 : muOrig {ω | InInf (dualCfg (toBond ω)) (0, -1)}ᶜ = 1 := by
    rw [measure_compl hm_orig (measure_ne_top _ _), measure_univ, horig0, tsub_zero]
  exact le_antisymm prob_le_one (hcompl1 ▸ measure_mono hfin_sub)

end

end MO510770Proof

theorem OMA.solution : type_of% @OMA.S_mo_510770.main := MO510770Proof.main_proof
