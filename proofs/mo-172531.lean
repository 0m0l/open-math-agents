import OMAStatements.S_mo_172531
import Mathlib

namespace Mo172531Disproof

open OMA.S_mo_172531

/-!
## Counterexample: the thrice-punctured torus `Σ = T² \ {(0, 0), (0, 1/2), (1/2, 0)}`

Take the closed connected oriented 2-torus `S = T² = (ℝ/ℤ) × (ℝ/ℤ)` with its standard smooth
oriented translation atlas `t2Atlas` and the finite nonempty 3-point puncture set
`P3 = {(0, 0), (0, 1/2), (1/2, 0)}` (Euler characteristic `χ(Σ) = -3 < 0`).

* Let `ι₁(x, y) = (-x, -y)` be the hyperelliptic involution: smooth, orientation-preserving
  (`det(-I₂) = 1 > 0`), fixing every point of `P3`, with `ι₁² = id`. Thus `F₁ = ⟨[ι₁]⟩ ≤ Mod(Σ)`
  is finite (of order 2).
* Choose a smooth even `ℤ`-periodic bump `β : ℝ → ℝ` with `β(x) = 1` for `|x| ≤ 1/16` and
  `β(x) = 0` for `x ∈ [1/8, 7/8]`. Define `g = [τ] ∈ Mod(Σ)` by the vertical push
  `τ(x, y) = (x, y + (1/2) β(x))`, which is smooth and orientation-preserving (`det = 1 > 0`),
  swaps `(0, 0) ↔ (0, 1/2)`, and fixes `(1/2, 0)`.
* Let `F₂ = g F₁ g⁻¹` and `F = F₁ ⊔ F₂ = ⟨F₁, F₂⟩ ≤ Mod(Σ)`.
  1. **Infinity of `F`**: the product `h = ι₁ ∘ τ ∘ ι₁ ∘ τ⁻¹` lies in `F` and satisfies
     `h(x, y) = (x, y - β(x))` (geometrically the bounding-pair multitwist separating
     `{(0, 0), (0, 1/2)}` from `{(1/2, 0)}`), so `h^k(x, y) = (x, y - k β(x))`. Lifting any
     isotopy `H : id ≃ h^k` on `T² \ P3` to the universal cover `ℝ²` of `T²`, the lifted terminal
     map takes the form `(x, y) ↦ (x + M, y - k β(x) + N)` for a constant `(M, N) ∈ ℤ²` (since
     `ℝ² \ q⁻¹(P3)` is path-connected) and avoids `q⁻¹(P3)`. Homotopy invariance of the winding
     number around `(0, 0)` (where `β = 1`) forces `(M, N - k) = (0, 0)`, hence `N = k`, while
     winding around `(1/2, 0)` (where `β = 0`) forces `(M, N) = (0, 0)`, hence `N = 0`, giving
     `k = 0`. Thus `[h]` has infinite order and `F` is infinite.
  2. **Absence of pseudo-Anosov elements in `F`**: the two disjoint vertical essential simple
     closed curves `γ₁(e^{2πi t}) = (1/4, t)` and `γ₂(e^{2πi t}) = (3/4, t)` are fixed pointwise
     by `τ`, while `ι₁` exchanges `γ₁` and `γ₂^rev` pointwise. Consequently every `φ ∈ F`
     satisfies `φ²([γ₁]) = [γ₁]`, so no element of `F` is pseudo-Anosov.
-/

/-! ### Section 1: General mapping class group structure on `MappingClassGroup A P` -/

lemma symm_image_eq {S : Type} [TopologicalSpace S] (f : S ≃ₜ S) {P : Set S} (hP : f '' P = P) :
    f.symm '' P = P := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [← hP] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    simpa using hz
  · intro hx
    refine ⟨f x, ?_, f.symm_apply_apply x⟩
    rw [← hP]
    exact ⟨x, hx, rfl⟩

lemma isOrientedDiffeo_refl {S : Type} [TopologicalSpace S]
    {A : Set (OpenPartialHomeomorph S (Fin 2 → ℝ))} (hA : IsOrientedSurfaceAtlas A) :
    IsOrientedDiffeo A (Homeomorph.refl S) :=
  fun e₁ he₁ e₂ he₂ => hA.2 e₁ he₁ e₂ he₂

lemma isOrientedDiffeo_comp {S : Type} [TopologicalSpace S]
    {A : Set (OpenPartialHomeomorph S (Fin 2 → ℝ))} (hA : IsOrientedSurfaceAtlas A)
    {f g : S ≃ₜ S} (hf : IsOrientedDiffeo A f) (hg : IsOrientedDiffeo A g) :
    IsOrientedDiffeo A (g.trans f) := by
  intro e₁ he₁ e₂ he₂
  let U : Set (Fin 2 → ℝ) :=
    e₁.symm ⁻¹' (e₁.source ∩ (g.trans f) ⁻¹' e₂.source) ∩ e₁.target
  have hU_open : IsOpen U :=
    by change IsOpen (_ ∩ _); rw [Set.inter_comm]; exact e₁.isOpen_inter_preimage_symm (e₁.open_source.inter (e₂.open_source.preimage (g.trans f).continuous))
  have hlocal : ∀ u ∈ U, ∃ W : Set (Fin 2 → ℝ), IsOpen W ∧ u ∈ W ∧ W ⊆ U ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (e₂ ∘ (g.trans f) ∘ e₁.symm) W ∧
      0 < LinearMap.det (fderiv ℝ (e₂ ∘ (g.trans f) ∘ e₁.symm) u).toLinearMap := by
    intro u hu
    obtain ⟨em, hem, hmem⟩ := hA.1 (g (e₁.symm u))
    let Ug : Set (Fin 2 → ℝ) := e₁.symm ⁻¹' (e₁.source ∩ g ⁻¹' em.source) ∩ e₁.target
    let Uf : Set (Fin 2 → ℝ) := em.symm ⁻¹' (em.source ∩ f ⁻¹' e₂.source) ∩ em.target
    have hUg_open : IsOpen Ug :=
      by change IsOpen (_ ∩ _); rw [Set.inter_comm]; exact e₁.isOpen_inter_preimage_symm (e₁.open_source.inter (em.open_source.preimage g.continuous))
    have hUf_open : IsOpen Uf :=
      by change IsOpen (_ ∩ _); rw [Set.inter_comm]; exact em.isOpen_inter_preimage_symm (em.open_source.inter (e₂.open_source.preimage f.continuous))
    let φg : (Fin 2 → ℝ) → (Fin 2 → ℝ) := em ∘ g ∘ e₁.symm
    let φf : (Fin 2 → ℝ) → (Fin 2 → ℝ) := e₂ ∘ f ∘ em.symm
    have hcg := hg e₁ he₁ em hem
    have hcf := hf em hem e₂ he₂
    have hu_Ug : u ∈ Ug := ⟨⟨hu.1.1, hmem⟩, hu.2⟩
    have hφgu_Uf : φg u ∈ Uf := by
      refine ⟨⟨?_, ?_⟩, em.map_source hmem⟩
      · change em.symm (em (g (e₁.symm u))) ∈ em.source; rw [em.left_inv hmem]; exact hmem
      · change f (em.symm (em (g (e₁.symm u)))) ∈ e₂.source
        rw [em.left_inv hmem]; exact hu.1.2
    let W : Set (Fin 2 → ℝ) := U ∩ (Ug ∩ φg ⁻¹' Uf)
    have hW_open : IsOpen W := hU_open.inter
      (hcg.1.continuousOn.isOpen_inter_preimage hUg_open hUf_open)
    have hu_W : u ∈ W := ⟨hu, hu_Ug, hφgu_Uf⟩
    have heq : Set.EqOn (φf ∘ φg) (e₂ ∘ (g.trans f) ∘ e₁.symm) W := by
      intro w hw
      have hgw : g (e₁.symm w) ∈ em.source := hw.2.1.1.2
      simp only [φf, φg, Function.comp_apply, Homeomorph.trans_apply, em.left_inv hgw]
    have hcdW : ContDiffOn ℝ (⊤ : ℕ∞) (e₂ ∘ (g.trans f) ∘ e₁.symm) W :=
      ((hcf.1.comp (hcg.1.mono (fun w hw => hw.2.1)) (fun w hw => hw.2.2)).congr heq.symm)
    have hd_g : DifferentiableAt ℝ φg u :=
      (hcg.1.differentiableOn (by simp)).differentiableAt (hUg_open.mem_nhds hu_Ug)
    have hd_f : DifferentiableAt ℝ φf (φg u) :=
      (hcf.1.differentiableOn (by simp)).differentiableAt (hUf_open.mem_nhds hφgu_Uf)
    have hfeq : fderiv ℝ (e₂ ∘ (g.trans f) ∘ e₁.symm) u = fderiv ℝ (φf ∘ φg) u :=
      Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hW_open.mem_nhds hu_W)
        (fun w hw => (heq hw).symm))
    have hdet : 0 < LinearMap.det (fderiv ℝ (e₂ ∘ (g.trans f) ∘ e₁.symm) u).toLinearMap := by
      rw [hfeq, fderiv_comp u hd_f hd_g]; change 0 < LinearMap.det ((fderiv ℝ φf (φg u)).toLinearMap.comp (fderiv ℝ φg u).toLinearMap); rw [LinearMap.det_comp]
      exact mul_pos (hcf.2 (φg u) hφgu_Uf) (hcg.2 u hu_Ug)
    exact ⟨W, hW_open, hu_W, Set.inter_subset_left, hcdW, hdet⟩
  refine ⟨fun u hu => ?_, fun u hu => (hlocal u hu).choose_spec.2.2.2.2⟩
  obtain ⟨W, hW_open, huW, hWU, hcdW, _⟩ := hlocal u hu
  exact ((hcdW u huW).contDiffAt (hW_open.mem_nhds huW)).contDiffWithinAt

def pdOne {S : Type} [TopologicalSpace S] {A : Set (OpenPartialHomeomorph S (Fin 2 → ℝ))}
    (hA : IsOrientedSurfaceAtlas A) (P : Set S) : PunctureDiffeo A P :=
  ⟨Homeomorph.refl S, isOrientedDiffeo_refl hA, isOrientedDiffeo_refl hA, Set.image_id P⟩

def pdMul {S : Type} [TopologicalSpace S] {A : Set (OpenPartialHomeomorph S (Fin 2 → ℝ))}
    (hA : IsOrientedSurfaceAtlas A) {P : Set S}
    (f g : PunctureDiffeo A P) : PunctureDiffeo A P :=
  ⟨g.1.trans f.1,
   isOrientedDiffeo_comp hA f.2.1 g.2.1,
   by change IsOrientedDiffeo A (f.1.symm.trans g.1.symm); exact isOrientedDiffeo_comp hA g.2.2.1 f.2.2.1,
   by change (f.1 ∘ g.1) '' P = P; rw [Set.image_comp, g.2.2.2, f.2.2.2]⟩

def pdInv {S : Type} [TopologicalSpace S] {A : Set (OpenPartialHomeomorph S (Fin 2 → ℝ))}
    {P : Set S} (f : PunctureDiffeo A P) : PunctureDiffeo A P :=
  ⟨f.1.symm, f.2.2.1, f.2.1, symm_image_eq f.1 f.2.2.2⟩

lemma pdMul_isotopic {S : Type} [TopologicalSpace S]
    {A : Set (OpenPartialHomeomorph S (Fin 2 → ℝ))} (hA : IsOrientedSurfaceAtlas A) {P : Set S}
    {f₁ f₂ g₁ g₂ : PunctureDiffeo A P}
    (hf : (isotopySetoid A P).r f₁ f₂) (hg : (isotopySetoid A P).r g₁ g₂) :
    (isotopySetoid A P).r (pdMul hA f₁ g₁) (pdMul hA f₂ g₂) := by
  obtain ⟨Hf, hHf, hhf, hf0, hf1⟩ := hf
  obtain ⟨Hg, hHg, hhg, hg0, hg1⟩ := hg
  refine ⟨fun p => Hf (p.1, Hg p), hHf.comp (continuous_fst.prodMk hHg),
    fun t ht => ?_, fun x => ?_, fun x => ?_⟩
  · obtain ⟨ef, hef⟩ := hhf t ht
    obtain ⟨eg, heg⟩ := hhg t ht
    exact ⟨eg.trans ef, fun x => (hef (Hg (t, x))).trans (congrArg ef (heg x))⟩
  · dsimp only; rw [hg0, hf0]; rfl
  · dsimp only; rw [hg1, hf1]; rfl

noncomputable abbrev mcgGroup {S : Type} [TopologicalSpace S]
    {A : Set (OpenPartialHomeomorph S (Fin 2 → ℝ))} (hA : IsOrientedSurfaceAtlas A)
    (P : Set S) : Group (MappingClassGroup A P) where
  one := Quotient.mk (isotopySetoid A P) (pdOne hA P)
  mul := Quotient.lift₂
    (fun f g => Quotient.mk (isotopySetoid A P) (pdMul hA f g))
    (fun _ _ _ _ hf hg => Quotient.sound (pdMul_isotopic hA hf hg))
  inv := Quotient.lift
    (fun f => Quotient.mk (isotopySetoid A P) (pdInv f))
    (fun f₁ f₂ hf => by
      have h1 : (isotopySetoid A P).r (pdMul hA (pdInv f₁) (pdMul hA f₁ (pdInv f₂)))
          (pdMul hA (pdInv f₁) (pdMul hA f₂ (pdInv f₂))) :=
        pdMul_isotopic hA ((isotopySetoid A P).refl _)
          (pdMul_isotopic hA hf ((isotopySetoid A P).refl _))
      have hL : (isotopySetoid A P).r (pdInv f₂)
          (pdMul hA (pdInv f₁) (pdMul hA f₁ (pdInv f₂))) := by
        have hr := (isotopySetoid A P).refl (pdInv f₂)
        obtain ⟨H, hH, hh, h0, h1'⟩ := hr
        exact ⟨H, hH, hh, h0, fun x => (h1' x).trans (Subtype.ext (f₁.1.symm_apply_apply _).symm)⟩
      have hR : (isotopySetoid A P).r (pdMul hA (pdInv f₁) (pdMul hA f₂ (pdInv f₂)))
          (pdInv f₁) := by
        have hr := (isotopySetoid A P).refl (pdInv f₁)
        obtain ⟨H, hH, hh, h0, h1'⟩ := hr
        refine ⟨H, hH, hh, fun x => (h0 x).trans (Subtype.ext ?_), h1'⟩
        simp [pdMul, pdInv, restrictToPunctured]
      exact Quotient.sound ((isotopySetoid A P).symm
        ((isotopySetoid A P).trans hL ((isotopySetoid A P).trans h1 hR))))
  mul_assoc a b c := by
    induction a using Quotient.ind with | _ fa =>
    induction b using Quotient.ind with | _ fb =>
    induction c using Quotient.ind with | _ fc =>
    exact Quotient.sound ((isotopySetoid A P).refl _)
  one_mul a := by
    induction a using Quotient.ind with | _ fa =>
    exact Quotient.sound ((isotopySetoid A P).refl _)
  mul_one a := by
    induction a using Quotient.ind with | _ fa =>
    exact Quotient.sound ((isotopySetoid A P).refl _)
  inv_mul_cancel a := by
    induction a using Quotient.ind with | _ fa =>
    apply Quotient.sound
    obtain ⟨H, hH, hh, h0, h1⟩ := (isotopySetoid A P).refl (pdOne hA P)
    refine ⟨H, hH, hh, fun x => (h0 x).trans (Subtype.ext ?_), h1⟩
    simp [pdMul, pdInv, pdOne, restrictToPunctured]

lemma isMappingClassGroupMul_mcgGroup {S : Type} [TopologicalSpace S]
    {A : Set (OpenPartialHomeomorph S (Fin 2 → ℝ))} (hA : IsOrientedSurfaceAtlas A)
    (P : Set S) : IsMappingClassGroupMul A P (mcgGroup hA P) := by
  refine ⟨fun f hf => Quotient.sound ?_, fun f₁ f₂ f₁₂ h => Quotient.sound ?_⟩
  · obtain ⟨H, hH, hh, h0, h1⟩ := (isotopySetoid A P).refl (pdOne hA P)
    exact ⟨H, hH, hh, fun x => (h0 x).trans (Subtype.ext (hf x.1).symm), h1⟩
  · obtain ⟨H, hH, hh, h0, h1⟩ := (isotopySetoid A P).refl (pdMul hA f₁ f₂)
    exact ⟨H, hH, hh, fun x => (h0 x).trans (Subtype.ext (h x.1).symm), h1⟩

/-! ### Section 2: Free homotopy helpers and the thrice-punctured torus `(T2, P3)` -/

lemma freeHomotopic_refl {X : Type} [TopologicalSpace X] (γ : UnitCircle → X)
    (hγ : Continuous γ) : FreeHomotopic γ γ :=
  ⟨fun p => γ p.2, hγ.comp continuous_snd, fun _ => rfl, fun _ => rfl⟩

lemma freeHomotopic_symm {X : Type} [TopologicalSpace X] {γ₁ γ₂ : UnitCircle → X}
    (h : FreeHomotopic γ₁ γ₂) : FreeHomotopic γ₂ γ₁ := by
  obtain ⟨H, hH, h0, h1⟩ := h
  exact ⟨fun p => H (1 - p.1, p.2),
    hH.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd),
    fun z => by simpa using h1 z, fun z => by simpa using h0 z⟩

lemma freeHomotopic_trans {X : Type} [TopologicalSpace X] {γ₁ γ₂ γ₃ : UnitCircle → X}
    (h₁ : FreeHomotopic γ₁ γ₂) (h₂ : FreeHomotopic γ₂ γ₃) : FreeHomotopic γ₁ γ₃ := by
  obtain ⟨H₁, hH₁, h₁0, h₁1⟩ := h₁
  obtain ⟨H₂, hH₂, h₂0, h₂1⟩ := h₂
  let c1 : ℝ → ℝ := fun t => min (2 * t) 1
  let c2 : ℝ → ℝ := fun t => max (2 * t - 1) 0
  refine ⟨fun p => if p.1 ≤ 2⁻¹ then H₁ (c1 p.1, p.2) else H₂ (c2 p.1, p.2),
    Continuous.if_le
      (hH₁.comp (((continuous_const.mul continuous_fst).min continuous_const).prodMk continuous_snd))
      (hH₂.comp ((((continuous_const.mul continuous_fst).sub continuous_const).max
        continuous_const).prodMk continuous_snd))
      continuous_fst continuous_const (fun p hp => by
        have h1 : c1 p.1 = 1 := by simp [c1, hp]
        have h2 : c2 p.1 = 0 := by simp [c2, hp]
        rw [h1, h2, h₁1, h₂0]),
    fun z => by norm_num [c1, h₁0],
    fun z => by norm_num [c2, h₂1]⟩

lemma freeHomotopic_of_isotopic {S : Type} [TopologicalSpace S]
    {A : Set (OpenPartialHomeomorph S (Fin 2 → ℝ))} {P : Set S}
    {f₁ f₂ : PunctureDiffeo A P} (h : (isotopySetoid A P).r f₁ f₂)
    {γ : UnitCircle → PuncturedSurface S P} (hγ : Continuous γ) :
    FreeHomotopic (restrictToPunctured f₁.1 f₁.2.2.2 ∘ γ)
      (restrictToPunctured f₂.1 f₂.2.2.2 ∘ γ) := by
  obtain ⟨H, hH, _, h0, h1⟩ := h
  exact ⟨fun p => H (p.1, γ p.2), hH.comp (continuous_fst.prodMk (hγ.comp continuous_snd)),
    fun z => h0 (γ z), fun z => h1 (γ z)⟩

lemma freeHomotopic_comp {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {g : X → Y} (hg : Continuous g) {γ₁ γ₂ : UnitCircle → X}
    (h : FreeHomotopic γ₁ γ₂) : FreeHomotopic (g ∘ γ₁) (g ∘ γ₂) := by
  obtain ⟨H, hH, h0, h1⟩ := h
  exact ⟨g ∘ H, hg.comp hH, fun z => congrArg g (h0 z), fun z => congrArg g (h1 z)⟩

abbrev S1 : Type := AddCircle (1 : ℝ)
abbrev T2 : Type := S1 × S1

lemma s1_coe_eq_iff {a b : ℝ} : (a : S1) = (b : S1) ↔ ∃ n : ℤ, a - b = (n : ℝ) := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨n, hn⟩; exact ⟨-n, by simp only [zsmul_eq_mul, mul_one] at hn; push_cast; linarith⟩
  · rintro ⟨n, hn⟩; exact ⟨-n, by simp only [zsmul_eq_mul, mul_one]; push_cast; linarith⟩

lemma s1_injOn_small {c : ℝ} :
    Set.InjOn (fun u : ℝ => ((c + u : ℝ) : S1)) (Set.Ioo (-(4⁻¹ : ℝ)) 4⁻¹) := by
  intro u hu v hv huv
  obtain ⟨n, hn⟩ := s1_coe_eq_iff.mp huv
  have hlt : |(n : ℝ)| < 1 := by
    rw [← hn, abs_lt]; constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
  have hn0 : n = 0 := by
    have h1 := abs_lt.mp (show |n| < 1 by exact_mod_cast hlt); omega
  have : (n : ℝ) = 0 := by simp [hn0]
  linarith

/-- Open square `(-1/4, 1/4)² ⊆ ℝ²`. -/
def openSq : Set (Fin 2 → ℝ) :=
  {u | u 0 ∈ Set.Ioo (-(4⁻¹ : ℝ)) 4⁻¹ ∧ u 1 ∈ Set.Ioo (-(4⁻¹ : ℝ)) 4⁻¹}

lemma isOpen_openSq : IsOpen openSq :=
  (isOpen_Ioo.preimage (continuous_apply 0)).inter (isOpen_Ioo.preimage (continuous_apply 1))

lemma s1_isOpenMap_coe : IsOpenMap ((↑) : ℝ → S1) :=
  (AddCircle.isCoveringMap_coe (1 : ℝ)).isOpenMap

/-- Oriented translation chart on `T2` centered at `c : Fin 2 → ℝ`. -/
noncomputable def t2Chart (c : Fin 2 → ℝ) : OpenPartialHomeomorph T2 (Fin 2 → ℝ) := by
  let φ : (Fin 2 → ℝ) → T2 := fun u => (((c 0 + u 0 : ℝ) : S1), ((c 1 + u 1 : ℝ) : S1))
  have hφ_cont : Continuous φ :=
    (continuous_quotient_mk'.comp (continuous_const.add (continuous_apply 0))).prodMk
      (continuous_quotient_mk'.comp (continuous_const.add (continuous_apply 1)))
  have hφ_open : ∀ W ⊆ openSq, IsOpen W → IsOpen (φ '' W) := by
    -- `φ` is a product of two open maps!
    have hop : IsOpenMap φ := by
      have h1 : IsOpenMap (fun t : ℝ => ((c 0 + t : ℝ) : S1)) :=
        s1_isOpenMap_coe.comp (Homeomorph.addLeft (c 0)).isOpenMap
      have h2 : IsOpenMap (fun t : ℝ => ((c 1 + t : ℝ) : S1)) :=
        s1_isOpenMap_coe.comp (Homeomorph.addLeft (c 1)).isOpenMap
      let e : (Fin 2 → ℝ) ≃ₜ ℝ × ℝ :=
        { toFun := fun u => (u 0, u 1)
          invFun := fun p => ![p.1, p.2]
          left_inv := fun u => by ext i; fin_cases i <;> rfl
          right_inv := fun p => rfl
          continuous_toFun := (continuous_apply 0).prodMk (continuous_apply 1)
          continuous_invFun := continuous_pi fun i => by
            fin_cases i
            · exact continuous_fst
            · exact continuous_snd }
      have hfeq : φ = Prod.map (fun t : ℝ => ((c 0 + t : ℝ) : S1))
          (fun t : ℝ => ((c 1 + t : ℝ) : S1)) ∘ e := by ext u <;> rfl
      rw [hfeq]
      exact (h1.prodMap h2).comp e.isOpenMap
    exact fun W _ hW => hop W hW
  have hφ_inj : Set.InjOn φ openSq := by
    intro u hu v hv huv
    ext i; fin_cases i
    · exact s1_injOn_small hu.1 hv.1 (congrArg Prod.fst huv)
    · exact s1_injOn_small hu.2 hv.2 (congrArg Prod.snd huv)
  classical
  let V : Set T2 := φ '' openSq
  let inv : T2 → (Fin 2 → ℝ) := fun x =>
    if hx : x ∈ V then hx.choose else 0
  have hinv_spec : ∀ u ∈ openSq, inv (φ u) = u := by
    intro u hu
    have hmem : φ u ∈ V := ⟨u, hu, rfl⟩
    dsimp only [inv]; rw [dif_pos hmem]
    exact hφ_inj hmem.choose_spec.1 hu hmem.choose_spec.2
  refine
    { toFun := inv
      invFun := φ
      source := V
      target := openSq
      map_source' := fun x hx => by
        dsimp only [inv]; rw [dif_pos hx]; exact hx.choose_spec.1
      map_target' := fun u hu => ⟨u, hu, rfl⟩
      left_inv' := fun x hx => by
        dsimp only [inv]; rw [dif_pos hx]; exact hx.choose_spec.2
      right_inv' := hinv_spec
      open_source := hφ_open openSq Set.Subset.rfl isOpen_openSq
      open_target := isOpen_openSq
      continuousOn_toFun := by
        rw [continuousOn_open_iff (hφ_open openSq Set.Subset.rfl isOpen_openSq)]
        intro W hW
        have heq : V ∩ inv ⁻¹' W = φ '' (openSq ∩ W) := by
          ext x; constructor
          · rintro ⟨hx, hxW⟩
            obtain ⟨u, hu, rfl⟩ := hx
            change inv (φ u) ∈ W at hxW; rw [hinv_spec u hu] at hxW
            exact ⟨u, ⟨hu, hxW⟩, rfl⟩
          · rintro ⟨u, ⟨hu, huW⟩, rfl⟩
            exact ⟨⟨u, hu, rfl⟩, by simpa [hinv_spec u hu] using huW⟩
        rw [heq]
        exact hφ_open _ Set.inter_subset_left (isOpen_openSq.inter hW)
      continuousOn_invFun := hφ_cont.continuousOn }

def t2Atlas : Set (OpenPartialHomeomorph T2 (Fin 2 → ℝ)) :=
  Set.range t2Chart

/-- Local lift relation: if `(g₀ u : S1) = (c₂ 0 + (e₂ (F u)) 0 : S1)` and
`(g₁ u : S1) = (c₂ 1 + (e₂ (F u)) 1 : S1)` on a neighborhood of `u₀`, then `e₂ ∘ F` agrees locally
with `u ↦ ![g₀ u - c₂ 0 - n₀, g₁ u - c₂ 1 - n₁]` for constants `n₀, n₁ : ℤ`. -/
lemma chart_local_eq {c₁ c₂ : Fin 2 → ℝ} {f : T2 → T2}
    (g : Fin 2 → (Fin 2 → ℝ) → ℝ) (hg : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (g i))
    (hf_lift : ∀ u : Fin 2 → ℝ,
      f ((t2Chart c₁).symm u) = (((g 0 u : ℝ) : S1), ((g 1 u : ℝ) : S1)))
    {u₀ : Fin 2 → ℝ}
    (hu₀ : u₀ ∈ (t2Chart c₁).symm ⁻¹' ((t2Chart c₁).source ∩ f ⁻¹' (t2Chart c₂).source) ∩
      (t2Chart c₁).target) :
    ∃ (n : Fin 2 → ℤ) (W : Set (Fin 2 → ℝ)),
      IsOpen W ∧ u₀ ∈ W ∧
      ∀ w ∈ W, (t2Chart c₂) (f ((t2Chart c₁).symm w)) =
        fun i => g i w - c₂ i - (n i : ℝ) := by
  let U : Set (Fin 2 → ℝ) :=
    (t2Chart c₁).symm ⁻¹' ((t2Chart c₁).source ∩ f ⁻¹' (t2Chart c₂).source) ∩
      (t2Chart c₁).target
  have hf_cont : Continuous (f ∘ (t2Chart c₁).symm) := by
    have : f ∘ (t2Chart c₁).symm = fun u => (((g 0 u : ℝ) : S1), ((g 1 u : ℝ) : S1)) :=
      funext hf_lift
    rw [this]
    exact (continuous_quotient_mk'.comp (hg 0).continuous).prodMk
      (continuous_quotient_mk'.comp (hg 1).continuous)
  let ψ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun w => (t2Chart c₂) (f ((t2Chart c₁).symm w))
  have hU_open : IsOpen U := by
    have h1 : IsOpen ((t2Chart c₁).target ∩ (t2Chart c₁).symm ⁻¹' (t2Chart c₁).source) :=
      (t2Chart c₁).isOpen_inter_preimage_symm (t2Chart c₁).open_source
    have h2 : IsOpen ((f ∘ (t2Chart c₁).symm) ⁻¹' (t2Chart c₂).source) :=
      (t2Chart c₂).open_source.preimage hf_cont
    convert h1.inter h2 using 1
    ext w; simp only [U, Set.mem_inter_iff, Set.mem_preimage, Function.comp_apply]; tauto
  have hu₀_U : u₀ ∈ U := hu₀
  have hfu₀ : f ((t2Chart c₁).symm u₀) ∈ (t2Chart c₂).source := hu₀.1.2
  have hψ_cont : ContinuousAt ψ u₀ :=
    ContinuousAt.comp ((t2Chart c₂).continuousAt hfu₀) hf_cont.continuousAt
  have hrel : ∀ w ∈ U, ∀ i : Fin 2, ∃ n : ℤ, g i w - c₂ i - ψ w i = (n : ℝ) := by
    intro w hw i
    have hfw : f ((t2Chart c₁).symm w) ∈ (t2Chart c₂).source := hw.1.2
    have hleft := (t2Chart c₂).left_inv hfw
    have heq : ((t2Chart c₂).symm (ψ w)) = (((g 0 w : ℝ) : S1), ((g 1 w : ℝ) : S1)) :=
      hleft.trans (hf_lift w)
    have heq0 : ((g 0 w : ℝ) : S1) = ((c₂ 0 + ψ w 0 : ℝ) : S1) := (congrArg Prod.fst heq).symm
    have heq1 : ((g 1 w : ℝ) : S1) = ((c₂ 1 + ψ w 1 : ℝ) : S1) := (congrArg Prod.snd heq).symm
    fin_cases i
    · obtain ⟨n, hn⟩ := s1_coe_eq_iff.mp heq0
      exact ⟨n, show g 0 w - c₂ 0 - ψ w 0 = (n : ℝ) by linarith⟩
    · obtain ⟨n, hn⟩ := s1_coe_eq_iff.mp heq1
      exact ⟨n, show g 1 w - c₂ 1 - ψ w 1 = (n : ℝ) by linarith⟩
  obtain ⟨n₀, hn₀⟩ := hrel u₀ hu₀_U 0
  obtain ⟨n₁, hn₁⟩ := hrel u₀ hu₀_U 1
  let n : Fin 2 → ℤ := ![n₀, n₁]
  have hn_u₀ : ∀ i : Fin 2, g i u₀ - c₂ i - ψ u₀ i = (n i : ℝ) := by
    intro i; fin_cases i
    · exact hn₀
    · exact hn₁
  let δ : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i w => g i w - c₂ i - ψ w i
  have hδ_cont : ∀ i : Fin 2, ContinuousAt (δ i) u₀ := fun i =>
    (((hg i).continuous.continuousAt.sub continuousAt_const).sub
      ((continuous_apply i).continuousAt.comp hψ_cont))
  have hev : ∀ᶠ w in nhds u₀, w ∈ U ∧ ∀ i : Fin 2, |δ i w - (n i : ℝ)| < 1 := by
    refine Filter.Eventually.and (hU_open.mem_nhds hu₀_U) (Filter.eventually_all.mpr fun i => ?_)
    have h0 : ContinuousAt (fun w => |δ i w - (n i : ℝ)|) u₀ :=
      ((hδ_cont i).sub continuousAt_const).abs
    have hv : |δ i u₀ - (n i : ℝ)| < 1 := by simp [δ, hn_u₀ i]
    exact h0.eventually (gt_mem_nhds hv)
  obtain ⟨W, hW_sub, hW_open, hu₀_W⟩ := mem_nhds_iff.mp hev
  refine ⟨n, W, hW_open, hu₀_W, fun w hw => funext fun i => ?_⟩
  obtain ⟨hwU, hlt⟩ := hW_sub hw
  obtain ⟨m, hm⟩ := hrel w hwU i
  have hmn : |((m : ℝ) - (n i : ℝ))| < 1 := by
    have : δ i w = (m : ℝ) := hm
    simpa [this] using hlt i
  have hmeq : m = n i := by
    have h1 := abs_lt.mp (show |m - n i| < 1 by exact_mod_cast hmn); omega
  have : g i w - c₂ i - ψ w i = (n i : ℝ) := by rw [← hmeq]; exact hm
  linarith

lemma isOrientedDiffeo_of_lift (f : T2 ≃ₜ T2)
    (G : Fin 2 → (Fin 2 → ℝ) → ℝ) (hG : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (G i))
    (hf : ∀ x y : ℝ, f ((x : S1), (y : S1)) = (((G 0 ![x, y] : ℝ) : S1), ((G 1 ![x, y] : ℝ) : S1)))
    (hdet : ∀ v : Fin 2 → ℝ,
      0 < LinearMap.det (fderiv ℝ (fun v : Fin 2 → ℝ => (fun i => G i v)) v).toLinearMap) :
    IsOrientedDiffeo t2Atlas f := by
  rintro _ ⟨c₁, rfl⟩ _ ⟨c₂, rfl⟩
  let g : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i u => G i (c₁ + u)
  have hg : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (g i) := fun i =>
    (hG i).comp (contDiff_const.add contDiff_id)
  have hf_lift : ∀ u : Fin 2 → ℝ,
      f ((t2Chart c₁).symm u) = (((g 0 u : ℝ) : S1), ((g 1 u : ℝ) : S1)) := by
    intro u
    change f (((c₁ 0 + u 0 : ℝ) : S1), ((c₁ 1 + u 1 : ℝ) : S1)) = _
    rw [hf]
    have hcu : ![c₁ 0 + u 0, c₁ 1 + u 1] = c₁ + u := by ext i; fin_cases i <;> rfl
    simp [g, hcu]
  refine ⟨fun u₀ hu₀ => ?_, fun u₀ hu₀ => ?_⟩
  · obtain ⟨n, W, hW_open, hu₀_W, hW_eq⟩ := chart_local_eq g hg hf_lift hu₀
    have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun w : Fin 2 → ℝ => fun i : Fin 2 => g i w - c₂ i - (n i : ℝ)) :=
      contDiff_pi.mpr fun i => ((hg i).sub contDiff_const).sub contDiff_const
    exact (hsm.contDiffAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem (hW_open.mem_nhds hu₀_W) hW_eq)).contDiffWithinAt
  · obtain ⟨n, W, hW_open, hu₀_W, hW_eq⟩ := chart_local_eq g hg hf_lift hu₀
    let Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun v i => G i v
    have hΦ_diff : Differentiable ℝ Φ :=
      (contDiff_pi.mpr hG).differentiable (by simp)
    have hfeq : fderiv ℝ (t2Chart c₂ ∘ f ∘ (t2Chart c₁).symm) u₀ =
        fderiv ℝ (fun w : Fin 2 → ℝ => Φ (c₁ + w) - fun i => c₂ i + (n i : ℝ)) u₀ :=
      Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hW_open.mem_nhds hu₀_W)
        (fun w hw => (hW_eq w hw).trans (funext fun i => by simp [Φ, g]; ring)))
    have hsub : fderiv ℝ (fun w : Fin 2 → ℝ => Φ (c₁ + w) - fun i => c₂ i + (n i : ℝ)) u₀ =
        fderiv ℝ Φ (c₁ + u₀) := by
      have hd1 : HasFDerivAt (fun w : Fin 2 → ℝ => c₁ + w) (ContinuousLinearMap.id ℝ _) u₀ := by
        exact (hasFDerivAt_id u₀).const_add c₁
      have hd2 : HasFDerivAt (fun w : Fin 2 → ℝ => Φ (c₁ + w)) (fderiv ℝ Φ (c₁ + u₀)) u₀ := by
        simpa using ((hΦ_diff (c₁ + u₀)).hasFDerivAt.comp u₀ hd1)
      exact (hd2.sub_const _).fderiv
    rw [hfeq, hsub]
    exact hdet (c₁ + u₀)

lemma det_fin2_fderiv {Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {v : Fin 2 → ℝ}
    {a b c d : ℝ}
    (h0 : HasFDerivAt (fun w => Φ w 0)
      (a • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) +
       b • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)) v)
    (h1 : HasFDerivAt (fun w => Φ w 1)
      (c • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) +
       d • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)) v) :
    LinearMap.det (fderiv ℝ Φ v).toLinearMap = a * d - b * c := by
  let L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    ContinuousLinearMap.pi fun i =>
      if i = 0 then
        a • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) +
        b • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)
      else
        c • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) +
        d • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)
  have hΦ : HasFDerivAt Φ L v := hasFDerivAt_pi.mpr fun i => by
    fin_cases i
    · simpa [L] using h0
    · simpa [L] using h1
  rw [hΦ.fderiv, ← LinearMap.det_toMatrix' L.toLinearMap]
  have hM : LinearMap.toMatrix' L.toLinearMap = !![a, b; c, d] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [L, LinearMap.toMatrix'_apply, Pi.single_eq_same, Pi.single_eq_of_ne]
  rw [hM, Matrix.det_fin_two]; simp

lemma isOrientedSurfaceAtlas_t2 : IsOrientedSurfaceAtlas t2Atlas := by
  refine ⟨fun x => ?_, ?_⟩
  · rcases x with ⟨x1, x2⟩
    induction x1 using QuotientAddGroup.induction_on with | _ a =>
    induction x2 using QuotientAddGroup.induction_on with | _ b =>
    refine ⟨t2Chart ![a, b], ⟨![a, b], rfl⟩, 0, ⟨by norm_num, by norm_num⟩, ?_⟩
    apply Prod.ext <;> (change ((_ + (0 : ℝ) : ℝ) : S1) = _; simp)
  · have hid := isOrientedDiffeo_of_lift (Homeomorph.refl T2) (fun i v => v i)
      (fun i => contDiff_apply ℝ ℝ i)
      (fun x y => rfl)
      (fun v => by
        have hd := det_fin2_fderiv (Φ := fun w : Fin 2 → ℝ => w) (v := v)
          (a := 1) (b := 0) (c := 0) (d := 1)
          (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (0 : Fin 2)).hasFDerivAt (x := v)).congr_fderiv (by ext w; simp))
          (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (1 : Fin 2)).hasFDerivAt (x := v)).congr_fderiv (by ext w; simp))
        rw [hd]; norm_num)
    exact fun e₁ he₁ e₂ he₂ => hid e₁ he₁ e₂ he₂

/-! ### Section 3: The 3 punctures `P3`, the involution `ι₁`, and the smooth half-push `τ` -/

def p00 : T2 := ((0 : S1), (0 : S1))
noncomputable def p0h : T2 := ((0 : S1), (((2⁻¹ : ℝ) : ℝ) : S1))
noncomputable def ph0 : T2 := ((((2⁻¹ : ℝ) : ℝ) : S1), (0 : S1))

noncomputable def P3 : Set T2 := {p00, p0h, ph0}

lemma p3_finite : P3.Finite :=
  ((Set.finite_singleton p00).insert p0h).insert ph0 |> fun _ => by
    simp [P3]

lemma p3_nonempty : P3.Nonempty := ⟨p00, Set.mem_insert _ _⟩

lemma s1_half_neg : -(((2⁻¹ : ℝ) : S1)) = ((2⁻¹ : ℝ) : S1) := by
  change ((-(2⁻¹ : ℝ) : ℝ) : S1) = ((2⁻¹ : ℝ) : S1)
  exact s1_coe_eq_iff.mpr ⟨-1, by norm_num⟩

lemma s1_half_add_half : ((2⁻¹ : ℝ) : S1) + ((2⁻¹ : ℝ) : S1) = (0 : S1) := by
  rw [← QuotientAddGroup.mk_add]
  exact s1_coe_eq_iff.mpr ⟨1, by norm_num⟩

lemma s1_quarter_ne_zero : ((4⁻¹ : ℝ) : S1) ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := s1_coe_eq_iff.mp h
  have h1 : (n : ℝ) = 4⁻¹ := by simpa using hn.symm
  have h2 : (4 * n : ℤ) = 1 := by exact_mod_cast (by linarith : (4 : ℝ) * n = 1)
  omega

lemma s1_quarter_ne_half : ((4⁻¹ : ℝ) : S1) ≠ ((2⁻¹ : ℝ) : S1) := by
  intro h
  obtain ⟨n, hn⟩ := s1_coe_eq_iff.mp h
  have h2 : (4 * n : ℤ) = -1 := by exact_mod_cast (by linarith : (4 : ℝ) * n = -1)
  omega

lemma s1_three_quarter_eq : ((3 / 4 : ℝ) : S1) = -((4⁻¹ : ℝ) : S1) := by
  change ((3 / 4 : ℝ) : S1) = ((-(4⁻¹ : ℝ) : ℝ) : S1)
  exact s1_coe_eq_iff.mpr ⟨1, by norm_num⟩

/-- Hyperelliptic involution `ι₁(x, y) = (-x, -y)` on `T2`. -/
def iotaHomeo : T2 ≃ₜ T2 where
  toFun x := (-x.1, -x.2)
  invFun x := (-x.1, -x.2)
  left_inv x := by simp
  right_inv x := by simp
  continuous_toFun := continuous_fst.neg.prodMk continuous_snd.neg
  continuous_invFun := continuous_fst.neg.prodMk continuous_snd.neg

lemma iota_oriented : IsOrientedDiffeo t2Atlas iotaHomeo :=
  isOrientedDiffeo_of_lift iotaHomeo (fun i v => -v i)
    (fun i => (contDiff_apply ℝ ℝ i).neg)
    (fun x y => rfl)
    (fun v => by
      have hd := det_fin2_fderiv (Φ := fun w : Fin 2 → ℝ => fun i => -w i) (v := v)
        (a := -1) (b := 0) (c := 0) (d := -1)
        ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (0 : Fin 2)).hasFDerivAt (x := v)).neg).congr_fderiv (by ext w; simp))
        ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (1 : Fin 2)).hasFDerivAt (x := v)).neg).congr_fderiv (by ext w; simp))
      rw [hd]; norm_num)

lemma iota_image_P3 : iotaHomeo '' P3 = P3 := by
  have hfix : ∀ p ∈ P3, iotaHomeo p = p := by
    rintro p (rfl | rfl | rfl) <;> simp [iotaHomeo, p00, p0h, ph0, s1_half_neg]
  ext p; constructor
  · rintro ⟨q, hq, rfl⟩; rwa [hfix q hq]
  · intro hp; exact ⟨p, hp, hfix p hp⟩

noncomputable def iotaPD : PunctureDiffeo t2Atlas P3 :=
  ⟨iotaHomeo, iota_oriented, iota_oriented, iota_image_P3⟩

/-- Base radial smooth bump on `ℝ` equal to `1` on `[-1/16, 1/16]` and `0` outside `(-1/8, 1/8)`. -/
noncomputable def baseBump : ContDiffBump (0 : ℝ) where
  rIn := 1 / 16
  rOut := 1 / 8
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

lemma baseBump_one {u : ℝ} (hu : |u| ≤ 1 / 16) : baseBump u = 1 :=
  baseBump.one_of_mem_closedBall (by rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact hu)

lemma baseBump_zero {u : ℝ} (hu : 1 / 8 ≤ |u|) : baseBump u = 0 :=
  baseBump.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact hu)

lemma baseBump_even (u : ℝ) : baseBump (-u) = baseBump u :=
  baseBump.neg u |> fun h => h

/-- Smooth even `1`-periodic bump `β : ℝ → ℝ` with `β = 1` on `[-1/16, 1/16]` and `β = 0` on
`[1/8, 7/8]`. -/
noncomputable def perBump (x : ℝ) : ℝ :=
  baseBump (x - (⌊x + 2⁻¹⌋ : ℝ))

lemma perBump_add_int (x : ℝ) (n : ℤ) : perBump (x + (n : ℝ)) = perBump x := by
  dsimp [perBump]
  have hf : ⌊x + (n : ℝ) + 2⁻¹⌋ = ⌊x + 2⁻¹⌋ + n := by
    rw [show x + (n : ℝ) + 2⁻¹ = (x + 2⁻¹) + (n : ℝ) by ring, Int.floor_add_intCast]
  rw [hf, Int.cast_add]; congr 1; ring

lemma perBump_eq_on_near_int {x : ℝ} (n : ℤ) (hx : |x - (n : ℝ)| < 2⁻¹) :
    perBump x = baseBump (x - (n : ℝ)) := by
  dsimp [perBump]
  have hf : ⌊x + 2⁻¹⌋ = n := by
    rw [Int.floor_eq_iff, abs_lt] at *
    exact ⟨by linarith, by linarith⟩
  rw [hf]

lemma perBump_zero_of_far {x : ℝ} (h : ∀ n : ℤ, 1 / 8 ≤ |x - (n : ℝ)|) :
    perBump x = 0 :=
  baseBump_zero (h ⌊x + 2⁻¹⌋)

lemma perBump_zero_on_Icc {x : ℝ} (h1 : 1 / 8 ≤ x) (h2 : x ≤ 7 / 8) : perBump x = 0 := by
  apply perBump_zero_of_far
  intro n
  by_cases hn0 : n ≤ 0
  · have : (n : ℝ) ≤ 0 := by exact_mod_cast hn0
    rw [abs_of_nonneg (by linarith)]; linarith
  · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    rw [abs_of_nonpos (by linarith)]; linarith

lemma perBump_one_near_zero {x : ℝ} (hx : |x| ≤ 1 / 16) : perBump x = 1 := by
  rw [perBump_eq_on_near_int 0 (by simpa using lt_of_le_of_lt hx (by norm_num))]
  simpa using baseBump_one hx

lemma perBump_even (x : ℝ) : perBump (-x) = perBump x := by
  let n : ℤ := ⌊x + 2⁻¹⌋
  have hlo : (n : ℝ) ≤ x + 2⁻¹ := Int.floor_le (x + 2⁻¹)
  have hhi : x + 2⁻¹ < (n : ℝ) + 1 := Int.lt_floor_add_one (x + 2⁻¹)
  by_cases hlt : |x - (n : ℝ)| < 3 / 8
  · have h1 : |x - (n : ℝ)| < 2⁻¹ := lt_trans hlt (by norm_num)
    have h2 : |-x - ((-n : ℤ) : ℝ)| < 2⁻¹ := by
      rw [Int.cast_neg, show -x - -(n : ℝ) = -(x - (n : ℝ)) by ring, abs_neg]; exact h1
    rw [perBump_eq_on_near_int n h1, perBump_eq_on_near_int (-n) h2, Int.cast_neg,
      show -x - -(n : ℝ) = -(x - (n : ℝ)) by ring, baseBump.neg]
  · have hge : 3 / 8 ≤ |x - (n : ℝ)| := le_of_not_gt hlt
    have hfar : ∀ m : ℤ, 1 / 8 ≤ |x - (m : ℝ)| := by
      intro m
      by_cases hm : m = n
      · subst hm; linarith
      · by_cases hmlt : m < n
        · have : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hmlt
          rw [abs_of_nonneg (by linarith)]; linarith
        · have : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr (by omega)
          rw [abs_of_nonpos (by linarith)]; linarith
    rw [perBump_zero_of_far hfar, perBump_zero_of_far]
    intro m
    have := hfar (-m)
    rwa [Int.cast_neg, show x - -(m : ℝ) = -(-x - (m : ℝ)) by ring, abs_neg] at this

lemma contDiff_perBump : ContDiff ℝ (⊤ : ℕ∞) perBump := by
  rw [contDiff_iff_contDiffAt]
  intro x₀
  let n : ℤ := ⌊x₀ + 2⁻¹⌋
  by_cases hlt : |x₀ - (n : ℝ)| < 3 / 8
  · have hbc : ContDiff ℝ (⊤ : ℕ∞) baseBump := baseBump.contDiff
    have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => baseBump (x - (n : ℝ))) :=
      hbc.comp (contDiff_id.sub contDiff_const)
    refine hsm.contDiffAt.congr_of_eventuallyEq ?_
    have hopen : IsOpen {x : ℝ | |x - (n : ℝ)| < 2⁻¹} :=
      isOpen_lt ((continuous_id.sub continuous_const).abs) continuous_const
    exact Filter.eventually_of_mem (hopen.mem_nhds (lt_trans hlt (by norm_num)))
      (fun x hx => perBump_eq_on_near_int n hx)
  · have hge : 3 / 8 ≤ |x₀ - (n : ℝ)| := le_of_not_gt hlt
    have hlo : (n : ℝ) ≤ x₀ + 2⁻¹ := Int.floor_le (x₀ + 2⁻¹)
    have hhi : x₀ + 2⁻¹ < (n : ℝ) + 1 := Int.lt_floor_add_one (x₀ + 2⁻¹)
    let U : Set ℝ := {x : ℝ | 1 / 4 < |x - (n : ℝ)| ∧ |x - (n : ℝ)| < 3 / 4}
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const (continuous_id.sub continuous_const).abs).inter
        (isOpen_lt (continuous_id.sub continuous_const).abs continuous_const)
    have hx₀_U : x₀ ∈ U := by
      refine ⟨by linarith, ?_⟩
      rw [abs_lt]; exact ⟨by linarith, by linarith⟩
    refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hU_open.mem_nhds hx₀_U) fun x hx => ?_)
    apply perBump_zero_of_far
    intro m
    have habs := abs_lt.mp hx.2
    by_cases hm : m = n
    · subst hm; linarith [hx.1]
    · by_cases hmlt : m < n
      · have : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hmlt
        rw [abs_of_nonneg (by linarith)]; linarith
      · have : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr (by omega)
        rw [abs_of_nonpos (by linarith)]; linarith

/-- Lift `perBump` to `S1 = AddCircle 1`. -/
noncomputable def s1Bump : S1 → ℝ :=
  Quotient.lift perBump fun a b hab => by
    have heq : (a : S1) = (b : S1) := Quotient.sound hab
    obtain ⟨n, hn⟩ := s1_coe_eq_iff.mp heq
    rw [show a = b + (n : ℝ) by linarith, perBump_add_int]

lemma s1Bump_coe (x : ℝ) : s1Bump (x : S1) = perBump x := rfl

lemma continuous_s1Bump : Continuous s1Bump :=
  contDiff_perBump.continuous.quotient_lift _

/-- Vertical shear homeomorphism `shear c (x, y) = (x, y + c * β(x))` on `T2`. -/
noncomputable def shearHomeo (c : ℝ) : T2 ≃ₜ T2 where
  toFun p := (p.1, p.2 + ((c * s1Bump p.1 : ℝ) : S1))
  invFun p := (p.1, p.2 - ((c * s1Bump p.1 : ℝ) : S1))
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := continuous_fst.prodMk
    (continuous_snd.add (continuous_quotient_mk'.comp
      (continuous_const.mul (continuous_s1Bump.comp continuous_fst))))
  continuous_invFun := continuous_fst.prodMk
    (continuous_snd.sub (continuous_quotient_mk'.comp
      (continuous_const.mul (continuous_s1Bump.comp continuous_fst))))

lemma shear_oriented (c : ℝ) : IsOrientedDiffeo t2Atlas (shearHomeo c) :=
  isOrientedDiffeo_of_lift (shearHomeo c)
    (fun i v => if i = 0 then v 0 else v 1 + c * perBump (v 0))
    (fun i => by
      fin_cases i
      · simpa using contDiff_apply ℝ ℝ (0 : Fin 2)
      · simpa using (contDiff_apply ℝ ℝ (1 : Fin 2)).add
          (contDiff_const.mul (contDiff_perBump.comp (contDiff_apply ℝ ℝ (0 : Fin 2)))))
    (fun x y => by simp [shearHomeo, s1Bump_coe, QuotientAddGroup.mk_add])
    (fun v => by
      have hpb : HasDerivAt perBump (deriv perBump (v 0)) (v 0) :=
        (contDiff_perBump.differentiable (by simp) (v 0)).hasDerivAt
      have hp0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).hasFDerivAt (x := v)
      have hp1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).hasFDerivAt (x := v)
      have hcomp : HasFDerivAt (fun w : Fin 2 → ℝ => c * perBump (w 0))
          ((c * deriv perBump (v 0)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (0 : Fin 2)) v := by
        have hc0 := (hpb.const_mul c).comp_hasFDerivAt v hp0
        refine hc0.congr_fderiv ?_
        ext w; simp
      have hd := det_fin2_fderiv
        (Φ := fun w : Fin 2 → ℝ => fun i : Fin 2 => if i = 0 then w 0 else w 1 + c * perBump (w 0))
        (v := v) (a := 1) (b := 0) (c := c * deriv perBump (v 0)) (d := 1)
        (hp0.congr_fderiv (by ext w; simp))
        ((hp1.add hcomp).congr_fderiv (by ext w; simp [add_comm]))
      rw [hd]; norm_num)

lemma tau_image_P3 : shearHomeo (2⁻¹) '' P3 = P3 := by
  have hb0 : perBump 0 = 1 := perBump_one_near_zero (by norm_num)
  have hbh : perBump (2⁻¹) = 0 := perBump_zero_on_Icc (by norm_num) (by norm_num)
  have h00 : shearHomeo (2⁻¹) p00 = p0h := by
    dsimp [shearHomeo, p00, p0h]; rw [zero_add, show (0 : S1) = ((0 : ℝ) : S1) from rfl, s1Bump_coe, hb0, mul_one]
  have h0h : shearHomeo (2⁻¹) p0h = p00 := by
    dsimp [shearHomeo, p00, p0h]; refine Prod.ext rfl ?_; change ((2⁻¹ : ℝ) : S1) + ((2⁻¹ * s1Bump ((0 : ℝ) : S1) : ℝ) : S1) = 0; rw [s1Bump_coe, hb0, mul_one, s1_half_add_half]
  have hh0 : shearHomeo (2⁻¹) ph0 = ph0 := by
    dsimp [shearHomeo, ph0]; rw [s1Bump_coe, hbh, mul_zero, show ((0 : ℝ) : S1) = 0 from rfl, add_zero]
  ext p; simp only [P3, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨q, rfl | rfl | rfl, rfl⟩
    · rw [h00]; exact Or.inr (Or.inl rfl)
    · rw [h0h]; exact Or.inl rfl
    · rw [hh0]; exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact ⟨p0h, Or.inr (Or.inl rfl), h0h⟩
    · exact ⟨p00, Or.inl rfl, h00⟩
    · exact ⟨ph0, Or.inr (Or.inr rfl), hh0⟩

noncomputable def tauPD : PunctureDiffeo t2Atlas P3 :=
  ⟨shearHomeo (2⁻¹), shear_oriented (2⁻¹),
   by
    have hsym : (shearHomeo (2⁻¹)).symm = shearHomeo (-(2⁻¹)) := by
      ext p <;> simp [shearHomeo, sub_eq_add_neg, ← QuotientAddGroup.mk_neg]
    rw [hsym]; exact shear_oriented (-(2⁻¹)),
   tau_image_P3⟩

lemma hShear_image_P3 (k : ℤ) : shearHomeo (-(k : ℝ)) '' P3 = P3 := by
  have hb0 : perBump 0 = 1 := perBump_one_near_zero (by norm_num)
  have hbh : perBump (2⁻¹) = 0 := perBump_zero_on_Icc (by norm_num) (by norm_num)
  have hkz : ((-(k : ℝ) : ℝ) : S1) = 0 := s1_coe_eq_iff.mpr ⟨-k, by simp⟩
  have hfix : ∀ p ∈ P3, shearHomeo (-(k : ℝ)) p = p := by
    rintro p (rfl | rfl | rfl)
    · dsimp [shearHomeo, p00]; rw [show (0 : S1) = ((0 : ℝ) : S1) from rfl, s1Bump_coe, hb0, mul_one, hkz, add_zero]
    · dsimp [shearHomeo, p0h]; rw [show (0 : S1) = ((0 : ℝ) : S1) from rfl, s1Bump_coe, hb0, mul_one, hkz, add_zero]
    · dsimp [shearHomeo, ph0]; rw [s1Bump_coe, hbh, mul_zero, show ((0 : ℝ) : S1) = 0 from rfl, add_zero]
  ext p; constructor
  · rintro ⟨q, hq, rfl⟩; rwa [hfix q hq]
  · intro hp; exact ⟨p, hp, hfix p hp⟩

noncomputable def hShearPD (k : ℤ) : PunctureDiffeo t2Atlas P3 :=
  ⟨shearHomeo (-(k : ℝ)), shear_oriented (-(k : ℝ)),
   by
    have hsym : (shearHomeo (-(k : ℝ))).symm = shearHomeo (k : ℝ) := by
      ext p <;> simp [shearHomeo, sub_eq_add_neg, ← QuotientAddGroup.mk_neg]
    rw [hsym]; exact shear_oriented (k : ℝ),
   hShear_image_P3 k⟩

/-! ### Section 4: Essential vertical curves `γ₁, γ₂` and absence of pseudo-Anosov elements -/

noncomputable def s1EquivCircle : S1 ≃ₜ UnitCircle :=
  (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 by norm_num)).trans
    { toFun := fun z : Circle => (⟨(z : ℂ), mem_sphere_zero_iff_norm.mpr (Circle.norm_coe z)⟩ : UnitCircle)
      invFun := fun z : UnitCircle => (⟨z.1, z.2⟩ : Circle)
      left_inv := fun _ => by ext; rfl
      right_inv := fun _ => by ext; rfl
      continuous_toFun := by fun_prop
      continuous_invFun := Continuous.subtype_mk continuous_subtype_val _ }

lemma s1EquivCircle_coe (t : ℝ) :
    (s1EquivCircle (t : S1)).1 = Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) := by
  have h : (s1EquivCircle (t : S1)).1 =
      ((AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 by norm_num) (t : S1) : Circle) : ℂ) := rfl
  rw [h, AddCircle.homeomorphCircle_apply, AddCircle.toCircle, Function.Periodic.lift_coe,
    Circle.coe_exp]
  congr 1; push_cast; ring

lemma s1Bump_neg (x : S1) : s1Bump (-x) = s1Bump x := by
  induction x using QuotientAddGroup.induction_on with | _ a =>
  exact perBump_even a

lemma s1EquivCircle_neg (x : S1) :
    (s1EquivCircle (-x)).1 = starRingEnd ℂ (s1EquivCircle x).1 := by
  induction x using QuotientAddGroup.induction_on with | _ t =>
  change (s1EquivCircle ((-t : ℝ) : S1)).1 = starRingEnd ℂ (s1EquivCircle (t : S1)).1
  rw [s1EquivCircle_coe, s1EquivCircle_coe, ← Complex.exp_conj]
  congr 1; simp [map_ofNat]

def circleConj (z : UnitCircle) : UnitCircle :=
  ⟨starRingEnd ℂ z.1, by simp [mem_sphere_zero_iff_norm.mp z.2]⟩

lemma continuous_circleConj : Continuous circleConj :=
  Continuous.subtype_mk (Complex.continuous_conj.comp continuous_subtype_val) _

lemma s1EquivCircle_symm_conj (z : UnitCircle) :
    s1EquivCircle.symm (circleConj z) = -(s1EquivCircle.symm z) := by
  apply s1EquivCircle.injective
  rw [s1EquivCircle.apply_symm_apply]
  apply Subtype.ext
  rw [s1EquivCircle_neg, s1EquivCircle.apply_symm_apply]; rfl

noncomputable def gamma1 (z : UnitCircle) : PuncturedSurface T2 P3 :=
  ⟨(((4⁻¹ : ℝ) : S1), s1EquivCircle.symm z), by
    rintro (h | h | h)
    · exact s1_quarter_ne_zero (congrArg Prod.fst h)
    · exact s1_quarter_ne_zero (congrArg Prod.fst h)
    · exact s1_quarter_ne_half (congrArg Prod.fst h)⟩

noncomputable def gamma2Rev (z : UnitCircle) : PuncturedSurface T2 P3 :=
  ⟨(((3 / 4 : ℝ) : S1), s1EquivCircle.symm (circleConj z)), by
    have h34_0 : ((3 / 4 : ℝ) : S1) ≠ 0 := by
      rw [s1_three_quarter_eq, neg_ne_zero]; exact s1_quarter_ne_zero
    have h34_h : ((3 / 4 : ℝ) : S1) ≠ ((2⁻¹ : ℝ) : S1) := by
      rw [s1_three_quarter_eq]; intro h
      have := neg_eq_iff_eq_neg.mp h
      rw [s1_half_neg] at this; exact s1_quarter_ne_half this
    rintro (h | h | h)
    · exact h34_0 (congrArg Prod.fst h)
    · exact h34_0 (congrArg Prod.fst h)
    · exact h34_h (congrArg Prod.fst h)⟩

lemma continuous_gamma1 : Continuous gamma1 :=
  Continuous.subtype_mk (continuous_const.prodMk s1EquivCircle.symm.continuous) _

lemma continuous_gamma2Rev : Continuous gamma2Rev :=
  Continuous.subtype_mk
    (continuous_const.prodMk (s1EquivCircle.symm.continuous.comp continuous_circleConj)) _

/-- Winding degree of a continuous loop `α : C(unitInterval, S1)` via covering path lift of
`ℝ → S1`: `(liftPath α 1) - (liftPath α 0)`. Free-homotopy invariant! -/
lemma not_freeHomotopic_id_const_S1 (y₀ : S1) :
    ¬ FreeHomotopic s1EquivCircle.symm (fun _ => y₀) := by
  rintro ⟨H, hH, h0, h1⟩
  let cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  let loopOf : ℝ → UnitCircle := fun t => s1EquivCircle (t : S1)
  have hloop_cont : Continuous loopOf :=
    s1EquivCircle.continuous.comp continuous_quotient_mk'
  let F : C(unitInterval × unitInterval, S1) :=
    ⟨fun st => H (st.1.1, loopOf st.2.1),
     hH.comp ((continuous_subtype_val.comp continuous_fst).prodMk
       (hloop_cont.comp (continuous_subtype_val.comp continuous_snd)))⟩
  let f0 : C(unitInterval, ℝ) := ⟨fun t => t.1, continuous_subtype_val⟩
  have hF0 : ∀ t : unitInterval, F (0, t) = ((f0 t : ℝ) : S1) := fun t => by
    change H (0, s1EquivCircle (t.1 : S1)) = (t.1 : S1)
    rw [h0, s1EquivCircle.symm_apply_apply]
  let L := cov.liftHomotopy F f0 hF0
  have hL_lifts : ∀ st, ((L st : ℝ) : S1) = F st := fun st =>
    congr_fun (cov.liftHomotopy_lifts F f0 hF0) st
  have hL_zero : ∀ t, L (0, t) = t.1 := fun t =>
    cov.liftHomotopy_zero F f0 hF0 t
  -- `s ↦ L (s, 1) - L (s, 0)` is continuous and integer-valued!
  let d : unitInterval → ℝ := fun s => L (s, 1) - L (s, 0)
  have hd_cont : Continuous d :=
    (L.continuous.comp (continuous_id.prodMk continuous_const)).sub
      (L.continuous.comp (continuous_id.prodMk continuous_const))
  have hd_int : ∀ s : unitInterval, d s ∈ Set.range (Int.cast : ℤ → ℝ) := by
    intro s
    have heq : ((L (s, 1) : ℝ) : S1) = ((L (s, 0) : ℝ) : S1) := by
      rw [hL_lifts, hL_lifts]
      change H (s.1, s1EquivCircle ((1 : ℝ) : S1)) = H (s.1, s1EquivCircle ((0 : ℝ) : S1))
      have : ((1 : ℝ) : S1) = ((0 : ℝ) : S1) := s1_coe_eq_iff.mpr ⟨1, by norm_num⟩
      rw [this]
    obtain ⟨n, hn⟩ := s1_coe_eq_iff.mp heq
    exact ⟨n, hn.symm⟩
  -- At `s = 1`, `t ↦ L (1, t)` lifts the constant `y₀`, so it is constant, giving `d 1 = 0`!
  have hL1_const : L (1, 1) = L (1, 0) :=
    cov.const_of_comp (L.continuous.comp (continuous_const.prodMk continuous_id))
      (fun t t' => by
        change ((L (1, t) : ℝ) : S1) = ((L (1, t') : ℝ) : S1)
        rw [hL_lifts, hL_lifts]
        change H (1, loopOf t.1) = H (1, loopOf t'.1)
        rw [h1, h1]) 1 0
  have hd0 : d 0 = 1 := by simp [d, hL_zero]
  have hd1 : d 1 = 0 := sub_eq_zero.mpr hL1_const
  -- Connectedness of `unitInterval` forbids jumping between integers `1` and `0`!
  obtain ⟨s, hs⟩ := intermediate_value_Icc' (show (0 : unitInterval) ≤ 1 from unitInterval.nonneg _)
    hd_cont.continuousOn (show (2⁻¹ : ℝ) ∈ Set.Icc (d 1) (d 0) by rw [hd0, hd1]; constructor <;> norm_num)
  -- wait use `intermediate_value_Icc'` since `d 1 < d 0`
  obtain ⟨n, hn⟩ := hd_int s
  have : (2 * n : ℤ) = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * n = 1)
  omega

lemma isEssentialSCC_gamma1 : IsEssentialSCC t2Atlas P3 gamma1 := by
  refine ⟨⟨continuous_gamma1, fun z₁ z₂ h =>
    s1EquivCircle.symm.injective (congrArg Prod.snd (congrArg Subtype.val h))⟩, ?_, ?_⟩
  · intro x₀ hfh
    have h2 := freeHomotopic_comp (continuous_snd.comp continuous_subtype_val) hfh
    exact not_freeHomotopic_id_const_S1 x₀.1.2 h2
  · rintro ⟨p, _, e, ⟨c, rfl⟩, hp, r, hr, hball, _, ε, δ, _, hδ, hfh⟩
    have h1 : FreeHomotopic s1EquivCircle.symm (fun z => (δ z).1.2) :=
      freeHomotopic_comp (continuous_snd.comp continuous_subtype_val) hfh
    -- Contract `z ↦ (δ z).1.2` to `(e.symm (e p)).2 = p.2` inside `closedBall (e p) r`!
    have h2 : FreeHomotopic (fun z => (δ z).1.2) (fun _ => ((t2Chart c).symm (t2Chart c p)).2) := by
      let K : ℝ × UnitCircle → Fin 2 → ℝ := fun tz =>
        t2Chart c p + (1 - min (max tz.1 0) 1) • ![r * tz.2.1.re, ε * r * tz.2.1.im]
      have hK_cont : Continuous K := by
        have hs : Continuous (fun tz : ℝ × UnitCircle => 1 - min (max tz.1 0) 1) :=
          continuous_const.sub ((continuous_fst.max continuous_const).min continuous_const)
        refine continuous_pi fun i => ?_
        fin_cases i
        · exact continuous_const.add (hs.mul (continuous_const.mul
            (Complex.continuous_re.comp (continuous_subtype_val.comp continuous_snd))))
        · exact continuous_const.add (hs.mul (continuous_const.mul
            (Complex.continuous_im.comp (continuous_subtype_val.comp continuous_snd))))
      have hK_mem : ∀ tz, K tz ∈ (t2Chart c).target := by
        intro tz
        apply hball
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
        have hs0 : 0 ≤ 1 - min (max tz.1 0) 1 := sub_nonneg.mpr (min_le_right _ _)
        have hs1 : 1 - min (max tz.1 0) 1 ≤ 1 := sub_le_self 1 (le_min (le_max_right _ _) zero_le_one)
        have hz : ‖tz.2.1‖ = 1 := mem_sphere_zero_iff_norm.mp tz.2.2
        have hvec : ‖(![r * tz.2.1.re, ε * r * tz.2.1.im] : Fin 2 → ℝ)‖ ≤ r := by
          rw [pi_norm_le_iff_of_nonneg hr.le]
          intro i; fin_cases i
          · simp [Real.norm_eq_abs, abs_of_pos hr]
            exact mul_le_of_le_one_right hr.le ((Complex.abs_re_le_norm tz.2.1).trans_eq hz)
          · have hε : |ε| ≤ 1 := by
              rcases ‹ε = 1 ∨ ε = -1› with rfl | rfl <;> norm_num
            calc ‖ε * r * tz.2.1.im‖ = |ε| * (r * |tz.2.1.im|) := by
                  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hr, mul_assoc]
              _ ≤ 1 * (r * 1) := mul_le_mul hε
                  (mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm tz.2.1).trans_eq hz) hr.le)
                  (by positivity) zero_le_one
              _ = r := by ring
        rw [norm_smul, Real.norm_of_nonneg hs0]
        exact (mul_le_mul hs1 hvec (norm_nonneg _) zero_le_one).trans_eq (one_mul r)
      refine ⟨fun tz => ((t2Chart c).symm (K tz)).2,
        continuous_snd.comp ((t2Chart c).continuousOn_invFun.comp_continuous hK_cont hK_mem),
        fun z => ?_, fun z => ?_⟩
      · change ((t2Chart c).symm (K (0, z))).2 = (δ z).1.2
        have h0 : K (0, z) = t2Chart c p + ![r * z.1.re, ε * r * z.1.im] := by simp [K]
        rw [h0, ← hδ z]
      · change ((t2Chart c).symm (K (1, z))).2 = ((t2Chart c).symm (t2Chart c p)).2
        have h1' : K (1, z) = t2Chart c p := by ext i; dsimp [K]; norm_num
        rw [h1']
    exact not_freeHomotopic_id_const_S1 _ (freeHomotopic_trans h1 h2)

/-- Subgroup of `Mod(T2, P3)` preserving `{[γ₁], [γ₂^rev]}`: every element either fixes both
`[γ₁]` and `[γ₂^rev]` or swaps `[γ₁] ↔ [γ₂^rev]`. -/
noncomputable def curvePairSubgroup : @Subgroup (MappingClassGroup t2Atlas P3) (mcgGroup isOrientedSurfaceAtlas_t2 P3) :=
  letI : Group (MappingClassGroup t2Atlas P3) := mcgGroup isOrientedSurfaceAtlas_t2 P3
  let actRel (φ : MappingClassGroup t2Atlas P3)
      (α β : UnitCircle → PuncturedSurface T2 P3) : Prop :=
    ∀ f : PunctureDiffeo t2Atlas P3, Quotient.mk (isotopySetoid t2Atlas P3) f = φ →
      FreeHomotopic (restrictToPunctured f.1 f.2.2.2 ∘ α) β
  have hcomp : ∀ {φ ψ : MappingClassGroup t2Atlas P3}
      {α β δ : UnitCircle → PuncturedSurface T2 P3},
      Continuous α → actRel ψ α β → actRel φ β δ → actRel (φ * ψ) α δ := by
    intro φ ψ α β δ hα hψ hφ f hf
    induction φ using Quotient.ind with | _ fφ =>
    induction ψ using Quotient.ind with | _ fψ =>
    have hiso : (isotopySetoid t2Atlas P3).r f (pdMul isOrientedSurfaceAtlas_t2 fφ fψ) :=
      Quotient.exact hf
    have h1 := freeHomotopic_of_isotopic hiso hα
    have h2 : FreeHomotopic (restrictToPunctured fφ.1 fφ.2.2.2 ∘
        (restrictToPunctured fψ.1 fψ.2.2.2 ∘ α))
        (restrictToPunctured fφ.1 fφ.2.2.2 ∘ β) :=
      freeHomotopic_comp
        (Continuous.subtype_mk (fφ.1.continuous.comp continuous_subtype_val) _)
        (hψ fψ rfl)
    exact freeHomotopic_trans h1 (freeHomotopic_trans h2 (hφ fφ rfl))
  have hinv : ∀ {φ : MappingClassGroup t2Atlas P3}
      {α β : UnitCircle → PuncturedSurface T2 P3},
      Continuous α → Continuous β → actRel φ α β → actRel φ⁻¹ β α := by
    intro φ α β hα hβ hφ f hf
    induction φ using Quotient.ind with | _ fφ =>
    have hiso : (isotopySetoid t2Atlas P3).r f (pdInv fφ) := Quotient.exact hf
    have h1 := freeHomotopic_of_isotopic hiso hβ
    have hcont_inv : Continuous (restrictToPunctured (pdInv fφ).1 (pdInv fφ).2.2.2) :=
      Continuous.subtype_mk (fφ.1.symm.continuous.comp continuous_subtype_val) _
    have h2 := freeHomotopic_symm (freeHomotopic_comp hcont_inv (hφ fφ rfl))
    have h3 : restrictToPunctured (pdInv fφ).1 (pdInv fφ).2.2.2 ∘
        (restrictToPunctured fφ.1 fφ.2.2.2 ∘ α) = α :=
      funext fun z => Subtype.ext (fφ.1.symm_apply_apply (α z).1)
    rw [h3] at h2
    exact freeHomotopic_trans h1 h2
  have hone : ∀ {α : UnitCircle → PuncturedSurface T2 P3}, Continuous α → actRel 1 α α := by
    intro α hα f hf
    have hiso : (isotopySetoid t2Atlas P3).r f (pdOne isOrientedSurfaceAtlas_t2 P3) := Quotient.exact (show Quotient.mk (isotopySetoid t2Atlas P3) f = Quotient.mk (isotopySetoid t2Atlas P3) (pdOne isOrientedSurfaceAtlas_t2 P3) from hf)
    exact freeHomotopic_of_isotopic hiso hα
  { carrier := {φ | (actRel φ gamma1 gamma1 ∧ actRel φ gamma2Rev gamma2Rev) ∨
                    (actRel φ gamma1 gamma2Rev ∧ actRel φ gamma2Rev gamma1)}
    one_mem' := Or.inl ⟨hone continuous_gamma1, hone continuous_gamma2Rev⟩
    mul_mem' := by
      rintro φ ψ (⟨hφ1, hφ2⟩ | ⟨hφ1, hφ2⟩) (⟨hψ1, hψ2⟩ | ⟨hψ1, hψ2⟩)
      · exact Or.inl ⟨hcomp continuous_gamma1 hψ1 hφ1, hcomp continuous_gamma2Rev hψ2 hφ2⟩
      · exact Or.inr ⟨hcomp continuous_gamma1 hψ1 hφ2, hcomp continuous_gamma2Rev hψ2 hφ1⟩
      · exact Or.inr ⟨hcomp continuous_gamma1 hψ1 hφ1, hcomp continuous_gamma2Rev hψ2 hφ2⟩
      · exact Or.inl ⟨hcomp continuous_gamma1 hψ1 hφ2, hcomp continuous_gamma2Rev hψ2 hφ1⟩
    inv_mem' := by
      rintro φ (⟨hφ1, hφ2⟩ | ⟨hφ1, hφ2⟩)
      · exact Or.inl ⟨hinv continuous_gamma1 continuous_gamma1 hφ1,
          hinv continuous_gamma2Rev continuous_gamma2Rev hφ2⟩
      · exact Or.inr ⟨hinv continuous_gamma2Rev continuous_gamma1 hφ2,
          hinv continuous_gamma1 continuous_gamma2Rev hφ1⟩ }

lemma iota_mem_curvePair :
    Quotient.mk (isotopySetoid t2Atlas P3) iotaPD ∈ curvePairSubgroup := by
  right
  have heq1 : restrictToPunctured iotaPD.1 iotaPD.2.2.2 ∘ gamma1 = gamma2Rev := by
    funext z; apply Subtype.ext; dsimp [iotaPD, iotaHomeo, restrictToPunctured, gamma1, gamma2Rev]
    rw [s1_three_quarter_eq, s1EquivCircle_symm_conj]
  have heq2 : restrictToPunctured iotaPD.1 iotaPD.2.2.2 ∘ gamma2Rev = gamma1 := by
    funext z; apply Subtype.ext; dsimp [iotaPD, iotaHomeo, restrictToPunctured, gamma1, gamma2Rev]
    rw [s1_three_quarter_eq, neg_neg, s1EquivCircle_symm_conj, neg_neg]
  refine ⟨fun f hf => ?_, fun f hf => ?_⟩
  · have h := freeHomotopic_of_isotopic (Quotient.exact hf) continuous_gamma1
    rwa [heq1] at h
  · have h := freeHomotopic_of_isotopic (Quotient.exact hf) continuous_gamma2Rev
    rwa [heq2] at h

lemma tau_mem_curvePair :
    Quotient.mk (isotopySetoid t2Atlas P3) tauPD ∈ curvePairSubgroup := by
  left
  have hb1 : perBump (4⁻¹) = 0 := perBump_zero_on_Icc (by norm_num) (by norm_num)
  have hb2 : perBump (3 / 4) = 0 := perBump_zero_on_Icc (by norm_num) (by norm_num)
  have heq1 : restrictToPunctured tauPD.1 tauPD.2.2.2 ∘ gamma1 = gamma1 := by
    funext z; apply Subtype.ext; dsimp [tauPD, shearHomeo, restrictToPunctured, gamma1]
    rw [s1Bump_coe, hb1, mul_zero, show ((0 : ℝ) : S1) = 0 from rfl, add_zero]
  have heq2 : restrictToPunctured tauPD.1 tauPD.2.2.2 ∘ gamma2Rev = gamma2Rev := by
    funext z; apply Subtype.ext; dsimp [tauPD, shearHomeo, restrictToPunctured, gamma2Rev]
    rw [s1Bump_coe, hb2, mul_zero, show ((0 : ℝ) : S1) = 0 from rfl, add_zero]
  refine ⟨fun f hf => ?_, fun f hf => ?_⟩
  · have h := freeHomotopic_of_isotopic (Quotient.exact hf) continuous_gamma1
    rwa [heq1] at h
  · have h := freeHomotopic_of_isotopic (Quotient.exact hf) continuous_gamma2Rev
    rwa [heq2] at h

lemma not_isPseudoAnosov_of_mem_curvePair {φ : MappingClassGroup t2Atlas P3}
    (hφ : φ ∈ curvePairSubgroup) :
    ¬ IsPseudoAnosov t2Atlas P3 (mcgGroup isOrientedSurfaceAtlas_t2 P3) φ := by
  intro hpa
  refine hpa.2 2 gamma1 (by norm_num) isEssentialSCC_gamma1 ?_
  induction φ using Quotient.ind with | _ f =>
  let f2 := pdMul isOrientedSurfaceAtlas_t2 f f
  have hmk2 : Quotient.mk (isotopySetoid t2Atlas P3) f2 =
      (mcgGroup isOrientedSurfaceAtlas_t2 P3).npow 2 (Quotient.mk (isotopySetoid t2Atlas P3) f) :=
    rfl
  refine ⟨f2, hmk2, ?_⟩
  have hcont : Continuous (restrictToPunctured f.1 f.2.2.2) :=
    Continuous.subtype_mk (f.1.continuous.comp continuous_subtype_val) _
  rcases hφ with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact freeHomotopic_trans (freeHomotopic_comp hcont (h1 f rfl)) (h1 f rfl)
  · exact freeHomotopic_trans (freeHomotopic_comp hcont (h1 f rfl)) (h2 f rfl)

/-! ### Section 5: Winding number and infinite order of `h = [ι₁] * (g * [ι₁] * g⁻¹)` -/

/-- Planar winding number of a continuous map `γ : UnitCircle → ℂ` avoiding `0` vanishes if `γ`
lies in an open disk `ball c (1/2)` with `1 ≤ ‖c‖`, and equals `1` for `r • z` (`r > 0`). -/
lemma not_freeHomotopic_small_circle_shifted {r : ℝ} (hr0 : 0 < r) (hr1 : r < 2⁻¹)
    {c : ℂ} (hc : 1 ≤ ‖c‖) :
    ¬ FreeHomotopic (X := {z : ℂ // z ≠ 0})
      (fun z => ⟨(r : ℂ) * z.1, mul_ne_zero (Complex.ofReal_ne_zero.mpr hr0.ne')
        (fun h => by simpa [h] using mem_sphere_zero_iff_norm.mp z.2)⟩)
      (fun z => ⟨c + (r : ℂ) * z.1, fun h => by
        have htri := norm_add_le (c + (r : ℂ) * z.1) (-((r : ℂ) * z.1))
        rw [add_neg_cancel_right, h, norm_zero, zero_add, norm_neg, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg hr0.le,
          mem_sphere_zero_iff_norm.mp z.2, mul_one] at htri
        linarith⟩) := by
  rintro ⟨H, hH, h0, h1⟩
  let toUnit : {z : ℂ // z ≠ 0} → UnitCircle := fun w =>
    ⟨w.1 / (‖w.1‖ : ℂ), by
      rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr w.2)]⟩
  have htoUnit : Continuous toUnit :=
    Continuous.subtype_mk
      (continuous_subtype_val.div
        (Complex.continuous_ofReal.comp continuous_subtype_val.norm)
        (fun w => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr w.2))) _
  -- Contract `z ↦ c + r * z` to `c` inside `ℂ \ {0}`!
  have h_ne : ∀ (s : ℝ) (z : UnitCircle), s ∈ Set.Icc (0 : ℝ) 1 →
      c + ((s * r : ℝ) : ℂ) * z.1 ≠ 0 := by
    intro s z hs h
    have htri := norm_add_le (c + ((s * r : ℝ) : ℂ) * z.1) (-(((s * r : ℝ) : ℂ) * z.1))
    rw [add_neg_cancel_right, h, norm_zero, zero_add, norm_neg, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hs.1 hr0.le),
      mem_sphere_zero_iff_norm.mp z.2, mul_one] at htri
    have hsr : s * r ≤ r := mul_le_of_le_one_left hr0.le hs.2
    linarith
  have hfh1 : FreeHomotopic s1EquivCircle.symm
      (fun z => s1EquivCircle.symm (toUnit ⟨c + (r : ℂ) * z.1, by simpa using h_ne 1 z ⟨zero_le_one, le_rfl⟩⟩)) := by
    obtain ⟨H', hH', h0', h1'⟩ :=
      freeHomotopic_comp (s1EquivCircle.symm.continuous.comp htoUnit) ⟨H, hH, h0, h1⟩
    refine ⟨H', hH', fun z => (h0' z).trans ?_, h1'⟩
    dsimp only [Function.comp_apply]; congr 1; apply Subtype.ext
    simp [toUnit, Real.norm_of_nonneg hr0.le,
      mem_sphere_zero_iff_norm.mp z.2, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hr0.ne')]
  have hc_ne : c ≠ 0 := fun h => by simp [h] at hc; linarith
  have hfh2 : FreeHomotopic
      (fun z : UnitCircle => s1EquivCircle.symm
        (toUnit ⟨c + (r : ℂ) * z.1, by simpa using h_ne 1 z ⟨zero_le_one, le_rfl⟩⟩))
      (fun _ => s1EquivCircle.symm (toUnit ⟨c, hc_ne⟩)) := by
    let cl : ℝ → ℝ := fun t => 1 - min (max t 0) 1
    have hcl_mem : ∀ t, cl t ∈ Set.Icc (0 : ℝ) 1 := fun t =>
      ⟨sub_nonneg.mpr (min_le_right _ _), sub_le_self 1 (le_min (le_max_right _ _) zero_le_one)⟩
    have hcl_cont : Continuous cl :=
      continuous_const.sub ((continuous_id.max continuous_const).min continuous_const)
    refine ⟨fun tz => s1EquivCircle.symm (toUnit ⟨c + ((cl tz.1 * r : ℝ) : ℂ) * tz.2.1,
        h_ne (cl tz.1) tz.2 (hcl_mem tz.1)⟩),
      s1EquivCircle.symm.continuous.comp (htoUnit.comp (Continuous.subtype_mk
        (continuous_const.add ((Complex.continuous_ofReal.comp
          ((hcl_cont.comp continuous_fst).mul continuous_const)).mul
            (continuous_subtype_val.comp continuous_snd))) _)),
      fun z => by simp [cl],
      fun z => by simp [cl]⟩
  exact not_freeHomotopic_id_const_S1 _ (freeHomotopic_trans hfh1 hfh2)

/-- The universal covering `q2 : ℝ × ℝ → T2` and lifted puncture lattice `P3Lift`. -/
def q2 (v : ℝ × ℝ) : T2 := ((v.1 : S1), (v.2 : S1))

noncomputable def P3Lift : Set (ℝ × ℝ) := q2 ⁻¹' P3

lemma continuous_q2 : Continuous q2 :=
  (continuous_quotient_mk'.comp continuous_fst).prodMk
    (continuous_quotient_mk'.comp continuous_snd)

lemma not_mem_P3Lift_of_quarter_fst {y : ℝ} : ((4⁻¹ : ℝ), y) ∉ P3Lift := by
  rintro (h | h | h)
  · exact s1_quarter_ne_zero (congrArg Prod.fst h)
  · exact s1_quarter_ne_zero (congrArg Prod.fst h)
  · exact s1_quarter_ne_half (congrArg Prod.fst h)

lemma not_mem_P3Lift_of_quarter_snd {x : ℝ} : (x, (4⁻¹ : ℝ)) ∉ P3Lift := by
  rintro (h | h | h)
  · exact s1_quarter_ne_zero (congrArg Prod.snd h)
  · exact s1_quarter_ne_half (congrArg Prod.snd h)
  · exact s1_quarter_ne_zero (congrArg Prod.snd h)

lemma mem_P3Lift_imp_two_mul_int {v : ℝ × ℝ} (hv : v ∈ P3Lift) :
    (∃ m : ℤ, 2 * v.1 = (m : ℝ)) ∧ (∃ n : ℤ, 2 * v.2 = (n : ℝ)) := by
  rcases hv with h | h | h
  · obtain ⟨m, hm⟩ := s1_coe_eq_iff.mp (congrArg Prod.fst h)
    obtain ⟨n, hn⟩ := s1_coe_eq_iff.mp (congrArg Prod.snd h)
    exact ⟨⟨2 * m, by push_cast; linarith [show v.1 - 0 = v.1 by ring]⟩,
           ⟨2 * n, by push_cast; linarith [show v.2 - 0 = v.2 by ring]⟩⟩
  · obtain ⟨m, hm⟩ := s1_coe_eq_iff.mp (congrArg Prod.fst h)
    obtain ⟨n, hn⟩ := s1_coe_eq_iff.mp (congrArg Prod.snd h)
    exact ⟨⟨2 * m, by push_cast; linarith [show v.1 - 0 = v.1 by ring]⟩,
           ⟨2 * n + 1, by push_cast; linarith⟩⟩
  · obtain ⟨m, hm⟩ := s1_coe_eq_iff.mp (congrArg Prod.fst h)
    obtain ⟨n, hn⟩ := s1_coe_eq_iff.mp (congrArg Prod.snd h)
    exact ⟨⟨2 * m + 1, by push_cast; linarith⟩,
           ⟨2 * n, by push_cast; linarith [show v.2 - 0 = v.2 by ring]⟩⟩

lemma isPreconnected_compl_P3Lift : IsPreconnected ({v : ℝ × ℝ | v ∉ P3Lift}) := by
  -- Every `v ∉ P3Lift` connects to `((1/4, 1/4))` in `ℝ² \ P3Lift`!
  suffices hpc : IsPathConnected {v : ℝ × ℝ | v ∉ P3Lift} from hpc.isConnected.isPreconnected
  have hbase : ((4⁻¹ : ℝ), (4⁻¹ : ℝ)) ∈ {v : ℝ × ℝ | v ∉ P3Lift} :=
    not_mem_P3Lift_of_quarter_fst
  refine ⟨((4⁻¹ : ℝ), (4⁻¹ : ℝ)), hbase, fun v hv => ?_⟩
  -- Either `2 * v.1` is not an integer (move vertically to `y = 1/4`, then horizontally to `x = 1/4`),
  -- or `2 * v.2` is not an integer (move horizontally to `x = 1/4`, then vertically to `y = 1/4`),
  -- or move along a tiny open ball around `v` avoiding `P3Lift` to a point with non-half-integer `x`!
  have hstep : ∀ w : ℝ × ℝ, (¬ ∃ m : ℤ, 2 * w.1 = (m : ℝ)) →
      JoinedIn {u : ℝ × ℝ | u ∉ P3Lift} ((4⁻¹ : ℝ), (4⁻¹ : ℝ)) w := by
    intro w hw
    have hj1 : JoinedIn {u : ℝ × ℝ | u ∉ P3Lift} ((4⁻¹ : ℝ), (4⁻¹ : ℝ)) (w.1, (4⁻¹ : ℝ)) :=
      ⟨{ toFun := fun t => ((1 - t.1) * 4⁻¹ + t.1 * w.1, 4⁻¹)
         continuous_toFun := by fun_prop
         source' := by simp
         target' := by simp },
       fun t => not_mem_P3Lift_of_quarter_snd⟩
    have hj2 : JoinedIn {u : ℝ × ℝ | u ∉ P3Lift} (w.1, (4⁻¹ : ℝ)) w :=
      ⟨{ toFun := fun t => (w.1, (1 - t.1) * 4⁻¹ + t.1 * w.2)
         continuous_toFun := by fun_prop
         source' := by simp
         target' := by simp },
       fun t ht => hw (mem_P3Lift_imp_two_mul_int ht).1⟩
    exact hj1.trans hj2
  by_cases hx : ¬ ∃ m : ℤ, 2 * v.1 = (m : ℝ)
  · exact hstep v hx
  · push Not at hx
    by_cases hy : ¬ ∃ n : ℤ, 2 * v.2 = (n : ℝ)
    · have hj1 : JoinedIn {u : ℝ × ℝ | u ∉ P3Lift} ((4⁻¹ : ℝ), (4⁻¹ : ℝ)) ((4⁻¹ : ℝ), v.2) :=
        ⟨{ toFun := fun t => (4⁻¹, (1 - t.1) * 4⁻¹ + t.1 * v.2)
           continuous_toFun := by fun_prop
           source' := by simp
           target' := by simp },
         fun t => not_mem_P3Lift_of_quarter_fst⟩
      have hj2 : JoinedIn {u : ℝ × ℝ | u ∉ P3Lift} ((4⁻¹ : ℝ), v.2) v :=
        ⟨{ toFun := fun t => ((1 - t.1) * 4⁻¹ + t.1 * v.1, v.2)
           continuous_toFun := by fun_prop
           source' := by simp
           target' := by simp },
         fun t ht => hy (mem_P3Lift_imp_two_mul_int ht).2⟩
      exact hj1.trans hj2
    · -- `2 * v.1 = m` and `2 * v.2 = n` (both odd, since `v ∉ P3Lift`); step horizontally by `-1/4`!
      push Not at hy
      obtain ⟨m, hm⟩ := hx
      obtain ⟨n, hn⟩ := hy
      let w : ℝ × ℝ := (v.1 - 4⁻¹, v.2)
      have hw_not : ¬ ∃ m' : ℤ, 2 * w.1 = (m' : ℝ) := by
        rintro ⟨m', hm'⟩
        have : (2 * (m - m') : ℤ) = 1 := by
          exact_mod_cast (by dsimp [w] at hm'; linarith : (2 : ℝ) * ((m : ℝ) - (m' : ℝ)) = 1)
        omega
      have hjw : JoinedIn {u : ℝ × ℝ | u ∉ P3Lift} w v :=
        ⟨{ toFun := fun t => (v.1 - (1 - t.1) * 4⁻¹, v.2)
           continuous_toFun := by fun_prop
           source' := by simp [w]
           target' := by simp },
         fun t ht => by
          by_cases ht1 : t.1 = 1
          · apply hv; convert ht using 1; simp [ht1]
          · have ht_lt : t.1 < 1 := lt_of_le_of_ne t.2.2 ht1
            have ht_ge : 0 ≤ t.1 := t.2.1
            obtain ⟨m', hm'⟩ := (mem_P3Lift_imp_two_mul_int ht).1
            have hm'' : 2 * (v.1 - (1 - t.1) * 4⁻¹) = (m' : ℝ) := hm'
            have hdiff : (m : ℝ) - (m' : ℝ) = (1 - t.1) * 2⁻¹ := by linarith
            have h0 : 0 < (m : ℝ) - (m' : ℝ) := by rw [hdiff]; positivity
            have h1 : (m : ℝ) - (m' : ℝ) < 1 := by rw [hdiff]; linarith
            have hi0 : 0 < m - m' := by exact_mod_cast h0
            have hi1 : m - m' < 1 := by exact_mod_cast h1
            omega⟩
      exact (hstep w hw_not).trans hjw

/-- For every integer `k ≥ 1`, `hShearPD k` (`(x, y) ↦ (x, y - k β(x))`) is NOT isotopic to `id`
on `T2 \ P3`. -/
lemma hShear_not_isotopic_one {k : ℕ} (hk : 0 < k) :
    ¬ (isotopySetoid t2Atlas P3).r (pdOne isOrientedSurfaceAtlas_t2 P3) (hShearPD (k : ℤ)) := by
  rintro ⟨H, hH, _, h0, h1⟩
  let Dom : Type := {v : ℝ × ℝ // v ∉ P3Lift}
  have : PreconnectedSpace Dom := Subtype.preconnectedSpace isPreconnected_compl_P3Lift
  let toPunc : Dom → PuncturedSurface T2 P3 := fun v => ⟨q2 v.1, v.2⟩
  have htoPunc : Continuous toPunc :=
    Continuous.subtype_mk (continuous_q2.comp continuous_subtype_val) _
  let F : C(unitInterval × Dom, T2) :=
    ⟨fun sv => (H (sv.1.1, toPunc sv.2)).1,
     continuous_subtype_val.comp (hH.comp
       ((continuous_subtype_val.comp continuous_fst).prodMk (htoPunc.comp continuous_snd)))⟩
  let f0 : C(Dom, ℝ × ℝ) := ⟨fun v => v.1, continuous_subtype_val⟩
  have hF0 : ∀ v : Dom, F (0, v) = q2 (f0 v) := fun v => by
    change (H (0, toPunc v)).1 = q2 v.1
    rw [h0]; rfl
  let cov1 := AddCircle.isCoveringMap_coe (1 : ℝ)
  let F1 : C(unitInterval × Dom, S1) := ⟨fun sv => (F sv).1, continuous_fst.comp F.continuous⟩
  let F2 : C(unitInterval × Dom, S1) := ⟨fun sv => (F sv).2, continuous_snd.comp F.continuous⟩
  let f01 : C(Dom, ℝ) := ⟨fun v => (f0 v).1, continuous_fst.comp f0.continuous⟩
  let f02 : C(Dom, ℝ) := ⟨fun v => (f0 v).2, continuous_snd.comp f0.continuous⟩
  have hF01 : ∀ v : Dom, F1 (0, v) = ((f01 v : ℝ) : S1) := fun v => congrArg Prod.fst (hF0 v)
  have hF02 : ∀ v : Dom, F2 (0, v) = ((f02 v : ℝ) : S1) := fun v => congrArg Prod.snd (hF0 v)
  let L1 := cov1.liftHomotopy F1 f01 hF01
  let L2 := cov1.liftHomotopy F2 f02 hF02
  let L : C(unitInterval × Dom, ℝ × ℝ) := L1.prodMk L2
  have hL_lifts : ∀ sv, q2 (L sv) = F sv := fun sv => Prod.ext
    (congr_fun (cov1.liftHomotopy_lifts F1 f01 hF01) sv)
    (congr_fun (cov1.liftHomotopy_lifts F2 f02 hF02) sv)
  have hL_zero : ∀ v : Dom, L (0, v) = v.1 := fun v => Prod.ext
    (cov1.liftHomotopy_zero F1 f01 hF01 v)
    (cov1.liftHomotopy_zero F2 f02 hF02 v)
  have hL_avoid : ∀ sv, L sv ∉ P3Lift := by
    intro sv hmem
    change q2 (L sv) ∈ P3 at hmem
    rw [hL_lifts] at hmem
    exact (H (sv.1.1, toPunc sv.2)).2 hmem
  -- At `s = 1`, `Δ v = L (1, v) - (v.1.1, v.1.2 - k * perBump v.1.1)` lies in `ℤ × ℤ` and is
  -- continuous on the connected domain `Dom`, hence constant `(M, N) ∈ ℤ²`!
  let target1 : ℝ × ℝ → ℝ × ℝ := fun v => (v.1, v.2 - (k : ℝ) * perBump v.1)
  have hΔ_int : ∀ v : Dom,
      (∃ m : ℤ, (L (1, v)).1 - (target1 v.1).1 = (m : ℝ)) ∧
      (∃ n : ℤ, (L (1, v)).2 - (target1 v.1).2 = (n : ℝ)) := by
    intro v
    have hq : q2 (L (1, v)) = q2 (target1 v.1) := by
      rw [hL_lifts]
      change (H (1, toPunc v)).1 = q2 (target1 v.1)
      rw [h1]
      simp [restrictToPunctured, hShearPD, shearHomeo, toPunc, q2, target1, s1Bump_coe,
        sub_eq_add_neg, QuotientAddGroup.mk_add, neg_mul]
    exact ⟨s1_coe_eq_iff.mp (congrArg Prod.fst hq), s1_coe_eq_iff.mp (congrArg Prod.snd hq)⟩
  have hconst_int : ∀ (φ : Dom → ℝ), Continuous φ →
      (∀ v, ∃ m : ℤ, φ v = (m : ℝ)) → ∃ M : ℤ, ∀ v, φ v = (M : ℝ) := by
    intro φ hφ hint
    let v0 : Dom := ⟨(4⁻¹, 4⁻¹), not_mem_P3Lift_of_quarter_fst⟩
    obtain ⟨M, hM⟩ := hint v0
    refine ⟨M, fun v => ?_⟩
    by_contra hne
    obtain ⟨M', hM'⟩ := hint v
    have hMM' : M ≠ M' := fun h => hne (by rw [hM', h])
    have hconn : IsPreconnected (Set.range φ) := isPreconnected_range hφ
    by_cases hlt : M < M'
    · let mid : ℝ := (M : ℝ) + 2⁻¹
      have hmid : mid ∈ Set.range φ :=
        isPreconnected_iff_ordConnected.mp hconn |>.out (x := (M : ℝ)) (y := (M' : ℝ)) ⟨v0, hM⟩ ⟨v, hM'⟩
          ⟨by dsimp [mid]; linarith, by
            dsimp [mid]
            have : (M : ℝ) + 1 ≤ (M' : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
            linarith⟩
      obtain ⟨w, hw⟩ := hmid
      obtain ⟨mw, hmw⟩ := hint w
      have : (2 * (mw - M) : ℤ) = 1 := by
        exact_mod_cast (by dsimp [mid] at hw; linarith : (2 : ℝ) * ((mw : ℝ) - (M : ℝ)) = 1)
      omega
    · have hlt' : M' < M := lt_of_le_of_ne (le_of_not_gt hlt) hMM'.symm
      let mid : ℝ := (M' : ℝ) + 2⁻¹
      have hmid : mid ∈ Set.range φ :=
        isPreconnected_iff_ordConnected.mp hconn |>.out (x := (M' : ℝ)) (y := (M : ℝ)) ⟨v, hM'⟩ ⟨v0, hM⟩
          ⟨by dsimp [mid]; linarith, by
            dsimp [mid]
            have : (M' : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt'
            linarith⟩
      obtain ⟨w, hw⟩ := hmid
      obtain ⟨mw, hmw⟩ := hint w
      have : (2 * (mw - M') : ℤ) = 1 := by
        exact_mod_cast (by dsimp [mid] at hw; linarith : (2 : ℝ) * ((mw : ℝ) - (M' : ℝ)) = 1)
      omega
  obtain ⟨M, hM⟩ := hconst_int (fun v => (L (1, v)).1 - v.1.1)
    ((continuous_fst.comp (L.continuous.comp (continuous_const.prodMk continuous_id))).sub
      (continuous_fst.comp continuous_subtype_val))
    (fun v => (hΔ_int v).1)
  obtain ⟨N, hN⟩ := hconst_int (fun v => (L (1, v)).2 - (target1 v.1).2)
    ((continuous_snd.comp (L.continuous.comp (continuous_const.prodMk continuous_id))).sub
      ((continuous_snd.comp continuous_subtype_val).sub
        (continuous_const.mul (contDiff_perBump.continuous.comp
          (continuous_fst.comp continuous_subtype_val)))))
    (fun v => (hΔ_int v).2)
  have hL1 : ∀ v : Dom,
      L (1, v) = (v.1.1 + (M : ℝ), v.1.2 - (k : ℝ) * perBump v.1.1 + (N : ℝ)) :=
    fun v => Prod.ext (by linarith [hM v]) (by linarith [hN v])
  -- Helper: small circle of radius `1/32` around `p ∈ P3Lift` with constant `perBump = bval`
  -- forces `(M, N - k * bval) = (0, 0)`!
  have hwinding_pin : ∀ (px : ℝ) (hp : (px, (0 : ℝ)) ∈ P3Lift) (bval : ℤ),
      (∀ x : ℝ, |x - px| ≤ 1 / 32 → perBump x = (bval : ℝ)) →
      M = 0 ∧ N - (k : ℤ) * bval = 0 := by
    intro px hp bval hbval
    let r : ℝ := 1 / 32
    have hcirc_dom : ∀ z : UnitCircle, (px + r * z.1.re, r * z.1.im) ∉ P3Lift := by
      intro z hmem
      obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := mem_P3Lift_imp_two_mul_int hmem
      obtain ⟨⟨mp, hmp⟩, _⟩ := mem_P3Lift_imp_two_mul_int hp
      have hz : ‖z.1‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
      have hre : |z.1.re| ≤ 1 := (Complex.abs_re_le_norm z.1).trans_eq hz
      have him : |z.1.im| ≤ 1 := (Complex.abs_im_le_norm z.1).trans_eq hz
      have hdm : |(m : ℝ) - (mp : ℝ)| < 1 := by
        have : (m : ℝ) - (mp : ℝ) = 2 * r * z.1.re := by linarith
        rw [this, abs_mul, abs_of_pos (by dsimp [r]; norm_num)]
        calc 2 * r * |z.1.re| ≤ 2 * r * 1 := by gcongr
          _ < 1 := by dsimp [r]; norm_num
      have hdn : |(n : ℝ)| < 1 := by
        have : (n : ℝ) = 2 * r * z.1.im := by linarith
        rw [this, abs_mul, abs_of_pos (by dsimp [r]; norm_num)]
        calc 2 * r * |z.1.im| ≤ 2 * r * 1 := by gcongr
          _ < 1 := by dsimp [r]; norm_num
      have hm_eq : m = mp := by have := abs_lt.mp (show |m - mp| < 1 by exact_mod_cast hdm); omega
      have hn_eq : n = 0 := by have := abs_lt.mp (show |n| < 1 by exact_mod_cast hdn); omega
      have hzr : z.1.re = 0 := by
        have : (m : ℝ) = (mp : ℝ) := by exact_mod_cast hm_eq
        dsimp [r] at hm; linarith
      have hzi : z.1.im = 0 := by
        have : (n : ℝ) = 0 := by simp [hn_eq]
        dsimp [r] at hn; linarith
      have hz0 : z.1 = 0 := Complex.ext hzr hzi
      simp [hz0] at hz
    let circ : UnitCircle → Dom := fun z => ⟨(px + r * z.1.re, r * z.1.im), hcirc_dom z⟩
    have hcirc_cont : Continuous circ := Continuous.subtype_mk
      ((continuous_const.add (continuous_const.mul
        (Complex.continuous_re.comp continuous_subtype_val))).prodMk
        (continuous_const.mul (Complex.continuous_im.comp continuous_subtype_val))) _
    let toC : ℝ × ℝ → ℂ := fun w => ((w.1 - px : ℝ) : ℂ) + ((w.2 : ℝ) : ℂ) * Complex.I
    have htoC_cont : Continuous toC :=
      (Complex.continuous_ofReal.comp (continuous_fst.sub continuous_const)).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
    have htoC_ne : ∀ sv, toC (L sv) ≠ 0 := by
      intro sv h0
      have hre : (L sv).1 = px := by
        have := congrArg Complex.re h0; simp [toC] at this; linarith
      have him : (L sv).2 = 0 := by
        have := congrArg Complex.im h0; simp [toC] at this; exact this
      apply hL_avoid sv
      rwa [show L sv = (px, 0) from Prod.ext hre him]
    let c : ℂ := ((M : ℝ) : ℂ) + (((N - (k : ℤ) * bval : ℤ) : ℝ) : ℂ) * Complex.I
    by_contra hnot
    have hc_norm : 1 ≤ ‖c‖ := by
      rw [not_and_or] at hnot
      rcases hnot with hM0 | hN0
      · have h1 : (1 : ℝ) ≤ |(M : ℝ)| := by exact_mod_cast Int.one_le_abs hM0
        exact h1.trans (by simpa [c] using Complex.abs_re_le_norm c)
      · have h1 : (1 : ℝ) ≤ |(((N - (k : ℤ) * bval : ℤ) : ℝ))| := by
          exact_mod_cast Int.one_le_abs hN0
        exact h1.trans (by simpa [c] using Complex.abs_im_le_norm c)
    let cl : ℝ → unitInterval := fun t =>
      ⟨min (max t 0) 1, le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩
    have hcl_cont : Continuous cl :=
      Continuous.subtype_mk ((continuous_id.max continuous_const).min continuous_const) _
    have hfh : FreeHomotopic (X := {z : ℂ // z ≠ 0})
        (fun z => ⟨(r : ℂ) * z.1, by
          have := htoC_ne (0, circ z)
          convert this using 1
          rw [hL_zero]; apply Complex.ext <;> simp [toC, circ]⟩)
        (fun z => ⟨c + (r : ℂ) * z.1, by
          have := htoC_ne (1, circ z)
          convert this using 1
          have hz : |z.1.re| ≤ 1 :=
            (Complex.abs_re_le_norm z.1).trans_eq (mem_sphere_zero_iff_norm.mp z.2)
          have hpb : perBump (px + r * z.1.re) = (bval : ℝ) := hbval _ (by
            rw [add_sub_cancel_left, abs_mul, abs_of_pos (by dsimp [r]; norm_num)]
            calc r * |z.1.re| ≤ r * 1 := by gcongr
              _ = 1 / 32 := by dsimp [r]; ring)
          rw [hL1]; dsimp [circ] at *
          rw [hpb]; apply Complex.ext <;> (simp [toC, c]; ring)⟩) := by
      refine ⟨fun tz => ⟨toC (L (cl tz.1, circ tz.2)), htoC_ne _⟩,
        Continuous.subtype_mk (htoC_cont.comp (L.continuous.comp
          ((hcl_cont.comp continuous_fst).prodMk (hcirc_cont.comp continuous_snd)))) _,
        fun z => Subtype.ext ?_, fun z => Subtype.ext ?_⟩
      · have hc0 : cl 0 = 0 := Subtype.ext (by simp [cl])
        change toC (L (cl 0, circ z)) = (r : ℂ) * z.1
        rw [hc0, hL_zero]; apply Complex.ext <;> simp [toC, circ]
      · have hc1 : cl 1 = 1 := Subtype.ext (by simp [cl])
        have hz : |z.1.re| ≤ 1 :=
          (Complex.abs_re_le_norm z.1).trans_eq (mem_sphere_zero_iff_norm.mp z.2)
        have hpb : perBump (px + r * z.1.re) = (bval : ℝ) := hbval _ (by
          rw [add_sub_cancel_left, abs_mul, abs_of_pos (by dsimp [r]; norm_num)]
          calc r * |z.1.re| ≤ r * 1 := by gcongr
            _ = 1 / 32 := by dsimp [r]; ring)
        change toC (L (cl 1, circ z)) = c + (r : ℂ) * z.1
        rw [hc1, hL1]; change toC (px + r * z.1.re + (M : ℝ), r * z.1.im - (k : ℝ) * perBump (px + r * z.1.re) + (N : ℝ)) = _
        rw [hpb]; apply Complex.ext <;> (simp [toC, c]; ring)
    exact not_freeHomotopic_small_circle_shifted (by dsimp [r]; norm_num)
      (by dsimp [r]; norm_num) hc_norm hfh
  -- Pin at `p00 = (0, 0)` (where `perBump = 1`): gives `N - k = 0`!
  have hpin0 := hwinding_pin 0 (Or.inl rfl) 1 fun x hx => by
    rw [sub_zero] at hx
    simpa using perBump_one_near_zero (le_trans hx (by norm_num))
  -- Pin at `ph0 = (1/2, 0)` (where `perBump = 0`): gives `N = 0`!
  have hpinh := hwinding_pin (2⁻¹) (Or.inr (Or.inr rfl)) 0 fun x hx => by
    rw [abs_le] at hx
    simpa using perBump_zero_on_Icc (by linarith) (by linarith)
  omega

/-! ### Section 6: Assembly of `¬ OMA.S_mo_172531.main` -/

theorem disproof : ¬ (type_of% @OMA.S_mo_172531.main) := by
  intro hmain
  let grp := mcgGroup isOrientedSurfaceAtlas_t2 P3
  let _ : Group (MappingClassGroup t2Atlas P3) := grp
  let mk : PunctureDiffeo t2Atlas P3 → MappingClassGroup t2Atlas P3 :=
    Quotient.mk (isotopySetoid t2Atlas P3)
  have hmul := isMappingClassGroupMul_mcgGroup isOrientedSurfaceAtlas_t2 P3
  let ι : MappingClassGroup t2Atlas P3 := mk iotaPD
  let g : MappingClassGroup t2Atlas P3 := mk tauPD
  have hι_sq : ι ^ 2 = 1 := by
    rw [sq]
    have hcomp : mk (pdOne isOrientedSurfaceAtlas_t2 P3) = ι * ι :=
      hmul.2 iotaPD iotaPD (pdOne isOrientedSurfaceAtlas_t2 P3) fun x => by
        simp [iotaPD, iotaHomeo, pdOne]
    exact hcomp.symm.trans (hmul.1 _ fun _ => rfl)
  let F₁ : Subgroup (MappingClassGroup t2Atlas P3) := Subgroup.zpowers ι
  have hF₁_fin : Finite F₁ := by
    let surj : Fin 2 → F₁ := fun i =>
      if i.1 = 0 then ⟨1, Subgroup.one_mem _⟩ else ⟨ι, Subgroup.mem_zpowers ι⟩
    refine Finite.of_surjective surj ?_
    rintro ⟨_, ⟨n, rfl⟩⟩
    have heven_odd : ∀ m : ℤ, ι ^ m = 1 ∨ ι ^ m = ι := by
      intro m
      have hmod : m = 2 * (m / 2) + m % 2 := (Int.mul_ediv_add_emod m 2).symm
      have hrem : m % 2 = 0 ∨ m % 2 = 1 := by omega
      rw [hmod, zpow_add, zpow_mul]
      have h2 : ι ^ (2 : ℤ) = 1 := hι_sq
      rw [h2, one_zpow, one_mul]
      rcases hrem with hr | hr <;> simp [hr]
    rcases heven_odd n with h0 | h1
    · exact ⟨0, Subtype.ext (by simp [surj, h0])⟩
    · exact ⟨1, Subtype.ext (by simp [surj, h1])⟩
  let F₂ : Subgroup (MappingClassGroup t2Atlas P3) :=
    Subgroup.map (MulAut.conj g).toMonoidHom F₁
  let F : Subgroup (MappingClassGroup t2Atlas P3) := F₁ ⊔ F₂
  -- Compute `h = ι * (g * ι * g⁻¹) = mk (hShearPD 1) ∈ F`!
  have hh_eq : mk (hShearPD 1) = ι * (g * ι * g⁻¹) := by
    let p1 := pdMul isOrientedSurfaceAtlas_t2 iotaPD (pdInv tauPD)
    let p2 := pdMul isOrientedSurfaceAtlas_t2 tauPD p1
    have hm1 : mk p1 = ι * g⁻¹ := hmul.2 _ _ _ fun _ => rfl
    have hm2 : mk p2 = g * (ι * g⁻¹) := by rw [← hm1]; exact hmul.2 _ _ _ fun _ => rfl
    have hgi : g * ι * g⁻¹ = mk p2 := (mul_assoc g ι g⁻¹).trans hm2.symm
    rw [hgi]
    refine hmul.2 iotaPD p2 (hShearPD 1) fun x => ?_
    rcases x with ⟨x1, x2⟩
    change (x1, x2 + ((-(1 : ℤ) * s1Bump x1 : ℝ) : S1)) =
      (-(-x1), -(-(x2 - ((2⁻¹ * s1Bump x1 : ℝ) : S1)) + ((2⁻¹ * s1Bump (-x1) : ℝ) : S1)))
    simp only [Int.cast_one, neg_one_mul, s1Bump_neg]
    refine Prod.ext (neg_neg x1).symm ?_
    have hadd : ((2⁻¹ * s1Bump x1 : ℝ) : S1) + ((2⁻¹ * s1Bump x1 : ℝ) : S1) =
        ((s1Bump x1 : ℝ) : S1) := by
      rw [← QuotientAddGroup.mk_add]; congr 1; ring
    calc x2 + ((-s1Bump x1 : ℝ) : S1)
        = x2 - ((s1Bump x1 : ℝ) : S1) := by rw [QuotientAddGroup.mk_neg, sub_eq_add_neg]
      _ = -(-(x2 - ((2⁻¹ * s1Bump x1 : ℝ) : S1)) + ((2⁻¹ * s1Bump x1 : ℝ) : S1)) := by
          rw [neg_sub, sub_add_eq_add_sub, add_comm ((2⁻¹ * s1Bump x1 : ℝ) : S1),
            add_sub_assoc, ← hadd]; abel
  have hh_pow : ∀ k : ℕ, (mk (hShearPD 1)) ^ k = mk (hShearPD (k : ℤ)) := by
    intro k
    induction k with
    | zero =>
      symm
      exact hmul.1 (hShearPD 0) fun p => by
        simp [hShearPD, shearHomeo, show ((0 : ℝ) : S1) = 0 from rfl]
    | succ k ih =>
      rw [pow_succ, ih]
      symm
      refine hmul.2 (hShearPD (k : ℤ)) (hShearPD 1) (hShearPD ((k + 1 : ℕ) : ℤ)) fun p => ?_
      change (p.1, p.2 + ((-(((k + 1 : ℕ) : ℤ) : ℝ) * s1Bump p.1 : ℝ) : S1)) =
        (p.1, (p.2 + ((-((1 : ℤ) : ℝ) * s1Bump p.1 : ℝ) : S1)) +
          ((-((k : ℤ) : ℝ) * s1Bump p.1 : ℝ) : S1))
      refine Prod.ext rfl ?_
      rw [add_assoc]; refine (congrArg (p.2 + ·) ?_).symm
      rw [← QuotientAddGroup.mk_add]; congr 1; push_cast; ring
  have hh_mem : mk (hShearPD 1) ∈ F := by
    rw [hh_eq]
    refine F.mul_mem (Subgroup.mem_sup_left (Subgroup.mem_zpowers ι)) ?_
    exact Subgroup.mem_sup_right ⟨ι, Subgroup.mem_zpowers ι, rfl⟩
  have hF_inf : Infinite F := by
    refine Infinite.of_injective (fun n : ℕ => (⟨mk (hShearPD 1), hh_mem⟩ : F) ^ n) ?_
    intro a b hab
    by_contra hne
    have hval : (mk (hShearPD 1)) ^ a = (mk (hShearPD 1)) ^ b := by
      simpa using congrArg Subtype.val hab
    have hkill : ∀ {u v : ℕ}, u < v → (mk (hShearPD 1)) ^ u = (mk (hShearPD 1)) ^ v → False := by
      intro u v huv heq
      have hdiff : (mk (hShearPD 1)) ^ (v - u) = 1 := by
        have hv : v = u + (v - u) := (Nat.add_sub_of_le huv.le).symm
        conv_lhs at heq => rw [← mul_one ((mk (hShearPD 1)) ^ u)]
        conv_rhs at heq => rw [hv, pow_add]
        exact (mul_left_cancel heq).symm
      rw [hh_pow] at hdiff
      exact hShear_not_isotopic_one (Nat.sub_pos_of_lt huv) (Quotient.exact hdiff.symm)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hkill hlt hval
    · exact hkill hgt hval.symm
  -- Apply `main` and refute `IsPseudoAnosov` for every `φ ∈ F`!
  obtain ⟨φ, hφF, hφ_pa⟩ := hmain T2 t2Atlas P3 grp isOrientedSurfaceAtlas_t2
    p3_finite p3_nonempty ⟨gamma1, isEssentialSCC_gamma1⟩ hmul F₁ g hF₁_fin hF_inf
  have hF_le : F ≤ curvePairSubgroup := by
    refine sup_le ?_ ?_
    · rw [Subgroup.zpowers_le]; exact iota_mem_curvePair
    · rintro _ ⟨x, hx, rfl⟩
      have hx' : x ∈ curvePairSubgroup := (show F₁ ≤ curvePairSubgroup from Subgroup.zpowers_le.mpr iota_mem_curvePair) hx
      exact curvePairSubgroup.mul_mem
        (curvePairSubgroup.mul_mem tau_mem_curvePair hx')
        (curvePairSubgroup.inv_mem tau_mem_curvePair)
  exact not_isPseudoAnosov_of_mem_curvePair (hF_le hφF) hφ_pa

end Mo172531Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_172531.main) :=
  Mo172531Disproof.disproof
