import OMAReductions.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
Standalone Mathlib-only proof of
`PoincareConjecture.poincare_conjecture.R1.H3.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3`:
Compact Simplex PL Inverse Theorem.

Every continuous injective forward piecewise-affine map `α : Δ_d → M` from the standard
`d`-simplex into a T2 charted 3-manifold admits a piecewise-affine left inverse on `α '' Δ_d`.

Proof outline (100% pure Mathlib):
1. Convexity of compact H-polytopes implies every vector in `vectorSpan ℝ C` has the form
   `t • (u₁ - u₂)` with `u₁, u₂ ∈ C`, so any affine map `F : A →ᵃ[ℝ] B` injective on `C` has
   linear part injective on `vectorSpan ℝ C`.
2. Choosing a finite-dimensional complement `U'` of `U := (vectorSpan ℝ C).map F.linear` in `B`,
   we construct an explicit affine left inverse `G : B →ᵃ[ℝ] A` and linear annihilators of `U`,
   showing `F '' C = {w | w - F x₀ ∈ U ∧ G w ∈ C}` is an explicit compact H-polytope.
3. Shrinking a local H-polytope cover of `x ∈ Δ_d` into `α ⁻¹' (a.chartAt (α x)).source` and
   applying compact-to-T2 continuity of `Function.invFunOn α (Δ_d)` yields a local H-polytope
   cover of `a.chartAt y y` in `(a.chartAt y).symm ⁻¹' (α '' Δ_d)` on which `α' ∘ (a.chartAt y).symm`
   is piecewise-affine.
-/

open Set Topology Filter
open scoped Manifold Topology

section CompactSimplexPLInverse

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev V (d : ℕ) := Fin (d + 1) → ℝ
private abbrev Δ (d : ℕ) := stdSimplex ℝ (Fin (d + 1))

private def HP {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (C : Set A) : Prop :=
  IsCompact C ∧ ∃ (k : ℕ) (l : Fin k → A →ₗ[ℝ] ℝ) (c : Fin k → ℝ), C = {x | ∀ i, l i x ≤ c i}

private def PA {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (f : A → B) (s : Set A) (x : A) : Prop :=
  ∃ (m : ℕ) (C : Fin m → Set A) (F : Fin m → A →ᵃ[ℝ] B),
    (∀ i, HP (C i) ∧ C i ⊆ s ∧ EqOn f (F i) (C i)) ∧ (⋃ i, C i) ∈ 𝓝[s] x

section LinearPolytopeTools

variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

private lemma hp_empty : HP (∅ : Set A) := by
  refine ⟨isCompact_empty, 1, fun _ => 0, fun _ => -1, ?_⟩
  ext x
  simp

private lemma hp_inter {K L : Set A} (hK : HP K) (hL : HP L) : HP (K ∩ L) := by
  obtain ⟨hKc, k₁, l₁, c₁, rfl⟩ := hK
  obtain ⟨hLc, k₂, l₂, c₂, rfl⟩ := hL
  refine ⟨hKc.inter_right hLc.isClosed, k₁ + k₂,
    fun i => Sum.elim l₁ l₂ (finSumFinEquiv.symm i),
    fun i => Sum.elim c₁ c₂ (finSumFinEquiv.symm i), ?_⟩
  ext x
  simp only [mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩ i
    cases hi : finSumFinEquiv.symm i with
    | inl i₁ => simpa [hi] using h1 i₁
    | inr i₂ => simpa [hi] using h2 i₂
  · intro h
    refine ⟨fun i₁ => ?_, fun i₂ => ?_⟩
    · simpa using h (finSumFinEquiv (Sum.inl i₁))
    · simpa using h (finSumFinEquiv (Sum.inr i₂))

private lemma hp_convex {C : Set A} (hC : HP C) : Convex ℝ C := by
  obtain ⟨_, k, l, c, rfl⟩ := hC
  intro x hx y hy a b ha hb hab i
  rw [map_add, map_smul, map_smul]
  change a * l i x + b * l i y ≤ c i
  calc
    a * l i x + b * l i y ≤ a * c i + b * c i :=
      add_le_add (mul_le_mul_of_nonneg_left (hx i) ha) (mul_le_mul_of_nonneg_left (hy i) hb)
    _ = c i := by rw [← add_mul, hab, one_mul]

private lemma hp_basis_box [FiniteDimensional ℝ A] (a : A) {r : ℝ} :
    let b := Module.finBasis ℝ A
    HP {x : A | ∀ i, b.repr x i ≤ b.repr a i + r ∧ -(b.repr x i) ≤ -(b.repr a i) + r} := by
  intro b
  let e : A ≃L[ℝ] (Fin (Module.finrank ℝ A) → ℝ) := b.equivFun.toContinuousLinearEquiv
  have hset : {x : A | ∀ i, b.repr x i ≤ b.repr a i + r ∧ -(b.repr x i) ≤ -(b.repr a i) + r} =
      e.symm '' Set.pi Set.univ (fun i => Set.Icc (b.repr a i - r) (b.repr a i + r)) := by
    ext x
    constructor
    · intro hx
      refine ⟨e x, fun i _ => ?_, e.symm_apply_apply x⟩
      change b.repr x i ∈ Set.Icc (b.repr a i - r) (b.repr a i + r)
      exact ⟨by linarith [(hx i).2], (hx i).1⟩
    · rintro ⟨y, hy, rfl⟩ i
      have hyi := hy i (mem_univ i)
      have heq : b.repr (e.symm y) i = y i := by
        change e (e.symm y) i = y i
        rw [e.apply_symm_apply]
      rw [heq]
      exact ⟨hyi.2, by linarith [hyi.1]⟩
  have hcomp : IsCompact
      {x : A | ∀ i, b.repr x i ≤ b.repr a i + r ∧ -(b.repr x i) ≤ -(b.repr a i) + r} := by
    rw [hset]
    exact (isCompact_univ_pi fun _ => isCompact_Icc).image e.symm.continuous
  let n := Module.finrank ℝ A
  let coord (i : Fin n) : A →ₗ[ℝ] ℝ := (LinearMap.proj i).comp b.equivFun.toLinearMap
  refine ⟨hcomp, n + n,
    fun j => Sum.elim coord (fun i => -(coord i)) (finSumFinEquiv.symm j),
    fun j => Sum.elim (fun i => b.repr a i + r) (fun i => -(b.repr a i) + r)
      (finSumFinEquiv.symm j), ?_⟩
  ext x
  simp only [mem_ofPred_eq]
  constructor
  · intro hx j
    cases hj : finSumFinEquiv.symm j with
    | inl i => simpa [hj, coord, b.equivFun_apply] using (hx i).1
    | inr i => simpa [hj, coord, b.equivFun_apply] using (hx i).2
  · intro hx i
    have h1 := hx (finSumFinEquiv (Sum.inl i))
    have h2 := hx (finSumFinEquiv (Sum.inr i))
    simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, coord,
      LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.equivFun_apply, LinearMap.proj_apply,
      LinearMap.neg_apply] at h1 h2
    exact ⟨h1, h2⟩

private lemma exists_hp_mem_nhds_subset [FiniteDimensional ℝ A] {a : A} {U : Set A}
    (hU : U ∈ 𝓝 a) : ∃ K : Set A, HP K ∧ K ∈ 𝓝 a ∧ K ⊆ U := by
  let b := Module.finBasis ℝ A
  let e : A ≃L[ℝ] (Fin (Module.finrank ℝ A) → ℝ) := b.equivFun.toContinuousLinearEquiv
  have hpre : e.symm ⁻¹' U ∈ 𝓝 (e a) := by
    have hc : ContinuousAt e.symm (e a) := e.symm.continuous.continuousAt
    exact hc.preimage_mem_nhds (by simpa [e.symm_apply_apply] using hU)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hpre
  let r' := r / 2
  have hr' : 0 < r' := half_pos hr
  let K : Set A :=
    {x : A | ∀ i, b.repr x i ≤ b.repr a i + r' ∧ -(b.repr x i) ≤ -(b.repr a i) + r'}
  refine ⟨K, hp_basis_box a, ?_, ?_⟩
  · have hopen : IsOpen {x : A | ∀ i, b.repr x i < b.repr a i + r' ∧
        -(b.repr x i) < -(b.repr a i) + r'} := by
      have heq : {x : A | ∀ i, b.repr x i < b.repr a i + r' ∧
            -(b.repr x i) < -(b.repr a i) + r'} =
          ⋂ i, ({x : A | e x i < b.repr a i + r'} ∩ {x : A | -(e x i) < -(b.repr a i) + r'}) := by
        ext x
        simp [e, Module.Basis.equivFun_apply]
      rw [heq]
      refine isOpen_iInter_of_finite fun i => IsOpen.inter ?_ ?_
      · exact isOpen_lt ((continuous_apply i).comp e.continuous) continuous_const
      · exact isOpen_lt ((continuous_apply i).comp e.continuous).neg continuous_const
    refine Filter.mem_of_superset (hopen.mem_nhds fun i => ⟨by linarith, by linarith⟩) ?_
    intro x hx i
    exact ⟨(hx i).1.le, (hx i).2.le⟩
  · intro x hx
    have hdist : dist (e x) (e a) < r := by
      rw [dist_pi_lt_iff hr]
      intro i
      rw [Real.dist_eq, abs_lt]
      have h1 := (hx i).1
      have h2 := (hx i).2
      change e x i ≤ e a i + r' at h1
      change -(e x i) ≤ -(e a i) + r' at h2
      dsimp only [r'] at h1 h2
      constructor <;> linarith
    have hmem := hball hdist
    simpa [e.symm_apply_apply] using hmem

private lemma mem_vectorSpan_of_convex {C : Set A} (hC : Convex ℝ C) {v : A}
    (hv : v ∈ vectorSpan ℝ C) :
    v = 0 ∨ ∃ (t : ℝ) (u₁ u₂ : A), u₁ ∈ C ∧ u₂ ∈ C ∧ v = t • (u₁ - u₂) := by
  let S : Submodule ℝ A :=
    { carrier := {w : A | w = 0 ∨ ∃ (t : ℝ) (u₁ u₂ : A), u₁ ∈ C ∧ u₂ ∈ C ∧ w = t • (u₁ - u₂)}
      zero_mem' := Or.inl rfl
      smul_mem' := fun r w hw => by
        rcases hw with rfl | ⟨t, u₁, u₂, hu₁, hu₂, rfl⟩
        · exact Or.inl (smul_zero r)
        · exact Or.inr ⟨r * t, u₁, u₂, hu₁, hu₂, (mul_smul r t _).symm⟩
      add_mem' := fun {w₁ w₂} hw₁ hw₂ => by
        have hpos : ∀ {w : A}, (w = 0 ∨ ∃ (t : ℝ) (u₁ u₂ : A), u₁ ∈ C ∧ u₂ ∈ C ∧ w = t • (u₁ - u₂)) →
            w = 0 ∨ ∃ (t : ℝ) (u₁ u₂ : A), 0 < t ∧ u₁ ∈ C ∧ u₂ ∈ C ∧ w = t • (u₁ - u₂) := by
          intro w hw
          rcases hw with rfl | ⟨t, u₁, u₂, hu₁, hu₂, rfl⟩
          · exact Or.inl rfl
          · rcases lt_trichotomy t 0 with hlt | rfl | hgt
            · refine Or.inr ⟨-t, u₂, u₁, neg_pos.mpr hlt, hu₂, hu₁, ?_⟩
              rw [neg_smul, ← smul_neg, neg_sub]
            · exact Or.inl (zero_smul ℝ _)
            · exact Or.inr ⟨t, u₁, u₂, hgt, hu₁, hu₂, rfl⟩
        rcases hpos hw₁ with rfl | ⟨s, u₁, u₂, hs, hu₁, hu₂, rfl⟩
        · simpa using hw₂
        · rcases hpos hw₂ with rfl | ⟨t, z₁, z₂, ht, hz₁, hz₂, rfl⟩
          · exact Or.inr ⟨s, u₁, u₂, hu₁, hu₂, by simp⟩
          · have hst : 0 < s + t := add_pos hs ht
            let a := s / (s + t)
            let b := t / (s + t)
            have ha : 0 ≤ a := div_nonneg hs.le hst.le
            have hb : 0 ≤ b := div_nonneg ht.le hst.le
            have hab : a + b = 1 := by
              dsimp only [a, b]
              rw [← add_div, div_self hst.ne']
            refine Or.inr ⟨s + t, a • u₁ + b • z₁, a • u₂ + b • z₂,
              hC hu₁ hz₁ ha hb hab, hC hu₂ hz₂ ha hb hab, ?_⟩
            have h1 : (s + t) * a = s := mul_div_cancel₀ s hst.ne'
            have h2 : (s + t) * b = t := mul_div_cancel₀ t hst.ne'
            simp only [smul_sub, smul_add, smul_smul, h1, h2]
            abel }
  have hle : vectorSpan ℝ C ≤ S := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    exact Or.inr ⟨1, u₁, u₂, hu₁, hu₂, by simp [vsub_eq_sub]⟩
  exact hle hv

private lemma linear_injective_on_vectorSpan {C : Set A} (hC : Convex ℝ C)
    {F : A →ᵃ[ℝ] B} (hFinj : InjOn F C) :
    Function.Injective (F.linear.domRestrict (vectorSpan ℝ C)) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨v, hv⟩ hfv
  apply Subtype.ext
  change v = 0
  rcases mem_vectorSpan_of_convex hC hv with rfl | ⟨t, u₁, u₂, hu₁, hu₂, rfl⟩
  · rfl
  · rcases eq_or_ne t 0 with rfl | ht
    · exact zero_smul ℝ _
    · have h0 : t • F.linear (u₁ - u₂) = 0 := by
        simpa only [LinearMap.domRestrict_apply, map_smul] using hfv
      have hlin0 : F.linear (u₁ - u₂) = 0 := (smul_eq_zero.mp h0).resolve_left ht
      have hFeq : F u₁ = F u₂ := by
        have hsub : F u₁ - F u₂ = F.linear (u₁ - u₂) := by
          simpa [vsub_eq_sub] using (F.linearMap_vsub u₁ u₂).symm
        exact sub_eq_zero.mp (hsub.trans hlin0)
      rw [hFinj hu₁ hu₂ hFeq, sub_self, smul_zero]

private lemma hp_image_and_affine_inv [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
    {C : Set A} (hC : HP C) {F : A →ᵃ[ℝ] B} (hFinj : InjOn F C) :
    ∃ G : B →ᵃ[ℝ] A, HP (F '' C) ∧ ∀ u ∈ C, G (F u) = u := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨AffineMap.const ℝ B 0, by simpa using (hp_empty (A := B)), fun _ h => False.elim h⟩
  · let W : Submodule ℝ A := vectorSpan ℝ C
    let fW : W →ₗ[ℝ] B := F.linear.domRestrict W
    have hfWinj : Function.Injective fW := linear_injective_on_vectorSpan (hp_convex hC) hFinj
    let U : Submodule ℝ B := LinearMap.range fW
    let eW : W ≃ₗ[ℝ] U := LinearEquiv.ofInjective fW hfWinj
    obtain ⟨U', hcompl⟩ := Submodule.exists_isCompl U
    let projU : B →ₗ[ℝ] U := U.projectionOnto U' hcompl
    let projU' : B →ₗ[ℝ] U' := U'.projectionOnto U hcompl.symm
    let L : B →ₗ[ℝ] A := W.subtype.comp (eW.symm.toLinearMap.comp projU)
    let G : B →ᵃ[ℝ] A :=
      { toFun := fun w => x₀ + L (w - F x₀)
        linear := L
        map_vadd' := fun p v => by
          simp only [vadd_eq_add]
          rw [show v + p - F x₀ = v + (p - F x₀) by abel, map_add]
          abel }
    have hGF : ∀ u ∈ C, G (F u) = u := by
      intro u hu
      have huW : u - x₀ ∈ W := by simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hu hx₀
      have hFu : F u - F x₀ = fW ⟨u - x₀, huW⟩ := by
        simpa [fW, vsub_eq_sub] using (F.linearMap_vsub u x₀).symm
      have hproj : projU (F u - F x₀) = eW ⟨u - x₀, huW⟩ := by
        have hmem : F u - F x₀ ∈ U := ⟨⟨u - x₀, huW⟩, hFu.symm⟩
        apply Subtype.ext
        have h1 : (projU (F u - F x₀) : B) = F u - F x₀ := by
          have := Submodule.projectionOnto_apply_left hcompl ⟨F u - F x₀, hmem⟩
          exact congrArg Subtype.val this
        rw [h1, hFu]
        rfl
      change x₀ + W.subtype (eW.symm (projU (F u - F x₀))) = u
      rw [hproj, eW.symm_apply_apply]
      change x₀ + (u - x₀) = u
      abel
    have himg_eq : F '' C = {w : B | w - F x₀ ∈ U ∧ G w ∈ C} := by
      ext w
      constructor
      · rintro ⟨u, hu, rfl⟩
        have huW : u - x₀ ∈ W := by simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hu hx₀
        have hFu : F u - F x₀ = fW ⟨u - x₀, huW⟩ := by
          simpa [fW, vsub_eq_sub] using (F.linearMap_vsub u x₀).symm
        exact ⟨⟨⟨u - x₀, huW⟩, hFu.symm⟩, (hGF u hu).symm ▸ hu⟩
      · rintro ⟨hwU, hGwC⟩
        refine ⟨G w, hGwC, ?_⟩
        have hproj : projU (w - F x₀) = ⟨w - F x₀, hwU⟩ :=
          Submodule.projectionOnto_apply_left hcompl ⟨w - F x₀, hwU⟩
        let z : W := eW.symm ⟨w - F x₀, hwU⟩
        have hGw : G w - x₀ = z.1 := by
          change x₀ + W.subtype (eW.symm (projU (w - F x₀))) - x₀ = z.1
          rw [hproj]
          change x₀ + z.1 - x₀ = z.1
          abel
        have hFz : F.linear z.1 = w - F x₀ := by
          have h1 : fW z = (eW z).1 := rfl
          have h2 : eW z = ⟨w - F x₀, hwU⟩ := eW.apply_symm_apply ⟨w - F x₀, hwU⟩
          simpa [fW, h2] using h1
        have hdiff : F (G w) - F x₀ = F.linear (G w - x₀) := by
          simpa [vsub_eq_sub] using (F.linearMap_vsub (G w) x₀).symm
        rw [hGw, hFz] at hdiff
        exact sub_left_inj.mp hdiff
    obtain ⟨hCc, k, l, c, hCeq⟩ := hC
    let bU' := Module.finBasis ℝ U'
    let r := Module.finrank ℝ U'
    let q (j : Fin r) : B →ₗ[ℝ] ℝ :=
      (LinearMap.proj j).comp (bU'.equivFun.toLinearMap.comp projU')
    have hmemU : ∀ v : B, v ∈ U ↔ ∀ j : Fin r, q j v ≤ 0 ∧ -(q j v) ≤ 0 := by
      intro v
      have hker : projU' v = 0 ↔ v ∈ U :=
        Submodule.projectionOnto_apply_eq_zero_iff hcompl.symm
      rw [← hker]
      constructor
      · intro h0 j
        simp [q, h0]
      · intro hq
        apply bU'.equivFun.injective
        ext j
        have hj := hq j
        simp only [q, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.proj_apply] at hj
        rw [map_zero]
        change bU'.equivFun (projU' v) j = 0
        linarith [hj.1, hj.2]
    have hGlin : ∀ w : B, G w = L w + G 0 := fun w => by
      simpa [G, vadd_eq_add] using G.map_vadd 0 w
    refine ⟨G, ?_, hGF⟩
    refine ⟨hCc.image F.continuous_of_finiteDimensional, k + (r + r),
      fun i => Sum.elim (fun s => (l s).comp L)
        (fun t => Sum.elim q (fun j => -(q j)) (finSumFinEquiv.symm t))
        (finSumFinEquiv.symm i),
      fun i => Sum.elim (fun s => c s - l s (G 0))
        (fun t => Sum.elim (fun j => q j (F x₀)) (fun j => -(q j (F x₀))) (finSumFinEquiv.symm t))
        (finSumFinEquiv.symm i), ?_⟩
    rw [himg_eq]
    ext w
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨hwU, hGwC⟩ i
      cases hi : finSumFinEquiv.symm i with
      | inl s =>
        simp only [Sum.elim_inl, LinearMap.comp_apply]
        rw [hCeq] at hGwC
        have hs := hGwC s
        rw [hGlin w, map_add] at hs
        linarith
      | inr t =>
        simp only [Sum.elim_inr]
        cases ht : finSumFinEquiv.symm t with
        | inl j =>
          simp only [Sum.elim_inl]
          have hq := ((hmemU (w - F x₀)).mp hwU j).1
          rw [map_sub] at hq
          linarith
        | inr j =>
          simp only [Sum.elim_inr, LinearMap.neg_apply]
          have hq := ((hmemU (w - F x₀)).mp hwU j).2
          rw [map_sub] at hq
          linarith
    · intro h
      refine ⟨(hmemU (w - F x₀)).mpr fun j => ?_, ?_⟩
      · have h1 := h (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inl j))))
        have h2 := h (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inr j))))
        simp only [Equiv.symm_apply_apply, Sum.elim_inr, Sum.elim_inl, LinearMap.neg_apply] at h1 h2
        rw [map_sub]
        exact ⟨by linarith, by linarith⟩
      · rw [hCeq]
        intro s
        have hs := h (finSumFinEquiv (Sum.inl s))
        simp only [Equiv.symm_apply_apply, Sum.elim_inl, LinearMap.comp_apply] at hs
        rw [hGlin w, map_add]
        linarith

private lemma continuousOn_inv_of_compact {M : Type} [TopologicalSpace M] [T2Space M]
    {d : ℕ} {α : V d → M} {α' : M → V d} (hαc : ContinuousOn α (Δ d))
    (hleft : LeftInvOn α' α (Δ d)) : ContinuousOn α' (α '' Δ d) := by
  rw [continuousOn_iff_isClosed]
  intro C hC
  have hcomp : IsCompact (α '' (C ∩ Δ d)) :=
    ((isCompact_stdSimplex ℝ (Fin (d + 1))).inter_left hC).image_of_continuousOn
      (hαc.mono inter_subset_right)
  refine ⟨α '' (C ∩ Δ d), hcomp.isClosed, ?_⟩
  ext y
  simp only [mem_inter_iff, mem_preimage, mem_image]
  constructor
  · rintro ⟨hyC, x, hxΔ, rfl⟩
    have hxC : x ∈ C := by rwa [hleft hxΔ] at hyC
    exact ⟨⟨x, ⟨hxC, hxΔ⟩, rfl⟩, ⟨x, hxΔ, rfl⟩⟩
  · rintro ⟨⟨x, ⟨hxC, hxΔ⟩, rfl⟩, -⟩
    exact ⟨by rwa [hleft hxΔ], ⟨x, hxΔ, rfl⟩⟩

end LinearPolytopeTools

end CompactSimplexPLInverse

theorem OMA.solution :
    OMA.R_PoincareConjecture_poincare_conjecture_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  classical
  intro M _ _ a d α hαc hαinj hαpa
  let α' : M → V d := Function.invFunOn α (Δ d)
  have hleft : LeftInvOn α' α (Δ d) := hαinj.leftInvOn_invFunOn
  have hα'c : ContinuousOn α' (α '' Δ d) := continuousOn_inv_of_compact hαc hleft
  refine ⟨α', hleft, ?_⟩
  rintro _ ⟨x, hxΔ, rfl⟩
  let e := a.chartAt (α x)
  have hxe : α x ∈ e.source := a.mem_chart_source (α x)
  obtain ⟨m, C, F, hCF, hCmem⟩ := hαpa x hxΔ
  have hpre : α ⁻¹' e.source ∈ 𝓝[Δ d] x :=
    (hαc x hxΔ).preimage_mem_nhdsWithin (e.open_source.mem_nhds hxe)
  obtain ⟨U₀, hU₀open, hxU₀, hU₀sub⟩ := mem_nhdsWithin.mp hpre
  obtain ⟨K₀, hK₀hp, hK₀nhds, hK₀sub⟩ := exists_hp_mem_nhds_subset (hU₀open.mem_nhds hxU₀)
  let C' : Fin m → Set (V d) := fun i => C i ∩ K₀
  have hC'hp : ∀ i, HP (C' i) := fun i => hp_inter (hCF i).1 hK₀hp
  have hC'subΔ : ∀ i, C' i ⊆ Δ d := fun i => inter_subset_left.trans (hCF i).2.1
  have hC'src : ∀ i, ∀ u ∈ C' i, α u ∈ e.source :=
    fun i u hu => hU₀sub ⟨hK₀sub hu.2, hC'subΔ i hu⟩
  have hC'eq : ∀ i, EqOn (e ∘ α) (F i) (C' i) := fun i => (hCF i).2.2.mono inter_subset_left
  have hC'inj : ∀ i, InjOn (F i) (C' i) := by
    intro i u hu v hv hFuv
    have heuv : e (α u) = e (α v) := (hC'eq i hu).trans (hFuv.trans (hC'eq i hv).symm)
    exact hαinj (hC'subΔ i hu) (hC'subΔ i hv) (e.injOn (hC'src i u hu) (hC'src i v hv) heuv)
  have hC'mem : (⋃ i, C' i) ∈ 𝓝[Δ d] x := by
    have hu : (⋃ i, C' i) = (⋃ i, C i) ∩ K₀ := by
      ext u
      simp [C']
    rw [hu]
    exact Filter.inter_mem hCmem (mem_nhdsWithin_of_mem_nhds hK₀nhds)
  have hinv_piece : ∀ i : Fin m, ∃ G : E3 →ᵃ[ℝ] V d, HP (F i '' C' i) ∧
      ∀ u ∈ C' i, G (F i u) = u := fun i => hp_image_and_affine_inv (hC'hp i) (hC'inj i)
  choose G hDhp hGF using hinv_piece
  refine ⟨m, fun i => F i '' C' i, G, fun i => ⟨hDhp i, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    change e.symm (F i u) ∈ α '' Δ d
    rw [← hC'eq i hu, Function.comp_apply, e.left_inv (hC'src i u hu)]
    exact ⟨u, hC'subΔ i hu, rfl⟩
  · rintro _ ⟨u, hu, rfl⟩
    change α' (e.symm (F i u)) = G i (F i u)
    have h1 : F i u = e (α u) := (hC'eq i hu).symm
    rw [h1, e.left_inv (hC'src i u hu), hleft (hC'subΔ i hu), ← h1, hGF i u hu]
  · obtain ⟨O, hOopen, hxO, hOsub⟩ := mem_nhdsWithin.mp hC'mem
    have hα'pre : α' ⁻¹' O ∈ 𝓝[α '' Δ d] (α x) := by
      have hcont := hα'c (α x) ⟨x, hxΔ, rfl⟩
      exact hcont.preimage_mem_nhdsWithin (by rw [hleft hxΔ]; exact hOopen.mem_nhds hxO)
    obtain ⟨O', hO'open, hxO', hO'sub⟩ := mem_nhdsWithin.mp hα'pre
    refine mem_nhdsWithin.mpr ⟨e.target ∩ e.symm ⁻¹' O', e.isOpen_inter_preimage_symm hO'open,
      ⟨e.map_source hxe, by change e.symm (e (α x)) ∈ O'; rw [e.left_inv hxe]; exact hxO'⟩, ?_⟩
    rintro w ⟨⟨hw1, hw2⟩, hw3⟩
    have hα'mem : α' (e.symm w) ∈ O := hO'sub ⟨hw2, hw3⟩
    obtain ⟨u, huΔ, huw⟩ := hw3
    have huO : u ∈ O := by rwa [← huw, hleft huΔ] at hα'mem
    obtain ⟨i, hui⟩ := mem_iUnion.mp (hOsub ⟨huO, huΔ⟩)
    refine mem_iUnion.mpr ⟨i, u, hui, ?_⟩
    rw [← hC'eq i hui, Function.comp_apply, huw, e.right_inv hw1]
