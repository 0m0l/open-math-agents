import OMAStatements.S_mo_323910

namespace OMA.S_mo_323910.Proof

open Set Topology
open scoped NNReal

private lemma gluing (X : Type) [MetricSpace X] : Gluing X := by
  intro ι U hU hcov s hcompat
  have hex : ∀ x : X, ∃ i, x ∈ U i := by
    intro x
    apply mem_iUnion.mp
    rw [hcov]
    exact mem_univ x
  choose i hi using hex
  let f : X → ℝ := fun x => (s (i x)).val ⟨x, hi x⟩
  have heq : ∀ j (x : U j), f x.val = (s j).val x :=
    fun j x => hcompat (i x.val) j x.val (hi x.val) x.prop
  have hf : LocallyLipschitz f := by
    intro x
    obtain ⟨K, t, ht, hKt⟩ := (s (i x)).prop ⟨x, hi x⟩
    rw [nhds_subtype_eq_comap, Filter.mem_comap] at ht
    obtain ⟨v, hv, hvt⟩ := ht
    refine ⟨K, v ∩ U (i x), Filter.inter_mem hv ((hU _).mem_nhds (hi x)), ?_⟩
    apply LipschitzOnWith.of_dist_le_mul
    intro y hy z hz
    rw [heq (i x) ⟨y, hy.2⟩, heq (i x) ⟨z, hz.2⟩]
    exact hKt.dist_le_mul ⟨y, hy.2⟩ (hvt hy.1) ⟨z, hz.2⟩ (hvt hz.1)
  refine ⟨⟨f, hf⟩, heq, ?_⟩
  intro g hg
  apply Subtype.ext
  funext x
  exact hg (i x) ⟨x, hi x⟩

private noncomputable def constHom (X : Type) [MetricSpace X] : ℝ →+* L X where
  toFun c := ⟨fun _ => c, LocallyLipschitz.const c⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma character_const {X : Type} [MetricSpace X] (χ : L X →+* ℝ) (c : ℝ) :
    χ (constHom X c) = c :=
  Real.ringHom_apply (χ.comp (constHom X)) c

private lemma locallyLipschitz_inv_of_ne_zero {X : Type} [MetricSpace X]
    {f : X → ℝ} (hf : LocallyLipschitz f) (h0 : ∀ x, f x ≠ 0) :
    LocallyLipschitz (fun x => (f x)⁻¹) := by
  intro x
  obtain ⟨K, t, ht, hKt⟩ := hf x
  have hinv : ContDiffAt ℝ 1 Inv.inv (f x) := contDiffAt_inv ℝ (h0 x)
  obtain ⟨M, u, hu, hMu⟩ := hinv.exists_lipschitzOnWith
  refine ⟨M * K, t ∩ f ⁻¹' u, Filter.inter_mem ht (hf.continuous.continuousAt hu), ?_⟩
  exact hMu.comp (hKt.mono inter_subset_left) (fun _ hy => hy.2)

private lemma character_exists_zero {X : Type} [MetricSpace X]
    (χ : L X →+* ℝ) (a : L X) (ha : χ a = 0) :
    ∃ x : X, ev x a = 0 := by
  by_contra h
  have h0 : ∀ x, a.val x ≠ 0 := fun x hx => h ⟨x, hx⟩
  let b : L X := ⟨fun x => (a.val x)⁻¹, locallyLipschitz_inv_of_ne_zero a.prop h0⟩
  have hab : a * b = 1 := by
    apply Subtype.ext
    funext x
    exact mul_inv_cancel₀ (h0 x)
  have he := congrArg χ hab
  rw [map_mul, ha, zero_mul, map_one] at he
  exact zero_ne_one he

private noncomputable def coord {n : ℕ} (S : Set (Plane n)) (i : Fin n) : L ↥S :=
  ⟨fun x => x.val i,
    LipschitzWith.locallyLipschitz (K := 1) (by
      rw [lipschitzWith_iff_dist_le_mul]
      intro x y
      simp only [NNReal.coe_one, one_mul]
      exact dist_le_pi_dist x.val y.val i)⟩

private lemma ev_injective {n : ℕ} {S : Set (Plane n)} {x y : S} (h : ev x = ev y) : x = y := by
  apply Subtype.ext
  funext i
  exact DFunLike.congr_fun h (coord S i)

private lemma character_eq_ev {n : ℕ} (S : Set (Plane n)) (χ : L ↥S →+* ℝ) :
    ∃ x : S, χ = ev x := by
  have common : ∀ a : L ↥S, ∃ x : S, ev x a = χ a ∧
      ∀ i : Fin n, x.val i = χ (coord S i) := by
    intro a
    let d := fun b : L ↥S => b - constHom ↥S (χ b)
    let g := d a ^ 2 + ∑ i : Fin n, d (coord S i) ^ 2
    have hg : χ g = 0 := by
      simp [g, d, map_sum, character_const]
    obtain ⟨x, hx⟩ := character_exists_zero χ g hg
    simp only [g, d, map_add, map_sum, map_pow, map_sub, character_const] at hx
    obtain ⟨ha, hs⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp hx
    refine ⟨x, sub_eq_zero.mp (sq_eq_zero_iff.mp ha), ?_⟩
    intro i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hs i
      (Finset.mem_univ i)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hi)
  obtain ⟨x, _, hx⟩ := common 0
  refine ⟨x, ?_⟩
  apply RingHom.ext
  intro a
  obtain ⟨y, ha, hy⟩ := common a
  have hyx : y = x := Subtype.ext (funext fun i => (hy i).trans (hx i).symm)
  subst y
  exact ha.symm

private lemma hom_reconstruction (n : ℕ) (S : Set (Plane n))
    (X : Type) [MetricSpace X] (φ : L ↥S →+* L X) :
    ∃! f : X → S, LocallyLipschitz f ∧
      ∀ (a : L ↥S) (x : X), (φ a).val x = a.val (f x) := by
  choose f hchar using fun x : X => character_eq_ev S ((ev x).comp φ)
  have heq : ∀ (a : L ↥S) (x : X), (φ a).val x = a.val (f x) :=
    fun a x => DFunLike.congr_fun (hchar x) a
  have hf : LocallyLipschitz f := by
    intro x
    have hi : ∀ i : Fin n, ∃ K : ℝ≥0, ∃ t ∈ 𝓝 x, LipschitzOnWith K (φ (coord S i)).val t :=
      fun i => (φ (coord S i)).prop x
    choose K t ht hKt using hi
    let M : ℝ≥0 := Finset.univ.sup K
    refine ⟨M, ⋂ i : Fin n, t i, Filter.iInter_mem.mpr ht, ?_⟩
    apply LipschitzOnWith.of_dist_le_mul
    intro y hy z hz
    change dist (f y).val (f z).val ≤ (M : ℝ) * dist y z
    apply (dist_pi_le_iff (mul_nonneg M.2 dist_nonneg)).mpr
    intro i
    change dist ((coord S i).val (f y)) ((coord S i).val (f z)) ≤ _
    rw [← heq, ← heq]
    have hle : K i ≤ M := Finset.le_sup (f := K) (Finset.mem_univ i)
    exact ((hKt i).dist_le_mul y (mem_iInter.mp hy i) z (mem_iInter.mp hz i)).trans
      (mul_le_mul_of_nonneg_right (show (K i : ℝ) ≤ (M : ℝ) from hle) dist_nonneg)
  refine ⟨f, ⟨hf, heq⟩, ?_⟩
  intro g hg
  funext x
  apply ev_injective
  apply RingHom.ext
  intro a
  exact (hg.2 a x).symm.trans (heq a x)

private noncomputable def pullbackHom {X Y : Type} [MetricSpace X] [MetricSpace Y]
    (f : X → Y) (hf : LocallyLipschitz f) : L Y →+* L X where
  toFun a := ⟨fun x => a.val (f x), (show LocallyLipschitz a.val from a.prop).comp hf⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma parametrized_iff_characterTest (n : ℕ) (S : Set (Plane n))
    (m : ℕ) (E : Set S) : Parametrized m S E ↔ CharacterTest m S E := by
  constructor
  · rintro ⟨ι, hι, D, f, hlip, hcov⟩
    refine ⟨ι, hι, D, fun i => pullbackHom (f i) (hlip i).choose_spec.locallyLipschitz, ?_⟩
    intro χ hχ
    obtain ⟨x, hx⟩ := character_eq_ev S χ
    have hxE : x ∉ E := fun hmem => hχ x hmem hx
    obtain ⟨i, z, hfz⟩ := hcov x hxE
    refine ⟨i, ev z, ?_⟩
    rw [hx, ← hfz]
    rfl
  · rintro ⟨ι, hι, D, φ, hlift⟩
    choose g hg_lip hg_eq using fun i => (hom_reconstruction n S (D i) (φ i)).exists
    obtain ⟨ℬ, hℬ_count, _, hℬ_basis⟩ := TopologicalSpace.exists_countable_basis (Plane m)
    haveI : Countable ↥ℬ := hℬ_count.to_subtype
    let J : Type := { p : ι × ↥ℬ //
      ∃ K : ℝ≥0, LipschitzWith K (fun z : ↥(D p.1 ∩ p.2.1) => g p.1 ⟨z.1, z.2.1⟩) }
    refine ⟨J, inferInstance, fun j => D j.1.1 ∩ j.1.2.1,
      fun j z => g j.1.1 ⟨z.1, z.2.1⟩, fun j => j.2, ?_⟩
    intro x hxE
    have hχ : ∀ y ∈ E, ev x ≠ ev y := fun y hy h => hxE ((ev_injective h).symm ▸ hy)
    obtain ⟨i, ψ, hψ⟩ := hlift (ev x) hχ
    obtain ⟨z, hz⟩ := character_eq_ev (D i) ψ
    rw [hz] at hψ
    have hgiz : g i z = x := by
      apply ev_injective
      apply RingHom.ext
      intro a
      exact (hg_eq i a z).symm.trans (DFunLike.congr_fun hψ a)
    obtain ⟨K, t, ht, hKt⟩ := hg_lip i z
    rw [nhds_subtype_eq_comap, Filter.mem_comap] at ht
    obtain ⟨v, hv, hvt⟩ := ht
    obtain ⟨B, hBℬ, hzB, hBv⟩ := hℬ_basis.mem_nhds_iff.mp hv
    have hK : LipschitzWith K (fun w : ↥(D i ∩ B) => g i ⟨w.1, w.2.1⟩) := by
      apply LipschitzWith.of_dist_le_mul
      intro w₁ w₂
      exact hKt.dist_le_mul ⟨w₁.1, w₁.2.1⟩ (hvt (hBv w₁.2.2))
        ⟨w₂.1, w₂.2.1⟩ (hvt (hBv w₂.2.2))
    exact ⟨⟨(i, ⟨B, hBℬ⟩), ⟨K, hK⟩⟩, ⟨z.1, z.2, hzB⟩, hgiz⟩

end OMA.S_mo_323910.Proof

theorem OMA.solution : type_of% @OMA.S_mo_323910.main :=
  ⟨OMA.S_mo_323910.Proof.gluing, fun n S =>
    ⟨OMA.S_mo_323910.Proof.hom_reconstruction n S,
     OMA.S_mo_323910.Proof.parametrized_iff_characterTest n S⟩⟩
