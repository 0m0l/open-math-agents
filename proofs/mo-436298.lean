import OMAStatements.S_mo_436298

open scoped OnePoint Topology
open Set Filter Function

namespace OMA.S_mo_436298

noncomputable section

private def square : Sphere → Sphere := OnePoint.map (fun z : ℂ => z ^ 2)

private def baseBranch : Set Sphere := {↑(0 : ℂ), ∞}

private def recip : Sphere → Sphere :=
  fun x => x.elim (↑(0 : ℂ)) (fun z : ℂ => if z = 0 then ∞ else ↑(z⁻¹ : ℂ))

private theorem recipInvolutive : Involutive recip := by
  intro x
  cases x using OnePoint.rec with
  | infty => simp [recip]
  | coe z =>
    by_cases hz : z = 0 <;> simp [recip, hz]

private theorem continuousRecip : Continuous recip := by
  rw [OnePoint.continuous_iff]
  have hcc : coclosedCompact ℂ = Bornology.cobounded ℂ := by
    rw [coclosedCompact_eq_cocompact, Metric.cobounded_eq_cocompact]
  constructor
  · change Tendsto (fun z : ℂ => if z = 0 then ∞ else (↑z⁻¹ : Sphere))
      (coclosedCompact ℂ) (𝓝 (↑(0 : ℂ) : Sphere))
    have h : Tendsto (fun z : ℂ => (↑z⁻¹ : Sphere)) (coclosedCompact ℂ)
        (𝓝 (↑(0 : ℂ) : Sphere)) := by
      exact OnePoint.continuous_coe.continuousAt.tendsto.comp
        (hcc ▸ (tendsto_inv₀_cobounded (α := ℂ)))
    apply h.congr'
    have hmem : ({(0 : ℂ)}ᶜ : Set ℂ) ∈ coclosedCompact ℂ :=
      isCompact_singleton.compl_mem_coclosedCompact_of_isClosed isClosed_singleton
    filter_upwards [hmem] with z hz
    simp [show z ≠ 0 from hz]
  · rw [continuous_iff_continuousAt]
    intro z
    change ContinuousAt (fun w : ℂ => if w = 0 then ∞ else (↑w⁻¹ : Sphere)) z
    by_cases hz : z = 0
    · subst z
      rw [ContinuousAt, if_pos rfl]
      rw [← nhdsNE_sup_pure (0 : ℂ), tendsto_sup]
      refine ⟨?_, ?_⟩
      swap
      · simpa using
          (tendsto_pure_nhds (fun w : ℂ => if w = 0 then ∞ else (↑w⁻¹ : Sphere)) 0)
      have h : Tendsto (fun w : ℂ => (↑w⁻¹ : Sphere)) (𝓝[≠] 0) (𝓝 ∞) :=
        OnePoint.tendsto_coe_infty.comp (hcc ▸ (tendsto_inv₀_nhdsNE_zero (α := ℂ)))
      apply h.congr'
      have hmem : ({(0 : ℂ)}ᶜ : Set ℂ) ∈ 𝓝[≠] (0 : ℂ) := self_mem_nhdsWithin
      filter_upwards [hmem] with w hw
      simp [show w ≠ 0 from hw]
    · have h : Tendsto (fun w : ℂ => (↑w⁻¹ : Sphere)) (𝓝 z) (𝓝 (↑z⁻¹ : Sphere)) :=
        OnePoint.continuous_coe.continuousAt.tendsto.comp (tendsto_inv₀ hz)
      rw [ContinuousAt, if_neg hz]
      apply h.congr'
      filter_upwards [eventually_ne_nhds hz] with w hw
      simp [hw]

private def reciprocal : Sphere ≃ₜ Sphere :=
  { toEquiv := ⟨recip, recip, recipInvolutive, recipInvolutive⟩
    continuous_toFun := continuousRecip
    continuous_invFun := continuousRecip }

private def translate (a : ℂ) : Sphere ≃ₜ Sphere := (Homeomorph.addRight a).onePointCongr

private def scale (a : ℂ) (ha : a ≠ 0) : Sphere ≃ₜ Sphere :=
  (Homeomorph.mulLeft₀ a ha).onePointCongr

private def mobius : Sphere ≃ₜ Sphere :=
  (((translate (-1)).trans reciprocal).trans (scale 2 (by norm_num))).trans (translate 1)

private def shift : Sphere ≃ₜ Sphere := translate 2

private def swap : Sphere ≃ₜ Sphere := scale (-1) (by norm_num)

private theorem continuousSquare : Continuous square := by
  apply OnePoint.continuous_map (by fun_prop)
  rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
  exact tendsto_pow_cobounded_cobounded (by decide : (2 : ℕ) ≠ 0)

private theorem squarePreimage : square ⁻¹' baseBranch = baseBranch := by
  ext z
  cases z using OnePoint.rec <;> simp [square, baseBranch]

private theorem squareCover : IsCoveringMapOn square baseBranchᶜ := by
  have ho : IsOpen baseBranchᶜ := by
    exact ((finite_singleton (∞ : Sphere)).insert ↑(0 : ℂ)).isClosed.isOpen_compl
  refine .of_isCoveringMap_restrictPreimage _ ho (ho.preimage continuousSquare) ?_
  let incl := (OnePoint.isOpenEmbedding_coe (X := ℂ)).isEmbedding
  have hs : baseBranchᶜ ⊆ range ((↑) : ℂ → Sphere) := by
    intro z hz
    rw [← OnePoint.compl_infty]
    exact fun h => hz (by simp [baseBranch, h])
  let e : {z : ℂ // z ≠ 0} ≃ₜ ↥(baseBranchᶜ) :=
    (Homeomorph.setCongr (s := {z : ℂ | z ≠ 0}) (by ext z; simp [baseBranch])).trans
      (incl.homeomorphOfSubsetRange hs)
  let ep := (Homeomorph.setCongr (by
    rw [preimage_compl, squarePreimage]) : ↥(square ⁻¹' baseBranchᶜ) ≃ₜ ↥(baseBranchᶜ))
  let f : {z : ℂ // z ≠ 0} → {z : ℂ // z ≠ 0} := fun z => ⟨z ^ 2, pow_ne_zero 2 z.2⟩
  have hc : IsCoveringMap f := isCoveringMap_npow 2 (by norm_num : (2 : ℂ) ≠ 0)
  convert! (hc.homeomorph_comp e).comp_homeomorph (ep.trans e.symm) using 1
  ext z : 1
  apply Subtype.ext
  change square z.val = (e (f (e.symm (ep z)))).val
  have he (w : {w : ℂ // w ≠ 0}) : (e w).val = (↑w.val : Sphere) := rfl
  have hep : (ep z).val = z.val := rfl
  have h := congrArg Subtype.val (e.apply_symm_apply (ep z))
  rw [he, hep] at h
  rw [he, ← h]
  rfl

private theorem squareSurj : Surjective square := by
  intro z
  cases z using OnePoint.rec with
  | infty => exact ⟨∞, rfl⟩
  | coe w =>
    refine ⟨↑(w ^ ((2 : ℂ)⁻¹)), ?_⟩
    exact OnePoint.coe_eq_coe.mpr (Complex.cpow_nat_inv_pow w (by decide : (2 : ℕ) ≠ 0))

private theorem swapApply (z : ℂ) : swap (↑z) = (↑(-z) : Sphere) := by
  change (↑((-1 : ℂ) * z) : Sphere) = ↑(-z)
  simp

private theorem swapInvolutive : Involutive swap := by
  intro z
  cases z using OnePoint.rec with
  | infty => rfl
  | coe z => rw [swapApply, swapApply, neg_neg]

private theorem squareFiber (x y : Sphere) :
    square x = square y ↔ y = x ∨ y = swap x := by
  cases x using OnePoint.rec <;> cases y using OnePoint.rec
  · simp
  · simp [square, show swap ∞ = ∞ from rfl]
  · simp [square, swapApply]
  · rename_i a b
    simp only [square, OnePoint.map_some, swapApply, OnePoint.coe_eq_coe]
    constructor
    · exact fun h => eq_or_eq_neg_of_sq_eq_sq b a h.symm
    · rintro (rfl | h)
      · rfl
      · rw [h, neg_sq]

private theorem branchFixed (z : Sphere) :
    square z ∈ baseBranch ↔ swap z = z := by
  cases z using OnePoint.rec
  · simp [square, baseBranch]
    rfl
  · simp [square, baseBranch, swapApply, neg_eq_self]

private theorem postcomposeDouble (m : Sphere ≃ₜ Sphere)
    (hq : ProjectiveQuadratic (m ∘ square)) :
    DoubleCover (m ∘ square) (m '' baseBranch) := by
  have hopen : m.symm ⁻¹' baseBranchᶜ = (m '' baseBranch)ᶜ := by
    rw [m.image_eq_preimage_symm, preimage_compl]
  refine ⟨hq, m.continuous.comp continuousSquare, m.surjective.comp squareSurj,
    hopen ▸ squareCover.homeomorph_comp m, ?_, swap, swapInvolutive, ?_⟩
  · intro y
    obtain ⟨z, rfl⟩ := (m.surjective.comp squareSurj) y
    have hm : (m ∘ square) z ∈ m '' baseBranch ↔ swap z = z := by
      rw [comp_apply, m.injective.mem_set_image, branchFixed]
    rw [hm]
    have hf : (m ∘ square) ⁻¹' {(m ∘ square) z} = {z, swap z} := by
      ext w
      simpa [eq_comm (a := square w)] using squareFiber z w
    rw [hf]
    constructor
    · intro hz
      exact ⟨z, by simp [hz]⟩
    · rintro ⟨w, hw⟩
      have h1 : z ∈ ({z, swap z} : Set Sphere) := by simp
      have h2 : swap z ∈ ({z, swap z} : Set Sphere) := by simp
      rw [hw] at h1 h2
      exact h2.trans h1.symm
  · intro x y
    simpa using squareFiber x y

private theorem mobiusCoe (z : ℂ) : mobius (↑z) = projectiveValue (z + 1) (z - 1) := by
  change (OnePoint.map (fun w : ℂ => w + 1))
    (OnePoint.map (fun w : ℂ => 2 * w) (recip (↑(z + -1) : Sphere))) = _
  rw [show z + -1 = z - 1 by ring]
  by_cases hz : z - 1 = 0
  · simp [recip, projectiveValue, hz]
  · simp only [recip, OnePoint.elim_some, if_neg hz, OnePoint.map_some,
      projectiveValue, OnePoint.coe_eq_coe]
    field_simp
    ring

private theorem mobiusQuad : ProjectiveQuadratic (mobius ∘ square) := by
  refine ⟨1, 0, 1, 1, 0, -1, Or.inl one_ne_zero, ?_, ?_, ?_⟩
  · intro z
    simp only [one_mul, zero_mul, add_zero]
    by_cases h : z ^ 2 + 1 = 0
    · right
      intro h'
      exact (by norm_num : (2 : ℂ) ≠ 0) (by linear_combination h - h')
    · exact Or.inl h
  · change (↑(2 * 0 + 1 : ℂ) : Sphere) = _
    simp [projectiveValue]
  · intro z
    simpa [square, sub_eq_add_neg] using mobiusCoe (z ^ 2)

private theorem shiftQuad : ProjectiveQuadratic (shift ∘ square) := by
  refine ⟨1, 0, 2, 0, 0, 1, Or.inl one_ne_zero, by simp, ?_, ?_⟩
  · simp [shift, translate, square, projectiveValue]
  · intro z
    change (↑(z ^ 2 + 2 : ℂ) : Sphere) = _
    simp [projectiveValue]

private theorem mobiusBranch : mobius '' baseBranch = {↑(-1 : ℂ), ↑(1 : ℂ)} := by
  have h₀ : mobius (↑(0 : ℂ)) = (↑(-1 : ℂ) : Sphere) := by
    rw [mobiusCoe]
    norm_num [projectiveValue]
  have hInf : mobius ∞ = (↑(1 : ℂ) : Sphere) := by
    change (↑(2 * 0 + 1 : ℂ) : Sphere) = ↑(1 : ℂ)
    norm_num
  rw [baseBranch, image_insert_eq, image_singleton, h₀, hInf]

private theorem shiftBranch : shift '' baseBranch = {↑(2 : ℂ), ∞} := by
  change shift '' {↑(0 : ℂ), ∞} = _
  rw [image_insert_eq, image_singleton]
  change ({↑(0 + 2 : ℂ), ∞} : Set Sphere) = _
  simp

private theorem inclusionKernel {R C : Set Sphere} (hEq : C = R) (h : C ⊆ R)
    (x : ↥(Rᶜ)) (γ : FundamentalGroup ↥(Rᶜ) x)
    (hγ : FundamentalGroup.map (inclusionCompl h) x γ = 1) : γ = 1 := by
  subst C
  change (FundamentalGroupoid.map (ContinuousMap.id _)).mapEnd _ γ = 1 at hγ
  rwa [FundamentalGroupoid.map_id] at hγ

/-- The square map followed by a Möbius map branches over {-1, 1}.
The equality of the two puncture sets is suggested by the source comment
at https://mathoverflow.net/questions/436298#comment1127621_436298.
The square map followed by translation by two has exactly this fiber above
three. Both original covers have degree two. -/
theorem counterexample : type_of% @main := by
  let R : Set Sphere := {↑(-1 : ℂ), ↑(1 : ℂ)}
  let B : Set Sphere := {↑(2 : ℂ), ∞}
  let p : Sphere → Sphere := mobius ∘ square
  let q : Sphere → Sphere := shift ∘ square
  let r : Sphere := ↑(-1 : ℂ)
  let x : ↥(Rᶜ) := ⟨∞, by simp [R]⟩
  have hp : DoubleCover p R := by
    simpa only [mobiusBranch, p, R] using postcomposeDouble mobius mobiusQuad
  have hq : DoubleCover q B := by
    simpa only [shiftBranch, q, B] using postcomposeDouble shift shiftQuad
  have hqCoe (z : ℂ) : q (↑z) = (↑(z ^ 2 + 2 : ℂ) : Sphere) := rfl
  have hqR : q r = (↑(3 : ℂ) : Sphere) := by
    dsimp [r]; rw [hqCoe]; norm_num
  have hqOne : q (↑(1 : ℂ)) = (↑(3 : ℂ) : Sphere) := by
    rw [hqCoe]; norm_num
  have hEq : q ⁻¹' {q r} = R := by
    rw [hqR]
    ext z
    cases z using OnePoint.rec with
    | infty => simp [q, square, shift, translate, R]
    | coe w =>
      simp only [mem_preimage, mem_singleton_iff, hqCoe, OnePoint.coe_eq_coe,
        R, mem_insert_iff]
      constructor
      · intro hw
        have hsq : w ^ 2 = (1 : ℂ) ^ 2 := by linear_combination hw
        exact (eq_or_eq_neg_of_sq_eq_sq w 1 hsq).symm
      · rintro (rfl | rfl) <;> norm_num
  have hD : Disjoint R B := by
    rw [Set.disjoint_left]
    intro z hz hz'
    rcases (show z = ↑(-1 : ℂ) ∨ z = ↑(1 : ℂ) from by simpa [R] using hz) with rfl | rfl
    · norm_num [B] at hz'
    · norm_num [B] at hz'
  have hD' : Disjoint R (q ⁻¹' B) := by
    rw [Set.disjoint_left]
    intro z hz hz'
    rcases (show z = ↑(-1 : ℂ) ∨ z = ↑(1 : ℂ) from by simpa [R] using hz) with rfl | rfl
    · change q r ∈ B at hz'
      rw [hqR] at hz'
      norm_num [B] at hz'
    · change q (↑(1 : ℂ)) ∈ B at hz'
      rw [hqOne] at hz'
      norm_num [B] at hz'
  refine ⟨p, q, R, B, r, x, hp, hq, by simp [R, r], hD, hD', hEq.subset,
    hp.2.2.2.1.isCoveringMap_restrictPreimage, ?_⟩
  have oneFiber : p (↑(1 : ℂ)) = ∞ := by
    rw [show p (↑(1 : ℂ)) = mobius (↑(1 ^ 2 : ℂ)) from rfl, mobiusCoe]
    norm_num [projectiveValue]
  have negFiber : p (↑(-1 : ℂ)) = ∞ := by
    rw [show p (↑(-1 : ℂ)) = mobius (↑((-1) ^ 2 : ℂ)) from rfl, mobiusCoe]
    norm_num [projectiveValue]
  let u : (Rᶜ.restrictPreimage p) ⁻¹' {x} :=
    ⟨⟨↑(1 : ℂ), by change p (↑(1 : ℂ)) ∈ Rᶜ; rw [oneFiber]; exact x.2⟩,
      Subtype.ext oneFiber⟩
  let v : (Rᶜ.restrictPreimage p) ⁻¹' {x} :=
    ⟨⟨↑(-1 : ℂ), by change p (↑(-1 : ℂ)) ∈ Rᶜ; rw [negFiber]; exact x.2⟩,
      Subtype.ext negFiber⟩
  refine ⟨u, v, ?_⟩
  rintro ⟨γ, hγ, huv⟩
  rw [inclusionKernel hEq hEq.subset x γ hγ, map_one] at huv
  have he : u = v := huv
  have he' : (1 : ℂ) = -1 := OnePoint.coe_eq_coe.mp (congrArg (fun a => a.val.val) he)
  norm_num at he'

end

end OMA.S_mo_436298

theorem OMA.solution : type_of% @OMA.S_mo_436298.main := OMA.S_mo_436298.counterexample
