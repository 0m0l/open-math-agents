import OMAStatements.S_mo_436298

open OMA.S_mo_436298
open scoped OnePoint Topology
open Set Filter

namespace OMA.P_mo_436298

noncomputable def q : Sphere → Sphere := OnePoint.map (fun z : ℂ => z ^ 2)
def B : Set Sphere := {∞, ↑(0 : ℂ)}
def R : Set Sphere := {↑(1 : ℂ), ↑(-1 : ℂ)}

noncomputable def negH : Sphere ≃ₜ Sphere :=
  Homeomorph.onePointCongr {
    toFun := fun z : ℂ => -z
    invFun := fun z => -z
    left_inv := by intro z; simp
    right_inv := by intro z; simp
    continuous_toFun := continuous_neg
    continuous_invFun := continuous_neg }

@[simp] lemma neg_coe (z : ℂ) : negH (z : Sphere) = ↑(-z) := rfl
@[simp] lemma neg_inf : negH ∞ = ∞ := rfl
@[simp] lemma q_coe (z : ℂ) : q (z : Sphere) = ↑(z^2) := rfl
@[simp] lemma q_inf : q ∞ = ∞ := rfl

lemma q_cont : Continuous q := by
  apply OnePoint.continuous_map (continuous_id.pow 2)
  rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
  exact tendsto_pow_cobounded_cobounded (by decide)

lemma q_surj : Function.Surjective q := by
  intro y
  induction y using OnePoint.rec with
  | infty => exact ⟨∞, rfl⟩
  | coe y =>
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq y (n := 2) (by decide)
    exact ⟨↑z, by simp [hz]⟩

lemma q_fiber (x y : Sphere) : q x = q y ↔ y = x ∨ y = negH x := by
  induction x using OnePoint.rec <;> induction y using OnePoint.rec <;>
    simp [sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · rintro (h | h)
    · exact Or.inl h.symm
    · right; linear_combination h
  · rintro (h | h)
    · exact Or.inl h.symm
    · right; linear_combination h

lemma q_fixed (x : Sphere) : negH x = x ↔ q x ∈ B := by
  induction x using OnePoint.rec with
  | infty => simp [B]
  | coe z =>
    simp [B]
    constructor
    · intro h; linear_combination -h / 2
    · rintro rfl; simp

lemma q_branch (y : Sphere) : y ∈ B ↔ ∃ z, q ⁻¹' {y} = {z} := by
  obtain ⟨z,rfl⟩ := q_surj y
  rw [← q_fixed]
  constructor
  · intro h
    exact ⟨z, by ext w; simp [eq_comm (a := q w), q_fiber, h]⟩
  · rintro ⟨w,hw⟩
    have hz : z ∈ q ⁻¹' {q z} := rfl
    have hn : negH z ∈ q ⁻¹' {q z} := by
      exact (q_fiber z (negH z)).2 (Or.inr rfl) |>.symm
    rw [hw] at hz hn
    exact (mem_singleton_iff.mp hn).trans (mem_singleton_iff.mp hz).symm

lemma preB : q ⁻¹' Bᶜ = Bᶜ := by
  ext x
  induction x using OnePoint.rec <;> simp [B]

noncomputable def chart : {z : ℂ // z ≠ 0} ≃ₜ ↥(Bᶜ) := by
  have hs : Bᶜ ⊆ range ((↑) : ℂ → Sphere) := by
    intro x hx
    induction x using OnePoint.rec <;> simp_all [B]
  exact (Homeomorph.setCongr (show {z : ℂ | z ≠ 0} = ((↑) : ℂ → Sphere) ⁻¹' Bᶜ by
    ext z; simp [B])).trans (OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphOfSubsetRange hs)

@[simp] lemma chart_val (z : {z : ℂ // z ≠ 0}) : (chart z : Sphere) = ↑(z : ℂ) := rfl

lemma q_cover : IsCoveringMapOn q Bᶜ := by
  have hc : IsClosed B := by
    rw [B, ← singleton_union]
    exact isClosed_singleton.union isClosed_singleton
  have ho : IsOpen Bᶜ := hc.isOpen_compl
  refine IsCoveringMapOn.of_isCoveringMap_restrictPreimage (s := Bᶜ) (f := q) ho (ho.preimage q_cont) ?_
  let e : {z : ℂ // z ≠ 0} ≃ₜ ↥(q ⁻¹' Bᶜ) := chart.trans (Homeomorph.setCongr preB.symm)
  apply (IsCoveringMap.comp_homeomorph_iff e).mp
  apply (IsCoveringMap.homeomorph_comp_iff chart.symm).mp
  convert isCoveringMap_npow (𝕜 := ℂ) 2 (by norm_num) using 1
  funext z
  apply chart.injective
  apply Subtype.ext
  simp only [Function.comp_apply, Homeomorph.apply_symm_apply, chart_val]
  change q (chart z : Sphere) = ↑((z : ℂ)^2)
  simp

lemma q_double : DoubleCover q B := by
  refine ⟨?_, q_cont, q_surj, q_cover, q_branch, negH, ?_, q_fiber⟩
  · refine ⟨1,0,0,0,0,1,by simp,by simp,by simp [projectiveValue],?_⟩
    intro z; simp [projectiveValue]
  · intro x; induction x using OnePoint.rec <;> simp

noncomputable def invS : Sphere → Sphere :=
  fun x => x.elim (↑(0 : ℂ)) (fun z => if z = 0 then ∞ else ↑z⁻¹)

@[simp] lemma inv_inf : invS ∞ = ↑(0 : ℂ) := rfl
@[simp] lemma inv_coe (z : ℂ) : invS (z : Sphere) = if z = 0 then ∞ else ↑z⁻¹ := rfl

lemma inv_invS (x : Sphere) : invS (invS x) = x := by
  induction x using OnePoint.rec with
  | infty => simp
  | coe z => by_cases h : z = 0 <;> simp [h]

lemma inv_cont : Continuous invS := by
  rw [OnePoint.continuous_iff]
  constructor
  · rw [inv_inf, coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    refine (OnePoint.continuous_coe.continuousAt.tendsto.comp (tendsto_inv₀_cobounded (α := ℂ))).congr' ?_
    filter_upwards [Bornology.eventually_ne_cobounded (0 : ℂ)] with z hz
    simp [hz]
  · rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z = 0
    · subst z
      rw [continuousAt_iff_punctured_nhds]
      simp only [inv_coe, if_pos rfl]
      have ht : Tendsto (Inv.inv : ℂ → ℂ) (𝓝[≠] 0) (coclosedCompact ℂ) := by
        rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
        exact tendsto_inv₀_nhdsNE_zero
      refine (OnePoint.tendsto_coe_infty.comp ht).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      simp [show z ≠ (0 : ℂ) from hz]
    · refine (OnePoint.continuous_coe.continuousAt.comp (continuousAt_inv₀ hz)).congr ?_
      filter_upwards [(isOpen_ne.mem_nhds hz)] with w hw
      simp [show w ≠ (0 : ℂ) from hw]

noncomputable def invH : Sphere ≃ₜ Sphere :=
  ⟨⟨invS,invS,inv_invS,inv_invS⟩,inv_cont,inv_cont⟩

noncomputable def shift (a : ℂ) : Sphere ≃ₜ Sphere :=
  Homeomorph.onePointCongr {
    toFun := fun z : ℂ => z+a
    invFun := fun z => z-a
    left_inv := by intro z; ring
    right_inv := by intro z; ring
    continuous_toFun := continuous_id.add continuous_const
    continuous_invFun := continuous_id.sub continuous_const }

noncomputable def scale : Sphere ≃ₜ Sphere :=
  Homeomorph.onePointCongr (Homeomorph.mulLeft₀ (2 : ℂ) (by norm_num))

@[simp] lemma shift_coe (a z : ℂ) : shift a (z : Sphere) = ↑(z+a) := rfl
@[simp] lemma shift_inf (a : ℂ) : shift a ∞ = ∞ := rfl
@[simp] lemma scale_coe (z : ℂ) : scale (z : Sphere) = ↑(2*z) := rfl
@[simp] lemma scale_inf : scale ∞ = ∞ := rfl

noncomputable def m : Sphere ≃ₜ Sphere := ((shift 1).trans invH).trans (scale.trans (shift (-1)))
lemma m_inf : m ∞ = ↑(-1 : ℂ) := by simp [m, invH]
lemma m_zero : m ↑(0 : ℂ) = ↑(1 : ℂ) := by norm_num [m, invH, invS]
lemma m_preB : m.symm ⁻¹' B = R := by
  ext x
  change m.symm x ∈ B ↔ x ∈ R
  simp only [B,R, mem_insert_iff,mem_singleton_iff, m.symm_apply_eq, m_inf,m_zero]
  tauto

noncomputable def p : Sphere → Sphere := m ∘ q

lemma p_quad : ProjectiveQuadratic p := by
  refine ⟨-1,0,1,1,0,1,by simp,?_,?_,?_⟩
  · intro z
    simp
    by_contra! h
    rcases h with ⟨h₁,h₂⟩
    have he : (2 : ℂ) = 0 := by linear_combination h₁ + h₂
    norm_num at he
  · simp [p,m_inf, projectiveValue]
  · intro z
    simp only [p, Function.comp_apply, q_coe, m, Homeomorph.trans_apply, shift_coe,
      invH, inv_coe]
    by_cases h : z^2 + 1 = 0
    · simp [h, projectiveValue]
    · simp [h, projectiveValue]
      field_simp
      ring

lemma p_double : DoubleCover p R := by
  refine ⟨p_quad, m.continuous.comp q_cont, m.surjective.comp q_surj, ?_, ?_, negH, ?_, ?_⟩
  · have h := q_cover.homeomorph_comp m
    rw [preimage_compl, m_preB] at h
    exact h
  · intro y
    have h : p ⁻¹' {y} = q ⁻¹' {m.symm y} := by
      ext z
      change m (q z) = y ↔ q z = m.symm y
      exact ⟨fun h => m.injective (h.trans (m.apply_symm_apply y).symm),
        fun h => by rw [h, m.apply_symm_apply]⟩
    rw [h, ← q_branch, ← m_preB]
    rfl
  · intro x; induction x using OnePoint.rec <;> simp
  · intro x y; exact (m.injective.eq_iff).trans (q_fiber x y)

end OMA.P_mo_436298

open OMA.P_mo_436298
set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_436298.main := by
  let x : ↥(Rᶜ) := ⟨↑(0 : ℂ), by simp [R]⟩
  have hx : p ↑(1 : ℂ) = x := by norm_num [p, m, invH, invS, x]
  have hy : p ↑(-1 : ℂ) = x := by norm_num [p, m, invH, invS, x]
  have hEq : q ⁻¹' {q ↑(1 : ℂ)} = R := by
    ext y
    change q y = q ↑(1 : ℂ) ↔ y ∈ R
    rw [eq_comm (a := q y), q_fiber]
    simp [R]
  have h : q ⁻¹' {q ↑(1 : ℂ)} ⊆ R := hEq.le
  have hp := p_double.2.2.2.1.isCoveringMap_restrictPreimage
  refine ⟨p,q,R,B,↑(1 : ℂ),x,p_double,q_double,by simp [R],?_,?_,h,hp,?_⟩
  · simp [R,B, Set.disjoint_insert_left]
  · have he : q ⁻¹' B = B := by
      exact compl_injective (by simpa [preimage_compl] using preB)
    rw [he]
    simp [R,B, Set.disjoint_insert_left]
  · let u : (Rᶜ.restrictPreimage p) ⁻¹' {x} :=
      ⟨⟨↑(1 : ℂ),by change p ↑(1 : ℂ) ∉ R; rw [hx]; exact x.property⟩,Subtype.ext hx⟩
    let v : (Rᶜ.restrictPreimage p) ⁻¹' {x} :=
      ⟨⟨↑(-1 : ℂ),by change p ↑(-1 : ℂ) ∉ R; rw [hy]; exact x.property⟩,Subtype.ext hy⟩
    refine ⟨u,v,?_⟩
    intro ⟨γ,hγ,hmon⟩
    have h1 : γ = 1 := by
      revert hγ
      generalize hEq' : q ⁻¹' {q ↑(1 : ℂ)} = C at h
      revert h
      rw [hEq] at hEq'
      subst C
      intro h hγ
      have hi : inclusionCompl h = ContinuousMap.id _ := by ext z; rfl
      rw [hi] at hγ
      have hm : FundamentalGroup.map (ContinuousMap.id _) x γ = γ := by
        rcases γ with ⟨g⟩
        rfl
      exact hm.symm.trans hγ
    rw [h1, map_one] at hmon
    have he : (↑(1 : ℂ) : Sphere) = ↑(-1 : ℂ) :=
      congrArg (fun w : (Rᶜ.restrictPreimage p) ⁻¹' {x} => w.1.1) hmon
    norm_num at he
