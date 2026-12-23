import OMAStatements.S_mo_169119
import Mathlib

namespace OMA.P169119
open LinearPMap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma sa_symm {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (x y : A.domain) :
    inner ℂ (A x) (y : H) = inner ℂ (x : H) (A y) := by
  have h1 : (A†).IsFormalAdjoint A := adjoint_isFormalAdjoint hA.dense_domain
  have key : ∀ T : H →ₗ.[ℂ] H, T = A → T.IsFormalAdjoint A → A.IsFormalAdjoint A := by
    rintro T rfl h
    exact h
  exact key _ (isSelfAdjoint_def.mp hA) h1 x y

lemma sa_dom {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (z w : H)
    (h : ∀ x : A.domain, inner ℂ w (x : H) = inner ℂ z (A x)) :
    ∃ hz : z ∈ A.domain, A ⟨z, hz⟩ = w := by
  have hz : z ∈ A†.domain := mem_adjoint_domain_of_exists z ⟨w, h⟩
  have he : A† ⟨z, hz⟩ = w := adjoint_apply_eq hA.dense_domain ⟨z, hz⟩ h
  have key : ∀ T : H →ₗ.[ℂ] H, T = A → ∀ hz : z ∈ T.domain, T ⟨z, hz⟩ = w →
      ∃ hz : z ∈ A.domain, A ⟨z, hz⟩ = w := by
    rintro T rfl hz h
    exact ⟨hz, h⟩
  exact key _ (isSelfAdjoint_def.mp hA) hz he

lemma nid {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (s : ℝ) (x : A.domain) :
    ‖A x + ((s : ℂ) * Complex.I) • (x : H)‖ ^ 2 = ‖A x‖ ^ 2 + s ^ 2 * ‖(x : H)‖ ^ 2 := by
  rw [@norm_add_sq ℂ, inner_smul_right, norm_smul]
  have hr : (inner ℂ (A x) (x : H)).im = 0 := by
    have h1 := sa_symm hA x x
    have h2 : (starRingEnd ℂ) (inner ℂ (A x) (x : H)) = inner ℂ (x : H) (A x) :=
      inner_conj_symm _ _
    rw [← h1] at h2
    exact Complex.conj_eq_iff_im.1 h2
  have hn : ‖((s : ℂ) * Complex.I)‖ = |s| := by simp
  rw [hn, mul_pow, sq_abs]
  simp [Complex.mul_re, hr]

lemma bnd {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (s : ℝ) (x : A.domain) :
    ‖A x‖ ≤ ‖A x + ((s : ℂ) * Complex.I) • (x : H)‖ ∧
    |s| * ‖(x : H)‖ ≤ ‖A x + ((s : ℂ) * Complex.I) • (x : H)‖ := by
  have h := nid hA s x
  have h1 := norm_nonneg (A x)
  have h2 := norm_nonneg (A x + ((s : ℂ) * Complex.I) • (x : H))
  have h3 := norm_nonneg (x : H)
  have h4 := abs_nonneg s
  have h5 : s ^ 2 = |s| ^ 2 := (sq_abs s).symm
  constructor
  · nlinarith
  · nlinarith [mul_nonneg h4 h3]

lemma surj {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (s : ℝ) (hs : s ≠ 0) (h : H) :
    ∃ x : A.domain, A x + ((s : ℂ) * Complex.I) • (x : H) = h := by
  let L : A.domain →ₗ[ℂ] H := A.toFun + ((s : ℂ) * Complex.I) • A.domain.subtype
  have hLx : ∀ x, L x = A x + ((s : ℂ) * Complex.I) • (x : H) := fun x => rfl
  have hsp : 0 < |s| := abs_pos.2 hs
  have hclosed : IsClosed ((LinearMap.range L : Submodule ℂ H) : Set H) := by
    have : CompleteSpace A.graph := hA.isClosed.completeSpace_coe
    let f : A.graph →L[ℂ] H := (ContinuousLinearMap.snd ℂ H H +
      ((s : ℂ) * Complex.I) • ContinuousLinearMap.fst ℂ H H).comp A.graph.subtypeL
    have hf : AntilipschitzWith (Real.toNNReal (1 + |s|⁻¹)) f := by
      apply f.antilipschitz_of_bound
      rintro ⟨⟨x, y⟩, hp⟩
      have hp' := hp
      rw [mem_graph_iff] at hp'
      obtain ⟨x', hx1, hx2⟩ := hp'
      have hfp : f ⟨(x, y), hp⟩ = A x' + ((s : ℂ) * Complex.I) • (x' : H) := by
        simp [f, hx1, hx2]
      rw [hfp, Real.coe_toNNReal _ (by positivity)]
      obtain ⟨b1, b2⟩ := bnd hA s x'
      set N := ‖A x' + ((s : ℂ) * Complex.I) • (x' : H)‖
      have hN : 0 ≤ N := norm_nonneg _
      have hx' : ‖(x' : H)‖ ≤ |s|⁻¹ * N := by
        rw [le_inv_mul_iff₀ hsp]; exact b2
      have hnorm : ‖(⟨(x, y), hp⟩ : A.graph)‖ = max ‖x‖ ‖y‖ := rfl
      simp only at hx1 hx2
      rw [hnorm, ← hx1, ← hx2]
      apply max_le
      · nlinarith [inv_nonneg.2 hsp.le]
      · nlinarith [inv_nonneg.2 hsp.le]
    have hrange : Set.range f = ((LinearMap.range L : Submodule ℂ H) : Set H) := by
      ext u
      simp only [Set.mem_range, SetLike.mem_coe, LinearMap.mem_range]
      constructor
      · rintro ⟨⟨⟨x, y⟩, hp⟩, rfl⟩
        have hp' := hp
        rw [mem_graph_iff] at hp'
        obtain ⟨x', hx1, hx2⟩ := hp'
        refine ⟨x', ?_⟩
        rw [hLx]
        simp [f, hx1, hx2]
      · rintro ⟨x, rfl⟩
        refine ⟨⟨(x, A x), ?_⟩, ?_⟩
        · rw [mem_graph_iff]; exact ⟨x, rfl, rfl⟩
        · rw [hLx]; simp [f]
    rw [← hrange]
    exact hf.isClosed_range f.uniformContinuous
  have : CompleteSpace (LinearMap.range L) := hclosed.completeSpace_coe
  have hbot : (LinearMap.range L)ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro z hz
    rw [Submodule.mem_orthogonal] at hz
    have hz' : ∀ x : A.domain, inner ℂ z (L x) = 0 := by
      intro x
      rw [← inner_conj_symm, hz _ ⟨x, rfl⟩, _root_.map_zero]
    have hw : ∀ x : A.domain, inner ℂ (((s : ℂ) * Complex.I) • z) (x : H) = inner ℂ z (A x) := by
      intro x
      have := hz' x
      rw [hLx, inner_add_right, inner_smul_right] at this
      rw [inner_smul_left]
      have hc : (starRingEnd ℂ) ((s : ℂ) * Complex.I) = -((s : ℂ) * Complex.I) := by
        simp [Complex.conj_ofReal]
      rw [hc]
      linear_combination -this
    obtain ⟨hzD, hAz⟩ := sa_dom hA z _ hw
    have h0 := hz' ⟨z, hzD⟩
    rw [hLx, hAz] at h0
    simp only at h0
    rw [← add_smul, inner_smul_right] at h0
    have hc : ((s : ℂ) * Complex.I + (s : ℂ) * Complex.I) ≠ 0 := by
      intro hc
      have := congrArg Complex.im hc
      simp at this
      exact hs this
    have := (mul_eq_zero.1 h0).resolve_left hc
    exact inner_self_eq_zero.1 this
  have htop : LinearMap.range L = ⊤ := (Submodule.orthogonal_eq_bot_iff).1 hbot
  have hh : h ∈ LinearMap.range L := htop ▸ Submodule.mem_top
  obtain ⟨x, hx⟩ := hh
  exact ⟨x, hx⟩

lemma surj_pert {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (C : A.domain →ₗ[ℂ] H) (a b : ℝ)
    (ha0 : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b)
    (hC : ∀ x, ‖C x‖ ≤ a * ‖A x‖ + b * ‖(x : H)‖) (s : ℝ) (hs : 2 * (b + 1) / (1 - a) ≤ |s|)
    (h : H) : ∃ x : A.domain, A x + C x + ((s : ℂ) * Complex.I) • (x : H) = h := by
  have h1a : 0 < 1 - a := by linarith
  have hpos : 0 < 2 * (b + 1) / (1 - a) := by positivity
  have hsp : 0 < |s| := lt_of_lt_of_le hpos hs
  have hs0 : s ≠ 0 := abs_pos.1 hsp
  let L : A.domain →ₗ[ℂ] H := A.toFun + ((s : ℂ) * Complex.I) • A.domain.subtype
  have hLx : ∀ x, L x = A x + ((s : ℂ) * Complex.I) • (x : H) := fun x => rfl
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker, hLx] at hx
    have := (bnd hA s x).2
    rw [hx, norm_zero] at this
    have hx0 : ‖(x : H)‖ = 0 := by
      have := norm_nonneg (x : H)
      nlinarith
    exact Subtype.ext (by simpa using hx0)
  let e := LinearEquiv.ofBijective L ⟨hinj, fun h => (surj hA s hs0 h).imp fun x hx => by
    rw [hLx]; exact hx⟩
  have he : ∀ u, L (e.symm u) = u := fun u => e.apply_symm_apply u
  -- key estimate
  have hbs : b * |s|⁻¹ ≤ (1 - a) / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hsp]
    rw [div_le_iff₀ h1a] at hs
    nlinarith
  have hest : ∀ u, ‖C (e.symm u)‖ ≤ (1 + a) / 2 * ‖u‖ := by
    intro u
    obtain ⟨b1, b2⟩ := bnd hA s (e.symm u)
    rw [← hLx, he] at b1 b2
    have hx : ‖((e.symm u : A.domain) : H)‖ ≤ |s|⁻¹ * ‖u‖ := by
      rw [le_inv_mul_iff₀ hsp]; exact b2
    have := hC (e.symm u)
    have hu := norm_nonneg u
    have : b * ‖((e.symm u : A.domain) : H)‖ ≤ b * (|s|⁻¹ * ‖u‖) :=
      mul_le_mul_of_nonneg_left hx hb
    nlinarith
  let K : NNReal := Real.toNNReal ((1 + a) / 2)
  have hK : (K : ℝ) = (1 + a) / 2 := Real.coe_toNNReal _ (by linarith)
  let Φ : H → H := fun u => h - C (e.symm u)
  have hΦ : ContractingWith K Φ := by
    constructor
    · rw [← NNReal.coe_lt_coe, hK]; simp; linarith
    · apply LipschitzWith.of_dist_le_mul
      intro u v
      rw [dist_eq_norm, dist_eq_norm, hK]
      have : Φ u - Φ v = C (e.symm (v - u)) := by
        simp only [Φ, _root_.map_sub]; abel
      rw [this, ← norm_neg (u - v), neg_sub]
      exact hest _
  let u := ContractingWith.fixedPoint Φ hΦ
  have hu : Φ u = u := ContractingWith.fixedPoint_isFixedPt (f := Φ) hΦ
  refine ⟨e.symm u, ?_⟩
  have := he u
  rw [hLx] at this
  simp only [Φ] at hu
  rw [add_right_comm, this]
  exact (sub_eq_iff_eq_add.mp hu).symm

end OMA.P169119

open LinearPMap OMA.P169119 in
theorem OMA.solution : type_of% @OMA.S_mo_169119.main := by
  intro H _ _ _ A B hA hB hrel
  obtain ⟨hdom, a, b, ha0, ha1, hb, hab⟩ := hrel
  have hTdom : (A + Complex.I • B).domain = A.domain := inf_eq_left.2 hdom
  have hSdom : (A - Complex.I • B).domain = A.domain := inf_eq_left.2 hdom
  let CB : A.domain →ₗ[ℂ] H := B.toFun.comp (Submodule.inclusion hdom)
  have hCB : ∀ x : A.domain, CB x = B ⟨x, hdom x.2⟩ := fun x => rfl
  have hTx : ∀ x : A.domain, (A + Complex.I • B) ⟨x, x.2, hdom x.2⟩ = A x + Complex.I • CB x :=
    fun x => rfl
  have hFA : (A + Complex.I • B).IsFormalAdjoint (A - Complex.I • B) := by
    intro x y
    change inner ℂ (A ⟨x, x.2.1⟩ + Complex.I • B ⟨x, x.2.2⟩) (y : H) =
      inner ℂ (x : H) (A ⟨y, y.2.1⟩ - Complex.I • B ⟨y, y.2.2⟩)
    rw [inner_add_left, inner_smul_left, inner_sub_right, inner_smul_right]
    have h1 := sa_symm hA ⟨x, x.2.1⟩ ⟨y, y.2.1⟩
    have h2 := hB ⟨x, x.2.2⟩ ⟨y, y.2.2⟩
    simp only at h1 h2
    rw [h1, h2, Complex.conj_I]
    ring
  have hdense : Dense ((A + Complex.I • B).domain : Set H) := by
    rw [hTdom]; exact hA.dense_domain
  have hle : A - Complex.I • B ≤ (A + Complex.I • B)† := hFA.le_adjoint hdense
  refine (eq_of_le_of_domain_eq hle (le_antisymm hle.1 ?_)).symm
  intro y hy
  rw [hSdom]
  set T := A + Complex.I • B
  set z := T† ⟨y, hy⟩
  have hz : ∀ x : A.domain, inner ℂ z (x : H) = inner ℂ y (A x + Complex.I • CB x) := by
    intro x
    rw [← hTx]
    exact adjoint_isFormalAdjoint hdense ⟨y, hy⟩ ⟨x, x.2, hdom x.2⟩
  set s0 : ℝ := 2 * (b + 1) / (1 - a)
  have hs0 : 0 ≤ s0 := by
    have : 0 < 1 - a := by linarith
    positivity
  have hCBb : ∀ x, ‖CB x‖ ≤ a * ‖A x‖ + b * ‖(x : H)‖ := fun x => hab x
  have hC1 : ∀ x, ‖((-Complex.I) • CB) x‖ ≤ a * ‖A x‖ + b * ‖(x : H)‖ := by
    intro x; simpa [norm_smul] using hCBb x
  have hC2 : ∀ x, ‖(Complex.I • CB) x‖ ≤ a * ‖A x‖ + b * ‖(x : H)‖ := by
    intro x; simpa [norm_smul] using hCBb x
  obtain ⟨w, hw⟩ := surj_pert hA ((-Complex.I) • CB) a b ha0 ha1 hb hC1 (-s0)
    (by rw [abs_neg, abs_of_nonneg hs0]) (z - ((s0 : ℂ) * Complex.I) • y)
  have horth : ∀ x : A.domain,
      inner ℂ (y - (w : H)) (A x + (Complex.I • CB) x + ((s0 : ℂ) * Complex.I) • (x : H)) = 0 := by
    intro x
    have hAw : A w = z - ((s0 : ℂ) * Complex.I) • y - ((-Complex.I) • CB) w -
        (((-s0 : ℝ) : ℂ) * Complex.I) • (w : H) := by
      rw [← hw]; abel
    have hsw := sa_symm hA w x
    have hBw : inner ℂ (CB w) (x : H) = inner ℂ (w : H) (CB x) := hB ⟨w, hdom w.2⟩ ⟨x, hdom x.2⟩
    have hzx := hz x
    rw [hAw] at hsw
    simp only [LinearMap.smul_apply] at hsw ⊢
    simp only [inner_sub_left, inner_add_right, inner_smul_left, inner_smul_right,
      inner_add_left, inner_sub_right, Complex.conj_I, map_mul, Complex.conj_ofReal,
      _root_.map_neg] at hsw hzx ⊢
    rw [← hBw] at ⊢
    push_cast at hsw ⊢
    linear_combination hsw - hzx
  obtain ⟨x, hx⟩ := surj_pert hA (Complex.I • CB) a b ha0 ha1 hb hC2 s0
    (by rw [abs_of_nonneg hs0]) (y - (w : H))
  have h0 := horth x
  rw [hx] at h0
  have : y - (w : H) = 0 := inner_self_eq_zero.1 h0
  rw [sub_eq_zero] at this
  rw [this]
  exact w.2
