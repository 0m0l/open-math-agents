import OMAStatements.S_mo_293890
import Mathlib

-- Problem: mo-293890
-- Upstream: https://mathoverflow.net/questions/293890
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

universe u


namespace OMA.Aux_mo_293890
open OMA.S_mo_293890

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (dom : Submodule ℂ H) (op : dom →ₗ[ℂ] H)

def g (v : dom) : graphSubmodule dom op :=
  ⟨WithLp.toLp 2 ((v : H), op v), ⟨v, rfl⟩⟩

theorem g_surj : Function.Surjective (g dom op) := by
  rintro ⟨x, ⟨v, hv⟩⟩
  exact ⟨v, Subtype.ext hv⟩

theorem gf (v : dom) : graphFstCLM dom op (g dom op v) = (v : H) := rfl

theorem gs (v : dom) : graphSndCLM dom op (g dom op v) = op v := rfl

theorem gi (s t : graphSubmodule dom op) :
    inner ℂ s t = inner ℂ (graphFstCLM dom op s) (graphFstCLM dom op t) +
      inner ℂ (graphSndCLM dom op s) (graphSndCLM dom op t) :=
  WithLp.prod_inner_apply s.val t.val

theorem ext_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {x y : E} (h : ∀ s : E, inner ℂ s x = inner ℂ s y) : x = y := by
  have hz : inner ℂ (x - y) (x - y) = 0 := by
    rw [inner_sub_right, h, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)

theorem first [CompleteSpace H] [CompleteSpace (graphSubmodule dom op)] :
      let J := graphFstCLM dom op
      let D := graphSndCLM dom op
      let Jstar := ContinuousLinearMap.adjoint J
      let Dstar := ContinuousLinearMap.adjoint D
      ‖J‖ ≤ 1 ∧ ‖D‖ ≤ 1 ∧
      (∀ t : H,
        IsAdjointPair dom op (D (Jstar t)) (t - J (Jstar t)) ∧
        ∀ v : dom, IsAdjointPair dom op (op v) (t - (v : H)) → (v : H) = J (Jstar t)) ∧
      (∀ t : H, IsAdjointPair dom op (t - D (Dstar t)) (J (Dstar t))) ∧
      (∀ t z : H, IsAdjointPair dom op t z → Dstar t = Jstar z) := by
  dsimp only
  let J := graphFstCLM dom op
  let D := graphSndCLM dom op
  let Jstar := ContinuousLinearMap.adjoint J
  let Dstar := ContinuousLinearMap.adjoint D
  change ‖J‖ ≤ 1 ∧ ‖D‖ ≤ 1 ∧ _ ∧ _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound J zero_le_one
    intro x
    rw [one_mul]
    change ‖x.val.fst‖ ≤ ‖x.val‖
    have h := WithLp.prod_norm_sq_eq_of_L2 x.val
    nlinarith [norm_nonneg x.val.fst, norm_nonneg x.val, sq_nonneg ‖x.val.snd‖]
  · apply ContinuousLinearMap.opNorm_le_bound D zero_le_one
    intro x
    rw [one_mul]
    change ‖x.val.snd‖ ≤ ‖x.val‖
    have h := WithLp.prod_norm_sq_eq_of_L2 x.val
    nlinarith [norm_nonneg x.val.snd, norm_nonneg x.val, sq_nonneg ‖x.val.fst‖]
  · intro t
    constructor
    · intro v
      have h := J.adjoint_inner_right (g dom op v) t
      rw [gi, gf, gs] at h
      change inner ℂ (op v) (D (Jstar t)) = inner ℂ (v : H) (t - J (Jstar t))
      rw [inner_sub_right]
      linear_combination h
    · intro v hv
      have he : g dom op v = Jstar t := by
        apply ext_inner
        intro s
        obtain ⟨w, rfl⟩ := g_surj dom op s
        rw [J.adjoint_inner_right, gi, gf, gf, gs, gs, hv w, inner_sub_right]
        abel
      exact congrArg J he
  · intro t v
    have h := D.adjoint_inner_right (g dom op v) t
    rw [gi, gf, gs] at h
    change inner ℂ (op v) (t - D (Dstar t)) = inner ℂ (v : H) (J (Dstar t))
    rw [inner_sub_right]
    linear_combination -h
  · intro t z hz
    apply ext_inner
    intro s
    obtain ⟨v, rfl⟩ := g_surj dom op s
    rw [D.adjoint_inner_right, J.adjoint_inner_right, gs, gf]
    exact hz v

theorem second [CompleteSpace H] [CompleteSpace (graphSubmodule dom op)]
    (hs : IsSelfAdjointOp dom op) :
      let J := graphFstCLM dom op
      let D := graphSndCLM dom op
      let Jstar := ContinuousLinearMap.adjoint J
      let Dstar := ContinuousLinearMap.adjoint D
      ∀ t : H,
        (∃ (v : dom) (hv : op v ∈ dom),
          (v : H) = J (Jstar t) ∧ (v : H) + op ⟨op v, hv⟩ = t ∧
          ∀ (w : dom) (hw : op w ∈ dom), (w : H) + op ⟨op w, hw⟩ = t → w = v) ∧
        J (Dstar t) = D (Jstar t) := by
  dsimp only
  let J := graphFstCLM dom op
  let D := graphSndCLM dom op
  let Jstar := ContinuousLinearMap.adjoint J
  let Dstar := ContinuousLinearMap.adjoint D
  intro t
  obtain ⟨v, hv⟩ := g_surj dom op (Jstar t)
  have hvf : (v : H) = J (Jstar t) := congrArg J hv
  have hvs : op v = D (Jstar t) := congrArg D hv
  have hp := (first dom op).2.2.1 t
  obtain ⟨hd, hde⟩ := hs.2 (op v) (t - (v : H)) (by rw [hvf, hvs]; exact hp.1)
  constructor
  · refine ⟨v, hd, hvf, ?_, ?_⟩
    · rw [hde]; abel
    · intro w hw he
      apply Subtype.ext
      rw [hvf]
      apply hp.2 w
      intro a
      have h := hs.1 a ⟨op w, hw⟩
      change inner ℂ (op a) (op w) = inner ℂ (a : H) (op ⟨op w, hw⟩) at h
      rw [h, ← he]
      congr 1
      abel
  · have hg : Dstar t = g dom op ⟨op v, hd⟩ := by
      apply ext_inner
      intro s
      obtain ⟨a, rfl⟩ := g_surj dom op s
      rw [ContinuousLinearMap.adjoint_inner_right, gi, gf, gs, gs]
      change inner ℂ (op a) t = inner ℂ (a : H) (op v) +
        inner ℂ (op a) (op ⟨op v, hd⟩)
      rw [← hs.1 a v, hde, ← inner_add_right]
      congr 1
      abel
    rw [hg, ← hvs]
    rfl

theorem third [CompleteSpace H] [CompleteSpace (graphSubmodule dom op)]
    (hs : IsSymmetricOp dom op) :
    IsSelfAdjointOp dom op ↔
      ∀ t : H, ∃ (v : dom) (hv : op v ∈ dom), (v : H) + op ⟨op v, hv⟩ = t := by
  constructor
  · intro h t
    obtain ⟨v, hv, _, he, _⟩ := (second dom op h t).1
    exact ⟨v, hv, he⟩
  · intro h
    refine ⟨hs, ?_⟩
    intro y z hyz
    let J := graphFstCLM dom op
    let D := graphSndCLM dom op
    let s := J.adjoint y + D.adjoint z
    obtain ⟨v, hv⟩ := g_surj dom op s
    have hvf : (v : H) = J s := congrArg J hv
    have hvs : op v = D s := congrArg D hv
    let r := y - (v : H)
    let q := z - op v
    have hp : IsAdjointPair dom op r q := by
      intro a
      change inner ℂ (op a) (y - (v : H)) = inner ℂ (a : H) (z - op v)
      rw [inner_sub_right, inner_sub_right, hyz a, hs a v]
    have hq : ∀ a : dom, inner ℂ (a : H) r + inner ℂ (op a) q = 0 := by
      intro a
      have hh : inner ℂ (g dom op a) s = inner ℂ (a : H) y + inner ℂ (op a) z := by
        change inner ℂ (g dom op a) (J.adjoint y + D.adjoint z) = _
        rw [inner_add_right, ContinuousLinearMap.adjoint_inner_right,
          ContinuousLinearMap.adjoint_inner_right, gf, gs]
      rw [← hv, gi, gf, gf, gs, gs] at hh
      change inner ℂ (a : H) (y - (v : H)) + inner ℂ (op a) (z - op v) = 0
      rw [inner_sub_right, inner_sub_right]
      linear_combination -hh
    have hr0 : r = 0 := by
      obtain ⟨w, hw, he⟩ := h r
      have hh := hp ⟨op w, hw⟩
      change inner ℂ (op ⟨op w, hw⟩) r = inner ℂ (op w) q at hh
      apply (inner_self_eq_zero (𝕜 := ℂ)).mp
      calc
        inner ℂ r r = inner ℂ ((w : H) + op ⟨op w, hw⟩) r := congrArg (fun a => inner ℂ a r) he.symm
        _ = 0 := by rw [inner_add_left, hh]; exact hq w
    have hq0 : q = 0 := by
      obtain ⟨w, hw, he⟩ := h q
      have hh := hq ⟨op w, hw⟩
      have hh' := hp w
      rw [hr0, inner_zero_right] at hh hh'
      change 0 + inner ℂ (op ⟨op w, hw⟩) q = 0 at hh
      apply (inner_self_eq_zero (𝕜 := ℂ)).mp
      calc
        inner ℂ q q = inner ℂ ((w : H) + op ⟨op w, hw⟩) q := congrArg (fun a => inner ℂ a q) he.symm
        _ = 0 := by rw [inner_add_left, ← hh', zero_add]; simpa using hh
    have hy : y = (v : H) := sub_eq_zero.mp hr0
    have hz : z = op v := sub_eq_zero.mp hq0
    refine ⟨hy ▸ v.property, ?_⟩
    have he : (⟨y, hy ▸ v.property⟩ : dom) = v := Subtype.ext hy
    rw [he, hz]

noncomputable abbrev L2 := lp (fun _ : ℕ => ℂ) 2

def shiftFun (x : L2) : ℕ → ℂ
  | 0 => 0
  | n + 1 => x n

noncomputable def shiftVal (x : L2) : L2 :=
  ⟨shiftFun x, memℓp_gen (by
    apply (summable_nat_add_iff 1).mp
    exact (lp.memℓp x).summable (by norm_num))⟩

theorem shiftVal_norm (x : L2) : ‖shiftVal x‖ = ‖x‖ := by
  have hpos : 0 < (2 : ENNReal).toReal := by norm_num
  have h := lp.norm_rpow_eq_tsum hpos (shiftVal x)
  have hx := lp.norm_rpow_eq_tsum hpos x
  have hs := (lp.memℓp (shiftVal x)).summable hpos
  rw [hs.tsum_eq_zero_add] at h
  change ‖shiftVal x‖ ^ (2 : ENNReal).toReal =
    ‖(0 : ℂ)‖ ^ (2 : ENNReal).toReal + ∑' n : ℕ, ‖x n‖ ^ (2 : ENNReal).toReal at h
  rw [← hx] at h
  norm_num at h
  nlinarith [norm_nonneg (shiftVal x), norm_nonneg x]

noncomputable def shift : L2 →ₗᵢ[ℂ] L2 where
  toFun := shiftVal
  map_add' x y := by
    ext n
    cases n with
    | zero => change (0 : ℂ) = 0 + 0; simp
    | succ n => change (x + y) n = x n + y n; rfl
  map_smul' c x := by
    ext n
    cases n <;> simp [shiftVal, shiftFun]
  norm_map' := shiftVal_norm

theorem shift_zero (x : L2) : shift x 0 = 0 := rfl
theorem shift_succ (x : L2) (n : ℕ) : shift x (n+1) = x n := rfl

theorem shift_single (n : ℕ) : shift (lp.single 2 n (1 : ℂ)) = lp.single 2 (n+1) (1 : ℂ) := by
  ext i
  cases i with
  | zero => simp [shift_zero, lp.single_apply]
  | succ i => simp [shift_succ, lp.single_apply, Pi.single_apply]

theorem shift_fixed (x : L2) (h : shift x = x) : x = 0 := by
  ext n
  induction n with
  | zero => exact (congrArg (fun t : L2 => t 0) h).symm
  | succ n ih =>
    have hh := congrArg (fun t : L2 => t (n+1)) h
    change x n = x (n+1) at hh
    simpa [← hh] using ih

noncomputable def cayA : L2 →ₗ[ℂ] L2 :=
  (1 / 2 : ℂ) • (LinearMap.id - shift.toLinearMap)

noncomputable def cayB : L2 →ₗ[ℂ] L2 :=
  (Complex.I / 2 : ℂ) • (LinearMap.id + shift.toLinearMap)

theorem cayA_apply (x : L2) : cayA x = (1 / 2 : ℂ) • (x - shift x) := rfl
theorem cayB_apply (x : L2) : cayB x = (Complex.I / 2 : ℂ) • (x + shift x) := rfl

theorem cayA_inj : Function.Injective cayA := by
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hh : cayA x = 0 := hx
  rw [cayA_apply, smul_eq_zero] at hh
  exact shift_fixed x (sub_eq_zero.mp (hh.resolve_left (by norm_num))).symm

noncomputable def cayDom : Submodule ℂ L2 := LinearMap.range cayA

noncomputable def cayEquiv : L2 ≃ₗ[ℂ] cayDom := LinearEquiv.ofInjective cayA cayA_inj

noncomputable def cayOp : cayDom →ₗ[ℂ] L2 := cayB.comp cayEquiv.symm.toLinearMap

theorem cayEquiv_coe (x : L2) : (cayEquiv x : L2) = cayA x := rfl

theorem cayOp_equiv (x : L2) : cayOp (cayEquiv x) = cayB x := by
  change cayB (cayEquiv.symm (cayEquiv x)) = cayB x
  rw [LinearEquiv.symm_apply_apply]

theorem caySymm : IsSymmetricOp cayDom cayOp := by
  intro u v
  obtain ⟨x, rfl⟩ := cayEquiv.surjective u
  obtain ⟨y, rfl⟩ := cayEquiv.surjective v
  rw [cayEquiv_coe, cayEquiv_coe, cayOp_equiv, cayOp_equiv, cayA_apply, cayA_apply,
    cayB_apply, cayB_apply]
  simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, map_div₀, map_one, map_ofNat, Complex.conj_I,
    shift.inner_map_map]
  ring

noncomputable def cayGraph : L2 →ₗᵢ[ℂ] WithLp 2 (L2 × L2) where
  toFun x := WithLp.toLp 2 (cayA x, cayB x)
  map_add' x y := by
    apply WithLp.ofLp_injective
    simp
  map_smul' c x := by
    apply WithLp.ofLp_injective
    simp
  norm_map' x := by
    have hpair : inner ℂ (WithLp.toLp 2 (cayA x, cayB x)) (WithLp.toLp 2 (cayA x, cayB x)) =
        inner ℂ x x := by
      rw [WithLp.prod_inner_apply]
      change inner ℂ (cayA x) (cayA x) + inner ℂ (cayB x) (cayB x) = inner ℂ x x
      rw [cayA_apply, cayB_apply]
      simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
        inner_sub_left, inner_sub_right, map_div₀, map_one, map_ofNat, Complex.conj_I,
        shift.inner_map_map]
      have hI := Complex.I_mul_I
      linear_combination -(inner ℂ x x / 2 + (inner ℂ x (shift x) + inner ℂ (shift x) x) / 4) * hI
    have hr := congrArg (RCLike.re : ℂ → ℝ) hpair
    rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at hr
    change ‖WithLp.toLp 2 (cayA x, cayB x)‖ = ‖x‖
    nlinarith [norm_nonneg (WithLp.toLp 2 (cayA x, cayB x)), norm_nonneg x]

theorem cayClosed : IsClosed (graphSubmodule cayDom cayOp : Set (WithLp 2 (L2 × L2))) := by
  have he : (graphSubmodule cayDom cayOp : Set (WithLp 2 (L2 × L2))) = Set.range cayGraph := by
    ext p
    constructor
    · rintro ⟨v, rfl⟩
      obtain ⟨x, rfl⟩ := cayEquiv.surjective v
      refine ⟨x, ?_⟩
      change WithLp.toLp 2 (cayA x, cayB x) = WithLp.toLp 2 ((cayEquiv x : L2), cayOp (cayEquiv x))
      rw [cayEquiv_coe, cayOp_equiv]
    · rintro ⟨x, rfl⟩
      refine ⟨cayEquiv x, ?_⟩
      change WithLp.toLp 2 ((cayEquiv x : L2), cayOp (cayEquiv x)) = WithLp.toLp 2 (cayA x, cayB x)
      rw [cayEquiv_coe, cayOp_equiv]
  rw [he]
  exact cayGraph.isometry.isUniformInducing.isComplete_range.isClosed

theorem cayDense : Dense (cayDom : Set L2) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro y hy
  have hh (n : ℕ) : y n = y (n+1) := by
    have hz := (Submodule.mem_orthogonal cayDom y).mp hy (cayA (lp.single 2 n (1 : ℂ)))
      ⟨lp.single 2 n (1 : ℂ), rfl⟩
    rw [cayA_apply, inner_smul_left, inner_sub_left, shift_single, lp.inner_single_left,
      lp.inner_single_left, RCLike.inner_apply, RCLike.inner_apply] at hz
    simp at hz
    exact sub_eq_zero.mp hz
  have hc (n : ℕ) : y n = y 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [← hh n, ih]
  have hs := (lp.memℓp y).summable (by norm_num : 0 < (2 : ENNReal).toReal)
  simp only [hc] at hs
  have hzero := (summable_const_iff (β := ℕ) (‖y 0‖ ^ (2 : ENNReal).toReal)).mp hs
  norm_num at hzero
  ext n
  simp [hc n, hzero]

theorem cayNotSelf : ¬ IsSelfAdjointOp cayDom cayOp := by
  intro h
  let e : L2 := lp.single 2 0 (1 : ℂ)
  have hp : IsAdjointPair cayDom cayOp e ((-Complex.I) • e) := by
    intro v
    obtain ⟨x, rfl⟩ := cayEquiv.surjective v
    rw [cayEquiv_coe, cayOp_equiv, cayB_apply, cayA_apply, inner_smul_left,
      inner_smul_right, inner_smul_left, inner_add_left, inner_sub_left]
    have hz : inner ℂ (shift x) e = 0 := by
      dsimp [e]
      rw [lp.inner_single_right, shift_zero, inner_zero_left]
    rw [hz]
    simp only [add_zero, sub_zero, map_div₀, map_one, map_ofNat, Complex.conj_I]
    ring
  obtain ⟨he, heq⟩ := h.2 e ((-Complex.I) • e) hp
  obtain ⟨x, hx⟩ := cayEquiv.surjective ⟨e, he⟩
  have ha : cayA x = e := congrArg Subtype.val hx
  have hb : cayB x = (-Complex.I) • e := by rw [← cayOp_equiv, hx, heq]
  have hz : x = 0 := by
    have hsum : cayB x + Complex.I • cayA x = Complex.I • x := by
      rw [cayB_apply, cayA_apply]
      module
    rw [ha, hb, neg_smul, neg_add_cancel] at hsum
    exact ((smul_eq_zero.mp hsum.symm).resolve_left Complex.I_ne_zero)
  have hez : e = 0 := by rw [← ha, hz, map_zero]
  have hh := congrArg (fun x : L2 => x 0) hez
  simp [e, lp.single_apply] at hh

theorem fourth :
    ∃ (dom : Submodule ℂ L2) (op : dom →ₗ[ℂ] L2)
        (hclosed : IsClosed (graphSubmodule dom op : Set (WithLp 2 (L2 × L2)))),
      let _ : CompleteSpace (graphSubmodule dom op) := hclosed.completeSpace_coe
      Dense (dom : Set L2) ∧ IsSymmetricOp dom op ∧ ¬ IsSelfAdjointOp dom op ∧
      (∃ t : L2, ∀ (v : dom) (hv : op v ∈ dom), (v : L2) + op ⟨op v, hv⟩ ≠ t) ∧
      ∃ T : L2 →L[ℂ] graphSubmodule dom op,
        ∀ (s : graphSubmodule dom op) (t : L2),
          inner ℂ (graphSndCLM dom op s) t = inner ℂ s (T t) := by
  let : CompleteSpace (graphSubmodule cayDom cayOp) := cayClosed.completeSpace_coe
  refine ⟨cayDom, cayOp, cayClosed, cayDense, caySymm, cayNotSelf, ?_, ?_⟩
  · have hn : ¬ ∀ t : L2, ∃ (v : cayDom) (hv : cayOp v ∈ cayDom), (v : L2) + cayOp ⟨cayOp v, hv⟩ = t :=
      fun h => cayNotSelf ((third cayDom cayOp caySymm).mpr h)
    push Not at hn
    exact hn
  · exact ⟨(graphSndCLM cayDom cayOp).adjoint, fun s t =>
      ((graphSndCLM cayDom cayOp).adjoint_inner_right s t).symm⟩

end OMA.Aux_mo_293890

theorem OMA.solution : type_of% @OMA.S_mo_293890.main := by
  open OMA.Aux_mo_293890 in
  refine ⟨?_, ?_, ?_, fourth⟩
  · intro H _ _ _ dom op hc
    let := hc.completeSpace_coe
    exact first dom op
  · intro H _ _ _ dom op hc hs
    let := hc.completeSpace_coe
    exact second dom op hs
  · intro H _ _ _ dom op hc hs
    let := hc.completeSpace_coe
    exact third dom op hs
