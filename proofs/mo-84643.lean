import OMAStatements.S_mo_84643
import Mathlib

open OMA.S_mo_84643 Complex
namespace OMA_Helpers
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma basic (A : DenselyDefinedOp H) :
    (IsFSKillingGenerator A ↔ IsSymmetricOp A) ∧
    (IsSymmetricOp A → ∀ p u v, fsMetricVariation A p u v = 0) := by
  constructor
  · constructor
    · intro h u v
      have a := h u v
      have b := h u (I • v)
      simp [inner_smul_left, inner_smul_right] at a b
      exact Complex.ext (by linarith) (by linarith)
    · intro h u v
      simp [inner_smul_left, inner_smul_right, h _ _]
  · intro h p u v
    simp [fsMetricVariation, inner_smul_left, inner_smul_right, h _ _]

lemma realDiag {A : DenselyDefinedOp H} (h : IsSymmetricOp A) (x : A.dom) :
    (inner ℂ (A.apply x) (x : H)).im = 0 := by
  have e := congrArg Complex.im ((inner_conj_symm (𝕜 := ℂ) (x : H) (A.apply x)).trans (h x x).symm)
  simp only [conj_im] at e
  linarith

lemma pyth {A : DenselyDefinedOp H} (h : IsSymmetricOp A) (x : A.dom) :
    ‖A.apply x + I • (x : H)‖ ^ 2 = ‖A.apply x‖ ^ 2 + ‖(x : H)‖ ^ 2 ∧
    ‖A.apply x - I • (x : H)‖ ^ 2 = ‖A.apply x‖ ^ 2 + ‖(x : H)‖ ^ 2 := by
  simp [norm_add_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ), inner_smul_right,
    norm_smul, realDiag h]

lemma eigen {A : DenselyDefinedOp H} (h : IsSelfAdjointOp A) (y : H) (c : ℂ)
    (hc : c.im ≠ 0) (hy : IsAdjointPair A y (c • y)) : y = 0 := by
  obtain ⟨m, hm⟩ := h.2 _ _ hy
  have e := realDiag h.1 ⟨y,m⟩
  rw [hm, inner_smul_left] at e
  change ((starRingEnd ℂ) c * inner ℂ y y).im = 0 at e
  simpa [inner_self_eq_norm_sq_to_K, sq, hc] using e

lemma minus {A : DenselyDefinedOp H} (h : IsSelfAdjointOp A) (y : H)
    (hy : ∀ x : A.dom, inner ℂ (A.apply x - I • (x : H)) y = 0) : y = 0 := by
  apply eigen h y (-I) (by simp)
  intro x
  simpa [inner_sub_left, inner_smul_left, inner_smul_right, sub_eq_zero,
    add_eq_zero_iff_eq_neg, mul_comm] using hy x

lemma plus {A : DenselyDefinedOp H} (h : IsSelfAdjointOp A) (y : H)
    (hy : ∀ x : A.dom, inner ℂ (A.apply x + I • (x : H)) y = 0) : y = 0 := by
  apply eigen h y I (by simp)
  intro x
  simpa [inner_add_left, inner_smul_left, inner_smul_right,
    ← sub_eq_add_neg, sub_eq_zero, mul_comm] using hy x

def S : Ell2 →ₗ[ℂ] Ell2 where
  toFun x := ⟨fun n => Nat.casesOn n 0 (fun k => x k), by
    apply (memℓp_gen_iff (p := 2) (by norm_num)).mpr
    apply (summable_nat_add_iff 1).mp
    exact (memℓp_gen_iff (p := 2) (by norm_num)).mp (lp.memℓp x)⟩
  map_add' x y := by
    apply lp.ext
    funext n
    cases n with
    | zero => exact (zero_add (0 : ℂ)).symm
    | succ => rfl
  map_smul' c x := by
    apply lp.ext
    funext n
    cases n with
    | zero => exact (smul_zero c : c • (0 : ℂ) = 0).symm
    | succ => rfl

lemma iso (x y : Ell2) : inner ℂ (S x) (S y) = inner ℂ x y := by
  rw [lp.inner_eq_tsum, (lp.hasSum_inner (𝕜 := ℂ) (S x) (S y)).summable.tsum_eq_zero_add]
  change inner ℂ (0 : ℂ) (0 : ℂ) + _ = _
  rw [inner_zero_left, zero_add]
  exact (lp.inner_eq_tsum (𝕜 := ℂ) x y).symm

def D : Ell2 →ₗ[ℂ] Ell2 := LinearMap.id - S

lemma fixed (x : Ell2) (h : D x = 0) : x = 0 := by
  have e : x = S x := sub_eq_zero.mp h
  apply lp.ext
  funext n
  change x n = 0
  induction n with
  | zero => rw [e]; rfl
  | succ n ih => rw [e]; exact ih

lemma denseD : Dense (D.range : Set Ell2) := by
  have h : D.rangeᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    apply fixed x
    have e := (D.range.mem_orthogonal x).mp hx (D x) ⟨x,rfl⟩
    change inner ℂ (x - S x) x = 0 at e
    rw [inner_sub_left, sub_eq_zero] at e
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    change inner ℂ (x - S x) (x - S x) = 0
    rw [inner_sub_left, inner_sub_right, inner_sub_right, iso,
      ← inner_conj_symm (𝕜 := ℂ) x (S x), ← e, inner_conj_symm]
    simp
  intro x
  change x ∈ D.range.topologicalClosure
  rw [← Submodule.orthogonal_orthogonal_eq_closure, h]
  simp

lemma maximal {A T : DenselyDefinedOp H}
    (sur : ∀ w : H, ∃ x : A.dom, A.apply x + I • (x : H) = w)
    (ht : IsSymmetricOp T) (he : Extends T A) : T.dom = A.dom := by
  obtain ⟨le, he⟩ := he
  refine le_antisymm ?_ le
  intro y hy
  let v : T.dom := ⟨y,hy⟩
  obtain ⟨x,hx⟩ := sur (T.apply v + I • (v : H))
  let u : T.dom := ⟨x,le x.property⟩
  have eq : T.apply (u-v) + I • ((u-v : T.dom) : H) = 0 := by
    rw [map_sub, Submodule.coe_sub, smul_sub, sub_add_sub_comm]
    exact sub_eq_zero.mpr ((congrArg (· + I • (x : H)) (he x)).trans hx)
  have p := (pyth ht (u-v)).1
  rw [eq, norm_zero] at p
  have z : ((u-v : T.dom) : H) = 0 :=
    norm_eq_zero.mp (by nlinarith [sq_nonneg ‖T.apply (u-v)‖])
  rw [Submodule.coe_sub, sub_eq_zero] at z
  change (v : H) ∈ A.dom
  exact z ▸ (show (u : H) ∈ A.dom from x.property)

lemma project {A T : DenselyDefinedOp H}
    (sur : ∀ w : H, ∃ x : A.dom, A.apply x + I • (x : H) = w)
    (ha : IsSymmetricOp A) (ht : IsSelfAdjointOp T)
    (u : A.dom) (hu : (u : H) ≠ 0) (y : H) (hy : y ≠ 0)
    (defect : ∀ x : A.dom, inner ℂ (A.apply x - I • (x : H)) y = 0) :
    ¬ ∃ h : A.dom ≤ T.dom, ∀ x : A.dom, ∃ c : ℂ,
      T.apply ⟨x.1, h x.2⟩ = A.apply x + c • (x : H) := by
  rintro ⟨le, h⟩
  let j := Submodule.inclusion le
  let B := T.apply.comp j - A.apply
  change ∀ x : A.dom, ∃ c : ℂ, T.apply (j x) = A.apply x + c • (x : H) at h
  obtain ⟨c,hc⟩ := h u
  have cr := realDiag ht.1 (j u)
  rw [hc, inner_add_left, inner_smul_left] at cr
  change (inner ℂ (A.apply u) (u : H) + _ * inner ℂ (u : H) (u : H)).im = 0 at cr
  simp [realDiag ha, inner_self_eq_norm_sq_to_K, sq, hu] at cr
  have aux (x : A.dom) (hx : inner ℂ (u : H) (x : H) ≠ 0) :
      B x = c • (x : H) := by
    obtain ⟨d,hd⟩ := h x
    have e := ht.1 (j u) (j x)
    rw [hc, hd] at e
    change inner ℂ _ (x : H) = inner ℂ (u : H) _ at e
    rw [inner_add_left, inner_add_right, ha u x, inner_smul_left, inner_smul_right,
      add_right_inj, mul_left_inj' hx] at e
    change T.apply (j x) - A.apply x = _
    rw [hd, add_sub_cancel_left, ← e, Complex.conj_eq_iff_im.mpr cr]
  have bx (x : A.dom) : B x = c • (x : H) := by
    by_cases hx : inner ℂ (u : H) (x : H) = 0
    · have a := aux (x+u) (by simp [hx, hu])
      rw [map_add, Submodule.coe_add, smul_add, aux u (by simp [hu]), add_left_inj] at a
      exact a
    · exact aux x hx
  let U : DenselyDefinedOp H := ⟨T.dom, T.dense, T.apply - c • T.dom.subtype⟩
  have us : IsSymmetricOp U := by
    intro x z
    change inner ℂ (T.apply x - c • (x : H)) (z : H) =
      inner ℂ (x : H) (T.apply z - c • (z : H))
    rw [inner_sub_left, inner_sub_right, ht.1 x z, inner_smul_left, inner_smul_right,
      Complex.conj_eq_iff_im.mpr cr]
  have dom : T.dom = A.dom := maximal (T := U) sur us ⟨le, fun x => by
    change T.apply (j x) - c • (x : H) = A.apply x
    exact sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp (bx x)).trans (add_comm _ _))⟩
  apply hy
  apply eigen ht y (c - I) (by simp [cr])
  intro w
  let x : A.dom := ⟨w, dom ▸ w.property⟩
  change inner ℂ (T.apply (j x)) y = inner ℂ (x : H) _
  have b := bx x
  change T.apply (j x) - A.apply x = _ at b
  have e := defect x
  rw [inner_sub_left, sub_eq_zero, inner_smul_left, conj_I] at e
  rw [sub_eq_iff_eq_add.mp b, inner_add_left, e, inner_smul_left,
    Complex.conj_eq_iff_im.mpr cr, inner_smul_right]
  change _ = _ * inner ℂ (x : H) y
  ring

lemma build :
    ∃ A : DenselyDefinedOp Ell2, IsSymmetricOp A ∧
      (∃ e : Ell2, e ≠ 0 ∧ ∀ x : A.dom, inner ℂ (A.apply x - I • (x : Ell2)) e = 0) ∧
      (∀ w : Ell2, ∃ x : A.dom, A.apply x + I • (x : Ell2) = w) := by
  let E := LinearEquiv.ofInjective D (show Function.Injective D from by
    intro x y h
    exact sub_eq_zero.mp (fixed _ (by rw [map_sub, h, sub_self])))
  let F : Ell2 →ₗ[ℂ] Ell2 := I • (LinearMap.id + S)
  let A : DenselyDefinedOp Ell2 := ⟨D.range, denseD, F.comp E.symm.toLinearMap⟩
  have act (x : Ell2) : A.apply (E x) = I • (x + S x) := by
    change F (E.symm (E x)) = _
    rw [E.symm_apply_apply]
    rfl
  have val (x : Ell2) : (E x : Ell2) = x - S x := rfl
  refine ⟨A, ?_, ?_, ?_⟩
  · intro a b
    obtain ⟨x,rfl⟩ := E.surjective a
    obtain ⟨y,rfl⟩ := E.surjective b
    rw [act, act, val, val, inner_smul_left, inner_smul_right, conj_I]
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, iso]
    ring
  · let e : Ell2 := lp.single 2 0 1
    refine ⟨e, ?_, ?_⟩
    · intro he
      have h := congrArg (fun x : Ell2 => x 0) he
      simp [e] at h
    · intro a
      obtain ⟨x,rfl⟩ := E.surjective a
      rw [act, val, inner_sub_left, inner_smul_left, inner_smul_left,
        inner_add_left, inner_sub_left]
      have h : inner ℂ (S x) e = 0 := by
        unfold e
        rw [lp.inner_single_right]
        exact inner_zero_left _
      simp [h]
  · intro w
    let x := ((I + I)⁻¹) • w
    refine ⟨E x, ?_⟩
    rw [act, val, ← smul_add, add_add_sub_cancel, smul_add, ← add_smul I I]
    exact smul_inv_smul₀ (show I + I ≠ 0 by
      intro h
      have := congrArg Complex.im h
      norm_num at this) w

end
end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_84643.main := by
  refine ⟨fun _ _ _ A => basic A, ?_, ?_, ?_⟩
  · intro H _ _ A h
    exact ⟨(basic A).1.mpr h.1, pyth h.1, minus h, plus h⟩
  · obtain ⟨A, ha, ⟨e, he, defect⟩, sur⟩ := build
    have ns : ¬ IsSelfAdjointOp A := fun h => he (minus h e defect)
    obtain ⟨u,hu⟩ := sur e
    have un : (u : Ell2) ≠ 0 := by
      intro h
      have z : u = 0 := Subtype.ext h
      apply he
      rw [← hu, z]
      simp
    refine ⟨A, (basic A).1.mpr ha, (basic A).2 ha, ns, ⟨e, he, defect⟩, sur,
      fun T ht => maximal sur ht, fun T ht => project sur ha ht u un e he defect, ?_⟩
    rintro T ht ⟨le, eq⟩
    exact project sur ha ht u un e he defect ⟨le, fun x => ⟨0, by simp [eq x]⟩⟩
  · intro H _ _ A top hk
    have h := (basic A).1.mp hk
    refine ⟨h, ?_⟩
    intro y z hz
    have all (v : H) : v ∈ A.dom := by rw [top]; trivial
    refine ⟨all y, ?_⟩
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    let x : A.dom := ⟨A.apply ⟨y,all y⟩ - z, all _⟩
    change inner ℂ (x : H) _ = 0
    rw [inner_sub_right, ← h x _, hz x, sub_self]
