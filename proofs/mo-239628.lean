import OMAStatements.S_mo_239628
import Mathlib

namespace OMA.P_mo_239628

open OMA.S_mo_239628

private lemma octStar_neg (x : Oct) : octStar (-x) = -octStar x := by
  ext <;> simp [octStar]

private lemma octMul_neg_left (x y : Oct) : octMul (-x) y = -octMul x y := by
  ext <;> simp [octMul, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

private lemma octMul_neg_right (x y : Oct) : octMul x (-y) = -octMul x y := by
  ext <;> simp [octMul, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

private lemma octNormSq_neg (x : Oct) : octNormSq (-x) = octNormSq x := by
  simp [octNormSq, Quaternion.normSq_neg]

private lemma octDot_neg_neg (x y : Oct) : octDot (-x) (-y) = octDot x y := by
  simp [octDot, octStar_neg, octMul_neg_left, octMul_neg_right]

private lemma octDot_comm (x y : Oct) : octDot x y = octDot y x := by
  simp only [octDot, octMul, octStar, Quaternion.re_sub, Quaternion.re_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
    Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg]
  ring

private lemma octDot_self (x : Oct) : octDot x x = octNormSq x := by
  simp only [octDot, octMul, octStar, octNormSq, Quaternion.normSq_def',
    Quaternion.re_sub, Quaternion.re_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
    Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg]
  ring

private lemma octNormSq_mul_eq (x y : Oct) :
    octNormSq (octMul x y) = octNormSq x * octNormSq y := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  simp only [octNormSq, octMul, Quaternion.normSq_def',
    Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
    Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
    Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
  ring

private lemma oct_alt_left (x y : Oct) :
    octMul (octMul x x) y = octMul x (octMul x y) := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  ext <;>
    simp only [octMul,
      Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
      Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
      Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star] <;>
    ring

private lemma oct_alt_right (x y : Oct) :
    octMul (octMul y x) x = octMul y (octMul x x) := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  ext <;>
    simp only [octMul,
      Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
      Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
      Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star] <;>
    ring

private lemma oct_re_assoc (x y z : Oct) :
    (octMul (octMul x y) z).1.re = (octMul x (octMul y z)).1.re := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩; rcases z with ⟨e, f⟩
  simp only [octMul,
    Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
    Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
    Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
  ring

private lemma finrank_oct : Module.finrank ℝ Oct = 8 := by
  let e : (Fin 8 → ℝ) ≃ₗ[ℝ] Oct :=
    { toFun := fun v => (⟨v 0, v 1, v 2, v 3⟩, ⟨v 4, v 5, v 6, v 7⟩)
      invFun := fun x => ![x.1.re, x.1.imI, x.1.imJ, x.1.imK, x.2.re, x.2.imI, x.2.imJ, x.2.imK]
      left_inv := fun v => by funext i; fin_cases i <;> rfl
      right_inv := fun x => by ext <;> rfl
      map_add' := fun u v => by ext <;> rfl
      map_smul' := fun c u => by ext <;> rfl }
  rw [← e.finrank_eq, Module.finrank_fin_fun]

private lemma finrank_j3o : Module.finrank ℝ J3O = 27 := by
  have h1 : Module.finrank ℝ Oct = 8 := finrank_oct
  simp only [J3O, Module.finrank_prod, Module.finrank_self,
    show Module.finrank ℝ (Quaternion ℝ × Quaternion ℝ) = 8 from h1]

private lemma finrank_ker_eq_prod {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (K : Submodule ℝ E) (e : F ≃ₗ[ℝ] K) :
    Module.finrank ℝ K = Module.finrank ℝ F :=
  e.finrank_eq.symm

private lemma oct_eq_zero_of_eq_neg {x : Oct} (h : x = -x) : x = 0 := by
  have h2 : (2 : ℝ) • x = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr h
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

end OMA.P_mo_239628

open OMA.S_mo_239628 OMA.P_mo_239628 in
/-- Solution to `OMA.S_mo_239628.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_239628.main := by
  have hoct_ne : ∃ x y z : Oct, octMul (octMul x y) z ≠ octMul x (octMul y z) := by
    let e1 : Oct := (⟨0, 1, 0, 0⟩, 0)
    let e2 : Oct := (⟨0, 0, 1, 0⟩, 0)
    let e4 : Oct := (0, ⟨1, 0, 0, 0⟩)
    refine ⟨e1, e2, e4, fun h => ?_⟩
    have hq_ext : ∀ a b : Quaternion ℝ, a.re = b.re → a.imI = b.imI → a.imJ = b.imJ → a.imK = b.imK → a = b :=
      fun _ _ h1 h2 h3 h4 => by apply Quaternion.ext <;> assumption
    have h12_q : e1.1 * e2.1 = ⟨0, 0, 0, 1⟩ := by
      apply hq_ext
      · rw [Quaternion.re_mul]; dsimp only [e1, e2]; norm_num
      · rw [Quaternion.imI_mul]; dsimp only [e1, e2]; norm_num
      · rw [Quaternion.imJ_mul]; dsimp only [e1, e2]; norm_num
      · rw [Quaternion.imK_mul]; dsimp only [e1, e2]; norm_num
    have h12 : octMul e1 e2 = (⟨0, 0, 0, 1⟩, 0) := by
      simp only [octMul, octStar, show e1.2 = 0 from rfl, show e2.2 = 0 from rfl,
        star_zero, mul_zero, zero_mul, add_zero, h12_q]
      exact Prod.ext (sub_zero _) rfl
    have hq_mul : ∀ (a b c : Quaternion ℝ),
        a.re * b.re - a.imI * b.imI - a.imJ * b.imJ - a.imK * b.imK = c.re →
        a.re * b.imI + a.imI * b.re + a.imJ * b.imK - a.imK * b.imJ = c.imI →
        a.re * b.imJ - a.imI * b.imK + a.imJ * b.re + a.imK * b.imI = c.imJ →
        a.re * b.imK + a.imI * b.imJ - a.imJ * b.imI + a.imK * b.re = c.imK →
        a * b = c := fun a b c p1 p2 p3 p4 => by
      apply Quaternion.ext
      · rw [Quaternion.re_mul]; linarith
      · rw [Quaternion.imI_mul]; linarith
      · rw [Quaternion.imJ_mul]; linarith
      · rw [Quaternion.imK_mul]; linarith
    have hq_mul : ∀ (a b c : Quaternion ℝ),
        a.re * b.re - a.imI * b.imI - a.imJ * b.imJ - a.imK * b.imK = c.re →
        a.re * b.imI + a.imI * b.re + a.imJ * b.imK - a.imK * b.imJ = c.imI →
        a.re * b.imJ - a.imI * b.imK + a.imJ * b.re + a.imK * b.imI = c.imJ →
        a.re * b.imK + a.imI * b.imJ - a.imJ * b.imI + a.imK * b.re = c.imK →
        a * b = c := fun a b c p1 p2 p3 p4 => by
      apply Quaternion.ext
      · rw [Quaternion.re_mul]; linarith
      · rw [Quaternion.imI_mul]; linarith
      · rw [Quaternion.imJ_mul]; linarith
      · rw [Quaternion.imK_mul]; linarith
    have hlhs : octMul (octMul e1 e2) e4 = (0, ⟨0, 0, 0, 1⟩) := by
      rw [h12]
      let qk : Quaternion ℝ := ⟨0, 0, 0, 1⟩
      have hmul : e4.2 * qk = qk := by
        apply hq_mul <;> (dsimp only [e4, qk]; norm_num)
      change (qk * 0 - star e4.2 * 0, e4.2 * qk + 0 * star 0) = (0, qk)
      simp only [star_zero, mul_zero, zero_mul, sub_zero, add_zero, hmul]
    have h24 : octMul e2 e4 = (0, ⟨0, 0, 1, 0⟩) := by
      let qj : Quaternion ℝ := ⟨0, 0, 1, 0⟩
      have hmul : e4.2 * e2.1 = qj := by
        apply hq_mul <;> (dsimp only [e2, e4, qj]; norm_num)
      change (e2.1 * 0 - star e4.2 * 0, e4.2 * e2.1 + 0 * star 0) = (0, qj)
      simp only [star_zero, mul_zero, zero_mul, sub_zero, add_zero, hmul]
    have hrhs : octMul e1 (octMul e2 e4) = (0, ⟨0, 0, 0, -1⟩) := by
      rw [h24]
      let qj : Quaternion ℝ := ⟨0, 0, 1, 0⟩
      let qmk : Quaternion ℝ := ⟨0, 0, 0, -1⟩
      have hmul : qj * e1.1 = qmk := by
        apply hq_mul <;> (dsimp only [e1, qj, qmk]; norm_num)
      change (e1.1 * 0 - star qj * 0, qj * e1.1 + 0 * star 0) = (0, qmk)
      simp only [star_zero, mul_zero, zero_mul, sub_zero, add_zero, hmul]
    rw [hlhs, hrhs] at h
    have hk := congrArg (fun x : Oct => x.2.imK) h
    norm_num at hk
  have hcomm_one : ∀ A B : J3O, jMul A B = jMul B A ∧ jMul jOne A = A := by
    rintro ⟨⟨r1, r2, r3⟩, ⟨x1, x2, x3⟩⟩ ⟨⟨s1, s2, s3⟩, ⟨y1, y2, y3⟩⟩
    refine ⟨?_, ?_⟩
    · simp only [jMul, octDot_comm]
      refine Prod.ext (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))
        (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
        (ext <;> simp <;> ring)
    · simp only [jMul, jOne, octDot, octMul, octStar, Prod.fst_zero, Prod.snd_zero, Quaternion.re_zero, star_zero, mul_zero, zero_mul, sub_zero,
        add_zero, Quaternion.re_zero, zero_add, neg_zero]
      refine Prod.ext (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))
        (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
        (ext <;> simp <;> ring)
  have h12 : jSigma1 ≠ jSigma2 := by
    intro h
    have hv := congrArg (fun f : J3O →ₗ[ℝ] J3O => (f ((0, 0, 0), ((1, 0), 0, 0))).2.1.1.re) h
    simp [jSigma1, jSigma2] at hv; simp only [Quaternion.re_one] at hv; norm_num at hv
    try (simp only [Quaternion.re_one] at hv; norm_num at hv)
  have h23 : jSigma2 ≠ jSigma3 := by
    intro h
    have hv := congrArg (fun f : J3O →ₗ[ℝ] J3O => (f ((0, 0, 0), (0, (1, 0), 0))).2.2.1.1.re) h
    simp [jSigma2, jSigma3] at hv; simp only [Quaternion.re_one] at hv; norm_num at hv
    try (simp only [Quaternion.re_one] at hv; norm_num at hv)
  have h13 : jSigma1 ≠ jSigma3 := by
    intro h
    have hv := congrArg (fun f : J3O →ₗ[ℝ] J3O => (f ((0, 0, 0), ((1, 0), 0, 0))).2.1.1.re) h
    simp [jSigma1, jSigma3] at hv; simp only [Quaternion.re_one] at hv; norm_num at hv
    try (simp only [Quaternion.re_one] at hv; norm_num at hv)
  have hsig_props : ∀ σ ∈ ({jSigma1, jSigma2, jSigma3} : Set (J3O →ₗ[ℝ] J3O)),
      σ.comp σ = LinearMap.id ∧
      (∀ A B : J3O, σ (jMul A B) = jMul (σ A) (σ B) ∧ jTrace (σ A) = jTrace A ∧ jDet (σ A) = jDet A) ∧
      Module.finrank ℝ (LinearMap.ker (σ + LinearMap.id)) = 16 ∧
      Module.finrank ℝ (LinearMap.ker (σ - LinearMap.id)) = 11 := by
    have hfr16 : ∀ (f : (Oct × Oct) →ₗ[ℝ] J3O) (π : J3O →ₗ[ℝ] (Oct × Oct)),
        (∀ p, π (f p) = p) → (∀ A, A ∈ LinearMap.ker f.range.mkQ → True) →
        True := fun _ _ _ _ => trivial
    have mk_ker_16 : ∀ (σ : J3O →ₗ[ℝ] J3O) (emb : Oct × Oct → J3O) (proj : J3O → Oct × Oct),
        (∀ p, σ (emb p) = -emb p) →
        (∀ A, σ A = -A → A = emb (proj A)) →
        (∀ p, proj (emb p) = p) →
        (∀ p q, emb (p + q) = emb p + emb q) →
        (∀ (c : ℝ) p, emb (c • p) = c • emb p) →
        Module.finrank ℝ (LinearMap.ker (σ + LinearMap.id)) = 16 := by
      intro σ emb proj hneg hrec hpr hadd hsm
      let e : (Oct × Oct) →ₗ[ℝ] LinearMap.ker (σ + LinearMap.id) :=
        { toFun := fun p => ⟨emb p, by
            change σ (emb p) + emb p = 0; rw [hneg p, neg_add_cancel]⟩
          map_add' := fun p q => Subtype.ext (hadd p q)
          map_smul' := fun c p => Subtype.ext (hsm c p) }
      have hbij : Function.Bijective e := by
        refine ⟨fun p q h => ?_, fun ⟨A, hA⟩ => ?_⟩
        · have := congrArg (fun x => proj x.val) h
          simpa [e, hpr] using this
        · have hσ : σ A = -A := by
            have : σ A + A = 0 := hA
            exact eq_neg_of_add_eq_zero_left this
          exact ⟨proj A, Subtype.ext (hrec A hσ).symm⟩
      rw [← (LinearEquiv.ofBijective e hbij).finrank_eq, Module.finrank_prod, finrank_oct]
    have mk_ker_11 : ∀ (σ : J3O →ₗ[ℝ] J3O) (emb : (ℝ × ℝ × ℝ) × Oct → J3O) (proj : J3O → (ℝ × ℝ × ℝ) × Oct),
        (∀ p, σ (emb p) = emb p) →
        (∀ A, σ A = A → A = emb (proj A)) →
        (∀ p, proj (emb p) = p) →
        (∀ p q, emb (p + q) = emb p + emb q) →
        (∀ (c : ℝ) p, emb (c • p) = c • emb p) →
        Module.finrank ℝ (LinearMap.ker (σ - LinearMap.id)) = 11 := by
      intro σ emb proj hpos hrec hpr hadd hsm
      let e : ((ℝ × ℝ × ℝ) × Oct) →ₗ[ℝ] LinearMap.ker (σ - LinearMap.id) :=
        { toFun := fun p => ⟨emb p, by
            change σ (emb p) - emb p = 0; rw [hpos p, sub_self]⟩
          map_add' := fun p q => Subtype.ext (hadd p q)
          map_smul' := fun c p => Subtype.ext (hsm c p) }
      have hbij : Function.Bijective e := by
        refine ⟨fun p q h => ?_, fun ⟨A, hA⟩ => ?_⟩
        · have := congrArg (fun x => proj x.val) h
          simpa [e, hpr] using this
        · have hσ : σ A = A := sub_eq_zero.mp hA
          exact ⟨proj A, Subtype.ext (hrec A hσ).symm⟩
      rw [← (LinearEquiv.ofBijective e hbij).finrank_eq, Module.finrank_prod,
        Module.finrank_prod, Module.finrank_prod, Module.finrank_self, finrank_oct]
    intro σ hσ
    rcases hσ with rfl | rfl | rfl
    · refine ⟨?_, ?_, ?_, ?_⟩
      · apply LinearMap.ext; rintro ⟨⟨r1, r2, r3⟩, ⟨x1, x2, x3⟩⟩; simp [jSigma1]
      · rintro ⟨⟨r1, r2, r3⟩, ⟨x1, x2, x3⟩⟩ ⟨⟨s1, s2, s3⟩, ⟨y1, y2, y3⟩⟩
        refine ⟨?_, rfl, ?_⟩
        · simp only [jSigma1, LinearMap.coe_mk, AddHom.coe_mk, jMul, octDot_neg_neg, octStar_neg, octMul_neg_left, octMul_neg_right, smul_neg, neg_add, neg_neg]; exact Prod.ext (Prod.ext rfl (Prod.ext rfl rfl)) (Prod.ext (by module) (Prod.ext (by module) (by module)))
        · simp [jSigma1, jDet, octNormSq_neg, octMul_neg_left, octMul_neg_right]
      · exact mk_ker_16 jSigma1 (fun p => ((0, 0, 0), (0, p.1, p.2))) (fun A => (A.2.2.1, A.2.2.2))
          (fun p => by simp only [jSigma1, LinearMap.coe_mk, AddHom.coe_mk, Prod.neg_mk, neg_zero])
          (fun ⟨⟨r1, r2, r3⟩, ⟨x1, x2, x3⟩⟩ h => by
            have hr1 : r1 = -r1 := congrArg (fun A : J3O => A.1.1) h
            have hr2 : r2 = -r2 := congrArg (fun A : J3O => A.1.2.1) h
            have hr3 : r3 = -r3 := congrArg (fun A : J3O => A.1.2.2) h
            have hx1 : x1 = -x1 := congrArg (fun A : J3O => A.2.1) h
            have h1 : r1 = 0 := by linarith
            have h2 : r2 = 0 := by linarith
            have h3 : r3 = 0 := by linarith
            have h4 : x1 = 0 := oct_eq_zero_of_eq_neg hx1
            simp [h1, h2, h3, h4])
          (fun _ => rfl) (fun ⟨_, _⟩ ⟨_, _⟩ => Prod.ext (by simp) (by simp)) (fun _ ⟨_, _⟩ => Prod.ext (by simp) (by simp))
      · exact mk_ker_11 jSigma1 (fun p => (p.1, (p.2, 0, 0))) (fun A => (A.1, A.2.1))
          (fun p => by simp [jSigma1])
          (fun ⟨⟨r1, r2, r3⟩, ⟨x1, x2, x3⟩⟩ h => by
            have hx2 : -x2 = x2 := congrArg (fun A : J3O => A.2.2.1) h
            have hx3 : -x3 = x3 := congrArg (fun A : J3O => A.2.2.2) h
            have h2 : x2 = 0 := oct_eq_zero_of_eq_neg hx2.symm
            have h3 : x3 = 0 := oct_eq_zero_of_eq_neg hx3.symm
            simp [h2, h3])
          (fun _ => rfl) (fun ⟨_, _⟩ ⟨_, _⟩ => Prod.ext (by simp) (by simp)) (fun _ ⟨_, _⟩ => Prod.ext (by simp) (by simp))
    · refine ⟨?_, ?_, ?_, ?_⟩
      · apply LinearMap.ext; rintro ⟨⟨r1, r2, r3⟩, ⟨x1, x2, x3⟩⟩; simp [jSigma2]
      · rintro ⟨⟨r1, r2, r3⟩, ⟨x1, x2, x3⟩⟩ ⟨⟨s1, s2, s3⟩, ⟨y1, y2, y3⟩⟩
        refine ⟨?_, rfl, ?_⟩
        · simp only [jSigma2, LinearMap.coe_mk, AddHom.coe_mk, jMul, octDot_neg_neg, octStar_neg, octMul_neg_left, octMul_neg_right, smul_neg, neg_add, neg_neg]; exact Prod.ext (Prod.ext rfl (Prod.ext rfl rfl)) (Prod.ext (by module) (Prod.ext (by module) (by module)))
        · simp [jSigma2, jDet, octNormSq_neg, octMul_neg_left, octMul_neg_right]
      · exact mk_ker_16 jSigma2 (fun p => ((0, 0, 0), (p.1, 0, p.2))) (fun A => (A.2.1, A.2.2.2))
          (fun p => by simp only [jSigma2, LinearMap.coe_mk, AddHom.coe_mk, Prod.neg_mk, neg_zero])
          (fun ⟨⟨r1, r2, r3⟩, ⟨x1, x2, x3⟩⟩ h => by
            have hr1 : r1 = -r1 := congrArg (fun A : J3O => A.1.1) h
            have hr2 : r2 = -r2 := congrArg (fun A : J3O => A.1.2.1) h
            have hr3 : r3 = -r3 := congrArg (fun A : J3O => A.1.2.2) h
            have hx2 : x2 = -x2 := congrArg (fun A : J3O => A.2.2.1) h
            have h1 : r1 = 0 := by linarith
            have h2 : r2 = 0 := by linarith
            have h3 : r3 = 0 := by linarith
            have h4 : x2 = 0 := oct_eq_zero_of_eq_neg hx2
            simp [h1, h2, h3, h4])
          (fun _ => rfl) (fun ⟨_, _⟩ ⟨_, _⟩ => Prod.ext (by simp) (by simp)) (fun _ ⟨_, _⟩ => Prod.ext (by simp) (by simp))
      · exact mk_ker_11 jSigma2 (fun p => (p.1, (0, p.2, 0))) (fun A => (A.1, A.2.2.1))
          (fun p => by simp [jSigma2])
          (fun ⟨⟨r1, r2, r3⟩, ⟨x1, x2, x3⟩⟩ h => by
            have hx1 : -x1 = x1 := congrArg (fun A : J3O => A.2.1) h
            have hx3 : -x3 = x3 := congrArg (fun A : J3O => A.2.2.2) h
            have h1 : x1 = 0 := oct_eq_zero_of_eq_neg hx1.symm
            have h3 : x3 = 0 := oct_eq_zero_of_eq_neg hx3.symm
            simp [h1, h3])
          (fun _ => rfl) (fun ⟨_, _⟩ ⟨_, _⟩ => Prod.ext (by simp) (by simp)) (fun _ ⟨_, _⟩ => Prod.ext (by simp) (by simp))
    · refine ⟨?_, ?_, ?_, ?_⟩
      · apply LinearMap.ext; rintro ⟨⟨r1, r2, r3⟩, ⟨x1, x2, x3⟩⟩; simp [jSigma3]
      · rintro ⟨⟨r1, r2, r3⟩, ⟨x1, x2, x3⟩⟩ ⟨⟨s1, s2, s3⟩, ⟨y1, y2, y3⟩⟩
        refine ⟨?_, rfl, ?_⟩
        · simp only [jSigma3, LinearMap.coe_mk, AddHom.coe_mk, jMul, octDot_neg_neg, octStar_neg, octMul_neg_left, octMul_neg_right, smul_neg, neg_add, neg_neg]; exact Prod.ext (Prod.ext rfl (Prod.ext rfl rfl)) (Prod.ext (by module) (Prod.ext (by module) (by module)))
        · simp [jSigma3, jDet, octNormSq_neg, octMul_neg_left, octMul_neg_right]
      · exact mk_ker_16 jSigma3 (fun p => ((0, 0, 0), (p.1, p.2, 0))) (fun A => (A.2.1, A.2.2.1))
          (fun p => by simp only [jSigma3, LinearMap.coe_mk, AddHom.coe_mk, Prod.neg_mk, neg_zero])
          (fun ⟨⟨r1, r2, r3⟩, ⟨x1, x2, x3⟩⟩ h => by
            have hr1 : r1 = -r1 := congrArg (fun A : J3O => A.1.1) h
            have hr2 : r2 = -r2 := congrArg (fun A : J3O => A.1.2.1) h
            have hr3 : r3 = -r3 := congrArg (fun A : J3O => A.1.2.2) h
            have hx3 : x3 = -x3 := congrArg (fun A : J3O => A.2.2.2) h
            have h1 : r1 = 0 := by linarith
            have h2 : r2 = 0 := by linarith
            have h3 : r3 = 0 := by linarith
            have h4 : x3 = 0 := oct_eq_zero_of_eq_neg hx3
            simp [h1, h2, h3, h4])
          (fun _ => rfl) (fun ⟨_, _⟩ ⟨_, _⟩ => Prod.ext (by simp) (by simp)) (fun _ ⟨_, _⟩ => Prod.ext (by simp) (by simp))
      · exact mk_ker_11 jSigma3 (fun p => (p.1, (0, 0, p.2))) (fun A => (A.1, A.2.2.2))
          (fun p => by simp [jSigma3])
          (fun ⟨⟨r1, r2, r3⟩, ⟨x1, x2, x3⟩⟩ h => by
            have hx1 : -x1 = x1 := congrArg (fun A : J3O => A.2.1) h
            have hx2 : -x2 = x2 := congrArg (fun A : J3O => A.2.2.1) h
            have h1 : x1 = 0 := oct_eq_zero_of_eq_neg hx1.symm
            have h2 : x2 = 0 := oct_eq_zero_of_eq_neg hx2.symm
            simp [h1, h2])
          (fun _ => rfl) (fun ⟨_, _⟩ ⟨_, _⟩ => Prod.ext (by simp) (by simp)) (fun _ ⟨_, _⟩ => Prod.ext (by simp) (by simp))
  have hL_eval : ∀ A : J3O, jLeftE1 A = ((A.1.1, 0, 0), (0, ((1 : ℝ) / 2) • A.2.2.1, ((1 : ℝ) / 2) • A.2.2.2)) := by
    rintro ⟨⟨r1, r2, r3⟩, ⟨x1, x2, x3⟩⟩
    change jMul jE1 ((r1, r2, r3), (x1, x2, x3)) = _
    simp only [jMul, jE1, octDot, octMul, octStar, star_zero, mul_zero, zero_mul, sub_zero,
      add_zero, Quaternion.re_zero, zero_add, neg_zero, Prod.fst_zero, Prod.snd_zero]
    refine Prod.ext (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))
      (Prod.ext ?_ (Prod.ext ?_ ?_))
    · exact Prod.ext (by apply Quaternion.ext <;> simp) (by apply Quaternion.ext <;> simp)
    · exact Prod.ext (by apply Quaternion.ext <;> simp <;> ring) (by apply Quaternion.ext <;> simp <;> ring)
    · exact Prod.ext (by apply Quaternion.ext <;> simp <;> ring) (by apply Quaternion.ext <;> simp <;> ring)
  have hpeirce :
      Module.finrank ℝ (LinearMap.ker (jLeftE1 - LinearMap.id)) = 1 ∧
      Module.finrank ℝ (LinearMap.ker (jLeftE1 - ((1 : ℝ) / 2) • LinearMap.id)) = 16 ∧
      Module.finrank ℝ (LinearMap.ker jLeftE1) = 10 := by
    refine ⟨?_, ?_, ?_⟩
    · let e1 : ℝ →ₗ[ℝ] LinearMap.ker (jLeftE1 - LinearMap.id) :=
        { toFun := fun r => ⟨((r, 0, 0), (0, 0, 0)), by
            change jLeftE1 _ - _ = 0; rw [hL_eval]; simp⟩
          map_add' := fun a b => Subtype.ext (by simp)
          map_smul' := fun c a => Subtype.ext (by simp) }
      have hbij : Function.Bijective e1 :=
        ⟨fun a b h => by simpa [e1] using congrArg (fun x => x.val.1.1) h,
         fun ⟨⟨⟨r1, r2, r3⟩, ⟨x1, x2, x3⟩⟩, hA⟩ => by
          have he : jLeftE1 ((r1, r2, r3), (x1, x2, x3)) = ((r1, r2, r3), (x1, x2, x3)) :=
            sub_eq_zero.mp hA
          rw [hL_eval] at he
          have hr2 : 0 = r2 := congrArg (fun A : J3O => A.1.2.1) he
          have hr3 : 0 = r3 := congrArg (fun A : J3O => A.1.2.2) he
          have hx1 : 0 = x1 := congrArg (fun A : J3O => A.2.1) he
          have hx2 : ((1 : ℝ) / 2) • x2 = x2 := congrArg (fun A : J3O => A.2.2.1) he
          have hx3 : ((1 : ℝ) / 2) • x3 = x3 := congrArg (fun A : J3O => A.2.2.2) he
          have h2 : x2 = 0 := by
            have h := congrArg (fun q : Oct => (2 : ℝ) • q) hx2
            simp only [smul_smul] at h; norm_num at h
            have hsub : (2 : ℝ) • x2 - x2 = 0 := sub_eq_zero.mpr h.symm
            rwa [show (2 : ℝ) • x2 - x2 = x2 by rw [two_smul, add_sub_cancel_right]] at hsub
          have h3 : x3 = 0 := by
            have h := congrArg (fun q : Oct => (2 : ℝ) • q) hx3
            simp only [smul_smul] at h; norm_num at h
            have hsub : (2 : ℝ) • x3 - x3 = 0 := sub_eq_zero.mpr h.symm
            rwa [show (2 : ℝ) • x3 - x3 = x3 by rw [two_smul, add_sub_cancel_right]] at hsub
          exact ⟨r1, Subtype.ext (by simp [e1, ← hr2, ← hr3, ← hx1, h2, h3])⟩⟩
      rw [← (LinearEquiv.ofBijective e1 hbij).finrank_eq, Module.finrank_self]
    · let e2 : (Oct × Oct) →ₗ[ℝ] LinearMap.ker (jLeftE1 - ((1 : ℝ) / 2) • LinearMap.id) :=
        { toFun := fun p => ⟨((0, 0, 0), (0, p.1, p.2)), by
            change jLeftE1 _ - ((1 : ℝ) / 2) • _ = 0; rw [hL_eval, LinearMap.id_apply]; simp only [Prod.mk_sub_mk, Prod.smul_mk, sub_self, smul_zero, mul_zero]⟩
          map_add' := fun p q => Subtype.ext (by simp; rfl)
          map_smul' := fun c p => Subtype.ext (by simp; rfl) }
      have hbij : Function.Bijective e2 :=
        ⟨fun p q h => by
          have h1 := congrArg (fun x => x.val.2.2.1) h
          have h2 := congrArg (fun x => x.val.2.2.2) h
          exact Prod.ext (by simpa [e2] using h1) (by simpa [e2] using h2),
         fun ⟨⟨⟨r1, r2, r3⟩, ⟨x1, x2, x3⟩⟩, hA⟩ => by
          have he : jLeftE1 ((r1, r2, r3), (x1, x2, x3)) = ((1 : ℝ) / 2) • ((r1, r2, r3), (x1, x2, x3)) :=
            sub_eq_zero.mp hA
          rw [hL_eval] at he
          have hr1 : r1 = ((1 : ℝ) / 2) * r1 := congrArg (fun A : J3O => A.1.1) he
          have hr2 : 0 = ((1 : ℝ) / 2) * r2 := congrArg (fun A : J3O => A.1.2.1) he
          have hr3 : 0 = ((1 : ℝ) / 2) * r3 := congrArg (fun A : J3O => A.1.2.2) he
          have hx1 : 0 = ((1 : ℝ) / 2) • x1 := congrArg (fun A : J3O => A.2.1) he
          have h1 : x1 = 0 := by
            have := congrArg (fun q : Oct => (2 : ℝ) • q) hx1
            simpa [smul_smul] using this.symm
          exact ⟨(x2, x3), Subtype.ext (by simp [e2, show r1 = 0 by linarith, show r2 = 0 by linarith,
            show r3 = 0 by linarith, h1])⟩⟩
      rw [← (LinearEquiv.ofBijective e2 hbij).finrank_eq, Module.finrank_prod, finrank_oct]
    · let e0 : ((ℝ × ℝ) × Oct) →ₗ[ℝ] LinearMap.ker jLeftE1 :=
        { toFun := fun p => ⟨((0, p.1.1, p.1.2), (p.2, 0, 0)), by
            change jLeftE1 _ = 0; rw [hL_eval]; simp⟩
          map_add' := fun p q => Subtype.ext (by simp; rfl)
          map_smul' := fun c p => Subtype.ext (by simp; rfl) }
      have hbij : Function.Bijective e0 :=
        ⟨fun p q h => by
          have h1 := congrArg (fun x => x.val.1.2.1) h
          have h2 := congrArg (fun x => x.val.1.2.2) h
          have h3 := congrArg (fun x => x.val.2.1) h
          exact Prod.ext (Prod.ext (by simpa [e0] using h1) (by simpa [e0] using h2))
            (by simpa [e0] using h3),
         fun ⟨⟨⟨r1, r2, r3⟩, ⟨x1, x2, x3⟩⟩, hA⟩ => by
          have he : jLeftE1 ((r1, r2, r3), (x1, x2, x3)) = 0 := hA
          rw [hL_eval] at he
          have hr1 : r1 = 0 := congrArg (fun A : J3O => A.1.1) he
          have hx2 : ((1 : ℝ) / 2) • x2 = 0 := congrArg (fun A : J3O => A.2.2.1) he
          have hx3 : ((1 : ℝ) / 2) • x3 = 0 := congrArg (fun A : J3O => A.2.2.2) he
          have h2 : x2 = 0 := by
            have h := congrArg (fun q : Oct => (2 : ℝ) • q) hx2
            simp only [smul_smul] at h; norm_num at h
            exact h
          have h3 : x3 = 0 := by
            have h := congrArg (fun q : Oct => (2 : ℝ) • q) hx3
            simp only [smul_smul] at h; norm_num at h
            exact h
          exact ⟨((r2, r3), x1), Subtype.ext (by simp [e0, hr1, h2, h3])⟩⟩
      rw [← (LinearEquiv.ofBijective e0 hbij).finrank_eq, Module.finrank_prod,
        Module.finrank_prod, Module.finrank_self, finrank_oct]
  have hop1 : Function.Injective op1Embed ∧
      ∀ p : ℝ × Oct, (2 * p.1 - 1) ^ 2 + 4 * octNormSq p.2 = 1 →
        jMul (op1Embed p) (op1Embed p) = op1Embed p ∧ jTrace (op1Embed p) = 1 ∧ jDet (op1Embed p) = 0 := by
    refine ⟨fun ⟨t1, x1⟩ ⟨t2, x2⟩ h => Prod.ext
      (congrArg (fun A : J3O => A.1.1) h) (congrArg (fun A : J3O => A.2.2.2) h), ?_⟩
    rintro ⟨t, x⟩ hs
    have hq : octNormSq x = t - t ^ 2 := by linarith
    refine ⟨?_, by simp [op1Embed, jTrace], ?_⟩
    · have h0 : octNormSq 0 = 0 := by simp [octNormSq]
      have hm0l : ∀ a : Oct, octMul 0 a = 0 := fun a => by simp [octMul]
      have hm0r : ∀ a : Oct, octMul a 0 = 0 := fun a => by simp [octMul]
      have hs0 : octStar 0 = 0 := by simp [octStar]
      simp only [op1Embed, jMul, octDot_self, h0, hs0, hm0l, hm0r, mul_zero, zero_mul, add_zero, zero_add, smul_zero]
      refine Prod.ext (Prod.ext (by nlinarith [hq]) (Prod.ext (by nlinarith [hq]) rfl))
        (Prod.ext rfl (Prod.ext rfl ?_))
      rw [← add_smul, show (t + (1 - t)) / 2 + (t + (1 - t)) / 2 = 1 by ring, one_smul]
    · have h0 : octNormSq 0 = 0 := by simp [octNormSq]
      have hm0l : ∀ a : Oct, octMul 0 a = 0 := fun a => by simp [octMul]
      have hd0 : octDot 0 (octMul 0 x) = 0 := by simp [octDot, octMul]; rfl
      simp only [op1Embed, jDet, h0, hd0, hm0l, mul_zero, zero_mul, sub_zero, add_zero]
      change 0 + 2 * (0 : Quaternion ℝ).re = 0
      simp [Quaternion.re_zero]
  exact ⟨fun x y z => ⟨octNormSq_mul_eq x y, oct_alt_left x y, oct_alt_right x y, oct_re_assoc x y z⟩,
    hoct_ne, finrank_j3o, hcomm_one, h12, h23, h13, hsig_props, hpeirce, hop1⟩
