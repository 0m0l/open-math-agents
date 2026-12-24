import OMAStatements.S_mo_100804
import Mathlib

namespace OMA_H_S
open OMA.S_mo_100804
open scoped ContDiff Topology

noncomputable def L : E 3 →L[ℝ] E 4 :=
  ∑ i : Fin 3, (EuclideanSpace.proj i).smulRight (EuclideanSpace.single i.castSucc (1:ℝ))
noncomputable def P : E 4 →L[ℝ] E 3 :=
  ∑ i : Fin 3, (EuclideanSpace.proj i.castSucc).smulRight (EuclideanSpace.single i (1:ℝ))
noncomputable def e : E 4 := EuclideanSpace.single 3 (1:ℝ)
noncomputable def F : E 3 → E 4 := fun x => L x + (x 0)^2 • e

lemma PL (v : E 3) : P (L v) = v := by
  ext j
  fin_cases j <;> simp [P, L, Fin.sum_univ_three, Fin.ext_iff]
lemma Pe : P e = 0 := by
  ext j
  fin_cases j <;> simp [P, e, Fin.sum_univ_three, Fin.ext_iff]

lemma hx0 (x : E 3) : HasFDerivAt (fun y : E 3 => y 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt

lemma hF (x : E 3) : HasFDerivAt F (L + ((2 * x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight e) x := by
  have := L.hasFDerivAt.add (((hx0 x).pow 2).smul_const e) (x := x)
  refine this.congr_fderiv ?_
  simp

lemma pd (i : Fin 3) (x : E 3) : partialDeriv F i x =
    EuclideanSpace.single i.castSucc (1:ℝ) + (if i = 0 then 2 * x 0 else 0) • e := by
  unfold partialDeriv stdBasis
  rw [(hF x).fderiv]
  have : L (EuclideanSpace.single i (1:ℝ)) = EuclideanSpace.single i.castSucc (1:ℝ) := by
    ext j
    fin_cases i <;> fin_cases j <;> simp [L, Fin.sum_univ_three, Fin.ext_iff]
  rw [ContinuousLinearMap.add_apply, this]
  congr 1
  fin_cases i <;> simp

lemma metric (x : E 3) (i j : Fin 3) : inducedMetric F x i j =
    (if i = j then 1 else 0) + (if i = 0 then 2 * x 0 else 0) * (if j = 0 then 2 * x 0 else 0) := by
  unfold inducedMetric
  rw [pd, pd]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, e,
    EuclideanSpace.inner_single_left, map_one, one_mul]
  fin_cases i <;> fin_cases j <;> simp [Fin.ext_iff]

noncomputable def D (a : Fin 3) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (f : E 3 → G) (x : E 3) : G :=
  fderiv ℝ f x (stdBasis 3 a)

lemma Dcd {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (a : Fin 3) (f : E 3 → G) (m n : WithTop ℕ∞)
    (hf : ContDiff ℝ n f) (h : m + 1 ≤ n) : ContDiff ℝ m (D a f) :=
  (hf.fderiv_right h).clm_apply contDiff_const

lemma Dsymm (a b : Fin 3) (f : E 3 → E 4) (hf : ContDiff ℝ 2 f) (x : E 3) :
    D a (D b f) x = D b (D a f) x := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) x
  have s := (hf.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  have k : ∀ c d : Fin 3, D c (D d f) x = fderiv ℝ (fderiv ℝ f) x (stdBasis 3 c) (stdBasis 3 d) := by
    intro c d
    unfold D
    rw [fderiv_clm_apply h1 (differentiableAt_const _)]
    simp
  rw [k, k]
  exact s _ _

lemma Dinner (a : Fin 3) (f g : E 3 → E 4) (x : E 3) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    D a (fun y => inner ℝ (f y) (g y)) x = inner ℝ (f x) (D a g x) + inner ℝ (D a f x) (g x) := by
  unfold D
  exact fderiv_inner_apply ℝ hf hg _

lemma Dev {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (a : Fin 3) {f g : E 3 → G} {x : E 3}
    (h : f =ᶠ[𝓝 x] g) : D a f =ᶠ[𝓝 x] D a g := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
  unfold D
  rw [hy]

noncomputable def q (c : ℝ) (i j : Fin 3) (y : E 3) : ℝ :=
  if i = j then 1 + c * ‖y‖^2 + (if i = 0 then 4 * (y 0)^2 else 0) else 0
noncomputable def Q (c : ℝ) (i j a : Fin 3) (y : E 3) : ℝ :=
  if i = j then c * (2 * y a) + (if i = 0 then 8 * y 0 * (if a = 0 then 1 else 0) else 0) else 0
noncomputable def d (c : ℝ) (a b i j : Fin 3) : ℝ :=
  if i = j then c * (2 * (if a = b then 1 else 0)) +
    (if i = 0 then 8 * (if b = 0 then 1 else 0) * (if a = 0 then 1 else 0) else 0) else 0

lemma Dq (c : ℝ) (i j a : Fin 3) : D a (q c i j) = Q c i j a := by
  funext y
  unfold D q Q stdBasis
  by_cases h : i = j
  · simp only [h, if_true]
    by_cases h0 : j = 0
    · simp only [h0, if_true]
      have := (((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_mul c).const_add 1).add
        (((hx0 y).pow 2).const_mul 4)
      erw [this.fderiv]
      fin_cases a <;> simp [EuclideanSpace.inner_single_right] <;> ring
    · simp only [h0, if_false, add_zero]
      have := (((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_mul c).const_add 1)
      erw [this.fderiv]
      simp [EuclideanSpace.inner_single_right]
  · simp [h]

lemma DQ (c : ℝ) (i j a b : Fin 3) : D b (Q c i j a) 0 = d c a b i j := by
  unfold D Q d stdBasis
  by_cases h : i = j
  · simp only [h, if_true]
    have ha : HasFDerivAt (fun y : E 3 => y a) (EuclideanSpace.proj (𝕜 := ℝ) a) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) a).hasFDerivAt
    by_cases h0 : j = 0
    · simp only [h0, if_true]
      have := ((ha.const_mul 2).const_mul c).add
        (((hx0 0).const_mul 8).mul_const (if a = 0 then (1:ℝ) else 0))
      erw [this.fderiv]
      fin_cases a <;> fin_cases b <;> simp [Fin.ext_iff] <;> ring
    · simp only [h0, if_false, add_zero]
      have := ((ha.const_mul 2).const_mul c)
      erw [this.fderiv]
      fin_cases a <;> fin_cases b <;> simp [Fin.ext_iff]
  · simp [h]

lemma key (c : ℝ) (hc : 0 < c) (G : E 3 → E 4) (hG : ContDiff ℝ 3 G)
    (hm : ∀ i j : Fin 3, (fun y => inner ℝ (D i G y) (D j G y)) =ᶠ[𝓝 0] q c i j) : False := by
  have G1 : ∀ i, ContDiff ℝ 2 (D i G) := fun i => Dcd i G 2 3 hG (by norm_num)
  have G2 : ∀ i j, ContDiff ℝ 1 (D i (D j G)) := fun i j => Dcd i _ 1 2 (G1 j) (by norm_num)
  have d1 : ∀ i y, DifferentiableAt ℝ (D i G) y := fun i y => (G1 i).differentiable two_ne_zero y
  have d2 : ∀ i j y, DifferentiableAt ℝ (D i (D j G)) y := fun i j y => (G2 i j).differentiable one_ne_zero y
  have sy : ∀ i j, D i (D j G) = D j (D i G) := fun i j =>
    funext fun y => Dsymm i j G (hG.of_le (by norm_num)) y
  have Γ : ∀ i k j : Fin 3, (fun y => inner ℝ (D i (D k G) y) (D j G y)) =ᶠ[𝓝 0]
      fun y => (1/2 : ℝ) * (Q c k j i y + Q c i j k y - Q c i k j y) := by
    intro i k j
    have e1 := Dev i (hm k j)
    have e2 := Dev k (hm i j)
    have e3 := Dev j (hm i k)
    rw [Dq] at e1 e2 e3
    filter_upwards [e1, e2, e3] with y a b cc
    rw [Dinner _ _ _ _ (d1 _ _) (d1 _ _)] at a b cc
    rw [← a, ← b, ← cc, sy k i, sy j i, sy j k]
    rw [real_inner_comm (D i (D j G) y) (D k G y)]
    ring
  have Γ0 : ∀ i k j : Fin 3, inner ℝ (D i (D k G) 0) (D j G 0) = (0:ℝ) := by
    intro i k j
    have := (Γ i k j).eq_of_nhds
    simpa [Q] using this
  have gauss : ∀ i j k l : Fin 3,
      inner ℝ (D i (D k G) 0) (D l (D j G) 0) - inner ℝ (D i (D l G) 0) (D k (D j G) 0)
      = (1/2 : ℝ) * (d c i l k j + d c k l i j - d c j l i k)
        - (1/2 : ℝ) * (d c i k l j + d c l k i j - d c j k i l) := by
    intro i j k l
    have h : ∀ k l : Fin 3, D l (fun y => inner ℝ (D i (D k G) y) (D j G y)) 0
        = (1/2 : ℝ) * (d c i l k j + d c k l i j - d c j l i k) := by
      intro k l
      rw [(Dev l (Γ i k j)).eq_of_nhds]
      have dq : ∀ i j a : Fin 3, DifferentiableAt ℝ (Q c i j a) 0 := by
        intro i j a
        unfold Q
        have p : ∀ a : Fin 3, DifferentiableAt ℝ (fun y : E 3 => y a) 0 := fun a =>
          (EuclideanSpace.proj (𝕜 := ℝ) a).differentiableAt
        split
        · split
          · exact (((p a).const_mul 2).const_mul c).add (((p 0).const_mul 8).mul_const _)
          · exact (((p a).const_mul 2).const_mul c).add (differentiableAt_const _)
        · exact differentiableAt_const _
      have H := ((((dq k j i).hasFDerivAt.add (dq i j k).hasFDerivAt).sub (dq i k j).hasFDerivAt).const_mul (1/2 : ℝ))
      rw [← DQ c k j i l, ← DQ c i j k l, ← DQ c i k j l]
      unfold D
      erw [H.fderiv]
      simp
    have a := h k l
    have b := h l k
    rw [Dinner _ _ _ _ (d2 _ _ _) (d1 _ _)] at a b
    have t : D l (D i (D k G)) 0 = D k (D i (D l G)) 0 := by
      rw [sy i k, sy i l]
      rw [Dsymm l k (D i G) (G1 i)]
    rw [t] at a
    linarith
  have o : Orthonormal ℝ (fun i => D i G 0) := by
    rw [orthonormal_iff_ite]
    intro i j
    have := (hm i j).eq_of_nhds
    rw [this]
    simp [q]
  let W := Submodule.span ℝ (Set.range fun i => D i G 0)
  have fW : Module.finrank ℝ W = 3 := by
    rw [finrank_span_eq_card o.linearIndependent]; simp
  have fO : Module.finrank ℝ Wᗮ = 1 := by
    have := W.finrank_add_finrank_orthogonal
    rw [fW, finrank_euclideanSpace_fin] at this
    omega
  obtain ⟨ν, hν, hs⟩ := finrank_eq_one_iff'.1 fO
  have mem : ∀ a b : Fin 3, ∃ t : ℝ, t • (ν : E 4) = D a (D b G) 0 := by
    intro a b
    have : D a (D b G) 0 ∈ Wᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      induction hu using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨j, rfl⟩ := hx
        rw [real_inner_comm]; exact Γ0 a b j
      | zero => simp
      | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
      | smul r x _ hx => rw [real_inner_smul_left, hx, mul_zero]
    obtain ⟨t, ht⟩ := hs ⟨_, this⟩
    exact ⟨t, by simpa using congrArg Subtype.val ht⟩
  choose A hA using mem
  have As : ∀ a b, A a b = A b a := by
    intro a b
    have : A a b • (ν : E 4) = A b a • (ν : E 4) := by rw [hA, hA, sy]
    exact smul_left_injective ℝ (by simpa using hν) this
  set s : ℝ := inner ℝ (ν : E 4) (ν : E 4) with hsdef
  have s0 : 0 < s := real_inner_self_pos.2 (by simpa using hν)
  have g' : ∀ i j k l : Fin 3, s * (A i k * A l j - A i l * A k j)
      = (1/2 : ℝ) * (d c i l k j + d c k l i j - d c j l i k)
        - (1/2 : ℝ) * (d c i k l j + d c l k i j - d c j k i l) := by
    intro i j k l
    rw [← gauss, ← hA i k, ← hA l j, ← hA i l, ← hA k j]
    simp only [real_inner_smul_left, real_inner_smul_right, ← hsdef]
    ring
  have R : ∀ i j k l : Fin 3, ∀ r : ℝ, (1/2 : ℝ) * (d c i l k j + d c k l i j - d c j l i k)
        - (1/2 : ℝ) * (d c i k l j + d c l k i j - d c j k i l) = r → s * (A i k * A l j - A i l * A k j) = r :=
    fun i j k l r h => (g' i j k l).trans h
  have e1 := R 0 1 0 1 (-2*c) (by simp [d, Fin.ext_iff] <;> ring)
  have e2 := R 0 2 0 2 (-2*c) (by simp [d, Fin.ext_iff] <;> ring)
  have e3 := R 1 2 1 2 (-2*c) (by simp [d, Fin.ext_iff] <;> ring)
  have f1 := R 0 1 0 2 0 (by simp [d, Fin.ext_iff])
  have f2 := R 0 2 1 2 0 (by simp [d, Fin.ext_iff])
  have f3 := R 1 0 1 2 0 (by simp [d, Fin.ext_iff])
  simp only [As 1 0, As 2 0, As 2 1] at e1 e2 e3 f1 f2 f3
  set a := A 0 0
  set b := A 1 1
  set cc := A 2 2
  set x := A 0 1
  set y := A 0 2
  set z := A 1 2
  have C1 : s * (a*b - x^2) = -2*c := by linear_combination e1
  have C2 : s * (a*cc - y^2) = -2*c := by linear_combination e2
  have C3 : s * (b*cc - z^2) = -2*c := by linear_combination e3
  have O1 : s * (a*z - x*y) = 0 := by linear_combination f1
  have O2 : s * (x*cc - y*z) = 0 := by linear_combination f2
  have O3 : s * (b*y - x*z) = 0 := by linear_combination f3
  have z1 := (mul_eq_zero.1 O1).resolve_left s0.ne'
  have z2 := (mul_eq_zero.1 O2).resolve_left s0.ne'
  have z3 := (mul_eq_zero.1 O3).resolve_left s0.ne'
  have det : (b*cc - z^2) * (a*cc - y^2) * (a*b - x^2) = (a*b*cc + 2*x*y*z - a*z^2 - b*y^2 - cc*x^2)^2 := by
    have id : (b*cc - z^2) * ((a*cc - y^2) * (a*b - x^2) - (a*z - x*y)^2)
        - (y*z - x*cc) * ((y*z - x*cc) * (a*b - x^2) - (x*y - a*z) * (x*z - b*y))
        + (x*z - b*y) * ((y*z - x*cc) * (x*y - a*z) - (a*cc - y^2) * (x*z - b*y))
        = (a*b*cc + 2*x*y*z - a*z^2 - b*y^2 - cc*x^2)^2 := by ring
    have w1 : y*z - x*cc = 0 := by linear_combination -z2
    have w2 : x*z - b*y = 0 := by linear_combination -z3
    rw [z1, w1, w2] at id
    linear_combination id
  have : (s*(b*cc - z^2)) * (s*(a*cc - y^2)) * (s*(a*b - x^2))
      = s^3 * (a*b*cc + 2*x*y*z - a*z^2 - b*y^2 - cc*x^2)^2 := by
    rw [← det]; ring
  rw [C1, C2, C3] at this
  have : 0 ≤ s^3 * (a*b*cc + 2*x*y*z - a*z^2 - b*y^2 - cc*x^2)^2 := by positivity
  nlinarith [pow_pos hc 3]

end OMA_H_S

open OMA.S_mo_100804 OMA_H_S in
open scoped ContDiff Topology in
theorem OMA.solution : type_of% @OMA.S_mo_100804.main := by
  refine ⟨3, 4, by norm_num, by norm_num, F, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x _
    exact (L.analyticAt x).add ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).analyticAt x).pow 2).smul analyticAt_const)
  · have cF : Continuous F := continuous_iff_continuousAt.2 fun x => (hF x).continuousAt
    refine Function.LeftInverse.isClosedEmbedding (f := P) (fun x => ?_) P.continuous cF
    simp [F, PL, Pe]
  · intro x u v h
    rw [(hF x).fderiv] at h
    have := congrArg P h
    simpa [PL, Pe] using this
  · intro x
    set S := Submodule.span ℝ (Set.range (fun i : Fin 3 => partialDeriv F i x) ∪
        Set.range (fun p : Fin 3 × Fin 3 => secondPartialDeriv F p.1 p.2 x)) with hS
    have m1 : ∀ i, partialDeriv F i x ∈ S := fun i => Submodule.subset_span (Or.inl ⟨i, rfl⟩)
    have he : e ∈ S := by
      have m2 : secondPartialDeriv F 0 0 x ∈ S := Submodule.subset_span (Or.inr ⟨(0,0), rfl⟩)
      have : secondPartialDeriv F 0 0 x = (2:ℝ) • e := by
        unfold secondPartialDeriv
        have : partialDeriv F (0 : Fin 3) = fun y : E 3 => EuclideanSpace.single (0 : Fin 4) (1:ℝ) + (2 * y 0) • e := by
          funext y; rw [pd]; simp
        rw [this]
        have h := (((hx0 x).const_mul 2).smul_const e).const_add (EuclideanSpace.single (0 : Fin 4) (1:ℝ))
        rw [h.fderiv]
        simp [stdBasis]
      rw [this] at m2
      have := S.smul_mem (1/2 : ℝ) m2
      simpa [smul_smul] using this
    have hb : ∀ j : Fin 4, EuclideanSpace.single j (1:ℝ) ∈ S := by
      intro j
      induction j using Fin.lastCases with
      | last => exact he
      | cast i =>
        have := S.sub_mem (m1 i) (S.smul_mem (if i = 0 then 2 * x 0 else 0) he)
        rwa [pd, add_sub_cancel_right] at this
    rw [eq_top_iff]
    intro v _
    have := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.sum_repr v
    rw [← this]
    refine Submodule.sum_mem _ fun j _ => S.smul_mem _ ?_
    simpa using hb j
  · intro k hk ε hε
    let φ : ContDiffBump (0 : E 3) := ⟨1, 2, one_pos, one_lt_two⟩
    let H : E 3 → (Fin 3 → Fin 3 → ℝ) := fun x i j => if i = j then φ x * ‖x‖^2 else 0
    have Hc : ContDiff ℝ ∞ H := by
      refine contDiff_pi.2 fun i => contDiff_pi.2 fun j => ?_
      by_cases h : i = j
      · simp only [H, h, if_true]
        exact φ.contDiff.mul (contDiff_norm_sq ℝ)
      · simp only [H, h, if_false]
        exact contDiff_const
    have Hs : HasCompactSupport H := by
      refine HasCompactSupport.intro φ.hasCompactSupport fun x hx => ?_
      funext i j
      simp [H, image_eq_zero_of_notMem_tsupport hx]
    have bd : ∀ m : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ m H x‖ ≤ C := fun m =>
      (Hs.iteratedFDeriv m).exists_bound_of_continuous (Hc.continuous_iteratedFDeriv (by exact_mod_cast le_top))
    choose C hC using bd
    let M := ∑ m ∈ Finset.range (k+1), |C m|
    have M0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
    let c := ε / (M + 1)
    have c0 : 0 < c := div_pos hε (by linarith)
    refine ⟨c • H, Hc.const_smul c, Hs.smul_left (f := fun _ => c), ?_, ?_, ?_, ?_⟩
    · intro x i j
      simp only [H, Pi.smul_apply]
      by_cases h : i = j
      · subst h; rfl
      · simp [h, Ne.symm h]
    · intro x
      refine ⟨fun i j => ?_, fun v hv => ?_⟩
      · have h1 : inducedMetric F x i j = inducedMetric F x j i := real_inner_comm _ _
        have h2 : (c • H) x i j = (c • H) x j i := by
          simp only [H, Pi.smul_apply]
          by_cases h : i = j
          · subst h; rfl
          · simp [h, Ne.symm h]
        show _ + _ = _ + _
        rw [h1, h2]
      · have eq : (∑ i : Fin 3, ∑ j : Fin 3, v i * (inducedMetric F x i j + (c • H) x i j) * v j)
            = (v 0^2 + v 1^2 + v 2^2) * (1 + c * (φ x * ‖x‖^2)) + (2 * x 0 * v 0)^2 := by
          simp only [Fin.sum_univ_three, metric, Pi.smul_apply, smul_eq_mul, H]
          simp only [Fin.reduceEq, if_true, if_false, reduceIte]
          ring
        rw [eq]
        have p : 0 < v 0^2 + v 1^2 + v 2^2 := by
          obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
          have : 0 < v i ^ 2 := by
            have : v i ≠ 0 := hi
            positivity
          fin_cases i <;> simp at this <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
        have : 0 ≤ c * (φ x * ‖x‖^2) := mul_nonneg c0.le (mul_nonneg φ.nonneg (sq_nonneg _))
        have := mul_pos p (show 0 < 1 + c * (φ x * ‖x‖^2) by linarith)
        positivity
    · intro m hm x
      rw [iteratedFDeriv_const_smul_apply (Hc.of_le (by exact_mod_cast le_top)).contDiffAt, norm_smul,
        Real.norm_of_nonneg c0.le]
      have : ‖iteratedFDeriv ℝ m H x‖ ≤ M := (hC m x).trans ((le_abs_self _).trans
        (Finset.single_le_sum (f := fun m => |C m|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega))))
      calc c * ‖iteratedFDeriv ℝ m H x‖ ≤ c * (M+1) := mul_le_mul_of_nonneg_left (by linarith) c0.le
        _ = ε := div_mul_cancel₀ _ (by positivity)
    · rintro ⟨V, hV, hm⟩
      have cF : ContDiff ℝ 3 F := by
        have p : ContDiff ℝ 3 (fun y : E 3 => y 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
        exact L.contDiff.add ((p.pow 2).smul contDiff_const)
      refine key c c0 (fun y => F y + V y) (cF.add (hV.of_le (by exact_mod_cast hk))) fun i j => ?_
      filter_upwards [Metric.ball_mem_nhds (0 : E 3) one_pos] with y hy
      have φ1 : φ y = 1 := φ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
      change inducedMetric (fun y => F y + V y) y i j = _
      rw [hm, metric]
      simp only [q, Pi.smul_apply, H, φ1, one_mul, smul_eq_mul]
      by_cases h : i = j
      · subst h
        simp only [if_true]
        split <;> ring
      · have : ¬ (i = 0 ∧ j = 0) := fun ⟨a, b⟩ => h (a.trans b.symm)
        by_cases a : i = 0
        · have b : j ≠ 0 := fun b => this ⟨a, b⟩
          simp [h, b]
        · simp [h, a]
