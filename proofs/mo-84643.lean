import OMAStatements.S_mo_84643
import Mathlib

/-!
Parts 1, 2 and 4 are direct computations with the inner product: the Killing expression equals
`-Im(⟪A u, v⟫ - ⟪u, A v⟫)`, and replacing `v` by `I • v` gives the real part. For a symmetric
operator `⟪A x, x⟫` is real, which gives the Pythagorean identities; for a self-adjoint operator a
vector orthogonal to `(A + c) D(A)` with `Im c ≠ 0` lies in the domain and is an eigenvector with
eigenvalue `-c`, so it vanishes.

Part 3 uses the unilateral shift `S` on `ℓ²` and its Cayley transform: `D(A) = ran(I - S)`,
`A((I - S) u) = I (I + S) u`. `S` is an isometry, so `A` is symmetric; `I - S` is injective and has
dense range; `A + I` is onto and `ran(A - I) ⊆ e₀ᗮ`. Ontoness of `A + I` gives maximality, and a
self-adjoint `T` with `T x = A x + c_x x` has a constant real `c`, so `T - c` extends `A`, hence
has the same domain, and then `e₀` would be orthogonal to `ran(T - c - I)`.
-/

open OMA.S_mo_84643 in
theorem OMA.solution : type_of% @OMA.S_mo_84643.main := by
  have keyK : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (A : DenselyDefinedOp H) (u v : A.dom),
      (inner ℂ ((-Complex.I) • A.apply u) (v : H) + inner ℂ (u : H) ((-Complex.I) • A.apply v)).re =
        -(inner ℂ (A.apply u) (v : H) - inner ℂ (u : H) (A.apply v)).im := by
    intro H _ _ A u v
    rw [inner_smul_left, inner_smul_right, map_neg, Complex.conj_I, neg_neg, ← Complex.I_mul_re]
    congr 1
    ring
  have P1sym : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (A : DenselyDefinedOp H), IsFSKillingGenerator A ↔ IsSymmetricOp A := by
    intro H _ _ A
    constructor
    · intro hK u v
      have h1 := hK u v
      have h2 := hK u (Complex.I • v)
      rw [keyK H A] at h1 h2
      rw [Submodule.coe_smul, map_smul, inner_smul_right, inner_smul_right, ← mul_sub,
        Complex.I_mul_im] at h2
      have hw : inner ℂ (A.apply u) (v : H) - inner ℂ (u : H) (A.apply v) = 0 :=
        Complex.ext (by rw [Complex.zero_re]; linarith) (by rw [Complex.zero_im]; linarith)
      exact sub_eq_zero.mp hw
    · intro hS u v
      rw [keyK H A, hS u v, sub_self, Complex.zero_im, neg_zero]
  have P1var : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (A : DenselyDefinedOp H), IsSymmetricOp A → ∀ ψ u v : A.dom,
        fsMetricVariation A ψ u v = 0 := by
    intro H _ _ A hS ψ u v
    simp only [fsMetricVariation, inner_smul_left, inner_smul_right, map_neg, Complex.conj_I,
      neg_neg]
    rw [hS u v, hS u ψ, hS ψ v, ← Complex.zero_re]
    congr 1
    ring
  have him_gen : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (A : DenselyDefinedOp H), IsSymmetricOp A → ∀ x : A.dom,
        (inner ℂ (A.apply x) (x : H)).im = 0 := by
    intro H _ _ A hS x
    have h1 := hS x x
    rw [← inner_conj_symm (x : H) (A.apply x)] at h1
    have h2 := congrArg Complex.im h1
    rw [Complex.conj_im] at h2
    linarith
  have hPy : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (A : DenselyDefinedOp H), IsSymmetricOp A → ∀ x : A.dom,
        ‖A.apply x + Complex.I • (x : H)‖ ^ 2 = ‖A.apply x‖ ^ 2 + ‖(x : H)‖ ^ 2 ∧
        ‖A.apply x - Complex.I • (x : H)‖ ^ 2 = ‖A.apply x‖ ^ 2 + ‖(x : H)‖ ^ 2 := by
    intro H _ _ A hS x
    have h0 := him_gen H A hS x
    constructor
    · rw [norm_add_sq (𝕜 := ℂ), RCLike.re_to_complex, inner_smul_right, Complex.I_mul_re, h0,
        norm_smul, Complex.norm_I, one_mul]
      ring
    · rw [norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex, inner_smul_right, Complex.I_mul_re, h0,
        norm_smul, Complex.norm_I, one_mul]
      ring
  have hdefGen : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (A : DenselyDefinedOp H), IsSelfAdjointOp A → ∀ c : ℂ, c.im ≠ 0 → ∀ y : H,
        (∀ x : A.dom, inner ℂ (A.apply x + c • (x : H)) y = 0) → y = 0 := by
    intro H _ _ A hSA c hc y hy
    have hpair : IsAdjointPair A y ((-(starRingEnd ℂ) c) • y) := by
      intro x
      have h := hy x
      rw [inner_add_left, inner_smul_left] at h
      rw [inner_smul_right]
      linear_combination h
    obtain ⟨hyd, hAy⟩ := hSA.2 y _ hpair
    have h1 : (inner ℂ (A.apply ⟨y, hyd⟩) y).im = 0 := him_gen H A hSA.1 ⟨y, hyd⟩
    have hwim : (inner ℂ y y).im = 0 := inner_self_im (𝕜 := ℂ) y
    have hwre : (inner ℂ y y).re = ‖y‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) y
    rw [hAy, inner_smul_left, map_neg, Complex.conj_conj, Complex.mul_im, hwim, hwre, mul_zero,
      zero_add, Complex.neg_im] at h1
    have h2 : ‖y‖ ^ 2 = 0 := by
      rcases mul_eq_zero.mp h1 with h | h
      · exact absurd (neg_eq_zero.mp h) hc
      · exact h
    exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro H _ _ A
    exact ⟨P1sym H A, P1var H A⟩
  · intro H _ _ A hSA
    refine ⟨(P1sym H A).mpr hSA.1, fun x => hPy H A hSA.1 x, fun y hy => ?_, fun y hy => ?_⟩
    · refine hdefGen H A hSA (-Complex.I) (by simp) y (fun x => ?_)
      rw [neg_smul, ← sub_eq_add_neg]
      exact hy x
    · exact hdefGen H A hSA Complex.I (by simp) y hy
  · have hp2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    have hmem : ∀ f : Ell2, Memℓp (fun n : ℕ => if n = 0 then (0 : ℂ) else f (n - 1)) 2 := by
      intro f
      have hf := (memℓp_gen_iff hp2).mp (lp.memℓp f)
      rw [memℓp_gen_iff hp2, ← summable_nat_add_iff 1]
      simpa using hf
    obtain ⟨S, hSapp⟩ : ∃ S : Ell2 →ₗ[ℂ] Ell2,
        ∀ (u : Ell2) (n : ℕ), S u n = if n = 0 then 0 else u (n - 1) :=
      ⟨{ toFun := fun u => ⟨fun n => if n = 0 then 0 else u (n - 1), hmem u⟩
         map_add' := fun u w => lp.ext (funext fun n => by
           show (if n = 0 then (0 : ℂ) else (u + w) (n - 1)) =
             (if n = 0 then 0 else u (n - 1)) + (if n = 0 then 0 else w (n - 1))
           by_cases hn : n = 0
           · rw [if_pos hn, if_pos hn, if_pos hn, add_zero]
           · rw [if_neg hn, if_neg hn, if_neg hn, lp.coeFn_add, Pi.add_apply])
         map_smul' := fun a u => lp.ext (funext fun n => by
           show (if n = 0 then (0 : ℂ) else (a • u) (n - 1)) =
             a • (if n = 0 then 0 else u (n - 1))
           by_cases hn : n = 0
           · rw [if_pos hn, if_pos hn, smul_zero]
           · rw [if_neg hn, if_neg hn, lp.coeFn_smul, Pi.smul_apply]) }, fun _ _ => rfl⟩
    have hS0 : ∀ u : Ell2, S u 0 = 0 := fun u => by
      rw [hSapp, if_pos rfl]
    have hSsucc : ∀ (u : Ell2) (n : ℕ), S u (n + 1) = u n := fun u n => by
      rw [hSapp, if_neg (Nat.add_one_ne_zero n), Nat.add_sub_cancel]
    have hSsingle : ∀ (n : ℕ) (a : ℂ),
        S (lp.single 2 n a : Ell2) = (lp.single 2 (n + 1) a : Ell2) := by
      intro n a
      apply lp.ext
      funext k
      rw [hSapp]
      show (if k = 0 then (0 : ℂ) else Pi.single (M := fun _ : ℕ => ℂ) n a (k - 1)) =
        Pi.single (M := fun _ : ℕ => ℂ) (n + 1) a k
      rcases k with _ | k
      · rw [if_pos rfl, Pi.single_eq_of_ne (Nat.add_one_ne_zero n).symm]
      · rw [if_neg (Nat.add_one_ne_zero k), Nat.add_sub_cancel]
        by_cases hk : k = n
        · rw [hk, Pi.single_eq_same, Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne hk, Pi.single_eq_of_ne (fun h => hk (Nat.add_right_cancel h))]
    have hiso : ∀ u w : Ell2, inner ℂ (S u) (S w) = inner ℂ u w := by
      intro u w
      have h2 : HasSum (fun n : ℕ => inner ℂ (u n) (w n)) (inner ℂ (S u) (S w)) := by
        have h0 := lp.hasSum_inner (𝕜 := ℂ) (S u) (S w)
        have h1 := (hasSum_nat_add_iff' (G := ℂ) 1).mpr h0
        rw [Finset.sum_range_one, hS0, inner_zero_left, sub_zero] at h1
        simpa only [hSsucc] using h1
      exact h2.unique (lp.hasSum_inner (𝕜 := ℂ) u w)
    have hinj : Function.Injective (1 - S : Ell2 →ₗ[ℂ] Ell2) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro u hu
      have hu1 : u - S u = 0 := hu
      have hu2 : u = S u := sub_eq_zero.mp hu1
      have hall : ∀ n, u n = 0 := by
        intro n
        induction n with
        | zero => rw [hu2, hS0]
        | succ n ih => rw [hu2, hSsucc, ih]
      exact lp.ext (funext hall)
    have hdense : Dense ((LinearMap.range (1 - S : Ell2 →ₗ[ℂ] Ell2) : Submodule ℂ Ell2) :
        Set Ell2) := by
      rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
        Submodule.eq_bot_iff]
      intro y hy
      rw [Submodule.mem_orthogonal] at hy
      have hstep : ∀ n, y (n + 1) = y n := by
        intro n
        have h := hy _ (LinearMap.mem_range_self (1 - S) (lp.single 2 n (1 : ℂ) : Ell2))
        rw [LinearMap.sub_apply, Module.End.one_apply, hSsingle, inner_sub_left,
          lp.inner_single_left, lp.inner_single_left, RCLike.inner_apply, RCLike.inner_apply,
          map_one, mul_one, mul_one] at h
        exact (sub_eq_zero.mp h).symm
      have hconst : ∀ n, y n = y 0 := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih => rw [hstep, ih]
      have hsum := (memℓp_gen_iff hp2).mp (lp.memℓp y)
      have h1 : Summable (fun _ : ℕ => ‖y 0‖ ^ (2 : ENNReal).toReal) :=
        hsum.congr (fun n => by rw [hconst n])
      rw [summable_const_iff, Real.rpow_eq_zero (norm_nonneg _) (by norm_num)] at h1
      have hy0 : y 0 = 0 := norm_eq_zero.mp h1
      exact lp.ext (funext fun n => (hconst n).trans hy0)
    obtain ⟨A, hP1, hP2⟩ : ∃ A : DenselyDefinedOp Ell2,
        (∀ x : A.dom, ∃ u : Ell2, (x : Ell2) = u - S u ∧ A.apply x = Complex.I • (u + S u)) ∧
        (∀ u : Ell2, ∃ x : A.dom, (x : Ell2) = u - S u ∧ A.apply x = Complex.I • (u + S u)) := by
      let E := LinearEquiv.ofInjective (1 - S : Ell2 →ₗ[ℂ] Ell2) hinj
      refine ⟨⟨LinearMap.range (1 - S : Ell2 →ₗ[ℂ] Ell2), hdense,
        (Complex.I • (1 + S)) ∘ₗ E.symm.toLinearMap⟩,
        fun x => ⟨E.symm x, ?_, ?_⟩, fun u => ⟨E u, ?_, ?_⟩⟩
      · exact (congrArg Subtype.val (E.apply_symm_apply x)).symm
      · rfl
      · rfl
      · show Complex.I • (1 + S) (E.symm (E u)) = _
        rw [E.symm_apply_apply, LinearMap.add_apply, Module.End.one_apply]
    have he0ne : (lp.single 2 0 (1 : ℂ) : Ell2) ≠ 0 := by
      intro h
      have h1 : (lp.single 2 0 (1 : ℂ) : Ell2) 0 = (0 : Ell2) 0 := by rw [h]
      rw [lp.single_apply_self] at h1
      exact one_ne_zero h1
    have hSe0 : ∀ v : Ell2, inner ℂ (S v) (lp.single 2 0 (1 : ℂ) : Ell2) = 0 := fun v => by
      rw [lp.inner_single_right, hS0, inner_zero_left]
    have he0 : ∀ x : A.dom,
        inner ℂ (A.apply x - Complex.I • (x : Ell2)) (lp.single 2 0 (1 : ℂ) : Ell2) = 0 := by
      intro x
      obtain ⟨u, hx, hAx⟩ := hP1 x
      rw [hAx, hx]
      simp only [inner_sub_left, inner_add_left, inner_smul_left, hSe0]
      ring
    have hAsym : IsSymmetricOp A := by
      intro x y
      obtain ⟨u, hx, hAx⟩ := hP1 x
      obtain ⟨w, hy, hAy⟩ := hP1 y
      rw [hAx, hAy, hx, hy]
      simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
        inner_sub_left, inner_sub_right, Complex.conj_I, hiso]
      ring
    have hsurj : ∀ w : Ell2, ∃ x : A.dom, A.apply x + Complex.I • (x : Ell2) = w := by
      intro w
      obtain ⟨x, hx, hAx⟩ := hP2 ((2 * Complex.I)⁻¹ • w)
      refine ⟨x, ?_⟩
      rw [hAx, hx]
      have e : ∀ v : Ell2,
          Complex.I • (v + S v) + Complex.I • (v - S v) = (2 * Complex.I) • v :=
        fun v => by module
      rw [e, smul_smul, mul_inv_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero), one_smul]
    have hmax : ∀ T : DenselyDefinedOp Ell2, IsSymmetricOp T → Extends T A → T.dom = A.dom := by
      intro T hT hE
      obtain ⟨hle, hext⟩ := hE
      refine le_antisymm ?_ hle
      intro t ht
      obtain ⟨x, hx⟩ := hsurj (T.apply ⟨t, ht⟩ + Complex.I • t)
      have hz : T.apply (⟨t, ht⟩ - ⟨x.1, hle x.2⟩) +
          Complex.I • ((⟨t, ht⟩ - ⟨x.1, hle x.2⟩ : T.dom) : Ell2) = 0 := by
        rw [map_sub, hext x, Submodule.coe_sub]
        show T.apply ⟨t, ht⟩ - A.apply x + Complex.I • (t - (x : Ell2)) = 0
        rw [smul_sub]
        rw [← sub_eq_zero] at hx
        rw [← neg_eq_zero, ← hx]
        abel
      have key := (hPy Ell2 T hT (⟨t, ht⟩ - ⟨x.1, hle x.2⟩)).1
      rw [hz, norm_zero] at key
      have h2 : ‖((⟨t, ht⟩ - ⟨x.1, hle x.2⟩ : T.dom) : Ell2)‖ ^ 2 = 0 := by
        nlinarith [sq_nonneg ‖T.apply (⟨t, ht⟩ - ⟨x.1, hle x.2⟩)‖,
          sq_nonneg ‖((⟨t, ht⟩ - ⟨x.1, hle x.2⟩ : T.dom) : Ell2)‖]
      have h3 := norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h2)
      rw [Submodule.coe_sub, sub_eq_zero] at h3
      have h4 : t = (x : Ell2) := h3
      rw [h4]
      exact x.2
    have h7 : ∀ T : DenselyDefinedOp Ell2, IsSelfAdjointOp T →
        ¬ ∃ h : A.dom ≤ T.dom, ∀ x : A.dom, ∃ c : ℂ,
          T.apply ⟨x.1, h x.2⟩ = A.apply x + c • (x : Ell2) := by
      rintro T hTsa ⟨h, hc⟩
      choose c hc using hc
      obtain ⟨u0, hu0⟩ : ∃ u0 : A.dom, (u0 : Ell2) ≠ 0 := by
        obtain ⟨x, hx, -⟩ := hP2 (lp.single 2 0 (1 : ℂ) : Ell2)
        refine ⟨x, fun h0 => ?_⟩
        have h1 : (x : Ell2) 0 = 1 := by
          rw [hx, lp.coeFn_sub, Pi.sub_apply, lp.single_apply_self, hS0, sub_zero]
        rw [h0] at h1
        exact one_ne_zero h1.symm
      have hlin : ∀ x y : A.dom, T.apply ⟨(x + y : A.dom).1, h (x + y).2⟩ =
          T.apply ⟨x.1, h x.2⟩ + T.apply ⟨y.1, h y.2⟩ := fun x y => by
        have e : (⟨(x + y : A.dom).1, h (x + y).2⟩ : T.dom) = ⟨x.1, h x.2⟩ + ⟨y.1, h y.2⟩ := rfl
        rw [e, map_add]
      have hconst : ∀ x : A.dom, T.apply ⟨x.1, h x.2⟩ = A.apply x + c u0 • (x : Ell2) := by
        intro x
        have hs := hc (x + u0)
        rw [hlin, hc x, hc u0, map_add, Submodule.coe_add] at hs
        have key : (c (x + u0) - c x) • (x : Ell2) = (c u0 - c (x + u0)) • (u0 : Ell2) := by
          have e : (c (x + u0) - c x) • (x : Ell2) - (c u0 - c (x + u0)) • (u0 : Ell2) =
              (A.apply x + A.apply u0 + c (x + u0) • ((x : Ell2) + u0)) -
              (A.apply x + c x • (x : Ell2) + (A.apply u0 + c u0 • (u0 : Ell2))) := by module
          rw [← hs, sub_self] at e
          exact sub_eq_zero.mp e
        by_cases hcs : c (x + u0) = c x
        · rw [hcs, sub_self, zero_smul] at key
          have h1 := (smul_eq_zero.mp key.symm).resolve_right hu0
          rw [hc x, sub_eq_zero.mp h1]
        · obtain ⟨μ, hμ⟩ : ∃ μ : ℂ, (x : Ell2) = μ • (u0 : Ell2) :=
            ⟨(c (x + u0) - c x)⁻¹ * (c u0 - c (x + u0)), by
              rw [mul_smul, ← key, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hcs), one_smul]⟩
          have hxe : x = μ • u0 := Subtype.ext hμ
          subst hxe
          have e1 : T.apply ⟨((μ • u0 : A.dom) : Ell2), h (μ • u0).2⟩ =
              μ • T.apply ⟨u0.1, h u0.2⟩ := by
            have e : (⟨((μ • u0 : A.dom) : Ell2), h (μ • u0).2⟩ : T.dom) =
                μ • ⟨u0.1, h u0.2⟩ := rfl
            rw [e, map_smul]
          rw [e1, hc u0, map_smul, Submodule.coe_smul, smul_add, smul_comm μ (c u0)]
      have hreal : (starRingEnd ℂ) (c u0) = c u0 := by
        have hTsym : inner ℂ (T.apply ⟨u0.1, h u0.2⟩) (u0 : Ell2) =
            inner ℂ (u0 : Ell2) (T.apply ⟨u0.1, h u0.2⟩) := hTsa.1 ⟨u0.1, h u0.2⟩ ⟨u0.1, h u0.2⟩
        rw [hconst u0, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          hAsym u0 u0] at hTsym
        have hne : inner ℂ (u0 : Ell2) (u0 : Ell2) ≠ 0 := inner_self_ne_zero.mpr hu0
        exact mul_right_cancel₀ hne (add_left_cancel hTsym)
      let T' : DenselyDefinedOp Ell2 := ⟨T.dom, T.dense, T.apply - c u0 • T.dom.subtype⟩
      have hT'app : ∀ t : T.dom, T'.apply t = T.apply t - c u0 • (t : Ell2) := fun _ => rfl
      have hT'sym : IsSymmetricOp T' := by
        intro x y
        rw [hT'app, hT'app, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
          hreal, hTsa.1 x y]
      have hT'ext : Extends T' A := ⟨h, fun x => by
        rw [hT'app, hconst x]
        exact add_sub_cancel_right _ _⟩
      have hdomeq := hmax T' hT'sym hT'ext
      have him0 : (-(c u0) - Complex.I).im ≠ 0 := by
        have : (c u0).im = 0 := Complex.conj_eq_iff_im.mp hreal
        simp [this]
      apply he0ne
      refine hdefGen Ell2 T hTsa _ him0 _ (fun t => ?_)
      have htA : (t : Ell2) ∈ A.dom := by
        rw [← hdomeq]
        exact t.2
      have e2 : T.apply t = A.apply ⟨t, htA⟩ + c u0 • (t : Ell2) := hconst ⟨t, htA⟩
      rw [e2, show A.apply ⟨t, htA⟩ + c u0 • (t : Ell2) + (-(c u0) - Complex.I) • (t : Ell2) =
        A.apply ⟨t, htA⟩ - Complex.I • (t : Ell2) by module]
      exact he0 ⟨t, htA⟩
    refine ⟨A, (P1sym Ell2 A).mpr hAsym, P1var Ell2 A hAsym, fun hSA => ?_,
      ⟨_, he0ne, he0⟩, hsurj, hmax, h7, fun T hT hE => ?_⟩
    · apply he0ne
      refine hdefGen Ell2 A hSA (-Complex.I) (by simp) _ (fun x => ?_)
      rw [neg_smul, ← sub_eq_add_neg]
      exact he0 x
    · obtain ⟨hh, hext⟩ := hE
      exact h7 T hT ⟨hh, fun x => ⟨0, by rw [hext x, zero_smul, add_zero]⟩⟩
  · intro H _ _ A hdom hK
    have hS := (P1sym H A).mp hK
    refine ⟨hS, fun y z hyz => ?_⟩
    have hall : ∀ v : H, v ∈ A.dom := Submodule.eq_top_iff'.mp hdom
    have hy : y ∈ A.dom := hall y
    refine ⟨hy, ?_⟩
    have hw : A.apply ⟨y, hy⟩ - z ∈ A.dom := hall _
    have h3 : inner ℂ (A.apply ⟨y, hy⟩ - z) z =
        inner ℂ (A.apply ⟨y, hy⟩ - z) (A.apply ⟨y, hy⟩) :=
      (hyz ⟨_, hw⟩).symm.trans (hS ⟨_, hw⟩ ⟨y, hy⟩)
    have h4 : inner ℂ (A.apply ⟨y, hy⟩ - z) (A.apply ⟨y, hy⟩ - z) = 0 := by
      rw [inner_sub_right, h3, sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h4)
