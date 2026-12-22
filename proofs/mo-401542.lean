import OMAStatements.S_mo_401542
import Mathlib

/-!
Part 1: every identity of R, C, H, O is a polynomial identity in coordinates (ring); division
follows from the multiplicative sum-of-squares norm; explicit elements show that H is not
commutative, O is not associative, and the sedenions have zero divisors.
Parts 2 and 5: centering x * x = t x + n e gives an element w with w * w a real multiple of e;
division forces the multiple to be negative, which yields i with i * i = -e; in the associative
case the decomposition y = (y - i y i) / 2 + (y + i y i) / 2 into the parts commuting and
anticommuting with i gives j and the spanning set e, i, j, i j (Frobenius).
Parts 3 and 4: direct computations; a unit or alternativity is transported by an isomorphism,
and (u v) ^ 2 = -lam ^ 2 for orthonormal imaginary u, v is an invariant of H_lam.
-/

set_option maxHeartbeats 8000000 in
open OMA.S_mo_401542 in
theorem OMA.solution : type_of% @OMA.S_mo_401542.main := by
  -- generic tools
  have hCD : ∀ {A : Type} [AddCommGroup A] (N : A → ℝ),
      ((∀ x, 0 ≤ N x) ∧ (∀ x, N x = 0 → x = 0) ∧ N 0 = 0) →
      ((∀ p : A × A, 0 ≤ cdNormSq N p) ∧ (∀ p : A × A, cdNormSq N p = 0 → p = 0) ∧
        cdNormSq N 0 = 0) := by
    rintro A _ N ⟨h1, h2, h3⟩
    refine ⟨fun p => add_nonneg (h1 p.1) (h1 p.2), fun p hp => ?_, ?_⟩
    · have hp' : N p.1 + N p.2 = 0 := hp
      exact Prod.ext (h2 _ (by linarith [h1 p.1, h1 p.2])) (h2 _ (by linarith [h1 p.1, h1 p.2]))
    · show N 0 + N 0 = 0
      rw [h3, add_zero]
  have divN : ∀ {A : Type} [AddCommGroup A] [Module ℝ A] (𝒜 : RealAlg A) (N : A → ℝ),
      ((∀ x, 0 ≤ N x) ∧ (∀ x, N x = 0 → x = 0) ∧ N 0 = 0) →
      (∀ x y, N (𝒜.mul x y) = N x * N y) → IsDivision 𝒜 := by
    rintro A _ _ 𝒜 N ⟨-, h2, h3⟩ hm x y h
    have h4 := hm x y
    rw [h, h3] at h4
    rcases mul_eq_zero.mp h4.symm with h' | h'
    · exact Or.inl (h2 x h')
    · exact Or.inr (h2 y h')
  have isoOf : ∀ {A B : Type} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
      (𝒜 : RealAlg A) (ℬ : RealAlg B) (g : B →ₗ[ℝ] A), Function.Injective g →
      Function.Surjective g → (∀ p q, g (ℬ.mul p q) = 𝒜.mul (g p) (g q)) →
      RealAlgIso 𝒜 ℬ := by
    intro A B _ _ _ _ 𝒜 ℬ g hi hs hm
    refine ⟨(LinearEquiv.ofBijective g ⟨hi, hs⟩).symm, fun x y => ?_⟩
    obtain ⟨p, rfl⟩ := hs x
    obtain ⟨q, rfl⟩ := hs y
    rw [← hm]
    have hE : ∀ r, g r = LinearEquiv.ofBijective g ⟨hi, hs⟩ r := fun r => rfl
    simp only [hE, LinearEquiv.symm_apply_apply]
  have altT : ∀ {A B : Type} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
      (𝒜 : RealAlg A) (ℬ : RealAlg B), RealAlgIso 𝒜 ℬ → IsAlternative ℬ →
      IsAlternative 𝒜 := by
    rintro A B _ _ _ _ 𝒜 ℬ ⟨f, hf⟩ ⟨h1, h2⟩
    exact ⟨fun x y => f.injective (by simp only [hf]; exact h1 _ _),
      fun x y => f.injective (by simp only [hf]; exact h2 _ _)⟩
  have L0g : ∀ {A : Type} [AddCommGroup A] [Module ℝ A] (𝒜 : RealAlg A) (e : A),
      (∀ x, 𝒜.mul e x = x) → (∀ x, 𝒜.mul x e = x) → IsDivision 𝒜 →
      ∀ (w : A) (c : ℝ), 𝒜.mul w w = c • e → 0 ≤ c → ∃ t : ℝ, w = t • e := by
    intro A _ _ 𝒜 e hl hr hD w c hw hc
    have hs : c = Real.sqrt c * Real.sqrt c := (Real.mul_self_sqrt hc).symm
    have hP : 𝒜.mul (w - Real.sqrt c • e) (w + Real.sqrt c • e) = 0 := by
      simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hl, hr,
        hw]
      linear_combination (norm := module) hs • e
    rcases hD _ _ hP with h | h
    · exact ⟨Real.sqrt c, sub_eq_zero.mp h⟩
    · exact ⟨-Real.sqrt c, by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h⟩
  have L1g : ∀ {A : Type} [AddCommGroup A] [Module ℝ A] (𝒜 : RealAlg A) (e w : A) (c : ℝ),
      𝒜.mul w w = c • e → c < 0 → ∃ (i : A) (r : ℝ), r ≠ 0 ∧ 𝒜.mul i i = -e ∧ w = r • i := by
    intro A _ _ 𝒜 e w c hw hc
    have hr0 : Real.sqrt (-c) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    have hrr : Real.sqrt (-c) * Real.sqrt (-c) = -c := Real.mul_self_sqrt (by linarith)
    have hinv : (Real.sqrt (-c))⁻¹ * Real.sqrt (-c) = 1 := inv_mul_cancel₀ hr0
    refine ⟨(Real.sqrt (-c))⁻¹ • w, Real.sqrt (-c), hr0, ?_, ?_⟩
    · have hsc : (Real.sqrt (-c))⁻¹ * ((Real.sqrt (-c))⁻¹ * c) = -1 := by
        linear_combination ((Real.sqrt (-c))⁻¹ * (Real.sqrt (-c))⁻¹) * hrr -
          ((Real.sqrt (-c))⁻¹ * Real.sqrt (-c) + 1) * hinv
      simp only [map_smul, LinearMap.smul_apply, hw, smul_smul]
      linear_combination (norm := module) hsc • e
    · rw [smul_smul, mul_inv_cancel₀ hr0, one_smul]
  have L2g : ∀ {A : Type} [AddCommGroup A] [Module ℝ A] (𝒜 : RealAlg A) (e : A),
      (∀ x, 𝒜.mul e x = x) → (∀ x, 𝒜.mul x e = x) → ∀ (x : A) (t n : ℝ),
      𝒜.mul x x = t • x + n • e → ∃ (τ c : ℝ) (w : A), w = x - τ • e ∧ 𝒜.mul w w = c • e := by
    intro A _ _ 𝒜 e hl hr x t n hx
    refine ⟨t / 2, n + t ^ 2 / 4, x - (t / 2) • e, rfl, ?_⟩
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hl, hr, hx]
    linear_combination (norm := module)
  have L3g : ∀ {A : Type} [AddCommGroup A] [Module ℝ A] (𝒜 : RealAlg A) (e : A),
      (∀ x, 𝒜.mul e x = x) → (∀ x, 𝒜.mul x e = x) → IsDivision 𝒜 → ∀ (x : A) (t n : ℝ),
      𝒜.mul x x = t • x + n • e → (∀ s : ℝ, x ≠ s • e) →
      ∃ (i : A) (r τ : ℝ), r ≠ 0 ∧ 𝒜.mul i i = -e ∧ x = τ • e + r • i := by
    intro A _ _ 𝒜 e hl hr hD x t n hx hne
    obtain ⟨τ, c, w, hwd, hw⟩ := L2g 𝒜 e hl hr x t n hx
    rcases le_or_gt 0 c with hc | hc
    · obtain ⟨s, hs⟩ := L0g 𝒜 e hl hr hD w c hw hc
      exact (hne (τ + s) (by linear_combination (norm := module) hs - hwd)).elim
    · obtain ⟨i, r, hr0, hii, hwi⟩ := L1g 𝒜 e w c hw hc
      exact ⟨i, r, τ, hr0, hii, by linear_combination (norm := module) hwi - hwd⟩
  have GC : ∀ {A : Type} [AddCommGroup A] [Module ℝ A] (𝒜 : RealAlg A) (e i : A), e ≠ 0 →
      (∀ x, 𝒜.mul e x = x) → (∀ x, 𝒜.mul x e = x) → 𝒜.mul i i = -e →
      (∀ x, ∃ a b : ℝ, x = a • e + b • i) → RealAlgIso 𝒜 algC := by
    intro A _ _ 𝒜 e i he hl hr hii hsp
    obtain ⟨g, hg⟩ : ∃ g : ℝ × ℝ →ₗ[ℝ] A, ∀ p, g p = p.1 • e + p.2 • i :=
      ⟨(LinearMap.fst ℝ ℝ ℝ).smulRight e + (LinearMap.snd ℝ ℝ ℝ).smulRight i, fun _ => rfl⟩
    have hm : ∀ p q, g (algC.mul p q) = 𝒜.mul (g p) (g q) := by
      rintro ⟨a, b⟩ ⟨c, d⟩
      simp only [hg, algC, algR, conjR, cdDouble, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.id_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hl, hr,
        hii]
      linear_combination (norm := module)
    refine isoOf 𝒜 algC g ((injective_iff_map_eq_zero g).mpr ?_) (fun x => ?_) hm
    · rintro ⟨a, b⟩ hab
      have h2 := hm (a, b) (a, -b)
      rw [hab, LinearMap.map_zero₂, hg] at h2
      simp only [algC, algR, conjR, cdDouble, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.id_apply] at h2
      have h3 : (a ^ 2 + b ^ 2) • e = 0 := by linear_combination (norm := module) h2
      have h4 : a ^ 2 + b ^ 2 = 0 := (smul_eq_zero.mp h3).resolve_right he
      simp only [Prod.mk_eq_zero]
      exact ⟨(pow_eq_zero_iff two_ne_zero).mp (by linarith [sq_nonneg a, sq_nonneg b]),
        (pow_eq_zero_iff two_ne_zero).mp (by linarith [sq_nonneg a, sq_nonneg b])⟩
    · obtain ⟨a, b, h⟩ := hsp x
      exact ⟨(a, b), by rw [hg]; exact h.symm⟩
  have GH : ∀ {A : Type} [AddCommGroup A] [Module ℝ A] (𝒜 : RealAlg A) (e i j k : A), e ≠ 0 →
      (∀ x, 𝒜.mul e x = x) → (∀ x, 𝒜.mul x e = x) →
      𝒜.mul i i = -e → 𝒜.mul j j = -e → 𝒜.mul k k = -e →
      𝒜.mul i j = k → 𝒜.mul j i = -k → 𝒜.mul j k = i → 𝒜.mul k j = -i →
      𝒜.mul k i = j → 𝒜.mul i k = -j →
      (∀ x, ∃ a b c d : ℝ, x = a • e + b • i + c • j + d • k) → RealAlgIso 𝒜 algH := by
    intro A _ _ 𝒜 e i j k he hl hr hii hjj hkk hij hji hjk hkj hki hik hsp
    obtain ⟨g, hg⟩ : ∃ g : (ℝ × ℝ) × (ℝ × ℝ) →ₗ[ℝ] A,
        ∀ p, g p = p.1.1 • e + p.1.2 • i + p.2.1 • j + p.2.2 • k :=
      ⟨((LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))).smulRight e +
        ((LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))).smulRight i +
        ((LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))).smulRight j +
        ((LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))).smulRight k,
        fun _ => rfl⟩
    have hm : ∀ p q, g (algH.mul p q) = 𝒜.mul (g p) (g q) := by
      rintro ⟨⟨a1, a2⟩, a3, a4⟩ ⟨⟨b1, b2⟩, b3, b4⟩
      simp only [hg, algH, algC, algR, conjC, conjR, cdDouble, cdConj, LinearMap.coe_mk,
        AddHom.coe_mk, LinearMap.id_apply, Prod.mk_sub_mk, Prod.mk_add_mk, map_add, map_smul,
        LinearMap.add_apply, LinearMap.smul_apply, hl, hr, hii, hjj, hkk, hij, hji, hjk, hkj,
        hki, hik]
      linear_combination (norm := module)
    refine isoOf 𝒜 algH g ((injective_iff_map_eq_zero g).mpr ?_) (fun x => ?_) hm
    · rintro ⟨⟨a1, a2⟩, a3, a4⟩ hp
      have h2 := hm ((a1, a2), a3, a4) (conjH ((a1, a2), a3, a4))
      rw [hp, LinearMap.map_zero₂, hg] at h2
      simp only [conjH, algH, algC, algR, conjC, conjR, cdDouble, cdConj, LinearMap.coe_mk,
        AddHom.coe_mk, LinearMap.id_apply, Prod.mk_sub_mk, Prod.mk_add_mk, Prod.neg_mk] at h2
      have h3 : (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2) • e = 0 := by
        linear_combination (norm := module) h2
      have h4 := (smul_eq_zero.mp h3).resolve_right he
      simp only [Prod.mk_eq_zero]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> exact (pow_eq_zero_iff two_ne_zero).mp
        (by linarith [sq_nonneg a1, sq_nonneg a2, sq_nonneg a3, sq_nonneg a4])
    · obtain ⟨a, b, c, d, h⟩ := hsp x
      exact ⟨((a, b), c, d), by rw [hg]; exact h.symm⟩
  -- norms
  have nR : (∀ x, 0 ≤ normSqR x) ∧ (∀ x, normSqR x = 0 → x = 0) ∧ normSqR 0 = 0 :=
    ⟨fun x => sq_nonneg x, fun x h => (pow_eq_zero_iff two_ne_zero).mp h, zero_pow two_ne_zero⟩
  have nC : (∀ x, 0 ≤ normSqC x) ∧ (∀ x, normSqC x = 0 → x = 0) ∧ normSqC 0 = 0 :=
    hCD normSqR nR
  have nH : (∀ x, 0 ≤ normSqH x) ∧ (∀ x, normSqH x = 0 → x = 0) ∧ normSqH 0 = 0 :=
    hCD normSqC nC
  have nO : (∀ x, 0 ≤ normSqO x) ∧ (∀ x, normSqO x = 0 → x = 0) ∧ normSqO 0 = 0 :=
    hCD normSqH nH
  -- R
  have unitR : HasUnit algR 1 := ⟨one_ne_zero, fun x => show 1 * x = x from one_mul x,
    fun x => show x * 1 = x from mul_one x⟩
  have divR : IsDivision algR := fun x y h => mul_eq_zero.mp (show x * y = 0 from h)
  have commR : IsCommutative algR := fun x y => show x * y = y * x from mul_comm x y
  have assocR : IsAssociative algR := fun x y z =>
    show x * y * z = x * (y * z) from mul_assoc x y z
  have altR : IsAlternative algR := ⟨fun x y => show x * x * y = x * (x * y) from mul_assoc x x y,
    fun x y => show x * y * y = x * (y * y) from mul_assoc x y y⟩
  have normR : ∀ x y, normSqR (algR.mul x y) = normSqR x * normSqR y :=
    fun x y => show (x * y) ^ 2 = x ^ 2 * y ^ 2 from mul_pow x y 2
  -- C
  have unitC : HasUnit algC (1, 0) := by
    refine ⟨fun h => one_ne_zero (congrArg Prod.fst h : (1 : ℝ) = 0), ?_, ?_⟩
    · rintro ⟨a1, a2⟩
      ext <;> simp only [algC, algR, conjR, cdDouble, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.id_apply] <;> ring
    · rintro ⟨a1, a2⟩
      ext <;> simp only [algC, algR, conjR, cdDouble, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.id_apply] <;> ring
  have commC : IsCommutative algC := by
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩
    ext <;> simp only [algC, algR, conjR, cdDouble, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.id_apply] <;> ring
  have assocC : IsAssociative algC := by
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩
    ext <;> simp only [algC, algR, conjR, cdDouble, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.id_apply] <;> ring
  have altC : IsAlternative algC := by
    constructor <;> rintro ⟨a1, a2⟩ ⟨b1, b2⟩ <;> ext <;> simp only [algC, algR, conjR,
      cdDouble, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply] <;> ring
  have normC : ∀ x y, normSqC (algC.mul x y) = normSqC x * normSqC y := by
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩
    simp only [normSqC, cdNormSq, normSqR, algC, algR, conjR, cdDouble, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.id_apply]
    ring
  -- H
  have unitH : HasUnit algH ((1, 0), (0, 0)) := by
    refine ⟨fun h => one_ne_zero (congrArg (fun p => p.1.1) h : (1 : ℝ) = 0), ?_, ?_⟩
    · rintro ⟨⟨a1, a2⟩, a3, a4⟩
      ext <;> simp only [algH, algC, algR, conjC, conjR, cdDouble, cdConj, LinearMap.coe_mk,
        AddHom.coe_mk, LinearMap.id_apply, Prod.mk_sub_mk, Prod.mk_add_mk] <;> ring
    · rintro ⟨⟨a1, a2⟩, a3, a4⟩
      ext <;> simp only [algH, algC, algR, conjC, conjR, cdDouble, cdConj, LinearMap.coe_mk,
        AddHom.coe_mk, LinearMap.id_apply, Prod.mk_sub_mk, Prod.mk_add_mk] <;> ring
  have ncommH : ¬ IsCommutative algH := by
    intro h
    have h1 := congrArg (fun p => p.2.2) (h ((0, 1), (0, 0)) ((0, 0), (1, 0)))
    simp only [algH, algC, algR, conjC, conjR, cdDouble, cdConj, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.id_apply, Prod.mk_sub_mk, Prod.mk_add_mk] at h1
    norm_num at h1
  have assocH : IsAssociative algH := by
    rintro ⟨⟨a1, a2⟩, a3, a4⟩ ⟨⟨b1, b2⟩, b3, b4⟩ ⟨⟨c1, c2⟩, c3, c4⟩
    ext <;> simp only [algH, algC, algR, conjC, conjR, cdDouble, cdConj, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.id_apply, Prod.mk_sub_mk, Prod.mk_add_mk] <;> ring
  have altH : IsAlternative algH := by
    constructor <;> rintro ⟨⟨a1, a2⟩, a3, a4⟩ ⟨⟨b1, b2⟩, b3, b4⟩ <;> ext <;>
      simp only [algH, algC, algR, conjC, conjR, cdDouble, cdConj, LinearMap.coe_mk,
        AddHom.coe_mk, LinearMap.id_apply, Prod.mk_sub_mk, Prod.mk_add_mk] <;> ring
  have normH : ∀ x y, normSqH (algH.mul x y) = normSqH x * normSqH y := by
    rintro ⟨⟨a1, a2⟩, a3, a4⟩ ⟨⟨b1, b2⟩, b3, b4⟩
    simp only [normSqH, normSqC, normSqR, cdNormSq, algH, algC, algR, conjC, conjR, cdDouble,
      cdConj, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply, Prod.mk_sub_mk,
      Prod.mk_add_mk]
    ring
  -- O
  have unitO : HasUnit algO (((1, 0), (0, 0)), ((0, 0), (0, 0))) := by
    refine ⟨fun h => one_ne_zero (congrArg (fun p => p.1.1.1) h : (1 : ℝ) = 0), ?_, ?_⟩
    · rintro ⟨⟨⟨a1, a2⟩, a3, a4⟩, ⟨a5, a6⟩, a7, a8⟩
      ext <;> simp only [algO, algH, algC, algR, conjH, conjC, conjR, cdDouble, cdConj,
        LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply, Prod.mk_sub_mk, Prod.mk_add_mk,
        Prod.neg_mk] <;> ring
    · rintro ⟨⟨⟨a1, a2⟩, a3, a4⟩, ⟨a5, a6⟩, a7, a8⟩
      ext <;> simp only [algO, algH, algC, algR, conjH, conjC, conjR, cdDouble, cdConj,
        LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply, Prod.mk_sub_mk, Prod.mk_add_mk,
        Prod.neg_mk] <;> ring
  have nassocO : ¬ IsAssociative algO := by
    intro h
    have h1 := congrArg (fun p => p.2.2.2) (h (((0, 1), (0, 0)), ((0, 0), (0, 0)))
      (((0, 0), (1, 0)), ((0, 0), (0, 0))) (((0, 0), (0, 0)), ((1, 0), (0, 0))))
    simp only [algO, algH, algC, algR, conjH, conjC, conjR, cdDouble, cdConj,
      LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply, Prod.mk_sub_mk, Prod.mk_add_mk,
      Prod.neg_mk] at h1
    norm_num at h1
  have altO : IsAlternative algO := by
    constructor <;> rintro ⟨⟨⟨a1, a2⟩, a3, a4⟩, ⟨a5, a6⟩, a7, a8⟩
      ⟨⟨⟨b1, b2⟩, b3, b4⟩, ⟨b5, b6⟩, b7, b8⟩ <;> ext <;>
      simp only [algO, algH, algC, algR, conjH, conjC, conjR, cdDouble, cdConj,
        LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply, Prod.mk_sub_mk, Prod.mk_add_mk,
        Prod.neg_mk] <;> ring
  have normO : ∀ x y, normSqO (algO.mul x y) = normSqO x * normSqO y := by
    rintro ⟨⟨⟨a1, a2⟩, a3, a4⟩, ⟨a5, a6⟩, a7, a8⟩ ⟨⟨⟨b1, b2⟩, b3, b4⟩, ⟨b5, b6⟩, b7, b8⟩
    simp only [normSqO, normSqH, normSqC, normSqR, cdNormSq, algO, algH, algC, algR, conjH,
      conjC, conjR, cdDouble, cdConj, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
      Prod.mk_sub_mk, Prod.mk_add_mk, Prod.neg_mk]
    ring
  -- S
  have ndivS : ¬ IsDivision algS := by
    intro h
    rcases h ((((0, 1), (0, 0)), ((0, 0), (0, 0))), (((0, 0), (0, 0)), ((0, 0), (0, 1))))
        ((((0, 0), (0, 0)), ((1, 0), (0, 0))), (((0, 0), (1, 0)), ((0, 0), (0, 0))))
        (by ext <;> simp only [algS, algO, algH, algC, algR, conjO, conjH, conjC, conjR,
          cdDouble, cdConj, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
          Prod.mk_sub_mk, Prod.mk_add_mk, Prod.neg_mk, Prod.fst_zero, Prod.snd_zero] <;> ring)
      with h' | h'
    · have h2 := congrArg (fun p => p.1.1.1.2) h'
      norm_num at h2
    · have h2 := congrArg (fun p => p.1.2.1.1) h'
      norm_num at h2
  -- part 2
  have part2 : ∀ (A : Type) [AddCommGroup A] [Module ℝ A] (𝒜 : RealAlg A) (e v : A),
      HasUnit 𝒜 e → IsDivision 𝒜 →
      (∀ x : A, ∃! p : ℝ × ℝ, x = p.1 • e + p.2 • v) → RealAlgIso 𝒜 algC := by
    rintro A _ _ 𝒜 e v ⟨he, hl, hr⟩ hD hB
    obtain ⟨p0, hvv, -⟩ := hB (𝒜.mul v v)
    have hvn : ∀ s : ℝ, v ≠ s • e := by
      intro s hs
      have h1 : v = ((0 : ℝ), (1 : ℝ)).1 • e + ((0 : ℝ), (1 : ℝ)).2 • v := by
        simp only [zero_smul, one_smul, zero_add]
      have h2 : v = (s, (0 : ℝ)).1 • e + (s, (0 : ℝ)).2 • v := by
        simp only [zero_smul, add_zero]
        exact hs
      have h3 : (1 : ℝ) = 0 := congrArg Prod.snd ((hB v).unique h1 h2)
      exact one_ne_zero h3
    obtain ⟨i, r, τ, -, hii, hvi⟩ :=
      L3g 𝒜 e hl hr hD v p0.2 p0.1 (hvv.trans (add_comm _ _)) hvn
    refine GC 𝒜 e i he hl hr hii (fun x => ?_)
    obtain ⟨p, hp, -⟩ := hB x
    exact ⟨p.1 + p.2 * τ, p.2 * r, by linear_combination (norm := module) hp + p.2 • hvi⟩
  -- part 3
  have normCC : ∀ x y, normSqC (algCConj.mul x y) = normSqC x * normSqC y := by
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩
    simp only [normSqC, cdNormSq, normSqR, algCConj, LinearMap.coe_mk, AddHom.coe_mk]
    ring
  have commCC : IsCommutative algCConj := by
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩
    ext <;> simp only [algCConj, LinearMap.coe_mk, AddHom.coe_mk] <;> ring
  have nounitCC : ∀ e, ¬ HasUnit algCConj e := by
    rintro ⟨a, b⟩ ⟨-, h1, -⟩
    have ha := h1 (1, 0)
    have hb := h1 (0, 1)
    simp only [algCConj, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq] at ha hb
    linarith [ha.1, hb.2]
  have noisoCC : ¬ RealAlgIso algCConj algC := by
    rintro ⟨f, hf⟩
    apply nounitCC (f.symm (1, 0))
    refine ⟨?_, fun x => f.injective ?_, fun x => f.injective ?_⟩
    · intro h
      have h' := congrArg f h
      rw [f.apply_symm_apply, map_zero] at h'
      have h'' : (1 : ℝ) = 0 := congrArg Prod.fst h'
      exact one_ne_zero h''
    · rw [hf, f.apply_symm_apply]
      exact unitC.2.1 (f x)
    · rw [hf, f.apply_symm_apply]
      exact unitC.2.2 (f x)
  -- part 4
  have hDU : ∀ (lam : ℝ) (x : ℝ × ℝ × ℝ × ℝ), (algHDeform lam).mul (1, 0, 0, 0) x = x ∧
      (algHDeform lam).mul x (1, 0, 0, 0) = x := by
    rintro lam ⟨a, u1, u2, u3⟩
    simp only [algHDeform, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq]
    refine ⟨⟨by ring, by ring, by ring, by ring⟩, by ring, by ring, by ring, by ring⟩
  have quadD : ∀ lam : ℝ, IsQuadratic (algHDeform lam) (1, 0, 0, 0) := by
    rintro lam ⟨a, u1, u2, u3⟩
    refine ⟨2 * a, -(a ^ 2 + u1 ^ 2 + u2 ^ 2 + u3 ^ 2), ?_⟩
    simp only [algHDeform, LinearMap.coe_mk, AddHom.coe_mk, Prod.smul_mk, smul_eq_mul,
      Prod.mk_add_mk, Prod.mk.injEq]
    refine ⟨by ring, by ring, by ring, by ring⟩
  have flexD : ∀ lam : ℝ, IsFlexible (algHDeform lam) := by
    rintro lam ⟨a, u1, u2, u3⟩ ⟨b, v1, v2, v3⟩
    simp only [algHDeform, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq]
    refine ⟨by ring, by ring, by ring, by ring⟩
  have divD : ∀ lam : ℝ, lam ≠ 0 → IsDivision (algHDeform lam) := by
    rintro lam hl ⟨a, u1, u2, u3⟩ ⟨b, v1, v2, v3⟩ h
    simp only [algHDeform, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_eq_zero] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have hS : (a * b) ^ 2 + (u1 * v1 + u2 * v2 + u3 * v3) ^ 2 +
        a ^ 2 * (v1 ^ 2 + v2 ^ 2 + v3 ^ 2) + b ^ 2 * (u1 ^ 2 + u2 ^ 2 + u3 ^ 2) +
        lam ^ 2 * ((u2 * v3 - u3 * v2) ^ 2 + (u3 * v1 - u1 * v3) ^ 2 +
          (u1 * v2 - u2 * v1) ^ 2) = 0 := by
      linear_combination (a * b - (u1 * v1 + u2 * v2 + u3 * v3)) * h1 +
        (a * v1 + b * u1 + lam * (u2 * v3 - u3 * v2)) * h2 +
        (a * v2 + b * u2 + lam * (u3 * v1 - u1 * v3)) * h3 +
        (a * v3 + b * u3 + lam * (u1 * v2 - u2 * v1)) * h4
    have t1 : 0 ≤ (a * b) ^ 2 := by positivity
    have t2 : 0 ≤ (u1 * v1 + u2 * v2 + u3 * v3) ^ 2 := by positivity
    have t3 : 0 ≤ a ^ 2 * (v1 ^ 2 + v2 ^ 2 + v3 ^ 2) := by positivity
    have t4 : 0 ≤ b ^ 2 * (u1 ^ 2 + u2 ^ 2 + u3 ^ 2) := by positivity
    have t5 : 0 ≤ lam ^ 2 * ((u2 * v3 - u3 * v2) ^ 2 + (u3 * v1 - u1 * v3) ^ 2 +
          (u1 * v2 - u2 * v1) ^ 2) := by positivity
    have e1 : (a * b) ^ 2 = 0 := by linarith
    have e2 : (u1 * v1 + u2 * v2 + u3 * v3) ^ 2 = 0 := by linarith
    have e3 : a ^ 2 * (v1 ^ 2 + v2 ^ 2 + v3 ^ 2) = 0 := by linarith
    have e4 : b ^ 2 * (u1 ^ 2 + u2 ^ 2 + u3 ^ 2) = 0 := by linarith
    have e5 : lam ^ 2 * ((u2 * v3 - u3 * v2) ^ 2 + (u3 * v1 - u1 * v3) ^ 2 +
          (u1 * v2 - u2 * v1) ^ 2) = 0 := by linarith
    by_cases hx : a ^ 2 + (u1 ^ 2 + u2 ^ 2 + u3 ^ 2) = 0
    · left
      simp only [Prod.mk_eq_zero]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> exact (pow_eq_zero_iff two_ne_zero).mp
        (by linarith [sq_nonneg a, sq_nonneg u1, sq_nonneg u2, sq_nonneg u3])
    · right
      have hX : (u2 * v3 - u3 * v2) ^ 2 + (u3 * v1 - u1 * v3) ^ 2 + (u1 * v2 - u2 * v1) ^ 2 = 0 :=
        (mul_eq_zero.mp e5).resolve_left (pow_ne_zero 2 hl)
      have hb2 : b ^ 2 * (a ^ 2 + (u1 ^ 2 + u2 ^ 2 + u3 ^ 2)) = 0 := by
        linear_combination e1 + e4
      have hv2 : (v1 ^ 2 + v2 ^ 2 + v3 ^ 2) * (a ^ 2 + (u1 ^ 2 + u2 ^ 2 + u3 ^ 2)) = 0 := by
        linear_combination e3 + e2 + hX
      have hb := (mul_eq_zero.mp hb2).resolve_right hx
      have hv := (mul_eq_zero.mp hv2).resolve_right hx
      simp only [Prod.mk_eq_zero]
      refine ⟨(pow_eq_zero_iff two_ne_zero).mp hb, ?_, ?_, ?_⟩ <;>
        exact (pow_eq_zero_iff two_ne_zero).mp
          (by linarith [sq_nonneg v1, sq_nonneg v2, sq_nonneg v3])
  have iso1 : RealAlgIso (algHDeform 1) algH := by
    obtain ⟨g, hg⟩ : ∃ g : (ℝ × ℝ) × (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ × ℝ,
        ∀ p, g p = (p.1.1, p.1.2, p.2.1, p.2.2) :=
      ⟨{ toFun := fun p => (p.1.1, p.1.2, p.2.1, p.2.2)
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl }, fun _ => rfl⟩
    refine isoOf (algHDeform 1) algH g (fun p q h => ?_) (fun x => ?_) (fun p q => ?_)
    · rw [hg, hg] at h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Prod.ext h.1 h.2.1) (Prod.ext h.2.2.1 h.2.2.2)
    · obtain ⟨a, b, c, d⟩ := x
      exact ⟨((a, b), c, d), hg _⟩
    · obtain ⟨⟨a1, a2⟩, a3, a4⟩ := p
      obtain ⟨⟨b1, b2⟩, b3, b4⟩ := q
      simp only [hg, algHDeform, algH, algC, algR, conjC, conjR, cdDouble, cdConj,
        LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply, Prod.mk_sub_mk, Prod.mk_add_mk,
        Prod.mk.injEq]
      refine ⟨by ring, by ring, by ring, by ring⟩
  have nalt : ∀ lam : ℝ, lam ≠ 1 → lam ≠ -1 → ¬ IsAlternative (algHDeform lam) := by
    intro lam h1 h2 h
    have h3 := congrArg (fun p => p.2.2.1) (h.1 (0, 1, 0, 0) (0, 0, 1, 0))
    simp only [algHDeform, LinearMap.coe_mk, AddHom.coe_mk] at h3
    have h4 : (lam - 1) * (lam + 1) = 0 := by linear_combination h3
    rcases mul_eq_zero.mp h4 with h5 | h5
    · exact h1 (by linarith)
    · exact h2 (by linarith)
  have h4d : ∀ lam1 lam2 : ℝ, 0 < lam1 → 0 < lam2 → lam1 ≠ lam2 →
      ¬ RealAlgIso (algHDeform lam1) (algHDeform lam2) := by
    rintro l1 l2 hl1 hl2 hne ⟨f, hf⟩
    have hfe : f (1, 0, 0, 0) = (1, 0, 0, 0) := by
      calc f (1, 0, 0, 0) = (algHDeform l2).mul (f (1, 0, 0, 0)) (1, 0, 0, 0) :=
            ((hDU l2 _).2).symm
        _ = (algHDeform l2).mul (f (1, 0, 0, 0)) (f (f.symm (1, 0, 0, 0))) := by
            rw [f.apply_symm_apply]
        _ = f ((algHDeform l1).mul (1, 0, 0, 0) (f.symm (1, 0, 0, 0))) := (hf _ _).symm
        _ = (1, 0, 0, 0) := by rw [(hDU l1 _).1, f.apply_symm_apply]
    have huu : (algHDeform l1).mul (0, 1, 0, 0) (0, 1, 0, 0) = -(1, 0, 0, 0) := by
      simp only [algHDeform, LinearMap.coe_mk, AddHom.coe_mk, Prod.neg_mk, Prod.mk.injEq]
      refine ⟨by ring, by ring, by ring, by ring⟩
    have hvv : (algHDeform l1).mul (0, 0, 1, 0) (0, 0, 1, 0) = -(1, 0, 0, 0) := by
      simp only [algHDeform, LinearMap.coe_mk, AddHom.coe_mk, Prod.neg_mk, Prod.mk.injEq]
      refine ⟨by ring, by ring, by ring, by ring⟩
    have huv : (algHDeform l1).mul (0, 1, 0, 0) (0, 0, 1, 0) +
        (algHDeform l1).mul (0, 0, 1, 0) (0, 1, 0, 0) = 0 := by
      simp only [algHDeform, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_add_mk, Prod.mk_eq_zero]
      refine ⟨by ring, by ring, by ring, by ring⟩
    have hww : (algHDeform l1).mul ((algHDeform l1).mul (0, 1, 0, 0) (0, 0, 1, 0))
        ((algHDeform l1).mul (0, 1, 0, 0) (0, 0, 1, 0)) = (-(l1 ^ 2)) • (1, 0, 0, 0) := by
      simp only [algHDeform, LinearMap.coe_mk, AddHom.coe_mk, Prod.smul_mk, smul_eq_mul,
        Prod.mk.injEq]
      refine ⟨by ring, by ring, by ring, by ring⟩
    have E1 : (algHDeform l2).mul (f (0, 1, 0, 0)) (f (0, 1, 0, 0)) = -(1, 0, 0, 0) := by
      rw [← hf, huu, map_neg, hfe]
    have E2 : (algHDeform l2).mul (f (0, 0, 1, 0)) (f (0, 0, 1, 0)) = -(1, 0, 0, 0) := by
      rw [← hf, hvv, map_neg, hfe]
    have E3 : (algHDeform l2).mul (f (0, 1, 0, 0)) (f (0, 0, 1, 0)) +
        (algHDeform l2).mul (f (0, 0, 1, 0)) (f (0, 1, 0, 0)) = 0 := by
      rw [← hf, ← hf, ← map_add, huv, map_zero]
    have E4 : (algHDeform l2).mul ((algHDeform l2).mul (f (0, 1, 0, 0)) (f (0, 0, 1, 0)))
        ((algHDeform l2).mul (f (0, 1, 0, 0)) (f (0, 0, 1, 0))) =
          (-(l1 ^ 2)) • (1, 0, 0, 0) := by
      rw [← hf, ← hf, hww, map_smul, hfe]
    generalize f (0, 1, 0, 0) = U at E1 E3 E4
    generalize f (0, 0, 1, 0) = V at E2 E3 E4
    obtain ⟨a, p1, p2, p3⟩ := U
    obtain ⟨b, q1, q2, q3⟩ := V
    simp only [algHDeform, LinearMap.coe_mk, AddHom.coe_mk, Prod.neg_mk, Prod.mk.injEq,
      Prod.mk_add_mk, Prod.mk_eq_zero, Prod.smul_mk, smul_eq_mul] at E1 E2 E3 E4
    obtain ⟨E1a, E1b, E1c, E1d⟩ := E1
    obtain ⟨E2a, E2b, E2c, E2d⟩ := E2
    obtain ⟨E3a, -, -, -⟩ := E3
    obtain ⟨E4a, -, -, -⟩ := E4
    have ha : a = 0 := by
      have h : a ^ 2 * (a ^ 2 + 1) = 0 := by
        linear_combination a ^ 2 * E1a + (a * p1 / 2) * E1b + (a * p2 / 2) * E1c +
          (a * p3 / 2) * E1d
      rcases mul_eq_zero.mp h with h | h
      · exact (pow_eq_zero_iff two_ne_zero).mp h
      · exact absurd h (by positivity)
    have hb : b = 0 := by
      have h : b ^ 2 * (b ^ 2 + 1) = 0 := by
        linear_combination b ^ 2 * E2a + (b * q1 / 2) * E2b + (b * q2 / 2) * E2c +
          (b * q3 / 2) * E2d
      rcases mul_eq_zero.mp h with h | h
      · exact (pow_eq_zero_iff two_ne_zero).mp h
      · exact absurd h (by positivity)
    subst ha hb
    have hsq : l1 ^ 2 = l2 ^ 2 := by
      linear_combination E4a + ((p1 * q1 + p2 * q2 + p3 * q3) / 2) * E3a -
        l2 ^ 2 * (q1 ^ 2 + q2 ^ 2 + q3 ^ 2) * E1a - l2 ^ 2 * E2a +
        l2 ^ 2 * (p1 * q1 + p2 * q2 + p3 * q3) / 2 * E3a
    have h5 : (l1 - l2) * (l1 + l2) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp h5 with h | h
    · exact hne (by linarith)
    · linarith
  -- part 5
  have part5 : ∀ (A : Type) [AddCommGroup A] [Module ℝ A] (𝒜 : RealAlg A) (e : A),
      HasUnit 𝒜 e → IsDivision 𝒜 → IsAssociative 𝒜 → IsQuadratic 𝒜 e →
      RealAlgIso 𝒜 algR ∨ RealAlgIso 𝒜 algC ∨ RealAlgIso 𝒜 algH := by
    rintro A _ _ 𝒜 e ⟨he, hl, hr⟩ hD hAs hQ
    by_cases hR : ∀ x : A, ∃ c : ℝ, x = c • e
    · left
      obtain ⟨g, hg⟩ : ∃ g : ℝ →ₗ[ℝ] A, ∀ c, g c = c • e :=
        ⟨(LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight e, fun _ => rfl⟩
      refine isoOf 𝒜 algR g ((injective_iff_map_eq_zero g).mpr fun c hc => ?_) (fun x => ?_)
        (fun p q => ?_)
      · rw [hg] at hc
        exact (smul_eq_zero.mp hc).resolve_right he
      · obtain ⟨c, hc⟩ := hR x
        exact ⟨c, by rw [hg]; exact hc.symm⟩
      · rw [hg, hg, hg]
        simp only [map_smul, LinearMap.smul_apply, hl]
        show (p * q) • e = q • p • e
        rw [smul_smul, mul_comm]
    · right
      obtain ⟨x, hx⟩ := not_forall.mp hR
      obtain ⟨t, n, hq⟩ := hQ x
      obtain ⟨i, _r, _τ, -, hii, -⟩ :=
        L3g 𝒜 e hl hr hD x t n hq (fun s hs => hx ⟨s, hs⟩)
      have hii' : ∀ z, 𝒜.mul i (𝒜.mul i z) = -z := fun z => by
        rw [← hAs, hii, map_neg, LinearMap.neg_apply, hl]
      have hi0 : i ≠ 0 := by
        intro h
        rw [h, LinearMap.map_zero₂] at hii
        exact he (neg_eq_zero.mp hii.symm)
      have hCm : ∀ z, 𝒜.mul i z = 𝒜.mul z i → ∃ a b : ℝ, z = a • e + b • i := by
        intro z hz
        obtain ⟨t', n', hq'⟩ := hQ z
        obtain ⟨τ, c, w, hwd, hw⟩ := L2g 𝒜 e hl hr z t' n' hq'
        rcases le_or_gt 0 c with hc | hc
        · obtain ⟨s, hs⟩ := L0g 𝒜 e hl hr hD w c hw hc
          exact ⟨τ + s, 0, by linear_combination (norm := module) hs - hwd⟩
        · have hwc : 𝒜.mul i w = 𝒜.mul w i := by
            simp only [hwd, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hl, hr,
              hz]
          have hs : Real.sqrt (-c) * Real.sqrt (-c) = -c := Real.mul_self_sqrt (by linarith)
          have hP : 𝒜.mul (w - Real.sqrt (-c) • i) (w + Real.sqrt (-c) • i) = 0 := by
            simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hw,
              hii, hwc]
            linear_combination (norm := module) hs • e
          rcases hD _ _ hP with h | h
          · exact ⟨τ, Real.sqrt (-c), by linear_combination (norm := module) h - hwd⟩
          · exact ⟨τ, -Real.sqrt (-c), by linear_combination (norm := module) h - hwd⟩
      have hQ1 : ∀ y, 𝒜.mul i (𝒜.mul (𝒜.mul i y) i) = -𝒜.mul y i := fun y => by
        rw [← hAs i (𝒜.mul i y) i, hii', map_neg, LinearMap.neg_apply]
      have hQ2 : ∀ y, 𝒜.mul (𝒜.mul (𝒜.mul i y) i) i = -𝒜.mul i y := fun y => by
        rw [hAs (𝒜.mul i y) i i, hii, map_neg, hr]
      have hyp : ∀ y, 𝒜.mul i (y - 𝒜.mul (𝒜.mul i y) i) = 𝒜.mul (y - 𝒜.mul (𝒜.mul i y) i) i := by
        intro y
        simp only [map_sub, LinearMap.sub_apply, hQ1, hQ2]
        abel
      have hym : ∀ y, 𝒜.mul i (y + 𝒜.mul (𝒜.mul i y) i) =
          -𝒜.mul (y + 𝒜.mul (𝒜.mul i y) i) i := by
        intro y
        simp only [map_add, LinearMap.add_apply, hQ1, hQ2]
        abel
      by_cases h2 : ∀ y, y + 𝒜.mul (𝒜.mul i y) i = 0
      · left
        refine GC 𝒜 e i he hl hr hii (fun y => ?_)
        obtain ⟨a, b, hab⟩ := hCm _ (hyp y)
        exact ⟨a / 2, b / 2, by
          linear_combination (norm := module) (1 / 2 : ℝ) • hab + (1 / 2 : ℝ) • h2 y⟩
      · right
        obtain ⟨y, hy⟩ := not_forall.mp h2
        obtain ⟨u, hu⟩ : ∃ u, u = y + 𝒜.mul (𝒜.mul i y) i := ⟨_, rfl⟩
        have hu0 : u ≠ 0 := by rw [hu]; exact hy
        have hanti : 𝒜.mul i u = -𝒜.mul u i := by rw [hu]; exact hym y
        obtain ⟨t2, n2, hq2⟩ := hQ u
        have hsq : 𝒜.mul i (𝒜.mul u u) = 𝒜.mul (𝒜.mul u u) i := by
          calc 𝒜.mul i (𝒜.mul u u) = 𝒜.mul (𝒜.mul i u) u := (hAs i u u).symm
            _ = -𝒜.mul (𝒜.mul u i) u := by rw [hanti, map_neg, LinearMap.neg_apply]
            _ = -𝒜.mul u (𝒜.mul i u) := by rw [hAs]
            _ = 𝒜.mul u (𝒜.mul u i) := by rw [hanti, map_neg, neg_neg]
            _ = 𝒜.mul (𝒜.mul u u) i := (hAs u u i).symm
        rw [hq2] at hsq
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hl, hr,
          hanti] at hsq
        have h2t : (2 * t2) • 𝒜.mul u i = 0 := by
          linear_combination (norm := module) (-1 : ℝ) • hsq
        have ht0 : t2 = 0 := by
          rcases smul_eq_zero.mp h2t with h | h
          · linarith
          · rcases hD _ _ h with h' | h'
            · exact absurd h' hu0
            · exact absurd h' hi0
        have hq3 : 𝒜.mul u u = n2 • e := by rw [hq2, ht0, zero_smul, zero_add]
        rcases le_or_gt 0 n2 with hn | hn
        · exfalso
          obtain ⟨s, hs⟩ := L0g 𝒜 e hl hr hD u n2 hq3 hn
          rw [hs] at hanti
          simp only [map_smul, LinearMap.smul_apply, hl, hr] at hanti
          have h3 : (2 * s) • i = 0 := by linear_combination (norm := module) hanti
          rcases smul_eq_zero.mp h3 with h | h
          · apply hu0
            rw [hs, show s = 0 by linarith, zero_smul]
          · exact hi0 h
        obtain ⟨j, r, hr0, hjj, huj⟩ := L1g 𝒜 e u n2 hq3 hn
        have hij : 𝒜.mul i j = -𝒜.mul j i := by
          rw [huj] at hanti
          simp only [map_smul, LinearMap.smul_apply] at hanti
          have h' : r • (𝒜.mul i j + 𝒜.mul j i) = 0 := by
            linear_combination (norm := module) hanti
          exact eq_neg_of_add_eq_zero_left ((smul_eq_zero.mp h').resolve_left hr0)
        have hji : 𝒜.mul j i = -𝒜.mul i j := by rw [hij, neg_neg]
        have hik : 𝒜.mul i (𝒜.mul i j) = -j := hii' j
        have hki : 𝒜.mul (𝒜.mul i j) i = j := by rw [hAs, hji, map_neg, hii', neg_neg]
        have hjk : 𝒜.mul j (𝒜.mul i j) = i := by
          rw [← hAs, hji, map_neg, LinearMap.neg_apply, hAs, hjj, map_neg, hr, neg_neg]
        have hkj : 𝒜.mul (𝒜.mul i j) j = -i := by rw [hAs, hjj, map_neg, hr]
        have hkk : 𝒜.mul (𝒜.mul i j) (𝒜.mul i j) = -e := by rw [hAs, hjk, hii]
        have hsp : ∀ y, ∃ a b c d : ℝ, y = a • e + b • i + c • j + d • 𝒜.mul i j := by
          intro y
          obtain ⟨a, b, hab⟩ := hCm _ (hyp y)
          obtain ⟨v, hvd⟩ : ∃ v, v = y + 𝒜.mul (𝒜.mul i y) i := ⟨_, rfl⟩
          have hva : 𝒜.mul i v = -𝒜.mul v i := by rw [hvd]; exact hym y
          have hv' : 𝒜.mul i (𝒜.mul v j) = 𝒜.mul (𝒜.mul v j) i := by
            calc 𝒜.mul i (𝒜.mul v j) = 𝒜.mul (𝒜.mul i v) j := (hAs i v j).symm
              _ = -𝒜.mul (𝒜.mul v i) j := by rw [hva, map_neg, LinearMap.neg_apply]
              _ = -𝒜.mul v (𝒜.mul i j) := by rw [hAs]
              _ = 𝒜.mul v (𝒜.mul j i) := by rw [hij, map_neg, neg_neg]
              _ = 𝒜.mul (𝒜.mul v j) i := (hAs v j i).symm
          obtain ⟨c, d, hcd⟩ := hCm _ hv'
          have hvj : 𝒜.mul (𝒜.mul v j) j = -v := by rw [hAs, hjj, map_neg, hr]
          rw [hcd] at hvj
          simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hl] at hvj
          exact ⟨a / 2, b / 2, -c / 2, -d / 2, by
            linear_combination (norm := module) (1 / 2 : ℝ) • hab + (1 / 2 : ℝ) • hvj -
              (1 / 2 : ℝ) • hvd⟩
        exact GH 𝒜 e i j (𝒜.mul i j) he hl hr hii hjj hkk rfl hji hjk hkj hki hik hsp
  exact ⟨⟨unitR, divR, commR, assocR, altR, normR⟩,
    ⟨unitC, divN algC normSqC nC normC, commC, assocC, altC, normC⟩,
    ⟨unitH, divN algH normSqH nH normH, ncommH, assocH, altH, normH⟩,
    ⟨unitO, divN algO normSqO nO normO, nassocO, altO, normO⟩, ndivS, part2,
    ⟨divN algCConj normSqC nC normCC, commCC, normCC, nounitCC, noisoCC⟩,
    ⟨fun lam hl => ⟨⟨fun h => one_ne_zero (congrArg Prod.fst h : (1 : ℝ) = 0),
        fun x => (hDU lam x).1, fun x => (hDU lam x).2⟩, divD lam hl, quadD lam, flexD lam⟩,
      iso1, fun lam h1 h2 => ⟨nalt lam h1 h2, fun hiso => nalt lam h1 h2 (altT _ _ hiso altH)⟩,
      h4d⟩, part5⟩
