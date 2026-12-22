import OMAStatements.S_mo_88731

namespace MO88731Proof

private def normSq (v : Fin 3 → ℤ) : ℤ :=
  v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2

private def zdot (v w : Fin 3 → ℤ) : ℤ :=
  v 0 * w 0 + v 1 * w 1 + v 2 * w 2

private abbrev B3Root : Type :=
  {v : Fin 3 → ℤ // normSq v = 1 ∨ normSq v = 2}

private lemma int_sq_le_two {x : ℤ} (h : x ^ 2 ≤ 2) : x = -1 ∨ x = 0 ∨ x = 1 := by
  have h1 : -1 ≤ x := by nlinarith
  have h2 : x ≤ 1 := by nlinarith
  omega

private lemma coord_cases (v : B3Root) (k : Fin 3) :
    v.1 k = -1 ∨ v.1 k = 0 ∨ v.1 k = 1 := by
  have hle : normSq v.1 ≤ 2 := by rcases v.2 with h | h <;> omega
  have h0 : 0 ≤ v.1 0 ^ 2 := sq_nonneg _
  have h1 : 0 ≤ v.1 1 ^ 2 := sq_nonneg _
  have h2 : 0 ≤ v.1 2 ^ 2 := sq_nonneg _
  unfold normSq at hle
  fin_cases k <;> exact int_sq_le_two (by dsimp; linarith)

private lemma coord_mem_Icc (v : B3Root) (k : Fin 3) : v.1 k ∈ Finset.Icc (-1 : ℤ) 1 := by
  rw [Finset.mem_Icc]
  rcases coord_cases v k with h | h | h <;> omega

private noncomputable instance : Fintype B3Root := by
  have hfin : Finite B3Root := by
    refine Finite.of_injective
      (fun (v : B3Root) (k : Fin 3) ↦ (⟨v.1 k, coord_mem_Icc v k⟩ : Finset.Icc (-1 : ℤ) 1)) ?_
    intro v w h
    apply Subtype.ext
    funext k
    exact congrArg Subtype.val (congrFun h k)
  exact Fintype.ofFinite B3Root

private def mkB3 (a b c : ℤ) (h : a ^ 2 + b ^ 2 + c ^ 2 = 1 ∨ a ^ 2 + b ^ 2 + c ^ 2 = 2) : B3Root :=
  ⟨![a, b, c], h⟩

private def rE0 : B3Root := mkB3 1 0 0 (by decide)
private def rE1 : B3Root := mkB3 0 1 0 (by decide)
private def rE2 : B3Root := mkB3 0 0 1 (by decide)
private def r01 : B3Root := mkB3 1 (-1) 0 (by decide)
private def r02 : B3Root := mkB3 1 0 (-1) (by decide)
private def r12 : B3Root := mkB3 0 1 (-1) (by decide)

private instance : Nonempty B3Root := ⟨rE0⟩

private def dotMap : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y ↦ x 0 * y 0 + x 1 * y 1 + x 2 * y 2)
    (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)

private lemma dotMap_apply (x y : Fin 3 → ℝ) :
    dotMap x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := rfl

private lemma dotMap_flip : dotMap.flip = dotMap := by
  ext x y
  simp [dotMap_apply, mul_comm]

private lemma dotMap_bijective : Function.Bijective dotMap := by
  constructor
  · intro x y h
    funext k
    have hk := LinearMap.congr_fun h (Pi.single k (1 : ℝ))
    fin_cases k <;> simpa [dotMap_apply] using hk
  · intro f
    refine ⟨fun k ↦ f (Pi.single k (1 : ℝ)), ?_⟩
    apply LinearMap.ext
    intro y
    have hy : y = y 0 • Pi.single 0 (1 : ℝ) + y 1 • Pi.single 1 (1 : ℝ) +
        y 2 • Pi.single 2 (1 : ℝ) := by
      funext k
      fin_cases k <;> simp
    conv_rhs => rw [hy]
    simp [dotMap_apply, map_add, map_smul, mul_comm]

private lemma dotMap_isPerfPair : dotMap.IsPerfPair where
  bijective_left := dotMap_bijective
  bijective_right := by rw [dotMap_flip]; exact dotMap_bijective

private def b3RootFun (v : B3Root) : Fin 3 → ℝ :=
  fun k ↦ (v.1 k : ℝ)

private lemma b3RootFun_injective : Function.Injective b3RootFun := by
  intro v w h
  apply Subtype.ext
  funext k
  exact Int.cast_injective (congrFun h k)

private def b3CorootFun (v : B3Root) : Fin 3 → ℝ :=
  fun k ↦ (((3 - normSq v.1) * v.1 k : ℤ) : ℝ)

private lemma b3CorootFun_injective : Function.Injective b3CorootFun := by
  intro v w h
  have hk : ∀ k : Fin 3, (3 - normSq v.1) * v.1 k = (3 - normSq w.1) * w.1 k := fun k ↦
    Int.cast_injective (congrFun h k)
  have hsq : (3 - normSq v.1) ^ 2 * normSq v.1 = (3 - normSq w.1) ^ 2 * normSq w.1 := by
    have h0 := hk 0
    have h1 := hk 1
    have h2 := hk 2
    have hsum :
        ((3 - normSq v.1) * v.1 0) ^ 2 + ((3 - normSq v.1) * v.1 1) ^ 2 +
          ((3 - normSq v.1) * v.1 2) ^ 2 =
        ((3 - normSq w.1) * w.1 0) ^ 2 + ((3 - normSq w.1) * w.1 1) ^ 2 +
          ((3 - normSq w.1) * w.1 2) ^ 2 := by
      rw [h0, h1, h2]
    have hv_eq : (3 - normSq v.1) ^ 2 * normSq v.1 =
        ((3 - normSq v.1) * v.1 0) ^ 2 + ((3 - normSq v.1) * v.1 1) ^ 2 +
          ((3 - normSq v.1) * v.1 2) ^ 2 := by
      conv_lhs => rhs; unfold normSq
      ring
    have hw_eq : (3 - normSq w.1) ^ 2 * normSq w.1 =
        ((3 - normSq w.1) * w.1 0) ^ 2 + ((3 - normSq w.1) * w.1 1) ^ 2 +
          ((3 - normSq w.1) * w.1 2) ^ 2 := by
      conv_lhs => rhs; unfold normSq
      ring
    rw [hv_eq, hw_eq, hsum]
  have hnorm : normSq v.1 = normSq w.1 := by
    rcases v.2 with hv | hv <;> rcases w.2 with hw | hw <;> rw [hv, hw] at hsq <;> omega
  have hcne : 3 - normSq v.1 ≠ 0 := by rcases v.2 with hv | hv <;> omega
  apply Subtype.ext
  funext k
  have hkv := hk k
  rw [← hnorm] at hkv
  exact mul_left_cancel₀ hcne hkv

private lemma coeff_mul_normSq (v : B3Root) : (3 - normSq v.1) * normSq v.1 = 2 := by
  rcases v.2 with hv | hv <;> rw [hv] <;> norm_num

private def b3ReflVec (v w : B3Root) : Fin 3 → ℤ :=
  fun k ↦ w.1 k - (3 - normSq v.1) * zdot v.1 w.1 * v.1 k

private lemma normSq_b3ReflVec (v w : B3Root) : normSq (b3ReflVec v w) = normSq w.1 := by
  have h2 := coeff_mul_normSq v
  have hstep : normSq (b3ReflVec v w) =
      normSq w.1 + (3 - normSq v.1) * (zdot v.1 w.1) ^ 2 * ((3 - normSq v.1) * normSq v.1 - 2) := by
    simp only [normSq, b3ReflVec, zdot]
    ring
  rw [hstep, h2]
  ring

private def b3ReflFun (v w : B3Root) : B3Root :=
  ⟨b3ReflVec v w, by rw [normSq_b3ReflVec]; exact w.2⟩

private lemma b3ReflFun_involutive (v w : B3Root) : b3ReflFun v (b3ReflFun v w) = w := by
  apply Subtype.ext
  funext k
  have h2 := coeff_mul_normSq v
  have hdot : zdot v.1 (b3ReflVec v w) = - zdot v.1 w.1 := by
    have hstep : zdot v.1 (b3ReflVec v w) = zdot v.1 w.1 * (1 - (3 - normSq v.1) * normSq v.1) := by
      simp only [zdot, b3ReflVec, normSq]
      ring
    rw [hstep, h2]
    ring
  change (b3ReflVec v w) k - (3 - normSq v.1) * zdot v.1 (b3ReflVec v w) * v.1 k = w.1 k
  rw [hdot]
  unfold b3ReflVec
  ring

private def b3ReflPerm (v : B3Root) : B3Root ≃ B3Root where
  toFun := b3ReflFun v
  invFun := b3ReflFun v
  left_inv := b3ReflFun_involutive v
  right_inv := b3ReflFun_involutive v

private noncomputable def b3Pairing : RootPairing B3Root ℝ (Fin 3 → ℝ) (Fin 3 → ℝ) where
  toLinearMap := dotMap
  isPerfPair_toLinearMap := dotMap_isPerfPair
  root := ⟨b3RootFun, b3RootFun_injective⟩
  coroot := ⟨b3CorootFun, b3CorootFun_injective⟩
  root_coroot_two v := by
    have h2 : (((3 - normSq v.1) * normSq v.1 : ℤ) : ℝ) = 2 := by
      exact_mod_cast coeff_mul_normSq v
    simp only [Function.Embedding.coeFn_mk, dotMap_apply, b3RootFun, b3CorootFun]
    push_cast at h2 ⊢
    unfold normSq at h2 ⊢
    push_cast at h2 ⊢
    linarith
  reflectionPerm := b3ReflPerm
  reflectionPerm_root v w := by
    funext k
    simp only [Function.Embedding.coeFn_mk, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      dotMap_apply, b3RootFun, b3CorootFun, b3ReflPerm, Equiv.coe_fn_mk, b3ReflFun, b3ReflVec,
      zdot]
    push_cast
    ring
  reflectionPerm_coroot v w := by
    funext k
    have hn : normSq (b3ReflVec v w) = normSq w.1 := normSq_b3ReflVec v w
    simp only [Function.Embedding.coeFn_mk, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      dotMap_apply, b3RootFun, b3CorootFun, b3ReflPerm, Equiv.coe_fn_mk, b3ReflFun, hn, b3ReflVec,
      zdot]
    push_cast
    ring

private instance : b3Pairing.IsCrystallographic where
  exists_value v w := by
    refine ⟨(3 - normSq w.1) * zdot v.1 w.1, ?_⟩
    simp only [eq_intCast, RootPairing.pairing, RootPairing.root', b3Pairing,
      Function.Embedding.coeFn_mk, dotMap_apply, b3RootFun, b3CorootFun, zdot]
    push_cast
    ring

private instance : b3Pairing.IsReduced where
  eq_or_eq_neg v w h := by
    rw [LinearIndependent.pair_iff] at h
    push Not at h
    obtain ⟨a, b, hab, hne⟩ := h
    have hk : ∀ k : Fin 3, a * (v.1 k : ℝ) + b * (w.1 k : ℝ) = 0 := fun k ↦ by
      have := congrFun hab k
      simpa [b3Pairing, b3RootFun] using this
    have hv_nz : ∃ k : Fin 3, v.1 k ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : normSq v.1 = 0 := by
        unfold normSq
        simp [hall 0, hall 1, hall 2]
      rcases v.2 with h1 | h1 <;> omega
    have hw_nz : ∃ k : Fin 3, w.1 k ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : normSq w.1 = 0 := by
        unfold normSq
        simp [hall 0, hall 1, hall 2]
      rcases w.2 with h1 | h1 <;> omega
    have ha_ne : a ≠ 0 := by
      intro ha0
      have hb0 : b = 0 := by
        obtain ⟨k, hwk⟩ := hw_nz
        have hkk := hk k
        rw [ha0, zero_mul, zero_add] at hkk
        exact (mul_eq_zero.mp hkk).resolve_right (Int.cast_ne_zero.mpr hwk)
      exact hne ha0 hb0
    have hb_ne : b ≠ 0 := by
      intro hb0
      have ha0 : a = 0 := by
        obtain ⟨k, hvk⟩ := hv_nz
        have hkk := hk k
        rw [hb0, zero_mul, add_zero] at hkk
        exact (mul_eq_zero.mp hkk).resolve_right (Int.cast_ne_zero.mpr hvk)
      exact hne ha0 hb0
    obtain ⟨k0, hvk0⟩ := hv_nz
    have hwk0 : w.1 k0 ≠ 0 := by
      intro hw0
      have hkk := hk k0
      rw [hw0, Int.cast_zero, mul_zero, add_zero] at hkk
      exact ha_ne ((mul_eq_zero.mp hkk).resolve_right (Int.cast_ne_zero.mpr hvk0))
    have h_ab : a = -b ∨ a = b := by
      have hkk := hk k0
      rcases coord_cases v k0 with hv0 | hv0 | hv0
      · rcases coord_cases w k0 with hw0 | hw0 | hw0
        · left; rw [hv0, hw0] at hkk; push_cast at hkk; linarith
        · exact absurd hw0 hwk0
        · right; rw [hv0, hw0] at hkk; push_cast at hkk; linarith
      · exact absurd hv0 hvk0
      · rcases coord_cases w k0 with hw0 | hw0 | hw0
        · right; rw [hv0, hw0] at hkk; push_cast at hkk; linarith
        · exact absurd hw0 hwk0
        · left; rw [hv0, hw0] at hkk; push_cast at hkk; linarith
    rcases h_ab with hab' | hab'
    · left
      funext k
      have hkk := hk k
      rw [hab'] at hkk
      have : b * ((w.1 k : ℝ) - (v.1 k : ℝ)) = 0 := by linarith
      have heq := (mul_eq_zero.mp this).resolve_left hb_ne
      simp only [b3Pairing, Function.Embedding.coeFn_mk, b3RootFun]
      linarith
    · right
      funext k
      have hkk := hk k
      rw [hab'] at hkk
      have : b * ((v.1 k : ℝ) + (w.1 k : ℝ)) = 0 := by linarith
      have heq := (mul_eq_zero.mp this).resolve_left hb_ne
      simp only [b3Pairing, Function.Embedding.coeFn_mk, Pi.neg_apply, b3RootFun]
      linarith

private lemma b3Reflection_apply (v : B3Root) (x : Fin 3 → ℝ) (k : Fin 3) :
    (b3Pairing.reflection v x) k =
      x k - ((3 - normSq v.1 : ℤ) : ℝ) *
        (x 0 * (v.1 0 : ℝ) + x 1 * (v.1 1 : ℝ) + x 2 * (v.1 2 : ℝ)) * (v.1 k : ℝ) := by
  change (x - b3Pairing.coroot' v x • b3Pairing.root v) k = _
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, RootPairing.coroot', b3Pairing,
    LinearMap.flip_apply, Function.Embedding.coeFn_mk, dotMap_apply, b3RootFun, b3CorootFun]
  push_cast
  ring

private lemma refl_rE0 (x : Fin 3 → ℝ) : b3Pairing.reflection rE0 x = ![-x 0, x 1, x 2] := by
  funext k
  rw [b3Reflection_apply]
  fin_cases k <;> (simp [rE0, mkB3, normSq]; try ring)

private lemma refl_rE1 (x : Fin 3 → ℝ) : b3Pairing.reflection rE1 x = ![x 0, -x 1, x 2] := by
  funext k
  rw [b3Reflection_apply]
  fin_cases k <;> (simp [rE1, mkB3, normSq]; try ring)

private lemma refl_rE2 (x : Fin 3 → ℝ) : b3Pairing.reflection rE2 x = ![x 0, x 1, -x 2] := by
  funext k
  rw [b3Reflection_apply]
  fin_cases k <;> (simp [rE2, mkB3, normSq]; try ring)

private lemma refl_r01 (x : Fin 3 → ℝ) : b3Pairing.reflection r01 x = ![x 1, x 0, x 2] := by
  funext k
  rw [b3Reflection_apply]
  fin_cases k <;> (simp [r01, mkB3, normSq]; try ring)

private lemma refl_r02 (x : Fin 3 → ℝ) : b3Pairing.reflection r02 x = ![x 2, x 1, x 0] := by
  funext k
  rw [b3Reflection_apply]
  fin_cases k <;> (simp [r02, mkB3, normSq]; try ring)

private lemma refl_r12 (x : Fin 3 → ℝ) : b3Pairing.reflection r12 x = ![x 0, x 2, x 1] := by
  funext k
  rw [b3Reflection_apply]
  fin_cases k <;> (simp [r12, mkB3, normSq]; try ring)

private instance : b3Pairing.IsIrreducible := by
  apply RootPairing.IsIrreducible.mk'
  intro q hq hqne
  have hex : ∃ x ∈ q, x ≠ 0 := by
    by_contra h
    push Not at h
    apply hqne
    rw [Submodule.eq_bot_iff]
    exact h
  obtain ⟨x, hxq, hxne⟩ := hex
  have hmem : ∀ v : B3Root, ∀ y ∈ q, b3Pairing.reflection v y ∈ q := fun v y hy ↦ by
    have hv := hq v
    rw [Module.End.mem_invtSubmodule] at hv
    exact hv hy
  have he_basis : (![1, 0, 0] : Fin 3 → ℝ) ∈ q ∧ (![0, 1, 0] : Fin 3 → ℝ) ∈ q ∧
      (![0, 0, 1] : Fin 3 → ℝ) ∈ q := by
    have hcoord : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
      by_contra h
      push Not at h
      apply hxne
      funext k
      fin_cases k <;> simp [h]
    rcases hcoord with h0 | h1 | h2
    · have he0 : (![1, 0, 0] : Fin 3 → ℝ) ∈ q := by
        have hsub : x - b3Pairing.reflection rE0 x ∈ q := q.sub_mem hxq (hmem rE0 x hxq)
        have hsmul : (2 * x 0)⁻¹ • (x - b3Pairing.reflection rE0 x) ∈ q := q.smul_mem _ hsub
        have heq : (2 * x 0)⁻¹ • (x - b3Pairing.reflection rE0 x) = ![1, 0, 0] := by
          funext k
          rw [Pi.smul_apply, Pi.sub_apply, refl_rE0]
          fin_cases k
          · change (2 * x 0)⁻¹ * (x 0 - -x 0) = 1; field_simp; ring
          · simp
          · simp
        rwa [heq] at hsmul
      have he1 : (![0, 1, 0] : Fin 3 → ℝ) ∈ q := by
        have h := hmem r01 _ he0
        have heq : b3Pairing.reflection r01 ![1, 0, 0] = ![0, 1, 0] := by
          rw [refl_r01]; funext k; fin_cases k <;> simp
        rwa [heq] at h
      have he2 : (![0, 0, 1] : Fin 3 → ℝ) ∈ q := by
        have h := hmem r02 _ he0
        have heq : b3Pairing.reflection r02 ![1, 0, 0] = ![0, 0, 1] := by
          rw [refl_r02]; funext k; fin_cases k <;> simp
        rwa [heq] at h
      exact ⟨he0, he1, he2⟩
    · have he1 : (![0, 1, 0] : Fin 3 → ℝ) ∈ q := by
        have hsub : x - b3Pairing.reflection rE1 x ∈ q := q.sub_mem hxq (hmem rE1 x hxq)
        have hsmul : (2 * x 1)⁻¹ • (x - b3Pairing.reflection rE1 x) ∈ q := q.smul_mem _ hsub
        have heq : (2 * x 1)⁻¹ • (x - b3Pairing.reflection rE1 x) = ![0, 1, 0] := by
          funext k
          rw [Pi.smul_apply, Pi.sub_apply, refl_rE1]
          fin_cases k
          · simp
          · change (2 * x 1)⁻¹ * (x 1 - -x 1) = 1; field_simp; ring
          · simp
        rwa [heq] at hsmul
      have he0 : (![1, 0, 0] : Fin 3 → ℝ) ∈ q := by
        have h := hmem r01 _ he1
        have heq : b3Pairing.reflection r01 ![0, 1, 0] = ![1, 0, 0] := by
          rw [refl_r01]; funext k; fin_cases k <;> simp
        rwa [heq] at h
      have he2 : (![0, 0, 1] : Fin 3 → ℝ) ∈ q := by
        have h := hmem r12 _ he1
        have heq : b3Pairing.reflection r12 ![0, 1, 0] = ![0, 0, 1] := by
          rw [refl_r12]; funext k; fin_cases k <;> simp
        rwa [heq] at h
      exact ⟨he0, he1, he2⟩
    · have he2 : (![0, 0, 1] : Fin 3 → ℝ) ∈ q := by
        have hsub : x - b3Pairing.reflection rE2 x ∈ q := q.sub_mem hxq (hmem rE2 x hxq)
        have hsmul : (2 * x 2)⁻¹ • (x - b3Pairing.reflection rE2 x) ∈ q := q.smul_mem _ hsub
        have heq : (2 * x 2)⁻¹ • (x - b3Pairing.reflection rE2 x) = ![0, 0, 1] := by
          funext k
          rw [Pi.smul_apply, Pi.sub_apply, refl_rE2]
          fin_cases k
          · simp
          · simp
          · change (2 * x 2)⁻¹ * (x 2 - -x 2) = 1; field_simp; ring
        rwa [heq] at hsmul
      have he0 : (![1, 0, 0] : Fin 3 → ℝ) ∈ q := by
        have h := hmem r02 _ he2
        have heq : b3Pairing.reflection r02 ![0, 0, 1] = ![1, 0, 0] := by
          rw [refl_r02]; funext k; fin_cases k <;> simp
        rwa [heq] at h
      have he1 : (![0, 1, 0] : Fin 3 → ℝ) ∈ q := by
        have h := hmem r12 _ he2
        have heq : b3Pairing.reflection r12 ![0, 0, 1] = ![0, 1, 0] := by
          rw [refl_r12]; funext k; fin_cases k <;> simp
        rwa [heq] at h
      exact ⟨he0, he1, he2⟩
  rw [eq_top_iff]
  intro y _
  have hy : y = y 0 • (![1, 0, 0] : Fin 3 → ℝ) + y 1 • (![0, 1, 0] : Fin 3 → ℝ) +
      y 2 • (![0, 0, 1] : Fin 3 → ℝ) := by
    funext k
    fin_cases k <;> simp
  rw [hy]
  exact q.add_mem (q.add_mem (q.smul_mem _ he_basis.1) (q.smul_mem _ he_basis.2.1))
    (q.smul_mem _ he_basis.2.2)

private lemma coroot'_apply (v : B3Root) (x : Fin 3 → ℝ) :
    b3Pairing.coroot' v x =
      ((3 - normSq v.1 : ℤ) : ℝ) *
        (x 0 * (v.1 0 : ℝ) + x 1 * (v.1 1 : ℝ) + x 2 * (v.1 2 : ℝ)) := by
  simp only [RootPairing.coroot', b3Pairing, LinearMap.flip_apply, Function.Embedding.coeFn_mk,
    dotMap_apply, b3CorootFun]
  push_cast
  ring

private lemma coeff_pos (v : B3Root) : (0 : ℝ) < ((3 - normSq v.1 : ℤ) : ℝ) := by
  rcases v.2 with h | h <;> rw [h] <;> norm_num

private lemma mul_neg_iff_pos_left {c r : ℝ} (hc : 0 < c) : c * r < 0 ↔ r < 0 :=
  ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

private lemma sign_gt_gt_zero (v : B3Root) {a b : ℝ} (hab : b < a) (hb : 0 < b) :
    (0 < a * (v.1 0 : ℝ) + a * (v.1 1 : ℝ) + b * (v.1 2 : ℝ) ↔
      (0 < v.1 0 + v.1 1 ∨ (v.1 0 + v.1 1 = 0 ∧ 0 < v.1 2))) ∧
    (a * (v.1 0 : ℝ) + a * (v.1 1 : ℝ) + b * (v.1 2 : ℝ) < 0 ↔
      (v.1 0 + v.1 1 < 0 ∨ (v.1 0 + v.1 1 = 0 ∧ v.1 2 < 0))) := by
  have hv2 : -1 ≤ v.1 2 ∧ v.1 2 ≤ 1 := by
    rcases coord_cases v 2 with h | h | h <;> omega
  have hv2r : (-1 : ℝ) ≤ (v.1 2 : ℝ) ∧ (v.1 2 : ℝ) ≤ 1 :=
    ⟨by exact_mod_cast hv2.1, by exact_mod_cast hv2.2⟩
  set p : ℤ := v.1 0 + v.1 1
  have hrewrite : a * (v.1 0 : ℝ) + a * (v.1 1 : ℝ) + b * (v.1 2 : ℝ) =
      (p : ℝ) * a + (v.1 2 : ℝ) * b := by
    simp only [p]; push_cast; ring
  rw [hrewrite]
  rcases lt_trichotomy p 0 with hp | hp | hp
  · have hpr : (p : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hp
    have hneg : (p : ℝ) * a + (v.1 2 : ℝ) * b < 0 := by nlinarith
    constructor
    · constructor <;> intro h
      · linarith
      · rcases h with h | ⟨h, _⟩ <;> omega
    · constructor <;> intro _
      · exact Or.inl hp
      · exact hneg
  · have hpr : (p : ℝ) = 0 := by exact_mod_cast hp
    rw [hpr, zero_mul, zero_add]
    constructor
    · constructor <;> intro h
      · right; refine ⟨hp, ?_⟩
        have hpos : (0 : ℝ) < (v.1 2 : ℝ) := by nlinarith
        exact_mod_cast hpos
      · rcases h with h | ⟨_, h⟩
        · omega
        · have hpos : (0 : ℝ) < (v.1 2 : ℝ) := by exact_mod_cast h
          nlinarith
    · constructor <;> intro h
      · right; refine ⟨hp, ?_⟩
        have hneg : (v.1 2 : ℝ) < 0 := by nlinarith
        exact_mod_cast hneg
      · rcases h with h | ⟨_, h⟩
        · omega
        · have hneg : (v.1 2 : ℝ) < 0 := by exact_mod_cast h
          nlinarith
  · have hpr : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hp
    have hpos : 0 < (p : ℝ) * a + (v.1 2 : ℝ) * b := by nlinarith
    constructor
    · constructor <;> intro _
      · exact Or.inl hp
      · exact hpos
    · constructor <;> intro h
      · linarith
      · rcases h with h | ⟨h, _⟩ <;> omega

private lemma sameFace_of_gt_gt_zero {a₁ b₁ a₂ b₂ : ℝ}
    (h1 : b₁ < a₁) (hb1 : 0 < b₁) (h2 : b₂ < a₂) (hb2 : 0 < b₂) :
    OMA.S_mo_88731.SameFace b3Pairing ![a₁, a₁, b₁] ![a₂, a₂, b₂] := by
  intro v
  have hc := coeff_pos v
  have h1' := sign_gt_gt_zero v h1 hb1
  have h2' := sign_gt_gt_zero v h2 hb2
  rw [coroot'_apply, coroot'_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [mul_pos_iff_of_pos_left hc, mul_pos_iff_of_pos_left hc,
    mul_neg_iff_pos_left hc, mul_neg_iff_pos_left hc]
  exact ⟨h1'.1.trans h2'.1.symm, h1'.2.trans h2'.2.symm⟩

private lemma sign_lt_gt_zero (v : B3Root) {a b : ℝ} (hab : a < b) (ha : 0 < a) :
    (0 < a * (v.1 0 : ℝ) + a * (v.1 1 : ℝ) + b * (v.1 2 : ℝ) ↔
      (0 < v.1 2 ∨ (v.1 2 = 0 ∧ 0 < v.1 0 + v.1 1))) ∧
    (a * (v.1 0 : ℝ) + a * (v.1 1 : ℝ) + b * (v.1 2 : ℝ) < 0 ↔
      (v.1 2 < 0 ∨ (v.1 2 = 0 ∧ v.1 0 + v.1 1 < 0))) := by
  have hsum_bound : v.1 2 ^ 2 = 1 → -1 ≤ v.1 0 + v.1 1 ∧ v.1 0 + v.1 1 ≤ 1 := by
    intro h2
    have hle : normSq v.1 ≤ 2 := by rcases v.2 with h | h <;> omega
    unfold normSq at hle
    have hsq : (v.1 0 + v.1 1) ^ 2 ≤ 2 := by nlinarith [sq_nonneg (v.1 0 - v.1 1)]
    rcases int_sq_le_two hsq with h | h | h <;> omega
  set p : ℤ := v.1 0 + v.1 1
  have hrewrite : a * (v.1 0 : ℝ) + a * (v.1 1 : ℝ) + b * (v.1 2 : ℝ) =
      (p : ℝ) * a + (v.1 2 : ℝ) * b := by
    simp only [p]; push_cast; ring
  rw [hrewrite]
  rcases coord_cases v 2 with h2 | h2 | h2
  · have hbnd := hsum_bound (by rw [h2]; norm_num)
    have hpr : (p : ℝ) ≤ 1 := by exact_mod_cast hbnd.2
    have h2r : (v.1 2 : ℝ) = -1 := by exact_mod_cast h2
    have hneg : (p : ℝ) * a + (v.1 2 : ℝ) * b < 0 := by rw [h2r]; nlinarith
    constructor
    · constructor <;> intro h
      · linarith
      · rcases h with h | ⟨h, _⟩ <;> omega
    · constructor <;> intro _
      · exact Or.inl (by omega)
      · exact hneg
  · have h2r : (v.1 2 : ℝ) = 0 := by exact_mod_cast h2
    rw [h2r, zero_mul, add_zero]
    constructor
    · constructor <;> intro h
      · right; refine ⟨h2, ?_⟩
        have hpos : (0 : ℝ) < (p : ℝ) := by nlinarith
        exact_mod_cast hpos
      · rcases h with h | ⟨_, h⟩
        · omega
        · have hpos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast h
          nlinarith
    · constructor <;> intro h
      · right; refine ⟨h2, ?_⟩
        have hneg : (p : ℝ) < 0 := by nlinarith
        exact_mod_cast hneg
      · rcases h with h | ⟨_, h⟩
        · omega
        · have hneg : (p : ℝ) < 0 := by exact_mod_cast h
          nlinarith
  · have hbnd := hsum_bound (by rw [h2]; norm_num)
    have hpr : (-1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hbnd.1
    have h2r : (v.1 2 : ℝ) = 1 := by exact_mod_cast h2
    have hpos : 0 < (p : ℝ) * a + (v.1 2 : ℝ) * b := by rw [h2r]; nlinarith
    constructor
    · constructor <;> intro _
      · exact Or.inl (by omega)
      · exact hpos
    · constructor <;> intro h
      · linarith
      · rcases h with h | ⟨h, _⟩ <;> omega

private lemma sameFace_of_lt_gt_zero {a₁ b₁ a₂ b₂ : ℝ}
    (h1 : a₁ < b₁) (ha1 : 0 < a₁) (h2 : a₂ < b₂) (ha2 : 0 < a₂) :
    OMA.S_mo_88731.SameFace b3Pairing ![a₁, a₁, b₁] ![a₂, a₂, b₂] := by
  intro v
  have hc := coeff_pos v
  have h1' := sign_lt_gt_zero v h1 ha1
  have h2' := sign_lt_gt_zero v h2 ha2
  rw [coroot'_apply, coroot'_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [mul_pos_iff_of_pos_left hc, mul_pos_iff_of_pos_left hc,
    mul_neg_iff_pos_left hc, mul_neg_iff_pos_left hc]
  exact ⟨h1'.1.trans h2'.1.symm, h1'.2.trans h2'.2.symm⟩

private def VF : Submodule ℝ (Fin 3 → ℝ) where
  carrier := {x | x 0 = x 1}
  add_mem' {x y} hx hy := by
    change x 0 + y 0 = x 1 + y 1
    change x 0 = x 1 at hx
    change y 0 = y 1 at hy
    rw [hx, hy]
  zero_mem' := rfl
  smul_mem' c {x} hx := by
    change c * x 0 = c * x 1
    change x 0 = x 1 at hx
    rw [hx]

private lemma coroot'_r01 (x : Fin 3 → ℝ) : b3Pairing.coroot' r01 x = x 0 - x 1 := by
  rw [coroot'_apply]
  simp [r01, mkB3, normSq]
  ring

private lemma coroot'_rE0 (x : Fin 3 → ℝ) : b3Pairing.coroot' rE0 x = 2 * x 0 := by
  rw [coroot'_apply]
  simp [rE0, mkB3, normSq]

private lemma coroot'_rE2 (x : Fin 3 → ℝ) : b3Pairing.coroot' rE2 x = 2 * x 2 := by
  rw [coroot'_apply]
  simp [rE2, mkB3, normSq]

private lemma coroot'_r02 (x : Fin 3 → ℝ) : b3Pairing.coroot' r02 x = x 0 - x 2 := by
  rw [coroot'_apply]
  simp [r02, mkB3, normSq]
  ring

private def x1 : Fin 3 → ℝ := ![2, 2, 1]
private def x2 : Fin 3 → ℝ := ![1, 1, 2]

private lemma eq_of_sameFace_zero {a : ℝ} (h : (0 < (0 : ℝ) ↔ 0 < a) ∧ ((0 : ℝ) < 0 ↔ a < 0)) :
    a = 0 := by
  have h1 : ¬ 0 < a := fun ha ↦ lt_irrefl (0 : ℝ) (h.1.mpr ha)
  have h2 : ¬ a < 0 := fun ha ↦ lt_irrefl (0 : ℝ) (h.2.mpr ha)
  linarith

private lemma span_face1 : Submodule.span ℝ (OMA.S_mo_88731.faceOf b3Pairing x1) = VF := by
  apply le_antisymm
  · rw [Submodule.span_le]
    intro y hy
    have hr := hy r01
    rw [coroot'_r01, coroot'_r01] at hr
    have hx : x1 0 - x1 1 = 0 := by simp [x1]
    rw [hx] at hr
    have h0 := eq_of_sameFace_zero hr
    change y 0 = y 1
    linarith
  · intro y hy
    have hy01 : y 0 = y 1 := hy
    have h1 : (![2, 2, 1] : Fin 3 → ℝ) ∈ OMA.S_mo_88731.faceOf b3Pairing x1 :=
      sameFace_of_gt_gt_zero (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h2 : (![3, 3, 1] : Fin 3 → ℝ) ∈ OMA.S_mo_88731.faceOf b3Pairing x1 :=
      sameFace_of_gt_gt_zero (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcomb : y = (3 * y 2 - y 0) • (![2, 2, 1] : Fin 3 → ℝ) +
        (y 0 - 2 * y 2) • (![3, 3, 1] : Fin 3 → ℝ) := by
      funext k
      fin_cases k <;> (simp [hy01]; ring)
    rw [hcomb]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span h1))
      (Submodule.smul_mem _ _ (Submodule.subset_span h2))

private lemma span_face2 : Submodule.span ℝ (OMA.S_mo_88731.faceOf b3Pairing x2) = VF := by
  apply le_antisymm
  · rw [Submodule.span_le]
    intro y hy
    have hr := hy r01
    rw [coroot'_r01, coroot'_r01] at hr
    have hx : x2 0 - x2 1 = 0 := by simp [x2]
    rw [hx] at hr
    have h0 := eq_of_sameFace_zero hr
    change y 0 = y 1
    linarith
  · intro y hy
    have hy01 : y 0 = y 1 := hy
    have h1 : (![1, 1, 2] : Fin 3 → ℝ) ∈ OMA.S_mo_88731.faceOf b3Pairing x2 :=
      sameFace_of_lt_gt_zero (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h2 : (![1, 1, 3] : Fin 3 → ℝ) ∈ OMA.S_mo_88731.faceOf b3Pairing x2 :=
      sameFace_of_lt_gt_zero (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hcomb : y = (3 * y 0 - y 2) • (![1, 1, 2] : Fin 3 → ℝ) +
        (y 2 - 2 * y 0) • (![1, 1, 3] : Fin 3 → ℝ) := by
      funext k
      fin_cases k <;> (simp [hy01]; ring)
    rw [hcomb]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span h1))
      (Submodule.smul_mem _ _ (Submodule.subset_span h2))

private noncomputable def negOneW : b3Pairing.weylGroup :=
  RootPairing.weylGroup.ofIdx b3Pairing rE0 *
    (RootPairing.weylGroup.ofIdx b3Pairing rE1 *
      RootPairing.weylGroup.ofIdx b3Pairing rE2)

private lemma negOneW_smul (u : Fin 3 → ℝ) : negOneW • u = -u := by
  simp only [negOneW, mul_smul, RootPairing.weylGroup.ofIdx_smul,
    RootPairing.Equiv.reflection_smul, refl_rE2, refl_rE1, refl_rE0]
  funext k
  fin_cases k <;> simp

private lemma abs_eq_of_sq_eq {a b : ℝ} (h : a ^ 2 = b ^ 2) : |a| = |b| :=
  (sq_eq_sq_iff_abs_eq_abs a b).mp h

private lemma reflection_abs_perm (v : B3Root) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ (u : Fin 3 → ℝ) (k : Fin 3),
      |(b3Pairing.reflection v u) k| = |u (σ k)| := by
  rcases coord_cases v 0 with h0 | h0 | h0 <;>
  rcases coord_cases v 1 with h1 | h1 | h1 <;>
  rcases coord_cases v 2 with h2 | h2 | h2
  all_goals
    have hnorm := v.2
    unfold normSq at hnorm
    rw [h0, h1, h2] at hnorm
    norm_num at hnorm
  · refine ⟨Equiv.swap 0 1, fun u k ↦ abs_eq_of_sq_eq ?_⟩
    rw [b3Reflection_apply]
    fin_cases k <;> (dsimp; simp [h0, h1, h2, normSq, Equiv.swap_apply_def])
  · refine ⟨Equiv.swap 0 2, fun u k ↦ abs_eq_of_sq_eq ?_⟩
    rw [b3Reflection_apply]
    fin_cases k <;> (dsimp; simp [h0, h1, h2, normSq, Equiv.swap_apply_def])
  · refine ⟨Equiv.refl _, fun u k ↦ abs_eq_of_sq_eq ?_⟩
    rw [b3Reflection_apply]
    fin_cases k <;> (dsimp; simp [h0, h1, h2, normSq]; try ring)
  · refine ⟨Equiv.swap 0 2, fun u k ↦ abs_eq_of_sq_eq ?_⟩
    rw [b3Reflection_apply]
    fin_cases k <;> (dsimp; simp [h0, h1, h2, normSq, Equiv.swap_apply_def])
  · refine ⟨Equiv.swap 0 1, fun u k ↦ abs_eq_of_sq_eq ?_⟩
    rw [b3Reflection_apply]
    fin_cases k <;> (dsimp; simp [h0, h1, h2, normSq, Equiv.swap_apply_def])
  · refine ⟨Equiv.swap 1 2, fun u k ↦ abs_eq_of_sq_eq ?_⟩
    rw [b3Reflection_apply]
    fin_cases k <;> (dsimp; simp [h0, h1, h2, normSq, Equiv.swap_apply_def])
  · refine ⟨Equiv.refl _, fun u k ↦ abs_eq_of_sq_eq ?_⟩
    rw [b3Reflection_apply]
    fin_cases k <;> (dsimp; simp [h0, h1, h2, normSq]; try ring)
  · refine ⟨Equiv.swap 1 2, fun u k ↦ abs_eq_of_sq_eq ?_⟩
    rw [b3Reflection_apply]
    fin_cases k <;> (dsimp; simp [h0, h1, h2, normSq, Equiv.swap_apply_def])
  · refine ⟨Equiv.refl _, fun u k ↦ abs_eq_of_sq_eq ?_⟩
    rw [b3Reflection_apply]
    fin_cases k <;> (dsimp; simp [h0, h1, h2, normSq]; try ring)
  · refine ⟨Equiv.refl _, fun u k ↦ abs_eq_of_sq_eq ?_⟩
    rw [b3Reflection_apply]
    fin_cases k <;> (dsimp; simp [h0, h1, h2, normSq]; try ring)
  · refine ⟨Equiv.swap 1 2, fun u k ↦ abs_eq_of_sq_eq ?_⟩
    rw [b3Reflection_apply]
    fin_cases k <;> (dsimp; simp [h0, h1, h2, normSq, Equiv.swap_apply_def])
  · refine ⟨Equiv.refl _, fun u k ↦ abs_eq_of_sq_eq ?_⟩
    rw [b3Reflection_apply]
    fin_cases k <;> (dsimp; simp [h0, h1, h2, normSq]; try ring)
  · refine ⟨Equiv.swap 1 2, fun u k ↦ abs_eq_of_sq_eq ?_⟩
    rw [b3Reflection_apply]
    fin_cases k <;> (dsimp; simp [h0, h1, h2, normSq, Equiv.swap_apply_def])
  · refine ⟨Equiv.swap 0 1, fun u k ↦ abs_eq_of_sq_eq ?_⟩
    rw [b3Reflection_apply]
    fin_cases k <;> (dsimp; simp [h0, h1, h2, normSq, Equiv.swap_apply_def])
  · refine ⟨Equiv.swap 0 2, fun u k ↦ abs_eq_of_sq_eq ?_⟩
    rw [b3Reflection_apply]
    fin_cases k <;> (dsimp; simp [h0, h1, h2, normSq, Equiv.swap_apply_def])
  · refine ⟨Equiv.refl _, fun u k ↦ abs_eq_of_sq_eq ?_⟩
    rw [b3Reflection_apply]
    fin_cases k <;> (dsimp; simp [h0, h1, h2, normSq]; try ring)
  · refine ⟨Equiv.swap 0 2, fun u k ↦ abs_eq_of_sq_eq ?_⟩
    rw [b3Reflection_apply]
    fin_cases k <;> (dsimp; simp [h0, h1, h2, normSq, Equiv.swap_apply_def])
  · refine ⟨Equiv.swap 0 1, fun u k ↦ abs_eq_of_sq_eq ?_⟩
    rw [b3Reflection_apply]
    fin_cases k <;> (dsimp; simp [h0, h1, h2, normSq, Equiv.swap_apply_def])

private lemma weylGroup_abs_perm (w : b3Pairing.weylGroup) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ (u : Fin 3 → ℝ) (k : Fin 3),
      |(w • u) k| = |u (σ k)| := by
  obtain ⟨g, hg⟩ := w
  induction hg using RootPairing.weylGroup.induction with
  | mem v =>
    obtain ⟨σ, hσ⟩ := reflection_abs_perm v
    exact ⟨σ, fun u k ↦ by simpa using hσ u k⟩
  | one =>
    exact ⟨Equiv.refl _, fun u k ↦ by simp⟩
  | mul g₁ g₂ hg₁ hg₂ ih₁ ih₂ =>
    obtain ⟨σ₁, hσ₁⟩ := ih₁
    obtain ⟨σ₂, hσ₂⟩ := ih₂
    refine ⟨σ₁.trans σ₂, fun u k ↦ ?_⟩
    have hmul : (⟨g₁ * g₂, mul_mem hg₁ hg₂⟩ : b3Pairing.weylGroup) • u =
        (⟨g₁, hg₁⟩ : b3Pairing.weylGroup) • ((⟨g₂, hg₂⟩ : b3Pairing.weylGroup) • u) := rfl
    rw [hmul, hσ₁, hσ₂]
    rfl

end MO88731Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_88731.main) := by
  intro hmain
  have hspec := hmain MO88731Proof.b3Pairing
    (OMA.S_mo_88731.faceOf MO88731Proof.b3Pairing MO88731Proof.x1)
    ⟨MO88731Proof.x1, rfl⟩
    (by
      intro v _ hfix
      have hneg := hfix MO88731Proof.negOneW (by
        intro u
        rw [MO88731Proof.span_face1, MO88731Proof.negOneW_smul]
        change (-u) 0 = (-u) 1 ↔ u 0 = u 1
        simp)
      rw [MO88731Proof.negOneW_smul] at hneg
      funext k
      have hk := congrFun hneg k
      simp only [Pi.neg_apply, Pi.zero_apply] at hk ⊢
      linarith)
    (OMA.S_mo_88731.faceOf MO88731Proof.b3Pairing MO88731Proof.x2)
    ⟨MO88731Proof.x2, rfl⟩
    (by rw [MO88731Proof.span_face2, MO88731Proof.span_face1])
  obtain ⟨w, hw⟩ := hspec
  have hx1_mem : MO88731Proof.x1 ∈ OMA.S_mo_88731.faceOf MO88731Proof.b3Pairing MO88731Proof.x1 :=
    fun _ ↦ ⟨Iff.rfl, Iff.rfl⟩
  have hy_mem : w • MO88731Proof.x1 ∈
      OMA.S_mo_88731.faceOf MO88731Proof.b3Pairing MO88731Proof.x2 := by
    rw [← hw]
    exact ⟨MO88731Proof.x1, hx1_mem, rfl⟩
  set y : Fin 3 → ℝ := w • MO88731Proof.x1
  have hy01 : y 0 = y 1 := by
    have hr := hy_mem MO88731Proof.r01
    rw [MO88731Proof.coroot'_r01, MO88731Proof.coroot'_r01] at hr
    have hx : MO88731Proof.x2 0 - MO88731Proof.x2 1 = 0 := by simp [MO88731Proof.x2]
    rw [hx] at hr
    have h0 := MO88731Proof.eq_of_sameFace_zero hr
    linarith
  have hy0_pos : 0 < y 0 := by
    have hr := (hy_mem MO88731Proof.rE0).1
    rw [MO88731Proof.coroot'_rE0, MO88731Proof.coroot'_rE0] at hr
    have hx : 0 < 2 * MO88731Proof.x2 0 := by simp [MO88731Proof.x2]
    linarith [hr.mp hx]
  have hy2_pos : 0 < y 2 := by
    have hr := (hy_mem MO88731Proof.rE2).1
    rw [MO88731Proof.coroot'_rE2, MO88731Proof.coroot'_rE2] at hr
    have hx : 0 < 2 * MO88731Proof.x2 2 := by simp [MO88731Proof.x2]
    linarith [hr.mp hx]
  have hy02 : y 0 < y 2 := by
    have hr := (hy_mem MO88731Proof.r02).2
    rw [MO88731Proof.coroot'_r02, MO88731Proof.coroot'_r02] at hr
    have hx : MO88731Proof.x2 0 - MO88731Proof.x2 2 < 0 := by simp [MO88731Proof.x2]
    linarith [hr.mp hx]
  obtain ⟨σ, hσ⟩ := MO88731Proof.weylGroup_abs_perm w
  have h0 : y 0 = |MO88731Proof.x1 (σ 0)| := by
    have h := hσ MO88731Proof.x1 0
    change |y 0| = _ at h
    rwa [abs_of_pos hy0_pos] at h
  have h1 : y 0 = |MO88731Proof.x1 (σ 1)| := by
    have h := hσ MO88731Proof.x1 1
    change |y 1| = _ at h
    rw [← hy01, abs_of_pos hy0_pos] at h
    exact h
  have h2 : y 2 = |MO88731Proof.x1 (σ 2)| := by
    have h := hσ MO88731Proof.x1 2
    change |y 2| = _ at h
    rwa [abs_of_pos hy2_pos] at h
  have h01_ne : σ 0 ≠ σ 1 := fun h ↦ by
    have := σ.injective h
    exact absurd this (by decide)
  have h02_ne : σ 0 ≠ σ 2 := fun h ↦ by
    have := σ.injective h
    exact absurd this (by decide)
  have h12_ne : σ 1 ≠ σ 2 := fun h ↦ by
    have := σ.injective h
    exact absurd this (by decide)
  generalize ha : σ 0 = a at h0 h01_ne h02_ne
  generalize hb : σ 1 = b at h1 h01_ne h12_ne
  generalize hc : σ 2 = c at h2 h02_ne h12_ne
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [MO88731Proof.x1] at h0 h1 h2 h01_ne h02_ne h12_ne <;> linarith
