import OMAStatements.S_mo_501437

open OMA.S_mo_501437

namespace OMA.P_mo_501437

/-! ### Part 1: Basic properties of `PolyR`, `FracR`, `locSub`, and `CechH3` -/

private lemma algMap_ne_zero {k : Type} [Field k] {f : PolyR k} (hf : f ≠ 0) :
    algebraMap (PolyR k) (FracR k) f ≠ 0 := fun h =>
  hf (IsFractionRing.injective (PolyR k) (FracR k) (h.trans (map_zero _).symm))

private lemma x₁_ne_zero (k : Type) [Field k] : x₁ k ≠ 0 := MvPolynomial.X_ne_zero 0
private lemma y₁_ne_zero (k : Type) [Field k] : y₁ k ≠ 0 := MvPolynomial.X_ne_zero 3

private lemma Δ₁₂_ne_zero (k : Type) [Field k] : Δ₁₂ k ≠ 0 := fun h => by
  have hev := congrArg (MvPolynomial.eval ![(1 : k), 0, 0, 0, 1, 0]) h
  simp [Δ₁₂, x₁, x₂, y₁, y₂] at hev

private lemma Δ₁₃_ne_zero (k : Type) [Field k] : Δ₁₃ k ≠ 0 := fun h => by
  have hev := congrArg (MvPolynomial.eval ![(1 : k), 0, 0, 0, 0, 1]) h
  simp [Δ₁₃, x₁, x₃, y₁, y₃] at hev

private lemma Δ₂₃_ne_zero (k : Type) [Field k] : Δ₂₃ k ≠ 0 := fun h => by
  have hev := congrArg (MvPolynomial.eval ![0, (1 : k), 0, 0, 0, 1]) h
  simp [Δ₂₃, x₂, x₃, y₂, y₃] at hev

private lemma locSub_mono_mul_right {k : Type} [Field k] {g c : PolyR k} (hc : c ≠ 0)
    {z : FracR k} (hz : z ∈ locSub g) : z ∈ locSub (g * c) := by
  rcases hz with ⟨r, m, rfl⟩
  have hca : algebraMap (PolyR k) (FracR k) c ≠ 0 := algMap_ne_zero hc
  refine ⟨r * c ^ m, m, ?_⟩
  simp only [map_mul, map_pow, mul_pow]
  rw [mul_div_mul_right _ _ (pow_ne_zero m hca)]

private lemma locSub_mono_mul_left {k : Type} [Field k] {g c : PolyR k} (hc : c ≠ 0)
    {z : FracR k} (hz : z ∈ locSub g) : z ∈ locSub (c * g) := by
  rw [mul_comm]; exact locSub_mono_mul_right hc hz

private lemma locSub_mul {k : Type} [Field k] {g : PolyR k} {z₁ z₂ : FracR k}
    (h₁ : z₁ ∈ locSub g) (h₂ : z₂ ∈ locSub g) : z₁ * z₂ ∈ locSub g := by
  rcases h₁ with ⟨r₁, m₁, rfl⟩
  rcases h₂ with ⟨r₂, m₂, rfl⟩
  refine ⟨r₁ * r₂, m₁ + m₂, ?_⟩
  rw [map_mul, pow_add, div_mul_div_comm]

private lemma locSub_clear_factor {k : Type} [Field k] {f g : PolyR k} (hf : f ≠ 0)
    {z : FracR k} (hz : z ∈ locSub (f * g)) :
    ∃ N : ℕ, 1 ≤ N ∧ (algebraMap (PolyR k) (FracR k) f) ^ N * z ∈ locSub g := by
  rcases hz with ⟨r, m, rfl⟩
  have hfa : algebraMap (PolyR k) (FracR k) f ≠ 0 := algMap_ne_zero hf
  refine ⟨max 1 m, le_max_left 1 m, r * f ^ (max 1 m - m), m, ?_⟩
  have hle : m ≤ max 1 m := le_max_right 1 m
  simp only [map_mul, map_pow, mul_pow]
  rw [mul_div_assoc']
  have hpow : (algebraMap (PolyR k) (FracR k) f) ^ max 1 m =
      (algebraMap (PolyR k) (FracR k) f) ^ (max 1 m - m) *
        (algebraMap (PolyR k) (FracR k) f) ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [hpow, mul_comm ((algebraMap (PolyR k) (FracR k) f) ^ (max 1 m - m)), mul_assoc]
  rw [mul_div_mul_left _ _ (pow_ne_zero m hfa), mul_comm (algebraMap (PolyR k) (FracR k) r)]

private lemma mem_locSub_three {k : Type} [Field k] {f₁ f₂ f₃ : PolyR k}
    (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0) (hf₃ : f₃ ≠ 0) (r : PolyR k) (a b c : ℕ) :
    algebraMap (PolyR k) (FracR k) r /
      ((algebraMap (PolyR k) (FracR k) f₁) ^ a *
       (algebraMap (PolyR k) (FracR k) f₂) ^ b *
       (algebraMap (PolyR k) (FracR k) f₃) ^ c) ∈ locSub (f₁ * f₂ * f₃) := by
  let m := max a (max b c)
  have hfa : algebraMap (PolyR k) (FracR k) f₁ ≠ 0 := algMap_ne_zero hf₁
  have hfb : algebraMap (PolyR k) (FracR k) f₂ ≠ 0 := algMap_ne_zero hf₂
  have hfc : algebraMap (PolyR k) (FracR k) f₃ ≠ 0 := algMap_ne_zero hf₃
  refine ⟨r * f₁ ^ (m - a) * f₂ ^ (m - b) * f₃ ^ (m - c), m, ?_⟩
  have ha : a ≤ m := le_max_left a (max b c)
  have hb : b ≤ m := le_trans (le_max_left b c) (le_max_right a (max b c))
  have hc : c ≤ m := le_trans (le_max_right b c) (le_max_right a (max b c))
  simp only [map_mul, map_pow, mul_pow]
  rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero (pow_ne_zero a hfa) (pow_ne_zero b hfb))
        (pow_ne_zero c hfc))
      (mul_ne_zero (mul_ne_zero (pow_ne_zero m hfa) (pow_ne_zero m hfb)) (pow_ne_zero m hfc))]
  have h1 : (algebraMap (PolyR k) (FracR k) f₁) ^ m =
      (algebraMap (PolyR k) (FracR k) f₁) ^ (m - a) * (algebraMap (PolyR k) (FracR k) f₁) ^ a := by
    rw [← pow_add, Nat.sub_add_cancel ha]
  have h2 : (algebraMap (PolyR k) (FracR k) f₂) ^ m =
      (algebraMap (PolyR k) (FracR k) f₂) ^ (m - b) * (algebraMap (PolyR k) (FracR k) f₂) ^ b := by
    rw [← pow_add, Nat.sub_add_cancel hb]
  have h3 : (algebraMap (PolyR k) (FracR k) f₃) ^ m =
      (algebraMap (PolyR k) (FracR k) f₃) ^ (m - c) * (algebraMap (PolyR k) (FracR k) f₃) ^ c := by
    rw [← pow_add, Nat.sub_add_cancel hc]
  rw [h1, h2, h3]; ring

private lemma cech3Class_eq_mk {k : Type} [Field k] {f₁ f₂ f₃ : PolyR k}
    (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0) (hf₃ : f₃ ≠ 0) (r : PolyR k) (a b c : ℕ) :
    cech3Class f₁ f₂ f₃ r a b c =
      Submodule.Quotient.mk
        ⟨algebraMap (PolyR k) (FracR k) r /
          ((algebraMap (PolyR k) (FracR k) f₁) ^ a *
           (algebraMap (PolyR k) (FracR k) f₂) ^ b *
           (algebraMap (PolyR k) (FracR k) f₃) ^ c),
          mem_locSub_three hf₁ hf₂ hf₃ r a b c⟩ := by
  dsimp only [cech3Class]
  congr 1
  apply Subtype.ext
  let m := max a (max b c)
  have hfa : algebraMap (PolyR k) (FracR k) f₁ ≠ 0 := algMap_ne_zero hf₁
  have hfb : algebraMap (PolyR k) (FracR k) f₂ ≠ 0 := algMap_ne_zero hf₂
  have hfc : algebraMap (PolyR k) (FracR k) f₃ ≠ 0 := algMap_ne_zero hf₃
  have ha : a ≤ m := le_max_left a (max b c)
  have hb : b ≤ m := le_trans (le_max_left b c) (le_max_right a (max b c))
  have hc : c ≤ m := le_trans (le_max_right b c) (le_max_right a (max b c))
  simp only [map_mul, map_pow, mul_pow]
  rw [div_eq_div_iff
      (mul_ne_zero (mul_ne_zero (pow_ne_zero m hfa) (pow_ne_zero m hfb)) (pow_ne_zero m hfc))
      (mul_ne_zero (mul_ne_zero (pow_ne_zero a hfa) (pow_ne_zero b hfb)) (pow_ne_zero c hfc))]
  have h1 : (algebraMap (PolyR k) (FracR k) f₁) ^ m =
      (algebraMap (PolyR k) (FracR k) f₁) ^ (m - a) * (algebraMap (PolyR k) (FracR k) f₁) ^ a := by
    rw [← pow_add, Nat.sub_add_cancel ha]
  have h2 : (algebraMap (PolyR k) (FracR k) f₂) ^ m =
      (algebraMap (PolyR k) (FracR k) f₂) ^ (m - b) * (algebraMap (PolyR k) (FracR k) f₂) ^ b := by
    rw [← pow_add, Nat.sub_add_cancel hb]
  have h3 : (algebraMap (PolyR k) (FracR k) f₃) ^ m =
      (algebraMap (PolyR k) (FracR k) f₃) ^ (m - c) * (algebraMap (PolyR k) (FracR k) f₃) ^ c := by
    rw [← pow_add, Nat.sub_add_cancel hc]
  rw [h1, h2, h3]; ring

private lemma cech3Class_zero_of_c_zero {k : Type} [Field k] {f₁ f₂ f₃ : PolyR k}
    (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0) (hf₃ : f₃ ≠ 0) (r : PolyR k) (a b : ℕ) :
    cech3Class f₁ f₂ f₃ r a b 0 = 0 := by
  rw [cech3Class_eq_mk hf₁ hf₂ hf₃]
  refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
  change algebraMap (PolyR k) (FracR k) r /
      ((algebraMap (PolyR k) (FracR k) f₁) ^ a *
       (algebraMap (PolyR k) (FracR k) f₂) ^ b * 1) ∈
    locSub (f₁ * f₂) ⊔ locSub (f₁ * f₃) ⊔ locSub (f₂ * f₃)
  apply Submodule.mem_sup_left
  apply Submodule.mem_sup_left
  let m := max a b
  have hfa : algebraMap (PolyR k) (FracR k) f₁ ≠ 0 := algMap_ne_zero hf₁
  have hfb : algebraMap (PolyR k) (FracR k) f₂ ≠ 0 := algMap_ne_zero hf₂
  refine ⟨r * f₁ ^ (m - a) * f₂ ^ (m - b), m, ?_⟩
  simp only [mul_one, map_mul, map_pow, mul_pow]
  rw [div_eq_div_iff (mul_ne_zero (pow_ne_zero a hfa) (pow_ne_zero b hfb))
      (mul_ne_zero (pow_ne_zero m hfa) (pow_ne_zero m hfb))]
  have h1 : (algebraMap (PolyR k) (FracR k) f₁) ^ m =
      (algebraMap (PolyR k) (FracR k) f₁) ^ (m - a) * (algebraMap (PolyR k) (FracR k) f₁) ^ a := by
    rw [← pow_add, Nat.sub_add_cancel (le_max_left a b)]
  have h2 : (algebraMap (PolyR k) (FracR k) f₂) ^ m =
      (algebraMap (PolyR k) (FracR k) f₂) ^ (m - b) * (algebraMap (PolyR k) (FracR k) f₂) ^ b := by
    rw [← pow_add, Nat.sub_add_cancel (le_max_right a b)]
  rw [h1, h2]; ring

private lemma cech3Class_zero_of_a_zero {k : Type} [Field k] {f₁ f₂ f₃ : PolyR k}
    (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0) (hf₃ : f₃ ≠ 0) (r : PolyR k) (b c : ℕ) :
    cech3Class f₁ f₂ f₃ r 0 b c = 0 := by
  rw [cech3Class_eq_mk hf₁ hf₂ hf₃]
  refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
  change algebraMap (PolyR k) (FracR k) r /
      (1 * (algebraMap (PolyR k) (FracR k) f₂) ^ b *
       (algebraMap (PolyR k) (FracR k) f₃) ^ c) ∈
    locSub (f₁ * f₂) ⊔ locSub (f₁ * f₃) ⊔ locSub (f₂ * f₃)
  apply Submodule.mem_sup_right
  let m := max b c
  have hfb : algebraMap (PolyR k) (FracR k) f₂ ≠ 0 := algMap_ne_zero hf₂
  have hfc : algebraMap (PolyR k) (FracR k) f₃ ≠ 0 := algMap_ne_zero hf₃
  refine ⟨r * f₂ ^ (m - b) * f₃ ^ (m - c), m, ?_⟩
  simp only [one_mul, map_mul, map_pow, mul_pow]
  rw [div_eq_div_iff (mul_ne_zero (pow_ne_zero b hfb) (pow_ne_zero c hfc))
      (mul_ne_zero (pow_ne_zero m hfb) (pow_ne_zero m hfc))]
  have h2 : (algebraMap (PolyR k) (FracR k) f₂) ^ m =
      (algebraMap (PolyR k) (FracR k) f₂) ^ (m - b) * (algebraMap (PolyR k) (FracR k) f₂) ^ b := by
    rw [← pow_add, Nat.sub_add_cancel (le_max_left b c)]
  have h3 : (algebraMap (PolyR k) (FracR k) f₃) ^ m =
      (algebraMap (PolyR k) (FracR k) f₃) ^ (m - c) * (algebraMap (PolyR k) (FracR k) f₃) ^ c := by
    rw [← pow_add, Nat.sub_add_cancel (le_max_right b c)]
  rw [h2, h3]; ring

private lemma cech3Class_eq_zero_imp {k : Type} [Field k] {f₁ f₂ f₃ : PolyR k}
    (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0) (hf₃ : f₃ ≠ 0)
    (h0 : cech3Class f₁ f₂ f₃ 1 1 1 1 = 0) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ p₁ p₂ p₃ : PolyR k,
      (f₁ * f₂ * f₃) ^ (m - 1) = p₁ * f₁ ^ m + p₂ * f₂ ^ m + p₃ * f₃ ^ m := by
  rw [cech3Class_eq_mk hf₁ hf₂ hf₃] at h0
  have hmem := (Submodule.Quotient.mk_eq_zero _).mp h0
  change algebraMap (PolyR k) (FracR k) 1 /
      ((algebraMap (PolyR k) (FracR k) f₁) ^ 1 *
       (algebraMap (PolyR k) (FracR k) f₂) ^ 1 *
       (algebraMap (PolyR k) (FracR k) f₃) ^ 1) ∈
    locSub (f₁ * f₂) ⊔ locSub (f₁ * f₃) ⊔ locSub (f₂ * f₃) at hmem
  rw [Submodule.mem_sup] at hmem
  rcases hmem with ⟨u₁₂, hu₁₂, z₃, ⟨r₁, m₁, rfl⟩, heq1⟩
  rw [Submodule.mem_sup] at hu₁₂
  rcases hu₁₂ with ⟨z₁, ⟨r₃, m₃, rfl⟩, z₂, ⟨r₂, m₂, rfl⟩, rfl⟩
  let m := max 1 (max m₁ (max m₂ m₃))
  have hm1 : 1 ≤ m := le_max_left _ _
  have hle1 : m₁ ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have hle2 : m₂ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hle3 : m₃ ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  refine ⟨m, hm1, r₁ * (f₂ * f₃) ^ (m - m₁), r₂ * (f₁ * f₃) ^ (m - m₂), r₃ * (f₁ * f₂) ^ (m - m₃), ?_⟩
  apply IsFractionRing.injective (PolyR k) (FracR k)
  have hfa : algebraMap (PolyR k) (FracR k) f₁ ≠ 0 := algMap_ne_zero hf₁
  have hfb : algebraMap (PolyR k) (FracR k) f₂ ≠ 0 := algMap_ne_zero hf₂
  have hfc : algebraMap (PolyR k) (FracR k) f₃ ≠ 0 := algMap_ne_zero hf₃
  have hmul := congrArg (fun z : FracR k => z * (algebraMap (PolyR k) (FracR k) (f₁ * f₂ * f₃)) ^ m)
    heq1.symm
  have hlhs : algebraMap (PolyR k) (FracR k) 1 /
      ((algebraMap (PolyR k) (FracR k) f₁) ^ 1 *
       (algebraMap (PolyR k) (FracR k) f₂) ^ 1 *
       (algebraMap (PolyR k) (FracR k) f₃) ^ 1) *
      (algebraMap (PolyR k) (FracR k) (f₁ * f₂ * f₃)) ^ m =
      algebraMap (PolyR k) (FracR k) ((f₁ * f₂ * f₃) ^ (m - 1)) := by
    have hprod_ne : algebraMap (PolyR k) (FracR k) (f₁ * f₂ * f₃) ≠ 0 := by
      rw [map_mul, map_mul]; exact mul_ne_zero (mul_ne_zero hfa hfb) hfc
    have hm_split : (algebraMap (PolyR k) (FracR k) (f₁ * f₂ * f₃)) ^ m =
        algebraMap (PolyR k) (FracR k) (f₁ * f₂ * f₃) *
          (algebraMap (PolyR k) (FracR k) (f₁ * f₂ * f₃)) ^ (m - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hm1]
    rw [map_one, pow_one, pow_one, pow_one, ← map_mul, ← map_mul, hm_split, one_div,
        ← mul_assoc, inv_mul_cancel₀ hprod_ne, one_mul, map_pow]
  have ht3 : algebraMap (PolyR k) (FracR k) r₃ / (algebraMap (PolyR k) (FracR k) (f₁ * f₂)) ^ m₃ *
      (algebraMap (PolyR k) (FracR k) (f₁ * f₂ * f₃)) ^ m =
      algebraMap (PolyR k) (FracR k) (r₃ * (f₁ * f₂) ^ (m - m₃) * f₃ ^ m) := by
    have h12_ne : algebraMap (PolyR k) (FracR k) (f₁ * f₂) ≠ 0 := by
      rw [map_mul]; exact mul_ne_zero hfa hfb
    have hsplit : (algebraMap (PolyR k) (FracR k) (f₁ * f₂)) ^ m =
        (algebraMap (PolyR k) (FracR k) (f₁ * f₂)) ^ m₃ *
          (algebraMap (PolyR k) (FracR k) (f₁ * f₂)) ^ (m - m₃) := by
      rw [← pow_add, Nat.add_sub_cancel' hle3]
    have hnum : (algebraMap (PolyR k) (FracR k) (f₁ * f₂ * f₃)) ^ m =
        (algebraMap (PolyR k) (FracR k) (f₁ * f₂)) ^ m₃ *
          (algebraMap (PolyR k) (FracR k) (f₁ * f₂)) ^ (m - m₃) *
          (algebraMap (PolyR k) (FracR k) f₃) ^ m := by
      rw [map_mul (algebraMap (PolyR k) (FracR k)) (f₁ * f₂) f₃, mul_pow, hsplit]
    rw [hnum]
    field_simp [pow_ne_zero m₃ h12_ne]
    simp only [map_mul, map_pow]
  have ht2 : algebraMap (PolyR k) (FracR k) r₂ / (algebraMap (PolyR k) (FracR k) (f₁ * f₃)) ^ m₂ *
      (algebraMap (PolyR k) (FracR k) (f₁ * f₂ * f₃)) ^ m =
      algebraMap (PolyR k) (FracR k) (r₂ * (f₁ * f₃) ^ (m - m₂) * f₂ ^ m) := by
    have h13_ne : algebraMap (PolyR k) (FracR k) (f₁ * f₃) ≠ 0 := by
      rw [map_mul]; exact mul_ne_zero hfa hfc
    have hre : f₁ * f₂ * f₃ = (f₁ * f₃) * f₂ := by ring
    have hsplit : (algebraMap (PolyR k) (FracR k) (f₁ * f₃)) ^ m =
        (algebraMap (PolyR k) (FracR k) (f₁ * f₃)) ^ m₂ *
          (algebraMap (PolyR k) (FracR k) (f₁ * f₃)) ^ (m - m₂) := by
      rw [← pow_add, Nat.add_sub_cancel' hle2]
    have hnum : (algebraMap (PolyR k) (FracR k) (f₁ * f₂ * f₃)) ^ m =
        (algebraMap (PolyR k) (FracR k) (f₁ * f₃)) ^ m₂ *
          (algebraMap (PolyR k) (FracR k) (f₁ * f₃)) ^ (m - m₂) *
          (algebraMap (PolyR k) (FracR k) f₂) ^ m := by
      rw [hre, map_mul (algebraMap (PolyR k) (FracR k)) (f₁ * f₃) f₂, mul_pow, hsplit]
    rw [hnum]
    field_simp [pow_ne_zero m₂ h13_ne]
    simp only [map_mul, map_pow]
  have ht1 : algebraMap (PolyR k) (FracR k) r₁ / (algebraMap (PolyR k) (FracR k) (f₂ * f₃)) ^ m₁ *
      (algebraMap (PolyR k) (FracR k) (f₁ * f₂ * f₃)) ^ m =
      algebraMap (PolyR k) (FracR k) (r₁ * (f₂ * f₃) ^ (m - m₁) * f₁ ^ m) := by
    have h23_ne : algebraMap (PolyR k) (FracR k) (f₂ * f₃) ≠ 0 := by
      rw [map_mul]; exact mul_ne_zero hfb hfc
    have hre : f₁ * f₂ * f₃ = (f₂ * f₃) * f₁ := by ring
    have hsplit : (algebraMap (PolyR k) (FracR k) (f₂ * f₃)) ^ m =
        (algebraMap (PolyR k) (FracR k) (f₂ * f₃)) ^ m₁ *
          (algebraMap (PolyR k) (FracR k) (f₂ * f₃)) ^ (m - m₁) := by
      rw [← pow_add, Nat.add_sub_cancel' hle1]
    have hnum : (algebraMap (PolyR k) (FracR k) (f₁ * f₂ * f₃)) ^ m =
        (algebraMap (PolyR k) (FracR k) (f₂ * f₃)) ^ m₁ *
          (algebraMap (PolyR k) (FracR k) (f₂ * f₃)) ^ (m - m₁) *
          (algebraMap (PolyR k) (FracR k) f₁) ^ m := by
      rw [hre, map_mul (algebraMap (PolyR k) (FracR k)) (f₂ * f₃) f₁, mul_pow, hsplit]
    rw [hnum]
    field_simp [pow_ne_zero m₁ h23_ne]
    simp only [map_mul, map_pow]
  rw [hlhs, add_mul, add_mul, ht3, ht2, ht1] at hmul
  rw [hmul, map_add, map_add]
  ring

/-! ### Part 2: Binomial splitting and explicit 3-cocycle lift -/

private lemma transA_transB_eq {k : Type} [Field k] (xi yi : PolyR k) {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (x₁ k * yi - xi * y₁ k) ^ (a + b - 1) =
      transA k xi yi a b * (x₁ k) ^ a + transB k xi yi a b * (y₁ k) ^ b := by
  have heq : x₁ k * yi - xi * y₁ k = x₁ k * yi + (-xi) * y₁ k := by ring
  rw [heq, add_pow]
  have hab : a + b - 1 + 1 = a + b := by omega
  rw [hab, ← Finset.sum_range_add_sum_Ico _ (by omega : a ≤ a + b), add_comm]
  congr 1
  · rw [transA, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_Ico] at hj
    rw [mul_pow, mul_pow]
    have hxj : (x₁ k) ^ j = (x₁ k) ^ (j - a) * (x₁ k) ^ a := by
      rw [← pow_add, Nat.sub_add_cancel hj.1]
    rw [hxj]; ring
  · rw [transB, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    rw [mul_pow, mul_pow]
    have hyj : (y₁ k) ^ (a + b - 1 - j) = (y₁ k) ^ (a - 1 - j) * (y₁ k) ^ b := by
      rw [← pow_add]; congr 1; omega
    rw [hyj]; ring

private lemma transDet_1_1 (k : Type) [Field k] : transDet k 1 1 = Δ₂₃ k := by
  have hIco : Finset.Ico 1 (1 + 1) = {1} := by decide
  have hrng : Finset.range 1 = {0} := by decide
  simp only [transDet, transA, transB, hIco, hrng, Finset.sum_singleton, Δ₂₃]
  norm_num
  ring

/-- Explicit 3-cocycle in `Cech5Z3 (genS k)` lifting `[r / (x₁^a y₁^b Δ₂₃^c)]` from `H_I³`
and restricting to `[r * transDet k a b / (Δ₂₃^c Δ₁₂^(a+b-1) Δ₁₃^(a+b-1))]` in `H_J³`. -/
private noncomputable def cechLiftCocycle {k : Type} [Field k] (r : PolyR k)
    {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (_hc : 1 ≤ c) : Cech5Z3 (genS k) := by
  let N := a + b - 1
  let A12 := transA k (x₂ k) (y₂ k) a b
  let B12 := transB k (x₂ k) (y₂ k) a b
  let A13 := transA k (x₃ k) (y₃ k) a b
  let B13 := transB k (x₃ k) (y₃ k) a b
  let ι := algebraMap (PolyR k) (FracR k)
  let fn : Idx3 → FracR k := fun p =>
    if p.1 = (0, 1, 2) then
      ι r / (ι (x₁ k) ^ a * ι (y₁ k) ^ b * ι (Δ₂₃ k) ^ c)
    else if p.1 = (0, 2, 3) then
      -(ι (r * B12) / (ι (x₁ k) ^ a * ι (Δ₂₃ k) ^ c * ι (Δ₁₂ k) ^ N))
    else if p.1 = (1, 2, 3) then
      ι (r * A12) / (ι (y₁ k) ^ b * ι (Δ₂₃ k) ^ c * ι (Δ₁₂ k) ^ N)
    else if p.1 = (0, 2, 4) then
      -(ι (r * B13) / (ι (x₁ k) ^ a * ι (Δ₂₃ k) ^ c * ι (Δ₁₃ k) ^ N))
    else if p.1 = (1, 2, 4) then
      ι (r * A13) / (ι (y₁ k) ^ b * ι (Δ₂₃ k) ^ c * ι (Δ₁₃ k) ^ N)
    else if p.1 = (2, 3, 4) then
      ι (r * transDet k a b) / (ι (Δ₂₃ k) ^ c * ι (Δ₁₂ k) ^ N * ι (Δ₁₃ k) ^ N)
    else 0
  refine ⟨fn, ?_, ?_⟩
  · intro p
    rcases p with ⟨⟨i, j, l⟩, hij, hjl⟩
    have h3 : (i = 0 ∧ j = 1 ∧ l = 2) ∨ (i = 0 ∧ j = 1 ∧ l = 3) ∨ (i = 0 ∧ j = 1 ∧ l = 4) ∨
        (i = 0 ∧ j = 2 ∧ l = 3) ∨ (i = 0 ∧ j = 2 ∧ l = 4) ∨ (i = 0 ∧ j = 3 ∧ l = 4) ∨
        (i = 1 ∧ j = 2 ∧ l = 3) ∨ (i = 1 ∧ j = 2 ∧ l = 4) ∨ (i = 1 ∧ j = 3 ∧ l = 4) ∨
        (i = 2 ∧ j = 3 ∧ l = 4) := by
      revert i j l hij hjl; decide
    rcases h3 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · simpa [fn, genS] using mem_locSub_three (x₁_ne_zero k) (y₁_ne_zero k) (Δ₂₃_ne_zero k) r a b c
    · simp [fn]
    · simp [fn]
    · simpa [fn, genS] using Submodule.neg_mem _
        (mem_locSub_three (x₁_ne_zero k) (Δ₂₃_ne_zero k) (Δ₁₂_ne_zero k) (r * B12) a c N)
    · simpa [fn, genS] using Submodule.neg_mem _
        (mem_locSub_three (x₁_ne_zero k) (Δ₂₃_ne_zero k) (Δ₁₃_ne_zero k) (r * B13) a c N)
    · simp [fn]
    · simpa [fn, genS] using mem_locSub_three (y₁_ne_zero k) (Δ₂₃_ne_zero k) (Δ₁₂_ne_zero k) (r * A12) b c N
    · simpa [fn, genS] using mem_locSub_three (y₁_ne_zero k) (Δ₂₃_ne_zero k) (Δ₁₃_ne_zero k) (r * A13) b c N
    · simp [fn]
    · simpa [fn, genS] using mem_locSub_three (Δ₂₃_ne_zero k) (Δ₁₂_ne_zero k) (Δ₁₃_ne_zero k)
        (r * transDet k a b) c N N
  · intro i j l m hij hjl hlm
    have hx1 : ι (x₁ k) ≠ 0 := algMap_ne_zero (x₁_ne_zero k)
    have hy1 : ι (y₁ k) ≠ 0 := algMap_ne_zero (y₁_ne_zero k)
    have hd23 : ι (Δ₂₃ k) ≠ 0 := algMap_ne_zero (Δ₂₃_ne_zero k)
    have hd12 : ι (Δ₁₂ k) ≠ 0 := algMap_ne_zero (Δ₁₂_ne_zero k)
    have hd13 : ι (Δ₁₃ k) ≠ 0 := algMap_ne_zero (Δ₁₃_ne_zero k)
    have h12 : ι (Δ₁₂ k) ^ N = ι A12 * ι (x₁ k) ^ a + ι B12 * ι (y₁ k) ^ b := by
      have h := congrArg ι (transA_transB_eq (x₂ k) (y₂ k) ha hb)
      simpa [Δ₁₂, N, A12, B12, ι] using h
    have h13 : ι (Δ₁₃ k) ^ N = ι A13 * ι (x₁ k) ^ a + ι B13 * ι (y₁ k) ^ b := by
      have h := congrArg ι (transA_transB_eq (x₃ k) (y₃ k) ha hb)
      simpa [Δ₁₃, N, A13, B13, ι] using h
    have hdet : ι (transDet k a b) = ι A12 * ι B13 - ι B12 * ι A13 := by
      simp [transDet, A12, B12, A13, B13, ι]
    have h4 : (i = 0 ∧ j = 1 ∧ l = 2 ∧ m = 3) ∨ (i = 0 ∧ j = 1 ∧ l = 2 ∧ m = 4) ∨
        (i = 0 ∧ j = 1 ∧ l = 3 ∧ m = 4) ∨ (i = 0 ∧ j = 2 ∧ l = 3 ∧ m = 4) ∨
        (i = 1 ∧ j = 2 ∧ l = 3 ∧ m = 4) := by
      revert i j l m hij hjl hlm; decide
    rcases h4 with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · simp only [fn, Prod.mk.injEq, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte,
        add_zero, sub_neg_eq_add]
      field_simp [pow_ne_zero a hx1, pow_ne_zero b hy1, pow_ne_zero c hd23, pow_ne_zero N hd12]
      simp only [map_mul, h12]; ring
    · simp only [fn, Prod.mk.injEq, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte,
        add_zero, sub_neg_eq_add]
      field_simp [pow_ne_zero a hx1, pow_ne_zero b hy1, pow_ne_zero c hd23, pow_ne_zero N hd13]
      simp only [map_mul, h13]; ring
    · simp [fn]
    · simp only [fn, Prod.mk.injEq, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte,
        sub_zero, sub_neg_eq_add]
      field_simp [pow_ne_zero a hx1, pow_ne_zero c hd23, pow_ne_zero N hd12, pow_ne_zero N hd13]
      simp only [map_mul, hdet, h12, h13]; ring
    · simp only [fn, Prod.mk.injEq, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte,
        sub_zero]
      field_simp [pow_ne_zero b hy1, pow_ne_zero c hd23, pow_ne_zero N hd12, pow_ne_zero N hd13]
      simp only [map_mul, hdet, h12, h13]; ring

private lemma cechPiI_lift {k : Type} [Field k] (r : PolyR k)
    {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    cechPiI k (Submodule.Quotient.mk (cechLiftCocycle r ha hb hc)) =
      cech3Class (x₁ k) (y₁ k) (Δ₂₃ k) r a b c := by
  rw [cech3Class_eq_mk (x₁_ne_zero k) (y₁_ne_zero k) (Δ₂₃_ne_zero k)]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (by simp [cechLiftCocycle]))

private lemma cechPiJ_lift {k : Type} [Field k] (r : PolyR k)
    {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    cechPiJ k (Submodule.Quotient.mk (cechLiftCocycle r ha hb hc)) =
      cech3Class (Δ₂₃ k) (Δ₁₂ k) (Δ₁₃ k) (r * transDet k a b) c (a + b - 1) (a + b - 1) := by
  rw [cech3Class_eq_mk (Δ₂₃_ne_zero k) (Δ₁₂_ne_zero k) (Δ₁₃_ne_zero k)]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (by simp [cechLiftCocycle]))

private lemma cechPiI_surjective (k : Type) [Field k] : Function.Surjective (cechPiI k) := by
  intro y
  obtain ⟨⟨z, r, m, rfl⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  by_cases hm : m = 0
  · subst hm
    refine ⟨0, ?_⟩
    rw [map_zero]
    symm
    refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
    change algebraMap (PolyR k) (FracR k) r / 1 ∈
      locSub (x₁ k * y₁ k) ⊔ locSub (x₁ k * Δ₂₃ k) ⊔ locSub (y₁ k * Δ₂₃ k)
    exact Submodule.mem_sup_left (Submodule.mem_sup_left ⟨r, 0, by simp⟩)
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
    refine ⟨Submodule.Quotient.mk (cechLiftCocycle r hm1 hm1 hm1), ?_⟩
    rw [cechPiI_lift, cech3Class_eq_mk (x₁_ne_zero k) (y₁_ne_zero k) (Δ₂₃_ne_zero k)]
    congr 1; apply Subtype.ext
    simp [map_mul, mul_pow]

/-! ### Part 3: Injectivity of `cechPiI` (explicit 4-stage coboundary) -/

private lemma idx2_cases (i j : Fin 5) (hij : i < j) :
    (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨ (i = 0 ∧ j = 4) ∨
    (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 1 ∧ j = 4) ∨
    (i = 2 ∧ j = 3) ∨ (i = 2 ∧ j = 4) ∨ (i = 3 ∧ j = 4) := by
  revert i j hij; decide

private lemma idx3_cases (i j l : Fin 5) (hij : i < j) (hjl : j < l) :
    (i = 0 ∧ j = 1 ∧ l = 2) ∨ (i = 0 ∧ j = 1 ∧ l = 3) ∨ (i = 0 ∧ j = 1 ∧ l = 4) ∨
    (i = 0 ∧ j = 2 ∧ l = 3) ∨ (i = 0 ∧ j = 2 ∧ l = 4) ∨ (i = 0 ∧ j = 3 ∧ l = 4) ∨
    (i = 1 ∧ j = 2 ∧ l = 3) ∨ (i = 1 ∧ j = 2 ∧ l = 4) ∨ (i = 1 ∧ j = 3 ∧ l = 4) ∨
    (i = 2 ∧ j = 3 ∧ l = 4) := by
  revert i j l hij hjl; decide

private lemma locSub_pow_lift {k : Type} [Field k] {f g : PolyR k} {z : FracR k} {a b : ℕ}
    (hab : a ≤ b) (hz : (algebraMap (PolyR k) (FracR k) f) ^ a * z ∈ locSub g) :
    (algebraMap (PolyR k) (FracR k) f) ^ b * z ∈ locSub g := by
  have hre : (algebraMap (PolyR k) (FracR k) f) ^ b * z =
      (f ^ (b - a)) • ((algebraMap (PolyR k) (FracR k) f) ^ a * z) := by
    rw [Algebra.smul_def, map_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hab]
  rw [hre]; exact (locSub g).smul_mem _ hz

private lemma cechPiI_stage1 {k : Type} [Field k] (α : Cech5Z3 (genS k))
    (hα0 : Submodule.Quotient.mk
      ⟨α.1 ⟨(0, 1, 2), by decide, by decide⟩, α.2.1 ⟨(0, 1, 2), by decide, by decide⟩⟩ =
      (0 : CechH3 (x₁ k) (y₁ k) (Δ₂₃ k))) :
    ∃ η₀ : Cech5C2 (genS k), (α - cech5d2S k η₀).1 ⟨(0, 1, 2), by decide, by decide⟩ = 0 := by
  have hmem0 := (Submodule.Quotient.mk_eq_zero _).mp hα0
  change α.1 ⟨(0, 1, 2), by decide, by decide⟩ ∈
    locSub (x₁ k * y₁ k) ⊔ locSub (x₁ k * Δ₂₃ k) ⊔ locSub (y₁ k * Δ₂₃ k) at hmem0
  rw [Submodule.mem_sup] at hmem0
  rcases hmem0 with ⟨u012, hu012, u12, hu12, hsum0⟩
  rw [Submodule.mem_sup] at hu012
  rcases hu012 with ⟨u01, hu01, u02, hu02, rfl⟩
  let η₀ : Cech5C2 (genS k) :=
    ⟨fun p =>
      if p.1 = (0, 1) then u01
      else if p.1 = (0, 2) then -u02
      else if p.1 = (1, 2) then u12
      else 0, by
      rintro ⟨⟨i, j⟩, hij⟩
      rcases idx2_cases i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simpa [genS] using hu01
      · simpa [genS] using (locSub _).neg_mem hu02
      · simp
      · simp
      · simpa [genS] using hu12
      · simp
      · simp
      · simp
      · simp
      · simp⟩
  refine ⟨η₀, ?_⟩
  change α.1 ⟨(0, 1, 2), by decide, by decide⟩ -
    (η₀.1 ⟨(1, 2), by decide⟩ - η₀.1 ⟨(0, 2), by decide⟩ + η₀.1 ⟨(0, 1), by decide⟩) = 0
  simp only [η₀, Prod.mk.injEq, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte,
    sub_neg_eq_add]
  linear_combination -hsum0

private lemma cechPiI_stage2 {k : Type} [Field k] (α₁ : Cech5Z3 (genS k))
    (hα₁_012 : α₁.1 ⟨(0, 1, 2), by decide, by decide⟩ = 0) :
    ∃ η₁ : Cech5C2 (genS k),
      (α₁ - cech5d2S k η₁).1 ⟨(0, 1, 2), by decide, by decide⟩ = 0 ∧
      (α₁ - cech5d2S k η₁).1 ⟨(0, 1, 3), by decide, by decide⟩ = 0 ∧
      (α₁ - cech5d2S k η₁).1 ⟨(0, 2, 3), by decide, by decide⟩ = 0 ∧
      (α₁ - cech5d2S k η₁).1 ⟨(1, 2, 3), by decide, by decide⟩ = 0 := by
  have hc013_x := locSub_clear_factor (x₁_ne_zero k)
    (show α₁.1 ⟨(0, 1, 3), by decide, by decide⟩ ∈ locSub (x₁ k * (y₁ k * Δ₁₂ k)) by
      have := α₁.2.1 ⟨(0, 1, 3), by decide, by decide⟩
      simpa [genS, mul_assoc] using this)
  have hc013_y := locSub_clear_factor (y₁_ne_zero k)
    (show α₁.1 ⟨(0, 1, 3), by decide, by decide⟩ ∈ locSub (y₁ k * (x₁ k * Δ₁₂ k)) by
      have := α₁.2.1 ⟨(0, 1, 3), by decide, by decide⟩
      simpa [genS, mul_assoc, mul_left_comm, mul_comm] using this)
  have hc023_x := locSub_clear_factor (x₁_ne_zero k)
    (show α₁.1 ⟨(0, 2, 3), by decide, by decide⟩ ∈ locSub (x₁ k * (Δ₂₃ k * Δ₁₂ k)) by
      have := α₁.2.1 ⟨(0, 2, 3), by decide, by decide⟩
      simpa [genS, mul_assoc] using this)
  have hc123_y := locSub_clear_factor (y₁_ne_zero k)
    (show α₁.1 ⟨(1, 2, 3), by decide, by decide⟩ ∈ locSub (y₁ k * (Δ₂₃ k * Δ₁₂ k)) by
      have := α₁.2.1 ⟨(1, 2, 3), by decide, by decide⟩
      simpa [genS, mul_assoc] using this)
  rcases hc013_x with ⟨n1, hn1, h013x⟩
  rcases hc013_y with ⟨n2, hn2, h013y⟩
  rcases hc023_x with ⟨n3, hn3, h023x⟩
  rcases hc123_y with ⟨n4, hn4, h123y⟩
  let N := max n1 (max n2 (max n3 n4))
  have hN1 : 1 ≤ N := le_trans hn1 (le_max_left _ _)
  let ι := algebraMap (PolyR k) (FracR k)
  let p0 : FracR k := ι (transA k (x₂ k) (y₂ k) N N * (x₁ k) ^ N) / ι (Δ₁₂ k) ^ (N + N - 1)
  let p1 : FracR k := ι (transB k (x₂ k) (y₂ k) N N * (y₁ k) ^ N) / ι (Δ₁₂ k) ^ (N + N - 1)
  have hp_sum : p0 + p1 = 1 := by
    have hd : ι (Δ₁₂ k) ^ (N + N - 1) ≠ 0 := pow_ne_zero _ (algMap_ne_zero (Δ₁₂_ne_zero k))
    have hsp := congrArg ι (transA_transB_eq (x₂ k) (y₂ k) hN1 hN1)
    simp only [p0, p1, ← add_div, ← map_add]
    rw [div_eq_one_iff_eq hd, ← map_pow]
    exact hsp.symm
  have hp0_mul : ∀ {g : PolyR k} (hg : g ≠ 0) {z : FracR k},
      ι (x₁ k) ^ N * z ∈ locSub (g * Δ₁₂ k) → p0 * z ∈ locSub (g * Δ₁₂ k) := by
    intro g hg z hz
    have hre : p0 * z =
        (ι (transA k (x₂ k) (y₂ k) N N) / ι (Δ₁₂ k) ^ (N + N - 1)) * (ι (x₁ k) ^ N * z) := by
      simp only [p0, map_mul, map_pow]; ring
    rw [hre]
    exact locSub_mul (locSub_mono_mul_left hg ⟨transA k (x₂ k) (y₂ k) N N, N + N - 1, rfl⟩) hz
  have hp1_mul : ∀ {g : PolyR k} (hg : g ≠ 0) {z : FracR k},
      ι (y₁ k) ^ N * z ∈ locSub (g * Δ₁₂ k) → p1 * z ∈ locSub (g * Δ₁₂ k) := by
    intro g hg z hz
    have hre : p1 * z =
        (ι (transB k (x₂ k) (y₂ k) N N) / ι (Δ₁₂ k) ^ (N + N - 1)) * (ι (y₁ k) ^ N * z) := by
      simp only [p1, map_mul, map_pow]; ring
    rw [hre]
    exact locSub_mul (locSub_mono_mul_left hg ⟨transB k (x₂ k) (y₂ k) N N, N + N - 1, rfl⟩) hz
  let η₁ : Cech5C2 (genS k) :=
    ⟨fun p =>
      if p.1 = (0, 3) then -(p1 * α₁.1 ⟨(0, 1, 3), by decide, by decide⟩)
      else if p.1 = (1, 3) then p0 * α₁.1 ⟨(0, 1, 3), by decide, by decide⟩
      else if p.1 = (2, 3) then
        p0 * α₁.1 ⟨(0, 2, 3), by decide, by decide⟩ + p1 * α₁.1 ⟨(1, 2, 3), by decide, by decide⟩
      else 0, by
      rintro ⟨⟨i, j⟩, hij⟩
      rcases idx2_cases i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp
      · simp
      · simpa [genS] using Submodule.neg_mem _ (hp1_mul (x₁_ne_zero k)
          (locSub_pow_lift (le_trans (le_max_left _ _) (le_max_right _ _)) h013y))
      · simp
      · simp
      · simpa [genS] using hp0_mul (y₁_ne_zero k) (locSub_pow_lift (le_max_left _ _) h013x)
      · simp
      · simpa [genS] using Submodule.add_mem _
          (hp0_mul (Δ₂₃_ne_zero k)
            (locSub_pow_lift (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) h023x))
          (hp1_mul (Δ₂₃_ne_zero k)
            (locSub_pow_lift (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) h123y))
      · simp
      · simp⟩
  have hcoc1 : α₁.1 ⟨(1, 2, 3), by decide, by decide⟩ - α₁.1 ⟨(0, 2, 3), by decide, by decide⟩ +
      α₁.1 ⟨(0, 1, 3), by decide, by decide⟩ - α₁.1 ⟨(0, 1, 2), by decide, by decide⟩ = 0 :=
    α₁.2.2 0 1 2 3 (by decide) (by decide) (by decide)
  refine ⟨η₁, ?_, ?_, ?_, ?_⟩
  · change α₁.1 ⟨(0, 1, 2), by decide, by decide⟩ -
      (η₁.1 ⟨(1, 2), by decide⟩ - η₁.1 ⟨(0, 2), by decide⟩ + η₁.1 ⟨(0, 1), by decide⟩) = 0
    simp [η₁, hα₁_012]
  · change α₁.1 ⟨(0, 1, 3), by decide, by decide⟩ -
      (η₁.1 ⟨(1, 3), by decide⟩ - η₁.1 ⟨(0, 3), by decide⟩ + η₁.1 ⟨(0, 1), by decide⟩) = 0
    simp only [η₁, Prod.mk.injEq, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte,
      sub_neg_eq_add, add_zero]
    linear_combination -α₁.1 ⟨(0, 1, 3), by decide, by decide⟩ * hp_sum
  · change α₁.1 ⟨(0, 2, 3), by decide, by decide⟩ -
      (η₁.1 ⟨(2, 3), by decide⟩ - η₁.1 ⟨(0, 3), by decide⟩ + η₁.1 ⟨(0, 2), by decide⟩) = 0
    simp only [η₁, Prod.mk.injEq, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte,
      sub_neg_eq_add, add_zero]
    linear_combination -α₁.1 ⟨(0, 2, 3), by decide, by decide⟩ * hp_sum - p1 * hcoc1 - p1 * hα₁_012
  · change α₁.1 ⟨(1, 2, 3), by decide, by decide⟩ -
      (η₁.1 ⟨(2, 3), by decide⟩ - η₁.1 ⟨(1, 3), by decide⟩ + η₁.1 ⟨(1, 2), by decide⟩) = 0
    simp only [η₁, Prod.mk.injEq, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte, add_zero]
    linear_combination -α₁.1 ⟨(1, 2, 3), by decide, by decide⟩ * hp_sum + p0 * hcoc1 + p0 * hα₁_012

private lemma cechPiI_stage3 {k : Type} [Field k] (α₂ : Cech5Z3 (genS k))
    (hα₂_012 : α₂.1 ⟨(0, 1, 2), by decide, by decide⟩ = 0)
    (hα₂_013 : α₂.1 ⟨(0, 1, 3), by decide, by decide⟩ = 0)
    (hα₂_023 : α₂.1 ⟨(0, 2, 3), by decide, by decide⟩ = 0)
    (hα₂_123 : α₂.1 ⟨(1, 2, 3), by decide, by decide⟩ = 0) :
    ∃ η₂ : Cech5C2 (genS k),
      (α₂ - cech5d2S k η₂).1 ⟨(0, 1, 2), by decide, by decide⟩ = 0 ∧
      (α₂ - cech5d2S k η₂).1 ⟨(0, 1, 3), by decide, by decide⟩ = 0 ∧
      (α₂ - cech5d2S k η₂).1 ⟨(0, 2, 3), by decide, by decide⟩ = 0 ∧
      (α₂ - cech5d2S k η₂).1 ⟨(1, 2, 3), by decide, by decide⟩ = 0 ∧
      (α₂ - cech5d2S k η₂).1 ⟨(0, 1, 4), by decide, by decide⟩ = 0 ∧
      (α₂ - cech5d2S k η₂).1 ⟨(0, 2, 4), by decide, by decide⟩ = 0 ∧
      (α₂ - cech5d2S k η₂).1 ⟨(1, 2, 4), by decide, by decide⟩ = 0 := by
  have hc014_x := locSub_clear_factor (x₁_ne_zero k)
    (show α₂.1 ⟨(0, 1, 4), by decide, by decide⟩ ∈ locSub (x₁ k * (y₁ k * Δ₁₃ k)) by
      have := α₂.2.1 ⟨(0, 1, 4), by decide, by decide⟩
      simpa [genS, mul_assoc] using this)
  have hc014_y := locSub_clear_factor (y₁_ne_zero k)
    (show α₂.1 ⟨(0, 1, 4), by decide, by decide⟩ ∈ locSub (y₁ k * (x₁ k * Δ₁₃ k)) by
      have := α₂.2.1 ⟨(0, 1, 4), by decide, by decide⟩
      simpa [genS, mul_assoc, mul_left_comm, mul_comm] using this)
  have hc024_x := locSub_clear_factor (x₁_ne_zero k)
    (show α₂.1 ⟨(0, 2, 4), by decide, by decide⟩ ∈ locSub (x₁ k * (Δ₂₃ k * Δ₁₃ k)) by
      have := α₂.2.1 ⟨(0, 2, 4), by decide, by decide⟩
      simpa [genS, mul_assoc] using this)
  have hc124_y := locSub_clear_factor (y₁_ne_zero k)
    (show α₂.1 ⟨(1, 2, 4), by decide, by decide⟩ ∈ locSub (y₁ k * (Δ₂₃ k * Δ₁₃ k)) by
      have := α₂.2.1 ⟨(1, 2, 4), by decide, by decide⟩
      simpa [genS, mul_assoc] using this)
  rcases hc014_x with ⟨m1, hm1, h014x⟩
  rcases hc014_y with ⟨m2, hm2, h014y⟩
  rcases hc024_x with ⟨m3, hm3, h024x⟩
  rcases hc124_y with ⟨m4, hm4, h124y⟩
  let M := max m1 (max m2 (max m3 m4))
  have hM1 : 1 ≤ M := le_trans hm1 (le_max_left _ _)
  let ι := algebraMap (PolyR k) (FracR k)
  let q0 : FracR k := ι (transA k (x₃ k) (y₃ k) M M * (x₁ k) ^ M) / ι (Δ₁₃ k) ^ (M + M - 1)
  let q1 : FracR k := ι (transB k (x₃ k) (y₃ k) M M * (y₁ k) ^ M) / ι (Δ₁₃ k) ^ (M + M - 1)
  have hq_sum : q0 + q1 = 1 := by
    have hd : ι (Δ₁₃ k) ^ (M + M - 1) ≠ 0 := pow_ne_zero _ (algMap_ne_zero (Δ₁₃_ne_zero k))
    have hsp := congrArg ι (transA_transB_eq (x₃ k) (y₃ k) hM1 hM1)
    simp only [q0, q1, ← add_div, ← map_add]
    rw [div_eq_one_iff_eq hd, ← map_pow]
    exact hsp.symm
  have hq0_mul : ∀ {g : PolyR k} (hg : g ≠ 0) {z : FracR k},
      ι (x₁ k) ^ M * z ∈ locSub (g * Δ₁₃ k) → q0 * z ∈ locSub (g * Δ₁₃ k) := by
    intro g hg z hz
    have hre : q0 * z =
        (ι (transA k (x₃ k) (y₃ k) M M) / ι (Δ₁₃ k) ^ (M + M - 1)) * (ι (x₁ k) ^ M * z) := by
      simp only [q0, map_mul, map_pow]; ring
    rw [hre]
    exact locSub_mul (locSub_mono_mul_left hg ⟨transA k (x₃ k) (y₃ k) M M, M + M - 1, rfl⟩) hz
  have hq1_mul : ∀ {g : PolyR k} (hg : g ≠ 0) {z : FracR k},
      ι (y₁ k) ^ M * z ∈ locSub (g * Δ₁₃ k) → q1 * z ∈ locSub (g * Δ₁₃ k) := by
    intro g hg z hz
    have hre : q1 * z =
        (ι (transB k (x₃ k) (y₃ k) M M) / ι (Δ₁₃ k) ^ (M + M - 1)) * (ι (y₁ k) ^ M * z) := by
      simp only [q1, map_mul, map_pow]; ring
    rw [hre]
    exact locSub_mul (locSub_mono_mul_left hg ⟨transB k (x₃ k) (y₃ k) M M, M + M - 1, rfl⟩) hz
  let η₂ : Cech5C2 (genS k) :=
    ⟨fun p =>
      if p.1 = (0, 4) then -(q1 * α₂.1 ⟨(0, 1, 4), by decide, by decide⟩)
      else if p.1 = (1, 4) then q0 * α₂.1 ⟨(0, 1, 4), by decide, by decide⟩
      else if p.1 = (2, 4) then
        q0 * α₂.1 ⟨(0, 2, 4), by decide, by decide⟩ + q1 * α₂.1 ⟨(1, 2, 4), by decide, by decide⟩
      else 0, by
      rintro ⟨⟨i, j⟩, hij⟩
      rcases idx2_cases i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp
      · simp
      · simp
      · simpa [genS] using Submodule.neg_mem _ (hq1_mul (x₁_ne_zero k)
          (locSub_pow_lift (le_trans (le_max_left _ _) (le_max_right _ _)) h014y))
      · simp
      · simp
      · simpa [genS] using hq0_mul (y₁_ne_zero k) (locSub_pow_lift (le_max_left _ _) h014x)
      · simp
      · simpa [genS] using Submodule.add_mem _
          (hq0_mul (Δ₂₃_ne_zero k)
            (locSub_pow_lift (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) h024x))
          (hq1_mul (Δ₂₃_ne_zero k)
            (locSub_pow_lift (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) h124y))
      · simp⟩
  have hcoc2 : α₂.1 ⟨(1, 2, 4), by decide, by decide⟩ - α₂.1 ⟨(0, 2, 4), by decide, by decide⟩ +
      α₂.1 ⟨(0, 1, 4), by decide, by decide⟩ - α₂.1 ⟨(0, 1, 2), by decide, by decide⟩ = 0 :=
    α₂.2.2 0 1 2 4 (by decide) (by decide) (by decide)
  refine ⟨η₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change α₂.1 _ - (η₂.1 ⟨(1, 2), by decide⟩ - η₂.1 ⟨(0, 2), by decide⟩ + η₂.1 ⟨(0, 1), by decide⟩) = 0
    simp [η₂, hα₂_012]
  · change α₂.1 _ - (η₂.1 ⟨(1, 3), by decide⟩ - η₂.1 ⟨(0, 3), by decide⟩ + η₂.1 ⟨(0, 1), by decide⟩) = 0
    simp [η₂, hα₂_013]
  · change α₂.1 _ - (η₂.1 ⟨(2, 3), by decide⟩ - η₂.1 ⟨(0, 3), by decide⟩ + η₂.1 ⟨(0, 2), by decide⟩) = 0
    simp [η₂, hα₂_023]
  · change α₂.1 _ - (η₂.1 ⟨(2, 3), by decide⟩ - η₂.1 ⟨(1, 3), by decide⟩ + η₂.1 ⟨(1, 2), by decide⟩) = 0
    simp [η₂, hα₂_123]
  · change α₂.1 _ - (η₂.1 ⟨(1, 4), by decide⟩ - η₂.1 ⟨(0, 4), by decide⟩ + η₂.1 ⟨(0, 1), by decide⟩) = 0
    simp only [η₂, Prod.mk.injEq, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte,
      sub_neg_eq_add, add_zero]
    linear_combination -α₂.1 ⟨(0, 1, 4), by decide, by decide⟩ * hq_sum
  · change α₂.1 _ - (η₂.1 ⟨(2, 4), by decide⟩ - η₂.1 ⟨(0, 4), by decide⟩ + η₂.1 ⟨(0, 2), by decide⟩) = 0
    simp only [η₂, Prod.mk.injEq, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte,
      sub_neg_eq_add, add_zero]
    linear_combination -α₂.1 ⟨(0, 2, 4), by decide, by decide⟩ * hq_sum - q1 * hcoc2 - q1 * hα₂_012
  · change α₂.1 _ - (η₂.1 ⟨(2, 4), by decide⟩ - η₂.1 ⟨(1, 4), by decide⟩ + η₂.1 ⟨(1, 2), by decide⟩) = 0
    simp only [η₂, Prod.mk.injEq, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte, add_zero]
    linear_combination -α₂.1 ⟨(1, 2, 4), by decide, by decide⟩ * hq_sum + q0 * hcoc2 + q0 * hα₂_012

private lemma cechPiI_stage4 {k : Type} [Field k] (α₃ : Cech5Z3 (genS k))
    (hα₃_012 : α₃.1 ⟨(0, 1, 2), by decide, by decide⟩ = 0)
    (hα₃_013 : α₃.1 ⟨(0, 1, 3), by decide, by decide⟩ = 0)
    (hα₃_023 : α₃.1 ⟨(0, 2, 3), by decide, by decide⟩ = 0)
    (hα₃_123 : α₃.1 ⟨(1, 2, 3), by decide, by decide⟩ = 0)
    (hα₃_014 : α₃.1 ⟨(0, 1, 4), by decide, by decide⟩ = 0)
    (hα₃_024 : α₃.1 ⟨(0, 2, 4), by decide, by decide⟩ = 0)
    (hα₃_124 : α₃.1 ⟨(1, 2, 4), by decide, by decide⟩ = 0) :
    ∃ η₃ : Cech5C2 (genS k), cech5d2S k η₃ = α₃ := by
  have heq01 : α₃.1 ⟨(1, 3, 4), by decide, by decide⟩ = α₃.1 ⟨(0, 3, 4), by decide, by decide⟩ := by
    have h := α₃.2.2 0 1 3 4 (by decide) (by decide) (by decide)
    rw [hα₃_014, hα₃_013] at h; linear_combination h
  have heq02 : α₃.1 ⟨(2, 3, 4), by decide, by decide⟩ = α₃.1 ⟨(0, 3, 4), by decide, by decide⟩ := by
    have h := α₃.2.2 0 2 3 4 (by decide) (by decide) (by decide)
    rw [hα₃_024, hα₃_023] at h; linear_combination h
  have hc034_x := locSub_clear_factor (x₁_ne_zero k)
    (show α₃.1 ⟨(0, 3, 4), by decide, by decide⟩ ∈ locSub (x₁ k * (Δ₁₂ k * Δ₁₃ k)) by
      have := α₃.2.1 ⟨(0, 3, 4), by decide, by decide⟩
      simpa [genS, mul_assoc] using this)
  have hc134_y := locSub_clear_factor (y₁_ne_zero k)
    (show α₃.1 ⟨(1, 3, 4), by decide, by decide⟩ ∈ locSub (y₁ k * (Δ₁₂ k * Δ₁₃ k)) by
      have := α₃.2.1 ⟨(1, 3, 4), by decide, by decide⟩
      simpa [genS, mul_assoc] using this)
  rcases hc034_x with ⟨l1, hl1, h034x⟩
  rcases hc134_y with ⟨l2, hl2, h134y⟩
  let L := max l1 l2
  have hL1 : 1 ≤ L := le_trans hl1 (le_max_left _ _)
  let ι := algebraMap (PolyR k) (FracR k)
  let r0 : FracR k := ι (transA k (x₂ k) (y₂ k) L L * (x₁ k) ^ L) / ι (Δ₁₂ k) ^ (L + L - 1)
  let r1 : FracR k := ι (transB k (x₂ k) (y₂ k) L L * (y₁ k) ^ L) / ι (Δ₁₂ k) ^ (L + L - 1)
  have hr_sum : r0 + r1 = 1 := by
    have hd : ι (Δ₁₂ k) ^ (L + L - 1) ≠ 0 := pow_ne_zero _ (algMap_ne_zero (Δ₁₂_ne_zero k))
    have hsp := congrArg ι (transA_transB_eq (x₂ k) (y₂ k) hL1 hL1)
    simp only [r0, r1, ← add_div, ← map_add]
    rw [div_eq_one_iff_eq hd, ← map_pow]
    exact hsp.symm
  have hr_mem : r0 * α₃.1 ⟨(0, 3, 4), by decide, by decide⟩ +
      r1 * α₃.1 ⟨(1, 3, 4), by decide, by decide⟩ ∈ locSub (Δ₁₂ k * Δ₁₃ k) := by
    apply (locSub _).add_mem
    · have hre : r0 * α₃.1 ⟨(0, 3, 4), by decide, by decide⟩ =
          (ι (transA k (x₂ k) (y₂ k) L L) / ι (Δ₁₂ k) ^ (L + L - 1)) *
          (ι (x₁ k) ^ L * α₃.1 ⟨(0, 3, 4), by decide, by decide⟩) := by
        simp only [r0, map_mul, map_pow]; ring
      rw [hre]
      exact locSub_mul
        (locSub_mono_mul_right (Δ₁₃_ne_zero k) ⟨transA k (x₂ k) (y₂ k) L L, L + L - 1, rfl⟩)
        (locSub_pow_lift (le_max_left _ _) h034x)
    · have hre : r1 * α₃.1 ⟨(1, 3, 4), by decide, by decide⟩ =
          (ι (transB k (x₂ k) (y₂ k) L L) / ι (Δ₁₂ k) ^ (L + L - 1)) *
          (ι (y₁ k) ^ L * α₃.1 ⟨(1, 3, 4), by decide, by decide⟩) := by
        simp only [r1, map_mul, map_pow]; ring
      rw [hre]
      exact locSub_mul
        (locSub_mono_mul_right (Δ₁₃_ne_zero k) ⟨transB k (x₂ k) (y₂ k) L L, L + L - 1, rfl⟩)
        (locSub_pow_lift (le_max_right _ _) h134y)
  let η₃ : Cech5C2 (genS k) :=
    ⟨fun p =>
      if p.1 = (3, 4) then
        r0 * α₃.1 ⟨(0, 3, 4), by decide, by decide⟩ + r1 * α₃.1 ⟨(1, 3, 4), by decide, by decide⟩
      else 0, by
      rintro ⟨⟨i, j⟩, hij⟩
      rcases idx2_cases i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp
      · simp
      · simp
      · simp
      · simp
      · simp
      · simp
      · simp
      · simp
      · simpa [genS] using hr_mem⟩
  refine ⟨η₃, ?_⟩
  apply Subtype.ext; funext p
  rcases p with ⟨⟨i, j, l⟩, hij, hjl⟩
  have h34 : r0 * α₃.1 ⟨(0, 3, 4), by decide, by decide⟩ +
      r1 * α₃.1 ⟨(1, 3, 4), by decide, by decide⟩ = α₃.1 ⟨(0, 3, 4), by decide, by decide⟩ := by
    rw [heq01]; linear_combination α₃.1 ⟨(0, 3, 4), by decide, by decide⟩ * hr_sum
  rcases idx3_cases i j l hij hjl with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · change η₃.1 _ - η₃.1 _ + η₃.1 _ = α₃.1 _; simp [η₃, hα₃_012]
  · change η₃.1 _ - η₃.1 _ + η₃.1 _ = α₃.1 _; simp [η₃, hα₃_013]
  · change η₃.1 _ - η₃.1 _ + η₃.1 _ = α₃.1 _; simp [η₃, hα₃_014]
  · change η₃.1 _ - η₃.1 _ + η₃.1 _ = α₃.1 _; simp [η₃, hα₃_023]
  · change η₃.1 _ - η₃.1 _ + η₃.1 _ = α₃.1 _; simp [η₃, hα₃_024]
  · change η₃.1 _ - η₃.1 _ + η₃.1 _ = α₃.1 _; simpa [η₃] using h34
  · change η₃.1 _ - η₃.1 _ + η₃.1 _ = α₃.1 _; simp [η₃, hα₃_123]
  · change η₃.1 _ - η₃.1 _ + η₃.1 _ = α₃.1 _; simp [η₃, hα₃_124]
  · change η₃.1 _ - η₃.1 _ + η₃.1 _ = α₃.1 _; simpa [η₃] using h34.trans heq01.symm
  · change η₃.1 _ - η₃.1 _ + η₃.1 _ = α₃.1 _; simpa [η₃] using h34.trans heq02.symm

private lemma cechPiI_injective (k : Type) [Field k] : Function.Injective (cechPiI k) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
  obtain ⟨η₀, h1⟩ := cechPiI_stage1 α hx
  obtain ⟨η₁, h2_012, h2_013, h2_023, h2_123⟩ := cechPiI_stage2 (α - cech5d2S k η₀) h1
  obtain ⟨η₂, h3_012, h3_013, h3_023, h3_123, h3_014, h3_024, h3_124⟩ :=
    cechPiI_stage3 (α - cech5d2S k η₀ - cech5d2S k η₁) h2_012 h2_013 h2_023 h2_123
  obtain ⟨η₃, h4⟩ :=
    cechPiI_stage4 (α - cech5d2S k η₀ - cech5d2S k η₁ - cech5d2S k η₂)
      h3_012 h3_013 h3_023 h3_123 h3_014 h3_024 h3_124
  refine ⟨η₀ + η₁ + η₂ + η₃, ?_⟩
  simp only [map_add, h4]
  abel

private lemma cechPiI_bijective (k : Type) [Field k] : Function.Bijective (cechPiI k) :=
  ⟨cechPiI_injective k, cechPiI_surjective k⟩

/-- The canonical induced map `Φ : H_I³(R) → H_J³(R)`. -/
private noncomputable def inducedPhi (k : Type) [Field k] :
    CechH3 (x₁ k) (y₁ k) (Δ₂₃ k) →ₗ[PolyR k] CechH3 (Δ₂₃ k) (Δ₁₂ k) (Δ₁₃ k) :=
  (cechPiJ k).comp (LinearEquiv.ofBijective (cechPiI k) (cechPiI_bijective k)).symm.toLinearMap

private lemma inducedPhi_comp (k : Type) [Field k] :
    (inducedPhi k).comp (cechPiI k) = cechPiJ k := by
  ext x
  change cechPiJ k ((LinearEquiv.ofBijective (cechPiI k) (cechPiI_bijective k)).symm
    (LinearEquiv.ofBijective (cechPiI k) (cechPiI_bijective k) x)) = cechPiJ k x
  rw [LinearEquiv.symm_apply_apply]

private lemma inducedPhi_formula {k : Type} [Field k] (r : PolyR k)
    {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    inducedPhi k (cech3Class (x₁ k) (y₁ k) (Δ₂₃ k) r a b c) =
      cech3Class (Δ₂₃ k) (Δ₁₂ k) (Δ₁₃ k) (r * transDet k a b) c (a + b - 1) (a + b - 1) := by
  rw [← cechPiI_lift r ha hb hc, ← cechPiJ_lift r ha hb hc]
  exact congrArg (fun L => L (Submodule.Quotient.mk (cechLiftCocycle r ha hb hc))) (inducedPhi_comp k)

private lemma inducedPhi_111 (k : Type) [Field k] :
    inducedPhi k (cech3Class (x₁ k) (y₁ k) (Δ₂₃ k) 1 1 1 1) = 0 := by
  rw [inducedPhi_formula 1 le_rfl le_rfl le_rfl, one_mul, transDet_1_1]
  have h1 : cech3Class (Δ₂₃ k) (Δ₁₂ k) (Δ₁₃ k) (Δ₂₃ k) 1 1 1 =
      cech3Class (Δ₂₃ k) (Δ₁₂ k) (Δ₁₃ k) 1 0 1 1 := by
    rw [cech3Class_eq_mk (Δ₂₃_ne_zero k) (Δ₁₂_ne_zero k) (Δ₁₃_ne_zero k),
        cech3Class_eq_mk (Δ₂₃_ne_zero k) (Δ₁₂_ne_zero k) (Δ₁₃_ne_zero k)]
    congr 1; apply Subtype.ext
    have hd23 : algebraMap (PolyR k) (FracR k) (Δ₂₃ k) ≠ 0 := algMap_ne_zero (Δ₂₃_ne_zero k)
    have hd12 : algebraMap (PolyR k) (FracR k) (Δ₁₂ k) ≠ 0 := algMap_ne_zero (Δ₁₂_ne_zero k)
    have hd13 : algebraMap (PolyR k) (FracR k) (Δ₁₃ k) ≠ 0 := algMap_ne_zero (Δ₁₃_ne_zero k)
    simp only [map_one, pow_one, pow_zero, one_mul]
    field_simp [hd23, hd12, hd13]
  rw [h1]
  exact cech3Class_zero_of_a_zero (Δ₂₃_ne_zero k) (Δ₁₂_ne_zero k) (Δ₁₃_ne_zero k) 1 1 1

private lemma inducedPhi_112 (k : Type) [Field k] :
    inducedPhi k (cech3Class (x₁ k) (y₁ k) (Δ₂₃ k) 1 1 1 2) =
      cech3Class (Δ₂₃ k) (Δ₁₂ k) (Δ₁₃ k) 1 1 1 1 := by
  rw [inducedPhi_formula 1 le_rfl le_rfl (by omega), one_mul, transDet_1_1]
  rw [cech3Class_eq_mk (Δ₂₃_ne_zero k) (Δ₁₂_ne_zero k) (Δ₁₃_ne_zero k),
      cech3Class_eq_mk (Δ₂₃_ne_zero k) (Δ₁₂_ne_zero k) (Δ₁₃_ne_zero k)]
  congr 1; apply Subtype.ext
  have hd23 : algebraMap (PolyR k) (FracR k) (Δ₂₃ k) ≠ 0 := algMap_ne_zero (Δ₂₃_ne_zero k)
  have hd12 : algebraMap (PolyR k) (FracR k) (Δ₁₂ k) ≠ 0 := algMap_ne_zero (Δ₁₂_ne_zero k)
  have hd13 : algebraMap (PolyR k) (FracR k) (Δ₁₃ k) ≠ 0 := algMap_ne_zero (Δ₁₃_ne_zero k)
  have h11 : (1 + 1 - 1 : ℕ) = 1 := rfl
  simp only [h11, map_one, pow_one]
  field_simp [hd23, hd12, hd13]

/-! ### Part 4: Partial derivatives on `FracR` and `CechH3`, `D`-linearity of `Φ`, and Cayley `Ω` -/

private noncomputable def derivK {k : Type} [Field k] (i : Fin 6) : FracR k →+ FracR k where
  toFun x :=
    Localization.liftOn x
      (fun f s =>
        algebraMap (PolyR k) (FracR k)
          (MvPolynomial.pderiv i f * s.1 - f * MvPolynomial.pderiv i s.1) /
        algebraMap (PolyR k) (FracR k) (s.1 * s.1))
      (by
        intro a c b d hrel
        rw [Localization.r_iff_exists] at hrel
        rcases hrel with ⟨u, hu⟩
        have hu0 : u.1 ≠ 0 := nonZeroDivisors.ne_zero u.2
        have hb0 : b.1 ≠ 0 := nonZeroDivisors.ne_zero b.2
        have hd0 : d.1 ≠ 0 := nonZeroDivisors.ne_zero d.2
        have hEq : a * d.1 = c * b.1 := by
          have h1 : d.1 * a = b.1 * c := mul_left_cancel₀ hu0 hu
          rw [mul_comm, h1, mul_comm]
        have hdiff : a * MvPolynomial.pderiv i d.1 + d.1 * MvPolynomial.pderiv i a =
            c * MvPolynomial.pderiv i b.1 + b.1 * MvPolynomial.pderiv i c := by
          have h := congrArg (MvPolynomial.pderiv i) hEq
          simpa [MvPolynomial.pderiv_mul] using h
        have hnum : (MvPolynomial.pderiv i a * b.1 - a * MvPolynomial.pderiv i b.1) * (d.1 * d.1) =
            (MvPolynomial.pderiv i c * d.1 - c * MvPolynomial.pderiv i d.1) * (b.1 * b.1) := by
          linear_combination b.1 * d.1 * hdiff -
            (d.1 * MvPolynomial.pderiv i b.1 + b.1 * MvPolynomial.pderiv i d.1) * hEq
        have hb2 : algebraMap (PolyR k) (FracR k) (b.1 * b.1) ≠ 0 :=
          algMap_ne_zero (mul_ne_zero hb0 hb0)
        have hd2 : algebraMap (PolyR k) (FracR k) (d.1 * d.1) ≠ 0 :=
          algMap_ne_zero (mul_ne_zero hd0 hd0)
        rw [div_eq_div_iff hb2 hd2, ← map_mul, ← map_mul, hnum])
  map_zero' := by
    have h0 : (0 : FracR k) = Localization.mk 0 (1 : nonZeroDivisors (PolyR k)) := by
      rw [Localization.mk_one_eq_algebraMap, map_zero]
    refine (congrArg (fun x => Localization.liftOn x _ _) h0).trans ?_
    rw [Localization.liftOn_mk]; simp
  map_add' x y := by
    induction x using Localization.induction_on with
    | H p =>
      rcases p with ⟨a, b⟩
      induction y using Localization.induction_on with
      | H q =>
        rcases q with ⟨c, d⟩
        rw [Localization.add_mk, Localization.liftOn_mk, Localization.liftOn_mk,
            Localization.liftOn_mk]
        have hb0 : b.1 ≠ 0 := nonZeroDivisors.ne_zero b.2
        have hd0 : d.1 ≠ 0 := nonZeroDivisors.ne_zero d.2
        have hb2 : algebraMap (PolyR k) (FracR k) (b.1 * b.1) ≠ 0 :=
          algMap_ne_zero (mul_ne_zero hb0 hb0)
        have hd2 : algebraMap (PolyR k) (FracR k) (d.1 * d.1) ≠ 0 :=
          algMap_ne_zero (mul_ne_zero hd0 hd0)
        have hbd2 : algebraMap (PolyR k) (FracR k) ((b * d).1 * (b * d).1) ≠ 0 := by
          have : (b * d).1 * (b * d).1 = (b.1 * b.1) * (d.1 * d.1) := by
            simp only [Submonoid.coe_mul]; ring
          rw [this, map_mul]; exact mul_ne_zero hb2 hd2
        rw [div_add_div _ _ hb2 hd2, div_eq_div_iff hbd2 (mul_ne_zero hb2 hd2)]
        simp only [Submonoid.coe_mul, map_add, MvPolynomial.pderiv_mul, map_mul, map_sub]
        ring

private lemma derivK_mk {k : Type} [Field k] (i : Fin 6) (a : PolyR k)
    (b : nonZeroDivisors (PolyR k)) :
    derivK i (Localization.mk a b) =
      algebraMap (PolyR k) (FracR k)
        (MvPolynomial.pderiv i a * b.1 - a * MvPolynomial.pderiv i b.1) /
      algebraMap (PolyR k) (FracR k) (b.1 * b.1) := rfl

private lemma derivK_algebraMap {k : Type} [Field k] (i : Fin 6) (p : PolyR k) :
    derivK i (algebraMap (PolyR k) (FracR k) p) =
      algebraMap (PolyR k) (FracR k) (MvPolynomial.pderiv i p) := by
  rw [← Localization.mk_one_eq_algebraMap, derivK_mk]
  simp

private lemma mk_eq_div_algMap {k : Type} [Field k] (a : PolyR k)
    (b : nonZeroDivisors (PolyR k)) :
    (Localization.mk a b : FracR k) =
      algebraMap (PolyR k) (FracR k) a / algebraMap (PolyR k) (FracR k) b.1 := by
  have hb0 : algebraMap (PolyR k) (FracR k) b.1 ≠ 0 :=
    algMap_ne_zero (nonZeroDivisors.ne_zero b.2)
  rw [eq_div_iff hb0]
  have hmk : algebraMap (PolyR k) (FracR k) b.1 =
      Localization.mk b.1 (1 : nonZeroDivisors (PolyR k)) :=
    (Localization.mk_one_eq_algebraMap b.1).symm
  rw [hmk, Localization.mk_mul, mul_one, ← Localization.mk_one_eq_algebraMap]
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp [mul_comm]⟩

private lemma derivK_mul {k : Type} [Field k] (i : Fin 6) (x y : FracR k) :
    derivK i (x * y) = derivK i x * y + x * derivK i y := by
  induction x using Localization.induction_on with
  | H p =>
    rcases p with ⟨a, b⟩
    induction y using Localization.induction_on with
    | H q =>
      rcases q with ⟨c, d⟩
      rw [Localization.mk_mul, derivK_mk, derivK_mk, derivK_mk,
          mk_eq_div_algMap a b, mk_eq_div_algMap c d]
      have hb0 : algebraMap (PolyR k) (FracR k) b.1 ≠ 0 :=
        algMap_ne_zero (nonZeroDivisors.ne_zero b.2)
      have hd0 : algebraMap (PolyR k) (FracR k) d.1 ≠ 0 :=
        algMap_ne_zero (nonZeroDivisors.ne_zero d.2)
      simp only [Submonoid.coe_mul, MvPolynomial.pderiv_mul, map_mul, map_sub, map_add]
      field_simp [hb0, hd0]
      ring

private lemma derivK_div {k : Type} [Field k] (i : Fin 6) {x y : FracR k} (hy : y ≠ 0) :
    derivK i (x / y) = (derivK i x * y - x * derivK i y) / (y * y) := by
  have h := congrArg (derivK i) (div_mul_cancel₀ x hy)
  rw [derivK_mul] at h
  have h' : derivK i (x / y) * (y * y) + x * derivK i y = derivK i x * y := by
    have := congrArg (· * y) h
    have hdiv : x / y * derivK i y * y = x * derivK i y := by
      rw [mul_right_comm, div_mul_cancel₀ _ hy]
    linear_combination this - hdiv
  rw [eq_div_iff (mul_ne_zero hy hy)]
  linear_combination h'

private lemma derivK_pow {k : Type} [Field k] (i : Fin 6) (x : FracR k) :
    ∀ m : ℕ, derivK i (x ^ m) = (m : FracR k) * x ^ (m - 1) * derivK i x := by
  intro m
  induction m with
  | zero =>
    rw [pow_zero, ← map_one (algebraMap (PolyR k) (FracR k)), derivK_algebraMap]
    simp
  | succ m ihm =>
    rw [pow_succ, derivK_mul, ihm]
    cases m with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.cast_succ]
      rw [pow_succ]
      ring

private lemma pderiv_comm_poly {k : Type} [Field k] (i j : Fin 6) (p : PolyR k) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j p) =
      MvPolynomial.pderiv j (MvPolynomial.pderiv i p) := by
  induction p using MvPolynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ => simp [h₁, h₂]
  | monomial β c =>
    rw [MvPolynomial.pderiv_monomial, MvPolynomial.pderiv_monomial,
        MvPolynomial.pderiv_monomial, MvPolynomial.pderiv_monomial]
    by_cases hij : i = j
    · subst hij; rfl
    · have h1 : (β - Finsupp.single j (1 : ℕ)) i = β i := by
        rw [Finsupp.tsub_apply, Finsupp.single_apply, if_neg (Ne.symm hij), Nat.sub_zero]
      have h2 : (β - Finsupp.single i (1 : ℕ)) j = β j := by
        rw [Finsupp.tsub_apply, Finsupp.single_apply, if_neg hij, Nat.sub_zero]
      have hsub : β - Finsupp.single j (1 : ℕ) - Finsupp.single i (1 : ℕ) =
          β - Finsupp.single i (1 : ℕ) - Finsupp.single j (1 : ℕ) := by
        ext l; simp [tsub_tsub, add_comm]
      rw [h1, h2, hsub, mul_right_comm]

private lemma derivK_comm {k : Type} [Field k] (i j : Fin 6) (x : FracR k) :
    derivK i (derivK j x) = derivK j (derivK i x) := by
  induction x using Localization.induction_on with
  | H p =>
    rcases p with ⟨a, b⟩
    let s : FracR k := algebraMap (PolyR k) (FracR k) b.1
    have hs0 : s ≠ 0 := algMap_ne_zero (nonZeroDivisors.ne_zero b.2)
    have hmul : s * Localization.mk a b = algebraMap (PolyR k) (FracR k) a := by
      rw [mk_eq_div_algMap, mul_div_cancel₀ _ hs0]
    have hcomm_alg : ∀ q : PolyR k,
        derivK i (derivK j (algebraMap (PolyR k) (FracR k) q)) =
          derivK j (derivK i (algebraMap (PolyR k) (FracR k) q)) := by
      intro q
      rw [derivK_algebraMap, derivK_algebraMap, derivK_algebraMap, derivK_algebraMap,
          pderiv_comm_poly]
    have hij := congrArg (fun z => derivK i (derivK j z)) hmul
    have hji := congrArg (fun z => derivK j (derivK i z)) hmul
    rw [derivK_mul, map_add, derivK_mul, derivK_mul] at hij hji
    have hs_comm := hcomm_alg b.1
    have ha_comm := hcomm_alg a
    apply mul_left_cancel₀ hs0
    linear_combination hij - hji + ha_comm - Localization.mk a b * hs_comm

private lemma derivK_mem_locSub {k : Type} [Field k] (i : Fin 6) {g : PolyR k} (hg : g ≠ 0)
    {z : FracR k} (hz : z ∈ locSub g) : derivK i z ∈ locSub g := by
  rcases hz with ⟨r, m, rfl⟩
  have hga : algebraMap (PolyR k) (FracR k) g ≠ 0 := algMap_ne_zero hg
  rw [derivK_div i (pow_ne_zero m hga), derivK_algebraMap, derivK_pow, derivK_algebraMap]
  refine ⟨MvPolynomial.pderiv i r * g - (m : PolyR k) * r * MvPolynomial.pderiv i g, m + 1, ?_⟩
  cases m with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul, sub_zero, zero_add, pow_one, map_mul]
    rw [mul_one, one_mul, div_one, mul_div_cancel_right₀ _ hga, mul_zero, sub_zero]
  | succ m =>
    simp only [Nat.add_sub_cancel, map_sub, map_mul, map_natCast]
    field_simp [hga]
    ring

private noncomputable def derivH3 {k : Type} [Field k] (i : Fin 6) {f₁ f₂ f₃ : PolyR k}
    (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0) (hf₃ : f₃ ≠ 0) :
    CechH3 f₁ f₂ f₃ →+ CechH3 f₁ f₂ f₃ :=
  QuotientAddGroup.lift _
    ((Submodule.mkQ _).toAddMonoidHom.comp
      { toFun := fun z => ⟨derivK i z.1, derivK_mem_locSub i
          (mul_ne_zero (mul_ne_zero hf₁ hf₂) hf₃) z.2⟩
        map_zero' := by apply Subtype.ext; exact (derivK i).map_zero
        map_add' := fun z₁ z₂ => by apply Subtype.ext; exact (derivK i).map_add z₁.1 z₂.1 })
    (by
      intro z hz
      refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
      change derivK i z.1 ∈ locSub (f₁ * f₂) ⊔ locSub (f₁ * f₃) ⊔ locSub (f₂ * f₃)
      change z.1 ∈ locSub (f₁ * f₂) ⊔ locSub (f₁ * f₃) ⊔ locSub (f₂ * f₃) at hz
      rw [Submodule.mem_sup] at hz
      rcases hz with ⟨u, hu, v, hv, heq⟩
      rw [Submodule.mem_sup] at hu
      rcases hu with ⟨a, ha, b, hb, rfl⟩
      rw [← heq, map_add, map_add]
      exact add_mem
        (add_mem (Submodule.mem_sup_left (Submodule.mem_sup_left (derivK_mem_locSub i (mul_ne_zero hf₁ hf₂) ha)))
          (Submodule.mem_sup_left (Submodule.mem_sup_right (derivK_mem_locSub i (mul_ne_zero hf₁ hf₃) hb))))
        (Submodule.mem_sup_right (derivK_mem_locSub i (mul_ne_zero hf₂ hf₃) hv)))

private lemma derivH3_mk {k : Type} [Field k] (i : Fin 6) {f₁ f₂ f₃ : PolyR k}
    (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0) (hf₃ : f₃ ≠ 0) (z : locSub (f₁ * f₂ * f₃)) :
    derivH3 i hf₁ hf₂ hf₃ (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨derivK i z.1,
        derivK_mem_locSub i (mul_ne_zero (mul_ne_zero hf₁ hf₂) hf₃) z.2⟩ := rfl

private lemma derivH3_comm {k : Type} [Field k] (i j : Fin 6) {f₁ f₂ f₃ : PolyR k}
    (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0) (hf₃ : f₃ ≠ 0) (y : CechH3 f₁ f₂ f₃) :
    derivH3 i hf₁ hf₂ hf₃ (derivH3 j hf₁ hf₂ hf₃ y) =
      derivH3 j hf₁ hf₂ hf₃ (derivH3 i hf₁ hf₂ hf₃ y) := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact congrArg Submodule.Quotient.mk (Subtype.ext (derivK_comm i j z.1))

private lemma derivH3_smul {k : Type} [Field k] (i : Fin 6) {f₁ f₂ f₃ : PolyR k}
    (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0) (hf₃ : f₃ ≠ 0) (p : PolyR k) (y : CechH3 f₁ f₂ f₃) :
    derivH3 i hf₁ hf₂ hf₃ (p • y) =
      MvPolynomial.pderiv i p • y + p • derivH3 i hf₁ hf₂ hf₃ y := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  refine (congrArg Submodule.Quotient.mk (Subtype.ext ?_)).trans (Submodule.Quotient.mk_add _)
  change derivK i (p • z.1) = MvPolynomial.pderiv i p • z.1 + p • derivK i z.1
  rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, derivK_mul, derivK_algebraMap]

private lemma derivH3_smul_C {k : Type} [Field k] (i : Fin 6) {f₁ f₂ f₃ : PolyR k}
    (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0) (hf₃ : f₃ ≠ 0) (c : k) (y : CechH3 f₁ f₂ f₃) :
    derivH3 i hf₁ hf₂ hf₃ ((MvPolynomial.C c : PolyR k) • y) =
      (MvPolynomial.C c : PolyR k) • derivH3 i hf₁ hf₂ hf₃ y := by
  rw [derivH3_smul, MvPolynomial.pderiv_C, zero_smul, zero_add]

private lemma genS_ne_zero_pf (k : Type) [Field k] : ∀ i : Fin 5, genS k i ≠ 0 := by
  intro i; fin_cases i
  · exact x₁_ne_zero k
  · exact y₁_ne_zero k
  · exact Δ₂₃_ne_zero k
  · exact Δ₁₂_ne_zero k
  · exact Δ₁₃_ne_zero k

private noncomputable def derivH5 {k : Type} [Field k] (i : Fin 6) :
    Cech5H3S k →+ Cech5H3S k :=
  QuotientAddGroup.lift _
    ((Submodule.mkQ _).toAddMonoidHom.comp
      { toFun := fun α =>
          ⟨fun p => derivK i (α.1 p),
            ⟨fun p => derivK_mem_locSub i
              (mul_ne_zero (mul_ne_zero (genS_ne_zero_pf k p.1.1) (genS_ne_zero_pf k p.1.2.1))
                (genS_ne_zero_pf k p.1.2.2)) (α.2.1 p),
            fun a b l m hab hbl hlm => by
              have h := congrArg (derivK i) (α.2.2 a b l m hab hbl hlm)
              simpa [map_sub, map_add] using h⟩⟩
        map_zero' := by apply Subtype.ext; funext p; exact (derivK i).map_zero
        map_add' := fun α₁ α₂ => by apply Subtype.ext; funext p; exact (derivK i).map_add _ _ })
    (by
      rintro _ ⟨η, rfl⟩
      refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
      refine ⟨⟨fun p => derivK i (η.1 p), fun p => derivK_mem_locSub i
        (mul_ne_zero (genS_ne_zero_pf k p.1.1) (genS_ne_zero_pf k p.1.2)) (η.2 p)⟩, ?_⟩
      apply Subtype.ext; funext p
      change derivK i _ - derivK i _ + derivK i _ = derivK i (_ - _ + _)
      simp [map_sub, map_add])

private lemma inducedPhi_derivH3 {k : Type} [Field k] (i : Fin 6)
    (y : CechH3 (x₁ k) (y₁ k) (Δ₂₃ k)) :
    inducedPhi k (derivH3 i (x₁_ne_zero k) (y₁_ne_zero k) (Δ₂₃_ne_zero k) y) =
      derivH3 i (Δ₂₃_ne_zero k) (Δ₁₂_ne_zero k) (Δ₁₃_ne_zero k) (inducedPhi k y) := by
  obtain ⟨x, rfl⟩ := cechPiI_surjective k y
  have hpiI : ∀ z : Cech5H3S k,
      cechPiI k (derivH5 i z) =
        derivH3 i (x₁_ne_zero k) (y₁_ne_zero k) (Δ₂₃_ne_zero k) (cechPiI k z) := by
    intro z
    obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rfl
  have hpiJ : ∀ z : Cech5H3S k,
      cechPiJ k (derivH5 i z) =
        derivH3 i (Δ₂₃_ne_zero k) (Δ₁₂_ne_zero k) (Δ₁₃_ne_zero k) (cechPiJ k z) := by
    intro z
    obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rfl
  rw [← hpiI x]
  have h1 : inducedPhi k (cechPiI k (derivH5 i x)) = cechPiJ k (derivH5 i x) :=
    congrArg (fun L => L (derivH5 i x)) (inducedPhi_comp k)
  have h2 : inducedPhi k (cechPiI k x) = cechPiJ k x :=
    congrArg (fun L => L x) (inducedPhi_comp k)
  rw [h1, h2, hpiJ x]

/-- Partial derivatives of the three 2×2 minors. -/
private lemma pderiv_Δ₁₂ {k : Type} [Field k] :
    MvPolynomial.pderiv 0 (Δ₁₂ k) = y₂ k ∧ MvPolynomial.pderiv 1 (Δ₁₂ k) = -y₁ k ∧
    MvPolynomial.pderiv 2 (Δ₁₂ k) = 0 ∧ MvPolynomial.pderiv 3 (Δ₁₂ k) = -x₂ k ∧
    MvPolynomial.pderiv 4 (Δ₁₂ k) = x₁ k ∧ MvPolynomial.pderiv 5 (Δ₁₂ k) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Δ₁₂, x₁, x₂, y₁, y₂, MvPolynomial.pderiv_X]

private lemma pderiv_Δ₁₃ {k : Type} [Field k] :
    MvPolynomial.pderiv 0 (Δ₁₃ k) = y₃ k ∧ MvPolynomial.pderiv 1 (Δ₁₃ k) = 0 ∧
    MvPolynomial.pderiv 2 (Δ₁₃ k) = -y₁ k ∧ MvPolynomial.pderiv 3 (Δ₁₃ k) = -x₃ k ∧
    MvPolynomial.pderiv 4 (Δ₁₃ k) = 0 ∧ MvPolynomial.pderiv 5 (Δ₁₃ k) = x₁ k := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Δ₁₃, x₁, x₃, y₁, y₃, MvPolynomial.pderiv_X]

private lemma pderiv_Δ₂₃ {k : Type} [Field k] :
    MvPolynomial.pderiv 0 (Δ₂₃ k) = 0 ∧ MvPolynomial.pderiv 1 (Δ₂₃ k) = y₃ k ∧
    MvPolynomial.pderiv 2 (Δ₂₃ k) = -y₂ k ∧ MvPolynomial.pderiv 3 (Δ₂₃ k) = 0 ∧
    MvPolynomial.pderiv 4 (Δ₂₃ k) = -x₃ k ∧ MvPolynomial.pderiv 5 (Δ₂₃ k) = x₂ k := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Δ₂₃, x₂, x₃, y₂, y₃, MvPolynomial.pderiv_X]

/-- Helper for differentiating `1 / (u^c * v^a * w^b)` in `FracR k`. -/
private lemma derivK_inv_monomial {k : Type} [Field k] (i : Fin 6)
    {u v w : FracR k} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    {c a b : ℕ} (hc : 1 ≤ c) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    derivK i (1 / (u ^ c * v ^ a * w ^ b)) =
      -((c : FracR k) * derivK i u / (u ^ (c + 1) * v ^ a * w ^ b) +
        (a : FracR k) * derivK i v / (u ^ c * v ^ (a + 1) * w ^ b) +
        (b : FracR k) * derivK i w / (u ^ c * v ^ a * w ^ (b + 1))) := by
  have hd : u ^ c * v ^ a * w ^ b ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero c hu) (pow_ne_zero a hv)) (pow_ne_zero b hw)
  rw [derivK_div i hd]
  have h1 : derivK i (1 : FracR k) = 0 := by
    rw [← map_one (algebraMap (PolyR k) (FracR k)), derivK_algebraMap, MvPolynomial.pderiv_one,
        map_zero]
  rw [h1, zero_mul, zero_sub, one_mul, derivK_mul, derivK_mul, derivK_pow, derivK_pow, derivK_pow]
  have huc : u ^ c = u * u ^ (c - 1) := by rw [← pow_succ', Nat.sub_add_cancel hc]
  have hva : v ^ a = v * v ^ (a - 1) := by rw [← pow_succ', Nat.sub_add_cancel ha]
  have hwb : w ^ b = w * w ^ (b - 1) := by rw [← pow_succ', Nat.sub_add_cancel hb]
  have huc1 : u ^ (c + 1) = u * u ^ c := pow_succ' u c
  have hva1 : v ^ (a + 1) = v * v ^ a := pow_succ' v a
  have hwb1 : w ^ (b + 1) = w * w ^ b := pow_succ' w b
  rw [huc1, hva1, hwb1]
  field_simp [hu, hv, hw]
  rw [huc, hva, hwb]
  ring

private lemma cayley_omega12 {k : Type} [Field k] {c a b : ℕ}
    (hc : 1 ≤ c) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    let d := fun i => derivH3 i (Δ₂₃_ne_zero k) (Δ₁₂_ne_zero k) (Δ₁₃_ne_zero k)
    d 0 (d 4 (cech3Class (Δ₂₃ k) (Δ₁₂ k) (Δ₁₃ k) 1 c a b)) -
      d 1 (d 3 (cech3Class (Δ₂₃ k) (Δ₁₂ k) (Δ₁₃ k) 1 c a b)) =
      (MvPolynomial.C ((a * (a + b + c - 1) : ℕ) : k) : PolyR k) •
        cech3Class (Δ₂₃ k) (Δ₁₂ k) (Δ₁₃ k) 1 c (a + 1) b := by
  intro d
  rw [cech3Class_eq_mk (Δ₂₃_ne_zero k) (Δ₁₂_ne_zero k) (Δ₁₃_ne_zero k),
      cech3Class_eq_mk (Δ₂₃_ne_zero k) (Δ₁₂_ne_zero k) (Δ₁₃_ne_zero k)]
  simp only [d, derivH3_mk]
  refine (Submodule.Quotient.mk_sub _).symm.trans (congrArg Submodule.Quotient.mk (Subtype.ext ?_))
  let ι := algebraMap (PolyR k) (FracR k)
  change derivK 0 (derivK 4 (ι 1 / (ι (Δ₂₃ k) ^ c * ι (Δ₁₂ k) ^ a * ι (Δ₁₃ k) ^ b))) -
      derivK 1 (derivK 3 (ι 1 / (ι (Δ₂₃ k) ^ c * ι (Δ₁₂ k) ^ a * ι (Δ₁₃ k) ^ b))) =
    (MvPolynomial.C ((a * (a + b + c - 1) : ℕ) : k) : PolyR k) •
      (ι 1 / (ι (Δ₂₃ k) ^ c * ι (Δ₁₂ k) ^ (a + 1) * ι (Δ₁₃ k) ^ b))
  rw [Algebra.smul_def]
  have hu : ι (Δ₂₃ k) ≠ 0 := algMap_ne_zero (Δ₂₃_ne_zero k)
  have hv : ι (Δ₁₂ k) ≠ 0 := algMap_ne_zero (Δ₁₂_ne_zero k)
  have hw : ι (Δ₁₃ k) ≠ 0 := algMap_ne_zero (Δ₁₃_ne_zero k)
  have h12 := pderiv_Δ₁₂ (k := k)
  have h13 := pderiv_Δ₁₃ (k := k)
  have h23 := pderiv_Δ₂₃ (k := k)
  have hda : ∀ (j : Fin 6) (p : PolyR k), derivK j (ι p) = ι (MvPolynomial.pderiv j p) :=
    derivK_algebraMap
  rw [map_one]
  rw [derivK_inv_monomial 4 hu hv hw hc ha hb, derivK_inv_monomial 3 hu hv hw hc ha hb]
  simp only [hda, h12, h13, h23, map_zero, map_neg, mul_zero, zero_div, add_zero,
    zero_add, map_add]
  have hmul_div : ∀ (p q : FracR k), p / q = p * (1 / q) := fun p q => by ring
  rw [hmul_div ((c : FracR k) * -ι (x₃ k)), hmul_div ((a : FracR k) * ι (x₁ k)),
      hmul_div ((a : FracR k) * -ι (x₂ k)), hmul_div ((b : FracR k) * -ι (x₃ k))]
  rw [derivK_mul 0 ((c : FracR k) * -ι (x₃ k)), derivK_mul 0 ((a : FracR k) * ι (x₁ k)),
      derivK_mul 1 ((a : FracR k) * -ι (x₂ k)), derivK_mul 1 ((b : FracR k) * -ι (x₃ k))]
  rw [derivK_inv_monomial 0 hu hv hw (by omega) ha hb,
      derivK_inv_monomial 0 hu hv hw hc (by omega) hb,
      derivK_inv_monomial 1 hu hv hw hc (by omega) hb,
      derivK_inv_monomial 1 hu hv hw hc ha (by omega)]
  have hdc : ∀ (n : ℕ) (p : PolyR k) (j : Fin 6),
      derivK j ((n : FracR k) * ι p) = (n : FracR k) * ι (MvPolynomial.pderiv j p) := by
    intro n p j
    have hn : (n : FracR k) = ι (MvPolynomial.C (n : k)) := by
      rw [map_natCast MvPolynomial.C, map_natCast]
    rw [hn, ← map_mul, hda, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C,
        zero_mul, zero_add, map_mul, ← hn]
  have hdc_neg : ∀ (n : ℕ) (p : PolyR k) (j : Fin 6),
      derivK j ((n : FracR k) * -ι p) = -(n : FracR k) * ι (MvPolynomial.pderiv j p) := by
    intro n p j
    have : (n : FracR k) * -ι p = -((n : FracR k) * ι p) := by ring
    rw [this, map_neg, hdc]; ring
  rw [hdc_neg c (x₃ k) 0, hdc a (x₁ k) 0, hdc_neg a (x₂ k) 1, hdc_neg b (x₃ k) 1]
  have hpx : MvPolynomial.pderiv 0 (x₃ k) = 0 ∧ MvPolynomial.pderiv 0 (x₁ k) = 1 ∧
      MvPolynomial.pderiv 1 (x₂ k) = 1 ∧ MvPolynomial.pderiv 1 (x₃ k) = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [x₁, x₂, x₃, MvPolynomial.pderiv_X]
  simp only [hda, h12, h13, h23, hpx, map_zero, map_one, map_neg, mul_zero, zero_div]
  have hrel1 : ι (x₁ k) * ι (y₂ k) - ι (x₂ k) * ι (y₁ k) = ι (Δ₁₂ k) := by
    simp [Δ₁₂, ι]
  have hrel2 : ι (x₁ k) * ι (y₃ k) - ι (x₃ k) * ι (y₁ k) = ι (Δ₁₃ k) := by
    simp [Δ₁₃, ι]
  have hrel3 : ι (x₂ k) * ι (y₃ k) - ι (x₃ k) * ι (y₂ k) = ι (Δ₂₃ k) := by
    simp [Δ₂₃, ι]
  have hcast : ι (MvPolynomial.C ((a * (a + b + c - 1) : ℕ) : k)) =
      (a : FracR k) * ((a : FracR k) + (b : FracR k) + (c : FracR k) - 1) := by
    rw [map_natCast (MvPolynomial.C (σ := Fin 6)), map_natCast]
    have hsub : ((a + b + c - 1 : ℕ) : FracR k) = (a : FracR k) + (b : FracR k) + (c : FracR k) - 1 := by
      have : 1 ≤ a + b + c := by omega
      rw [Nat.cast_sub this]; push_cast; ring
    rw [Nat.cast_mul, hsub]
  rw [show algebraMap (PolyR k) (FracR k) = ι from rfl, hcast]
  have hu1 : ι (Δ₂₃ k) ^ (c + 1) = ι (Δ₂₃ k) * ι (Δ₂₃ k) ^ c := pow_succ' _ _
  have hv1 : ι (Δ₁₂ k) ^ (a + 1) = ι (Δ₁₂ k) * ι (Δ₁₂ k) ^ a := pow_succ' _ _
  have hv2 : ι (Δ₁₂ k) ^ (a + 1 + 1) = ι (Δ₁₂ k) * ι (Δ₁₂ k) * ι (Δ₁₂ k) ^ a := by
    rw [pow_succ', pow_succ']; ring
  have hw1 : ι (Δ₁₃ k) ^ (b + 1) = ι (Δ₁₃ k) * ι (Δ₁₃ k) ^ b := pow_succ' _ _
  rw [hu1, hv2, hv1, hw1]
  field_simp [hu, hv, hw]
  push_cast
  simp only [← hrel1, ← hrel2, ← hrel3]
  ring

private lemma cayley_omega13 {k : Type} [Field k] {c a b : ℕ}
    (hc : 1 ≤ c) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    let d := fun i => derivH3 i (Δ₂₃_ne_zero k) (Δ₁₂_ne_zero k) (Δ₁₃_ne_zero k)
    d 0 (d 5 (cech3Class (Δ₂₃ k) (Δ₁₂ k) (Δ₁₃ k) 1 c a b)) -
      d 2 (d 3 (cech3Class (Δ₂₃ k) (Δ₁₂ k) (Δ₁₃ k) 1 c a b)) =
      (MvPolynomial.C ((b * (a + b + c - 1) : ℕ) : k) : PolyR k) •
        cech3Class (Δ₂₃ k) (Δ₁₂ k) (Δ₁₃ k) 1 c a (b + 1) := by
  intro d
  rw [cech3Class_eq_mk (Δ₂₃_ne_zero k) (Δ₁₂_ne_zero k) (Δ₁₃_ne_zero k),
      cech3Class_eq_mk (Δ₂₃_ne_zero k) (Δ₁₂_ne_zero k) (Δ₁₃_ne_zero k)]
  simp only [d, derivH3_mk]
  refine (Submodule.Quotient.mk_sub _).symm.trans (congrArg Submodule.Quotient.mk (Subtype.ext ?_))
  let ι := algebraMap (PolyR k) (FracR k)
  change derivK 0 (derivK 5 (ι 1 / (ι (Δ₂₃ k) ^ c * ι (Δ₁₂ k) ^ a * ι (Δ₁₃ k) ^ b))) -
      derivK 2 (derivK 3 (ι 1 / (ι (Δ₂₃ k) ^ c * ι (Δ₁₂ k) ^ a * ι (Δ₁₃ k) ^ b))) =
    (MvPolynomial.C ((b * (a + b + c - 1) : ℕ) : k) : PolyR k) •
      (ι 1 / (ι (Δ₂₃ k) ^ c * ι (Δ₁₂ k) ^ a * ι (Δ₁₃ k) ^ (b + 1)))
  rw [Algebra.smul_def]
  have hu : ι (Δ₂₃ k) ≠ 0 := algMap_ne_zero (Δ₂₃_ne_zero k)
  have hv : ι (Δ₁₂ k) ≠ 0 := algMap_ne_zero (Δ₁₂_ne_zero k)
  have hw : ι (Δ₁₃ k) ≠ 0 := algMap_ne_zero (Δ₁₃_ne_zero k)
  have h12 := pderiv_Δ₁₂ (k := k)
  have h13 := pderiv_Δ₁₃ (k := k)
  have h23 := pderiv_Δ₂₃ (k := k)
  have hda : ∀ (j : Fin 6) (p : PolyR k), derivK j (ι p) = ι (MvPolynomial.pderiv j p) :=
    derivK_algebraMap
  rw [map_one]
  rw [derivK_inv_monomial 5 hu hv hw hc ha hb, derivK_inv_monomial 3 hu hv hw hc ha hb]
  simp only [hda, h12, h13, h23, map_zero, map_neg, mul_zero, zero_div, add_zero,
    zero_add, map_add]
  have hmul_div : ∀ (p q : FracR k), p / q = p * (1 / q) := fun p q => by ring
  rw [hmul_div ((c : FracR k) * ι (x₂ k)), hmul_div ((b : FracR k) * ι (x₁ k)),
      hmul_div ((a : FracR k) * -ι (x₂ k)), hmul_div ((b : FracR k) * -ι (x₃ k))]
  rw [derivK_mul 0 ((c : FracR k) * ι (x₂ k)), derivK_mul 0 ((b : FracR k) * ι (x₁ k)),
      derivK_mul 2 ((a : FracR k) * -ι (x₂ k)), derivK_mul 2 ((b : FracR k) * -ι (x₃ k))]
  rw [derivK_inv_monomial 0 hu hv hw (by omega) ha hb,
      derivK_inv_monomial 0 hu hv hw hc ha (by omega),
      derivK_inv_monomial 2 hu hv hw hc (by omega) hb,
      derivK_inv_monomial 2 hu hv hw hc ha (by omega)]
  have hdc : ∀ (n : ℕ) (p : PolyR k) (j : Fin 6),
      derivK j ((n : FracR k) * ι p) = (n : FracR k) * ι (MvPolynomial.pderiv j p) := by
    intro n p j
    have hn : (n : FracR k) = ι (MvPolynomial.C (n : k)) := by
      rw [map_natCast MvPolynomial.C, map_natCast]
    rw [hn, ← map_mul, hda, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C,
        zero_mul, zero_add, map_mul, ← hn]
  have hdc_neg : ∀ (n : ℕ) (p : PolyR k) (j : Fin 6),
      derivK j ((n : FracR k) * -ι p) = -(n : FracR k) * ι (MvPolynomial.pderiv j p) := by
    intro n p j
    have : (n : FracR k) * -ι p = -((n : FracR k) * ι p) := by ring
    rw [this, map_neg, hdc]; ring
  rw [hdc c (x₂ k) 0, hdc b (x₁ k) 0, hdc_neg a (x₂ k) 2, hdc_neg b (x₃ k) 2]
  have hpx : MvPolynomial.pderiv 0 (x₂ k) = 0 ∧ MvPolynomial.pderiv 0 (x₁ k) = 1 ∧
      MvPolynomial.pderiv 2 (x₂ k) = 0 ∧ MvPolynomial.pderiv 2 (x₃ k) = 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [x₁, x₂, x₃, MvPolynomial.pderiv_X]
  simp only [hda, h12, h13, h23, hpx, map_zero, map_one, map_neg, mul_zero, zero_div]
  have hrel1 : ι (x₁ k) * ι (y₂ k) - ι (x₂ k) * ι (y₁ k) = ι (Δ₁₂ k) := by simp [Δ₁₂, ι]
  have hrel2 : ι (x₁ k) * ι (y₃ k) - ι (x₃ k) * ι (y₁ k) = ι (Δ₁₃ k) := by simp [Δ₁₃, ι]
  have hrel3 : ι (x₂ k) * ι (y₃ k) - ι (x₃ k) * ι (y₂ k) = ι (Δ₂₃ k) := by simp [Δ₂₃, ι]
  have hcast : ι (MvPolynomial.C ((b * (a + b + c - 1) : ℕ) : k)) =
      (b : FracR k) * ((a : FracR k) + (b : FracR k) + (c : FracR k) - 1) := by
    rw [map_natCast (MvPolynomial.C (σ := Fin 6)), map_natCast]
    have hsub : ((a + b + c - 1 : ℕ) : FracR k) = (a : FracR k) + (b : FracR k) + (c : FracR k) - 1 := by
      have : 1 ≤ a + b + c := by omega
      rw [Nat.cast_sub this]; push_cast; ring
    rw [Nat.cast_mul, hsub]
  rw [show algebraMap (PolyR k) (FracR k) = ι from rfl, hcast]
  have hu1 : ι (Δ₂₃ k) ^ (c + 1) = ι (Δ₂₃ k) * ι (Δ₂₃ k) ^ c := pow_succ' _ _
  have hv1 : ι (Δ₁₂ k) ^ (a + 1) = ι (Δ₁₂ k) * ι (Δ₁₂ k) ^ a := pow_succ' _ _
  have hw1 : ι (Δ₁₃ k) ^ (b + 1) = ι (Δ₁₃ k) * ι (Δ₁₃ k) ^ b := pow_succ' _ _
  have hw2 : ι (Δ₁₃ k) ^ (b + 1 + 1) = ι (Δ₁₃ k) * ι (Δ₁₃ k) * ι (Δ₁₃ k) ^ b := by
    rw [pow_succ', pow_succ']; ring
  rw [hu1, hv1, hw2, hw1]
  field_simp [hu, hv, hw]
  push_cast
  simp only [← hrel1, ← hrel2, ← hrel3]
  ring

private lemma cayley_omega23 {k : Type} [Field k] {c a b : ℕ}
    (hc : 1 ≤ c) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    let d := fun i => derivH3 i (Δ₂₃_ne_zero k) (Δ₁₂_ne_zero k) (Δ₁₃_ne_zero k)
    d 1 (d 5 (cech3Class (Δ₂₃ k) (Δ₁₂ k) (Δ₁₃ k) 1 c a b)) -
      d 2 (d 4 (cech3Class (Δ₂₃ k) (Δ₁₂ k) (Δ₁₃ k) 1 c a b)) =
      (MvPolynomial.C ((c * (a + b + c - 1) : ℕ) : k) : PolyR k) •
        cech3Class (Δ₂₃ k) (Δ₁₂ k) (Δ₁₃ k) 1 (c + 1) a b := by
  intro d
  rw [cech3Class_eq_mk (Δ₂₃_ne_zero k) (Δ₁₂_ne_zero k) (Δ₁₃_ne_zero k),
      cech3Class_eq_mk (Δ₂₃_ne_zero k) (Δ₁₂_ne_zero k) (Δ₁₃_ne_zero k)]
  simp only [d, derivH3_mk]
  refine (Submodule.Quotient.mk_sub _).symm.trans (congrArg Submodule.Quotient.mk (Subtype.ext ?_))
  let ι := algebraMap (PolyR k) (FracR k)
  change derivK 1 (derivK 5 (ι 1 / (ι (Δ₂₃ k) ^ c * ι (Δ₁₂ k) ^ a * ι (Δ₁₃ k) ^ b))) -
      derivK 2 (derivK 4 (ι 1 / (ι (Δ₂₃ k) ^ c * ι (Δ₁₂ k) ^ a * ι (Δ₁₃ k) ^ b))) =
    (MvPolynomial.C ((c * (a + b + c - 1) : ℕ) : k) : PolyR k) •
      (ι 1 / (ι (Δ₂₃ k) ^ (c + 1) * ι (Δ₁₂ k) ^ a * ι (Δ₁₃ k) ^ b))
  rw [Algebra.smul_def]
  have hu : ι (Δ₂₃ k) ≠ 0 := algMap_ne_zero (Δ₂₃_ne_zero k)
  have hv : ι (Δ₁₂ k) ≠ 0 := algMap_ne_zero (Δ₁₂_ne_zero k)
  have hw : ι (Δ₁₃ k) ≠ 0 := algMap_ne_zero (Δ₁₃_ne_zero k)
  have h12 := pderiv_Δ₁₂ (k := k)
  have h13 := pderiv_Δ₁₃ (k := k)
  have h23 := pderiv_Δ₂₃ (k := k)
  have hda : ∀ (j : Fin 6) (p : PolyR k), derivK j (ι p) = ι (MvPolynomial.pderiv j p) :=
    derivK_algebraMap
  rw [map_one]
  rw [derivK_inv_monomial 5 hu hv hw hc ha hb, derivK_inv_monomial 4 hu hv hw hc ha hb]
  simp only [hda, h12, h13, h23, map_zero, map_neg, mul_zero, zero_div, add_zero, map_add]
  have hmul_div : ∀ (p q : FracR k), p / q = p * (1 / q) := fun p q => by ring
  rw [hmul_div ((c : FracR k) * ι (x₂ k)), hmul_div ((b : FracR k) * ι (x₁ k)),
      hmul_div ((c : FracR k) * -ι (x₃ k)), hmul_div ((a : FracR k) * ι (x₁ k))]
  rw [derivK_mul 1 ((c : FracR k) * ι (x₂ k)), derivK_mul 1 ((b : FracR k) * ι (x₁ k)),
      derivK_mul 2 ((c : FracR k) * -ι (x₃ k)), derivK_mul 2 ((a : FracR k) * ι (x₁ k))]
  rw [derivK_inv_monomial 1 hu hv hw (by omega) ha hb,
      derivK_inv_monomial 1 hu hv hw hc ha (by omega),
      derivK_inv_monomial 2 hu hv hw (by omega) ha hb,
      derivK_inv_monomial 2 hu hv hw hc (by omega) hb]
  have hdc : ∀ (n : ℕ) (p : PolyR k) (j : Fin 6),
      derivK j ((n : FracR k) * ι p) = (n : FracR k) * ι (MvPolynomial.pderiv j p) := by
    intro n p j
    have hn : (n : FracR k) = ι (MvPolynomial.C (n : k)) := by
      rw [map_natCast MvPolynomial.C, map_natCast]
    rw [hn, ← map_mul, hda, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C,
        zero_mul, zero_add, map_mul, ← hn]
  have hdc_neg : ∀ (n : ℕ) (p : PolyR k) (j : Fin 6),
      derivK j ((n : FracR k) * -ι p) = -(n : FracR k) * ι (MvPolynomial.pderiv j p) := by
    intro n p j
    have : (n : FracR k) * -ι p = -((n : FracR k) * ι p) := by ring
    rw [this, map_neg, hdc]; ring
  rw [hdc c (x₂ k) 1, hdc b (x₁ k) 1, hdc_neg c (x₃ k) 2, hdc a (x₁ k) 2]
  have hpx : MvPolynomial.pderiv 1 (x₂ k) = 1 ∧ MvPolynomial.pderiv 1 (x₁ k) = 0 ∧
      MvPolynomial.pderiv 2 (x₃ k) = 1 ∧ MvPolynomial.pderiv 2 (x₁ k) = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [x₁, x₂, x₃, MvPolynomial.pderiv_X]
  simp only [hda, h12, h13, h23, hpx, map_zero, map_one, map_neg, mul_zero, zero_div]
  have hrel1 : ι (x₁ k) * ι (y₂ k) - ι (x₂ k) * ι (y₁ k) = ι (Δ₁₂ k) := by simp [Δ₁₂, ι]
  have hrel2 : ι (x₁ k) * ι (y₃ k) - ι (x₃ k) * ι (y₁ k) = ι (Δ₁₃ k) := by simp [Δ₁₃, ι]
  have hrel3 : ι (x₂ k) * ι (y₃ k) - ι (x₃ k) * ι (y₂ k) = ι (Δ₂₃ k) := by simp [Δ₂₃, ι]
  have hcast : ι (MvPolynomial.C ((c * (a + b + c - 1) : ℕ) : k)) =
      (c : FracR k) * ((a : FracR k) + (b : FracR k) + (c : FracR k) - 1) := by
    rw [map_natCast (MvPolynomial.C (σ := Fin 6)), map_natCast]
    have hsub : ((a + b + c - 1 : ℕ) : FracR k) = (a : FracR k) + (b : FracR k) + (c : FracR k) - 1 := by
      have : 1 ≤ a + b + c := by omega
      rw [Nat.cast_sub this]; push_cast; ring
    rw [Nat.cast_mul, hsub]
  rw [show algebraMap (PolyR k) (FracR k) = ι from rfl, hcast]
  have hu1 : ι (Δ₂₃ k) ^ (c + 1) = ι (Δ₂₃ k) * ι (Δ₂₃ k) ^ c := pow_succ' _ _
  have hu2 : ι (Δ₂₃ k) ^ (c + 1 + 1) = ι (Δ₂₃ k) * ι (Δ₂₃ k) * ι (Δ₂₃ k) ^ c := by
    rw [pow_succ', pow_succ']; ring
  have hv1 : ι (Δ₁₂ k) ^ (a + 1) = ι (Δ₁₂ k) * ι (Δ₁₂ k) ^ a := pow_succ' _ _
  have hw1 : ι (Δ₁₃ k) ^ (b + 1) = ι (Δ₁₃ k) * ι (Δ₁₃ k) ^ b := pow_succ' _ _
  rw [hu2, hu1, hv1, hw1]
  field_simp [hu, hv, hw]
  push_cast
  simp only [← hrel1, ← hrel2, ← hrel3]
  ring

/-- Any `R`-submodule of `H_J³(R)` closed under all 6 partial derivatives and containing
`e₀ = [1 / (Δ₂₃ Δ₁₂ Δ₁₃)]` equals `⊤`. -/
private lemma d_submodule_eq_top {k : Type} [Field k] [CharZero k]
    (S : Submodule (PolyR k) (CechH3 (Δ₂₃ k) (Δ₁₂ k) (Δ₁₃ k)))
    (he0 : cech3Class (Δ₂₃ k) (Δ₁₂ k) (Δ₁₃ k) 1 1 1 1 ∈ S)
    (hD : ∀ (i : Fin 6) (y : CechH3 (Δ₂₃ k) (Δ₁₂ k) (Δ₁₃ k)),
      y ∈ S → derivH3 i (Δ₂₃_ne_zero k) (Δ₁₂_ne_zero k) (Δ₁₃_ne_zero k) y ∈ S) :
    S = ⊤ := by
  have hbasis : ∀ (c a b : ℕ), 1 ≤ c → 1 ≤ a → 1 ≤ b →
      cech3Class (Δ₂₃ k) (Δ₁₂ k) (Δ₁₃ k) 1 c a b ∈ S := by
    intro c a b hc ha hb
    obtain ⟨c', rfl⟩ := Nat.exists_eq_add_of_le' hc
    obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le' ha
    obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le' hb
    clear hc ha hb
    induction a' with
    | zero =>
      induction b' with
      | zero =>
        induction c' with
        | zero => simpa using he0
        | succ c' ihc =>
          have hmem : (MvPolynomial.C ((((c' + 1) * (1 + 1 + (c' + 1) - 1) : ℕ) : k)) : PolyR k) •
              cech3Class (Δ₂₃ k) (Δ₁₂ k) (Δ₁₃ k) 1 (c' + 1 + 1) 1 1 ∈ S := by
            rw [← cayley_omega23 (c := c' + 1) (a := 1) (b := 1) (by omega) le_rfl le_rfl]
            exact S.sub_mem (hD 1 _ (hD 5 _ ihc)) (hD 2 _ (hD 4 _ ihc))
          have hne : (((c' + 1) * (1 + 1 + (c' + 1) - 1) : ℕ) : k) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
          have hsc := S.smul_mem (MvPolynomial.C (((c' + 1) * (1 + 1 + (c' + 1) - 1) : ℕ) : k)⁻¹ : PolyR k) hmem
          rw [← mul_smul, ← map_mul, inv_mul_cancel₀ hne, map_one, one_smul] at hsc
          exact hsc
      | succ b' ihb =>
        have hmem : (MvPolynomial.C ((((b' + 1) * (1 + (b' + 1) + (c' + 1) - 1) : ℕ) : k)) : PolyR k) •
            cech3Class (Δ₂₃ k) (Δ₁₂ k) (Δ₁₃ k) 1 (c' + 1) 1 (b' + 1 + 1) ∈ S := by
          rw [← cayley_omega13 (c := c' + 1) (a := 1) (b := b' + 1) (by omega) le_rfl (by omega)]
          exact S.sub_mem (hD 0 _ (hD 5 _ ihb)) (hD 2 _ (hD 3 _ ihb))
        have hne : (((b' + 1) * (1 + (b' + 1) + (c' + 1) - 1) : ℕ) : k) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
        have hsc := S.smul_mem (MvPolynomial.C (((b' + 1) * (1 + (b' + 1) + (c' + 1) - 1) : ℕ) : k)⁻¹ : PolyR k) hmem
        rw [← mul_smul, ← map_mul, inv_mul_cancel₀ hne, map_one, one_smul] at hsc
        exact hsc
    | succ a' iha =>
      have hmem : (MvPolynomial.C ((((a' + 1) * ((a' + 1) + (b' + 1) + (c' + 1) - 1) : ℕ) : k)) : PolyR k) •
          cech3Class (Δ₂₃ k) (Δ₁₂ k) (Δ₁₃ k) 1 (c' + 1) (a' + 1 + 1) (b' + 1) ∈ S := by
        rw [← cayley_omega12 (c := c' + 1) (a := a' + 1) (b := b' + 1) (by omega) (by omega) (by omega)]
        exact S.sub_mem (hD 0 _ (hD 4 _ iha)) (hD 1 _ (hD 3 _ iha))
      have hne : (((a' + 1) * ((a' + 1) + (b' + 1) + (c' + 1) - 1) : ℕ) : k) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
      have hsc := S.smul_mem (MvPolynomial.C (((a' + 1) * ((a' + 1) + (b' + 1) + (c' + 1) - 1) : ℕ) : k)⁻¹ : PolyR k) hmem
      rw [← mul_smul, ← map_mul, inv_mul_cancel₀ hne, map_one, one_smul] at hsc
      exact hsc
  rw [eq_top_iff]
  intro y _
  obtain ⟨⟨z, r, m, rfl⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  by_cases hm : m = 0
  · subst hm
    have hz : Submodule.Quotient.mk ⟨algebraMap (PolyR k) (FracR k) r /
        (algebraMap (PolyR k) (FracR k) (Δ₂₃ k * Δ₁₂ k * Δ₁₃ k)) ^ 0, ⟨r, 0, rfl⟩⟩ =
        (0 : CechH3 (Δ₂₃ k) (Δ₁₂ k) (Δ₁₃ k)) := by
      refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
      exact Submodule.mem_sup_left (Submodule.mem_sup_left ⟨r, 0, by simp⟩)
    rw [hz]; exact S.zero_mem
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
    have heq : Submodule.Quotient.mk ⟨algebraMap (PolyR k) (FracR k) r /
        (algebraMap (PolyR k) (FracR k) (Δ₂₃ k * Δ₁₂ k * Δ₁₃ k)) ^ m, ⟨r, m, rfl⟩⟩ =
        r • cech3Class (Δ₂₃ k) (Δ₁₂ k) (Δ₁₃ k) 1 m m m := by
      rw [cech3Class_eq_mk (Δ₂₃_ne_zero k) (Δ₁₂_ne_zero k) (Δ₁₃_ne_zero k)]
      exact congrArg Submodule.Quotient.mk (Subtype.ext (by
        change algebraMap (PolyR k) (FracR k) r /
            (algebraMap (PolyR k) (FracR k) (Δ₂₃ k * Δ₁₂ k * Δ₁₃ k)) ^ m =
          r • (algebraMap (PolyR k) (FracR k) 1 /
            ((algebraMap (PolyR k) (FracR k) (Δ₂₃ k)) ^ m *
             (algebraMap (PolyR k) (FracR k) (Δ₁₂ k)) ^ m *
             (algebraMap (PolyR k) (FracR k) (Δ₁₃ k)) ^ m))
        rw [Algebra.smul_def]
        simp only [map_one, map_mul, mul_pow]
        rw [mul_one_div]))
    rw [heq]
    exact S.smul_mem r (hbasis m m m hm1 hm1 hm1)

private lemma inducedPhi_surjective (k : Type) [Field k] [CharZero k] :
    Function.Surjective (inducedPhi k) := by
  rw [← LinearMap.range_eq_top]
  apply d_submodule_eq_top
  · exact ⟨cech3Class (x₁ k) (y₁ k) (Δ₂₃ k) 1 1 1 2, inducedPhi_112 k⟩
  · rintro i _ ⟨y, rfl⟩
    exact ⟨derivH3 i (x₁_ne_zero k) (y₁_ne_zero k) (Δ₂₃_ne_zero k) y, inducedPhi_derivH3 i y⟩

/-! ### Part 5: Non-vanishing of `[1 / (x₁ y₁ Δ₂₃)]` in `H_I³(R)` (hence `Φ` is not injective) -/

private lemma cechI_111_ne_zero (k : Type) [Field k] :
    cech3Class (x₁ k) (y₁ k) (Δ₂₃ k) 1 1 1 1 ≠ 0 := by
  intro h0
  obtain ⟨m, hm1, p₁, p₂, p₃, heq⟩ :=
    cech3Class_eq_zero_imp (x₁_ne_zero k) (y₁_ne_zero k) (Δ₂₃_ne_zero k) h0
  let u₀ : MvPolynomial (Fin 3) k := MvPolynomial.X 0
  let u₁ : MvPolynomial (Fin 3) k := MvPolynomial.X 1
  let u₂ : MvPolynomial (Fin 3) k := MvPolynomial.X 2
  let φ : PolyR k →ₐ[k] MvPolynomial (Fin 3) k := MvPolynomial.aeval ![u₀, 1, 0, u₁, 0, u₂]
  have hφ := congrArg φ heq
  have hx1 : φ (x₁ k) = u₀ := by simp [φ, x₁]
  have hy1 : φ (y₁ k) = u₁ := by simp [φ, y₁]
  have hd23 : φ (Δ₂₃ k) = u₂ := by simp [φ, Δ₂₃, x₂, x₃, y₂, y₃]
  simp only [map_add, map_mul, map_pow, hx1, hy1, hd23] at hφ
  let β : Fin 3 →₀ ℕ := Finsupp.single 0 (m - 1) + Finsupp.single 1 (m - 1) + Finsupp.single 2 (m - 1)
  have hcoeff := congrArg (MvPolynomial.coeff β) hφ
  have hmono : (u₀ * u₁ * u₂) ^ (m - 1) = MvPolynomial.monomial β (1 : k) := by
    simp only [u₀, u₁, u₂, mul_pow, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul,
      mul_one, β]
  have hlhs : MvPolynomial.coeff β ((u₀ * u₁ * u₂) ^ (m - 1)) = 1 := by
    rw [hmono, MvPolynomial.coeff_monomial, if_pos rfl]
  have hvan : ∀ (j : Fin 3) (q : MvPolynomial (Fin 3) k),
      MvPolynomial.coeff β (q * (MvPolynomial.X j) ^ m) = 0 := by
    intro j q
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_mul_monomial']
    have hnot : ¬ (Finsupp.single j m ≤ β) := by
      intro hle
      have hj := hle j
      fin_cases j <;> (simp [β] at hj; omega)
    simp [hnot]
  rw [hlhs, MvPolynomial.coeff_add, MvPolynomial.coeff_add,
      show u₀ = MvPolynomial.X 0 from rfl, show u₁ = MvPolynomial.X 1 from rfl,
      show u₂ = MvPolynomial.X 2 from rfl, hvan 0, hvan 1, hvan 2, add_zero, add_zero] at hcoeff
  exact one_ne_zero hcoeff

private lemma inducedPhi_not_injective (k : Type) [Field k] :
    ¬ Function.Injective (inducedPhi k) := by
  intro hinj
  apply cechI_111_ne_zero k
  apply hinj
  rw [inducedPhi_111, map_zero]

/-! ### Part 6: Non-vanishing of `e₀ = [1 / (Δ₂₃ Δ₁₂ Δ₁₃)]` via `sl₂` Reynolds + Elementary FFT -/

private def degX (β : Fin 6 →₀ ℕ) : ℕ := β 0 + β 1 + β 2
private def degY (β : Fin 6 →₀ ℕ) : ℕ := β 3 + β 4 + β 5

private def IsBihomog {k : Type} [Field k] (p : PolyR k) (a b : ℕ) : Prop :=
  ∀ β ∈ p.support, degX β = a ∧ degY β = b

private lemma isBihomog_zero {k : Type} [Field k] (a b : ℕ) : IsBihomog (0 : PolyR k) a b := by
  intro β hβ; simp at hβ

private lemma isBihomog_add {k : Type} [Field k] {p q : PolyR k} {a b : ℕ}
    (hp : IsBihomog p a b) (hq : IsBihomog q a b) : IsBihomog (p + q) a b := by
  intro β hβ
  rcases Finset.mem_union.mp (MvPolynomial.support_add hβ) with h | h
  · exact hp β h
  · exact hq β h

private lemma isBihomog_smul_C {k : Type} [Field k] {p : PolyR k} {a b : ℕ} (c : k)
    (hp : IsBihomog p a b) : IsBihomog (MvPolynomial.C c * p) a b := by
  intro β hβ
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hβ
  exact hp β (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hβ))

private lemma isBihomog_mul {k : Type} [Field k] {p q : PolyR k} {a₁ b₁ a₂ b₂ : ℕ}
    (hp : IsBihomog p a₁ b₁) (hq : IsBihomog q a₂ b₂) :
    IsBihomog (p * q) (a₁ + a₂) (b₁ + b₂) := by
  intro β hβ
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hβ
  obtain ⟨xy, hxy, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hβ
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hxy
  have h1 := hp xy.1 (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne))
  have h2 := hq xy.2 (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne))
  rw [← hxy]
  simp only [degX, degY, Finsupp.add_apply] at h1 h2 ⊢
  omega

private lemma isBihomog_pow {k : Type} [Field k] {p : PolyR k} {a b : ℕ}
    (hp : IsBihomog p a b) (m : ℕ) : IsBihomog (p ^ m) (m * a) (m * b) := by
  classical
  induction m with
  | zero =>
    intro β hβ
    have h1 : (1 : PolyR k) = MvPolynomial.monomial 0 1 := by
      rw [MvPolynomial.monomial_zero', map_one]
    rw [pow_zero, h1, MvPolynomial.support_monomial] at hβ
    split_ifs at hβ with h0
    · simp at hβ
    · rw [Finset.mem_singleton] at hβ; subst hβ; simp [degX, degY]
  | succ m ihm =>
    rw [pow_succ']
    have := isBihomog_mul hp ihm
    simpa [Nat.succ_mul, add_comm] using this

private lemma isBihomog_Δ₁₂ (k : Type) [Field k] : IsBihomog (Δ₁₂ k) 1 1 := by
  classical
  intro β hβ
  have h1 : IsBihomog (x₁ k * y₂ k) 1 1 := by
    intro γ hγ
    have heq : x₁ k * y₂ k = MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 4 1) (1 : k) := by
      simp [x₁, y₂, MvPolynomial.X, MvPolynomial.monomial_mul]
    rw [heq, MvPolynomial.support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hγ
    subst hγ; simp [degX, degY]
  have h2 : IsBihomog (-(x₂ k * y₁ k)) 1 1 := by
    intro γ hγ
    have heq : -(x₂ k * y₁ k) = MvPolynomial.monomial (Finsupp.single 1 1 + Finsupp.single 3 1) (-1 : k) := by
      simp [x₂, y₁, MvPolynomial.X, MvPolynomial.monomial_mul]
    rw [heq, MvPolynomial.support_monomial, if_neg (neg_ne_zero.mpr one_ne_zero),
        Finset.mem_singleton] at hγ
    subst hγ; simp [degX, degY]
  exact isBihomog_add h1 h2 β (by simpa [Δ₁₂, sub_eq_add_neg] using hβ)

private lemma isBihomog_Δ₁₃ (k : Type) [Field k] : IsBihomog (Δ₁₃ k) 1 1 := by
  classical
  intro β hβ
  have h1 : IsBihomog (x₁ k * y₃ k) 1 1 := by
    intro γ hγ
    have heq : x₁ k * y₃ k = MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 5 1) (1 : k) := by
      simp [x₁, y₃, MvPolynomial.X, MvPolynomial.monomial_mul]
    rw [heq, MvPolynomial.support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hγ
    subst hγ; simp [degX, degY]
  have h2 : IsBihomog (-(x₃ k * y₁ k)) 1 1 := by
    intro γ hγ
    have heq : -(x₃ k * y₁ k) = MvPolynomial.monomial (Finsupp.single 2 1 + Finsupp.single 3 1) (-1 : k) := by
      simp [x₃, y₁, MvPolynomial.X, MvPolynomial.monomial_mul]
    rw [heq, MvPolynomial.support_monomial, if_neg (neg_ne_zero.mpr one_ne_zero),
        Finset.mem_singleton] at hγ
    subst hγ; simp [degX, degY]
  exact isBihomog_add h1 h2 β (by simpa [Δ₁₃, sub_eq_add_neg] using hβ)

private lemma isBihomog_Δ₂₃ (k : Type) [Field k] : IsBihomog (Δ₂₃ k) 1 1 := by
  classical
  intro β hβ
  have h1 : IsBihomog (x₂ k * y₃ k) 1 1 := by
    intro γ hγ
    have heq : x₂ k * y₃ k = MvPolynomial.monomial (Finsupp.single 1 1 + Finsupp.single 5 1) (1 : k) := by
      simp [x₂, y₃, MvPolynomial.X, MvPolynomial.monomial_mul]
    rw [heq, MvPolynomial.support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hγ
    subst hγ; simp [degX, degY]
  have h2 : IsBihomog (-(x₃ k * y₂ k)) 1 1 := by
    intro γ hγ
    have heq : -(x₃ k * y₂ k) = MvPolynomial.monomial (Finsupp.single 2 1 + Finsupp.single 4 1) (-1 : k) := by
      simp [x₃, y₂, MvPolynomial.X, MvPolynomial.monomial_mul]
    rw [heq, MvPolynomial.support_monomial, if_neg (neg_ne_zero.mpr one_ne_zero),
        Finset.mem_singleton] at hγ
    subst hγ; simp [degX, degY]
  exact isBihomog_add h1 h2 β (by simpa [Δ₂₃, sub_eq_add_neg] using hβ)

private noncomputable def bihomogPart {k : Type} [Field k] (a b : ℕ) (p : PolyR k) : PolyR k :=
  ∑ β ∈ p.support.filter (fun β => degX β = a ∧ degY β = b),
    MvPolynomial.monomial β (MvPolynomial.coeff β p)

private lemma coeff_bihomogPart {k : Type} [Field k] (a b : ℕ) (p : PolyR k) (β : Fin 6 →₀ ℕ) :
    MvPolynomial.coeff β (bihomogPart a b p) =
      if degX β = a ∧ degY β = b then MvPolynomial.coeff β p else 0 := by
  classical
  unfold bihomogPart
  rw [MvPolynomial.coeff_sum]
  by_cases h : degX β = a ∧ degY β = b
  · rw [if_pos h]
    by_cases hmem : β ∈ p.support
    · rw [Finset.sum_eq_single β]
      · simp
      · intro γ _ hne; simp [MvPolynomial.coeff_monomial, hne]
      · intro hn; exact (hn (Finset.mem_filter.mpr ⟨hmem, h⟩)).elim
    · have hp0 : MvPolynomial.coeff β p = 0 := MvPolynomial.notMem_support_iff.mp hmem
      rw [hp0]
      apply Finset.sum_eq_zero; intro γ hγ
      have hne : γ ≠ β := fun he => hmem (he ▸ (Finset.mem_filter.mp hγ).1)
      simp [MvPolynomial.coeff_monomial, hne]
  · rw [if_neg h]
    apply Finset.sum_eq_zero; intro γ hγ
    have hne : γ ≠ β := fun he => h (he ▸ (Finset.mem_filter.mp hγ).2)
    simp [MvPolynomial.coeff_monomial, hne]

private lemma isBihomog_bihomogPart {k : Type} [Field k] (a b : ℕ) (p : PolyR k) :
    IsBihomog (bihomogPart a b p) a b := by
  intro β hβ
  rw [MvPolynomial.mem_support_iff, coeff_bihomogPart] at hβ
  split_ifs at hβ with h
  · exact h
  · exact (hβ rfl).elim

private lemma bihomogPart_eq_self {k : Type} [Field k] {a b : ℕ} {p : PolyR k}
    (hp : IsBihomog p a b) : bihomogPart a b p = p := by
  ext β
  rw [coeff_bihomogPart]
  split_ifs with h
  · rfl
  · symm
    by_contra hne
    exact h (hp β (MvPolynomial.mem_support_iff.mpr hne))

private lemma bihomogPart_add {k : Type} [Field k] (a b : ℕ) (p q : PolyR k) :
    bihomogPart a b (p + q) = bihomogPart a b p + bihomogPart a b q := by
  ext β; simp only [MvPolynomial.coeff_add, coeff_bihomogPart]; split_ifs <;> simp

private lemma bihomogPart_mul_homog {k : Type} [Field k] {a₁ b₁ a₂ b₂ : ℕ}
    {p q : PolyR k} (hq : IsBihomog q a₂ b₂) :
    bihomogPart (a₁ + a₂) (b₁ + b₂) (p * q) = bihomogPart a₁ b₁ p * q := by
  ext β
  rw [coeff_bihomogPart, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  split_ifs with hβ
  · apply Finset.sum_congr rfl
    intro xy hxy
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hxy
    by_cases hq0 : MvPolynomial.coeff xy.2 q = 0
    · simp [hq0]
    · have h2 := hq xy.2 (MvPolynomial.mem_support_iff.mpr hq0)
      have h1 : degX xy.1 = a₁ ∧ degY xy.1 = b₁ := by
        rw [← hxy] at hβ
        simp only [degX, degY, Finsupp.add_apply] at hβ h2 ⊢
        omega
      rw [coeff_bihomogPart, if_pos h1]
  · symm
    apply Finset.sum_eq_zero
    intro xy hxy
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hxy
    by_cases hq0 : MvPolynomial.coeff xy.2 q = 0
    · simp [hq0]
    · have h2 := hq xy.2 (MvPolynomial.mem_support_iff.mpr hq0)
      rw [coeff_bihomogPart]
      split_ifs with h1
      · exfalso; apply hβ
        rw [← hxy]
        simp only [degX, degY, Finsupp.add_apply] at h1 h2 ⊢
        omega
      · simp

/-- The `sl₂` derivations `E`, `F`, `H` acting on `PolyR k`. -/
private noncomputable def slE {k : Type} [Field k] : PolyR k →ₗ[k] PolyR k :=
  (LinearMap.mulLeft k (x₁ k)).comp (MvPolynomial.pderiv 3).toLinearMap +
  (LinearMap.mulLeft k (x₂ k)).comp (MvPolynomial.pderiv 4).toLinearMap +
  (LinearMap.mulLeft k (x₃ k)).comp (MvPolynomial.pderiv 5).toLinearMap

private noncomputable def slF {k : Type} [Field k] : PolyR k →ₗ[k] PolyR k :=
  (LinearMap.mulLeft k (y₁ k)).comp (MvPolynomial.pderiv 0).toLinearMap +
  (LinearMap.mulLeft k (y₂ k)).comp (MvPolynomial.pderiv 1).toLinearMap +
  (LinearMap.mulLeft k (y₃ k)).comp (MvPolynomial.pderiv 2).toLinearMap

private noncomputable def slH {k : Type} [Field k] : PolyR k →ₗ[k] PolyR k :=
  ((LinearMap.mulLeft k (x₁ k)).comp (MvPolynomial.pderiv 0).toLinearMap +
   (LinearMap.mulLeft k (x₂ k)).comp (MvPolynomial.pderiv 1).toLinearMap +
   (LinearMap.mulLeft k (x₃ k)).comp (MvPolynomial.pderiv 2).toLinearMap) -
  ((LinearMap.mulLeft k (y₁ k)).comp (MvPolynomial.pderiv 3).toLinearMap +
   (LinearMap.mulLeft k (y₂ k)).comp (MvPolynomial.pderiv 4).toLinearMap +
   (LinearMap.mulLeft k (y₃ k)).comp (MvPolynomial.pderiv 5).toLinearMap)

private lemma slE_mul {k : Type} [Field k] (p q : PolyR k) :
    slE (p * q) = slE p * q + p * slE q := by
  simp only [slE, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    Derivation.coeFn_coe, MvPolynomial.pderiv_mul]
  ring

private lemma slF_mul {k : Type} [Field k] (p q : PolyR k) :
    slF (p * q) = slF p * q + p * slF q := by
  simp only [slF, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    Derivation.coeFn_coe, MvPolynomial.pderiv_mul]
  ring

private lemma slE_deltas (k : Type) [Field k] :
    slE (Δ₁₂ k) = 0 ∧ slE (Δ₁₃ k) = 0 ∧ slE (Δ₂₃ k) = 0 := by
  have h12 := pderiv_Δ₁₂ (k := k)
  have h13 := pderiv_Δ₁₃ (k := k)
  have h23 := pderiv_Δ₂₃ (k := k)
  refine ⟨?_, ?_, ?_⟩ <;>
    (simp only [slE, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      Derivation.coeFn_coe, h12, h13, h23]; ring)

private lemma slF_deltas (k : Type) [Field k] :
    slF (Δ₁₂ k) = 0 ∧ slF (Δ₁₃ k) = 0 ∧ slF (Δ₂₃ k) = 0 := by
  have h12 := pderiv_Δ₁₂ (k := k)
  have h13 := pderiv_Δ₁₃ (k := k)
  have h23 := pderiv_Δ₂₃ (k := k)
  refine ⟨?_, ?_, ?_⟩ <;>
    (simp only [slF, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      Derivation.coeFn_coe, h12, h13, h23]; ring)

private lemma slE_slF_comm {k : Type} [Field k] (p : PolyR k) :
    slE (slF p) - slF (slE p) = slH p := by
  simp only [slE, slF, slH, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, Derivation.coeFn_coe, map_add, MvPolynomial.pderiv_mul]
  have hpv : ∀ (i j : Fin 6), MvPolynomial.pderiv i (MvPolynomial.X j : PolyR k) =
      if i = j then 1 else 0 := fun i j => by
    rw [MvPolynomial.pderiv_X, Pi.single_apply]
    by_cases h : i = j <;> simp [h, eq_comm]
  simp only [x₁, x₂, x₃, y₁, y₂, y₃, hpv, Fin.reduceEq, ↓reduceIte]
  have hc03 := pderiv_comm_poly 3 0 p
  have hc13 := pderiv_comm_poly 3 1 p
  have hc23 := pderiv_comm_poly 3 2 p
  have hc04 := pderiv_comm_poly 4 0 p
  have hc14 := pderiv_comm_poly 4 1 p
  have hc24 := pderiv_comm_poly 4 2 p
  have hc05 := pderiv_comm_poly 5 0 p
  have hc15 := pderiv_comm_poly 5 1 p
  have hc25 := pderiv_comm_poly 5 2 p
  rw [hc03, hc13, hc23, hc04, hc14, hc24, hc05, hc15, hc25]
  ring

private lemma slH_of_isBihomog {k : Type} [Field k] {p : PolyR k} {a b : ℕ}
    (hp : IsBihomog p a b) : slH p = ((a : k) - (b : k)) • p := by
  have hmono : ∀ (β : Fin 6 →₀ ℕ) (c : k),
      slH (MvPolynomial.monomial β c) =
        ((degX β : k) - (degY β : k)) • MvPolynomial.monomial β c := by
    intro β c
    have hx : ∀ i : Fin 6, MvPolynomial.X i * MvPolynomial.pderiv i (MvPolynomial.monomial β c) =
        ((β i : k)) • MvPolynomial.monomial β c := by
      intro i
      rw [MvPolynomial.pderiv_monomial]
      by_cases hi : β i = 0
      · simp [hi]
      · rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
        have hadd : Finsupp.single i (1 : ℕ) + (β - Finsupp.single i 1) = β := by
          ext j; by_cases hj : j = i
          · subst hj; simp; omega
          · simp [Finsupp.single_eq_of_ne hj]
        rw [hadd, MvPolynomial.smul_monomial, smul_eq_mul, mul_comm]
    simp only [slH, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, Derivation.coeFn_coe, x₁, x₂, x₃, y₁, y₂, y₃, hx]
    simp only [degX, degY, Nat.cast_add]
    rw [← add_smul, ← add_smul, ← add_smul, ← add_smul, ← sub_smul]
  rw [MvPolynomial.as_sum p, map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro β hβ
  rw [hmono, (hp β hβ).1, (hp β hβ).2]

private lemma isBihomog_slE {k : Type} [Field k] {p : PolyR k} {a b : ℕ}
    (hp : IsBihomog p a b) (hb : 1 ≤ b) : IsBihomog (slE p) (a + 1) (b - 1) := by
  have hterm : ∀ (i j : Fin 6), (i = 0 ∨ i = 1 ∨ i = 2) → (j = 3 ∨ j = 4 ∨ j = 5) →
      IsBihomog (MvPolynomial.X i * MvPolynomial.pderiv j p) (a + 1) (b - 1) := by
    intro i j hi hj
    rw [MvPolynomial.as_sum p, map_sum, Finset.mul_sum]
    have hsum : ∀ (s : Finset (Fin 6 →₀ ℕ)), (∀ β ∈ s, β ∈ p.support) →
        IsBihomog (∑ β ∈ s, MvPolynomial.X i *
          MvPolynomial.pderiv j (MvPolynomial.monomial β (MvPolynomial.coeff β p))) (a + 1) (b - 1) := by
      intro s hs
      classical
      induction s using Finset.induction with
      | empty => simpa using isBihomog_zero (a + 1) (b - 1)
      | insert β t hβt iht =>
        rw [Finset.sum_insert hβt]
        apply isBihomog_add _ (iht fun γ hγ => hs γ (Finset.mem_insert_of_mem hγ))
        have hβ := hp β (hs β (Finset.mem_insert_self β t))
        rw [MvPolynomial.pderiv_monomial, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
        intro γ hγ
        rw [MvPolynomial.support_monomial] at hγ
        split_ifs at hγ with h0
        · simp at hγ
        · rw [Finset.mem_singleton] at hγ; subst hγ
          have hbj : β j ≠ 0 := fun h => h0 (by simp [h])
          rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
            (simp only [degX, degY, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply,
              Fin.reduceEq, ↓reduceIte] at hβ ⊢; omega)
    exact hsum p.support fun _ h => h
  exact isBihomog_add
    (isBihomog_add (hterm 0 3 (Or.inl rfl) (Or.inl rfl))
      (hterm 1 4 (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))))
    (hterm 2 5 (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl)))

private lemma slE_eq_zero_of_degY_zero {k : Type} [Field k] {p : PolyR k} {a : ℕ}
    (hp : IsBihomog p a 0) : slE p = 0 := by
  have hpd : ∀ (j : Fin 6), (j = 3 ∨ j = 4 ∨ j = 5) → MvPolynomial.pderiv j p = 0 := by
    intro j hj
    rw [MvPolynomial.as_sum p, map_sum]
    apply Finset.sum_eq_zero
    intro β hβ
    have h0 := (hp β hβ).2
    rw [MvPolynomial.pderiv_monomial]
    have hbj : β j = 0 := by
      rcases hj with rfl | rfl | rfl <;> (simp only [degY] at h0; omega)
    simp [hbj]
  simp [slE, hpd 3 (Or.inl rfl), hpd 4 (Or.inr (Or.inl rfl)), hpd 5 (Or.inr (Or.inr rfl))]

private lemma isBihomog_slF {k : Type} [Field k] {p : PolyR k} {a b : ℕ}
    (hp : IsBihomog p a b) (ha : 1 ≤ a) : IsBihomog (slF p) (a - 1) (b + 1) := by
  have hterm : ∀ (i j : Fin 6), (i = 3 ∨ i = 4 ∨ i = 5) → (j = 0 ∨ j = 1 ∨ j = 2) →
      IsBihomog (MvPolynomial.X i * MvPolynomial.pderiv j p) (a - 1) (b + 1) := by
    intro i j hi hj
    rw [MvPolynomial.as_sum p, map_sum, Finset.mul_sum]
    have hsum : ∀ (s : Finset (Fin 6 →₀ ℕ)), (∀ β ∈ s, β ∈ p.support) →
        IsBihomog (∑ β ∈ s, MvPolynomial.X i *
          MvPolynomial.pderiv j (MvPolynomial.monomial β (MvPolynomial.coeff β p))) (a - 1) (b + 1) := by
      intro s hs
      classical
      induction s using Finset.induction with
      | empty => simpa using isBihomog_zero (a - 1) (b + 1)
      | insert β t hβt iht =>
        rw [Finset.sum_insert hβt]
        apply isBihomog_add _ (iht fun γ hγ => hs γ (Finset.mem_insert_of_mem hγ))
        have hβ := hp β (hs β (Finset.mem_insert_self β t))
        rw [MvPolynomial.pderiv_monomial, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
        intro γ hγ
        rw [MvPolynomial.support_monomial] at hγ
        split_ifs at hγ with h0
        · simp at hγ
        · rw [Finset.mem_singleton] at hγ; subst hγ
          have hbj : β j ≠ 0 := fun h => h0 (by simp [h])
          rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
            (simp only [degX, degY, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply,
              Fin.reduceEq, ↓reduceIte] at hβ ⊢; omega)
    exact hsum p.support fun _ h => h
  exact isBihomog_add
    (isBihomog_add (hterm 3 0 (Or.inl rfl) (Or.inl rfl))
      (hterm 4 1 (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))))
    (hterm 5 2 (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl)))

private lemma slE_iter_isBihomog {k : Type} [Field k] :
    ∀ (m : ℕ) {p : PolyR k} {a b : ℕ}, IsBihomog p a b → m ≤ b →
      IsBihomog (slE^[m] p) (a + m) (b - m) := by
  intro m
  induction m with
  | zero => intro p a b hp _; simpa using hp
  | succ m ihm =>
    intro p a b hp hm
    rw [Function.iterate_succ_apply']
    have h1 := ihm hp (by omega)
    have h2 := isBihomog_slE h1 (by omega)
    simpa [Nat.add_assoc, Nat.sub_sub] using h2

private lemma slE_iter_eq_zero {k : Type} [Field k] {p : PolyR k} {a b : ℕ}
    (hp : IsBihomog p a b) : slE^[b + 1] p = 0 := by
  rw [Function.iterate_succ_apply']
  have h := slE_iter_isBihomog b hp le_rfl
  rw [Nat.sub_self] at h
  exact slE_eq_zero_of_degY_zero h

private lemma slE_iter_slF_comm {k : Type} [Field k] :
    ∀ (m : ℕ) {p : PolyR k} {a b : ℕ}, IsBihomog p a b →
      slE^[m + 1] (slF p) =
        slF (slE^[m + 1] p) +
          (((m + 1 : ℕ) : k) * ((a : k) - (b : k) + (m : k))) • slE^[m] p := by
  intro m
  induction m with
  | zero =>
    intro p a b hp
    simp only [Nat.zero_add, Function.iterate_one, Function.iterate_zero, id_eq, Nat.cast_zero,
      add_zero, Nat.cast_one, one_mul]
    have h := slE_slF_comm p
    rw [slH_of_isBihomog hp] at h
    linear_combination h
  | succ m ihm =>
    intro p a b hp
    rw [Function.iterate_succ_apply' slE (m + 1) (slF p), ihm hp, map_add, map_smul]
    have hcomm := slE_slF_comm (slE^[m + 1] p)
    have hH : slH (slE^[m + 1] p) =
        (((a : k) - (b : k) + 2 * ((m + 1 : ℕ) : k))) • slE^[m + 1] p := by
      by_cases hle : m + 1 ≤ b
      · have hbi := slE_iter_isBihomog (m + 1) hp hle
        rw [slH_of_isBihomog hbi]
        congr 1
        rw [Nat.cast_add, Nat.cast_sub hle]; ring
      · have h0 : slE^[m + 1] p = 0 := by
          have : m + 1 = (m - b) + (b + 1) := by omega
          rw [this, Function.iterate_add_apply, slE_iter_eq_zero hp]
          clear this hle hcomm ihm hp
          induction (m - b) with
          | zero => rfl
          | succ n ihn => rw [Function.iterate_succ_apply', ihn, map_zero]
        rw [h0, map_zero, smul_zero]
    rw [hH] at hcomm
    have hstep : slE (slF (slE^[m + 1] p)) =
        slF (slE (slE^[m + 1] p)) + (((a : k) - (b : k) + 2 * ((m + 1 : ℕ) : k))) • slE^[m + 1] p := by
      linear_combination hcomm
    rw [hstep, ← Function.iterate_succ_apply' slE (m + 1) p, ← Function.iterate_succ_apply' slE m p]
    rw [add_assoc, ← add_smul]
    congr 2
    push_cast; ring

/-- Recursive polynomial Reynolds operator `R_m : PolyR k →ₗ[k] PolyR k`. -/
private noncomputable def reynolds {k : Type} [Field k] : ℕ → PolyR k →ₗ[k] PolyR k
  | 0 => LinearMap.id
  | m + 1 => (reynolds m).comp (LinearMap.id - ((((m + 1) * (m + 2) : ℕ) : k)⁻¹) • (slF.comp slE))

private lemma reynolds_mul_inv {k : Type} [Field k] (m : ℕ) {c : PolyR k}
    (hEc : slE c = 0) (hFc : slF c = 0) (p : PolyR k) :
    reynolds m (c * p) = c * reynolds m p := by
  induction m generalizing p with
  | zero => rfl
  | succ m ihm =>
    simp only [reynolds, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.smul_apply]
    have hFE : slF (slE (c * p)) = c * slF (slE p) := by
      rw [slE_mul, hEc, zero_mul, zero_add, slF_mul, hFc, zero_mul, zero_add]
    have hmul_smul : ∀ (a : k) (u v : PolyR k), a • (u * v) = u * (a • v) := fun a u v => by
      rw [Algebra.smul_def, Algebra.smul_def]; ring
    rw [hFE, hmul_smul, ← mul_sub]
    exact ihm _

private lemma reynolds_isBihomog {k : Type} [Field k] :
    ∀ (m r : ℕ) {p : PolyR k}, IsBihomog p r r → IsBihomog (reynolds m p) r r := by
  intro m
  induction m with
  | zero => intro r p hp; exact hp
  | succ m ihm =>
    intro r p hp
    simp only [reynolds, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.smul_apply]
    apply ihm
    by_cases hr : r = 0
    · subst hr
      rw [slE_eq_zero_of_degY_zero hp, map_zero, smul_zero, sub_zero]; exact hp
    · have h1 := isBihomog_slE hp (by omega)
      have h2 := isBihomog_slF h1 (by omega)
      have h3 : IsBihomog (slF (slE p)) r r := by
        simpa [Nat.add_sub_cancel, Nat.sub_add_cancel (show 1 ≤ r by omega)] using h2
      have hneg : IsBihomog (-((((m + 1) * (m + 2) : ℕ) : k)⁻¹ • slF (slE p))) r r := by
        have : -((((m + 1) * (m + 2) : ℕ) : k)⁻¹ • slF (slE p)) =
            MvPolynomial.C (-(((m + 1) * (m + 2) : ℕ) : k)⁻¹) * slF (slE p) := by
          rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_neg]; ring
        rw [this]; exact isBihomog_smul_C _ h3
      rw [sub_eq_add_neg]; exact isBihomog_add hp hneg

private lemma slE_reynolds_eq_zero {k : Type} [Field k] [CharZero k] :
    ∀ (m r : ℕ) {p : PolyR k}, IsBihomog p r r → slE^[m + 1] p = 0 → slE (reynolds m p) = 0 := by
  intro m
  induction m with
  | zero => intro r p _ h; simpa [reynolds] using h
  | succ m ihm =>
    intro r p hp hkill
    simp only [reynolds, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.smul_apply]
    have hstep_bi : IsBihomog (p - (((m + 1) * (m + 2) : ℕ) : k)⁻¹ • slF (slE p)) r r := by
      by_cases hr : r = 0
      · subst hr; rw [slE_eq_zero_of_degY_zero hp, map_zero, smul_zero, sub_zero]; exact hp
      · have h1 := isBihomog_slE hp (by omega)
        have h2 := isBihomog_slF h1 (by omega)
        have h3 : IsBihomog (slF (slE p)) r r := by
          simpa [Nat.add_sub_cancel, Nat.sub_add_cancel (show 1 ≤ r by omega)] using h2
        rw [sub_eq_add_neg]
        apply isBihomog_add hp
        have : -((((m + 1) * (m + 2) : ℕ) : k)⁻¹ • slF (slE p)) =
            MvPolynomial.C (-(((m + 1) * (m + 2) : ℕ) : k)⁻¹) * slF (slE p) := by
          rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_neg]; ring
        rw [this]; exact isBihomog_smul_C _ h3
    apply ihm r hstep_bi
    by_cases hr : r = 0
    · subst hr
      rw [slE_eq_zero_of_degY_zero hp, map_zero, smul_zero, sub_zero]
      rw [Function.iterate_succ_apply, slE_eq_zero_of_degY_zero hp]
      clear ihm hstep_bi hkill hp
      induction m with
      | zero => rfl
      | succ n ihn => rw [Function.iterate_succ_apply', ihn, map_zero]
    · have hEbi : IsBihomog (slE p) (r + 1) (r - 1) := isBihomog_slE hp (by omega)
      have hiter_sub : ∀ (n : ℕ) (u v : PolyR k) (c : k),
          slE^[n] (u - c • v) = slE^[n] u - c • slE^[n] v := by
        intro n u v c
        induction n with
        | zero => rfl
        | succ n ihn =>
          rw [Function.iterate_succ_apply', ihn, map_sub, map_smul,
              ← Function.iterate_succ_apply' slE n u, ← Function.iterate_succ_apply' slE n v]
      rw [hiter_sub, slE_iter_slF_comm m hEbi]
      have hEkill : slE^[m + 1] (slE p) = 0 := by
        rwa [← Function.iterate_succ_apply slE (m + 1) p]
      rw [hEkill, map_zero, zero_add]
      have hcoeff : (((m + 1 : ℕ) : k) * (((r + 1 : ℕ) : k) - ((r - 1 : ℕ) : k) + (m : k))) =
          (((m + 1) * (m + 2) : ℕ) : k) := by
        have hr1 : 1 ≤ r := by omega
        rw [Nat.cast_sub hr1]; push_cast; ring
      rw [hcoeff, smul_smul]
      have hne : (((m + 1) * (m + 2) : ℕ) : k) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.succ_ne_zero m) (Nat.succ_ne_zero (m + 1)))
      rw [inv_mul_cancel₀ hne, one_smul, ← Function.iterate_succ_apply slE m p, sub_self]

private lemma sl2_fft_scale {k : Type} [Field k] (p : PolyR k) (a' b' : ℕ) (hp : IsBihomog p a' b') :
    MvPolynomial.aeval ![x₁ k, x₂ k, x₃ k, y₁ k, Δ₁₂ k, Δ₁₃ k]
      (MvPolynomial.aeval ![x₁ k, x₂ k, x₃ k, x₁ k * y₁ k, y₂ k + x₂ k * y₁ k, y₃ k + x₃ k * y₁ k] p) =
      (x₁ k) ^ b' * p := by
  let evS : PolyR k →ₐ[k] PolyR k := MvPolynomial.aeval ![x₁ k, x₂ k, x₃ k, y₁ k, Δ₁₂ k, Δ₁₃ k]
  let g : Fin 6 → PolyR k := ![x₁ k, x₂ k, x₃ k, x₁ k * y₁ k, y₂ k + x₂ k * y₁ k, y₃ k + x₃ k * y₁ k]
  have hcomp : evS.comp (MvPolynomial.aeval g) =
      MvPolynomial.aeval ![x₁ k, x₂ k, x₃ k, x₁ k * y₁ k, x₁ k * y₂ k, x₁ k * y₃ k] := by
    apply MvPolynomial.algHom_ext; intro i
    fin_cases i <;> (simp [evS, g, x₁, x₂, x₃, y₁, y₂, y₃, Δ₁₂, Δ₁₃]; try ring)
  have happ : evS (MvPolynomial.aeval g p) =
      MvPolynomial.aeval ![x₁ k, x₂ k, x₃ k, x₁ k * y₁ k, x₁ k * y₂ k, x₁ k * y₃ k] p :=
    congrArg (fun (f : PolyR k →ₐ[k] PolyR k) => f p) hcomp
  rw [show MvPolynomial.aeval ![x₁ k, x₂ k, x₃ k, y₁ k, Δ₁₂ k, Δ₁₃ k] (MvPolynomial.aeval g p) =
      evS (MvPolynomial.aeval g p) from rfl, happ, MvPolynomial.as_sum p, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro β hβ
  have hdeg := (hp β hβ).2
  rw [MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq, Algebra.algebraMap_eq_smul_one,
      MvPolynomial.smul_eq_C_mul, mul_one]
  have hprod : (β.prod fun i e =>
      (![x₁ k, x₂ k, x₃ k, x₁ k * y₁ k, x₁ k * y₂ k, x₁ k * y₃ k] i) ^ e) =
      (x₁ k) ^ (degY β) * (β.prod fun i e => (MvPolynomial.X i : PolyR k) ^ e) := by
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
        Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
    simp only [Fin.prod_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      degY, x₁, x₂, x₃, y₁, y₂, y₃, mul_pow, pow_add]
    ring
  rw [hprod, hdeg]; ring

private lemma sl2_fft_step1 {k : Type} [Field k] [CharZero k] {r : ℕ} {q : PolyR k}
    (hq_bi : IsBihomog q r r) (hqE : slE q = 0) :
    (x₁ k) ^ r * q =
      MvPolynomial.aeval ![x₁ k, x₂ k, x₃ k, (0 : PolyR k), Δ₁₂ k, Δ₁₃ k] q := by
  let g : Fin 6 → PolyR k := ![x₁ k, x₂ k, x₃ k, x₁ k * y₁ k, y₂ k + x₂ k * y₁ k, y₃ k + x₃ k * y₁ k]
  let P : PolyR k := MvPolynomial.aeval g q
  let evS : PolyR k →ₐ[k] PolyR k := MvPolynomial.aeval ![x₁ k, x₂ k, x₃ k, y₁ k, Δ₁₂ k, Δ₁₃ k]
  have hevS_P : evS P = (x₁ k) ^ r * q := sl2_fft_scale q r r hq_bi
  have hchain : ∀ p : PolyR k,
      MvPolynomial.pderiv 3 (MvPolynomial.aeval g p) =
        x₁ k * MvPolynomial.aeval g (MvPolynomial.pderiv 3 p) +
        x₂ k * MvPolynomial.aeval g (MvPolynomial.pderiv 4 p) +
        x₃ k * MvPolynomial.aeval g (MvPolynomial.pderiv 5 p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c => simp
    | add p₁ p₂ h₁ h₂ => simp only [map_add, h₁, h₂]; ring
    | mul_X p₁ i h₁ =>
      simp only [map_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, MvPolynomial.aeval_X, h₁]
      have hgi : MvPolynomial.pderiv 3 (g i) =
          if i = 3 then x₁ k else if i = 4 then x₂ k else if i = 5 then x₃ k else 0 := by
        fin_cases i <;> simp [g, x₁, x₂, x₃, y₁, y₂, y₃, MvPolynomial.pderiv_X]
      rw [hgi]
      fin_cases i <;> (simp; try ring)
  have hevS_pderiv : evS (MvPolynomial.pderiv 3 P) = 0 := by
    change evS (MvPolynomial.pderiv 3 (MvPolynomial.aeval g q)) = 0
    rw [hchain q, map_add, map_add, map_mul, map_mul, map_mul]
    have hx_ev : evS (x₁ k) = x₁ k ∧ evS (x₂ k) = x₂ k ∧ evS (x₃ k) = x₃ k := by
      simp [evS, x₁, x₂, x₃]
    rw [hx_ev.1, hx_ev.2.1, hx_ev.2.2]
    by_cases hr : r = 0
    · subst hr
      have hpd0 : ∀ j : Fin 6, (j = 3 ∨ j = 4 ∨ j = 5) → MvPolynomial.pderiv j q = 0 := by
        intro j hj
        rw [MvPolynomial.as_sum q, map_sum]
        apply Finset.sum_eq_zero; intro β hβ
        have h0 := (hq_bi β hβ).2
        rw [MvPolynomial.pderiv_monomial]
        have hbj : β j = 0 := by rcases hj with rfl | rfl | rfl <;> (simp only [degY] at h0; omega)
        simp [hbj]
      simp [hpd0 3 (Or.inl rfl), hpd0 4 (Or.inr (Or.inl rfl)), hpd0 5 (Or.inr (Or.inr rfl))]
    · have hpd_bi : ∀ j : Fin 6, (j = 3 ∨ j = 4 ∨ j = 5) →
          IsBihomog (MvPolynomial.pderiv j q) r (r - 1) := by
        intro j hj β hβ
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hβ
        have hmem : β + Finsupp.single j 1 ∈ q.support :=
          MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hβ)
        have h1 := hq_bi _ hmem
        rcases hj with rfl | rfl | rfl <;>
          (simp only [degX, degY, Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq,
            ↓reduceIte] at h1 ⊢; omega)
      rw [sl2_fft_scale _ r (r - 1) (hpd_bi 3 (Or.inl rfl)),
          sl2_fft_scale _ r (r - 1) (hpd_bi 4 (Or.inr (Or.inl rfl))),
          sl2_fft_scale _ r (r - 1) (hpd_bi 5 (Or.inr (Or.inr rfl)))]
      have hsum : x₁ k * ((x₁ k) ^ (r - 1) * MvPolynomial.pderiv 3 q) +
          x₂ k * ((x₁ k) ^ (r - 1) * MvPolynomial.pderiv 4 q) +
          x₃ k * ((x₁ k) ^ (r - 1) * MvPolynomial.pderiv 5 q) =
          (x₁ k) ^ (r - 1) * slE q := by
        simp only [slE, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
          Derivation.coeFn_coe]; ring
      rw [hsum, hqE, mul_zero]
  have hevS_inj : Function.Injective evS := by
    let ι := algebraMap (PolyR k) (FracR k)
    let invS : PolyR k →ₐ[k] FracR k :=
      MvPolynomial.aeval ![ι (x₁ k), ι (x₂ k), ι (x₃ k), ι (y₁ k),
        (ι (y₂ k) + ι (x₂ k) * ι (y₁ k)) / ι (x₁ k),
        (ι (y₃ k) + ι (x₃ k) * ι (y₁ k)) / ι (x₁ k)]
    have hcomp : invS.comp evS = IsScalarTower.toAlgHom k (PolyR k) (FracR k) := by
      apply MvPolynomial.algHom_ext; intro i
      have hx1 : ι (x₁ k) ≠ 0 := algMap_ne_zero (x₁_ne_zero k)
      fin_cases i <;>
        (simp [invS, evS, x₁, x₂, x₃, y₁, y₂, y₃, Δ₁₂, Δ₁₃, ι]; try field_simp [hx1]; try ring)
    intro p₁ p₂ hp
    apply IsFractionRing.injective (PolyR k) (FracR k)
    have h1 := congrArg (fun (f : PolyR k →ₐ[k] FracR k) => f p₁) hcomp
    have h2 := congrArg (fun (f : PolyR k →ₐ[k] FracR k) => f p₂) hcomp
    exact h1.symm.trans ((congrArg invS hp).trans h2)
  have hpd3 : MvPolynomial.pderiv 3 P = 0 := hevS_inj (by rw [hevS_pderiv, map_zero])
  have hP_indep : P = MvPolynomial.aeval ![x₁ k, x₂ k, x₃ k, (0 : PolyR k), y₂ k, y₃ k] P := by
    have hdeg3 : ∀ β ∈ P.support, β 3 = 0 := by
      intro β hβ
      by_contra hne
      have hcoeff := congrArg (MvPolynomial.coeff (β - Finsupp.single 3 1)) hpd3
      rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero] at hcoeff
      have hadd : β - Finsupp.single 3 (1 : ℕ) + Finsupp.single 3 (1 : ℕ) = β := by
        ext j; by_cases hj : j = 3
        · subst hj; simp; omega
        · simp [Finsupp.single_eq_of_ne hj]
      have hc3 : (((β - Finsupp.single (3 : Fin 6) (1 : ℕ) : Fin 6 →₀ ℕ) 3 : ℕ) : k) + 1 =
          ((β 3 : ℕ) : k) := by
        have hnat : (β - Finsupp.single (3 : Fin 6) (1 : ℕ) : Fin 6 →₀ ℕ) 3 + 1 = β 3 := by
          simp; omega
        exact_mod_cast hnat
      rw [hadd, hc3] at hcoeff
      exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hβ) (Nat.cast_ne_zero.mpr hne) hcoeff
    conv_lhs => rw [MvPolynomial.as_sum P]
    conv_rhs => rw [MvPolynomial.as_sum P, map_sum]
    apply Finset.sum_congr rfl; intro β hβ
    have h3 := hdeg3 β hβ
    rw [MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq, Algebra.algebraMap_eq_smul_one,
        MvPolynomial.smul_eq_C_mul, mul_one]
    congr 1
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
        Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
    simp only [Fin.prod_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      h3, pow_zero, x₁, x₂, x₃, y₂, y₃]
  have hfinal := congrArg evS hP_indep
  rw [hevS_P] at hfinal
  rw [hfinal]
  have hcomp : evS.comp ((MvPolynomial.aeval ![x₁ k, x₂ k, x₃ k, (0 : PolyR k), y₂ k, y₃ k]).comp
      (MvPolynomial.aeval g)) =
      MvPolynomial.aeval ![x₁ k, x₂ k, x₃ k, (0 : PolyR k), Δ₁₂ k, Δ₁₃ k] := by
    apply MvPolynomial.algHom_ext; intro i
    fin_cases i <;> simp [evS, g, x₁, x₂, x₃, y₁, y₂, y₃, Δ₁₂, Δ₁₃]
  exact congrArg (fun (f : PolyR k →ₐ[k] PolyR k) => f q) hcomp

private noncomputable def ev6 (k : Type) [Field k] : PolyR k →ₐ[k] PolyR k :=
  MvPolynomial.aeval ![x₁ k, x₂ k, x₃ k, Δ₁₂ k, Δ₁₃ k, Δ₂₃ k]

private def IsXHomog {k : Type} [Field k] (P : PolyR k) (N : ℕ) : Prop :=
  ∀ β ∈ P.support, degX β = N

private lemma sl2_fft_red_mono {k : Type} [Field k] (N : ℕ) :
    ∀ (m : ℕ) (β : Fin 6 →₀ ℕ) (c : k),
      degX β = N + 1 → min (β 1) (β 4) = m →
      ∃ P₁ P₀ : PolyR k, IsXHomog P₁ N ∧ IsXHomog P₀ (N + 1) ∧
        (∀ γ ∈ P₀.support, γ 0 = 0 ∧ (γ 1 = 0 ∨ γ 4 = 0)) ∧
        ev6 k (MvPolynomial.monomial β c) = ev6 k (x₁ k * P₁ + P₀) := by
  classical
  intro m
  induction m with
  | zero =>
    intro β c hdeg hmin
    by_cases h0 : β 0 = 0
    · refine ⟨0, MvPolynomial.monomial β c, fun γ hγ => by simp at hγ, ?_, ?_, by simp⟩
      · intro γ hγ
        rw [MvPolynomial.support_monomial] at hγ
        split_ifs at hγ with hc0
        · simp at hγ
        · rw [Finset.mem_singleton] at hγ; subst hγ; exact hdeg
      · intro γ hγ
        rw [MvPolynomial.support_monomial] at hγ
        split_ifs at hγ with hc0
        · simp at hγ
        · rw [Finset.mem_singleton] at hγ; subst hγ; exact ⟨h0, by omega⟩
    · let β' := β - Finsupp.single 0 1
      refine ⟨MvPolynomial.monomial β' c, 0, ?_, fun γ hγ => by simp at hγ,
        fun γ hγ => by simp at hγ, ?_⟩
      · intro γ hγ
        rw [MvPolynomial.support_monomial] at hγ
        split_ifs at hγ with hc0
        · simp at hγ
        · rw [Finset.mem_singleton] at hγ; subst hγ
          simp only [β', degX, Finsupp.tsub_apply, Finsupp.single_apply, Fin.reduceEq,
            ↓reduceIte] at hdeg ⊢; omega
      · rw [add_zero]
        congr 1
        rw [x₁, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
        refine congrArg (fun e => MvPolynomial.monomial e c) ?_
        ext j; by_cases hj : j = 0
        · subst hj; simp [β']; omega
        · simp [β', Finsupp.single_eq_of_ne hj]
  | succ m ihm =>
    intro β c hdeg hmin
    have hb1 : 1 ≤ β 1 := by omega
    have hb4 : 1 ≤ β 4 := by omega
    let β' := β - Finsupp.single 1 1 - Finsupp.single 4 1
    have hsplit : MvPolynomial.monomial β c =
        MvPolynomial.monomial β' c * (MvPolynomial.X 1 * MvPolynomial.X 4) := by
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, MvPolynomial.monomial_mul,
          mul_one, mul_one]
      refine congrArg (fun e => MvPolynomial.monomial e c) ?_
      ext j
      by_cases h1 : j = 1
      · subst h1; simp [β']; omega
      · by_cases h4 : j = 4
        · subst h4; simp [β']; omega
        · simp [β', Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h4]
    have hpl : ev6 k (MvPolynomial.X 1 * MvPolynomial.X 4) =
        ev6 k (MvPolynomial.X 2 * MvPolynomial.X 3 + MvPolynomial.X 0 * MvPolynomial.X 5) := by
      simp only [ev6, map_mul, map_add, MvPolynomial.aeval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Δ₁₂, Δ₁₃, Δ₂₃]
      ring
    let β1 := β' + Finsupp.single 2 1 + Finsupp.single 3 1
    have hdeg1 : degX β1 = N + 1 := by
      simp only [β1, β', degX, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply,
        Fin.reduceEq, ↓reduceIte] at hdeg ⊢; omega
    have hmin1 : min (β1 1) (β1 4) = m := by
      simp only [β1, β', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply,
        Fin.reduceEq, ↓reduceIte]; omega
    obtain ⟨P₁, P₀, hP1x, hP0x, hP0s, hPev⟩ := ihm β1 c hdeg1 hmin1
    let Q1 := MvPolynomial.monomial (β' + Finsupp.single 5 1) c
    refine ⟨P₁ + Q1, P₀, ?_, hP0x, hP0s, ?_⟩
    · intro γ hγ
      rcases Finset.mem_union.mp (MvPolynomial.support_add hγ) with h | h
      · exact hP1x γ h
      · rw [MvPolynomial.support_monomial] at h
        split_ifs at h with hc0
        · simp at h
        · rw [Finset.mem_singleton] at h; subst h
          simp only [β', degX, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply,
            Fin.reduceEq, ↓reduceIte] at hdeg ⊢; omega
    · rw [hsplit, map_mul, hpl, ← map_mul, mul_add, map_add]
      have hm1 : MvPolynomial.monomial β' c * (MvPolynomial.X 2 * MvPolynomial.X 3) =
          MvPolynomial.monomial β1 c := by
        rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul,
            MvPolynomial.monomial_mul, mul_one, mul_one]
        refine congrArg (fun e => MvPolynomial.monomial e c) ?_
        simp [β1, add_assoc]
      have hm2 : MvPolynomial.monomial β' c * (MvPolynomial.X 0 * MvPolynomial.X 5) =
          x₁ k * Q1 := by
        dsimp only [Q1]
        rw [x₁, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul,
            MvPolynomial.monomial_mul, MvPolynomial.monomial_mul, mul_one, mul_one, one_mul]
        refine congrArg (fun e => MvPolynomial.monomial e c) ?_
        ext j
        simp only [Finsupp.add_apply]; omega
      rw [hm1, hm2, hPev]
      simp only [map_add, map_mul]; ring

private lemma sl2_fft_P0_zero {k : Type} [Field k] {N : ℕ} {P₀ P₁ p : PolyR k}
    (hP0s : ∀ γ ∈ P₀.support, γ 0 = 0 ∧ (γ 1 = 0 ∨ γ 4 = 0))
    (hQev : (x₁ k) ^ (N + 1) * p = ev6 k (x₁ k * P₁ + P₀)) : P₀ = 0 := by
  let ψ : PolyR k →ₐ[k] MvPolynomial (Fin 4) k :=
    MvPolynomial.aeval ![0, MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, 0, MvPolynomial.X 3]
  have hψ0 : ψ (ev6 k P₀) = 0 := by
    have h := congrArg ψ hQev
    have hx0 : ψ (x₁ k) = 0 := by simp [ψ, x₁]
    have hevx0 : ψ (ev6 k (x₁ k)) = 0 := by simp [ev6, ψ, x₁]
    simp only [map_mul, map_pow, map_add, hx0, hevx0, zero_pow (Nat.succ_ne_zero N),
      zero_mul, zero_add] at h
    exact h.symm
  let mapExp (β : Fin 6 →₀ ℕ) : Fin 4 →₀ ℕ :=
    Finsupp.single 0 (β 1 + β 3 + β 5) + Finsupp.single 1 (β 2 + β 4) +
    Finsupp.single 2 (β 3 + β 4) + Finsupp.single 3 (β 5)
  have hmap_inj : ∀ β₁ ∈ P₀.support, ∀ β₂ ∈ P₀.support, mapExp β₁ = mapExp β₂ → β₁ = β₂ := by
    intro β₁ h1 β₂ h2 hmeq
    have hs1 := hP0s β₁ h1
    have hs2 := hP0s β₂ h2
    have e0 := congrArg (fun f : Fin 4 →₀ ℕ => f 0) hmeq
    have e1 := congrArg (fun f : Fin 4 →₀ ℕ => f 1) hmeq
    have e2 := congrArg (fun f : Fin 4 →₀ ℕ => f 2) hmeq
    have e3 := congrArg (fun f : Fin 4 →₀ ℕ => f 3) hmeq
    simp only [mapExp, Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte,
      add_zero, zero_add] at e0 e1 e2 e3
    ext j; fin_cases j <;>
      (dsimp; rcases hs1.2 with h1a | h1b <;> rcases hs2.2 with h2a | h2b <;> omega)
  have hcomp : ψ.comp (ev6 k) =
      MvPolynomial.aeval ![0, MvPolynomial.X 0, MvPolynomial.X 1,
        -(MvPolynomial.X 0 * MvPolynomial.X 2),
        -(MvPolynomial.X 1 * MvPolynomial.X 2),
        MvPolynomial.X 0 * MvPolynomial.X 3] := by
    apply MvPolynomial.algHom_ext; intro i
    fin_cases i <;> simp [ψ, ev6, x₁, x₂, x₃, y₁, y₂, y₃, Δ₁₂, Δ₁₃, Δ₂₃]
  have hψ_mono : ∀ β ∈ P₀.support,
      ψ (ev6 k (MvPolynomial.monomial β (MvPolynomial.coeff β P₀))) =
        MvPolynomial.monomial (mapExp β)
          ((-1 : k) ^ (β 3 + β 4) * MvPolynomial.coeff β P₀) := by
    intro β hβ
    have h0 := (hP0s β hβ).1
    have happ := congrArg (fun (f : PolyR k →ₐ[k] MvPolynomial (Fin 4) k) =>
      f (MvPolynomial.monomial β (MvPolynomial.coeff β P₀))) hcomp
    change ψ (ev6 k _) = _
    rw [show ψ (ev6 k (MvPolynomial.monomial β (MvPolynomial.coeff β P₀))) =
        (ψ.comp (ev6 k)) (MvPolynomial.monomial β (MvPolynomial.coeff β P₀)) from rfl, happ]
    rw [MvPolynomial.aeval_monomial]
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
    have hneg_pow : ∀ (a : MvPolynomial (Fin 4) k) (n : ℕ),
        (-a) ^ n = MvPolynomial.monomial 0 ((-1 : k) ^ n) * a ^ n := by
      intro a n
      rw [neg_eq_neg_one_mul a, mul_pow]
      have h1 : (-1 : MvPolynomial (Fin 4) k) = MvPolynomial.monomial 0 (-1 : k) := by
        rw [MvPolynomial.monomial_zero', map_neg, map_one]
      rw [h1, MvPolynomial.monomial_pow, smul_zero]
    simp only [Fin.prod_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      h0, pow_zero, one_mul]
    rw [hneg_pow, hneg_pow]
    simp only [mul_pow, MvPolynomial.X_pow_eq_monomial, MvPolynomial.algebraMap_eq,
      ← MvPolynomial.monomial_zero', MvPolynomial.monomial_mul, mapExp]
    refine congrArg₂ (fun s c => MvPolynomial.monomial s c) ?_ ?_
    · ext j; fin_cases j <;> (simp; try omega)
    · rw [pow_add]; ring
  ext β
  rw [MvPolynomial.coeff_zero]
  by_contra hne
  have hβ : β ∈ P₀.support := MvPolynomial.mem_support_iff.mpr hne
  have hcoeff := congrArg (MvPolynomial.coeff (mapExp β)) hψ0
  rw [MvPolynomial.as_sum P₀, map_sum, map_sum, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_zero] at hcoeff
  rw [Finset.sum_congr rfl (fun γ hγ => by rw [hψ_mono γ hγ])] at hcoeff
  rw [Finset.sum_eq_single β] at hcoeff
  · rw [MvPolynomial.coeff_monomial, if_pos rfl] at hcoeff
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hne hcoeff
  · intro γ hγ hne'
    rw [MvPolynomial.coeff_monomial, if_neg]
    intro he; exact hne' (hmap_inj γ hγ β hβ he)
  · intro h; exact (h hβ).elim

/-- Elementary First Fundamental Theorem for `SL₂` on 3 vectors:
any bihomogeneous `(r, r)` polynomial annihilated by `slE` lies in `k[Δ₁₂, Δ₁₃, Δ₂₃]`. -/
private lemma sl2_fft {k : Type} [Field k] [CharZero k] {r : ℕ} {q : PolyR k}
    (hq_bi : IsBihomog q r r) (hqE : slE q = 0) :
    q ∈ Algebra.adjoin k ({Δ₁₂ k, Δ₁₃ k, Δ₂₃ k} : Set (PolyR k)) := by
  classical
  have hstep1 := sl2_fft_step1 hq_bi hqE
  have hQ0 : ∃ Q : PolyR k, IsXHomog Q r ∧ ev6 k Q = (x₁ k) ^ r * q := by
    let Q := MvPolynomial.aeval ![x₁ k, x₂ k, x₃ k, (0 : PolyR k), y₁ k, y₂ k] q
    refine ⟨Q, ?_, ?_⟩
    · have hmono : ∀ β ∈ q.support, IsXHomog
          (MvPolynomial.aeval ![x₁ k, x₂ k, x₃ k, (0 : PolyR k), y₁ k, y₂ k]
            (MvPolynomial.monomial β (MvPolynomial.coeff β q))) r := by
        intro β hβ
        have hbx := (hq_bi β hβ).1
        rw [MvPolynomial.aeval_monomial]
        by_cases h3 : β 3 = 0
        · have heq : algebraMap k (PolyR k) (MvPolynomial.coeff β q) *
              (β.prod fun i e => (![x₁ k, x₂ k, x₃ k, (0 : PolyR k), y₁ k, y₂ k] i) ^ e) =
              MvPolynomial.monomial
                (Finsupp.single 0 (β 0) + Finsupp.single 1 (β 1) + Finsupp.single 2 (β 2) +
                 Finsupp.single 3 (β 4) + Finsupp.single 4 (β 5))
                (MvPolynomial.coeff β q) := by
            rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
            simp only [Fin.prod_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              h3, pow_zero, mul_one, x₁, x₂, x₃, y₁, y₂, MvPolynomial.X_pow_eq_monomial,
              MvPolynomial.monomial_mul, MvPolynomial.algebraMap_eq, ← MvPolynomial.monomial_zero',
              zero_add]
          rw [heq]
          intro γ hγ
          rw [MvPolynomial.support_monomial] at hγ
          split_ifs at hγ with h0
          · simp at hγ
          · rw [Finset.mem_singleton] at hγ; subst hγ
            simp only [degX, Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte] at hbx ⊢
            omega
        · have hzero : (β.prod fun i e =>
              (![x₁ k, x₂ k, x₃ k, (0 : PolyR k), y₁ k, y₂ k] i) ^ e) = 0 := by
            rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
            simp [Fin.prod_univ_six, zero_pow h3]
          rw [hzero, mul_zero]; intro γ hγ; simp at hγ
      change IsXHomog (MvPolynomial.aeval _ q) r
      rw [MvPolynomial.as_sum q, map_sum]
      have hsum_x : ∀ (s : Finset (Fin 6 →₀ ℕ)), (∀ β ∈ s, β ∈ q.support) →
          IsXHomog (∑ β ∈ s, MvPolynomial.aeval ![x₁ k, x₂ k, x₃ k, (0 : PolyR k), y₁ k, y₂ k]
            (MvPolynomial.monomial β (MvPolynomial.coeff β q))) r := by
        intro s hs
        induction s using Finset.induction with
        | empty => intro γ hγ; simp at hγ
        | insert β t hβt iht =>
          rw [Finset.sum_insert hβt]
          intro γ hγ
          rcases Finset.mem_union.mp (MvPolynomial.support_add hγ) with h | h
          · exact hmono β (hs β (Finset.mem_insert_self β t)) γ h
          · exact iht (fun δ hδ => hs δ (Finset.mem_insert_of_mem hδ)) γ h
      exact hsum_x q.support fun _ h => h
    · rw [hstep1]
      have hcomp : (ev6 k).comp (MvPolynomial.aeval ![x₁ k, x₂ k, x₃ k, (0 : PolyR k), y₁ k, y₂ k]) =
          MvPolynomial.aeval ![x₁ k, x₂ k, x₃ k, (0 : PolyR k), Δ₁₂ k, Δ₁₃ k] := by
        apply MvPolynomial.algHom_ext; intro i
        fin_cases i <;> simp [ev6, x₁, x₂, x₃, y₁, y₂, Δ₁₂, Δ₁₃]
      exact congrArg (fun (f : PolyR k →ₐ[k] PolyR k) => f q) hcomp
  rcases hQ0 with ⟨Q0, hQ0x, hQ0ev⟩
  suffices hrec : ∀ (N : ℕ) (Q : PolyR k) (p : PolyR k),
      IsXHomog Q N → ev6 k Q = (x₁ k) ^ N * p →
      p ∈ Algebra.adjoin k ({Δ₁₂ k, Δ₁₃ k, Δ₂₃ k} : Set (PolyR k)) from
    hrec r Q0 q hQ0x hQ0ev
  intro N
  induction N with
  | zero =>
    intro Q p hQx hev
    rw [pow_zero, one_mul] at hev
    rw [← hev, MvPolynomial.as_sum Q, map_sum]
    apply Subalgebra.sum_mem
    intro β hβ
    have h0 := hQx β hβ
    have hb0 : β 0 = 0 ∧ β 1 = 0 ∧ β 2 = 0 := by simp only [degX] at h0; omega
    rw [ev6, MvPolynomial.aeval_monomial]
    apply Subalgebra.mul_mem _ ((Algebra.adjoin k _).algebraMap_mem _)
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
    simp only [Fin.prod_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hb0.1, hb0.2.1, hb0.2.2, pow_zero, one_mul]
    exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _
      (Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) _)
      (Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) _))
      (Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) _)
  | succ N ihN =>
    intro Q p hQx hev
    have hred : ∃ P₁ P₀ : PolyR k, IsXHomog P₁ N ∧ IsXHomog P₀ (N + 1) ∧
        (∀ γ ∈ P₀.support, γ 0 = 0 ∧ (γ 1 = 0 ∨ γ 4 = 0)) ∧
        ev6 k Q = ev6 k (x₁ k * P₁ + P₀) := by
      have hsum : ∀ (s : Finset (Fin 6 →₀ ℕ)), (∀ β ∈ s, β ∈ Q.support) →
          ∃ P₁ P₀ : PolyR k, IsXHomog P₁ N ∧ IsXHomog P₀ (N + 1) ∧
            (∀ γ ∈ P₀.support, γ 0 = 0 ∧ (γ 1 = 0 ∨ γ 4 = 0)) ∧
            ev6 k (∑ β ∈ s, MvPolynomial.monomial β (MvPolynomial.coeff β Q)) =
              ev6 k (x₁ k * P₁ + P₀) := by
        intro s hs
        induction s using Finset.induction with
        | empty =>
          exact ⟨0, 0, fun _ h => by simp at h, fun _ h => by simp at h,
            fun _ h => by simp at h, by simp⟩
        | insert β t hβt iht =>
          obtain ⟨A₁, A₀, hA1, hA0, hAs, hAev⟩ :=
            sl2_fft_red_mono N (min (β 1) (β 4)) β (MvPolynomial.coeff β Q)
              (hQx β (hs β (Finset.mem_insert_self β t))) rfl
          obtain ⟨B₁, B₀, hB1, hB0, hBs, hBev⟩ :=
            iht fun γ hγ => hs γ (Finset.mem_insert_of_mem hγ)
          refine ⟨A₁ + B₁, A₀ + B₀, ?_, ?_, ?_, ?_⟩
          · intro γ hγ
            rcases Finset.mem_union.mp (MvPolynomial.support_add hγ) with h | h
            · exact hA1 γ h
            · exact hB1 γ h
          · intro γ hγ
            rcases Finset.mem_union.mp (MvPolynomial.support_add hγ) with h | h
            · exact hA0 γ h
            · exact hB0 γ h
          · intro γ hγ
            rcases Finset.mem_union.mp (MvPolynomial.support_add hγ) with h | h
            · exact hAs γ h
            · exact hBs γ h
          · rw [Finset.sum_insert hβt, map_add, hAev, hBev]
            simp only [map_add, map_mul]; ring
      obtain ⟨P₁, P₀, h1, h2, h3, h4⟩ := hsum Q.support fun _ h => h
      rw [← MvPolynomial.as_sum Q] at h4
      exact ⟨P₁, P₀, h1, h2, h3, h4⟩
    rcases hred with ⟨P₁, P₀, hP1x, _, hP0s, hQev⟩
    have hP0_zero : P₀ = 0 := sl2_fft_P0_zero hP0s (hev.symm.trans hQev)
    rw [hP0_zero, add_zero, map_mul] at hQev
    have hevx1 : ev6 k (x₁ k) = x₁ k := by simp [ev6, x₁]
    rw [hevx1] at hQev
    have heq' : (x₁ k) * ev6 k P₁ = (x₁ k) * ((x₁ k) ^ N * p) := by
      rw [← hQev, hev, pow_succ', mul_assoc]
    exact ihN P₁ p hP1x (mul_left_cancel₀ (x₁_ne_zero k) heq')

/-- Non-vanishing of `e₀ = [1 / (Δ₂₃ Δ₁₂ Δ₁₃)]` in `H_J³(R)`. -/
private lemma cechJ_111_ne_zero (k : Type) [Field k] [CharZero k] :
    cech3Class (Δ₂₃ k) (Δ₁₂ k) (Δ₁₃ k) 1 1 1 1 ≠ 0 := by
  intro h0
  obtain ⟨m, hm1, p₁, p₂, p₃, heq⟩ :=
    cech3Class_eq_zero_imp (Δ₂₃_ne_zero k) (Δ₁₂_ne_zero k) (Δ₁₃_ne_zero k) h0
  by_cases hm_eq : m = 1
  · subst hm_eq
    have hev := congrArg (MvPolynomial.eval (0 : Fin 6 → k)) heq
    simp [Δ₁₂, Δ₁₃, Δ₂₃, x₁, x₂, x₃, y₁, y₂, y₃] at hev
  · have hm2 : 2 ≤ m := by omega
    let d := 3 * (m - 1)
    have hdm : d = (2 * m - 3) + m := by omega
    have hlhs_bi : IsBihomog ((Δ₂₃ k * Δ₁₂ k * Δ₁₃ k) ^ (m - 1)) d d := by
      have h1 : IsBihomog (Δ₂₃ k * Δ₁₂ k * Δ₁₃ k) 3 3 :=
        isBihomog_mul (isBihomog_mul (isBihomog_Δ₂₃ k) (isBihomog_Δ₁₂ k)) (isBihomog_Δ₁₃ k)
      have h2 := isBihomog_pow h1 (m - 1)
      simpa [d, mul_comm] using h2
    have hd23_bi : IsBihomog ((Δ₂₃ k) ^ m) m m := by simpa using isBihomog_pow (isBihomog_Δ₂₃ k) m
    have hd12_bi : IsBihomog ((Δ₁₂ k) ^ m) m m := by simpa using isBihomog_pow (isBihomog_Δ₁₂ k) m
    have hd13_bi : IsBihomog ((Δ₁₃ k) ^ m) m m := by simpa using isBihomog_pow (isBihomog_Δ₁₃ k) m
    have hproj := congrArg (bihomogPart d d) heq
    rw [bihomogPart_eq_self hlhs_bi, bihomogPart_add, bihomogPart_add, hdm,
        bihomogPart_mul_homog hd23_bi, bihomogPart_mul_homog hd12_bi,
        bihomogPart_mul_homog hd13_bi] at hproj
    let r := 2 * m - 3
    let a₁ := bihomogPart r r p₁
    let a₂ := bihomogPart r r p₂
    let a₃ := bihomogPart r r p₃
    -- Apply Reynolds operator `reynolds r`!
    have hrey := congrArg (reynolds r) hproj
    have hE_pow : ∀ {c : PolyR k}, slE c = 0 → ∀ n : ℕ, slE (c ^ n) = 0 := by
      intro c hc n; induction n with
      | zero => simp [slE]
      | succ n ihn => rw [pow_succ, slE_mul, ihn, hc, zero_mul, mul_zero, add_zero]
    have hF_pow : ∀ {c : PolyR k}, slF c = 0 → ∀ n : ℕ, slF (c ^ n) = 0 := by
      intro c hc n; induction n with
      | zero => simp [slF]
      | succ n ihn => rw [pow_succ, slF_mul, ihn, hc, zero_mul, mul_zero, add_zero]
    have hE_all : slE ((Δ₂₃ k * Δ₁₂ k * Δ₁₃ k) ^ (m - 1)) = 0 :=
      hE_pow (by rw [slE_mul, slE_mul, (slE_deltas k).1, (slE_deltas k).2.1, (slE_deltas k).2.2]; ring) _
    have hF_all : slF ((Δ₂₃ k * Δ₁₂ k * Δ₁₃ k) ^ (m - 1)) = 0 :=
      hF_pow (by rw [slF_mul, slF_mul, (slF_deltas k).1, (slF_deltas k).2.1, (slF_deltas k).2.2]; ring) _
    have hrey_1 : reynolds r (1 : PolyR k) = 1 := by
      clear hrey hproj heq
      induction r with
      | zero => rfl
      | succ n ihn =>
        simp only [reynolds, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
          LinearMap.smul_apply]
        have hE1 : slE (1 : PolyR k) = 0 := by simp [slE]
        rw [hE1, map_zero, smul_zero, sub_zero, ihn]
    have hrey_lhs : reynolds r ((Δ₂₃ k * Δ₁₂ k * Δ₁₃ k) ^ (m - 1)) = (Δ₂₃ k * Δ₁₂ k * Δ₁₃ k) ^ (m - 1) := by
      have := reynolds_mul_inv r hE_all hF_all (1 : PolyR k)
      simpa [hrey_1] using this
    rw [hrey_lhs, map_add, map_add,
        mul_comm a₁, reynolds_mul_inv r (hE_pow (slE_deltas k).2.2 m) (hF_pow (slF_deltas k).2.2 m),
        mul_comm a₂, reynolds_mul_inv r (hE_pow (slE_deltas k).1 m) (hF_pow (slF_deltas k).1 m),
        mul_comm a₃, reynolds_mul_inv r (hE_pow (slE_deltas k).2.1 m) (hF_pow (slF_deltas k).2.1 m)] at hrey
    have hmem1 : reynolds r a₁ ∈ Algebra.adjoin k ({Δ₁₂ k, Δ₁₃ k, Δ₂₃ k} : Set (PolyR k)) :=
      sl2_fft (reynolds_isBihomog r r (isBihomog_bihomogPart r r p₁))
        (slE_reynolds_eq_zero r r (isBihomog_bihomogPart r r p₁) (slE_iter_eq_zero (isBihomog_bihomogPart r r p₁)))
    have hmem2 : reynolds r a₂ ∈ Algebra.adjoin k ({Δ₁₂ k, Δ₁₃ k, Δ₂₃ k} : Set (PolyR k)) :=
      sl2_fft (reynolds_isBihomog r r (isBihomog_bihomogPart r r p₂))
        (slE_reynolds_eq_zero r r (isBihomog_bihomogPart r r p₂) (slE_iter_eq_zero (isBihomog_bihomogPart r r p₂)))
    have hmem3 : reynolds r a₃ ∈ Algebra.adjoin k ({Δ₁₂ k, Δ₁₃ k, Δ₂₃ k} : Set (PolyR k)) :=
      sl2_fft (reynolds_isBihomog r r (isBihomog_bihomogPart r r p₃))
        (slE_reynolds_eq_zero r r (isBihomog_bihomogPart r r p₃) (slE_iter_eq_zero (isBihomog_bihomogPart r r p₃)))
    -- Express `reynolds r a_i` as polynomials in `(Δ₂₃, Δ₁₂, Δ₁₃)`
    let ev3 : MvPolynomial (Fin 3) k →ₐ[k] PolyR k := MvPolynomial.aeval ![Δ₂₃ k, Δ₁₂ k, Δ₁₃ k]
    have hrange_eq : ∀ u ∈ Algebra.adjoin k ({Δ₁₂ k, Δ₁₃ k, Δ₂₃ k} : Set (PolyR k)),
        ∃ P : MvPolynomial (Fin 3) k, ev3 P = u := by
      intro u hu
      induction hu using Algebra.adjoin_induction with
      | mem x hx =>
        rcases hx with rfl | rfl | rfl
        · exact ⟨MvPolynomial.X 1, by simp [ev3]⟩
        · exact ⟨MvPolynomial.X 2, by simp [ev3]⟩
        · exact ⟨MvPolynomial.X 0, by simp [ev3]⟩
      | algebraMap c => exact ⟨MvPolynomial.C c, by simp [ev3]⟩
      | add x y _ _ hx hy =>
        rcases hx with ⟨Px, rfl⟩; rcases hy with ⟨Py, rfl⟩; exact ⟨Px + Py, map_add _ _ _⟩
      | mul x y _ _ hx hy =>
        rcases hx with ⟨Px, rfl⟩; rcases hy with ⟨Py, rfl⟩; exact ⟨Px * Py, map_mul _ _ _⟩
    obtain ⟨Q₁, hQ₁⟩ := hrange_eq _ hmem1
    obtain ⟨Q₂, hQ₂⟩ := hrange_eq _ hmem2
    obtain ⟨Q₃, hQ₃⟩ := hrange_eq _ hmem3
    -- Algebraic independence of `(Δ₂₃, Δ₁₂, Δ₁₃)` via `(x₁,x₂,x₃,y₁,y₂,y₃) ↦ (1, u₂, 0, 0, u₀, u₁)`
    have hev3_inj : Function.Injective ev3 := by
      let ψ : PolyR k →ₐ[k] MvPolynomial (Fin 3) k :=
        MvPolynomial.aeval ![1, MvPolynomial.X 2, 0, 0, MvPolynomial.X 0, MvPolynomial.X 1]
      have hcomp : ψ.comp ev3 =
          MvPolynomial.aeval ![MvPolynomial.X 1 * MvPolynomial.X 2, MvPolynomial.X 0, MvPolynomial.X 1] := by
        apply MvPolynomial.algHom_ext; intro i
        fin_cases i <;> simp [ψ, ev3, Δ₂₃, Δ₁₂, Δ₁₃, x₁, x₂, x₃, y₁, y₂, y₃, mul_comm]
      intro P₁ P₂ hP
      have h0 : (ψ.comp ev3) (P₁ - P₂) = 0 := by simp [map_sub, hP]
      rw [hcomp] at h0
      apply sub_eq_zero.mp
      ext β
      rw [MvPolynomial.coeff_zero]
      by_contra hne
      let mapE (γ : Fin 3 →₀ ℕ) : Fin 3 →₀ ℕ :=
        Finsupp.single 0 (γ 1) + Finsupp.single 1 (γ 0 + γ 2) + Finsupp.single 2 (γ 0)
      have hmap_inj : Function.Injective mapE := by
        intro γ₁ γ₂ he
        have e0 := congrArg (fun f : Fin 3 →₀ ℕ => f 0) he
        have e1 := congrArg (fun f : Fin 3 →₀ ℕ => f 1) he
        have e2 := congrArg (fun f : Fin 3 →₀ ℕ => f 2) he
        simp only [mapE, Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte,
          add_zero, zero_add] at e0 e1 e2
        ext j; fin_cases j <;> (dsimp; omega)
      have hval : ∀ γ : Fin 3 →₀ ℕ,
          MvPolynomial.aeval ![MvPolynomial.X 1 * MvPolynomial.X 2, MvPolynomial.X 0, MvPolynomial.X 1]
            (MvPolynomial.monomial γ (MvPolynomial.coeff γ (P₁ - P₂))) =
          MvPolynomial.monomial (mapE γ) (MvPolynomial.coeff γ (P₁ - P₂)) := by
        intro γ
        rw [MvPolynomial.aeval_monomial]
        rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
        simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          mul_pow, MvPolynomial.X_pow_eq_monomial, MvPolynomial.algebraMap_eq,
          ← MvPolynomial.monomial_zero', MvPolynomial.monomial_mul, mul_one, mapE]
        refine congrArg (fun e => MvPolynomial.monomial e _) ?_
        ext j; fin_cases j <;> simp
      have hc := congrArg (MvPolynomial.coeff (mapE β)) h0
      rw [MvPolynomial.as_sum (P₁ - P₂), map_sum, MvPolynomial.coeff_sum,
          MvPolynomial.coeff_zero] at hc
      rw [Finset.sum_congr rfl (fun γ _ => by rw [hval γ])] at hc
      rw [Finset.sum_eq_single β] at hc
      · rw [MvPolynomial.coeff_monomial, if_pos rfl] at hc; exact hne hc
      · intro γ _ hne'; rw [MvPolynomial.coeff_monomial, if_neg (fun h => hne' (hmap_inj h))]
      · intro h; exact (h (MvPolynomial.mem_support_iff.mpr hne)).elim
    let u₀ : MvPolynomial (Fin 3) k := MvPolynomial.X 0
    let u₁ : MvPolynomial (Fin 3) k := MvPolynomial.X 1
    let u₂ : MvPolynomial (Fin 3) k := MvPolynomial.X 2
    have hpoly_eq : (u₀ * u₁ * u₂) ^ (m - 1) =
        u₀ ^ m * Q₁ + u₁ ^ m * Q₂ + u₂ ^ m * Q₃ := by
      apply hev3_inj
      simp only [map_add, map_mul, map_pow, ev3, u₀, u₁, u₂, MvPolynomial.aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hQ₁, hQ₂, hQ₃]
      exact hrey
    let β : Fin 3 →₀ ℕ := Finsupp.single 0 (m - 1) + Finsupp.single 1 (m - 1) + Finsupp.single 2 (m - 1)
    have hcoeff := congrArg (MvPolynomial.coeff β) hpoly_eq
    have hmono : (u₀ * u₁ * u₂) ^ (m - 1) = MvPolynomial.monomial β (1 : k) := by
      simp only [u₀, u₁, u₂, mul_pow, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul,
        mul_one, β]
    have hlhs : MvPolynomial.coeff β ((u₀ * u₁ * u₂) ^ (m - 1)) = 1 := by
      rw [hmono, MvPolynomial.coeff_monomial, if_pos rfl]
    have hvan : ∀ (j : Fin 3) (q : MvPolynomial (Fin 3) k),
        MvPolynomial.coeff β ((MvPolynomial.X j) ^ m * q) = 0 := by
      intro j q
      rw [mul_comm, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_mul_monomial']
      have hnot : ¬ (Finsupp.single j m ≤ β) := by
        intro hle; have hj := hle j; fin_cases j <;> (simp [β] at hj; omega)
      simp [hnot]
    rw [hlhs, MvPolynomial.coeff_add, MvPolynomial.coeff_add,
        show u₀ = MvPolynomial.X 0 from rfl, show u₁ = MvPolynomial.X 1 from rfl,
        show u₂ = MvPolynomial.X 2 from rfl, hvan 0, hvan 1, hvan 2, add_zero, add_zero] at hcoeff
    exact one_ne_zero hcoeff

/-! ### Part 7: Explicit `R`-module isomorphism `Ψ : InvPoly k ≃ₗ[PolyR k] H_J³(R)` -/

private lemma plucker_kill_e0 {k : Type} [Field k] (i : Fin 6) :
    (MvPolynomial.X i : PolyR k) • cech3Class (Δ₂₃ k) (Δ₁₂ k) (Δ₁₃ k) 1 1 1 1 = 0 := by
  rw [cech3Class_eq_mk (Δ₂₃_ne_zero k) (Δ₁₂_ne_zero k) (Δ₁₃_ne_zero k)]
  refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
  let ι := algebraMap (PolyR k) (FracR k)
  change (MvPolynomial.X i : PolyR k) • (ι 1 / (ι (Δ₂₃ k) ^ 1 * ι (Δ₁₂ k) ^ 1 * ι (Δ₁₃ k) ^ 1)) ∈
    locSub (Δ₂₃ k * Δ₁₂ k) ⊔ locSub (Δ₂₃ k * Δ₁₃ k) ⊔ locSub (Δ₁₂ k * Δ₁₃ k)
  rw [Algebra.smul_def]
  have hd23 : ι (Δ₂₃ k) ≠ 0 := algMap_ne_zero (Δ₂₃_ne_zero k)
  have hd12 : ι (Δ₁₂ k) ≠ 0 := algMap_ne_zero (Δ₁₂_ne_zero k)
  have hd13 : ι (Δ₁₃ k) ≠ 0 := algMap_ne_zero (Δ₁₃_ne_zero k)
  have hplX : x₁ k * Δ₂₃ k - x₂ k * Δ₁₃ k + x₃ k * Δ₁₂ k = 0 := by
    simp [Δ₁₂, Δ₁₃, Δ₂₃]; ring
  have hplY : y₁ k * Δ₂₃ k - y₂ k * Δ₁₃ k + y₃ k * Δ₁₂ k = 0 := by
    simp [Δ₁₂, Δ₁₃, Δ₂₃]; ring
  have hplX' := congrArg ι hplX
  have hplY' := congrArg ι hplY
  simp only [map_add, map_sub, map_mul, map_zero] at hplX' hplY'
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
    revert i; decide
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · -- x₁: x₁/(Δ₂₃ Δ₁₂ Δ₁₃) = x₂/(Δ₂₃² Δ₁₂) - x₃/(Δ₂₃² Δ₁₃)
    have h : ι (x₁ k) * (ι 1 / (ι (Δ₂₃ k) ^ 1 * ι (Δ₁₂ k) ^ 1 * ι (Δ₁₃ k) ^ 1)) =
        ι (x₂ k * Δ₁₂ k) / ι (Δ₂₃ k * Δ₁₂ k) ^ 2 + (-(ι (x₃ k * Δ₁₃ k) / ι (Δ₂₃ k * Δ₁₃ k) ^ 2)) := by
      simp only [map_one, pow_one, map_mul, mul_pow]
      field_simp [hd23, hd12, hd13]; linear_combination hplX'
    rw [show algebraMap (PolyR k) (FracR k) (MvPolynomial.X 0) = ι (x₁ k) from rfl, h]
    exact Submodule.mem_sup_left (Submodule.add_mem_sup ⟨x₂ k * Δ₁₂ k, 2, rfl⟩
      ((locSub _).neg_mem ⟨x₃ k * Δ₁₃ k, 2, rfl⟩))
  · -- x₂: x₂/(Δ₂₃ Δ₁₂ Δ₁₃) = x₁/(Δ₁₂ Δ₁₃²) + x₃/(Δ₂₃ Δ₁₃²)
    have h : ι (x₂ k) * (ι 1 / (ι (Δ₂₃ k) ^ 1 * ι (Δ₁₂ k) ^ 1 * ι (Δ₁₃ k) ^ 1)) =
        ι (x₃ k * Δ₂₃ k) / ι (Δ₂₃ k * Δ₁₃ k) ^ 2 + ι (x₁ k * Δ₁₂ k) / ι (Δ₁₂ k * Δ₁₃ k) ^ 2 := by
      simp only [map_one, pow_one, map_mul, mul_pow]
      field_simp [hd23, hd12, hd13]; linear_combination -hplX'
    rw [show algebraMap (PolyR k) (FracR k) (MvPolynomial.X 1) = ι (x₂ k) from rfl, h]
    exact Submodule.add_mem_sup (Submodule.mem_sup_right ⟨x₃ k * Δ₂₃ k, 2, rfl⟩)
      ⟨x₁ k * Δ₁₂ k, 2, rfl⟩
  · -- x₃: x₃/(Δ₂₃ Δ₁₂ Δ₁₃) = x₂/(Δ₂₃ Δ₁₂²) - x₁/(Δ₁₂² Δ₁₃)
    have h : ι (x₃ k) * (ι 1 / (ι (Δ₂₃ k) ^ 1 * ι (Δ₁₂ k) ^ 1 * ι (Δ₁₃ k) ^ 1)) =
        ι (x₂ k * Δ₂₃ k) / ι (Δ₂₃ k * Δ₁₂ k) ^ 2 + (-(ι (x₁ k * Δ₁₃ k) / ι (Δ₁₂ k * Δ₁₃ k) ^ 2)) := by
      simp only [map_one, pow_one, map_mul, mul_pow]
      field_simp [hd23, hd12, hd13]; linear_combination hplX'
    rw [show algebraMap (PolyR k) (FracR k) (MvPolynomial.X 2) = ι (x₃ k) from rfl, h]
    exact Submodule.add_mem_sup (Submodule.mem_sup_left ⟨x₂ k * Δ₂₃ k, 2, rfl⟩)
      ((locSub _).neg_mem ⟨x₁ k * Δ₁₃ k, 2, rfl⟩)
  · -- y₁
    have h : ι (y₁ k) * (ι 1 / (ι (Δ₂₃ k) ^ 1 * ι (Δ₁₂ k) ^ 1 * ι (Δ₁₃ k) ^ 1)) =
        ι (y₂ k * Δ₁₂ k) / ι (Δ₂₃ k * Δ₁₂ k) ^ 2 + (-(ι (y₃ k * Δ₁₃ k) / ι (Δ₂₃ k * Δ₁₃ k) ^ 2)) := by
      simp only [map_one, pow_one, map_mul, mul_pow]
      field_simp [hd23, hd12, hd13]; linear_combination hplY'
    rw [show algebraMap (PolyR k) (FracR k) (MvPolynomial.X 3) = ι (y₁ k) from rfl, h]
    exact Submodule.mem_sup_left (Submodule.add_mem_sup ⟨y₂ k * Δ₁₂ k, 2, rfl⟩
      ((locSub _).neg_mem ⟨y₃ k * Δ₁₃ k, 2, rfl⟩))
  · -- y₂
    have h : ι (y₂ k) * (ι 1 / (ι (Δ₂₃ k) ^ 1 * ι (Δ₁₂ k) ^ 1 * ι (Δ₁₃ k) ^ 1)) =
        ι (y₃ k * Δ₂₃ k) / ι (Δ₂₃ k * Δ₁₃ k) ^ 2 + ι (y₁ k * Δ₁₂ k) / ι (Δ₁₂ k * Δ₁₃ k) ^ 2 := by
      simp only [map_one, pow_one, map_mul, mul_pow]
      field_simp [hd23, hd12, hd13]; linear_combination -hplY'
    rw [show algebraMap (PolyR k) (FracR k) (MvPolynomial.X 4) = ι (y₂ k) from rfl, h]
    exact Submodule.add_mem_sup (Submodule.mem_sup_right ⟨y₃ k * Δ₂₃ k, 2, rfl⟩)
      ⟨y₁ k * Δ₁₂ k, 2, rfl⟩
  · -- y₃
    have h : ι (y₃ k) * (ι 1 / (ι (Δ₂₃ k) ^ 1 * ι (Δ₁₂ k) ^ 1 * ι (Δ₁₃ k) ^ 1)) =
        ι (y₂ k * Δ₂₃ k) / ι (Δ₂₃ k * Δ₁₂ k) ^ 2 + (-(ι (y₁ k * Δ₁₃ k) / ι (Δ₁₂ k * Δ₁₃ k) ^ 2)) := by
      simp only [map_one, pow_one, map_mul, mul_pow]
      field_simp [hd23, hd12, hd13]; linear_combination hplY'
    rw [show algebraMap (PolyR k) (FracR k) (MvPolynomial.X 5) = ι (y₃ k) from rfl, h]
    exact Submodule.add_mem_sup (Submodule.mem_sup_left ⟨y₂ k * Δ₂₃ k, 2, rfl⟩)
      ((locSub _).neg_mem ⟨y₁ k * Δ₁₃ k, 2, rfl⟩)

private noncomputable def derivPowJ {k : Type} [Field k] (α : Fin 6 → ℕ)
    (y : CechH3 (Δ₂₃ k) (Δ₁₂ k) (Δ₁₃ k)) : CechH3 (Δ₂₃ k) (Δ₁₂ k) (Δ₁₃ k) :=
  let d := fun i => derivH3 i (Δ₂₃_ne_zero k) (Δ₁₂_ne_zero k) (Δ₁₃_ne_zero k)
  (d 0)^[α 0] ((d 1)^[α 1] ((d 2)^[α 2] ((d 3)^[α 3] ((d 4)^[α 4] ((d 5)^[α 5] y)))))

private lemma derivH3_iter_comm {k : Type} [Field k] (i j : Fin 6) (m : ℕ)
    (y : CechH3 (Δ₂₃ k) (Δ₁₂ k) (Δ₁₃ k)) :
    let d := fun l => derivH3 l (Δ₂₃_ne_zero k) (Δ₁₂_ne_zero k) (Δ₁₃_ne_zero k)
    d i ((d j)^[m] y) = (d j)^[m] (d i y) := by
  intro d
  induction m generalizing y with
  | zero => rfl
  | succ m ihm =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', derivH3_comm, ihm]

private lemma derivH3_derivPowJ {k : Type} [Field k] (i : Fin 6) (α : Fin 6 → ℕ)
    (y : CechH3 (Δ₂₃ k) (Δ₁₂ k) (Δ₁₃ k)) :
    derivH3 i (Δ₂₃_ne_zero k) (Δ₁₂_ne_zero k) (Δ₁₃_ne_zero k) (derivPowJ α y) =
      derivPowJ (Function.update α i (α i + 1)) y := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by revert i; decide
  unfold derivPowJ
  dsimp only
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [Function.update_apply, Fin.reduceEq, ↓reduceIte]
    rw [← Function.iterate_succ_apply' (derivH3 0 (Δ₂₃_ne_zero k) (Δ₁₂_ne_zero k) (Δ₁₃_ne_zero k))]
  · simp only [Function.update_apply, Fin.reduceEq, ↓reduceIte]
    rw [derivH3_iter_comm 1 0,
        ← Function.iterate_succ_apply' (derivH3 1 (Δ₂₃_ne_zero k) (Δ₁₂_ne_zero k) (Δ₁₃_ne_zero k))]
  · simp only [Function.update_apply, Fin.reduceEq, ↓reduceIte]
    rw [derivH3_iter_comm 2 0, derivH3_iter_comm 2 1,
        ← Function.iterate_succ_apply' (derivH3 2 (Δ₂₃_ne_zero k) (Δ₁₂_ne_zero k) (Δ₁₃_ne_zero k))]
  · simp only [Function.update_apply, Fin.reduceEq, ↓reduceIte]
    rw [derivH3_iter_comm 3 0, derivH3_iter_comm 3 1, derivH3_iter_comm 3 2,
        ← Function.iterate_succ_apply' (derivH3 3 (Δ₂₃_ne_zero k) (Δ₁₂_ne_zero k) (Δ₁₃_ne_zero k))]
  · simp only [Function.update_apply, Fin.reduceEq, ↓reduceIte]
    rw [derivH3_iter_comm 4 0, derivH3_iter_comm 4 1, derivH3_iter_comm 4 2,
        derivH3_iter_comm 4 3,
        ← Function.iterate_succ_apply' (derivH3 4 (Δ₂₃_ne_zero k) (Δ₁₂_ne_zero k) (Δ₁₃_ne_zero k))]
  · simp only [Function.update_apply, Fin.reduceEq, ↓reduceIte]
    rw [derivH3_iter_comm 5 0, derivH3_iter_comm 5 1, derivH3_iter_comm 5 2,
        derivH3_iter_comm 5 3, derivH3_iter_comm 5 4,
        ← Function.iterate_succ_apply' (derivH3 5 (Δ₂₃_ne_zero k) (Δ₁₂_ne_zero k) (Δ₁₃_ne_zero k))]

private lemma X_smul_derivH3_iter_ne {k : Type} [Field k] {i j : Fin 6} (hij : i ≠ j) (m : ℕ)
    (y : CechH3 (Δ₂₃ k) (Δ₁₂ k) (Δ₁₃ k)) :
    let d := fun l => derivH3 l (Δ₂₃_ne_zero k) (Δ₁₂_ne_zero k) (Δ₁₃_ne_zero k)
    (MvPolynomial.X i : PolyR k) • ((d j)^[m] y) = (d j)^[m] ((MvPolynomial.X i : PolyR k) • y) := by
  intro d
  induction m with
  | zero => rfl
  | succ m ihm =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ihm]
    have h := derivH3_smul j (Δ₂₃_ne_zero k) (Δ₁₂_ne_zero k) (Δ₁₃_ne_zero k)
      (MvPolynomial.X i) ((d j)^[m] y)
    have hp0 : MvPolynomial.pderiv j (MvPolynomial.X i : PolyR k) = 0 := by
      rw [MvPolynomial.pderiv_X, Pi.single_eq_of_ne hij]
    rw [hp0, zero_smul, zero_add] at h
    exact h.symm

private lemma X_smul_derivH3_iter_eq {k : Type} [Field k] (i : Fin 6) :
    ∀ (m : ℕ) (y : CechH3 (Δ₂₃ k) (Δ₁₂ k) (Δ₁₃ k)),
      let d := fun l => derivH3 l (Δ₂₃_ne_zero k) (Δ₁₂_ne_zero k) (Δ₁₃_ne_zero k)
      (MvPolynomial.X i : PolyR k) • ((d i)^[m] y) =
        (d i)^[m] ((MvPolynomial.X i : PolyR k) • y) -
          (if m = 0 then 0 else (MvPolynomial.C (m : k) : PolyR k) • ((d i)^[m - 1] y)) := by
  intro m
  induction m with
  | zero => intro y; simp
  | succ m ihm =>
    intro y d
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have h1 := derivH3_smul i (Δ₂₃_ne_zero k) (Δ₁₂_ne_zero k) (Δ₁₃_ne_zero k)
      (MvPolynomial.X i) ((d i)^[m] y)
    have hp1 : MvPolynomial.pderiv i (MvPolynomial.X i : PolyR k) = 1 := by
      rw [MvPolynomial.pderiv_X, Pi.single_eq_same]
    rw [hp1, one_smul] at h1
    have h2 : (MvPolynomial.X i : PolyR k) • d i ((d i)^[m] y) =
        d i ((MvPolynomial.X i : PolyR k) • (d i)^[m] y) - (d i)^[m] y := by
      exact eq_sub_of_add_eq' h1.symm
    rw [h2, ihm y, map_sub]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    cases m with
    | zero =>
      simp only [↓reduceIte, map_zero, sub_zero, Nat.zero_add, Nat.cast_one, map_one, one_smul]
      rfl
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      rw [derivH3_smul_C, ← Function.iterate_succ_apply' (d i) m y, sub_sub]
      congr 1
      change (MvPolynomial.C ((m + 1 : ℕ) : k) : PolyR k) • (d i)^[m + 1] y + (d i)^[m + 1] y =
        (MvPolynomial.C ((m + 1 + 1 : ℕ) : k) : PolyR k) • (d i)^[m + 1] y
      rw [Nat.cast_succ (m + 1), map_add, map_one, add_smul, one_smul]

private lemma X_smul_derivPowJ_e0 {k : Type} [Field k] (i : Fin 6) (α : Fin 6 → ℕ) :
    (MvPolynomial.X i : PolyR k) • derivPowJ α (cech3Class (Δ₂₃ k) (Δ₁₂ k) (Δ₁₃ k) 1 1 1 1) =
      if α i = 0 then 0
      else -((MvPolynomial.C (α i : k) : PolyR k) •
        derivPowJ (Function.update α i (α i - 1)) (cech3Class (Δ₂₃ k) (Δ₁₂ k) (Δ₁₃ k) 1 1 1 1)) := by
  have hiter0 : ∀ (l : Fin 6) (m : ℕ),
      (derivH3 l (Δ₂₃_ne_zero k) (Δ₁₂_ne_zero k) (Δ₁₃_ne_zero k))^[m] 0 = 0 := by
    intro l m; induction m with
    | zero => rfl
    | succ m ihm => rw [Function.iterate_succ_apply', ihm, map_zero]
  have hiter_C : ∀ (l : Fin 6) (m : ℕ) (c : k) (y : CechH3 (Δ₂₃ k) (Δ₁₂ k) (Δ₁₃ k)),
      (derivH3 l (Δ₂₃_ne_zero k) (Δ₁₂_ne_zero k) (Δ₁₃_ne_zero k))^[m] ((MvPolynomial.C c : PolyR k) • y) =
        (MvPolynomial.C c : PolyR k) • (derivH3 l (Δ₂₃_ne_zero k) (Δ₁₂_ne_zero k) (Δ₁₃_ne_zero k))^[m] y := by
    intro l m c y; induction m with
    | zero => rfl
    | succ m ihm =>
      rw [Function.iterate_succ_apply', ihm, derivH3_smul_C,
          ← Function.iterate_succ_apply' (derivH3 l (Δ₂₃_ne_zero k) (Δ₁₂_ne_zero k) (Δ₁₃_ne_zero k)) m y]
  have hiter_neg : ∀ (l : Fin 6) (m : ℕ) (u : CechH3 (Δ₂₃ k) (Δ₁₂ k) (Δ₁₃ k)),
      (derivH3 l (Δ₂₃_ne_zero k) (Δ₁₂_ne_zero k) (Δ₁₃_ne_zero k))^[m] (-u) =
        -((derivH3 l (Δ₂₃_ne_zero k) (Δ₁₂_ne_zero k) (Δ₁₃_ne_zero k))^[m] u) := by
    intro l m u; induction m with
    | zero => rfl
    | succ m ihm =>
      rw [Function.iterate_succ_apply', ihm, map_neg,
          ← Function.iterate_succ_apply' (derivH3 l (Δ₂₃_ne_zero k) (Δ₁₂_ne_zero k) (Δ₁₃_ne_zero k)) m u]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by revert i; decide
  unfold derivPowJ
  dsimp only
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [Function.update_apply, Fin.reduceEq, ↓reduceIte]
     repeat rw [X_smul_derivH3_iter_ne (by decide)]
     rw [X_smul_derivH3_iter_eq]
     repeat rw [X_smul_derivH3_iter_ne (by decide)]
     rw [plucker_kill_e0]
     repeat rw [hiter0]
     split_ifs with h0
     · simp only [sub_zero]
       repeat rw [hiter0]
     · simp only [zero_sub]
       repeat rw [hiter_neg]
       repeat rw [hiter_C])

private noncomputable def ψBasis {k : Type} [Field k] (α : Fin 6 → ℕ) :
    CechH3 (Δ₂₃ k) (Δ₁₂ k) (Δ₁₃ k) :=
  let c : k := (-1 : k) ^ (∑ j : Fin 6, α j) / (∏ j : Fin 6, ((α j).factorial : k))
  (MvPolynomial.C c : PolyR k) • derivPowJ α (cech3Class (Δ₂₃ k) (Δ₁₂ k) (Δ₁₃ k) 1 1 1 1)

private lemma X_smul_ψBasis {k : Type} [Field k] [CharZero k] (i : Fin 6) (α : Fin 6 → ℕ) :
    (MvPolynomial.X i : PolyR k) • ψBasis (k := k) α =
      if 0 < α i then ψBasis (k := k) (Function.update α i (α i - 1)) else 0 := by
  unfold ψBasis
  rw [smul_comm, X_smul_derivPowJ_e0]
  by_cases h0 : α i = 0
  · simp [h0]
  · have hpos : 0 < α i := Nat.pos_of_ne_zero h0
    rw [if_neg h0, if_pos hpos, smul_neg, ← neg_smul, ← map_neg, ← mul_smul, ← map_mul]
    congr 2
    have hfac_upd : ∀ j : Fin 6, (((Function.update α i (α i - 1) j).factorial : k)) ≠ 0 :=
      fun j => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hprod_upd_ne : (∏ j : Fin 6, (((Function.update α i (α i - 1) j).factorial : k))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => hfac_upd j
    have hsum : (∑ j : Fin 6, α j) = (∑ j : Fin 6, Function.update α i (α i - 1) j) + 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hrest : ∑ j ∈ Finset.univ.erase i, α j =
          ∑ j ∈ Finset.univ.erase i, Function.update α i (α i - 1) j := by
        apply Finset.sum_congr rfl; intro j hj
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hrest, Function.update_self]; omega
    have hprod : (∏ j : Fin 6, ((α j).factorial : k)) =
        (α i : k) * ∏ j : Fin 6, (((Function.update α i (α i - 1) j).factorial : k)) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      have hrest : ∏ j ∈ Finset.univ.erase i, ((α j).factorial : k) =
          ∏ j ∈ Finset.univ.erase i, (((Function.update α i (α i - 1) j).factorial : k)) := by
        apply Finset.prod_congr rfl; intro j hj
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hrest, Function.update_self, ← mul_assoc]
      congr 1
      have hfac_eq : (α i).factorial = α i * (α i - 1).factorial := by
        cases h : α i with
        | zero => omega
        | succ n => simp [Nat.factorial_succ]
      exact_mod_cast hfac_eq
    have hai_ne : (α i : k) ≠ 0 := Nat.cast_ne_zero.mpr h0
    rw [hsum, pow_succ, hprod]
    field_simp [hai_ne, hprod_upd_ne]

private lemma derivH3_ψBasis {k : Type} [Field k] [CharZero k] (i : Fin 6) (α : Fin 6 → ℕ) :
    derivH3 i (Δ₂₃_ne_zero k) (Δ₁₂_ne_zero k) (Δ₁₃_ne_zero k) (ψBasis (k := k) α) =
      (MvPolynomial.C (-((α i + 1 : ℕ) : k)) : PolyR k) •
        ψBasis (k := k) (Function.update α i (α i + 1)) := by
  unfold ψBasis
  rw [derivH3_smul_C, derivH3_derivPowJ, ← mul_smul, ← map_mul]
  congr 2
  have hprod_ne : (∏ j : Fin 6, ((α j).factorial : k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (α j))
  have hsum : (∑ j : Fin 6, Function.update α i (α i + 1) j) = (∑ j : Fin 6, α j) + 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hrest : ∑ j ∈ Finset.univ.erase i, Function.update α i (α i + 1) j =
        ∑ j ∈ Finset.univ.erase i, α j := by
      apply Finset.sum_congr rfl; intro j hj
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hrest, Function.update_self]; omega
  have hprod : (∏ j : Fin 6, (((Function.update α i (α i + 1) j).factorial : k))) =
      ((α i + 1 : ℕ) : k) * ∏ j : Fin 6, ((α j).factorial : k) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hrest : ∏ j ∈ Finset.univ.erase i, (((Function.update α i (α i + 1) j).factorial : k)) =
        ∏ j ∈ Finset.univ.erase i, ((α j).factorial : k) := by
      apply Finset.prod_congr rfl; intro j hj
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hrest, Function.update_self, ← mul_assoc]
    congr 1
    exact_mod_cast Nat.factorial_succ (α i)
  have hne1 : ((α i + 1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (α i))
  rw [hsum, pow_succ, hprod]
  field_simp [hne1, hprod_ne]

private lemma invPolyAct_apply {k : Type} [Field k] (r : PolyR k) (w : (Fin 6 → ℕ) →₀ k)
    (γ : Fin 6 → ℕ) :
    invPolyAct r w γ = ∑ β ∈ r.support, MvPolynomial.coeff β r * w (fun i => γ i + β i) := by
  classical
  simp only [invPolyAct, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro β _
  let α₀ : Fin 6 → ℕ := fun i => γ i + β i
  by_cases hmem : α₀ ∈ w.support
  · rw [Finset.sum_eq_single α₀]
    · have hle : ∀ i : Fin 6, β i ≤ α₀ i := fun i => Nat.le_add_left _ _
      simp [hle, α₀]
    · intro α _ hne
      split_ifs with hle
      · rw [Finsupp.single_apply, if_neg]
        intro heq; apply hne; ext i
        have hi := congrFun heq i; have hli := hle i
        have hα₀ : α₀ i = γ i + β i := rfl; omega
      · simp
    · intro h; exact (h hmem).elim
  · have hw0 : w α₀ = 0 := by simpa [Finsupp.mem_support_iff] using hmem
    rw [hw0, mul_zero]
    apply Finset.sum_eq_zero; intro α hα
    split_ifs with hle
    · rw [Finsupp.single_apply, if_neg]
      intro heq; apply hmem
      have : α = α₀ := by
        ext i; have hi := congrFun heq i; have hli := hle i
        have hα₀ : α₀ i = γ i + β i := rfl; omega
      exact this ▸ hα
    · simp

private lemma invPoly_C_smul {k : Type} [Field k] (c : k) (z : InvPoly k) :
    ((MvPolynomial.C c : PolyR k) • z).val = c • z.val := by
  classical
  ext γ
  change invPolyAct (MvPolynomial.C c) z.val γ = c * z.val γ
  rw [invPolyAct_apply]
  by_cases hc : c = 0
  · subst hc; simp
  · have hsupp : (MvPolynomial.C c : PolyR k).support = {0} := by
      rw [← MvPolynomial.monomial_zero', MvPolynomial.support_monomial, if_neg hc]
    simp [hsupp]

private lemma invPoly_ext {k : Type} [Field k] {a b : InvPoly k} (h : a.val = b.val) : a = b := by
  cases a; cases b; exact congrArg InvPoly.mk h

private lemma invPoly_X_smul_basis {k : Type} [Field k] (i : Fin 6) (α : Fin 6 → ℕ) :
    (MvPolynomial.X i : PolyR k) • invBasis k α =
      if 0 < α i then invBasis k (Function.update α i (α i - 1)) else 0 := by
  classical
  have hsupp : (MvPolynomial.X i : PolyR k).support = {Finsupp.single i 1} := by
    rw [MvPolynomial.X, MvPolynomial.support_monomial, if_neg one_ne_zero]
  by_cases hpos : 0 < α i
  · rw [if_pos hpos]
    apply invPoly_ext; ext γ
    change invPolyAct (MvPolynomial.X i) (Finsupp.single α 1) γ =
      Finsupp.single (Function.update α i (α i - 1)) (1 : k) γ
    rw [invPolyAct_apply, hsupp, Finset.sum_singleton, MvPolynomial.coeff_X, if_pos rfl, one_mul]
    rw [Finsupp.single_apply, Finsupp.single_apply]
    have hiff : α = (fun j => γ j + (Finsupp.single i (1 : ℕ)) j) ↔
        Function.update α i (α i - 1) = γ := by
      constructor
      · intro h; ext j
        have hj := congrFun h j
        by_cases hji : j = i
        · subst hji; simp only [Function.update_self, Finsupp.single_eq_same] at hj ⊢; omega
        · simp only [Function.update_of_ne hji, Finsupp.single_apply,
            if_neg (Ne.symm hji), add_zero] at hj ⊢; exact hj
      · intro h; ext j
        have hj := congrFun h j
        by_cases hji : j = i
        · subst hji; simp only [Function.update_self, Finsupp.single_eq_same] at hj ⊢; omega
        · simp only [Function.update_of_ne hji, Finsupp.single_apply,
            if_neg (Ne.symm hji), add_zero] at hj ⊢; exact hj
    by_cases he : Function.update α i (α i - 1) = γ
    · rw [if_pos (hiff.mpr he), if_pos he]
    · rw [if_neg (fun h => he (hiff.mp h)), if_neg he]
  · rw [if_neg hpos]
    apply invPoly_ext; ext γ
    change invPolyAct (MvPolynomial.X i) (Finsupp.single α 1) γ = 0
    rw [invPolyAct_apply, hsupp, Finset.sum_singleton, MvPolynomial.coeff_X, if_pos rfl, one_mul,
        Finsupp.single_apply, if_neg]
    intro heq
    have hi := congrFun heq i
    simp only [Finsupp.single_eq_same] at hi
    omega

private lemma exists_iso_invPoly (k : Type) [Field k] [CharZero k] :
    ∃ (Ψ : InvPoly k ≃ₗ[PolyR k] CechH3 (Δ₂₃ k) (Δ₁₂ k) (Δ₁₃ k)),
      Ψ (invBasis k 0) = cech3Class (Δ₂₃ k) (Δ₁₂ k) (Δ₁₃ k) 1 1 1 1 := by
  classical
  let ψFun : InvPoly k → CechH3 (Δ₂₃ k) (Δ₁₂ k) (Δ₁₃ k) :=
    fun z => ∑ α ∈ z.val.support, (MvPolynomial.C (z.val α) : PolyR k) • ψBasis (k := k) α
  have hψ_add : ∀ z₁ z₂ : InvPoly k, ψFun (z₁ + z₂) = ψFun z₁ + ψFun z₂ := by
    intro z₁ z₂
    simp only [ψFun]
    have hval : (z₁ + z₂).val = z₁.val + z₂.val := rfl
    rw [hval]
    have h12 : (∑ α ∈ (z₁.val + z₂.val).support,
        (MvPolynomial.C ((z₁.val + z₂.val) α) : PolyR k) • ψBasis (k := k) α) =
        ∑ α ∈ z₁.val.support ∪ z₂.val.support,
          (MvPolynomial.C ((z₁.val + z₂.val) α) : PolyR k) • ψBasis (k := k) α :=
      Finset.sum_subset Finsupp.support_add fun α _ hα => by
        simp [Finsupp.notMem_support_iff.mp hα]
    have h1 : (∑ α ∈ z₁.val.support, (MvPolynomial.C (z₁.val α) : PolyR k) • ψBasis (k := k) α) =
        ∑ α ∈ z₁.val.support ∪ z₂.val.support,
          (MvPolynomial.C (z₁.val α) : PolyR k) • ψBasis (k := k) α :=
      Finset.sum_subset Finset.subset_union_left fun α _ hα => by
        simp [Finsupp.notMem_support_iff.mp hα]
    have h2 : (∑ α ∈ z₂.val.support, (MvPolynomial.C (z₂.val α) : PolyR k) • ψBasis (k := k) α) =
        ∑ α ∈ z₁.val.support ∪ z₂.val.support,
          (MvPolynomial.C (z₂.val α) : PolyR k) • ψBasis (k := k) α :=
      Finset.sum_subset Finset.subset_union_right fun α _ hα => by
        simp [Finsupp.notMem_support_iff.mp hα]
    rw [h12, h1, h2, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro α _
    rw [Finsupp.add_apply, map_add, add_smul]
  have hψ_zero : ψFun 0 = 0 := by
    have h0 : (0 : InvPoly k).val = 0 := rfl
    simp [ψFun, h0]
  have hψ_basis : ∀ α : Fin 6 → ℕ, ψFun (invBasis k α) = ψBasis (k := k) α := by
    intro α
    simp [ψFun, invBasis]
  have hψ_C : ∀ (c : k) (z : InvPoly k),
      ψFun ((MvPolynomial.C c : PolyR k) • z) = (MvPolynomial.C c : PolyR k) • ψFun z := by
    intro c z
    simp only [ψFun, invPoly_C_smul]
    rw [Finset.smul_sum]
    have hsub : (c • z.val).support ⊆ z.val.support := Finsupp.support_smul
    rw [Finset.sum_subset hsub fun α _ hα => by simp [Finsupp.notMem_support_iff.mp hα]]
    apply Finset.sum_congr rfl; intro α _
    rw [Finsupp.smul_apply, smul_eq_mul, map_mul, mul_smul]
  have hdecomp : ∀ z : InvPoly k,
      z = ∑ α ∈ z.val.support, (MvPolynomial.C (z.val α) : PolyR k) • invBasis k α := by
    intro z
    apply invPoly_ext
    have hsum_val : ∀ (s : Finset (Fin 6 → ℕ)) (f : (Fin 6 → ℕ) → InvPoly k),
        (∑ α ∈ s, f α).val = ∑ α ∈ s, (f α).val := by
      intro s f
      induction s using Finset.induction with
      | empty => rfl
      | insert a t hat iht => rw [Finset.sum_insert hat, Finset.sum_insert hat]; exact congrArg ((f a).val + ·) iht
    rw [hsum_val]
    conv_lhs => rw [← Finsupp.sum_single z.val, Finsupp.sum]
    apply Finset.sum_congr rfl; intro α _
    rw [invPoly_C_smul]; simp [invBasis]
  have hψ_X : ∀ (i : Fin 6) (z : InvPoly k),
      ψFun ((MvPolynomial.X i : PolyR k) • z) = (MvPolynomial.X i : PolyR k) • ψFun z := by
    intro i z
    have hsum_ψ : ∀ (s : Finset (Fin 6 → ℕ)) (f : (Fin 6 → ℕ) → InvPoly k),
        ψFun (∑ α ∈ s, f α) = ∑ α ∈ s, ψFun (f α) := by
      intro s f
      induction s using Finset.induction with
      | empty => simpa using hψ_zero
      | insert a t hat iht => rw [Finset.sum_insert hat, Finset.sum_insert hat, hψ_add, iht]
    conv_lhs => rw [hdecomp z, Finset.smul_sum, hsum_ψ]
    conv_rhs => rw [hdecomp z, hsum_ψ, Finset.smul_sum]
    apply Finset.sum_congr rfl; intro α _
    rw [smul_comm (MvPolynomial.X i : PolyR k) (MvPolynomial.C (z.val α) : PolyR k), hψ_C, hψ_C,
        smul_comm (MvPolynomial.X i : PolyR k) (MvPolynomial.C (z.val α) : PolyR k)]
    congr 1
    rw [invPoly_X_smul_basis, hψ_basis, X_smul_ψBasis]
    split_ifs <;> simp [hψ_basis, hψ_zero]
  have hψ_smul : ∀ (p : PolyR k) (z : InvPoly k), ψFun (p • z) = p • ψFun z := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c => intro z; exact hψ_C c z
    | add p₁ p₂ h₁ h₂ => intro z; rw [add_smul, add_smul, hψ_add, h₁, h₂]
    | mul_X p₁ i h₁ => intro z; rw [mul_smul, mul_smul, h₁, hψ_X]
  let Ψlin : InvPoly k →ₗ[PolyR k] CechH3 (Δ₂₃ k) (Δ₁₂ k) (Δ₁₃ k) :=
    { toFun := ψFun
      map_add' := hψ_add
      map_smul' := hψ_smul }
  have hΨ_e0 : Ψlin (invBasis k 0) = cech3Class (Δ₂₃ k) (Δ₁₂ k) (Δ₁₃ k) 1 1 1 1 := by
    change ψFun (invBasis k 0) = _
    rw [hψ_basis]
    simp [ψBasis, derivPowJ]
  -- Injectivity of `Ψlin`
  have hΨ_inj : Function.Injective Ψlin := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    by_contra hz0
    have hne : z.val.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      apply hz0
      apply invPoly_ext
      exact Finsupp.support_eq_empty.mp hemp
    obtain ⟨α₀, hα₀_mem, hα₀_max⟩ :=
      Finset.exists_max_image z.val.support (fun α => ∑ j : Fin 6, α j) hne
    let mPoly : PolyR k := ∏ j : Fin 6, (MvPolynomial.X j : PolyR k) ^ (α₀ j)
    have hm_smul : mPoly • z = (MvPolynomial.C (z.val α₀) : PolyR k) • invBasis k 0 := by
      apply invPoly_ext
      rw [invPoly_C_smul]
      ext γ
      change invPolyAct mPoly z.val γ = z.val α₀ * (invBasis k 0).val γ
      rw [invPolyAct_apply]
      let β₀ : Fin 6 →₀ ℕ := ∑ j : Fin 6, Finsupp.single j (α₀ j)
      have hm_eq : mPoly = MvPolynomial.monomial β₀ (1 : k) := by
        simp only [mPoly, β₀, Fin.prod_univ_six, Fin.sum_univ_six, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.monomial_mul, mul_one]
      have hsupp_m : mPoly.support = {β₀} := by
        rw [hm_eq, MvPolynomial.support_monomial, if_neg one_ne_zero]
      have hcoeff_m : MvPolynomial.coeff β₀ mPoly = 1 := by
        rw [hm_eq, MvPolynomial.coeff_monomial, if_pos rfl]
      rw [hsupp_m, Finset.sum_singleton, hcoeff_m, one_mul]
      have hβ₀_eq : ∀ j : Fin 6, β₀ j = α₀ j := by
        intro j; simp [β₀, Fin.sum_univ_six]; fin_cases j <;> simp
      by_cases hγ0 : γ = 0
      · subst hγ0
        have harg : (fun j => (0 : Fin 6 → ℕ) j + β₀ j) = α₀ := by
          ext j; simp [hβ₀_eq]
        rw [harg]; simp [invBasis]
      · have harg_not : (fun j => γ j + β₀ j) ∉ z.val.support := by
          intro hmem
          have hle := hα₀_max _ hmem
          have hsum_gt : ∑ j : Fin 6, α₀ j < ∑ j : Fin 6, (γ j + β₀ j) := by
            have hex : ∃ j : Fin 6, 0 < γ j := by
              by_contra hall; push Not at hall
              exact hγ0 (funext fun j => Nat.eq_zero_of_le_zero (hall j))
            rcases hex with ⟨j₀, hj₀⟩
            have hle_j : ∀ j ∈ (Finset.univ : Finset (Fin 6)), α₀ j ≤ γ j + β₀ j := by
              intro j _; rw [hβ₀_eq]; omega
            exact Finset.sum_lt_sum hle_j ⟨j₀, Finset.mem_univ j₀, by rw [hβ₀_eq]; omega⟩
          omega
        have hz_zero : z.val (fun j => γ j + β₀ j) = 0 := by
          simpa [Finsupp.mem_support_iff] using harg_not
        rw [hz_zero]
        simp [invBasis, Ne.symm hγ0]
    have hkill : (MvPolynomial.C (z.val α₀) : PolyR k) •
        cech3Class (Δ₂₃ k) (Δ₁₂ k) (Δ₁₃ k) 1 1 1 1 = 0 := by
      have h := congrArg (fun u => mPoly • u) hz
      rw [smul_zero, ← map_smul, hm_smul, map_smul, hΨ_e0] at h
      exact h
    have hc_ne : z.val α₀ ≠ 0 := Finsupp.mem_support_iff.mp hα₀_mem
    have he0_zero : cech3Class (Δ₂₃ k) (Δ₁₂ k) (Δ₁₃ k) 1 1 1 1 = 0 := by
      have h := congrArg (fun u => (MvPolynomial.C (z.val α₀)⁻¹ : PolyR k) • u) hkill
      rw [smul_zero, ← mul_smul, ← map_mul, inv_mul_cancel₀ hc_ne, map_one, one_smul] at h
      exact h
    exact cechJ_111_ne_zero k he0_zero
  -- Surjectivity of `Ψlin` via Cayley `Ω` generation
  have hΨ_surj : Function.Surjective Ψlin := by
    rw [← LinearMap.range_eq_top]
    apply d_submodule_eq_top
    · exact ⟨invBasis k 0, hΨ_e0⟩
    · rintro i _ ⟨z, rfl⟩
      change derivH3 i (Δ₂₃_ne_zero k) (Δ₁₂_ne_zero k) (Δ₁₃_ne_zero k) (ψFun z) ∈ LinearMap.range Ψlin
      simp only [ψFun, map_sum]
      apply Submodule.sum_mem
      intro α _
      rw [derivH3_smul_C, derivH3_ψBasis, ← mul_smul]
      exact ⟨((MvPolynomial.C (z.val α) : PolyR k) *
        (MvPolynomial.C (-((α i + 1 : ℕ) : k)) : PolyR k)) •
        invBasis k (Function.update α i (α i + 1)), by
        rw [map_smul]; change _ • ψFun (invBasis k _) = _; rw [hψ_basis]⟩
  exact ⟨LinearEquiv.ofBijective Ψlin ⟨hΨ_inj, hΨ_surj⟩, hΨ_e0⟩

private theorem main_proof : type_of% @OMA.S_mo_501437.main := by
  intro k _ _
  refine ⟨cechPiI_bijective k, inducedPhi k, ?_, ?_⟩
  · refine ⟨inducedPhi_comp k, inducedPhi_surjective k, inducedPhi_not_injective k,
      cechI_111_ne_zero k, inducedPhi_111 k, cechJ_111_ne_zero k, inducedPhi_112 k,
      fun r a b c ha hb hc => inducedPhi_formula r ha hb hc, exists_iso_invPoly k⟩
  · intro Φ' hΦ'
    ext y
    obtain ⟨x, rfl⟩ := cechPiI_surjective k y
    have h1 := congrArg (fun L => L x) hΦ'.1
    have h2 := congrArg (fun L => L x) (inducedPhi_comp k)
    exact h1.trans h2.symm

end OMA.P_mo_501437

theorem OMA.solution : type_of% @OMA.S_mo_501437.main :=
  OMA.P_mo_501437.main_proof
