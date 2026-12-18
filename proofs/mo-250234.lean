import OMAStatements.S_mo_250234
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

open OMA.S_mo_250234

namespace MO250234Proof

/-! ### Part 1: General Induced Character Theory & Generalized Gassmann Criterion -/

private lemma indChar_isClassFunction {G : Type*} [Group G] [Finite G]
    {K : Type*} [Field K] (H : Subgroup G) (χ : H →* Kˣ) :
    IsClassFunction (indChar H χ) := by
  intro t g
  classical
  let : Fintype G := Fintype.ofFinite G
  unfold indChar
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight t) _ _ fun x => ?_
  have hEq : x * (t * g * t⁻¹) * x⁻¹ = (x * t) * g * (x * t)⁻¹ := by group
  simp only [hEq]; rfl

private lemma indChar_one {G : Type*} [Group G] [Finite G]
    {K : Type*} [Field K] [CharZero K] (H : Subgroup G) (χ : H →* Kˣ) :
    indChar H χ 1 = (H.index : K) := by
  classical
  let : Fintype G := Fintype.ofFinite G
  unfold indChar
  have h1 : ∀ x : G, x * (1 : G) * x⁻¹ = 1 := fun x => by group
  simp only [h1, Subgroup.one_mem, ↓reduceDIte]
  have hchi1 : (χ ⟨1, Subgroup.one_mem H⟩ : Kˣ) = 1 := map_one χ
  simp only [hchi1, Units.val_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hcard : Fintype.card G = Nat.card G := (Nat.card_eq_fintype_card).symm
  rw [hcard, ← Subgroup.index_mul_card H]
  have hHne : (Nat.card H : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos.ne')
  push_cast
  field_simp [hHne]

private lemma frobenius_reciprocity {G : Type*} [Group G] [Finite G]
    {K : Type*} [Field K] [CharZero K] (H : Subgroup G) (χ : H →* Kˣ)
    (ψ : G → K) (hψ : IsClassFunction ψ) :
    charInner (indChar H χ) ψ =
      charInner (fun h : H => ((χ h : Kˣ) : K)) (fun h : H => ψ h) := by
  classical
  unfold charInner indChar
  letI : Fintype G := Fintype.ofFinite G
  letI : Fintype H := Fintype.ofFinite H
  have hsum :
      ∑ g : G,
        (((Nat.card H : K)⁻¹ *
          ∑ x : G, if h : x * g * x⁻¹ ∈ H then ((χ ⟨x * g * x⁻¹, h⟩ : Kˣ) : K) else 0) * ψ g⁻¹) =
      (Nat.card H : K)⁻¹ * (Nat.card G : K) *
        ∑ u : H, ((χ u : Kˣ) : K) * ψ (u : G)⁻¹ := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ x : G,
        (∑ g : G,
          (if h : x * g * x⁻¹ ∈ H then ((χ ⟨x * g * x⁻¹, h⟩ : Kˣ) : K) else 0) * ψ g⁻¹) =
        ∑ u : H, ((χ u : Kˣ) : K) * ψ (u : G)⁻¹ := by
      intro x
      let e : G ≃ G := (Equiv.mulLeft x).trans (Equiv.mulRight x⁻¹)
      have he : ∀ g : G, e g = x * g * x⁻¹ := fun g => rfl
      rw [Fintype.sum_equiv e _ (fun u => (if h : u ∈ H then ((χ ⟨u, h⟩ : Kˣ) : K) else 0) * ψ u⁻¹)]
      · simp_rw [dite_mul, zero_mul]
        rw [Finset.sum_dite, Finset.sum_const_zero, add_zero]
        refine Finset.sum_bij (fun a _ => ⟨a.1, (Finset.mem_filter.mp a.2).2⟩)
          (by simp)
          (fun a₁ _ a₂ _ h => Subtype.ext (congrArg (Subtype.val (p := (· ∈ H))) h))
          (fun b _ => ⟨⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩⟩, by simp, rfl⟩)
          (fun _ _ => rfl)
      · intro g
        have hinv : g⁻¹ = x⁻¹ * (e g)⁻¹ * (x⁻¹)⁻¹ := by
          simp only [he]
          group
        rw [hinv, hψ x⁻¹ (e g)⁻¹]
        rfl
    simp_rw [← mul_assoc]
    rw [Finset.sum_congr rfl (fun x _ => hinner x)]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
  have h1 :
      (Nat.card G : K)⁻¹ *
        ∑ g : G,
          (((Nat.card H : K)⁻¹ *
            ∑ x : G, if h : x * g * x⁻¹ ∈ H then ((χ ⟨x * g * x⁻¹, h⟩ : Kˣ) : K) else 0) * ψ g⁻¹) =
      (Nat.card G : K)⁻¹ * ((Nat.card H : K)⁻¹ * (Nat.card G : K) *
        ∑ u : H, ((χ u : Kˣ) : K) * ψ (u : G)⁻¹) := by
    rw [hsum]
  rw [h1]
  have hGne : (Nat.card G : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos.ne')
  have hInv : ∀ u : H, (u⁻¹ : H).val = (u.val)⁻¹ := fun _ => rfl
  simp_rw [hInv]
  field_simp [hGne]

private lemma indChar_eq_iff_inner {G : Type*} [Group G] [Finite G]
    {K : Type*} [Field K] [CharZero K]
    (H₁ H₂ : Subgroup G) (χ₁ : H₁ →* Kˣ) (χ₂ : H₂ →* Kˣ) :
    indChar H₁ χ₁ = indChar H₂ χ₂ ↔
      ∀ ψ : G → K, IsClassFunction ψ →
        charInner (fun h : H₁ => ((χ₁ h : Kˣ) : K)) (fun h : H₁ => ψ h) =
          charInner (fun h : H₂ => ((χ₂ h : Kˣ) : K)) (fun h : H₂ => ψ h) := by
  constructor
  · intro heq ψ hψ
    rw [← frobenius_reciprocity H₁ χ₁ ψ hψ, ← frobenius_reciprocity H₂ χ₂ ψ hψ, heq]
  · intro hall
    classical
    funext g₀
    let ψ : G → K := fun g => if ∃ t : G, t * g * t⁻¹ = g₀⁻¹ then 1 else 0
    have hψ : IsClassFunction ψ := by
      intro s g
      dsimp only [ψ]
      congr 1
      apply propext
      constructor
      · rintro ⟨t, ht⟩
        refine ⟨t * s, ?_⟩
        calc (t * s) * g * (t * s)⁻¹ = t * (s * g * s⁻¹) * t⁻¹ := by group
          _ = g₀⁻¹ := ht
      · rintro ⟨t, ht⟩
        refine ⟨t * s⁻¹, ?_⟩
        calc (t * s⁻¹) * (s * g * s⁻¹) * (t * s⁻¹)⁻¹ = t * g * t⁻¹ := by group
          _ = g₀⁻¹ := ht
    have heq := hall ψ hψ
    rw [← frobenius_reciprocity H₁ χ₁ ψ hψ, ← frobenius_reciprocity H₂ χ₂ ψ hψ] at heq
    unfold charInner at heq
    letI : Fintype G := Fintype.ofFinite G
    have hGne : (Nat.card G : K)⁻¹ ≠ 0 :=
      inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.card_pos.ne'))
    have hsum_eq := mul_left_cancel₀ hGne heq
    have heval : ∀ (H : Subgroup G) (χ : H →* Kˣ),
        (∑ g : G, indChar H χ g * ψ g⁻¹) =
        ((Finset.univ.filter (fun g : G => ∃ t : G, t * g⁻¹ * t⁻¹ = g₀⁻¹)).card : K) *
          indChar H χ g₀ := by
      intro H χ
      have hterm : ∀ g : G,
          indChar H χ g * ψ g⁻¹ =
          if ∃ t : G, t * g⁻¹ * t⁻¹ = g₀⁻¹ then indChar H χ g₀ else 0 := by
        intro g
        dsimp only [ψ]
        split_ifs with h
        · rcases h with ⟨t, ht⟩
          have htg : t * g * t⁻¹ = g₀ := by
            have h1 : (t * g⁻¹ * t⁻¹)⁻¹ = (g₀⁻¹)⁻¹ := congrArg Inv.inv ht
            simpa [mul_assoc] using h1
          rw [mul_one, ← htg, indChar_isClassFunction H χ t g]
        · rw [mul_zero]
      simp_rw [hterm]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    rw [heval H₁ χ₁, heval H₂ χ₂] at hsum_eq
    have hmem : g₀ ∈ Finset.univ.filter (fun g : G => ∃ t : G, t * g⁻¹ * t⁻¹ = g₀⁻¹) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨1, by group⟩
    have hcard_ne :
        ((Finset.univ.filter (fun g : G => ∃ t : G, t * g⁻¹ * t⁻¹ = g₀⁻¹)).card : K) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨g₀, hmem⟩).ne'
    exact mul_left_cancel₀ hcard_ne hsum_eq

/-! ### Part 2: Infinite Dihedral Family `D_{4m+4}` -/

private lemma zmod_add_val_mod4 (m : ℕ) (a b : ZMod (4 * m + 4)) :
    (a + b).val % 4 = (a.val + b.val) % 4 := by
  have : NeZero (4 * m + 4) := ⟨by omega⟩
  rw [ZMod.val_add]
  have h4 : 4 ∣ (4 * m + 4) := ⟨m + 1, by omega⟩
  exact Nat.mod_mod_of_dvd (a.val + b.val) h4

private lemma zmod_sub_val_mod4 (m : ℕ) (a b : ZMod (4 * m + 4)) :
    (a - b).val % 4 = (a.val + 4 - b.val % 4) % 4 := by
  have : NeZero (4 * m + 4) := ⟨by omega⟩
  have h1 := zmod_add_val_mod4 m (a - b) b
  rw [sub_add_cancel] at h1
  omega

private lemma zmod_neg_val_mod4 (m : ℕ) (a : ZMod (4 * m + 4)) :
    (-a).val % 4 = (4 - a.val % 4) % 4 := by
  have h := zmod_sub_val_mod4 m 0 a
  simpa using h

private lemma zmod_add_val_mod2 (m : ℕ) (a b : ZMod (4 * m + 4)) :
    (a + b).val % 2 = (a.val + b.val) % 2 := by
  have h := zmod_add_val_mod4 m a b
  omega

private lemma zmod_sub_val_mod2 (m : ℕ) (a b : ZMod (4 * m + 4)) :
    (a - b).val % 2 = (a.val + b.val) % 2 := by
  have h := zmod_sub_val_mod4 m a b
  omega

private lemma zmod_neg_val_mod2 (m : ℕ) (a : ZMod (4 * m + 4)) :
    (-a).val % 2 = a.val % 2 := by
  have h := zmod_neg_val_mod4 m a
  omega

private lemma dihedral_r_inv {n : ℕ} (k : ZMod n) :
    (DihedralGroup.r k)⁻¹ = DihedralGroup.r (-k) := rfl

private lemma dihedral_sr_inv {n : ℕ} (k : ZMod n) :
    (DihedralGroup.sr k)⁻¹ = DihedralGroup.sr k := rfl

private def H1 (m : ℕ) : Subgroup (DihedralGroup (4 * m + 4)) where
  carrier := {g | match g with | DihedralGroup.r _ => True | DihedralGroup.sr _ => False}
  mul_mem' := by
    rintro a b ha hb
    cases a <;> cases b <;> simp_all [DihedralGroup.r_mul_r]
  one_mem' := by
    change match DihedralGroup.r (0 : ZMod (4 * m + 4)) with
      | DihedralGroup.r _ => True | DihedralGroup.sr _ => False
    trivial
  inv_mem' := by
    rintro a ha
    cases a <;> simp_all [dihedral_r_inv]

private def H2 (m : ℕ) : Subgroup (DihedralGroup (4 * m + 4)) where
  carrier := {g | match g with | DihedralGroup.r i => i.val % 2 = 0 | DihedralGroup.sr i => i.val % 2 = 0}
  mul_mem' := by
    rintro a b ha hb
    cases a with
    | r i =>
      cases b with
      | r j =>
        change i.val % 2 = 0 at ha; change j.val % 2 = 0 at hb
        change (i + j).val % 2 = 0
        rw [zmod_add_val_mod2]; omega
      | sr j =>
        change i.val % 2 = 0 at ha; change j.val % 2 = 0 at hb
        change (j - i).val % 2 = 0
        rw [zmod_sub_val_mod2]; omega
    | sr i =>
      cases b with
      | r j =>
        change i.val % 2 = 0 at ha; change j.val % 2 = 0 at hb
        change (i + j).val % 2 = 0
        rw [zmod_add_val_mod2]; omega
      | sr j =>
        change i.val % 2 = 0 at ha; change j.val % 2 = 0 at hb
        change (j - i).val % 2 = 0
        rw [zmod_sub_val_mod2]; omega
  one_mem' := by
    change (0 : ZMod (4 * m + 4)).val % 2 = 0
    simp
  inv_mem' := by
    rintro a ha
    cases a with
    | r i =>
      change (-i).val % 2 = 0
      rw [zmod_neg_val_mod2]; exact ha
    | sr i =>
      exact ha

private def H3 (m : ℕ) : Subgroup (DihedralGroup (4 * m + 4)) where
  carrier := {g | match g with | DihedralGroup.r i => i.val % 2 = 0 | DihedralGroup.sr i => i.val % 2 = 1}
  mul_mem' := by
    rintro a b ha hb
    cases a with
    | r i =>
      cases b with
      | r j =>
        change i.val % 2 = 0 at ha; change j.val % 2 = 0 at hb
        change (i + j).val % 2 = 0
        rw [zmod_add_val_mod2]; omega
      | sr j =>
        change i.val % 2 = 0 at ha; change j.val % 2 = 1 at hb
        change (j - i).val % 2 = 1
        rw [zmod_sub_val_mod2]; omega
    | sr i =>
      cases b with
      | r j =>
        change i.val % 2 = 1 at ha; change j.val % 2 = 0 at hb
        change (i + j).val % 2 = 1
        rw [zmod_add_val_mod2]; omega
      | sr j =>
        change i.val % 2 = 1 at ha; change j.val % 2 = 1 at hb
        change (j - i).val % 2 = 0
        rw [zmod_sub_val_mod2]; omega
  one_mem' := by
    change (0 : ZMod (4 * m + 4)).val % 2 = 0
    simp
  inv_mem' := by
    rintro a ha
    cases a with
    | r i =>
      change (-i).val % 2 = 0
      rw [zmod_neg_val_mod2]; exact ha
    | sr i =>
      exact ha

private def ιUnit {K : Type*} [Field K] (ι : K) (hι : ι ^ 2 = -1) : Kˣ :=
  ⟨ι, -ι, by rw [mul_neg, ← sq, hι, neg_neg], by rw [neg_mul, ← sq, hι, neg_neg]⟩

private lemma ιUnit_pow_four {K : Type*} [Field K] (ι : K) (hι : ι ^ 2 = -1) :
    (ιUnit ι hι) ^ 4 = 1 := by
  apply Units.ext
  change ι ^ 4 = 1
  calc ι ^ 4 = (ι ^ 2) ^ 2 := by ring
    _ = (-1) ^ 2 := by rw [hι]
    _ = 1 := by ring

private lemma ιUnit_pow_mod4 {K : Type*} [Field K] (ι : K) (hι : ι ^ 2 = -1) (k : ℕ) :
    (ιUnit ι hι) ^ (k % 4) = (ιUnit ι hι) ^ k := by
  have h4 := ιUnit_pow_four ι hι
  conv_rhs => rw [← Nat.div_add_mod k 4, pow_add, pow_mul, h4, one_pow, one_mul]

private def chi1 (m : ℕ) {K : Type*} [Field K] (ι : K) (hι : ι ^ 2 = -1) : H1 m →* Kˣ where
  toFun := fun ⟨g, hg⟩ =>
    match g, hg with
    | DihedralGroup.r i, _ => (ιUnit ι hι) ^ (i.val % 4)
    | DihedralGroup.sr _, hg => False.elim hg
  map_one' := by
    change (ιUnit ι hι) ^ ((0 : ZMod (4 * m + 4)).val % 4) = 1
    simp
  map_mul' := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    cases a with
    | sr _ => exact False.elim ha
    | r i =>
      cases b with
      | sr _ => exact False.elim hb
      | r j =>
        change (ιUnit ι hι) ^ ((i + j).val % 4) =
          (ιUnit ι hι) ^ (i.val % 4) * (ιUnit ι hι) ^ (j.val % 4)
        rw [zmod_add_val_mod4, ιUnit_pow_mod4, ιUnit_pow_mod4, ιUnit_pow_mod4, pow_add]

private def signUnit {K : Type*} [Field K] (b : Bool) : Kˣ :=
  if b then 1 else -1

private lemma signUnit_sq {K : Type*} [Field K] (b : Bool) :
    (signUnit (K := K) b) ^ 2 = 1 := by
  cases b <;> simp [signUnit]

private def chi2 (m : ℕ) {K : Type*} [Field K] : H2 m →* Kˣ where
  toFun := fun ⟨g, _⟩ =>
    match g with
    | DihedralGroup.r i => signUnit (decide (i.val % 4 = 0))
    | DihedralGroup.sr i => signUnit (decide (i.val % 4 = 0))
  map_one' := by
    change signUnit (decide ((0 : ZMod (4 * m + 4)).val % 4 = 0)) = 1
    simp [signUnit]
  map_mul' := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    cases a with
    | r i =>
      cases b with
      | r j =>
        change signUnit (decide ((i + j).val % 4 = 0)) =
          signUnit (decide (i.val % 4 = 0)) * signUnit (decide (j.val % 4 = 0))
        have hi : i.val % 2 = 0 := ha
        have hj : j.val % 2 = 0 := hb
        have hsum := zmod_add_val_mod4 m i j
        by_cases h1 : i.val % 4 = 0 <;> by_cases h2 : j.val % 4 = 0 <;>
          simp [signUnit, h1, h2, hsum] <;> omega
      | sr j =>
        change signUnit (decide ((j - i).val % 4 = 0)) =
          signUnit (decide (i.val % 4 = 0)) * signUnit (decide (j.val % 4 = 0))
        have hi : i.val % 2 = 0 := ha
        have hj : j.val % 2 = 0 := hb
        have hsub := zmod_sub_val_mod4 m j i
        by_cases h1 : i.val % 4 = 0 <;> by_cases h2 : j.val % 4 = 0 <;>
          simp [signUnit, h1, h2, hsub] <;> omega
    | sr i =>
      cases b with
      | r j =>
        change signUnit (decide ((i + j).val % 4 = 0)) =
          signUnit (decide (i.val % 4 = 0)) * signUnit (decide (j.val % 4 = 0))
        have hi : i.val % 2 = 0 := ha
        have hj : j.val % 2 = 0 := hb
        have hsum := zmod_add_val_mod4 m i j
        by_cases h1 : i.val % 4 = 0 <;> by_cases h2 : j.val % 4 = 0 <;>
          simp [signUnit, h1, h2, hsum] <;> omega
      | sr j =>
        change signUnit (decide ((j - i).val % 4 = 0)) =
          signUnit (decide (i.val % 4 = 0)) * signUnit (decide (j.val % 4 = 0))
        have hi : i.val % 2 = 0 := ha
        have hj : j.val % 2 = 0 := hb
        have hsub := zmod_sub_val_mod4 m j i
        by_cases h1 : i.val % 4 = 0 <;> by_cases h2 : j.val % 4 = 0 <;>
          simp [signUnit, h1, h2, hsub] <;> omega

private def chi3 (m : ℕ) {K : Type*} [Field K] : H3 m →* Kˣ where
  toFun := fun ⟨g, _⟩ =>
    match g with
    | DihedralGroup.r i => signUnit (decide (i.val % 4 = 0))
    | DihedralGroup.sr i => signUnit (decide (i.val % 4 = 1))
  map_one' := by
    change signUnit (decide ((0 : ZMod (4 * m + 4)).val % 4 = 0)) = 1
    simp [signUnit]
  map_mul' := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    cases a with
    | r i =>
      cases b with
      | r j =>
        change signUnit (decide ((i + j).val % 4 = 0)) =
          signUnit (decide (i.val % 4 = 0)) * signUnit (decide (j.val % 4 = 0))
        have hi : i.val % 2 = 0 := ha
        have hj : j.val % 2 = 0 := hb
        have hsum := zmod_add_val_mod4 m i j
        by_cases h1 : i.val % 4 = 0 <;> by_cases h2 : j.val % 4 = 0 <;>
          simp [signUnit, h1, h2, hsum] <;> omega
      | sr j =>
        change signUnit (decide ((j - i).val % 4 = 1)) =
          signUnit (decide (i.val % 4 = 0)) * signUnit (decide (j.val % 4 = 1))
        have hi : i.val % 2 = 0 := ha
        have hj : j.val % 2 = 1 := hb
        have hsub := zmod_sub_val_mod4 m j i
        by_cases h1 : i.val % 4 = 0 <;> by_cases h2 : j.val % 4 = 1 <;>
          simp [signUnit, h1, h2, hsub] <;> omega
    | sr i =>
      cases b with
      | r j =>
        change signUnit (decide ((i + j).val % 4 = 1)) =
          signUnit (decide (i.val % 4 = 1)) * signUnit (decide (j.val % 4 = 0))
        have hi : i.val % 2 = 1 := ha
        have hj : j.val % 2 = 0 := hb
        have hsum := zmod_add_val_mod4 m i j
        by_cases h1 : i.val % 4 = 1 <;> by_cases h2 : j.val % 4 = 0 <;>
          simp [signUnit, h1, h2, hsum] <;> omega
      | sr j =>
        change signUnit (decide ((j - i).val % 4 = 0)) =
          signUnit (decide (i.val % 4 = 1)) * signUnit (decide (j.val % 4 = 1))
        have hi : i.val % 2 = 1 := ha
        have hj : j.val % 2 = 1 := hb
        have hsub := zmod_sub_val_mod4 m j i
        by_cases h1 : i.val % 4 = 1 <;> by_cases h2 : j.val % 4 = 1 <;>
          simp [signUnit, h1, h2, hsub] <;> omega

private lemma card_H1 (m : ℕ) : Nat.card (H1 m) = 4 * m + 4 := by
  have : NeZero (4 * m + 4) := ⟨by omega⟩
  have e : H1 m ≃ ZMod (4 * m + 4) :=
    { toFun := fun ⟨g, hg⟩ => match g, hg with
        | DihedralGroup.r i, _ => i
        | DihedralGroup.sr _, hg => False.elim hg
      invFun := fun i => ⟨DihedralGroup.r i, trivial⟩
      left_inv := by
        rintro ⟨g, hg⟩
        cases g with
        | r i => rfl
        | sr _ => exact False.elim hg
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_zmod]

private lemma index_H1 (m : ℕ) : (H1 m).index = 2 := by
  have : NeZero (4 * m + 4) := ⟨by omega⟩
  have h := Subgroup.index_mul_card (H1 m)
  rw [card_H1, Nat.card_eq_fintype_card (α := DihedralGroup (4 * m + 4)), DihedralGroup.card] at h
  exact Nat.eq_of_mul_eq_mul_right (by omega) h

private lemma card_H2 (m : ℕ) : Nat.card (H2 m) = 4 * m + 4 := by
  have : NeZero (4 * m + 4) := ⟨by omega⟩
  have e : H2 m ≃ Fin (2 * m + 2) ⊕ Fin (2 * m + 2) :=
    { toFun := fun ⟨g, _⟩ => match g with
        | DihedralGroup.r i => Sum.inl ⟨i.val / 2, by have := i.val_lt; omega⟩
        | DihedralGroup.sr i => Sum.inr ⟨i.val / 2, by have := i.val_lt; omega⟩
      invFun := fun x => match x with
        | Sum.inl a => ⟨DihedralGroup.r ((2 * a.val : ℕ) : ZMod (4 * m + 4)), by
            change ((2 * a.val : ℕ) : ZMod (4 * m + 4)).val % 2 = 0
            rw [ZMod.val_natCast_of_lt (by omega)]; omega⟩
        | Sum.inr a => ⟨DihedralGroup.sr ((2 * a.val : ℕ) : ZMod (4 * m + 4)), by
            change ((2 * a.val : ℕ) : ZMod (4 * m + 4)).val % 2 = 0
            rw [ZMod.val_natCast_of_lt (by omega)]; omega⟩
      left_inv := by
        rintro ⟨g, hg⟩
        cases g with
        | r i =>
          apply Subtype.ext; dsimp only; congr 1
          have hi : i.val % 2 = 0 := hg
          have hval : 2 * (i.val / 2) = i.val := by omega
          rw [hval, ZMod.natCast_zmod_val]
        | sr i =>
          apply Subtype.ext; dsimp only; congr 1
          have hi : i.val % 2 = 0 := hg
          have hval : 2 * (i.val / 2) = i.val := by omega
          rw [hval, ZMod.natCast_zmod_val]
      right_inv := by
        rintro (a | a)
        · dsimp only; congr 1; apply Fin.ext; dsimp only
          rw [ZMod.val_natCast_of_lt (by omega)]; omega
        · dsimp only; congr 1; apply Fin.ext; dsimp only
          rw [ZMod.val_natCast_of_lt (by omega)]; omega }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
  omega

private lemma index_H2 (m : ℕ) : (H2 m).index = 2 := by
  have : NeZero (4 * m + 4) := ⟨by omega⟩
  have h := Subgroup.index_mul_card (H2 m)
  rw [card_H2, Nat.card_eq_fintype_card (α := DihedralGroup (4 * m + 4)), DihedralGroup.card] at h
  exact Nat.eq_of_mul_eq_mul_right (by omega) h

private lemma card_H3 (m : ℕ) : Nat.card (H3 m) = 4 * m + 4 := by
  have : NeZero (4 * m + 4) := ⟨by omega⟩
  have e : H3 m ≃ Fin (2 * m + 2) ⊕ Fin (2 * m + 2) :=
    { toFun := fun ⟨g, _⟩ => match g with
        | DihedralGroup.r i => Sum.inl ⟨i.val / 2, by have := i.val_lt; omega⟩
        | DihedralGroup.sr i => Sum.inr ⟨i.val / 2, by have := i.val_lt; omega⟩
      invFun := fun x => match x with
        | Sum.inl a => ⟨DihedralGroup.r ((2 * a.val : ℕ) : ZMod (4 * m + 4)), by
            change ((2 * a.val : ℕ) : ZMod (4 * m + 4)).val % 2 = 0
            rw [ZMod.val_natCast_of_lt (by omega)]; omega⟩
        | Sum.inr a => ⟨DihedralGroup.sr ((2 * a.val + 1 : ℕ) : ZMod (4 * m + 4)), by
            change ((2 * a.val + 1 : ℕ) : ZMod (4 * m + 4)).val % 2 = 1
            rw [ZMod.val_natCast_of_lt (by omega)]; omega⟩
      left_inv := by
        rintro ⟨g, hg⟩
        cases g with
        | r i =>
          apply Subtype.ext; dsimp only; congr 1
          have hi : i.val % 2 = 0 := hg
          have hval : 2 * (i.val / 2) = i.val := by omega
          rw [hval, ZMod.natCast_zmod_val]
        | sr i =>
          apply Subtype.ext; dsimp only; congr 1
          have hi : i.val % 2 = 1 := hg
          have hval : 2 * (i.val / 2) + 1 = i.val := by omega
          rw [hval, ZMod.natCast_zmod_val]
      right_inv := by
        rintro (a | a)
        · dsimp only; congr 1; apply Fin.ext; dsimp only
          rw [ZMod.val_natCast_of_lt (by omega)]; omega
        · dsimp only; congr 1; apply Fin.ext; dsimp only
          rw [ZMod.val_natCast_of_lt (by omega)]; omega }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
  omega

private lemma index_H3 (m : ℕ) : (H3 m).index = 2 := by
  have : NeZero (4 * m + 4) := ⟨by omega⟩
  have h := Subgroup.index_mul_card (H3 m)
  rw [card_H3, Nat.card_eq_fintype_card (α := DihedralGroup (4 * m + 4)), DihedralGroup.card] at h
  exact Nat.eq_of_mul_eq_mul_right (by omega) h

private lemma sum_dihedral {n : ℕ} [NeZero n] [Fintype (DihedralGroup n)] {K : Type*} [AddCommMonoid K]
    (f : DihedralGroup n → K) :
    (∑ x : DihedralGroup n, f x) =
      (∑ k : ZMod n, f (DihedralGroup.r k)) + (∑ k : ZMod n, f (DihedralGroup.sr k)) := by
  classical
  let e : ZMod n ⊕ ZMod n ≃ DihedralGroup n :=
    { toFun := Sum.elim DihedralGroup.r DihedralGroup.sr
      invFun := fun g => match g with | DihedralGroup.r k => Sum.inl k | DihedralGroup.sr k => Sum.inr k
      left_inv := by rintro (k | k) <;> rfl
      right_inv := by rintro (k | k) <;> rfl }
  rw [← Fintype.sum_equiv e (fun x => f (e x)) f (fun _ => rfl), Fintype.sum_sum_type]
  rfl

private def targetChar (m : ℕ) {K : Type*} [Field K] (g : DihedralGroup (4 * m + 4)) : K :=
  match g with
  | DihedralGroup.r j => if j.val % 2 = 0 then (if j.val % 4 = 0 then 2 else -2) else 0
  | DihedralGroup.sr _ => 0

private lemma indChar_H1_eq (m : ℕ) {K : Type*} [Field K] [CharZero K]
    (ι : K) (hι : ι ^ 2 = -1) :
    indChar (H1 m) (chi1 m ι hι) = targetChar m := by
  classical
  have : NeZero (4 * m + 4) := ⟨by omega⟩
  funext g
  unfold indChar
  rw [card_H1, @sum_dihedral _ _ (Fintype.ofFinite _)]
  have hNne : ((4 * m + 4 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  cases g with
  | sr j =>
    have hconj1 : ∀ k : ZMod (4 * m + 4),
        DihedralGroup.r k * DihedralGroup.sr j * (DihedralGroup.r k)⁻¹ =
        DihedralGroup.sr (j - k - k) := by
      intro k
      simp only [dihedral_r_inv, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r]
      congr 1; ring
    have hconj2 : ∀ k : ZMod (4 * m + 4),
        DihedralGroup.sr k * DihedralGroup.sr j * (DihedralGroup.sr k)⁻¹ =
        DihedralGroup.sr (k + k - j) := by
      intro k
      simp only [dihedral_sr_inv, DihedralGroup.sr_mul_sr, DihedralGroup.r_mul_sr]
      congr 1; ring
    simp only [hconj1, hconj2]
    have hnot : ∀ a : ZMod (4 * m + 4), DihedralGroup.sr a ∉ H1 m := fun _ h => h
    simp [hnot, targetChar]
  | r j =>
    have hconj1 : ∀ k : ZMod (4 * m + 4),
        DihedralGroup.r k * DihedralGroup.r j * (DihedralGroup.r k)⁻¹ = DihedralGroup.r j := by
      intro k
      simp only [dihedral_r_inv, DihedralGroup.r_mul_r]
      congr 1; ring
    have hconj2 : ∀ k : ZMod (4 * m + 4),
        DihedralGroup.sr k * DihedralGroup.r j * (DihedralGroup.sr k)⁻¹ = DihedralGroup.r (-j) := by
      intro k
      simp only [dihedral_sr_inv, DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr]
      congr 1; ring
    simp only [hconj1, hconj2]
    have hmem1 : DihedralGroup.r j ∈ H1 m := trivial
    have hmem2 : DihedralGroup.r (-j) ∈ H1 m := trivial
    simp only [hmem1, hmem2, ↓reduceDIte]
    change ((4 * m + 4 : ℕ) : K)⁻¹ *
      ((∑ _k : ZMod (4 * m + 4), ((chi1 m ι hι ⟨DihedralGroup.r j, hmem1⟩ : Kˣ) : K)) +
       (∑ _k : ZMod (4 * m + 4), ((chi1 m ι hι ⟨DihedralGroup.r (-j), hmem2⟩ : Kˣ) : K))) = _
    rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, nsmul_eq_mul]
    rw [← mul_add, ← mul_assoc, inv_mul_cancel₀ hNne, one_mul]
    change ((ιUnit ι hι) ^ (j.val % 4) : K) + ((ιUnit ι hι) ^ ((-j).val % 4) : K) =
      targetChar m (DihedralGroup.r j)
    have hneg := zmod_neg_val_mod4 m j
    have hmod : j.val % 4 = 0 ∨ j.val % 4 = 1 ∨ j.val % 4 = 2 ∨ j.val % 4 = 3 := by omega
    rcases hmod with h0 | h1 | h2 | h3
    · have h0' : (-j).val % 4 = 0 := by omega
      have hev : j.val % 2 = 0 := by omega
      rw [h0, h0']
      simp [targetChar, hev, h0]
      ring
    · have h1' : (-j).val % 4 = 3 := by omega
      have hodd : ¬ j.val % 2 = 0 := by omega
      rw [h1, h1']
      simp only [targetChar, hodd, ↓reduceIte, pow_one]
      change ι + ι ^ 3 = 0
      calc ι + ι ^ 3 = ι * (1 + ι ^ 2) := by ring
        _ = ι * (1 + (-1)) := by rw [hι]
        _ = 0 := by ring
    · have h2' : (-j).val % 4 = 2 := by omega
      have hev : j.val % 2 = 0 := by omega
      have hne0 : ¬ j.val % 4 = 0 := by omega
      rw [h2, h2']
      simp only [targetChar, hev, hne0, ↓reduceIte]
      change ι ^ 2 + ι ^ 2 = -2
      rw [hι]; ring
    · have h3' : (-j).val % 4 = 1 := by omega
      have hodd : ¬ j.val % 2 = 0 := by omega
      rw [h3, h3']
      simp only [targetChar, hodd, ↓reduceIte, pow_one]
      change ι ^ 3 + ι = 0
      calc ι ^ 3 + ι = ι * (ι ^ 2 + 1) := by ring
        _ = ι * (-1 + 1) := by rw [hι]
        _ = 0 := by ring

private lemma sum_sign_shift_zero (m : ℕ) {K : Type*} [Field K] [CharZero K]
    (f : ZMod (4 * m + 4) → K)
    (hflip : ∀ k : ZMod (4 * m + 4), f (k + 1) = - f k) :
    (∑ k : ZMod (4 * m + 4), f k) = 0 := by
  have : NeZero (4 * m + 4) := ⟨by omega⟩
  have h1 : (∑ k : ZMod (4 * m + 4), f (k + 1)) = ∑ k : ZMod (4 * m + 4), f k :=
    Fintype.sum_equiv (Equiv.addRight (1 : ZMod (4 * m + 4))) _ _ (fun _ => rfl)
  simp_rw [hflip, Finset.sum_neg_distrib] at h1
  have h2 : (2 : K) * (∑ k : ZMod (4 * m + 4), f k) = 0 := by
    have : (∑ k : ZMod (4 * m + 4), f k) + (∑ k : ZMod (4 * m + 4), f k) = 0 := by
      calc (∑ k : ZMod (4 * m + 4), f k) + (∑ k : ZMod (4 * m + 4), f k)
          = -(∑ k : ZMod (4 * m + 4), f k) + (∑ k : ZMod (4 * m + 4), f k) := by rw [h1]
        _ = 0 := neg_add_cancel _
    linear_combination this
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma indChar_H2_eq (m : ℕ) {K : Type*} [Field K] [CharZero K] :
    indChar (H2 m) (chi2 m (K := K)) = targetChar m := by
  classical
  have : NeZero (4 * m + 4) := ⟨by omega⟩
  funext g
  unfold indChar
  rw [card_H2, @sum_dihedral _ _ (Fintype.ofFinite _)]
  have hNne : ((4 * m + 4 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hval2 : (2 : ZMod (4 * m + 4)).val = 2 := by
    have : (2 : ℕ) < 4 * m + 4 := by omega
    exact ZMod.val_natCast_of_lt this
  cases g with
  | sr j =>
    have hconj1 : ∀ k : ZMod (4 * m + 4),
        DihedralGroup.r k * DihedralGroup.sr j * (DihedralGroup.r k)⁻¹ =
        DihedralGroup.sr (j - 2 * k) := by
      intro k
      simp only [dihedral_r_inv, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r]
      congr 1; ring
    have hconj2 : ∀ k : ZMod (4 * m + 4),
        DihedralGroup.sr k * DihedralGroup.sr j * (DihedralGroup.sr k)⁻¹ =
        DihedralGroup.sr (2 * k - j) := by
      intro k
      simp only [dihedral_sr_inv, DihedralGroup.sr_mul_sr, DihedralGroup.r_mul_sr]
      congr 1; ring
    simp only [hconj1, hconj2]
    have hsum1 : (∑ k : ZMod (4 * m + 4),
        if h : DihedralGroup.sr (j - 2 * k) ∈ H2 m
        then ((chi2 m (K := K) ⟨DihedralGroup.sr (j - 2 * k), h⟩ : Kˣ) : K) else 0) = 0 := by
      apply sum_sign_shift_zero m
      intro k
      have hshift : j - 2 * (k + 1) = (j - 2 * k) - 2 := by ring
      rw [hshift]
      have hmod4 := zmod_sub_val_mod4 m (j - 2 * k) 2
      rw [hval2] at hmod4
      by_cases hmem : DihedralGroup.sr (j - 2 * k) ∈ H2 m
      · have hmem' : DihedralGroup.sr (j - 2 * k - 2) ∈ H2 m := by
          change (j - 2 * k - 2).val % 2 = 0
          have h0 : (j - 2 * k).val % 2 = 0 := hmem
          omega
        simp only [hmem, hmem', ↓reduceDIte]
        change ((signUnit (K := K) (decide ((j - 2 * k - 2).val % 4 = 0)) : Kˣ) : K) =
          -((signUnit (K := K) (decide ((j - 2 * k).val % 4 = 0)) : Kˣ) : K)
        have h0 : (j - 2 * k).val % 2 = 0 := hmem
        by_cases h4 : (j - 2 * k).val % 4 = 0
        · have h4' : ¬ (j - 2 * k - 2).val % 4 = 0 := by omega
          simp [signUnit, h4, h4']
        · have h4' : (j - 2 * k - 2).val % 4 = 0 := by omega
          simp [signUnit, h4, h4']
      · have hmem' : DihedralGroup.sr (j - 2 * k - 2) ∉ H2 m := by
          intro h'
          apply hmem
          change (j - 2 * k).val % 2 = 0
          have h0 : (j - 2 * k - 2).val % 2 = 0 := h'
          omega
        simp [hmem, hmem']
    have hsum2 : (∑ k : ZMod (4 * m + 4),
        if h : DihedralGroup.sr (2 * k - j) ∈ H2 m
        then ((chi2 m (K := K) ⟨DihedralGroup.sr (2 * k - j), h⟩ : Kˣ) : K) else 0) = 0 := by
      apply sum_sign_shift_zero m
      intro k
      have hshift : 2 * (k + 1) - j = (2 * k - j) + 2 := by ring
      rw [hshift]
      have hmod4 := zmod_add_val_mod4 m (2 * k - j) 2
      rw [hval2] at hmod4
      by_cases hmem : DihedralGroup.sr (2 * k - j) ∈ H2 m
      · have hmem' : DihedralGroup.sr (2 * k - j + 2) ∈ H2 m := by
          change (2 * k - j + 2).val % 2 = 0
          have h0 : (2 * k - j).val % 2 = 0 := hmem
          omega
        simp only [hmem, hmem', ↓reduceDIte]
        change ((signUnit (K := K) (decide ((2 * k - j + 2).val % 4 = 0)) : Kˣ) : K) =
          -((signUnit (K := K) (decide ((2 * k - j).val % 4 = 0)) : Kˣ) : K)
        have h0 : (2 * k - j).val % 2 = 0 := hmem
        by_cases h4 : (2 * k - j).val % 4 = 0
        · have h4' : ¬ (2 * k - j + 2).val % 4 = 0 := by omega
          simp [signUnit, h4, h4']
        · have h4' : (2 * k - j + 2).val % 4 = 0 := by omega
          simp [signUnit, h4, h4']
      · have hmem' : DihedralGroup.sr (2 * k - j + 2) ∉ H2 m := by
          intro h'
          apply hmem
          change (2 * k - j).val % 2 = 0
          have h0 : (2 * k - j + 2).val % 2 = 0 := h'
          omega
        simp [hmem, hmem']
    rw [hsum1, hsum2, add_zero, mul_zero]
    rfl
  | r j =>
    have hconj1 : ∀ k : ZMod (4 * m + 4),
        DihedralGroup.r k * DihedralGroup.r j * (DihedralGroup.r k)⁻¹ = DihedralGroup.r j := by
      intro k; simp only [dihedral_r_inv, DihedralGroup.r_mul_r]; congr 1; ring
    have hconj2 : ∀ k : ZMod (4 * m + 4),
        DihedralGroup.sr k * DihedralGroup.r j * (DihedralGroup.sr k)⁻¹ = DihedralGroup.r (-j) := by
      intro k
      simp only [dihedral_sr_inv, DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr]
      congr 1; ring
    simp only [hconj1, hconj2]
    by_cases hev : j.val % 2 = 0
    · have hmem1 : DihedralGroup.r j ∈ H2 m := hev
      have hmem2 : DihedralGroup.r (-j) ∈ H2 m := by
        change (-j).val % 2 = 0; rw [zmod_neg_val_mod2]; exact hev
      simp only [hmem1, hmem2, ↓reduceDIte]
      change ((4 * m + 4 : ℕ) : K)⁻¹ *
        ((∑ _k : ZMod (4 * m + 4), ((chi2 m (K := K) ⟨DihedralGroup.r j, hmem1⟩ : Kˣ) : K)) +
         (∑ _k : ZMod (4 * m + 4), ((chi2 m (K := K) ⟨DihedralGroup.r (-j), hmem2⟩ : Kˣ) : K))) = _
      rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, nsmul_eq_mul]
      rw [← mul_add, ← mul_assoc, inv_mul_cancel₀ hNne, one_mul]
      change ((signUnit (K := K) (decide (j.val % 4 = 0)) : Kˣ) : K) +
        ((signUnit (K := K) (decide ((-j).val % 4 = 0)) : Kˣ) : K) = targetChar m (DihedralGroup.r j)
      have hneg := zmod_neg_val_mod4 m j
      by_cases h4 : j.val % 4 = 0
      · have h4' : (-j).val % 4 = 0 := by omega
        simp [signUnit, targetChar, hev, h4, h4']; ring
      · have h4' : ¬ (-j).val % 4 = 0 := by omega
        simp [signUnit, targetChar, hev, h4, h4']; ring
    · have hmem1 : DihedralGroup.r j ∉ H2 m := hev
      have hmem2 : DihedralGroup.r (-j) ∉ H2 m := by
        intro h; apply hev; change (-j).val % 2 = 0 at h; rw [zmod_neg_val_mod2] at h; exact h
      simp [hmem1, hmem2, targetChar, hev]

private lemma indChar_H3_eq (m : ℕ) {K : Type*} [Field K] [CharZero K] :
    indChar (H3 m) (chi3 m (K := K)) = targetChar m := by
  classical
  have : NeZero (4 * m + 4) := ⟨by omega⟩
  funext g
  unfold indChar
  rw [card_H3, @sum_dihedral _ _ (Fintype.ofFinite _)]
  have hNne : ((4 * m + 4 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hval2 : (2 : ZMod (4 * m + 4)).val = 2 := by
    have : (2 : ℕ) < 4 * m + 4 := by omega
    exact ZMod.val_natCast_of_lt this
  cases g with
  | sr j =>
    have hconj1 : ∀ k : ZMod (4 * m + 4),
        DihedralGroup.r k * DihedralGroup.sr j * (DihedralGroup.r k)⁻¹ =
        DihedralGroup.sr (j - 2 * k) := by
      intro k
      simp only [dihedral_r_inv, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r]
      congr 1; ring
    have hconj2 : ∀ k : ZMod (4 * m + 4),
        DihedralGroup.sr k * DihedralGroup.sr j * (DihedralGroup.sr k)⁻¹ =
        DihedralGroup.sr (2 * k - j) := by
      intro k
      simp only [dihedral_sr_inv, DihedralGroup.sr_mul_sr, DihedralGroup.r_mul_sr]
      congr 1; ring
    simp only [hconj1, hconj2]
    have hsum1 : (∑ k : ZMod (4 * m + 4),
        if h : DihedralGroup.sr (j - 2 * k) ∈ H3 m
        then ((chi3 m (K := K) ⟨DihedralGroup.sr (j - 2 * k), h⟩ : Kˣ) : K) else 0) = 0 := by
      apply sum_sign_shift_zero m
      intro k
      have hshift : j - 2 * (k + 1) = (j - 2 * k) - 2 := by ring
      rw [hshift]
      have hmod4 := zmod_sub_val_mod4 m (j - 2 * k) 2
      rw [hval2] at hmod4
      by_cases hmem : DihedralGroup.sr (j - 2 * k) ∈ H3 m
      · have hmem' : DihedralGroup.sr (j - 2 * k - 2) ∈ H3 m := by
          change (j - 2 * k - 2).val % 2 = 1
          have h0 : (j - 2 * k).val % 2 = 1 := hmem
          omega
        simp only [hmem, hmem', ↓reduceDIte]
        change ((signUnit (K := K) (decide ((j - 2 * k - 2).val % 4 = 1)) : Kˣ) : K) =
          -((signUnit (K := K) (decide ((j - 2 * k).val % 4 = 1)) : Kˣ) : K)
        have h0 : (j - 2 * k).val % 2 = 1 := hmem
        by_cases h4 : (j - 2 * k).val % 4 = 1
        · have h4' : ¬ (j - 2 * k - 2).val % 4 = 1 := by omega
          simp [signUnit, h4, h4']
        · have h4' : (j - 2 * k - 2).val % 4 = 1 := by omega
          simp [signUnit, h4, h4']
      · have hmem' : DihedralGroup.sr (j - 2 * k - 2) ∉ H3 m := by
          intro h'
          apply hmem
          change (j - 2 * k).val % 2 = 1
          have h0 : (j - 2 * k - 2).val % 2 = 1 := h'
          omega
        simp [hmem, hmem']
    have hsum2 : (∑ k : ZMod (4 * m + 4),
        if h : DihedralGroup.sr (2 * k - j) ∈ H3 m
        then ((chi3 m (K := K) ⟨DihedralGroup.sr (2 * k - j), h⟩ : Kˣ) : K) else 0) = 0 := by
      apply sum_sign_shift_zero m
      intro k
      have hshift : 2 * (k + 1) - j = (2 * k - j) + 2 := by ring
      rw [hshift]
      have hmod4 := zmod_add_val_mod4 m (2 * k - j) 2
      rw [hval2] at hmod4
      by_cases hmem : DihedralGroup.sr (2 * k - j) ∈ H3 m
      · have hmem' : DihedralGroup.sr (2 * k - j + 2) ∈ H3 m := by
          change (2 * k - j + 2).val % 2 = 1
          have h0 : (2 * k - j).val % 2 = 1 := hmem
          omega
        simp only [hmem, hmem', ↓reduceDIte]
        change ((signUnit (K := K) (decide ((2 * k - j + 2).val % 4 = 1)) : Kˣ) : K) =
          -((signUnit (K := K) (decide ((2 * k - j).val % 4 = 1)) : Kˣ) : K)
        have h0 : (2 * k - j).val % 2 = 1 := hmem
        by_cases h4 : (2 * k - j).val % 4 = 1
        · have h4' : ¬ (2 * k - j + 2).val % 4 = 1 := by omega
          simp [signUnit, h4, h4']
        · have h4' : (2 * k - j + 2).val % 4 = 1 := by omega
          simp [signUnit, h4, h4']
      · have hmem' : DihedralGroup.sr (2 * k - j + 2) ∉ H3 m := by
          intro h'
          apply hmem
          change (2 * k - j).val % 2 = 1
          have h0 : (2 * k - j + 2).val % 2 = 1 := h'
          omega
        simp [hmem, hmem']
    rw [hsum1, hsum2, add_zero, mul_zero]
    rfl
  | r j =>
    have hconj1 : ∀ k : ZMod (4 * m + 4),
        DihedralGroup.r k * DihedralGroup.r j * (DihedralGroup.r k)⁻¹ = DihedralGroup.r j := by
      intro k; simp only [dihedral_r_inv, DihedralGroup.r_mul_r]; congr 1; ring
    have hconj2 : ∀ k : ZMod (4 * m + 4),
        DihedralGroup.sr k * DihedralGroup.r j * (DihedralGroup.sr k)⁻¹ = DihedralGroup.r (-j) := by
      intro k
      simp only [dihedral_sr_inv, DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr]
      congr 1; ring
    simp only [hconj1, hconj2]
    by_cases hev : j.val % 2 = 0
    · have hmem1 : DihedralGroup.r j ∈ H3 m := hev
      have hmem2 : DihedralGroup.r (-j) ∈ H3 m := by
        change (-j).val % 2 = 0; rw [zmod_neg_val_mod2]; exact hev
      simp only [hmem1, hmem2, ↓reduceDIte]
      change ((4 * m + 4 : ℕ) : K)⁻¹ *
        ((∑ _k : ZMod (4 * m + 4), ((chi3 m (K := K) ⟨DihedralGroup.r j, hmem1⟩ : Kˣ) : K)) +
         (∑ _k : ZMod (4 * m + 4), ((chi3 m (K := K) ⟨DihedralGroup.r (-j), hmem2⟩ : Kˣ) : K))) = _
      rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, nsmul_eq_mul]
      rw [← mul_add, ← mul_assoc, inv_mul_cancel₀ hNne, one_mul]
      change ((signUnit (K := K) (decide (j.val % 4 = 0)) : Kˣ) : K) +
        ((signUnit (K := K) (decide ((-j).val % 4 = 0)) : Kˣ) : K) = targetChar m (DihedralGroup.r j)
      have hneg := zmod_neg_val_mod4 m j
      by_cases h4 : j.val % 4 = 0
      · have h4' : (-j).val % 4 = 0 := by omega
        simp [signUnit, targetChar, hev, h4, h4']; ring
      · have h4' : ¬ (-j).val % 4 = 0 := by omega
        simp [signUnit, targetChar, hev, h4, h4']; ring
    · have hmem1 : DihedralGroup.r j ∉ H3 m := hev
      have hmem2 : DihedralGroup.r (-j) ∉ H3 m := by
        intro h; apply hev; change (-j).val % 2 = 0 at h; rw [zmod_neg_val_mod2] at h; exact h
      simp [hmem1, hmem2, targetChar, hev]

private lemma charInner_targetChar (m : ℕ) {K : Type*} [Field K] [CharZero K] :
    charInner (targetChar m (K := K)) (targetChar m (K := K)) = 1 := by
  classical
  have : NeZero (4 * m + 4) := ⟨by omega⟩
  unfold charInner
  rw [Nat.card_eq_fintype_card, DihedralGroup.card, @sum_dihedral _ _ (Fintype.ofFinite _)]
  have hsr : (∑ k : ZMod (4 * m + 4),
      targetChar m (K := K) (DihedralGroup.sr k) *
        targetChar m (K := K) (DihedralGroup.sr k)⁻¹) = 0 := by
    simp [targetChar]
  rw [hsr, add_zero]
  have hr : ∀ k : ZMod (4 * m + 4),
      targetChar m (K := K) (DihedralGroup.r k) *
        targetChar m (K := K) (DihedralGroup.r k)⁻¹ =
      if k.val % 2 = 0 then (4 : K) else 0 := by
    intro k
    rw [dihedral_r_inv]
    by_cases hev : k.val % 2 = 0
    · have hneg2 : (-k).val % 2 = 0 := by rw [zmod_neg_val_mod2]; exact hev
      have hneg4 := zmod_neg_val_mod4 m k
      by_cases h4 : k.val % 4 = 0
      · have h4' : (-k).val % 4 = 0 := by omega
        simp [targetChar, hev, hneg2, h4, h4']; norm_num
      · have h4' : ¬ (-k).val % 4 = 0 := by omega
        simp [targetChar, hev, hneg2, h4, h4']; norm_num
    · simp [targetChar, hev]
  simp_rw [hr]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hcard_even : (Finset.univ.filter (fun k : ZMod (4 * m + 4) => k.val % 2 = 0)).card =
      2 * m + 2 := by
    have hbij : (Finset.univ.filter (fun k : ZMod (4 * m + 4) => k.val % 2 = 0)).card =
        (Finset.range (2 * m + 2)).card := by
      refine Finset.card_bij (fun k _ => k.val / 2) ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        simp only [Finset.mem_range]
        have hlt := k.val_lt
        omega
      · intro k₁ hk₁ k₂ hk₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
        have hval : k₁.val = k₂.val := by omega
        exact ZMod.val_injective _ hval
      · intro b hb
        simp only [Finset.mem_range] at hb
        refine ⟨((2 * b : ℕ) : ZMod (4 * m + 4)), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [ZMod.val_natCast_of_lt (by omega)]
          omega
        · rw [ZMod.val_natCast_of_lt (by omega)]
          omega
    rw [hbij, Finset.card_range]
  rw [hcard_even]
  have hne : ((2 * (4 * m + 4) : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp [hne]

/-! ### Part 3: Abelian Rigidity -/

private lemma abelian_rigidity {G : Type*} [CommGroup G] [Finite G]
    {K : Type*} [Field K] [CharZero K]
    (H₁ H₂ : Subgroup G) (χ₁ : H₁ →* Kˣ) (χ₂ : H₂ →* Kˣ)
    (heq : indChar H₁ χ₁ = indChar H₂ χ₂) :
    H₁ = H₂ ∧ ∀ (g : G) (h₁ : g ∈ H₁) (h₂ : g ∈ H₂), χ₁ ⟨g, h₁⟩ = χ₂ ⟨g, h₂⟩ := by
  classical
  have hidx : H₁.index = H₂.index := by
    have h1 := congrFun heq 1
    rw [indChar_one H₁ χ₁, indChar_one H₂ χ₂] at h1
    exact Nat.cast_injective h1
  have hformula : ∀ (H : Subgroup G) (χ : H →* Kˣ) (g : G),
      indChar H χ g = (H.index : K) * (if h : g ∈ H then ((χ ⟨g, h⟩ : Kˣ) : K) else 0) := by
    intro H χ g
    letI : Fintype G := Fintype.ofFinite G
    unfold indChar
    have hconj : ∀ x : G, x * g * x⁻¹ = g := fun x => by
      rw [mul_comm x g, mul_assoc, mul_inv_cancel, mul_one]
    have hterm : ∀ x : G,
        (if h : x * g * x⁻¹ ∈ H then ((χ ⟨x * g * x⁻¹, h⟩ : Kˣ) : K) else 0) =
        (if h : g ∈ H then ((χ ⟨g, h⟩ : Kˣ) : K) else 0) := fun x => by
      simp only [hconj x]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
    congr 1
    rw [← Nat.card_eq_fintype_card, ← Subgroup.index_mul_card H]
    have hHne : (Nat.card H : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos.ne')
    push_cast
    field_simp [hHne]
  have hpoint : ∀ g : G,
      (if h₁ : g ∈ H₁ then ((χ₁ ⟨g, h₁⟩ : Kˣ) : K) else 0) =
      (if h₂ : g ∈ H₂ then ((χ₂ ⟨g, h₂⟩ : Kˣ) : K) else 0) := by
    intro g
    have hg := congrFun heq g
    rw [hformula H₁ χ₁ g, hformula H₂ χ₂ g, hidx] at hg
    have hidx_ne : H₂.index ≠ 0 := by
      intro h0
      have hmul := Subgroup.index_mul_card H₂
      rw [h0, zero_mul] at hmul
      exact (Nat.card_pos (α := G)).ne' hmul.symm
    have hne : (H₂.index : K) ≠ 0 := Nat.cast_ne_zero.mpr hidx_ne
    exact mul_left_cancel₀ hne hg
  have hsub : H₁ = H₂ := by
    ext g
    have hp := hpoint g
    constructor
    · intro h₁
      by_contra h₂
      simp only [h₁, h₂, ↓reduceDIte] at hp
      exact Units.ne_zero _ hp
    · intro h₂
      by_contra h₁
      simp only [h₁, h₂, ↓reduceDIte] at hp
      exact Units.ne_zero _ hp.symm
  refine ⟨hsub, ?_⟩
  intro g h₁ h₂
  have hp := hpoint g
  simp only [h₁, h₂, ↓reduceDIte] at hp
  exact Units.ext hp

end MO250234Proof

theorem OMA.solution : type_of% @OMA.S_mo_250234.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ _ K _ _
    refine ⟨?_, ?_⟩
    · intro H χ
      exact ⟨MO250234Proof.indChar_isClassFunction H χ,
             MO250234Proof.indChar_one H χ,
             MO250234Proof.frobenius_reciprocity H χ⟩
    · intro H₁ H₂ χ₁ χ₂
      refine ⟨MO250234Proof.indChar_eq_iff_inner H₁ H₂ χ₁ χ₂, ?_⟩
      intro heq
      refine ⟨?_, fun g k => congrFun heq (g ^ k)⟩
      have h1 := congrFun heq 1
      rw [MO250234Proof.indChar_one H₁ χ₁, MO250234Proof.indChar_one H₂ χ₂] at h1
      exact Nat.cast_injective h1
  · intro m K _ _ ι hι
    have : NeZero (4 * m + 4) := ⟨by omega⟩
    have : Fact (1 < 4 * m + 4) := ⟨by omega⟩
    have hval1 : (1 : ZMod (4 * m + 4)).val = 1 := ZMod.val_one _
    have hval2 : (2 : ZMod (4 * m + 4)).val = 2 :=
      ZMod.val_natCast_of_lt (a := 2) (by omega)
    refine ⟨MO250234Proof.H1 m, MO250234Proof.H2 m, MO250234Proof.H3 m,
            MO250234Proof.chi1 m ι hι, MO250234Proof.chi2 m, MO250234Proof.chi3 m,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h
      have hmem : DihedralGroup.r (1 : ZMod (4 * m + 4)) ∈ MO250234Proof.H2 m := by
        rw [← h]; trivial
      change (1 : ZMod (4 * m + 4)).val % 2 = 0 at hmem
      rw [hval1] at hmem; omega
    · intro h
      have hmem : DihedralGroup.r (1 : ZMod (4 * m + 4)) ∈ MO250234Proof.H3 m := by
        rw [← h]; trivial
      change (1 : ZMod (4 * m + 4)).val % 2 = 0 at hmem
      rw [hval1] at hmem; omega
    · intro h
      have hmem : DihedralGroup.sr (0 : ZMod (4 * m + 4)) ∈ MO250234Proof.H3 m := by
        rw [← h]
        change (0 : ZMod (4 * m + 4)).val % 2 = 0; simp
      change (0 : ZMod (4 * m + 4)).val % 2 = 1 at hmem
      simp at hmem
    · exact MO250234Proof.index_H1 m
    · exact MO250234Proof.index_H2 m
    · exact MO250234Proof.index_H3 m
    · refine ⟨⟨DihedralGroup.r 1, trivial⟩, ?_⟩
      change (((MO250234Proof.ιUnit ι hι) ^ ((1 : ZMod (4 * m + 4)).val % 4) : Kˣ) : K) ^ 2 = -1
      rw [hval1]
      simpa [MO250234Proof.ιUnit] using hι
    · refine ⟨?_, ?_⟩
      · intro h
        rcases h with ⟨g, hg⟩
        cases g <;> exact MO250234Proof.signUnit_sq _
      · refine ⟨⟨DihedralGroup.r 2, ?_⟩, ?_⟩
        · change (2 : ZMod (4 * m + 4)).val % 2 = 0; rw [hval2]
        · intro h
          have h' := congrArg (fun u : Kˣ => (u : K)) h
          change ((MO250234Proof.signUnit (K := K) (decide ((2 : ZMod (4 * m + 4)).val % 4 = 0)) : Kˣ) : K) = 1 at h'
          rw [hval2] at h'
          simp only [show ¬ (2 % 4 = 0) by omega, decide_false, MO250234Proof.signUnit,
            Bool.false_eq_true, ↓reduceIte, Units.val_neg, Units.val_one] at h'
          have : (2 : K) = 0 := by linear_combination -h'
          exact two_ne_zero this
    · refine ⟨?_, ?_⟩
      · intro h
        rcases h with ⟨g, hg⟩
        cases g <;> exact MO250234Proof.signUnit_sq _
      · refine ⟨⟨DihedralGroup.r 2, ?_⟩, ?_⟩
        · change (2 : ZMod (4 * m + 4)).val % 2 = 0; rw [hval2]
        · intro h
          have h' := congrArg (fun u : Kˣ => (u : K)) h
          change ((MO250234Proof.signUnit (K := K) (decide ((2 : ZMod (4 * m + 4)).val % 4 = 0)) : Kˣ) : K) = 1 at h'
          rw [hval2] at h'
          simp only [show ¬ (2 % 4 = 0) by omega, decide_false, MO250234Proof.signUnit,
            Bool.false_eq_true, ↓reduceIte, Units.val_neg, Units.val_one] at h'
          have : (2 : K) = 0 := by linear_combination -h'
          exact two_ne_zero this
    · rw [MO250234Proof.indChar_H1_eq m ι hι, MO250234Proof.indChar_H2_eq m]
    · rw [MO250234Proof.indChar_H2_eq m, MO250234Proof.indChar_H3_eq m]
    · rw [MO250234Proof.indChar_H1_eq m ι hι]
      exact MO250234Proof.charInner_targetChar m
  · intro G _ _ K _ _ H₁ H₂ χ₁ χ₂ heq
    exact MO250234Proof.abelian_rigidity H₁ H₂ χ₁ χ₂ heq
