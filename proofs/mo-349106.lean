import OMAStatements.S_mo_349106
import Mathlib

-- Problem: finite subgroups of discrete arithmetic groups
-- Credit: @kent234535

open Matrix

namespace OMA.P349106

abbrev Mat₂ (F : Type*) := Matrix (Fin 2) (Fin 2) F

def adj₂ {F : Type*} [Ring F] (A : Mat₂ F) : Mat₂ F :=
  !![A 1 1, -A 0 1; -A 1 0, A 0 0]

theorem mul_adj₂_of_det_one {F : Type*} [CommRing F]
    (A : Mat₂ F) (h : A.det = 1) : A * adj₂ A = 1 := by
  have hd : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adj₂, Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | exact hd | (ring_nf at hd ⊢ <;> exact hd)

theorem adj₂_eq_transpose {F : Type*} [CommRing F]
    (A : Mat₂ F) (h : A.det = 1) (hOrth : Aᵀ * A = 1) :
    adj₂ A = Aᵀ := by
  calc
    adj₂ A = (Aᵀ * A) * adj₂ A := by rw [hOrth, one_mul]
    _ = Aᵀ := by rw [Matrix.mul_assoc, mul_adj₂_of_det_one A h, mul_one]

theorem rotation_shape {F : Type*} [CommRing F]
    (A : Mat₂ F) (h : A.det = 1) (hOrth : Aᵀ * A = 1) :
    A = !![A 0 0, -(A 1 0); A 1 0, A 0 0] := by
  have he := adj₂_eq_transpose A h hOrth
  have hd : A 1 1 = A 0 0 := by
    simpa [adj₂] using congrArg (fun M : Mat₂ F => M 0 0) he
  have hb : -(A 1 0) = A 0 1 := by
    simpa [adj₂] using congrArg (fun M : Mat₂ F => M 1 0) he
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hd, hb]

def toComplex (A : Mat₂ ℝ) : ℂ := ⟨A 0 0, A 1 0⟩

theorem toComplex_mul (A B : Mat₂ ℝ) (hDet : A.det = 1)
    (hOrth : Aᵀ * A = 1) : toComplex (A * B) = toComplex A * toComplex B := by
  have hShape := rotation_shape A hDet hOrth
  have hab : A 0 1 = -(A 1 0) := by
    simpa using congrArg (fun M : Mat₂ ℝ => M 0 1) hShape
  have had : A 1 1 = A 0 0 := by
    simpa using congrArg (fun M : Mat₂ ℝ => M 1 1) hShape
  apply Complex.ext
  · simp [toComplex, Matrix.mul_apply, Fin.sum_univ_two, hab, sub_eq_add_neg]
  · simp [toComplex, Matrix.mul_apply, Fin.sum_univ_two, had, add_comm]

theorem toComplex_injective_on_rotations (A B : Mat₂ ℝ) (ha : A.det = 1)
    (hb : B.det = 1) (haOrth : Aᵀ * A = 1) (hbOrth : Bᵀ * B = 1)
    (h : toComplex A = toComplex B) : A = B := by
  have h₁ : A 0 0 = B 0 0 := congrArg Complex.re h
  have h₂ : A 1 0 = B 1 0 := congrArg Complex.im h
  calc
    A = !![A 0 0, -(A 1 0); A 1 0, A 0 0] := rotation_shape A ha haOrth
    _ = !![B 0 0, -(B 1 0); B 1 0, B 0 0] := by rw [h₁, h₂]
    _ = B := (rotation_shape B hb hbOrth).symm

open scoped BigOperators

def averageGram {G : Type*} [Group G] [Fintype G] (ρ : G →* Mat₂ ℝ) : Mat₂ ℝ :=
  ∑ h : G, (ρ h)ᵀ * ρ h

theorem averageGram_invariant {G : Type*} [Group G] [Fintype G]
    (ρ : G →* Mat₂ ℝ) (g : G) :
    (ρ g)ᵀ * averageGram ρ * ρ g = averageGram ρ := by
  classical
  simp only [averageGram, Matrix.mul_sum, Matrix.sum_mul]
  calc
    ∑ h : G, (ρ g)ᵀ * ((ρ h)ᵀ * ρ h) * ρ g =
      ∑ h : G, (ρ (h * g))ᵀ * ρ (h * g) := by
        apply Finset.sum_congr rfl
        intro h _
        simp [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = ∑ h : G, (ρ h)ᵀ * ρ h :=
      Equiv.sum_comp (Equiv.mulRight g) (fun h : G => (ρ h)ᵀ * ρ h)

theorem cholesky_two (a b c : ℝ) (ha : 0 < a) (hdet : 0 < a * c - b ^ 2) :
    ∃ L : Mat₂ ℝ, L.det ≠ 0 ∧ Lᵀ * L = !![a, b; b, c] := by
  let p := Real.sqrt a
  let q := b / p
  let r := Real.sqrt (c - q ^ 2)
  have hp : 0 < p := Real.sqrt_pos.2 ha
  have hpp : p ^ 2 = a := Real.sq_sqrt ha.le
  have hq : p * q = b := by
    dsimp [q]
    field_simp
  have hqq : q ^ 2 = b ^ 2 / a := by
    dsimp [q]
    rw [div_pow, hpp]
  have hcr : 0 < c - q ^ 2 := by
    rw [hqq, sub_pos, div_lt_iff₀ ha]
    nlinarith
  have hr : 0 < r := Real.sqrt_pos.2 hcr
  have hrr : r ^ 2 = c - q ^ 2 := Real.sq_sqrt hcr.le
  refine ⟨!![p, q; 0, r], ?_, ?_⟩
  · simpa [Matrix.det_fin_two] using mul_ne_zero hp.ne' hr.ne'
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      nlinarith

def quad (M : Mat₂ ℝ) (x y : ℝ) : ℝ :=
  M 0 0 * x ^ 2 + (M 0 1 + M 1 0) * x * y + M 1 1 * y ^ 2

theorem quad_gram (A : Mat₂ ℝ) (x y : ℝ) :
    quad (Aᵀ * A) x y = (A 0 0 * x + A 0 1 * y) ^ 2 +
      (A 1 0 * x + A 1 1 * y) ^ 2 := by
  simp [quad, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem averageGram_quadratic_lower {G : Type*} [Group G] [Fintype G]
    (ρ : G →* Mat₂ ℝ) (x y : ℝ) :
    x ^ 2 + y ^ 2 ≤ quad (averageGram ρ) x y := by
  classical
  have hsum : quad (averageGram ρ) x y =
      ∑ h : G, quad ((ρ h)ᵀ * ρ h) x y := by
    simp only [quad, averageGram, Matrix.sum_apply, Finset.sum_add_distrib, Finset.sum_mul, add_mul]
  rw [hsum]
  have h₁ : quad ((ρ (1 : G))ᵀ * ρ 1) x y = x ^ 2 + y ^ 2 := by
    simp [quad]
  rw [← h₁]
  exact Finset.single_le_sum (f := fun h : G => quad ((ρ h)ᵀ * ρ h) x y)
    (fun i _ => by rw [quad_gram]; positivity) (Finset.mem_univ (1 : G))

theorem averageGram_cholesky {G : Type*} [Group G] [Fintype G]
    (ρ : G →* Mat₂ ℝ) :
    ∃ L : Mat₂ ℝ, L.det ≠ 0 ∧ Lᵀ * L = averageGram ρ := by
  let M := averageGram ρ
  let a := M 0 0
  let b := M 0 1
  let c := M 1 1
  have hsym : Mᵀ = M := by
    ext i j
    simp only [M, averageGram, Matrix.transpose_apply, Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro h _
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_congr rfl (fun z _ => mul_comm _ _)
  have hm : M 1 0 = b := by
    simpa [b] using congrArg (fun A : Mat₂ ℝ => A 0 1) hsym
  have ha₁ : 1 ≤ a := by
    simpa [a, M, quad] using averageGram_quadratic_lower ρ 1 0
  have ha : 0 < a := by linarith
  have hexpand : quad M (-b) a = a * (a * c - b ^ 2) := by
    simp only [quad, hm, show M 0 0 = a from rfl,
      show M 0 1 = b from rfl, show M 1 1 = c from rfl]
    ring
  have hdet : 0 < a * c - b ^ 2 := by
    have hl : (-b) ^ 2 + a ^ 2 ≤ quad M (-b) a :=
      averageGram_quadratic_lower ρ (-b) a
    rw [hexpand] at hl
    have hh : 0 < (-b) ^ 2 + a ^ 2 := by positivity
    by_cases hpos : 0 < a * c - b ^ 2
    · exact hpos
    · exact False.elim ((not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos ha.le
        (le_of_not_gt hpos))) (hh.trans_le hl))
  obtain ⟨L, hL, hEq⟩ := cholesky_two a b c ha hdet
  refine ⟨L, hL, hEq.trans ?_⟩
  change !![a, b; b, c] = M
  ext i j
  fin_cases i <;> fin_cases j <;> simp [a, b, c, hm]

theorem faithful_real_special_linear_has_complex_character
    {G : Type*} [Group G] [Fintype G] (ρ : G →* Mat₂ ℝ)
    (hInj : Function.Injective ρ) (hDet : ∀ g, (ρ g).det = 1) :
    ∃ χ : G →* ℂ, Function.Injective χ ∧
      ∀ g, χ g + χ g⁻¹ = ((ρ g).trace : ℂ) := by
  obtain ⟨L, hL, hGram⟩ := averageGram_cholesky ρ
  have hu : IsUnit L.det := isUnit_iff_ne_zero.mpr hL
  have hLR := Matrix.mul_nonsing_inv L hu
  have hRL := Matrix.nonsing_inv_mul L hu
  have hT : (L⁻¹)ᵀ * Lᵀ = 1 := by
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hLR
  let C (g : G) := L * ρ g * L⁻¹
  have hCD (g : G) : (C g).det = 1 := by
    simpa [C, Matrix.det_mul, hDet] using congrArg Matrix.det hLR
  have hCO (g : G) : (C g)ᵀ * C g = 1 := by
    calc
      (C g)ᵀ * C g =
          (L⁻¹)ᵀ * ((ρ g)ᵀ * (Lᵀ * L) * ρ g) * L⁻¹ := by
        simp [C, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (L⁻¹)ᵀ * (Lᵀ * L) * L⁻¹ := by
        rw [hGram, averageGram_invariant]
      _ = ((L⁻¹)ᵀ * Lᵀ) * (L * L⁻¹) := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [hT, hLR, one_mul]
  have hCm (g h : G) : C (g * h) = C g * C h := by
    simp only [C, map_mul]
    symm
    calc
      (L * ρ g * L⁻¹) * (L * ρ h * L⁻¹) =
          (L * ρ g) * (L⁻¹ * L) * ρ h * L⁻¹ := by simp [Matrix.mul_assoc]
      _ = L * (ρ g * ρ h) * L⁻¹ := by rw [hRL, mul_one, Matrix.mul_assoc L]
  let χ : G →* ℂ :=
    { toFun := fun g => toComplex (C g)
      map_one' := by apply Complex.ext <;> simp [C, hLR, toComplex]
      map_mul' := fun g h => by rw [hCm, toComplex_mul _ _ (hCD g) (hCO g)] }
  refine ⟨χ, ?_, ?_⟩
  · intro g h he
    have hC : C g = C h :=
      toComplex_injective_on_rotations _ _ (hCD g) (hCD h) (hCO g) (hCO h) he
    apply hInj
    have hc := congrArg (fun A : Mat₂ ℝ => L⁻¹ * A * L) hC
    change L⁻¹ * (L * ρ g * L⁻¹) * L = L⁻¹ * (L * ρ h * L⁻¹) * L at hc
    have hc' : L⁻¹ * (L * ρ g) = L⁻¹ * (L * ρ h) := by
      simpa only [Matrix.mul_assoc, hRL, mul_one] using hc
    simpa only [← Matrix.mul_assoc, hRL, one_mul] using hc'
  · intro g
    have hOne : C (1 : G) = 1 := by simp [C, hLR]
    have hm : C g * C g⁻¹ = 1 := by rw [← hCm, mul_inv_cancel, hOne]
    have hi : C g⁻¹ = (C g)ᵀ := by
      calc
        C g⁻¹ = ((C g)ᵀ * C g) * C g⁻¹ := by rw [hCO, one_mul]
        _ = (C g)ᵀ := by rw [Matrix.mul_assoc, hm, mul_one]
    have ht : (C g).trace = (ρ g).trace := by
      change (L * ρ g * L⁻¹).trace = (ρ g).trace
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hRL, one_mul]
    have hs := rotation_shape (C g) (hCD g) (hCO g)
    have hb : C g 0 1 = -(C g 1 0) := by
      simpa using congrArg (fun A : Mat₂ ℝ => A 0 1) hs
    have hd : C g 1 1 = C g 0 0 := by
      simpa using congrArg (fun A : Mat₂ ℝ => A 1 1) hs
    change toComplex (C g) + toComplex (C g⁻¹) = ((ρ g).trace : ℂ)
    rw [hi, ← ht]
    apply Complex.ext <;> simp [toComplex, Matrix.trace, Fin.sum_univ_two, hb, hd]


theorem finite_real_special_linear_is_cyclic
    {G : Type*} [Group G] [Fintype G] (ρ : G →* Mat₂ ℝ)
    (hInj : Function.Injective ρ) (hDet : ∀ g, (ρ g).det = 1) : IsCyclic G := by
  obtain ⟨χ, hχ, _⟩ := faithful_real_special_linear_has_complex_character ρ hInj hDet
  exact isCyclic_of_injective_ringHom χ hχ

theorem cyclic_trace_primitive_root
    {G : Type*} [Group G] [Fintype G] (ρ : G →* Mat₂ ℝ)
    (hInj : Function.Injective ρ) (hDet : ∀ g, (ρ g).det = 1) :
    ∃ g : G, ∃ ζ : ℂ, IsPrimitiveRoot ζ (Fintype.card G) ∧
      ζ + ζ⁻¹ = ((ρ g).trace : ℂ) := by
  obtain ⟨χ, hχ, htrace⟩ := faithful_real_special_linear_has_complex_character ρ hInj hDet
  have hcyc : IsCyclic G := isCyclic_of_injective_ringHom χ hχ
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp hcyc
  have hord : orderOf (χ g) = Fintype.card G := by
    rw [orderOf_injective χ hχ, hg, Nat.card_eq_fintype_card]
  have hmul : χ g * χ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have hz : χ g ≠ 0 := by
    intro h
    rw [h, zero_mul] at hmul
    exact zero_ne_one hmul
  have hinv : χ g⁻¹ = (χ g)⁻¹ := by
    calc
      χ g⁻¹ = (χ g)⁻¹ * (χ g * χ g⁻¹) := by
        rw [← mul_assoc, inv_mul_cancel₀ hz, one_mul]
      _ = (χ g)⁻¹ := by rw [hmul, mul_one]
  refine ⟨g, χ g, ?_, ?_⟩
  · rw [← hord]
    exact ⟨pow_orderOf_eq_one _, fun n hn => orderOf_dvd_of_pow_eq_one hn⟩
  · rw [← hinv]
    exact htrace g

theorem necessary_cyclotomic_trace
    {O G : Type*} [CommRing O] [Group G] [Fintype G]
    (σ : O →+* ℝ) (hσ : Function.Injective σ)
    (ι : G →* Matrix.SpecialLinearGroup (Fin 2) O) (hι : Function.Injective ι) :
    ∃ t : O, ∃ ζ : ℂ, IsPrimitiveRoot ζ (Fintype.card G) ∧ ζ + ζ⁻¹ = (σ t : ℂ) := by
  let η := (Matrix.SpecialLinearGroup.map σ).comp ι
  let ρ : G →* Mat₂ ℝ :=
    { toFun := fun g => ↑(η g)
      map_one' := by rw [map_one]; rfl
      map_mul' := by intro x y; rw [map_mul]; rfl }
  have hρ : Function.Injective ρ := by
    intro x y hxy
    apply hι
    apply Subtype.ext
    ext i j
    exact hσ (congrFun (congrFun hxy i) j)
  have hDet (g : G) : (ρ g).det = 1 := Matrix.SpecialLinearGroup.det_coe _
  obtain ⟨g, ζ, hζ, ht⟩ := cyclic_trace_primitive_root ρ hρ hDet
  refine ⟨(ι g : Mat₂ O).trace, ζ, hζ, ht.trans ?_⟩
  congr 1
  simp [ρ, η, Matrix.SpecialLinearGroup.map_apply_coe, Matrix.trace, Fin.sum_univ_two]

end OMA.P349106

open Matrix

namespace OMA.P349106

def companion {F : Type*} [Ring F] (t : F) : Matrix (Fin 2) (Fin 2) F :=
  !![0, -1; 1, t]

def eigenbasis {F : Type*} [Ring F] (u v : F) : Matrix (Fin 2) (Fin 2) F :=
  !![1, 1; -u, -v]

theorem det_companion {F : Type*} [CommRing F] (t : F) :
    (companion t).det = 1 := by
  simp [companion, Matrix.det_fin_two]

theorem companion_mul_eigenbasis {F : Type*} [Field F] (u v : F) (h : u * v = 1) :
    companion (u + v) * eigenbasis u v =
      eigenbasis u v * Matrix.diagonal ![u, v] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [companion, eigenbasis, Matrix.mul_apply, Fin.sum_univ_two] <;>
    linear_combination -h

theorem det_eigenbasis {F : Type*} [Field F] (u v : F) :
    (eigenbasis u v).det = u - v := by
  simp [eigenbasis, Matrix.det_fin_two, sub_eq_add_neg, add_comm]

theorem companion_pow_mul_eigenbasis {F : Type*} [Field F] (u v : F)
    (h : u * v = 1) (n : ℕ) :
    companion (u + v) ^ n * eigenbasis u v =
      eigenbasis u v * (Matrix.diagonal ![u, v]) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_assoc, companion_mul_eigenbasis u v h, ← mul_assoc, ih,
      mul_assoc, ← pow_succ]

theorem companion_pow_eq_one_iff_diagonal {F : Type*} [Field F] (u v : F)
    (h : u * v = 1) (huv : u ≠ v) (n : ℕ) :
    companion (u + v) ^ n = 1 ↔ (Matrix.diagonal ![u, v]) ^ n = 1 := by
  let P := eigenbasis u v
  have hu : IsUnit P.det := by
    change IsUnit (eigenbasis u v).det
    rw [det_eigenbasis]
    exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr huv)
  have hP := companion_pow_mul_eigenbasis u v h n
  change companion (u + v) ^ n * P = P * (Matrix.diagonal ![u, v]) ^ n at hP
  constructor
  · intro hn
    rw [hn, one_mul] at hP
    calc
      (Matrix.diagonal ![u, v]) ^ n =
          P⁻¹ * (P * (Matrix.diagonal ![u, v]) ^ n) :=
        (Matrix.nonsing_inv_mul_cancel_left P _ hu).symm
      _ = 1 := by rw [← hP, Matrix.nonsing_inv_mul P hu]
  · intro hn
    rw [hn, mul_one] at hP
    calc
      companion (u + v) ^ n = companion (u + v) ^ n * P * P⁻¹ :=
        (Matrix.mul_nonsing_inv_cancel_right P _ hu).symm
      _ = 1 := by rw [hP, Matrix.mul_nonsing_inv P hu]

theorem companion_pow_eq_one_iff {F : Type*} [Field F] (u v : F)
    (h : u * v = 1) (huv : u ≠ v) (n : ℕ) :
    companion (u + v) ^ n = 1 ↔ u ^ n = 1 := by
  rw [companion_pow_eq_one_iff_diagonal u v h huv n, Matrix.diagonal_pow]
  constructor
  · intro H
    simpa using congrArg (fun A : Matrix (Fin 2) (Fin 2) F => A 0 0) H
  · intro hu
    have hv : v ^ n = 1 := by
      have H := congrArg (fun x : F => x ^ n) h
      simpa [mul_pow, hu] using H
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hu, hv]

theorem companion_order_of_primitive_trace
    {O : Type*} [CommRing O] (f : O →+* ℂ) (hf : Function.Injective f)
    (t : O) (ζ : ℂ) (hζ : ζ ≠ 0) (hd : ζ ≠ ζ⁻¹) (ht : f t = ζ + ζ⁻¹) :
    orderOf (companion t) = orderOf ζ := by
  let F : Matrix (Fin 2) (Fin 2) O →+* Matrix (Fin 2) (Fin 2) ℂ := f.mapMatrix
  have hF : Function.Injective F := by
    intro A B h
    ext i j
    exact hf (congrFun (congrFun h i) j)
  have hMap : F (companion t) = companion (ζ + ζ⁻¹) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [F, RingHom.mapMatrix_apply, companion, ht]
  have hPow (m : ℕ) : companion t ^ m = 1 ↔ ζ ^ m = 1 := by
    rw [← hF.eq_iff, map_pow, map_one, hMap]
    exact companion_pow_eq_one_iff ζ ζ⁻¹ (mul_inv_cancel₀ hζ) hd m
  apply Nat.dvd_antisymm
  · exact orderOf_dvd_of_pow_eq_one ((hPow _).mpr (pow_orderOf_eq_one ζ))
  · exact orderOf_dvd_of_pow_eq_one ((hPow _).mp (pow_orderOf_eq_one (companion t)))

theorem sufficient_cyclotomic_trace
    {O : Type*} [CommRing O] (f : O →+* ℂ) (hf : Function.Injective f)
    (m : ℕ) (hm : 2 < m) (t : O) (ζ : ℂ)
    (hζ : IsPrimitiveRoot ζ m) (ht : f t = ζ + ζ⁻¹) :
    ∃ H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) O), Nat.card H = m := by
  have ho : orderOf ζ = m :=
    Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hζ.pow_eq_one)
      (hζ.dvd_of_pow_eq_one _ (pow_orderOf_eq_one ζ))
  have hz : ζ ≠ 0 := by
    intro he
    have hpow := hζ.pow_eq_one
    rw [he, zero_pow (by omega : m ≠ 0)] at hpow
    exact zero_ne_one hpow
  have hd : ζ ≠ ζ⁻¹ := by
    intro he
    have hpow : ζ ^ 2 = 1 := by
      calc
        ζ ^ 2 = ζ * ζ⁻¹ := by rw [pow_two]; exact congrArg (fun x => ζ * x) he
        _ = 1 := mul_inv_cancel₀ hz
    have hdiv := hζ.dvd_of_pow_eq_one 2 hpow
    exact (not_le_of_gt hm) (Nat.le_of_dvd (by decide : 0 < 2) hdiv)
  let A : Matrix.SpecialLinearGroup (Fin 2) O := ⟨companion t, det_companion t⟩
  let coeHom : Matrix.SpecialLinearGroup (Fin 2) O →*
      Matrix (Fin 2) (Fin 2) O :=
    { toFun := fun a => ↑a
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hcoe : Function.Injective coeHom := Subtype.val_injective
  have hA : orderOf A = m := by
    calc
      orderOf A = orderOf (coeHom A) := (orderOf_injective coeHom hcoe A).symm
      _ = m := (companion_order_of_primitive_trace f hf t ζ hz hd ht).trans ho
  exact ⟨Subgroup.zpowers A, (Nat.card_zpowers A).trans hA⟩

theorem small_orders_real_embeddable
    {O : Type*} [CommRing O] (σ : O →+* ℝ) (m : ℕ) (hm : m = 1 ∨ m = 2) :
    ∃ H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) O), Nat.card H = m := by
  rcases hm with rfl | rfl
  · refine ⟨Subgroup.zpowers (1 : Matrix.SpecialLinearGroup (Fin 2) O), ?_⟩
    rw [Nat.card_zpowers, orderOf_one]
  · let A : Matrix.SpecialLinearGroup (Fin 2) O :=
      ⟨-1, by simp [Matrix.det_fin_two]⟩
    have hsq : A ^ 2 = 1 := by
      apply Subtype.ext
      change (-1 : Matrix (Fin 2) (Fin 2) O) ^ 2 = 1
      simp
    have hne : A ≠ 1 := by
      intro he
      have hc := congrArg (fun B : Matrix.SpecialLinearGroup (Fin 2) O => σ (B 0 0)) he
      norm_num [A] at hc
    have ho : orderOf A = 2 := by
      rcases (Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hsq) with h | h
      · exact False.elim (hne (orderOf_eq_one_iff.mp h))
      · exact h
    exact ⟨Subgroup.zpowers A, (Nat.card_zpowers A).trans ho⟩

end OMA.P349106

namespace OMA.P349106

theorem finite_subgroup_order_iff_cyclotomic_trace
    {O : Type*} [CommRing O] (σ : O →+* ℝ) (hσ : Function.Injective σ)
    (m : ℕ) (hm : 0 < m) :
    (∃ H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) O), Nat.card H = m) ↔
      (m = 1 ∨ m = 2 ∨ ∃ t : O, ∃ ζ : ℂ,
        IsPrimitiveRoot ζ m ∧ ζ + ζ⁻¹ = (σ t : ℂ)) := by
  constructor
  · rintro ⟨H, hH⟩
    letI : Finite H := Nat.finite_of_card_ne_zero (hH.symm ▸ hm.ne')
    letI : Fintype H := Fintype.ofFinite H
    obtain ⟨t, ζ, hζ, ht⟩ := necessary_cyclotomic_trace σ hσ H.subtype Subtype.val_injective
    rw [← Nat.card_eq_fintype_card, hH] at hζ
    exact Or.inr (Or.inr ⟨t, ζ, hζ, ht⟩)
  · rintro (h | h | ⟨t, ζ, hζ, ht⟩)
    · exact small_orders_real_embeddable σ m (Or.inl h)
    · exact small_orders_real_embeddable σ m (Or.inr h)
    · by_cases h : 2 < m
      · exact sufficient_cyclotomic_trace (Complex.ofRealHom.comp σ)
          (Complex.ofReal_injective.comp hσ) m h t ζ hζ ht.symm
      · apply small_orders_real_embeddable σ m
        omega

end OMA.P349106

open NumberField in
theorem OMA.solution : type_of% @OMA.S_mo_349106.main := by
  intro K _ _ _ _ σ m hm
  exact OMA.P349106.finite_subgroup_order_iff_cyclotomic_trace
    (σ.comp (algebraMap (𝓞 K) K))
    (σ.injective.comp (IsFractionRing.injective (𝓞 K) K)) m hm
