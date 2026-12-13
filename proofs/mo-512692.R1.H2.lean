import OMAReductions.R_mo_512692_R1

namespace OMA.F1MO512692
open OMA.S_mo_512692

section General

variable {K L : Type*} [Field K] [Field L]

theorem evalForm_map {d : ℕ} {E : Type*} [Field E] (ι : K →+* L) (φ : L →+* E)
    (f : BinaryForm K d) (x z : L) :
    φ (evalForm ι f x z) = evalForm (φ.comp ι) f (φ x) (φ z) := by
  simp [evalForm, map_sum, map_mul, map_pow]

theorem evalForm_smul {d : ℕ} (ι : K →+* L) (f : BinaryForm K d) (t x z : L) :
    evalForm ι f (t * x) (t * z) = t ^ d * evalForm ι f x z := by
  unfold evalForm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : j.val + (d - j.val) = d := Nat.add_sub_cancel' (Nat.le_of_lt_succ j.isLt)
  calc ι (f j) * (t * x) ^ j.val * (t * z) ^ (d - j.val)
      = (t ^ j.val * t ^ (d - j.val)) * (ι (f j) * x ^ j.val * z ^ (d - j.val)) := by
        rw [mul_pow, mul_pow]; ring
    _ = t ^ d * (ι (f j) * x ^ j.val * z ^ (d - j.val)) := by rw [← pow_add, hj]

/-- Number of points of the fibre over `(x : z)`. -/
noncomputable def fib (ι : K →+* L) (M : Model K) (x z : L) : ℕ :=
  Nat.card {y : L // equation ι M x z y = 0}

theorem fib_smul (ι : K →+* L) (M : Model K) (t x z : L) (ht : t ≠ 0) :
    fib ι M (t * x) (t * z) = fib ι M x z := by
  unfold fib
  symm
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.mulLeft₀ (t ^ 3) (pow_ne_zero 3 ht)) ?_)
  intro y
  simp only [Equiv.mulLeft₀_apply]
  unfold equation
  rw [evalForm_smul, evalForm_smul]
  constructor
  · intro h
    linear_combination (t ^ 6) * h
  · intro h
    have h6 : t ^ 6 ≠ 0 := pow_ne_zero 6 ht
    have : t ^ 6 * (y ^ 2 + evalForm ι M.h x z * y - evalForm ι M.f x z) = 0 := by
      linear_combination h
    exact (mul_eq_zero.1 this).resolve_left h6

theorem fib_zero (ι : K →+* L) (M : Model K) : fib ι M 0 0 = 1 := by
  have h3 := evalForm_smul ι M.h 0 1 1
  have h6 := evalForm_smul ι M.f 0 1 1
  simp only [zero_mul] at h3 h6
  unfold fib equation
  rw [h3, h6]
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun y1 y2 => ?_⟩, ⟨⟨0, by ring⟩⟩⟩
  have e1 : (y1 : L) ^ 2 = 0 := by have := y1.2; linear_combination this
  have e2 : (y2 : L) ^ 2 = 0 := by have := y2.2; linear_combination this
  exact Subtype.ext ((pow_eq_zero_iff (by norm_num)).1 e1 |>.trans ((pow_eq_zero_iff (by norm_num)).1 e2).symm)

theorem total [Fintype L] (ι : K →+* L) (M : Model K) :
    ∑ v : L × L, fib ι M v.1 v.2 = 1 + (Fintype.card L - 1) * pointCount ι M := by
  classical
  have hp : pointCount ι M = ∑ x, fib ι M x 1 + fib ι M 1 0 := rfl
  rw [hp, Fintype.sum_prod_type_right]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : L))]
  have hz : ∀ z ∈ (Finset.univ : Finset L).erase 0, ∑ x, fib ι M x z = ∑ x, fib ι M x 1 := by
    intro z hz
    have hz0 : z ≠ 0 := Finset.ne_of_mem_erase hz
    have hb : Function.Bijective (fun x : L => x / z) := by
      refine ⟨fun a b h => ?_, fun b => ⟨b * z, by field_simp⟩⟩
      have := congrArg (· * z) h
      simpa [div_mul_cancel₀ _ hz0] using this
    refine Fintype.sum_bijective (fun x : L => x / z) hb _ _ fun x => ?_
    have := fib_smul ι M z (x / z) 1 hz0
    rw [mul_one, mul_div_cancel₀ _ hz0] at this
    exact this
  rw [Finset.sum_congr rfl hz, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, smul_eq_mul]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : L))]
  have hx : ∀ x ∈ (Finset.univ : Finset L).erase 0, fib ι M x 0 = fib ι M 1 0 := by
    intro x hx
    have hx0 : x ≠ 0 := Finset.ne_of_mem_erase hx
    have := fib_smul ι M x 1 0 hx0
    rwa [mul_one, mul_zero] at this
  rw [Finset.sum_congr rfl hx, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, smul_eq_mul, fib_zero]
  ring

theorem pointCount_iso [Fintype L] (ι : K →+* L) (φ : L →+* AlgebraicClosure K)
    (hφ : φ.comp ι = algebraMap K (AlgebraicClosure K)) (M N : Model K)
    (hMN : Isomorphic M N) : pointCount ι M = pointCount ι N := by
  obtain ⟨a, b, c, d, u, hdet, hu, r, hid⟩ := hMN
  have hc : ∀ k : K, φ (ι k) = algebraMap K (AlgebraicClosure K) k := fun k => by
    rw [← hφ]; rfl
  have key : ∀ x z : L,
      evalForm ι N.h (ι a * x + ι b * z) (ι c * x + ι d * z) =
          ι u * evalForm ι M.h x z - 2 * evalForm ι r x z ∧
      evalForm ι N.f (ι a * x + ι b * z) (ι c * x + ι d * z) =
          (ι u) ^ 2 * evalForm ι M.f x z + (evalForm ι r x z) ^ 2 +
            evalForm ι N.h (ι a * x + ι b * z) (ι c * x + ι d * z) * evalForm ι r x z := by
    intro x z
    obtain ⟨h1, h2⟩ := hid (φ x) (φ z)
    constructor
    · apply φ.injective
      simp only [map_add, map_mul, map_sub, map_ofNat, evalForm_map, hφ, hc]
      exact h1
    · apply φ.injective
      simp only [map_add, map_mul, map_pow, evalForm_map, hφ, hc]
      exact h2
  have hu' : ι u ≠ 0 := (map_ne_zero ι).2 hu
  have hdet' : ι a * ι d - ι b * ι c ≠ 0 := by
    rw [← map_mul, ← map_mul, ← map_sub]; exact (map_ne_zero ι).2 hdet
  have hfib : ∀ x z : L, fib ι N (ι a * x + ι b * z) (ι c * x + ι d * z) = fib ι M x z := by
    intro x z
    obtain ⟨hH, hF⟩ := key x z
    unfold fib
    symm
    refine Nat.card_congr (Equiv.subtypeEquiv
      ((Equiv.mulLeft₀ (ι u) hu').trans (Equiv.addRight (evalForm ι r x z))) ?_)
    intro y
    simp only [Equiv.trans_apply, Equiv.mulLeft₀_apply, Equiv.coe_addRight]
    unfold equation
    constructor
    · intro h
      linear_combination (ι u) ^ 2 * h - hF + (ι u * y) * hH
    · intro h
      have : (ι u) ^ 2 * (y ^ 2 + evalForm ι M.h x z * y - evalForm ι M.f x z) = 0 := by
        linear_combination h + hF - (ι u * y) * hH
      exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero 2 hu')
  let A : L × L → L × L := fun v => (ι a * v.1 + ι b * v.2, ι c * v.1 + ι d * v.2)
  have hA : Function.Injective A := by
    rintro ⟨x1, z1⟩ ⟨x2, z2⟩ h
    simp only [A, Prod.mk.injEq] at h
    obtain ⟨e1, e2⟩ := h
    have hx : (ι a * ι d - ι b * ι c) * (x1 - x2) = 0 := by
      linear_combination (ι d) * e1 - (ι b) * e2
    have hz : (ι a * ι d - ι b * ι c) * (z1 - z2) = 0 := by
      linear_combination (ι a) * e2 - (ι c) * e1
    have hx' := (mul_eq_zero.1 hx).resolve_left hdet'
    have hz' := (mul_eq_zero.1 hz).resolve_left hdet'
    simp only [Prod.mk.injEq]
    exact ⟨sub_eq_zero.1 hx', sub_eq_zero.1 hz'⟩
  have hAb : Function.Bijective A := Finite.injective_iff_bijective.1 hA
  have hsum : ∑ v : L × L, fib ι N v.1 v.2 = ∑ v : L × L, fib ι M v.1 v.2 := by
    rw [← Fintype.sum_bijective A hAb (fun v => fib ι N (A v).1 (A v).2)
      (fun v => fib ι N v.1 v.2) (fun v => rfl)]
    exact Fintype.sum_congr _ _ fun v => hfib v.1 v.2
  rw [total, total] at hsum
  have hq : 0 < Fintype.card L - 1 := by
    have := Fintype.one_lt_card (α := L)
    omega
  exact (Nat.eq_of_mul_eq_mul_left hq (by omega)).symm

end General

theorem H2_holds : OMA.R_mo_512692_R1.H2 := by
  intro p _ L _ _ ι M N hMN
  have emb : ∀ {E : Type} [Field E] [Fintype E] (κ : ZMod p →+* E),
      ∃ φ : E →+* AlgebraicClosure (ZMod p), φ.comp κ = algebraMap _ _ := by
    intro E _ _ κ
    let _ : Algebra (ZMod p) E := κ.toAlgebra
    have : Module.Finite (ZMod p) E := Module.Finite.of_finite
    have : Algebra.IsAlgebraic (ZMod p) E := Algebra.IsAlgebraic.of_finite (ZMod p) E
    exact ⟨(IsAlgClosed.lift : E →ₐ[ZMod p] AlgebraicClosure (ZMod p)).toRingHom,
      RingHom.ext_zmod _ _⟩
  obtain ⟨φ1, h1⟩ := emb (RingHom.id (ZMod p))
  obtain ⟨φ2, h2⟩ := emb ι
  exact ⟨pointCount_iso _ φ1 h1 M N hMN, pointCount_iso _ φ2 h2 M N hMN⟩

end OMA.F1MO512692

theorem OMA.solution : OMA.R_mo_512692_R1.H2 := OMA.F1MO512692.H2_holds
