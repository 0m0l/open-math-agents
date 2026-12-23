import OMAStatements.S_mo_230851
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Tactic

namespace Mo230851

open Finset Matrix
open scoped ComplexConjugate

lemma finite_orthogonality {N Q : ℕ} [NeZero Q] (hNQ : N ≤ Q) (i j : Fin N) :
    ∑ x : Fin Q, Complex.exp (2 * Real.pi * Complex.I *
      (((i.val : ℂ) - j.val) * x.val) / Q) = if i = j then (Q : ℂ) else 0 := by
  let e := (ZMod.finEquiv Q).toEquiv
  have he (x : Fin Q) : e x = (x.val : ZMod Q) := by
    cases Q with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ q => exact Fin.ext ((Nat.mod_eq_of_lt x.isLt).symm)
  let d : ZMod Q := (i.val : ZMod Q) - j.val
  have hd : d = 0 ↔ i = j := by
    change (i.val : ZMod Q) - j.val = 0 ↔ _
    rw [sub_eq_zero]
    constructor
    · intro h
      apply Fin.ext
      simpa only [ZMod.val_natCast_of_lt (i.isLt.trans_le hNQ),
        ZMod.val_natCast_of_lt (j.isLt.trans_le hNQ)] using congrArg ZMod.val h
    · rintro rfl
      rfl
  calc
    _ = ∑ x : Fin Q, ZMod.stdAddChar (e x * d) := by
      apply sum_congr rfl
      intro x _
      rw [he, show (x.val : ZMod Q) * d =
        (((i.val : ℤ) - j.val) * x.val : ℤ) from by push_cast; dsimp [d]; ring,
        ZMod.stdAddChar_coe]
      push_cast
      rfl
    _ = _ := by
      rw [e.sum_comp (fun x => ZMod.stdAddChar (x * d)), AddChar.sum_mulShift d
        (ZMod.isPrimitive_stdAddChar Q)]
      simp [hd, apply_ite Nat.cast]

def rows {ι X R : Type*} (V : X → ι → R) (a : ι → X) : Matrix ι ι R :=
  fun i j => V (a i) j

lemma W_pos_injective {ι X : Type*} [Fintype ι] [DecidableEq ι]
    (V : X → ι → ℂ) {a : ι → X} (ha : 0 < Complex.normSq (rows V a).det) :
    Function.Injective a := by
  intro i j hij
  by_contra hne
  have h := Matrix.det_zero_of_row_eq (M := rows V a) hne (congrArg V hij)
  simp [h] at ha

lemma integrate_rows {ι X R : Type*} [Fintype ι] [DecidableEq ι] [Fintype X] [CommRing R]
    (g : ι → X → R) (U : X → ι → R) :
    ∑ a : ι → X, (∏ i, g i (a i)) * (rows U a).det =
      (Matrix.of fun i j => ∑ x, g i x * U x j).det := by
  let L := (Matrix.detRowAlternating (n := ι) (R := R)).toMultilinearMap
  have h := L.map_sum (fun (i : ι) (x : X) => g i x • U x)
  change _ = L (fun i j => ∑ x, g i x * U x j)
  convert h.symm using 1
  · apply sum_congr rfl
    intro a _
    exact (Matrix.det_mul_column _ (rows U a)).symm
  · congr 1
    ext i j
    simp

lemma andreief_symmetric {ι X R : Type*} [Fintype ι] [DecidableEq ι] [Fintype X] [CommRing R]
    (V U : X → ι → R) (H : (ι → X) → R)
    (hH : ∀ a (σ : Equiv.Perm ι), H (a ∘ σ) = H a) :
    ∑ a, (rows V a).det * (rows U a).det * H a =
      (Fintype.card ι).factorial * ∑ a, (∏ i, V (a i) i) * (rows U a).det * H a := by
  simp_rw [Matrix.det_apply' (rows V _), sum_mul]
  rw [sum_comm]
  have term (σ : Equiv.Perm ι) :
      ∑ a : ι → X, (σ.sign : ℤ) * (∏ i, V (a (σ i)) i) * (rows U a).det * H a =
      ∑ a : ι → X, (∏ i, V (a i) i) * (rows U a).det * H a := by
    let e : (ι → X) ≃ (ι → X) := Equiv.arrowCongr σ.symm (Equiv.refl X)
    apply Fintype.sum_equiv e
    intro a
    change _ = (∏ i, V (a (σ i)) i) * (rows U (a ∘ σ)).det * H (a ∘ σ)
    rw [hH, show rows U (a ∘ σ) = (rows U a).submatrix σ id from rfl, Matrix.det_permute]
    ring
  simp only [rows] at term ⊢
  simp_rw [term]
  simp [Fintype.card_perm]

lemma andreief {ι X R : Type*} [Fintype ι] [DecidableEq ι] [Fintype X] [CommRing R]
    (V U : X → ι → R) (w : X → R) :
    ∑ a, (rows V a).det * (rows U a).det * (∏ i, w (a i)) =
      (Fintype.card ι).factorial *
        (Matrix.of fun i j => ∑ x, (V x i * w x) * U x j).det := by
  rw [andreief_symmetric V U _ (fun a σ => Equiv.prod_comp σ (fun i => w (a i))),
    ← integrate_rows]
  congr 1
  apply sum_congr rfl
  intro a _
  rw [prod_mul_distrib]
  ring

structure Grid (N Q : ℕ) where
  v : Fin Q → Fin N → ℂ
  v_eq : ∀ x i, v x i = Complex.exp (2 * Real.pi * Complex.I *
    ((i.val : ℂ) * x.val) / Q)
  K : ℤ → ℂ
  K_eq : ∀ d, K d = ∑ i : Fin N, Complex.exp (2 * Real.pi * Complex.I *
    ((i.val : ℂ) * d) / Q)
  W : (Fin N → Fin Q) → ℝ
  W_eq : ∀ a, W a = Complex.normSq (rows v a).det

lemma grid_exists (N Q : ℕ) : Nonempty (Grid N Q) := by
  let v (x : Fin Q) (i : Fin N) := Complex.exp (2 * Real.pi * Complex.I *
    ((i.val : ℂ) * x.val) / Q)
  exact ⟨⟨v, fun _ _ => rfl, _, fun _ => rfl, fun a => Complex.normSq (rows v a).det, fun _ => rfl⟩⟩

lemma phase_mul_conj (Q : ℕ) (u v : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * u / Q) *
      conj (Complex.exp (2 * Real.pi * Complex.I * v / Q)) =
    Complex.exp (2 * Real.pi * Complex.I * (u - v) / Q) := by
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
  ring

lemma grid_gram {N Q : ℕ} [NeZero Q] (G : Grid N Q) (hNQ : N ≤ Q) (i j : Fin N) :
    ∑ x, G.v x i * conj (G.v x j) = if i = j then (Q : ℂ) else 0 := by
  rw [← finite_orthogonality hNQ i j]
  apply sum_congr rfl
  intro x _
  simpa only [G.v_eq, Complex.ofReal_mul, Complex.ofReal_natCast, sub_mul, Complex.ofReal_sub]
    using phase_mul_conj Q (i.val * x.val : ℝ) (j.val * x.val : ℝ)

lemma weight_cast {N Q : ℕ} (G : Grid N Q) (a : Fin N → Fin Q) :
    (G.W a : ℂ) = (rows G.v a).det * (rows (fun x i => conj (G.v x i)) a).det := by
  rw [G.W_eq, ← Complex.mul_conj]
  congr 1
  exact ((starRingEnd ℂ).map_det (rows G.v a))

lemma sum_W_eq {N Q : ℕ} [NeZero Q] (G : Grid N Q) (hNQ : N ≤ Q) :
    ∑ a, G.W a = (N.factorial : ℝ) * (Q : ℝ) ^ N := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [weight_cast]
  have h := andreief G.v (fun x i => conj (G.v x i)) (fun _ => 1)
  simp only [prod_const_one, mul_one, Fintype.card_fin] at h
  rw [h]
  congr 1
  have he : (Matrix.of fun i j => ∑ x, G.v x i * conj (G.v x j)) =
      (Q : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    ext i j
    simp [grid_gram G hNQ, Matrix.one_apply, mul_ite]
  simp [he]

lemma weighted_rank_two {ι X R : Type*} [Fintype ι] [DecidableEq ι] [Fintype X]
    [DecidableEq X] [CommRing R] (V U : X → ι → R)
    (hVU : ∀ i j, ∑ z, V z i * U z j = (1 : Matrix ι ι R) i j)
    (x y : X) (s t : R) :
    ∑ a, (rows V a).det * (rows U a).det *
      (∏ i, (1 + (if a i = x then s else 0) + (if a i = y then t else 0))) =
      (Fintype.card ι).factorial *
        ((1 + s * ∑ i, V x i * U x i) * (1 + t * ∑ i, V y i * U y i) -
          (s * ∑ i, V x i * U y i) * (t * ∑ i, V y i * U x i)) := by
  rw [andreief V U (fun z => 1 + (if z = x then s else 0) + (if z = y then t else 0))]
  let A : Matrix ι (Fin 2) R := Matrix.of fun i j => ![s * V x i, t * V y i] j
  let B : Matrix (Fin 2) ι R := Matrix.of fun i j => ![U x j, U y j] i
  have h (i j : ι) : ∑ z, V z i *
      (1 + (if z = x then s else 0) + (if z = y then t else 0)) * U z j =
      (1 + A * B : Matrix ι ι R) i j := by
    simp only [mul_add, add_mul, mul_one, sum_add_distrib, hVU, mul_ite, ite_mul,
      mul_zero, zero_mul, sum_ite_eq', mem_univ, if_true, Matrix.add_apply, Matrix.mul_apply,
      Fin.sum_univ_two, A, B, of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  simp_rw [h]
  rw [show Matrix.of (fun i j => (1 + A * B : Matrix ι ι R) i j) = 1 + A * B from rfl,
    Matrix.det_one_add_mul_comm, Matrix.det_fin_two]
  have pull (r : R) (u v : ι → R) :
      ∑ i, u i * (r * v i) = r * ∑ i, v i * u i := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp only [Matrix.add_apply, Matrix.mul_apply, A, B, of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), zero_add, pull]
  ring

lemma marked_product {ι X R : Type*} [Fintype ι] [DecidableEq X] [CommRing R]
    (a : ι → X) (ha : Function.Injective a) (x y : X) (hxy : x ≠ y) (s t : R) :
    ∏ i, (1 + (if a i = x then s else 0) + (if a i = y then t else 0)) =
      (if ∃ i, a i = x then 1 + s else 1) * (if ∃ i, a i = y then 1 + t else 1) := by
  have splitFactor (i : ι) :
      1 + (if a i = x then s else 0) + (if a i = y then t else 0) =
      (if a i = x then 1 + s else 1) * (if a i = y then 1 + t else 1) := by
    split_ifs <;> simp_all
  simp_rw [splitFactor]
  rw [prod_mul_distrib, Fintype.prod_ite_eq_ite_exists (fun i => a i = x)
    (fun _ _ h k => ha (h.trans k.symm)), Fintype.prod_ite_eq_ite_exists (fun i => a i = y)
    (fun _ _ h k => ha (h.trans k.symm))]

lemma two_site_marginal {ι X R : Type*} [Fintype ι] [DecidableEq ι] [Fintype X]
    [DecidableEq X] [CommRing R] (V U : X → ι → R)
    (hVU : ∀ i j, ∑ z, V z i * U z j = (1 : Matrix ι ι R) i j)
    (x y : X) (hxy : x ≠ y) :
    ∑ a : ι → X, (if (∃ i, a i = x) ∧ (∃ i, a i = y) then
      (rows V a).det * (rows U a).det else 0) =
      (Fintype.card ι).factorial *
        ((∑ i, V x i * U x i) * (∑ i, V y i * U y i) -
          (∑ i, V x i * U y i) * (∑ i, V y i * U x i)) := by
  let L (s t : R) (a : ι → X) := (rows V a).det * (rows U a).det *
    (∏ i, (1 + (if a i = x then s else 0) + (if a i = y then t else 0)))
  have splitTerm (a : ι → X) :
      (if (∃ i, a i = x) ∧ (∃ i, a i = y) then (rows V a).det * (rows U a).det else 0) =
      L 1 1 a - L 1 0 a - L 0 1 a + L 0 0 a := by
    by_cases ha : Function.Injective a
    · simp only [L, marked_product a ha x y hxy]
      by_cases hx : ∃ i, a i = x <;> by_cases hy : ∃ i, a i = y <;> simp [hx, hy]
      ring
    · obtain ⟨i, j, he, hn⟩ := Function.not_injective_iff.mp ha
      have hz := Matrix.det_zero_of_row_eq (M := rows V a) hn (congrArg V he)
      simp [L, hz]
  simp_rw [splitTerm]
  simp only [sum_add_distrib, sum_sub_distrib, L, weighted_rank_two V U hVU]
  ring

lemma kernel_entry {N Q : ℕ} (G : Grid N Q) (x y : Fin Q) :
    ∑ i, G.v x i * conj (G.v y i) = G.K ((x.val : ℤ) - y.val) := by
  rw [G.K_eq]
  apply sum_congr rfl
  intro i _
  simpa only [G.v_eq, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sub,
    Int.cast_sub, Int.cast_natCast, mul_sub] using
    phase_mul_conj Q (i.val * x.val : ℝ) (i.val * y.val : ℝ)

lemma kernel_zero {N Q : ℕ} (G : Grid N Q) : G.K 0 = N := by simp [G.K_eq]

lemma grid_two_site {N Q : ℕ} [NeZero Q] (G : Grid N Q) (hNQ : N ≤ Q)
    (x y : Fin Q) (hxy : x ≠ y) :
    (∑ a : Fin N → Fin Q, if (∃ i, a i = x) ∧ (∃ i, a i = y) then G.W a else 0) /
        ((N.factorial : ℝ) * (Q : ℝ) ^ N) =
      ((N : ℝ) ^ 2 - Complex.normSq (G.K ((x.val : ℤ) - y.val))) / (Q : ℝ) ^ 2 := by
  have hQ : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne Q)
  have hF : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  let U (z : Fin Q) (i : Fin N) := conj (G.v z i) / Q
  have ortho (i j : Fin N) : ∑ z, G.v z i * U z j = (1 : Matrix _ _ ℂ) i j := by
    simp only [U, mul_div_assoc', ← sum_div, grid_gram G hNQ, Matrix.one_apply]
    split_ifs <;> simp [hQ]
  have entry (z w : Fin Q) : ∑ i, G.v z i * U w i = G.K ((z.val : ℤ) - w.val) / Q := by
    simp only [U, mul_div_assoc', ← sum_div, kernel_entry]
  have starEntry : G.K ((y.val : ℤ) - x.val) = conj (G.K ((x.val : ℤ) - y.val)) := by
    rw [← kernel_entry, ← kernel_entry, map_sum]
    simp [mul_comm]
  have wt (a : Fin N → Fin Q) :
      (rows G.v a).det * (rows U a).det = (G.W a : ℂ) / Q ^ N := by
    rw [weight_cast]
    have hm : rows U a = (Q : ℂ)⁻¹ • rows (fun z i => conj (G.v z i)) a := by
      ext i j
      simp [rows, U, div_eq_inv_mul]
    rw [hm, Matrix.det_smul, Fintype.card_fin, inv_pow, div_eq_mul_inv]
    ring
  have hm := two_site_marginal G.v U ortho x y hxy
  simp only [wt, entry, sub_self, kernel_zero, starEntry, Fintype.card_fin] at hm
  have hd (c : Prop) [Decidable c] (w : ℂ) :
      (if c then w / Q ^ N else 0) = (if c then w else 0) / Q ^ N := by
    split_ifs <;> simp
  simp_rw [hd] at hm
  rw [← sum_div] at hm
  apply Complex.ofReal_injective
  push_cast
  simp only [apply_ite Complex.ofReal, Complex.ofReal_zero]
  rw [← Complex.mul_conj, mul_comm (N.factorial : ℂ), ← div_div, hm]
  field_simp

lemma sineKernel_eq (u : ℝ) : OMA.S_mo_230851.sineKernel u = Real.sinc (Real.pi * u) := by
  simp [OMA.S_mo_230851.sineKernel, Real.sinc, Real.pi_ne_zero]

lemma continuous_sineKernel : Continuous OMA.S_mo_230851.sineKernel := by
  rw [funext sineKernel_eq]
  apply Real.continuous_sinc.comp (f := fun u : ℝ => Real.pi * u)
  fun_prop

lemma sum_over_image {ι X : Type*} [Fintype ι] [Fintype X] [DecidableEq X]
    (a : ι → X) (ha : Function.Injective a) (F : X → ℝ) :
    ∑ i, F (a i) = ∑ x, if ∃ i, a i = x then F x else 0 := by
  calc
    _ = ∑ i, ∑ x, if a i = x then F x else 0 := by simp
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      exact Fintype.sum_ite_eq_ite_exists _ (fun _ _ h k => ha (h.trans k.symm)) _

lemma weighted_pair_avg_eq {N Q : ℕ} [NeZero Q] (G : Grid N Q) (hNQ : N ≤ Q)
    (F : Fin Q → Fin Q → ℝ) (hF : ∀ x, F x x = 0) :
    ∑ a, G.W a / (N.factorial * (Q : ℝ) ^ N) * (∑ i, ∑ j, F (a i) (a j)) =
      ∑ x, ∑ y, F x y * (((N : ℝ) ^ 2 - Complex.normSq (G.K ((x.val : ℤ) - y.val))) /
        (Q : ℝ) ^ 2) := by
  let Z := N.factorial * (Q : ℝ) ^ N
  let w (a : Fin N → Fin Q) (x y : Fin Q) :=
    if (∃ i, a i = x) ∧ (∃ i, a i = y) then G.W a else 0
  have reindex (a : Fin N → Fin Q) :
      G.W a / Z * (∑ i, ∑ j, F (a i) (a j)) = ∑ x, ∑ y, F x y * (w a x y / Z) := by
    by_cases ha : Function.Injective a
    · rw [sum_over_image a ha (fun x => ∑ j, F x (a j))]
      simp_rw [sum_over_image a ha (F _)]
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      by_cases hx : ∃ i, a i = x
      · simp only [hx, if_true, mul_sum, w, true_and]
        apply sum_congr rfl
        intro y _
        split_ifs <;> ring
      · simp [hx, w]
    · have hzero : G.W a = 0 := by
        by_contra hn
        apply ha
        apply W_pos_injective G.v
        rw [← G.W_eq]
        exact lt_of_le_of_ne (G.W_eq a ▸ Complex.normSq_nonneg _) (Ne.symm hn)
      simp [hzero, w]
  change ∑ a, G.W a / Z * _ = _
  simp_rw [reindex]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [← mul_sum, ← sum_div]
  by_cases h : x = y
  · subst y
    simp [hF]
  · rw [show (∑ a, w a x y) / Z = _ from grid_two_site G hNQ x y h]

lemma weight_perm {N Q : ℕ} (G : Grid N Q) (a : Fin N → Fin Q) (σ : Equiv.Perm (Fin N)) :
    G.W (a ∘ σ) = G.W a := by
  simp only [G.W_eq, show rows G.v (a ∘ σ) = (rows G.v a).submatrix σ id from rfl, Matrix.det_permute]
  rcases Int.units_eq_one_or σ.sign with h|h <;> simp [h]

lemma sum_W_pair_eq {N Q : ℕ} [NeZero Q] (G : Grid N Q) (hNQ : N ≤ Q)
    (hN : 2 ≤ N) (j k : Fin N) (hjk : j ≠ k) (F : Fin Q → Fin Q → ℝ) :
    ∑ a, G.W a * F (a j) (a k) = ((N-2).factorial : ℝ) * (Q : ℝ)^(N-2) *
      ∑ x, ∑ y, F x y * ((N : ℝ)^2 - Complex.normSq (G.K ((x.val : ℤ) - y.val))) := by
  classical
  let Z := N.factorial * (Q : ℝ)^N
  let H (x y : Fin Q) := if x = y then 0 else F x y
  let L := ∑ a, G.W a * F (a j) (a k)
  have symmPair (i l : Fin N) (hil : i ≠ l) :
      ∑ a, G.W a * F (a i) (a l) = L := by
    let τ := Equiv.swap j i
    have hτ : τ j = i := Equiv.swap_apply_left _ _
    have hτk : i ≠ τ k := hτ ▸ τ.injective.ne hjk
    let σ := τ.trans (Equiv.swap (τ k) l)
    have h₁ : σ j = i := by simp [σ, hτ, Equiv.swap_apply_of_ne_of_ne hτk hil]
    have h₂ : σ k = l := by simp [σ]
    let e : (Fin N → Fin Q) ≃ (Fin N → Fin Q) := Equiv.arrowCongr σ.symm (Equiv.refl _)
    apply Fintype.sum_equiv e
    intro a
    change _ = G.W (a ∘ σ) * F (a (σ j)) (a (σ k))
    rw [weight_perm, h₁, h₂]
  have term (i l : Fin N) : ∑ a, G.W a / Z * H (a i) (a l) =
      if l = i then 0 else L / Z := by
    by_cases h : l = i
    · subst l
      simp [H]
    rw [if_neg h, ← symmPair i l (Ne.symm h), sum_div]
    apply sum_congr rfl
    intro a _
    by_cases ha : a i = a l
    · have hdet := Matrix.det_zero_of_row_eq (M := rows G.v a) (Ne.symm h) (congrArg G.v ha)
      simp [G.W_eq, hdet]
    · simp [H, ha]
      ring
  have aggregate : ∑ a, G.W a / Z * (∑ i, ∑ l, H (a i) (a l)) =
      (N : ℝ) * (N-1 : ℕ) * (L / Z) := by
    simp_rw [mul_sum]
    rw [sum_comm]
    have hi (i : Fin N) : ∑ a, ∑ l, G.W a / Z * H (a i) (a l) =
        ((N-1 : ℕ) : ℝ) * (L / Z) := by
      rw [sum_comm]
      simp_rw [term]
      calc
        _ = ∑ l : Fin N, if l ≠ i then L / Z else 0 := by simp
        _ = _ := by rw [← sum_filter]; simp [filter_ne']
    simp_rw [hi]
    simp [mul_assoc]
  have res := weighted_pair_avg_eq G hNQ H (by simp [H])
  rw [aggregate] at res
  let S := ∑ x : Fin Q, ∑ y : Fin Q,
    F x y * ((N : ℝ)^2 - Complex.normSq (G.K ((x.val : ℤ) - y.val)))
  have he : (N : ℝ) * (N-1 : ℕ) * (L / Z) = S / Q^2 := by
    rw [res]
    dsimp only [S]
    simp only [sum_div]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    by_cases h : x = y
    · subst y
      simp [H, kernel_zero, Complex.normSq_apply, sq]
    · simp only [H, if_neg h, mul_div_assoc]
  change L = _ * _ * S
  obtain ⟨n, hn⟩ : ∃ n, N = n+2 := ⟨N-2, by omega⟩
  have hn₁ : N - 1 = n+1 := by omega
  have hn₂ : N - 2 = n := by omega
  rw [hn₁] at he
  rw [hn₂]
  have hZ : Z = ((N : ℝ) * (n+1 : ℕ)) * ((n.factorial : ℝ) * Q^n) * Q^2 := by
    dsimp only [Z]
    rw [hn, Nat.factorial_succ, Nat.factorial_succ, pow_add]
    push_cast
    ring
  rw [hZ] at he
  have hq : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne Q)
  have hn' : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  field_simp [Nat.factorial_ne_zero] at he
  nlinarith only [he]

lemma geometric_sine (N : ℕ) (hn : N ≠ 0) (u : ℝ) :
    ‖∑ i : Fin N, Complex.exp (Complex.I * (2 * Real.pi * u / N : ℝ) * i.val)‖ *
      |Real.sin (Real.pi * u / N)| = |Real.sin (Real.pi * u)| := by
  let t := 2 * Real.pi * u / N
  let z := Complex.exp (Complex.I * (t : ℂ))
  have hz (k : ℕ) : z ^ k = Complex.exp (Complex.I * (t : ℂ) * k) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  have hzN : z ^ N = Complex.exp (Complex.I * (2 * Real.pi * u : ℝ)) := by
    rw [hz]
    congr 1
    dsimp [t]
    push_cast
    field_simp
  have he := congrArg norm (geom_sum_mul z N)
  rw [norm_mul, ← Fin.sum_univ_eq_sum_range, hzN, Complex.norm_exp_I_mul_ofReal_sub_one,
    show z = Complex.exp (Complex.I * (t : ℂ)) from rfl,
    Complex.norm_exp_I_mul_ofReal_sub_one] at he
  change ‖∑ i : Fin N, Complex.exp (Complex.I * (t : ℂ) * i.val)‖ * _ = _
  simp_rw [← hz]
  change ‖∑ i : Fin N, z ^ i.val‖ * ‖2 * Real.sin (t / 2)‖ = _ at he
  have ht : t / 2 = Real.pi * u / N := by dsimp [t]; ring
  rw [ht, show 2 * Real.pi * u / 2 = Real.pi * u by ring,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at he
  linarith

lemma kernel_ratio {N P : ℕ} (hN : 0 < N) (hP : 0 < P) (G : Grid N (N * P))
    (d : ℤ) (u : ℝ) (hu : u = d / P) (hs : 0 < Real.sinc (Real.pi * u / N)) :
    Complex.normSq (G.K d) / (N : ℝ) ^ 2 =
      (Real.sinc (Real.pi * u) / Real.sinc (Real.pi * u / N)) ^ 2 := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hp : (0 : ℝ) < P := by exact_mod_cast hP
  by_cases h : u = 0
  · have hd : d = 0 := by
      have := (div_eq_zero_iff.mp (hu.symm.trans h)).resolve_right hp.ne'
      exact_mod_cast this
    simp [hd, h, kernel_zero, Complex.normSq_apply, sq, hn.ne']
  have ht := mul_ne_zero Real.pi_ne_zero h
  have ht' := div_ne_zero ht hn.ne'
  have he : G.K d = ∑ i : Fin N, Complex.exp (Complex.I *
      (2 * Real.pi * u / N : ℝ) * i.val) := by
    rw [G.K_eq]
    apply sum_congr rfl
    intro i _
    congr 1
    rw [hu]
    push_cast
    ring
  have hsin := geometric_sine N hN.ne' u
  rw [← he] at hsin
  have hnrm : ‖G.K d‖ / N * |Real.sinc (Real.pi * u / N)| = |Real.sinc (Real.pi * u)| := by
    rw [Real.sinc_of_ne_zero ht, Real.sinc_of_ne_zero ht', abs_div, abs_div, abs_div,
      abs_of_pos hn]
    field_simp [abs_ne_zero.mpr ht]
    linarith
  rw [abs_of_pos hs] at hnrm
  have hr := congrArg (fun z : ℝ => z ^ 2) hnrm
  simp only [mul_pow, div_pow, sq_abs] at hr
  rw [Complex.normSq_eq_norm_sq, div_pow, eq_div_iff (pow_ne_zero 2 hs.ne')]
  exact hr

lemma triangular_sum (Q : ℕ) (h : ℤ → ℝ) (h0 : h 0 = 0) :
    ∑ i ∈ range Q, ∑ j ∈ range Q, h ((i : ℤ) - j) =
      ∑ k ∈ range Q, ((Q : ℝ) - k) * (h (k : ℤ) + h (-(k : ℤ))) := by
  induction Q with
  | zero => simp
  | succ n ih =>
    have reflectSum (g : ℤ → ℝ) :
        ∑ j ∈ range n, g ((n : ℤ) - j) = ∑ j ∈ range n, g (j + 1) := by
      rw [← sum_range_reflect (fun j => g ((j : ℤ) + 1)) n]
      apply sum_congr rfl
      intro j hj
      congr 1
      have := mem_range.mp hj
      omega
    have shiftSum (g : ℤ → ℝ) :
        (∑ j ∈ range n, g ((j : ℤ) + 1)) + g 0 =
          (∑ j ∈ range n, g j) + g n := by
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero] using
        (Finset.sum_range_succ' (fun j : ℕ => g j) n).symm.trans
          (Finset.sum_range_succ (fun j : ℕ => g j) n)
    rw [sum_range_succ]
    simp_rw [sum_range_succ (fun j : ℕ => h (_ - (j : ℤ))) n]
    rw [sum_add_distrib, ih, sub_self, h0, add_zero, reflectSum h]
    have hn : ∑ i ∈ range n, h ((i : ℤ) - n) =
        ∑ j ∈ range n, h (-((j : ℤ) + 1)) := by
      simpa only [neg_sub] using reflectSum (fun z => h (-z))
    rw [hn, sum_range_succ]
    push_cast
    have expand (k : ℕ) :
        ((n : ℝ) + 1 - k) * (h k + h (-k)) =
        ((n : ℝ) - k) * (h k + h (-k)) + (h k + h (-k)) := by ring
    simp_rw [expand, sum_add_distrib]
    have hp := shiftSum h
    have hm := shiftSum (fun z => h (-z))
    simp only [neg_zero, h0, add_zero] at hp hm
    simp only [sub_self, zero_mul, zero_add]
    linarith

open Filter MeasureTheory
open scoped Topology Interval

lemma moving_riemann_sum (R : ℕ) (F : ℝ × ℝ → ℝ) (hF : Continuous F)
    (P : ℕ → ℕ) (hP : ∀ r, 0 < P r) (hmesh : Tendsto (fun r => 1 / (P r : ℝ)) atTop (𝓝 0))
    (t : ℕ → ℝ) (ht : Tendsto t atTop (𝓝 0)) (htI : ∀ r, t r ∈ Set.Icc 0 1) :
    Tendsto (fun r => ∑ k ∈ range (R * P r), F (t r, k / (P r : ℝ)) / P r) atTop
      (𝓝 (∫ u in (0 : ℝ)..R, F (0, u))) := by
  let C := (Set.Icc (0 : ℝ) 1) ×ˢ (Set.Icc (0 : ℝ) R)
  have hc : IsCompact C := isCompact_Icc.prod isCompact_Icc
  have hf : Continuous (fun u : ℝ => F (0, u)) := by fun_prop
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η := ε / (R + 1 : ℝ)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous hF.continuousOn) η hη
  filter_upwards [ht.eventually_lt_const hδ, hmesh.eventually_lt_const hδ] with r htr hpr
  let p := P r
  have hp : (0 : ℝ) < p := by exact_mod_cast hP r
  let a (k : ℕ) : ℝ := k / p
  have amax : a (R * p) = R := by simp [a, hp.ne']
  have az : a 0 = 0 := by simp [a]
  have step (k : ℕ) : a (k + 1) - a k = 1 / p := by dsimp [a]; push_cast; ring
  have hs := intervalIntegral.sum_integral_adjacent_intervals
    (a := a) (n := R * p) (fun k _ => hf.intervalIntegrable (μ := volume) (a k) (a (k+1)))
  rw [amax, az] at hs
  rw [Real.dist_eq, ← hs, ← sum_sub_distrib]
  calc
    _ ≤ ∑ k ∈ range (R * p), |F (t r, a k) / p -
          ∫ u in a k..a (k+1), F (0, u)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ range (R * p), η * (1 / p) := by
      apply sum_le_sum
      intro k hk
      have hk' := mem_range.mp hk
      have hl : a k ≤ a (k+1) := by dsimp [a]; gcongr; exact_mod_cast k.le_succ
      have hb : a (k+1) ≤ R := by
        rw [← amax]
        dsimp [a]
        gcongr
        exact_mod_cast hk'
      have hnon : 0 ≤ a k := by dsimp [a]; positivity
      have he := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := a k) (b := a (k+1)) (f := fun u => F (t r, a k) - F (0, u)) (C := η) (by
          intro u hu
          rw [Set.uIoc_of_le hl] at hu
          have hd := huc (t r, a k) ⟨htI r, hnon, hl.trans hb⟩ (0, u)
            ⟨⟨le_rfl, zero_le_one⟩, hnon.trans hu.1.le, hu.2.trans hb⟩ (by
              rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero,
                abs_of_nonneg (htI r).1, abs_of_nonpos (sub_nonpos.mpr hu.1.le)]
              exact ⟨htr, by linarith [step k, hu.2]⟩)
          exact hd.le)
      rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
        (hf.intervalIntegrable _ _), intervalIntegral.integral_const, step, smul_eq_mul,
        Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hp)] at he
      simpa only [div_eq_inv_mul, mul_one] using he
    _ < ε := by
      simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_mul]
      dsimp [η]
      field_simp
      nlinarith

def stageP (r : ℕ) := r + 2
def stageN (r : ℕ) := stageP r ^ 2
def stageQ (r : ℕ) := stageN r * stageP r

lemma stageP_pos (r : ℕ) : 0 < stageP r := by simp [stageP]
lemma stageN_pos (r : ℕ) : 0 < stageN r := pow_pos (stageP_pos r) _

lemma stageP_top : Tendsto stageP atTop atTop :=
  tendsto_atTop_mono (fun n => by simp [stageP]) tendsto_id

lemma stageN_top : Tendsto stageN atTop atTop := by
  apply tendsto_atTop_mono _ stageP_top
  intro r
  have := stageP_pos r
  dsimp [stageN]
  nlinarith

lemma support_radius (f : ℝ → ℝ) (hf : HasCompactSupport f) :
    ∃ R : ℕ, ∀ u : ℝ, (R : ℝ) ≤ |u| → f u = 0 := by
  obtain ⟨b, hb⟩ := hf.isBounded.subset_ball (0 : ℝ)
  obtain ⟨R, hR⟩ := exists_nat_gt b
  refine ⟨R, fun u hu => ?_⟩
  by_contra hn
  have h := hb (subset_tsupport f (show u ∈ Function.support f from hn))
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at h
  linarith

lemma sine_integral (f : ℝ → ℝ) (hf : Continuous f) (R : ℕ)
    (hR : ∀ u : ℝ, (R : ℝ) ≤ |u| → f u = 0) :
    (∫ u in (0 : ℝ)..R, (f u + f (-u)) * (1 - Real.sinc (Real.pi * u) ^ 2)) =
      ∫ u, f u * (1 - OMA.S_mo_230851.sineKernel u ^ 2) := by
  let g (u : ℝ) := f u * (1 - Real.sinc (Real.pi * u) ^ 2)
  have hc : Continuous g := by dsimp [g]; fun_prop
  have hcn : Continuous (fun u => g (-u)) := hc.comp continuous_neg
  have he (u : ℝ) : (f u + f (-u)) * (1 - Real.sinc (Real.pi * u) ^ 2) = g u + g (-u) := by
    simp [g, add_mul]
  simp_rw [he, sineKernel_eq]
  change _ = ∫ u, g u
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hcn.intervalIntegrable _ _),
    intervalIntegral.integral_comp_neg, neg_zero, add_comm,
    intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  apply intervalIntegral.integral_eq_integral_of_support_subset
  intro u hu
  have hn : f u ≠ 0 := fun h => hu (by simp [g, h])
  have := abs_lt.mp (lt_of_not_ge (fun h => hn (hR u h)))
  exact ⟨this.1, this.2.le⟩

lemma kernel_sum_to_mesh {N P : ℕ} (hN : 0 < N) (hP : 0 < P) (G : Grid N (N * P))
    (f : ℝ → ℝ) (R : ℕ) (hR : ∀ u : ℝ, (R : ℝ) ≤ |u| → f u = 0) (hRN : R ≤ N)
    (hnear : ∀ u : ℝ, |u| ≤ R → 1 / 2 ≤ Real.sinc (Real.pi * u / N)) :
    (∑ x : Fin (N * P), ∑ y : Fin (N * P),
      f (((x.val : ℝ) - y.val) / P) * (((N : ℝ)^2 -
        Complex.normSq (G.K ((x.val : ℤ) - y.val))) / (N * P : ℝ)^2)) / N =
    ∑ k ∈ range (R * P),
      (1 - (k / (P : ℝ)) * (1 / (N : ℝ))) * (f (k / (P : ℝ)) + f (-(k / (P : ℝ)))) *
        (1 - (Real.sinc (Real.pi * (k / (P : ℝ))) /
          max (1 / 2) (Real.sinc (Real.pi * (k / (P : ℝ)) * (1 / (N : ℝ))))) ^ 2) / P := by
  let q := N * P
  let H (d : ℤ) := f ((d : ℝ) / P) * (((N : ℝ)^2 - Complex.normSq (G.K d)) / (N * P : ℝ)^2)
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hp : (0 : ℝ) < P := by exact_mod_cast hP
  have h0 : H 0 = 0 := by simp [H, kernel_zero, Complex.normSq_apply, sq]
  have hpair : ∑ x : Fin q, ∑ y : Fin q, H ((x.val : ℤ) - y.val) =
      ∑ k ∈ range q, ((q : ℝ) - k) * (H k + H (-k)) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => ∑ y : Fin q, H ((i : ℤ) - y.val)) q]
    refine Eq.trans (sum_congr rfl fun i _ =>
      Fin.sum_univ_eq_sum_range (fun j => H ((i : ℤ) - (j : ℤ))) q) (triangular_sum q H h0)
  change _ / (N : ℝ) = _
  have hx (x y : Fin q) : H ((x.val : ℤ) - y.val) =
      f (((x.val : ℝ) - y.val) / P) * (((N : ℝ)^2 -
        Complex.normSq (G.K ((x.val : ℤ) - y.val))) / (N * P : ℝ)^2) := by
    dsimp [H]
    push_cast
    rfl
  simp only [← hx]
  rw [hpair, sum_div]
  have trim := Finset.sum_subset (range_mono (Nat.mul_le_mul_right P hRN))
    (f := fun k : ℕ => ((q : ℝ) - k) * (H k + H (-k)) / N) (by
      intro k _ hk
      have hk' : (R : ℝ) ≤ (k : ℝ) / P := by
        apply (le_div_iff₀ hp).mpr
        exact_mod_cast Nat.le_of_not_gt (fun h => hk (mem_range.mpr h))
      have ha := hk'.trans (le_abs_self ((k : ℝ) / P))
      have hb : (R : ℝ) ≤ |-(k / (P : ℝ))| := by rwa [abs_neg]
      simp only [H, Int.cast_neg, Int.cast_natCast, neg_div, hR _ ha, hR _ hb, zero_mul,
        add_zero, mul_zero, zero_div])
  rw [← trim]
  apply sum_congr rfl
  intro k hk
  let u := (k : ℝ) / P
  have hpos : 0 ≤ u := by dsimp [u]; positivity
  have hu : u ≤ R := by
    apply (div_le_iff₀ hp).mpr
    exact_mod_cast (mem_range.mp hk).le
  have hs := hnear u (by rwa [abs_of_nonneg hpos])
  have hs' : 0 < Real.sinc (Real.pi * u / N) := lt_of_lt_of_le (by norm_num) hs
  have hneg : Real.sinc (Real.pi * (-u) / N) = Real.sinc (Real.pi * u / N) := by
    simp [neg_div]
  have ka := kernel_ratio hN hP G (k : ℤ) u (by simp [u]) hs'
  have kb := kernel_ratio hN hP G (-(k : ℤ)) (-u) (by simp [u, neg_div]) (hneg ▸ hs')
  rw [hneg, mul_neg, Real.sinc_neg] at kb
  have hc := (div_eq_iff (pow_ne_zero 2 hn.ne')).mp ka
  have hd := (div_eq_iff (pow_ne_zero 2 hn.ne')).mp kb
  dsimp only [H]
  simp only [Int.cast_neg, Int.cast_natCast, neg_div]
  change ((q : ℝ) - k) * (f u * _ + f (-u) * _) / N =
    (1-u*(1/(N:ℝ))) * (f u + f (-u)) * (1 - (Real.sinc (Real.pi*u) / _)^2) / P
  rw [hc, hd]
  simp only [mul_one_div]
  dsimp only [u] at hs
  rw [max_eq_right hs]
  dsimp [q, u]
  push_cast
  field_simp

lemma tendsto_cueExp (G : ∀ r, Grid (stageN r) (stageQ r))
    (f : ℝ → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f) :
    Tendsto (fun r => (∑ x : Fin (stageQ r), ∑ y : Fin (stageQ r),
      f (((x.val : ℝ) - y.val) / stageP r) * (((stageN r : ℝ)^2 -
        Complex.normSq ((G r).K ((x.val : ℤ) - y.val))) /
          ((stageN r : ℝ) * stageP r)^2)) / stageN r) atTop
      (𝓝 (∫ u, f u * (1 - OMA.S_mo_230851.sineKernel u ^ 2))) := by
  obtain ⟨R, hR⟩ := support_radius f hfc
  let F (z : ℝ × ℝ) := (1 - z.2 * z.1) * (f z.2 + f (-z.2)) *
    (1 - (Real.sinc (Real.pi * z.2) / max (1 / 2) (Real.sinc (Real.pi * z.2 * z.1))) ^ 2)
  have hc : Continuous F := by
    dsimp [F]
    have hn (z : ℝ × ℝ) : max (1 / 2) (Real.sinc (Real.pi * z.2 * z.1)) ≠ 0 :=
      ne_of_gt ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (le_max_left _ _))
    fun_prop (disch := assumption)
  have ht := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp stageN_top
  have hh := moving_riemann_sum R F hc stageP stageP_pos
    (tendsto_one_div_atTop_nhds_zero_nat.comp stageP_top) _ ht (fun r => by
      change 1 / (stageN r : ℝ) ∈ Set.Icc 0 1
      have hh : (1 : ℝ) ≤ stageN r := by exact_mod_cast stageN_pos r
      exact ⟨by positivity, (div_le_one (by positivity)).mpr hh⟩)
  have he (u : ℝ) : F (0, u) = (f u + f (-u)) * (1 - Real.sinc (Real.pi * u) ^ 2) := by
    norm_num [F]
  simp_rw [he] at hh
  rw [sine_integral f hf R hR] at hh
  apply hh.congr'
  have hhalf : ∀ᶠ z : ℝ in 𝓝 0, (1/2 : ℝ) < Real.sinc z :=
    Real.continuous_sinc.continuousAt.eventually_const_lt (by norm_num)
  obtain ⟨δ, hδ, hbox⟩ := Metric.eventually_nhds_iff.mp hhalf
  have hsmall : Tendsto (fun r => (Real.pi * R) * (1 / (stageN r : ℝ))) atTop (𝓝 0) := by
    simpa using ht.const_mul (Real.pi * R)
  filter_upwards [stageN_top.eventually_ge_atTop R, hsmall.eventually_lt_const hδ] with r hr hs
  symm
  apply kernel_sum_to_mesh (stageN_pos r) (stageP_pos r) (G r) f R hR hr
  intro u hu
  apply le_of_lt (hbox ?_)
  rw [Real.dist_eq, sub_zero, abs_div, abs_mul, abs_of_pos Real.pi_pos,
    abs_of_nonneg (Nat.cast_nonneg (stageN r) : (0 : ℝ) ≤ _), div_eq_mul_one_div]
  exact lt_of_le_of_lt (by gcongr) hs

lemma rounded_average {A : Type*} [Fintype A] (p : A → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1) (D : ℕ) (hD : 0 < D) :
    ∃ m : A → ℕ, 0 < ∑ a, m a ∧ (∀ a, 0 < m a → 0 < p a) ∧
      ∀ (h : A → ℝ) (B : ℝ), 0 ≤ B → (∀ a, |h a| ≤ B) →
        |(∑ a, m a * h a) / (∑ a, m a : ℕ) - ∑ a, p a * h a| ≤
          2 * B * Fintype.card A / D := by
  let m (a : A) := ⌈(D : ℝ) * p a⌉₊
  let e (a : A) := (m a : ℝ) - D * p a
  have he (a : A) : 0 ≤ e a := sub_nonneg.mpr (Nat.le_ceil _)
  have he' (a : A) : e a ≤ 1 := by
    have := Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg D) (hp a))
    dsimp [e, m]
    linarith
  let M := ∑ a, m a
  have hmass : ∑ a, e a = (M : ℝ) - D := by simp [e, M, sum_sub_distrib, ← mul_sum, hs]
  have hMD : (D : ℝ) ≤ M := by
    have := sum_nonneg (fun a (_ : a ∈ univ) => he a)
    linarith
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  have hm := hd.trans_le hMD
  refine ⟨m, by exact_mod_cast hm, ?_, ?_⟩
  · intro a ha
    by_contra! h
    have hz := le_antisymm h (hp a)
    simp [m, hz] at ha
  intro h B hB hb
  let L := ∑ a, p a * h a
  have hL : |L| ≤ B := by
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ a, p a * B := sum_le_sum fun a _ => by rw [abs_mul, abs_of_nonneg (hp a)]; exact mul_le_mul_of_nonneg_left (hb a) (hp a)
      _ = B := by rw [← sum_mul, hs, one_mul]
  have diff : (∑ a, (m a : ℝ) * h a) / M - L =
      (∑ a, e a * (h a - L)) / M := by
    rw [div_sub' hm.ne']
    congr 1
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hmass]
    simp only [e, sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum]
    dsimp only [L]
    ring
  change |(∑ a, (m a : ℝ) * h a) / M - L| ≤ _
  rw [diff, abs_div, abs_of_pos hm]
  apply div_le_div_of_nonneg_right _ hm.le |>.trans
    (div_le_div_of_nonneg_left (by positivity) hd hMD)
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _a : A, 1 * (B + B) := by
      apply sum_le_sum
      intro a _
      rw [abs_mul, abs_of_nonneg (he a)]
      exact mul_le_mul (he' a) ((abs_sub _ _).trans (add_le_add (hb a) hL)) (abs_nonneg _) zero_le_one
    _ = _ := by simp; ring

def stat {R : Type*} [Field R] {n : ℕ} (x : Fin n → R) (f : R → R) :=
  (∑ i, ∑ j, f (x i - x j)) / (n : R)

def gridPoint {R : Type*} [Field R] {n q : ℕ} (p : ℕ) (a : Fin n → Fin q) (i : Fin n) : R :=
  (a i).val / (p : R)

def normalize {R : Type*} [Field R] {A : Type*} (n q : ℕ) (w : A → R) (a : A) :=
  w a / (n.factorial * (q : R)^n)

lemma grid_mass {N Q : ℕ} [NeZero Q] (G : Grid N Q) (hNQ : N ≤ Q) :
    ∑ a, normalize N Q G.W a = 1 := by
  simp [normalize, ← sum_div, sum_W_eq G hNQ, NeZero.ne Q, Nat.factorial_ne_zero]

lemma grid_average {N P : ℕ} (hN : 0 < N) (hP : 0 < P) (G : Grid N (N * P))
    (f : ℝ → ℝ) :
    ∑ a, normalize N (N * P) G.W a * stat (gridPoint P a) f =
      f 0 + (∑ x : Fin (N * P), ∑ y : Fin (N * P), f (((x.val : ℝ) - y.val) / P) *
        (((N : ℝ)^2 - Complex.normSq (G.K ((x.val : ℤ) - y.val))) / (N * P : ℝ)^2)) / N := by
  let Q := N * P
  have : NeZero (N * P) := ⟨(Nat.mul_pos hN hP).ne'⟩
  have hNQ : N ≤ N * P := Nat.le_mul_of_pos_right _ hP
  let F (x y : Fin Q) := if x = y then 0 else f (((x.val : ℝ) - y.val) / P)
  have he (a : Fin N → Fin Q) :
      normalize N Q G.W a * stat (gridPoint P a) f =
      normalize N Q G.W a * f 0 + normalize N Q G.W a * (∑ i, ∑ j, F (a i) (a j)) / N := by
    by_cases ha : Function.Injective a
    · have h (i j : Fin N) : f (gridPoint P a i - gridPoint P a j) =
          F (a i) (a j) + (if i = j then f 0 else 0) := by
        by_cases hij : i = j
        · subst j
          simp [F]
        · simp [F, hij, ha.ne hij, gridPoint, sub_div]
      simp only [stat, h, sum_add_distrib, sum_ite_eq, mem_univ, if_true,
        sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
      ring
    · have hz : G.W a = 0 := by
        rw [G.W_eq]
        obtain ⟨i, j, heq, hne⟩ := Function.not_injective_iff.mp ha
        simp [Matrix.det_zero_of_row_eq (M := rows G.v a) hne (congrArg G.v heq)]
      simp [normalize, hz]
  rw [show (∑ a, normalize N (N * P) G.W a * stat (gridPoint P a) f) = _ from sum_congr rfl
    (fun a _ => he a), sum_add_distrib, ← sum_mul, grid_mass G hNQ, one_mul, ← sum_div]
  have hw := weighted_pair_avg_eq G hNQ F (by simp [F])
  change (∑ a, normalize N Q G.W a * _) = _ at hw
  rw [hw]
  congr 2
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  by_cases h : x = y
  · subst y
    simp [F, kernel_zero, Complex.normSq_apply, sq]
  · simp [F, h, Q]

lemma stat_abs_le {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) (f : ℝ → ℝ) (B : ℝ)
    (hB : ∀ u, |f u| ≤ B) : |stat x f| ≤ N * B := by
  rw [stat, abs_div, abs_of_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ _), div_le_iff₀ (Nat.cast_pos.mpr hN)]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i : Fin N, ∑ _j : Fin N, B := by
      exact sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => hB _)
    _ = _ := by simp; ring

lemma stat_perm {N : ℕ} (v : Fin N → ℝ) (f : ℝ → ℝ) (σ : Equiv.Perm (Fin N)) :
    stat (v ∘ σ) f = stat v f := by
  unfold stat
  simp only [Function.comp_apply]
  congr 1
  calc
    _ = ∑ i, ∑ j, f (v (σ i) - v j) := sum_congr rfl fun i _ =>
      Equiv.sum_comp σ (fun j => f (v (σ i) - v j))
    _ = _ := Equiv.sum_comp σ (fun i => ∑ j, f (v i - v j))

structure Batch (r : ℕ) where
  count : ℕ
  positive : 0 < count
  point : Fin count → Fin (stageN r) → ℝ
  sorted : ∀ b, StrictMono (point b)
  bounds : ∀ b i, 0 ≤ point b i ∧ point b i < stageN r

lemma superBlock_avg_close (r : ℕ) (G : Grid (stageN r) (stageQ r)) :
    ∃ b : Batch r, ∀ (f : ℝ → ℝ) (B : ℝ), 0 ≤ B → (∀ u, |f u| ≤ B) →
      |(∑ k, stat (b.point k) f) / b.count -
        ∑ a, normalize (stageN r) (stageQ r) G.W a * stat (gridPoint (stageP r) a) f| ≤
          2 * B / (r + 1 : ℝ) := by
  classical
  let N := stageN r
  let P := stageP r
  let Q := stageQ r
  let A := Fin N → Fin Q
  have hN : 0 < N := stageN_pos r
  have hP : 0 < P := stageP_pos r
  have : NeZero (stageQ r) := ⟨(Nat.mul_pos hN hP).ne'⟩
  let p := normalize N Q G.W
  have hpos (a : A) : 0 ≤ p a := by
    dsimp [p, normalize]
    rw [G.W_eq]
    exact div_nonneg (Complex.normSq_nonneg _) (by positivity)
  let D := (r+1) * Fintype.card A * N + 1
  obtain ⟨m, hm, hmp, herr⟩ := rounded_average p hpos
    (grid_mass G (Nat.le_mul_of_pos_right _ hP)) D (Nat.zero_lt_succ _)
  let M := ∑ a, m a
  let E : Fin M ≃ (Σ a : A, Fin (m a)) := Fintype.equivOfCardEq (by simp [M, Fintype.card_sigma]; congr 1)
  let a (b : Fin M) := (E b).1
  let σ (b : Fin M) := Tuple.sort (a b)
  let v (b : Fin M) : Fin N → ℝ := gridPoint P (a b) ∘ σ b
  have hinj (b : Fin M) : Function.Injective (a b) := by
    have hh := hmp (a b) ((E b).2.isLt.bot_lt)
    have hw : 0 < G.W (a b) := by
      exact (div_pos_iff_of_pos_right (by dsimp [Q, stageQ]; positivity)).mp hh
    exact W_pos_injective G.v (G.W_eq _ ▸ hw)
  have hp' : (0 : ℝ) < P := by exact_mod_cast hP
  refine ⟨⟨M, hm, v, ?_, ?_⟩, ?_⟩
  · intro b i j hij
    apply (div_lt_div_iff_of_pos_right hp').mpr
    exact_mod_cast (Tuple.monotone_sort (a b)).strictMono_of_injective
      ((hinj b).comp (σ b).injective) hij
  · intro b i
    change 0 ≤ ((a b (σ b i)).val : ℝ) / P ∧ _ < (N : ℝ)
    refine ⟨by positivity, (div_lt_iff₀ hp').mpr ?_⟩
    exact_mod_cast (a b (σ b i)).isLt
  intro f B hB hf
  let h (z : A) := stat (gridPoint P z) f
  have hsum : ∑ k, stat (v k) f = ∑ z, (m z : ℝ) * h z := by
    simp only [v, stat_perm]
    change ∑ k, h (E k).1 = _
    rw [E.sum_comp (fun z => h z.1), Fintype.sum_sigma]
    simp
    congr 1
  change |(∑ k, stat (v k) f) / M - ∑ z, p z * h z| ≤ _
  rw [hsum]
  apply (herr h (N * B) (by positivity) (fun z => stat_abs_le hN _ _ B hf)).trans
  have hd : (0 : ℝ) < D := by dsimp [D]; positivity
  rw [div_le_div_iff₀ hd (by positivity)]
  dsimp [D]
  push_cast
  nlinarith

lemma batches_exist : ∃ b : ∀ r, Batch r, ∀ (f : ℝ → ℝ), Continuous f → HasCompactSupport f →
    Tendsto (fun r => (∑ k, stat ((b r).point k) f) / (b r).count) atTop
      (𝓝 (OMA.S_mo_230851.gueLimit f)) := by
  let G (r : ℕ) := Classical.choice (grid_exists (stageN r) (stageQ r))
  choose b hb using fun r => superBlock_avg_close r (G r)
  refine ⟨b, fun f hf hfc => ?_⟩
  have hc := (tendsto_cueExp G f hf hfc).const_add (f 0)
  have he : Tendsto (fun r => ∑ a, normalize (stageN r) (stageQ r) (G r).W a *
      stat (gridPoint (stageP r) a) f) atTop (𝓝 (OMA.S_mo_230851.gueLimit f)) := by
    apply hc.congr (fun r => ?_)
    exact (grid_average (stageN_pos r) (stageP_pos r) (G r) f).symm
  obtain ⟨B, hB⟩ := hfc.exists_bound_of_continuous hf
  have hn := (norm_nonneg (f 0)).trans (hB 0)
  have hlim : Tendsto (fun r : ℕ => 2 * B / (r + 1 : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero, mul_one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * B)
  apply he.congr_dist
  apply squeeze_zero (fun r => dist_nonneg) _ hlim
  intro r
  simpa only [Real.dist_eq, abs_sub_comm] using hb r f B hn hB

structure Pattern (r : ℕ) where
  size : ℕ
  positive : 0 < size
  width : ℕ
  point : Fin size → ℝ
  sorted : StrictMono point
  bounds : ∀ i, (r + 1 : ℝ) ≤ point i ∧ point i < width

lemma pack_batch {r : ℕ} (b : Batch r) : ∃ A : Pattern r,
    (A.width : ℝ) / A.size = 1 + (r + 1 : ℝ) / stageN r ∧
    ∀ f : ℝ → ℝ, (∀ u : ℝ, (r + 1 : ℝ) ≤ |u| → f u = 0) →
      stat A.point f = (∑ k, stat (b.point k) f) / b.count := by
  let N := stageN r
  let M := b.count
  let g := r + 1
  let L := N + g
  let e : Fin M × Fin N ≃ Fin (M * N) := finProdFinEquiv
  let x (k : Fin M) (i : Fin N) := ((k.val * L + g : ℕ) : ℝ) + b.point k i
  let v (i : Fin (M * N)) := x (e.symm i).1 (e.symm i).2
  have vE (k i) : v (e (k, i)) = x k i := by simp [v]
  have low (k i) : ((k.val * L + g : ℕ) : ℝ) ≤ x k i :=
    le_add_of_nonneg_right (b.bounds k i).1
  have high (k i) : x k i < (((k.val + 1) * L : ℕ) : ℝ) := by
    have := (b.bounds k i).2
    dsimp [x]
    push_cast
    dsimp [L, N]
    push_cast
    linarith
  have sep {k l : Fin M} (h : k < l) (i j : Fin N) : x k i + g < x l j := by
    have hkl : (((k.val+1)*L : ℕ) : ℝ) ≤ (l.val*L : ℕ) := by exact_mod_cast Nat.mul_le_mul_right L h
    have hh := low l j
    push_cast at hh
    push_cast at hkl
    have h' := high k i
    push_cast at h'
    linarith
  have hN := stageN_pos r
  have hM := b.positive
  refine ⟨⟨M*N, Nat.mul_pos hM hN, M*L, v, ?_, ?_⟩, ?_, ?_⟩
  · intro l m hlm
    obtain ⟨⟨k,i⟩, rfl⟩ := e.surjective l
    obtain ⟨⟨k',j⟩, rfl⟩ := e.surjective m
    change i.val + N * k.val < j.val + N * k'.val at hlm
    rw [vE, vE]
    rcases lt_trichotomy k k' with h|h|h
    · have := sep h i j
      linarith [Nat.cast_nonneg (α := ℝ) g]
    · subst k'
      have hij : i < j := by change i.val < j.val; omega
      dsimp [x]
      linarith [b.sorted k hij]
    · have hh := Nat.mul_le_mul_left N (show k'.val + 1 ≤ k.val from h)
      have := j.isLt
      nlinarith
  · intro l
    obtain ⟨⟨k,i⟩, rfl⟩ := e.surjective l
    rw [vE]
    constructor
    · apply le_trans _ (low k i)
      change (r : ℝ) + 1 ≤ ((k.val * L + (r+1) : ℕ) : ℝ)
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) k.val, Nat.cast_nonneg (α := ℝ) L]
    · exact (high k i).trans_le (by exact_mod_cast Nat.mul_le_mul_right L k.isLt)
  · change ((M*L : ℕ) : ℝ) / (M*N : ℕ) = _
    have hm : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    change _ = 1 + (r+1 : ℝ) / N
    dsimp [L, g]
    push_cast
    field_simp
  intro f hf
  have vanish {k l : Fin M} (h : k ≠ l) (i j : Fin N) : f (x k i - x l j) = 0 := by
    apply hf
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add]
    rcases lt_or_gt_of_ne h with h|h
    · exact (by have := sep h i j; change (g : ℝ) ≤ _; linarith [neg_le_abs (x k i - x l j)])
    · exact (by have := sep h j i; change (g : ℝ) ≤ _; linarith [le_abs_self (x k i - x l j)])
  have term (k l : Fin M) (i j : Fin N) : f (v (e (k,i)) - v (e (l,j))) =
      if k = l then f (b.point k i - b.point k j) else 0 := by
    rw [vE, vE]
    split_ifs with h
    · subst l
      simp [x]
    · exact vanish h i j
  have liftSum (h : Fin (M*N) → ℝ) : ∑ i, h i = ∑ k, ∑ i, h (e (k, i)) := by
    rw [← e.sum_comp h, Fintype.sum_prod_type]
  have total : ∑ l, ∑ m, f (v l - v m) = ∑ k, ∑ i, ∑ j, f (b.point k i - b.point k j) := by
    rw [liftSum (fun l => ∑ m, f (v l - v m))]
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro i _
    rw [liftSum (fun m => f (v (e (k,i)) - v m))]
    simp_rw [term]
    rw [sum_comm]
    simp
    congr 1
  change (∑ l, ∑ m, f (v l - v m)) / ((M*N : ℕ) : ℝ) = _
  rw [total]
  simp only [stat, ← sum_div, Nat.cast_mul]
  rw [div_div, mul_comm (M : ℝ)]

lemma patterns_exist : ∃ A : ∀ r, Pattern r,
    Tendsto (fun r => ((A r).width : ℝ) / (A r).size) atTop (𝓝 1) ∧
    ∀ (f : ℝ → ℝ), Continuous f → HasCompactSupport f →
      Tendsto (fun r => stat (A r).point f) atTop (𝓝 (OMA.S_mo_230851.gueLimit f)) := by
  obtain ⟨b,hb⟩ := batches_exist
  choose A hw hA using fun r => pack_batch (b r)
  refine ⟨A, ?_, fun f hf hfc => ?_⟩
  · simp_rw [hw]
    have hz := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp stageP_top
    have he (r : ℕ) : (r+1 : ℝ) / stageN r = (1 - 1 / (stageP r : ℝ)) * (1 / (stageP r : ℝ)) := by
      simp [stageN, stageP]
      field_simp
      ring
    simp_rw [he]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds.sub hz).mul hz)
  · obtain ⟨R, hR⟩ := support_radius f hfc
    apply (hb f hf hfc).congr'
    filter_upwards [eventually_ge_atTop R] with r hr
    apply (hA r f _).symm
    intro u hu
    apply hR
    have : (R : ℝ) ≤ r := by exact_mod_cast hr
    linarith

def prefixSum {R : Type*} [AddCommMonoid R] (v : ℕ → R) (n : ℕ) := ∑ i ∈ range n, v i

lemma prefix_succ {R : Type*} [AddCommMonoid R] (v : ℕ → R) (n : ℕ) :
    prefixSum v (n+1) = prefixSum v n + v n := sum_range_succ _ _

structure Partition where
  size : ℕ → ℕ
  positive : ∀ i, 0 < size i

def Partition.cut (p : Partition) := prefixSum p.size

lemma Partition.cut_succ (p : Partition) (b : ℕ) :
    p.cut (b+1) = p.cut b + p.size b := prefix_succ _ _

lemma Partition.cut_mono (p : Partition) : StrictMono p.cut := by
  apply strictMono_nat_of_lt_succ
  intro b
  rw [p.cut_succ]
  exact Nat.lt_add_of_pos_right (p.positive b)

def Partition.tile (p : Partition) (n : ℕ) :=
  Nat.findGreatest (fun b => p.cut b ≤ n) n

lemma Partition.inside (p : Partition) (n : ℕ) :
    p.cut (p.tile n) ≤ n ∧ n < p.cut (p.tile n + 1) := by
  refine ⟨Nat.findGreatest_spec (P := fun b => p.cut b ≤ n) (m := 0) (Nat.zero_le n) (by simp [Partition.cut, prefixSum]), ?_⟩
  by_contra! h
  have hh := Nat.le_findGreatest (P := fun b => p.cut b ≤ n) (p.cut_mono.le_apply.trans h) h
  change p.tile n + 1 ≤ p.tile n at hh
  omega

lemma Partition.tile_eq {p : Partition} {b n : ℕ} (h : p.cut b ≤ n) (h' : n < p.cut (b+1)) :
    p.tile n = b := by
  obtain ⟨hl,hu⟩ := p.inside n
  apply le_antisymm
  · by_contra! hn
    have := p.cut_mono.monotone (show b+1 ≤ p.tile n from hn)
    omega
  · by_contra! hn
    have := p.cut_mono.monotone (show p.tile n + 1 ≤ b from hn)
    omega

lemma Partition.tile_ge {p : Partition} {n b : ℕ} (h : p.cut b ≤ n) : b ≤ p.tile n :=
  Nat.le_findGreatest (p.cut_mono.le_apply.trans h) h

lemma Partition.tile_mono (p : Partition) : Monotone p.tile :=
  fun i _ h => p.tile_ge ((p.inside i).1.trans h)

lemma Partition.tile_top (p : Partition) : Tendsto p.tile atTop atTop :=
  tendsto_atTop_atTop.mpr fun b => ⟨p.cut b, fun _ h => p.tile_ge h⟩

lemma Partition.offset_lt (p : Partition) (n : ℕ) : n - p.cut (p.tile n) < p.size (p.tile n) := by
  obtain ⟨hl,hu⟩ := p.inside n
  rw [p.cut_succ] at hu
  omega

lemma Partition.tile_add {p : Partition} {b k : ℕ} (hk : k < p.size b) :
    p.tile (p.cut b + k) = b := by
  apply Partition.tile_eq (Nat.le_add_right _ _)
  rw [p.cut_succ]
  omega

lemma Partition.prefix_add (p : Partition) (v : ℕ → ℝ) (b t : ℕ) (ht : t ≤ p.size b) :
    prefixSum (fun i => v (p.tile i)) (p.cut b + t) =
      prefixSum (fun i => v (p.tile i)) (p.cut b) + t * v b := by
  simp only [prefixSum, sum_range_add]
  congr 1
  calc
    _ = ∑ _k ∈ range t, v b := sum_congr rfl fun k hk =>
      congrArg v (p.tile_add ((mem_range.mp hk).trans_le ht))
    _ = _ := by simp

def stageTotal (s : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => stageTotal s r +
      ((r+1) * (s (r+1))^2 + (r+1) * stageTotal s r + 1) * s r

def schedule (s : ℕ → ℕ) : Partition where
  size r := (r+1) * (s (r+1))^2 + (r+1) * stageTotal s r + 1
  positive _ := Nat.zero_lt_succ _

lemma schedule_bound (s : ℕ → ℕ) (b : ℕ) :
    (schedule s).tile b * s ((schedule s).tile b)^2 ≤ b := by
  have h := ((schedule s).inside b).1
  generalize he : (schedule s).tile b = r at *
  cases r with
  | zero => simp
  | succ k =>
    rw [Partition.cut_succ] at h
    change _ + ((k+1) * (s (k+1))^2 + (k+1) * stageTotal s k + 1) ≤ b at h
    omega

lemma square_size_small (p : Partition) (r : ℕ → ℕ) (hr : Tendsto r atTop atTop)
    (hb : ∀ b, r b * (p.size b)^2 ≤ b) :
    Tendsto (fun n => (p.size (p.tile n) : ℝ)^2 / n) atTop (𝓝 0) := by
  have ht := hr.comp p.tile_top
  apply squeeze_zero' (.of_forall fun _ => by positivity) _ (tendsto_one_div_atTop_nhds_zero_nat.comp ht)
  filter_upwards [ht.eventually_ge_atTop 1, eventually_ge_atTop 1] with n hr' hn
  change 1 ≤ r (p.tile n) at hr'
  change _ ≤ 1 / (r (p.tile n) : ℝ)
  rw [div_le_div_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)
    (by exact_mod_cast hr' : (0 : ℝ) < r (p.tile n)), one_mul, mul_comm]
  exact_mod_cast (hb (p.tile n)).trans (p.cut_mono.le_apply.trans (p.inside n).1)

lemma prefix_limit (p : Partition) (v Z F : ℕ → ℝ) (L C : ℝ)
    (hv : Tendsto v atTop (𝓝 L))
    (hstep : ∀ᶠ b in atTop, Z (b+1) = Z b + (p.size b : ℝ) * v b)
    (hpart : ∀ᶠ n in atTop, |F n - Z (p.tile n)| ≤ C * (p.size (p.tile n) : ℝ)^2)
    (hsmall : Tendsto (fun n => (p.size (p.tile n) : ℝ)^2 / n) atTop (𝓝 0)) :
    Tendsto (fun n => F n / n) atTop (𝓝 L) := by
  let H := prefixSum (fun i => v (p.tile i))
  have hmean : Tendsto (fun n => H n / n) atTop (𝓝 L) := by
    simpa only [H, prefixSum, div_eq_inv_mul, Function.comp_apply] using (hv.comp p.tile_top).cesaro
  obtain ⟨b₀,h₀⟩ := eventually_atTop.mp hstep
  let D := Z b₀ - H (p.cut b₀)
  have hc : ∀ b ≥ b₀, Z b - H (p.cut b) = D := by
    intro b hb
    induction b, hb using Nat.le_induction with
    | base => rfl
    | succ b hb ih =>
      rw [h₀ b hb, p.cut_succ, show H (p.cut b + p.size b) =
        H (p.cut b) + p.size b * v b from p.prefix_add v b _ le_rfl]
      linarith
  let B := |L| + 1
  have hb : ∀ᶠ n in atTop, |v (p.tile n)| ≤ B :=
    ((hv.abs.comp p.tile_top).eventually_lt_const (show |L| < B by dsimp [B]; linarith)).mono
      (fun _ h => h.le)
  have herr : ∀ᶠ n in atTop, |F n - H n| ≤ |D| + (C + B) * (p.size (p.tile n) : ℝ)^2 := by
    filter_upwards [hpart, hb, p.tile_top.eventually_ge_atTop b₀] with n hn hvn hr
    let b := p.tile n
    let t := n - p.cut b
    have ht : t < p.size b := p.offset_lt n
    have hni : p.cut b + t = n := Nat.add_sub_of_le (p.inside n).1
    have hm := p.prefix_add v b t ht.le
    rw [hni] at hm
    change H n = H (p.cut b) + t * v b at hm
    have hd := hc b hr
    change |F n - Z b| ≤ _ at hn
    have hterm : |(t : ℝ) * v b| ≤ B * (p.size b : ℝ)^2 := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg t : (0 : ℝ) ≤ _), mul_comm]
      apply mul_le_mul hvn _ (Nat.cast_nonneg _) (by dsimp [B]; positivity)
      exact_mod_cast (show t ≤ p.size b ^ 2 by nlinarith [p.positive b])
    have he : F n - H n = (F n - Z b) + D - t * v b := by linarith
    rw [he]
    calc
      _ ≤ (|F n - Z b| + |D|) + |(t : ℝ) * v b| :=
        (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
      _ ≤ _ := by change _ ≤ |D| + (C + B) * (p.size b : ℝ)^2; nlinarith
  apply hmean.congr_dist
  apply squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
    (show Tendsto (fun n : ℕ => |D| / n + (C+B) * ((p.size (p.tile n) : ℝ)^2 / n))
        atTop (𝓝 0) by
      simpa only [add_zero, mul_zero, mul_one_div] using
        ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul |D|).add (hsmall.const_mul (C+B)))
  filter_upwards [herr] with n hn
  rw [Real.dist_eq, abs_sub_comm, ← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ _)]
  simpa only [add_div, mul_div_assoc] using div_le_div_of_nonneg_right hn (Nat.cast_nonneg n)

def squareSum {R : Type*} [AddCommMonoid R] (F : ℕ → ℕ → R) (n : ℕ) :=
  ∑ i ∈ range n, ∑ j ∈ range n, F i j

lemma squareSum_add (F : ℕ → ℕ → ℝ) (a t : ℕ)
    (hz : ∀ i < a, ∀ k < t, F i (a+k) = 0 ∧ F (a+k) i = 0) :
    squareSum F (a+t) = squareSum F a + squareSum (fun i j => F (a+i) (a+j)) t := by
  unfold squareSum
  rw [sum_range_add]
  simp_rw [sum_range_add (fun j => F _ j)]
  simp only [sum_add_distrib]
  have h₁ : ∑ i ∈ range a, ∑ k ∈ range t, F i (a+k) = 0 :=
    sum_eq_zero fun i hi => sum_eq_zero fun k hk => (hz i (mem_range.mp hi) k (mem_range.mp hk)).1
  have h₂ : ∑ k ∈ range t, ∑ i ∈ range a, F (a+k) i = 0 :=
    sum_eq_zero fun k hk => sum_eq_zero fun i hi => (hz i (mem_range.mp hi) k (mem_range.mp hk)).2
  rw [h₁, h₂, add_zero, zero_add]

lemma squareSum_bound (F : ℕ → ℕ → ℝ) (B : ℝ) (hb : ∀ i j, |F i j| ≤ B) (t : ℕ) :
    |squareSum F t| ≤ B * t^2 := by
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i ∈ range t, ∑ _j ∈ range t, B :=
      sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => hb i j)
    _ = _ := by simp; ring

lemma squareSum_fin (F : ℕ → ℕ → ℝ) (n : ℕ) :
    squareSum F n = ∑ i : Fin n, ∑ j : Fin n, F i.val j.val := by
  unfold squareSum
  rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range n, F i j) n]
  exact sum_congr rfl fun i _ => (Fin.sum_univ_eq_sum_range (F i.val) n).symm

lemma concatenate (A : ∀ r, Pattern r)
    (hwidth : Tendsto (fun r => ((A r).width : ℝ) / (A r).size) atTop (𝓝 1))
    (hstat : ∀ (f : ℝ → ℝ), Continuous f → HasCompactSupport f →
      Tendsto (fun r => stat (A r).point f) atTop (𝓝 (OMA.S_mo_230851.gueLimit f))) :
    ∃ x : ℕ → ℝ, StrictMono x ∧ Tendsto (fun n => x n / n) atTop (𝓝 1) ∧
      ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
        Tendsto (OMA.S_mo_230851.pairAverage x f) atTop (𝓝 (OMA.S_mo_230851.gueLimit f)) := by
  let s (r : ℕ) := (A r).size
  let stage := (schedule s).tile
  let p : Partition := ⟨fun b => s (stage b), fun b => (A (stage b)).positive⟩
  let width (b : ℕ) := (A (stage b)).width
  let origin := prefixSum width
  let offset (b k : ℕ) := if h : k < p.size b then (A (stage b)).point ⟨k,h⟩ else 0
  let x (n : ℕ) := (origin (p.tile n) : ℝ) + offset (p.tile n) (n - p.cut (p.tile n))
  have evalPoint (b : ℕ) (i : Fin (p.size b)) :
      x (p.cut b + i.val) = origin b + (A (stage b)).point i := by
    dsimp only [x]
    rw [p.tile_add i.isLt, Nat.add_sub_cancel_left]
    exact congrArg (fun z : ℝ => (origin b : ℝ) + z) (dif_pos i.isLt)
  have atPoint (n : ℕ) :
      x n = origin (p.tile n) + (A (stage (p.tile n))).point ⟨_,p.offset_lt n⟩ := by
    simp [x, offset, p.offset_lt]
  have between (n : ℕ) : (origin (p.tile n) : ℝ) + ((stage (p.tile n) : ℝ) + 1) ≤ x n ∧
      x n < (origin (p.tile n + 1) : ℝ) := by
    rw [atPoint]
    have h := (A (stage (p.tile n))).bounds ⟨_,p.offset_lt n⟩
    exact ⟨by linarith [h.1], by
      change _ < ((prefixSum width (p.tile n + 1) : ℕ) : ℝ)
      rw [prefix_succ, Nat.cast_add]
      exact add_lt_add_right h.2 _⟩
  have om : Monotone origin := monotone_nat_of_le_succ (fun i => by
    change prefixSum width i ≤ prefixSum width (i+1)
    rw [prefix_succ]
    omega)
  have earlier {i b : ℕ} (hi : i < p.cut b) : x i < origin b := by
    have hh : p.tile i < b := p.cut_mono.lt_iff_lt.mp ((p.inside i).1.trans_lt hi)
    exact (between i).2.trans_le (by exact_mod_cast om (show p.tile i + 1 ≤ b from hh))
  have strict : StrictMono x := by
    intro i j hij
    rcases (p.tile_mono hij.le).lt_or_eq with h|h
    · have h₁ := (between i).2
      have h₂ : (origin (p.tile i + 1) : ℝ) ≤ origin (p.tile j) := by exact_mod_cast om h
      linarith [(between j).1, Nat.cast_nonneg (α := ℝ) (stage (p.tile j))]
    · let b := p.tile j
      have hi : p.cut b ≤ i := by simpa only [h, b] using (p.inside i).1
      have hi' : i - p.cut b < p.size b := by simpa only [h, b] using p.offset_lt i
      let ii : Fin (p.size b) := ⟨_,hi'⟩
      let jj : Fin (p.size b) := ⟨_,p.offset_lt j⟩
      have eqi := evalPoint b ii
      have eqj := evalPoint b jj
      have ci : p.cut b + ii.val = i := Nat.add_sub_of_le hi
      have cj : p.cut b + jj.val = j := Nat.add_sub_of_le (p.inside j).1
      rw [ci] at eqi
      rw [cj] at eqj
      rw [eqi,eqj]
      have hlt : ii < jj := by change ii.val < jj.val; omega
      linarith [(A (stage b)).sorted hlt]
  have hs : Tendsto stage atTop atTop := (schedule s).tile_top
  have small := square_size_small p stage hs (schedule_bound s)
  let rate (b : ℕ) := (width b : ℝ) / p.size b
  have hr : Tendsto rate atTop (𝓝 1) := hwidth.comp hs
  refine ⟨x, strict, ?_, ?_⟩
  · apply prefix_limit p rate (fun b => (origin b : ℝ)) x 1 2 hr _ _ small
    · apply Eventually.of_forall
      intro b
      change ((prefixSum width (b+1) : ℕ) : ℝ) = _ + _ * (_ / _)
      rw [prefix_succ, Nat.cast_add]
      have h := p.positive b
      field_simp
      rfl
    · filter_upwards [(hr.comp p.tile_top).eventually_lt_const (by norm_num : (1 : ℝ) < 2)] with n hh
      let b := p.tile n
      change (width b : ℝ) / p.size b < 2 at hh
      have h := p.positive b
      rw [div_lt_iff₀ (Nat.cast_pos.mpr h)] at hh
      have hl := (between n).1
      have hu := (between n).2
      change _ < ((prefixSum width (b+1) : ℕ) : ℝ) at hu
      rw [prefix_succ, Nat.cast_add] at hu
      change (origin b : ℝ) + (_ + 1) ≤ _ at hl
      change x n < (origin b : ℝ) + width b at hu
      change |x n - origin b| ≤ 2 * (p.size b : ℝ)^2
      have hn : (1 : ℝ) ≤ p.size b := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (stage b)])]
      nlinarith
  intro f hf hfc
  obtain ⟨R,hR⟩ := support_radius f hfc
  obtain ⟨B,hB⟩ := hfc.exists_bound_of_continuous hf
  have hB₀ := (norm_nonneg (f 0)).trans (hB 0)
  let F (i j : ℕ) := f (x i - x j)
  let v (b : ℕ) := stat (A (stage b)).point f
  have splitting (b t : ℕ) (hrb : R ≤ stage b) (ht : t ≤ p.size b) :
      squareSum F (p.cut b + t) = squareSum F (p.cut b) +
        squareSum (fun i j => F (p.cut b + i) (p.cut b + j)) t := by
    apply squareSum_add
    intro i hi k hk
    have h₁ := earlier hi
    have h₂ := (between (p.cut b + k)).1
    rw [p.tile_add (hk.trans_le ht)] at h₂
    have h₃ : (R : ℝ) ≤ stage b := by exact_mod_cast hrb
    exact ⟨hR _ (by linarith [neg_le_abs (x i - x (p.cut b+k))]),
      hR _ (by linarith [le_abs_self (x (p.cut b+k) - x i)])⟩
  change Tendsto (fun n => squareSum F n / n) atTop _
  apply prefix_limit p v (fun b => squareSum F (p.cut b)) (squareSum F)
    _ B ((hstat f hf hfc).comp hs) _ _ small
  · filter_upwards [hs.eventually_ge_atTop R] with b hb
    rw [p.cut_succ, splitting b _ hb le_rfl]
    congr 1
    rw [squareSum_fin]
    simp only [F, evalPoint, add_sub_add_left_eq_sub]
    change _ = (p.size b : ℝ) * (_ / (p.size b : ℝ))
    have h := p.positive b
    field_simp
    congr 1
  · filter_upwards [(hs.comp p.tile_top).eventually_ge_atTop R] with n hn
    let b := p.tile n
    let t := n - p.cut b
    have ht : t < p.size b := p.offset_lt n
    have hi : p.cut b + t = n := Nat.add_sub_of_le (p.inside n).1
    have he := splitting b t hn ht.le
    rw [hi] at he
    change |squareSum F n - squareSum F (p.cut b)| ≤ B * (p.size b : ℝ)^2
    rw [he, add_sub_cancel_left]
    apply (squareSum_bound _ B (fun i j => hB _) t).trans
    gcongr

end Mo230851

theorem OMA.solution : type_of% @OMA.S_mo_230851.main := by
  obtain ⟨A, hwidth, hstat⟩ := Mo230851.patterns_exist
  exact Mo230851.concatenate A hwidth hstat
