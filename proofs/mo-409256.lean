import OMAStatements.S_mo_409256
import Mathlib

open OMA.S_mo_409256 PowerSeries

namespace Drin

variable {R : Type} [CommRing R]

lemma pn (x : R) (n : ℕ) : powNat x n = x ^ n := by
  induction n with
  | zero => simp [powNat]
  | succ n ih => rw [powNat, ih, pow_succ]

lemma sn (n : ℕ) (f : ℕ → R) : sumNat n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih => rw [sumNat, ih, Finset.sum_range_succ]

lemma inj {f g : ℕ → R} (h : mk f = mk g) : f = g := by
  funext k
  simpa using congrArg (coeff k) h

lemma pm (f g : ℕ → R) : mk (polyMul f g) = mk f * mk g := by
  apply PowerSeries.ext
  intro n
  simp [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, polyMul, sn]

lemma po : mk (polyOne (R := R)) = 1 := by
  apply PowerSeries.ext
  intro n
  simp [polyOne, coeff_one]

lemma pd (c : R) (f : ℕ → R) : mk (polyDilate c f) = rescale c (mk f) := by
  apply PowerSeries.ext
  intro n
  simp [polyDilate, pn, coeff_rescale]

lemma ps (c : R) (f : ℕ → R) : mk (polySmul c f) = C c * mk f := by
  apply PowerSeries.ext
  intro n
  simp [polySmul, coeff_C_mul]

lemma pl (x : R) : mk (polyLinear x) = X - C x := by
  apply PowerSeries.ext
  intro n
  by_cases hn : n = 0 <;> simp [polyLinear, coeff_X, coeff_C, hn]

lemma ab (a b : R) : mk (polyLinearAB a b) = C a * X - C b := by
  apply PowerSeries.ext
  intro n
  by_cases hn : n = 0 <;> simp [polyLinearAB, coeff_C_mul, coeff_X, coeff_C, hn, mul_ite]

lemma dl (c x : R) : rescale c (mk (polyLinear x)) = C c * X - C x := by
  apply PowerSeries.ext
  intro n
  by_cases h : n = 0
  · simp [h, coeff_rescale, polyLinear]
  by_cases e : n = 1 <;> simp [e, h, coeff_rescale, polyLinear, coeff_C, coeff_X, coeff_C_mul]

lemma app (l r : List R) :
    drinfeldProd (l ++ r) = polyMul (drinfeldProd l) (drinfeldProd r) := by
  induction l with
  | nil => apply inj; simp [drinfeldProd, pm, po]
  | cons x l ih => apply inj; simp [drinfeldProd, ih, pm, mul_assoc]

variable {q v : R} (hv : q * v = 1)
include hv

lemma za (i j : ℤ) : zpowR q v i * zpowR q v j = zpowR q v (i + j) := by
  let u : Rˣ := ⟨q, v, hv, (mul_comm _ _).trans hv⟩
  have e (k : ℤ) : zpowR q v k = ↑(u ^ k) := by
    cases k with
    | ofNat n => simp [zpowR, pn, u]
    | negSucc n => simp [zpowR, pn, zpow_negSucc, ← inv_pow, u]
  rw [e, e, e, zpow_add, Units.val_mul]

lemma roots (a : R) (t c : ℤ) (m : ℕ) :
    qString q v (a * zpowR q v (2*t-c-1)) m =
      (List.range m).map (fun k : ℕ => a * zpowR q v (2*t-c-1-2*(k : ℤ))) := by
  unfold qString
  congr 1
  funext k
  rw [mul_assoc, za hv]
  congr 2

noncomputable def L (q v a : R) (c b : ℤ) : PowerSeries R :=
  C (zpowR q v (c-b)) * X - C (a * zpowR q v b)

lemma step (a : R) (c b : ℤ) :
    let Y := mk (polyLinear (a * zpowR q v (2*b-c-1)))
    L q v a c (b-1) * C q * rescale v Y =
      L q v a c b * rescale q Y := by
  dsimp only
  rw [dl, dl]
  have e (i : ℤ) : zpowR q v i * q = zpowR q v (i+1) := by
    simpa [zpowR, powNat] using za hv i 1
  have f : L q v a c (b-1) = C (zpowR q v (c-b)) *
      (C q * X - C (a * zpowR q v (2*b-c-1))) := by
    rw [mul_sub, ← mul_assoc, ← map_mul, e, ← map_mul, mul_left_comm, za hv,
      show c-b+1 = c-(b-1) by omega, show c-b+(2*b-c-1) = b-1 by omega]
    rfl
  have g : L q v a c b = C (zpowR q v (c-b)) * C q *
      (C v * X - C (a * zpowR q v (2*b-c-1))) := by
    rw [mul_sub, ← mul_assoc, mul_assoc (C _) (C q), ← map_mul, hv, map_one, mul_one,
      ← map_mul, ← map_mul, e, mul_left_comm, za hv, show c-b+1+(2*b-c-1) = b by omega]
    rfl
  rw [f, g]
  ring

lemma equation (a : R) (t c : ℤ) (m : ℕ) :
    let P := mk (drinfeldProd ((List.range m).map
      (fun k : ℕ => a * zpowR q v (2*t-c-1-2*(k : ℤ)))))
    L q v a c (t-m) * (C (q^m) * rescale v P) =
      L q v a c t * rescale q P := by
  induction m with
  | zero => simp [drinfeldProd, po]
  | succ m ih =>
    dsimp only at ih ⊢
    rw [List.range_succ, List.map_append, app, pm, map_mul, map_mul (rescale q),
      pow_succ, map_mul, Nat.cast_succ, ← sub_sub,
      List.map_singleton, drinfeldProd, drinfeldProd, pm, po, mul_one,
      show 2*t-c-1-2*(m : ℤ) = 2*(t-m)-c-1 by omega]
    have s := step hv a c (t-m)
    dsimp only at s
    linear_combination
      (C (q^m) * rescale v (mk (drinfeldProd ((List.range m).map
        (fun k : ℕ => a * zpowR q v (2*t-c-1-2*(k : ℤ))))))) * s +
      rescale q (mk (polyLinear (a * zpowR q v (2*(t-m)-c-1)))) * ih

omit hv
lemma extend (l : List R) (x : R) (k : ℕ) :
    drinfeldProd (l ++ [x]) k =
      (if k = 0 then 0 else drinfeldProd l (k-1)) - x * drinfeldProd l k := by
  rw [← coeff_mk k (drinfeldProd _), app, pm, drinfeldProd, drinfeldProd, pm, po,
    mul_one, pl, mul_comm, sub_mul, map_sub, coeff_C_mul, coeff_mk]
  cases k with
  | zero => simp
  | succ k => simp [coeff_succ_X_mul]

lemma framing (f : ℕ → R) (m : ℕ) :
    let P := drinfeldProd ((List.range m).map f)
    P m = 1 ∧ (∀ d, m < d → P d = 0) ∧
    (∀ u, polyEval P m u = prodNat m (fun k => u - f k)) ∧
    (1 ≤ m → P (m-1) = -sumNat m f) := by
  induction m with
  | zero => simp [drinfeldProd, polyOne, polyEval, sumNat, prodNat, powNat]; grind
  | succ m ih =>
    obtain ⟨top, high, ev, trace⟩ := ih
    dsimp only
    rw [List.range_succ, List.map_append, List.map_singleton]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [extend, top, high _ (Nat.lt_succ_self m)]
    · intro d hd
      rw [extend, high d (by omega), high (d-1) (by omega)]
      simp
    · intro u
      rw [prodNat, ← ev u]
      simp only [polyEval, sn, pn, extend, sub_mul, Finset.sum_sub_distrib]
      rw [Finset.sum_range_succ', Finset.sum_range_succ (fun i =>
        f m * drinfeldProd ((List.range m).map f) i * u ^ i)]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        high _ (Nat.lt_succ_self m), mul_zero, zero_mul, add_zero, pow_succ]
      simp only [← mul_assoc, ← Finset.sum_mul]
      simp only [mul_assoc (f m), ← Finset.mul_sum]
      ring
    · intro _
      rw [Nat.add_sub_cancel, extend, top, sumNat]
      cases m with
      | zero => simp [sumNat]
      | succ m => rw [if_neg (Nat.succ_ne_zero _), trace (by omega)]; ring

lemma single {n : ℕ} (j : Fin n) (F : Fin n → ℕ → R)
    (h : ∀ i, j ≠ i → F i = polyOne) (l : List (Fin n)) (hl : l.Nodup) :
    polyListProd (l.map F) = if j ∈ l then F j else polyOne := by
  induction l with
  | nil => simp [polyListProd]
  | cons i l ih =>
    obtain ⟨hi, hn⟩ := List.nodup_cons.mp hl
    rw [List.map_cons, polyListProd, ih hn]
    by_cases e : j = i
    · subst i
      apply inj
      simp [hi, pm, po]
    · apply inj
      simp [e, h i e, pm, po]

lemma off (q v a : R) (n : ℕ) (i j : Fin n) (m : ℕ) (c : Fin n → ℤ)
    (h : j ≠ i) : krDrinfeldPoly q v a n i m c j = polyOne := by
  have e : dynkinLabel n (krPartition n i m) j = 0 := by
    simp only [dynkinLabel, krPartition]
    split_ifs <;> omega
  simp [krDrinfeldPoly, evalDrinfeldPoly, evalDrinfeldRoots, e, qString, drinfeldProd]

lemma diag (n : ℕ) (i : Fin n) (m : ℕ) :
    dynkinLabel n (krPartition n i m) i = m := by
  simp [dynkinLabel, krPartition]

lemma plus (f g : ℕ → R) : mk (polyAdd f g) = mk f + mk g := by
  apply PowerSeries.ext
  intro k
  simp [polyAdd]

lemma pz : mk (polyZero (R := R)) = 0 := by
  apply PowerSeries.ext
  intro k
  simp [polyZero]

end Drin
open Drin

theorem OMA.solution : type_of% @OMA.S_mo_409256.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R inst f g h c l r
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, app l r⟩ <;>
      apply Drin.inj <;> simp [pm, po, pz, plus, pd, mul_comm, mul_assoc, mul_add]
  · intro R inst q v a hv n lam dom c i
    unfold evalDrinfeldPoly evalDrinfeldRoots
    rw [Drin.roots hv]
    constructor
    · apply Drin.inj
      rw [pm, pm, ab, ab, ps, pd, pd, pn]
      have h := equation hv a (lam ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (c i)
        (dynkinLabel n lam i)
      have e : lam ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ - (dynkinLabel n lam i : ℤ) =
          lam ⟨i.val+1, Nat.succ_lt_succ i.isLt⟩ := by
        unfold dynkinLabel
        have := dom i
        omega
      dsimp only at h
      rw [e] at h
      exact h
    · intro x hx
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
      exact ⟨_, rfl⟩
  · intro R inst q v a hv
    refine ⟨?_, ?_, ?_⟩
    · intro d
      rw [evalDrinfeldRoots, Drin.roots hv]
      simp [dynkinLabel, two_mul]
    · intro n i j m c
      refine ⟨off q v a n i j m c, ?_⟩
      intro hc
      rw [evalDrinfeldRoots, Drin.roots hv, diag, hc]
      simp [krPartition, two_mul]
    · intro n lam dom c j
      unfold krFactorProduct
      rw [Drin.single j _ (fun i h => off _ _ _ n i j _ c h) _ (List.nodup_finRange n),
        if_pos (List.mem_finRange j)]
      unfold krDrinfeldPoly evalDrinfeldPoly evalDrinfeldRoots
      rw [diag, mul_assoc a, za hv]
      simp only [krPartition, le_refl, ↓reduceIte]
      have := dom j
      unfold dynkinLabel
      congr 4 <;> omega
  · intro R inst q v a hv n lam c i
    dsimp only [evalDrinfeldPoly, evalDrinfeldRoots]
    rw [Drin.roots hv]
    exact framing (nakajimaFramingWeight q v a n lam c i) (dynkinLabel n lam i)
