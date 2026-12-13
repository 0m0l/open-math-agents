import OMAStatements.S_arxiv_2506_09015
import Mathlib

open scoped BigOperators
open OMA.S_arxiv_2506_09015

namespace Arxiv250609015

/-!
## Section 1: Laurent polynomials, Demazure and Hecke operators, and power-series pairing
-/

abbrev Exp (n : ℕ) := Fin n → ℤ
abbrev LP (n : ℕ) := AddMonoidAlgebra ℤ (Exp n)
abbrev PS (n : ℕ) := PowerSeries (LP n)

noncomputable section

/-- Coefficient of `x^a` in `f : LP n`. -/
abbrev lpCoeff {n : ℕ} (f : LP n) (a : Exp n) : ℤ := f.coeff a

/-- Unit basis vector in `Exp n`. -/
def unitExp {n : ℕ} (k : Fin n) : Exp n := Pi.single k 1

/-- Monomial `x^a` in `LP n`. -/
def lpMonom {n : ℕ} (a : Exp n) : LP n := AddMonoidAlgebra.single a 1

/-- Coordinate variable `x_k` and its inverse `x_k⁻¹` in `LP n`. -/
def lpX {n : ℕ} (k : Fin n) : LP n := lpMonom (unitExp k)
def lpXInv {n : ℕ} (k : Fin n) : LP n := lpMonom (-unitExp k)

/-- Ratio `x_i / x_j` in `LP n`. -/
def lpRatio {n : ℕ} (i j : Fin n) : LP n := lpMonom (unitExp i - unitExp j)

/-- Indices `i` and `i + 1` in `Fin n` for `i : Fin (n - 1)`. -/
def idx0 {n : ℕ} (i : Fin (n - 1)) : Fin n := ⟨i.val, by omega⟩
def idx1 {n : ℕ} (i : Fin (n - 1)) : Fin n := ⟨i.val + 1, by omega⟩

lemma idx0_ne_idx1 {n : ℕ} (i : Fin (n - 1)) : idx0 i ≠ idx1 i := by
  intro h; have := congrArg Fin.val h; simp [idx0, idx1] at this

lemma swapVar_idx0 {n : ℕ} (i : Fin (n - 1)) : swapVar i (idx0 i) = idx1 i := by
  ext; simp [swapVar, idx0, idx1]

lemma swapVar_idx1 {n : ℕ} (i : Fin (n - 1)) : swapVar i (idx1 i) = idx0 i := by
  ext; simp [swapVar, idx0, idx1]

lemma swapVar_other {n : ℕ} (i : Fin (n - 1)) (k : Fin n) (h0 : k ≠ idx0 i) (h1 : k ≠ idx1 i) :
    swapVar i k = k := by
  have hk0 : k.val ≠ i.val := fun h => h0 (Fin.ext h)
  have hk1 : k.val ≠ i.val + 1 := fun h => h1 (Fin.ext h)
  simp [swapVar, hk0, hk1]

lemma swapVar_invol {n : ℕ} (i : Fin (n - 1)) (k : Fin n) : swapVar i (swapVar i k) = k := by
  by_cases h0 : k = idx0 i
  · subst h0; rw [swapVar_idx0, swapVar_idx1]
  · by_cases h1 : k = idx1 i
    · subst h1; rw [swapVar_idx1, swapVar_idx0]
    · rw [swapVar_other i k h0 h1, swapVar_other i k h0 h1]

/-- Swapping coordinates `i` and `i + 1` on `Exp n`. -/
def swapExp {n : ℕ} (i : Fin (n - 1)) : Exp n →+ Exp n where
  toFun a k := a (swapVar i k)
  map_zero' := rfl
  map_add' _ _ := rfl

lemma swapExp_apply {n : ℕ} (i : Fin (n - 1)) (a : Exp n) (k : Fin n) :
    swapExp i a k = a (swapVar i k) := rfl

lemma swapExp_invol {n : ℕ} (i : Fin (n - 1)) (a : Exp n) : swapExp i (swapExp i a) = a := by
  ext k; simp [swapExp_apply, swapVar_invol]

lemma swapExp_unitExp_idx0 {n : ℕ} (i : Fin (n - 1)) :
    swapExp i (unitExp (idx0 i)) = unitExp (idx1 i) := by
  ext k; simp only [swapExp_apply, unitExp, Pi.single_apply]
  by_cases hk : k = idx1 i
  · subst hk; simp [swapVar_idx1]
  · have hne : swapVar i k ≠ idx0 i := by
      intro h; apply hk; have := congrArg (swapVar i) h
      rw [swapVar_invol, swapVar_idx0] at this; exact this
    simp [hk, hne]

lemma swapExp_unitExp_idx1 {n : ℕ} (i : Fin (n - 1)) :
    swapExp i (unitExp (idx1 i)) = unitExp (idx0 i) := by
  have h := congrArg (swapExp i) (swapExp_unitExp_idx0 i)
  rw [swapExp_invol] at h; exact h.symm

lemma swapExp_unitExp_other {n : ℕ} (i : Fin (n - 1)) (k : Fin n)
    (h0 : k ≠ idx0 i) (h1 : k ≠ idx1 i) :
    swapExp i (unitExp k) = unitExp k := by
  ext j; simp only [swapExp_apply, unitExp, Pi.single_apply]
  by_cases hj : j = k
  · subst hj; simp [swapVar_other i j h0 h1]
  · have hne : swapVar i j ≠ k := by
      intro h; apply hj; have := congrArg (swapVar i) h
      rw [swapVar_invol, swapVar_other i k h0 h1] at this; exact this
    simp [hj, hne]

lemma lpCoeff_zero {n : ℕ} (a : Exp n) : lpCoeff (0 : LP n) a = 0 := by simp [lpCoeff]

lemma lpCoeff_add {n : ℕ} (f g : LP n) (a : Exp n) :
    lpCoeff (f + g) a = lpCoeff f a + lpCoeff g a := by simp [lpCoeff]

lemma lpCoeff_sub {n : ℕ} (f g : LP n) (a : Exp n) :
    lpCoeff (f - g) a = lpCoeff f a - lpCoeff g a := by simp [lpCoeff]

lemma lpCoeff_neg {n : ℕ} (f : LP n) (a : Exp n) :
    lpCoeff (-f) a = -lpCoeff f a := by simp [lpCoeff]

lemma lpCoeff_smul {n : ℕ} (c : ℤ) (f : LP n) (a : Exp n) :
    lpCoeff (c • f) a = c * lpCoeff f a := by
  rw [lpCoeff, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]

lemma lpCoeff_single {n : ℕ} (a b : Exp n) (c : ℤ) :
    lpCoeff (AddMonoidAlgebra.single a c) b = if a = b then c else 0 := by
  simp [lpCoeff, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

lemma lp_ext {n : ℕ} {f g : LP n} (h : ∀ a, lpCoeff f a = lpCoeff g a) : f = g := by
  apply AddMonoidAlgebra.coeff_injective
  ext a; exact h a

/-- Adjacent transposition `s_i` as an algebra endomorphism of `LP n`. -/
def lpSwap {n : ℕ} (i : Fin (n - 1)) : LP n →ₐ[ℤ] LP n :=
  AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ (swapExp i)

lemma lpSwap_single {n : ℕ} (i : Fin (n - 1)) (a : Exp n) (c : ℤ) :
    lpSwap i (AddMonoidAlgebra.single a c) = AddMonoidAlgebra.single (swapExp i a) c := by
  simp [lpSwap, AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single]

lemma lpSwap_invol {n : ℕ} (i : Fin (n - 1)) (f : LP n) : lpSwap i (lpSwap i f) = f := by
  refine AddMonoidAlgebra.induction_linear f ?_ ?_ ?_
  · simp
  · intro x y hx hy; simp [hx, hy]
  · intro a c; rw [lpSwap_single, lpSwap_single, swapExp_invol]

lemma lpSwap_coeff {n : ℕ} (i : Fin (n - 1)) (f : LP n) (a : Exp n) :
    lpCoeff (lpSwap i f) a = lpCoeff f (swapExp i a) := by
  refine AddMonoidAlgebra.induction_linear f ?_ ?_ ?_
  · simp [lpCoeff_zero]
  · intro x y hx hy; rw [map_add, lpCoeff_add, lpCoeff_add, hx, hy]
  · intro b c
    rw [lpSwap_single, lpCoeff_single, lpCoeff_single]
    by_cases h : swapExp i b = a
    · have h2 : b = swapExp i a := by rw [← h, swapExp_invol]
      rw [if_pos h, if_pos h2]
    · have h2 : b ≠ swapExp i a := fun heq => h (by rw [heq, swapExp_invol])
      rw [if_neg h, if_neg h2]

lemma lpSwap_coeff_zero {n : ℕ} (i : Fin (n - 1)) (f : LP n) :
    lpCoeff (lpSwap i f) 0 = lpCoeff f 0 := by
  rw [lpSwap_coeff, map_zero]

lemma lpSwap_lpX_idx0 {n : ℕ} (i : Fin (n - 1)) : lpSwap i (lpX (idx0 i)) = lpX (idx1 i) := by
  simp [lpX, lpMonom, lpSwap_single, swapExp_unitExp_idx0]

lemma lpSwap_lpX_idx1 {n : ℕ} (i : Fin (n - 1)) : lpSwap i (lpX (idx1 i)) = lpX (idx0 i) := by
  simp [lpX, lpMonom, lpSwap_single, swapExp_unitExp_idx1]

lemma lpSwap_lpX_other {n : ℕ} (i : Fin (n - 1)) (k : Fin n)
    (h0 : k ≠ idx0 i) (h1 : k ≠ idx1 i) : lpSwap i (lpX k) = lpX k := by
  simp [lpX, lpMonom, lpSwap_single, swapExp_unitExp_other i k h0 h1]

/-- Reversal and negation on `Exp n`: `(revNegExp a) k = -a (Fin.rev k)`. -/
def revNegExp (n : ℕ) : Exp n →+ Exp n where
  toFun a k := -a (Fin.rev k)
  map_zero' := by ext k; simp
  map_add' _ _ := by ext k; simp; ring

lemma revNegExp_apply (n : ℕ) (a : Exp n) (k : Fin n) :
    revNegExp n a k = -a (Fin.rev k) := rfl

lemma revNegExp_invol (n : ℕ) (a : Exp n) : revNegExp n (revNegExp n a) = a := by
  ext k; simp [revNegExp_apply]

/-- Algebra endomorphism `x_k ↦ x_{n-1-k}⁻¹` on `LP n`. -/
def lpRevInv (n : ℕ) : LP n →ₐ[ℤ] LP n :=
  AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ (revNegExp n)

lemma lpRevInv_single (n : ℕ) (a : Exp n) (c : ℤ) :
    lpRevInv n (AddMonoidAlgebra.single a c) = AddMonoidAlgebra.single (revNegExp n a) c := by
  simp [lpRevInv, AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single]

lemma lpRevInv_invol (n : ℕ) (f : LP n) : lpRevInv n (lpRevInv n f) = f := by
  refine AddMonoidAlgebra.induction_linear f ?_ ?_ ?_
  · simp
  · intro x y hx hy; simp [hx, hy]
  · intro a c; rw [lpRevInv_single, lpRevInv_single, revNegExp_invol]

lemma lpRevInv_coeff (n : ℕ) (f : LP n) (a : Exp n) :
    lpCoeff (lpRevInv n f) a = lpCoeff f (revNegExp n a) := by
  refine AddMonoidAlgebra.induction_linear f ?_ ?_ ?_
  · simp [lpCoeff_zero]
  · intro x y hx hy; rw [map_add, lpCoeff_add, lpCoeff_add, hx, hy]
  · intro b c
    rw [lpRevInv_single, lpCoeff_single, lpCoeff_single]
    by_cases h : revNegExp n b = a
    · have h2 : b = revNegExp n a := by rw [← h, revNegExp_invol]
      rw [if_pos h, if_pos h2]
    · have h2 : b ≠ revNegExp n a := fun heq => h (by rw [heq, revNegExp_invol])
      rw [if_neg h, if_neg h2]

lemma lpRevInv_coeff_zero (n : ℕ) (f : LP n) : lpCoeff (lpRevInv n f) 0 = lpCoeff f 0 := by
  rw [lpRevInv_coeff, map_zero]

lemma lpMonom_mul {n : ℕ} (a b : Exp n) : lpMonom a * lpMonom b = lpMonom (a + b) := by
  simp [lpMonom, AddMonoidAlgebra.single_mul_single]

lemma lpMonom_zero {n : ℕ} : (lpMonom (0 : Exp n) : LP n) = 1 := rfl

lemma lpX_mul_lpXInv {n : ℕ} (k : Fin n) : lpX k * lpXInv k = 1 := by
  simp [lpX, lpXInv, lpMonom_mul, lpMonom_zero]

lemma lpXInv_mul_lpX {n : ℕ} (k : Fin n) : lpXInv k * lpX k = 1 := by
  rw [mul_comm, lpX_mul_lpXInv]

lemma lpMonom_mul_coeff {n : ℕ} (a : Exp n) (f : LP n) (b : Exp n) :
    lpCoeff (lpMonom a * f) b = lpCoeff f (b - a) := by
  refine AddMonoidAlgebra.induction_linear f ?_ ?_ ?_
  · simp [lpCoeff_zero]
  · intro x y hx hy; rw [mul_add, lpCoeff_add, lpCoeff_add, hx, hy]
  · intro c d
    change lpCoeff (AddMonoidAlgebra.single a (1 : ℤ) * AddMonoidAlgebra.single c d) b = _
    rw [AddMonoidAlgebra.single_mul_single, one_mul, lpCoeff_single, lpCoeff_single]
    by_cases h : a + c = b
    · have h2 : c = b - a := by rw [← h]; abel
      rw [if_pos h, if_pos h2]
    · have h2 : c ≠ b - a := fun heq => h (by rw [heq]; abel)
      rw [if_neg h, if_neg h2]

/-- `x_i - x_{i+1}` is a non-zero-divisor in `LP n`. -/
lemma mul_sub_lpX_eq_zero {n : ℕ} (i : Fin (n - 1)) (f : LP n)
    (h : (lpX (idx0 i) - lpX (idx1 i)) * f = 0) : f = 0 := by
  by_contra hf
  have htf : f.coeff ≠ 0 := fun h0 => hf (AddMonoidAlgebra.coeff_injective h0)
  have hne : f.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr htf
  obtain ⟨a, ha_mem, ha_max⟩ := Finset.exists_max_image f.coeff.support (fun x => x (idx0 i)) hne
  have h0 : lpCoeff ((lpX (idx0 i) - lpX (idx1 i)) * f) (a + unitExp (idx0 i)) = 0 := by
    rw [h, lpCoeff_zero]
  rw [sub_mul, lpCoeff_sub] at h0
  simp only [lpX, lpMonom_mul_coeff] at h0
  have hsub1 : a + unitExp (idx0 i) - unitExp (idx0 i) = a := by abel
  rw [hsub1] at h0
  set b := a + unitExp (idx0 i) - unitExp (idx1 i)
  have hb_gt : a (idx0 i) < b (idx0 i) := by
    simp [b, unitExp, idx0_ne_idx1]
  have hb_not : b ∉ f.coeff.support := fun hbm => not_lt_of_ge (ha_max b hbm) hb_gt
  have hfb : lpCoeff f b = 0 := Finsupp.notMem_support_iff.mp hb_not
  rw [hfb, sub_zero] at h0
  exact (Finsupp.mem_support_iff.mp ha_mem) h0

lemma cancel_sub_lpX {n : ℕ} (i : Fin (n - 1)) {f g : LP n}
    (h : (lpX (idx0 i) - lpX (idx1 i)) * f = (lpX (idx0 i) - lpX (idx1 i)) * g) : f = g := by
  have h0 : (lpX (idx0 i) - lpX (idx1 i)) * (f - g) = 0 := by rw [mul_sub, h, sub_self]
  exact sub_eq_zero.mp (mul_sub_lpX_eq_zero i (f - g) h0)

/-- Action of `pi_i` on a Laurent monomial `x^a` (`a : Exp n`). -/
def piLPMonom {n : ℕ} (i : Fin (n - 1)) (a : Exp n) : LP n :=
  let i0 := idx0 i
  let i1 := idx1 i
  let u := a i0
  let v := a i1
  if v ≤ u then
    ∑ k ∈ Finset.range (u - v).toNat.succ,
      lpMonom (fun j => if j = i0 then u - (k : ℤ) else if j = i1 then v + (k : ℤ) else a j)
  else
    - ∑ k ∈ Finset.range (v - u - 1).toNat,
      lpMonom (fun j => if j = i0 then v - 1 - (k : ℤ) else if j = i1 then u + 1 + (k : ℤ) else a j)

/-- Demazure operator `pi_i` on `LP n` as a `ℤ`-linear map. -/
def piLP {n : ℕ} (i : Fin (n - 1)) : LP n →ₗ[ℤ] LP n where
  toFun f := f.coeff.sum (fun a c => c • piLPMonom i a)
  map_add' f g := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index']
    · intro a; exact zero_smul ℤ _
    · intro a c₁ c₂; exact add_smul c₁ c₂ _
  map_smul' r f := by
    rw [AddMonoidAlgebra.coeff_smul, RingHom.id_apply]
    rw [Finsupp.sum_of_support_subset (r • f.coeff) Finsupp.support_smul
      (fun a (c : ℤ) => c • piLPMonom i a) (fun a _ => zero_smul ℤ _)]
    rw [Finsupp.sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [Finsupp.smul_apply, mul_assoc]

/-- Demazure atom operator `piHat_i = pi_i - id` on `LP n`. -/
def piHatLP {n : ℕ} (i : Fin (n - 1)) : LP n →ₗ[ℤ] LP n :=
  piLP i - LinearMap.id

lemma piLP_single {n : ℕ} (i : Fin (n - 1)) (a : Exp n) (c : ℤ) :
    piLP i (AddMonoidAlgebra.single a c) = c • piLPMonom i a := by
  change (AddMonoidAlgebra.single a c).coeff.sum (fun b d => d • piLPMonom i b) = _
  rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]

lemma piLP_lpMonom {n : ℕ} (i : Fin (n - 1)) (a : Exp n) :
    piLP i (lpMonom a) = piLPMonom i a := by
  simp [lpMonom, piLP_single]

lemma piHatLP_apply {n : ℕ} (i : Fin (n - 1)) (f : LP n) :
    piHatLP i f = piLP i f - f := rfl

/-- Fundamental divided-difference identity on monomials:
`(x_i - x_{i+1}) * pi_i(x^a) = x_i * x^a - x_{i+1} * s_i(x^a)`. -/
lemma sub_lpX_mul_piLPMonom {n : ℕ} (i : Fin (n - 1)) (a : Exp n) :
    (lpX (idx0 i) - lpX (idx1 i)) * piLPMonom i a =
      lpX (idx0 i) * lpMonom a - lpX (idx1 i) * lpMonom (swapExp i a) := by
  set i0 := idx0 i
  set i1 := idx1 i
  have hne : i0 ≠ i1 := idx0_ne_idx1 i
  set u := a i0
  set v := a i1
  let e : ℤ → Exp n := fun k j =>
    if j = i0 then u - k else if j = i1 then v + k else a j
  have he_step : ∀ k : ℤ, unitExp i1 + e k = unitExp i0 + e (k + 1) := by
    intro k; ext j; simp only [Pi.add_apply, unitExp, Pi.single_apply, e]
    by_cases h0 : j = i0
    · subst h0; simp [hne]; ring
    · by_cases h1 : j = i1
      · subst h1; simp [hne.symm]; ring
      · simp [h0, h1]
  have he_zero : e 0 = a := by
    ext j; simp only [e]
    by_cases h0 : j = i0
    · subst h0; simp [u]
    · by_cases h1 : j = i1
      · subst h1; simp [h0, v]
      · simp [h0, h1]
  have he_diff : e (u - v) = swapExp i a := by
    ext j; simp only [e, swapExp_apply]
    by_cases h0 : j = i0
    · subst h0; simp only [↓reduceIte, sub_sub_cancel]; exact (congrArg a (swapVar_idx0 i)).symm
    · by_cases h1 : j = i1
      · subst h1; simp only [h0, ↓reduceIte, add_sub_cancel]; exact (congrArg a (swapVar_idx1 i)).symm
      · simp [h0, h1, swapVar_other i j h0 h1]
  unfold piLPMonom
  change (lpX i0 - lpX i1) *
    (if v ≤ u then ∑ k ∈ Finset.range (u - v).toNat.succ, lpMonom (e (k : ℤ))
     else - ∑ k ∈ Finset.range (v - u - 1).toNat,
       lpMonom (fun j => if j = i0 then v - 1 - (k : ℤ) else if j = i1 then u + 1 + (k : ℤ) else a j)) =
    lpX i0 * lpMonom a - lpX i1 * lpMonom (swapExp i a)
  split_ifs with hvu
  · rw [Finset.mul_sum]
    have hterm : ∀ k : ℕ, (lpX i0 - lpX i1) * lpMonom (e (k : ℤ)) =
        lpMonom (unitExp i0 + e (k : ℤ)) - lpMonom (unitExp i0 + e ((k + 1 : ℕ) : ℤ)) := by
      intro k
      rw [sub_mul, lpX, lpX, lpMonom_mul, lpMonom_mul, he_step]
      push_cast; rfl
    simp_rw [hterm]
    rw [Finset.sum_range_sub' (fun k : ℕ => lpMonom (unitExp i0 + e (k : ℤ))) (u - v).toNat.succ]
    simp only [Nat.cast_zero, he_zero]
    have hcast : (((u - v).toNat.succ : ℕ) : ℤ) = u - v + 1 := by omega
    rw [hcast, ← he_step (u - v), he_diff]
    rw [lpX, lpX, lpMonom_mul, lpMonom_mul]
  · push Not at hvu
    let g : ℤ → Exp n := fun k j =>
      if j = i0 then v - 1 - k else if j = i1 then u + 1 + k else a j
    have hg_step : ∀ k : ℤ, unitExp i1 + g k = unitExp i0 + g (k + 1) := by
      intro k; ext j; simp only [Pi.add_apply, unitExp, Pi.single_apply, g]
      by_cases h0 : j = i0
      · subst h0; simp [hne]; ring
      · by_cases h1 : j = i1
        · subst h1; simp [hne.symm]; ring
        · simp [h0, h1]
    have hg0 : unitExp i0 + g 0 = unitExp i1 + swapExp i a := by
      ext j; simp only [Pi.add_apply, unitExp, Pi.single_apply, g, swapExp_apply]
      by_cases h0 : j = i0
      · subst h0
        simp only [↓reduceIte, hne, sub_zero, add_sub_cancel, zero_add]
        exact (congrArg a (swapVar_idx0 i)).symm
      · by_cases h1 : j = i1
        · subst h1
          simp only [hne.symm, ↓reduceIte, zero_add, add_zero]
          rw [show a (swapVar i (idx1 i)) = u from congrArg a (swapVar_idx1 i)]; ring
        · simp [h0, h1, swapVar_other i j h0 h1]
    have hgend : unitExp i0 + g ((v - u - 1).toNat : ℤ) = unitExp i0 + a := by
      have hc : ((v - u - 1).toNat : ℤ) = v - u - 1 := by omega
      rw [hc]
      ext j; simp only [Pi.add_apply, unitExp, Pi.single_apply, g]
      by_cases h0 : j = i0
      · subst h0; simp [u]
      · by_cases h1 : j = i1
        · subst h1; simp [hne.symm, v]
        · simp [h0, h1]
    rw [mul_neg, Finset.mul_sum]
    have hsum_eq :
        (∑ k ∈ Finset.range (v - u - 1).toNat,
          (lpX i0 - lpX i1) * lpMonom (fun j => if j = i0 then v - 1 - (k : ℤ) else if j = i1 then u + 1 + (k : ℤ) else a j)) =
        ∑ k ∈ Finset.range (v - u - 1).toNat,
          (lpMonom (unitExp i0 + g (k : ℤ)) - lpMonom (unitExp i0 + g ((k + 1 : ℕ) : ℤ))) :=
      Finset.sum_congr rfl fun k _ => by
        change (lpX i0 - lpX i1) * lpMonom (g (k : ℤ)) = _
        rw [sub_mul, lpX, lpX, lpMonom_mul, lpMonom_mul, hg_step]
        push_cast; rfl
    rw [hsum_eq]
    rw [Finset.sum_range_sub' (fun k : ℕ => lpMonom (unitExp i0 + g (k : ℤ))) (v - u - 1).toNat]
    simp only [Nat.cast_zero, hg0, hgend, neg_sub]
    rw [lpX, lpX, lpMonom_mul, lpMonom_mul]

/-- Fundamental divided-difference identity on all of `LP n`:
`(x_i - x_{i+1}) * pi_i(f) = x_i * f - x_{i+1} * s_i(f)`. -/
lemma sub_lpX_mul_piLP {n : ℕ} (i : Fin (n - 1)) (f : LP n) :
    (lpX (idx0 i) - lpX (idx1 i)) * piLP i f =
      lpX (idx0 i) * f - lpX (idx1 i) * lpSwap i f := by
  refine AddMonoidAlgebra.induction_linear f ?_ ?_ ?_
  · simp
  · intro x y hx hy
    rw [map_add, map_add, mul_add, mul_add, mul_add, hx, hy]; ring
  · intro a c
    rw [piLP_single, lpSwap_single]
    have hs : AddMonoidAlgebra.single a c = c • lpMonom a := by
      simp [lpMonom, AddMonoidAlgebra.smul_single]
    have hs2 : AddMonoidAlgebra.single (swapExp i a) c = c • lpMonom (swapExp i a) := by
      simp [lpMonom, AddMonoidAlgebra.smul_single]
    rw [hs, hs2, mul_smul_comm, mul_smul_comm, mul_smul_comm, ← smul_sub, sub_lpX_mul_piLPMonom]

lemma sub_lpX_mul_piHatLP {n : ℕ} (i : Fin (n - 1)) (f : LP n) :
    (lpX (idx0 i) - lpX (idx1 i)) * piHatLP i f =
      lpX (idx1 i) * (f - lpSwap i f) := by
  rw [piHatLP_apply, mul_sub, sub_lpX_mul_piLP]; ring

lemma lpSwap_piLP {n : ℕ} (i : Fin (n - 1)) (f : LP n) :
    lpSwap i (piLP i f) = piLP i f := by
  apply cancel_sub_lpX i
  have h1 := congrArg (lpSwap i) (sub_lpX_mul_piLP i f)
  simp only [map_mul, map_sub, lpSwap_lpX_idx0, lpSwap_lpX_idx1, lpSwap_invol] at h1
  have h2 := sub_lpX_mul_piLP i f
  linear_combination -h1 - h2

lemma piLP_of_lpSwap_eq {n : ℕ} (i : Fin (n - 1)) {f : LP n} (hf : lpSwap i f = f) :
    piLP i f = f := by
  apply cancel_sub_lpX i
  rw [sub_lpX_mul_piLP, hf, sub_mul]

lemma piLP_piLP {n : ℕ} (i : Fin (n - 1)) (f : LP n) : piLP i (piLP i f) = piLP i f :=
  piLP_of_lpSwap_eq i (lpSwap_piLP i f)

lemma piHatLP_of_lpSwap_eq {n : ℕ} (i : Fin (n - 1)) {f : LP n} (hf : lpSwap i f = f) :
    piHatLP i f = 0 := by
  rw [piHatLP_apply, piLP_of_lpSwap_eq i hf, sub_self]

lemma piLP_piHatLP {n : ℕ} (i : Fin (n - 1)) (f : LP n) : piLP i (piHatLP i f) = 0 := by
  rw [piHatLP_apply, map_sub, piLP_piLP, sub_self]

lemma piHatLP_piLP {n : ℕ} (i : Fin (n - 1)) (f : LP n) : piHatLP i (piLP i f) = 0 := by
  rw [piHatLP_apply, piLP_piLP, sub_self]

lemma piHatLP_piHatLP {n : ℕ} (i : Fin (n - 1)) (f : LP n) :
    piHatLP i (piHatLP i f) = -piHatLP i f := by
  rw [piHatLP_apply, piLP_piHatLP, zero_sub]

/-- `pi_i` is linear over `s_i`-invariant elements. -/
lemma piLP_mul_left_symm {n : ℕ} (i : Fin (n - 1)) {g : LP n} (hg : lpSwap i g = g) (f : LP n) :
    piLP i (g * f) = g * piLP i f := by
  apply cancel_sub_lpX i
  rw [sub_lpX_mul_piLP, map_mul, hg]
  have h := sub_lpX_mul_piLP i f
  linear_combination -g * h

lemma piHatLP_mul_left_symm {n : ℕ} (i : Fin (n - 1)) {g : LP n} (hg : lpSwap i g = g) (f : LP n) :
    piHatLP i (g * f) = g * piHatLP i f := by
  rw [piHatLP_apply, piHatLP_apply, piLP_mul_left_symm i hg, mul_sub]

/-- Value formula for `swapVar`. -/
lemma swapVar_val {n : ℕ} (i : Fin (n - 1)) (k : Fin n) :
    (swapVar i k).val = if k.val = i.val then i.val + 1 else if k.val = i.val + 1 then i.val else k.val := by
  unfold swapVar; split_ifs <;> rfl

/-- Distant commutation for `lpSwap` and `piLP`. -/
lemma swapVar_comm {n : ℕ} {i j : Fin (n - 1)} (h : i.val + 1 < j.val) (k : Fin n) :
    swapVar j (swapVar i k) = swapVar i (swapVar j k) := by
  ext; simp only [swapVar_val]; split_ifs <;> omega

lemma swapExp_comm {n : ℕ} {i j : Fin (n - 1)} (h : i.val + 1 < j.val) (a : Exp n) :
    swapExp i (swapExp j a) = swapExp j (swapExp i a) := by
  ext k; simp only [swapExp_apply, swapVar_comm h]

lemma lpSwap_comm {n : ℕ} {i j : Fin (n - 1)} (h : i.val + 1 < j.val) (f : LP n) :
    lpSwap i (lpSwap j f) = lpSwap j (lpSwap i f) := by
  refine AddMonoidAlgebra.induction_linear f ?_ ?_ ?_
  · simp
  · intro x y hx hy; simp [hx, hy]
  · intro a c; simp [lpSwap_single, swapExp_comm h]

lemma piLP_comm {n : ℕ} {i j : Fin (n - 1)} (h : i.val + 1 < j.val) (f : LP n) :
    piLP i (piLP j f) = piLP j (piLP i f) := by
  apply cancel_sub_lpX i
  apply cancel_sub_lpX j
  have hi0_j0 : idx0 i ≠ idx0 j := fun e => by have := congrArg Fin.val e; simp [idx0] at this; omega
  have hi0_j1 : idx0 i ≠ idx1 j := fun e => by have := congrArg Fin.val e; simp [idx0, idx1] at this; omega
  have hi1_j0 : idx1 i ≠ idx0 j := fun e => by have := congrArg Fin.val e; simp [idx0, idx1] at this; omega
  have hi1_j1 : idx1 i ≠ idx1 j := fun e => by have := congrArg Fin.val e; simp [idx1] at this; omega
  have hpi_comm : ∀ g : LP n, lpSwap i (piLP j g) = piLP j (lpSwap i g) := by
    intro g; apply cancel_sub_lpX j
    have h1 := congrArg (lpSwap i) (sub_lpX_mul_piLP j g)
    simp only [map_mul, map_sub,
      lpSwap_lpX_other i (idx0 j) hi0_j0.symm hi1_j0.symm,
      lpSwap_lpX_other i (idx1 j) hi0_j1.symm hi1_j1.symm,
      lpSwap_comm h] at h1
    rw [h1, sub_lpX_mul_piLP]
  have hL : (lpX (idx0 j) - lpX (idx1 j)) * ((lpX (idx0 i) - lpX (idx1 i)) * piLP i (piLP j f)) =
      lpX (idx0 j) * lpX (idx0 i) * f - lpX (idx1 j) * lpX (idx0 i) * lpSwap j f -
      lpX (idx0 j) * lpX (idx1 i) * lpSwap i f + lpX (idx1 j) * lpX (idx1 i) * lpSwap j (lpSwap i f) := by
    rw [sub_lpX_mul_piLP, hpi_comm]
    have h1 := sub_lpX_mul_piLP j f
    have h2 := sub_lpX_mul_piLP j (lpSwap i f)
    linear_combination lpX (idx0 i) * h1 - lpX (idx1 i) * h2
  have hR : (lpX (idx0 j) - lpX (idx1 j)) * ((lpX (idx0 i) - lpX (idx1 i)) * piLP j (piLP i f)) =
      lpX (idx0 j) * lpX (idx0 i) * f - lpX (idx1 j) * lpX (idx0 i) * lpSwap j f -
      lpX (idx0 j) * lpX (idx1 i) * lpSwap i f + lpX (idx1 j) * lpX (idx1 i) * lpSwap j (lpSwap i f) := by
    rw [← mul_assoc, mul_comm (lpX (idx0 j) - lpX (idx1 j)), mul_assoc, sub_lpX_mul_piLP]
    have h2 : lpSwap j (piLP i f) = piLP i (lpSwap j f) := by
      apply cancel_sub_lpX i
      have h1 := congrArg (lpSwap j) (sub_lpX_mul_piLP i f)
      simp only [map_mul, map_sub,
        lpSwap_lpX_other j (idx0 i) hi0_j0 hi0_j1,
        lpSwap_lpX_other j (idx1 i) hi1_j0 hi1_j1,
        ← lpSwap_comm h] at h1
      rw [h1, sub_lpX_mul_piLP]
    rw [h2]
    have h1 := sub_lpX_mul_piLP i f
    have h3 := sub_lpX_mul_piLP i (lpSwap j f)
    rw [lpSwap_comm h] at h3
    linear_combination lpX (idx0 j) * h1 - lpX (idx1 j) * h3
  rw [hL, hR]

/-- Braid relation for `lpSwap`. -/
lemma swapVar_braid {n : ℕ} {i j : Fin (n - 1)} (h : j.val = i.val + 1) (k : Fin n) :
    swapVar i (swapVar j (swapVar i k)) = swapVar j (swapVar i (swapVar j k)) := by
  have hj0 : idx0 j = idx1 i := Fin.ext (by simp [idx0, idx1, h])
  have h0_ne_j0 : idx0 i ≠ idx0 j := fun e => by have := congrArg Fin.val e; simp [idx0] at this; omega
  have h0_ne_j1 : idx0 i ≠ idx1 j := fun e => by have := congrArg Fin.val e; simp [idx0, idx1] at this; omega
  have h2_ne_i0 : idx1 j ≠ idx0 i := h0_ne_j1.symm
  have h2_ne_i1 : idx1 j ≠ idx1 i := fun e => by have := congrArg Fin.val e; simp [idx1] at this; omega
  by_cases hk0 : k = idx0 i
  · subst hk0
    rw [swapVar_idx0, ← hj0, swapVar_idx0, swapVar_other i (idx1 j) h2_ne_i0 h2_ne_i1,
      swapVar_other j (idx0 i) h0_ne_j0 h0_ne_j1, swapVar_idx0, ← hj0, swapVar_idx0]
  · by_cases hk1 : k = idx1 i
    · subst hk1
      rw [swapVar_idx1, swapVar_other j (idx0 i) h0_ne_j0 h0_ne_j1, swapVar_idx0,
        ← hj0, swapVar_idx0, swapVar_other i (idx1 j) h2_ne_i0 h2_ne_i1, swapVar_idx1, hj0]
    · by_cases hk2 : k = idx1 j
      · subst hk2
        rw [swapVar_other i (idx1 j) h2_ne_i0 h2_ne_i1, swapVar_idx1, hj0, swapVar_idx1,
          swapVar_other j (idx0 i) h0_ne_j0 h0_ne_j1]
      · have hkj0 : k ≠ idx0 j := by rw [hj0]; exact hk1
        rw [swapVar_other i k hk0 hk1, swapVar_other j k hkj0 hk2, swapVar_other i k hk0 hk1,
          swapVar_other j k hkj0 hk2]

lemma swapExp_braid {n : ℕ} {i j : Fin (n - 1)} (h : j.val = i.val + 1) (a : Exp n) :
    swapExp i (swapExp j (swapExp i a)) = swapExp j (swapExp i (swapExp j a)) := by
  ext k; simp only [swapExp_apply, swapVar_braid h]

lemma lpSwap_braid {n : ℕ} {i j : Fin (n - 1)} (h : j.val = i.val + 1) (f : LP n) :
    lpSwap i (lpSwap j (lpSwap i f)) = lpSwap j (lpSwap i (lpSwap j f)) := by
  refine AddMonoidAlgebra.induction_linear f ?_ ?_ ?_
  · simp
  · intro x y hx hy; simp [hx, hy]
  · intro a c; simp [lpSwap_single, swapExp_braid h]

/-- Braid relation for `piLP`: `pi_i pi_{i+1} pi_i = pi_{i+1} pi_i pi_{i+1}`. -/
lemma piLP_braid {n : ℕ} {i j : Fin (n - 1)} (h : j.val = i.val + 1) (f : LP n) :
    piLP i (piLP j (piLP i f)) = piLP j (piLP i (piLP j f)) := by
  set x0 := lpX (idx0 i)
  set x1 := lpX (idx1 i)
  set x2 := lpX (idx1 j)
  have hj0 : idx0 j = idx1 i := Fin.ext (by simp [idx0, idx1, h])
  have hx1 : lpX (idx0 j) = x1 := by rw [hj0]
  have hi2 : idx1 j ≠ idx0 i := fun e => by have := congrArg Fin.val e; simp [idx0, idx1] at this; omega
  have hi2' : idx1 j ≠ idx1 i := fun e => by have := congrArg Fin.val e; simp [idx1] at this; omega
  have hj_x0 : lpSwap j x0 = x0 := by
    apply lpSwap_lpX_other j (idx0 i)
    · intro e; have := congrArg Fin.val e; simp [idx0] at this; omega
    · exact hi2.symm
  have hi_x2 : lpSwap i x2 = x2 := lpSwap_lpX_other i (idx1 j) hi2 hi2'
  have hi_x0 : lpSwap i x0 = x1 := lpSwap_lpX_idx0 i
  have hi_x1 : lpSwap i x1 = x0 := lpSwap_lpX_idx1 i
  have hj_x1 : lpSwap j x1 = x2 := by rw [← hx1]; exact lpSwap_lpX_idx0 j
  have hj_x2 : lpSwap j x2 = x1 := by rw [← hx1]; exact lpSwap_lpX_idx1 j
  have cancel_x02 : ∀ g : LP n, (x0 - x2) * g = 0 → g = 0 := by
    intro g hg
    have h1 := congrArg (lpSwap j) hg
    simp only [map_mul, map_sub, map_zero, hj_x0, hj_x2] at h1
    have h2 : lpSwap j g = 0 := mul_sub_lpX_eq_zero i (lpSwap j g) h1
    have h3 := congrArg (lpSwap j) h2
    rw [lpSwap_invol, map_zero] at h3; exact h3
  have cancel_V : ∀ A B : LP n,
      (x0 - x1) * (x1 - x2) * (x0 - x2) * A = (x0 - x1) * (x1 - x2) * (x0 - x2) * B → A = B := by
    intro A B hAB
    have h1 : (x0 - x1) * ((x1 - x2) * (x0 - x2) * (A - B)) = 0 := by linear_combination hAB
    have h2 := mul_sub_lpX_eq_zero i _ h1
    have h3 : (lpX (idx0 j) - lpX (idx1 j)) * ((x0 - x2) * (A - B)) = 0 := by
      rw [hx1]; linear_combination h2
    have h4 := mul_sub_lpX_eq_zero j _ h3
    exact sub_eq_zero.mp (cancel_x02 _ h4)
  apply cancel_V
  have hpi_i : ∀ g, (x0 - x1) * piLP i g = x0 * g - x1 * lpSwap i g := sub_lpX_mul_piLP i
  have hpi_j : ∀ g, (x1 - x2) * piLP j g = x1 * g - x2 * lpSwap j g := by
    intro g; rw [← hx1]; exact sub_lpX_mul_piLP j g
  have h1 := hpi_i (piLP j (piLP i f))
  have h2 := hpi_j (piLP i f)
  have h2_si := congrArg (lpSwap i) h2
  simp only [map_mul, map_sub, hi_x1, hi_x2, lpSwap_piLP] at h2_si
  have h3 := hpi_i f
  have h3_sj := congrArg (lpSwap j) h3
  simp only [map_mul, map_sub, hj_x0, hj_x1] at h3_sj
  have h3_sisj := congrArg (lpSwap i) h3_sj
  simp only [map_mul, map_sub, hi_x0, hi_x2] at h3_sisj
  have hLHS : (x0 - x1) * (x1 - x2) * (x0 - x2) * piLP i (piLP j (piLP i f)) =
      x0 ^ 2 * x1 * f - x0 * x1 ^ 2 * lpSwap i f - x0 ^ 2 * x2 * lpSwap j f +
      x1 ^ 2 * x2 * lpSwap i (lpSwap j f) + x0 * x2 ^ 2 * lpSwap j (lpSwap i f) -
      x1 * x2 ^ 2 * lpSwap i (lpSwap j (lpSwap i f)) := by
    linear_combination
      (x1 - x2) * (x0 - x2) * h1
      + x0 * (x0 - x2) * h2
      - x1 * (x1 - x2) * h2_si
      + x0 * x1 * h3
      - x0 * x2 * h3_sj
      + x1 * x2 * h3_sisj
  have k1 := hpi_j (piLP i (piLP j f))
  have k2 := hpi_i (piLP j f)
  have k2_sj := congrArg (lpSwap j) k2
  simp only [map_mul, map_sub, hj_x0, hj_x1, lpSwap_piLP] at k2_sj
  have k3 := hpi_j f
  have k3_si := congrArg (lpSwap i) k3
  simp only [map_mul, map_sub, hi_x1, hi_x2] at k3_si
  have k3_sjsi := congrArg (lpSwap j) k3_si
  simp only [map_mul, map_sub, hj_x0, hj_x2] at k3_sjsi
  have hRHS : (x0 - x1) * (x1 - x2) * (x0 - x2) * piLP j (piLP i (piLP j f)) =
      x0 ^ 2 * x1 * f - x0 * x1 ^ 2 * lpSwap i f - x0 ^ 2 * x2 * lpSwap j f +
      x1 ^ 2 * x2 * lpSwap i (lpSwap j f) + x0 * x2 ^ 2 * lpSwap j (lpSwap i f) -
      x1 * x2 ^ 2 * lpSwap j (lpSwap i (lpSwap j f)) := by
    linear_combination
      (x0 - x1) * (x0 - x2) * k1
      + x1 * (x0 - x2) * k2
      - x2 * (x0 - x1) * k2_sj
      + x0 ^ 2 * k3
      - x1 ^ 2 * k3_si
      + x2 ^ 2 * k3_sjsi
  rw [hLHS, hRHS, lpSwap_braid h]

lemma piHatLP_comm {n : ℕ} {i j : Fin (n - 1)} (h : i.val + 1 < j.val) (f : LP n) :
    piHatLP i (piHatLP j f) = piHatLP j (piHatLP i f) := by
  simp only [piHatLP_apply, map_sub, piLP_comm h]; ring

lemma piHatLP_braid {n : ℕ} {i j : Fin (n - 1)} (h : j.val = i.val + 1) (f : LP n) :
    piHatLP i (piHatLP j (piHatLP i f)) = piHatLP j (piHatLP i (piHatLP j f)) := by
  simp only [piHatLP_apply, map_sub, piLP_piLP, piLP_braid h]; ring

/-- Reversed index `n - 2 - i` in `Fin (n - 1)`. -/
def revIdx {n : ℕ} (i : Fin (n - 1)) : Fin (n - 1) := ⟨n - 2 - i.val, by omega⟩

lemma revIdx_revIdx {n : ℕ} (i : Fin (n - 1)) : revIdx (revIdx i) = i := by
  ext; simp [revIdx]; omega

lemma rev_idx0 {n : ℕ} (i : Fin (n - 1)) : (idx0 i).rev = idx1 (revIdx i) := by
  ext; simp [idx0, idx1, revIdx, Fin.rev]; omega

lemma rev_idx1 {n : ℕ} (i : Fin (n - 1)) : (idx1 i).rev = idx0 (revIdx i) := by
  ext; simp [idx0, idx1, revIdx, Fin.rev]; omega

lemma rev_swapVar {n : ℕ} (i : Fin (n - 1)) (k : Fin n) :
    swapVar i k.rev = (swapVar (revIdx i) k).rev := by
  have hi : i.val < n - 1 := i.isLt
  have hk : k.val < n := k.isLt
  ext; simp only [swapVar_val, revIdx, Fin.rev]; split_ifs <;> omega

lemma revNegExp_swapExp {n : ℕ} (i : Fin (n - 1)) (a : Exp n) :
    revNegExp n (swapExp i a) = swapExp (revIdx i) (revNegExp n a) := by
  ext k; simp only [revNegExp_apply, swapExp_apply, rev_swapVar]

lemma lpRevInv_lpSwap {n : ℕ} (i : Fin (n - 1)) (f : LP n) :
    lpRevInv n (lpSwap i f) = lpSwap (revIdx i) (lpRevInv n f) := by
  refine AddMonoidAlgebra.induction_linear f ?_ ?_ ?_
  · simp
  · intro x y hx hy; simp [hx, hy]
  · intro a c; simp [lpRevInv_single, lpSwap_single, revNegExp_swapExp]

lemma lpRevInv_piHatLP {n : ℕ} (i : Fin (n - 1)) (f : LP n) :
    lpRevInv n (piHatLP i f) = piHatLP (revIdx i) (lpRevInv n f) := by
  apply cancel_sub_lpX (revIdx i)
  have h1 := congrArg (lpRevInv n) (sub_lpX_mul_piHatLP i f)
  simp only [map_mul, map_sub, lpRevInv_lpSwap] at h1
  have hx0 : lpRevInv n (lpX (idx0 i)) = lpXInv (idx1 (revIdx i)) := by
    simp [lpX, lpXInv, lpMonom, lpRevInv_single]
    congr 1; ext k; simp [revNegExp_apply, unitExp, Pi.single_apply]
    by_cases hk : k = idx1 (revIdx i)
    · subst hk; rw [← rev_idx0, Fin.rev_rev]; simp
    · have hne : k.rev ≠ idx0 i := fun e => hk (by rw [← Fin.rev_rev k, e, rev_idx0])
      simp [hk, hne]
  have hx1 : lpRevInv n (lpX (idx1 i)) = lpXInv (idx0 (revIdx i)) := by
    simp [lpX, lpXInv, lpMonom, lpRevInv_single]
    congr 1; ext k; simp [revNegExp_apply, unitExp, Pi.single_apply]
    by_cases hk : k = idx0 (revIdx i)
    · subst hk; rw [← rev_idx1, Fin.rev_rev]; simp
    · have hne : k.rev ≠ idx1 i := fun e => hk (by rw [← Fin.rev_rev k, e, rev_idx1])
      simp [hk, hne]
  rw [hx0, hx1] at h1
  rw [sub_lpX_mul_piHatLP]
  have hm := congrArg (fun z => lpX (idx0 (revIdx i)) * lpX (idx1 (revIdx i)) * z) h1
  have hL : lpX (idx0 (revIdx i)) * lpX (idx1 (revIdx i)) *
      (lpXInv (idx1 (revIdx i)) - lpXInv (idx0 (revIdx i))) =
      lpX (idx0 (revIdx i)) - lpX (idx1 (revIdx i)) := by
    have a0 := lpX_mul_lpXInv (idx0 (revIdx i))
    have a1 := lpX_mul_lpXInv (idx1 (revIdx i))
    linear_combination lpX (idx0 (revIdx i)) * a1 - lpX (idx1 (revIdx i)) * a0
  have hR : lpX (idx0 (revIdx i)) * lpX (idx1 (revIdx i)) * lpXInv (idx0 (revIdx i)) =
      lpX (idx1 (revIdx i)) := by
    have a0 := lpX_mul_lpXInv (idx0 (revIdx i))
    linear_combination lpX (idx1 (revIdx i)) * a0
  linear_combination hm - lpRevInv n (piHatLP i f) * hL +
    (lpRevInv n f - lpSwap (revIdx i) (lpRevInv n f)) * hR

/-- Bridge from `MvPolynomial (Fin n) ℤ` into `LP n`. -/
def toLP (n : ℕ) : MvPolynomial (Fin n) ℤ →ₐ[ℤ] LP n :=
  MvPolynomial.aeval (fun k : Fin n => lpX k)

lemma toLP_monomial (n : ℕ) (a : Fin n →₀ ℕ) (c : ℤ) :
    toLP n (MvPolynomial.monomial a c) = AddMonoidAlgebra.single (fun k => (a k : ℤ)) c := by
  rw [MvPolynomial.monomial_eq, map_mul, toLP, MvPolynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_finsuppProd]
  have hprod : a.prod (fun k e => lpX k ^ e) = lpMonom (fun k => (a k : ℤ)) := by
    rw [Finsupp.prod]
    have hpow : ∀ (k : Fin n) (e : ℕ), lpX k ^ e = lpMonom (e • unitExp k) := by
      intro k e; induction e with
      | zero => simp [lpMonom_zero]
      | succ e ih => rw [pow_succ, ih, lpX, lpMonom_mul, succ_nsmul]
    simp_rw [hpow]
    have hsum : ∀ s : Finset (Fin n),
        ∏ k ∈ s, lpMonom (a k • unitExp k) = lpMonom (∑ k ∈ s, a k • unitExp k) := by
      intro s; induction s using Finset.cons_induction with
      | empty => simp [lpMonom_zero]
      | cons x s hx ih => rw [Finset.prod_cons, ih, lpMonom_mul, Finset.sum_cons]
    rw [hsum]
    congr 1; ext k
    simp only [Finset.sum_apply, Pi.smul_apply, unitExp, Pi.single_apply]
    by_cases hk : k ∈ a.support
    · rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hbk; simp [hbk.symm]
      · intro h; exact absurd hk h
    · have ha0 : a k = 0 := Finsupp.notMem_support_iff.mp hk
      rw [ha0]; simp only [Nat.cast_zero]
      refine Finset.sum_eq_zero fun b hb => ?_
      have hbk : b ≠ k := fun e => hk (e ▸ hb)
      simp [hbk.symm]
  have hmap : a.prod (fun k e => (MvPolynomial.aeval (fun j : Fin n => lpX j)) (MvPolynomial.X (R := ℤ) k ^ e)) =
      a.prod (fun k e => lpX k ^ e) := by
    rw [Finsupp.prod, Finsupp.prod]
    refine Finset.prod_congr rfl fun k _ => by simp [MvPolynomial.aeval_X]
  rw [hmap, hprod, lpMonom, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]

lemma toLP_pi (n : ℕ) (i : Fin (n - 1)) (f : MvPolynomial (Fin n) ℤ) :
    toLP n (pi i f) = piLP i (toLP n f) := by
  unfold pi
  rw [map_sum]
  conv_rhs => rw [MvPolynomial.as_sum f]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, toLP_monomial, piLP_single]
  congr 1
  unfold piMonom piLPMonom
  set i0 : Fin n := ⟨i.val, by omega⟩
  set i1 : Fin n := ⟨i.val + 1, by omega⟩
  have hi0 : idx0 i = i0 := rfl
  have hi1 : idx1 i = i1 := rfl
  rw [hi0, hi1]
  by_cases hvu : a i1 ≤ a i0
  · have hvuZ : (a i1 : ℤ) ≤ (a i0 : ℤ) := Int.ofNat_le.mpr hvu
    simp only [hvu, hvuZ, ↓reduceIte, map_sum]
    have hnat : ((a i0 : ℤ) - (a i1 : ℤ)).toNat.succ = a i0 - a i1 + 1 := by omega
    rw [hnat]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [toLP_monomial]; unfold lpMonom; congr 1; ext j
    change ((if j = i0 then a i0 - k else if j = i1 then a i1 + k else a j : ℕ) : ℤ) = _
    split_ifs <;> omega
  · have hvuZ : ¬ ((a i1 : ℤ) ≤ (a i0 : ℤ)) := fun h => hvu (Int.ofNat_le.mp h)
    simp only [hvu, hvuZ, ↓reduceIte, map_neg, map_sum]
    have hnat : ((a i1 : ℤ) - (a i0 : ℤ) - 1).toNat = a i1 - a i0 - 1 := by omega
    rw [hnat]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [toLP_monomial]; unfold lpMonom; congr 1; ext j
    change ((if j = i0 then a i1 - 1 - k else if j = i1 then a i0 + 1 + k else a j : ℕ) : ℤ) = _
    split_ifs <;> omega

lemma toLP_piHat (n : ℕ) (i : Fin (n - 1)) (f : MvPolynomial (Fin n) ℤ) :
    toLP n (piHat i f) = piHatLP i (toLP n f) := by
  simp [piHat, piHatLP_apply, toLP_pi]

/-!
### Lifting operators to `PS n = PowerSeries (LP n)` and defining `opT`, `opTtilde`, `OmegaT`, `pairT`
-/

/-- Apply a `ℤ`-linear map on `LP n` coefficient-wise to `PS n`. -/
def psMapLP {n : ℕ} (L : LP n →ₗ[ℤ] LP n) : PS n →ₗ[ℤ] PS n where
  toFun p := PowerSeries.mk fun d => L (PowerSeries.coeff d p)
  map_add' p q := PowerSeries.ext fun d => by simp
  map_smul' c p := PowerSeries.ext fun d => by
    simp only [PowerSeries.coeff_mk, RingHom.id_apply]
    rw [show PowerSeries.coeff d (c • p) = c • PowerSeries.coeff d p from map_zsmul _ c p]
    rw [show PowerSeries.coeff d (c • PowerSeries.mk fun k => L (PowerSeries.coeff k p)) =
      c • L (PowerSeries.coeff d p) by rw [map_zsmul, PowerSeries.coeff_mk]]
    exact map_zsmul L c (PowerSeries.coeff d p)

lemma psMapLP_coeff {n : ℕ} (L : LP n →ₗ[ℤ] LP n) (p : PS n) (d : ℕ) :
    PowerSeries.coeff d (psMapLP L p) = L (PowerSeries.coeff d p) := by
  simp [psMapLP]

lemma psMapLP_C {n : ℕ} (L : LP n →ₗ[ℤ] LP n) (f : LP n) :
    psMapLP L (PowerSeries.C f) = PowerSeries.C (L f) :=
  PowerSeries.ext fun d => by rw [psMapLP_coeff]; cases d <;> simp

lemma psMapLP_X_mul {n : ℕ} (L : LP n →ₗ[ℤ] LP n) (p : PS n) :
    psMapLP L (PowerSeries.X * p) = PowerSeries.X * psMapLP L p :=
  PowerSeries.ext fun d => by
    rw [psMapLP_coeff]; cases d with
    | zero => simp
    | succ d => simp [PowerSeries.coeff_succ_X_mul, psMapLP_coeff]

lemma psMapLP_comp {n : ℕ} (L₁ L₂ : LP n →ₗ[ℤ] LP n) (p : PS n) :
    psMapLP L₁ (psMapLP L₂ p) = psMapLP (L₁.comp L₂) p :=
  PowerSeries.ext fun d => by simp [psMapLP_coeff]

lemma psMapLP_constantCoeff {n : ℕ} (L : LP n →ₗ[ℤ] LP n) (p : PS n) :
    PowerSeries.constantCoeff (psMapLP L p) = L (PowerSeries.constantCoeff p) := by
  simpa [PowerSeries.coeff_zero_eq_constantCoeff] using psMapLP_coeff L p 0

/-- Embed a scalar power series `c : PowerSeries ℤ` into `PS n`. -/
def psScalar (n : ℕ) : PowerSeries ℤ →+* PS n :=
  PowerSeries.map (Int.castRingHom (LP n))

lemma psScalar_coeff (n : ℕ) (c : PowerSeries ℤ) (d : ℕ) :
    PowerSeries.coeff d (psScalar n c) = (PowerSeries.coeff d c : ℤ) • (1 : LP n) := by
  simp [psScalar, PowerSeries.coeff_map, zsmul_eq_mul]

lemma psMapLP_mul_psScalar {n : ℕ} (L : LP n →ₗ[ℤ] LP n) (c : PowerSeries ℤ) (p : PS n) :
    psMapLP L (psScalar n c * p) = psScalar n c * psMapLP L p :=
  PowerSeries.ext fun d => by
    rw [psMapLP_coeff, PowerSeries.coeff_mul, PowerSeries.coeff_mul, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [psScalar_coeff, smul_mul_assoc, one_mul, smul_mul_assoc, one_mul, map_smul, psMapLP_coeff]

/-- Constant-term extraction `[x^0]` from `PS n` to `PowerSeries ℤ`. -/
def psConstTerm (n : ℕ) : PS n →ₗ[ℤ] PowerSeries ℤ where
  toFun p := PowerSeries.mk fun d => lpCoeff (PowerSeries.coeff d p) 0
  map_add' p q := PowerSeries.ext fun d => by simp [lpCoeff_add]
  map_smul' c p := PowerSeries.ext fun d => by
    simp only [PowerSeries.coeff_mk, RingHom.id_apply]
    have h1 : PowerSeries.coeff d (c • p) = c • PowerSeries.coeff d p := map_zsmul _ c p
    have h2 : PowerSeries.coeff d (c • PowerSeries.mk fun k => lpCoeff (PowerSeries.coeff k p) 0) =
      c * lpCoeff (PowerSeries.coeff d p) 0 := by
      rw [map_zsmul, PowerSeries.coeff_mk, zsmul_eq_mul, Int.cast_id]
    rw [h1, h2, lpCoeff_smul]

lemma psConstTerm_coeff (n : ℕ) (p : PS n) (d : ℕ) :
    PowerSeries.coeff d (psConstTerm n p) = lpCoeff (PowerSeries.coeff d p) 0 := by
  simp [psConstTerm]

lemma psConstTerm_psScalar_mul (n : ℕ) (c : PowerSeries ℤ) (p : PS n) :
    psConstTerm n (psScalar n c * p) = c * psConstTerm n p :=
  PowerSeries.ext fun d => by
    rw [psConstTerm_coeff, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    have hsum : ∀ (s : Finset (ℕ × ℕ)) (f : ℕ × ℕ → LP n),
        lpCoeff (∑ x ∈ s, f x) 0 = ∑ x ∈ s, lpCoeff (f x) 0 := by
      intro s f; induction s using Finset.cons_induction with
      | empty => simp [lpCoeff_zero]
      | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, lpCoeff_add, ih]
    rw [hsum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [psScalar_coeff, smul_mul_assoc, one_mul, lpCoeff_smul, psConstTerm_coeff]

/-- Ring endomorphism `s_i` on `PS n`. -/
def psSwap {n : ℕ} (i : Fin (n - 1)) : PS n →+* PS n :=
  PowerSeries.map (lpSwap i).toRingHom

lemma psSwap_eq_psMapLP {n : ℕ} (i : Fin (n - 1)) (p : PS n) :
    psSwap i p = psMapLP (lpSwap i).toLinearMap p :=
  PowerSeries.ext fun d => by simp [psSwap, psMapLP_coeff]

lemma psSwap_invol {n : ℕ} (i : Fin (n - 1)) (p : PS n) : psSwap i (psSwap i p) = p :=
  PowerSeries.ext fun d => by simp [psSwap, lpSwap_invol]

lemma psSwap_constTerm {n : ℕ} (i : Fin (n - 1)) (p : PS n) :
    psConstTerm n (psSwap i p) = psConstTerm n p :=
  PowerSeries.ext fun d => by simp [psConstTerm_coeff, psSwap, lpSwap_coeff_zero]

lemma psSwap_X {n : ℕ} (i : Fin (n - 1)) : psSwap i PowerSeries.X = PowerSeries.X := by
  simp [psSwap]

lemma psSwap_C {n : ℕ} (i : Fin (n - 1)) (f : LP n) :
    psSwap i (PowerSeries.C f) = PowerSeries.C (lpSwap i f) := by
  simp [psSwap]

/-- Lifted Demazure operators on `PS n`. -/
def psPi {n : ℕ} (i : Fin (n - 1)) : PS n →ₗ[ℤ] PS n := psMapLP (piLP i)
def psPiHat {n : ℕ} (i : Fin (n - 1)) : PS n →ₗ[ℤ] PS n := psMapLP (piHatLP i)

/-- Demazure-Lusztig Hecke operators `T_i` and `Ttilde_i = T_i + (1 - t)` on `PS n`. -/
def opT {n : ℕ} (i : Fin (n - 1)) : PS n →ₗ[ℤ] PS n where
  toFun p := (1 - PowerSeries.X) * psPiHat i p + PowerSeries.X * psSwap i p
  map_add' p q := by simp only [map_add]; ring
  map_smul' c p := by
    simp only [map_smul, RingHom.id_apply]
    change (1 - PowerSeries.X) * (c • psPiHat i p) + PowerSeries.X * psSwap i (c • p) =
      c • ((1 - PowerSeries.X) * psPiHat i p + PowerSeries.X * psSwap i p)
    rw [psSwap_eq_psMapLP, map_smul, ← psSwap_eq_psMapLP, mul_smul_comm, mul_smul_comm, smul_add]

def opTtilde {n : ℕ} (i : Fin (n - 1)) : PS n →ₗ[ℤ] PS n where
  toFun p := (1 - PowerSeries.X) * psPi i p + PowerSeries.X * psSwap i p
  map_add' p q := by simp only [map_add]; ring
  map_smul' c p := by
    simp only [map_smul, RingHom.id_apply]
    change (1 - PowerSeries.X) * (c • psPi i p) + PowerSeries.X * psSwap i (c • p) =
      c • ((1 - PowerSeries.X) * psPi i p + PowerSeries.X * psSwap i p)
    rw [psSwap_eq_psMapLP, map_smul, ← psSwap_eq_psMapLP, mul_smul_comm, mul_smul_comm, smul_add]

lemma opTtilde_eq {n : ℕ} (i : Fin (n - 1)) (p : PS n) :
    opTtilde i p = opT i p + (1 - PowerSeries.X) * p := by
  change (1 - PowerSeries.X) * psPi i p + PowerSeries.X * psSwap i p =
    (1 - PowerSeries.X) * psPiHat i p + PowerSeries.X * psSwap i p + (1 - PowerSeries.X) * p
  have h : psPi i p = psPiHat i p + p := by
    ext d; simp [psPi, psPiHat, psMapLP_coeff, piHatLP_apply]
  rw [h]; ring

lemma opT_psScalar_mul {n : ℕ} (i : Fin (n - 1)) (c : PowerSeries ℤ) (p : PS n) :
    opT i (psScalar n c * p) = psScalar n c * opT i p := by
  change (1 - PowerSeries.X) * psPiHat i (psScalar n c * p) +
    PowerSeries.X * psSwap i (psScalar n c * p) =
    psScalar n c * ((1 - PowerSeries.X) * psPiHat i p + PowerSeries.X * psSwap i p)
  rw [psPiHat, psMapLP_mul_psScalar, psSwap_eq_psMapLP, psMapLP_mul_psScalar, ← psSwap_eq_psMapLP]
  ring

lemma opTtilde_psScalar_mul {n : ℕ} (i : Fin (n - 1)) (c : PowerSeries ℤ) (p : PS n) :
    opTtilde i (psScalar n c * p) = psScalar n c * opTtilde i p := by
  rw [opTtilde_eq, opTtilde_eq, opT_psScalar_mul]; ring

lemma opT_constantCoeff {n : ℕ} (i : Fin (n - 1)) (p : PS n) :
    PowerSeries.constantCoeff (opT i p) = piHatLP i (PowerSeries.constantCoeff p) := by
  change PowerSeries.constantCoeff ((1 - PowerSeries.X) * psPiHat i p + PowerSeries.X * psSwap i p) = _
  simp [psPiHat, psMapLP_constantCoeff]

lemma opTtilde_constantCoeff {n : ℕ} (i : Fin (n - 1)) (p : PS n) :
    PowerSeries.constantCoeff (opTtilde i p) = piLP i (PowerSeries.constantCoeff p) := by
  change PowerSeries.constantCoeff ((1 - PowerSeries.X) * psPi i p + PowerSeries.X * psSwap i p) = _
  simp [psPi, psMapLP_constantCoeff]

lemma opT_of_psSwap_eq {n : ℕ} (i : Fin (n - 1)) {p : PS n} (hp : psSwap i p = p) :
    opT i p = PowerSeries.X * p := by
  have h0 : psPiHat i p = 0 := PowerSeries.ext fun d => by
    simp only [psPiHat, psMapLP_coeff, map_zero]
    apply piHatLP_of_lpSwap_eq i
    have hd := congrArg (PowerSeries.coeff d) hp
    simpa [psSwap] using hd
  change (1 - PowerSeries.X) * psPiHat i p + PowerSeries.X * psSwap i p = _
  rw [h0, hp]; ring

lemma opTtilde_of_psSwap_eq {n : ℕ} (i : Fin (n - 1)) {p : PS n} (hp : psSwap i p = p) :
    opTtilde i p = p := by
  rw [opTtilde_eq, opT_of_psSwap_eq i hp]; ring

/-- Fundamental quadratic Hecke relation: `T_i (Ttilde_i p) = t * p` and `Ttilde_i (T_i p) = t * p`. -/
lemma opT_opTtilde {n : ℕ} (i : Fin (n - 1)) (p : PS n) :
    opT i (opTtilde i p) = PowerSeries.X * p := by
  -- Use pi_i piHat_i = 0, piHat_i pi_i = 0, s_i pi_i = pi_i, pi_i s_i = pi_i - s_i + id?
  -- Wait: check piHat_i (s_i f) = pi_i (s_i f) - s_i f; what is pi_i (s_i f)?
  -- (x_0 - x_1) pi_i (s_i f) = x_0 s_i f - x_1 f = (x_0 - x_1)(s_i f + f - pi_i f)!
  have hpi_swap : ∀ f : LP n, piLP i (lpSwap i f) = lpSwap i f + f - piLP i f := by
    intro f; apply cancel_sub_lpX i
    have h1 := sub_lpX_mul_piLP i (lpSwap i f)
    have h2 := sub_lpX_mul_piLP i f
    rw [lpSwap_invol] at h1
    linear_combination h1 + h2
  have hpiHat_swap : ∀ f : LP n, piHatLP i (lpSwap i f) = f - piLP i f := by
    intro f; rw [piHatLP_apply, hpi_swap]; ring
  have hpsPi_swap : ∀ q : PS n, psPi i (psSwap i q) = psSwap i q + q - psPi i q := fun q =>
    PowerSeries.ext fun d => by simp [psPi, psSwap, psMapLP_coeff, hpi_swap]
  have hpsPiHat_swap : ∀ q : PS n, psPiHat i (psSwap i q) = q - psPi i q := fun q =>
    PowerSeries.ext fun d => by simp [psPiHat, psPi, psSwap, psMapLP_coeff, hpiHat_swap]
  have hpsSwap_pi : ∀ q : PS n, psSwap i (psPi i q) = psPi i q := fun q =>
    PowerSeries.ext fun d => by simp [psPi, psSwap, psMapLP_coeff, lpSwap_piLP]
  have hpsPiHat_pi : ∀ q : PS n, psPiHat i (psPi i q) = 0 := fun q =>
    PowerSeries.ext fun d => by simp [psPiHat, psPi, psMapLP_coeff, piHatLP_piLP]
  change (1 - PowerSeries.X) * psPiHat i ((1 - PowerSeries.X) * psPi i p + PowerSeries.X * psSwap i p) +
    PowerSeries.X * psSwap i ((1 - PowerSeries.X) * psPi i p + PowerSeries.X * psSwap i p) = _
  have hX : ∀ L : LP n →ₗ[ℤ] LP n, ∀ q : PS n, psMapLP L ((1 - PowerSeries.X) * q) = (1 - PowerSeries.X) * psMapLP L q := by
    intro L q; rw [sub_mul, one_mul, map_sub, psMapLP_X_mul]; ring
  rw [map_add, psPiHat, hX, psMapLP_X_mul]
  change (1 - PowerSeries.X) * ((1 - PowerSeries.X) * psPiHat i (psPi i p) + PowerSeries.X * psPiHat i (psSwap i p)) +
    PowerSeries.X * psSwap i ((1 - PowerSeries.X) * psPi i p + PowerSeries.X * psSwap i p) = _
  simp only [map_add, map_mul, map_sub, map_one, psSwap_X, hpsSwap_pi, psSwap_invol,
    hpsPiHat_pi, hpsPiHat_swap]
  ring

lemma opTtilde_opT {n : ℕ} (i : Fin (n - 1)) (p : PS n) :
    opTtilde i (opT i p) = PowerSeries.X * p := by
  have h := opT_opTtilde i p
  rw [opTtilde_eq] at h ⊢
  rw [map_add] at h
  have hX : opT i ((1 - PowerSeries.X) * p) = (1 - PowerSeries.X) * opT i p := by
    have h1 : (1 - PowerSeries.X : PS n) = psScalar n (1 - PowerSeries.X) := by
      simp [psScalar]
    rw [h1, opT_psScalar_mul]
  rw [hX] at h
  linear_combination h

/-- `OmegaT` factor `(1 - x_i/x_j) / (1 - t * x_i/x_j)` in `PS n`. -/
def omegaFac {n : ℕ} (i j : Fin n) : PS n :=
  PowerSeries.C (1 - lpRatio i j) * PowerSeries.mk (fun d => lpRatio i j ^ d)

lemma omegaFac_mul_denom {n : ℕ} (i j : Fin n) :
    (1 - PowerSeries.X * PowerSeries.C (lpRatio i j)) * omegaFac i j =
      PowerSeries.C (1 - lpRatio i j) := by
  unfold omegaFac
  rw [← mul_assoc, mul_comm (1 - PowerSeries.X * PowerSeries.C (lpRatio i j)), mul_assoc]
  have hgeo : (1 - PowerSeries.X * PowerSeries.C (lpRatio i j)) *
      PowerSeries.mk (fun d => lpRatio i j ^ d) = 1 :=
    PowerSeries.ext fun d => by
      cases d with
      | zero => simp
      | succ d =>
        rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_succ_X_mul]
        simp [pow_succ']
  rw [hgeo, mul_one]

/-- Key algebraic identity for self-adjointness of `opT`:
`(1 - x_i/x_{i+1}) * T_i(p) = (1 - t * x_i/x_{i+1}) * s_i(p) - (1 - t) * p`. -/
lemma one_sub_ratio_mul_opT {n : ℕ} (i : Fin (n - 1)) (p : PS n) :
    PowerSeries.C (1 - lpRatio (idx0 i) (idx1 i)) * opT i p =
      (1 - PowerSeries.X * PowerSeries.C (lpRatio (idx0 i) (idx1 i))) * psSwap i p -
        (1 - PowerSeries.X) * p := by
  have hbase : ∀ f : LP n, (1 - lpRatio (idx0 i) (idx1 i)) * piHatLP i f = lpSwap i f - f := by
    intro f
    have h1 := sub_lpX_mul_piHatLP i f
    have h2 : lpXInv (idx1 i) * (lpX (idx0 i) - lpX (idx1 i)) = lpRatio (idx0 i) (idx1 i) - 1 := by
      rw [mul_sub, lpXInv_mul_lpX, lpXInv, lpX, lpMonom_mul, lpRatio]
      congr 1; congr 1; abel
    have h3 : lpXInv (idx1 i) * lpX (idx1 i) = 1 := lpXInv_mul_lpX (idx1 i)
    have h4 := congrArg (lpXInv (idx1 i) * ·) h1
    linear_combination -h4 + piHatLP i f * h2 - (f - lpSwap i f) * h3
  have hps : PowerSeries.C (1 - lpRatio (idx0 i) (idx1 i)) * psPiHat i p = psSwap i p - p :=
    PowerSeries.ext fun d => by
      rw [PowerSeries.coeff_C_mul, psPiHat, psMapLP_coeff, map_sub, psSwap, PowerSeries.coeff_map]
      exact hbase (PowerSeries.coeff d p)
  change PowerSeries.C (1 - lpRatio (idx0 i) (idx1 i)) *
      ((1 - PowerSeries.X) * psPiHat i p + PowerSeries.X * psSwap i p) = _
  have hC : PowerSeries.C (1 - lpRatio (idx0 i) (idx1 i)) = 1 - PowerSeries.C (lpRatio (idx0 i) (idx1 i)) := by
    rw [map_sub, map_one]
  linear_combination (1 - PowerSeries.X) * hps + PowerSeries.X * psSwap i p * hC

/-- Full `OmegaT n = prod_{i < j} omegaFac i j` in `PS n`. -/
def omegaPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)

def omegaT (n : ℕ) : PS n :=
  ∏ p ∈ omegaPairs n, omegaFac p.1 p.2

/-- Constant-term inner product `<f, g>_t = [x^0](f * g * omegaT n)` in `PowerSeries ℤ`. -/
def pairT (n : ℕ) (f g : PS n) : PowerSeries ℤ :=
  psConstTerm n (f * g * omegaT n)

lemma pairT_comm (n : ℕ) (f g : PS n) : pairT n f g = pairT n g f := by
  simp [pairT, mul_comm]

lemma pairT_add_left (n : ℕ) (f₁ f₂ g : PS n) :
    pairT n (f₁ + f₂) g = pairT n f₁ g + pairT n f₂ g := by
  simp [pairT, add_mul]

lemma pairT_add_right (n : ℕ) (f g₁ g₂ : PS n) :
    pairT n f (g₁ + g₂) = pairT n f g₁ + pairT n f g₂ := by
  simp [pairT, mul_add, add_mul]

lemma pairT_psScalar_mul_left (n : ℕ) (c : PowerSeries ℤ) (f g : PS n) :
    pairT n (psScalar n c * f) g = c * pairT n f g := by
  simp [pairT, mul_assoc, psConstTerm_psScalar_mul]

lemma pairT_psScalar_mul_right (n : ℕ) (c : PowerSeries ℤ) (f g : PS n) :
    pairT n f (psScalar n c * g) = c * pairT n f g := by
  rw [pairT_comm, pairT_psScalar_mul_left, pairT_comm]

/-- Self-adjointness of `opT i` under `pairT n` (6-line proof via `omegaFac`). -/
lemma pairT_opT_selfAdj {n : ℕ} (i : Fin (n - 1)) (f g : PS n) :
    pairT n (opT i f) g = pairT n f (opT i g) := by
  set p0 : Fin n × Fin n := (idx0 i, idx1 i)
  have hp0 : p0 ∈ omegaPairs n := by
    simp only [omegaPairs, Finset.mem_filter, Finset.mem_univ, true_and, p0, idx0, idx1]
    exact Nat.lt_succ_self i.val
  set rest := (omegaPairs n).erase p0
  set OmRest : PS n := ∏ p ∈ rest, omegaFac p.1 p.2
  have hOm : omegaT n = omegaFac (idx0 i) (idx1 i) * OmRest := by
    rw [omegaT, ← Finset.mul_prod_erase _ _ hp0]
  -- Show psSwap i OmRest = OmRest!
  have hswap_rest : psSwap i OmRest = OmRest := by
    rw [map_prod]
    let swapPair : Fin n × Fin n → Fin n × Fin n := fun p => (swapVar i p.1, swapVar i p.2)
    refine Finset.prod_bij (fun p _ => swapPair p) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [rest, Finset.mem_erase, omegaPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rcases hp with ⟨hne, hlt⟩
      have hne' : swapPair p ≠ p0 := by
        intro heq; apply hne
        have h1 : swapVar i p.1 = idx0 i := congrArg Prod.fst heq
        have h2 : swapVar i p.2 = idx1 i := congrArg Prod.snd heq
        have h1' : p.1 = idx1 i := by rw [← swapVar_invol i p.1, h1, swapVar_idx0]
        have h2' : p.2 = idx0 i := by rw [← swapVar_invol i p.2, h2, swapVar_idx1]
        have : (idx1 i).val < (idx0 i).val := by rw [← h1', ← h2']; exact hlt
        simp [idx0, idx1] at this
      refine ⟨hne', ?_⟩
      change (swapVar i p.1).val < (swapVar i p.2).val
      have hlt' : p.1.val < p.2.val := hlt
      have hne_p0 : ¬ (p.1.val = i.val ∧ p.2.val = i.val + 1) := by
        rintro ⟨ha, hb⟩; apply hne; ext <;> simp [p0, idx0, idx1, ha, hb]
      simp only [swapVar]; split_ifs <;> simp_all <;> omega
    · intro p₁ _ p₂ _ heq
      apply Prod.ext
      · have h := congrArg (swapVar i ∘ Prod.fst) heq; simpa [swapPair, swapVar_invol] using h
      · have h := congrArg (swapVar i ∘ Prod.snd) heq; simpa [swapPair, swapVar_invol] using h
    · intro p hp
      refine ⟨swapPair p, ?_, by ext <;> simp [swapPair, swapVar_invol]⟩
      simp only [rest, Finset.mem_erase, omegaPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rcases hp with ⟨hne, hlt⟩
      refine ⟨?_, ?_⟩
      · intro heq; apply hne
        have h1 : p.1 = idx1 i := by
          have ha : swapVar i p.1 = idx0 i := congrArg Prod.fst heq
          rw [← swapVar_invol i p.1, ha, swapVar_idx0]
        have h2 : p.2 = idx0 i := by
          have hb : swapVar i p.2 = idx1 i := congrArg Prod.snd heq
          rw [← swapVar_invol i p.2, hb, swapVar_idx1]
        have : (idx1 i).val < (idx0 i).val := by rw [← h1, ← h2]; exact hlt
        simp [idx0, idx1] at this
      · change (swapVar i p.1).val < (swapVar i p.2).val
        have hlt' : p.1.val < p.2.val := hlt
        have hne_p0 : ¬ (p.1.val = i.val ∧ p.2.val = i.val + 1) := by
          rintro ⟨ha, hb⟩; apply hne; ext <;> simp [p0, idx0, idx1, ha, hb]
        simp only [swapVar]; split_ifs <;> simp_all <;> omega
    · intro p _
      have hrat : lpSwap i (lpRatio p.1 p.2) = lpRatio (swapVar i p.1) (swapVar i p.2) := by
        simp only [lpRatio, lpMonom, lpSwap_single]
        congr 1; ext k; simp only [swapExp_apply, Pi.sub_apply, unitExp, Pi.single_apply]
        have h1 : (swapVar i k = p.1) ↔ (k = swapVar i p.1) :=
          ⟨fun h => by rw [← swapVar_invol i k, h], fun h => by rw [h, swapVar_invol]⟩
        have h2 : (swapVar i k = p.2) ↔ (k = swapVar i p.2) :=
          ⟨fun h => by rw [← swapVar_invol i k, h], fun h => by rw [h, swapVar_invol]⟩
        simp [h1, h2]
      unfold omegaFac
      rw [map_mul, psSwap_C, map_sub, map_one, hrat]
      congr 1; exact PowerSeries.ext fun d => by simp [psSwap, map_pow, hrat, swapPair]
  -- Now simplify opT i f * omegaFac (idx0 i) (idx1 i)!
  set geom : PS n := PowerSeries.mk (fun d => lpRatio (idx0 i) (idx1 i) ^ d)
  have hgeo_id : ∀ h : PS n, opT i h * omegaFac (idx0 i) (idx1 i) =
      psSwap i h - (1 - PowerSeries.X) * geom * h := by
    intro h
    have hmul : (1 - PowerSeries.X * PowerSeries.C (lpRatio (idx0 i) (idx1 i))) * geom = 1 :=
      PowerSeries.ext fun d => by
        cases d with
        | zero => simp [geom]
        | succ d =>
          rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_succ_X_mul]
          simp [geom, pow_succ']
    have h1 := one_sub_ratio_mul_opT i h
    have h2 : opT i h * omegaFac (idx0 i) (idx1 i) =
        (PowerSeries.C (1 - lpRatio (idx0 i) (idx1 i)) * opT i h) * geom := by
      unfold omegaFac; ring
    rw [h2, h1]
    linear_combination psSwap i h * hmul
  -- Evaluate both sides!
  unfold pairT
  rw [hOm]
  have hL : opT i f * g * (omegaFac (idx0 i) (idx1 i) * OmRest) =
      psSwap i f * g * OmRest - (1 - PowerSeries.X) * geom * f * g * OmRest := by
    have hf := hgeo_id f; linear_combination g * OmRest * hf
  have hR : f * opT i g * (omegaFac (idx0 i) (idx1 i) * OmRest) =
      f * psSwap i g * OmRest - (1 - PowerSeries.X) * geom * f * g * OmRest := by
    have hg := hgeo_id g; linear_combination f * OmRest * hg
  rw [hL, hR, map_sub, map_sub]
  congr 1
  have hsym : psSwap i (psSwap i f * g * OmRest) = f * psSwap i g * OmRest := by
    simp only [map_mul, psSwap_invol, hswap_rest]
  rw [← hsym, psSwap_constTerm]

lemma pairT_opTtilde_selfAdj {n : ℕ} (i : Fin (n - 1)) (f g : PS n) :
    pairT n (opTtilde i f) g = pairT n f (opTtilde i g) := by
  rw [opTtilde_eq, opTtilde_eq, pairT_add_left, pairT_add_right, pairT_opT_selfAdj]
  congr 1
  have h1 : (1 - PowerSeries.X : PS n) = psScalar n (1 - PowerSeries.X) := by simp [psScalar]
  rw [h1, pairT_psScalar_mul_left, pairT_psScalar_mul_right]

/-- `Delta n = prod_{i < j} (1 - x_i / x_j)` in `LP n`, the `t = 0` specialization of `omegaT n`. -/
def deltaLP (n : ℕ) : LP n :=
  ∏ p ∈ omegaPairs n, (1 - lpRatio p.1 p.2)

lemma omegaT_constantCoeff (n : ℕ) :
    PowerSeries.constantCoeff (omegaT n) = deltaLP n := by
  unfold omegaT deltaLP
  rw [map_prod]
  refine Finset.prod_congr rfl fun p _ => ?_
  simp [omegaFac]

/-- `t = 0` pairing `pair0 n f g = [x^0](f * g * Delta n)`. -/
def pair0 (n : ℕ) (f g : LP n) : ℤ :=
  lpCoeff (f * g * deltaLP n) 0

lemma pairT_constantCoeff (n : ℕ) (f g : PS n) :
    PowerSeries.constantCoeff (pairT n f g) =
      pair0 n (PowerSeries.constantCoeff f) (PowerSeries.constantCoeff g) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, pairT, psConstTerm_coeff,
    PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_mul, omegaT_constantCoeff]
  rfl

/-!
## Section 2: Hecke braid relations, nonsymmetric Hall-Littlewood polynomials `E_id` / `E_w0`, and duality
-/

lemma lpSwap_piLP_comm_lt {n : ℕ} {i j : Fin (n - 1)} (h : i.val + 1 < j.val) (f : LP n) :
    lpSwap i (piLP j f) = piLP j (lpSwap i f) := by
  apply cancel_sub_lpX j
  have hi0_j0 : idx0 j ≠ idx0 i := fun e => by have := congrArg Fin.val e; simp [idx0] at this; omega
  have hi1_j0 : idx0 j ≠ idx1 i := fun e => by have := congrArg Fin.val e; simp [idx0, idx1] at this; omega
  have hi0_j1 : idx1 j ≠ idx0 i := fun e => by have := congrArg Fin.val e; simp [idx0, idx1] at this; omega
  have hi1_j1 : idx1 j ≠ idx1 i := fun e => by have := congrArg Fin.val e; simp [idx1] at this; omega
  have h1 := congrArg (lpSwap i) (sub_lpX_mul_piLP j f)
  simp only [map_mul, map_sub,
    lpSwap_lpX_other i (idx0 j) hi0_j0 hi1_j0,
    lpSwap_lpX_other i (idx1 j) hi0_j1 hi1_j1,
    lpSwap_comm h] at h1
  rw [h1, sub_lpX_mul_piLP]

lemma lpSwap_piLP_comm_gt {n : ℕ} {i j : Fin (n - 1)} (h : i.val + 1 < j.val) (f : LP n) :
    lpSwap j (piLP i f) = piLP i (lpSwap j f) := by
  apply cancel_sub_lpX i
  have hi0_j0 : idx0 i ≠ idx0 j := fun e => by have := congrArg Fin.val e; simp [idx0] at this; omega
  have hi0_j1 : idx0 i ≠ idx1 j := fun e => by have := congrArg Fin.val e; simp [idx0, idx1] at this; omega
  have hi1_j0 : idx1 i ≠ idx0 j := fun e => by have := congrArg Fin.val e; simp [idx0, idx1] at this; omega
  have hi1_j1 : idx1 i ≠ idx1 j := fun e => by have := congrArg Fin.val e; simp [idx1] at this; omega
  have h1 := congrArg (lpSwap j) (sub_lpX_mul_piLP i f)
  simp only [map_mul, map_sub,
    lpSwap_lpX_other j (idx0 i) hi0_j0 hi0_j1,
    lpSwap_lpX_other j (idx1 i) hi1_j0 hi1_j1,
    ← lpSwap_comm h] at h1
  rw [h1, sub_lpX_mul_piLP]

lemma psSwap_comm {n : ℕ} {i j : Fin (n - 1)} (h : i.val + 1 < j.val) (p : PS n) :
    psSwap i (psSwap j p) = psSwap j (psSwap i p) :=
  PowerSeries.ext fun d => by simp [psSwap, lpSwap_comm h]

lemma psPi_comm {n : ℕ} {i j : Fin (n - 1)} (h : i.val + 1 < j.val) (p : PS n) :
    psPi i (psPi j p) = psPi j (psPi i p) :=
  PowerSeries.ext fun d => by simp [psPi, psMapLP_coeff, piLP_comm h]

lemma psSwap_psPi_comm_lt {n : ℕ} {i j : Fin (n - 1)} (h : i.val + 1 < j.val) (p : PS n) :
    psSwap i (psPi j p) = psPi j (psSwap i p) :=
  PowerSeries.ext fun d => by simp [psSwap, psPi, psMapLP_coeff, lpSwap_piLP_comm_lt h]

lemma psSwap_psPi_comm_gt {n : ℕ} {i j : Fin (n - 1)} (h : i.val + 1 < j.val) (p : PS n) :
    psSwap j (psPi i p) = psPi i (psSwap j p) :=
  PowerSeries.ext fun d => by simp [psSwap, psPi, psMapLP_coeff, lpSwap_piLP_comm_gt h]

lemma psPi_one_sub_X_mul {n : ℕ} (i : Fin (n - 1)) (p : PS n) :
    psPi i ((1 - PowerSeries.X) * p) = (1 - PowerSeries.X) * psPi i p := by
  have h : (1 - PowerSeries.X : PS n) = psScalar n (1 - PowerSeries.X) := by simp [psScalar]
  rw [h, psPi, psMapLP_mul_psScalar]

lemma psPi_X_mul {n : ℕ} (i : Fin (n - 1)) (p : PS n) :
    psPi i (PowerSeries.X * p) = PowerSeries.X * psPi i p :=
  psMapLP_X_mul (piLP i) p

lemma opTtilde_X_mul {n : ℕ} (i : Fin (n - 1)) (p : PS n) :
    opTtilde i (PowerSeries.X * p) = PowerSeries.X * opTtilde i p := by
  have h : (PowerSeries.X : PS n) = psScalar n PowerSeries.X := by simp [psScalar]
  rw [h, opTtilde_psScalar_mul]

lemma opT_X_mul {n : ℕ} (i : Fin (n - 1)) (p : PS n) :
    opT i (PowerSeries.X * p) = PowerSeries.X * opT i p := by
  have h : (PowerSeries.X : PS n) = psScalar n PowerSeries.X := by simp [psScalar]
  rw [h, opT_psScalar_mul]

lemma opTtilde_one_sub_X_mul {n : ℕ} (i : Fin (n - 1)) (p : PS n) :
    opTtilde i ((1 - PowerSeries.X) * p) = (1 - PowerSeries.X) * opTtilde i p := by
  have h : (1 - PowerSeries.X : PS n) = psScalar n (1 - PowerSeries.X) := by simp [psScalar]
  rw [h, opTtilde_psScalar_mul]

lemma opT_one_sub_X_mul {n : ℕ} (i : Fin (n - 1)) (p : PS n) :
    opT i ((1 - PowerSeries.X) * p) = (1 - PowerSeries.X) * opT i p := by
  have h : (1 - PowerSeries.X : PS n) = psScalar n (1 - PowerSeries.X) := by simp [psScalar]
  rw [h, opT_psScalar_mul]

lemma opTtilde_sq {n : ℕ} (i : Fin (n - 1)) (p : PS n) :
    opTtilde i (opTtilde i p) = (1 - PowerSeries.X) * opTtilde i p + PowerSeries.X * p := by
  have h := opTtilde_opT i p
  have h2 : opT i p = opTtilde i p - (1 - PowerSeries.X) * p := by
    linear_combination -(opTtilde_eq i p)
  rw [h2, map_sub, opTtilde_one_sub_X_mul] at h
  linear_combination h

lemma opTtilde_comm {n : ℕ} {i j : Fin (n - 1)} (h : i.val + 1 < j.val) (p : PS n) :
    opTtilde i (opTtilde j p) = opTtilde j (opTtilde i p) := by
  change (1 - PowerSeries.X) * psPi i ((1 - PowerSeries.X) * psPi j p + PowerSeries.X * psSwap j p) +
      PowerSeries.X * psSwap i ((1 - PowerSeries.X) * psPi j p + PowerSeries.X * psSwap j p) =
    (1 - PowerSeries.X) * psPi j ((1 - PowerSeries.X) * psPi i p + PowerSeries.X * psSwap i p) +
      PowerSeries.X * psSwap j ((1 - PowerSeries.X) * psPi i p + PowerSeries.X * psSwap i p)
  simp only [map_add, map_mul, map_sub, map_one, psPi_one_sub_X_mul, psPi_X_mul, psSwap_X,
    psPi_comm h, psSwap_comm h, psSwap_psPi_comm_lt h, psSwap_psPi_comm_gt h]
  ring

lemma opT_comm {n : ℕ} {i j : Fin (n - 1)} (h : i.val + 1 < j.val) (p : PS n) :
    opT i (opT j p) = opT j (opT i p) := by
  have hi : ∀ q, opT i q = opTtilde i q - (1 - PowerSeries.X) * q := fun q => by
    linear_combination -(opTtilde_eq i q)
  have hj : ∀ q, opT j q = opTtilde j q - (1 - PowerSeries.X) * q := fun q => by
    linear_combination -(opTtilde_eq j q)
  rw [hi, hj, hj, hi, map_sub, map_sub, opTtilde_one_sub_X_mul, opTtilde_one_sub_X_mul,
    opTtilde_comm h]
  ring

/-- Helper lemmas for mixed braid identities of `piLP` and `lpSwap` when `j = i + 1`. -/
lemma piLP_lpSwap_lpSwap {n : ℕ} {i j : Fin (n - 1)} (h : j.val = i.val + 1) (f : LP n) :
    piLP i (lpSwap j (lpSwap i f)) = lpSwap j (lpSwap i (piLP j f)) := by
  have hj0 : idx0 j = idx1 i := Fin.ext (by simp [idx0, idx1, h])
  have hi2 : idx1 j ≠ idx0 i := fun e => by have := congrArg Fin.val e; simp [idx0, idx1] at this; omega
  have hi2' : idx1 j ≠ idx1 i := fun e => by have := congrArg Fin.val e; simp [idx1] at this; omega
  have hj_x0 : lpSwap j (lpX (idx0 i)) = lpX (idx0 i) := by
    apply lpSwap_lpX_other j (idx0 i)
    · rw [hj0]; exact idx0_ne_idx1 i
    · exact hi2.symm
  apply cancel_sub_lpX i
  rw [sub_lpX_mul_piLP, lpSwap_braid h]
  have h1 := congrArg (fun g => lpSwap j (lpSwap i g)) (sub_lpX_mul_piLP j f)
  simp only [map_mul, map_sub] at h1
  rw [hj0, lpSwap_lpX_idx1, hj_x0, lpSwap_lpX_other i (idx1 j) hi2 hi2', lpSwap_lpX_idx1, hj0] at h1
  exact h1.symm

lemma lpSwap_lpSwap_piLP {n : ℕ} {i j : Fin (n - 1)} (h : j.val = i.val + 1) (f : LP n) :
    lpSwap i (lpSwap j (piLP i f)) = piLP j (lpSwap i (lpSwap j f)) := by
  have hj0 : idx0 j = idx1 i := Fin.ext (by simp [idx0, idx1, h])
  have hi2 : idx1 j ≠ idx0 i := fun e => by have := congrArg Fin.val e; simp [idx0, idx1] at this; omega
  have hi2' : idx1 j ≠ idx1 i := fun e => by have := congrArg Fin.val e; simp [idx1] at this; omega
  have hj_x0 : lpSwap j (lpX (idx0 i)) = lpX (idx0 i) := by
    apply lpSwap_lpX_other j (idx0 i)
    · rw [hj0]; exact idx0_ne_idx1 i
    · exact hi2.symm
  apply cancel_sub_lpX j
  rw [sub_lpX_mul_piLP, ← lpSwap_braid h]
  have h1 := congrArg (fun g => lpSwap i (lpSwap j g)) (sub_lpX_mul_piLP i f)
  simp only [map_mul, map_sub, hj_x0, lpSwap_lpX_idx0, ← hj0,
    lpSwap_lpX_other i (idx1 j) hi2 hi2'] at h1
  exact h1

lemma lpSwap_piLP_lpSwap {n : ℕ} {i j : Fin (n - 1)} (h : j.val = i.val + 1) (f : LP n) :
    lpSwap i (piLP j (lpSwap i f)) = lpSwap j (piLP i (lpSwap j f)) := by
  have hj0 : idx0 j = idx1 i := Fin.ext (by simp [idx0, idx1, h])
  have hi2 : idx1 j ≠ idx0 i := fun e => by have := congrArg Fin.val e; simp [idx0, idx1] at this; omega
  have hi2' : idx1 j ≠ idx1 i := fun e => by have := congrArg Fin.val e; simp [idx1] at this; omega
  have hj_x0 : lpSwap j (lpX (idx0 i)) = lpX (idx0 i) := by
    apply lpSwap_lpX_other j (idx0 i)
    · rw [hj0]; exact idx0_ne_idx1 i
    · exact hi2.symm
  have cancel_x02 : ∀ g : LP n, (lpX (idx0 i) - lpX (idx1 j)) * g = 0 → g = 0 := by
    intro g hg
    have h1 := congrArg (lpSwap j) hg
    simp only [map_mul, map_sub, map_zero, hj_x0, lpSwap_lpX_idx1, hj0] at h1
    have h2 := mul_sub_lpX_eq_zero i (lpSwap j g) h1
    have h3 := congrArg (lpSwap j) h2
    rw [lpSwap_invol, map_zero] at h3; exact h3
  apply sub_eq_zero.mp; apply cancel_x02
  rw [mul_sub]
  have h1 := congrArg (lpSwap i) (sub_lpX_mul_piLP j (lpSwap i f))
  simp only [map_mul, map_sub, hj0, lpSwap_lpX_idx1,
    lpSwap_lpX_other i (idx1 j) hi2 hi2', lpSwap_invol] at h1
  have h2 := congrArg (lpSwap j) (sub_lpX_mul_piLP i (lpSwap j f))
  simp only [map_mul, map_sub, hj_x0, ← hj0, lpSwap_lpX_idx0, lpSwap_invol] at h2
  rw [h1, h2, lpSwap_braid h, sub_self]

lemma piLP_braid_mixed2 {n : ℕ} {i j : Fin (n - 1)} (h : j.val = i.val + 1) (f : LP n) :
    piLP i (piLP j (lpSwap i f)) + piLP i (lpSwap j (piLP i f)) + lpSwap i (piLP j (piLP i f)) =
      piLP j (piLP i (lpSwap j f)) + piLP j (lpSwap i (piLP j f)) + lpSwap j (piLP i (piLP j f)) := by
  set x0 := lpX (idx0 i)
  set x1 := lpX (idx1 i)
  set x2 := lpX (idx1 j)
  have hj0 : idx0 j = idx1 i := Fin.ext (by simp [idx0, idx1, h])
  have hx1 : lpX (idx0 j) = x1 := by rw [hj0]
  have hi2 : idx1 j ≠ idx0 i := fun e => by have := congrArg Fin.val e; simp [idx0, idx1] at this; omega
  have hi2' : idx1 j ≠ idx1 i := fun e => by have := congrArg Fin.val e; simp [idx1] at this; omega
  have hj_x0 : lpSwap j x0 = x0 := by
    apply lpSwap_lpX_other j (idx0 i)
    · rw [hj0]; exact idx0_ne_idx1 i
    · exact hi2.symm
  have hi_x2 : lpSwap i x2 = x2 := lpSwap_lpX_other i (idx1 j) hi2 hi2'
  have hi_x0 : lpSwap i x0 = x1 := lpSwap_lpX_idx0 i
  have hi_x1 : lpSwap i x1 = x0 := lpSwap_lpX_idx1 i
  have hj_x1 : lpSwap j x1 = x2 := by rw [← hx1]; exact lpSwap_lpX_idx0 j
  have hj_x2 : lpSwap j x2 = x1 := by rw [← hx1]; exact lpSwap_lpX_idx1 j
  have cancel_x02 : ∀ g : LP n, (x0 - x2) * g = 0 → g = 0 := by
    intro g hg
    have h1 := congrArg (lpSwap j) hg
    simp only [map_mul, map_sub, map_zero, hj_x0, hj_x2] at h1
    have h2 := mul_sub_lpX_eq_zero i (lpSwap j g) h1
    have h3 := congrArg (lpSwap j) h2
    rw [lpSwap_invol, map_zero] at h3; exact h3
  have cancel_V : ∀ A B : LP n,
      (x0 - x1) * (x1 - x2) * (x0 - x2) * A = (x0 - x1) * (x1 - x2) * (x0 - x2) * B → A = B := by
    intro A B hAB
    have h1 : (x0 - x1) * ((x1 - x2) * (x0 - x2) * (A - B)) = 0 := by linear_combination hAB
    have h2 := mul_sub_lpX_eq_zero i _ h1
    have h3 : (lpX (idx0 j) - lpX (idx1 j)) * ((x0 - x2) * (A - B)) = 0 := by
      rw [hx1]; linear_combination h2
    have h4 := mul_sub_lpX_eq_zero j _ h3
    exact sub_eq_zero.mp (cancel_x02 _ h4)
  apply cancel_V
  have hpi_i : ∀ g, (x0 - x1) * piLP i g = x0 * g - x1 * lpSwap i g := sub_lpX_mul_piLP i
  have hpi_j : ∀ g, (x1 - x2) * piLP j g = x1 * g - x2 * lpSwap j g := by
    intro g; rw [← hx1]; exact sub_lpX_mul_piLP j g
  -- L1 = V * pi_i (pi_j (s_i f))
  have a1 := hpi_i (piLP j (lpSwap i f))
  have a2 := hpi_j (lpSwap i f)
  have a3 := congrArg (lpSwap i) a2
  simp only [map_mul, map_sub, hi_x1, hi_x2, lpSwap_invol] at a3
  have hL1 : (x0 - x1) * (x1 - x2) * (x0 - x2) * piLP i (piLP j (lpSwap i f)) =
      x0 * (x0 - x2) * (x1 * lpSwap i f - x2 * lpSwap j (lpSwap i f)) -
      x1 * (x1 - x2) * (x0 * f - x2 * lpSwap i (lpSwap j (lpSwap i f))) := by
    linear_combination (x1 - x2) * (x0 - x2) * a1 + x0 * (x0 - x2) * a2 - x1 * (x1 - x2) * a3
  -- L2 = V * pi_i (s_j (pi_i f))
  have b1 := hpi_i (lpSwap j (piLP i f))
  have b2 := congrArg (lpSwap j) (hpi_i f)
  simp only [map_mul, map_sub, hj_x0, hj_x1] at b2
  have b3 := congrArg (lpSwap i) b2
  simp only [map_mul, map_sub, hi_x0, hi_x2] at b3
  have hL2 : (x0 - x1) * (x1 - x2) * (x0 - x2) * piLP i (lpSwap j (piLP i f)) =
      x0 * (x1 - x2) * (x0 * lpSwap j f - x2 * lpSwap j (lpSwap i f)) -
      x1 * (x0 - x2) * (x1 * lpSwap i (lpSwap j f) - x2 * lpSwap i (lpSwap j (lpSwap i f))) := by
    linear_combination (x1 - x2) * (x0 - x2) * b1 + x0 * (x1 - x2) * b2 - x1 * (x0 - x2) * b3
  -- L3 = V * s_i (pi_j (pi_i f))
  have c1 := congrArg (lpSwap i) (hpi_j (piLP i f))
  simp only [map_mul, map_sub, hi_x1, hi_x2, lpSwap_piLP] at c1
  have c2 := hpi_i f
  have hL3 : (x0 - x1) * (x1 - x2) * (x0 - x2) * lpSwap i (piLP j (piLP i f)) =
      x0 * (x1 - x2) * (x0 * f - x1 * lpSwap i f) -
      x2 * (x0 - x1) * (x1 * lpSwap i (lpSwap j f) - x2 * lpSwap i (lpSwap j (lpSwap i f))) := by
    linear_combination (x0 - x1) * (x1 - x2) * c1 + x0 * (x1 - x2) * c2 - x2 * (x0 - x1) * b3
  -- R1 = V * pi_j (pi_i (s_j f))
  have d1 := hpi_j (piLP i (lpSwap j f))
  have d2 := hpi_i (lpSwap j f)
  have d3 := congrArg (lpSwap j) d2
  simp only [map_mul, map_sub, hj_x0, hj_x1, lpSwap_invol] at d3
  have hR1 : (x0 - x1) * (x1 - x2) * (x0 - x2) * piLP j (piLP i (lpSwap j f)) =
      x1 * (x0 - x2) * (x0 * lpSwap j f - x1 * lpSwap i (lpSwap j f)) -
      x2 * (x0 - x1) * (x0 * f - x2 * lpSwap j (lpSwap i (lpSwap j f))) := by
    linear_combination (x0 - x1) * (x0 - x2) * d1 + x1 * (x0 - x2) * d2 - x2 * (x0 - x1) * d3
  -- R2 = V * pi_j (s_i (pi_j f))
  have e1 := hpi_j (lpSwap i (piLP j f))
  have e2 := congrArg (lpSwap i) (hpi_j f)
  simp only [map_mul, map_sub, hi_x1, hi_x2] at e2
  have e3 := congrArg (lpSwap j) e2
  simp only [map_mul, map_sub, hj_x0, hj_x2] at e3
  have hR2 : (x0 - x1) * (x1 - x2) * (x0 - x2) * piLP j (lpSwap i (piLP j f)) =
      x1 * (x0 - x1) * (x0 * lpSwap i f - x2 * lpSwap i (lpSwap j f)) -
      x2 * (x0 - x2) * (x0 * lpSwap j (lpSwap i f) - x1 * lpSwap j (lpSwap i (lpSwap j f))) := by
    linear_combination (x0 - x1) * (x0 - x2) * e1 + x1 * (x0 - x1) * e2 - x2 * (x0 - x2) * e3
  -- R3 = V * s_j (pi_i (pi_j f))
  have g1 := congrArg (lpSwap j) (hpi_i (piLP j f))
  simp only [map_mul, map_sub, hj_x0, hj_x1, lpSwap_piLP] at g1
  have g2 := hpi_j f
  have hR3 : (x0 - x1) * (x1 - x2) * (x0 - x2) * lpSwap j (piLP i (piLP j f)) =
      x0 * (x0 - x1) * (x1 * f - x2 * lpSwap j f) -
      x2 * (x1 - x2) * (x0 * lpSwap j (lpSwap i f) - x1 * lpSwap j (lpSwap i (lpSwap j f))) := by
    linear_combination (x0 - x1) * (x1 - x2) * g1 + x0 * (x0 - x1) * g2 - x2 * (x1 - x2) * e3
  rw [mul_add, mul_add, mul_add, mul_add, hL1, hL2, hL3, hR1, hR2, hR3, lpSwap_braid h]
  ring

lemma opTtilde_braid {n : ℕ} {i j : Fin (n - 1)} (h : j.val = i.val + 1) (p : PS n) :
    opTtilde i (opTtilde j (opTtilde i p)) = opTtilde j (opTtilde i (opTtilde j p)) := by
  have h3 : psPi i (psPi j (psPi i p)) = psPi j (psPi i (psPi j p)) :=
    PowerSeries.ext fun d => by simp [psPi, psMapLP_coeff, piLP_braid h]
  have hs3 : psSwap i (psSwap j (psSwap i p)) = psSwap j (psSwap i (psSwap j p)) :=
    PowerSeries.ext fun d => by simp [psSwap, lpSwap_braid h]
  have hm1a : psPi i (psSwap j (psSwap i p)) = psSwap j (psSwap i (psPi j p)) :=
    PowerSeries.ext fun d => by simp [psPi, psSwap, psMapLP_coeff, piLP_lpSwap_lpSwap h]
  have hm1b : psSwap i (psSwap j (psPi i p)) = psPi j (psSwap i (psSwap j p)) :=
    PowerSeries.ext fun d => by simp [psPi, psSwap, psMapLP_coeff, lpSwap_lpSwap_piLP h]
  have hm1c : psSwap i (psPi j (psSwap i p)) = psSwap j (psPi i (psSwap j p)) :=
    PowerSeries.ext fun d => by simp [psPi, psSwap, psMapLP_coeff, lpSwap_piLP_lpSwap h]
  have hm2 : psPi i (psPi j (psSwap i p)) + psPi i (psSwap j (psPi i p)) + psSwap i (psPi j (psPi i p)) =
      psPi j (psPi i (psSwap j p)) + psPi j (psSwap i (psPi j p)) + psSwap j (psPi i (psPi j p)) :=
    PowerSeries.ext fun d => by simp [psPi, psSwap, psMapLP_coeff, piLP_braid_mixed2 h]
  have expand : ∀ (a b c : Fin (n - 1)),
      opTtilde a (opTtilde b (opTtilde c p)) =
        (1 - PowerSeries.X) ^ 3 * psPi a (psPi b (psPi c p)) +
        (1 - PowerSeries.X) ^ 2 * PowerSeries.X *
          (psPi a (psPi b (psSwap c p)) + psPi a (psSwap b (psPi c p)) + psSwap a (psPi b (psPi c p))) +
        (1 - PowerSeries.X) * PowerSeries.X ^ 2 *
          (psPi a (psSwap b (psSwap c p)) + psSwap a (psPi b (psSwap c p)) + psSwap a (psSwap b (psPi c p))) +
        PowerSeries.X ^ 3 * psSwap a (psSwap b (psSwap c p)) := by
    intro a b c
    change (1 - PowerSeries.X) * psPi a
        ((1 - PowerSeries.X) * psPi b ((1 - PowerSeries.X) * psPi c p + PowerSeries.X * psSwap c p) +
          PowerSeries.X * psSwap b ((1 - PowerSeries.X) * psPi c p + PowerSeries.X * psSwap c p)) +
      PowerSeries.X * psSwap a
        ((1 - PowerSeries.X) * psPi b ((1 - PowerSeries.X) * psPi c p + PowerSeries.X * psSwap c p) +
          PowerSeries.X * psSwap b ((1 - PowerSeries.X) * psPi c p + PowerSeries.X * psSwap c p)) = _
    simp only [map_add, map_mul, map_sub, map_one, psPi_one_sub_X_mul, psPi_X_mul, psSwap_X]
    ring
  rw [expand i j i, expand j i j, h3, hs3, hm1a, hm1b, hm1c, hm2]
  ring

lemma opT_braid {n : ℕ} {i j : Fin (n - 1)} (h : j.val = i.val + 1) (p : PS n) :
    opT i (opT j (opT i p)) = opT j (opT i (opT j p)) := by
  have hsub : ∀ (k : Fin (n - 1)) (q : PS n), opT k q = opTtilde k q - (1 - PowerSeries.X) * q :=
    fun k q => by linear_combination -(opTtilde_eq k q)
  have hexp : ∀ (a b : Fin (n - 1)),
      opT a (opT b (opT a p)) =
        opTtilde a (opTtilde b (opTtilde a p)) -
        (1 - PowerSeries.X) * (opTtilde a (opTtilde b p) + opTtilde b (opTtilde a p)) +
        (1 - PowerSeries.X) ^ 2 * (opTtilde a p + opTtilde b p) -
        (1 - PowerSeries.X) * PowerSeries.X * p - (1 - PowerSeries.X) ^ 3 * p := by
    intro a b
    rw [hsub a, hsub b, hsub a]
    simp only [map_sub, opTtilde_one_sub_X_mul]
    rw [opTtilde_sq a]
    ring
  rw [hexp i j, hexp j i, opTtilde_braid h]
  ring

/-!
### Inversion count on `Exp n` and generic braid-invariant operator families `E_id`, `E_w0`
-/

/-- Number of ascent inversions `{(r, s) | r < s ∧ a r < a s}` in `a : Exp n`. -/
def expInvCount {n : ℕ} (a : Exp n) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ a p.1 < a p.2).card

lemma expInvCount_eq_zero_iff {n : ℕ} (a : Exp n) :
    expInvCount a = 0 ↔ Antitone a := by
  unfold expInvCount
  simp only [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · intro h r s hrs
    rcases lt_or_eq_of_le hrs with hlt | rfl
    · by_contra hgt
      push Not at hgt
      exact h (r, s) ⟨hlt, hgt⟩
    · exact le_rfl
  · intro h p hp
    exact not_lt_of_ge (h (le_of_lt hp.1)) hp.2

/-- Adjacent ascent strictly decreases `expInvCount` by 1. -/
lemma expInvCount_swapExp {n : ℕ} (i : Fin (n - 1)) (a : Exp n)
    (h : a (idx0 i) < a (idx1 i)) :
    expInvCount (swapExp i a) + 1 = expInvCount a := by
  set S₁ := Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ swapExp i a p.1 < swapExp i a p.2
  set S₂ := Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ a p.1 < a p.2
  set p0 : Fin n × Fin n := (idx0 i, idx1 i)
  have hp0 : p0 ∈ S₂ := by
    simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, p0]
    exact ⟨Nat.lt_succ_self i.val, h⟩
  have hcard : S₁.card = (S₂.erase p0).card := by
    refine Finset.card_bij (fun p _ => (swapVar i p.1, swapVar i p.2)) ?_ ?_ ?_
    · intro p hp
      dsimp only [S₁, S₂] at hp ⊢
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      simp only [swapExp_apply] at hp
      rcases hp with ⟨hlt, ha⟩
      have hne_p0 : p ≠ p0 := by
        intro heq; subst heq
        simp only [p0, swapVar_idx0, swapVar_idx1] at ha
        exact not_lt_of_gt h ha
      have hne_swap : (swapVar i p.1, swapVar i p.2) ≠ p0 := by
        intro heq
        have h1 : p.1 = idx1 i := by
          have hf : swapVar i p.1 = idx0 i := congrArg Prod.fst heq
          rw [← swapVar_invol i p.1, hf, swapVar_idx0]
        have h2 : p.2 = idx0 i := by
          have hs : swapVar i p.2 = idx1 i := congrArg Prod.snd heq
          rw [← swapVar_invol i p.2, hs, swapVar_idx1]
        have : (idx1 i).val < (idx0 i).val := by rw [← h1, ← h2]; exact hlt
        simp [idx0, idx1] at this
      refine ⟨hne_swap, ?_, ha⟩
      change (swapVar i p.1).val < (swapVar i p.2).val
      have hlt' : p.1.val < p.2.val := hlt
      have hnp : ¬ (p.1.val = i.val ∧ p.2.val = i.val + 1) := by
        rintro ⟨h1, h2⟩; apply hne_p0; ext <;> simp [p0, idx0, idx1, h1, h2]
      simp only [swapVar_val]; split_ifs <;> omega
    · intro p₁ _ p₂ _ heq
      apply Prod.ext
      · have h1 := congrArg (swapVar i ∘ Prod.fst) heq; simpa [swapVar_invol] using h1
      · have h2 := congrArg (swapVar i ∘ Prod.snd) heq; simpa [swapVar_invol] using h2
    · intro q hq
      refine ⟨(swapVar i q.1, swapVar i q.2), ?_, by ext <;> simp [swapVar_invol]⟩
      dsimp only [S₁, S₂] at hq ⊢
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      simp only [swapExp_apply, swapVar_invol]
      rcases hq with ⟨hne, hlt, ha⟩
      refine ⟨?_, ha⟩
      change (swapVar i q.1).val < (swapVar i q.2).val
      have hlt' : q.1.val < q.2.val := hlt
      have hnp : ¬ (q.1.val = i.val ∧ q.2.val = i.val + 1) := by
        rintro ⟨h1, h2⟩; apply hne; ext <;> simp [p0, idx0, idx1, h1, h2]
      simp only [swapVar_val]; split_ifs <;> omega
  show S₁.card + 1 = S₂.card
  rw [hcard, Finset.card_erase_add_one hp0]

/-- First adjacent ascent in `a : Exp n`, if any. -/
def firstExpAscent {n : ℕ} (a : Exp n) : Option (Fin (n - 1)) :=
  (List.finRange (n - 1)).find? fun i => decide (a (idx0 i) < a (idx1 i))

lemma firstExpAscent_some {n : ℕ} {a : Exp n} {i : Fin (n - 1)}
    (h : firstExpAscent a = some i) : a (idx0 i) < a (idx1 i) := by
  have hm := List.find?_some h
  simpa using hm

lemma firstExpAscent_none {n : ℕ} {a : Exp n} (h : firstExpAscent a = none) :
    Antitone a := by
  have hadj : ∀ i : Fin (n - 1), a (idx1 i) ≤ a (idx0 i) := by
    intro i
    have hmem : i ∈ List.finRange (n - 1) := List.mem_finRange i
    have hf := List.find?_eq_none.mp h i hmem
    simp only [decide_eq_true_eq, not_lt] at hf
    exact hf
  intro r s hrs
  have hstep : ∀ d : ℕ, ∀ (r : Fin n) (hd : r.val + d < n), a ⟨r.val + d, hd⟩ ≤ a r := by
    intro d
    induction d with
    | zero => intro r _; exact le_rfl
    | succ d ih =>
      intro r hd
      have h1 := ih r (by omega)
      have h2 := hadj ⟨r.val + d, by omega⟩
      exact le_trans h2 h1
  have hd : r.val + (s.val - r.val) < n := by omega
  have hs : s = ⟨r.val + (s.val - r.val), hd⟩ := Fin.ext (by dsimp; omega)
  rw [hs]
  exact hstep (s.val - r.val) r hd

lemma firstExpAscent_none_iff {n : ℕ} (a : Exp n) :
    firstExpAscent a = none ↔ Antitone a := by
  constructor
  · exact firstExpAscent_none
  · intro h
    rw [firstExpAscent, List.find?_eq_none]
    intro i _
    simp only [decide_eq_true_eq, not_lt]
    exact h (Nat.le_succ i.val)

/-- Generic braid-family evaluation starting from `base : Exp n → PS n`. -/
def braidEval {n : ℕ} (F : Fin (n - 1) → PS n → PS n) (base : Exp n → PS n) (a : Exp n) : PS n :=
  match _h : firstExpAscent a with
  | none => base a
  | some i => F i (braidEval F base (swapExp i a))
termination_by expInvCount a
decreasing_by
  have hlt := firstExpAscent_some _h
  have := expInvCount_swapExp i a hlt
  omega

lemma braidEval_antitone {n : ℕ} (F : Fin (n - 1) → PS n → PS n) (base : Exp n → PS n)
    {a : Exp n} (ha : Antitone a) : braidEval F base a = base a := by
  rw [braidEval]
  have h : firstExpAscent a = none := (firstExpAscent_none_iff a).mpr ha
  rw [h]

/-- Generic reduced-word independence: for any commuting + braiding operator family `F`,
`braidEval F base a = F i (braidEval F base (swapExp i a))` at EVERY ascent `i` of `a`. -/
lemma braidEval_ascent {n : ℕ} (F : Fin (n - 1) → PS n → PS n) (base : Exp n → PS n)
    (hcomm : ∀ {i j : Fin (n - 1)}, i.val + 1 < j.val → ∀ p, F i (F j p) = F j (F i p))
    (hbraid : ∀ {i j : Fin (n - 1)}, j.val = i.val + 1 → ∀ p, F i (F j (F i p)) = F j (F i (F j p)))
    (a : Exp n) (i : Fin (n - 1)) (hi : a (idx0 i) < a (idx1 i)) :
    braidEval F base a = F i (braidEval F base (swapExp i a)) := by
  suffices H : ∀ m : ℕ, ∀ a : Exp n, expInvCount a ≤ m →
      ∀ i : Fin (n - 1), a (idx0 i) < a (idx1 i) →
        braidEval F base a = F i (braidEval F base (swapExp i a)) from
    H (expInvCount a) a le_rfl i hi
  intro m
  induction m with
  | zero =>
    intro a hm i hi
    have h0 : expInvCount a = 0 := Nat.eq_zero_of_le_zero hm
    have hant := (expInvCount_eq_zero_iff a).mp h0
    exact absurd hi (not_lt_of_ge (hant (Nat.le_succ i.val)))
  | succ m ih =>
    intro a hm i hi
    rw [braidEval]
    cases hj : firstExpAscent a with
    | none =>
      exact absurd hi (not_lt_of_ge ((firstExpAscent_none hj) (Nat.le_succ i.val)))
    | some j =>
      dsimp only
      have hj_lt : a (idx0 j) < a (idx1 j) := firstExpAscent_some hj
      have hcnt_j : expInvCount (swapExp j a) ≤ m := by
        have := expInvCount_swapExp j a hj_lt; omega
      have hcnt_i : expInvCount (swapExp i a) ≤ m := by
        have := expInvCount_swapExp i a hi; omega
      by_cases heq : i = j
      · subst heq; rfl
      · by_cases hlt_far : i.val + 1 < j.val
        · have hi_sj : swapExp j a (idx0 i) < swapExp j a (idx1 i) := by
            have h00 : idx0 i ≠ idx0 j := fun e => by have := congrArg Fin.val e; simp [idx0] at this; omega
            have h01 : idx0 i ≠ idx1 j := fun e => by have := congrArg Fin.val e; simp [idx0, idx1] at this; omega
            have h10 : idx1 i ≠ idx0 j := fun e => by have := congrArg Fin.val e; simp [idx0, idx1] at this; omega
            have h11 : idx1 i ≠ idx1 j := fun e => by have := congrArg Fin.val e; simp [idx1] at this; omega
            simp only [swapExp_apply, swapVar_other j (idx0 i) h00 h01,
              swapVar_other j (idx1 i) h10 h11]; exact hi
          have hj_si : swapExp i a (idx0 j) < swapExp i a (idx1 j) := by
            have h00 : idx0 j ≠ idx0 i := fun e => by have := congrArg Fin.val e; simp [idx0] at this; omega
            have h01 : idx0 j ≠ idx1 i := fun e => by have := congrArg Fin.val e; simp [idx0, idx1] at this; omega
            have h10 : idx1 j ≠ idx0 i := fun e => by have := congrArg Fin.val e; simp [idx0, idx1] at this; omega
            have h11 : idx1 j ≠ idx1 i := fun e => by have := congrArg Fin.val e; simp [idx1] at this; omega
            simp only [swapExp_apply, swapVar_other i (idx0 j) h00 h01,
              swapVar_other i (idx1 j) h10 h11]; exact hj_lt
          rw [ih (swapExp j a) hcnt_j i hi_sj, ih (swapExp i a) hcnt_i j hj_si,
            ← hcomm hlt_far, swapExp_comm hlt_far]
        · by_cases hgt_far : j.val + 1 < i.val
          · have hi_sj : swapExp j a (idx0 i) < swapExp j a (idx1 i) := by
              have h00 : idx0 i ≠ idx0 j := fun e => by have := congrArg Fin.val e; simp [idx0] at this; omega
              have h01 : idx0 i ≠ idx1 j := fun e => by have := congrArg Fin.val e; simp [idx0, idx1] at this; omega
              have h10 : idx1 i ≠ idx0 j := fun e => by have := congrArg Fin.val e; simp [idx0, idx1] at this; omega
              have h11 : idx1 i ≠ idx1 j := fun e => by have := congrArg Fin.val e; simp [idx1] at this; omega
              simp only [swapExp_apply, swapVar_other j (idx0 i) h00 h01,
                swapVar_other j (idx1 i) h10 h11]; exact hi
            have hj_si : swapExp i a (idx0 j) < swapExp i a (idx1 j) := by
              have h00 : idx0 j ≠ idx0 i := fun e => by have := congrArg Fin.val e; simp [idx0] at this; omega
              have h01 : idx0 j ≠ idx1 i := fun e => by have := congrArg Fin.val e; simp [idx0, idx1] at this; omega
              have h10 : idx1 j ≠ idx0 i := fun e => by have := congrArg Fin.val e; simp [idx0, idx1] at this; omega
              have h11 : idx1 j ≠ idx1 i := fun e => by have := congrArg Fin.val e; simp [idx1] at this; omega
              simp only [swapExp_apply, swapVar_other i (idx0 j) h00 h01,
                swapVar_other i (idx1 j) h10 h11]; exact hj_lt
            rw [ih (swapExp j a) hcnt_j i hi_sj, ih (swapExp i a) hcnt_i j hj_si,
              hcomm hgt_far, swapExp_comm hgt_far]
          · -- Adjacent: j = i + 1 or i = j + 1
            have hadj : j.val = i.val + 1 ∨ i.val = j.val + 1 := by
              have hne : i.val ≠ j.val := fun e => heq (Fin.ext e)
              omega
            rcases hadj with hji | hij
            · -- j = i + 1, so a(i) < a(i+1) < a(i+2)
              have hj0 : idx0 j = idx1 i := Fin.ext (by simp [idx0, idx1, hji])
              have h0_ne_j0 : idx0 i ≠ idx0 j := by rw [hj0]; exact idx0_ne_idx1 i
              have h0_ne_j1 : idx0 i ≠ idx1 j := fun e => by have := congrArg Fin.val e; simp [idx0, idx1] at this; omega
              have h2_ne_i0 : idx1 j ≠ idx0 i := h0_ne_j1.symm
              have h2_ne_i1 : idx1 j ≠ idx1 i := fun e => by have := congrArg Fin.val e; simp [idx1] at this; omega
              have huw : a (idx0 i) < a (idx1 j) := lt_trans hi (by rwa [← hj0])
              have h1 : swapExp j a (idx0 i) < swapExp j a (idx1 i) := by
                simp only [swapExp_apply, swapVar_other j (idx0 i) h0_ne_j0 h0_ne_j1,
                  ← hj0, swapVar_idx0]; exact huw
              have h2 : swapExp i a (idx0 j) < swapExp i a (idx1 j) := by
                simp only [swapExp_apply, hj0, swapVar_idx1,
                  swapVar_other i (idx1 j) h2_ne_i0 h2_ne_i1]; exact huw
              have h3 : swapExp i (swapExp j a) (idx0 j) < swapExp i (swapExp j a) (idx1 j) := by
                simp only [swapExp_apply]
                rw [hj0, swapVar_idx1, swapVar_other j (idx0 i) h0_ne_j0 h0_ne_j1,
                  swapVar_other i (idx1 j) h2_ne_i0 h2_ne_i1, swapVar_idx1, hj0]
                exact hi
              have h4 : swapExp j (swapExp i a) (idx0 i) < swapExp j (swapExp i a) (idx1 i) := by
                simp only [swapExp_apply, swapVar_other j (idx0 i) h0_ne_j0 h0_ne_j1,
                  swapVar_idx0, ← hj0, swapVar_idx0,
                  swapVar_other i (idx1 j) h2_ne_i0 h2_ne_i1]; exact hj_lt
              have hc1 : expInvCount (swapExp i (swapExp j a)) ≤ m := by
                have := expInvCount_swapExp i (swapExp j a) h1; omega
              have hc2 : expInvCount (swapExp j (swapExp i a)) ≤ m := by
                have := expInvCount_swapExp j (swapExp i a) h2; omega
              rw [ih (swapExp j a) hcnt_j i h1, ih (swapExp i (swapExp j a)) hc1 j h3,
                ih (swapExp i a) hcnt_i j h2, ih (swapExp j (swapExp i a)) hc2 i h4,
                ← hbraid hji, swapExp_braid hji]
            · -- i = j + 1, symmetric
              have hi0 : idx0 i = idx1 j := Fin.ext (by simp [idx0, idx1, hij])
              have h0_ne_i0 : idx0 j ≠ idx0 i := by rw [hi0]; exact idx0_ne_idx1 j
              have h0_ne_i1 : idx0 j ≠ idx1 i := fun e => by have := congrArg Fin.val e; simp [idx0, idx1] at this; omega
              have h2_ne_j0 : idx1 i ≠ idx0 j := h0_ne_i1.symm
              have h2_ne_j1 : idx1 i ≠ idx1 j := fun e => by have := congrArg Fin.val e; simp [idx1] at this; omega
              have huw : a (idx0 j) < a (idx1 i) := lt_trans hj_lt (by rwa [← hi0])
              have h1 : swapExp i a (idx0 j) < swapExp i a (idx1 j) := by
                simp only [swapExp_apply, swapVar_other i (idx0 j) h0_ne_i0 h0_ne_i1,
                  ← hi0, swapVar_idx0]; exact huw
              have h2 : swapExp j a (idx0 i) < swapExp j a (idx1 i) := by
                simp only [swapExp_apply, hi0, swapVar_idx1,
                  swapVar_other j (idx1 i) h2_ne_j0 h2_ne_j1]; exact huw
              have h3 : swapExp j (swapExp i a) (idx0 i) < swapExp j (swapExp i a) (idx1 i) := by
                simp only [swapExp_apply]
                rw [hi0, swapVar_idx1, swapVar_other i (idx0 j) h0_ne_i0 h0_ne_i1,
                  swapVar_other j (idx1 i) h2_ne_j0 h2_ne_j1, swapVar_idx1, hi0]
                exact hj_lt
              have h4 : swapExp i (swapExp j a) (idx0 j) < swapExp i (swapExp j a) (idx1 j) := by
                simp only [swapExp_apply, swapVar_other i (idx0 j) h0_ne_i0 h0_ne_i1,
                  swapVar_idx0, ← hi0, swapVar_idx0,
                  swapVar_other j (idx1 i) h2_ne_j0 h2_ne_j1]; exact hi
              have hc1 : expInvCount (swapExp j (swapExp i a)) ≤ m := by
                have := expInvCount_swapExp j (swapExp i a) h1; omega
              have hc2 : expInvCount (swapExp i (swapExp j a)) ≤ m := by
                have := expInvCount_swapExp i (swapExp j a) h2; omega
              rw [ih (swapExp j a) hcnt_j i h2, ih (swapExp i (swapExp j a)) hc2 j h4,
                ih (swapExp i a) hcnt_i j h1, ih (swapExp j (swapExp i a)) hc1 i h3,
                hbraid hij, swapExp_braid hij]

/-- Generic eigenvalue lemma when two adjacent entries are equal:
if `F_k (base a) = c * base a` when `a_k = a_{k+1}` and `F` commutes with `c * ·`,
then `F_i (braidEval F base a) = c * braidEval F base a` whenever `a_i = a_{i+1}`. -/
lemma braidEval_eq_eigen {n : ℕ} (F : Fin (n - 1) → PS n → PS n) (base : Exp n → PS n)
    (c : PS n)
    (hcomm : ∀ {i j : Fin (n - 1)}, i.val + 1 < j.val → ∀ p, F i (F j p) = F j (F i p))
    (hbraid : ∀ {i j : Fin (n - 1)}, j.val = i.val + 1 → ∀ p, F i (F j (F i p)) = F j (F i (F j p)))
    (hc : ∀ i p, F i (c * p) = c * F i p)
    (hbase : ∀ (a : Exp n) (i : Fin (n - 1)), Antitone a → a (idx0 i) = a (idx1 i) →
      F i (base a) = c * base a)
    (a : Exp n) (i : Fin (n - 1)) (heq_a : a (idx0 i) = a (idx1 i)) :
    F i (braidEval F base a) = c * braidEval F base a := by
  suffices H : ∀ m : ℕ, ∀ a : Exp n, expInvCount a ≤ m →
      ∀ i : Fin (n - 1), a (idx0 i) = a (idx1 i) →
        F i (braidEval F base a) = c * braidEval F base a from
    H (expInvCount a) a le_rfl i heq_a
  intro m
  induction m with
  | zero =>
    intro a hm i heq_a
    have hant := (expInvCount_eq_zero_iff a).mp (Nat.eq_zero_of_le_zero hm)
    rw [braidEval_antitone F base hant]
    exact hbase a i hant heq_a
  | succ m ih =>
    intro a hm i heq_a
    cases hj : firstExpAscent a with
    | none =>
      have hant := firstExpAscent_none hj
      rw [braidEval_antitone F base hant]
      exact hbase a i hant heq_a
    | some j =>
      have hj_lt : a (idx0 j) < a (idx1 j) := firstExpAscent_some hj
      have hne : i ≠ j := by
        intro h; subst h; exact (ne_of_lt hj_lt) heq_a
      have hstep : braidEval F base a = F j (braidEval F base (swapExp j a)) :=
        braidEval_ascent F base hcomm hbraid a j hj_lt
      have hcnt_j : expInvCount (swapExp j a) ≤ m := by
        have := expInvCount_swapExp j a hj_lt; omega
      by_cases hlt_far : i.val + 1 < j.val
      · have heq_sj : swapExp j a (idx0 i) = swapExp j a (idx1 i) := by
          have h00 : idx0 i ≠ idx0 j := fun e => by have := congrArg Fin.val e; simp [idx0] at this; omega
          have h01 : idx0 i ≠ idx1 j := fun e => by have := congrArg Fin.val e; simp [idx0, idx1] at this; omega
          have h10 : idx1 i ≠ idx0 j := fun e => by have := congrArg Fin.val e; simp [idx0, idx1] at this; omega
          have h11 : idx1 i ≠ idx1 j := fun e => by have := congrArg Fin.val e; simp [idx1] at this; omega
          simp only [swapExp_apply, swapVar_other j (idx0 i) h00 h01,
            swapVar_other j (idx1 i) h10 h11]; exact heq_a
        rw [hstep, hcomm hlt_far, ih (swapExp j a) hcnt_j i heq_sj, hc]
      · by_cases hgt_far : j.val + 1 < i.val
        · have heq_sj : swapExp j a (idx0 i) = swapExp j a (idx1 i) := by
            have h00 : idx0 i ≠ idx0 j := fun e => by have := congrArg Fin.val e; simp [idx0] at this; omega
            have h01 : idx0 i ≠ idx1 j := fun e => by have := congrArg Fin.val e; simp [idx0, idx1] at this; omega
            have h10 : idx1 i ≠ idx0 j := fun e => by have := congrArg Fin.val e; simp [idx0, idx1] at this; omega
            have h11 : idx1 i ≠ idx1 j := fun e => by have := congrArg Fin.val e; simp [idx1] at this; omega
            simp only [swapExp_apply, swapVar_other j (idx0 i) h00 h01,
              swapVar_other j (idx1 i) h10 h11]; exact heq_a
          rw [hstep, ← hcomm hgt_far, ih (swapExp j a) hcnt_j i heq_sj, hc]
        · have hadj : j.val = i.val + 1 ∨ i.val = j.val + 1 := by
            have hne' : i.val ≠ j.val := fun e => hne (Fin.ext e)
            omega
          rcases hadj with hji | hij
          · -- i, j = i+1: a = (u, u, w) with u < w
            have hj0 : idx0 j = idx1 i := Fin.ext (by simp [idx0, idx1, hji])
            have h0_ne_j0 : idx0 i ≠ idx0 j := by rw [hj0]; exact idx0_ne_idx1 i
            have h0_ne_j1 : idx0 i ≠ idx1 j := fun e => by have := congrArg Fin.val e; simp [idx0, idx1] at this; omega
            have h2_ne_i0 : idx1 j ≠ idx0 i := h0_ne_j1.symm
            have h2_ne_i1 : idx1 j ≠ idx1 i := fun e => by have := congrArg Fin.val e; simp [idx1] at this; omega
            have h1 : swapExp j a (idx0 i) < swapExp j a (idx1 i) := by
              simp only [swapExp_apply, swapVar_other j (idx0 i) h0_ne_j0 h0_ne_j1,
                ← hj0, swapVar_idx0]
              rw [heq_a, ← hj0]; exact hj_lt
            have h2 : swapExp i (swapExp j a) (idx0 j) = swapExp i (swapExp j a) (idx1 j) := by
              simp only [swapExp_apply]
              rw [hj0, swapVar_idx1, swapVar_other j (idx0 i) h0_ne_j0 h0_ne_j1,
                swapVar_other i (idx1 j) h2_ne_i0 h2_ne_i1, swapVar_idx1, hj0]
              exact heq_a
            have hc1 : expInvCount (swapExp i (swapExp j a)) ≤ m := by
              have := expInvCount_swapExp i (swapExp j a) h1; omega
            have hstep2 : braidEval F base (swapExp j a) =
                F i (braidEval F base (swapExp i (swapExp j a))) :=
              braidEval_ascent F base hcomm hbraid (swapExp j a) i h1
            rw [hstep, hstep2, hbraid hji, ih (swapExp i (swapExp j a)) hc1 j h2, hc, hc]
          · -- j, i = j+1: a = (u, w, w) with u < w
            have hi0 : idx0 i = idx1 j := Fin.ext (by simp [idx0, idx1, hij])
            have h0_ne_i0 : idx0 j ≠ idx0 i := by rw [hi0]; exact idx0_ne_idx1 j
            have h0_ne_i1 : idx0 j ≠ idx1 i := fun e => by have := congrArg Fin.val e; simp [idx0, idx1] at this; omega
            have h2_ne_j0 : idx1 i ≠ idx0 j := h0_ne_i1.symm
            have h2_ne_j1 : idx1 i ≠ idx1 j := fun e => by have := congrArg Fin.val e; simp [idx1] at this; omega
            have h1 : swapExp j a (idx0 i) < swapExp j a (idx1 i) := by
              simp only [swapExp_apply, hi0, swapVar_idx1,
                swapVar_other j (idx1 i) h2_ne_j0 h2_ne_j1]
              rw [← heq_a, hi0]; exact hj_lt
            have h2 : swapExp i (swapExp j a) (idx0 j) = swapExp i (swapExp j a) (idx1 j) := by
              simp only [swapExp_apply, swapVar_other i (idx0 j) h0_ne_i0 h0_ne_i1,
                swapVar_idx0, ← hi0, swapVar_idx0,
                swapVar_other j (idx1 i) h2_ne_j0 h2_ne_j1]
              exact heq_a
            have hc1 : expInvCount (swapExp i (swapExp j a)) ≤ m := by
              have := expInvCount_swapExp i (swapExp j a) h1; omega
            have hstep2 : braidEval F base (swapExp j a) =
                F i (braidEval F base (swapExp i (swapExp j a))) :=
              braidEval_ascent F base hcomm hbraid (swapExp j a) i h1
            rw [hstep, hstep2, ← hbraid hij, ih (swapExp i (swapExp j a)) hc1 j h2, hc, hc]

/-- Nonsymmetric Hall-Littlewood polynomials `E_id a` (built with `opTtilde`) and
`E_w0 a` (built with `opT`). -/
def E_id {n : ℕ} (a : Exp n) : PS n :=
  braidEval (fun i => opTtilde i) (fun c => PowerSeries.C (lpMonom c)) a

def E_w0 {n : ℕ} (a : Exp n) : PS n :=
  braidEval (fun i => opT i) (fun c => PowerSeries.C (lpMonom c)) a

lemma E_id_antitone {n : ℕ} {a : Exp n} (ha : Antitone a) :
    E_id a = PowerSeries.C (lpMonom a) :=
  braidEval_antitone _ _ ha

lemma E_w0_antitone {n : ℕ} {a : Exp n} (ha : Antitone a) :
    E_w0 a = PowerSeries.C (lpMonom a) :=
  braidEval_antitone _ _ ha

lemma E_id_ascent {n : ℕ} {a : Exp n} (i : Fin (n - 1)) (h : a (idx0 i) < a (idx1 i)) :
    E_id a = opTtilde i (E_id (swapExp i a)) :=
  braidEval_ascent _ _ (fun hc p => opTtilde_comm hc p) (fun hb p => opTtilde_braid hb p) a i h

lemma E_w0_ascent {n : ℕ} {a : Exp n} (i : Fin (n - 1)) (h : a (idx0 i) < a (idx1 i)) :
    E_w0 a = opT i (E_w0 (swapExp i a)) :=
  braidEval_ascent _ _ (fun hc p => opT_comm hc p) (fun hb p => opT_braid hb p) a i h

lemma swapExp_eq_self_of_eq {n : ℕ} {a : Exp n} {i : Fin (n - 1)}
    (h : a (idx0 i) = a (idx1 i)) : swapExp i a = a := by
  ext k; simp only [swapExp_apply]
  by_cases h0 : k = idx0 i
  · subst h0; rw [swapVar_idx0, h]
  · by_cases h1 : k = idx1 i
    · subst h1; rw [swapVar_idx1, h]
    · rw [swapVar_other i k h0 h1]

lemma opT_E_w0_of_eq {n : ℕ} {a : Exp n} (i : Fin (n - 1)) (h : a (idx0 i) = a (idx1 i)) :
    opT i (E_w0 a) = PowerSeries.X * E_w0 a :=
  braidEval_eq_eigen (fun k => opT k) (fun c => PowerSeries.C (lpMonom c)) PowerSeries.X
    (fun hc p => opT_comm hc p) (fun hb p => opT_braid hb p) (fun k p => opT_X_mul k p)
    (fun c k _ hck => by
      apply opT_of_psSwap_eq k
      rw [psSwap_C, lpMonom, lpSwap_single, swapExp_eq_self_of_eq hck])
    a i h

lemma opTtilde_E_w0_of_eq {n : ℕ} {a : Exp n} (i : Fin (n - 1)) (h : a (idx0 i) = a (idx1 i)) :
    opTtilde i (E_w0 a) = E_w0 a := by
  rw [opTtilde_eq, opT_E_w0_of_eq i h]; ring

lemma opTtilde_E_id_of_eq {n : ℕ} {a : Exp n} (i : Fin (n - 1)) (h : a (idx0 i) = a (idx1 i)) :
    opTtilde i (E_id a) = E_id a := by
  have h1 := braidEval_eq_eigen (fun k => opTtilde k) (fun c => PowerSeries.C (lpMonom c)) (1 : PS n)
    (fun hc p => opTtilde_comm hc p) (fun hb p => opTtilde_braid hb p) (fun k p => by simp)
    (fun c k _ hck => by
      rw [one_mul]; apply opTtilde_of_psSwap_eq k
      rw [psSwap_C, lpMonom, lpSwap_single, swapExp_eq_self_of_eq hck])
    a i h
  simpa [E_id] using h1

/-!
### `t = 0` specializations: `E_id` -> `demazureKey`, `E_w0 (-b)` -> `lpRevInv (demazureAtom (rev b))`
-/

def natToExp {n : ℕ} (a : Fin n → ℕ) : Exp n := fun k => (a k : ℤ)
def revNat {n : ℕ} (a : Fin n → ℕ) : Fin n → ℕ := fun k => a k.rev

lemma revNat_revNat {n : ℕ} (a : Fin n → ℕ) : revNat (revNat a) = a := by
  ext k; simp [revNat]

lemma E_id_constantCoeff_eq_demazureKey {n : ℕ} (a : Fin n → ℕ) :
    PowerSeries.constantCoeff (E_id (natToExp a)) = toLP n (demazureKey a) := by
  suffices H : ∀ m : ℕ, ∀ a : Fin n → ℕ, sortWeight a ≤ m →
      PowerSeries.constantCoeff (E_id (natToExp a)) = toLP n (demazureKey a) from
    H (sortWeight a) a le_rfl
  intro m
  induction m with
  | zero =>
    intro a hm
    rw [demazureKey]
    cases h : firstAscent a with
    | none =>
      have hant : Antitone (natToExp a) := by
        apply firstExpAscent_none
        rw [firstExpAscent, List.find?_eq_none]
        intro i hi
        have hf := List.find?_eq_none.mp h i hi
        simp only [decide_eq_true_eq, not_lt] at hf ⊢
        exact Int.ofNat_le.mpr hf
      rw [E_id_antitone hant, PowerSeries.constantCoeff_C, toLP_monomial]
      rfl
    | some i =>
      have hlt : a (idx0 i) < a (idx1 i) := by
        have := List.find?_some h; simpa [idx0, idx1] using this
      have hpos : 0 < sortWeight a := by
        unfold sortWeight
        have hle : (idx1 i).val * a (idx1 i) ≤ ∑ p : Fin n, p.val * a p :=
          Finset.single_le_sum (f := fun p : Fin n => p.val * a p) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (idx1 i))
        have h1 : 0 < (idx1 i).val * a (idx1 i) := Nat.mul_pos (by simp [idx1]) (by omega)
        omega
      omega
  | succ m ih =>
    intro a hm
    rw [demazureKey]
    cases h : firstAscent a with
    | none =>
      have hant : Antitone (natToExp a) := by
        apply firstExpAscent_none
        rw [firstExpAscent, List.find?_eq_none]
        intro i hi
        have hf := List.find?_eq_none.mp h i hi
        simp only [decide_eq_true_eq, not_lt] at hf ⊢
        exact Int.ofNat_le.mpr hf
      rw [E_id_antitone hant, PowerSeries.constantCoeff_C, toLP_monomial]
      rfl
    | some i =>
      dsimp only
      have hlt : a (idx0 i) < a (idx1 i) := by
        have := List.find?_some h; simpa [idx0, idx1] using this
      have hltZ : natToExp a (idx0 i) < natToExp a (idx1 i) := Int.ofNat_lt.mpr hlt
      have hsw : sortWeight (fun k => a (swapVar i k)) < sortWeight a := by
        unfold sortWeight
        have hne : idx0 i ≠ idx1 i := idx0_ne_idx1 i
        have hsum1 : ∑ p : Fin n, p.val * a (swapVar i p) =
            (idx0 i).val * a (idx1 i) + (idx1 i).val * a (idx0 i) +
              ∑ p ∈ (Finset.univ.erase (idx0 i)).erase (idx1 i), p.val * a p := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (idx0 i))]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ (idx1 i)⟩)]
          rw [swapVar_idx0, swapVar_idx1]
          have hs : ∑ p ∈ (Finset.univ.erase (idx0 i)).erase (idx1 i), p.val * a (swapVar i p) =
              ∑ p ∈ (Finset.univ.erase (idx0 i)).erase (idx1 i), p.val * a p :=
            Finset.sum_congr rfl fun p hp => by
              rw [Finset.mem_erase] at hp
              rw [swapVar_other i p (Finset.ne_of_mem_erase hp.2) hp.1]
          rw [hs]; omega
        have hsum2 : ∑ p : Fin n, p.val * a p =
            (idx0 i).val * a (idx0 i) + (idx1 i).val * a (idx1 i) +
              ∑ p ∈ (Finset.univ.erase (idx0 i)).erase (idx1 i), p.val * a p := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (idx0 i))]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ (idx1 i)⟩)]
          omega
        rw [hsum1, hsum2]
        have : (idx0 i).val + 1 = (idx1 i).val := rfl
        nlinarith
      rw [E_id_ascent i hltZ, opTtilde_constantCoeff, toLP_pi]
      congr 1
      exact ih (fun k => a (swapVar i k)) (by omega)

lemma E_w0_neg_constantCoeff_eq_demazureAtom {n : ℕ} (b : Fin n → ℕ) :
    PowerSeries.constantCoeff (E_w0 (-natToExp b)) = lpRevInv n (toLP n (demazureAtom (revNat b))) := by
  suffices H : ∀ m : ℕ, ∀ μ : Fin n → ℕ, sortWeight μ ≤ m →
      PowerSeries.constantCoeff (E_w0 (-natToExp (revNat μ))) = lpRevInv n (toLP n (demazureAtom μ)) by
    simpa [revNat_revNat] using H (sortWeight (revNat b)) (revNat b) le_rfl
  intro m
  induction m with
  | zero =>
    intro μ hm
    rw [demazureAtom]
    cases h : firstAscent μ with
    | none =>
      have hant : Antitone (-natToExp (revNat μ)) := by
        apply firstExpAscent_none
        rw [firstExpAscent, List.find?_eq_none]
        intro i _
        have hmem : revIdx i ∈ List.finRange (n - 1) := List.mem_finRange (revIdx i)
        have hf := List.find?_eq_none.mp h (revIdx i) hmem
        simp only [decide_eq_true_eq, not_lt] at hf ⊢
        change -(μ (idx0 i).rev : ℤ) ≥ -(μ (idx1 i).rev : ℤ)
        rw [rev_idx0, rev_idx1]
        have : μ (idx1 (revIdx i)) ≤ μ (idx0 (revIdx i)) := hf
        omega
      rw [E_w0_antitone hant, PowerSeries.constantCoeff_C, toLP_monomial, lpRevInv_single]
      rfl
    | some j =>
      have hlt : μ (idx0 j) < μ (idx1 j) := by
        have := List.find?_some h; simpa [idx0, idx1] using this
      have hpos : 0 < sortWeight μ := by
        unfold sortWeight
        have hle : (idx1 j).val * μ (idx1 j) ≤ ∑ p : Fin n, p.val * μ p :=
          Finset.single_le_sum (f := fun p : Fin n => p.val * μ p) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (idx1 j))
        have h1 : 0 < (idx1 j).val * μ (idx1 j) := Nat.mul_pos (by simp [idx1]) (by omega)
        omega
      omega
  | succ m ih =>
    intro μ hm
    rw [demazureAtom]
    cases h : firstAscent μ with
    | none =>
      have hant : Antitone (-natToExp (revNat μ)) := by
        apply firstExpAscent_none
        rw [firstExpAscent, List.find?_eq_none]
        intro i _
        have hmem : revIdx i ∈ List.finRange (n - 1) := List.mem_finRange (revIdx i)
        have hf := List.find?_eq_none.mp h (revIdx i) hmem
        simp only [decide_eq_true_eq, not_lt] at hf ⊢
        change -(μ (idx0 i).rev : ℤ) ≥ -(μ (idx1 i).rev : ℤ)
        rw [rev_idx0, rev_idx1]
        have : μ (idx1 (revIdx i)) ≤ μ (idx0 (revIdx i)) := hf
        omega
      rw [E_w0_antitone hant, PowerSeries.constantCoeff_C, toLP_monomial, lpRevInv_single]
      rfl
    | some j =>
      dsimp only
      have hlt : μ (idx0 j) < μ (idx1 j) := by
        have := List.find?_some h; simpa [idx0, idx1] using this
      have hsw : sortWeight (fun k => μ (swapVar j k)) < sortWeight μ := by
        unfold sortWeight
        have hne : idx0 j ≠ idx1 j := idx0_ne_idx1 j
        have hsum1 : ∑ p : Fin n, p.val * μ (swapVar j p) =
            (idx0 j).val * μ (idx1 j) + (idx1 j).val * μ (idx0 j) +
              ∑ p ∈ (Finset.univ.erase (idx0 j)).erase (idx1 j), p.val * μ p := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (idx0 j))]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ (idx1 j)⟩)]
          rw [swapVar_idx0, swapVar_idx1]
          have hs : ∑ p ∈ (Finset.univ.erase (idx0 j)).erase (idx1 j), p.val * μ (swapVar j p) =
              ∑ p ∈ (Finset.univ.erase (idx0 j)).erase (idx1 j), p.val * μ p :=
            Finset.sum_congr rfl fun p hp => by
              rw [Finset.mem_erase] at hp
              rw [swapVar_other j p (Finset.ne_of_mem_erase hp.2) hp.1]
          rw [hs]; omega
        have hsum2 : ∑ p : Fin n, p.val * μ p =
            (idx0 j).val * μ (idx0 j) + (idx1 j).val * μ (idx1 j) +
              ∑ p ∈ (Finset.univ.erase (idx0 j)).erase (idx1 j), p.val * μ p := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (idx0 j))]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ (idx1 j)⟩)]
          omega
        rw [hsum1, hsum2]
        have : (idx0 j).val + 1 = (idx1 j).val := rfl
        nlinarith
      set i := revIdx j
      have hltZ : (-natToExp (revNat μ)) (idx0 i) < (-natToExp (revNat μ)) (idx1 i) := by
        change -(μ (idx0 (revIdx j)).rev : ℤ) < -(μ (idx1 (revIdx j)).rev : ℤ)
        rw [rev_idx0, rev_idx1, revIdx_revIdx]
        omega
      have hswap_eq : swapExp i (-natToExp (revNat μ)) = -natToExp (revNat (fun k => μ (swapVar j k))) := by
        ext k
        change -(μ (swapVar (revIdx j) k).rev : ℤ) = -(μ (swapVar j k.rev) : ℤ)
        rw [rev_swapVar]
      rw [E_w0_ascent i hltZ, opT_constantCoeff, hswap_eq, toLP_piHat, lpRevInv_piHatLP]
      congr 1
      exact ih (fun k => μ (swapVar j k)) (by omega)

/-!
### Dominance order, convex hulls, support bounds, and full Hall-Littlewood & Key-Atom duality
-/

def totalSum {n : ℕ} (a : Exp n) : ℤ := ∑ r : Fin n, a r

def prefSum {n : ℕ} (a : Exp n) (k : ℕ) : ℤ :=
  ∑ r ∈ Finset.univ.filter (fun r : Fin n => r.val < k), a r

def sqNorm {n : ℕ} (a : Exp n) : ℤ := ∑ r : Fin n, (a r) ^ 2

def DomLe {n : ℕ} (a b : Exp n) : Prop :=
  totalSum a = totalSum b ∧ ∀ k ≤ n, prefSum a k ≤ prefSum b k

lemma totalSum_zero {n : ℕ} : totalSum (0 : Exp n) = 0 := by simp [totalSum]
lemma totalSum_add {n : ℕ} (a b : Exp n) : totalSum (a + b) = totalSum a + totalSum b := by
  simp [totalSum, Finset.sum_add_distrib]
lemma totalSum_neg {n : ℕ} (a : Exp n) : totalSum (-a) = -totalSum a := by
  simp [totalSum, Finset.sum_neg_distrib]

lemma prefSum_zero {n : ℕ} (a : Exp n) : prefSum a 0 = 0 := by simp [prefSum]
lemma prefSum_self {n : ℕ} (a : Exp n) : prefSum a n = totalSum a := by
  unfold prefSum totalSum
  congr 1; ext r; simp
lemma prefSum_add {n : ℕ} (a b : Exp n) (k : ℕ) : prefSum (a + b) k = prefSum a k + prefSum b k := by
  simp [prefSum, Finset.sum_add_distrib]
lemma prefSum_neg {n : ℕ} (a : Exp n) (k : ℕ) : prefSum (-a) k = -prefSum a k := by
  simp [prefSum, Finset.sum_neg_distrib]

lemma prefSum_succ {n : ℕ} (a : Exp n) (r : Fin n) :
    prefSum a (r.val + 1) = prefSum a r.val + a r := by
  unfold prefSum
  have hmem : r ∉ Finset.univ.filter (fun s : Fin n => s.val < r.val) := by simp
  have hset : Finset.univ.filter (fun s : Fin n => s.val < r.val + 1) =
      insert r (Finset.univ.filter (fun s : Fin n => s.val < r.val)) := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hset, Finset.sum_insert hmem, add_comm]

lemma eq_of_prefSum_eq {n : ℕ} {a b : Exp n} (h : ∀ k ≤ n, prefSum a k = prefSum b k) : a = b := by
  ext r
  have h1 := h r.val (le_of_lt r.isLt)
  have h2 := h (r.val + 1) r.isLt
  rw [prefSum_succ, prefSum_succ] at h2
  omega

lemma DomLe.refl {n : ℕ} (a : Exp n) : DomLe a a := ⟨rfl, fun _ _ => le_rfl⟩
lemma DomLe.trans {n : ℕ} {a b c : Exp n} (h1 : DomLe a b) (h2 : DomLe b c) : DomLe a c :=
  ⟨h1.1.trans h2.1, fun k hk => le_trans (h1.2 k hk) (h2.2 k hk)⟩
lemma DomLe.antisymm {n : ℕ} {a b : Exp n} (h1 : DomLe a b) (h2 : DomLe b a) : a = b :=
  eq_of_prefSum_eq fun k hk => le_antisymm (h1.2 k hk) (h2.2 k hk)

/-- Same multiset of coordinate values. -/
def sameMultiset {n : ℕ} (a b : Exp n) : Prop :=
  ∀ z : ℤ, (Finset.univ.filter (fun r : Fin n => a r = z)).card =
    (Finset.univ.filter (fun r : Fin n => b r = z)).card

lemma sameMultiset_refl {n : ℕ} (a : Exp n) : sameMultiset a a := fun _ => rfl
lemma sameMultiset_symm {n : ℕ} {a b : Exp n} (h : sameMultiset a b) : sameMultiset b a :=
  fun z => (h z).symm
lemma sameMultiset_trans {n : ℕ} {a b c : Exp n} (h1 : sameMultiset a b) (h2 : sameMultiset b c) :
    sameMultiset a c := fun z => (h1 z).trans (h2 z)

lemma sameMultiset_swapExp {n : ℕ} (i : Fin (n - 1)) (a : Exp n) :
    sameMultiset (swapExp i a) a := by
  intro z
  refine Finset.card_bij (fun r _ => swapVar i r) ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    simpa [swapExp_apply] using hr
  · intro r₁ _ r₂ _ h; have := congrArg (swapVar i) h; simpa [swapVar_invol] using this
  · intro r hr
    refine ⟨swapVar i r, ?_, swapVar_invol i r⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    simpa [swapExp_apply, swapVar_invol] using hr

lemma sameMultiset_sum_eq {n : ℕ} {a b : Exp n} (h : sameMultiset a b) (f : ℤ → ℤ) :
    ∑ r : Fin n, f (a r) = ∑ r : Fin n, f (b r) := by
  set S : Finset ℤ := Finset.univ.image a ∪ Finset.univ.image b
  have ha : ∀ r ∈ (Finset.univ : Finset (Fin n)), a r ∈ S := fun r _ =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem a (Finset.mem_univ r))
  have hb : ∀ r ∈ (Finset.univ : Finset (Fin n)), b r ∈ S := fun r _ =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem b (Finset.mem_univ r))
  rw [← Finset.sum_fiberwise_of_maps_to ha, ← Finset.sum_fiberwise_of_maps_to hb]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hfa : ∑ r ∈ Finset.univ.filter (fun r : Fin n => a r = z), f (a r) =
      ((Finset.univ.filter (fun r : Fin n => a r = z)).card : ℤ) * f z := by
    rw [Finset.sum_congr rfl (fun r hr => by rw [(Finset.mem_filter.mp hr).2]),
      Finset.sum_const, nsmul_eq_mul]
  have hfb : ∑ r ∈ Finset.univ.filter (fun r : Fin n => b r = z), f (b r) =
      ((Finset.univ.filter (fun r : Fin n => b r = z)).card : ℤ) * f z := by
    rw [Finset.sum_congr rfl (fun r hr => by rw [(Finset.mem_filter.mp hr).2]),
      Finset.sum_const, nsmul_eq_mul]
  rw [hfa, hfb, h z]

lemma sameMultiset_totalSum {n : ℕ} {a b : Exp n} (h : sameMultiset a b) :
    totalSum a = totalSum b := sameMultiset_sum_eq h id

lemma sameMultiset_sqNorm {n : ℕ} {a b : Exp n} (h : sameMultiset a b) :
    sqNorm a = sqNorm b := sameMultiset_sum_eq h (fun z => z ^ 2)

lemma sameMultiset_card_lt {n : ℕ} {a b : Exp n} (h : sameMultiset a b) (t : ℤ) :
    (Finset.univ.filter (fun r : Fin n => t < a r)).card =
      (Finset.univ.filter (fun r : Fin n => t < b r)).card := by
  have hs := sameMultiset_sum_eq h (fun z => if t < z then (1 : ℤ) else 0)
  simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at hs
  exact Nat.cast_injective hs

lemma sameMultiset_inv_sum {n : ℕ} {a b : Exp n} (h : sameMultiset a b) :
    expInvCount a + expInvCount (-a) = expInvCount b + expInvCount (-b) := by
  have hpair : ∀ c : Exp n,
      expInvCount c + expInvCount (-c) =
        (Finset.univ.filter (fun p : Fin n × Fin n => c p.1 < c p.2)).card := by
    intro c
    set A := Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ c p.1 < c p.2)
    set B := Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ (-c) p.1 < (-c) p.2)
    set B' := Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1 ∧ c p.1 < c p.2)
    have hBB' : B.card = B'.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        dsimp only [B, B'] at hp ⊢
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.neg_apply, neg_lt_neg_iff] at hp ⊢
        exact hp
      · intro p₁ _ p₂ _ heq; exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
      · intro q hq
        refine ⟨(q.2, q.1), ?_, rfl⟩
        dsimp only [B, B'] at hq ⊢
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.neg_apply, neg_lt_neg_iff] at hq ⊢
        exact hq
    have hdisj : Disjoint A B' := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      dsimp only [A, B'] at hp1 hp2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      exact not_lt_of_gt hp1.1 hp2.1
    have hunion : A ∪ B' = Finset.univ.filter (fun p : Fin n × Fin n => c p.1 < c p.2) := by
      ext p; dsimp only [A, B']
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      · intro hc
        rcases lt_trichotomy p.1 p.2 with h1 | heq | h2
        · exact Or.inl ⟨h1, hc⟩
        · rw [heq] at hc; exact absurd hc (lt_irrefl _)
        · exact Or.inr ⟨h2, hc⟩
    change A.card + B.card = _
    rw [hBB', ← Finset.card_union_of_disjoint hdisj, hunion]
  rw [hpair a, hpair b]
  have hsum : ∀ c : Exp n,
      ((Finset.univ.filter (fun p : Fin n × Fin n => c p.1 < c p.2)).card : ℤ) =
        ∑ r : Fin n, ((Finset.univ.filter (fun s : Fin n => c r < c s)).card : ℤ) := by
    intro c
    have h1 : (Finset.univ.filter (fun p : Fin n × Fin n => c p.1 < c p.2)).card =
        ∑ r : Fin n, (Finset.univ.filter (fun s : Fin n => c r < c s)).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp ⊢; exact hp
      · intro p₁ _ p₂ _ heq
        exact Prod.ext (congrArg Sigma.fst heq) (by simpa using congrArg Sigma.snd heq)
      · intro q hq
        refine ⟨(q.1, q.2), ?_, rfl⟩
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hq ⊢; exact hq
    rw [h1, Nat.cast_sum]
  apply Nat.cast_injective (R := ℤ)
  rw [hsum a, hsum b]
  have hfn : ∀ r : Fin n,
      ((Finset.univ.filter (fun s : Fin n => a r < a s)).card : ℤ) =
        ((Finset.univ.filter (fun s : Fin n => a r < b s)).card : ℤ) := fun r =>
    congrArg Nat.cast (sameMultiset_card_lt h (a r))
  simp_rw [hfn]
  exact sameMultiset_sum_eq h (fun t => ((Finset.univ.filter (fun s : Fin n => t < b s)).card : ℤ))

lemma eq_of_antitone_sameMultiset {n : ℕ} {u v : Exp n}
    (hu : Antitone u) (hv : Antitone v) (h : sameMultiset u v) : u = v := by
  by_contra hne
  have hex : ∃ r : Fin n, u r ≠ v r := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨r, hr⟩ := hex
  have haux : ∀ {x y : Exp n}, Antitone x → Antitone y → sameMultiset x y → x r < y r → False := by
    intro x y hx hy hxy hlt
    have h1 : (Finset.univ.filter (fun s : Fin n => s.val ≤ r.val)).card ≤
        (Finset.univ.filter (fun s : Fin n => x r < y s)).card := by
      apply Finset.card_le_card
      intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      exact lt_of_lt_of_le hlt (hy hs)
    have h2 : (Finset.univ.filter (fun s : Fin n => x r < x s)).card ≤
        (Finset.univ.filter (fun s : Fin n => s.val < r.val)).card := by
      apply Finset.card_le_card
      intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      by_contra hge; push Not at hge
      exact not_lt_of_ge (hx hge) hs
    have hc1 : (Finset.univ.filter (fun s : Fin n => s.val ≤ r.val)).card = r.val + 1 := by
      have : (Finset.univ.filter (fun s : Fin n => s.val ≤ r.val)).card =
          (Finset.range (r.val + 1)).card := by
        refine Finset.card_bij (fun s _ => s.val) ?_ ?_ ?_
        · intro s hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hs ⊢; omega
        · intro s₁ _ s₂ _ e; exact Fin.ext e
        · intro k hk; rw [Finset.mem_range] at hk
          exact ⟨⟨k, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega, rfl⟩
      rw [this, Finset.card_range]
    have hc2 : (Finset.univ.filter (fun s : Fin n => s.val < r.val)).card = r.val := by
      have : (Finset.univ.filter (fun s : Fin n => s.val < r.val)).card =
          (Finset.range r.val).card := by
        refine Finset.card_bij (fun s _ => s.val) ?_ ?_ ?_
        · intro s hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hs ⊢; exact hs
        · intro s₁ _ s₂ _ e; exact Fin.ext e
        · intro k hk; rw [Finset.mem_range] at hk
          exact ⟨⟨k, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hk, rfl⟩
      rw [this, Finset.card_range]
    have heq := sameMultiset_card_lt hxy (x r)
    omega
  rcases lt_or_gt_of_ne hr with h1 | h2
  · exact haux hu hv h h1
  · exact haux hv hu (sameMultiset_symm h) h2

/-- Weakly decreasing sort `domSort a` of `a : Exp n`. -/
def domSort {n : ℕ} (a : Exp n) : Exp n :=
  match _h : firstExpAscent a with
  | none => a
  | some i => domSort (swapExp i a)
termination_by expInvCount a
decreasing_by
  have hlt := firstExpAscent_some _h
  have := expInvCount_swapExp i a hlt
  omega

/-- Weakly increasing sort `ascSort a` of `a : Exp n`. -/
def ascSort {n : ℕ} (a : Exp n) : Exp n := fun r => domSort a r.rev

lemma domSort_antitone {n : ℕ} (a : Exp n) : Antitone (domSort a) := by
  suffices H : ∀ m : ℕ, ∀ a : Exp n, expInvCount a ≤ m → Antitone (domSort a) from
    H (expInvCount a) a le_rfl
  intro m; induction m with
  | zero =>
    intro a hm
    rw [domSort]
    cases h : firstExpAscent a with
    | none => exact firstExpAscent_none h
    | some i =>
      have := expInvCount_swapExp i a (firstExpAscent_some h); omega
  | succ m ih =>
    intro a hm
    rw [domSort]
    cases h : firstExpAscent a with
    | none => exact firstExpAscent_none h
    | some i =>
      have := expInvCount_swapExp i a (firstExpAscent_some h)
      exact ih (swapExp i a) (by omega)

lemma domSort_sameMultiset {n : ℕ} (a : Exp n) : sameMultiset (domSort a) a := by
  suffices H : ∀ m : ℕ, ∀ a : Exp n, expInvCount a ≤ m → sameMultiset (domSort a) a from
    H (expInvCount a) a le_rfl
  intro m; induction m with
  | zero =>
    intro a hm
    rw [domSort]
    cases h : firstExpAscent a with
    | none => exact sameMultiset_refl a
    | some i => have := expInvCount_swapExp i a (firstExpAscent_some h); omega
  | succ m ih =>
    intro a hm
    rw [domSort]
    cases h : firstExpAscent a with
    | none => exact sameMultiset_refl a
    | some i =>
      have := expInvCount_swapExp i a (firstExpAscent_some h)
      exact sameMultiset_trans (ih (swapExp i a) (by omega)) (sameMultiset_swapExp i a)

lemma domSort_of_antitone {n : ℕ} {a : Exp n} (ha : Antitone a) : domSort a = a :=
  eq_of_antitone_sameMultiset (domSort_antitone a) ha (domSort_sameMultiset a)

lemma domSort_swapExp {n : ℕ} (i : Fin (n - 1)) (a : Exp n) :
    domSort (swapExp i a) = domSort a :=
  eq_of_antitone_sameMultiset (domSort_antitone _) (domSort_antitone _)
    (sameMultiset_trans (domSort_sameMultiset _)
      (sameMultiset_trans (sameMultiset_swapExp i a) (sameMultiset_symm (domSort_sameMultiset a))))

lemma sameMultiset_rev {n : ℕ} (a : Exp n) : sameMultiset (fun r => a r.rev) a := by
  intro z
  refine Finset.card_bij (fun r _ => r.rev) ?_ ?_ ?_
  · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; exact hr
  · intro r₁ _ r₂ _ h; have := congrArg Fin.rev h; simpa using this
  · intro r hr; exact ⟨r.rev, by simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.rev_rev] at hr ⊢; exact hr, Fin.rev_rev r⟩

lemma sameMultiset_neg {n : ℕ} {a b : Exp n} (h : sameMultiset a b) : sameMultiset (-a) (-b) := by
  intro z
  have hz := h (-z)
  have heq : ∀ c : Exp n, Finset.univ.filter (fun r : Fin n => (-c) r = z) =
      Finset.univ.filter (fun r : Fin n => c r = -z) := by
    intro c; ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.neg_apply]; omega
  rw [heq a, heq b, hz]

lemma ascSort_sameMultiset {n : ℕ} (a : Exp n) : sameMultiset (ascSort a) a :=
  sameMultiset_trans (sameMultiset_rev (domSort a)) (domSort_sameMultiset a)

lemma domSort_neg {n : ℕ} (a : Exp n) : domSort (-a) = -ascSort a := by
  apply eq_of_antitone_sameMultiset (domSort_antitone (-a))
  · intro r s hrs
    change -(domSort a s.rev) ≤ -(domSort a r.rev)
    have hrev : s.rev ≤ r.rev := by
      change s.rev.val ≤ r.rev.val
      simp only [Fin.rev]; have := r.isLt; have := s.isLt; have : r.val ≤ s.val := hrs; omega
    have h := domSort_antitone a hrev
    omega
  · exact sameMultiset_trans (domSort_sameMultiset (-a))
      (sameMultiset_neg (sameMultiset_symm (ascSort_sameMultiset a)))

lemma prefSum_ascSort {n : ℕ} (a : Exp n) (k : ℕ) (hk : k ≤ n) :
    prefSum (ascSort a) k = totalSum a - prefSum (domSort a) (n - k) := by
  unfold prefSum ascSort
  have h1 : ∑ r ∈ Finset.univ.filter (fun r : Fin n => r.val < k), domSort a r.rev =
      ∑ s ∈ Finset.univ.filter (fun s : Fin n => n - k ≤ s.val), domSort a s := by
    refine Finset.sum_bij (fun r _ => r.rev) ?_ ?_ ?_ ?_
    · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.rev] at hr ⊢; omega
    · intro r₁ _ r₂ _ e; have := congrArg Fin.rev e; simpa using this
    · intro s hs
      refine ⟨s.rev, ?_, Fin.rev_rev s⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.rev] at hs ⊢
      have := s.isLt; omega
    · intro r _; rfl
  rw [h1]
  have hsplit : (∑ s ∈ Finset.univ.filter (fun s : Fin n => s.val < n - k), domSort a s) +
      (∑ s ∈ Finset.univ.filter (fun s : Fin n => n - k ≤ s.val), domSort a s) =
      totalSum (domSort a) := by
    unfold totalSum
    rw [← Finset.sum_union]
    · congr 1; ext s; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun _ => trivial, fun _ => Nat.lt_or_ge s.val (n - k)⟩
    · rw [Finset.disjoint_left]; intro s h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have htot : totalSum (domSort a) = totalSum a := sameMultiset_totalSum (domSort_sameMultiset a)
  omega

lemma prefSum_domSort_neg {n : ℕ} (a : Exp n) (k : ℕ) (hk : k ≤ n) :
    prefSum (domSort (-a)) k = prefSum (domSort a) (n - k) - totalSum a := by
  rw [domSort_neg, prefSum_neg, prefSum_ascSort a k hk]; ring

lemma domLe_domSort_neg_iff {n : ℕ} (a b : Exp n) :
    DomLe (domSort (-a)) (domSort (-b)) ↔ DomLe (domSort a) (domSort b) := by
  have htot : ∀ c : Exp n, totalSum (domSort c) = totalSum c := fun c =>
    sameMultiset_totalSum (domSort_sameMultiset c)
  constructor
  · rintro ⟨ht, hp⟩
    have htab : totalSum a = totalSum b := by
      rw [htot (-a), htot (-b), totalSum_neg, totalSum_neg] at ht; omega
    refine ⟨by rw [htot, htot, htab], fun k hk => ?_⟩
    have hnk := hp (n - k) (Nat.sub_le n k)
    rw [prefSum_domSort_neg a (n - k) (Nat.sub_le n k),
      prefSum_domSort_neg b (n - k) (Nat.sub_le n k), Nat.sub_sub_self hk] at hnk
    omega
  · rintro ⟨ht, hp⟩
    have htab : totalSum a = totalSum b := by rw [htot, htot] at ht; exact ht
    refine ⟨by rw [htot (-a), htot (-b), totalSum_neg, totalSum_neg, htab], fun k hk => ?_⟩
    rw [prefSum_domSort_neg a k hk, prefSum_domSort_neg b k hk, htab]
    have hnk := hp (n - k) (Nat.sub_le n k)
    omega

/-- Rearrangement inequality: any `k`-subset sum of `a` is `≤ prefSum (domSort a) k`. -/
lemma sum_subset_le_prefSum_domSort {n : ℕ} (a : Exp n) (S : Finset (Fin n)) :
    ∑ r ∈ S, a r ≤ prefSum (domSort a) S.card := by
  suffices H : ∀ m : ℕ, ∀ a : Exp n, expInvCount a ≤ m →
      ∀ S : Finset (Fin n), ∑ r ∈ S, a r ≤ prefSum (domSort a) S.card from
    H (expInvCount a) a le_rfl S
  intro m; induction m with
  | zero =>
    intro a hm S
    have hant := (expInvCount_eq_zero_iff a).mp (Nat.eq_zero_of_le_zero hm)
    rw [domSort_of_antitone hant]
    set k := S.card
    by_cases hk0 : k = 0
    · have hSe : S = ∅ := Finset.card_eq_zero.mp hk0
      simp [hSe, hk0, prefSum]
    · have hkn : k ≤ n := by
        simpa [Fintype.card_fin] using Finset.card_le_univ S
      set I := Finset.univ.filter (fun r : Fin n => r.val < k)
      have hIcard : I.card = k := by
        have : I.card = (Finset.range k).card := by
          refine Finset.card_bij (fun r _ => r.val) ?_ ?_ ?_
          · intro r hr; simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hr ⊢; exact hr
          · intro r₁ _ r₂ _ e; exact Fin.ext e
          · intro j hj; rw [Finset.mem_range] at hj
            exact ⟨⟨j, by omega⟩, by simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]; exact hj, rfl⟩
        rw [this, Finset.card_range]
      set m0 : ℤ := a ⟨k - 1, by omega⟩
      have hcard_diff : (S \ I).card = (I \ S).card := by
        have h1 := Finset.card_sdiff_add_card_inter S I
        have h2 := Finset.card_sdiff_add_card_inter I S
        rw [Finset.inter_comm] at h2
        omega
      have hle_SI : ∑ r ∈ S \ I, a r ≤ ((S \ I).card : ℤ) * m0 := by
        have : ((S \ I).card : ℤ) * m0 = ∑ _r ∈ S \ I, m0 := by simp
        rw [this]
        refine Finset.sum_le_sum fun r hr => ?_
        have hnotI := (Finset.mem_sdiff.mp hr).2
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnotI
        exact hant (show (⟨k - 1, by omega⟩ : Fin n) ≤ r by change k - 1 ≤ r.val; omega)
      have hge_IS : ((I \ S).card : ℤ) * m0 ≤ ∑ r ∈ I \ S, a r := by
        have : ((I \ S).card : ℤ) * m0 = ∑ _r ∈ I \ S, m0 := by simp
        rw [this]
        refine Finset.sum_le_sum fun r hr => ?_
        have hinI := (Finset.mem_sdiff.mp hr).1
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hinI
        exact hant (show r ≤ (⟨k - 1, by omega⟩ : Fin n) by change r.val ≤ k - 1; omega)
      have hS : ∑ r ∈ S, a r = (∑ r ∈ S \ I, a r) + ∑ r ∈ S ∩ I, a r := by
        rw [← Finset.sum_union (Finset.disjoint_sdiff_inter S I), Finset.sdiff_union_inter]
      have hI : prefSum a k = (∑ r ∈ I \ S, a r) + ∑ r ∈ S ∩ I, a r := by
        change ∑ r ∈ I, a r = _
        rw [Finset.inter_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter I S), Finset.sdiff_union_inter]
      rw [hS, hI, hcard_diff] at *
      omega
  | succ m ih =>
    intro a hm S
    cases h : firstExpAscent a with
    | none =>
      have hant := firstExpAscent_none h
      exact ih a (by rw [(expInvCount_eq_zero_iff a).mpr hant]; omega) S
    | some i =>
      have hlt := firstExpAscent_some h
      have hcnt : expInvCount (swapExp i a) ≤ m := by
        have := expInvCount_swapExp i a hlt; omega
      set S' := S.image (swapVar i)
      have hcard : S'.card = S.card := by
        rw [Finset.card_image_of_injective S (fun x y e => by
          have := congrArg (swapVar i) e; simpa [swapVar_invol] using this)]
      have hsum : ∑ r ∈ S, a r = ∑ r ∈ S', swapExp i a r := by
        refine Finset.sum_bij (fun r _ => swapVar i r) ?_ ?_ ?_ ?_
        · intro r hr; exact Finset.mem_image_of_mem _ hr
        · intro r₁ _ r₂ _ e; have := congrArg (swapVar i) e; simpa [swapVar_invol] using this
        · intro s hs
          rcases Finset.mem_image.mp hs with ⟨r, hr, rfl⟩
          exact ⟨r, hr, rfl⟩
        · intro r _; simp [swapExp_apply, swapVar_invol]
      rw [hsum, ← domSort_swapExp i a, ← hcard]
      exact ih (swapExp i a) hcnt S'

lemma exists_subset_prefSum_domSort {n : ℕ} (a : Exp n) (k : ℕ) (hk : k ≤ n) :
    ∃ S : Finset (Fin n), S.card = k ∧ ∑ r ∈ S, a r = prefSum (domSort a) k := by
  suffices H : ∀ m : ℕ, ∀ a : Exp n, expInvCount a ≤ m →
      ∃ S : Finset (Fin n), S.card = k ∧ ∑ r ∈ S, a r = prefSum (domSort a) k from
    H (expInvCount a) a le_rfl
  intro m; induction m with
  | zero =>
    intro a hm
    have hant := (expInvCount_eq_zero_iff a).mp (Nat.eq_zero_of_le_zero hm)
    rw [domSort_of_antitone hant]
    refine ⟨Finset.univ.filter (fun r : Fin n => r.val < k), ?_, rfl⟩
    have : (Finset.univ.filter (fun r : Fin n => r.val < k)).card = (Finset.range k).card := by
      refine Finset.card_bij (fun r _ => r.val) ?_ ?_ ?_
      · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hr ⊢; exact hr
      · intro r₁ _ r₂ _ e; exact Fin.ext e
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨⟨j, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hj, rfl⟩
    rw [this, Finset.card_range]
  | succ m ih =>
    intro a hm
    cases h : firstExpAscent a with
    | none =>
      have hant := firstExpAscent_none h
      exact ih a (by rw [(expInvCount_eq_zero_iff a).mpr hant]; omega)
    | some i =>
      have hcnt : expInvCount (swapExp i a) ≤ m := by
        have := expInvCount_swapExp i a (firstExpAscent_some h); omega
      obtain ⟨S', hcard', hsum'⟩ := ih (swapExp i a) hcnt
      refine ⟨S'.image (swapVar i), ?_, ?_⟩
      · rw [Finset.card_image_of_injective S' (fun x y e => by
          have := congrArg (swapVar i) e; simpa [swapVar_invol] using this), hcard']
      · rw [← domSort_swapExp i a, ← hsum']
        refine Finset.sum_bij (fun r _ => swapVar i r) ?_ ?_ ?_ ?_
        · intro r hr
          rcases Finset.mem_image.mp hr with ⟨s, hs, rfl⟩
          simpa [swapVar_invol] using hs
        · intro r₁ _ r₂ _ e; have := congrArg (swapVar i) e; simpa [swapVar_invol] using this
        · intro s hs; exact ⟨swapVar i s, Finset.mem_image_of_mem _ hs, swapVar_invol i s⟩
        · intro r _; simp [swapExp_apply, swapVar_invol]

lemma prefSum_le_prefSum_domSort {n : ℕ} (a : Exp n) (k : ℕ) (hk : k ≤ n) :
    prefSum a k ≤ prefSum (domSort a) k := by
  have hcard : (Finset.univ.filter (fun r : Fin n => r.val < k)).card = k := by
    have : (Finset.univ.filter (fun r : Fin n => r.val < k)).card = (Finset.range k).card := by
      refine Finset.card_bij (fun r _ => r.val) ?_ ?_ ?_
      · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hr ⊢; exact hr
      · intro r₁ _ r₂ _ e; exact Fin.ext e
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨⟨j, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hj, rfl⟩
    rw [this, Finset.card_range]
  simpa [prefSum, hcard] using sum_subset_le_prefSum_domSort a (Finset.univ.filter (fun r : Fin n => r.val < k))

lemma prefSum_ascSort_le_prefSum {n : ℕ} (a : Exp n) (k : ℕ) (hk : k ≤ n) :
    prefSum (ascSort a) k ≤ prefSum a k := by
  have h := prefSum_le_prefSum_domSort (-a) k hk
  rw [prefSum_neg, domSort_neg, prefSum_neg] at h
  omega

/-- Convex-step majorization along `(idx0 i, idx1 i)`. -/
lemma convex_step_dom_sqNorm {n : ℕ} (i : Fin (n - 1)) (c e : Exp n)
    (hother : ∀ r, r ≠ idx0 i → r ≠ idx1 i → e r = c r)
    (hsum : e (idx0 i) + e (idx1 i) = c (idx0 i) + c (idx1 i))
    (hlo : min (c (idx0 i)) (c (idx1 i)) ≤ e (idx0 i))
    (hhi : e (idx0 i) ≤ max (c (idx0 i)) (c (idx1 i))) :
    DomLe (domSort e) (domSort c) ∧ sqNorm e ≤ sqNorm c ∧
      (sqNorm e = sqNorm c ↔ e = c ∨ e = swapExp i c) := by
  have hne : idx0 i ≠ idx1 i := idx0_ne_idx1 i
  have htot : totalSum e = totalSum c := by
    unfold totalSum
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (idx0 i)),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ (idx1 i)⟩)]
    rw [← Finset.add_sum_erase _ c (Finset.mem_univ (idx0 i)),
      ← Finset.add_sum_erase _ c (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ (idx1 i)⟩)]
    have hrest : ∑ r ∈ (Finset.univ.erase (idx0 i)).erase (idx1 i), e r =
        ∑ r ∈ (Finset.univ.erase (idx0 i)).erase (idx1 i), c r :=
      Finset.sum_congr rfl fun r hr => by
        rw [Finset.mem_erase] at hr
        exact hother r (Finset.ne_of_mem_erase hr.2) hr.1
    rw [hrest]; omega
  have hdom : DomLe (domSort e) (domSort c) := by
    refine ⟨by rw [sameMultiset_totalSum (domSort_sameMultiset e),
      sameMultiset_totalSum (domSort_sameMultiset c), htot], fun k hk => ?_⟩
    obtain ⟨S, hScard, hSsum⟩ := exists_subset_prefSum_domSort e k hk
    rw [← hSsum]
    have hexT : ∃ T : Finset (Fin n), T.card = k ∧ ∑ r ∈ S, e r ≤ ∑ r ∈ T, c r := by
      by_cases h0 : idx0 i ∈ S
      · by_cases h1 : idx1 i ∈ S
        · refine ⟨S, hScard, le_of_eq ?_⟩
          rw [← Finset.add_sum_erase _ _ h0,
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, h1⟩)]
          rw [← Finset.add_sum_erase _ c h0,
            ← Finset.add_sum_erase _ c (Finset.mem_erase.mpr ⟨hne.symm, h1⟩)]
          have hrest : ∑ r ∈ (S.erase (idx0 i)).erase (idx1 i), e r =
              ∑ r ∈ (S.erase (idx0 i)).erase (idx1 i), c r :=
            Finset.sum_congr rfl fun r hr => by
              rw [Finset.mem_erase] at hr; exact hother r (Finset.ne_of_mem_erase hr.2) hr.1
          rw [hrest]; omega
        · by_cases hcmp : c (idx1 i) ≤ c (idx0 i)
          · refine ⟨S, hScard, ?_⟩
            rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ c h0]
            have hrest : ∑ r ∈ S.erase (idx0 i), e r = ∑ r ∈ S.erase (idx0 i), c r :=
              Finset.sum_congr rfl fun r hr =>
                hother r (Finset.ne_of_mem_erase hr) (fun he => h1 (he ▸ Finset.mem_of_mem_erase hr))
            rw [hrest]; have : e (idx0 i) ≤ c (idx0 i) := by omega
            omega
          · set T := insert (idx1 i) (S.erase (idx0 i))
            have hnotT : idx1 i ∉ S.erase (idx0 i) := fun hm => h1 (Finset.mem_of_mem_erase hm)
            have hSpos : 0 < S.card := Finset.card_pos.mpr ⟨idx0 i, h0⟩
            have hTcard : T.card = k := by
              rw [Finset.card_insert_of_notMem hnotT, Finset.card_erase_of_mem h0]; omega
            refine ⟨T, hTcard, ?_⟩
            rw [← Finset.add_sum_erase _ _ h0, Finset.sum_insert hnotT]
            have hrest : ∑ r ∈ S.erase (idx0 i), e r = ∑ r ∈ S.erase (idx0 i), c r :=
              Finset.sum_congr rfl fun r hr =>
                hother r (Finset.ne_of_mem_erase hr) (fun he => h1 (he ▸ Finset.mem_of_mem_erase hr))
            rw [hrest]; have : e (idx0 i) ≤ c (idx1 i) := by omega
            omega
      · by_cases h1 : idx1 i ∈ S
        · have he1_hi : e (idx1 i) ≤ max (c (idx0 i)) (c (idx1 i)) := by omega
          by_cases hcmp : c (idx0 i) ≤ c (idx1 i)
          · refine ⟨S, hScard, ?_⟩
            rw [← Finset.add_sum_erase _ _ h1, ← Finset.add_sum_erase _ c h1]
            have hrest : ∑ r ∈ S.erase (idx1 i), e r = ∑ r ∈ S.erase (idx1 i), c r :=
              Finset.sum_congr rfl fun r hr =>
                hother r (fun he => h0 (he ▸ Finset.mem_of_mem_erase hr)) (Finset.ne_of_mem_erase hr)
            rw [hrest]; omega
          · set T := insert (idx0 i) (S.erase (idx1 i))
            have hnotT : idx0 i ∉ S.erase (idx1 i) := fun hm => h0 (Finset.mem_of_mem_erase hm)
            have hSpos : 0 < S.card := Finset.card_pos.mpr ⟨idx1 i, h1⟩
            have hTcard : T.card = k := by
              rw [Finset.card_insert_of_notMem hnotT, Finset.card_erase_of_mem h1]; omega
            refine ⟨T, hTcard, ?_⟩
            rw [← Finset.add_sum_erase _ _ h1, Finset.sum_insert hnotT]
            have hrest : ∑ r ∈ S.erase (idx1 i), e r = ∑ r ∈ S.erase (idx1 i), c r :=
              Finset.sum_congr rfl fun r hr =>
                hother r (fun he => h0 (he ▸ Finset.mem_of_mem_erase hr)) (Finset.ne_of_mem_erase hr)
            rw [hrest]; omega
        · refine ⟨S, hScard, le_of_eq ?_⟩
          refine Finset.sum_congr rfl fun r hr =>
            hother r (fun he => h0 (he ▸ hr)) (fun he => h1 (he ▸ hr))
    obtain ⟨T, hTcard, hTle⟩ := hexT
    exact le_trans hTle (by simpa [hTcard] using sum_subset_le_prefSum_domSort c T)
  have hsq_diff : sqNorm e - sqNorm c = 2 * (e (idx0 i) - c (idx0 i)) * (e (idx0 i) - c (idx1 i)) := by
    unfold sqNorm
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (idx0 i)),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ (idx1 i)⟩)]
    rw [← Finset.add_sum_erase _ (fun r => (c r) ^ 2) (Finset.mem_univ (idx0 i)),
      ← Finset.add_sum_erase _ (fun r => (c r) ^ 2) (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ (idx1 i)⟩)]
    have hrest : ∑ r ∈ (Finset.univ.erase (idx0 i)).erase (idx1 i), (e r) ^ 2 =
        ∑ r ∈ (Finset.univ.erase (idx0 i)).erase (idx1 i), (c r) ^ 2 :=
      Finset.sum_congr rfl fun r hr => by
        rw [Finset.mem_erase] at hr; rw [hother r (Finset.ne_of_mem_erase hr.2) hr.1]
    rw [hrest]
    have he1 : e (idx1 i) = c (idx0 i) + c (idx1 i) - e (idx0 i) := by omega
    rw [he1]; ring
  have hprod_le : (e (idx0 i) - c (idx0 i)) * (e (idx0 i) - c (idx1 i)) ≤ 0 := by
    rcases le_total (c (idx0 i)) (c (idx1 i)) with hcmp | hcmp
    · have h1 : c (idx0 i) ≤ e (idx0 i) := by omega
      have h2 : e (idx0 i) ≤ c (idx1 i) := by omega
      nlinarith
    · have h1 : c (idx1 i) ≤ e (idx0 i) := by omega
      have h2 : e (idx0 i) ≤ c (idx0 i) := by omega
      nlinarith
  refine ⟨hdom, by linarith, ?_⟩
  constructor
  · intro heq
    have h0 : (e (idx0 i) - c (idx0 i)) * (e (idx0 i) - c (idx1 i)) = 0 := by linarith
    rcases mul_eq_zero.mp h0 with h1 | h2
    · left; ext r
      by_cases hr0 : r = idx0 i
      · subst hr0; omega
      · by_cases hr1 : r = idx1 i
        · subst hr1; omega
        · exact hother r hr0 hr1
    · right; ext r
      simp only [swapExp_apply]
      by_cases hr0 : r = idx0 i
      · subst hr0; rw [swapVar_idx0]; omega
      · by_cases hr1 : r = idx1 i
        · subst hr1; rw [swapVar_idx1]; omega
        · rw [swapVar_other i r hr0 hr1]; exact hother r hr0 hr1
  · rintro (rfl | rfl)
    · rfl
    · exact sameMultiset_sqNorm (sameMultiset_swapExp i c)

/-!
### Support of `omegaT n`
-/

def IsPosRootSeries {n : ℕ} (P : PS n) : Prop :=
  (∀ d q, lpCoeff (PowerSeries.coeff d P) q ≠ 0 →
    totalSum q = 0 ∧ (∀ k ≤ n, 0 ≤ prefSum q k) ∧ (q = 0 → d = 0)) ∧
  lpCoeff (PowerSeries.coeff 0 P) 0 = 1

lemma lpCoeff_mul_sum {n : ℕ} (f g : LP n) (q : Exp n) :
    lpCoeff (f * g) q =
      ∑ a ∈ f.coeff.support, f.coeff a * g.coeff (q - a) := by
  have hf : f = ∑ a ∈ f.coeff.support, AddMonoidAlgebra.single a (f.coeff a) := by
    apply lp_ext; intro x
    have hsum : ∀ (s : Finset (Exp n)) (h : Exp n → LP n),
        lpCoeff (∑ a ∈ s, h a) x = ∑ a ∈ s, lpCoeff (h a) x := by
      intro s h; induction s using Finset.cons_induction with
      | empty => simp [lpCoeff_zero]
      | cons y s hy ih => rw [Finset.sum_cons, Finset.sum_cons, lpCoeff_add, ih]
    rw [hsum]
    simp_rw [lpCoeff_single]
    by_cases hx : x ∈ f.coeff.support
    · rw [Finset.sum_eq_single x]
      · simp [lpCoeff]
      · intro b _ hbx; simp [hbx]
      · intro h; exact absurd hx h
    · have hx0 : f.coeff x = 0 := Finsupp.notMem_support_iff.mp hx
      rw [lpCoeff, hx0]
      refine (Finset.sum_eq_zero fun b hb => ?_).symm
      have hbx : b ≠ x := fun e => hx (e ▸ hb)
      simp [hbx]
  conv_lhs => rw [hf]
  rw [Finset.sum_mul]
  have hsum : ∀ (s : Finset (Exp n)) (h : Exp n → LP n),
      lpCoeff (∑ a ∈ s, h a) q = ∑ a ∈ s, lpCoeff (h a) q := by
    intro s h; induction s using Finset.cons_induction with
    | empty => simp [lpCoeff_zero]
    | cons y s hy ih => rw [Finset.sum_cons, Finset.sum_cons, lpCoeff_add, ih]
  rw [hsum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hs : AddMonoidAlgebra.single a (f.coeff a) = f.coeff a • lpMonom a := by
    simp [lpMonom, AddMonoidAlgebra.smul_single]
  rw [hs, smul_mul_assoc, lpCoeff_smul, lpMonom_mul_coeff]

lemma isPosRootSeries_one {n : ℕ} : IsPosRootSeries (1 : PS n) := by
  refine ⟨fun d q hq => ?_, ?_⟩
  · cases d with
    | zero =>
      simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_one] at hq
      have h1 : (1 : LP n) = AddMonoidAlgebra.single (0 : Exp n) 1 := rfl
      rw [h1, lpCoeff_single] at hq
      have hq0 : q = 0 := by by_contra hne; simp [Ne.symm hne] at hq
      subst hq0; exact ⟨totalSum_zero, fun k _ => by simp [prefSum], fun _ => rfl⟩
    | succ d =>
      simp only [PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte, lpCoeff_zero, ne_eq, not_true_eq_false] at hq
  · simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_one]
    exact lpCoeff_single 0 0 1 |>.trans (by simp)

lemma lpRatio_pow {n : ℕ} (i j : Fin n) (m : ℕ) :
    lpRatio i j ^ m = lpMonom ((m : ℤ) • (unitExp i - unitExp j)) := by
  induction m with
  | zero => simp [lpMonom_zero]
  | succ m ih =>
    rw [pow_succ, ih, lpRatio, lpMonom_mul]
    congr 1; ext k; simp; ring

lemma isPosRootSeries_omegaFac {n : ℕ} {i j : Fin n} (hij : i < j) :
    IsPosRootSeries (omegaFac i j) := by
  have hunit : ∀ m : ℕ, totalSum ((m : ℤ) • (unitExp i - unitExp j)) = 0 ∧
      (∀ k ≤ n, 0 ≤ prefSum ((m : ℤ) • (unitExp i - unitExp j)) k) ∧
      ((m : ℤ) • (unitExp i - unitExp j) = 0 → m = 0) := by
    intro m
    have hne : i ≠ j := ne_of_lt hij
    refine ⟨?_, ?_, ?_⟩
    · unfold totalSum
      simp only [Pi.smul_apply, Pi.sub_apply, unitExp, Pi.single_apply, smul_eq_mul,
        mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp
    · intro k _
      unfold prefSum
      simp only [Pi.smul_apply, Pi.sub_apply, unitExp, Pi.single_apply, smul_eq_mul,
        mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hsum_i : ∑ r ∈ Finset.univ.filter (fun r : Fin n => r.val < k), (if r = i then (1 : ℤ) else 0) =
          if i.val < k then 1 else 0 := by
        split_ifs with h
        · rw [Finset.sum_eq_single i]
          · simp
          · intro b _ hbi; simp [hbi]
          · intro hm; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩) hm
        · refine Finset.sum_eq_zero fun b hb => ?_
          have hbi : b ≠ i := fun e => h (e ▸ (Finset.mem_filter.mp hb).2)
          simp [hbi]
      have hsum_j : ∑ r ∈ Finset.univ.filter (fun r : Fin n => r.val < k), (if r = j then (1 : ℤ) else 0) =
          if j.val < k then 1 else 0 := by
        split_ifs with h
        · rw [Finset.sum_eq_single j]
          · simp
          · intro b _ hbj; simp [hbj]
          · intro hm; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩) hm
        · refine Finset.sum_eq_zero fun b hb => ?_
          have hbj : b ≠ j := fun e => h (e ▸ (Finset.mem_filter.mp hb).2)
          simp [hbj]
      rw [hsum_i, hsum_j]
      have hij' : i.val < j.val := hij
      split_ifs <;> omega
    · intro h0
      have hi := congrFun h0 i
      simp only [Pi.smul_apply, Pi.sub_apply, unitExp, Pi.single_apply, hne, ↓reduceIte,
        sub_zero, smul_eq_mul, mul_one, Pi.zero_apply] at hi
      omega
  have hcoeff : ∀ d : ℕ, PowerSeries.coeff d (omegaFac i j) =
      lpRatio i j ^ d - lpRatio i j ^ (d + 1) := by
    intro d
    unfold omegaFac
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, sub_mul, one_mul, pow_succ']
  refine ⟨fun d q hq => ?_, ?_⟩
  · rw [hcoeff d, lpCoeff_sub, lpRatio_pow, lpRatio_pow, lpMonom, lpMonom,
      lpCoeff_single, lpCoeff_single] at hq
    by_cases h1 : ((d : ℤ) • (unitExp i - unitExp j)) = q
    · rw [← h1]
      rcases hunit d with ⟨a, b, c⟩
      exact ⟨a, b, c⟩
    · by_cases h2 : (((d + 1 : ℕ) : ℤ) • (unitExp i - unitExp j)) = q
      · rw [← h2]
        rcases hunit (d + 1) with ⟨a, b, c⟩
        exact ⟨a, b, fun h0 => absurd (c h0) (Nat.succ_ne_zero d)⟩
      · rw [if_neg h1, if_neg h2, sub_self] at hq
        exact absurd rfl hq
  · rw [hcoeff 0, lpCoeff_sub, pow_zero, pow_one, lpRatio]
    have h1 : lpCoeff (1 : LP n) 0 = 1 := by
      change lpCoeff (AddMonoidAlgebra.single (0 : Exp n) 1) 0 = 1; simp [lpCoeff_single]
    have h2 : lpCoeff (lpMonom (unitExp i - unitExp j)) 0 = 0 := by
      rw [lpMonom, lpCoeff_single]
      have hne0 : unitExp i - unitExp j ≠ 0 := by
        intro h0; have := congrFun h0 i; simp [unitExp, ne_of_lt hij] at this
      simp [hne0]
    rw [h1, h2, sub_zero]

lemma isPosRootSeries_mul {n : ℕ} {P Q : PS n}
    (hP : IsPosRootSeries P) (hQ : IsPosRootSeries Q) : IsPosRootSeries (P * Q) := by
  refine ⟨fun d q hq => ?_, ?_⟩
  · rw [PowerSeries.coeff_mul] at hq
    have hsum : ∀ (s : Finset (ℕ × ℕ)) (f : ℕ × ℕ → LP n),
        lpCoeff (∑ x ∈ s, f x) q = ∑ x ∈ s, lpCoeff (f x) q := by
      intro s f; induction s using Finset.cons_induction with
      | empty => simp [lpCoeff_zero]
      | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, lpCoeff_add, ih]
    rw [hsum] at hq
    obtain ⟨x, hx, hxq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
    rw [lpCoeff_mul_sum] at hxq
    obtain ⟨a, ha, haq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hxq
    have hPa : lpCoeff (PowerSeries.coeff x.1 P) a ≠ 0 := left_ne_zero_of_mul haq
    have hQb : lpCoeff (PowerSeries.coeff x.2 Q) (q - a) ≠ 0 := right_ne_zero_of_mul haq
    rcases hP.1 x.1 a hPa with ⟨ht1, hp1, h01⟩
    rcases hQ.1 x.2 (q - a) hQb with ⟨ht2, hp2, h02⟩
    have hq_eq : q = a + (q - a) := by abel
    have hxd : x.1 + x.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    refine ⟨?_, ?_, ?_⟩
    · rw [hq_eq, totalSum_add, ht1, ht2, add_zero]
    · intro k hk; rw [hq_eq, prefSum_add]; linarith [hp1 k hk, hp2 k hk]
    · intro hq0
      have ha0 : a = 0 := by
        apply eq_of_prefSum_eq; intro k hk
        have h1 := hp1 k hk; have h2 := hp2 k hk
        have hs : prefSum a k + prefSum (q - a) k = 0 := by
          rw [← prefSum_add, ← hq_eq, hq0]; simp [prefSum]
        rw [show prefSum (0 : Exp n) k = 0 by simp [prefSum]]; omega
      have hqa0 : q - a = 0 := by rw [hq0, ha0, sub_zero]
      have hd1 := h01 ha0; have hd2 := h02 hqa0; omega
  · rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff,
      lpCoeff_mul_sum]
    have h0mem : (0 : Exp n) ∈ (PowerSeries.coeff 0 P).coeff.support := by
      rw [Finsupp.mem_support_iff]; change lpCoeff (PowerSeries.coeff 0 P) 0 ≠ 0
      rw [hP.2]; exact one_ne_zero
    rw [Finset.sum_eq_single (0 : Exp n)]
    · rw [sub_zero]; exact (congrArg₂ (· * ·) hP.2 hQ.2).trans (mul_one 1)
    · intro a ha ha0
      by_contra hnz
      have hPa : lpCoeff (PowerSeries.coeff 0 P) a ≠ 0 := left_ne_zero_of_mul hnz
      have hQb : lpCoeff (PowerSeries.coeff 0 Q) (0 - a) ≠ 0 := right_ne_zero_of_mul hnz
      have hp1 := (hP.1 0 a hPa).2.1
      have hp2 := (hQ.1 0 (0 - a) hQb).2.1
      apply ha0; apply eq_of_prefSum_eq; intro k hk
      have h1 := hp1 k hk; have h2 := hp2 k hk
      have hsub : prefSum (0 - a) k = -prefSum a k := by rw [zero_sub, prefSum_neg]
      rw [show prefSum (0 : Exp n) k = 0 by simp [prefSum]]; omega
    · intro h; exact absurd h0mem h

lemma isPosRootSeries_omegaT (n : ℕ) : IsPosRootSeries (omegaT n) := by
  unfold omegaT
  have h : ∀ s : Finset (Fin n × Fin n), (∀ p ∈ s, p.1 < p.2) →
      IsPosRootSeries (∏ p ∈ s, omegaFac p.1 p.2) := by
    intro s; induction s using Finset.cons_induction with
    | empty => intro _; rw [Finset.prod_empty]; exact isPosRootSeries_one
    | cons p s hp ih =>
      intro hs
      rw [Finset.prod_cons]
      exact isPosRootSeries_mul
        (isPosRootSeries_omegaFac (hs p (Finset.mem_cons_self p s)))
        (ih fun q hq => hs q (Finset.mem_cons_of_mem hq))
  exact h (omegaPairs n) fun p hp => (Finset.mem_filter.mp hp).2

/-!
### Support and orbit-leading behavior of `piLP`, `piHatLP`, `opT`, `opTtilde`
-/

lemma piLPMonom_support {n : ℕ} (i : Fin (n - 1)) (c e : Exp n)
    (he : lpCoeff (piLPMonom i c) e ≠ 0) :
    DomLe (domSort e) (domSort c) ∧ sqNorm e ≤ sqNorm c ∧
      (sqNorm e = sqNorm c ↔ e = c ∨ e = swapExp i c) := by
  have hsum : ∀ (s : Finset ℕ) (f : ℕ → LP n),
      lpCoeff (∑ k ∈ s, f k) e = ∑ k ∈ s, lpCoeff (f k) e := by
    intro s f; induction s using Finset.cons_induction with
    | empty => simp [lpCoeff_zero]
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, lpCoeff_add, ih]
  have hne : idx0 i ≠ idx1 i := idx0_ne_idx1 i
  unfold piLPMonom at he
  dsimp only at he
  split_ifs at he with hvu
  · rw [hsum] at he
    obtain ⟨k, hk, hke⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    rw [Finset.mem_range] at hk
    rw [lpMonom, lpCoeff_single] at hke
    have heq : (fun j => if j = idx0 i then c (idx0 i) - (k : ℤ)
        else if j = idx1 i then c (idx1 i) + (k : ℤ) else c j) = e := by
      by_contra h; exact hke (if_neg h)
    subst heq
    apply convex_step_dom_sqNorm i c
    · intro r h0 h1; simp [h0, h1]
    · simp [hne.symm]
    · simp only [↓reduceIte]; omega
    · simp only [↓reduceIte]; omega
  · rw [lpCoeff_neg, hsum] at he
    have he' : ∑ k ∈ Finset.range (c (idx1 i) - c (idx0 i) - 1).toNat,
        lpCoeff (lpMonom fun j => if j = idx0 i then c (idx1 i) - 1 - (k : ℤ)
          else if j = idx1 i then c (idx0 i) + 1 + (k : ℤ) else c j) e ≠ 0 := by
      intro h0; exact he (by rw [h0, neg_zero])
    obtain ⟨k, hk, hke⟩ := Finset.exists_ne_zero_of_sum_ne_zero he'
    rw [Finset.mem_range] at hk
    rw [lpMonom, lpCoeff_single] at hke
    have heq : (fun j => if j = idx0 i then c (idx1 i) - 1 - (k : ℤ)
        else if j = idx1 i then c (idx0 i) + 1 + (k : ℤ) else c j) = e := by
      by_contra h; exact hke (if_neg h)
    subst heq
    apply convex_step_dom_sqNorm i c
    · intro r h0 h1; simp [h0, h1]
    · simp [hne.symm]; ring
    · simp only [↓reduceIte]; omega
    · simp only [↓reduceIte]; omega

lemma piHatLP_lpMonom_support {n : ℕ} (i : Fin (n - 1)) (c e : Exp n)
    (he : lpCoeff (piHatLP i (lpMonom c)) e ≠ 0) :
    DomLe (domSort e) (domSort c) ∧ sqNorm e ≤ sqNorm c ∧
      (sqNorm e = sqNorm c ↔ e = c ∨ e = swapExp i c) := by
  rw [piHatLP_apply, piLP_lpMonom, lpCoeff_sub] at he
  by_cases h1 : lpCoeff (piLPMonom i c) e ≠ 0
  · exact piLPMonom_support i c e h1
  · push Not at h1; rw [h1, zero_sub, neg_ne_zero, lpMonom, lpCoeff_single] at he
    have heq : c = e := by by_contra h; exact he (if_neg h)
    subst heq
    exact ⟨DomLe.refl _, le_rfl, ⟨fun _ => Or.inl rfl, fun _ => rfl⟩⟩

lemma piLP_lpMonom_coeff_swap_of_gt {n : ℕ} (i : Fin (n - 1)) (c : Exp n)
    (h : c (idx1 i) < c (idx0 i)) :
    lpCoeff (piLPMonom i c) (swapExp i c) = 1 := by
  have hsum : ∀ (s : Finset ℕ) (f : ℕ → LP n),
      lpCoeff (∑ k ∈ s, f k) (swapExp i c) = ∑ k ∈ s, lpCoeff (f k) (swapExp i c) := by
    intro s f; induction s using Finset.cons_induction with
    | empty => simp [lpCoeff_zero]
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, lpCoeff_add, ih]
  unfold piLPMonom
  rw [if_pos (le_of_lt h), hsum]
  set m := (c (idx0 i) - c (idx1 i)).toNat
  have hm_mem : m ∈ Finset.range m.succ := Finset.mem_range.mpr (Nat.lt_succ_self m)
  rw [Finset.sum_eq_single m]
  · rw [lpMonom, lpCoeff_single, if_pos]
    ext j; simp only [swapExp_apply]
    by_cases h0 : j = idx0 i
    · subst h0; simp only [↓reduceIte, swapVar_idx0]; omega
    · by_cases h1 : j = idx1 i
      · subst h1; simp only [h0, ↓reduceIte, swapVar_idx1]; omega
      · simp [h0, h1, swapVar_other i j h0 h1]
  · intro k hk hkm
    rw [lpMonom, lpCoeff_single, if_neg]
    intro heq
    have h0 := congrFun heq (idx0 i)
    simp only [↓reduceIte, swapExp_apply, swapVar_idx0] at h0
    omega
  · intro hm; exact absurd hm_mem hm

lemma piHatLP_lpMonom_coeff_swap_of_gt {n : ℕ} (i : Fin (n - 1)) (c : Exp n)
    (h : c (idx1 i) < c (idx0 i)) :
    lpCoeff (piHatLP i (lpMonom c)) (swapExp i c) = 1 := by
  rw [piHatLP_apply, piLP_lpMonom, lpCoeff_sub, piLP_lpMonom_coeff_swap_of_gt i c h,
    lpMonom, lpCoeff_single, if_neg]
  · simp
  · intro heq
    have h0 := congrFun heq (idx0 i)
    simp only [swapExp_apply, swapVar_idx0] at h0
    omega

lemma piLP_support {n : ℕ} (i : Fin (n - 1)) (f : LP n) (e : Exp n)
    (he : lpCoeff (piLP i f) e ≠ 0) :
    ∃ c : Exp n, lpCoeff f c ≠ 0 ∧ DomLe (domSort e) (domSort c) ∧ sqNorm e ≤ sqNorm c ∧
      (sqNorm e = sqNorm c ↔ e = c ∨ e = swapExp i c) := by
  have hlin : lpCoeff (piLP i f) e =
      ∑ c ∈ f.coeff.support, f.coeff c * lpCoeff (piLPMonom i c) e := by
    change lpCoeff (f.coeff.sum (fun c d => d • piLPMonom i c)) e = _
    rw [Finsupp.sum]
    have hsum : ∀ (s : Finset (Exp n)) (g : Exp n → LP n),
        lpCoeff (∑ c ∈ s, g c) e = ∑ c ∈ s, lpCoeff (g c) e := by
      intro s g; induction s using Finset.cons_induction with
      | empty => simp [lpCoeff_zero]
      | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, lpCoeff_add, ih]
    rw [hsum]
    refine Finset.sum_congr rfl fun c _ => lpCoeff_smul _ _ _
  rw [hlin] at he
  obtain ⟨c, hc, hce⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  exact ⟨c, left_ne_zero_of_mul hce, piLPMonom_support i c e (right_ne_zero_of_mul hce)⟩

lemma piHatLP_support {n : ℕ} (i : Fin (n - 1)) (f : LP n) (e : Exp n)
    (he : lpCoeff (piHatLP i f) e ≠ 0) :
    ∃ c : Exp n, lpCoeff f c ≠ 0 ∧ DomLe (domSort e) (domSort c) ∧ sqNorm e ≤ sqNorm c ∧
      (sqNorm e = sqNorm c ↔ e = c ∨ e = swapExp i c) := by
  rw [piHatLP_apply, lpCoeff_sub] at he
  by_cases h1 : lpCoeff (piLP i f) e ≠ 0
  · exact piLP_support i f e h1
  · push Not at h1; rw [h1, zero_sub, neg_ne_zero] at he
    exact ⟨e, he, DomLe.refl _, le_rfl, ⟨fun _ => Or.inl rfl, fun _ => rfl⟩⟩

lemma expInvCount_swapExp_le {n : ℕ} (i : Fin (n - 1)) (c : Exp n) :
    expInvCount (swapExp i c) ≤ expInvCount c + 1 := by
  rcases lt_trichotomy (c (idx0 i)) (c (idx1 i)) with hlt | heq | hgt
  · have := expInvCount_swapExp i c hlt; omega
  · rw [swapExp_eq_self_of_eq heq]; omega
  · have hlt' : swapExp i c (idx0 i) < swapExp i c (idx1 i) := by
      simp [swapExp_apply, swapVar_idx0, swapVar_idx1, hgt]
    have := expInvCount_swapExp i (swapExp i c) hlt'
    rw [swapExp_invol] at this; omega

/-- Exact `coeff d (opT i P)` formula. -/
lemma coeff_opT {n : ℕ} (i : Fin (n - 1)) (P : PS n) (d : ℕ) :
    PowerSeries.coeff d (opT i P) =
      match d with
      | 0 => piHatLP i (PowerSeries.coeff 0 P)
      | m + 1 => piHatLP i (PowerSeries.coeff (m + 1) P) -
          piHatLP i (PowerSeries.coeff m P) + lpSwap i (PowerSeries.coeff m P) := by
  change PowerSeries.coeff d ((1 - PowerSeries.X) * psPiHat i P + PowerSeries.X * psSwap i P) = _
  rw [sub_mul, one_mul, map_add, map_sub]
  cases d with
  | zero =>
    simp [psPiHat, psMapLP_coeff]
  | succ m =>
    simp [PowerSeries.coeff_succ_X_mul, psPiHat, psSwap, psMapLP_coeff]

lemma coeff_opTtilde {n : ℕ} (i : Fin (n - 1)) (P : PS n) (d : ℕ) :
    PowerSeries.coeff d (opTtilde i P) =
      match d with
      | 0 => piLP i (PowerSeries.coeff 0 P)
      | m + 1 => piLP i (PowerSeries.coeff (m + 1) P) -
          piLP i (PowerSeries.coeff m P) + lpSwap i (PowerSeries.coeff m P) := by
  change PowerSeries.coeff d ((1 - PowerSeries.X) * psPi i P + PowerSeries.X * psSwap i P) = _
  rw [sub_mul, one_mul, map_add, map_sub]
  cases d with
  | zero =>
    simp [psPi, psMapLP_coeff]
  | succ m =>
    simp [PowerSeries.coeff_succ_X_mul, psPi, psSwap, psMapLP_coeff]

/-- Support predicate on `PS n`: `c` appears with nonzero coefficient at some power of `t`. -/
def psSupp {n : ℕ} (P : PS n) (c : Exp n) : Prop :=
  ∃ d : ℕ, lpCoeff (PowerSeries.coeff d P) c ≠ 0

lemma opT_preserves_bounds {n : ℕ} (i : Fin (n - 1)) {P : PS n} {lam : Exp n} {M : ℤ} {k : ℕ}
    (hP : ∀ c, psSupp P c →
      DomLe (domSort c) lam ∧ sqNorm c ≤ M ∧ (sqNorm c = M → expInvCount c ≤ k)) :
    ∀ e, psSupp (opT i P) e →
      DomLe (domSort e) lam ∧ sqNorm e ≤ M ∧ (sqNorm e = M → expInvCount e ≤ k + 1) := by
  rintro e ⟨d, hd⟩
  rw [coeff_opT] at hd
  have hstep_piHat : ∀ f : LP n, (∀ c, lpCoeff f c ≠ 0 →
      DomLe (domSort c) lam ∧ sqNorm c ≤ M ∧ (sqNorm c = M → expInvCount c ≤ k)) →
      lpCoeff (piHatLP i f) e ≠ 0 →
      DomLe (domSort e) lam ∧ sqNorm e ≤ M ∧ (sqNorm e = M → expInvCount e ≤ k + 1) := by
    intro f hf hne
    obtain ⟨c, hfc, hdom, hsq, hsqeq⟩ := piHatLP_support i f e hne
    rcases hf c hfc with ⟨hdomc, hsqc, hinv⟩
    refine ⟨DomLe.trans hdom hdomc, le_trans hsq hsqc, fun heM => ?_⟩
    have hcM : sqNorm c = M := le_antisymm hsqc (heM ▸ hsq)
    have hinv_c : expInvCount c ≤ k := hinv hcM
    rcases hsqeq.mp (by omega) with rfl | rfl
    · omega
    · exact le_trans (expInvCount_swapExp_le i c) (Nat.add_le_add_right hinv_c 1)
  have hstep_swap : ∀ f : LP n, (∀ c, lpCoeff f c ≠ 0 →
      DomLe (domSort c) lam ∧ sqNorm c ≤ M ∧ (sqNorm c = M → expInvCount c ≤ k)) →
      lpCoeff (lpSwap i f) e ≠ 0 →
      DomLe (domSort e) lam ∧ sqNorm e ≤ M ∧ (sqNorm e = M → expInvCount e ≤ k + 1) := by
    intro f hf hne
    rw [lpSwap_coeff] at hne
    rcases hf (swapExp i e) hne with ⟨hdomc, hsqc, hinv⟩
    rw [domSort_swapExp] at hdomc
    rw [sameMultiset_sqNorm (sameMultiset_swapExp i e)] at hsqc hinv
    refine ⟨hdomc, hsqc, fun heM => ?_⟩
    have hinv_s := hinv heM
    have hle := expInvCount_swapExp_le i (swapExp i e)
    rw [swapExp_invol] at hle
    omega
  cases d with
  | zero => exact hstep_piHat _ (fun c hc => hP c ⟨0, hc⟩) hd
  | succ m =>
    rw [lpCoeff_add, lpCoeff_sub] at hd
    by_cases h1 : lpCoeff (piHatLP i (PowerSeries.coeff (m + 1) P)) e ≠ 0
    · exact hstep_piHat _ (fun c hc => hP c ⟨m + 1, hc⟩) h1
    · by_cases h2 : lpCoeff (piHatLP i (PowerSeries.coeff m P)) e ≠ 0
      · exact hstep_piHat _ (fun c hc => hP c ⟨m, hc⟩) h2
      · push Not at h1 h2
        have h3 : lpCoeff (lpSwap i (PowerSeries.coeff m P)) e ≠ 0 := by omega
        exact hstep_swap _ (fun c hc => hP c ⟨m, hc⟩) h3

lemma opTtilde_preserves_bounds {n : ℕ} (i : Fin (n - 1)) {P : PS n} {lam : Exp n} {M : ℤ} {k : ℕ}
    (hP : ∀ c, psSupp P c →
      DomLe (domSort c) lam ∧ sqNorm c ≤ M ∧ (sqNorm c = M → expInvCount c ≤ k)) :
    ∀ e, psSupp (opTtilde i P) e →
      DomLe (domSort e) lam ∧ sqNorm e ≤ M ∧ (sqNorm e = M → expInvCount e ≤ k + 1) := by
  rintro e ⟨d, hd⟩
  rw [opTtilde_eq] at hd
  rw [map_add, lpCoeff_add] at hd
  by_cases h1 : lpCoeff (PowerSeries.coeff d (opT i P)) e ≠ 0
  · exact opT_preserves_bounds i hP e ⟨d, h1⟩
  · push Not at h1
    have h2 : lpCoeff (PowerSeries.coeff d ((1 - PowerSeries.X) * P)) e ≠ 0 := by omega
    rw [sub_mul, one_mul, map_sub, lpCoeff_sub] at h2
    cases d with
    | zero =>
      simp only [PowerSeries.coeff_zero_X_mul, lpCoeff_zero, sub_zero] at h2
      rcases hP e ⟨0, h2⟩ with ⟨a, b, c⟩
      exact ⟨a, b, fun h => Nat.le_succ_of_le (c h)⟩
    | succ m =>
      rw [PowerSeries.coeff_succ_X_mul] at h2
      by_cases ha : lpCoeff (PowerSeries.coeff (m + 1) P) e ≠ 0
      · rcases hP e ⟨m + 1, ha⟩ with ⟨a, b, c⟩
        exact ⟨a, b, fun h => Nat.le_succ_of_le (c h)⟩
      · push Not at ha
        have hb : lpCoeff (PowerSeries.coeff m P) e ≠ 0 := by omega
        rcases hP e ⟨m, hb⟩ with ⟨a, b, c⟩
        exact ⟨a, b, fun h => Nat.le_succ_of_le (c h)⟩

/-- Exact leading coefficient propagation under `opT i` and `opTtilde i` on a descent `c₀(i) > c₀(i+1)`. -/
lemma opT_orbit_leading {n : ℕ} (i : Fin (n - 1)) {P : PS n} {M : ℤ} {k : ℕ} {c₀ : Exp n}
    (hP : ∀ c, psSupp P c → sqNorm c ≤ M ∧ (sqNorm c = M → expInvCount c ≤ k))
    (hcM : sqNorm c₀ = M) (hck : expInvCount c₀ = k) (hdesc : c₀ (idx1 i) < c₀ (idx0 i)) :
    ∀ d : ℕ, lpCoeff (PowerSeries.coeff d (opT i P)) (swapExp i c₀) =
      lpCoeff (PowerSeries.coeff d P) c₀ := by
  set c₁ := swapExp i c₀
  have hc₁_inv : expInvCount c₁ = k + 1 := by
    have hlt : c₁ (idx0 i) < c₁ (idx1 i) := by
      simp [c₁, swapExp_apply, swapVar_idx0, swapVar_idx1, hdesc]
    have := expInvCount_swapExp i c₁ hlt
    rw [show swapExp i c₁ = c₀ from swapExp_invol i c₀, hck] at this
    omega
  have hc₁_sq : sqNorm c₁ = M := by
    rw [← hcM]; exact sameMultiset_sqNorm (sameMultiset_swapExp i c₀)
  have hpiHat_eq : ∀ f : LP n, (∀ c, lpCoeff f c ≠ 0 → sqNorm c ≤ M ∧ (sqNorm c = M → expInvCount c ≤ k)) →
      lpCoeff (piHatLP i f) c₁ = lpCoeff f c₀ := by
    intro f hf
    have hc₁_zero : lpCoeff f c₁ = 0 := by
      by_contra hnz
      have := (hf c₁ hnz).2 hc₁_sq; omega
    rw [piHatLP_apply, lpCoeff_sub, hc₁_zero, sub_zero]
    have hlin : lpCoeff (piLP i f) c₁ =
        ∑ c ∈ f.coeff.support, f.coeff c * lpCoeff (piLPMonom i c) c₁ := by
      change lpCoeff (f.coeff.sum (fun c d => d • piLPMonom i c)) c₁ = _
      rw [Finsupp.sum]
      have hsum : ∀ (s : Finset (Exp n)) (g : Exp n → LP n),
          lpCoeff (∑ c ∈ s, g c) c₁ = ∑ c ∈ s, lpCoeff (g c) c₁ := by
        intro s g; induction s using Finset.cons_induction with
        | empty => simp [lpCoeff_zero]
        | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, lpCoeff_add, ih]
      rw [hsum]
      refine Finset.sum_congr rfl fun c _ => lpCoeff_smul _ _ _
    rw [hlin]
    by_cases hmem : c₀ ∈ f.coeff.support
    · rw [Finset.sum_eq_single c₀]
      · rw [piLP_lpMonom_coeff_swap_of_gt i c₀ hdesc, mul_one]
      · intro c hc hne
        by_contra hnz
        have hfc : lpCoeff f c ≠ 0 := left_ne_zero_of_mul hnz
        have hpi : lpCoeff (piLPMonom i c) c₁ ≠ 0 := right_ne_zero_of_mul hnz
        rcases piLPMonom_support i c c₁ hpi with ⟨_, hsq, hsqeq⟩
        rcases hf c hfc with ⟨hcM_le, hinv_c⟩
        have hce : sqNorm c₁ = sqNorm c := le_antisymm hsq (by omega)
        rcases hsqeq.mp hce with rfl | heq
        · have := hinv_c (by omega); omega
        · apply hne; have := congrArg (swapExp i) heq
          simpa [c₁, swapExp_invol] using this.symm
      · intro h; exact absurd hmem h
    · have hf0 : lpCoeff f c₀ = 0 := Finsupp.notMem_support_iff.mp hmem
      rw [hf0]
      refine Finset.sum_eq_zero fun c hc => ?_
      by_contra hnz
      have hfc : lpCoeff f c ≠ 0 := left_ne_zero_of_mul hnz
      have hpi : lpCoeff (piLPMonom i c) c₁ ≠ 0 := right_ne_zero_of_mul hnz
      rcases piLPMonom_support i c c₁ hpi with ⟨_, hsq, hsqeq⟩
      rcases hf c hfc with ⟨hcM_le, hinv_c⟩
      have hce : sqNorm c₁ = sqNorm c := le_antisymm hsq (by omega)
      rcases hsqeq.mp hce with rfl | heq
      · have := hinv_c (by omega); omega
      · have hc_eq : c = c₀ := by
          have := congrArg (swapExp i) heq; simpa [c₁, swapExp_invol] using this.symm
        exact hmem (hc_eq ▸ hc)
  intro d
  rw [coeff_opT]
  cases d with
  | zero => exact hpiHat_eq _ (fun c hc => hP c ⟨0, hc⟩)
  | succ m =>
    rw [lpCoeff_add, lpCoeff_sub, hpiHat_eq _ (fun c hc => hP c ⟨m + 1, hc⟩),
      hpiHat_eq _ (fun c hc => hP c ⟨m, hc⟩), lpSwap_coeff]
    change lpCoeff (PowerSeries.coeff (m + 1) P) c₀ - lpCoeff (PowerSeries.coeff m P) c₀ +
        lpCoeff (PowerSeries.coeff m P) (swapExp i (swapExp i c₀)) = _
    rw [swapExp_invol]; ring

lemma opTtilde_orbit_leading {n : ℕ} (i : Fin (n - 1)) {P : PS n} {M : ℤ} {k : ℕ} {c₀ : Exp n}
    (hP : ∀ c, psSupp P c → sqNorm c ≤ M ∧ (sqNorm c = M → expInvCount c ≤ k))
    (hcM : sqNorm c₀ = M) (hck : expInvCount c₀ = k) (hdesc : c₀ (idx1 i) < c₀ (idx0 i)) :
    ∀ d : ℕ, lpCoeff (PowerSeries.coeff d (opTtilde i P)) (swapExp i c₀) =
      lpCoeff (PowerSeries.coeff d P) c₀ := by
  intro d
  rw [opTtilde_eq, map_add, lpCoeff_add, opT_orbit_leading i hP hcM hck hdesc d]
  have hc₁_zero : ∀ m : ℕ, lpCoeff (PowerSeries.coeff m P) (swapExp i c₀) = 0 := by
    intro m; by_contra hnz
    have hlt : swapExp i c₀ (idx0 i) < swapExp i c₀ (idx1 i) := by
      simp [swapExp_apply, swapVar_idx0, swapVar_idx1, hdesc]
    have hinv := expInvCount_swapExp i (swapExp i c₀) hlt
    rw [swapExp_invol, hck] at hinv
    have hsq : sqNorm (swapExp i c₀) = M := by
      rw [← hcM]; exact sameMultiset_sqNorm (sameMultiset_swapExp i c₀)
    have := (hP (swapExp i c₀) ⟨m, hnz⟩).2 hsq
    omega
  have h0 : lpCoeff (PowerSeries.coeff d ((1 - PowerSeries.X) * P)) (swapExp i c₀) = 0 := by
    rw [sub_mul, one_mul, map_sub, lpCoeff_sub]
    cases d with
    | zero => rw [PowerSeries.coeff_zero_X_mul, lpCoeff_zero, sub_zero, hc₁_zero 0]
    | succ m => rw [PowerSeries.coeff_succ_X_mul, hc₁_zero (m + 1), hc₁_zero m, sub_zero]
  rw [h0, add_zero]

/-- Support bounds and unit leading coefficient for `E_w0` and `E_id`. -/
lemma E_w0_bounds_and_leading {n : ℕ} (a : Exp n) :
    (∀ c, psSupp (E_w0 a) c →
      DomLe (domSort c) (domSort a) ∧ sqNorm c ≤ sqNorm a ∧
        (sqNorm c = sqNorm a → expInvCount c ≤ expInvCount a)) ∧
    (∀ d : ℕ, lpCoeff (PowerSeries.coeff d (E_w0 a)) a = if d = 0 then 1 else 0) := by
  suffices H : ∀ m : ℕ, ∀ a : Exp n, expInvCount a ≤ m →
      (∀ c, psSupp (E_w0 a) c →
        DomLe (domSort c) (domSort a) ∧ sqNorm c ≤ sqNorm a ∧
          (sqNorm c = sqNorm a → expInvCount c ≤ expInvCount a)) ∧
      (∀ d : ℕ, lpCoeff (PowerSeries.coeff d (E_w0 a)) a = if d = 0 then 1 else 0) from
    H (expInvCount a) a le_rfl
  intro m; induction m with
  | zero =>
    intro a hm
    have h0 : expInvCount a = 0 := Nat.eq_zero_of_le_zero hm
    have hant := (expInvCount_eq_zero_iff a).mp h0
    rw [E_w0_antitone hant]
    refine ⟨?_, ?_⟩
    · rintro c ⟨d, hd⟩
      cases d with
      | zero =>
        simp only [PowerSeries.coeff_zero_C, lpMonom, lpCoeff_single] at hd
        have heq : a = c := by by_contra h; exact hd (if_neg h)
        subst heq; exact ⟨DomLe.refl _, le_rfl, fun _ => le_rfl⟩
      | succ d => simp [lpCoeff_zero] at hd
    · intro d; cases d with
      | zero => simp [lpMonom, lpCoeff_single]
      | succ d => simp [lpCoeff_zero]
  | succ m ih =>
    intro a hm
    cases h : firstExpAscent a with
    | none =>
      have hant := firstExpAscent_none h
      exact ih a (by rw [(expInvCount_eq_zero_iff a).mpr hant]; omega)
    | some i =>
      have hlt := firstExpAscent_some h
      have hcnt : expInvCount (swapExp i a) + 1 = expInvCount a := expInvCount_swapExp i a hlt
      rcases ih (swapExp i a) (by omega) with ⟨hb, hl⟩
      have hE : E_w0 a = opT i (E_w0 (swapExp i a)) := E_w0_ascent i hlt
      have hsq_eq : sqNorm (swapExp i a) = sqNorm a := sameMultiset_sqNorm (sameMultiset_swapExp i a)
      have hdom_eq : domSort (swapExp i a) = domSort a := domSort_swapExp i a
      rw [hE]
      refine ⟨?_, ?_⟩
      · intro c hc
        have hb' := opT_preserves_bounds i hb c hc
        rw [hdom_eq, hsq_eq, hcnt] at hb'
        exact hb'
      · intro d
        have hdesc : swapExp i a (idx1 i) < swapExp i a (idx0 i) := by
          simp [swapExp_apply, swapVar_idx0, swapVar_idx1, hlt]
        have hlead := opT_orbit_leading i (fun c hc => ⟨(hb c hc).2.1, (hb c hc).2.2⟩) rfl rfl hdesc d
        rw [swapExp_invol] at hlead
        rw [hlead, hl d]

lemma E_id_bounds_and_leading {n : ℕ} (a : Exp n) :
    (∀ c, psSupp (E_id a) c →
      DomLe (domSort c) (domSort a) ∧ sqNorm c ≤ sqNorm a ∧
        (sqNorm c = sqNorm a → expInvCount c ≤ expInvCount a)) ∧
    (∀ d : ℕ, lpCoeff (PowerSeries.coeff d (E_id a)) a = if d = 0 then 1 else 0) := by
  suffices H : ∀ m : ℕ, ∀ a : Exp n, expInvCount a ≤ m →
      (∀ c, psSupp (E_id a) c →
        DomLe (domSort c) (domSort a) ∧ sqNorm c ≤ sqNorm a ∧
          (sqNorm c = sqNorm a → expInvCount c ≤ expInvCount a)) ∧
      (∀ d : ℕ, lpCoeff (PowerSeries.coeff d (E_id a)) a = if d = 0 then 1 else 0) from
    H (expInvCount a) a le_rfl
  intro m; induction m with
  | zero =>
    intro a hm
    have h0 : expInvCount a = 0 := Nat.eq_zero_of_le_zero hm
    have hant := (expInvCount_eq_zero_iff a).mp h0
    rw [E_id_antitone hant]
    refine ⟨?_, ?_⟩
    · rintro c ⟨d, hd⟩
      cases d with
      | zero =>
        simp only [PowerSeries.coeff_zero_C, lpMonom, lpCoeff_single] at hd
        have heq : a = c := by by_contra h; exact hd (if_neg h)
        subst heq; exact ⟨DomLe.refl _, le_rfl, fun _ => le_rfl⟩
      | succ d => simp [lpCoeff_zero] at hd
    · intro d; cases d with
      | zero => simp [lpMonom, lpCoeff_single]
      | succ d => simp [lpCoeff_zero]
  | succ m ih =>
    intro a hm
    cases h : firstExpAscent a with
    | none =>
      have hant := firstExpAscent_none h
      exact ih a (by rw [(expInvCount_eq_zero_iff a).mpr hant]; omega)
    | some i =>
      have hlt := firstExpAscent_some h
      have hcnt : expInvCount (swapExp i a) + 1 = expInvCount a := expInvCount_swapExp i a hlt
      rcases ih (swapExp i a) (by omega) with ⟨hb, hl⟩
      have hE : E_id a = opTtilde i (E_id (swapExp i a)) := E_id_ascent i hlt
      have hsq_eq : sqNorm (swapExp i a) = sqNorm a := sameMultiset_sqNorm (sameMultiset_swapExp i a)
      have hdom_eq : domSort (swapExp i a) = domSort a := domSort_swapExp i a
      rw [hE]
      refine ⟨?_, ?_⟩
      · intro c hc
        have hb' := opTtilde_preserves_bounds i hb c hc
        rw [hdom_eq, hsq_eq, hcnt] at hb'
        exact hb'
      · intro d
        have hdesc : swapExp i a (idx1 i) < swapExp i a (idx0 i) := by
          simp [swapExp_apply, swapVar_idx0, swapVar_idx1, hlt]
        have hlead := opTtilde_orbit_leading i (fun c hc => ⟨(hb c hc).2.1, (hb c hc).2.2⟩) rfl rfl hdesc d
        rw [swapExp_invol] at hlead
        rw [hlead, hl d]

/-- Reversed word of `opT` moving all operators of `E_w0 c` onto `P` across `pairT`. -/
def opTRevWord {n : ℕ} (c : Exp n) (P : PS n) : PS n :=
  match _h : firstExpAscent c with
  | none => P
  | some i => opTRevWord (swapExp i c) (opT i P)
termination_by expInvCount c
decreasing_by
  have hlt := firstExpAscent_some _h
  have := expInvCount_swapExp i c hlt
  omega

lemma pairT_opTRevWord {n : ℕ} (c : Exp n) (P : PS n) :
    pairT n P (E_w0 c) = pairT n (opTRevWord c P) (PowerSeries.C (lpMonom (domSort c))) := by
  suffices H : ∀ m : ℕ, ∀ c : Exp n, expInvCount c ≤ m → ∀ P : PS n,
      pairT n P (E_w0 c) = pairT n (opTRevWord c P) (PowerSeries.C (lpMonom (domSort c))) from
    H (expInvCount c) c le_rfl P
  intro m; induction m with
  | zero =>
    intro c hm P
    have hant := (expInvCount_eq_zero_iff c).mp (Nat.eq_zero_of_le_zero hm)
    have hnone := (firstExpAscent_none_iff c).mpr hant
    rw [opTRevWord, hnone, E_w0_antitone hant, domSort_of_antitone hant]
  | succ m ih =>
    intro c hm P
    rw [opTRevWord]
    cases h : firstExpAscent c with
    | none =>
      have hant := firstExpAscent_none h
      rw [E_w0_antitone hant, domSort_of_antitone hant]
    | some i =>
      dsimp only
      have hlt := firstExpAscent_some h
      have hcnt : expInvCount (swapExp i c) ≤ m := by
        have := expInvCount_swapExp i c hlt; omega
      rw [E_w0_ascent i hlt, ← pairT_opT_selfAdj i, ih (swapExp i c) hcnt (opT i P),
        domSort_swapExp i c]

lemma opTRevWord_bounds {n : ℕ} (c : Exp n) (P : PS n) {lam : Exp n} {M : ℤ} {k : ℕ}
    (hP : ∀ e, psSupp P e →
      DomLe (domSort e) lam ∧ sqNorm e ≤ M ∧ (sqNorm e = M → expInvCount e ≤ k)) :
    ∀ e, psSupp (opTRevWord c P) e →
      DomLe (domSort e) lam ∧ sqNorm e ≤ M ∧ (sqNorm e = M → expInvCount e ≤ k + expInvCount c) := by
  suffices H : ∀ m : ℕ, ∀ c : Exp n, expInvCount c ≤ m → ∀ P : PS n, ∀ k : ℕ,
      (∀ e, psSupp P e →
        DomLe (domSort e) lam ∧ sqNorm e ≤ M ∧ (sqNorm e = M → expInvCount e ≤ k)) →
      ∀ e, psSupp (opTRevWord c P) e →
        DomLe (domSort e) lam ∧ sqNorm e ≤ M ∧ (sqNorm e = M → expInvCount e ≤ k + expInvCount c) from
    H (expInvCount c) c le_rfl P k hP
  intro m; induction m with
  | zero =>
    intro c hm P k hP e he
    have h0 : expInvCount c = 0 := Nat.eq_zero_of_le_zero hm
    have hnone := (firstExpAscent_none_iff c).mpr ((expInvCount_eq_zero_iff c).mp h0)
    rw [opTRevWord, hnone] at he
    rw [h0, add_zero]; exact hP e he
  | succ m ih =>
    intro c hm P k hP e he
    rw [opTRevWord] at he
    cases h : firstExpAscent c with
    | none =>
      rw [h] at he; dsimp only at he
      have h0 := (expInvCount_eq_zero_iff c).mpr (firstExpAscent_none h)
      rw [h0, add_zero]; exact hP e he
    | some i =>
      rw [h] at he; dsimp only at he
      have hlt := firstExpAscent_some h
      have hcnt := expInvCount_swapExp i c hlt
      have hP' := opT_preserves_bounds i hP
      have hres := ih (swapExp i c) (by omega) (opT i P) (k + 1) hP' e he
      refine ⟨hres.1, hres.2.1, fun heM => ?_⟩
      have := hres.2.2 heM; omega

lemma opTRevWord_leading {n : ℕ} (c : Exp n) (P : PS n)
    (hP : ∀ e, psSupp P e → sqNorm e ≤ sqNorm c ∧ (sqNorm e = sqNorm c → expInvCount e ≤ expInvCount (-c)))
    (hl : ∀ d : ℕ, lpCoeff (PowerSeries.coeff d P) (-c) = if d = 0 then 1 else 0) :
    ∀ d : ℕ, lpCoeff (PowerSeries.coeff d (opTRevWord c P)) (-domSort c) = if d = 0 then 1 else 0 := by
  suffices H : ∀ m : ℕ, ∀ c : Exp n, expInvCount c ≤ m → ∀ P : PS n,
      (∀ e, psSupp P e → sqNorm e ≤ sqNorm c ∧ (sqNorm e = sqNorm c → expInvCount e ≤ expInvCount (-c))) →
      (∀ d : ℕ, lpCoeff (PowerSeries.coeff d P) (-c) = if d = 0 then 1 else 0) →
      ∀ d : ℕ, lpCoeff (PowerSeries.coeff d (opTRevWord c P)) (-domSort c) = if d = 0 then 1 else 0 from
    H (expInvCount c) c le_rfl P hP hl
  intro m; induction m with
  | zero =>
    intro c hm P _ hl d
    have hant := (expInvCount_eq_zero_iff c).mp (Nat.eq_zero_of_le_zero hm)
    have hnone := (firstExpAscent_none_iff c).mpr hant
    rw [opTRevWord, hnone, domSort_of_antitone hant]
    exact hl d
  | succ m ih =>
    intro c hm P hP hl d
    rw [opTRevWord]
    cases h : firstExpAscent c with
    | none =>
      have hant := firstExpAscent_none h
      rw [domSort_of_antitone hant]; exact hl d
    | some i =>
      dsimp only
      have hlt := firstExpAscent_some h
      have hcnt := expInvCount_swapExp i c hlt
      have hdesc : (-c) (idx1 i) < (-c) (idx0 i) := by simp [hlt]
      have hsq_neg : sqNorm (-c) = sqNorm c := by simp [sqNorm]
      have hsq_sw : sqNorm (swapExp i c) = sqNorm c := sameMultiset_sqNorm (sameMultiset_swapExp i c)
      have hinv_sw : expInvCount (-(swapExp i c)) = expInvCount (-c) + 1 := by
        have heq : -(swapExp i c) = swapExp i (-c) := by ext r; simp [swapExp_apply]
        rw [heq]
        have hlt' : swapExp i (-c) (idx0 i) < swapExp i (-c) (idx1 i) := by
          simp [swapExp_apply, swapVar_idx0, swapVar_idx1, hlt]
        have h1 := expInvCount_swapExp i (swapExp i (-c)) hlt'
        rw [swapExp_invol] at h1; omega
      have hP' : ∀ e, psSupp (opT i P) e →
          sqNorm e ≤ sqNorm (swapExp i c) ∧
          (sqNorm e = sqNorm (swapExp i c) → expInvCount e ≤ expInvCount (-(swapExp i c))) := by
        intro e he
        -- Use opT_preserves_bounds with a trivial dummy DomLe? Simpler: reprove 3-line sqNorm/inv step via DomLe?
        -- Actually use opT_preserves_bounds with lam := domSort e? No, just check coeff_opT directly!
        rcases he with ⟨d', hd'⟩
        rw [coeff_opT] at hd'
        have hpi : ∀ f : LP n, (∀ x, lpCoeff f x ≠ 0 →
            sqNorm x ≤ sqNorm c ∧ (sqNorm x = sqNorm c → expInvCount x ≤ expInvCount (-c))) →
            lpCoeff (piHatLP i f) e ≠ 0 →
            sqNorm e ≤ sqNorm (swapExp i c) ∧
            (sqNorm e = sqNorm (swapExp i c) → expInvCount e ≤ expInvCount (-(swapExp i c))) := by
          intro f hf hne
          obtain ⟨x, hfx, _, hsq, hsqeq⟩ := piHatLP_support i f e hne
          rcases hf x hfx with ⟨hsqx, hinvx⟩
          rw [hsq_sw, hinv_sw]
          refine ⟨le_trans hsq hsqx, fun heM => ?_⟩
          have hxM : sqNorm x = sqNorm c := le_antisymm hsqx (heM ▸ hsq)
          rcases hsqeq.mp (by omega) with rfl | rfl
          · have := hinvx hxM; omega
          · exact le_trans (expInvCount_swapExp_le i x) (Nat.add_le_add_right (hinvx hxM) 1)
        have hsw : ∀ f : LP n, (∀ x, lpCoeff f x ≠ 0 →
            sqNorm x ≤ sqNorm c ∧ (sqNorm x = sqNorm c → expInvCount x ≤ expInvCount (-c))) →
            lpCoeff (lpSwap i f) e ≠ 0 →
            sqNorm e ≤ sqNorm (swapExp i c) ∧
            (sqNorm e = sqNorm (swapExp i c) → expInvCount e ≤ expInvCount (-(swapExp i c))) := by
          intro f hf hne
          rw [lpSwap_coeff] at hne
          rcases hf (swapExp i e) hne with ⟨hsqx, hinvx⟩
          rw [sameMultiset_sqNorm (sameMultiset_swapExp i e)] at hsqx hinvx
          rw [hsq_sw, hinv_sw]
          refine ⟨hsqx, fun heM => ?_⟩
          have hle := expInvCount_swapExp_le i (swapExp i e)
          rw [swapExp_invol] at hle
          have := hinvx heM; omega
        cases d' with
        | zero => exact hpi _ (fun x hx => hP x ⟨0, hx⟩) hd'
        | succ m' =>
          rw [lpCoeff_add, lpCoeff_sub] at hd'
          by_cases h1 : lpCoeff (piHatLP i (PowerSeries.coeff (m' + 1) P)) e ≠ 0
          · exact hpi _ (fun x hx => hP x ⟨m' + 1, hx⟩) h1
          · by_cases h2 : lpCoeff (piHatLP i (PowerSeries.coeff m' P)) e ≠ 0
            · exact hpi _ (fun x hx => hP x ⟨m', hx⟩) h2
            · push Not at h1 h2
              exact hsw _ (fun x hx => hP x ⟨m', hx⟩) (by omega)
      have hl' : ∀ d' : ℕ, lpCoeff (PowerSeries.coeff d' (opT i P)) (-(swapExp i c)) =
          if d' = 0 then 1 else 0 := by
        intro d'
        have heq : -(swapExp i c) = swapExp i (-c) := by ext r; simp [swapExp_apply]
        rw [heq, opT_orbit_leading i hP hsq_neg rfl hdesc d', hl d']
      rw [← domSort_swapExp i c]
      exact ih (swapExp i c) (by omega) (opT i P) hP' hl' d

/-- Base case of Hall-Littlewood duality: `Antitone a`, arbitrary `b : Exp n`. -/
lemma pairT_E_id_E_w0_base {n : ℕ} {a : Exp n} (ha : Antitone a) (b : Exp n) :
    pairT n (PowerSeries.C (lpMonom a)) (E_w0 (-b)) = if a = b then 1 else 0 := by
  have hOm := isPosRootSeries_omegaT n
  have hterm_extract : ∀ (F G : PS n) (d : ℕ),
      PowerSeries.coeff d (pairT n F G) ≠ 0 →
      ∃ (d₁ d₂ d₃ : ℕ) (e₁ e₂ q : Exp n),
        d₁ + d₂ + d₃ = d ∧ e₁ + e₂ + q = 0 ∧
        lpCoeff (PowerSeries.coeff d₁ F) e₁ ≠ 0 ∧
        lpCoeff (PowerSeries.coeff d₂ G) e₂ ≠ 0 ∧
        lpCoeff (PowerSeries.coeff d₃ (omegaT n)) q ≠ 0 := by
    intro F G d hd
    rw [pairT, psConstTerm_coeff, PowerSeries.coeff_mul] at hd
    have hsum : ∀ (s : Finset (ℕ × ℕ)) (f : ℕ × ℕ → LP n) (x : Exp n),
        lpCoeff (∑ y ∈ s, f y) x = ∑ y ∈ s, lpCoeff (f y) x := by
      intro s f x; induction s using Finset.cons_induction with
      | empty => simp [lpCoeff_zero]
      | cons y s hy ih => rw [Finset.sum_cons, Finset.sum_cons, lpCoeff_add, ih]
    rw [hsum] at hd
    obtain ⟨p, hp, hp0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
    rw [lpCoeff_mul_sum] at hp0
    obtain ⟨u, hu, hu0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp0
    have hFG : lpCoeff (PowerSeries.coeff p.1 (F * G)) u ≠ 0 := left_ne_zero_of_mul hu0
    have hq : lpCoeff (PowerSeries.coeff p.2 (omegaT n)) (0 - u) ≠ 0 := right_ne_zero_of_mul hu0
    rw [PowerSeries.coeff_mul, hsum] at hFG
    obtain ⟨r, hr, hr0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hFG
    rw [lpCoeff_mul_sum] at hr0
    obtain ⟨e₁, he₁, he₁0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hr0
    have hp_sum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hr_sum := Finset.HasAntidiagonal.mem_antidiagonal.mp hr
    refine ⟨r.1, r.2, p.2, e₁, u - e₁, 0 - u, by omega, by abel,
      left_ne_zero_of_mul he₁0, right_ne_zero_of_mul he₁0, hq⟩
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl, pairT_opTRevWord (-a) (PowerSeries.C (lpMonom a))]
    set Q := opTRevWord (-a) (PowerSeries.C (lpMonom a))
    have hC_bounds : ∀ e, psSupp (PowerSeries.C (lpMonom a)) e →
        DomLe (domSort e) a ∧ sqNorm e ≤ sqNorm a ∧ (sqNorm e = sqNorm a → expInvCount e ≤ 0) := by
      rintro e ⟨d, hd⟩
      cases d with
      | zero =>
        simp only [PowerSeries.coeff_zero_C, lpMonom, lpCoeff_single] at hd
        have heq : a = e := by by_contra h; exact hd (if_neg h)
        subst heq
        exact ⟨by rw [domSort_of_antitone ha]; exact DomLe.refl a, le_rfl,
          fun _ => by rw [(expInvCount_eq_zero_iff a).mpr ha]⟩
      | succ d => simp [lpCoeff_zero] at hd
    have hQ_bounds := opTRevWord_bounds (-a) (PowerSeries.C (lpMonom a)) hC_bounds
    have hQ_lead : ∀ d : ℕ, lpCoeff (PowerSeries.coeff d Q) (-domSort (-a)) = if d = 0 then 1 else 0 := by
      apply opTRevWord_leading (-a) (PowerSeries.C (lpMonom a))
      · intro e he
        rcases hC_bounds e he with ⟨_, hsq, hinv⟩
        have hsqn : sqNorm (-a) = sqNorm a := by simp [sqNorm]
        rw [hsqn]; refine ⟨hsq, fun h => by have := hinv h; omega⟩
      · intro d; rw [neg_neg]; cases d with
        | zero => simp [lpMonom, lpCoeff_single]
        | succ d => simp [lpCoeff_zero]
    -- Show every nonzero contribution to pairT Q (C (lpMonom (domSort (-a)))) must have q = 0, d_q = 0, e = -domSort (-a)!
    have hdom_neg : -domSort (-a) = ascSort a := by rw [domSort_neg, neg_neg]
    have hforce : ∀ d₁ d₂ e q,
        lpCoeff (PowerSeries.coeff d₁ Q) e ≠ 0 →
        lpCoeff (PowerSeries.coeff d₂ (omegaT n)) q ≠ 0 →
        e + domSort (-a) + q = 0 →
        q = 0 ∧ d₂ = 0 ∧ e = ascSort a := by
      intro d₁ d₂ e q he hq hsum0
      rcases hQ_bounds e ⟨d₁, he⟩ with ⟨hdom_e, _, _⟩
      rcases hOm.1 d₂ q hq with ⟨htq, hpq, hq0⟩
      have heq_sum : e + q = ascSort a := by
        have : e + q = -domSort (-a) := by
          ext r; have := congrFun hsum0 r; simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at this ⊢; omega
        rw [this, hdom_neg]
      have hq_zero : q = 0 := by
        apply eq_of_prefSum_eq; intro k hk
        rw [show prefSum (0 : Exp n) k = 0 by simp [prefSum]]
        have h1 : prefSum (ascSort a) k ≤ prefSum e k := by
          have ha1 := prefSum_ascSort_le_prefSum e k hk
          rw [prefSum_ascSort e k hk] at ha1
          rw [prefSum_ascSort a k hk]
          have htot_e : totalSum e = totalSum a := by
            have := hdom_e.1
            rw [sameMultiset_totalSum (domSort_sameMultiset e)] at this; exact this
          have hdom_nk := hdom_e.2 (n - k) (Nat.sub_le n k)
          rw [domSort_of_antitone ha]
          omega
        have h2 : prefSum e k + prefSum q k = prefSum (ascSort a) k := by
          rw [← prefSum_add, heq_sum]
        have h3 := hpq k hk
        omega
      refine ⟨hq_zero, hq0 hq_zero, ?_⟩
      rw [hq_zero, add_zero] at heq_sum; exact heq_sum
    -- Now compute PowerSeries.coeff d (pairT n Q (C (lpMonom (domSort (-a))))) directly!
    apply PowerSeries.ext; intro d
    rw [pairT, psConstTerm_coeff]
    have hmul_C : Q * PowerSeries.C (lpMonom (domSort (-a))) * omegaT n =
        (PowerSeries.C (lpMonom (domSort (-a))) * Q) * omegaT n := by ring
    rw [hmul_C, PowerSeries.coeff_mul]
    have hsum : ∀ (s : Finset (ℕ × ℕ)) (f : ℕ × ℕ → LP n) (x : Exp n),
        lpCoeff (∑ y ∈ s, f y) x = ∑ y ∈ s, lpCoeff (f y) x := by
      intro s f x; induction s using Finset.cons_induction with
      | empty => simp [lpCoeff_zero]
      | cons y s hy ih => rw [Finset.sum_cons, Finset.sum_cons, lpCoeff_add, ih]
    rw [hsum]
    have hmem : (d, 0) ∈ Finset.HasAntidiagonal.antidiagonal d :=
      Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero d)
    rw [Finset.sum_eq_single (d, 0)]
    · rw [PowerSeries.coeff_C_mul, lpCoeff_mul_sum]
      have hterm0 : ∀ u ∈ (lpMonom (domSort (-a)) * PowerSeries.coeff d Q).coeff.support,
          u ≠ 0 →
          (lpMonom (domSort (-a)) * PowerSeries.coeff d Q).coeff u *
            (PowerSeries.coeff 0 (omegaT n)).coeff (0 - u) = 0 := by
        intro u hu hu0
        by_contra hnz
        have h1 : lpCoeff (lpMonom (domSort (-a)) * PowerSeries.coeff d Q) u ≠ 0 := left_ne_zero_of_mul hnz
        have h2 : lpCoeff (PowerSeries.coeff 0 (omegaT n)) (0 - u) ≠ 0 := right_ne_zero_of_mul hnz
        rw [lpMonom_mul_coeff] at h1
        have h0 := (hforce d 0 (u - domSort (-a)) (0 - u) h1 h2 (by abel)).1
        apply hu0; ext r; have := congrFun h0 r; simp only [Pi.sub_apply, Pi.zero_apply] at this ⊢; omega
      have hval : lpCoeff (lpMonom (domSort (-a)) * PowerSeries.coeff d Q) 0 *
          lpCoeff (PowerSeries.coeff 0 (omegaT n)) 0 = PowerSeries.coeff d (1 : PowerSeries ℤ) := by
        rw [lpMonom_mul_coeff, zero_sub, hOm.2, mul_one, hQ_lead d]
        cases d <;> simp
      by_cases h0m : (0 : Exp n) ∈ (lpMonom (domSort (-a)) * PowerSeries.coeff d Q).coeff.support
      · rw [Finset.sum_eq_single 0 hterm0 (fun h => absurd h0m h), sub_zero]
        exact hval
      · have hzero : lpCoeff (lpMonom (domSort (-a)) * PowerSeries.coeff d Q) 0 = 0 :=
          Finsupp.notMem_support_iff.mp h0m
        rw [Finset.sum_eq_zero (fun u hu => hterm0 u hu (fun e => h0m (e ▸ hu)))]
        rw [hzero, zero_mul] at hval; exact hval
    · intro x hx hxne
      rw [PowerSeries.coeff_C_mul, lpCoeff_mul_sum]
      refine Finset.sum_eq_zero fun u _ => ?_
      by_contra hnz
      have h1 : lpCoeff (lpMonom (domSort (-a)) * PowerSeries.coeff x.1 Q) u ≠ 0 := left_ne_zero_of_mul hnz
      have h2 : lpCoeff (PowerSeries.coeff x.2 (omegaT n)) (0 - u) ≠ 0 := right_ne_zero_of_mul hnz
      rw [lpMonom_mul_coeff] at h1
      have hd2 := (hforce x.1 x.2 (u - domSort (-a)) (0 - u) h1 h2 (by abel)).2.1
      have hsumx := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      apply hxne; ext <;> dsimp <;> omega
    · intro h; exact absurd hmem h
  · -- Case a ≠ b: show pairT = 0!
    rw [if_neg hab]
    apply PowerSeries.ext; intro d
    rw [map_zero]
    by_contra hne
    -- Inequality 1 from direct pairing: DomLe a (domSort b)
    obtain ⟨d₁, d₂, d₃, e₁, e₂, q₁, _, hsum₁, he₁, he₂, hq₁⟩ :=
      hterm_extract (PowerSeries.C (lpMonom a)) (E_w0 (-b)) d hne
    have he₁_eq : e₁ = a := by
      cases d₁ with
      | zero =>
        simp only [PowerSeries.coeff_zero_C, lpMonom, lpCoeff_single] at he₁
        by_contra h; exact he₁ (if_neg (Ne.symm h))
      | succ _ => simp [lpCoeff_zero] at he₁
    subst e₁
    have hdom_e₂ := (E_w0_bounds_and_leading (-b)).1 e₂ ⟨d₂, he₂⟩
    have hdom_neg_e₂ : DomLe (domSort (-e₂)) (domSort b) := by
      have h1 := hdom_e₂.1
      rw [← domLe_domSort_neg_iff]
      simpa [neg_neg] using h1
    rcases hOm.1 d₃ q₁ hq₁ with ⟨htq₁, hpq₁, _⟩
    have he₂_neg : -e₂ = a + q₁ := by
      ext r; have := congrFun hsum₁ r; simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at this ⊢; omega
    have hdom_a_le_b : DomLe a (domSort b) := by
      refine ⟨?_, fun k hk => ?_⟩
      · have := hdom_neg_e₂.1
        rw [sameMultiset_totalSum (domSort_sameMultiset (-e₂)), he₂_neg, totalSum_add, htq₁, add_zero] at this
        exact this
      · have h1 := prefSum_le_prefSum_domSort (-e₂) k hk
        have h2 := hdom_neg_e₂.2 k hk
        rw [he₂_neg, prefSum_add] at h1
        rw [he₂_neg] at h2
        linarith [hpq₁ k hk]
    -- Inequality 2 from opTRevWord: DomLe (domSort b) a AND expInvCount b = 0!
    rw [pairT_opTRevWord (-b) (PowerSeries.C (lpMonom a))] at hne
    set Q := opTRevWord (-b) (PowerSeries.C (lpMonom a))
    have hC_bounds : ∀ e, psSupp (PowerSeries.C (lpMonom a)) e →
        DomLe (domSort e) a ∧ sqNorm e ≤ sqNorm a ∧ (sqNorm e = sqNorm a → expInvCount e ≤ 0) := by
      rintro e ⟨d', hd'⟩
      cases d' with
      | zero =>
        simp only [PowerSeries.coeff_zero_C, lpMonom, lpCoeff_single] at hd'
        have heq : a = e := by by_contra h; exact hd' (if_neg h)
        subst heq
        exact ⟨by rw [domSort_of_antitone ha]; exact DomLe.refl a, le_rfl,
          fun _ => by rw [(expInvCount_eq_zero_iff a).mpr ha]⟩
      | succ _ => simp [lpCoeff_zero] at hd'
    have hQ_bounds := opTRevWord_bounds (-b) (PowerSeries.C (lpMonom a)) hC_bounds
    obtain ⟨d₁', d₂', d₃', e₁', e₂', q₂, _, hsum₂, he₁', he₂', hq₂⟩ :=
      hterm_extract Q (PowerSeries.C (lpMonom (domSort (-b)))) d hne
    have he₂'_eq : e₂' = domSort (-b) := by
      cases d₂' with
      | zero =>
        simp only [PowerSeries.coeff_zero_C, lpMonom, lpCoeff_single] at he₂'
        by_contra h; exact he₂' (if_neg (Ne.symm h))
      | succ _ => simp [lpCoeff_zero] at he₂'
    subst he₂'_eq
    rcases hQ_bounds e₁' ⟨d₁', he₁'⟩ with ⟨hdom_e₁', hsq_e₁', hinv_e₁'⟩
    rcases hOm.1 d₃' q₂ hq₂ with ⟨htq₂, hpq₂, _⟩
    have he₁'_q₂ : e₁' + q₂ = ascSort b := by
      have : e₁' + q₂ = -domSort (-b) := by
        ext r; have := congrFun hsum₂ r; simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at this ⊢; omega
      rw [this, domSort_neg, neg_neg]
    have htot_e₁' : totalSum e₁' = totalSum a := by
      have := hdom_e₁'.1
      rw [sameMultiset_totalSum (domSort_sameMultiset e₁')] at this; exact this
    have htot_b : totalSum b = totalSum a := by
      have := hdom_a_le_b.1
      rw [sameMultiset_totalSum (domSort_sameMultiset b)] at this; exact this.symm
    have hdom_b_le_a : DomLe (domSort b) a := by
      refine ⟨by rw [sameMultiset_totalSum (domSort_sameMultiset b), htot_b], fun k hk => ?_⟩
      have hnk : n - k ≤ n := Nat.sub_le n k
      have h1 := prefSum_ascSort_le_prefSum e₁' (n - k) hnk
      rw [prefSum_ascSort e₁' (n - k) hnk, Nat.sub_sub_self hk, htot_e₁'] at h1
      have h2 := hdom_e₁'.2 k hk
      have h3 : prefSum (ascSort b) (n - k) = prefSum e₁' (n - k) + prefSum q₂ (n - k) := by
        rw [← prefSum_add, he₁'_q₂]
      rw [prefSum_ascSort b (n - k) hnk, Nat.sub_sub_self hk, htot_b] at h3
      have h4 := hpq₂ (n - k) hnk
      omega
    have ha_eq_domb : a = domSort b := DomLe.antisymm hdom_a_le_b hdom_b_le_a
    -- Now q₂ = 0 and e₁' = ascSort b = ascSort a!
    have hq₂_zero : q₂ = 0 := by
      apply eq_of_prefSum_eq; intro k hk
      rw [show prefSum (0 : Exp n) k = 0 by simp [prefSum]]
      have h1 := prefSum_ascSort_le_prefSum e₁' k hk
      rw [prefSum_ascSort e₁' k hk, htot_e₁'] at h1
      have h2 := hdom_e₁'.2 (n - k) (Nat.sub_le n k)
      have h3 : prefSum (ascSort b) k = prefSum e₁' k + prefSum q₂ k := by
        rw [← prefSum_add, he₁'_q₂]
      rw [prefSum_ascSort b k hk, htot_b, ← ha_eq_domb] at h3
      have h4 := hpq₂ k hk
      omega
    have he₁'_eq : e₁' = ascSort b := by rw [hq₂_zero, add_zero] at he₁'_q₂; exact he₁'_q₂
    have hsm_ba : sameMultiset b a := by
      rw [ha_eq_domb]; exact sameMultiset_symm (domSort_sameMultiset b)
    have hsm_e₁'a : sameMultiset e₁' a := by
      rw [he₁'_eq]; exact sameMultiset_trans (ascSort_sameMultiset b) hsm_ba
    have hsq_eq : sqNorm e₁' = sqNorm a := sameMultiset_sqNorm hsm_e₁'a
    have hinv_le : expInvCount e₁' ≤ expInvCount (-b) := by
      simpa using hinv_e₁' hsq_eq
    have hinv_e₁'_neg0 : expInvCount (-e₁') = 0 := by
      rw [expInvCount_eq_zero_iff, he₁'_eq, ← domSort_neg]
      exact domSort_antitone (-b)
    have hinv_sum := sameMultiset_inv_sum (sameMultiset_trans hsm_e₁'a (sameMultiset_symm hsm_ba))
    rw [hinv_e₁'_neg0, add_zero] at hinv_sum
    have hinv_b0 : expInvCount b = 0 := by omega
    have hb_ant := (expInvCount_eq_zero_iff b).mp hinv_b0
    have hb_eq : b = a := by rw [ha_eq_domb, domSort_of_antitone hb_ant]
    exact hab hb_eq.symm

/-- Full Hall-Littlewood duality: `pairT n (E_id a) (E_w0 (-b)) = if a = b then 1 else 0`
for ALL `a, b : Exp n`. -/
theorem pairT_E_id_E_w0 {n : ℕ} (a b : Exp n) :
    pairT n (E_id a) (E_w0 (-b)) = if a = b then 1 else 0 := by
  suffices H : ∀ m : ℕ, ∀ a : Exp n, expInvCount a ≤ m → ∀ b : Exp n,
      pairT n (E_id a) (E_w0 (-b)) = if a = b then 1 else 0 from
    H (expInvCount a) a le_rfl b
  intro m; induction m with
  | zero =>
    intro a hm b
    have hant := (expInvCount_eq_zero_iff a).mp (Nat.eq_zero_of_le_zero hm)
    rw [E_id_antitone hant]
    exact pairT_E_id_E_w0_base hant b
  | succ m ih =>
    intro a hm b
    cases h : firstExpAscent a with
    | none =>
      have hant := firstExpAscent_none h
      rw [E_id_antitone hant]
      exact pairT_E_id_E_w0_base hant b
    | some i =>
      have hlt := firstExpAscent_some h
      have hcnt : expInvCount (swapExp i a) ≤ m := by
        have := expInvCount_swapExp i a hlt; omega
      rw [E_id_ascent i hlt, pairT_opTtilde_selfAdj i]
      rcases lt_trichotomy (b (idx0 i)) (b (idx1 i)) with hb_lt | hb_eq | hb_gt
      · -- b(i) < b(i+1)
        have hlt_neg : (-(swapExp i b)) (idx0 i) < (-(swapExp i b)) (idx1 i) := by
          simp [swapExp_apply, swapVar_idx0, swapVar_idx1, hb_lt]
        have hswap_neg : swapExp i (-(swapExp i b)) = -b := by
          ext r; simp [swapExp_apply, swapVar_invol]
        have hE_step : E_w0 (-(swapExp i b)) = opT i (E_w0 (-b)) := by
          have := E_w0_ascent i hlt_neg
          rwa [hswap_neg] at this
        rw [opTtilde_eq, ← hE_step, pairT_add_right]
        have h1X : (1 - PowerSeries.X : PS n) = psScalar n (1 - PowerSeries.X) := by simp [psScalar]
        rw [h1X, pairT_psScalar_mul_right, ih (swapExp i a) hcnt (swapExp i b), ih (swapExp i a) hcnt b]
        have hne_sb : swapExp i a ≠ b := by
          intro heq
          have h0 := congrFun heq (idx0 i); have h1 := congrFun heq (idx1 i)
          simp only [swapExp_apply, swapVar_idx0, swapVar_idx1] at h0 h1
          omega
        rw [if_neg hne_sb, mul_zero, add_zero]
        have hiff : (swapExp i a = swapExp i b) ↔ (a = b) :=
          ⟨fun e => by have := congrArg (swapExp i) e; simpa [swapExp_invol] using this,
           fun e => congrArg (swapExp i) e⟩
        by_cases hab : a = b
        · rw [if_pos (hiff.mpr hab), if_pos hab]
        · rw [if_neg (fun e => hab (hiff.mp e)), if_neg hab]
      · -- b(i) = b(i+1)
        have heq_neg : (-b) (idx0 i) = (-b) (idx1 i) := by simp [hb_eq]
        rw [opTtilde_E_w0_of_eq i heq_neg, ih (swapExp i a) hcnt b]
        have hne1 : swapExp i a ≠ b := by
          intro heq
          have h0 := congrFun heq (idx0 i); have h1 := congrFun heq (idx1 i)
          simp only [swapExp_apply, swapVar_idx0, swapVar_idx1] at h0 h1
          omega
        have hne2 : a ≠ b := by
          intro heq; subst heq; omega
        rw [if_neg hne1, if_neg hne2]
      · -- b(i) > b(i+1)
        have hlt_neg : (-b) (idx0 i) < (-b) (idx1 i) := by simp [hb_gt]
        have hswap_neg : swapExp i (-b) = -(swapExp i b) := by ext r; simp [swapExp_apply]
        rw [E_w0_ascent i hlt_neg, hswap_neg, opTtilde_opT i]
        have hX : (PowerSeries.X : PS n) = psScalar n PowerSeries.X := by simp [psScalar]
        rw [hX, pairT_psScalar_mul_right, ih (swapExp i a) hcnt (swapExp i b)]
        have hne1 : swapExp i a ≠ swapExp i b := by
          intro heq
          have hab : a = b := by have := congrArg (swapExp i) heq; simpa [swapExp_invol] using this
          subst hab; omega
        have hne2 : a ≠ b := by intro heq; subst heq; omega
        rw [if_neg hne1, if_neg hne2, mul_zero]

/-!
### Key-Atom Duality at `t = 0` and unitriangular spanning over `PowerSeries ℤ`
-/

lemma lpRevInv_deltaLP (n : ℕ) : lpRevInv n (deltaLP n) = deltaLP n := by
  unfold deltaLP
  rw [map_prod]
  refine Finset.prod_bij (fun p _ => (p.2.rev, p.1.rev)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [omegaPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    change p.2.rev.val < p.1.rev.val
    simp only [Fin.rev]
    have h1 := p.1.isLt; have h2 := p.2.isLt; have hlt : p.1.val < p.2.val := hp; omega
  · intro p₁ _ p₂ _ heq
    apply Prod.ext
    · have h := congrArg (Fin.rev ∘ Prod.snd) heq; simpa using h
    · have h := congrArg (Fin.rev ∘ Prod.fst) heq; simpa using h
  · intro q hq
    refine ⟨(q.2.rev, q.1.rev), ?_, by ext <;> simp⟩
    simp only [omegaPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    change q.2.rev.val < q.1.rev.val
    simp only [Fin.rev]
    have h1 := q.1.isLt; have h2 := q.2.isLt; have hlt : q.1.val < q.2.val := hq; omega
  · intro p _
    rw [map_sub, map_one]
    congr 1
    simp only [lpRatio, lpMonom, lpRevInv_single]
    congr 1; ext k
    simp only [revNegExp_apply, Pi.sub_apply, unitExp, Pi.single_apply]
    have h1 : (k.rev = p.1) ↔ (k = p.1.rev) :=
      ⟨fun h => by rw [← Fin.rev_rev k, h], fun h => by rw [h, Fin.rev_rev]⟩
    have h2 : (k.rev = p.2) ↔ (k = p.2.rev) :=
      ⟨fun h => by rw [← Fin.rev_rev k, h], fun h => by rw [h, Fin.rev_rev]⟩
    simp only [h1, h2]; ring

lemma pair0_lpRevInv_left (n : ℕ) (f g : LP n) :
    pair0 n (lpRevInv n f) g = pair0 n f (lpRevInv n g) := by
  unfold pair0
  have h : lpRevInv n (f * lpRevInv n g * deltaLP n) = lpRevInv n f * g * deltaLP n := by
    simp only [map_mul, lpRevInv_invol, lpRevInv_deltaLP]
  rw [← h, lpRevInv_coeff_zero]

/-- Key-Atom Duality at `t = 0`:
`pair0 n (lpRevInv n (toLP n (demazureKey a))) (toLP n (demazureAtom μ)) = if μ = revNat a then 1 else 0`. -/
theorem pair0_key_atom {n : ℕ} (a μ : Fin n → ℕ) :
    pair0 n (lpRevInv n (toLP n (demazureKey a))) (toLP n (demazureAtom μ)) =
      if μ = revNat a then 1 else 0 := by
  rw [pair0_lpRevInv_left]
  have h := congrArg PowerSeries.constantCoeff (pairT_E_id_E_w0 (natToExp a) (natToExp (revNat μ)))
  rw [pairT_constantCoeff, E_id_constantCoeff_eq_demazureKey,
    E_w0_neg_constantCoeff_eq_demazureAtom, revNat_revNat] at h
  rw [h]
  have hiff : (natToExp a = natToExp (revNat μ)) ↔ (μ = revNat a) := by
    constructor
    · intro heq; ext k
      have hk := congrFun heq k.rev
      simp only [natToExp, revNat, Fin.rev_rev, Nat.cast_inj] at hk
      exact hk.symm
    · intro heq; subst heq; ext k; simp [natToExp, revNat]
  by_cases hm : μ = revNat a
  · rw [if_pos (hiff.mpr hm), if_pos hm, map_one]
  · rw [if_neg (fun e => hm (hiff.mp e)), if_neg hm, map_zero]

/-- Strict lexicographic rank order `(sqNorm c, expInvCount c) < (sqNorm a, expInvCount a)`. -/
def strictRankLt {n : ℕ} (c a : Exp n) : Prop :=
  sqNorm c < sqNorm a ∨ (sqNorm c = sqNorm a ∧ expInvCount c < expInvCount a)

lemma strictRankLt_trans {n : ℕ} {a b c : Exp n}
    (h1 : strictRankLt a b) (h2 : strictRankLt b c) : strictRankLt a c := by
  rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1.symm ▸ h2)
  · exact Or.inr ⟨e1.trans e2, lt_trans h1 h2⟩

lemma E_w0_strict_rank {n : ℕ} (a : Exp n) :
    ∀ c, psSupp (E_w0 a) c → c = a ∨ strictRankLt c a := by
  suffices H : ∀ m : ℕ, ∀ a : Exp n, expInvCount a ≤ m →
      ∀ c, psSupp (E_w0 a) c → c = a ∨ strictRankLt c a from
    H (expInvCount a) a le_rfl
  intro m; induction m with
  | zero =>
    intro a hm c hc
    have hant := (expInvCount_eq_zero_iff a).mp (Nat.eq_zero_of_le_zero hm)
    rw [E_w0_antitone hant] at hc
    rcases hc with ⟨d, hd⟩
    cases d with
    | zero =>
      simp only [PowerSeries.coeff_zero_C, lpMonom, lpCoeff_single] at hd
      left; by_contra h; exact hd (if_neg (Ne.symm h))
    | succ d => simp [lpCoeff_zero] at hd
  | succ m ih =>
    intro a hm c hc
    cases h : firstExpAscent a with
    | none =>
      have hant := firstExpAscent_none h
      exact ih a (by rw [(expInvCount_eq_zero_iff a).mpr hant]; omega) c hc
    | some i =>
      have hlt := firstExpAscent_some h
      have hcnt := expInvCount_swapExp i a hlt
      set c₀ := swapExp i a
      have hsq_eq : sqNorm c₀ = sqNorm a := sameMultiset_sqNorm (sameMultiset_swapExp i a)
      rcases (E_w0_bounds_and_leading a).1 c hc with ⟨_, hsq_le, hinv_le⟩
      by_cases hsq_lt : sqNorm c < sqNorm a
      · exact Or.inr (Or.inl hsq_lt)
      · have hsq_c : sqNorm c = sqNorm a := le_antisymm hsq_le (not_lt.mp hsq_lt)
        by_cases hinv_lt : expInvCount c < expInvCount a
        · exact Or.inr (Or.inr ⟨hsq_c, hinv_lt⟩)
        · have hinv_c : expInvCount c = expInvCount a :=
            le_antisymm (hinv_le hsq_c) (not_lt.mp hinv_lt)
          rw [E_w0_ascent i hlt] at hc
          rcases hc with ⟨d, hd⟩
          rw [coeff_opT] at hd
          have hstep : ∃ x : Exp n, psSupp (E_w0 c₀) x ∧ sqNorm c ≤ sqNorm x ∧
              (sqNorm c = sqNorm x → c = x ∨ c = swapExp i x) := by
            have hpi : ∀ f : LP n, (∀ y, lpCoeff f y ≠ 0 → psSupp (E_w0 c₀) y) →
                lpCoeff (piHatLP i f) c ≠ 0 →
                ∃ x, psSupp (E_w0 c₀) x ∧ sqNorm c ≤ sqNorm x ∧
                  (sqNorm c = sqNorm x → c = x ∨ c = swapExp i x) := by
              intro f hf hne
              obtain ⟨x, hfx, _, hsq, hsqeq⟩ := piHatLP_support i f c hne
              exact ⟨x, hf x hfx, hsq, hsqeq.mp⟩
            cases d with
            | zero => exact hpi _ (fun y hy => ⟨0, hy⟩) hd
            | succ d' =>
              rw [lpCoeff_add, lpCoeff_sub] at hd
              by_cases h1 : lpCoeff (piHatLP i (PowerSeries.coeff (d' + 1) (E_w0 c₀))) c ≠ 0
              · exact hpi _ (fun y hy => ⟨d' + 1, hy⟩) h1
              · by_cases h2 : lpCoeff (piHatLP i (PowerSeries.coeff d' (E_w0 c₀))) c ≠ 0
                · exact hpi _ (fun y hy => ⟨d', hy⟩) h2
                · push Not at h1 h2
                  dsimp only [c₀] at h1 h2
                  have h3 : lpCoeff (lpSwap i (PowerSeries.coeff d' (E_w0 c₀))) c ≠ 0 := by
                    dsimp only [c₀]; omega
                  rw [lpSwap_coeff] at h3
                  refine ⟨swapExp i c, ⟨d', h3⟩,
                    le_of_eq (sameMultiset_sqNorm (sameMultiset_swapExp i c)).symm,
                    fun _ => Or.inr (swapExp_invol i c).symm⟩
          obtain ⟨x, hx_supp, hsq_cx, hsq_eq_cx⟩ := hstep
          rcases (E_w0_bounds_and_leading c₀).1 x hx_supp with ⟨_, hsq_x, hinv_x⟩
          have hsq_x_eq : sqNorm x = sqNorm c₀ := le_antisymm hsq_x (by omega)
          rcases hsq_eq_cx (by omega) with rfl | hce
          · have := hinv_x hsq_x_eq; omega
          · have hinv_x_eq : expInvCount x = expInvCount c₀ := by
              have h1 := hinv_x hsq_x_eq
              have h2 := expInvCount_swapExp_le i x
              rw [← hce] at h2; omega
            rcases ih c₀ (by omega) x hx_supp with rfl | hsr
            · left; rw [hce, swapExp_invol]
            · rcases hsr with hlt1 | ⟨_, hlt2⟩ <;> omega

lemma E_id_strict_rank {n : ℕ} (a : Exp n) :
    ∀ c, psSupp (E_id a) c → c = a ∨ strictRankLt c a := by
  suffices H : ∀ m : ℕ, ∀ a : Exp n, expInvCount a ≤ m →
      ∀ c, psSupp (E_id a) c → c = a ∨ strictRankLt c a from
    H (expInvCount a) a le_rfl
  intro m; induction m with
  | zero =>
    intro a hm c hc
    have hant := (expInvCount_eq_zero_iff a).mp (Nat.eq_zero_of_le_zero hm)
    rw [E_id_antitone hant] at hc
    rcases hc with ⟨d, hd⟩
    cases d with
    | zero =>
      simp only [PowerSeries.coeff_zero_C, lpMonom, lpCoeff_single] at hd
      left; by_contra h; exact hd (if_neg (Ne.symm h))
    | succ d => simp [lpCoeff_zero] at hd
  | succ m ih =>
    intro a hm c hc
    cases h : firstExpAscent a with
    | none =>
      have hant := firstExpAscent_none h
      exact ih a (by rw [(expInvCount_eq_zero_iff a).mpr hant]; omega) c hc
    | some i =>
      have hlt := firstExpAscent_some h
      have hcnt := expInvCount_swapExp i a hlt
      set c₀ := swapExp i a
      have hsq_eq : sqNorm c₀ = sqNorm a := sameMultiset_sqNorm (sameMultiset_swapExp i a)
      rcases (E_id_bounds_and_leading a).1 c hc with ⟨_, hsq_le, hinv_le⟩
      by_cases hsq_lt : sqNorm c < sqNorm a
      · exact Or.inr (Or.inl hsq_lt)
      · have hsq_c : sqNorm c = sqNorm a := le_antisymm hsq_le (not_lt.mp hsq_lt)
        by_cases hinv_lt : expInvCount c < expInvCount a
        · exact Or.inr (Or.inr ⟨hsq_c, hinv_lt⟩)
        · have hinv_c : expInvCount c = expInvCount a :=
            le_antisymm (hinv_le hsq_c) (not_lt.mp hinv_lt)
          rw [E_id_ascent i hlt] at hc
          rcases hc with ⟨d, hd⟩
          rw [coeff_opTtilde] at hd
          have hstep : ∃ x : Exp n, psSupp (E_id c₀) x ∧ sqNorm c ≤ sqNorm x ∧
              (sqNorm c = sqNorm x → c = x ∨ c = swapExp i x) := by
            have hpi : ∀ f : LP n, (∀ y, lpCoeff f y ≠ 0 → psSupp (E_id c₀) y) →
                lpCoeff (piLP i f) c ≠ 0 →
                ∃ x, psSupp (E_id c₀) x ∧ sqNorm c ≤ sqNorm x ∧
                  (sqNorm c = sqNorm x → c = x ∨ c = swapExp i x) := by
              intro f hf hne
              obtain ⟨x, hfx, _, hsq, hsqeq⟩ := piLP_support i f c hne
              exact ⟨x, hf x hfx, hsq, hsqeq.mp⟩
            cases d with
            | zero => exact hpi _ (fun y hy => ⟨0, hy⟩) hd
            | succ d' =>
              rw [lpCoeff_add, lpCoeff_sub] at hd
              by_cases h1 : lpCoeff (piLP i (PowerSeries.coeff (d' + 1) (E_id c₀))) c ≠ 0
              · exact hpi _ (fun y hy => ⟨d' + 1, hy⟩) h1
              · by_cases h2 : lpCoeff (piLP i (PowerSeries.coeff d' (E_id c₀))) c ≠ 0
                · exact hpi _ (fun y hy => ⟨d', hy⟩) h2
                · push Not at h1 h2
                  dsimp only [c₀] at h1 h2
                  have h3 : lpCoeff (lpSwap i (PowerSeries.coeff d' (E_id c₀))) c ≠ 0 := by
                    dsimp only [c₀]; omega
                  rw [lpSwap_coeff] at h3
                  refine ⟨swapExp i c, ⟨d', h3⟩,
                    le_of_eq (sameMultiset_sqNorm (sameMultiset_swapExp i c)).symm,
                    fun _ => Or.inr (swapExp_invol i c).symm⟩
          obtain ⟨x, hx_supp, hsq_cx, hsq_eq_cx⟩ := hstep
          rcases (E_id_bounds_and_leading c₀).1 x hx_supp with ⟨_, hsq_x, hinv_x⟩
          have hsq_x_eq : sqNorm x = sqNorm c₀ := le_antisymm hsq_x (by omega)
          rcases hsq_eq_cx (by omega) with rfl | hce
          · have := hinv_x hsq_x_eq; omega
          · have hinv_x_eq : expInvCount x = expInvCount c₀ := by
              have h1 := hinv_x hsq_x_eq
              have h2 := expInvCount_swapExp_le i x
              rw [← hce] at h2; omega
            rcases ih c₀ (by omega) x hx_supp with rfl | hsr
            · left; rw [hce, swapExp_invol]
            · rcases hsr with hlt1 | ⟨_, hlt2⟩ <;> omega

/-- Generic unitriangular spanning over `PowerSeries ℤ` on a finite set `S : Finset (Exp n)`. -/
lemma unitriangular_span {n : ℕ} (S : Finset (Exp n)) (B : Exp n → PS n)
    (hB_supp : ∀ a ∈ S, ∀ c, psSupp (B a) c → c ∈ S ∧ (c = a ∨ strictRankLt c a))
    (hB_diag : ∀ a ∈ S, ∀ d : ℕ, lpCoeff (PowerSeries.coeff d (B a)) a = if d = 0 then 1 else 0)
    (P : PS n) (hP : ∀ c, psSupp P c → c ∈ S) :
    ∃ coeff : Exp n → PowerSeries ℤ, P = ∑ a ∈ S, psScalar n (coeff a) * B a := by
  suffices H : ∀ (k : ℕ) (T : Finset (Exp n)), T ⊆ S →
      (∀ a ∈ T, ∀ c ∈ S, strictRankLt c a → c ∈ T) →
      T.card ≤ k →
      ∀ P : PS n, (∀ c, psSupp P c → c ∈ T) →
      ∃ coeff : Exp n → PowerSeries ℤ, P = ∑ a ∈ S, psScalar n (coeff a) * B a from
    H S.card S Finset.Subset.rfl (fun _ _ c hc _ => hc) le_rfl P hP
  intro k; induction k with
  | zero =>
    intro T _ _ hTcard P hPT
    have hTe : T = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hTcard)
    refine ⟨fun _ => 0, ?_⟩
    simp only [map_zero, zero_mul, Finset.sum_const_zero]
    apply PowerSeries.ext; intro d; apply lp_ext; intro c
    rw [map_zero, lpCoeff_zero]
    by_contra hnz
    exact Finset.notMem_empty c (hTe ▸ hPT c ⟨d, hnz⟩)
  | succ k ih =>
    intro T hTS hTdown hTcard P hPT
    by_cases hTe : T = ∅
    · refine ⟨fun _ => 0, ?_⟩
      simp only [map_zero, zero_mul, Finset.sum_const_zero]
      apply PowerSeries.ext; intro d; apply lp_ext; intro c
      rw [map_zero, lpCoeff_zero]
      by_contra hnz
      exact Finset.notMem_empty c (hTe ▸ hPT c ⟨d, hnz⟩)
    · have hTne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hTe
      obtain ⟨M, hM_mem, hM_max⟩ := Finset.exists_max_image T sqNorm hTne
      set T_top := T.filter (fun a => sqNorm a = sqNorm M)
      have hTtop_ne : T_top.Nonempty := ⟨M, Finset.mem_filter.mpr ⟨hM_mem, rfl⟩⟩
      obtain ⟨a₀, ha₀_mem, ha₀_max⟩ := Finset.exists_max_image T_top expInvCount hTtop_ne
      have ha₀_T : a₀ ∈ T := (Finset.mem_filter.mp ha₀_mem).1
      have ha₀_sq : sqNorm a₀ = sqNorm M := (Finset.mem_filter.mp ha₀_mem).2
      have ha₀_S : a₀ ∈ S := hTS ha₀_T
      have ha₀_maximal : ∀ b ∈ T, ¬ strictRankLt a₀ b := by
        intro b hb hlt
        have hbm := hM_max b hb
        rcases hlt with h1 | ⟨h1, h2⟩
        · omega
        · have hbt : b ∈ T_top := Finset.mem_filter.mpr ⟨hb, by omega⟩
          have := ha₀_max b hbt; omega
      set T' := T.erase a₀
      have hT'sub : T' ⊆ S := Finset.Subset.trans (Finset.erase_subset a₀ T) hTS
      have hT'down : ∀ a ∈ T', ∀ c ∈ S, strictRankLt c a → c ∈ T' := by
        intro a ha c hc hca
        rw [Finset.mem_erase] at ha ⊢
        refine ⟨?_, hTdown a ha.2 c hc hca⟩
        intro hceq; subst hceq
        exact ha₀_maximal a ha.2 hca
      have hT'card : T'.card ≤ k := by
        dsimp only [T']
        have := Finset.card_erase_add_one ha₀_T; omega
      set c₀ : PowerSeries ℤ := PowerSeries.mk fun d => lpCoeff (PowerSeries.coeff d P) a₀
      set P' : PS n := P - psScalar n c₀ * B a₀
      have hP'_supp : ∀ c, psSupp P' c → c ∈ T' := by
        rintro c ⟨d, hd⟩
        rw [Finset.mem_erase]
        have hcoeff_mul : ∀ x : Exp n,
            lpCoeff (PowerSeries.coeff d (psScalar n c₀ * B a₀)) x =
              ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
                PowerSeries.coeff p.1 c₀ * lpCoeff (PowerSeries.coeff p.2 (B a₀)) x := by
          intro x
          rw [PowerSeries.coeff_mul]
          have hsum : ∀ (s : Finset (ℕ × ℕ)) (f : ℕ × ℕ → LP n),
              lpCoeff (∑ y ∈ s, f y) x = ∑ y ∈ s, lpCoeff (f y) x := by
            intro s f; induction s using Finset.cons_induction with
            | empty => simp [lpCoeff_zero]
            | cons y s hy ih => rw [Finset.sum_cons, Finset.sum_cons, lpCoeff_add, ih]
          rw [hsum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [psScalar_coeff, smul_mul_assoc, one_mul, lpCoeff_smul]
        refine ⟨?_, ?_⟩
        · intro hceq; subst c
          apply hd
          rw [map_sub, lpCoeff_sub, hcoeff_mul a₀]
          have hmem : (d, 0) ∈ Finset.HasAntidiagonal.antidiagonal d :=
            Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero d)
          rw [Finset.sum_eq_single (d, 0)]
          · rw [hB_diag a₀ ha₀_S 0, if_pos rfl, mul_one]
            simp [c₀]
          · intro p hp hpne
            have hp2 : p.2 ≠ 0 := by
              intro h2; apply hpne
              have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
              ext <;> dsimp <;> omega
            rw [hB_diag a₀ ha₀_S p.2, if_neg hp2, mul_zero]
          · intro h; exact absurd hmem h
        · rw [map_sub, lpCoeff_sub] at hd
          by_cases h1 : lpCoeff (PowerSeries.coeff d P) c ≠ 0
          · exact hPT c ⟨d, h1⟩
          · push Not at h1
            have h2 : lpCoeff (PowerSeries.coeff d (psScalar n c₀ * B a₀)) c ≠ 0 := by omega
            rw [hcoeff_mul c] at h2
            obtain ⟨p, _, hp0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
            have hBc : psSupp (B a₀) c := ⟨p.2, right_ne_zero_of_mul hp0⟩
            rcases hB_supp a₀ ha₀_S c hBc with ⟨hcS, rfl | hsr⟩
            · exact ha₀_T
            · exact hTdown a₀ ha₀_T c hcS hsr
      obtain ⟨coeff', hP'_eq⟩ := ih T' hT'sub hT'down hT'card P' hP'_supp
      refine ⟨fun a => if a = a₀ then coeff' a + c₀ else coeff' a, ?_⟩
      have hP_eq : P = P' + psScalar n c₀ * B a₀ := by simp [P']
      rw [hP_eq, hP'_eq]
      have hsplit : ∑ a ∈ S, psScalar n (if a = a₀ then coeff' a + c₀ else coeff' a) * B a =
          (∑ a ∈ S, psScalar n (coeff' a) * B a) +
          ∑ a ∈ S, (if a = a₀ then psScalar n c₀ * B a else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs with h
        · rw [map_add, add_mul]
        · rw [add_zero]
      rw [hsplit]
      congr 1
      rw [Finset.sum_ite_eq' S a₀ (fun a => psScalar n c₀ * B a), if_pos ha₀_S]

/-!
## Section 3: Complete homogeneous polynomials, 0-1 Pieri rule, flagged LLT identity, and reproducing kernel
-/

/-- Finite set of weak compositions `a : Fin n → ℕ` of total degree `d`. -/
def natDegSet (n d : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n => Finset.range (d + 1)).filter (fun a => ∑ r : Fin n, a r = d)

lemma mem_natDegSet {n d : ℕ} {a : Fin n → ℕ} :
    a ∈ natDegSet n d ↔ ∑ r : Fin n, a r = d := by
  unfold natDegSet
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, and_iff_right_iff_imp]
  intro h r
  have hle : a r ≤ ∑ s : Fin n, a s :=
    Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
  omega

/-- Complete homogeneous symmetric polynomial `h_d(x_0, ..., x_{n-1})` in `LP n`. -/
def hPoly (n d : ℕ) : LP n :=
  ∑ a ∈ natDegSet n d, lpMonom (natToExp a)

lemma lpCoeff_finset_sum {n : ℕ} {α : Type*} (s : Finset α) (f : α → LP n) (x : Exp n) :
    lpCoeff (∑ y ∈ s, f y) x = ∑ y ∈ s, lpCoeff (f y) x := by
  induction s using Finset.cons_induction with
  | empty => simp [lpCoeff_zero]
  | cons y s hy ih => rw [Finset.sum_cons, Finset.sum_cons, lpCoeff_add, ih]

lemma natToExp_injective {n : ℕ} : Function.Injective (natToExp (n := n)) := by
  intro a b h; ext r
  have hr := congrFun h r
  simp only [natToExp, Nat.cast_inj] at hr; exact hr

lemma lpCoeff_hPoly (n d : ℕ) (e : Exp n) :
    lpCoeff (hPoly n d) e =
      if (∀ r : Fin n, 0 ≤ e r) ∧ totalSum e = (d : ℤ) then 1 else 0 := by
  unfold hPoly
  rw [lpCoeff_finset_sum]
  split_ifs with h
  · rcases h with ⟨hnn, htot⟩
    let a : Fin n → ℕ := fun r => (e r).toNat
    have ha_exp : natToExp a = e := by
      ext r; simp only [natToExp, a]; have := hnn r; omega
    have ha_mem : a ∈ natDegSet n d := by
      rw [mem_natDegSet]
      have hsum : (∑ r : Fin n, (a r : ℤ)) = (d : ℤ) := by
        rw [← htot]; exact Finset.sum_congr rfl fun r _ => congrFun ha_exp r
      exact Nat.cast_injective (R := ℤ) (by simpa [Nat.cast_sum] using hsum)
    rw [Finset.sum_eq_single a]
    · rw [ha_exp, lpMonom, lpCoeff_single, if_pos rfl]
    · intro b _ hba
      rw [lpMonom, lpCoeff_single, if_neg]
      intro heq; exact hba (natToExp_injective (heq.trans ha_exp.symm))
    · intro hna; exact absurd ha_mem hna
  · refine Finset.sum_eq_zero fun a ha => ?_
    rw [lpMonom, lpCoeff_single, if_neg]
    intro heq; apply h; subst heq
    refine ⟨fun r => Nat.cast_nonneg _, ?_⟩
    have hsum := mem_natDegSet.mp ha
    unfold totalSum natToExp
    rw [← Nat.cast_sum, hsum]

lemma lpSwap_hPoly {n : ℕ} (i : Fin (n - 1)) (d : ℕ) :
    lpSwap i (hPoly n d) = hPoly n d := by
  apply lp_ext; intro e
  rw [lpSwap_coeff, lpCoeff_hPoly, lpCoeff_hPoly]
  have h1 : (∀ r, 0 ≤ swapExp i e r) ↔ (∀ r, 0 ≤ e r) :=
    ⟨fun h r => by simpa [swapExp_apply, swapVar_invol] using h (swapVar i r),
     fun h r => h (swapVar i r)⟩
  have h2 : totalSum (swapExp i e) = totalSum e :=
    sameMultiset_totalSum (sameMultiset_swapExp i e)
  simp only [h1, h2]

lemma opT_C_symm_mul {n : ℕ} (i : Fin (n - 1)) {g : LP n} (hg : lpSwap i g = g) (P : PS n) :
    opT i (PowerSeries.C g * P) = PowerSeries.C g * opT i P := by
  have hpi : psPiHat i (PowerSeries.C g * P) = PowerSeries.C g * psPiHat i P :=
    PowerSeries.ext fun d => by
      rw [psPiHat, psMapLP_coeff, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
        psMapLP_coeff, piHatLP_mul_left_symm i hg]
  have hsw : psSwap i (PowerSeries.C g * P) = PowerSeries.C g * psSwap i P := by
    rw [map_mul, psSwap_C, hg]
  change (1 - PowerSeries.X) * psPiHat i (PowerSeries.C g * P) +
      PowerSeries.X * psSwap i (PowerSeries.C g * P) =
    PowerSeries.C g * ((1 - PowerSeries.X) * psPiHat i P + PowerSeries.X * psSwap i P)
  rw [hpi, hsw]; ring

lemma opTtilde_C_symm_mul {n : ℕ} (i : Fin (n - 1)) {g : LP n} (hg : lpSwap i g = g) (P : PS n) :
    opTtilde i (PowerSeries.C g * P) = PowerSeries.C g * opTtilde i P := by
  rw [opTtilde_eq, opTtilde_eq, opT_C_symm_mul i hg]; ring

/-!
### Lifting/shifting variables between `n` and `n + 1` and extracting the `x_n^r` / `x_0^0` coefficients
-/

def snocZero (n : ℕ) : Exp n →+ Exp (n + 1) where
  toFun a := Fin.snoc a 0
  map_zero' := by ext r; refine Fin.lastCases ?_ ?_ r <;> simp
  map_add' a b := by ext r; refine Fin.lastCases ?_ ?_ r <;> simp

def consZero (n : ℕ) : Exp n →+ Exp (n + 1) where
  toFun a := Fin.cons 0 a
  map_zero' := by ext r; refine Fin.cases ?_ ?_ r <;> simp
  map_add' a b := by ext r; refine Fin.cases ?_ ?_ r <;> simp

def liftLP {n : ℕ} : LP n →ₐ[ℤ] LP (n + 1) :=
  AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ (snocZero n)

def liftPS {n : ℕ} : PS n →+* PS (n + 1) :=
  PowerSeries.map (liftLP (n := n)).toRingHom

def shiftLP {n : ℕ} : LP n →ₐ[ℤ] LP (n + 1) :=
  AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ (consZero n)

def shiftPS {n : ℕ} : PS n →+* PS (n + 1) :=
  PowerSeries.map (shiftLP (n := n)).toRingHom

lemma liftLP_single {n : ℕ} (a : Exp n) (c : ℤ) :
    liftLP (AddMonoidAlgebra.single a c) = AddMonoidAlgebra.single (Fin.snoc a 0) c := by
  simp [liftLP, snocZero, AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single]

lemma liftLP_lpMonom {n : ℕ} (a : Exp n) : liftLP (lpMonom a) = lpMonom (Fin.snoc a 0) :=
  liftLP_single a 1

lemma liftLP_lpX {n : ℕ} (r : Fin n) : liftLP (lpX r) = lpX r.castSucc := by
  rw [lpX, lpX, liftLP_lpMonom]; congr 1
  ext k; refine Fin.lastCases ?_ ?_ k
  · simp [unitExp, Fin.castSucc_ne_last]
  · intro j; simp [unitExp, Pi.single_apply, Fin.castSucc_inj]

lemma liftLP_lpRatio {n : ℕ} (i j : Fin n) :
    liftLP (lpRatio i j) = lpRatio i.castSucc j.castSucc := by
  rw [lpRatio, lpRatio, liftLP_lpMonom]; congr 1
  ext k; refine Fin.lastCases ?_ ?_ k
  · simp [unitExp, Fin.castSucc_ne_last]
  · intro r; simp [unitExp, Pi.single_apply, Fin.castSucc_inj]

lemma liftPS_omegaFac {n : ℕ} (i j : Fin n) :
    liftPS (omegaFac i j) = omegaFac i.castSucc j.castSucc := by
  unfold omegaFac
  rw [map_mul, show liftPS (PowerSeries.C (1 - lpRatio i j)) = PowerSeries.C (1 - lpRatio i.castSucc j.castSucc) by
    simp [liftPS, liftLP_lpRatio]]
  congr 1; apply PowerSeries.ext; intro d
  simp [liftPS, map_pow, liftLP_lpRatio]

lemma shiftLP_single {n : ℕ} (a : Exp n) (c : ℤ) :
    shiftLP (AddMonoidAlgebra.single a c) = AddMonoidAlgebra.single (Fin.cons 0 a) c := by
  simp [shiftLP, consZero, AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single]

lemma shiftLP_lpMonom {n : ℕ} (a : Exp n) : shiftLP (lpMonom a) = lpMonom (Fin.cons 0 a) :=
  shiftLP_single a 1

lemma shiftLP_lpRatio {n : ℕ} (i j : Fin n) :
    shiftLP (lpRatio i j) = lpRatio i.succ j.succ := by
  rw [lpRatio, lpRatio, shiftLP_lpMonom]; congr 1
  ext k; refine Fin.cases ?_ ?_ k
  · simp [unitExp, (Fin.succ_ne_zero _).symm]
  · intro r; simp [unitExp, Pi.single_apply, Fin.succ_inj]

lemma shiftPS_omegaFac {n : ℕ} (i j : Fin n) :
    shiftPS (omegaFac i j) = omegaFac i.succ j.succ := by
  unfold omegaFac
  rw [map_mul, show shiftPS (PowerSeries.C (1 - lpRatio i j)) = PowerSeries.C (1 - lpRatio i.succ j.succ) by
    simp [shiftPS, shiftLP_lpRatio]]
  congr 1; apply PowerSeries.ext; intro d
  simp [shiftPS, map_pow, shiftLP_lpRatio]

lemma liftLP_coeff {n : ℕ} (f : LP n) (e : Exp (n + 1)) :
    lpCoeff (liftLP f) e = if e (Fin.last n) = 0 then lpCoeff f (Fin.init e) else 0 := by
  refine AddMonoidAlgebra.induction_linear f ?_ ?_ ?_
  · simp [lpCoeff_zero]
  · intro x y hx hy; rw [map_add, lpCoeff_add, hx, hy, lpCoeff_add]; split_ifs <;> ring
  · intro a c
    rw [liftLP_single, lpCoeff_single, lpCoeff_single]
    by_cases h0 : e (Fin.last n) = 0
    · rw [if_pos h0]
      have hiff : Fin.snoc a 0 = e ↔ a = Fin.init e := by
        constructor
        · intro he; ext r; rw [← he]; simp [Fin.init]
        · intro he; ext r; refine Fin.lastCases ?_ ?_ r
          · simp [h0]
          · intro j; rw [he]; simp [Fin.init]
      by_cases h : a = Fin.init e
      · rw [if_pos (hiff.mpr h), if_pos h]
      · rw [if_neg (fun he => h (hiff.mp he)), if_neg h]
    · rw [if_neg h0, if_neg]
      intro he; apply h0; rw [← he]; simp

lemma shiftLP_coeff {n : ℕ} (f : LP n) (e : Exp (n + 1)) :
    lpCoeff (shiftLP f) e = if e 0 = 0 then lpCoeff f (Fin.tail e) else 0 := by
  refine AddMonoidAlgebra.induction_linear f ?_ ?_ ?_
  · simp [lpCoeff_zero]
  · intro x y hx hy; rw [map_add, lpCoeff_add, hx, hy, lpCoeff_add]; split_ifs <;> ring
  · intro a c
    rw [shiftLP_single, lpCoeff_single, lpCoeff_single]
    by_cases h0 : e 0 = 0
    · rw [if_pos h0]
      have hiff : Fin.cons 0 a = e ↔ a = Fin.tail e := by
        constructor
        · intro he; ext r; rw [← he]; simp [Fin.tail]
        · intro he; ext r; refine Fin.cases ?_ ?_ r
          · simp [h0]
          · intro j; rw [he]; simp [Fin.tail]
      by_cases h : a = Fin.tail e
      · rw [if_pos (hiff.mpr h), if_pos h]
      · rw [if_neg (fun he => h (hiff.mp he)), if_neg h]
    · rw [if_neg h0, if_neg]
      intro he; apply h0; rw [← he]; simp

/-- Extract the coefficient of `x_n^r` from `f : LP (n + 1)` as an element of `LP n`. -/
def coeffLastMonom {n : ℕ} (r : ℤ) (a : Exp (n + 1)) : LP n :=
  if a (Fin.last n) = r then lpMonom (Fin.init a) else 0

def coeffLast {n : ℕ} (r : ℤ) : LP (n + 1) →ₗ[ℤ] LP n where
  toFun f := f.coeff.sum (fun a c => c • coeffLastMonom r a)
  map_add' f g := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index']
    · intro a; exact zero_smul ℤ _
    · intro a c₁ c₂; exact add_smul c₁ c₂ _
  map_smul' s f := by
    rw [AddMonoidAlgebra.coeff_smul, RingHom.id_apply]
    rw [Finsupp.sum_of_support_subset (s • f.coeff) Finsupp.support_smul
      (fun a (c : ℤ) => c • coeffLastMonom r a) (fun a _ => zero_smul ℤ _)]
    rw [Finsupp.sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [Finsupp.smul_apply, mul_assoc]

lemma coeffLast_single {n : ℕ} (r : ℤ) (a : Exp (n + 1)) (c : ℤ) :
    coeffLast r (AddMonoidAlgebra.single a c) =
      if a (Fin.last n) = r then AddMonoidAlgebra.single (Fin.init a) c else 0 := by
  change (AddMonoidAlgebra.single a c).coeff.sum (fun b d => d • coeffLastMonom r b) = _
  rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
  unfold coeffLastMonom
  split_ifs <;> simp [lpMonom, AddMonoidAlgebra.smul_single]

lemma lpCoeff_coeffLast {n : ℕ} (r : ℤ) (f : LP (n + 1)) (a : Exp n) :
    lpCoeff (coeffLast r f) a = lpCoeff f (Fin.snoc a r) := by
  refine AddMonoidAlgebra.induction_linear f ?_ ?_ ?_
  · simp [lpCoeff_zero]
  · intro x y hx hy; rw [map_add, lpCoeff_add, lpCoeff_add, hx, hy]
  · intro b c
    rw [coeffLast_single, lpCoeff_single]
    by_cases hbr : b (Fin.last n) = r
    · rw [if_pos hbr, lpCoeff_single]
      have hiff : Fin.init b = a ↔ b = Fin.snoc a r := by
        constructor
        · intro he; ext k; refine Fin.lastCases ?_ ?_ k
          · simp [hbr]
          · intro j; rw [← he]; simp [Fin.init]
        · intro he; rw [he]; ext j; simp [Fin.init]
      by_cases h : Fin.init b = a
      · rw [if_pos h, if_pos (hiff.mp h)]
      · rw [if_neg h, if_neg (fun e => h (hiff.mpr e))]
    · rw [if_neg hbr, lpCoeff_zero, if_neg]
      intro heq; apply hbr; rw [heq]; simp

lemma coeffLast_liftLP_mul {n : ℕ} (r : ℤ) (g : LP n) (f : LP (n + 1)) :
    coeffLast r (liftLP g * f) = g * coeffLast r f := by
  apply lp_ext; intro a
  rw [lpCoeff_coeffLast, lpCoeff_mul_sum, lpCoeff_mul_sum]
  have h1 : ∑ e ∈ (liftLP g).coeff.support, (liftLP g).coeff e * f.coeff (Fin.snoc a r - e) =
      ∑ b ∈ g.coeff.support, g.coeff b * f.coeff (Fin.snoc (a - b) r) := by
    refine Finset.sum_bij (fun e _ => Fin.init e) ?_ ?_ ?_ ?_
    · intro e he
      rw [Finsupp.mem_support_iff] at he ⊢
      change lpCoeff (liftLP g) e ≠ 0 at he
      rw [liftLP_coeff] at he
      by_cases h0 : e (Fin.last n) = 0
      · rw [if_pos h0] at he; exact he
      · rw [if_neg h0] at he; exact absurd rfl he
    · intro e₁ he₁ e₂ he₂ heq
      have h0₁ : e₁ (Fin.last n) = 0 := by
        by_contra h0; rw [Finsupp.mem_support_iff] at he₁
        change lpCoeff (liftLP g) e₁ ≠ 0 at he₁; rw [liftLP_coeff, if_neg h0] at he₁; exact he₁ rfl
      have h0₂ : e₂ (Fin.last n) = 0 := by
        by_contra h0; rw [Finsupp.mem_support_iff] at he₂
        change lpCoeff (liftLP g) e₂ ≠ 0 at he₂; rw [liftLP_coeff, if_neg h0] at he₂; exact he₂ rfl
      ext k; refine Fin.lastCases ?_ ?_ k
      · rw [h0₁, h0₂]
      · intro j; exact congrFun heq j
    · intro b hb
      refine ⟨Fin.snoc b 0, ?_, by ext j; simp [Fin.init]⟩
      rw [Finsupp.mem_support_iff] at hb ⊢
      change lpCoeff (liftLP g) (Fin.snoc b 0) ≠ 0
      rw [liftLP_coeff]; simpa [Fin.init] using hb
    · intro e he
      have h0 : e (Fin.last n) = 0 := by
        by_contra h0; rw [Finsupp.mem_support_iff] at he
        change lpCoeff (liftLP g) e ≠ 0 at he; rw [liftLP_coeff, if_neg h0] at he; exact he rfl
      have hlg : (liftLP g).coeff e = g.coeff (Fin.init e) := by
        change lpCoeff (liftLP g) e = _; rw [liftLP_coeff, if_pos h0]
      have hsub : Fin.snoc a r - e = Fin.snoc (a - Fin.init e) r := by
        ext k; refine Fin.lastCases ?_ ?_ k
        · simp [h0]
        · intro j; simp [Fin.init]
      rw [hlg, hsub]
  rw [h1]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1; exact (lpCoeff_coeffLast r f (a - b)).symm

lemma coeffLast_mul_lpRatio_pow {n : ℕ} (i : Fin n) (r : ℤ) (s : ℕ) (f : LP (n + 1)) :
    coeffLast r (f * lpRatio i.castSucc (Fin.last n) ^ s) =
      lpX i ^ s * coeffLast (r + (s : ℤ)) f := by
  apply lp_ext; intro a
  rw [lpCoeff_coeffLast, mul_comm f, lpRatio_pow, lpMonom_mul_coeff]
  have hpow : lpX i ^ s = lpMonom ((s : ℤ) • unitExp i) := by
    induction s with
    | zero => simp [lpMonom_zero]
    | succ s ih =>
      rw [pow_succ, ih, lpX, lpMonom_mul]
      congr 1; ext j; simp; ring
  rw [hpow, lpMonom_mul_coeff, lpCoeff_coeffLast]
  congr 1; ext k; refine Fin.lastCases ?_ ?_ k
  · simp [unitExp, Fin.castSucc_ne_last]
  · intro j; simp [unitExp, Pi.single_apply, Fin.castSucc_inj]

/-- Coefficient-wise `x_n^r` extraction on `PS (n + 1) →ₗ[ℤ] PS n`. -/
def psCoeffLast {n : ℕ} (r : ℤ) : PS (n + 1) →ₗ[ℤ] PS n where
  toFun P := PowerSeries.mk fun d => coeffLast r (PowerSeries.coeff d P)
  map_add' P Q := PowerSeries.ext fun d => by simp
  map_smul' c P := PowerSeries.ext fun d => by
    simp only [PowerSeries.coeff_mk, RingHom.id_apply]
    have h1 : PowerSeries.coeff d (c • P) = c • PowerSeries.coeff d P := map_zsmul _ c P
    have h2 : PowerSeries.coeff d (c • PowerSeries.mk fun k => coeffLast r (PowerSeries.coeff k P)) =
      c • coeffLast r (PowerSeries.coeff d P) := by rw [map_zsmul, PowerSeries.coeff_mk]
    rw [h1, h2, map_zsmul]

lemma psCoeffLast_coeff {n : ℕ} (r : ℤ) (P : PS (n + 1)) (d : ℕ) :
    PowerSeries.coeff d (psCoeffLast r P) = coeffLast r (PowerSeries.coeff d P) := by
  simp [psCoeffLast]

lemma psCoeffLast_liftPS_mul {n : ℕ} (r : ℤ) (P : PS n) (Q : PS (n + 1)) :
    psCoeffLast r (liftPS P * Q) = P * psCoeffLast r Q :=
  PowerSeries.ext fun d => by
    rw [psCoeffLast_coeff, PowerSeries.coeff_mul, PowerSeries.coeff_mul, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [psCoeffLast_coeff, show PowerSeries.coeff x.1 (liftPS P) = liftLP (PowerSeries.coeff x.1 P) by
      simp [liftPS], coeffLast_liftLP_mul]

lemma psConstTerm_eq_psCoeffLast {n : ℕ} (P : PS (n + 1)) :
    psConstTerm (n + 1) P = psConstTerm n (psCoeffLast 0 P) :=
  PowerSeries.ext fun d => by
    rw [psConstTerm_coeff, psConstTerm_coeff, psCoeffLast_coeff, lpCoeff_coeffLast]
    congr 1; ext k; refine Fin.lastCases ?_ ?_ k <;> simp

/-- Factor `omegaT (n + 1) = liftPS (omegaT n) * prod_{i < n} omegaFac i.castSucc (Fin.last n)`. -/
def lastOm (n m : ℕ) : PS (n + 1) :=
  ∏ i ∈ Finset.univ.filter (fun i : Fin n => i.val < m), omegaFac i.castSucc (Fin.last n)

lemma omegaT_succ_last (n : ℕ) :
    omegaT (n + 1) = liftPS (omegaT n) * lastOm n n := by
  unfold omegaT lastOm
  rw [map_prod]
  have hdisj : Disjoint
      ((omegaPairs n).image (fun p => (p.1.castSucc, p.2.castSucc)))
      (Finset.univ.image (fun i : Fin n => (i.castSucc, Fin.last n))) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨q, _, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨i, _, heq⟩
    have := congrArg Prod.snd heq
    exact Fin.castSucc_ne_last q.2 this.symm
  have hunion : omegaPairs (n + 1) =
      (omegaPairs n).image (fun p => (p.1.castSucc, p.2.castSucc)) ∪
      Finset.univ.image (fun i : Fin n => (i.castSucc, Fin.last n)) := by
    ext ⟨p1, p2⟩
    simp only [omegaPairs, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · intro hlt
      refine Fin.lastCases ?_ ?_ p2 hlt
      · intro hlt
        right
        have h1ne : p1 ≠ Fin.last n := ne_of_lt hlt
        obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.mpr h1ne
        exact ⟨i, Prod.ext hi rfl⟩
      · intro j hlt
        left
        have h1lt : p1.val < j.val := hlt
        have h1ne : p1 ≠ Fin.last n := by
          intro h; rw [h] at h1lt; simp at h1lt; omega
        obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.mpr h1ne
        refine ⟨(i, j), ?_, Prod.ext hi rfl⟩
        change i.val < j.val
        rw [← hi] at h1lt; exact h1lt
    · rintro (⟨q, hq, heq⟩ | ⟨i, heq⟩)
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact hq
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact Fin.castSucc_lt_last i
  rw [hunion, Finset.prod_union hdisj]
  congr 1
  · rw [Finset.prod_image]
    · exact Finset.prod_congr rfl fun p _ => (liftPS_omegaFac p.1 p.2).symm
    · intro p₁ _ p₂ _ heq
      exact Prod.ext (Fin.castSucc_injective _ (congrArg Prod.fst heq))
        (Fin.castSucc_injective _ (congrArg Prod.snd heq))
  · have hfilt : Finset.univ.filter (fun i : Fin n => i.val < n) = Finset.univ := by
      ext i; simp
    rw [hfilt, Finset.prod_image]
    intro i₁ _ i₂ _ heq
    exact Fin.castSucc_injective _ (congrArg Prod.fst heq)

/-- Partial `t`-weighted homogeneous polynomial `H_m(s) = sum_{|a|=s} t^{sum_{i<m} a_i} x^a`. -/
def partialH (k m s : ℕ) : PS k :=
  ∑ a ∈ natDegSet k s,
    PowerSeries.X ^ (∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < m), a i) *
      PowerSeries.C (lpMonom (natToExp a))

lemma psCoeffLast_mul_omegaFac {n : ℕ} (i : Fin n) (d : ℕ) (P : PS (n + 1))
    (hP : ∀ r : ℕ, d < r → psCoeffLast (r : ℤ) P = 0) :
    (∀ r : ℕ, d < r → psCoeffLast (r : ℤ) (P * omegaFac i.castSucc (Fin.last n)) = 0) ∧
    (∀ r : ℕ, r ≤ d →
      psCoeffLast (r : ℤ) (P * omegaFac i.castSucc (Fin.last n)) =
        psCoeffLast (r : ℤ) P +
          ∑ s ∈ Finset.Icc 1 (d - r),
            (PowerSeries.X ^ s - PowerSeries.X ^ (s - 1)) * PowerSeries.C (lpX i ^ s) *
              psCoeffLast ((r + s : ℕ) : ℤ) P) := by
  have hOm_coeff : ∀ e : ℕ, PowerSeries.coeff e (omegaFac i.castSucc (Fin.last n)) =
      lpRatio i.castSucc (Fin.last n) ^ e - lpRatio i.castSucc (Fin.last n) ^ (e + 1) := by
    intro e; unfold omegaFac; rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, sub_mul, one_mul, pow_succ']
  have hstep : ∀ (r : ℕ) (m : ℕ),
      PowerSeries.coeff m (psCoeffLast (r : ℤ) (P * omegaFac i.castSucc (Fin.last n))) =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
          (lpX i ^ p.2 * coeffLast ((r + p.2 : ℕ) : ℤ) (PowerSeries.coeff p.1 P) -
           lpX i ^ (p.2 + 1) * coeffLast ((r + (p.2 + 1) : ℕ) : ℤ) (PowerSeries.coeff p.1 P)) := by
    intro r m
    rw [psCoeffLast_coeff, PowerSeries.coeff_mul, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hOm_coeff p.2, mul_sub, map_sub, coeffLast_mul_lpRatio_pow, coeffLast_mul_lpRatio_pow]
    push_cast; rfl
  constructor
  · intro r hr
    apply PowerSeries.ext; intro m
    rw [hstep r m, map_zero]
    refine Finset.sum_eq_zero fun p _ => ?_
    have h1 : coeffLast ((r + p.2 : ℕ) : ℤ) (PowerSeries.coeff p.1 P) = 0 := by
      have := congrArg (PowerSeries.coeff p.1) (hP (r + p.2) (by omega))
      simpa [psCoeffLast_coeff] using this
    have h2 : coeffLast ((r + (p.2 + 1) : ℕ) : ℤ) (PowerSeries.coeff p.1 P) = 0 := by
      have := congrArg (PowerSeries.coeff p.1) (hP (r + (p.2 + 1)) (by omega))
      simpa [psCoeffLast_coeff] using this
    rw [h1, h2, mul_zero, mul_zero, sub_self]
  · intro r hr
    have hXpow : ∀ (k m : ℕ) (Q : PS n), k ≤ m →
        PowerSeries.coeff m (PowerSeries.X ^ k * Q) = PowerSeries.coeff (m - k) Q := by
      intro k; induction k with
      | zero => intro m Q _; simp
      | succ k ih =>
        intro m Q hkm
        cases m with
        | zero => omega
        | succ m =>
          rw [pow_succ', mul_assoc, PowerSeries.coeff_succ_X_mul, ih m Q (by omega),
            Nat.succ_sub_succ_eq_sub]
    have hXpow_gt : ∀ (k m : ℕ) (Q : PS n), m < k → PowerSeries.coeff m (PowerSeries.X ^ k * Q) = 0 := by
      intro k; induction k with
      | zero => intro m Q hmk; omega
      | succ k ih =>
        intro m Q hmk
        cases m with
        | zero => rw [pow_succ', mul_assoc, PowerSeries.coeff_zero_X_mul]
        | succ m => rw [pow_succ', mul_assoc, PowerSeries.coeff_succ_X_mul, ih m Q (by omega)]
    apply PowerSeries.ext; intro m
    rw [hstep r m]
    have hA : ∀ s : ℕ, s ≤ m →
        PowerSeries.coeff m ((PowerSeries.X ^ s - PowerSeries.X ^ (s - 1)) *
          PowerSeries.C (lpX i ^ s) * psCoeffLast ((r + s : ℕ) : ℤ) P) =
        if s = 0 then 0 else
          lpX i ^ s * coeffLast ((r + s : ℕ) : ℤ) (PowerSeries.coeff (m - s) P) -
          lpX i ^ s * coeffLast ((r + s : ℕ) : ℤ) (PowerSeries.coeff (m - (s - 1)) P) := by
      intro s hsm
      by_cases hs0 : s = 0
      · subst hs0; simp
      · rw [if_neg hs0]
        rw [sub_mul, sub_mul, map_sub]
        rw [mul_assoc, mul_assoc, hXpow s m _ hsm, hXpow (s - 1) m _ (by omega),
          PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, psCoeffLast_coeff, psCoeffLast_coeff]
    have hA_gt : ∀ s : ℕ, m < s →
        PowerSeries.coeff m ((PowerSeries.X ^ s - PowerSeries.X ^ (s - 1)) *
          PowerSeries.C (lpX i ^ s) * psCoeffLast ((r + s : ℕ) : ℤ) P) =
        if s = m + 1 then -lpX i ^ (m + 1) * coeffLast ((r + (m + 1) : ℕ) : ℤ) (PowerSeries.coeff 0 P) else 0 := by
      intro s hms
      rw [sub_mul, sub_mul, map_sub, mul_assoc, mul_assoc, hXpow_gt s m _ hms, zero_sub]
      by_cases hsm1 : s = m + 1
      · subst hsm1; rw [if_pos rfl]
        simp only [Nat.add_sub_cancel]
        rw [hXpow m m _ le_rfl, Nat.sub_self, PowerSeries.coeff_C_mul, psCoeffLast_coeff]; ring
      · rw [if_neg hsm1, hXpow_gt (s - 1) m _ (by omega), neg_zero]
    -- Convert antidiagonal sum to range (m + 1) sum!
    have hanti : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
        (lpX i ^ p.2 * coeffLast ((r + p.2 : ℕ) : ℤ) (PowerSeries.coeff p.1 P) -
         lpX i ^ (p.2 + 1) * coeffLast ((r + (p.2 + 1) : ℕ) : ℤ) (PowerSeries.coeff p.1 P)) =
      ∑ s ∈ Finset.range (m + 1),
        (lpX i ^ s * coeffLast ((r + s : ℕ) : ℤ) (PowerSeries.coeff (m - s) P) -
         lpX i ^ (s + 1) * coeffLast ((r + (s + 1) : ℕ) : ℤ) (PowerSeries.coeff (m - s) P)) := by
      refine Finset.sum_bij (fun p _ => p.2) ?_ ?_ ?_ ?_
      · intro p hp
        have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        rw [Finset.mem_range]; omega
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hp₁
        have h2 := Finset.HasAntidiagonal.mem_antidiagonal.mp hp₂
        exact Prod.ext (by omega) heq
      · intro s hs
        rw [Finset.mem_range] at hs
        exact ⟨(m - s, s), Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega), rfl⟩
      · intro p hp
        have h1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        have : p.1 = m - p.2 := by omega
        rw [this]
    rw [hanti, map_add, map_sum, psCoeffLast_coeff]
    -- Note that for s > d - r, coeffLast (r + s) (coeff _ P) = 0!
    -- Extend both sums up to N = max (d - r) (m + 1)!
    set N := max (d - r) (m + 1)
    have hzero_hi : ∀ (s : ℕ) (e : ℕ), d - r < s →
        coeffLast ((r + s : ℕ) : ℤ) (PowerSeries.coeff e P) = 0 := by
      intro s e hs
      have := congrArg (PowerSeries.coeff e) (hP (r + s) (by omega))
      simpa [psCoeffLast_coeff] using this
    -- Rewrite RHS sum over Icc 1 (d - r) as sum over Icc 1 (m + 1)!
    have hRHS_eq : ∑ s ∈ Finset.Icc 1 (d - r),
        PowerSeries.coeff m ((PowerSeries.X ^ s - PowerSeries.X ^ (s - 1)) *
          PowerSeries.C (lpX i ^ s) * psCoeffLast ((r + s : ℕ) : ℤ) P) =
      ∑ s ∈ Finset.Icc 1 (m + 1),
        PowerSeries.coeff m ((PowerSeries.X ^ s - PowerSeries.X ^ (s - 1)) *
          PowerSeries.C (lpX i ^ s) * psCoeffLast ((r + s : ℕ) : ℤ) P) := by
      have h1 : ∑ s ∈ Finset.Icc 1 (d - r),
          PowerSeries.coeff m ((PowerSeries.X ^ s - PowerSeries.X ^ (s - 1)) *
            PowerSeries.C (lpX i ^ s) * psCoeffLast ((r + s : ℕ) : ℤ) P) =
        ∑ s ∈ Finset.Icc 1 N,
          PowerSeries.coeff m ((PowerSeries.X ^ s - PowerSeries.X ^ (s - 1)) *
            PowerSeries.C (lpX i ^ s) * psCoeffLast ((r + s : ℕ) : ℤ) P) := by
        refine Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_left _ _)) fun s hs hnot => ?_
        rw [Finset.mem_Icc] at hs hnot
        have hgt : d - r < s := by omega
        rw [hP (r + s) (by omega), mul_zero, map_zero]
      have h2 : ∑ s ∈ Finset.Icc 1 (m + 1),
          PowerSeries.coeff m ((PowerSeries.X ^ s - PowerSeries.X ^ (s - 1)) *
            PowerSeries.C (lpX i ^ s) * psCoeffLast ((r + s : ℕ) : ℤ) P) =
        ∑ s ∈ Finset.Icc 1 N,
          PowerSeries.coeff m ((PowerSeries.X ^ s - PowerSeries.X ^ (s - 1)) *
            PowerSeries.C (lpX i ^ s) * psCoeffLast ((r + s : ℕ) : ℤ) P) := by
        refine Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_right _ _)) fun s hs hnot => ?_
        rw [Finset.mem_Icc] at hs hnot
        have hgt : m + 1 < s := by omega
        rw [hA_gt s (by omega), if_neg (by omega)]
      rw [h1, h2]
    rw [hRHS_eq]
    -- Split Icc 1 (m + 1) into Icc 1 m and {m + 1}
    have hIcc_split : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hm1_not : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hIcc_split, Finset.sum_insert hm1_not, hA_gt (m + 1) (Nat.lt_succ_self m), if_pos rfl]
    have hIcc_m : ∑ s ∈ Finset.Icc 1 m,
        PowerSeries.coeff m ((PowerSeries.X ^ s - PowerSeries.X ^ (s - 1)) *
          PowerSeries.C (lpX i ^ s) * psCoeffLast ((r + s : ℕ) : ℤ) P) =
      ∑ s ∈ Finset.Icc 1 m,
        (lpX i ^ s * coeffLast ((r + s : ℕ) : ℤ) (PowerSeries.coeff (m - s) P) -
         lpX i ^ s * coeffLast ((r + s : ℕ) : ℤ) (PowerSeries.coeff (m - (s - 1)) P)) :=
      Finset.sum_congr rfl fun s hs => by
        rw [Finset.mem_Icc] at hs
        rw [hA s hs.2, if_neg (by omega)]
    rw [hIcc_m]
    -- Now both sides are finite sums of identical terms!
    -- LHS = ∑_{s=0}^m (A s - B s), where B s = lpX i^{s+1} * coeffLast (r+s+1) (coeff (m-s) P)
    -- RHS = A 0 + (- B m) + ∑_{s=1}^m (A s - B (s-1))!
    let A : ℕ → LP n := fun s => lpX i ^ s * coeffLast ((r + s : ℕ) : ℤ) (PowerSeries.coeff (m - s) P)
    let B : ℕ → LP n := fun s => lpX i ^ (s + 1) * coeffLast ((r + (s + 1) : ℕ) : ℤ) (PowerSeries.coeff (m - s) P)
    have hL : ∑ s ∈ Finset.range (m + 1), (A s - B s) =
        (∑ s ∈ Finset.range (m + 1), A s) - ∑ s ∈ Finset.range (m + 1), B s := Finset.sum_sub_distrib _ _
    have hA_split : ∑ s ∈ Finset.range (m + 1), A s = A 0 + ∑ s ∈ Finset.Icc 1 m, A s := by
      have hset : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
        ext s; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hset, Finset.sum_insert (by simp)]
    have hB_split : ∑ s ∈ Finset.range (m + 1), B s = B m + ∑ s ∈ Finset.range m, B s := by
      rw [Finset.sum_range_succ, add_comm]
    have hB_shift : ∑ s ∈ Finset.range m, B s =
        ∑ s ∈ Finset.Icc 1 m, lpX i ^ s * coeffLast ((r + s : ℕ) : ℤ) (PowerSeries.coeff (m - (s - 1)) P) := by
      refine Finset.sum_bij (fun s _ => s + 1) ?_ ?_ ?_ ?_
      · intro s hs; rw [Finset.mem_range] at hs; rw [Finset.mem_Icc]; omega
      · intro s₁ _ s₂ _ h; omega
      · intro s hs; rw [Finset.mem_Icc] at hs
        exact ⟨s - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro s _; simp [B]
    have hA0 : A 0 = coeffLast (r : ℤ) (PowerSeries.coeff m P) := by simp [A]
    have hBm : B m = lpX i ^ (m + 1) * coeffLast ((r + (m + 1) : ℕ) : ℤ) (PowerSeries.coeff 0 P) := by
      simp [B]
    change ∑ s ∈ Finset.range (m + 1), (A s - B s) =
      coeffLast (r : ℤ) (PowerSeries.coeff m P) +
      (-lpX i ^ (m + 1) * coeffLast ((r + (m + 1) : ℕ) : ℤ) (PowerSeries.coeff 0 P) +
        ∑ s ∈ Finset.Icc 1 m, (A s - lpX i ^ s * coeffLast ((r + s : ℕ) : ℤ) (PowerSeries.coeff (m - (s - 1)) P)))
    rw [hL, hA_split, hB_split, hB_shift, hA0, Finset.sum_sub_distrib]
    have hneg : -lpX i ^ (m + 1) * coeffLast ((r + (m + 1) : ℕ) : ℤ) (PowerSeries.coeff 0 P) = -B m := by
      rw [hBm]; ring
    rw [hneg]; abel

/-- Key last-variable elimination identity on `hPoly (k + 1) (d + 1) * x_k⁻¹ * lastOm k m`. -/
lemma elimLast_hPoly (k d : ℕ) :
    ∀ m ≤ k,
      (∀ r : ℕ, d < r →
        psCoeffLast (r : ℤ) (PowerSeries.C (hPoly (k + 1) (d + 1) * lpXInv (Fin.last k)) * lastOm k m) = 0) ∧
      (∀ r : ℕ, r ≤ d →
        psCoeffLast (r : ℤ) (PowerSeries.C (hPoly (k + 1) (d + 1) * lpXInv (Fin.last k)) * lastOm k m) =
          partialH k m (d - r)) := by
  intro m hm
  induction m with
  | zero =>
    have hOm0 : lastOm k 0 = 1 := by simp [lastOm]
    rw [hOm0, mul_one]
    have hcoeff_base : ∀ (r : ℕ) (e : Exp k),
        lpCoeff (coeffLast (r : ℤ) (hPoly (k + 1) (d + 1) * lpXInv (Fin.last k))) e =
          if r ≤ d ∧ (∀ j, 0 ≤ e j) ∧ totalSum e = ((d - r : ℕ) : ℤ) then 1 else 0 := by
      intro r e
      rw [lpCoeff_coeffLast, mul_comm, lpXInv, lpMonom_mul_coeff, lpCoeff_hPoly]
      have hvec : Fin.snoc (α := fun _ => ℤ) e (r : ℤ) - -unitExp (Fin.last k) =
          Fin.snoc (α := fun _ => ℤ) e ((r + 1 : ℕ) : ℤ) := by
        ext j; refine Fin.lastCases ?_ ?_ j
        · simp [unitExp]
        · intro l; simp [unitExp, Fin.castSucc_ne_last]
      rw [hvec]
      have hnn : (∀ j : Fin (k + 1), 0 ≤ Fin.snoc (α := fun _ => ℤ) e ((r + 1 : ℕ) : ℤ) j) ↔ (∀ j : Fin k, 0 ≤ e j) := by
        constructor
        · intro h j; simpa using h j.castSucc
        · intro h j; refine Fin.lastCases ?_ ?_ j
          · simp; omega
          · intro l; simpa using h l
      have htot : totalSum (Fin.snoc e ((r + 1 : ℕ) : ℤ)) = totalSum e + ((r + 1 : ℕ) : ℤ) := by
        unfold totalSum; rw [Fin.sum_univ_castSucc]; simp
      simp only [hnn, htot]
      have hiff : ((∀ j, 0 ≤ e j) ∧ totalSum e + ((r + 1 : ℕ) : ℤ) = ((d + 1 : ℕ) : ℤ)) ↔
          (r ≤ d ∧ (∀ j, 0 ≤ e j) ∧ totalSum e = ((d - r : ℕ) : ℤ)) := by
        constructor
        · rintro ⟨h1, h2⟩
          have hsum_nn : 0 ≤ totalSum e := Finset.sum_nonneg fun j _ => h1 j
          refine ⟨by omega, h1, by omega⟩
        · rintro ⟨hrd, h1, h2⟩; exact ⟨h1, by omega⟩
      by_cases hc : r ≤ d ∧ (∀ j, 0 ≤ e j) ∧ totalSum e = ((d - r : ℕ) : ℤ)
      · rw [if_pos (hiff.mpr hc), if_pos hc]
      · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]
    constructor
    · intro r hr
      apply PowerSeries.ext; intro e_deg; apply lp_ext; intro e
      rw [psCoeffLast_coeff, map_zero, lpCoeff_zero]
      cases e_deg with
      | zero => rw [PowerSeries.coeff_zero_C, hcoeff_base r e, if_neg (by omega)]
      | succ _ => simp [lpCoeff_zero]
    · intro r hr
      have hpart0 : partialH k 0 (d - r) = PowerSeries.C (hPoly k (d - r)) := by
        unfold partialH hPoly; simp [map_sum]
      rw [hpart0]
      apply PowerSeries.ext; intro e_deg; apply lp_ext; intro e
      rw [psCoeffLast_coeff]
      cases e_deg with
      | zero =>
        rw [PowerSeries.coeff_zero_C, PowerSeries.coeff_zero_C, hcoeff_base r e, lpCoeff_hPoly]
        simp [hr]
      | succ _ => simp [lpCoeff_zero]
  | succ m ih =>
    rcases ih (by omega) with ⟨ih_gt, ih_le⟩
    let im : Fin k := ⟨m, by omega⟩
    have hlast_step : lastOm k (m + 1) = lastOm k m * omegaFac im.castSucc (Fin.last k) := by
      unfold lastOm
      have hset : Finset.univ.filter (fun i : Fin k => i.val < m + 1) =
          insert im (Finset.univ.filter (fun i : Fin k => i.val < m)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, im]
        omega
      have hnot : im ∉ Finset.univ.filter (fun i : Fin k => i.val < m) := by simp [im]
      rw [hset, Finset.prod_insert hnot, mul_comm]
    rw [hlast_step, ← mul_assoc]
    rcases psCoeffLast_mul_omegaFac im d _ ih_gt with ⟨hgt, hle⟩
    refine ⟨hgt, fun r hr => ?_⟩
    rw [hle r hr, ih_le r hr]
    have hsum_ih : ∑ s ∈ Finset.Icc 1 (d - r),
        (PowerSeries.X ^ s - PowerSeries.X ^ (s - 1)) * PowerSeries.C (lpX im ^ s) *
          psCoeffLast ((r + s : ℕ) : ℤ) (PowerSeries.C (hPoly (k + 1) (d + 1) * lpXInv (Fin.last k)) * lastOm k m) =
      ∑ s ∈ Finset.Icc 1 (d - r),
        (PowerSeries.X ^ s - PowerSeries.X ^ (s - 1)) * PowerSeries.C (lpX im ^ s) *
          partialH k m (d - (r + s)) :=
      Finset.sum_congr rfl fun s hs => by
        rw [Finset.mem_Icc] at hs; rw [ih_le (r + s) (by omega)]
    rw [hsum_ih]
    -- Compare coefficient of `t^e` and `x^a` on both sides!
    have hcoeff_partialH : ∀ (m' s : ℕ) (e : ℕ) (v : Exp k),
        lpCoeff (PowerSeries.coeff e (partialH k m' s)) v =
          if (∀ j, 0 ≤ v j) ∧ totalSum v = (s : ℤ) ∧
            (∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < m'), (v j).toNat) = e
          then 1 else 0 := by
      intro m' s e v
      unfold partialH
      rw [map_sum, lpCoeff_finset_sum]
      have hXpowC : ∀ (deg e' : ℕ) (f : LP k),
          PowerSeries.coeff e' (PowerSeries.X ^ deg * PowerSeries.C f) = if deg = e' then f else 0 := by
        intro deg; induction deg with
        | zero =>
          intro e' f; cases e' <;> simp
        | succ deg ihd =>
          intro e' f; cases e' with
          | zero => rw [pow_succ', mul_assoc, PowerSeries.coeff_zero_X_mul]; simp
          | succ e' => rw [pow_succ', mul_assoc, PowerSeries.coeff_succ_X_mul, ihd]; simp
      have hterm : ∀ a ∈ natDegSet k s,
          lpCoeff (PowerSeries.coeff e
            (PowerSeries.X ^ (∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < m'), a j) *
              PowerSeries.C (lpMonom (natToExp a)))) v =
          if (∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < m'), a j) = e ∧ natToExp a = v then 1 else 0 := by
        intro a _
        rw [hXpowC]
        split_ifs with h1 h2 h3
        · rw [lpMonom, lpCoeff_single, if_pos h2.2]
        · rw [lpMonom, lpCoeff_single, if_neg (fun he => h2 ⟨h1, he⟩)]
        · exfalso; exact h1 h3.1
        · exact lpCoeff_zero v
      rw [Finset.sum_congr rfl hterm]
      split_ifs with h
      · rcases h with ⟨hnn, htot, hdeg⟩
        let a : Fin k → ℕ := fun j => (v j).toNat
        have ha_exp : natToExp a = v := by ext j; simp only [natToExp, a]; have := hnn j; omega
        have ha_mem : a ∈ natDegSet k s := by
          rw [mem_natDegSet]
          have hsum : (∑ j : Fin k, (a j : ℤ)) = (s : ℤ) := by
            rw [← htot]; exact Finset.sum_congr rfl fun j _ => congrFun ha_exp j
          exact Nat.cast_injective (R := ℤ) (by simpa [Nat.cast_sum] using hsum)
        rw [Finset.sum_eq_single a]
        · rw [if_pos ⟨hdeg, ha_exp⟩]
        · intro b _ hba; rw [if_neg]; rintro ⟨_, he⟩
          exact hba (natToExp_injective (he.trans ha_exp.symm))
        · intro hna; exact absurd ha_mem hna
      · refine Finset.sum_eq_zero fun a ha => ?_
        rw [if_neg]; rintro ⟨hdeg, heq⟩; apply h; subst heq
        refine ⟨fun j => Nat.cast_nonneg _, ?_, ?_⟩
        · unfold totalSum natToExp; rw [← Nat.cast_sum, mem_natDegSet.mp ha]
        · simpa [natToExp] using hdeg
    -- Helper: coeff of `X^p * C (lpX im ^ s) * partialH k m q` at `(e, v)`
    have hlpX_pow : ∀ s : ℕ, lpX im ^ s = lpMonom ((s : ℤ) • unitExp im) := by
      intro s; induction s with
      | zero => simp [lpMonom_zero]
      | succ s ihs => rw [pow_succ, ihs, lpX, lpMonom_mul]; congr 1; ext j; simp; ring
    have hcoeff_shift : ∀ (p s q e : ℕ) (v : Exp k),
        lpCoeff (PowerSeries.coeff e (PowerSeries.X ^ p * PowerSeries.C (lpX im ^ s) * partialH k m q)) v =
          if p ≤ e ∧ (∀ j, 0 ≤ v j) ∧ (s : ℤ) ≤ v im ∧ totalSum v = ((q + s : ℕ) : ℤ) ∧
            (∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < m), (v j).toNat) + p = e
          then 1 else 0 := by
      intro p s q e v
      rw [mul_assoc]
      have hXp : PowerSeries.coeff e (PowerSeries.X ^ p * (PowerSeries.C (lpX im ^ s) * partialH k m q)) =
          if p ≤ e then PowerSeries.coeff (e - p) (PowerSeries.C (lpX im ^ s) * partialH k m q) else 0 := by
        induction p generalizing e with
        | zero => simp
        | succ p ih =>
          cases e with
          | zero => rw [pow_succ', mul_assoc, PowerSeries.coeff_zero_X_mul, if_neg (Nat.not_succ_le_zero p)]
          | succ e =>
            rw [pow_succ', mul_assoc, PowerSeries.coeff_succ_X_mul, ih]
            simp only [Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub]
      rw [hXp]
      by_cases hpe : p ≤ e
      · rw [if_pos hpe, PowerSeries.coeff_C_mul, hlpX_pow s, lpMonom_mul_coeff, hcoeff_partialH]
        set v' := v - (s : ℤ) • unitExp im
        have hv'_at : ∀ j : Fin k, v' j = if j = im then v im - (s : ℤ) else v j := by
          intro j; simp only [v', Pi.sub_apply, Pi.smul_apply, unitExp, Pi.single_apply, smul_eq_mul]
          split_ifs with h
          · subst h; ring
          · ring
        have hnn_iff : (∀ j, 0 ≤ v' j) ↔ ((∀ j, 0 ≤ v j) ∧ (s : ℤ) ≤ v im) := by
          constructor
          · intro h
            have him := h im; rw [hv'_at im, if_pos rfl] at him
            refine ⟨fun j => ?_, by omega⟩
            by_cases hji : j = im
            · subst hji; omega
            · have := h j; rwa [hv'_at j, if_neg hji] at this
          · rintro ⟨h1, h2⟩ j; rw [hv'_at j]; split_ifs
            · omega
            · exact h1 j
        have htot_eq : totalSum v' = totalSum v - (s : ℤ) := by
          unfold totalSum
          rw [← Finset.add_sum_erase _ v' (Finset.mem_univ im),
            ← Finset.add_sum_erase _ v (Finset.mem_univ im), hv'_at im, if_pos rfl]
          have hrest : ∑ j ∈ Finset.univ.erase im, v' j = ∑ j ∈ Finset.univ.erase im, v j :=
            Finset.sum_congr rfl fun j hj => by rw [hv'_at j, if_neg (Finset.ne_of_mem_erase hj)]
          rw [hrest]; ring
        have hdeg_eq : (∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < m), (v' j).toNat) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < m), (v j).toNat :=
          Finset.sum_congr rfl fun j hj => by
            rw [Finset.mem_filter] at hj
            have hne : j ≠ im := fun h => by rw [h] at hj; simp [im] at hj
            rw [hv'_at j, if_neg hne]
        have hiff : ((∀ j, 0 ≤ v' j) ∧ totalSum v' = (q : ℤ) ∧
            (∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < m), (v' j).toNat) = e - p) ↔
          (p ≤ e ∧ (∀ j, 0 ≤ v j) ∧ (s : ℤ) ≤ v im ∧ totalSum v = ((q + s : ℕ) : ℤ) ∧
            (∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < m), (v j).toNat) + p = e) := by
          rw [hnn_iff, htot_eq, hdeg_eq]
          constructor
          · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨hpe, h1, h2, by omega, by omega⟩
          · rintro ⟨_, h1, h2, h3, h4⟩; exact ⟨⟨h1, h2⟩, by omega, by omega⟩
        by_cases hcond : p ≤ e ∧ (∀ j, 0 ≤ v j) ∧ (s : ℤ) ≤ v im ∧ totalSum v = ((q + s : ℕ) : ℤ) ∧
            (∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < m), (v j).toNat) + p = e
        · rw [if_pos (hiff.mpr hcond), if_pos hcond]
        · rw [if_neg (fun h => hcond (hiff.mp h)), if_neg hcond]
      · rw [if_neg hpe, lpCoeff_zero, if_neg (fun h => hpe h.1)]
    -- Now prove equality of `PS k` by `PowerSeries.ext` and `lp_ext`!
    apply PowerSeries.ext; intro e; apply lp_ext; intro v
    rw [map_add, lpCoeff_add, map_sum, lpCoeff_finset_sum, hcoeff_partialH, hcoeff_partialH]
    set degM := ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < m), (v j).toNat
    have hdeg_succ : (∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < m + 1), (v j).toNat) =
        degM + (v im).toNat := by
      have hset : Finset.univ.filter (fun j : Fin k => j.val < m + 1) =
          insert im (Finset.univ.filter (fun j : Fin k => j.val < m)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, im]
        omega
      have hnot : im ∉ Finset.univ.filter (fun j : Fin k => j.val < m) := by simp [im]
      rw [hset, Finset.sum_insert hnot, add_comm]
    rw [hdeg_succ]
    -- Simplify each summand s ∈ Icc 1 (d - r)
    have hterm_s : ∀ s ∈ Finset.Icc 1 (d - r),
        lpCoeff (PowerSeries.coeff e ((PowerSeries.X ^ s - PowerSeries.X ^ (s - 1)) *
          PowerSeries.C (lpX im ^ s) * partialH k m (d - (r + s)))) v =
        if (∀ j, 0 ≤ v j) ∧ totalSum v = ((d - r : ℕ) : ℤ) ∧ s ≤ (v im).toNat then
          (if degM + s = e then (1 : ℤ) else 0) - (if degM + (s - 1) = e then 1 else 0)
        else 0 := by
      intro s hs
      rw [Finset.mem_Icc] at hs
      rw [sub_mul, sub_mul, map_sub, lpCoeff_sub, hcoeff_shift, hcoeff_shift]
      have hq : d - (r + s) + s = d - r := by omega
      rw [hq]
      by_cases hbase : (∀ j, 0 ≤ v j) ∧ totalSum v = ((d - r : ℕ) : ℤ) ∧ s ≤ (v im).toNat
      · rw [if_pos hbase]
        have hs_le : (s : ℤ) ≤ v im := by have := hbase.1 im; omega
        have h1 : (s ≤ e ∧ (∀ j, 0 ≤ v j) ∧ (s : ℤ) ≤ v im ∧ totalSum v = ((d - r : ℕ) : ℤ) ∧ degM + s = e) ↔
            degM + s = e := ⟨fun h => h.2.2.2.2, fun h => ⟨by omega, hbase.1, hs_le, hbase.2.1, h⟩⟩
        have h2 : (s - 1 ≤ e ∧ (∀ j, 0 ≤ v j) ∧ (s : ℤ) ≤ v im ∧ totalSum v = ((d - r : ℕ) : ℤ) ∧ degM + (s - 1) = e) ↔
            degM + (s - 1) = e := ⟨fun h => h.2.2.2.2, fun h => ⟨by omega, hbase.1, hs_le, hbase.2.1, h⟩⟩
        change (if s ≤ e ∧ (∀ j, 0 ≤ v j) ∧ (s : ℤ) ≤ v im ∧ totalSum v = ((d - r : ℕ) : ℤ) ∧ degM + s = e then (1 : ℤ) else 0) -
          (if s - 1 ≤ e ∧ (∀ j, 0 ≤ v j) ∧ (s : ℤ) ≤ v im ∧ totalSum v = ((d - r : ℕ) : ℤ) ∧ degM + (s - 1) = e then 1 else 0) = _
        simp only [h1, h2]
      · rw [if_neg hbase]
        have hnot1 : ¬ (s ≤ e ∧ (∀ j, 0 ≤ v j) ∧ (s : ℤ) ≤ v im ∧ totalSum v = ((d - r : ℕ) : ℤ) ∧ degM + s = e) := by
          rintro ⟨_, h1, h2, h3, _⟩; exact hbase ⟨h1, h3, by omega⟩
        have hnot2 : ¬ (s - 1 ≤ e ∧ (∀ j, 0 ≤ v j) ∧ (s : ℤ) ≤ v im ∧ totalSum v = ((d - r : ℕ) : ℤ) ∧ degM + (s - 1) = e) := by
          rintro ⟨_, h1, h2, h3, _⟩; exact hbase ⟨h1, h3, by omega⟩
        change (if s ≤ e ∧ (∀ j, 0 ≤ v j) ∧ (s : ℤ) ≤ v im ∧ totalSum v = ((d - r : ℕ) : ℤ) ∧ degM + s = e then (1 : ℤ) else 0) -
          (if s - 1 ≤ e ∧ (∀ j, 0 ≤ v j) ∧ (s : ℤ) ≤ v im ∧ totalSum v = ((d - r : ℕ) : ℤ) ∧ degM + (s - 1) = e then 1 else 0) = _
        rw [if_neg hnot1, if_neg hnot2, sub_self]
    rw [Finset.sum_congr rfl hterm_s]
    by_cases hvalid : (∀ j, 0 ≤ v j) ∧ totalSum v = ((d - r : ℕ) : ℤ)
    · have hvim_le : (v im).toNat ≤ d - r := by
        have hle : v im ≤ totalSum v := by
          unfold totalSum
          exact Finset.single_le_sum (f := v) (fun j _ => hvalid.1 j) (Finset.mem_univ im)
        have := hvalid.1 im; omega
      have hsum_restrict : ∑ s ∈ Finset.Icc 1 (d - r),
          (if (∀ j, 0 ≤ v j) ∧ totalSum v = ((d - r : ℕ) : ℤ) ∧ s ≤ (v im).toNat then
            (if degM + s = e then (1 : ℤ) else 0) - (if degM + (s - 1) = e then 1 else 0)
          else 0) =
        ∑ s ∈ Finset.Icc 1 (v im).toNat,
          ((if degM + s = e then (1 : ℤ) else 0) - (if degM + (s - 1) = e then 1 else 0)) := by
        rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right hvim_le)]
        · refine Finset.sum_congr rfl fun s hs => ?_
          rw [Finset.mem_Icc] at hs; rw [if_pos ⟨hvalid.1, hvalid.2, hs.2⟩]
        · intro s hs hnot
          rw [Finset.mem_Icc] at hs hnot
          rw [if_neg]; rintro ⟨_, _, hle⟩; omega
      rw [hsum_restrict]
      -- Telescoping sum!
      have htelesc : ∀ p : ℕ,
          (if degM = e then (1 : ℤ) else 0) +
            ∑ s ∈ Finset.Icc 1 p,
              ((if degM + s = e then (1 : ℤ) else 0) - (if degM + (s - 1) = e then 1 else 0)) =
          if degM + p = e then 1 else 0 := by
        intro p; induction p with
        | zero => simp
        | succ p ihp =>
          have hI : Finset.Icc 1 (p + 1) = insert (p + 1) (Finset.Icc 1 p) := by
            ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hI, Finset.sum_insert (by simp)]
          simp only [Nat.add_sub_cancel]
          linarith [ihp]
      have hL0 : (if (∀ j, 0 ≤ v j) ∧ totalSum v = ((d - r : ℕ) : ℤ) ∧ degM = e then (1 : ℤ) else 0) =
          if degM = e then 1 else 0 := by simp [hvalid.1, hvalid.2]
      have hR0 : (if (∀ j, 0 ≤ v j) ∧ totalSum v = ((d - r : ℕ) : ℤ) ∧ degM + (v im).toNat = e then (1 : ℤ) else 0) =
          if degM + (v im).toNat = e then 1 else 0 := by simp [hvalid.1, hvalid.2]
      rw [hL0, hR0, htelesc (v im).toNat]
    · have hL0 : (if (∀ j, 0 ≤ v j) ∧ totalSum v = ((d - r : ℕ) : ℤ) ∧ degM = e then (1 : ℤ) else 0) = 0 := by
        rw [if_neg]; rintro ⟨h1, h2, _⟩; exact hvalid ⟨h1, h2⟩
      have hR0 : (if (∀ j, 0 ≤ v j) ∧ totalSum v = ((d - r : ℕ) : ℤ) ∧ degM + (v im).toNat = e then (1 : ℤ) else 0) = 0 := by
        rw [if_neg]; rintro ⟨h1, h2, _⟩; exact hvalid ⟨h1, h2⟩
      rw [hL0, hR0, zero_add]
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [if_neg]; rintro ⟨h1, h2, _⟩; exact hvalid ⟨h1, h2⟩

/-- Core evaluation lemma: `pairT k (C (hPoly k k)) (C (lpMonom (-1))) = t^{C(k, 2)}`. -/
lemma pairT_h_one (k : ℕ) :
    pairT k (PowerSeries.C (hPoly k k)) (PowerSeries.C (lpMonom (fun _ => -1))) =
      PowerSeries.X ^ (k.choose 2) := by
  induction k with
  | zero =>
    apply PowerSeries.ext; intro d
    rw [pairT, psConstTerm_coeff]
    have hh0 : hPoly 0 0 = 1 := by
      unfold hPoly natDegSet; simp
      rw [← lpMonom_zero]; congr 1; ext r; exact r.elim0
    have hm0 : lpMonom (fun _ : Fin 0 => (-1 : ℤ)) = 1 := by
      rw [← lpMonom_zero]; congr 1; ext r; exact r.elim0
    have hOm0 : omegaT 0 = 1 := by unfold omegaT omegaPairs; simp
    rw [hh0, hm0, hOm0, map_one, mul_one, mul_one, show Nat.choose 0 2 = 0 by decide, pow_zero]
    cases d with
    | zero => simp [lpCoeff_single, show (1 : LP 0) = AddMonoidAlgebra.single 0 1 from rfl]
    | succ d => simp [lpCoeff_zero]
  | succ k ih =>
    rw [pairT, omegaT_succ_last, psConstTerm_eq_psCoeffLast]
    have hmon : (lpMonom (fun _ : Fin (k + 1) => (-1 : ℤ))) =
        liftLP (lpMonom (fun _ : Fin k => (-1 : ℤ))) * lpXInv (Fin.last k) := by
      rw [liftLP_lpMonom, lpXInv, lpMonom_mul]; congr 1
      ext j; refine Fin.lastCases ?_ ?_ j
      · simp [unitExp]
      · intro r; simp [unitExp, Fin.castSucc_ne_last]
    have hrearr : PowerSeries.C (hPoly (k + 1) (k + 1)) * PowerSeries.C (lpMonom (fun _ => -1)) *
        (liftPS (omegaT k) * lastOm k k) =
      liftPS (PowerSeries.C (lpMonom (fun _ => -1)) * omegaT k) *
        (PowerSeries.C (hPoly (k + 1) (k + 1) * lpXInv (Fin.last k)) * lastOm k k) := by
      rw [hmon, map_mul, map_mul, map_mul]
      have hlC : liftPS (PowerSeries.C (lpMonom (fun _ : Fin k => (-1 : ℤ)))) =
          PowerSeries.C (liftLP (lpMonom (fun _ : Fin k => (-1 : ℤ)))) := by
        simp [liftPS]
      rw [hlC]; ring
    rw [hrearr, psCoeffLast_liftPS_mul, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl,
      (elimLast_hPoly k k k le_rfl).2 0 (Nat.zero_le k), Nat.sub_zero]
    have hpart_k : partialH k k k = PowerSeries.X ^ k * PowerSeries.C (hPoly k k) := by
      unfold partialH hPoly
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      have hfilt : Finset.univ.filter (fun i : Fin k => i.val < k) = Finset.univ := by
        ext i; simp
      rw [hfilt, mem_natDegSet.mp ha]
    rw [hpart_k]
    have hrearr2 : PowerSeries.C (lpMonom (fun _ : Fin k => (-1 : ℤ))) * omegaT k *
        (PowerSeries.X ^ k * PowerSeries.C (hPoly k k)) =
      psScalar k (PowerSeries.X ^ k) *
        (PowerSeries.C (hPoly k k) * PowerSeries.C (lpMonom (fun _ : Fin k => (-1 : ℤ))) * omegaT k) := by
      have hXk : psScalar k (PowerSeries.X ^ k) = PowerSeries.X ^ k := by simp [psScalar]
      rw [hXk]; ring
    rw [hrearr2, psConstTerm_psScalar_mul]
    change PowerSeries.X ^ k * pairT k (PowerSeries.C (hPoly k k)) (PowerSeries.C (lpMonom (fun _ => -1))) = _
    rw [ih, ← pow_add]
    congr 1
    rw [Nat.choose_succ_succ, Nat.choose_one_right]

/-- Dropping a leading zero variable (`x_0^0`) in `pairT` when both inputs have nonneg `x_0`-degree. -/
lemma pairT_drop_head_zero {m : ℕ} (k : ℕ) (c : Exp m) :
    pairT (m + 1) (PowerSeries.C (hPoly (m + 1) k)) (PowerSeries.C (lpMonom (Fin.cons 0 c))) =
      pairT m (PowerSeries.C (hPoly m k)) (PowerSeries.C (lpMonom c)) := by
  -- Extract x_0^0 directly: all factors in hPoly, lpMonom (Fin.cons 0 c), and omegaT (m+1) have x_0 ≥ 0!
  have hOm_split : omegaT (m + 1) =
      (∏ j : Fin m, omegaFac 0 j.succ) * shiftPS (omegaT m) := by
    unfold omegaT
    rw [map_prod]
    have hdisj : Disjoint
        (Finset.univ.image (fun j : Fin m => ((0 : Fin (m + 1)), j.succ)))
        ((omegaPairs m).image (fun p => (p.1.succ, p.2.succ))) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨j, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨q, _, heq⟩
      exact Fin.succ_ne_zero q.1 (congrArg Prod.fst heq)
    have hunion : omegaPairs (m + 1) =
        Finset.univ.image (fun j : Fin m => ((0 : Fin (m + 1)), j.succ)) ∪
        (omegaPairs m).image (fun p => (p.1.succ, p.2.succ)) := by
      ext ⟨p1, p2⟩
      simp only [omegaPairs, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · intro hlt
        refine Fin.cases ?_ ?_ p1 hlt
        · intro hlt
          left
          have h2ne : p2 ≠ 0 := ne_of_gt hlt
          obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr h2ne
          exact ⟨j, Prod.ext rfl hj⟩
        · intro i hlt
          right
          have h2ne : p2 ≠ 0 := by
            intro h; rw [h] at hlt; exact not_lt_of_ge (Nat.zero_le _) hlt
          obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr h2ne
          refine ⟨(i, j), ?_, Prod.ext rfl hj⟩
          rw [← hj] at hlt; exact Fin.succ_lt_succ_iff.mp hlt
      · rintro (⟨j, heq⟩ | ⟨q, hq, heq⟩)
        · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact Fin.succ_pos j
        · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact Fin.succ_lt_succ_iff.mpr hq
    rw [hunion, Finset.prod_union hdisj]
    congr 1
    · rw [Finset.prod_image]
      intro j₁ _ j₂ _ heq; exact Fin.succ_injective _ (congrArg Prod.snd heq)
    · rw [Finset.prod_image]
      · exact Finset.prod_congr rfl fun p _ => (shiftPS_omegaFac p.1 p.2).symm
      · intro p₁ _ p₂ _ heq
        exact Prod.ext (Fin.succ_injective _ (congrArg Prod.fst heq))
          (Fin.succ_injective _ (congrArg Prod.snd heq))
  -- Define head-zero evaluation predicate: nonneg in x_0, and `x_0^0` part = shiftPS of `m`-var series!
  have hhead_nonneg_mul : ∀ (A B : LP (m + 1)) (A0 B0 : LP m),
      (∀ e, lpCoeff A e ≠ 0 → 0 ≤ e 0) →
      (∀ e, lpCoeff B e ≠ 0 → 0 ≤ e 0) →
      (∀ a, lpCoeff A (Fin.cons 0 a) = lpCoeff A0 a) →
      (∀ a, lpCoeff B (Fin.cons 0 a) = lpCoeff B0 a) →
      (∀ e, lpCoeff (A * B) e ≠ 0 → 0 ≤ e 0) ∧
      (∀ a, lpCoeff (A * B) (Fin.cons 0 a) = lpCoeff (A0 * B0) a) := by
    intro A B A0 B0 hAnn hBnn hA0 hB0
    constructor
    · intro e he
      rw [lpCoeff_mul_sum] at he
      obtain ⟨u, _, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
      have h1 := hAnn u (left_ne_zero_of_mul hu)
      have h2 := hBnn (e - u) (right_ne_zero_of_mul hu)
      simp only [Pi.sub_apply] at h2; omega
    · intro a
      rw [lpCoeff_mul_sum, lpCoeff_mul_sum]
      -- Only terms with u 0 = 0 survive!
      have hzero_u : ∀ u ∈ A.coeff.support, u 0 ≠ 0 →
          A.coeff u * B.coeff (Fin.cons (α := fun _ => ℤ) 0 a - u) = 0 := by
        intro u hu hu0
        have h1 : 0 ≤ u 0 := hAnn u (Finsupp.mem_support_iff.mp hu)
        have hneg : (Fin.cons (α := fun _ => ℤ) 0 a - u) 0 < 0 := by
          simp only [Pi.sub_apply, Fin.cons_zero]; omega
        have hBzero : B.coeff (Fin.cons (α := fun _ => ℤ) 0 a - u) = 0 := by
          by_contra hnz; have := hBnn _ hnz; omega
        rw [hBzero, mul_zero]
      rw [← Finset.sum_filter_of_ne (p := fun u : Exp (m + 1) => u 0 = 0) (fun u hu hnz => by
        by_contra hne; exact hnz (hzero_u u hu hne))]
      refine Finset.sum_bij (fun u _ => Fin.tail u) ?_ ?_ ?_ ?_
      · intro u hu
        rw [Finset.mem_filter, Finsupp.mem_support_iff] at hu
        rw [Finsupp.mem_support_iff]
        have hu_eq : u = Fin.cons 0 (Fin.tail u) := by
          ext r; refine Fin.cases ?_ ?_ r
          · simpa using hu.2
          · intro j; simp [Fin.tail]
        change lpCoeff A0 (Fin.tail u) ≠ 0
        rw [← hA0, ← hu_eq]; exact hu.1
      · intro u₁ hu₁ u₂ hu₂ heq
        rw [Finset.mem_filter] at hu₁ hu₂
        ext r; refine Fin.cases ?_ ?_ r
        · rw [hu₁.2, hu₂.2]
        · intro j; exact congrFun heq j
      · intro b hb
        refine ⟨Fin.cons 0 b, ?_, by ext j; simp [Fin.tail]⟩
        rw [Finset.mem_filter, Finsupp.mem_support_iff]
        refine ⟨?_, by simp⟩
        change lpCoeff A (Fin.cons 0 b) ≠ 0
        rw [hA0]; exact Finsupp.mem_support_iff.mp hb
      · intro u hu
        rw [Finset.mem_filter] at hu
        have hu_eq : u = Fin.cons 0 (Fin.tail u) := by
          ext r; refine Fin.cases ?_ ?_ r
          · simpa using hu.2
          · intro j; simp [Fin.tail]
        have hsub : Fin.cons 0 a - u = Fin.cons 0 (a - Fin.tail u) := by
          ext r; refine Fin.cases ?_ ?_ r
          · simp [hu.2]
          · intro j; simp [Fin.tail]
        change lpCoeff A u * lpCoeff B (Fin.cons 0 a - u) = lpCoeff A0 (Fin.tail u) * lpCoeff B0 (a - Fin.tail u)
        rw [hu_eq, hA0, ← hu_eq, hsub, hB0]
  -- Lift to PS: `HasHeadPart P P0` means every coeff d has nonneg x_0 and x_0^0 part = coeff d P0!
  let HasHeadPart : PS (m + 1) → PS m → Prop := fun P P0 =>
    (∀ d e, lpCoeff (PowerSeries.coeff d P) e ≠ 0 → 0 ≤ e 0) ∧
    (∀ d a, lpCoeff (PowerSeries.coeff d P) (Fin.cons 0 a) = lpCoeff (PowerSeries.coeff d P0) a)
  have hHP_mul : ∀ {P Q P0 Q0}, HasHeadPart P P0 → HasHeadPart Q Q0 →
      HasHeadPart (P * Q) (P0 * Q0) := by
    intro P Q P0 Q0 hP hQ
    constructor
    · intro d e he
      rw [PowerSeries.coeff_mul, lpCoeff_finset_sum] at he
      obtain ⟨p, _, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
      exact (hhead_nonneg_mul _ _ _ _ (hP.1 p.1) (hQ.1 p.2) (hP.2 p.1) (hQ.2 p.2)).1 e hp
    · intro d a
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, lpCoeff_finset_sum, lpCoeff_finset_sum]
      refine Finset.sum_congr rfl fun p _ =>
        (hhead_nonneg_mul _ _ _ _ (hP.1 p.1) (hQ.1 p.2) (hP.2 p.1) (hQ.2 p.2)).2 a
  have hHP_one : HasHeadPart 1 1 := by
    constructor
    · intro d e he
      cases d with
      | zero =>
        simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_one] at he
        have h1 : (1 : LP (m + 1)) = AddMonoidAlgebra.single 0 1 := rfl
        rw [h1, lpCoeff_single] at he
        have : (0 : Exp (m + 1)) = e := by by_contra h; exact he (if_neg h)
        rw [← this]; simp
      | succ _ => simp [lpCoeff_zero] at he
    · intro d a
      cases d with
      | zero =>
        simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_one]
        change lpCoeff (AddMonoidAlgebra.single (0 : Exp (m + 1)) 1) (Fin.cons 0 a) =
          lpCoeff (AddMonoidAlgebra.single (0 : Exp m) 1) a
        rw [lpCoeff_single, lpCoeff_single]
        have hiff : ((0 : Exp (m + 1)) = Fin.cons 0 a) ↔ ((0 : Exp m) = a) := by
          constructor
          · intro h; ext j; have := congrFun h j.succ; simpa using this
          · intro h; rw [← h]; ext r; refine Fin.cases ?_ ?_ r <;> simp
        by_cases h : (0 : Exp m) = a
        · rw [if_pos (hiff.mpr h), if_pos h]
        · rw [if_neg (fun e => h (hiff.mp e)), if_neg h]
      | succ _ => simp [lpCoeff_zero]
  have hHP_fac : ∀ j : Fin m, HasHeadPart (omegaFac 0 j.succ) 1 := by
    intro j
    have hcoeff : ∀ d : ℕ, PowerSeries.coeff d (omegaFac 0 j.succ) =
        lpRatio 0 j.succ ^ d - lpRatio 0 j.succ ^ (d + 1) := by
      intro d; unfold omegaFac; rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, sub_mul, one_mul, pow_succ']
    have hrat0 : ∀ (s : ℕ), ((s : ℤ) • (unitExp (0 : Fin (m + 1)) - unitExp j.succ)) 0 = (s : ℤ) := by
      intro s; simp [unitExp, (Fin.succ_ne_zero j).symm]
    constructor
    · intro d e he
      rw [hcoeff d, lpCoeff_sub, lpRatio_pow, lpRatio_pow, lpMonom, lpMonom, lpCoeff_single, lpCoeff_single] at he
      by_cases h1 : (d : ℤ) • (unitExp (0 : Fin (m + 1)) - unitExp j.succ) = e
      · rw [← h1, hrat0 d]; omega
      · by_cases h2 : ((d + 1 : ℕ) : ℤ) • (unitExp (0 : Fin (m + 1)) - unitExp j.succ) = e
        · rw [← h2, hrat0 (d + 1)]; omega
        · rw [if_neg h1, if_neg h2, sub_self] at he; exact absurd rfl he
    · intro d a
      rw [hcoeff d, lpCoeff_sub, lpRatio_pow, lpRatio_pow, lpMonom, lpMonom, lpCoeff_single, lpCoeff_single]
      have hne_succ : ∀ s : ℕ, ((s + 1 : ℕ) : ℤ) • (unitExp (0 : Fin (m + 1)) - unitExp j.succ) ≠ Fin.cons 0 a := by
        intro s heq
        have h0 := congrFun heq 0; rw [hrat0 (s + 1)] at h0; simp at h0; omega
      rw [if_neg (hne_succ d), sub_zero]
      cases d with
      | zero =>
        simp only [Nat.cast_zero, zero_smul, PowerSeries.coeff_zero_eq_constantCoeff, map_one]
        change (if (0 : Exp (m + 1)) = Fin.cons 0 a then (1 : ℤ) else 0) =
          lpCoeff (AddMonoidAlgebra.single (0 : Exp m) 1) a
        rw [lpCoeff_single]
        have hiff : ((0 : Exp (m + 1)) = Fin.cons 0 a) ↔ ((0 : Exp m) = a) := by
          constructor
          · intro h; ext l; have := congrFun h l.succ; simpa using this
          · intro h; rw [← h]; ext r; refine Fin.cases ?_ ?_ r <;> simp
        by_cases h : (0 : Exp m) = a
        · rw [if_pos (hiff.mpr h), if_pos h]
        · rw [if_neg (fun e => h (hiff.mp e)), if_neg h]
      | succ d =>
        rw [if_neg (hne_succ d)]
        simp [lpCoeff_zero]
  have hHP_prod : HasHeadPart (∏ j : Fin m, omegaFac 0 j.succ) 1 := by
    have h : ∀ s : Finset (Fin m), HasHeadPart (∏ j ∈ s, omegaFac 0 j.succ) 1 := by
      intro s; induction s using Finset.cons_induction with
      | empty => rw [Finset.prod_empty]; exact hHP_one
      | cons j s hj ih => rw [Finset.prod_cons, ← mul_one (1 : PS m)]; exact hHP_mul (hHP_fac j) ih
    exact h Finset.univ
  have hHP_shift : ∀ Q : PS m, HasHeadPart (shiftPS Q) Q := by
    intro Q; constructor
    · intro d e he
      have : PowerSeries.coeff d (shiftPS Q) = shiftLP (PowerSeries.coeff d Q) := by simp [shiftPS]
      rw [this, shiftLP_coeff] at he
      by_cases h0 : e 0 = 0
      · omega
      · rw [if_neg h0] at he; exact absurd rfl he
    · intro d a
      have : PowerSeries.coeff d (shiftPS Q) = shiftLP (PowerSeries.coeff d Q) := by simp [shiftPS]
      rw [this, shiftLP_coeff, if_pos (by simp)]
      rfl
  have hHP_h : HasHeadPart (PowerSeries.C (hPoly (m + 1) k)) (PowerSeries.C (hPoly m k)) := by
    constructor
    · intro d e he
      cases d with
      | zero =>
        rw [PowerSeries.coeff_zero_C, lpCoeff_hPoly] at he
        by_cases hc : (∀ r, 0 ≤ e r) ∧ totalSum e = (k : ℤ)
        · exact hc.1 0
        · rw [if_neg hc] at he; exact absurd rfl he
      | succ _ => simp [lpCoeff_zero] at he
    · intro d a
      cases d with
      | zero =>
        rw [PowerSeries.coeff_zero_C, PowerSeries.coeff_zero_C, lpCoeff_hPoly, lpCoeff_hPoly]
        have hnn : (∀ r : Fin (m + 1), 0 ≤ Fin.cons (α := fun _ => ℤ) (0 : ℤ) a r) ↔ (∀ r : Fin m, 0 ≤ a r) := by
          constructor
          · intro h r; simpa using h r.succ
          · intro h r; refine Fin.cases ?_ ?_ r <;> simp [h]
        have htot : totalSum (Fin.cons (0 : ℤ) a) = totalSum a := by
          unfold totalSum; rw [Fin.sum_univ_succ]; simp
        simp only [hnn, htot]
      | succ _ => simp [lpCoeff_zero]
  have hHP_mon : HasHeadPart (PowerSeries.C (lpMonom (Fin.cons 0 c))) (PowerSeries.C (lpMonom c)) := by
    have heq : PowerSeries.C (lpMonom (Fin.cons 0 c)) = shiftPS (PowerSeries.C (lpMonom c)) := by
      simp [shiftPS, shiftLP_lpMonom]
    rw [heq]; exact hHP_shift _
  have hHP_all : HasHeadPart
      (PowerSeries.C (hPoly (m + 1) k) * PowerSeries.C (lpMonom (Fin.cons 0 c)) * omegaT (m + 1))
      (PowerSeries.C (hPoly m k) * PowerSeries.C (lpMonom c) * omegaT m) := by
    rw [hOm_split, show PowerSeries.C (hPoly m k) * PowerSeries.C (lpMonom c) * omegaT m =
      PowerSeries.C (hPoly m k) * PowerSeries.C (lpMonom c) * (1 * omegaT m) by ring]
    exact hHP_mul (hHP_mul hHP_h hHP_mon) (hHP_mul hHP_prod (hHP_shift (omegaT m)))
  apply PowerSeries.ext; intro d
  rw [pairT, pairT, psConstTerm_coeff, psConstTerm_coeff]
  have h0 : (0 : Exp (m + 1)) = Fin.cons 0 (0 : Exp m) := by
    ext r; refine Fin.cases ?_ ?_ r <;> simp
  rw [h0, hHP_all.2 d 0]

/-!
### 0-1 Weight Monomials `E_w0 (-ζ) = C (lpMonom (-ζ))` and the 0-1 Pieri Rule
-/

def IsZeroOne {n : ℕ} (a : Exp n) : Prop := ∀ r : Fin n, a r = 0 ∨ a r = 1

instance {n : ℕ} (a : Exp n) : Decidable (IsZeroOne a) := by
  unfold IsZeroOne; infer_instance

lemma isZeroOne_swapExp {n : ℕ} {a : Exp n} (ha : IsZeroOne a) (i : Fin (n - 1)) :
    IsZeroOne (swapExp i a) := fun r => ha (swapVar i r)

lemma E_w0_zeroOne {n : ℕ} {ζ : Exp n} (hζ : IsZeroOne ζ) :
    E_w0 (-ζ) = PowerSeries.C (lpMonom (-ζ)) := by
  suffices H : ∀ m : ℕ, ∀ ζ : Exp n, IsZeroOne ζ → expInvCount (-ζ) ≤ m →
      E_w0 (-ζ) = PowerSeries.C (lpMonom (-ζ)) from
    H (expInvCount (-ζ)) ζ hζ le_rfl
  intro m; induction m with
  | zero =>
    intro ζ _ hm
    have hant := (expInvCount_eq_zero_iff (-ζ)).mp (Nat.eq_zero_of_le_zero hm)
    exact E_w0_antitone hant
  | succ m ih =>
    intro ζ hζ hm
    cases h : firstExpAscent (-ζ) with
    | none => exact E_w0_antitone (firstExpAscent_none h)
    | some i =>
      have hlt := firstExpAscent_some h
      have hcnt := expInvCount_swapExp i (-ζ) hlt
      have hswap_neg : swapExp i (-ζ) = -(swapExp i ζ) := by ext r; simp [swapExp_apply]
      rw [E_w0_ascent i hlt, hswap_neg, ih (swapExp i ζ) (isZeroOne_swapExp hζ i) (by rw [← hswap_neg]; omega)]
      -- Compute opT i (C (lpMonom c)) where c = -swapExp i ζ has c(idx0 i) = 0, c(idx1 i) = -1!
      set c := -(swapExp i ζ)
      have hζ0 : ζ (idx0 i) = 1 := by
        rcases hζ (idx0 i) with h0 | h0 <;> rcases hζ (idx1 i) with h1 | h1
        · simp [h0, h1] at hlt
        · simp [h0, h1] at hlt
        · exact h0
        · simp [h0, h1] at hlt
      have hζ1 : ζ (idx1 i) = 0 := by
        rcases hζ (idx1 i) with h1 | h1
        · exact h1
        · simp [hζ0, h1] at hlt
      have hc0 : c (idx0 i) = 0 := by simp [c, swapExp_apply, swapVar_idx0, hζ1]
      have hc1 : c (idx1 i) = -1 := by simp [c, swapExp_apply, swapVar_idx1, hζ0]
      have hpiHat : piHatLP i (lpMonom c) = lpMonom (-ζ) := by
        rw [piHatLP_apply, piLP_lpMonom]
        unfold piLPMonom
        dsimp only
        rw [hc0, hc1, if_pos (by omega)]
        have h2 : ((0 : ℤ) - -1).toNat.succ = 2 := by decide
        rw [h2, Finset.sum_range_succ, Finset.sum_range_one]
        have ht0 : (fun j => if j = idx0 i then (0 : ℤ) - (0 : ℕ) else if j = idx1 i then -1 + (0 : ℕ) else c j) = c := by
          ext j; split_ifs with h0 h1
          · subst h0; simp [hc0]
          · subst h1; simp [hc1]
          · rfl
        have ht1 : (fun j => if j = idx0 i then (0 : ℤ) - (1 : ℕ) else if j = idx1 i then -1 + (1 : ℕ) else c j) = -ζ := by
          ext j; split_ifs with h0 h1
          · subst h0; simp [hζ0]
          · subst h1; simp [hζ1]
          · simp [c, swapExp_apply, swapVar_other i j h0 h1]
        rw [ht0, ht1]; abel
      have hswap_c : lpSwap i (lpMonom c) = lpMonom (-ζ) := by
        rw [lpMonom, lpSwap_single]; congr 1
        rw [← hswap_neg, swapExp_invol]
      change (1 - PowerSeries.X) * psPiHat i (PowerSeries.C (lpMonom c)) +
          PowerSeries.X * psSwap i (PowerSeries.C (lpMonom c)) = _
      rw [psPiHat, psMapLP_C, hpiHat, psSwap_C, hswap_c]
      ring

/-- Cross-inversions `{(r, s) | r < s ∧ γ r = 0 ∧ ζ r = 1 ∧ ζ s = 0}` for Pieri rule. -/
def crossInv {n : ℕ} (γ ζ : Exp n) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n =>
    p.1 < p.2 ∧ γ p.1 = 0 ∧ ζ p.1 = 1 ∧ ζ p.2 = 0).card

/-- Evaluation of `pairT n (C (hPoly n k)) (C (lpMonom (-δ)))` for 0-1 weight `δ` of sum `k`. -/
lemma pairT_hPoly_zeroOne {n : ℕ} (k : ℕ) (δ : Exp n) (hδ : IsZeroOne δ)
    (hsum : totalSum δ = (k : ℤ)) :
    pairT n (PowerSeries.C (hPoly n k)) (PowerSeries.C (lpMonom (-δ))) =
      PowerSeries.X ^ (k.choose 2 + expInvCount (-δ)) := by
  suffices H : ∀ m : ℕ, ∀ (n : ℕ) (k : ℕ) (δ : Exp n),
      IsZeroOne δ → totalSum δ = (k : ℤ) → expInvCount (-δ) ≤ m →
      pairT n (PowerSeries.C (hPoly n k)) (PowerSeries.C (lpMonom (-δ))) =
        PowerSeries.X ^ (k.choose 2 + expInvCount (-δ)) from
    H (expInvCount (-δ)) n k δ hδ hsum le_rfl
  intro m; induction m with
  | zero =>
    intro n k δ hδ hsum hm
    have h0 : expInvCount (-δ) = 0 := Nat.eq_zero_of_le_zero hm
    have hant := (expInvCount_eq_zero_iff (-δ)).mp h0
    rw [h0, add_zero]
    -- δ is weakly increasing (0^{n-k}, 1^k)! Induct on n!
    induction n with
    | zero =>
      have hk0 : k = 0 := by unfold totalSum at hsum; simp at hsum; omega
      subst hk0
      have hδ0 : -δ = fun _ => -1 := by ext r; exact r.elim0
      rw [hδ0]; exact pairT_h_one 0
    | succ n ihn =>
      by_cases hδ0 : δ 0 = 0
      · set δ' : Exp n := Fin.tail δ
        have hδ_eq : -δ = Fin.cons 0 (-δ') := by
          ext r; refine Fin.cases ?_ ?_ r
          · simp [hδ0]
          · intro j; simp [δ', Fin.tail]
        have hδ'_zo : IsZeroOne δ' := fun r => hδ r.succ
        have hδ'_sum : totalSum δ' = (k : ℤ) := by
          unfold totalSum at hsum ⊢; rw [Fin.sum_univ_succ, hδ0, zero_add] at hsum; exact hsum
        have hδ'_ant : Antitone (-δ') := fun r s hrs => hant (Fin.succ_le_succ_iff.mpr hrs)
        rw [hδ_eq, pairT_drop_head_zero]
        exact ihn δ' hδ'_zo hδ'_sum (by rw [(expInvCount_eq_zero_iff (-δ')).mpr hδ'_ant])
          ((expInvCount_eq_zero_iff (-δ')).mpr hδ'_ant) hδ'_ant
      · have hδ0_1 : δ 0 = 1 := by rcases hδ 0 with h | h; exact absurd h hδ0; exact h
        have hall1 : ∀ r : Fin (n + 1), δ r = 1 := by
          intro r
          have hle := hant (Fin.zero_le r)
          simp only [Pi.neg_apply, neg_le_neg_iff] at hle
          rcases hδ r with h | h <;> omega
        have hkeq : k = n + 1 := by
          unfold totalSum at hsum
          simp only [hall1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum
          omega
        subst hkeq
        have hneg1 : -δ = fun _ => -1 := by ext r; simp [hall1 r]
        rw [hneg1]; exact pairT_h_one (n + 1)
  | succ m ih =>
    intro n k δ hδ hsum hm
    cases h : firstExpAscent (-δ) with
    | none =>
      have h0 := (expInvCount_eq_zero_iff (-δ)).mpr (firstExpAscent_none h)
      exact ih n k δ hδ hsum (by omega)
    | some i =>
      have hlt := firstExpAscent_some h
      have hcnt := expInvCount_swapExp i (-δ) hlt
      have hswap_neg : swapExp i (-δ) = -(swapExp i δ) := by ext r; simp [swapExp_apply]
      rw [← E_w0_zeroOne hδ, E_w0_ascent i hlt, hswap_neg, E_w0_zeroOne (isZeroOne_swapExp hδ i),
        ← pairT_opT_selfAdj i]
      have hsym : psSwap i (PowerSeries.C (hPoly n k)) = PowerSeries.C (hPoly n k) := by
        rw [psSwap_C, lpSwap_hPoly]
      rw [opT_of_psSwap_eq i hsym]
      have hX : (PowerSeries.X : PS n) = psScalar n PowerSeries.X := by simp [psScalar]
      rw [hX, pairT_psScalar_mul_left,
        ih n k (swapExp i δ) (isZeroOne_swapExp hδ i)
          (by rw [sameMultiset_totalSum (sameMultiset_swapExp i δ), hsum])
          (by rw [← hswap_neg]; omega)]
      rw [← hswap_neg, ← pow_succ']
      congr 1; omega

/-- 0-1 Pieri Rule for `E_id`:
`pairT n (C (hPoly n k) * E_id γ) (C (lpMonom (-ζ))) = if γ ≤ ζ ∧ |γ| + k = |ζ| then t^{C(k,2) + crossInv γ ζ} else 0`. -/
theorem pieri_zeroOne {n : ℕ} (k : ℕ) (γ ζ : Exp n) (hγ : IsZeroOne γ) (hζ : IsZeroOne ζ) :
    pairT n (PowerSeries.C (hPoly n k) * E_id γ) (PowerSeries.C (lpMonom (-ζ))) =
      if (∀ r, γ r ≤ ζ r) ∧ totalSum γ + (k : ℤ) = totalSum ζ then
        PowerSeries.X ^ (k.choose 2 + crossInv γ ζ)
      else 0 := by
  suffices H : ∀ m : ℕ, ∀ γ ζ : Exp n, IsZeroOne γ → IsZeroOne ζ → expInvCount γ ≤ m →
      pairT n (PowerSeries.C (hPoly n k) * E_id γ) (PowerSeries.C (lpMonom (-ζ))) =
        if (∀ r, γ r ≤ ζ r) ∧ totalSum γ + (k : ℤ) = totalSum ζ then
          PowerSeries.X ^ (k.choose 2 + crossInv γ ζ)
        else 0 from
    H (expInvCount γ) γ ζ hγ hζ le_rfl
  intro m; induction m with
  | zero =>
    intro γ ζ hγ hζ hm
    have hant := (expInvCount_eq_zero_iff γ).mp (Nat.eq_zero_of_le_zero hm)
    rw [E_id_antitone hant]
    have hrearr : PowerSeries.C (hPoly n k) * PowerSeries.C (lpMonom γ) *
        PowerSeries.C (lpMonom (-ζ)) =
      PowerSeries.C (hPoly n k) * PowerSeries.C (lpMonom (γ - ζ)) := by
      rw [mul_assoc, ← map_mul, lpMonom_mul, sub_eq_add_neg]
    have hpair_eq : pairT n (PowerSeries.C (hPoly n k) * PowerSeries.C (lpMonom γ)) (PowerSeries.C (lpMonom (-ζ))) =
        pairT n (PowerSeries.C (hPoly n k)) (PowerSeries.C (lpMonom (γ - ζ))) := by
      unfold pairT; rw [hrearr]
    rw [hpair_eq]
    by_cases hcond : (∀ r, γ r ≤ ζ r) ∧ totalSum γ + (k : ℤ) = totalSum ζ
    · rw [if_pos hcond]
      set δ : Exp n := ζ - γ
      have hδ_neg : γ - ζ = -δ := by simp [δ]
      have hδ_zo : IsZeroOne δ := fun r => by
        have hle := hcond.1 r
        rcases hγ r with h1 | h1 <;> rcases hζ r with h2 | h2 <;> simp [δ, h1, h2] at hle ⊢
      have hδ_sum : totalSum δ = (k : ℤ) := by
        have : totalSum (ζ - γ) = totalSum ζ - totalSum γ := by
          unfold totalSum; simp [Finset.sum_sub_distrib]
        dsimp only [δ]; omega
      have hci : crossInv γ ζ = expInvCount (-δ) := by
        unfold crossInv expInvCount
        congr 1; ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.neg_apply, neg_lt_neg_iff]
        constructor
        · rintro ⟨hlt, h1, h2, h3⟩
          have hγ2 : γ p.2 = 0 := by
            have := hant (le_of_lt hlt); rcases hγ p.2 with h | h <;> omega
          exact ⟨hlt, by simp [δ, h1, h2, h3, hγ2]⟩
        · rintro ⟨hlt, hltδ⟩
          have hδ1 : δ p.1 = 1 := by rcases hδ_zo p.1 with h | h <;> rcases hδ_zo p.2 with h' | h' <;> omega
          have hδ2 : δ p.2 = 0 := by rcases hδ_zo p.2 with h | h <;> omega
          have hγ1 : γ p.1 = 0 := by rcases hγ p.1 with h | h <;> rcases hζ p.1 with h' | h' <;> simp [δ, h, h'] at hδ1 ⊢
          have hζ1 : ζ p.1 = 1 := by rcases hζ p.1 with h' | h' <;> simp [δ, hγ1, h'] at hδ1 ⊢
          have hγ2 : γ p.2 = 0 := by
            have := hant (le_of_lt hlt); rcases hγ p.2 with h | h <;> omega
          have hζ2 : ζ p.2 = 0 := by rcases hζ p.2 with h' | h' <;> simp [δ, hγ2, h'] at hδ2 ⊢
          exact ⟨hlt, hγ1, hζ1, hζ2⟩
      rw [hδ_neg, pairT_hPoly_zeroOne k δ hδ_zo hδ_sum, hci]
    · rw [if_neg hcond]
      apply PowerSeries.ext; intro d; rw [map_zero]
      by_contra hne
      rw [pairT, psConstTerm_coeff, PowerSeries.coeff_mul, lpCoeff_finset_sum] at hne
      obtain ⟨p, _, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      rw [lpCoeff_mul_sum] at hp
      obtain ⟨u, _, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
      have h1 : lpCoeff (PowerSeries.coeff p.1 (PowerSeries.C (hPoly n k) * PowerSeries.C (lpMonom (γ - ζ)))) u ≠ 0 :=
        left_ne_zero_of_mul hu
      have h2 : lpCoeff (PowerSeries.coeff p.2 (omegaT n)) (0 - u) ≠ 0 := right_ne_zero_of_mul hu
      rw [← map_mul] at h1
      have hp1 : p.1 = 0 := by
        cases h : p.1 with
        | zero => rfl
        | succ m' => rw [h, PowerSeries.coeff_succ_C, lpCoeff_zero] at h1; exact absurd rfl h1
      rw [hp1, PowerSeries.coeff_zero_C, mul_comm, lpMonom_mul_coeff, lpCoeff_hPoly] at h1
      by_cases he : (∀ r, 0 ≤ (u - (γ - ζ)) r) ∧ totalSum (u - (γ - ζ)) = (k : ℤ)
      · rcases (isPosRootSeries_omegaT n).1 p.2 (0 - u) h2 with ⟨htq, hpq, _⟩
        have htot_u : totalSum u = 0 := by
          have : totalSum (0 - u) = -totalSum u := by rw [zero_sub, totalSum_neg]
          omega
        have htot_diff : totalSum (u - (γ - ζ)) = totalSum u - totalSum γ + totalSum ζ := by
          unfold totalSum; simp [Finset.sum_sub_distrib]; ring
        have hsum_eq : totalSum γ + (k : ℤ) = totalSum ζ := by omega
        -- Since hcond failed and hsum_eq holds, ∃ r₀ with γ r₀ = 1 and ζ r₀ = 0!
        have hex : ∃ r₀ : Fin n, ¬ (γ r₀ ≤ ζ r₀) := by
          by_contra hall; push Not at hall; exact hcond ⟨hall, hsum_eq⟩
        obtain ⟨r₀, hr₀⟩ := hex
        have hγr₀ : γ r₀ = 1 := by rcases hγ r₀ with h | h <;> rcases hζ r₀ with h' | h' <;> omega
        have hζr₀ : ζ r₀ = 0 := by rcases hζ r₀ with h' | h' <;> omega
        -- Look at prefSum at k₀ = r₀.val + 1!
        have hpref_e : 0 ≤ prefSum (u - (γ - ζ)) (r₀.val + 1) :=
          Finset.sum_nonneg fun r _ => he.1 r
        have hpref_q : 0 ≤ prefSum (0 - u) (r₀.val + 1) := hpq (r₀.val + 1) r₀.isLt
        have hpref_diff : prefSum (γ - ζ) (r₀.val + 1) ≥ 1 := by
          unfold prefSum
          have hmem : r₀ ∈ Finset.univ.filter (fun r : Fin n => r.val < r₀.val + 1) := by simp
          rw [← Finset.add_sum_erase _ _ hmem]
          have hterm : (γ - ζ) r₀ = 1 := by simp [hγr₀, hζr₀]
          have hrest : 0 ≤ ∑ r ∈ (Finset.univ.filter (fun r : Fin n => r.val < r₀.val + 1)).erase r₀, (γ - ζ) r := by
            refine Finset.sum_nonneg fun r hr => ?_
            have hr_lt := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hr)).2
            have hγr : γ r = 1 := by
              have := hant (show r ≤ r₀ by change r.val ≤ r₀.val; omega)
              rcases hγ r with h | h <;> omega
            rcases hζ r with h' | h' <;> simp [hγr, h']
          omega
        have hsum_pref : prefSum (u - (γ - ζ)) (r₀.val + 1) + prefSum (γ - ζ) (r₀.val + 1) +
            prefSum (0 - u) (r₀.val + 1) = 0 := by
          unfold prefSum
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun r _ => by simp
        omega
      · rw [if_neg he] at h1; exact h1 rfl
  | succ m ih =>
    intro γ ζ hγ hζ hm
    cases h : firstExpAscent γ with
    | none =>
      have h0 := (expInvCount_eq_zero_iff γ).mpr (firstExpAscent_none h)
      exact ih γ ζ hγ hζ (by omega)
    | some i =>
      have hlt := firstExpAscent_some h
      have hcnt := expInvCount_swapExp i γ hlt
      set γ' := swapExp i γ
      have hγ0 : γ (idx0 i) = 0 := by rcases hγ (idx0 i) with h0 | h0 <;> rcases hγ (idx1 i) with h1 | h1 <;> omega
      have hγ1 : γ (idx1 i) = 1 := by rcases hγ (idx1 i) with h1 | h1 <;> omega
      have hγ'0 : γ' (idx0 i) = 1 := by simp [γ', swapExp_apply, swapVar_idx0, hγ1]
      have hγ'1 : γ' (idx1 i) = 0 := by simp [γ', swapExp_apply, swapVar_idx1, hγ0]
      have hγ'_zo : IsZeroOne γ' := isZeroOne_swapExp hγ i
      have hγ'_tot : totalSum γ' = totalSum γ := sameMultiset_totalSum (sameMultiset_swapExp i γ)
      rw [E_id_ascent i hlt, ← opTtilde_C_symm_mul i (lpSwap_hPoly i k),
        ← E_w0_zeroOne hζ, pairT_opTtilde_selfAdj i]
      -- Case split on (ζ (idx0 i), ζ (idx1 i)) ∈ {0, 1}²
      rcases hζ (idx0 i) with hζ0 | hζ0 <;> rcases hζ (idx1 i) with hζ1 | hζ1
      · -- (0, 0)
        have heq : (-ζ) (idx0 i) = (-ζ) (idx1 i) := by simp [hζ0, hζ1]
        rw [opTtilde_E_w0_of_eq i heq, E_w0_zeroOne hζ, ih γ' ζ hγ'_zo hζ (by omega)]
        have hn1 : ¬ (∀ r, γ' r ≤ ζ r) := fun h => by have := h (idx0 i); omega
        have hn2 : ¬ (∀ r, γ r ≤ ζ r) := fun h => by have := h (idx1 i); omega
        simp [hn1, hn2]
      · -- (0, 1)
        set ζ' := swapExp i ζ
        have hζ'_zo : IsZeroOne ζ' := isZeroOne_swapExp hζ i
        have hζ'_tot : totalSum ζ' = totalSum ζ := sameMultiset_totalSum (sameMultiset_swapExp i ζ)
        have hlt_neg : (-ζ') (idx0 i) < (-ζ') (idx1 i) := by
          simp [ζ', swapExp_apply, swapVar_idx0, swapVar_idx1, hζ0, hζ1]
        have hsw_neg : swapExp i (-ζ') = -ζ := by ext r; simp [ζ', swapExp_apply, swapVar_invol]
        have hE : E_w0 (-ζ') = opT i (E_w0 (-ζ)) := by
          have := E_w0_ascent i hlt_neg; rwa [hsw_neg] at this
        rw [opTtilde_eq, ← hE, pairT_add_right]
        have h1X : (1 - PowerSeries.X : PS n) = psScalar n (1 - PowerSeries.X) := by simp [psScalar]
        rw [h1X, pairT_psScalar_mul_right, E_w0_zeroOne hζ'_zo, E_w0_zeroOne hζ,
          ih γ' ζ' hγ'_zo hζ'_zo (by omega), ih γ' ζ hγ'_zo hζ (by omega)]
        have hn2 : ¬ (∀ r, γ' r ≤ ζ r) := fun h => by have := h (idx0 i); omega
        have hzero : (if (∀ r, γ' r ≤ ζ r) ∧ totalSum γ' + (k : ℤ) = totalSum ζ then
            (PowerSeries.X ^ (k.choose 2 + crossInv γ' ζ) : PowerSeries ℤ) else (0 : PowerSeries ℤ)) = 0 :=
          if_neg (fun hc => hn2 hc.1)
        rw [hzero, mul_zero, add_zero]
        have hle_iff : (∀ r, γ' r ≤ ζ' r) ↔ (∀ r, γ r ≤ ζ r) :=
          ⟨fun h r => by simpa [γ', ζ', swapExp_apply, swapVar_invol] using h (swapVar i r),
           fun h r => h (swapVar i r)⟩
        have hci : crossInv γ' ζ' = crossInv γ ζ := by
          unfold crossInv
          refine Finset.card_bij (fun p _ => (swapVar i p.1, swapVar i p.2)) ?_ ?_ ?_
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
            rcases hp with ⟨hltp, h1, h2, h3⟩
            have h1' : γ (swapVar i p.1) = 0 := h1
            have h2' : ζ (swapVar i p.1) = 1 := h2
            have h3' : ζ (swapVar i p.2) = 0 := h3
            refine ⟨?_, h1', h2', h3'⟩
            have hp1_ne0 : p.1 ≠ idx0 i := fun e => by rw [e, hγ'0] at h1; omega
            have hp1_ne1 : p.1 ≠ idx1 i := fun e => by
              rw [e] at h2; simp [ζ', swapExp_apply, swapVar_idx1, hζ0] at h2
            change (swapVar i p.1).val < (swapVar i p.2).val
            have hltp' : p.1.val < p.2.val := hltp
            have h1v0 : p.1.val ≠ i.val := fun e => hp1_ne0 (Fin.ext e)
            have h1v1 : p.1.val ≠ i.val + 1 := fun e => hp1_ne1 (Fin.ext e)
            simp only [swapVar_val, h1v0, h1v1, ↓reduceIte]; split_ifs <;> omega
          · intro p₁ _ p₂ _ heq
            apply Prod.ext
            · have := congrArg (swapVar i ∘ Prod.fst) heq; simpa [swapVar_invol] using this
            · have := congrArg (swapVar i ∘ Prod.snd) heq; simpa [swapVar_invol] using this
          · intro q hq
            refine ⟨(swapVar i q.1, swapVar i q.2), ?_, by ext <;> simp [swapVar_invol]⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
            rcases hq with ⟨hltq, h1, h2, h3⟩
            refine ⟨?_, by simp [γ', swapExp_apply, swapVar_invol, h1],
              by simp [ζ', swapExp_apply, swapVar_invol, h2],
              by simp [ζ', swapExp_apply, swapVar_invol, h3]⟩
            have hq1_ne0 : q.1 ≠ idx0 i := fun e => by rw [e, hζ0] at h2; omega
            have hq1_ne1 : q.1 ≠ idx1 i := fun e => by rw [e, hγ1] at h1; omega
            change (swapVar i q.1).val < (swapVar i q.2).val
            have hltq' : q.1.val < q.2.val := hltq
            have h1v0 : q.1.val ≠ i.val := fun e => hq1_ne0 (Fin.ext e)
            have h1v1 : q.1.val ≠ i.val + 1 := fun e => hq1_ne1 (Fin.ext e)
            simp only [swapVar_val, h1v0, h1v1, ↓reduceIte]; split_ifs <;> omega
        simp only [hle_iff, hγ'_tot, hζ'_tot, hci]
      · -- (1, 0)
        set ζ' := swapExp i ζ
        have hζ'_zo : IsZeroOne ζ' := isZeroOne_swapExp hζ i
        have hlt_neg : (-ζ) (idx0 i) < (-ζ) (idx1 i) := by simp [hζ0, hζ1]
        have hsw_neg : swapExp i (-ζ) = -ζ' := by ext r; simp [ζ', swapExp_apply]
        rw [E_w0_ascent i hlt_neg, hsw_neg, opTtilde_opT i]
        have hX : (PowerSeries.X : PS n) = psScalar n PowerSeries.X := by simp [psScalar]
        rw [hX, pairT_psScalar_mul_right, E_w0_zeroOne hζ'_zo, ih γ' ζ' hγ'_zo hζ'_zo (by omega)]
        have hn1 : ¬ (∀ r, γ' r ≤ ζ' r) := fun h => by
          have := h (idx0 i); simp [hγ'0, ζ', swapExp_apply, swapVar_idx0, hζ1] at this
        have hn2 : ¬ (∀ r, γ r ≤ ζ r) := fun h => by have := h (idx1 i); omega
        simp [hn1, hn2]
      · -- (1, 1)
        have heq : (-ζ) (idx0 i) = (-ζ) (idx1 i) := by simp [hζ0, hζ1]
        rw [opTtilde_E_w0_of_eq i heq, E_w0_zeroOne hζ, ih γ' ζ hγ'_zo hζ (by omega)]
        have hle_iff : (∀ r, γ' r ≤ ζ r) ↔ (∀ r, γ r ≤ ζ r) := by
          constructor
          · intro h r
            by_cases h0 : r = idx0 i
            · subst h0; omega
            · by_cases h1 : r = idx1 i
              · subst h1; omega
              · have := h r; rwa [show γ' r = γ r by simp [γ', swapExp_apply, swapVar_other i r h0 h1]] at this
          · intro h r
            by_cases h0 : r = idx0 i
            · subst h0; omega
            · by_cases h1 : r = idx1 i
              · subst h1; omega
              · have := h r; rwa [show γ' r = γ r by simp [γ', swapExp_apply, swapVar_other i r h0 h1]]
        have hci : crossInv γ' ζ = crossInv γ ζ := by
          unfold crossInv
          refine Finset.card_bij (fun p _ => (swapVar i p.1, p.2)) ?_ ?_ ?_
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
            rcases hp with ⟨hltp, h1, h2, h3⟩
            have hp2_ne0 : p.2 ≠ idx0 i := fun e => by rw [e, hζ0] at h3; omega
            have hp2_ne1 : p.2 ≠ idx1 i := fun e => by rw [e, hζ1] at h3; omega
            refine ⟨?_, h1, ?_, h3⟩
            · change (swapVar i p.1).val < p.2.val
              have hltp' : p.1.val < p.2.val := hltp
              have h2v0 : p.2.val ≠ i.val := fun e => hp2_ne0 (Fin.ext e)
              have h2v1 : p.2.val ≠ i.val + 1 := fun e => hp2_ne1 (Fin.ext e)
              simp only [swapVar_val]; split_ifs <;> omega
            · by_cases h0 : p.1 = idx0 i
              · rw [h0, swapVar_idx0, hζ1]
              · by_cases h1' : p.1 = idx1 i
                · rw [h1', swapVar_idx1, hζ0]
                · rw [swapVar_other i p.1 h0 h1']; exact h2
          · intro p₁ _ p₂ _ heq
            apply Prod.ext
            · have := congrArg (swapVar i ∘ Prod.fst) heq; simpa [swapVar_invol] using this
            · exact (Prod.mk.inj heq).2
          · intro q hq
            refine ⟨(swapVar i q.1, q.2), ?_, by ext <;> simp [swapVar_invol]⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
            rcases hq with ⟨hltq, h1, h2, h3⟩
            have hq2_ne0 : q.2 ≠ idx0 i := fun e => by rw [e, hζ0] at h3; omega
            have hq2_ne1 : q.2 ≠ idx1 i := fun e => by rw [e, hζ1] at h3; omega
            refine ⟨?_, by simp [γ', swapExp_apply, swapVar_invol, h1], ?_, h3⟩
            · change (swapVar i q.1).val < q.2.val
              have hltq' : q.1.val < q.2.val := hltq
              have h2v0 : q.2.val ≠ i.val := fun e => hq2_ne0 (Fin.ext e)
              have h2v1 : q.2.val ≠ i.val + 1 := fun e => hq2_ne1 (Fin.ext e)
              simp only [swapVar_val]; split_ifs <;> omega
            · by_cases h0 : q.1 = idx0 i
              · rw [h0, swapVar_idx0, hζ1]
              · by_cases h1' : q.1 = idx1 i
                · rw [h1', swapVar_idx1, hζ0]
                · rw [swapVar_other i q.1 h0 h1']; exact h2
        simp only [hle_iff, hγ'_tot, hci]

/-!
### Last-coordinate factorization `E_w0_snoc_neg_one`, spanning by `E_id`/`E_w0`, and `algCoeff_eq_comb`
-/

lemma liftLP_lpSwap {n : ℕ} (i : Fin (n - 1)) (f : LP n) :
    liftLP (lpSwap i f) = lpSwap (⟨i.val, by omega⟩ : Fin ((n + 1) - 1)) (liftLP f) := by
  let i' : Fin ((n + 1) - 1) := ⟨i.val, by omega⟩
  change liftLP (lpSwap i f) = lpSwap i' (liftLP f)
  refine AddMonoidAlgebra.induction_linear f ?_ ?_ ?_
  · simp
  · intro x y hx hy; simp [hx, hy]
  · intro a c
    rw [lpSwap_single, liftLP_single, liftLP_single, lpSwap_single]
    congr 1; ext k
    refine Fin.lastCases ?_ ?_ k
    · have hne0 : Fin.last n ≠ idx0 i' := fun e => by
        have := congrArg Fin.val e; simp [idx0, i'] at this; omega
      have hne1 : Fin.last n ≠ idx1 i' := fun e => by
        have := congrArg Fin.val e; simp [idx1, i'] at this; omega
      simp [swapExp_apply, swapVar_other i' (Fin.last n) hne0 hne1]
    · intro j
      have hsw : swapVar i' j.castSucc = (swapVar i j).castSucc := by
        ext; simp only [swapVar_val, Fin.val_castSucc, i']
      simp [swapExp_apply, hsw]

lemma liftLP_piLP {n : ℕ} (i : Fin (n - 1)) (f : LP n) :
    liftLP (piLP i f) = piLP (⟨i.val, by omega⟩ : Fin ((n + 1) - 1)) (liftLP f) := by
  let i' : Fin ((n + 1) - 1) := ⟨i.val, by omega⟩
  apply cancel_sub_lpX i'
  have h1 := congrArg (liftLP (n := n)) (sub_lpX_mul_piLP i f)
  simp only [map_mul, map_sub, liftLP_lpX, liftLP_lpSwap] at h1
  have h0 : (idx0 i).castSucc = idx0 i' := rfl
  have h1' : (idx1 i).castSucc = idx1 i' := rfl
  rw [h0, h1'] at h1
  rw [h1, sub_lpX_mul_piLP]

lemma liftLP_piHatLP {n : ℕ} (i : Fin (n - 1)) (f : LP n) :
    liftLP (piHatLP i f) = piHatLP (⟨i.val, by omega⟩ : Fin ((n + 1) - 1)) (liftLP f) := by
  simp [piHatLP_apply, liftLP_piLP]

lemma liftPS_opT {n : ℕ} (i : Fin (n - 1)) (P : PS n) :
    liftPS (opT i P) = opT (⟨i.val, by omega⟩ : Fin ((n + 1) - 1)) (liftPS P) := by
  let i' : Fin ((n + 1) - 1) := ⟨i.val, by omega⟩
  apply PowerSeries.ext; intro d
  have hcoeff : ∀ Q : PS n, PowerSeries.coeff d (liftPS Q) = liftLP (PowerSeries.coeff d Q) :=
    fun Q => by simp [liftPS]
  rw [hcoeff, coeff_opT, coeff_opT]
  cases d with
  | zero => rw [liftLP_piHatLP, hcoeff]
  | succ m =>
    simp only [map_add, map_sub, liftLP_piHatLP, liftLP_lpSwap]
    have hm1 : PowerSeries.coeff (m + 1) (liftPS P) = liftLP (PowerSeries.coeff (m + 1) P) := by simp [liftPS]
    have hm0 : PowerSeries.coeff m (liftPS P) = liftLP (PowerSeries.coeff m P) := by simp [liftPS]
    rw [hm1, hm0]

lemma E_w0_snoc_neg_one {n : ℕ} (c : Exp n) (hc : ∀ r : Fin n, -1 ≤ c r) :
    PowerSeries.C (lpXInv (Fin.last n)) * liftPS (E_w0 c) = E_w0 (Fin.snoc c (-1)) := by
  suffices H : ∀ m : ℕ, ∀ c : Exp n, (∀ r, -1 ≤ c r) → expInvCount c ≤ m →
      PowerSeries.C (lpXInv (Fin.last n)) * liftPS (E_w0 c) = E_w0 (Fin.snoc c (-1)) from
    H (expInvCount c) c hc le_rfl
  intro m; induction m with
  | zero =>
    intro c hc hm
    have hant := (expInvCount_eq_zero_iff c).mp (Nat.eq_zero_of_le_zero hm)
    have hant_snoc : Antitone (Fin.snoc (α := fun _ => ℤ) c (-1)) := by
      intro r s hrs
      refine Fin.lastCases ?_ ?_ s hrs
      · intro _
        refine Fin.lastCases ?_ ?_ r
        · simp
        · intro j; simpa using hc j
      · intro j hrs
        refine Fin.lastCases ?_ ?_ r hrs
        · intro hle; exfalso
          have : n ≤ j.val := hle
          omega
        · intro i hle
          simpa using hant (Fin.castSucc_le_castSucc_iff.mp hle)
    rw [E_w0_antitone hant, E_w0_antitone hant_snoc]
    have hlC : liftPS (PowerSeries.C (lpMonom c)) = PowerSeries.C (liftLP (lpMonom c)) := by
      simp [liftPS]
    rw [hlC, ← map_mul, lpXInv, liftLP_lpMonom, lpMonom_mul]
    congr 2; ext k; refine Fin.lastCases ?_ ?_ k
    · simp [unitExp]
    · intro j; simp [unitExp, Fin.castSucc_ne_last]
  | succ m ih =>
    intro c hc hm
    cases h : firstExpAscent c with
    | none =>
      have hant := firstExpAscent_none h
      exact ih c hc (by rw [(expInvCount_eq_zero_iff c).mpr hant]; omega)
    | some i =>
      have hlt := firstExpAscent_some h
      have hcnt := expInvCount_swapExp i c hlt
      let i' : Fin ((n + 1) - 1) := ⟨i.val, by omega⟩
      have hlt' : Fin.snoc (α := fun _ => ℤ) c (-1) (idx0 i') < Fin.snoc (α := fun _ => ℤ) c (-1) (idx1 i') := by
        have h0 : idx0 i' = (idx0 i).castSucc := rfl
        have h1 : idx1 i' = (idx1 i).castSucc := rfl
        rw [h0, h1]; simpa using hlt
      have hsw_snoc : swapExp i' (Fin.snoc (α := fun _ => ℤ) c (-1)) = Fin.snoc (swapExp i c) (-1) := by
        ext k; refine Fin.lastCases ?_ ?_ k
        · have hne0 : Fin.last n ≠ idx0 i' := fun e => by
            have := congrArg Fin.val e; simp [idx0, i'] at this; omega
          have hne1 : Fin.last n ≠ idx1 i' := fun e => by
            have := congrArg Fin.val e; simp [idx1, i'] at this; omega
          simp [swapExp_apply, swapVar_other i' (Fin.last n) hne0 hne1]
        · intro j
          have hsw : swapVar i' j.castSucc = (swapVar i j).castSucc := by
            ext; simp only [swapVar_val, Fin.val_castSucc, i']
          simp [swapExp_apply, hsw]
      have hsym : lpSwap i' (lpXInv (Fin.last n)) = lpXInv (Fin.last n) := by
        have hne0 : Fin.last n ≠ idx0 i' := fun e => by
          have := congrArg Fin.val e; simp [idx0, i'] at this; omega
        have hne1 : Fin.last n ≠ idx1 i' := fun e => by
          have := congrArg Fin.val e; simp [idx1, i'] at this; omega
        rw [lpXInv, lpMonom, lpSwap_single]
        congr 1; rw [map_neg, swapExp_unitExp_other i' (Fin.last n) hne0 hne1]
      rw [E_w0_ascent i hlt, liftPS_opT i, ← opT_C_symm_mul i' hsym,
        ih (swapExp i c) (fun r => hc (swapVar i r)) (by omega), ← hsw_snoc, ← E_w0_ascent i' hlt']

/-- Lower-bound preservation under `DomLe (domSort e) (domSort a)`. -/
lemma domLe_min_ge {n : ℕ} {a e : Exp n} {L : ℤ}
    (hdom : DomLe (domSort e) (domSort a)) (ha : ∀ r : Fin n, L ≤ a r) :
    ∀ r : Fin n, L ≤ e r := by
  intro r
  have hnpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le r.val) r.isLt
  have htot_e : totalSum e = totalSum (domSort e) := (sameMultiset_totalSum (domSort_sameMultiset e)).symm
  have htot_a : totalSum a = totalSum (domSort a) := (sameMultiset_totalSum (domSort_sameMultiset a)).symm
  have herase_card : (Finset.univ.erase r).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]
  have hsum_erase : ∑ s ∈ Finset.univ.erase r, e s ≤ prefSum (domSort e) (n - 1) := by
    simpa [herase_card] using sum_subset_le_prefSum_domSort e (Finset.univ.erase r)
  have he_split : e r + ∑ s ∈ Finset.univ.erase r, e s = totalSum e :=
    Finset.add_sum_erase Finset.univ e (Finset.mem_univ r)
  have hlast : (⟨n - 1, by omega⟩ : Fin n).val + 1 = n := by dsimp; omega
  have ha_split : prefSum (domSort a) (n - 1) + domSort a ⟨n - 1, by omega⟩ = totalSum (domSort a) := by
    have := prefSum_succ (domSort a) ⟨n - 1, by omega⟩
    rw [hlast, prefSum_self] at this; exact this.symm
  have hda_ge : L ≤ domSort a ⟨n - 1, by omega⟩ := by
    set z := domSort a ⟨n - 1, by omega⟩
    have hcard_pos : 0 < (Finset.univ.filter (fun s : Fin n => domSort a s = z)).card :=
      Finset.card_pos.mpr ⟨⟨n - 1, by omega⟩, by simp [z]⟩
    rw [domSort_sameMultiset a z] at hcard_pos
    obtain ⟨s, hs⟩ := Finset.card_pos.mp hcard_pos
    rw [Finset.mem_filter] at hs
    rw [← hs.2]; exact ha s
  have hdom_n1 := hdom.2 (n - 1) (Nat.sub_le n 1)
  have htot_eq := hdom.1
  omega

/-- Finite sets of bounded exponents for `E_id` (`≥ 0`) and `E_w0` (`≥ -1`) spanning. -/
def natExpSet (n d : ℕ) : Finset (Exp n) := (natDegSet n d).image natToExp

lemma mem_natExpSet {n d : ℕ} {e : Exp n} :
    e ∈ natExpSet n d ↔ (∀ r : Fin n, 0 ≤ e r) ∧ totalSum e = (d : ℤ) := by
  unfold natExpSet
  rw [Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨fun r => Nat.cast_nonneg _, ?_⟩
    unfold totalSum natToExp; rw [← Nat.cast_sum, mem_natDegSet.mp ha]
  · rintro ⟨hnn, htot⟩
    let a : Fin n → ℕ := fun r => (e r).toNat
    have ha_exp : natToExp a = e := by ext r; simp only [natToExp, a]; have := hnn r; omega
    refine ⟨a, ?_, ha_exp⟩
    rw [mem_natDegSet]
    have hsum : (∑ r : Fin n, (a r : ℤ)) = (d : ℤ) := by
      rw [← htot]; exact Finset.sum_congr rfl fun r _ => congrFun ha_exp r
    exact Nat.cast_injective (R := ℤ) (by simpa [Nat.cast_sum] using hsum)

def geNegOneExpSet (n m : ℕ) : Finset (Exp n) :=
  (natDegSet n m).image (fun a r => (a r : ℤ) - 1)

lemma mem_geNegOneExpSet {n m : ℕ} {e : Exp n} :
    e ∈ geNegOneExpSet n m ↔ (∀ r : Fin n, -1 ≤ e r) ∧ totalSum e + (n : ℤ) = (m : ℤ) := by
  unfold geNegOneExpSet
  rw [Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨fun r => by dsimp only; omega, ?_⟩
    unfold totalSum
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      ← Nat.cast_sum, mem_natDegSet.mp ha]
    ring
  · rintro ⟨hge, htot⟩
    let a : Fin n → ℕ := fun r => (e r + 1).toNat
    have ha_eq : (fun r : Fin n => (a r : ℤ) - 1) = e := by
      ext r; simp only [a]; have := hge r; omega
    refine ⟨a, ?_, ha_eq⟩
    rw [mem_natDegSet]
    have hsum : (∑ r : Fin n, (a r : ℤ)) = (m : ℤ) := by
      have : ∑ r : Fin n, ((a r : ℤ) - 1) = totalSum e := Finset.sum_congr rfl fun r _ => congrFun ha_eq r
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at this
      omega
    exact Nat.cast_injective (R := ℤ) (by simpa [Nat.cast_sum] using hsum)

lemma pairT_sum_left {n : ℕ} {α : Type*} (s : Finset α) (f : α → PS n) (g : PS n) :
    pairT n (∑ a ∈ s, f a) g = ∑ a ∈ s, pairT n (f a) g := by
  induction s using Finset.cons_induction with
  | empty => simp [pairT]
  | cons x s hx ih => rw [Finset.sum_cons, Finset.sum_cons, pairT_add_left, ih]

lemma pairT_sum_right {n : ℕ} {α : Type*} (f : PS n) (s : Finset α) (g : α → PS n) :
    pairT n f (∑ a ∈ s, g a) = ∑ a ∈ s, pairT n f (g a) := by
  rw [pairT_comm, pairT_sum_left]; exact Finset.sum_congr rfl fun _ _ => pairT_comm n _ _

lemma E_id_span_nat {n d : ℕ} (P : PS n) (hP : ∀ c, psSupp P c → c ∈ natExpSet n d) :
    P = ∑ ζ ∈ natExpSet n d, psScalar n (pairT n P (E_w0 (-ζ))) * E_id ζ := by
  have hB_supp : ∀ a ∈ natExpSet n d, ∀ c, psSupp (E_id a) c →
      c ∈ natExpSet n d ∧ (c = a ∨ strictRankLt c a) := by
    intro a ha c hc
    have hdom := ((E_id_bounds_and_leading a).1 c hc).1
    rcases mem_natExpSet.mp ha with ⟨hnn, htot⟩
    refine ⟨mem_natExpSet.mpr ⟨domLe_min_ge hdom hnn, ?_⟩, E_id_strict_rank a c hc⟩
    have := hdom.1
    rw [sameMultiset_totalSum (domSort_sameMultiset c), sameMultiset_totalSum (domSort_sameMultiset a)] at this
    omega
  obtain ⟨coeff, hP_eq⟩ := unitriangular_span (natExpSet n d) E_id hB_supp
    (fun a _ => (E_id_bounds_and_leading a).2) P hP
  rw [hP_eq]
  refine Finset.sum_congr rfl fun ζ hζ => ?_
  congr 2
  rw [pairT_sum_left]
  rw [Finset.sum_eq_single ζ]
  · rw [pairT_psScalar_mul_left, pairT_E_id_E_w0, if_pos rfl, mul_one]
  · intro a _ haζ; rw [pairT_psScalar_mul_left, pairT_E_id_E_w0, if_neg haζ, mul_zero]
  · intro h; exact absurd hζ h

lemma E_w0_span_geNegOne {n m : ℕ} (Q : PS n) (hQ : ∀ c, psSupp Q c → c ∈ geNegOneExpSet n m) :
    Q = ∑ a ∈ geNegOneExpSet n m, psScalar n (pairT n (E_id (-a)) Q) * E_w0 a := by
  have hB_supp : ∀ a ∈ geNegOneExpSet n m, ∀ c, psSupp (E_w0 a) c →
      c ∈ geNegOneExpSet n m ∧ (c = a ∨ strictRankLt c a) := by
    intro a ha c hc
    have hdom := ((E_w0_bounds_and_leading a).1 c hc).1
    rcases mem_geNegOneExpSet.mp ha with ⟨hge, htot⟩
    refine ⟨mem_geNegOneExpSet.mpr ⟨domLe_min_ge hdom hge, ?_⟩, E_w0_strict_rank a c hc⟩
    have := hdom.1
    rw [sameMultiset_totalSum (domSort_sameMultiset c), sameMultiset_totalSum (domSort_sameMultiset a)] at this
    omega
  obtain ⟨coeff, hQ_eq⟩ := unitriangular_span (geNegOneExpSet n m) E_w0 hB_supp
    (fun a _ => (E_w0_bounds_and_leading a).2) Q hQ
  rw [hQ_eq]
  refine Finset.sum_congr rfl fun a ha => ?_
  congr 2
  rw [pairT_sum_right]
  rw [Finset.sum_eq_single a]
  · rw [pairT_psScalar_mul_right, show E_w0 a = E_w0 (-(-a)) by rw [neg_neg],
      pairT_E_id_E_w0, if_pos rfl, mul_one]
  · intro b _ hba
    rw [pairT_psScalar_mul_right, show E_w0 b = E_w0 (-(-b)) by rw [neg_neg],
      pairT_E_id_E_w0, if_neg (fun e => hba (neg_inj.mp e).symm), mul_zero]
  · intro h; exact absurd ha h

/-- Product `Q_b n b = prod_{i=0}^{n-1} h_{b_i}(x_0, ..., x_{n-1-i})`. -/
def Q_b : (n : ℕ) → (Fin n → ℕ) → LP n
  | 0, _ => 1
  | n + 1, b => hPoly (n + 1) (b 0) * liftLP (Q_b n (fun j => b j.succ))

lemma Q_b_support (n : ℕ) (b : Fin n → ℕ) (e : Exp n) (he : lpCoeff (Q_b n b) e ≠ 0) :
    (∀ r : Fin n, 0 ≤ e r) ∧ totalSum e = ((∑ k : Fin n, b k : ℕ) : ℤ) := by
  induction n with
  | zero =>
    have h1 : Q_b 0 b = AddMonoidAlgebra.single 0 1 := rfl
    rw [h1, lpCoeff_single] at he
    have he0 : (0 : Exp 0) = e := by by_contra h; exact he (if_neg h)
    subst he0; exact ⟨fun r => r.elim0, by simp [totalSum]⟩
  | succ n ih =>
    unfold Q_b at he
    rw [lpCoeff_mul_sum] at he
    obtain ⟨u, _, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    have h1 : lpCoeff (hPoly (n + 1) (b 0)) u ≠ 0 := left_ne_zero_of_mul hu
    have h2 : lpCoeff (liftLP (Q_b n (fun j => b j.succ))) (e - u) ≠ 0 := right_ne_zero_of_mul hu
    rw [lpCoeff_hPoly] at h1
    have hu_cond : (∀ r, 0 ≤ u r) ∧ totalSum u = (b 0 : ℤ) := by
      by_contra hc; rw [if_neg hc] at h1; exact h1 rfl
    rw [liftLP_coeff] at h2
    have hlast0 : (e - u) (Fin.last n) = 0 := by
      by_contra hc; rw [if_neg hc] at h2; exact h2 rfl
    rw [if_pos hlast0] at h2
    rcases ih (fun j => b j.succ) (Fin.init (e - u)) h2 with ⟨hnn2, htot2⟩
    have hsub_nn : ∀ r : Fin (n + 1), 0 ≤ (e - u) r := by
      intro r; refine Fin.lastCases ?_ ?_ r
      · omega
      · intro j; exact hnn2 j
    have he_eq : e = u + (e - u) := by abel
    refine ⟨fun r => by rw [he_eq]; simp only [Pi.add_apply]; linarith [hu_cond.1 r, hsub_nn r], ?_⟩
    rw [he_eq, totalSum_add, hu_cond.2]
    have htot_sub : totalSum (e - u) = totalSum (Fin.init (e - u)) := by
      unfold totalSum; rw [Fin.sum_univ_castSucc, hlast0, add_zero]; rfl
    rw [htot_sub, htot2, Fin.sum_univ_succ]; push_cast; ring

/-- Combinatorial flagged words on `zeroIdx γ` of weight `b`. -/
def zeroCard {n : ℕ} (γ : Exp n) : ℕ :=
  (Finset.univ.filter fun r : Fin n => γ r = 0).card

def FlagWords (n : ℕ) (γ : Exp n) (b : Fin n → ℕ) :
    Finset ({r : Fin n // γ r = 0} → Fin n) :=
  Finset.univ.filter fun w =>
    (∀ r : {r : Fin n // γ r = 0}, (w r).val ≤ n - 1 - r.1.val) ∧
    (∀ k : Fin n, (Finset.univ.filter fun r : {r : Fin n // γ r = 0} => w r = k).card = b k)

def wordInv {n : ℕ} {γ : Exp n} (w : {r : Fin n // γ r = 0} → Fin n) : ℕ :=
  (Finset.univ.filter fun p : {r : Fin n // γ r = 0} × {r : Fin n // γ r = 0} =>
    p.1.1 < p.2.1 ∧ w p.2 < w p.1).card

def combPoly (n : ℕ) (γ : Exp n) (b : Fin n → ℕ) : PowerSeries ℤ :=
  ∑ w ∈ FlagWords n γ b, PowerSeries.X ^ ((zeroCard γ).choose 2 - wordInv w)

lemma card_subtype_zero {n : ℕ} (γ : Exp n) :
    Fintype.card {r : Fin n // γ r = 0} = zeroCard γ := by
  rw [zeroCard, Fintype.card_subtype]

lemma wordInv_le_choose {n : ℕ} {γ : Exp n} (w : {r : Fin n // γ r = 0} → Fin n) :
    wordInv w ≤ (zeroCard γ).choose 2 := by
  have h1 : wordInv w ≤
      (Finset.univ.filter fun p : {r : Fin n // γ r = 0} × {r : Fin n // γ r = 0} => p.1.1 < p.2.1).card := by
    apply Finset.card_le_card; intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp.1
  have h2 : (Finset.univ.filter fun p : {r : Fin n // γ r = 0} × {r : Fin n // γ r = 0} => p.1.1 < p.2.1).card =
      (zeroCard γ).choose 2 := by
    -- Bijection with powersetCard 2 of `Finset.univ.filter (fun r => γ r = 0)`!
    rw [zeroCard, ← Finset.card_powersetCard 2]
    refine Finset.card_bij (fun p _ => ({p.1.1, p.2.1} : Finset (Fin n))) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [Finset.mem_powersetCard]
      refine ⟨?_, Finset.card_pair (ne_of_lt hp)⟩
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [p.1.2, p.2.2]
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      have h1_in : p₁.1.1 ∈ ({p₂.1.1, p₂.2.1} : Finset (Fin n)) := by rw [← heq]; simp
      have h2_in : p₁.2.1 ∈ ({p₂.1.1, p₂.2.1} : Finset (Fin n)) := by rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1_in h2_in
      have hp1 : p₁.1.1 = p₂.1.1 := by
        rcases h1_in with h | h
        · exact h
        · rcases h2_in with h' | h'
          · exfalso; rw [h, h'] at hp₁; exact lt_asymm hp₁ hp₂
          · exfalso; exact ne_of_lt hp₁ (h.trans h'.symm)
      have hp2 : p₁.2.1 = p₂.2.1 := by
        rcases h2_in with h | h
        · exfalso; exact ne_of_lt hp₁ (hp1.trans h.symm)
        · exact h
      exact Prod.ext (Subtype.ext hp1) (Subtype.ext hp2)
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      rcases Finset.card_eq_two.mp hs.2 with ⟨x, y, hxy, rfl⟩
      have hx : γ x = 0 := (Finset.mem_filter.mp (hs.1 (by simp))).2
      have hy : γ y = 0 := (Finset.mem_filter.mp (hs.1 (by simp))).2
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), by simp [hlt], rfl⟩
      · exact ⟨(⟨y, hy⟩, ⟨x, hx⟩), by simp [hgt], Finset.pair_comm y x⟩
  omega

/-- Algebraic-combinatorial flagged LLT identity:
`pairT n (E_id γ * C (Q_b n b)) (C (lpMonom (-1))) = combPoly n γ b`. -/
theorem algCoeff_eq_comb (n : ℕ) (γ : Exp n) (hγ : IsZeroOne γ) (b : Fin n → ℕ)
    (hb : ∑ k : Fin n, b k = zeroCard γ) :
    pairT n (E_id γ * PowerSeries.C (Q_b n b)) (PowerSeries.C (lpMonom (fun _ => -1))) =
      combPoly n γ b := by
  induction n with
  | zero =>
    have hγ0 : γ = 0 := by ext r; exact r.elim0
    have hE : E_id γ = 1 := by
      rw [E_id_antitone (fun r => r.elim0), hγ0, lpMonom_zero, map_one]
    have hQ : Q_b 0 b = 1 := rfl
    have hm : lpMonom (fun _ : Fin 0 => (-1 : ℤ)) = 1 := by
      rw [← lpMonom_zero]; congr 1; ext r; exact r.elim0
    have hOm : omegaT 0 = 1 := by unfold omegaT omegaPairs; simp
    have hLHS : pairT 0 (E_id γ * PowerSeries.C (Q_b 0 b)) (PowerSeries.C (lpMonom (fun _ => -1))) = 1 := by
      rw [pairT, hE, hQ, hm, hOm, map_one, mul_one, mul_one, mul_one]
      apply PowerSeries.ext; intro d
      rw [psConstTerm_coeff]
      cases d with
      | zero => simp [lpCoeff_single, show (1 : LP 0) = AddMonoidAlgebra.single 0 1 from rfl]
      | succ _ => simp [lpCoeff_zero]
    rw [hLHS]
    unfold combPoly FlagWords
    let w0 : {r : Fin 0 // γ r = 0} → Fin 0 := fun r => r.1.elim0
    have huniq : Finset.univ.filter (fun w : {r : Fin 0 // γ r = 0} → Fin 0 =>
        (∀ r, (w r).val ≤ 0 - 1 - r.1.val) ∧
        (∀ k : Fin 0, (Finset.univ.filter fun r => w r = k).card = b k)) = {w0} := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro _; ext r; exact r.1.elim0
      · intro _; exact ⟨fun r => r.1.elim0, fun k => k.elim0⟩
    rw [huniq, Finset.sum_singleton]
    have hz : zeroCard γ = 0 := by unfold zeroCard; simp
    rw [hz, show Nat.choose 0 2 = 0 by decide, Nat.zero_sub, pow_zero]
  | succ n ih =>
    set b' : Fin n → ℕ := fun j => b j.succ
    -- Total sums relation: totalSum γ + zeroCard γ = n + 1
    have hγ_sum_card : totalSum γ + (zeroCard γ : ℤ) = ((n + 1 : ℕ) : ℤ) := by
      have h1 : ∀ r : Fin (n + 1), γ r + (if γ r = 0 then (1 : ℤ) else 0) = 1 := by
        intro r; rcases hγ r with h | h <;> simp [h]
      have h2 := Finset.sum_congr (s₁ := Finset.univ) rfl (fun r _ => h1 r)
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one] at h2
      exact h2
    have hγ_nn : ∀ r : Fin (n + 1), 0 ≤ γ r := fun r => by rcases hγ r with h | h <;> omega
    have hγ_tot_nn : 0 ≤ totalSum γ := Finset.sum_nonneg fun r _ => hγ_nn r
    set d₁ : ℕ := (totalSum γ).toNat + b 0
    set d₂ : ℕ := ∑ j : Fin n, b' j
    have hb_split : b 0 + d₂ = zeroCard γ := by
      simpa [d₂, b', Fin.sum_univ_succ] using hb
    -- Step 1: Rewrite LHS as pairT (C (hPoly (n+1) (b 0)) * E_id γ) (C (lpXInv (Fin.last n)) * liftPS Q)
    set P : PS (n + 1) := PowerSeries.C (hPoly (n + 1) (b 0)) * E_id γ
    set Q : PS n := PowerSeries.C (Q_b n b' * lpMonom (fun _ => -1))
    have hLHS_eq : pairT (n + 1) (E_id γ * PowerSeries.C (Q_b (n + 1) b)) (PowerSeries.C (lpMonom (fun _ => -1))) =
        pairT (n + 1) P (PowerSeries.C (lpXInv (Fin.last n)) * liftPS Q) := by
      have hmon : (lpMonom (fun _ : Fin (n + 1) => (-1 : ℤ))) =
          lpXInv (Fin.last n) * liftLP (lpMonom (fun _ : Fin n => (-1 : ℤ))) := by
        rw [lpXInv, liftLP_lpMonom, lpMonom_mul]; congr 1
        ext k; refine Fin.lastCases ?_ ?_ k
        · simp [unitExp]
        · intro j; simp [unitExp, Fin.castSucc_ne_last]
      have hQlift : liftPS Q = PowerSeries.C (liftLP (Q_b n b') * liftLP (lpMonom (fun _ : Fin n => (-1 : ℤ)))) := by
        simp [Q, liftPS]
      unfold pairT Q_b
      refine congrArg (psConstTerm (n + 1)) ?_
      dsimp only [P, b']
      rw [hmon, hQlift]
      simp only [map_mul]
      ring
    rw [hLHS_eq]
    -- Step 2: Expand P in E_id basis (`natExpSet (n + 1) d₁`)
    have hP_supp : ∀ c, psSupp P c → c ∈ natExpSet (n + 1) d₁ := by
      rintro c ⟨d, hd⟩
      rw [PowerSeries.coeff_C_mul, lpCoeff_mul_sum] at hd
      obtain ⟨u, _, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
      have h1 : lpCoeff (hPoly (n + 1) (b 0)) u ≠ 0 := left_ne_zero_of_mul hu
      have h2 : lpCoeff (PowerSeries.coeff d (E_id γ)) (c - u) ≠ 0 := right_ne_zero_of_mul hu
      rw [lpCoeff_hPoly] at h1
      have hu_c : (∀ r, 0 ≤ u r) ∧ totalSum u = (b 0 : ℤ) := by
        by_contra hc; rw [if_neg hc] at h1; exact h1 rfl
      have hdom := ((E_id_bounds_and_leading γ).1 (c - u) ⟨d, h2⟩).1
      have hcu_nn := domLe_min_ge hdom hγ_nn
      have hcu_tot : totalSum (c - u) = totalSum γ := by
        have := hdom.1
        rw [sameMultiset_totalSum (domSort_sameMultiset (c - u)),
          sameMultiset_totalSum (domSort_sameMultiset γ)] at this
        exact this
      have hc_eq : c = u + (c - u) := by abel
      rw [mem_natExpSet]
      refine ⟨fun r => by rw [hc_eq]; simp only [Pi.add_apply]; linarith [hu_c.1 r, hcu_nn r], ?_⟩
      rw [hc_eq, totalSum_add, hu_c.2, hcu_tot]
      dsimp only [d₁]; omega
    -- Step 3: Expand Q in E_w0 basis (`geNegOneExpSet n d₂`) and lift via `E_w0_snoc_neg_one`
    have hQ_supp : ∀ c, psSupp Q c → c ∈ geNegOneExpSet n d₂ := by
      rintro c ⟨d, hd⟩
      cases d with
      | zero =>
        rw [PowerSeries.coeff_zero_C, mul_comm, lpMonom_mul_coeff] at hd
        rcases Q_b_support n b' (c - fun _ => -1) hd with ⟨hnn, htot⟩
        rw [mem_geNegOneExpSet]
        refine ⟨fun r => by have := hnn r; simp only [Pi.sub_apply] at this; omega, ?_⟩
        have htot_sub : totalSum (c - fun _ : Fin n => (-1 : ℤ)) = totalSum c + (n : ℤ) := by
          unfold totalSum
          simp only [Pi.sub_apply, sub_neg_eq_add, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        omega
      | succ _ => simp [Q, lpCoeff_zero] at hd
    have hP_exp := E_id_span_nat P hP_supp
    have hQ_exp := E_w0_span_geNegOne Q hQ_supp
    have hQ_lifted : PowerSeries.C (lpXInv (Fin.last n)) * liftPS Q =
        ∑ a ∈ geNegOneExpSet n d₂,
          psScalar (n + 1) (pairT n (E_id (-a)) Q) * E_w0 (Fin.snoc a (-1)) := by
      conv_lhs => rw [hQ_exp]
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [map_mul]
      have hsc : liftPS (psScalar n (pairT n (E_id (-a)) Q)) =
          psScalar (n + 1) (pairT n (E_id (-a)) Q) :=
        PowerSeries.ext fun d => by simp [liftPS, psScalar, map_intCast]
      rw [hsc, ← mul_assoc, mul_comm (PowerSeries.C (lpXInv (Fin.last n))), mul_assoc,
        E_w0_snoc_neg_one a (mem_geNegOneExpSet.mp ha).1]
    -- Step 4: Pair `hP_exp` with `hQ_lifted` using `pairT_E_id_E_w0`!
    conv_lhs => rw [hP_exp, hQ_lifted]
    rw [pairT_sum_left]
    -- Collapse inner sum over a ∈ geNegOneExpSet n d₂
    have hinner : ∀ ζ ∈ natExpSet (n + 1) d₁,
        pairT (n + 1) (psScalar (n + 1) (pairT (n + 1) P (E_w0 (-ζ))) * E_id ζ)
          (∑ a ∈ geNegOneExpSet n d₂, psScalar (n + 1) (pairT n (E_id (-a)) Q) * E_w0 (Fin.snoc a (-1))) =
        if IsZeroOne ζ ∧ ζ (Fin.last n) = 1 then
          pairT (n + 1) P (PowerSeries.C (lpMonom (-ζ))) *
            pairT n (E_id (Fin.init ζ) * PowerSeries.C (Q_b n b')) (PowerSeries.C (lpMonom (fun _ => -1)))
        else 0 := by
      intro ζ hζ
      rw [pairT_sum_right]
      have hpair_term : ∀ a ∈ geNegOneExpSet n d₂,
          pairT (n + 1) (psScalar (n + 1) (pairT (n + 1) P (E_w0 (-ζ))) * E_id ζ)
            (psScalar (n + 1) (pairT n (E_id (-a)) Q) * E_w0 (Fin.snoc a (-1))) =
          if ζ = Fin.snoc (-a) 1 then
            pairT (n + 1) P (E_w0 (-ζ)) * pairT n (E_id (-a)) Q
          else 0 := by
        intro a _
        rw [pairT_psScalar_mul_left, pairT_psScalar_mul_right]
        have hneg : Fin.snoc (α := fun _ => ℤ) a (-1) = -(Fin.snoc (-a) 1) := by
          ext r; refine Fin.lastCases ?_ ?_ r <;> simp
        rw [hneg, pairT_E_id_E_w0]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hpair_term]
      by_cases hzo : IsZeroOne ζ ∧ ζ (Fin.last n) = 1
      · rw [if_pos hzo]
        set a₀ : Exp n := -Fin.init ζ
        have hζ_eq : ζ = Fin.snoc (-a₀) 1 := by
          ext r; refine Fin.lastCases ?_ ?_ r
          · simp [hzo.2]
          · intro j; simp [a₀, Fin.init]
        have ha₀_mem : a₀ ∈ geNegOneExpSet n d₂ := by
          rw [mem_geNegOneExpSet]
          rcases mem_natExpSet.mp hζ with ⟨_, hζ_tot⟩
          refine ⟨fun j => by rcases hzo.1 j.castSucc with h | h <;> simp [a₀, Fin.init, h], ?_⟩
          have hinit_tot : totalSum (Fin.init ζ) + 1 = totalSum ζ := by
            unfold totalSum; rw [Fin.sum_univ_castSucc, hzo.2]; rfl
          have : totalSum a₀ = -totalSum (Fin.init ζ) := by
            dsimp only [a₀]; exact totalSum_neg _
          dsimp only [d₁] at hζ_tot; omega
        rw [Finset.sum_eq_single a₀]
        · rw [if_pos hζ_eq, E_w0_zeroOne hzo.1, show -a₀ = Fin.init ζ by simp [a₀]]
          refine congrArg (pairT (n + 1) P (PowerSeries.C (lpMonom (-ζ))) * ·) ?_
          unfold pairT Q; refine congrArg (psConstTerm n) ?_; rw [map_mul]; ring
        · intro a _ ha_ne
          rw [if_neg]; intro heq; apply ha_ne
          ext j; have := congrFun heq j.castSucc
          simp only [Fin.snoc_castSucc, Pi.neg_apply] at this
          simp only [a₀, Pi.neg_apply, Fin.init]; omega
        · intro h; exact absurd ha₀_mem h
      · rw [if_neg hzo]
        refine Finset.sum_eq_zero fun a ha => ?_
        rw [if_neg]; intro heq; apply hzo
        rcases mem_natExpSet.mp hζ with ⟨hζ_nn, _⟩
        rcases mem_geNegOneExpSet.mp ha with ⟨ha_ge, _⟩
        refine ⟨fun r => ?_, by rw [heq]; simp⟩
        refine Fin.lastCases ?_ ?_ r
        · right; rw [heq]; simp
        · intro j
          have h1 := hζ_nn j.castSucc; have h2 := ha_ge j
          rw [heq] at h1; simp only [Fin.snoc_castSucc, Pi.neg_apply] at h1
          rw [heq]; simp only [Fin.snoc_castSucc, Pi.neg_apply]; omega
    rw [Finset.sum_congr rfl hinner]
    -- Substitute `pieri_zeroOne` and `ih`!
    set Zset := (natExpSet (n + 1) d₁).filter (fun ζ => IsZeroOne ζ ∧ ζ (Fin.last n) = 1 ∧ ∀ r, γ r ≤ ζ r)
    have hsum_Z : ∑ ζ ∈ natExpSet (n + 1) d₁,
        (if IsZeroOne ζ ∧ ζ (Fin.last n) = 1 then
          pairT (n + 1) P (PowerSeries.C (lpMonom (-ζ))) *
            pairT n (E_id (Fin.init ζ) * PowerSeries.C (Q_b n b')) (PowerSeries.C (lpMonom (fun _ => -1)))
        else 0) =
      ∑ ζ ∈ Zset,
        PowerSeries.X ^ ((b 0).choose 2 + crossInv γ ζ) * combPoly n (Fin.init ζ) b' := by
      rw [← Finset.sum_filter_of_ne (p := fun ζ => IsZeroOne ζ ∧ ζ (Fin.last n) = 1 ∧ ∀ r, γ r ≤ ζ r)]
      · refine Finset.sum_congr rfl fun ζ hζ => ?_
        rw [Finset.mem_filter] at hζ
        rcases hζ with ⟨hζ_nat, hζ_zo, hζ_last, hγ_le⟩
        rw [if_pos ⟨hζ_zo, hζ_last⟩, pieri_zeroOne (b 0) γ ζ hγ hζ_zo]
        have htot_eq : totalSum γ + (b 0 : ℤ) = totalSum ζ := by
          have := (mem_natExpSet.mp hζ_nat).2
          dsimp only [d₁] at this; omega
        rw [if_pos ⟨hγ_le, htot_eq⟩]
        congr 1
        have hinit_zo : IsZeroOne (Fin.init ζ) := fun r => hζ_zo r.castSucc
        have hinit_card : ∑ j : Fin n, b' j = zeroCard (Fin.init ζ) := by
          have h1 : ∀ r : Fin n, Fin.init ζ r + (if Fin.init ζ r = 0 then (1 : ℤ) else 0) = 1 := by
            intro r; rcases hinit_zo r with h | h <;> simp [h]
          have h2 := Finset.sum_congr (s₁ := Finset.univ) rfl (fun r _ => h1 r)
          rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one] at h2
          have h3 : totalSum (Fin.init ζ) + 1 = totalSum ζ := by
            unfold totalSum; rw [Fin.sum_univ_castSucc, hζ_last]; rfl
          have : (d₂ : ℤ) = (zeroCard (Fin.init ζ) : ℤ) := by
            unfold totalSum at h3 htot_eq hγ_sum_card
            change (d₂ : ℤ) = ((Finset.univ.filter fun r : Fin n => Fin.init ζ r = 0).card : ℤ)
            omega
          exact Nat.cast_injective (R := ℤ) this
        exact ih (Fin.init ζ) hinit_zo b' hinit_card
      · intro ζ hζ hnz
        by_contra hnot
        apply hnz
        by_cases h1 : IsZeroOne ζ ∧ ζ (Fin.last n) = 1
        · rw [if_pos h1, pieri_zeroOne (b 0) γ ζ hγ h1.1]
          have hnot_le : ¬ (∀ r, γ r ≤ ζ r) := fun hle => hnot ⟨h1.1, h1.2, hle⟩
          rw [if_neg (fun hc => hnot_le hc.1), zero_mul]
        · rw [if_neg h1]
    rw [hsum_Z]
    -- Step 5: Bijection between Sigma `(ζ ∈ Zset) × (w' ∈ FlagWords n (Fin.init ζ) b')` and `w ∈ FlagWords (n+1) γ b`!
    unfold combPoly
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_sigma (f := fun p : (ζ : Exp (n + 1)) × ({r : Fin n // Fin.init ζ r = 0} → Fin n) =>
      PowerSeries.X ^ ((b 0).choose 2 + crossInv γ p.1) *
        PowerSeries.X ^ ((zeroCard (Fin.init p.1)).choose 2 - wordInv p.2))]
    -- Define the forward map `(ζ, w') ↦ w`
    let fwd : (p : (ζ : Exp (n + 1)) × ({r : Fin n // Fin.init ζ r = 0} → Fin n)) →
        {r : Fin (n + 1) // γ r = 0} → Fin (n + 1) :=
      fun ⟨ζ, w'⟩ r =>
        if h0 : ζ r.1 = 0 then
          if hl : r.1 = Fin.last n then 0
          else
            let j := r.1.castPred hl
            have hj : Fin.init ζ j = 0 := by
              change ζ j.castSucc = 0; simp [j, Fin.castSucc_castPred, h0]
            (w' ⟨j, hj⟩).succ
        else 0
    refine Finset.sum_bij (fun p _ => fwd p) ?_ ?_ ?_ ?_
    · -- Maps into FlagWords (n + 1) γ b
      rintro ⟨ζ, w'⟩ hp
      rw [Finset.mem_sigma] at hp; dsimp only at hp
      rcases hp with ⟨hζ, hw'⟩
      rw [Finset.mem_filter] at hζ
      rcases hζ with ⟨hζ_nat, hζ_zo, hζ_last, hγ_le⟩
      rw [FlagWords, Finset.mem_filter] at hw' ⊢
      rcases hw' with ⟨_, hw'_fb, hw'_wt⟩
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro r
        dsimp only [fwd]
        split_ifs with h0 hl
        · simp
        · have hw := hw'_fb ⟨r.1.castPred hl, by change ζ (r.1.castPred hl).castSucc = 0; simp [h0]⟩
          have hr_lt : r.1.val < n := Fin.lt_last_iff_ne_last.mpr hl
          have hval : (r.1.castPred hl).val = r.1.val := Fin.coe_castPred r.1 hl
          dsimp only at hw
          simp only [Fin.val_succ, hval] at hw ⊢; omega
        · simp
      · intro k
        refine Fin.cases ?_ ?_ k
        · -- k = 0: count {r | γ r = 0 ∧ ζ r = 1} = b 0!
          have hset : Finset.univ.filter (fun r : {r : Fin (n + 1) // γ r = 0} => fwd ⟨ζ, w'⟩ r = 0) =
              Finset.univ.filter (fun r : {r : Fin (n + 1) // γ r = 0} => ζ r.1 = 1) := by
            ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, fwd]
            by_cases h0 : ζ r.1 = 0
            · rw [dif_pos h0]
              have hne_last : r.1 ≠ Fin.last n := fun e => by rw [e, hζ_last] at h0; omega
              rw [dif_neg hne_last]
              simp only [Fin.succ_ne_zero, false_iff]; omega
            · rw [dif_neg h0]; rcases hζ_zo r.1 with h | h
              · exact absurd h h0
              · simp [h]
          rw [hset]
          have hcard_eq : (Finset.univ.filter fun r : {r : Fin (n + 1) // γ r = 0} => ζ r.1 = 1).card =
              (Finset.univ.filter fun r : Fin (n + 1) => γ r = 0 ∧ ζ r = 1).card := by
            refine Finset.card_bij (fun r _ => r.1) ?_ ?_ ?_
            · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; exact ⟨r.2, hr⟩
            · intro r₁ _ r₂ _ e; exact Subtype.ext e
            · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
              exact ⟨⟨r, hr.1⟩, by simp [hr.2], rfl⟩
          rw [hcard_eq]
          have hdiff : ∀ r : Fin (n + 1), ζ r - γ r = if γ r = 0 ∧ ζ r = 1 then 1 else 0 := by
            intro r; have hle := hγ_le r
            rcases hγ r with h1 | h1 <;> rcases hζ_zo r with h2 | h2 <;> simp [h1, h2] at hle ⊢
          have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun r _ => hdiff r)
          rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
          have hζ_tot := (mem_natExpSet.mp hζ_nat).2
          have : ((Finset.univ.filter fun r : Fin (n + 1) => γ r = 0 ∧ ζ r = 1).card : ℤ) = (b 0 : ℤ) := by
            unfold totalSum at hζ_tot hγ_tot_nn; dsimp only [d₁] at hζ_tot; unfold totalSum at hζ_tot; omega
          exact Nat.cast_injective (R := ℤ) this
        · -- k = j.succ: bijection with {r' | Fin.init ζ r' = 0 ∧ w' r' = j}!
          intro j
          change _ = b' j
          rw [← hw'_wt j]
          refine Finset.card_bij (fun r hr =>
            ⟨r.1.castPred (by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, fwd] at hr
              intro hl
              by_cases h0 : ζ r.1 = 0
              · rw [hl, hζ_last] at h0; omega
              · rw [dif_neg h0] at hr; exact Fin.succ_ne_zero j hr.symm), by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, fwd] at hr
              have h0 : ζ r.1 = 0 := by
                by_contra hne; rw [dif_neg hne] at hr; exact Fin.succ_ne_zero j hr.symm
              change ζ (r.1.castPred _).castSucc = 0; simp [Fin.castSucc_castPred, h0]⟩) ?_ ?_ ?_
          · intro r hr
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, fwd] at hr ⊢
            have h0 : ζ r.1 = 0 := by
              by_contra hne; rw [dif_neg hne] at hr; exact Fin.succ_ne_zero j hr.symm
            have hne_last : r.1 ≠ Fin.last n := fun e => by rw [e, hζ_last] at h0; omega
            rw [dif_pos h0, dif_neg hne_last] at hr
            exact Fin.succ_injective _ hr
          · intro r₁ hr₁ r₂ hr₂ heq
            apply Subtype.ext
            have hv := congrArg (fun x : {r : Fin n // Fin.init ζ r = 0} => x.1.val) heq
            simp only [Fin.coe_castPred] at hv
            exact Fin.ext hv
          · intro r' hr'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr'
            have hζr : ζ r'.1.castSucc = 0 := r'.2
            have hγr : γ r'.1.castSucc = 0 := by
              have hle := hγ_le r'.1.castSucc; rcases hγ r'.1.castSucc with h | h <;> omega
            refine ⟨⟨r'.1.castSucc, hγr⟩, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, fwd]
              rw [dif_pos hζr, dif_neg (Fin.castSucc_ne_last r'.1)]
              have hsub : (⟨r'.1.castSucc.castPred (Fin.castSucc_ne_last r'.1),
                by change ζ (r'.1.castSucc.castPred _).castSucc = 0; simp [hζr]⟩ :
                {r : Fin n // Fin.init ζ r = 0}) = r' := Subtype.ext (by ext; simp)
              rw [hsub, hr']
            · apply Subtype.ext; ext; simp
    · -- Injectivity of fwd
      rintro ⟨ζ₁, w₁⟩ hp₁ ⟨ζ₂, w₂⟩ hp₂ heq
      rw [Finset.mem_sigma] at hp₁ hp₂; dsimp only at hp₁ hp₂
      rcases hp₁ with ⟨hζ₁, _⟩; rcases hp₂ with ⟨hζ₂, _⟩
      rw [Finset.mem_filter] at hζ₁ hζ₂
      have hζeq : ζ₁ = ζ₂ := by
        ext r
        by_cases hγr : γ r = 0
        · have hr := congrFun heq ⟨r, hγr⟩
          dsimp only [fwd] at hr
          by_cases h1 : ζ₁ r = 0
          · have hne : r ≠ Fin.last n := fun e => by rw [e, hζ₁.2.2.1] at h1; omega
            rw [dif_pos h1, dif_neg hne] at hr
            by_cases h2 : ζ₂ r = 0
            · rw [h1, h2]
            · rw [dif_neg h2] at hr; exact absurd hr (Fin.succ_ne_zero _)
          · rw [dif_neg h1] at hr
            by_cases h2 : ζ₂ r = 0
            · have hne : r ≠ Fin.last n := fun e => by rw [e, hζ₂.2.2.1] at h2; omega
              rw [dif_pos h2, dif_neg hne] at hr; exact absurd hr.symm (Fin.succ_ne_zero _)
            · rcases hζ₁.2.1 r with a | a; · exact absurd a h1
              rcases hζ₂.2.1 r with b | b; · exact absurd b h2
              rw [a, b]
        · have hγ1 : γ r = 1 := by rcases hγ r with h | h; exact absurd h hγr; exact h
          have h1 : ζ₁ r = 1 := by have := hζ₁.2.2.2 r; rcases hζ₁.2.1 r with h | h <;> omega
          have h2 : ζ₂ r = 1 := by have := hζ₂.2.2.2 r; rcases hζ₂.2.1 r with h | h <;> omega
          rw [h1, h2]
      subst hζeq
      congr 1; funext r'
      have hζr : ζ₁ r'.1.castSucc = 0 := r'.2
      have hγr : γ r'.1.castSucc = 0 := by
        have := hζ₁.2.2.2 r'.1.castSucc; rcases hγ r'.1.castSucc with h | h <;> omega
      have hr := congrFun heq ⟨r'.1.castSucc, hγr⟩
      dsimp only [fwd] at hr
      simp only [hζr, Fin.castSucc_ne_last, ↓reduceDIte] at hr
      have hsub : (⟨r'.1.castSucc.castPred (Fin.castSucc_ne_last r'.1),
        by change ζ₁ (r'.1.castSucc.castPred _).castSucc = 0; simp [hζr]⟩ :
        {r : Fin n // Fin.init ζ₁ r = 0}) = r' := Subtype.ext (by ext; simp)
      rw [hsub] at hr
      exact Fin.succ_injective _ hr
    · -- Surjectivity of fwd
      intro w hw
      rw [FlagWords, Finset.mem_filter] at hw
      let ζ : Exp (n + 1) := fun r =>
        if hγr : γ r = 0 then (if w ⟨r, hγr⟩ = 0 then 1 else 0) else 1
      have hζ_zo : IsZeroOne ζ := fun r => by
        dsimp only [ζ]; split_ifs <;> simp
      have hγ_le : ∀ r, γ r ≤ ζ r := fun r => by
        dsimp only [ζ]; split_ifs with h1 h2
        · omega
        · omega
        · rcases hγ r with h | h; exact absurd h h1; omega
      have hζ_last : ζ (Fin.last n) = 1 := by
        dsimp only [ζ]; split_ifs with hγl hwl
        · rfl
        · exfalso; apply hwl
          have hfb := hw.2.1 ⟨Fin.last n, hγl⟩
          simp only [Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, Nat.le_zero] at hfb
          exact Fin.ext hfb
        · rfl
      have hζ_nat : ζ ∈ natExpSet (n + 1) d₁ := by
        rw [mem_natExpSet]
        refine ⟨fun r => by rcases hζ_zo r with h | h <;> omega, ?_⟩
        have hdiff : ∀ r : Fin (n + 1), ζ r - γ r = if h : γ r = 0 then (if w ⟨r, h⟩ = 0 then 1 else 0) else 0 := by
          intro r; dsimp only [ζ]; split_ifs with h1 h2
          · omega
          · omega
          · rcases hγ r with h | h; exact absurd h h1; omega
        have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun r _ => hdiff r)
        rw [Finset.sum_sub_distrib] at hsum
        have hcnt0 : (∑ r : Fin (n + 1), if h : γ r = 0 then (if w ⟨r, h⟩ = 0 then (1 : ℤ) else 0) else 0) = (b 0 : ℤ) := by
          rw [← hw.2.2 0]
          have hbij : ∑ r : Fin (n + 1), (if h : γ r = 0 then (if w ⟨r, h⟩ = 0 then (1 : ℤ) else 0) else 0) =
              ∑ r ∈ Finset.univ.filter (fun r : {r : Fin (n + 1) // γ r = 0} => w r = 0), (1 : ℤ) := by
            rw [← Finset.sum_filter_of_ne (p := fun r : Fin (n + 1) => ∃ h : γ r = 0, w ⟨r, h⟩ = 0)]
            · refine Finset.sum_bij (fun r hr => ⟨r, (Finset.mem_filter.mp hr).2.1⟩) ?_ ?_ ?_ ?_
              · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; exact hr.2
              · intro r₁ _ r₂ _ e; exact congrArg Subtype.val e
              · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
                exact ⟨r.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨r.2, hr⟩⟩, rfl⟩
              · intro r hr
                rcases (Finset.mem_filter.mp hr).2 with ⟨h1, h2⟩
                rw [dif_pos h1, if_pos h2]
            · intro r _ hnz
              by_cases h1 : γ r = 0
              · rw [dif_pos h1] at hnz
                by_cases h2 : w ⟨r, h1⟩ = 0
                · exact ⟨h1, h2⟩
                · rw [if_neg h2] at hnz; exact absurd rfl hnz
              · rw [dif_neg h1] at hnz; exact absurd rfl hnz
          rw [hbij, Finset.sum_const, nsmul_eq_mul, mul_one]
        change totalSum ζ - totalSum γ = _ at hsum
        dsimp only [d₁]; omega
      let w' : {r : Fin n // Fin.init ζ r = 0} → Fin n := fun r' =>
        have hγr : γ r'.1.castSucc = 0 := by
          have := hγ_le r'.1.castSucc; have h0 : ζ r'.1.castSucc = 0 := r'.2
          rcases hγ r'.1.castSucc with h | h <;> omega
        have hne0 : w ⟨r'.1.castSucc, hγr⟩ ≠ 0 := by
          intro h0; have hz : ζ r'.1.castSucc = 0 := r'.2
          dsimp only [ζ] at hz; rw [dif_pos hγr, if_pos h0] at hz; omega
        (w ⟨r'.1.castSucc, hγr⟩).pred hne0
      have hw'_mem : w' ∈ FlagWords n (Fin.init ζ) b' := by
        rw [FlagWords, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_, ?_⟩
        · intro r'
          have hγr : γ r'.1.castSucc = 0 := by
            have := hγ_le r'.1.castSucc; have h0 : ζ r'.1.castSucc = 0 := r'.2
            rcases hγ r'.1.castSucc with h | h <;> omega
          have hfb := hw.2.1 ⟨r'.1.castSucc, hγr⟩
          have hne0 : w ⟨r'.1.castSucc, hγr⟩ ≠ 0 := by
            intro h0; have hz : ζ r'.1.castSucc = 0 := r'.2
            dsimp only [ζ] at hz; rw [dif_pos hγr, if_pos h0] at hz; omega
          have hpos : 0 < (w ⟨r'.1.castSucc, hγr⟩).val := Nat.pos_of_ne_zero (fun h => hne0 (Fin.ext h))
          dsimp only [w']; simp only [Fin.val_pred, Fin.val_castSucc] at hfb ⊢; omega
        · intro j
          change _ = b j.succ
          rw [← hw.2.2 j.succ]
          refine Finset.card_bij (fun r' _ => ⟨r'.1.castSucc, by
            have := hγ_le r'.1.castSucc; have h0 : ζ r'.1.castSucc = 0 := r'.2
            rcases hγ r'.1.castSucc with h | h <;> omega⟩) ?_ ?_ ?_
          · intro r' hr'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, w'] at hr' ⊢
            have := congrArg Fin.succ hr'
            simpa [Fin.succ_pred] using this
          · intro r₁ _ r₂ _ e
            apply Subtype.ext; exact Fin.castSucc_injective _ (congrArg Subtype.val e)
          · intro r hr
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
            have hne0 : w r ≠ 0 := by rw [hr]; exact Fin.succ_ne_zero j
            have hζ0 : ζ r.1 = 0 := by dsimp only [ζ]; rw [dif_pos r.2, if_neg hne0]
            have hne_last : r.1 ≠ Fin.last n := fun e => by rw [e, hζ_last] at hζ0; omega
            refine ⟨⟨r.1.castPred hne_last, by
              change ζ (r.1.castPred hne_last).castSucc = 0; simp [Fin.castSucc_castPred, hζ0]⟩, ?_,
              Subtype.ext (Fin.castSucc_castPred r.1 hne_last)⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, w']
            have hsub : (⟨(r.1.castPred hne_last).castSucc, by
              have := hγ_le (r.1.castPred hne_last).castSucc
              have h0 : ζ (r.1.castPred hne_last).castSucc = 0 := by simp [Fin.castSucc_castPred, hζ0]
              rcases hγ _ with h | h <;> omega⟩ : {r : Fin (n + 1) // γ r = 0}) = r :=
              Subtype.ext (Fin.castSucc_castPred r.1 hne_last)
            simp only [hsub, hr, Fin.pred_succ]
      refine ⟨⟨ζ, w'⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨hζ_nat, hζ_zo, hζ_last, hγ_le⟩, hw'_mem⟩, ?_⟩
      funext r
      dsimp only [fwd]
      by_cases h0 : ζ r.1 = 0
      · have hne_last : r.1 ≠ Fin.last n := fun e => by rw [e, hζ_last] at h0; omega
        rw [dif_pos h0, dif_neg hne_last]
        dsimp only [w']
        have hsub : (⟨(r.1.castPred hne_last).castSucc, by
          have := hγ_le (r.1.castPred hne_last).castSucc
          have h0' : ζ (r.1.castPred hne_last).castSucc = 0 := by simp [Fin.castSucc_castPred, h0]
          rcases hγ _ with h | h <;> omega⟩ : {r : Fin (n + 1) // γ r = 0}) = r :=
          Subtype.ext (Fin.castSucc_castPred r.1 hne_last)
        simp only [hsub, Fin.succ_pred]
      · rw [dif_neg h0]
        dsimp only [ζ] at h0; rw [dif_pos r.2] at h0
        by_contra hne0
        have hne' : w ⟨r.1, r.2⟩ ≠ 0 := fun e => hne0 e.symm
        rw [if_neg hne'] at h0; exact h0 rfl
    · -- Exponent identity: C(b 0, 2) + crossInv γ ζ + (C(zeroCard (init ζ), 2) - wordInv w') = C(zeroCard γ, 2) - wordInv (fwd (ζ, w'))!
      rintro ⟨ζ, w'⟩ hp
      rw [Finset.mem_sigma] at hp; dsimp only at hp
      rcases hp with ⟨hζ, hw'⟩
      rw [Finset.mem_filter] at hζ
      rcases hζ with ⟨hζ_nat, hζ_zo, hζ_last, hγ_le⟩
      rw [← pow_add]
      congr 1
      set w := fwd ⟨ζ, w'⟩
      set k := b 0
      set m := zeroCard (Fin.init ζ)
      -- Show zeroCard γ = k + m!
      have hcard_R : (Finset.univ.filter fun r : Fin (n + 1) => ζ r = 0).card = m := by
        unfold m zeroCard
        refine Finset.card_bij (fun r hr => r.castPred (by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          intro e; rw [e, hζ_last] at hr; omega)) ?_ ?_ ?_
        · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
          change ζ (r.castPred _).castSucc = 0; simp [Fin.castSucc_castPred, hr]
        · intro r₁ _ r₂ _ e; exact Fin.ext (by have := congrArg Fin.val e; simpa [Fin.coe_castPred] using this)
        · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact ⟨j.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, by ext; simp⟩
      have hcard_U : (Finset.univ.filter fun r : Fin (n + 1) => γ r = 0 ∧ ζ r = 1).card = k := by
        have hdiff : ∀ r : Fin (n + 1), ζ r - γ r = if γ r = 0 ∧ ζ r = 1 then 1 else 0 := by
          intro r; have hle := hγ_le r
          rcases hγ r with h1 | h1 <;> rcases hζ_zo r with h2 | h2 <;> simp [h1, h2] at hle ⊢
        have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun r _ => hdiff r)
        rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
        have hζ_tot := (mem_natExpSet.mp hζ_nat).2
        have : ((Finset.univ.filter fun r : Fin (n + 1) => γ r = 0 ∧ ζ r = 1).card : ℤ) = (k : ℤ) := by
          unfold totalSum at hζ_tot hγ_tot_nn; dsimp only [d₁, k] at hζ_tot ⊢; unfold totalSum at hζ_tot; omega
        exact Nat.cast_injective (R := ℤ) this
      have hzero_eq : zeroCard γ = k + m := by
        rw [← hcard_U, ← hcard_R, zeroCard]
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext r; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro h0; rcases hζ_zo r with h | h
            · exact Or.inr h
            · exact Or.inl ⟨h0, h⟩
          · rintro (⟨h0, _⟩ | h0)
            · exact h0
            · have := hγ_le r; rcases hγ r with h | h <;> omega
        · rw [Finset.disjoint_left]; intro r h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
      -- Compute wordInv w + crossInv γ ζ = wordInv w' + k * m!
      -- Split inversions of w into (R × R) and (R × U):
      set InvW := Finset.univ.filter fun p : {r : Fin (n + 1) // γ r = 0} × {r : Fin (n + 1) // γ r = 0} =>
        p.1.1 < p.2.1 ∧ w p.2 < w p.1
      set InvRR := InvW.filter fun p => ζ p.1.1 = 0 ∧ ζ p.2.1 = 0
      set InvRU := InvW.filter fun p => ζ p.1.1 = 0 ∧ ζ p.2.1 = 1
      have hInv_split : InvW = InvRR ∪ InvRU := by
        ext p; simp only [InvRR, InvRU, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hp
          have hwp : w p.2 < w p.1 := (Finset.mem_filter.mp hp).2.2
          have h1 : ζ p.1.1 = 0 := by
            by_contra hne
            have hw1 : w p.1 = 0 := by dsimp only [w, fwd]; rw [dif_neg hne]
            rw [hw1] at hwp; exact not_lt_of_ge (Fin.zero_le _) hwp
          rcases hζ_zo p.2.1 with h2 | h2
          · exact Or.inl ⟨hp, h1, h2⟩
          · exact Or.inr ⟨hp, h1, h2⟩
        · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
      have hInv_disj : Disjoint InvRR InvRU := by
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [InvRR, InvRU, Finset.mem_filter] at h1 h2; omega
      have hRR_eq : InvRR.card = wordInv w' := by
        unfold wordInv
        refine Finset.card_bij (fun p hp =>
          (⟨p.1.1.castPred (by
              simp only [InvRR, Finset.mem_filter] at hp
              intro e; rw [e, hζ_last] at hp; omega), by
              simp only [InvRR, Finset.mem_filter] at hp
              change ζ (p.1.1.castPred _).castSucc = 0; simp [Fin.castSucc_castPred, hp.2.1]⟩,
           ⟨p.2.1.castPred (by
              simp only [InvRR, Finset.mem_filter] at hp
              intro e; rw [e, hζ_last] at hp; omega), by
              simp only [InvRR, Finset.mem_filter] at hp
              change ζ (p.2.1.castPred _).castSucc = 0; simp [Fin.castSucc_castPred, hp.2.2]⟩)) ?_ ?_ ?_
        · intro p hp
          simp only [InvRR, InvW, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          rcases hp with ⟨⟨hlt, hwp⟩, h1, h2⟩
          have hne1 : p.1.1 ≠ Fin.last n := fun e => by rw [e, hζ_last] at h1; omega
          have hne2 : p.2.1 ≠ Fin.last n := fun e => by rw [e, hζ_last] at h2; omega
          dsimp only [w, fwd] at hwp
          rw [dif_pos h1, dif_neg hne1, dif_pos h2, dif_neg hne2] at hwp
          refine ⟨?_, Fin.succ_lt_succ_iff.mp hwp⟩
          change (p.1.1.castPred hne1).val < (p.2.1.castPred hne2).val
          simp only [Fin.coe_castPred]; exact hlt
        · intro p₁ _ p₂ _ heq
          have h1 := congrArg (fun x : {r : Fin n // Fin.init ζ r = 0} × {r : Fin n // Fin.init ζ r = 0} => x.1.1.val) heq
          have h2 := congrArg (fun x : {r : Fin n // Fin.init ζ r = 0} × {r : Fin n // Fin.init ζ r = 0} => x.2.1.val) heq
          simp only [Fin.coe_castPred] at h1 h2
          exact Prod.ext (Subtype.ext (Fin.ext h1)) (Subtype.ext (Fin.ext h2))
        · intro q hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
          have hγ1 : γ q.1.1.castSucc = 0 := by
            have := hγ_le q.1.1.castSucc; have h0 : ζ q.1.1.castSucc = 0 := q.1.2
            rcases hγ _ with h | h <;> omega
          have hγ2 : γ q.2.1.castSucc = 0 := by
            have := hγ_le q.2.1.castSucc; have h0 : ζ q.2.1.castSucc = 0 := q.2.2
            rcases hγ _ with h | h <;> omega
          refine ⟨(⟨q.1.1.castSucc, hγ1⟩, ⟨q.2.1.castSucc, hγ2⟩), ?_, ?_⟩
          · simp only [InvRR, InvW, Finset.mem_filter, Finset.mem_univ, true_and]
            have h1 : ζ q.1.1.castSucc = 0 := q.1.2
            have h2 : ζ q.2.1.castSucc = 0 := q.2.2
            refine ⟨⟨Fin.castSucc_lt_castSucc_iff.mpr hq.1, ?_⟩, h1, h2⟩
            dsimp only [w, fwd]
            rw [dif_pos h1, dif_neg (Fin.castSucc_ne_last q.1.1),
              dif_pos h2, dif_neg (Fin.castSucc_ne_last q.2.1)]
            have hs1 : (⟨q.1.1.castSucc.castPred (Fin.castSucc_ne_last q.1.1),
              by change ζ (q.1.1.castSucc.castPred _).castSucc = 0; simp [h1]⟩ :
              {r : Fin n // Fin.init ζ r = 0}) = q.1 := Subtype.ext (by ext; simp)
            have hs2 : (⟨q.2.1.castSucc.castPred (Fin.castSucc_ne_last q.2.1),
              by change ζ (q.2.1.castSucc.castPred _).castSucc = 0; simp [h2]⟩ :
              {r : Fin n // Fin.init ζ r = 0}) = q.2 := Subtype.ext (by ext; simp)
            rw [hs1, hs2]; exact Fin.succ_lt_succ_iff.mpr hq.2
          · exact Prod.ext (Subtype.ext (by ext; simp))
              (Subtype.ext (by ext; simp))
      have hRU_plus_cross : InvRU.card + crossInv γ ζ = k * m := by
        set Uset := Finset.univ.filter fun r : Fin (n + 1) => γ r = 0 ∧ ζ r = 1
        set Rset := Finset.univ.filter fun r : Fin (n + 1) => ζ r = 0
        have hkm : (Uset ×ˢ Rset).card = k * m := by
          rw [Finset.card_product, hcard_U, hcard_R]
        rw [← hkm]
        set A := (Uset ×ˢ Rset).filter (fun p => p.2 < p.1)
        set B := (Uset ×ˢ Rset).filter (fun p => p.1 < p.2)
        have hA_eq : InvRU.card = A.card := by
          refine Finset.card_bij (fun p _ => (p.2.1, p.1.1)) ?_ ?_ ?_
          · intro p hp
            simp only [InvRU, InvW, A, Uset, Rset, Finset.mem_filter, Finset.mem_product,
              Finset.mem_univ, true_and] at hp ⊢
            exact ⟨⟨⟨p.2.2, hp.2.2⟩, hp.2.1⟩, hp.1.1⟩
          · intro p₁ _ p₂ _ heq
            exact Prod.ext (Subtype.ext (Prod.mk.inj heq).2) (Subtype.ext (Prod.mk.inj heq).1)
          · intro q hq
            simp only [A, Uset, Rset, Finset.mem_filter, Finset.mem_product,
              Finset.mem_univ, true_and] at hq
            rcases hq with ⟨⟨⟨hγu, hζu⟩, hζr⟩, hlt⟩
            have hγr : γ q.2 = 0 := by have := hγ_le q.2; rcases hγ q.2 with h | h <;> omega
            refine ⟨(⟨q.2, hγr⟩, ⟨q.1, hγu⟩), ?_, rfl⟩
            simp only [InvRU, InvW, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨⟨hlt, ?_⟩, hζr, hζu⟩
            have hne_last : q.2 ≠ Fin.last n := fun e => by rw [e, hζ_last] at hζr; omega
            dsimp only [w, fwd]
            rw [dif_pos hζr, dif_neg hne_last, dif_neg (by omega : ζ q.1 ≠ 0)]
            exact Fin.succ_pos _
        have hB_eq : crossInv γ ζ = B.card := by
          unfold crossInv
          congr 1; ext p
          simp only [B, Uset, Rset, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
          tauto
        have hAB_disj : Disjoint A B := by
          rw [Finset.disjoint_left]; intro p h1 h2
          simp only [A, B, Finset.mem_filter] at h1 h2
          exact not_lt_of_gt h1.2 h2.2
        have hAB_union : A ∪ B = Uset ×ˢ Rset := by
          ext p; simp only [A, B, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro hp
            have hne : p.1 ≠ p.2 := by
              intro e
              simp only [Uset, Rset, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
              rw [e] at hp; omega
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact Or.inr ⟨hp, hlt⟩
            · exact Or.inl ⟨hp, hgt⟩
        rw [hA_eq, hB_eq, ← Finset.card_union_of_disjoint hAB_disj, hAB_union]
      have hInvW_card : wordInv w = InvRR.card + InvRU.card := by
        change InvW.card = _
        rw [hInv_split, Finset.card_union_of_disjoint hInv_disj]
      have hchoose_add : (k + m).choose 2 = k.choose 2 + m.choose 2 + k * m := by
        clear hRU_plus_cross hInvW_card hzero_eq hcard_U hcard_R
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [Nat.succ_add, Nat.choose_succ_succ, Nat.choose_succ_succ, Nat.choose_one_right,
            Nat.choose_one_right, ihk]
          ring
      have hle_w' := wordInv_le_choose w'
      have hle_w := wordInv_le_choose w
      rw [hzero_eq, hchoose_add, hInvW_card, hRR_eq] at hle_w ⊢
      dsimp only [k, m] at hRU_plus_cross hle_w' hle_w ⊢
      omega

/-!
### Elementary symmetric polynomials, `h-e` cancellation, reproducing kernel, and the `nu n` bridge
-/

def indExp {n : ℕ} (S : Finset (Fin n)) : Exp n := fun r => if r ∈ S then 1 else 0

def ePoly (n k : ℕ) : LP n :=
  ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, lpMonom (indExp S)

lemma hPoly_ePoly_cancel (n p : ℕ) :
    ∑ s ∈ Finset.range (p + 1), (-1 : ℤ) ^ (p - s) • (hPoly n s * ePoly n (p - s)) =
      if p = 0 then 1 else 0 := by
  apply lp_ext; intro e
  rw [lpCoeff_finset_sum]
  have hterm : ∀ s ∈ Finset.range (p + 1),
      lpCoeff ((-1 : ℤ) ^ (p - s) • (hPoly n s * ePoly n (p - s))) e =
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (p - s),
          if (∀ r, 0 ≤ e r) ∧ totalSum e = (p : ℤ) ∧ S ⊆ Finset.univ.filter (fun r : Fin n => 0 < e r)
          then (-1 : ℤ) ^ S.card else 0 := by
    intro s hs
    rw [Finset.mem_range] at hs
    rw [lpCoeff_smul, ePoly, Finset.mul_sum, lpCoeff_finset_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [Finset.mem_powersetCard] at hS
    rw [mul_comm (hPoly n s), lpMonom_mul_coeff, lpCoeff_hPoly]
    have htot_ind : totalSum (indExp S) = (S.card : ℤ) := by
      unfold totalSum indExp
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul, mul_one]
    have htot_sub : totalSum (e - indExp S) = totalSum e - (S.card : ℤ) := by
      unfold totalSum; simp only [Pi.sub_apply, Finset.sum_sub_distrib]
      exact congrArg (totalSum e - ·) htot_ind
    have hiff : ((∀ r, 0 ≤ (e - indExp S) r) ∧ totalSum (e - indExp S) = (s : ℤ)) ↔
        ((∀ r, 0 ≤ e r) ∧ totalSum e = (p : ℤ) ∧ S ⊆ Finset.univ.filter (fun r : Fin n => 0 < e r)) := by
      rw [htot_sub, hS.2]
      constructor
      · rintro ⟨hnn, htot⟩
        refine ⟨fun r => ?_, by omega, fun r hr => ?_⟩
        · have := hnn r; simp only [Pi.sub_apply, indExp] at this; split_ifs at this <;> omega
        · have := hnn r; simp only [Pi.sub_apply, indExp, hr, ↓reduceIte] at this
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, by omega⟩
      · rintro ⟨hnn, htot, hsub⟩
        refine ⟨fun r => ?_, by omega⟩
        simp only [Pi.sub_apply, indExp]
        split_ifs with hr
        · have := (Finset.mem_filter.mp (hsub hr)).2; omega
        · have := hnn r; omega
    by_cases hc : (∀ r, 0 ≤ e r) ∧ totalSum e = (p : ℤ) ∧ S ⊆ Finset.univ.filter (fun r : Fin n => 0 < e r)
    · rw [if_pos (hiff.mpr hc), if_pos hc, mul_one, hS.2]
    · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc, mul_zero]
  rw [Finset.sum_congr rfl hterm]
  set supp := Finset.univ.filter (fun r : Fin n => 0 < e r)
  by_cases hvalid : (∀ r, 0 ≤ e r) ∧ totalSum e = (p : ℤ)
  · -- Reindex double sum over (s ∈ range (p + 1), S ∈ powersetCard (p - s) with S ⊆ supp) = S ∈ supp.powerset!
    have hsupp_le : supp.card ≤ p := by
      have hle : (supp.card : ℤ) ≤ ∑ r ∈ supp, e r := by
        have : (supp.card : ℤ) = ∑ _r ∈ supp, (1 : ℤ) := by simp
        rw [this]; exact Finset.sum_le_sum fun r hr => by have := (Finset.mem_filter.mp hr).2; omega
      have hle2 : ∑ r ∈ supp, e r ≤ totalSum e :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ supp) (fun r _ _ => hvalid.1 r)
      omega
    have hsum_eq : ∑ s ∈ Finset.range (p + 1),
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (p - s),
          (if (∀ r, 0 ≤ e r) ∧ totalSum e = (p : ℤ) ∧ S ⊆ supp then (-1 : ℤ) ^ S.card else 0) =
      ∑ S ∈ supp.powerset, (-1 : ℤ) ^ S.card := by
      have hinner : ∀ s ∈ Finset.range (p + 1),
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (p - s),
            (if (∀ r, 0 ≤ e r) ∧ totalSum e = (p : ℤ) ∧ S ⊆ supp then (-1 : ℤ) ^ S.card else 0) =
          ∑ S ∈ supp.powersetCard (p - s), (-1 : ℤ) ^ S.card := by
        intro s _
        rw [← Finset.sum_subset (Finset.powersetCard_mono (Finset.subset_univ supp))]
        · refine Finset.sum_congr rfl fun S hS => ?_
          rw [Finset.mem_powersetCard] at hS; rw [if_pos ⟨hvalid.1, hvalid.2, hS.1⟩]
        · intro S hS hnot
          rw [Finset.mem_powersetCard] at hS hnot
          rw [if_neg]; rintro ⟨_, _, hsub⟩; exact hnot ⟨hsub, hS.2⟩
      rw [Finset.sum_congr rfl hinner]
      rw [← Finset.sum_sigma (f := fun x : (s : ℕ) × Finset (Fin n) => (-1 : ℤ) ^ x.2.card)]
      refine Finset.sum_bij (fun x _ => x.2) ?_ ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_sigma, Finset.mem_powersetCard] at hx
        exact Finset.mem_powerset.mpr hx.2.1
      · intro x₁ hx₁ x₂ hx₂ heq
        rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_powersetCard] at hx₁ hx₂
        have hcard : x₁.2.card = x₂.2.card := congrArg Finset.card heq
        have hs : x₁.1 = x₂.1 := by omega
        exact Sigma.ext hs (by simpa [hs] using heq)
      · intro S hS
        rw [Finset.mem_powerset] at hS
        have hSle : S.card ≤ p := le_trans (Finset.card_le_card hS) hsupp_le
        refine ⟨⟨p - S.card, S⟩, ?_, rfl⟩
        rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_powersetCard]
        dsimp only
        exact ⟨by omega, hS, by omega⟩
      · intro _ _; rfl
    rw [hsum_eq, Finset.sum_powerset_neg_one_pow_card]
    by_cases hp0 : p = 0
    · subst hp0
      have hsupp0 : supp = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hsupp_le)
      have he0 : e = 0 := by
        ext r; have h1 := hvalid.1 r
        have hnot : r ∉ supp := hsupp0 ▸ Finset.notMem_empty r
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
        simp only [Pi.zero_apply]; omega
      rw [if_pos hsupp0, if_pos rfl, he0]
      change (1 : ℤ) = lpCoeff (AddMonoidAlgebra.single (0 : Exp n) 1) 0
      simp [lpCoeff_single]
    · rw [if_neg hp0, lpCoeff_zero, if_neg]
      intro hemp
      have he0 : e = 0 := by
        ext r; have h1 := hvalid.1 r
        have hnot : r ∉ supp := hemp ▸ Finset.notMem_empty r
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
        simp only [Pi.zero_apply]; omega
      have := hvalid.2; rw [he0, totalSum_zero] at this; omega
  · have hL : ∑ s ∈ Finset.range (p + 1),
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (p - s),
          (if (∀ r, 0 ≤ e r) ∧ totalSum e = (p : ℤ) ∧ S ⊆ supp then (-1 : ℤ) ^ S.card else 0) = 0 := by
      refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun S _ => ?_
      rw [if_neg]; rintro ⟨h1, h2, _⟩; exact hvalid ⟨h1, h2⟩
    rw [hL]
    split_ifs with hp0
    · subst hp0
      change (0 : ℤ) = lpCoeff (AddMonoidAlgebra.single (0 : Exp n) 1) e
      rw [lpCoeff_single, if_neg]
      intro h0; subst h0; exact hvalid ⟨fun _ => le_rfl, totalSum_zero⟩
    · simp [lpCoeff_zero]

lemma hPoly_succ (n k : ℕ) :
    hPoly (n + 1) k = ∑ r ∈ Finset.range (k + 1), lpX (Fin.last n) ^ r * liftLP (hPoly n (k - r)) := by
  apply lp_ext; intro e
  rw [lpCoeff_hPoly, lpCoeff_finset_sum]
  have hpow : ∀ r : ℕ, lpX (Fin.last n) ^ r = lpMonom ((r : ℤ) • unitExp (Fin.last n)) := by
    intro r; induction r with
    | zero => simp [lpMonom_zero]
    | succ r ih => rw [pow_succ, ih, lpX, lpMonom_mul]; congr 1; ext j; simp; ring
  have hterm : ∀ r ∈ Finset.range (k + 1),
      lpCoeff (lpX (Fin.last n) ^ r * liftLP (hPoly n (k - r))) e =
        if e (Fin.last n) = (r : ℤ) ∧ (∀ j : Fin n, 0 ≤ e j.castSucc) ∧
            totalSum (Fin.init e) = ((k - r : ℕ) : ℤ)
        then (1 : ℤ) else 0 := by
    intro r _
    rw [hpow r, lpMonom_mul_coeff, liftLP_coeff, lpCoeff_hPoly]
    have hlast : (e - (r : ℤ) • unitExp (Fin.last n)) (Fin.last n) = e (Fin.last n) - (r : ℤ) := by
      simp [unitExp]
    have hinit : Fin.init (e - (r : ℤ) • unitExp (Fin.last n)) = Fin.init e := by
      ext j; simp [Fin.init, unitExp, Fin.castSucc_ne_last]
    rw [hlast, hinit]
    by_cases hcond : e (Fin.last n) = (r : ℤ) ∧ (∀ j : Fin n, 0 ≤ e j.castSucc) ∧
        totalSum (Fin.init e) = ((k - r : ℕ) : ℤ)
    · rw [if_pos (by omega), if_pos ⟨hcond.2.1, hcond.2.2⟩, if_pos hcond]
    · rw [if_neg hcond]
      by_cases hl : e (Fin.last n) - (r : ℤ) = 0
      · rw [if_pos hl, if_neg]; rintro ⟨h1, h2⟩; exact hcond ⟨by omega, h1, h2⟩
      · rw [if_neg hl]
  rw [Finset.sum_congr rfl hterm]
  by_cases hc : (∀ j : Fin (n + 1), 0 ≤ e j) ∧ totalSum e = (k : ℤ)
  · rw [if_pos hc]
    set r₀ := (e (Fin.last n)).toNat
    have hr₀_eq : e (Fin.last n) = (r₀ : ℤ) := by have := hc.1 (Fin.last n); omega
    have htot_split : totalSum (Fin.init e) + e (Fin.last n) = totalSum e := by
      unfold totalSum; rw [Fin.sum_univ_castSucc]; rfl
    have hinit_nn : 0 ≤ totalSum (Fin.init e) := Finset.sum_nonneg fun j _ => hc.1 j.castSucc
    have hr₀_le : r₀ ≤ k := by omega
    rw [Finset.sum_eq_single r₀]
    · rw [if_pos ⟨hr₀_eq, fun j => hc.1 j.castSucc, by omega⟩]
    · intro r _ hne; rw [if_neg]; rintro ⟨h1, _, _⟩; exact hne (by omega)
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [if_neg hc]
    symm
    refine Finset.sum_eq_zero fun r hr => ?_
    rw [Finset.mem_range] at hr
    rw [if_neg]; rintro ⟨h1, h2, h3⟩; apply hc
    refine ⟨fun j => Fin.lastCases (motive := fun j => 0 ≤ e j) (by omega) h2 j, ?_⟩
    unfold totalSum; rw [Fin.sum_univ_castSucc]; change totalSum (Fin.init e) + e (Fin.last n) = _; omega

lemma hPoly_succ_ePoly_cancel (n m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - k) • (hPoly (n + 1) k * liftLP (ePoly n (m - k))) =
      lpX (Fin.last n) ^ m := by
  have h1 : ∀ k ∈ Finset.range (m + 1),
      (-1 : ℤ) ^ (m - k) • (hPoly (n + 1) k * liftLP (ePoly n (m - k))) =
        ∑ r ∈ Finset.range (k + 1),
          lpX (Fin.last n) ^ r * liftLP ((-1 : ℤ) ^ (m - k) • (hPoly n (k - r) * ePoly n (m - k))) := by
    intro k _
    rw [hPoly_succ, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_smul, map_mul, mul_smul_comm, mul_assoc]
  rw [Finset.sum_congr rfl h1]
  rw [← Finset.sum_sigma (f := fun x : (k : ℕ) × ℕ =>
    lpX (Fin.last n) ^ x.2 * liftLP ((-1 : ℤ) ^ (m - x.1) • (hPoly n (x.1 - x.2) * ePoly n (m - x.1))))]
  have hswap : ∑ x ∈ (Finset.range (m + 1)).sigma (fun k => Finset.range (k + 1)),
      lpX (Fin.last n) ^ x.2 * liftLP ((-1 : ℤ) ^ (m - x.1) • (hPoly n (x.1 - x.2) * ePoly n (m - x.1))) =
    ∑ r ∈ Finset.range (m + 1),
      lpX (Fin.last n) ^ r * liftLP (∑ s ∈ Finset.range (m - r + 1),
        (-1 : ℤ) ^ (m - r - s) • (hPoly n s * ePoly n (m - r - s))) := by
    simp_rw [map_sum, Finset.mul_sum]
    rw [← Finset.sum_sigma (f := fun y : (r : ℕ) × ℕ =>
      lpX (Fin.last n) ^ y.1 * liftLP ((-1 : ℤ) ^ (m - y.1 - y.2) • (hPoly n y.2 * ePoly n (m - y.1 - y.2))))]
    refine Finset.sum_bij (fun x _ => ⟨x.2, x.1 - x.2⟩) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hx ⊢
      dsimp only; omega
    · intro x₁ hx₁ x₂ hx₂ heq
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hx₁ hx₂
      have h1 := congrArg Sigma.fst heq; have h2 := congrArg Sigma.snd heq
      dsimp at h1 h2; exact Sigma.ext (by omega) (by simp [h1])
    · intro y hy
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hy
      refine ⟨⟨y.1 + y.2, y.1⟩, ?_, Sigma.ext rfl (by simp)⟩
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range]; dsimp only; omega
    · intro x hx
      rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hx
      have heq : m - x.2 - (x.1 - x.2) = m - x.1 := by omega
      simp [heq]
  rw [hswap]
  have hcancel : ∀ r ∈ Finset.range (m + 1),
      lpX (Fin.last n) ^ r * liftLP (∑ s ∈ Finset.range (m - r + 1),
        (-1 : ℤ) ^ (m - r - s) • (hPoly n s * ePoly n (m - r - s))) =
      if r = m then lpX (Fin.last n) ^ m else 0 := by
    intro r hr
    rw [Finset.mem_range] at hr
    rw [hPoly_ePoly_cancel]
    by_cases hrm : r = m
    · subst hrm; simp
    · rw [if_neg (by omega), if_neg hrm, map_zero, mul_zero]
  rw [Finset.sum_congr rfl hcancel, Finset.sum_ite_eq' (Finset.range (m + 1)) m,
    if_pos (Finset.mem_range.mpr (Nat.lt_succ_self m))]

lemma deltaLP_succ_head (n : ℕ) :
    deltaLP (n + 1) = (∏ j : Fin n, (1 - lpRatio 0 j.succ)) * shiftLP (deltaLP n) := by
  have hOm_split : omegaT (n + 1) = (∏ j : Fin n, omegaFac 0 j.succ) * shiftPS (omegaT n) := by
    unfold omegaT; rw [map_prod]
    have hdisj : Disjoint
        (Finset.univ.image (fun j : Fin n => ((0 : Fin (n + 1)), j.succ)))
        ((omegaPairs n).image (fun p => (p.1.succ, p.2.succ))) := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨j, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨q, _, heq⟩
      exact Fin.succ_ne_zero q.1 (congrArg Prod.fst heq)
    have hunion : omegaPairs (n + 1) =
        Finset.univ.image (fun j : Fin n => ((0 : Fin (n + 1)), j.succ)) ∪
        (omegaPairs n).image (fun p => (p.1.succ, p.2.succ)) := by
      ext ⟨p1, p2⟩
      simp only [omegaPairs, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hlt; refine Fin.cases ?_ ?_ p1 hlt
        · intro hlt; left; obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr (ne_of_gt hlt); exact ⟨j, Prod.ext rfl hj⟩
        · intro i hlt; right
          have h2ne : p2 ≠ 0 := fun h => by rw [h] at hlt; exact not_lt_of_ge (Nat.zero_le _) hlt
          obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr h2ne
          refine ⟨(i, j), ?_, Prod.ext rfl hj⟩; rw [← hj] at hlt; exact Fin.succ_lt_succ_iff.mp hlt
      · rintro (⟨j, heq⟩ | ⟨q, hq, heq⟩)
        · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact Fin.succ_pos j
        · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact Fin.succ_lt_succ_iff.mpr hq
    rw [hunion, Finset.prod_union hdisj]; congr 1
    · rw [Finset.prod_image]; intro j₁ _ j₂ _ heq; exact Fin.succ_injective _ (congrArg Prod.snd heq)
    · rw [Finset.prod_image]
      · exact Finset.prod_congr rfl fun p _ => (shiftPS_omegaFac p.1 p.2).symm
      · intro p₁ _ p₂ _ heq
        exact Prod.ext (Fin.succ_injective _ (congrArg Prod.fst heq)) (Fin.succ_injective _ (congrArg Prod.snd heq))
  have h := congrArg PowerSeries.constantCoeff hOm_split
  rw [omegaT_constantCoeff, map_mul, map_prod] at h
  have hshift : PowerSeries.constantCoeff (shiftPS (omegaT n)) = shiftLP (deltaLP n) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← omegaT_constantCoeff,
      ← PowerSeries.coeff_zero_eq_constantCoeff]
    simp [shiftPS]
  rw [hshift] at h
  rw [h]; congr 1; exact Finset.prod_congr rfl fun j _ => by simp [omegaFac]

lemma prod_one_sub_ratio_head (n : ℕ) :
    ∏ j : Fin n, (1 - lpRatio (0 : Fin (n + 1)) j.succ) =
      ∑ S : Finset (Fin n), (-1 : ℤ) ^ S.card • lpMonom (Fin.cons (S.card : ℤ) (-indExp S)) := by
  have h : ∀ U : Finset (Fin n),
      ∏ j ∈ U, (1 - lpRatio (0 : Fin (n + 1)) j.succ) =
        ∑ S ∈ U.powerset, (-1 : ℤ) ^ S.card • lpMonom (Fin.cons (S.card : ℤ) (-indExp S)) := by
    intro U; induction U using Finset.cons_induction with
    | empty =>
      rw [Finset.prod_empty, Finset.powerset_empty, Finset.sum_singleton]
      simp only [Finset.card_empty, pow_zero, one_smul, Nat.cast_zero]
      rw [← lpMonom_zero]; congr 1; ext r; refine Fin.cases ?_ ?_ r <;> simp [indExp]
    | cons j U hj ih =>
      rw [Finset.prod_cons, ih, sub_mul, one_mul, Finset.mul_sum]
      have hpow_cons : (U.cons j hj).powerset = U.powerset ∪ U.powerset.image (insert j) := by
        rw [Finset.cons_eq_insert, Finset.powerset_insert]
      have hpow_disj : Disjoint U.powerset (U.powerset.image (insert j)) := by
        rw [Finset.disjoint_left]; intro S hS1 hS2
        rcases Finset.mem_image.mp hS2 with ⟨T, _, rfl⟩
        exact hj (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self j T))
      rw [hpow_cons, Finset.sum_union hpow_disj]
      rw [Finset.sum_image (fun S₁ hS₁ S₂ hS₂ e => by
        have hnot1 : j ∉ S₁ := fun hm => hj (Finset.mem_powerset.mp hS₁ hm)
        have hnot2 : j ∉ S₂ := fun hm => hj (Finset.mem_powerset.mp hS₂ hm)
        ext x; by_cases hx : x = j
        · subst hx; simp [hnot1, hnot2]
        · have := congrArg (x ∈ ·) e; simpa [hx] using this)]
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1; refine Finset.sum_congr rfl fun S hS => ?_
      have hjS : j ∉ S := fun hm => hj (Finset.mem_powerset.mp hS hm)
      rw [Finset.card_insert_of_notMem hjS, pow_succ', neg_one_mul, neg_smul, mul_smul_comm, lpRatio, lpMonom_mul]
      congr 3
      ext r; refine Fin.cases ?_ ?_ r
      · simp [unitExp, (Fin.succ_ne_zero j).symm]; ring
      · intro k; simp only [Pi.add_apply, Pi.sub_apply, unitExp, Pi.single_apply, Fin.succ_ne_zero,
          Fin.succ_inj, Fin.cons_succ, Pi.neg_apply, indExp, Finset.mem_insert]
        by_cases hkj : k = j
        · subst hkj; simp [hjS]
        · simp [hkj]
  simpa using h Finset.univ

lemma pair0_succ_head (n : ℕ) (a b : Fin (n + 1) → ℕ) :
    pair0 (n + 1) (lpRevInv (n + 1) (lpMonom (natToExp a))) (lpMonom (natToExp b)) =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => b 0 + S.card = a (Fin.last n)),
        (-1 : ℤ) ^ S.card *
          pair0 n (lpRevInv n (lpMonom (natToExp (fun r => a r.castSucc + if r.rev ∈ S then 1 else 0))))
            (lpMonom (natToExp (fun j => b j.succ))) := by
  unfold pair0
  rw [deltaLP_succ_head, prod_one_sub_ratio_head]
  rw [Finset.sum_mul, Finset.mul_sum, lpCoeff_finset_sum]
  rw [← Finset.sum_filter_of_ne (p := fun S : Finset (Fin n) => b 0 + S.card = a (Fin.last n))]
  · refine Finset.sum_congr rfl fun S hS => ?_
    rw [Finset.mem_filter] at hS
    have hmul : lpRevInv (n + 1) (lpMonom (natToExp a)) * lpMonom (natToExp b) *
        ((-1 : ℤ) ^ S.card • lpMonom (Fin.cons (S.card : ℤ) (-indExp S)) * shiftLP (deltaLP n)) =
      (-1 : ℤ) ^ S.card • shiftLP
        (lpRevInv n (lpMonom (natToExp (fun r => a r.castSucc + if r.rev ∈ S then 1 else 0))) *
          lpMonom (natToExp (fun j => b j.succ)) * deltaLP n) := by
      rw [smul_mul_assoc, mul_smul_comm]
      congr 1
      have hrevM : ∀ {m : ℕ} (v : Exp m), lpRevInv m (lpMonom v) = lpMonom (revNegExp m v) :=
        fun v => lpRevInv_single _ v 1
      rw [hrevM, hrevM, map_mul, map_mul, ← mul_assoc, ← map_mul shiftLP]
      congr 1
      rw [lpMonom_mul, lpMonom_mul, lpMonom_mul, shiftLP_lpMonom]
      congr 1; ext r; refine Fin.cases ?_ ?_ r
      · simp only [Pi.add_apply, revNegExp_apply, natToExp, Fin.rev_zero, Fin.cons_zero]
        omega
      · intro j
        have hrev : j.succ.rev = j.rev.castSucc := by
          ext; simp [Fin.rev]
        simp only [Pi.add_apply, revNegExp_apply, natToExp, hrev, Fin.cons_succ, Pi.neg_apply,
          indExp, Fin.rev_rev, Nat.cast_add]
        by_cases hjS : j ∈ S
        · simp only [hjS, ↓reduceIte, Nat.cast_one]; ring
        · simp only [hjS, ↓reduceIte, Nat.cast_zero]; ring
    have hz0 : (0 : Exp (n + 1)) 0 = 0 := rfl
    rw [hmul, lpCoeff_smul, shiftLP_coeff, if_pos hz0]
    rfl
  · intro S _ hnz
    by_contra hne
    apply hnz
    rw [smul_mul_assoc, mul_smul_comm, lpCoeff_smul]
    have hzero : lpCoeff (lpRevInv (n + 1) (lpMonom (natToExp a)) * lpMonom (natToExp b) *
        (lpMonom (Fin.cons (S.card : ℤ) (-indExp S)) * shiftLP (deltaLP n))) 0 = 0 := by
      rw [lpMonom, lpRevInv_single]
      have hrearr : AddMonoidAlgebra.single (revNegExp (n + 1) (natToExp a)) 1 * lpMonom (natToExp b) *
          (lpMonom (Fin.cons (S.card : ℤ) (-indExp S)) * shiftLP (deltaLP n)) =
        lpMonom (revNegExp (n + 1) (natToExp a) + natToExp b + Fin.cons (S.card : ℤ) (-indExp S)) *
          shiftLP (deltaLP n) := by
        change lpMonom _ * lpMonom _ * (lpMonom _ * _) = _
        rw [← mul_assoc, lpMonom_mul, lpMonom_mul]
      rw [hrearr, lpMonom_mul_coeff, shiftLP_coeff, if_neg]
      simp only [Pi.sub_apply, Pi.zero_apply, Pi.add_apply, revNegExp_apply, natToExp, Fin.rev_zero,
        Fin.cons_zero]
      omega
    rw [hzero, mul_zero]

/-- Reproducing kernel for `Q_b`: for every `a` of degree `d`,
`sum_{|b|=d} pair0 (lpRevInv x^a) (x^b) * Q_b n b = x^a`. -/
theorem reproducing_kernel (n d : ℕ) (a : Fin n → ℕ) (ha : ∑ r : Fin n, a r = d) :
    ∑ b ∈ natDegSet n d,
      pair0 n (lpRevInv n (lpMonom (natToExp a))) (lpMonom (natToExp b)) • Q_b n b =
      lpMonom (natToExp a) := by
  induction n generalizing d with
  | zero =>
    have hd0 : d = 0 := by simp at ha; omega
    subst hd0
    have huniq : natDegSet 0 0 = {a} := by
      ext b; simp only [mem_natDegSet, Finset.mem_singleton]
      exact ⟨fun _ => funext fun r => r.elim0, fun _ => by simp⟩
    rw [huniq, Finset.sum_singleton]
    have ha0 : natToExp a = 0 := funext fun r => r.elim0
    have hdelta0 : deltaLP 0 = 1 := by unfold deltaLP omegaPairs; simp
    have hp0 : pair0 0 (lpRevInv 0 (lpMonom (natToExp a))) (lpMonom (natToExp a)) = 1 := by
      rw [ha0, lpMonom_zero, map_one, pair0, hdelta0, mul_one, mul_one]
      exact lpCoeff_single 0 0 1 |>.trans (by simp)
    rw [hp0, one_smul, ha0, lpMonom_zero]; rfl
  | succ n ih =>
    -- Split b ∈ natDegSet (n + 1) d into k = b 0 ∈ range (d + 1) and b' ∈ natDegSet n (d - k)
    have hsplit : ∑ b ∈ natDegSet (n + 1) d,
        pair0 (n + 1) (lpRevInv (n + 1) (lpMonom (natToExp a))) (lpMonom (natToExp b)) • Q_b (n + 1) b =
      ∑ k ∈ Finset.range (d + 1),
        hPoly (n + 1) k * liftLP (∑ b' ∈ natDegSet n (d - k),
          pair0 (n + 1) (lpRevInv (n + 1) (lpMonom (natToExp a))) (lpMonom (natToExp (Fin.cons k b'))) • Q_b n b') := by
      simp_rw [map_sum, Finset.mul_sum]
      rw [← Finset.sum_sigma (f := fun x : (k : ℕ) × (Fin n → ℕ) =>
        hPoly (n + 1) x.1 * liftLP
          (pair0 (n + 1) (lpRevInv (n + 1) (lpMonom (natToExp a))) (lpMonom (natToExp (Fin.cons x.1 x.2))) • Q_b n x.2))]
      refine (Finset.sum_bij (fun x _ => Fin.cons x.1 x.2) ?_ ?_ ?_ ?_).symm
      · intro x hx
        rw [Finset.mem_sigma, Finset.mem_range, mem_natDegSet] at hx
        rw [mem_natDegSet, Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; omega
      · intro x₁ _ x₂ _ heq
        have h1 : x₁.1 = x₂.1 := by simpa using congrFun heq 0
        have h2 : x₁.2 = x₂.2 := funext fun j => by simpa using congrFun heq j.succ
        exact Sigma.ext h1 (by simpa [h1] using h2)
      · intro b hb
        rw [mem_natDegSet, Fin.sum_univ_succ] at hb
        refine ⟨⟨b 0, fun j => b j.succ⟩, ?_, ?_⟩
        · rw [Finset.mem_sigma, Finset.mem_range, mem_natDegSet]; dsimp only; omega
        · ext r; refine Fin.cases ?_ ?_ r <;> simp
      · intro x _
        rw [map_smul, mul_smul_comm]
        rfl
    rw [hsplit]
    set aLast := a (Fin.last n)
    have haLast_le : aLast ≤ d := by
      have : a (Fin.last n) ≤ ∑ r : Fin (n + 1), a r :=
        Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
      omega
    have hinner : ∀ k ∈ Finset.range (d + 1),
        ∑ b' ∈ natDegSet n (d - k),
          pair0 (n + 1) (lpRevInv (n + 1) (lpMonom (natToExp a))) (lpMonom (natToExp (Fin.cons k b'))) • Q_b n b' =
        if k ≤ aLast then
          (-1 : ℤ) ^ (aLast - k) • (lpMonom (natToExp (Fin.init a)) * ePoly n (aLast - k))
        else 0 := by
      intro k hk
      rw [Finset.mem_range] at hk
      have hterm : ∀ b' ∈ natDegSet n (d - k),
          pair0 (n + 1) (lpRevInv (n + 1) (lpMonom (natToExp a))) (lpMonom (natToExp (Fin.cons k b'))) • Q_b n b' =
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => k + S.card = aLast),
          ((-1 : ℤ) ^ S.card *
            pair0 n (lpRevInv n (lpMonom (natToExp (fun r => a r.castSucc + if r.rev ∈ S then 1 else 0))))
              (lpMonom (natToExp b'))) • Q_b n b' := by
        intro b' _
        rw [pair0_succ_head, Finset.sum_smul]
        simp only [Fin.cons_zero, Fin.cons_succ]
        rfl
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      by_cases hka : k ≤ aLast
      · rw [if_pos hka]
        have hS_step : ∀ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => k + S.card = aLast),
            ∑ b' ∈ natDegSet n (d - k),
              ((-1 : ℤ) ^ S.card *
                pair0 n (lpRevInv n (lpMonom (natToExp (fun r => a r.castSucc + if r.rev ∈ S then 1 else 0))))
                  (lpMonom (natToExp b'))) • Q_b n b' =
            (-1 : ℤ) ^ (aLast - k) • (lpMonom (natToExp (Fin.init a)) * lpMonom (indExp (S.image Fin.rev))) := by
          intro S hS
          rw [Finset.mem_filter] at hS
          have hcard : S.card = aLast - k := by omega
          simp_rw [mul_smul, ← Finset.smul_sum]
          have hdeg : ∑ r : Fin n, (a r.castSucc + if r.rev ∈ S then 1 else 0) = d - k := by
            rw [Finset.sum_add_distrib]
            have hsum_a : ∑ r : Fin n, a r.castSucc = d - aLast := by
              rw [Fin.sum_univ_castSucc] at ha; omega
            have hsum_S : ∑ r : Fin n, (if r.rev ∈ S then 1 else 0) = S.card := by
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
              refine Finset.card_bij (fun r _ => r.rev) ?_ ?_ ?_
              · intro r hr; exact (Finset.mem_filter.mp hr).2
              · intro r₁ _ r₂ _ e; have := congrArg Fin.rev e; simpa using this
              · intro j hj; exact ⟨j.rev, by simp [hj], Fin.rev_rev j⟩
            omega
          rw [ih (d - k) _ hdeg, hcard, lpMonom_mul]
          congr 2; ext r
          simp only [natToExp, Pi.add_apply, Fin.init, indExp, Finset.mem_image]
          have hiff : (∃ x ∈ S, x.rev = r) ↔ r.rev ∈ S :=
            ⟨by rintro ⟨x, hx, rfl⟩; simpa using hx, fun h => ⟨r.rev, h, Fin.rev_rev r⟩⟩
          by_cases hr : r.rev ∈ S
          · rw [if_pos hr, if_pos (hiff.mpr hr)]; push_cast; ring
          · rw [if_neg hr, if_neg (fun h => hr (hiff.mp h))]; simp
        rw [Finset.sum_congr rfl hS_step, ← Finset.smul_sum, ← Finset.mul_sum]
        congr 2; unfold ePoly
        refine Finset.sum_bij (fun S _ => S.image Fin.rev) ?_ ?_ ?_ ?_
        · intro S hS
          rw [Finset.mem_filter] at hS
          rw [Finset.mem_powersetCard]
          refine ⟨Finset.subset_univ _, ?_⟩
          rw [Finset.card_image_of_injective _ (fun x y e => by have := congrArg Fin.rev e; simpa using this)]
          omega
        · intro S₁ _ S₂ _ heq
          ext x
          have := congrArg (x.rev ∈ ·) heq
          simp only [Finset.mem_image] at this
          have hiff : ∀ S : Finset (Fin n), (∃ a ∈ S, a.rev = x.rev) ↔ x ∈ S := fun S =>
            ⟨by rintro ⟨a, ha, e⟩; have : a = x := by have := congrArg Fin.rev e; simpa using this
                exact this ▸ ha,
             fun h => ⟨x, h, rfl⟩⟩
          rw [hiff S₁, hiff S₂] at this
          exact iff_of_eq this
        · intro T hT
          rw [Finset.mem_powersetCard] at hT
          refine ⟨T.image Fin.rev, ?_, ?_⟩
          · rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            rw [Finset.card_image_of_injective _ (fun x y e => by have := congrArg Fin.rev e; simpa using this)]
            omega
          · ext x; simp only [Finset.mem_image]
            exact ⟨by rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz,
              fun hx => ⟨x.rev, ⟨x, hx, rfl⟩, Fin.rev_rev x⟩⟩
        · intro _ _; rfl
      · rw [if_neg hka]
        refine Finset.sum_eq_zero fun S hS => ?_
        rw [Finset.mem_filter] at hS; omega
    have houter : ∑ k ∈ Finset.range (d + 1),
        hPoly (n + 1) k * liftLP (∑ b' ∈ natDegSet n (d - k),
          pair0 (n + 1) (lpRevInv (n + 1) (lpMonom (natToExp a))) (lpMonom (natToExp (Fin.cons k b'))) • Q_b n b') =
      liftLP (lpMonom (natToExp (Fin.init a))) *
        ∑ k ∈ Finset.range (aLast + 1),
          (-1 : ℤ) ^ (aLast - k) • (hPoly (n + 1) k * liftLP (ePoly n (aLast - k))) := by
      rw [Finset.mul_sum]
      rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ haLast_le))]
      · refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        rw [hinner k (Finset.mem_range.mpr (by omega)), if_pos (by omega),
          map_smul, map_mul, mul_smul_comm, mul_smul_comm]
        rw [← mul_assoc, mul_comm (hPoly (n + 1) k), mul_assoc]
      · intro k hk hnot
        rw [Finset.mem_range] at hk hnot
        rw [hinner k (Finset.mem_range.mpr hk), if_neg (by omega), map_zero, mul_zero]
    rw [houter, hPoly_succ_ePoly_cancel]
    have hpow : lpX (Fin.last n) ^ aLast = lpMonom ((aLast : ℤ) • unitExp (Fin.last n)) := by
      induction aLast with
      | zero => simp [lpMonom_zero]
      | succ r ihr => rw [pow_succ, ihr, lpX, lpMonom_mul]; congr 1; ext j; simp; ring
    rw [hpow, liftLP_lpMonom, lpMonom_mul]
    congr 1; ext r; refine Fin.lastCases ?_ ?_ r
    · simp [natToExp, unitExp, aLast]
    · intro j; simp [natToExp, Fin.init, unitExp, Fin.castSucc_ne_last]

/-!
### Counterexample diagram `nu n`, `mvCoeffT`, `IsAtomPositive` obstruction, and exact bridge
-/

def unitBox : SkewDiagram where
  rows := 1
  rows_pos := Nat.one_pos
  alpha := fun _ => 0
  beta := fun _ => 1
  alpha_anti := fun _ _ _ => le_rfl
  beta_anti := fun _ _ _ => le_rfl
  le := fun _ => by norm_num

def nu (n : ℕ) : List SkewDiagram := List.replicate n unitBox

lemma nu_getElem (n : ℕ) (c : Fin (nu n).length) : (nu n)[c] = unitBox := by
  exact List.getElem_replicate (h := c.isLt)

lemma nu_alpha (n : ℕ) (c : Fin (nu n).length) (r : Fin ((nu n)[c]).rows) : ((nu n)[c]).alpha r = 0 := by
  have h : ∀ (d : SkewDiagram), d = unitBox → ∀ (r : Fin d.rows), d.alpha r = 0 := by
    rintro d rfl _; rfl
  exact h _ (nu_getElem n c) r

lemma nu_beta (n : ℕ) (c : Fin (nu n).length) (r : Fin ((nu n)[c]).rows) : ((nu n)[c]).beta r = 1 := by
  have h : ∀ (d : SkewDiagram), d = unitBox → ∀ (r : Fin d.rows), d.beta r = 1 := by
    rintro d rfl _; rfl
  exact h _ (nu_getElem n c) r

lemma totalRows_nu (n : ℕ) : totalRows (nu n) = n := by
  unfold totalRows
  have hlen : (nu n).length = n := List.length_replicate
  have h1 : ∀ c : Fin (nu n).length, ((nu n)[c]).rows = 1 := fun c => by rw [nu_getElem]; rfl
  simp_rw [h1]
  simp [hlen]

/-- Extract the coefficient of `t^k` from an element of `(ℤ[t])[x_0, ..., x_{l-1}]`. -/
def mvCoeffT {l : ℕ} (k : ℕ) (f : MvPolynomial (Fin l) (Polynomial ℤ)) : MvPolynomial (Fin l) ℤ :=
  ∑ e ∈ f.support, MvPolynomial.monomial e ((MvPolynomial.coeff e f).coeff k)

lemma mvCoeffT_coeff {l : ℕ} (k : ℕ) (f : MvPolynomial (Fin l) (Polynomial ℤ)) (e : Fin l →₀ ℕ) :
    MvPolynomial.coeff e (mvCoeffT k f) = (MvPolynomial.coeff e f).coeff k := by
  unfold mvCoeffT
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  by_cases he : e ∈ f.support
  · rw [Finset.sum_eq_single e]
    · rw [if_pos rfl]
    · intro b _ hbe; rw [if_neg hbe]
    · intro h; exact absurd he h
  · rw [Finset.sum_eq_zero (fun b hb => if_neg (fun h : b = e => he (h ▸ hb)))]
    have h0 : MvPolynomial.coeff e f = 0 := MvPolynomial.notMem_support_iff.mp he
    rw [h0, Polynomial.coeff_zero]

lemma mvCoeffT_add {l : ℕ} (k : ℕ) (f g : MvPolynomial (Fin l) (Polynomial ℤ)) :
    mvCoeffT k (f + g) = mvCoeffT k f + mvCoeffT k g := by
  apply MvPolynomial.ext; intro e
  rw [mvCoeffT_coeff, MvPolynomial.coeff_add, MvPolynomial.coeff_add, mvCoeffT_coeff, mvCoeffT_coeff,
    Polynomial.coeff_add]

lemma mvCoeffT_sum {l : ℕ} {α : Type*} (k : ℕ) (s : Finset α)
    (f : α → MvPolynomial (Fin l) (Polynomial ℤ)) :
    mvCoeffT k (∑ x ∈ s, f x) = ∑ x ∈ s, mvCoeffT k (f x) := by
  induction s using Finset.cons_induction with
  | empty => apply MvPolynomial.ext; intro e; simp [mvCoeffT_coeff]
  | cons x s hx ih => rw [Finset.sum_cons, Finset.sum_cons, mvCoeffT_add, ih]

lemma mvCoeffT_C_mul_map_C {l : ℕ} (k : ℕ) (p : Polynomial ℤ) (g : MvPolynomial (Fin l) ℤ) :
    mvCoeffT k (MvPolynomial.C p * MvPolynomial.map Polynomial.C g) = p.coeff k • g := by
  apply MvPolynomial.ext; intro e
  rw [mvCoeffT_coeff, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, MvPolynomial.coeff_smul,
    smul_eq_mul, Polynomial.coeff_mul_C]

lemma pair0_add_right (n : ℕ) (f g₁ g₂ : LP n) :
    pair0 n f (g₁ + g₂) = pair0 n f g₁ + pair0 n f g₂ := by
  unfold pair0; rw [mul_add, add_mul, lpCoeff_add]

lemma pair0_smul_right (n : ℕ) (f : LP n) (c : ℤ) (g : LP n) :
    pair0 n f (c • g) = c * pair0 n f g := by
  unfold pair0; rw [mul_smul_comm, smul_mul_assoc, lpCoeff_smul]

lemma pair0_sum_right {n : ℕ} {α : Type*} (f : LP n) (s : Finset α) (g : α → LP n) :
    pair0 n f (∑ x ∈ s, g x) = ∑ x ∈ s, pair0 n f (g x) := by
  induction s using Finset.cons_induction with
  | empty => simp [pair0, lpCoeff_zero]
  | cons x s hx ih => rw [Finset.sum_cons, Finset.sum_cons, pair0_add_right, ih]

/-- Positivity obstruction: if `IsAtomPositive f`, then every Key-paired `t^k` coefficient is `≥ 0`. -/
lemma isAtomPositive_pair0_nonneg {l : ℕ} (a : Fin l → ℕ) (k : ℕ)
    {f : MvPolynomial (Fin l) (Polynomial ℤ)} (hf : IsAtomPositive f) :
    0 ≤ pair0 l (lpRevInv l (toLP l (demazureKey a))) (toLP l (mvCoeffT k f)) := by
  rcases hf with ⟨S, c, hc_nn, rfl⟩
  rw [mvCoeffT_sum, map_sum, pair0_sum_right]
  refine Finset.sum_nonneg fun μ hμ => ?_
  rw [mvCoeffT_C_mul_map_C, map_smul, pair0_smul_right, pair0_key_atom]
  split_ifs
  · rw [mul_one]; exact hc_nn μ hμ k
  · rw [mul_zero]

lemma cast_pair0_mvCoeffT {m n : ℕ} (h : m = n) (a : Fin n → ℕ) (k : ℕ)
    (f : MvPolynomial (Fin m) (Polynomial ℤ)) :
    pair0 m (lpRevInv m (toLP m (demazureKey (a ∘ finCongr h)))) (toLP m (mvCoeffT k f)) =
      pair0 n (lpRevInv n (toLP n (demazureKey a)))
        (toLP n (mvCoeffT k (MvPolynomial.rename (finCongr h) f))) := by
  subst h; simp

/-- Main bridge theorem connecting `flaggedLLT (nu n)` directly to `pairT n (C (toLP n (demazureKey a))) (C (lpMonom (-1)))`. -/
theorem pair0_mvCoeffT_flaggedLLT_nu (n : ℕ) (a : Fin n → ℕ) (ha : ∑ r : Fin n, a r = n)
    (k : ℕ) (hk : k ≤ n.choose 2) :
    pair0 (totalRows (nu n))
      (lpRevInv _ (toLP _ (demazureKey (a ∘ finCongr (totalRows_nu n)))))
      (toLP _ (mvCoeffT k (flaggedLLT (nu n)))) =
    PowerSeries.coeff (n.choose 2 - k)
      (pairT n (PowerSeries.C (toLP n (demazureKey a))) (PowerSeries.C (lpMonom (fun _ => -1)))) := by
  rw [cast_pair0_mvCoeffT (totalRows_nu n)]
  set e : Fin (totalRows (nu n)) ≃ Fin n := finCongr (totalRows_nu n)
  have he_val : ∀ x : Fin (totalRows (nu n)), (e x).val = x.val := fun _ => rfl
  -- Step 1: Identify `Box (nu n)` with `Fin n` and `FlaggedSSYT (nu n)` with flagged words `{r // (0 : Exp n) r = 0} → Fin n`!
  have hlen : (nu n).length = n := List.length_replicate
  have hrow1 : ∀ c : Fin (nu n).length, ((nu n)[c]).rows = 1 := fun c => by rw [nu_getElem]; rfl
  have hbox_unique : ∀ b : Box (nu n), b.row.val = 0 ∧ b.col = 1 := by
    intro b
    have hr1 : ((nu n)[b.comp]).rows = 1 := hrow1 b.comp
    have hr0 : b.row.val = 0 := by have := b.row.isLt; omega
    have hcol := b.hcol
    have hα : ((nu n)[b.comp]).alpha b.row = 0 := nu_alpha n b.comp b.row
    have hβ : ((nu n)[b.comp]).beta b.row = 1 := nu_beta n b.comp b.row
    rw [hα, hβ] at hcol
    exact ⟨hr0, by omega⟩
  have hcontent0 : ∀ b : Box (nu n), b.content = 0 := by
    intro b; unfold Box.content; rcases hbox_unique b with ⟨hr, hc⟩; rw [hr, hc]; norm_num
  have hatt : ∀ b₁ b₂ : Box (nu n), Attacking b₁ b₂ ↔ b₁.comp < b₂.comp := by
    intro b₁ b₂; unfold Attacking; rw [hcontent0 b₁, hcontent0 b₂]; simp
  have hend1 : ∀ g : Fin (totalRows (nu n)), endContent (nu n) g = 1 := by
    intro g; unfold endContent; dsimp only
    set cr := finSigmaFinEquiv.symm g
    have hr1 : ((nu n)[cr.1]).rows = 1 := hrow1 cr.1
    have hr0 : cr.2.val = 0 := by have := cr.2.isLt; omega
    have hβ : ((nu n)[cr.1]).beta cr.2 = 1 := nu_beta n cr.1 cr.2
    rw [hβ, hr0]; norm_num
  have hflag : ∀ g : Fin (totalRows (nu n)), standardFlagBound (nu n) g = n - 1 - g.val := by
    intro g; unfold standardFlagBound
    have hfilt : Finset.univ.filter (fun g' : Fin (totalRows (nu n)) =>
        endContent (nu n) g < endContent (nu n) g' ∨
          (endContent (nu n) g = endContent (nu n) g' ∧ g < g')) =
        Finset.univ.filter (fun g' : Fin (totalRows (nu n)) => g < g') := by
      ext g'; simp [hend1]
    rw [hfilt]
    have hcard : (Finset.univ.filter (fun g' : Fin (totalRows (nu n)) => g < g')).card =
        (Finset.Ico (g.val + 1) n).card := by
      refine Finset.card_bij (fun g' _ => g'.val) ?_ ?_ ?_
      · intro g' hg'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at hg' ⊢
        exact ⟨hg', Nat.lt_of_lt_of_eq g'.isLt (totalRows_nu n)⟩
      · intro g₁ _ g₂ _ heq; exact Fin.ext heq
      · intro j hj; rw [Finset.mem_Ico] at hj
        exact ⟨⟨j, by rw [totalRows_nu]; omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hj.1, rfl⟩
    rw [hcard, Nat.card_Ico]; omega
  have hglobal : ∀ (c : Fin (nu n).length) (r : Fin ((nu n)[c]).rows),
      (globalRow (nu n) c r).val = c.val := by
    intro c r
    unfold globalRow
    rw [finSigmaFinEquiv_apply]
    have hr1 : ((nu n)[c]).rows = 1 := hrow1 c
    have hr0 : r.val = 0 := by have := r.isLt; omega
    have hsum1 : ∑ i : Fin c.val, ((nu n)[Fin.castLE (le_of_lt c.isLt) i]).rows = c.val := by
      have : ∀ i : Fin c.val, ((nu n)[Fin.castLE (le_of_lt c.isLt) i]).rows = 1 := fun i => hrow1 _
      simp_rw [this]; simp
    rw [hsum1, hr0, add_zero]
  -- Explicit Box (nu n) ≃ Fin n
  let mkBox : Fin n → Box (nu n) := fun j =>
    let c : Fin (nu n).length := ⟨j.val, by rw [hlen]; exact j.isLt⟩
    let r : Fin ((nu n)[c]).rows := ⟨0, by rw [hrow1 c]; exact Nat.one_pos⟩
    ⟨c, r, 1, by rw [nu_alpha n c r, nu_beta n c r]; norm_num⟩
  have hmkBox_comp : ∀ j : Fin n, (mkBox j).comp.val = j.val := fun _ => rfl
  have hmkBox_bij : ∀ b : Box (nu n), mkBox ⟨b.comp.val, Nat.lt_of_lt_of_eq b.comp.isLt hlen⟩ = b := by
    intro b
    rcases b with ⟨c, r, col, hcol⟩
    rcases hbox_unique ⟨c, r, col, hcol⟩ with ⟨hr0, hcol1⟩
    simp only [mkBox, Box.mk.injEq, heq_eq_eq, true_and]
    exact ⟨Fin.ext hr0.symm, hcol1.symm⟩
  -- Rewrite `toLP n (mvCoeffT k (MvPolynomial.rename e (flaggedLLT (nu n))))` as combPoly sum!
  have hLLT_eq : toLP n (mvCoeffT k (MvPolynomial.rename e (flaggedLLT (nu n)))) =
      ∑ b ∈ natDegSet n n,
        (PowerSeries.coeff (n.choose 2 - k) (combPoly n (0 : Exp n) b)) • lpMonom (natToExp b) := by
    unfold flaggedLLT
    rw [map_sum, mvCoeffT_sum, map_sum]
    have hterm_T : ∀ T : FlaggedSSYT (nu n),
        toLP n (mvCoeffT k (MvPolynomial.rename e
          (MvPolynomial.monomial (∑ b : Box (nu n), Finsupp.single (T.entry b) 1) (Polynomial.X ^ invCount T)))) =
        (if invCount T = k then (1 : ℤ) else 0) •
          lpMonom (natToExp fun v : Fin n => (Finset.univ.filter fun j : Fin n => e (T.entry (mkBox j)) = v).card) := by
      intro T
      rw [MvPolynomial.rename_monomial]
      have hmv : mvCoeffT k (MvPolynomial.monomial
          (Finsupp.mapDomain e (∑ b : Box (nu n), Finsupp.single (T.entry b) 1)) (Polynomial.X ^ invCount T)) =
        (if invCount T = k then (1 : ℤ) else 0) •
          MvPolynomial.monomial (Finsupp.mapDomain e (∑ b : Box (nu n), Finsupp.single (T.entry b) 1)) 1 := by
        apply MvPolynomial.ext; intro u
        rw [mvCoeffT_coeff, MvPolynomial.coeff_monomial, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial]
        split_ifs with h1 h2
        · subst h2; simp
        · simp [Polynomial.coeff_X_pow, Ne.symm h2]
        · simp
        · simp
      rw [hmv, map_smul, toLP_monomial]
      congr 1; unfold lpMonom; congr 1; ext v
      simp only [natToExp, Nat.cast_inj]
      have hmd : Finsupp.mapDomain e (∑ b : Box (nu n), Finsupp.single (T.entry b) 1) =
          ∑ b : Box (nu n), Finsupp.single (e (T.entry b)) 1 := by
        change Finsupp.mapDomain.addMonoidHom e (∑ b : Box (nu n), Finsupp.single (T.entry b) 1) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun b _ => Finsupp.mapDomain_single
      rw [hmd, Finsupp.finsetSum_apply]
      have hsum_box : ∑ b : Box (nu n), (Finsupp.single (e (T.entry b)) 1 : Fin n →₀ ℕ) v =
          ∑ j : Fin n, if e (T.entry (mkBox j)) = v then 1 else 0 := by
        refine Finset.sum_bij (fun b _ => ⟨b.comp.val, Nat.lt_of_lt_of_eq b.comp.isLt hlen⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro b₁ _ b₂ _ heq
          rw [← hmkBox_bij b₁, ← hmkBox_bij b₂, heq]
        · intro j _; exact ⟨mkBox j, Finset.mem_univ _, Fin.ext rfl⟩
        · intro b _
          rw [Finsupp.single_apply]
          have := hmkBox_bij b
          conv_rhs => rw [this]
      rw [hsum_box, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl (fun T _ => hterm_T T)]
    -- Reindex RHS `∑ b ∈ natDegSet n n, (coeff (C(n,2) - k) (combPoly n 0 b)) • lpMonom (natToExp b)`
    -- into a sum over `w ∈ FlagWords n 0 b` -> bijection with `T : FlaggedSSYT (nu n)`!
    have hzeroCard0 : zeroCard (0 : Exp n) = n := by unfold zeroCard; simp
    have hRHS_expand : ∑ b ∈ natDegSet n n,
        (PowerSeries.coeff (n.choose 2 - k) (combPoly n (0 : Exp n) b)) • lpMonom (natToExp b) =
      ∑ p ∈ (natDegSet n n).sigma (fun b => FlagWords n (0 : Exp n) b),
        (if wordInv p.2 = k then (1 : ℤ) else 0) • lpMonom (natToExp p.1) := by
      have hinner_b : ∀ b ∈ natDegSet n n,
          (PowerSeries.coeff (n.choose 2 - k) (combPoly n (0 : Exp n) b)) • lpMonom (natToExp b) =
          ∑ w ∈ FlagWords n (0 : Exp n) b, (if wordInv w = k then (1 : ℤ) else 0) • lpMonom (natToExp b) := by
        intro b _
        unfold combPoly
        rw [map_sum, Finset.sum_smul]
        refine Finset.sum_congr rfl fun w _ => ?_
        congr 1
        rw [hzeroCard0, PowerSeries.coeff_X_pow]
        have hle := wordInv_le_choose w
        rw [hzeroCard0] at hle
        have hiff : n.choose 2 - k = n.choose 2 - wordInv w ↔ wordInv w = k := by omega
        by_cases hw : wordInv w = k
        · rw [if_pos (hiff.mpr hw), if_pos hw]
        · rw [if_neg (fun h => hw (hiff.mp h)), if_neg hw]
      rw [Finset.sum_congr rfl hinner_b]
      exact (Finset.sum_sigma (natDegSet n n) (fun b => FlagWords n (0 : Exp n) b)
        (fun p => (if wordInv p.2 = k then (1 : ℤ) else 0) • lpMonom (natToExp p.1))).symm
    rw [hRHS_expand]
    -- Bijection `T : FlaggedSSYT (nu n)` ↔ `p ∈ (natDegSet n n).sigma (FlagWords n 0)`!
    let toPair : FlaggedSSYT (nu n) → (b : Fin n → ℕ) × ({r : Fin n // (0 : Exp n) r = 0} → Fin n) :=
      fun T =>
        ⟨fun v => (Finset.univ.filter fun j : Fin n => e (T.entry (mkBox j)) = v).card,
         fun r => e (T.entry (mkBox r.1))⟩
    refine Finset.sum_bij (fun T _ => toPair T) ?_ ?_ ?_ ?_
    · intro T _
      rw [Finset.mem_sigma, mem_natDegSet, FlagWords, Finset.mem_filter]
      refine ⟨?_, Finset.mem_univ _, ?_, ?_⟩
      · have hpart := Finset.card_eq_sum_card_fiberwise (f := fun j : Fin n => e (T.entry (mkBox j)))
          (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
        simpa [Fintype.card_fin] using hpart.symm
      · intro r
        have hfb := T.flag_bound (mkBox r.1)
        rw [hflag, hglobal] at hfb
        simpa [toPair, he_val, hmkBox_comp] using hfb
      · intro v
        dsimp only [toPair]
        refine Finset.card_bij (fun r _ => r.1) ?_ ?_ ?_
        · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; exact hr
        · intro r₁ _ r₂ _ heq; exact Subtype.ext heq
        · intro j hj; exact ⟨⟨j, rfl⟩, by simpa using hj, rfl⟩
    · intro T₁ _ T₂ _ heq
      have hw : (toPair T₁).2 = (toPair T₂).2 := congrArg Sigma.snd heq
      cases T₁; cases T₂; congr 1; funext b
      have hb := congrFun hw ⟨⟨b.comp.val, Nat.lt_of_lt_of_eq b.comp.isLt hlen⟩, rfl⟩
      dsimp only [toPair] at hb
      rw [hmkBox_bij b] at hb
      exact e.injective hb
    · rintro ⟨b, w⟩ hp
      rw [Finset.mem_sigma] at hp; dsimp only at hp
      rw [mem_natDegSet, FlagWords, Finset.mem_filter] at hp
      let T : FlaggedSSYT (nu n) :=
        { entry := fun bx => e.symm (w ⟨⟨bx.comp.val, Nat.lt_of_lt_of_eq bx.comp.isLt hlen⟩, rfl⟩)
          row_mono := fun b₁ b₂ hc _ _ => by
            have h1 := hbox_unique b₁; have h2 := hbox_unique b₂
            have heq : b₁ = b₂ := by
              rcases b₁ with ⟨c₁, r₁, col₁, _⟩; rcases b₂ with ⟨c₂, r₂, col₂, _⟩
              dsimp at hc h1 h2; subst hc
              simp only [Box.mk.injEq, heq_eq_eq, true_and]
              exact ⟨Fin.ext (h1.1.trans h2.1.symm), h1.2.trans h2.2.symm⟩
            rw [heq]
          col_strict := fun b₁ b₂ _ hr _ => by
            have h1 := hbox_unique b₁; have h2 := hbox_unique b₂; omega
          flag_bound := fun bx => by
            rw [hflag, hglobal]
            have hfb := hp.2.2.1 ⟨⟨bx.comp.val, Nat.lt_of_lt_of_eq bx.comp.isLt hlen⟩, rfl⟩
            have hv : (e.symm (w ⟨⟨bx.comp.val, Nat.lt_of_lt_of_eq bx.comp.isLt hlen⟩, rfl⟩)).val =
                (w ⟨⟨bx.comp.val, Nat.lt_of_lt_of_eq bx.comp.isLt hlen⟩, rfl⟩).val := rfl
            rw [hv]; exact hfb }
      refine ⟨T, Finset.mem_univ _, ?_⟩
      have hw_eq : (toPair T).2 = w := by
        funext r; simp only [toPair, T, hmkBox_comp, Equiv.apply_symm_apply]
      have hb_eq : (toPair T).1 = b := by
        funext v; rw [← hp.2.2.2 v]
        dsimp only [toPair, T]
        refine Finset.card_bij (fun j _ => ⟨j, rfl⟩) ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmkBox_comp,
            Equiv.apply_symm_apply] at hj ⊢; exact hj
        · intro j₁ _ j₂ _ h; exact congrArg Subtype.val h
        · intro r hr; refine ⟨r.1, ?_, Subtype.ext rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmkBox_comp,
            Equiv.apply_symm_apply] at hr ⊢; exact hr
      exact Sigma.ext hb_eq (by simpa [hb_eq] using hw_eq)
    · intro T _
      dsimp only [toPair]
      have hinv : invCount T = wordInv (fun r : {r : Fin n // (0 : Exp n) r = 0} => e (T.entry (mkBox r.1))) := by
        unfold invCount wordInv
        refine Finset.card_bij (fun p _ =>
          (⟨⟨p.1.comp.val, Nat.lt_of_lt_of_eq p.1.comp.isLt hlen⟩, rfl⟩,
           ⟨⟨p.2.comp.val, Nat.lt_of_lt_of_eq p.2.comp.isLt hlen⟩, rfl⟩)) ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hatt] at hp ⊢
          rw [hmkBox_bij p.1, hmkBox_bij p.2]
          exact ⟨hp.1, hp.2⟩
        · intro p₁ _ p₂ _ heq
          have h1 : p₁.1.comp.val = p₂.1.comp.val :=
            congrArg (fun x : {r : Fin n // (0 : Exp n) r = 0} × {r : Fin n // (0 : Exp n) r = 0} => x.1.1.val) heq
          have h2 : p₁.2.comp.val = p₂.2.comp.val :=
            congrArg (fun x : {r : Fin n // (0 : Exp n) r = 0} × {r : Fin n // (0 : Exp n) r = 0} => x.2.1.val) heq
          apply Prod.ext
          · rw [← hmkBox_bij p₁.1, ← hmkBox_bij p₂.1]; congr 1; exact Fin.ext h1
          · rw [← hmkBox_bij p₁.2, ← hmkBox_bij p₂.2]; congr 1; exact Fin.ext h2
        · intro q hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
          refine ⟨(mkBox q.1.1, mkBox q.2.1), ?_, Prod.ext (Subtype.ext (Fin.ext rfl)) (Subtype.ext (Fin.ext rfl))⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hatt]
          exact ⟨hq.1, hq.2⟩
      rw [hinv]
  -- Step 2: Apply `algCoeff_eq_comb` and `reproducing_kernel` to `toLP n (demazureKey a)`!
  rw [hLLT_eq, pair0_sum_right]
  have hterm_b : ∀ b ∈ natDegSet n n,
      pair0 n (lpRevInv n (toLP n (demazureKey a)))
        ((PowerSeries.coeff (n.choose 2 - k) (combPoly n (0 : Exp n) b)) • lpMonom (natToExp b)) =
      PowerSeries.coeff (n.choose 2 - k)
        (pair0 n (lpRevInv n (toLP n (demazureKey a))) (lpMonom (natToExp b)) •
          pairT n (PowerSeries.C (Q_b n b)) (PowerSeries.C (lpMonom (fun _ => -1)))) := by
    intro b hb
    rw [pair0_smul_right, map_zsmul, zsmul_eq_mul, mul_comm]
    congr 2
    have hE0 : E_id (0 : Exp n) = 1 := by
      rw [E_id_antitone (fun _ _ _ => le_rfl), lpMonom_zero, map_one]
    have halg := algCoeff_eq_comb n 0 (fun _ => Or.inl rfl) b (by
      rw [mem_natDegSet.mp hb]; unfold zeroCard; simp)
    rw [hE0, one_mul] at halg
    exact halg.symm
  rw [Finset.sum_congr rfl hterm_b, ← map_sum]
  congr 1
  have hpull : ∑ b ∈ natDegSet n n,
      pair0 n (lpRevInv n (toLP n (demazureKey a))) (lpMonom (natToExp b)) •
        pairT n (PowerSeries.C (Q_b n b)) (PowerSeries.C (lpMonom (fun _ => -1))) =
      pairT n (PowerSeries.C (∑ b ∈ natDegSet n n,
        pair0 n (lpRevInv n (toLP n (demazureKey a))) (lpMonom (natToExp b)) • Q_b n b))
        (PowerSeries.C (lpMonom (fun _ => -1))) := by
    rw [map_sum, pairT_sum_left]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_zsmul, show ∀ (c : ℤ) (P Q : PS n), pairT n (c • P) Q = c • pairT n P Q from
      fun c P Q => by unfold pairT; rw [smul_mul_assoc, smul_mul_assoc, map_zsmul]]
  rw [hpull]
  congr 2
  -- Apply `reproducing_kernel` term-by-term to `K := toLP n (demazureKey a)`!
  set K := toLP n (demazureKey a)
  have hK_supp : ∀ c : Exp n, lpCoeff K c ≠ 0 → c ∈ natExpSet n n := by
    intro c hc
    have hK_eq : K = PowerSeries.constantCoeff (E_id (natToExp a)) := (E_id_constantCoeff_eq_demazureKey a).symm
    have hc_supp : psSupp (E_id (natToExp a)) c := ⟨0, by rw [PowerSeries.coeff_zero_eq_constantCoeff, ← hK_eq]; exact hc⟩
    have hdom := ((E_id_bounds_and_leading (natToExp a)).1 c hc_supp).1
    rw [mem_natExpSet]
    refine ⟨domLe_min_ge hdom (fun r => Nat.cast_nonneg _), ?_⟩
    have := hdom.1
    rw [sameMultiset_totalSum (domSort_sameMultiset c), sameMultiset_totalSum (domSort_sameMultiset (natToExp a))] at this
    rw [this]; unfold totalSum natToExp; rw [← Nat.cast_sum, ha]
  have hK_expand : K = ∑ c ∈ natDegSet n n, (lpCoeff K (natToExp c)) • lpMonom (natToExp c) := by
    apply lp_ext; intro e
    rw [lpCoeff_finset_sum]
    by_cases he : e ∈ natExpSet n n
    · rcases Finset.mem_image.mp he with ⟨c₀, hc₀, rfl⟩
      rw [Finset.sum_eq_single c₀]
      · rw [lpCoeff_smul, lpMonom, lpCoeff_single, if_pos rfl, mul_one]
      · intro c _ hcne; rw [lpCoeff_smul, lpMonom, lpCoeff_single, if_neg (fun h => hcne (natToExp_injective h)), mul_zero]
      · intro h; exact absurd hc₀ h
    · have h0 : lpCoeff K e = 0 := by by_contra hnz; exact he (hK_supp e hnz)
      rw [h0]; symm; refine Finset.sum_eq_zero fun c hc => ?_
      rw [lpCoeff_smul, lpMonom, lpCoeff_single, if_neg, mul_zero]
      intro h; exact he (h ▸ Finset.mem_image_of_mem natToExp hc)
  have hpair0_lin : ∀ b : Fin n → ℕ,
      pair0 n (lpRevInv n K) (lpMonom (natToExp b)) =
        ∑ c ∈ natDegSet n n, lpCoeff K (natToExp c) *
          pair0 n (lpRevInv n (lpMonom (natToExp c))) (lpMonom (natToExp b)) := by
    intro b
    conv_lhs => rw [hK_expand]
    rw [map_sum]
    have hpair0_sum_left : ∀ (s : Finset (Fin n → ℕ)) (f : (Fin n → ℕ) → LP n) (g : LP n),
        pair0 n (∑ c ∈ s, f c) g = ∑ c ∈ s, pair0 n (f c) g := by
      intro s f g; induction s using Finset.cons_induction with
      | empty => simp [pair0, lpCoeff_zero]
      | cons x s hx ih => rw [Finset.sum_cons, Finset.sum_cons, pair0, add_mul, add_mul, lpCoeff_add]; exact congrArg (_ + ·) ih
    rw [hpair0_sum_left]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_zsmul]; unfold pair0; rw [smul_mul_assoc, smul_mul_assoc, lpCoeff_smul]
  simp_rw [hpair0_lin, Finset.sum_smul]
  rw [Finset.sum_comm]
  conv_rhs => rw [hK_expand]
  refine Finset.sum_congr rfl fun c hc => ?_
  simp_rw [mul_smul, ← Finset.smul_sum]
  rw [reproducing_kernel n n c (mem_natDegSet.mp hc)]

end

/-!
## Section 4: Head elimination algebra, 6-way trie evaluator, and soundness
-/

/-- Power series modulo `t^11`, stored as 11 integer coefficients `c0..c10`. -/
structure Poly10 where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  c4 : ℤ
  c5 : ℤ
  c6 : ℤ
  c7 : ℤ
  c8 : ℤ
  c9 : ℤ
  c10 : ℤ
  deriving DecidableEq

def Poly10.zero : Poly10 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def Poly10.one : Poly10 := ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def Poly10.get (p : Poly10) : Fin 11 → ℤ
  | ⟨0, _⟩ => p.c0
  | ⟨1, _⟩ => p.c1
  | ⟨2, _⟩ => p.c2
  | ⟨3, _⟩ => p.c3
  | ⟨4, _⟩ => p.c4
  | ⟨5, _⟩ => p.c5
  | ⟨6, _⟩ => p.c6
  | ⟨7, _⟩ => p.c7
  | ⟨8, _⟩ => p.c8
  | ⟨9, _⟩ => p.c9
  | ⟨10, _⟩ => p.c10

def Poly10.isZero (p : Poly10) : Bool :=
  p.c0 == 0 && p.c1 == 0 && p.c2 == 0 && p.c3 == 0 && p.c4 == 0 &&
  p.c5 == 0 && p.c6 == 0 && p.c7 == 0 && p.c8 == 0 && p.c9 == 0 && p.c10 == 0

def Poly10.add (a b : Poly10) : Poly10 :=
  ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3, a.c4 + b.c4,
   a.c5 + b.c5, a.c6 + b.c6, a.c7 + b.c7, a.c8 + b.c8, a.c9 + b.c9, a.c10 + b.c10⟩

def Poly10.sub (a b : Poly10) : Poly10 :=
  ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2, a.c3 - b.c3, a.c4 - b.c4,
   a.c5 - b.c5, a.c6 - b.c6, a.c7 - b.c7, a.c8 - b.c8, a.c9 - b.c9, a.c10 - b.c10⟩

def Poly10.neg (a : Poly10) : Poly10 :=
  ⟨-a.c0, -a.c1, -a.c2, -a.c3, -a.c4, -a.c5, -a.c6, -a.c7, -a.c8, -a.c9, -a.c10⟩

def Poly10.shift1 (a : Poly10) : Poly10 :=
  ⟨0, a.c0, a.c1, a.c2, a.c3, a.c4, a.c5, a.c6, a.c7, a.c8, a.c9⟩

def Poly10.shift : ℕ → Poly10 → Poly10
  | 0, a => a
  | s + 1, a => Poly10.shift s a.shift1

def Poly10.diffShift (s : ℕ) (a : Poly10) : Poly10 :=
  (a.shift s).sub (a.shift (s - 1))

/-- 6-way trie storing Laurent polynomials with exponents in `{-3, -2, -1, 0, 1, 2}`
and `Poly10` coefficients at leaves: `node m3 m2 m1 z0 p1 p2`. -/
inductive Trie
  | empty
  | leaf (p : Poly10)
  | node (m3 m2 m1 z0 p1 p2 : Trie)
  deriving DecidableEq

def Trie.isEmpty : Trie → Bool
  | .empty => true
  | _ => false

def Trie.mkNode (m3 m2 m1 z0 p1 p2 : Trie) : Trie :=
  if m3.isEmpty && m2.isEmpty && m1.isEmpty && z0.isEmpty && p1.isEmpty && p2.isEmpty then
    .empty
  else
    .node m3 m2 m1 z0 p1 p2

def Trie.mkLeaf (p : Poly10) : Trie :=
  if p.isZero then .empty else .leaf p

def Trie.add : Trie → Trie → Trie
  | .empty, t => t
  | t, .empty => t
  | .leaf p1, .leaf p2 => Trie.mkLeaf (p1.add p2)
  | .node a0 a1 a2 a3 a4 a5, .node b0 b1 b2 b3 b4 b5 =>
    Trie.mkNode (a0.add b0) (a1.add b1) (a2.add b2) (a3.add b3) (a4.add b4) (a5.add b5)
  | _, _ => .empty

def Trie.neg : Trie → Trie
  | .empty => .empty
  | .leaf p => .leaf p.neg
  | .node a0 a1 a2 a3 a4 a5 => .node a0.neg a1.neg a2.neg a3.neg a4.neg a5.neg

def Trie.mapPoly (f : Poly10 → Poly10) : Trie → Trie
  | .empty => .empty
  | .leaf p => Trie.mkLeaf (f p)
  | .node a0 a1 a2 a3 a4 a5 =>
    Trie.mkNode (a0.mapPoly f) (a1.mapPoly f) (a2.mapPoly f) (a3.mapPoly f) (a4.mapPoly f) (a5.mapPoly f)

def Trie.singleChild (idx : ℕ) (t : Trie) : Trie :=
  if t.isEmpty then .empty
  else match idx with
    | 0 => .node t .empty .empty .empty .empty .empty
    | 1 => .node .empty t .empty .empty .empty .empty
    | 2 => .node .empty .empty t .empty .empty .empty
    | 3 => .node .empty .empty .empty t .empty .empty
    | 4 => .node .empty .empty .empty .empty t .empty
    | 5 => .node .empty .empty .empty .empty .empty t
    | _ => .empty

def Trie.singlePair (u v : ℕ) (t : Trie) : Trie :=
  Trie.singleChild u (Trie.singleChild v t)

def Trie.piPairRangePos (u v : ℕ) (t : Trie) : ℕ → Trie
  | 0 => .empty
  | k + 1 => Trie.add (Trie.singlePair (u - k) (v + k) t) (Trie.piPairRangePos u v t k)

def Trie.piPairRangeNeg (u v : ℕ) (nt : Trie) : ℕ → Trie
  | 0 => .empty
  | k + 1 => Trie.add (Trie.singlePair (v - 1 - k) (u + 1 + k) nt) (Trie.piPairRangeNeg u v nt k)

def Trie.piPair (u v : ℕ) (t : Trie) : Trie :=
  if t.isEmpty then .empty
  else if v ≤ u then
    Trie.piPairRangePos u v t (u - v + 1)
  else
    Trie.piPairRangeNeg u v t.neg (v - u - 1)

def Trie.piRow (u : ℕ) : Trie → Trie
  | .node b0 b1 b2 b3 b4 b5 =>
    (Trie.piPair u 0 b0).add ((Trie.piPair u 1 b1).add ((Trie.piPair u 2 b2).add
      ((Trie.piPair u 3 b3).add ((Trie.piPair u 4 b4).add (Trie.piPair u 5 b5)))))
  | _ => .empty

def Trie.pi0 : Trie → Trie
  | .node a0 a1 a2 a3 a4 a5 =>
    (Trie.piRow 0 a0).add ((Trie.piRow 1 a1).add ((Trie.piRow 2 a2).add
      ((Trie.piRow 3 a3).add ((Trie.piRow 4 a4).add (Trie.piRow 5 a5)))))
  | _ => .empty

def Trie.pi : ℕ → Trie → Trie
  | 0, t => Trie.pi0 t
  | i + 1, .node a0 a1 a2 a3 a4 a5 =>
    Trie.mkNode (Trie.pi i a0) (Trie.pi i a1) (Trie.pi i a2) (Trie.pi i a3) (Trie.pi i a4) (Trie.pi i a5)
  | _ + 1, _ => .empty

def Trie.dec1 : ℕ → Trie → Option Trie
  | _, .empty => some .empty
  | 0, .node a0 a1 a2 a3 a4 a5 =>
    if a0.isEmpty then some (Trie.mkNode a1 a2 a3 a4 a5 .empty) else none
  | j + 1, .node a0 a1 a2 a3 a4 a5 => do
    let b0 ← Trie.dec1 j a0
    let b1 ← Trie.dec1 j a1
    let b2 ← Trie.dec1 j a2
    let b3 ← Trie.dec1 j a3
    let b4 ← Trie.dec1 j a4
    let b5 ← Trie.dec1 j a5
    some (Trie.mkNode b0 b1 b2 b3 b4 b5)
  | _, .leaf _ => none

def Trie.decN : ℕ → ℕ → Trie → Option Trie
  | 0, _, t => some t
  | s + 1, j, t => do
    let t' ← Trie.dec1 j t
    Trie.decN s j t'

def Trie.mulX0InvTrunc : Trie → Option Trie
  | .empty => some .empty
  | .node a0 a1 a2 a3 a4 _ =>
    if a0.isEmpty then some (Trie.mkNode a1 a2 a3 a4 .empty .empty) else none
  | .leaf _ => none

def Trie.elimFactor (j : ℕ) : Trie → Option Trie
  | .empty => some .empty
  | .node a0 a1 a2 a3 a4 a5 =>
    if !a4.isEmpty || !a5.isEmpty then none
    else
      match Trie.decN 1 j (a0.mapPoly (Poly10.diffShift 1)),
            Trie.decN 2 j (a0.mapPoly (Poly10.diffShift 2)),
            Trie.decN 3 j (a0.mapPoly (Poly10.diffShift 3)),
            Trie.decN 1 j (a1.mapPoly (Poly10.diffShift 1)),
            Trie.decN 2 j (a1.mapPoly (Poly10.diffShift 2)),
            Trie.decN 1 j (a2.mapPoly (Poly10.diffShift 1)) with
      | some a0_1, some a0_2, some a0_3, some a1_1, some a1_2, some a2_1 =>
        some (Trie.mkNode a0 (a1.add a0_1) (a2.add (a1_1.add a0_2))
          (a3.add (a2_1.add (a1_2.add a0_3))) .empty .empty)
      | _, _, _, _, _, _ => none
  | .leaf _ => none

def Trie.elimFactorsLoop : ℕ → ℕ → Trie → Option Trie
  | 0, _, t => some t
  | n + 1, j, t => do
    let t' ← Trie.elimFactor j t
    Trie.elimFactorsLoop n (j + 1) t'

def Trie.dropHeadZero : Trie → Option Trie
  | .empty => some .empty
  | .node _ _ _ z0 _ _ => some z0
  | .leaf _ => none

def Trie.elimHead (m : ℕ) (t : Trie) : Option Trie := do
  let t1 ← Trie.mulX0InvTrunc t
  let t2 ← Trie.elimFactorsLoop m 0 t1
  Trie.dropHeadZero t2

def Trie.fromExps : List ℕ → Trie
  | [] => .leaf Poly10.one
  | idx :: rest => Trie.singleChild idx (Trie.fromExps rest)

def applyPisTrie (ops : List ℕ) (t : Trie) : Trie :=
  ops.foldl (fun s i => Trie.pi i s) t

def stageStepTrie (ops : List ℕ) (m : ℕ) (t : Trie) : Option Trie :=
  Trie.elimHead m (applyPisTrie ops t)

/-- Counterexample composition `α14 = (0, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 2)` and its dominant sort. -/
def alpha14 : Fin 14 → ℕ :=
  ![0, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 2]

def alphaPlus : Fin 14 → ℕ :=
  ![2, 2, 2, 2, 2, 1, 1, 1, 1, 0, 0, 0, 0, 0]

lemma alpha14_sum : ∑ r : Fin 14, alpha14 r = 14 := by decide

lemma alphaPlus_antitone : Antitone (natToExp alphaPlus) := by
  intro i j hij
  have : alphaPlus j ≤ alphaPlus i := by
    fin_cases i <;> fin_cases j <;> simp [alphaPlus] at hij ⊢
  exact Int.ofNat_le.mpr this

def stageOps : Fin 14 → List ℕ
  | ⟨0, _⟩ => [8, 7, 6, 5, 4, 3, 2, 1, 0]
  | ⟨1, _⟩ => [8, 7, 6, 5, 4, 3, 2, 1, 0]
  | ⟨2, _⟩ => [4, 3, 2, 1, 0]
  | ⟨3, _⟩ => []
  | ⟨4, _⟩ => [6, 5, 4, 3, 2, 1, 0]
  | ⟨5, _⟩ => [3, 2, 1, 0]
  | ⟨6, _⟩ => []
  | ⟨7, _⟩ => [4, 3, 2, 1, 0]
  | ⟨8, _⟩ => [2, 1, 0]
  | ⟨9, _⟩ => []
  | ⟨10, _⟩ => [2, 1, 0]
  | ⟨11, _⟩ => [1, 0]
  | ⟨12, _⟩ => []
  | ⟨13, _⟩ => []

def initTrie : Trie :=
  Trie.fromExps [5, 5, 5, 5, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3]

def evalAllTrie : Option Trie := do
  let t0 ← stageStepTrie (stageOps 0) 13 initTrie
  let t1 ← stageStepTrie (stageOps 1) 12 t0
  let t2 ← stageStepTrie (stageOps 2) 11 t1
  let t3 ← stageStepTrie (stageOps 3) 10 t2
  let t4 ← stageStepTrie (stageOps 4) 9 t3
  let t5 ← stageStepTrie (stageOps 5) 8 t4
  let t6 ← stageStepTrie (stageOps 6) 7 t5
  let t7 ← stageStepTrie (stageOps 7) 6 t6
  let t8 ← stageStepTrie (stageOps 8) 5 t7
  let t9 ← stageStepTrie (stageOps 9) 4 t8
  let t10 ← stageStepTrie (stageOps 10) 3 t9
  let t11 ← stageStepTrie (stageOps 11) 2 t10
  let t12 ← stageStepTrie (stageOps 12) 1 t11
  stageStepTrie (stageOps 13) 0 t12

theorem evalAllTrie_eq :
    evalAllTrie = some (.leaf ⟨0, 0, 0, 0, 0, 1, 1, 2, 0, 0, -1⟩) := rfl

def swapAscent : ℕ → List ℕ → Option (List ℕ)
  | 0, a :: b :: rest => if b < a then some (b :: a :: rest) else none
  | i + 1, x :: rest =>
    match swapAscent i rest with
    | some rest' => some (x :: rest')
    | none => none
  | _, _ => none

def checkAscentChainList : List ℕ → List ℕ → Option (List ℕ)
  | [], L => some L
  | i :: rest, L =>
    match swapAscent i L with
    | some L' => checkAscentChainList rest L'
    | none => none

def shiftedTailOps : ℕ → List ℕ
  | 0 => []
  | r + 1 =>
    let k := 14 - (r + 1)
    if h : k < 14 then stageOps ⟨k, h⟩ ++ (shiftedTailOps r).map (· + 1) else []

lemma checkAscentChain_alpha14 :
    checkAscentChainList (shiftedTailOps 14) [2, 2, 2, 2, 2, 1, 1, 1, 1, 0, 0, 0, 0, 0] =
      some [0, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 2] := rfl

noncomputable section

/-- Power-series denotation of `Poly10`. -/
def Poly10.toPS (p : Poly10) : PowerSeries ℤ :=
  ∑ d : Fin 11, PowerSeries.C (p.get d) * PowerSeries.X ^ d.val

lemma Poly10.coeff_toPS (p : Poly10) (k : ℕ) :
    PowerSeries.coeff k p.toPS = if h : k < 11 then p.get ⟨k, h⟩ else 0 := by
  unfold Poly10.toPS
  rw [map_sum]
  by_cases hk : k < 11
  · rw [dif_pos hk]
    rw [Finset.sum_eq_single ⟨k, hk⟩]
    · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, if_pos rfl, mul_one]
    · intro d _ hne
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, if_neg (fun h => hne (Fin.ext h.symm)), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [dif_neg hk]
    refine Finset.sum_eq_zero fun d _ => ?_
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, if_neg (by omega), mul_zero]

lemma Poly10.toPS_zero : Poly10.zero.toPS = 0 := by
  apply PowerSeries.ext; intro k; rw [Poly10.coeff_toPS, map_zero]
  split_ifs with h
  · rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
      first | rfl | omega
  · rfl

lemma Poly10.toPS_one : Poly10.one.toPS = 1 := by
  apply PowerSeries.ext; intro k; rw [Poly10.coeff_toPS, PowerSeries.coeff_one]
  split_ifs with h1 h2
  · subst h2; rfl
  · rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
      first | rfl | (exfalso; exact h2 rfl) | omega
  · omega
  · rfl

lemma Poly10.toPS_eq_zero_of_isZero {p : Poly10} (h : p.isZero = true) : p.toPS = 0 := by
  simp only [Poly10.isZero, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩
  apply PowerSeries.ext; intro k; rw [Poly10.coeff_toPS, map_zero]
  split_ifs with hk
  · rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
      first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5
            | exact h6 | exact h7 | exact h8 | exact h9 | exact h10 | omega
  · rfl

lemma Poly10.toPS_add (a b : Poly10) : (a.add b).toPS = a.toPS + b.toPS := by
  apply PowerSeries.ext; intro k
  rw [map_add, Poly10.coeff_toPS, Poly10.coeff_toPS, Poly10.coeff_toPS]
  split_ifs with hk
  · rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
      first | rfl | omega
  · ring

lemma Poly10.toPS_sub (a b : Poly10) : (a.sub b).toPS = a.toPS - b.toPS := by
  apply PowerSeries.ext; intro k
  rw [map_sub, Poly10.coeff_toPS, Poly10.coeff_toPS, Poly10.coeff_toPS]
  split_ifs with hk
  · rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
      first | rfl | omega
  · ring

lemma Poly10.toPS_neg (a : Poly10) : a.neg.toPS = -a.toPS := by
  apply PowerSeries.ext; intro k
  rw [map_neg, Poly10.coeff_toPS, Poly10.coeff_toPS]
  split_ifs with hk
  · rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
      first | rfl | omega
  · ring

/-- Equality of power series modulo `t^11` (degrees `0..10`). -/
def Mod11EqZ (f g : PowerSeries ℤ) : Prop :=
  ∀ d ≤ 10, PowerSeries.coeff d f = PowerSeries.coeff d g

def Mod11Eq {n : ℕ} (P Q : PS n) : Prop :=
  ∀ d ≤ 10, PowerSeries.coeff d P = PowerSeries.coeff d Q

lemma Mod11EqZ.refl (f : PowerSeries ℤ) : Mod11EqZ f f := fun _ _ => rfl
lemma Mod11EqZ.symm {f g : PowerSeries ℤ} (h : Mod11EqZ f g) : Mod11EqZ g f := fun d hd => (h d hd).symm
lemma Mod11EqZ.trans {f g h : PowerSeries ℤ} (h1 : Mod11EqZ f g) (h2 : Mod11EqZ g h) : Mod11EqZ f h :=
  fun d hd => (h1 d hd).trans (h2 d hd)

lemma Mod11EqZ.sub {f₁ g₁ f₂ g₂ : PowerSeries ℤ} (h1 : Mod11EqZ f₁ g₁) (h2 : Mod11EqZ f₂ g₂) :
    Mod11EqZ (f₁ - f₂) (g₁ - g₂) := by
  intro d hd; rw [map_sub, map_sub, h1 d hd, h2 d hd]

lemma Mod11EqZ.mul_left (c : PowerSeries ℤ) {f g : PowerSeries ℤ} (h : Mod11EqZ f g) :
    Mod11EqZ (c * f) (c * g) := by
  intro d hd
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hle : x.2 ≤ 10 := by
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx; omega
  rw [h x.2 hle]

lemma Mod11Eq.refl {n : ℕ} (P : PS n) : Mod11Eq P P := fun _ _ => rfl
lemma Mod11Eq.symm {n : ℕ} {P Q : PS n} (h : Mod11Eq P Q) : Mod11Eq Q P := fun d hd => (h d hd).symm
lemma Mod11Eq.trans {n : ℕ} {P Q R : PS n} (h1 : Mod11Eq P Q) (h2 : Mod11Eq Q R) : Mod11Eq P R :=
  fun d hd => (h1 d hd).trans (h2 d hd)

lemma Mod11Eq.add {n : ℕ} {P₁ Q₁ P₂ Q₂ : PS n} (h1 : Mod11Eq P₁ Q₁) (h2 : Mod11Eq P₂ Q₂) :
    Mod11Eq (P₁ + P₂) (Q₁ + Q₂) := by
  intro d hd; rw [map_add, map_add, h1 d hd, h2 d hd]

lemma Mod11Eq.mul {n : ℕ} {P₁ Q₁ P₂ Q₂ : PS n} (h1 : Mod11Eq P₁ Q₁) (h2 : Mod11Eq P₂ Q₂) :
    Mod11Eq (P₁ * P₂) (Q₁ * Q₂) := by
  intro d hd
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  rw [h1 x.1 (by omega), h2 x.2 (by omega)]

lemma Mod11Eq.psMapLP {n : ℕ} (L : LP n →ₗ[ℤ] LP n) {P Q : PS n} (h : Mod11Eq P Q) :
    Mod11Eq (psMapLP L P) (psMapLP L Q) := by
  intro d hd; rw [psMapLP_coeff, psMapLP_coeff, h d hd]

lemma Mod11Eq.shiftPS {n : ℕ} {P Q : PS n} (h : Mod11Eq P Q) :
    Mod11Eq (Arxiv250609015.shiftPS P) (Arxiv250609015.shiftPS Q) := by
  intro d hd
  change PowerSeries.coeff d (PowerSeries.map shiftLP.toRingHom P) =
    PowerSeries.coeff d (PowerSeries.map shiftLP.toRingHom Q)
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map, h d hd]

lemma Mod11Eq.psScalar {n : ℕ} {f g : PowerSeries ℤ} (h : Mod11EqZ f g) :
    Mod11Eq (psScalar n f) (psScalar n g) := by
  intro d hd; rw [psScalar_coeff, psScalar_coeff, h d hd]

lemma Mod11Eq.psConstTerm {n : ℕ} {P Q : PS n} (h : Mod11Eq P Q) :
    Mod11EqZ (psConstTerm n P) (psConstTerm n Q) := by
  intro d hd; rw [psConstTerm_coeff, psConstTerm_coeff, h d hd]

lemma Poly10.mod11_shift1 (a : Poly10) : Mod11EqZ a.shift1.toPS (PowerSeries.X * a.toPS) := by
  intro d hd
  cases d with
  | zero =>
    rw [Poly10.coeff_toPS, dif_pos (by omega), PowerSeries.coeff_zero_X_mul]; rfl
  | succ k =>
    rw [Poly10.coeff_toPS, dif_pos (by omega), PowerSeries.coeff_succ_X_mul,
      Poly10.coeff_toPS, dif_pos (by omega)]
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
      first | rfl | omega

lemma Poly10.mod11_shift (s : ℕ) (a : Poly10) :
    Mod11EqZ (a.shift s).toPS (PowerSeries.X ^ s * a.toPS) := by
  induction s generalizing a with
  | zero => simp [Poly10.shift]; exact Mod11EqZ.refl _
  | succ s ih =>
    simp only [Poly10.shift]
    have h1 := ih a.shift1
    have h2 : Mod11EqZ (PowerSeries.X ^ s * a.shift1.toPS) (PowerSeries.X ^ s * (PowerSeries.X * a.toPS)) :=
      Mod11EqZ.mul_left _ (Poly10.mod11_shift1 a)
    have h3 : PowerSeries.X ^ s * (PowerSeries.X * a.toPS) = PowerSeries.X ^ (s + 1) * a.toPS := by
      rw [← mul_assoc, ← pow_succ]
    rw [h3] at h2
    exact h1.trans h2

lemma Poly10.mod11_diffShift (s : ℕ) (a : Poly10) :
    Mod11EqZ (a.diffShift s).toPS ((PowerSeries.X ^ s - PowerSeries.X ^ (s - 1)) * a.toPS) := by
  unfold Poly10.diffShift
  rw [Poly10.toPS_sub, sub_mul]
  exact (Poly10.mod11_shift s a).sub (Poly10.mod11_shift (s - 1) a)

/-!
### Part 4A: Head coefficient extraction, head truncation, and head elimination
-/

/-- Laurent monomial `x_k^z`. -/
def lpXPow {n : ℕ} (k : Fin n) (z : ℤ) : LP n := lpMonom (z • unitExp k)

lemma lpXPow_zero {n : ℕ} (k : Fin n) : lpXPow k 0 = 1 := by
  simp [lpXPow, lpMonom_zero]

lemma lpXPow_one {n : ℕ} (k : Fin n) : lpXPow k 1 = lpX k := by
  simp [lpXPow, lpX]

lemma lpXPow_neg_one {n : ℕ} (k : Fin n) : lpXPow k (-1) = lpXInv k := by
  simp [lpXPow, lpXInv]

lemma lpXPow_add {n : ℕ} (k : Fin n) (a b : ℤ) :
    lpXPow k a * lpXPow k b = lpXPow k (a + b) := by
  rw [lpXPow, lpXPow, lpXPow, lpMonom_mul, add_smul]

lemma lpXPow_nat {n : ℕ} (k : Fin n) (r : ℕ) : lpX k ^ r = lpXPow k (r : ℤ) := by
  induction r with
  | zero => simp [lpXPow_zero]
  | succ r ih => rw [pow_succ, ih, ← lpXPow_one, lpXPow_add, Nat.cast_succ]

lemma lpXInv_pow {n : ℕ} (k : Fin n) (r : ℕ) : lpXInv k ^ r = lpXPow k (-(r : ℤ)) := by
  induction r with
  | zero => simp [lpXPow_zero]
  | succ r ih => rw [pow_succ, ih, ← lpXPow_neg_one, lpXPow_add]; congr 1; push_cast; ring

lemma shiftLP_lpXPow {n : ℕ} (k : Fin n) (z : ℤ) :
    shiftLP (lpXPow k z) = lpXPow k.succ z := by
  rw [lpXPow, lpXPow, shiftLP_lpMonom]; congr 1
  ext r; refine Fin.cases ?_ ?_ r
  · simp [unitExp, (Fin.succ_ne_zero k).symm]
  · intro j; simp [unitExp, Pi.single_apply, Fin.succ_inj]

lemma shiftLP_lpXInv {n : ℕ} (k : Fin n) : shiftLP (lpXInv k) = lpXInv k.succ := by
  rw [← lpXPow_neg_one, ← lpXPow_neg_one, shiftLP_lpXPow]

/-- Extract the `[x_0^r]` coefficient of `f : LP (n + 1)` as an element of `LP n`. -/
def coeffHeadMonom {n : ℕ} (r : ℤ) (a : Exp (n + 1)) : LP n :=
  if a 0 = r then lpMonom (Fin.tail a) else 0

def coeffHead {n : ℕ} (r : ℤ) : LP (n + 1) →ₗ[ℤ] LP n where
  toFun f := f.coeff.sum (fun a c => c • coeffHeadMonom r a)
  map_add' f g := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index']
    · intro a; exact zero_smul ℤ _
    · intro a c₁ c₂; exact add_smul c₁ c₂ _
  map_smul' s f := by
    rw [AddMonoidAlgebra.coeff_smul, RingHom.id_apply]
    rw [Finsupp.sum_of_support_subset (s • f.coeff) Finsupp.support_smul
      (fun a (c : ℤ) => c • coeffHeadMonom r a) (fun a _ => zero_smul ℤ _)]
    rw [Finsupp.sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [Finsupp.smul_apply, mul_assoc]

lemma coeffHead_single {n : ℕ} (r : ℤ) (a : Exp (n + 1)) (c : ℤ) :
    coeffHead r (AddMonoidAlgebra.single a c) = c • coeffHeadMonom r a := by
  change (AddMonoidAlgebra.single a c).coeff.sum (fun b d => d • coeffHeadMonom r b) = _
  rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]

lemma coeffHead_coeff {n : ℕ} (r : ℤ) (f : LP (n + 1)) (e : Exp n) :
    lpCoeff (coeffHead r f) e = lpCoeff f (Fin.cons r e) := by
  refine AddMonoidAlgebra.induction_linear f ?_ ?_ ?_
  · simp [lpCoeff_zero]
  · intro x y hx hy; rw [map_add, lpCoeff_add, lpCoeff_add, hx, hy]
  · intro a c
    rw [coeffHead_single, coeffHeadMonom]
    by_cases ha : a 0 = r
    · rw [if_pos ha, lpCoeff_smul, lpMonom, lpCoeff_single, lpCoeff_single]
      have hiff : Fin.tail a = e ↔ a = Fin.cons r e := by
        constructor
        · intro he; ext k; refine Fin.cases ?_ ?_ k
          · simp [ha]
          · intro j; rw [← he]; rfl
        · intro he; ext j; rw [he]; rfl
      by_cases h : Fin.tail a = e
      · rw [if_pos h, if_pos (hiff.mp h), mul_one]
      · rw [if_neg h, if_neg (fun he => h (hiff.mpr he)), mul_zero]
    · rw [if_neg ha, smul_zero, lpCoeff_zero, lpCoeff_single, if_neg]
      intro he; apply ha; rw [he]; simp

lemma coeffHead_mul_shiftLP {n : ℕ} (r : ℤ) (f : LP (n + 1)) (g : LP n) :
    coeffHead r (f * shiftLP g) = coeffHead r f * g := by
  refine AddMonoidAlgebra.induction_linear g ?_ ?_ ?_
  · simp
  · intro x y hx hy; rw [map_add, mul_add, map_add, hx, hy, mul_add]
  · intro b d
    refine AddMonoidAlgebra.induction_linear f ?_ ?_ ?_
    · simp
    · intro x y hx hy; rw [add_mul, map_add, hx, hy, map_add, add_mul]
    · intro a c
      rw [shiftLP_single, AddMonoidAlgebra.single_mul_single, coeffHead_single, coeffHead_single]
      rw [show AddMonoidAlgebra.single b d = d • lpMonom b by simp [lpMonom],
        mul_smul_comm, smul_mul_assoc, ← mul_smul, mul_comm d c]
      congr 1
      unfold coeffHeadMonom
      have h0 : ((a + Fin.cons 0 b) : Exp (n + 1)) 0 = a 0 := by simp
      rw [h0]
      by_cases ha : a 0 = r
      · rw [if_pos ha, if_pos ha, lpMonom_mul]; rfl
      · rw [if_neg ha, if_neg ha, zero_mul]

lemma coeffHead_lpXPow_mul_shiftLP {n : ℕ} (r z : ℤ) (g : LP n) :
    coeffHead r (lpXPow 0 z * shiftLP g) = if z = r then g else 0 := by
  rw [coeffHead_mul_shiftLP, lpXPow, lpMonom, coeffHead_single, one_smul, coeffHeadMonom]
  have h0 : (z • unitExp (0 : Fin (n + 1))) 0 = z := by simp [unitExp]
  have htail : Fin.tail (z • unitExp (0 : Fin (n + 1))) = 0 := by
    ext j; simp [Fin.tail, unitExp]
  rw [h0, htail, lpMonom_zero]
  split_ifs <;> simp

lemma coeffHead_zero_constTerm {n : ℕ} (f : LP (n + 1)) :
    lpCoeff (coeffHead 0 f) 0 = lpCoeff f 0 := by
  rw [coeffHead_coeff]; congr 1
  ext k; refine Fin.cases rfl (fun _ => rfl) k

def psCoeffHead {n : ℕ} (r : ℤ) : PS (n + 1) →ₗ[ℤ] PS n where
  toFun P := PowerSeries.mk fun d => coeffHead r (PowerSeries.coeff d P)
  map_add' P Q := PowerSeries.ext fun d => by simp [map_add]
  map_smul' c P := PowerSeries.ext fun d => by
    simp only [PowerSeries.coeff_mk, RingHom.id_apply]
    change coeffHead r (PowerSeries.coeff d (c • P)) = PowerSeries.coeff d (c • PowerSeries.mk _)
    rw [map_zsmul, map_zsmul, map_zsmul, PowerSeries.coeff_mk]

lemma psCoeffHead_coeff {n : ℕ} (r : ℤ) (P : PS (n + 1)) (d : ℕ) :
    PowerSeries.coeff d (psCoeffHead r P) = coeffHead r (PowerSeries.coeff d P) := by
  simp [psCoeffHead]

lemma Mod11Eq.psCoeffHead {n : ℕ} (r : ℤ) {P Q : PS (n + 1)} (h : Mod11Eq P Q) :
    Mod11Eq (psCoeffHead r P) (psCoeffHead r Q) := by
  intro d hd; rw [psCoeffHead_coeff, psCoeffHead_coeff, h d hd]

lemma psCoeffHead_mul_shiftPS {n : ℕ} (r : ℤ) (P : PS (n + 1)) (Q : PS n) :
    psCoeffHead r (P * shiftPS Q) = psCoeffHead r P * Q :=
  PowerSeries.ext fun d => by
    rw [psCoeffHead_coeff, PowerSeries.coeff_mul, PowerSeries.coeff_mul, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [shiftPS, PowerSeries.coeff_map, psCoeffHead_coeff]
    exact coeffHead_mul_shiftLP r (PowerSeries.coeff x.1 P) (PowerSeries.coeff x.2 Q)

lemma psCoeffHead_lpXPow_mul_shiftPS {n : ℕ} (r z : ℤ) (Q : PS n) :
    psCoeffHead r (PowerSeries.C (lpXPow 0 z) * shiftPS Q) = if z = r then Q else 0 :=
  PowerSeries.ext fun d => by
    rw [psCoeffHead_coeff, PowerSeries.coeff_C_mul, shiftPS, PowerSeries.coeff_map]
    change coeffHead r (lpXPow 0 z * shiftLP (PowerSeries.coeff d Q)) = _
    rw [coeffHead_lpXPow_mul_shiftLP]
    split_ifs <;> simp

lemma psConstTerm_psCoeffHead {n : ℕ} (P : PS (n + 1)) :
    psConstTerm n (psCoeffHead 0 P) = psConstTerm (n + 1) P :=
  PowerSeries.ext fun d => by
    rw [psConstTerm_coeff, psConstTerm_coeff, psCoeffHead_coeff, coeffHead_zero_constTerm]

/-- Head factor `∏_{j=1}^n omegaFac 0 j` of `omegaT (n + 1)`. -/
def headOm (n : ℕ) : PS (n + 1) :=
  ∏ j : Fin n, omegaFac (0 : Fin (n + 1)) j.succ

lemma omegaT_succ_head (n : ℕ) :
    omegaT (n + 1) = headOm n * shiftPS (omegaT n) := by
  unfold omegaT headOm; rw [map_prod]
  have hdisj : Disjoint
      (Finset.univ.image (fun j : Fin n => ((0 : Fin (n + 1)), j.succ)))
      ((omegaPairs n).image (fun p => (p.1.succ, p.2.succ))) := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨j, _, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨q, _, heq⟩
    exact Fin.succ_ne_zero q.1 (congrArg Prod.fst heq)
  have hunion : omegaPairs (n + 1) =
      Finset.univ.image (fun j : Fin n => ((0 : Fin (n + 1)), j.succ)) ∪
      (omegaPairs n).image (fun p => (p.1.succ, p.2.succ)) := by
    ext ⟨p1, p2⟩
    simp only [omegaPairs, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hlt; refine Fin.cases ?_ ?_ p1 hlt
      · intro hlt; left; obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr (ne_of_gt hlt); exact ⟨j, Prod.ext rfl hj⟩
      · intro i hlt; right
        have h2ne : p2 ≠ 0 := fun h => by rw [h] at hlt; exact not_lt_of_ge (Nat.zero_le _) hlt
        obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr h2ne
        refine ⟨(i, j), ?_, Prod.ext rfl hj⟩; rw [← hj] at hlt; exact Fin.succ_lt_succ_iff.mp hlt
    · rintro (⟨j, heq⟩ | ⟨q, hq, heq⟩)
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact Fin.succ_pos j
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact Fin.succ_lt_succ_iff.mpr hq
  rw [hunion, Finset.prod_union hdisj]; congr 1
  · rw [Finset.prod_image]; intro j₁ _ j₂ _ heq; exact Fin.succ_injective _ (congrArg Prod.snd heq)
  · rw [Finset.prod_image]
    · exact Finset.prod_congr rfl fun p _ => (shiftPS_omegaFac p.1 p.2).symm
    · intro p₁ _ p₂ _ heq
      exact Prod.ext (Fin.succ_injective _ (congrArg Prod.fst heq)) (Fin.succ_injective _ (congrArg Prod.snd heq))

/-- Eliminating the head variable `x_0` against `x_0⁻¹ * ∏_{j} omegaFac 0 j.succ`. -/
def elimHead (n : ℕ) (P : PS (n + 1)) : PS n :=
  psCoeffHead 0 (P * PowerSeries.C (lpXInv 0) * headOm n)

lemma Mod11Eq.elimHead {n : ℕ} {P Q : PS (n + 1)} (h : Mod11Eq P Q) :
    Mod11Eq (elimHead n P) (elimHead n Q) :=
  ((h.mul (Mod11Eq.refl _)).mul (Mod11Eq.refl _)).psCoeffHead 0

lemma pairT_eq_pairT_elimHead (n : ℕ) (P : PS (n + 1)) :
    pairT (n + 1) P (PowerSeries.C (lpMonom (fun _ => -1))) =
      pairT n (elimHead n P) (PowerSeries.C (lpMonom (fun _ => -1))) := by
  unfold pairT elimHead
  have hm : lpMonom (fun _ : Fin (n + 1) => (-1 : ℤ)) =
      lpXInv 0 * shiftLP (lpMonom (fun _ : Fin n => (-1 : ℤ))) := by
    rw [lpXInv, shiftLP_lpMonom, lpMonom_mul]; congr 1
    ext k; refine Fin.cases ?_ ?_ k
    · simp [unitExp]
    · intro j; simp [unitExp]
  have hC : PowerSeries.C (lpMonom (fun _ : Fin (n + 1) => (-1 : ℤ))) =
      PowerSeries.C (lpXInv 0) * shiftPS (PowerSeries.C (lpMonom (fun _ : Fin n => (-1 : ℤ)))) := by
    rw [hm, map_mul]; congr 1
    exact (PowerSeries.map_C (shiftLP (n := n)).toRingHom _).symm
  rw [hC, omegaT_succ_head]
  have hassoc : P * (PowerSeries.C (lpXInv 0) * shiftPS (PowerSeries.C (lpMonom (fun _ => -1)))) *
      (headOm n * shiftPS (omegaT n)) =
    (P * PowerSeries.C (lpXInv 0) * headOm n) *
      shiftPS (PowerSeries.C (lpMonom (fun _ => -1)) * omegaT n) := by
    rw [map_mul, ← mul_assoc, ← mul_assoc,
      mul_assoc (P * PowerSeries.C (lpXInv 0)) (shiftPS _) (headOm n),
      mul_comm (shiftPS (PowerSeries.C (lpMonom (fun _ => -1)))) (headOm n),
      ← mul_assoc, mul_assoc (P * PowerSeries.C (lpXInv 0) * headOm n)]
  rw [hassoc, ← psConstTerm_psCoeffHead, psCoeffHead_mul_shiftPS, ← mul_assoc]

lemma pairT_zero_eq_psConstTerm (P : PS 0) :
    pairT 0 P (PowerSeries.C (lpMonom (fun _ => -1))) = psConstTerm 0 P := by
  unfold pairT
  have hm : (fun _ : Fin 0 => (-1 : ℤ)) = (0 : Exp 0) := Subsingleton.elim _ _
  have hom : omegaT 0 = 1 := by
    unfold omegaT omegaPairs
    have h0 : Finset.univ.filter (fun p : Fin 0 × Fin 0 => p.1 < p.2) = ∅ := by
      ext ⟨a, _⟩; exact Fin.elim0 a
    rw [h0, Finset.prod_empty]
  rw [hm, lpMonom_zero, map_one, hom, mul_one, mul_one]

/-- Commutation of `psPi` with right multiplication by `psSwap`-invariant series. -/
lemma psPi_mul_right_symm {n : ℕ} (i : Fin (n - 1)) {G : PS n} (hG : psSwap i G = G) (P : PS n) :
    psPi i (P * G) = psPi i P * G :=
  PowerSeries.ext fun d => by
    rw [psPi, psMapLP_coeff, PowerSeries.coeff_mul, PowerSeries.coeff_mul, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hGx : lpSwap i (PowerSeries.coeff x.2 G) = PowerSeries.coeff x.2 G := by
      have := congrArg (PowerSeries.coeff x.2) hG
      simpa [psSwap] using this
    rw [mul_comm (PowerSeries.coeff x.1 P), piLP_mul_left_symm i hGx, mul_comm, psMapLP_coeff]

lemma swapVar_succ_zero {n : ℕ} (i : Fin (n - 1)) :
    @swapVar (n + 1) ⟨i.val + 1, by omega⟩ (0 : Fin (n + 1)) = 0 := by
  apply swapVar_other
  · intro h; have := congrArg Fin.val h; simp [idx0] at this
  · intro h; have := congrArg Fin.val h; simp [idx1] at this

lemma swapVar_succ_succ {n : ℕ} (i : Fin (n - 1)) (j : Fin n) :
    @swapVar (n + 1) ⟨i.val + 1, by omega⟩ j.succ = (swapVar i j).succ := by
  set i' : Fin ((n + 1) - 1) := ⟨i.val + 1, by omega⟩
  apply Fin.ext
  by_cases h0 : j = idx0 i
  · subst h0
    have h0' : (idx0 i).succ = @idx0 (n + 1) i' := Fin.ext (by simp [idx0, i'])
    rw [h0', swapVar_idx0, swapVar_idx0]; simp [idx1, i']
  · by_cases h1 : j = idx1 i
    · subst h1
      have h1' : (idx1 i).succ = @idx1 (n + 1) i' := Fin.ext (by simp [idx1, i'])
      rw [h1', swapVar_idx1, swapVar_idx1]; simp [idx0, i']
    · have h0' : j.succ ≠ @idx0 (n + 1) i' := fun h => h0 (Fin.ext (by
        have := congrArg Fin.val h; simp [idx0, i'] at this ⊢; omega))
      have h1' : j.succ ≠ @idx1 (n + 1) i' := fun h => h1 (Fin.ext (by
        have := congrArg Fin.val h; simp [idx1, i'] at this ⊢; omega))
      rw [swapVar_other i' j.succ h0' h1', swapVar_other i j h0 h1]

lemma piLP_shiftLP {n : ℕ} (i : Fin (n - 1)) (f : LP n) :
    @piLP (n + 1) ⟨i.val + 1, by omega⟩ (shiftLP f) = shiftLP (piLP i f) := by
  set i' : Fin ((n + 1) - 1) := ⟨i.val + 1, by omega⟩
  refine AddMonoidAlgebra.induction_linear f ?_ ?_ ?_
  · simp
  · intro x y hx hy; simp only [map_add, hx, hy]
  · intro a c
    rw [shiftLP_single, piLP_single, piLP_single, map_smul]; congr 1
    unfold piLPMonom
    have hi0 : @idx0 (n + 1) i' = (idx0 i).succ := Fin.ext (by simp [idx0, i'])
    have hi1 : @idx1 (n + 1) i' = (idx1 i).succ := Fin.ext (by simp [idx1, i'])
    have hu : (Fin.cons (0 : ℤ) a : Exp (n + 1)) (@idx0 (n + 1) i') = a (idx0 i) := by rw [hi0]; rfl
    have hv : (Fin.cons (0 : ℤ) a : Exp (n + 1)) (@idx1 (n + 1) i') = a (idx1 i) := by rw [hi1]; rfl
    dsimp only; rw [hu, hv]
    split_ifs
    · rw [map_sum]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [shiftLP_lpMonom]; congr 1; ext r; refine Fin.cases ?_ ?_ r
      · simp [hi0, hi1, (Fin.succ_ne_zero _).symm]
      · intro j; simp [hi0, hi1, Fin.succ_inj]
    · rw [map_neg, map_sum]; congr 1; refine Finset.sum_congr rfl fun k _ => ?_
      rw [shiftLP_lpMonom]; congr 1; ext r; refine Fin.cases ?_ ?_ r
      · simp [hi0, hi1, (Fin.succ_ne_zero _).symm]
      · intro j; simp [hi0, hi1, Fin.succ_inj]

lemma psPi_shiftPS {n : ℕ} (i : Fin (n - 1)) (P : PS n) :
    @psPi (n + 1) ⟨i.val + 1, by omega⟩ (shiftPS P) = shiftPS (psPi i P) :=
  PowerSeries.ext fun d => by
    rw [psPi, psMapLP_coeff, shiftPS, PowerSeries.coeff_map, PowerSeries.coeff_map, psPi, psMapLP_coeff]
    exact piLP_shiftLP i (PowerSeries.coeff d P)

lemma coeffHead_piLP_succ {n : ℕ} (r : ℤ) (i : Fin (n - 1)) (f : LP (n + 1)) :
    coeffHead r (@piLP (n + 1) ⟨i.val + 1, by omega⟩ f) = piLP i (coeffHead r f) := by
  set i' : Fin ((n + 1) - 1) := ⟨i.val + 1, by omega⟩
  refine AddMonoidAlgebra.induction_linear f ?_ ?_ ?_
  · simp
  · intro x y hx hy; simp only [map_add, hx, hy]
  · intro a c
    rw [piLP_single, coeffHead_single, map_smul, map_smul]; congr 1
    have hi0 : @idx0 (n + 1) i' = (idx0 i).succ := Fin.ext (by simp [idx0, i'])
    have hi1 : @idx1 (n + 1) i' = (idx1 i).succ := Fin.ext (by simp [idx1, i'])
    have hu : a (@idx0 (n + 1) i') = (Fin.tail a) (idx0 i) := by rw [hi0]; rfl
    have hv : a (@idx1 (n + 1) i') = (Fin.tail a) (idx1 i) := by rw [hi1]; rfl
    unfold coeffHeadMonom
    by_cases ha : a 0 = r
    · rw [if_pos ha, piLP_lpMonom]; unfold piLPMonom; dsimp only; rw [hu, hv]
      split_ifs
      · rw [map_sum]; refine Finset.sum_congr rfl fun k _ => ?_
        rw [lpMonom, coeffHead_single, one_smul, coeffHeadMonom]
        rw [if_pos (by simp [hi0, hi1, (Fin.succ_ne_zero _).symm, ha])]
        congr 1; ext j; simp [Fin.tail, hi0, hi1, Fin.succ_inj]
      · rw [map_neg, map_sum]; congr 1; refine Finset.sum_congr rfl fun k _ => ?_
        rw [lpMonom, coeffHead_single, one_smul, coeffHeadMonom]
        rw [if_pos (by simp [hi0, hi1, (Fin.succ_ne_zero _).symm, ha])]
        congr 1; ext j; simp [Fin.tail, hi0, hi1, Fin.succ_inj]
    · rw [if_neg ha, map_zero]; unfold piLPMonom; dsimp only
      split_ifs
      · rw [map_sum]; refine Finset.sum_eq_zero fun k _ => ?_
        rw [lpMonom, coeffHead_single, one_smul, coeffHeadMonom]
        rw [if_neg (by simp [hi0, hi1, (Fin.succ_ne_zero _).symm, ha])]
      · rw [map_neg, map_sum, neg_eq_zero]; refine Finset.sum_eq_zero fun k _ => ?_
        rw [lpMonom, coeffHead_single, one_smul, coeffHeadMonom]
        rw [if_neg (by simp [hi0, hi1, (Fin.succ_ne_zero _).symm, ha])]

lemma psCoeffHead_psPi_succ {n : ℕ} (r : ℤ) (i : Fin (n - 1)) (P : PS (n + 1)) :
    psCoeffHead r (@psPi (n + 1) ⟨i.val + 1, by omega⟩ P) = psPi i (psCoeffHead r P) :=
  PowerSeries.ext fun d => by
    rw [psCoeffHead_coeff, psPi, psMapLP_coeff, psPi, psMapLP_coeff, psCoeffHead_coeff]
    exact coeffHead_piLP_succ r i (PowerSeries.coeff d P)

lemma lpSwap_succ_lpXPow_zero {n : ℕ} (i : Fin (n - 1)) (z : ℤ) :
    @lpSwap (n + 1) ⟨i.val + 1, by omega⟩ (lpXPow 0 z) = lpXPow 0 z := by
  set i' : Fin ((n + 1) - 1) := ⟨i.val + 1, by omega⟩
  rw [lpXPow, lpMonom, lpSwap_single]; congr 1
  ext k; simp only [swapExp_apply, Pi.smul_apply, unitExp, Pi.single_apply]
  by_cases hk : k = 0
  · subst hk; rw [swapVar_succ_zero i]
  · have hne : @swapVar (n + 1) i' k ≠ 0 := fun h => hk (by
      have := congrArg (@swapVar (n + 1) i') h
      rw [swapVar_invol, swapVar_succ_zero i] at this; exact this)
    simp [hk, hne]

lemma elimHead_psPi_succ {n : ℕ} (i : Fin (n - 1)) (P : PS (n + 1)) :
    elimHead n (@psPi (n + 1) ⟨i.val + 1, by omega⟩ P) = psPi i (elimHead n P) := by
  set i' : Fin ((n + 1) - 1) := ⟨i.val + 1, by omega⟩
  unfold elimHead
  have hG : @psSwap (n + 1) i' (PowerSeries.C (lpXInv 0) * headOm n) =
      PowerSeries.C (lpXInv 0) * headOm n := by
    rw [map_mul, psSwap_C, ← lpXPow_neg_one, lpSwap_succ_lpXPow_zero i (-1)]
    congr 1
    unfold headOm; rw [map_prod]
    have hfac : ∀ j : Fin n, @psSwap (n + 1) i' (omegaFac (0 : Fin (n + 1)) j.succ) =
        omegaFac (0 : Fin (n + 1)) (swapVar i j).succ := by
      intro j
      have hrat : @lpSwap (n + 1) i' (lpRatio (0 : Fin (n + 1)) j.succ) =
          lpRatio (0 : Fin (n + 1)) (swapVar i j).succ := by
        rw [lpRatio, lpRatio, lpMonom, lpSwap_single]; congr 1
        ext k; simp only [swapExp_apply, Pi.sub_apply, unitExp, Pi.single_apply]
        have h1 : (@swapVar (n + 1) i' k = 0) ↔ (k = 0) :=
          ⟨fun h => by have := congrArg (@swapVar (n + 1) i') h; rw [swapVar_invol, swapVar_succ_zero i] at this; exact this,
           fun h => by rw [h, swapVar_succ_zero i]⟩
        have h2 : (@swapVar (n + 1) i' k = j.succ) ↔ (k = (swapVar i j).succ) := by
          constructor
          · intro h; have := congrArg (@swapVar (n + 1) i') h
            rw [swapVar_invol, swapVar_succ_succ i j] at this; exact this
          · intro h; rw [h, swapVar_succ_succ i, swapVar_invol]
        by_cases hk0 : k = 0
        · rw [if_pos (h1.mpr hk0), if_pos hk0]
          by_cases hkj : k = (swapVar i j).succ
          · rw [if_pos (h2.mpr hkj), if_pos hkj]
          · rw [if_neg (mt h2.mp hkj), if_neg hkj]
        · rw [if_neg (mt h1.mp hk0), if_neg hk0]
          by_cases hkj : k = (swapVar i j).succ
          · rw [if_pos (h2.mpr hkj), if_pos hkj]
          · rw [if_neg (mt h2.mp hkj), if_neg hkj]
      unfold omegaFac; rw [map_mul, psSwap_C, map_sub, map_one, hrat]
      congr 1; apply PowerSeries.ext; intro d
      simp [psSwap, map_pow, hrat]
    rw [Finset.prod_congr rfl fun j _ => hfac j]
    refine Finset.prod_equiv (Equiv.swap (idx0 i) (idx1 i)) (fun _ => by simp) (fun j _ => ?_)
    have hsw : swapVar i j = Equiv.swap (idx0 i) (idx1 i) j := by
      by_cases h0 : j = idx0 i
      · subst h0; rw [swapVar_idx0, Equiv.swap_apply_left]
      · by_cases h1 : j = idx1 i
        · subst h1; rw [swapVar_idx1, Equiv.swap_apply_right]
        · rw [swapVar_other i j h0 h1, Equiv.swap_apply_of_ne_of_ne h0 h1]
    rw [hsw]
  rw [mul_assoc, ← psPi_mul_right_symm i' hG P, psCoeffHead_psPi_succ 0 i, mul_assoc]

/-- Truncation keeping only monomials with `a 0 ≤ 0`. -/
def truncHeadMonom {n : ℕ} (a : Exp (n + 1)) : LP (n + 1) :=
  if a 0 ≤ 0 then lpMonom a else 0

def truncHeadNonpos (n : ℕ) : LP (n + 1) →ₗ[ℤ] LP (n + 1) where
  toFun f := f.coeff.sum (fun a c => c • truncHeadMonom a)
  map_add' f g := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index']
    · intro a; exact zero_smul ℤ _
    · intro a c₁ c₂; exact add_smul c₁ c₂ _
  map_smul' s f := by
    rw [AddMonoidAlgebra.coeff_smul, RingHom.id_apply]
    rw [Finsupp.sum_of_support_subset (s • f.coeff) Finsupp.support_smul
      (fun a (c : ℤ) => c • truncHeadMonom a) (fun a _ => zero_smul ℤ _)]
    rw [Finsupp.sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [Finsupp.smul_apply, mul_assoc]

lemma truncHeadNonpos_single {n : ℕ} (a : Exp (n + 1)) (c : ℤ) :
    truncHeadNonpos n (AddMonoidAlgebra.single a c) = c • truncHeadMonom a := by
  change (AddMonoidAlgebra.single a c).coeff.sum (fun b d => d • truncHeadMonom b) = _
  rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]

lemma truncHeadNonpos_coeff {n : ℕ} (f : LP (n + 1)) (e : Exp (n + 1)) :
    lpCoeff (truncHeadNonpos n f) e = if e 0 ≤ 0 then lpCoeff f e else 0 := by
  refine AddMonoidAlgebra.induction_linear f ?_ ?_ ?_
  · simp [lpCoeff_zero]
  · intro x y hx hy; rw [map_add, lpCoeff_add, lpCoeff_add, hx, hy]; split_ifs <;> ring
  · intro a c
    rw [truncHeadNonpos_single, truncHeadMonom]
    by_cases ha : a 0 ≤ 0
    · rw [if_pos ha, lpCoeff_smul, lpMonom, lpCoeff_single, lpCoeff_single]
      by_cases h : a = e
      · subst h; rw [if_pos rfl, if_pos ha, if_pos rfl, mul_one]
      · rw [if_neg h, mul_zero]; split_ifs <;> rfl
    · rw [if_neg ha, smul_zero, lpCoeff_zero, lpCoeff_single]
      split_ifs with he h
      · subst h; exact absurd he ha
      · rfl
      · rfl

lemma truncHeadNonpos_mul_shiftLP {n : ℕ} (f : LP (n + 1)) (g : LP n) :
    truncHeadNonpos n (f * shiftLP g) = truncHeadNonpos n f * shiftLP g := by
  refine AddMonoidAlgebra.induction_linear g ?_ ?_ ?_
  · simp
  · intro x y hx hy; rw [map_add, mul_add, map_add, hx, hy, mul_add]
  · intro b d
    refine AddMonoidAlgebra.induction_linear f ?_ ?_ ?_
    · simp
    · intro x y hx hy; rw [add_mul, map_add, hx, hy, map_add, add_mul]
    · intro a c
      rw [shiftLP_single, AddMonoidAlgebra.single_mul_single, truncHeadNonpos_single, truncHeadNonpos_single]
      rw [show AddMonoidAlgebra.single (Fin.cons 0 b) d = d • lpMonom (Fin.cons 0 b) by simp [lpMonom],
        mul_smul_comm, smul_mul_assoc, ← mul_smul, mul_comm d c]
      congr 1; unfold truncHeadMonom
      have h0 : ((a + Fin.cons 0 b) : Exp (n + 1)) 0 = a 0 := by simp
      rw [h0]
      split_ifs
      · rw [lpMonom_mul]
      · rw [zero_mul]

def psTruncHead (n : ℕ) : PS (n + 1) →ₗ[ℤ] PS (n + 1) :=
  psMapLP (truncHeadNonpos n)

lemma psCoeffHead_psTruncHead (n : ℕ) (P : PS (n + 1)) :
    psCoeffHead 0 (psTruncHead n P) = psCoeffHead 0 P :=
  PowerSeries.ext fun d => lp_ext fun e => by
    rw [psCoeffHead_coeff, psCoeffHead_coeff, psTruncHead, psMapLP_coeff, coeffHead_coeff,
      truncHeadNonpos_coeff, coeffHead_coeff, if_pos (by simp)]

lemma psTruncHead_mul_shiftPS (n : ℕ) (P : PS (n + 1)) (Q : PS n) :
    psTruncHead n (P * shiftPS Q) = psTruncHead n P * shiftPS Q :=
  PowerSeries.ext fun d => by
    rw [psTruncHead, psMapLP_coeff, PowerSeries.coeff_mul, PowerSeries.coeff_mul, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [shiftPS, PowerSeries.coeff_map, psMapLP_coeff]
    exact truncHeadNonpos_mul_shiftLP (PowerSeries.coeff x.1 P) (PowerSeries.coeff x.2 Q)

lemma lpRatio_pow_eq {n : ℕ} (i j : Fin n) (s : ℕ) :
    lpRatio i j ^ s = lpMonom ((s : ℤ) • (unitExp i - unitExp j)) := by
  induction s with
  | zero => simp [lpMonom_zero]
  | succ s ih =>
    rw [pow_succ, ih, lpRatio, lpMonom_mul]; congr 1
    rw [Nat.cast_succ, add_smul, one_smul]

lemma omegaFac_coeff_eq {n : ℕ} (i j : Fin n) (d : ℕ) :
    PowerSeries.coeff d (omegaFac i j) = lpRatio i j ^ d - lpRatio i j ^ (d + 1) := by
  unfold omegaFac
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, sub_mul, one_mul, pow_succ']

lemma psTruncHead_mul_omegaFac (n : ℕ) (j : Fin n) (P : PS (n + 1)) :
    psTruncHead n (psTruncHead n P * omegaFac 0 j.succ) =
      psTruncHead n (P * omegaFac 0 j.succ) := by
  apply PowerSeries.ext; intro d; apply lp_ext; intro e
  rw [psTruncHead, psMapLP_coeff, psMapLP_coeff, truncHeadNonpos_coeff, truncHeadNonpos_coeff]
  by_cases he : e 0 ≤ 0
  · rw [if_pos he, if_pos he, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
      lpCoeff_finset_sum, lpCoeff_finset_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [psMapLP_coeff, omegaFac_coeff_eq, mul_sub, mul_sub, lpCoeff_sub, lpCoeff_sub]
    have hpow : ∀ s : ℕ, lpCoeff (truncHeadNonpos n (PowerSeries.coeff x.1 P) * lpRatio (0 : Fin (n + 1)) j.succ ^ s) e =
        lpCoeff (PowerSeries.coeff x.1 P * lpRatio (0 : Fin (n + 1)) j.succ ^ s) e := by
      intro s
      rw [lpRatio_pow_eq, mul_comm _ (lpMonom _), mul_comm _ (lpMonom _),
        lpMonom_mul_coeff, lpMonom_mul_coeff, truncHeadNonpos_coeff, if_pos]
      have h0 : (e - (s : ℤ) • (unitExp (0 : Fin (n + 1)) - unitExp j.succ)) 0 = e 0 - (s : ℤ) := by
        simp [unitExp, (Fin.succ_ne_zero j).symm]
      omega
    rw [hpow x.2, hpow (x.2 + 1)]
  · rw [if_neg he, if_neg he]

lemma psTruncHead_lpXInv_pow_mul_omegaFac (n r : ℕ) (j : Fin n) :
    psTruncHead n (PowerSeries.C (lpXInv (0 : Fin (n + 1)) ^ r) * omegaFac 0 j.succ) =
      PowerSeries.C (lpXInv 0 ^ r) +
        ∑ s ∈ Finset.Icc 1 r,
          psScalar (n + 1) (PowerSeries.X ^ s - PowerSeries.X ^ (s - 1)) *
            PowerSeries.C (lpXInv 0 ^ (r - s) * shiftLP (lpXInv j ^ s)) := by
  apply PowerSeries.ext; intro d
  rw [psTruncHead, psMapLP_coeff, PowerSeries.coeff_C_mul, omegaFac_coeff_eq,
    mul_sub, map_sub, map_add, map_sum]
  have hterm : ∀ s : ℕ,
      lpXInv (0 : Fin (n + 1)) ^ r * lpRatio (0 : Fin (n + 1)) j.succ ^ s =
        lpMonom ((s : ℤ) • (unitExp (0 : Fin (n + 1)) - unitExp j.succ) + (-(r : ℤ)) • unitExp (0 : Fin (n + 1))) := by
    intro s
    rw [lpXInv_pow, lpXPow, lpRatio_pow_eq, lpMonom_mul]
    congr 1; exact add_comm _ _
  have htrunc_s : ∀ s : ℕ,
      truncHeadNonpos n (lpXInv (0 : Fin (n + 1)) ^ r * lpRatio (0 : Fin (n + 1)) j.succ ^ s) =
        if s ≤ r then lpXInv 0 ^ (r - s) * shiftLP (lpXInv j ^ s) else 0 := by
    intro s
    rw [hterm s, lpMonom, truncHeadNonpos_single, one_smul, truncHeadMonom]
    have h0 : (((s : ℤ) • (unitExp (0 : Fin (n + 1)) - unitExp j.succ) +
        (-(r : ℤ)) • unitExp (0 : Fin (n + 1))) : Exp (n + 1)) 0 = (s : ℤ) - (r : ℤ) := by
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, unitExp, Pi.single_apply,
        (Fin.succ_ne_zero j).symm, ↓reduceIte, smul_eq_mul]
      ring
    rw [h0]
    by_cases hsr : s ≤ r
    · rw [if_pos (by omega), if_pos hsr]
      rw [lpXInv_pow, lpXInv_pow, shiftLP_lpXPow, lpXPow, lpXPow, lpMonom_mul]; congr 1
      ext k; refine Fin.cases ?_ ?_ k
      · simp [unitExp, (Fin.succ_ne_zero j).symm]; omega
      · intro l; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, unitExp, Pi.single_apply,
          Fin.succ_ne_zero, ↓reduceIte, Fin.succ_inj, smul_eq_mul]
        by_cases hlj : l = j <;> simp [hlj]
    · rw [if_neg (by omega), if_neg hsr]
  rw [htrunc_s d, htrunc_s (d + 1)]
  have hsum_d : ∀ s ∈ Finset.Icc 1 r,
      PowerSeries.coeff d (psScalar (n + 1) (PowerSeries.X ^ s - PowerSeries.X ^ (s - 1)) *
        PowerSeries.C (lpXInv (0 : Fin (n + 1)) ^ (r - s) * shiftLP (lpXInv j ^ s))) =
      ((if d = s then (1 : ℤ) else 0) - (if d = s - 1 then (1 : ℤ) else 0)) •
        (lpXInv 0 ^ (r - s) * shiftLP (lpXInv j ^ s)) := by
    intro s _
    rw [mul_comm, PowerSeries.coeff_C_mul, psScalar_coeff, map_sub,
      PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow, mul_smul_comm, mul_one]
  rw [Finset.sum_congr rfl hsum_d]
  have hsub_sum :
      ∑ s ∈ Finset.Icc 1 r,
        ((if d = s then (1 : ℤ) else 0) - (if d = s - 1 then (1 : ℤ) else 0)) •
          (lpXInv (0 : Fin (n + 1)) ^ (r - s) * shiftLP (lpXInv j ^ s)) =
      (∑ s ∈ Finset.Icc 1 r, if d = s then lpXInv (0 : Fin (n + 1)) ^ (r - s) * shiftLP (lpXInv j ^ s) else 0) -
      (∑ s ∈ Finset.Icc 1 r, if d = s - 1 then lpXInv (0 : Fin (n + 1)) ^ (r - s) * shiftLP (lpXInv j ^ s) else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [sub_smul]; split_ifs <;> simp
  rw [hsub_sum]
  have hS1 : (∑ s ∈ Finset.Icc 1 r, if d = s then lpXInv (0 : Fin (n + 1)) ^ (r - s) * shiftLP (lpXInv j ^ s) else 0) =
      if 1 ≤ d ∧ d ≤ r then lpXInv 0 ^ (r - d) * shiftLP (lpXInv j ^ d) else 0 := by
    by_cases hd : 1 ≤ d ∧ d ≤ r
    · rw [if_pos hd, Finset.sum_eq_single d]
      · rw [if_pos rfl]
      · intro s _ hne; rw [if_neg (Ne.symm hne)]
      · intro h; exact absurd (Finset.mem_Icc.mpr hd) h
    · rw [if_neg hd]; refine Finset.sum_eq_zero fun s hs => ?_
      rw [Finset.mem_Icc] at hs; rw [if_neg]; intro h; exact hd (h ▸ hs)
  have hS2 : (∑ s ∈ Finset.Icc 1 r, if d = s - 1 then lpXInv (0 : Fin (n + 1)) ^ (r - s) * shiftLP (lpXInv j ^ s) else 0) =
      if d + 1 ≤ r then lpXInv 0 ^ (r - (d + 1)) * shiftLP (lpXInv j ^ (d + 1)) else 0 := by
    by_cases hd : d + 1 ≤ r
    · rw [if_pos hd, Finset.sum_eq_single (d + 1)]
      · rw [if_pos (by omega)]
      · intro s hs hne; rw [Finset.mem_Icc] at hs; rw [if_neg (by omega)]
      · intro h; exact absurd (Finset.mem_Icc.mpr ⟨by omega, hd⟩) h
    · rw [if_neg hd]; refine Finset.sum_eq_zero fun s hs => ?_
      rw [Finset.mem_Icc] at hs; rw [if_neg (by omega)]
  rw [hS1, hS2, PowerSeries.coeff_C]
  cases d with
  | zero =>
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, pow_zero, map_one, mul_one,
      not_le.mpr Nat.zero_lt_one, false_and, zero_sub, zero_add]
    by_cases hr : 1 ≤ r <;> simp [hr, sub_eq_add_neg]
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add, Nat.succ_le_iff, Nat.zero_lt_succ, true_and]

/-- Folding `elimStep j` over `j = start, ..., start + cnt - 1`. -/
def elimFactorsPS (n : ℕ) : (cnt start : ℕ) → (start + cnt ≤ n) → PS (n + 1) → PS (n + 1)
  | 0, _, _, P => P
  | cnt + 1, start, h, P =>
    elimFactorsPS n cnt (start + 1) (by omega)
      (psTruncHead n (P * omegaFac (0 : Fin (n + 1)) (⟨start, by omega⟩ : Fin n).succ))

lemma elimFactorsPS_eq (n cnt start : ℕ) (h : start + cnt ≤ n) (P : PS (n + 1)) :
    elimFactorsPS n cnt start h (psTruncHead n P) =
      psTruncHead n (P * ∏ j ∈ Finset.univ.filter (fun j : Fin n => start ≤ j.val ∧ j.val < start + cnt),
        omegaFac (0 : Fin (n + 1)) j.succ) := by
  induction cnt generalizing start P with
  | zero =>
    have hempty : Finset.univ.filter (fun j : Fin n => start ≤ j.val ∧ j.val < start + 0) = ∅ := by
      ext j; simp
    rw [elimFactorsPS, hempty, Finset.prod_empty, mul_one]
  | succ cnt ih =>
    rw [elimFactorsPS, psTruncHead_mul_omegaFac, ih (start + 1) (by omega) (P * omegaFac 0 (⟨start, by omega⟩ : Fin n).succ)]
    congr 1
    rw [mul_assoc]; congr 1
    set j₀ : Fin n := ⟨start, by omega⟩
    have hnot : j₀ ∉ Finset.univ.filter (fun j : Fin n => start + 1 ≤ j.val ∧ j.val < start + 1 + cnt) := by
      simp [j₀]
    rw [← Finset.prod_insert (f := fun j : Fin n => omegaFac (0 : Fin (n + 1)) j.succ) hnot]
    congr 1; ext j
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, j₀]
    omega

lemma elimFactorsPS_full (n : ℕ) (P : PS (n + 1)) :
    psCoeffHead 0 (elimFactorsPS n n 0 (by omega) (psTruncHead n (P * PowerSeries.C (lpXInv 0)))) =
      elimHead n P := by
  rw [elimFactorsPS_eq]
  have hall : Finset.univ.filter (fun j : Fin n => 0 ≤ j.val ∧ j.val < 0 + n) = Finset.univ := by
    ext j; simp
  rw [hall, psCoeffHead_psTruncHead]; rfl

/-!
### Part 4B: Trie well-formedness, denotation, and soundness
-/

def Trie.WF : ℕ → Trie → Prop
  | _, .empty => True
  | 0, .leaf _ => True
  | _ + 1, .leaf _ => False
  | 0, .node _ _ _ _ _ _ => False
  | m + 1, .node a0 a1 a2 a3 a4 a5 =>
    Trie.WF m a0 ∧ Trie.WF m a1 ∧ Trie.WF m a2 ∧ Trie.WF m a3 ∧ Trie.WF m a4 ∧ Trie.WF m a5

def denoteTrie : (m : ℕ) → Trie → PS m
  | _, .empty => 0
  | 0, .leaf p => psScalar 0 p.toPS
  | _ + 1, .leaf _ => 0
  | 0, .node _ _ _ _ _ _ => 0
  | m + 1, .node a0 a1 a2 a3 a4 a5 =>
    PowerSeries.C (lpXPow 0 (-3)) * shiftPS (denoteTrie m a0) +
    PowerSeries.C (lpXPow 0 (-2)) * shiftPS (denoteTrie m a1) +
    PowerSeries.C (lpXPow 0 (-1)) * shiftPS (denoteTrie m a2) +
    PowerSeries.C (lpXPow 0 0) * shiftPS (denoteTrie m a3) +
    PowerSeries.C (lpXPow 0 1) * shiftPS (denoteTrie m a4) +
    PowerSeries.C (lpXPow 0 2) * shiftPS (denoteTrie m a5)

lemma Trie.eq_empty_of_isEmpty {t : Trie} (h : t.isEmpty = true) : t = .empty := by
  cases t <;> simp [Trie.isEmpty] at h ⊢

lemma Trie.mkNode_wf {m : ℕ} {a0 a1 a2 a3 a4 a5 : Trie}
    (h0 : Trie.WF m a0) (h1 : Trie.WF m a1) (h2 : Trie.WF m a2)
    (h3 : Trie.WF m a3) (h4 : Trie.WF m a4) (h5 : Trie.WF m a5) :
    Trie.WF (m + 1) (Trie.mkNode a0 a1 a2 a3 a4 a5) := by
  unfold Trie.mkNode; split_ifs
  · trivial
  · exact ⟨h0, h1, h2, h3, h4, h5⟩

lemma denoteTrie_mkNode (m : ℕ) (a0 a1 a2 a3 a4 a5 : Trie) :
    denoteTrie (m + 1) (Trie.mkNode a0 a1 a2 a3 a4 a5) =
      denoteTrie (m + 1) (.node a0 a1 a2 a3 a4 a5) := by
  unfold Trie.mkNode; split_ifs with h
  · simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
    rw [Trie.eq_empty_of_isEmpty h0, Trie.eq_empty_of_isEmpty h1, Trie.eq_empty_of_isEmpty h2,
      Trie.eq_empty_of_isEmpty h3, Trie.eq_empty_of_isEmpty h4, Trie.eq_empty_of_isEmpty h5]
    simp [denoteTrie]
  · rfl

lemma Trie.mkLeaf_wf (p : Poly10) : Trie.WF 0 (Trie.mkLeaf p) := by
  unfold Trie.mkLeaf; split_ifs <;> trivial

lemma denoteTrie_mkLeaf (p : Poly10) :
    denoteTrie 0 (Trie.mkLeaf p) = psScalar 0 p.toPS := by
  unfold Trie.mkLeaf; split_ifs with h
  · rw [denoteTrie, Poly10.toPS_eq_zero_of_isZero h, map_zero]
  · rfl

lemma Trie.add_wf : ∀ (m : ℕ) {t1 t2 : Trie}, Trie.WF m t1 → Trie.WF m t2 → Trie.WF m (t1.add t2)
  | _, .empty, _, _, h2 => by simpa [Trie.add] using h2
  | _, .leaf _, .empty, h1, _ => by simpa [Trie.add] using h1
  | _, .node _ _ _ _ _ _, .empty, h1, _ => by simpa [Trie.add] using h1
  | 0, .leaf p1, .leaf p2, _, _ => Trie.mkLeaf_wf _
  | _ + 1, .leaf _, .leaf _, h1, _ => False.elim h1
  | 0, .node _ _ _ _ _ _, .node _ _ _ _ _ _, h1, _ => False.elim h1
  | m + 1, .node a0 a1 a2 a3 a4 a5, .node b0 b1 b2 b3 b4 b5, h1, h2 => by
    rcases h1 with ⟨ha0, ha1, ha2, ha3, ha4, ha5⟩
    rcases h2 with ⟨hb0, hb1, hb2, hb3, hb4, hb5⟩
    exact Trie.mkNode_wf (Trie.add_wf m ha0 hb0) (Trie.add_wf m ha1 hb1)
      (Trie.add_wf m ha2 hb2) (Trie.add_wf m ha3 hb3) (Trie.add_wf m ha4 hb4) (Trie.add_wf m ha5 hb5)
  | 0, .leaf _, .node _ _ _ _ _ _, _, h2 => False.elim h2
  | _ + 1, .leaf _, .node _ _ _ _ _ _, h1, _ => False.elim h1
  | 0, .node _ _ _ _ _ _, .leaf _, h1, _ => False.elim h1
  | _ + 1, .node _ _ _ _ _ _, .leaf _, _, h2 => False.elim h2

lemma denoteTrie_add : ∀ (m : ℕ) {t1 t2 : Trie}, Trie.WF m t1 → Trie.WF m t2 →
    denoteTrie m (t1.add t2) = denoteTrie m t1 + denoteTrie m t2
  | _, .empty, t2, _, _ => by simp [Trie.add, denoteTrie]
  | _, .leaf _, .empty, _, _ => by simp [Trie.add, denoteTrie]
  | _, .node _ _ _ _ _ _, .empty, _, _ => by simp [Trie.add, denoteTrie]
  | 0, .leaf p1, .leaf p2, _, _ => by
    simp only [Trie.add, denoteTrie_mkLeaf, Poly10.toPS_add, map_add, denoteTrie]
  | _ + 1, .leaf _, .leaf _, h1, _ => False.elim h1
  | 0, .node _ _ _ _ _ _, .node _ _ _ _ _ _, h1, _ => False.elim h1
  | m + 1, .node a0 a1 a2 a3 a4 a5, .node b0 b1 b2 b3 b4 b5, h1, h2 => by
    rcases h1 with ⟨ha0, ha1, ha2, ha3, ha4, ha5⟩
    rcases h2 with ⟨hb0, hb1, hb2, hb3, hb4, hb5⟩
    simp only [Trie.add, denoteTrie_mkNode, denoteTrie,
      denoteTrie_add m ha0 hb0, denoteTrie_add m ha1 hb1, denoteTrie_add m ha2 hb2,
      denoteTrie_add m ha3 hb3, denoteTrie_add m ha4 hb4, denoteTrie_add m ha5 hb5,
      map_add, mul_add]
    ring
  | 0, .leaf _, .node _ _ _ _ _ _, _, h2 => False.elim h2
  | _ + 1, .leaf _, .node _ _ _ _ _ _, h1, _ => False.elim h1
  | 0, .node _ _ _ _ _ _, .leaf _, h1, _ => False.elim h1
  | _ + 1, .node _ _ _ _ _ _, .leaf _, _, h2 => False.elim h2

lemma Trie.empty_wf (m : ℕ) : Trie.WF m .empty := by
  cases m <;> trivial

lemma Trie.neg_wf : ∀ (m : ℕ) {t : Trie}, Trie.WF m t → Trie.WF m t.neg
  | m, .empty, _ => Trie.empty_wf m
  | 0, .leaf _, _ => trivial
  | _ + 1, .leaf _, h => False.elim h
  | 0, .node _ _ _ _ _ _, h => False.elim h
  | m + 1, .node _ _ _ _ _ _, ⟨h0, h1, h2, h3, h4, h5⟩ =>
    ⟨Trie.neg_wf m h0, Trie.neg_wf m h1, Trie.neg_wf m h2,
     Trie.neg_wf m h3, Trie.neg_wf m h4, Trie.neg_wf m h5⟩

lemma denoteTrie_neg : ∀ (m : ℕ) {t : Trie}, Trie.WF m t →
    denoteTrie m t.neg = -denoteTrie m t
  | _, .empty, _ => by simp [Trie.neg, denoteTrie]
  | 0, .leaf p, _ => by simp [Trie.neg, denoteTrie, Poly10.toPS_neg]
  | _ + 1, .leaf _, h => False.elim h
  | 0, .node _ _ _ _ _ _, h => False.elim h
  | m + 1, .node a0 a1 a2 a3 a4 a5, ⟨h0, h1, h2, h3, h4, h5⟩ => by
    simp only [Trie.neg, denoteTrie, denoteTrie_neg m h0, denoteTrie_neg m h1,
      denoteTrie_neg m h2, denoteTrie_neg m h3, denoteTrie_neg m h4, denoteTrie_neg m h5,
      map_neg, mul_neg]
    ring

lemma shiftPS_psScalar_mul {m : ℕ} (c : PowerSeries ℤ) (P : PS m) :
    shiftPS (psScalar m c * P) = psScalar (m + 1) c * shiftPS P :=
  PowerSeries.ext fun d => by
    simp only [shiftPS, PowerSeries.coeff_map, PowerSeries.coeff_mul, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [psScalar_coeff, psScalar_coeff, smul_mul_assoc, one_mul, smul_mul_assoc, one_mul]
    exact map_smul shiftLP (PowerSeries.coeff x.1 c) (PowerSeries.coeff x.2 P)

lemma Trie.mapPoly_wf (f : Poly10 → Poly10) : ∀ (m : ℕ) {t : Trie}, Trie.WF m t → Trie.WF m (t.mapPoly f)
  | m, .empty, _ => Trie.empty_wf m
  | 0, .leaf p, _ => Trie.mkLeaf_wf (f p)
  | _ + 1, .leaf _, h => False.elim h
  | 0, .node _ _ _ _ _ _, h => False.elim h
  | m + 1, .node _ _ _ _ _ _, ⟨h0, h1, h2, h3, h4, h5⟩ =>
    Trie.mkNode_wf (Trie.mapPoly_wf f m h0) (Trie.mapPoly_wf f m h1) (Trie.mapPoly_wf f m h2)
      (Trie.mapPoly_wf f m h3) (Trie.mapPoly_wf f m h4) (Trie.mapPoly_wf f m h5)

lemma denoteTrie_mapPoly_diffShift (s : ℕ) : ∀ (m : ℕ) {t : Trie}, Trie.WF m t →
    Mod11Eq (denoteTrie m (t.mapPoly (Poly10.diffShift s)))
      (psScalar m (PowerSeries.X ^ s - PowerSeries.X ^ (s - 1)) * denoteTrie m t)
  | _, .empty, _ => by simp [Trie.mapPoly, denoteTrie]; exact Mod11Eq.refl 0
  | 0, .leaf p, _ => by
    simp only [Trie.mapPoly, denoteTrie_mkLeaf, denoteTrie, ← map_mul]
    exact Mod11Eq.psScalar (Poly10.mod11_diffShift s p)
  | _ + 1, .leaf _, h => False.elim h
  | 0, .node _ _ _ _ _ _, h => False.elim h
  | m + 1, .node a0 a1 a2 a3 a4 a5, ⟨h0, h1, h2, h3, h4, h5⟩ => by
    simp only [Trie.mapPoly, denoteTrie_mkNode, denoteTrie]
    have hstep : ∀ (z : ℤ) (a : Trie), Trie.WF m a →
        Mod11Eq (PowerSeries.C (lpXPow 0 z) * shiftPS (denoteTrie m (a.mapPoly (Poly10.diffShift s))))
          (psScalar (m + 1) (PowerSeries.X ^ s - PowerSeries.X ^ (s - 1)) *
            (PowerSeries.C (lpXPow 0 z) * shiftPS (denoteTrie m a))) := by
      intro z a ha
      have h1 := Mod11Eq.mul (Mod11Eq.refl (PowerSeries.C (lpXPow 0 z)))
        (Mod11Eq.shiftPS (denoteTrie_mapPoly_diffShift s m ha))
      rw [shiftPS_psScalar_mul, mul_left_comm] at h1
      exact h1
    have hall := (((((hstep (-3) a0 h0).add (hstep (-2) a1 h1)).add (hstep (-1) a2 h2)).add
      (hstep 0 a3 h3)).add (hstep 1 a4 h4)).add (hstep 2 a5 h5)
    simpa [mul_add] using hall

lemma Trie.singleChild_wf {m : ℕ} (idx : ℕ) {t : Trie} (ht : Trie.WF m t) :
    Trie.WF (m + 1) (Trie.singleChild idx t) := by
  unfold Trie.singleChild; split_ifs
  · trivial
  · rcases idx with _ | _ | _ | _ | _ | _ | _ <;> simp [Trie.WF, ht]

lemma denoteTrie_singleChild (m idx : ℕ) (hidx : idx < 6) (t : Trie) :
    denoteTrie (m + 1) (Trie.singleChild idx t) =
      PowerSeries.C (lpXPow 0 ((idx : ℤ) - 3)) * shiftPS (denoteTrie m t) := by
  unfold Trie.singleChild; split_ifs with he
  · rw [Trie.eq_empty_of_isEmpty he]; simp [denoteTrie]
  · rcases idx with _ | _ | _ | _ | _ | _ | idx
    · simp [denoteTrie]
    · simp [denoteTrie]
    · simp [denoteTrie]
    · simp [denoteTrie]
    · simp [denoteTrie]
    · simp [denoteTrie]
    · omega

def eUV {m : ℕ} (u v : ℕ) : Exp (m + 2) :=
  fun r => if r = 0 then (u : ℤ) - 3 else if r = 1 then (v : ℤ) - 3 else 0

lemma Trie.singlePair_wf {m : ℕ} (u v : ℕ) {t : Trie} (ht : Trie.WF m t) :
    Trie.WF (m + 2) (Trie.singlePair u v t) :=
  Trie.singleChild_wf u (Trie.singleChild_wf v ht)

lemma denoteTrie_singlePair (m u v : ℕ) (hu : u < 6) (hv : v < 6) (t : Trie) :
    denoteTrie (m + 2) (Trie.singlePair u v t) =
      PowerSeries.C (lpMonom (eUV u v)) * shiftPS (shiftPS (denoteTrie m t)) := by
  unfold Trie.singlePair
  rw [denoteTrie_singleChild (m + 1) u hu, denoteTrie_singleChild m v hv, map_mul, ← mul_assoc]
  congr 1
  have hsh : shiftPS (PowerSeries.C (lpXPow (0 : Fin (m + 1)) ((v : ℤ) - 3))) =
      PowerSeries.C (lpXPow (1 : Fin (m + 2)) ((v : ℤ) - 3)) := by
    change PowerSeries.map (shiftLP (n := m + 1)).toRingHom (PowerSeries.C _) = _
    rw [PowerSeries.map_C]
    exact congrArg PowerSeries.C (shiftLP_lpXPow (0 : Fin (m + 1)) ((v : ℤ) - 3))
  rw [hsh, ← map_mul, lpXPow, lpXPow, lpMonom_mul]
  congr 2; ext r
  refine Fin.cases ?_ ?_ r
  · simp [eUV, unitExp]
  · intro j; refine Fin.cases ?_ ?_ j
    · simp [eUV, unitExp]
    · intro k
      have hne0 : k.succ.succ ≠ (0 : Fin (m + 2)) := Fin.succ_ne_zero _
      have hne1 : k.succ.succ ≠ (1 : Fin (m + 2)) := fun h => Fin.succ_ne_zero k (Fin.succ_injective _ h)
      simp [eUV, unitExp, hne0, hne1]

lemma lpSwap_zero_shiftLP_shiftLP {m : ℕ} (f : LP m) :
    @lpSwap (m + 2) ⟨0, by omega⟩ (shiftLP (shiftLP f)) = shiftLP (shiftLP f) := by
  set z0 : Fin ((m + 2) - 1) := ⟨0, by omega⟩
  refine AddMonoidAlgebra.induction_linear f ?_ ?_ ?_
  · simp
  · intro x y hx hy; simp only [map_add, hx, hy]
  · intro a c
    rw [shiftLP_single, shiftLP_single, lpSwap_single]; congr 1
    ext r; simp only [swapExp_apply]
    refine Fin.cases ?_ ?_ r
    · have hs : @swapVar (m + 2) z0 0 = 1 := by
        have h0 : (0 : Fin (m + 2)) = @idx0 (m + 2) z0 := rfl
        have h1 : (1 : Fin (m + 2)) = @idx1 (m + 2) z0 := rfl
        rw [h0, h1, swapVar_idx0]
      rw [hs]; rfl
    · intro j; refine Fin.cases ?_ ?_ j
      · have hs : @swapVar (m + 2) z0 (Fin.succ 0) = 0 := by
          have h0 : (0 : Fin (m + 2)) = @idx0 (m + 2) z0 := rfl
          have h1 : (Fin.succ (0 : Fin (m + 1)) : Fin (m + 2)) = @idx1 (m + 2) z0 := rfl
          rw [h0, h1, swapVar_idx1]
        rw [hs]; rfl
      · intro k
        have hne0 : k.succ.succ ≠ @idx0 (m + 2) z0 := Fin.succ_ne_zero _
        have hne1 : k.succ.succ ≠ @idx1 (m + 2) z0 := fun h => Fin.succ_ne_zero k (Fin.succ_injective _ h)
        rw [swapVar_other z0 k.succ.succ hne0 hne1]

lemma psSwap_zero_shiftPS_shiftPS {m : ℕ} (P : PS m) :
    @psSwap (m + 2) ⟨0, by omega⟩ (shiftPS (shiftPS P)) = shiftPS (shiftPS P) :=
  PowerSeries.ext fun d => by
    rw [psSwap, shiftPS, shiftPS, PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_map]
    exact lpSwap_zero_shiftLP_shiftLP (PowerSeries.coeff d P)

lemma Trie.piPairRangePos_wf {m : ℕ} (u v : ℕ) {t : Trie} (ht : Trie.WF m t) (k : ℕ) :
    Trie.WF (m + 2) (Trie.piPairRangePos u v t k) := by
  induction k with
  | zero => trivial
  | succ k ih => exact Trie.add_wf (m + 2) (Trie.singlePair_wf _ _ ht) ih

lemma Trie.piPairRangeNeg_wf {m : ℕ} (u v : ℕ) {t : Trie} (ht : Trie.WF m t) (k : ℕ) :
    Trie.WF (m + 2) (Trie.piPairRangeNeg u v t k) := by
  induction k with
  | zero => trivial
  | succ k ih => exact Trie.add_wf (m + 2) (Trie.singlePair_wf _ _ ht) ih

lemma Trie.piPair_wf {m : ℕ} (u v : ℕ) {t : Trie} (ht : Trie.WF m t) :
    Trie.WF (m + 2) (Trie.piPair u v t) := by
  unfold Trie.piPair; split_ifs
  · trivial
  · exact Trie.piPairRangePos_wf u v ht _
  · exact Trie.piPairRangeNeg_wf u v (Trie.neg_wf m ht) _

lemma denoteTrie_piPairRangePos {m : ℕ} (u v : ℕ) (hu : u < 6) (_hv : v < 6)
    {t : Trie} (ht : Trie.WF m t) (N : ℕ) (hN : N ≤ u - v + 1) (hvu : v ≤ u) :
    denoteTrie (m + 2) (Trie.piPairRangePos u v t N) =
      PowerSeries.C (∑ k ∈ Finset.range N, lpMonom (eUV (u - k) (v + k))) *
        shiftPS (shiftPS (denoteTrie m t)) := by
  induction N with
  | zero => simp [Trie.piPairRangePos, denoteTrie]
  | succ k ih =>
    rw [Trie.piPairRangePos, denoteTrie_add (m + 2) (Trie.singlePair_wf _ _ ht) (Trie.piPairRangePos_wf _ _ ht k),
      ih (by omega), denoteTrie_singlePair m (u - k) (v + k) (by omega) (by omega) t,
      Finset.sum_range_succ, map_add, add_mul]
    exact add_comm _ _

lemma denoteTrie_piPairRangeNeg {m : ℕ} (u v : ℕ) (hu : u < 6) (hv : v < 6)
    {t : Trie} (ht : Trie.WF m t) (N : ℕ) (hN : N ≤ v - u - 1) (huv : u < v) :
    denoteTrie (m + 2) (Trie.piPairRangeNeg u v t.neg N) =
      PowerSeries.C (- ∑ k ∈ Finset.range N, lpMonom (eUV (v - 1 - k) (u + 1 + k))) *
        shiftPS (shiftPS (denoteTrie m t)) := by
  induction N with
  | zero => simp [Trie.piPairRangeNeg, denoteTrie]
  | succ k ih =>
    rw [Trie.piPairRangeNeg,
      denoteTrie_add (m + 2) (Trie.singlePair_wf _ _ (Trie.neg_wf m ht))
        (Trie.piPairRangeNeg_wf _ _ (Trie.neg_wf m ht) k),
      ih (by omega), denoteTrie_singlePair m (v - 1 - k) (u + 1 + k) (by omega) (by omega) t.neg,
      denoteTrie_neg m ht, map_neg, map_neg, mul_neg, Finset.sum_range_succ,
      neg_add, map_add, map_neg, map_neg, add_mul, neg_mul, neg_mul]
    exact add_comm _ _

lemma denoteTrie_piPair {m : ℕ} (u v : ℕ) (hu : u < 6) (hv : v < 6)
    {t : Trie} (ht : Trie.WF m t) :
    denoteTrie (m + 2) (Trie.piPair u v t) =
      @psPi (m + 2) ⟨0, by omega⟩ (PowerSeries.C (lpMonom (eUV u v)) * shiftPS (shiftPS (denoteTrie m t))) := by
  set z0 : Fin ((m + 2) - 1) := ⟨0, by omega⟩
  rw [psPi_mul_right_symm z0 (psSwap_zero_shiftPS_shiftPS (denoteTrie m t))]
  have hC : @psPi (m + 2) z0 (PowerSeries.C (lpMonom (eUV u v))) =
      PowerSeries.C (@piLPMonom (m + 2) z0 (eUV u v)) := by
    apply PowerSeries.ext; intro d
    rw [psPi, psMapLP_coeff, PowerSeries.coeff_C, PowerSeries.coeff_C]
    split_ifs
    · exact piLP_lpMonom z0 (eUV u v)
    · exact map_zero _
  rw [hC]
  unfold Trie.piPair
  split_ifs with he hvu
  · rw [Trie.eq_empty_of_isEmpty he]; simp [denoteTrie]
  · rw [denoteTrie_piPairRangePos u v hu hv ht (u - v + 1) le_rfl hvu]
    congr 2; unfold piLPMonom; dsimp only
    have hi0 : @idx0 (m + 2) z0 = 0 := rfl
    have hi1 : @idx1 (m + 2) z0 = 1 := rfl
    have he0 : eUV (m := m) u v 0 = (u : ℤ) - 3 := by simp [eUV]
    have he1 : eUV (m := m) u v 1 = (v : ℤ) - 3 := by simp [eUV]
    rw [hi0, hi1, he0, he1, if_pos (by omega)]
    have hN : (((u : ℤ) - 3) - ((v : ℤ) - 3)).toNat.succ = u - v + 1 := by omega
    rw [hN]; refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    congr 1; ext r; simp only [eUV]
    by_cases hr0 : r = 0
    · simp only [hr0, ↓reduceIte]; omega
    · by_cases hr1 : r = 1
      · simp only [hr1, ↓reduceIte]; omega
      · simp only [hr0, hr1, ↓reduceIte]
  · push Not at hvu
    rw [denoteTrie_piPairRangeNeg u v hu hv ht (v - u - 1) le_rfl hvu]
    congr 2; unfold piLPMonom; dsimp only
    have hi0 : @idx0 (m + 2) z0 = 0 := rfl
    have hi1 : @idx1 (m + 2) z0 = 1 := rfl
    have he0 : eUV (m := m) u v 0 = (u : ℤ) - 3 := by simp [eUV]
    have he1 : eUV (m := m) u v 1 = (v : ℤ) - 3 := by simp [eUV]
    rw [hi0, hi1, he0, he1, if_neg (by omega)]
    have hN : (((v : ℤ) - 3) - ((u : ℤ) - 3) - 1).toNat = v - u - 1 := by omega
    rw [hN]; congr 1; refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    congr 1; ext r; simp only [eUV]
    by_cases hr0 : r = 0
    · simp only [hr0, ↓reduceIte]; omega
    · by_cases hr1 : r = 1
      · simp only [hr1, ↓reduceIte]; omega
      · simp only [hr0, hr1, ↓reduceIte]

lemma Trie.piRow_wf {m : ℕ} (u : ℕ) {t : Trie} (ht : Trie.WF (m + 1) t) :
    Trie.WF (m + 2) (Trie.piRow u t) := by
  cases t with
  | empty => trivial
  | leaf _ => exact False.elim ht
  | node b0 b1 b2 b3 b4 b5 =>
    rcases ht with ⟨h0, h1, h2, h3, h4, h5⟩
    exact Trie.add_wf (m + 2) (Trie.piPair_wf u 0 h0)
      (Trie.add_wf (m + 2) (Trie.piPair_wf u 1 h1)
        (Trie.add_wf (m + 2) (Trie.piPair_wf u 2 h2)
          (Trie.add_wf (m + 2) (Trie.piPair_wf u 3 h3)
            (Trie.add_wf (m + 2) (Trie.piPair_wf u 4 h4) (Trie.piPair_wf u 5 h5)))))

lemma denoteTrie_piRow {m : ℕ} (u : ℕ) (hu : u < 6) {t : Trie} (ht : Trie.WF (m + 1) t) :
    denoteTrie (m + 2) (Trie.piRow u t) =
      @psPi (m + 2) ⟨0, by omega⟩ (PowerSeries.C (lpXPow 0 ((u : ℤ) - 3)) * shiftPS (denoteTrie (m + 1) t)) := by
  cases t with
  | empty => simp [Trie.piRow, denoteTrie]
  | leaf _ => exact False.elim ht
  | node b0 b1 b2 b3 b4 b5 =>
    rcases ht with ⟨h0, h1, h2, h3, h4, h5⟩
    simp only [Trie.piRow]
    rw [denoteTrie_add (m + 2) (Trie.piPair_wf u 0 h0)
          (Trie.add_wf _ (Trie.piPair_wf u 1 h1) (Trie.add_wf _ (Trie.piPair_wf u 2 h2)
            (Trie.add_wf _ (Trie.piPair_wf u 3 h3) (Trie.add_wf _ (Trie.piPair_wf u 4 h4) (Trie.piPair_wf u 5 h5))))),
        denoteTrie_add (m + 2) (Trie.piPair_wf u 1 h1)
          (Trie.add_wf _ (Trie.piPair_wf u 2 h2) (Trie.add_wf _ (Trie.piPair_wf u 3 h3)
            (Trie.add_wf _ (Trie.piPair_wf u 4 h4) (Trie.piPair_wf u 5 h5)))),
        denoteTrie_add (m + 2) (Trie.piPair_wf u 2 h2)
          (Trie.add_wf _ (Trie.piPair_wf u 3 h3) (Trie.add_wf _ (Trie.piPair_wf u 4 h4) (Trie.piPair_wf u 5 h5))),
        denoteTrie_add (m + 2) (Trie.piPair_wf u 3 h3)
          (Trie.add_wf _ (Trie.piPair_wf u 4 h4) (Trie.piPair_wf u 5 h5)),
        denoteTrie_add (m + 2) (Trie.piPair_wf u 4 h4) (Trie.piPair_wf u 5 h5)]
    rw [denoteTrie_piPair u 0 hu (by omega) h0, denoteTrie_piPair u 1 hu (by omega) h1,
        denoteTrie_piPair u 2 hu (by omega) h2, denoteTrie_piPair u 3 hu (by omega) h3,
        denoteTrie_piPair u 4 hu (by omega) h4, denoteTrie_piPair u 5 hu (by omega) h5]
    have hmul : ∀ v : ℕ, v < 6 → ∀ b : Trie,
        PowerSeries.C (lpMonom (eUV u v)) * shiftPS (shiftPS (denoteTrie m b)) =
          PowerSeries.C (lpXPow (0 : Fin (m + 2)) ((u : ℤ) - 3)) *
            shiftPS (PowerSeries.C (lpXPow (0 : Fin (m + 1)) ((v : ℤ) - 3)) * shiftPS (denoteTrie m b)) := by
      intro v hv b
      rw [← denoteTrie_singlePair m u v hu hv b, Trie.singlePair,
        denoteTrie_singleChild (m + 1) u hu, denoteTrie_singleChild m v hv]
    rw [hmul 0 (by omega) b0, hmul 1 (by omega) b1, hmul 2 (by omega) b2,
        hmul 3 (by omega) b3, hmul 4 (by omega) b4, hmul 5 (by omega) b5]
    simp only [denoteTrie, map_add, mul_add]
    have hnorm : ((0 : ℕ) : ℤ) - 3 = -3 ∧ ((1 : ℕ) : ℤ) - 3 = -2 ∧ ((2 : ℕ) : ℤ) - 3 = -1 ∧
        ((3 : ℕ) : ℤ) - 3 = 0 ∧ ((4 : ℕ) : ℤ) - 3 = 1 ∧ ((5 : ℕ) : ℤ) - 3 = 2 := by norm_num
    rw [hnorm.1, hnorm.2.1, hnorm.2.2.1, hnorm.2.2.2.1, hnorm.2.2.2.2.1, hnorm.2.2.2.2.2]
    abel

lemma Trie.pi0_wf {m : ℕ} {t : Trie} (ht : Trie.WF (m + 2) t) :
    Trie.WF (m + 2) (Trie.pi0 t) := by
  cases t with
  | empty => trivial
  | leaf _ => exact False.elim ht
  | node a0 a1 a2 a3 a4 a5 =>
    rcases ht with ⟨h0, h1, h2, h3, h4, h5⟩
    exact Trie.add_wf (m + 2) (Trie.piRow_wf 0 h0)
      (Trie.add_wf (m + 2) (Trie.piRow_wf 1 h1)
        (Trie.add_wf (m + 2) (Trie.piRow_wf 2 h2)
          (Trie.add_wf (m + 2) (Trie.piRow_wf 3 h3)
            (Trie.add_wf (m + 2) (Trie.piRow_wf 4 h4) (Trie.piRow_wf 5 h5)))))

lemma denoteTrie_pi0 {m : ℕ} {t : Trie} (ht : Trie.WF (m + 2) t) :
    denoteTrie (m + 2) (Trie.pi0 t) = @psPi (m + 2) ⟨0, by omega⟩ (denoteTrie (m + 2) t) := by
  cases t with
  | empty => simp [Trie.pi0, denoteTrie]
  | leaf _ => exact False.elim ht
  | node a0 a1 a2 a3 a4 a5 =>
    rcases ht with ⟨h0, h1, h2, h3, h4, h5⟩
    simp only [Trie.pi0]
    rw [denoteTrie_add (m + 2) (Trie.piRow_wf 0 h0)
          (Trie.add_wf _ (Trie.piRow_wf 1 h1) (Trie.add_wf _ (Trie.piRow_wf 2 h2)
            (Trie.add_wf _ (Trie.piRow_wf 3 h3) (Trie.add_wf _ (Trie.piRow_wf 4 h4) (Trie.piRow_wf 5 h5))))),
        denoteTrie_add (m + 2) (Trie.piRow_wf 1 h1)
          (Trie.add_wf _ (Trie.piRow_wf 2 h2) (Trie.add_wf _ (Trie.piRow_wf 3 h3)
            (Trie.add_wf _ (Trie.piRow_wf 4 h4) (Trie.piRow_wf 5 h5)))),
        denoteTrie_add (m + 2) (Trie.piRow_wf 2 h2)
          (Trie.add_wf _ (Trie.piRow_wf 3 h3) (Trie.add_wf _ (Trie.piRow_wf 4 h4) (Trie.piRow_wf 5 h5))),
        denoteTrie_add (m + 2) (Trie.piRow_wf 3 h3)
          (Trie.add_wf _ (Trie.piRow_wf 4 h4) (Trie.piRow_wf 5 h5)),
        denoteTrie_add (m + 2) (Trie.piRow_wf 4 h4) (Trie.piRow_wf 5 h5)]
    rw [denoteTrie_piRow 0 (by omega) h0, denoteTrie_piRow 1 (by omega) h1,
        denoteTrie_piRow 2 (by omega) h2, denoteTrie_piRow 3 (by omega) h3,
        denoteTrie_piRow 4 (by omega) h4, denoteTrie_piRow 5 (by omega) h5]
    simp only [denoteTrie, map_add]
    have hnorm : ((0 : ℕ) : ℤ) - 3 = -3 ∧ ((1 : ℕ) : ℤ) - 3 = -2 ∧ ((2 : ℕ) : ℤ) - 3 = -1 ∧
        ((3 : ℕ) : ℤ) - 3 = 0 ∧ ((4 : ℕ) : ℤ) - 3 = 1 ∧ ((5 : ℕ) : ℤ) - 3 = 2 := by norm_num
    rw [hnorm.1, hnorm.2.1, hnorm.2.2.1, hnorm.2.2.2.1, hnorm.2.2.2.2.1, hnorm.2.2.2.2.2]
    abel

lemma Trie.pi_wf : ∀ (m : ℕ) (i : Fin (m - 1)) {t : Trie}, Trie.WF m t → Trie.WF m (Trie.pi i.val t)
  | 0, i, _, _ => Fin.elim0 i
  | 1, i, _, _ => Fin.elim0 i
  | m + 2, i, t, ht => by
    cases hi : i.val with
    | zero => exact Trie.pi0_wf ht
    | succ k =>
      cases t with
      | empty => trivial
      | leaf _ => exact False.elim ht
      | node a0 a1 a2 a3 a4 a5 =>
        rcases ht with ⟨h0, h1, h2, h3, h4, h5⟩
        have hk : k < (m + 1) - 1 := by have := i.isLt; omega
        exact Trie.mkNode_wf (Trie.pi_wf (m + 1) ⟨k, hk⟩ h0) (Trie.pi_wf (m + 1) ⟨k, hk⟩ h1)
          (Trie.pi_wf (m + 1) ⟨k, hk⟩ h2) (Trie.pi_wf (m + 1) ⟨k, hk⟩ h3)
          (Trie.pi_wf (m + 1) ⟨k, hk⟩ h4) (Trie.pi_wf (m + 1) ⟨k, hk⟩ h5)

lemma denoteTrie_pi : ∀ (m : ℕ) (i : Fin (m - 1)) {t : Trie}, Trie.WF m t →
    denoteTrie m (Trie.pi i.val t) = psPi i (denoteTrie m t)
  | 0, i, _, _ => Fin.elim0 i
  | 1, i, _, _ => Fin.elim0 i
  | m + 2, i, t, ht => by
    cases hi : i.val with
    | zero =>
      have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
      rw [hi0]; exact denoteTrie_pi0 ht
    | succ k =>
      have hk : k < (m + 1) - 1 := by have := i.isLt; omega
      have hieq : i = (⟨k + 1, by omega⟩ : Fin ((m + 2) - 1)) := Fin.ext hi
      rw [hieq]
      cases t with
      | empty => simp [Trie.pi, denoteTrie]
      | leaf _ => exact False.elim ht
      | node a0 a1 a2 a3 a4 a5 =>
        rcases ht with ⟨h0, h1, h2, h3, h4, h5⟩
        simp only [Trie.pi, denoteTrie_mkNode, denoteTrie, map_add]
        have hterm : ∀ (z : ℤ) (a : Trie), Trie.WF (m + 1) a →
            PowerSeries.C (lpXPow (0 : Fin (m + 2)) z) * shiftPS (denoteTrie (m + 1) (Trie.pi k a)) =
              @psPi (m + 2) ⟨k + 1, by omega⟩
                (PowerSeries.C (lpXPow (0 : Fin (m + 2)) z) * shiftPS (denoteTrie (m + 1) a)) := by
          intro z a ha
          have hsymm : @psSwap (m + 2) ⟨k + 1, by omega⟩
              (PowerSeries.C (lpXPow (0 : Fin (m + 2)) z)) =
              PowerSeries.C (lpXPow (0 : Fin (m + 2)) z) := by
            rw [psSwap_C, lpSwap_succ_lpXPow_zero (n := m + 1) ⟨k, hk⟩ z]
          rw [mul_comm (PowerSeries.C (lpXPow (0 : Fin (m + 2)) z)) (shiftPS (denoteTrie (m + 1) a)),
            psPi_mul_right_symm _ hsymm, mul_comm _ (PowerSeries.C _),
            psPi_shiftPS (n := m + 1) ⟨k, hk⟩, denoteTrie_pi (m + 1) ⟨k, hk⟩ ha]
        rw [hterm (-3) a0 h0, hterm (-2) a1 h1, hterm (-1) a2 h2,
            hterm 0 a3 h3, hterm 1 a4 h4, hterm 2 a5 h5]

lemma denoteTrie_dec1 : ∀ (m : ℕ) (j : Fin (m + 1)) {t t' : Trie},
    Trie.WF (m + 1) t → Trie.dec1 j.val t = some t' →
    Trie.WF (m + 1) t' ∧ denoteTrie (m + 1) t' = PowerSeries.C (lpXInv j) * denoteTrie (m + 1) t
  | m, j, .empty, t', _, hdec => by
    simp only [Trie.dec1, Option.some.injEq] at hdec
    subst hdec; exact ⟨Trie.empty_wf _, by simp [denoteTrie]⟩
  | _, _, .leaf _, _, ht, _ => False.elim ht
  | m, j, .node a0 a1 a2 a3 a4 a5, t', ⟨h0, h1, h2, h3, h4, h5⟩, hdec => by
    refine Fin.cases ?_ ?_ j hdec
    · intro hdec
      simp only [Fin.val_zero, Trie.dec1] at hdec
      by_cases ha0 : a0.isEmpty = true
      · simp only [ha0, ↓reduceIte, Option.some.injEq] at hdec; subst hdec
        refine ⟨Trie.mkNode_wf h1 h2 h3 h4 h5 (Trie.empty_wf m), ?_⟩
        rw [denoteTrie_mkNode, Trie.eq_empty_of_isEmpty ha0]
        simp only [denoteTrie, map_zero, mul_zero, zero_add, add_zero, mul_add]
        have hp : ∀ (z : ℤ) (P : PS m),
            PowerSeries.C (lpXInv (0 : Fin (m + 1))) * (PowerSeries.C (lpXPow 0 z) * shiftPS P) =
              PowerSeries.C (lpXPow 0 (z - 1)) * shiftPS P := fun z P => by
          rw [← mul_assoc, ← map_mul, ← lpXPow_neg_one, lpXPow_add]
          congr 2; exact congrArg (lpXPow (0 : Fin (m + 1))) (by ring)
        rw [hp (-2), hp (-1), hp 0, hp 1, hp 2]
        norm_num
      · simp only [ha0, ↓reduceIte, reduceCtorEq] at hdec
    · intro k hdec
      cases m with
      | zero => exact Fin.elim0 k
      | succ m =>
        simp only [Fin.val_succ, Trie.dec1, Option.bind_eq_bind, Option.bind_eq_some_iff,
          Option.some.injEq] at hdec
        rcases hdec with ⟨b0, hb0, b1, hb1, b2, hb2, b3, hb3, b4, hb4, b5, hb5, rfl⟩
        rcases denoteTrie_dec1 m k h0 hb0 with ⟨hw0, hd0⟩
        rcases denoteTrie_dec1 m k h1 hb1 with ⟨hw1, hd1⟩
        rcases denoteTrie_dec1 m k h2 hb2 with ⟨hw2, hd2⟩
        rcases denoteTrie_dec1 m k h3 hb3 with ⟨hw3, hd3⟩
        rcases denoteTrie_dec1 m k h4 hb4 with ⟨hw4, hd4⟩
        rcases denoteTrie_dec1 m k h5 hb5 with ⟨hw5, hd5⟩
        refine ⟨Trie.mkNode_wf hw0 hw1 hw2 hw3 hw4 hw5, ?_⟩
        rw [denoteTrie_mkNode]
        simp only [denoteTrie, hd0, hd1, hd2, hd3, hd4, hd5, map_mul, mul_add]
        have hsh : shiftPS (PowerSeries.C (lpXInv k)) = PowerSeries.C (lpXInv k.succ) := by
          change PowerSeries.map (shiftLP (n := m + 1)).toRingHom (PowerSeries.C _) = _
          rw [PowerSeries.map_C]
          exact congrArg PowerSeries.C (shiftLP_lpXInv k)
        simp only [hsh, mul_left_comm]

lemma denoteTrie_decN (s m : ℕ) (j : Fin (m + 1)) {t t' : Trie}
    (ht : Trie.WF (m + 1) t) (hdec : Trie.decN s j.val t = some t') :
    Trie.WF (m + 1) t' ∧ denoteTrie (m + 1) t' = PowerSeries.C (lpXInv j ^ s) * denoteTrie (m + 1) t := by
  induction s generalizing t with
  | zero =>
    simp only [Trie.decN, Option.some.injEq] at hdec; subst hdec
    exact ⟨ht, by simp⟩
  | succ s ih =>
    simp only [Trie.decN, Option.bind_eq_bind, Option.bind_eq_some_iff] at hdec
    rcases hdec with ⟨t1, ht1, ht'⟩
    rcases denoteTrie_dec1 m j ht ht1 with ⟨hw1, hd1⟩
    rcases ih hw1 ht' with ⟨hw', hd'⟩
    refine ⟨hw', ?_⟩
    rw [hd', hd1, ← mul_assoc, ← map_mul, ← pow_succ]

lemma denoteTrie_mulX0InvTrunc (m : ℕ) {t t' : Trie}
    (ht : Trie.WF (m + 1) t) (hmul : Trie.mulX0InvTrunc t = some t') :
    Trie.WF (m + 1) t' ∧
      denoteTrie (m + 1) t' = psTruncHead m (denoteTrie (m + 1) t * PowerSeries.C (lpXInv 0)) := by
  cases t with
  | empty =>
    simp only [Trie.mulX0InvTrunc, Option.some.injEq] at hmul; subst hmul
    exact ⟨Trie.empty_wf _, by simp [denoteTrie]⟩
  | leaf _ => exact False.elim ht
  | node a0 a1 a2 a3 a4 a5 =>
    rcases ht with ⟨_, h1, h2, h3, h4, _⟩
    simp only [Trie.mulX0InvTrunc] at hmul
    by_cases ha0 : a0.isEmpty = true
    · simp only [ha0, ↓reduceIte, Option.some.injEq] at hmul; subst hmul
      refine ⟨Trie.mkNode_wf h1 h2 h3 h4 (Trie.empty_wf m) (Trie.empty_wf m), ?_⟩
      rw [denoteTrie_mkNode, Trie.eq_empty_of_isEmpty ha0]
      simp only [denoteTrie, map_zero, mul_zero, zero_add, add_zero, add_mul, map_add]
      have hterm : ∀ (z : ℤ) (P : PS m),
          psTruncHead m (PowerSeries.C (lpXPow (0 : Fin (m + 1)) z) * shiftPS P * PowerSeries.C (lpXInv 0)) =
            if z - 1 ≤ 0 then PowerSeries.C (lpXPow 0 (z - 1)) * shiftPS P else 0 := by
        intro z P
        have hr : PowerSeries.C (lpXPow (0 : Fin (m + 1)) z) * shiftPS P * PowerSeries.C (lpXInv 0) =
            PowerSeries.C (lpXPow (0 : Fin (m + 1)) (z - 1)) * shiftPS P := by
          rw [mul_right_comm, ← map_mul, ← lpXPow_neg_one, lpXPow_add, sub_eq_add_neg]
        rw [hr, psTruncHead_mul_shiftPS]
        have hC : psTruncHead m (PowerSeries.C (lpXPow (0 : Fin (m + 1)) (z - 1))) =
            if z - 1 ≤ 0 then PowerSeries.C (lpXPow (0 : Fin (m + 1)) (z - 1)) else 0 := by
          by_cases hle : z - 1 ≤ 0
          · rw [if_pos hle]; apply PowerSeries.ext; intro d
            rw [psTruncHead, psMapLP_coeff, PowerSeries.coeff_C]
            split_ifs
            · conv_lhs => rw [lpXPow, lpMonom]
              rw [truncHeadNonpos_single, one_smul, truncHeadMonom, if_pos (by simpa [unitExp] using hle)]
              rfl
            · exact map_zero _
          · rw [if_neg hle]; apply PowerSeries.ext; intro d
            rw [psTruncHead, psMapLP_coeff, PowerSeries.coeff_C, map_zero]
            split_ifs
            · rw [lpXPow, lpMonom, truncHeadNonpos_single, one_smul, truncHeadMonom,
                if_neg (by simpa [unitExp] using hle)]
            · exact map_zero _
        rw [hC]; split_ifs <;> simp
      rw [hterm (-2), hterm (-1), hterm 0, hterm 1, hterm 2]
      norm_num
    · simp only [ha0, ↓reduceIte, reduceCtorEq] at hmul

lemma denoteTrie_elimFactor (m : ℕ) (j : Fin m) {t t' : Trie}
    (ht : Trie.WF (m + 1) t) (he : Trie.elimFactor j.val t = some t') :
    Trie.WF (m + 1) t' ∧
      Mod11Eq (denoteTrie (m + 1) t') (psTruncHead m (denoteTrie (m + 1) t * omegaFac 0 j.succ)) := by
  cases t with
  | empty =>
    simp only [Trie.elimFactor, Option.some.injEq] at he; subst he
    exact ⟨Trie.empty_wf _, by simp [denoteTrie]; exact Mod11Eq.refl 0⟩
  | leaf _ => exact False.elim ht
  | node a0 a1 a2 a3 a4 a5 =>
    rcases ht with ⟨h0, h1, h2, h3, _, _⟩
    by_cases h45 : (!a4.isEmpty || !a5.isEmpty) = true
    · simp only [Trie.elimFactor, h45, ↓reduceIte, reduceCtorEq] at he
    · simp only [Trie.elimFactor, h45, Bool.false_eq_true, ↓reduceIte] at he
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at h45
      rcases h45 with ⟨ha4, ha5⟩
      cases h01 : Trie.decN 1 j.val (a0.mapPoly (Poly10.diffShift 1)) with
      | none => simp [h01] at he
      | some a0_1 =>
      cases h02 : Trie.decN 2 j.val (a0.mapPoly (Poly10.diffShift 2)) with
      | none => simp [h01, h02] at he
      | some a0_2 =>
      cases h03 : Trie.decN 3 j.val (a0.mapPoly (Poly10.diffShift 3)) with
      | none => simp [h01, h02, h03] at he
      | some a0_3 =>
      cases h11 : Trie.decN 1 j.val (a1.mapPoly (Poly10.diffShift 1)) with
      | none => simp [h01, h02, h03, h11] at he
      | some a1_1 =>
      cases h12 : Trie.decN 2 j.val (a1.mapPoly (Poly10.diffShift 2)) with
      | none => simp [h01, h02, h03, h11, h12] at he
      | some a1_2 =>
      cases h21 : Trie.decN 1 j.val (a2.mapPoly (Poly10.diffShift 1)) with
      | none => simp [h01, h02, h03, h11, h12, h21] at he
      | some a2_1 =>
      simp only [h01, h02, h03, h11, h12, h21, Option.some.injEq] at he
      subst he
      cases m with
      | zero => exact Fin.elim0 j
      | succ m' =>
        rcases denoteTrie_decN 1 m' j (Trie.mapPoly_wf _ _ h0) h01 with ⟨hw01, hd01⟩
        rcases denoteTrie_decN 2 m' j (Trie.mapPoly_wf _ _ h0) h02 with ⟨hw02, hd02⟩
        rcases denoteTrie_decN 3 m' j (Trie.mapPoly_wf _ _ h0) h03 with ⟨hw03, hd03⟩
        rcases denoteTrie_decN 1 m' j (Trie.mapPoly_wf _ _ h1) h11 with ⟨hw11, hd11⟩
        rcases denoteTrie_decN 2 m' j (Trie.mapPoly_wf _ _ h1) h12 with ⟨hw12, hd12⟩
        rcases denoteTrie_decN 1 m' j (Trie.mapPoly_wf _ _ h2) h21 with ⟨hw21, hd21⟩
        have hwn1 := Trie.add_wf _ h1 hw01
        have hwn2 := Trie.add_wf _ h2 (Trie.add_wf _ hw11 hw02)
        have hwn3 := Trie.add_wf _ h3 (Trie.add_wf _ hw21 (Trie.add_wf _ hw12 hw03))
        refine ⟨Trie.mkNode_wf h0 hwn1 hwn2 hwn3 (Trie.empty_wf _) (Trie.empty_wf _), ?_⟩
        rw [denoteTrie_mkNode, Trie.eq_empty_of_isEmpty ha4, Trie.eq_empty_of_isEmpty ha5]
        -- Helper for expanding `C (lpXInv 0 ^ r) * shiftPS Q * omegaFac 0 j.succ` under `psTruncHead`:
        have hfac_r : ∀ (r : ℕ) (Q : PS (m' + 1)),
            psTruncHead (m' + 1) (PowerSeries.C (lpXPow (0 : Fin (m' + 2)) (-(r : ℤ))) * shiftPS Q * omegaFac 0 j.succ) =
              PowerSeries.C (lpXPow 0 (-(r : ℤ))) * shiftPS Q +
                ∑ s ∈ Finset.Icc 1 r,
                  PowerSeries.C (lpXPow 0 (-((r - s : ℕ) : ℤ))) *
                    shiftPS (PowerSeries.C (lpXInv j ^ s) *
                      (psScalar (m' + 1) (PowerSeries.X ^ s - PowerSeries.X ^ (s - 1)) * Q)) := by
          intro r Q
          rw [mul_right_comm, psTruncHead_mul_shiftPS, ← lpXInv_pow, psTruncHead_lpXInv_pow_mul_omegaFac,
            add_mul, Finset.sum_mul, lpXInv_pow]
          refine congrArg (PowerSeries.C (lpXPow 0 (-(r : ℤ))) * shiftPS Q + ·)
            (Finset.sum_congr rfl fun s _ => ?_)
          rw [map_mul shiftPS, shiftPS_psScalar_mul, map_mul PowerSeries.C, lpXInv_pow]
          have hsh : shiftPS (PowerSeries.C (lpXInv j ^ s)) = PowerSeries.C (shiftLP (lpXInv j ^ s)) := by
            change PowerSeries.map (shiftLP (n := m' + 1)).toRingHom (PowerSeries.C _) = _
            rw [PowerSeries.map_C]; rfl
          rw [hsh]
          set A := psScalar (m' + 1 + 1) (PowerSeries.X ^ s - PowerSeries.X ^ (s - 1))
          set B := PowerSeries.C (lpXPow (0 : Fin (m' + 2)) (-((r - s : ℕ) : ℤ)))
          set C := PowerSeries.C (shiftLP (lpXInv j ^ s))
          set D := shiftPS Q
          rw [mul_assoc A (B * C) D, mul_comm A ((B * C) * D), mul_assoc (B * C) D A,
            mul_comm D A, mul_assoc B C (A * D)]
        have hterm_mod : ∀ (s : ℕ) (z : ℤ) (a b : Trie),
            Trie.WF (m' + 1) a →
            denoteTrie (m' + 1) b = PowerSeries.C (lpXInv j ^ s) * denoteTrie (m' + 1) (a.mapPoly (Poly10.diffShift s)) →
            Mod11Eq (PowerSeries.C (lpXPow (0 : Fin (m' + 2)) z) * shiftPS (denoteTrie (m' + 1) b))
              (PowerSeries.C (lpXPow 0 z) * shiftPS (PowerSeries.C (lpXInv j ^ s) *
                (psScalar (m' + 1) (PowerSeries.X ^ s - PowerSeries.X ^ (s - 1)) * denoteTrie (m' + 1) a))) := by
          intro s z a b ha hdb
          rw [hdb]
          exact Mod11Eq.mul (Mod11Eq.refl _)
            (Mod11Eq.shiftPS (Mod11Eq.mul (Mod11Eq.refl _) (denoteTrie_mapPoly_diffShift s (m' + 1) ha)))
        have m01 := hterm_mod 1 (-2) a0 a0_1 h0 hd01
        have m02 := hterm_mod 2 (-1) a0 a0_2 h0 hd02
        have m03 := hterm_mod 3 0 a0 a0_3 h0 hd03
        have m11 := hterm_mod 1 (-1) a1 a1_1 h1 hd11
        have m12 := hterm_mod 2 0 a1 a1_2 h1 hd12
        have m21 := hterm_mod 1 0 a2 a2_1 h2 hd21
        have hRHS :
            psTruncHead (m' + 1) (denoteTrie (m' + 2) (.node a0 a1 a2 a3 .empty .empty) * omegaFac 0 j.succ) =
            PowerSeries.C (lpXPow 0 (-3)) * shiftPS (denoteTrie (m' + 1) a0) +
            (PowerSeries.C (lpXPow 0 (-2)) * shiftPS (denoteTrie (m' + 1) a1) +
             PowerSeries.C (lpXPow 0 (-2)) * shiftPS (PowerSeries.C (lpXInv j ^ 1) *
               (psScalar (m' + 1) (PowerSeries.X ^ 1 - PowerSeries.X ^ 0) * denoteTrie (m' + 1) a0))) +
            (PowerSeries.C (lpXPow 0 (-1)) * shiftPS (denoteTrie (m' + 1) a2) +
             (PowerSeries.C (lpXPow 0 (-1)) * shiftPS (PowerSeries.C (lpXInv j ^ 1) *
               (psScalar (m' + 1) (PowerSeries.X ^ 1 - PowerSeries.X ^ 0) * denoteTrie (m' + 1) a1)) +
              PowerSeries.C (lpXPow 0 (-1)) * shiftPS (PowerSeries.C (lpXInv j ^ 2) *
               (psScalar (m' + 1) (PowerSeries.X ^ 2 - PowerSeries.X ^ 1) * denoteTrie (m' + 1) a0)))) +
            (PowerSeries.C (lpXPow 0 0) * shiftPS (denoteTrie (m' + 1) a3) +
             (PowerSeries.C (lpXPow 0 0) * shiftPS (PowerSeries.C (lpXInv j ^ 1) *
               (psScalar (m' + 1) (PowerSeries.X ^ 1 - PowerSeries.X ^ 0) * denoteTrie (m' + 1) a2)) +
              (PowerSeries.C (lpXPow 0 0) * shiftPS (PowerSeries.C (lpXInv j ^ 2) *
               (psScalar (m' + 1) (PowerSeries.X ^ 2 - PowerSeries.X ^ 1) * denoteTrie (m' + 1) a1)) +
               PowerSeries.C (lpXPow 0 0) * shiftPS (PowerSeries.C (lpXInv j ^ 3) *
               (psScalar (m' + 1) (PowerSeries.X ^ 3 - PowerSeries.X ^ 2) * denoteTrie (m' + 1) a0))))) := by
          simp only [denoteTrie, map_zero, mul_zero, add_zero, add_mul, map_add]
          have hIcc3 : Finset.Icc 1 3 = {1, 2, 3} := by decide
          have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
          have hIcc1 : Finset.Icc 1 1 = {1} := by decide
          have hIcc0 : Finset.Icc 1 0 = ∅ := by decide
          have e3 := hfac_r 3 (denoteTrie (m' + 1) a0)
          have e2 := hfac_r 2 (denoteTrie (m' + 1) a1)
          have e1 := hfac_r 1 (denoteTrie (m' + 1) a2)
          have e0 := hfac_r 0 (denoteTrie (m' + 1) a3)
          rw [hIcc3, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at e3
          rw [hIcc2, Finset.sum_insert (by decide), Finset.sum_singleton] at e2
          rw [hIcc1, Finset.sum_singleton] at e1
          rw [hIcc0, Finset.sum_empty, add_zero] at e0
          have hc0 : -((0 : ℕ) : ℤ) = 0 := rfl
          have hc1 : -((1 : ℕ) : ℤ) = -1 := rfl
          have hc2 : -((2 : ℕ) : ℤ) = -2 := rfl
          have hc3 : -((3 : ℕ) : ℤ) = -3 := rfl
          simp only [show (3 - 1 : ℕ) = 2 from rfl, show (3 - 2 : ℕ) = 1 from rfl,
            show (3 - 3 : ℕ) = 0 from rfl, hc0, hc1, hc2, hc3] at e3 e2 e1 e0
          rw [e3, e2, e1, e0]
          have hadd10 : ∀ (x0 y0 y1 z0 z1 z2 w0 w1 w2 w3 : PS (m' + 2)),
              (x0 + (y1 + (z2 + w3))) + (y0 + (z1 + w2)) + (z0 + w1) + w0 =
                x0 + (y0 + y1) + (z0 + (z1 + z2)) + (w0 + (w1 + (w2 + w3))) := by
            intros; abel
          exact hadd10 _ _ _ _ _ _ _ _ _ _
        rw [hRHS]
        simp only [denoteTrie, map_zero, mul_zero, add_zero,
          denoteTrie_add _ h1 hw01, denoteTrie_add _ h2 (Trie.add_wf _ hw11 hw02),
          denoteTrie_add _ hw11 hw02,
          denoteTrie_add _ h3 (Trie.add_wf _ hw21 (Trie.add_wf _ hw12 hw03)),
          denoteTrie_add _ hw21 (Trie.add_wf _ hw12 hw03),
          denoteTrie_add _ hw12 hw03, map_add, mul_add]
        exact (((Mod11Eq.refl _).add ((Mod11Eq.refl _).add m01)).add
          ((Mod11Eq.refl _).add (m11.add m02))).add
          ((Mod11Eq.refl _).add (m21.add (m12.add m03)))

lemma denoteTrie_elimFactorsLoop (m cnt start : ℕ) (h : start + cnt ≤ m)
    {t t' : Trie} {P : PS (m + 1)}
    (ht : Trie.WF (m + 1) t) (hmod : Mod11Eq (denoteTrie (m + 1) t) P)
    (he : Trie.elimFactorsLoop cnt start t = some t') :
    Trie.WF (m + 1) t' ∧ Mod11Eq (denoteTrie (m + 1) t') (elimFactorsPS m cnt start h P) := by
  induction cnt generalizing start t P with
  | zero =>
    simp only [Trie.elimFactorsLoop, Option.some.injEq] at he; subst he
    exact ⟨ht, hmod⟩
  | succ cnt ih =>
    simp only [Trie.elimFactorsLoop, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    rcases he with ⟨t1, ht1, ht'⟩
    have hj : start < m := by omega
    rcases denoteTrie_elimFactor m ⟨start, hj⟩ ht ht1 with ⟨hw1, hm1⟩
    have hm1' : Mod11Eq (denoteTrie (m + 1) t1)
        (psTruncHead m (P * omegaFac 0 (⟨start, hj⟩ : Fin m).succ)) :=
      hm1.trans ((hmod.mul (Mod11Eq.refl _)).psMapLP _)
    exact ih (start + 1) (by omega) hw1 hm1' ht'

lemma denoteTrie_dropHeadZero (m : ℕ) {t t' : Trie}
    (ht : Trie.WF (m + 1) t) (hd : Trie.dropHeadZero t = some t') :
    Trie.WF m t' ∧ denoteTrie m t' = psCoeffHead 0 (denoteTrie (m + 1) t) := by
  cases t with
  | empty =>
    simp only [Trie.dropHeadZero, Option.some.injEq] at hd; subst hd
    exact ⟨Trie.empty_wf m, by simp [denoteTrie]⟩
  | leaf _ => exact False.elim ht
  | node a0 a1 a2 a3 a4 a5 =>
    rcases ht with ⟨_, _, _, h3, _, _⟩
    simp only [Trie.dropHeadZero, Option.some.injEq] at hd; subst hd
    refine ⟨h3, ?_⟩
    simp only [denoteTrie, map_add, psCoeffHead_lpXPow_mul_shiftPS]
    norm_num

lemma denoteTrie_elimHead (m : ℕ) {t t' : Trie} {P : PS (m + 1)}
    (ht : Trie.WF (m + 1) t) (hmod : Mod11Eq (denoteTrie (m + 1) t) P)
    (he : Trie.elimHead m t = some t') :
    Trie.WF m t' ∧ Mod11Eq (denoteTrie m t') (elimHead m P) := by
  simp only [Trie.elimHead, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
  rcases he with ⟨t1, ht1, t2, ht2, ht'⟩
  rcases denoteTrie_mulX0InvTrunc m ht ht1 with ⟨hw1, hd1⟩
  have hm1 : Mod11Eq (denoteTrie (m + 1) t1) (psTruncHead m (P * PowerSeries.C (lpXInv 0))) := by
    rw [hd1]; exact (hmod.mul (Mod11Eq.refl _)).psMapLP _
  rcases denoteTrie_elimFactorsLoop m m 0 (by omega) hw1 hm1 ht2 with ⟨hw2, hm2⟩
  rcases denoteTrie_dropHeadZero m hw2 ht' with ⟨hw', hd'⟩
  refine ⟨hw', ?_⟩
  rw [hd', ← elimFactorsPS_full m P]
  exact hm2.psCoeffHead 0

/-!
### Part 4C: Connecting `demazureKey alpha14` to `evalAllTrie`
-/

def applyPisPS (m : ℕ) (ops : List ℕ) (P : PS m) : PS m :=
  ops.foldl (fun Q i => if h : i < m - 1 then psPi ⟨i, h⟩ Q else Q) P

lemma applyPisPS_append (m : ℕ) (ops1 ops2 : List ℕ) (P : PS m) :
    applyPisPS m (ops1 ++ ops2) P = applyPisPS m ops2 (applyPisPS m ops1 P) :=
  List.foldl_append

lemma elimHead_applyPisPS_shift (m : ℕ) (ops : List ℕ) (P : PS (m + 1)) :
    elimHead m (applyPisPS (m + 1) (ops.map (· + 1)) P) =
      applyPisPS m ops (elimHead m P) := by
  induction ops generalizing P with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.map_cons, applyPisPS, List.foldl_cons] at ih ⊢
    by_cases h : i < m - 1
    · have h' : i + 1 < (m + 1) - 1 := by omega
      rw [dif_pos h', dif_pos h, ih, elimHead_psPi_succ ⟨i, h⟩ P]
    · have h' : ¬ i + 1 < (m + 1) - 1 := by omega
      rw [dif_neg h', dif_neg h, ih]

lemma denoteTrie_applyPisTrie (m : ℕ) (ops : List ℕ) (hbound : ∀ i ∈ ops, i < m - 1)
    {t : Trie} (ht : Trie.WF m t) :
    Trie.WF m (applyPisTrie ops t) ∧
      denoteTrie m (applyPisTrie ops t) = applyPisPS m ops (denoteTrie m t) := by
  induction ops generalizing t with
  | nil => exact ⟨ht, rfl⟩
  | cons i rest ih =>
    have hi : i < m - 1 := hbound i (List.mem_cons_self ..)
    have hrest : ∀ j ∈ rest, j < m - 1 := fun j hj => hbound j (List.mem_cons_of_mem i hj)
    simp only [applyPisTrie, applyPisPS, List.foldl_cons, dif_pos hi]
    rcases ih hrest (Trie.pi_wf m ⟨i, hi⟩ ht) with ⟨hw, hd⟩
    rw [denoteTrie_pi m ⟨i, hi⟩ ht] at hd
    exact ⟨hw, hd⟩

lemma denoteTrie_stageStep (m : ℕ) (ops : List ℕ) (hbound : ∀ i ∈ ops, i < m)
    {t t' : Trie} {P : PS (m + 1)}
    (ht : Trie.WF (m + 1) t) (hmod : Mod11Eq (denoteTrie (m + 1) t) P)
    (hstep : stageStepTrie ops m t = some t') :
    Trie.WF m t' ∧ Mod11Eq (denoteTrie m t') (elimHead m (applyPisPS (m + 1) ops P)) := by
  rcases denoteTrie_applyPisTrie (m + 1) ops (by simpa using hbound) ht with ⟨hw1, hd1⟩
  have hmod1 : Mod11Eq (denoteTrie (m + 1) (applyPisTrie ops t)) (applyPisPS (m + 1) ops P) := by
    rw [hd1]
    clear hd1 hw1 hstep
    induction ops generalizing t P with
    | nil => exact hmod
    | cons i rest ih =>
      simp only [applyPisPS, List.foldl_cons]
      have h1 : ∀ (Q₁ Q₂ : PS (m + 1)), Mod11Eq Q₁ Q₂ →
          Mod11Eq (if h : i < (m + 1) - 1 then psPi ⟨i, h⟩ Q₁ else Q₁)
            (if h : i < (m + 1) - 1 then psPi ⟨i, h⟩ Q₂ else Q₂) := by
        intro Q₁ Q₂ hQ; split_ifs
        · exact hQ.psMapLP _
        · exact hQ
      -- Apply directly by induction on `rest` over arbitrary `Q₁, Q₂`:
      have hfold : ∀ (L : List ℕ) (Q₁ Q₂ : PS (m + 1)), Mod11Eq Q₁ Q₂ →
          Mod11Eq (applyPisPS (m + 1) L Q₁) (applyPisPS (m + 1) L Q₂) := by
        intro L; induction L with
        | nil => intro _ _ hQ; exact hQ
        | cons j L' ihL =>
          intro Q₁ Q₂ hQ
          simp only [applyPisPS, List.foldl_cons]
          apply ihL; split_ifs
          · exact hQ.psMapLP _
          · exact hQ
      exact hfold rest _ _ (h1 _ _ hmod)
  exact denoteTrie_elimHead m hw1 hmod1 hstep

lemma toLP_demazureKey_antitone {n : ℕ} {a : Fin n → ℕ} (ha : Antitone (natToExp a)) :
    toLP n (demazureKey a) = lpMonom (natToExp a) := by
  rw [← E_id_constantCoeff_eq_demazureKey, E_id_antitone ha, PowerSeries.constantCoeff_C]

lemma toLP_demazureKey_ascent {n : ℕ} {a : Fin n → ℕ} (i : Fin (n - 1))
    (h : a (idx0 i) < a (idx1 i)) :
    toLP n (demazureKey a) = piLP i (toLP n (demazureKey (fun k => a (swapVar i k)))) := by
  rw [← E_id_constantCoeff_eq_demazureKey, ← E_id_constantCoeff_eq_demazureKey]
  have h1 : (natToExp a) (idx0 i) < (natToExp a) (idx1 i) := Int.ofNat_lt.mpr h
  rw [E_id_ascent i h1, opTtilde_constantCoeff]
  rfl

lemma swapAscent_sound : ∀ (i : ℕ) (L L' : List ℕ),
    swapAscent i L = some L' →
      i + 1 < L.length ∧ L'.length = L.length ∧
      L'.getD i 0 < L'.getD (i + 1) 0 ∧
      (∀ k : ℕ, L'.getD k 0 =
        if k = i then L.getD (i + 1) 0 else if k = i + 1 then L.getD i 0 else L.getD k 0)
  | 0, [], _, h => by simp [swapAscent] at h
  | 0, [_], _, h => by simp [swapAscent] at h
  | 0, a :: b :: rest, L', h => by
    simp only [swapAscent] at h
    split_ifs at h with hba
    simp only [Option.some.injEq] at h; subst h
    refine ⟨by simp, rfl, by simpa using hba, fun k => ?_⟩
    cases k with
    | zero => simp
    | succ k => cases k <;> simp
  | i + 1, [], _, h => by simp [swapAscent] at h
  | i + 1, x :: rest, L', h => by
    simp only [swapAscent] at h
    cases hs : swapAscent i rest with
    | none => simp [hs] at h
    | some rest' =>
      simp only [hs, Option.some.injEq] at h; subst h
      rcases swapAscent_sound i rest rest' hs with ⟨hilt, hlen, hasc, hget⟩
      refine ⟨by simp; omega, by simp [hlen], by simpa using hasc, fun k => ?_⟩
      cases k with
      | zero => simp
      | succ k =>
        simp only [List.getD_cons_succ, Nat.succ.injEq]
        exact hget k

lemma checkAscentChainList_sound (n : ℕ) (ops : List ℕ) (L L' : List ℕ) (hL : L.length = n)
    (h : checkAscentChainList ops L = some L') :
    L'.length = n ∧
      PowerSeries.C (toLP n (demazureKey (fun k : Fin n => L'.getD k.val 0))) =
        applyPisPS n ops (PowerSeries.C (toLP n (demazureKey (fun k : Fin n => L.getD k.val 0)))) := by
  induction ops generalizing L with
  | nil =>
    simp only [checkAscentChainList, Option.some.injEq] at h; subst h
    exact ⟨hL, rfl⟩
  | cons i rest ih =>
    simp only [checkAscentChainList] at h
    cases hs : swapAscent i L with
    | none => simp [hs] at h
    | some L1 =>
      simp only [hs] at h
      rcases swapAscent_sound i L L1 hs with ⟨hilt, hL1len, hasc, hget⟩
      have hL1n : L1.length = n := hL1len.trans hL
      rcases ih L1 hL1n h with ⟨hlen1, heq1⟩
      have hi' : i < n - 1 := by omega
      set idx : Fin (n - 1) := ⟨i, hi'⟩
      have hget_sw : ∀ k : Fin n, L1.getD k.val 0 = L.getD (swapVar idx k).val 0 := by
        intro k
        rw [hget k.val]
        by_cases h0 : k = idx0 idx
        · subst h0; rw [swapVar_idx0]; simp [idx0, idx1, idx]
        · by_cases h1 : k = idx1 idx
          · subst h1; rw [swapVar_idx1]; simp [idx0, idx1, idx]
          · have hne0 : k.val ≠ i := fun e => h0 (Fin.ext (by simp [idx0, idx, e]))
            have hne1 : k.val ≠ i + 1 := fun e => h1 (Fin.ext (by simp [idx1, idx, e]))
            rw [if_neg hne0, if_neg hne1, swapVar_other idx k h0 h1]
      have hasc' : L1.getD (idx0 idx).val 0 < L1.getD (idx1 idx).val 0 := hasc
      have hstep : PowerSeries.C (toLP n (demazureKey (fun k : Fin n => L1.getD k.val 0))) =
          psPi idx (PowerSeries.C (toLP n (demazureKey (fun k : Fin n => L.getD k.val 0)))) := by
        rw [toLP_demazureKey_ascent idx hasc']
        have hback : (fun k : Fin n => L1.getD (swapVar idx k).val 0) =
            (fun k : Fin n => L.getD k.val 0) := by
          funext k; rw [hget_sw (swapVar idx k), swapVar_invol]
        rw [hback]
        apply PowerSeries.ext; intro d
        rw [psPi, psMapLP_coeff, PowerSeries.coeff_C, PowerSeries.coeff_C]
        split_ifs
        · rfl
        · exact (map_zero _).symm
      refine ⟨hlen1, ?_⟩
      rw [heq1, hstep]
      simp only [applyPisPS, List.foldl_cons, dif_pos hi', idx]

lemma denoteTrie_fromExps : ∀ (L : List ℕ) (_hL : ∀ x ∈ L, x < 6),
    Trie.WF L.length (Trie.fromExps L) ∧
      denoteTrie L.length (Trie.fromExps L) =
        PowerSeries.C (lpMonom (fun r : Fin L.length => ((L[r] : ℕ) : ℤ) - 3))
  | [], _ => ⟨trivial, by
      simp only [Trie.fromExps, List.length_nil, denoteTrie, Poly10.toPS_one, map_one]
      have h0 : (fun r : Fin 0 => ((([][r] : ℕ) : ℤ) - 3)) = (0 : Exp 0) := Subsingleton.elim _ _
      rw [h0, lpMonom_zero, map_one]⟩
  | x :: xs, hL => by
    have hx : x < 6 := hL x (List.mem_cons_self ..)
    have hxs : ∀ y ∈ xs, y < 6 := fun y hy => hL y (List.mem_cons_of_mem x hy)
    rcases denoteTrie_fromExps xs hxs with ⟨hw, hd⟩
    refine ⟨Trie.singleChild_wf x hw, ?_⟩
    simp only [Trie.fromExps, List.length_cons]
    rw [denoteTrie_singleChild xs.length x hx, hd]
    have hsh : shiftPS (PowerSeries.C (lpMonom (fun r : Fin xs.length => ((xs[r] : ℕ) : ℤ) - 3))) =
        PowerSeries.C (shiftLP (lpMonom (fun r : Fin xs.length => ((xs[r] : ℕ) : ℤ) - 3))) := by
      change PowerSeries.map (shiftLP (n := xs.length)).toRingHom (PowerSeries.C _) = _
      rw [PowerSeries.map_C]; rfl
    rw [hsh, ← map_mul, shiftLP_lpMonom, lpXPow, lpMonom_mul]
    congr 2; ext r
    refine Fin.cases ?_ ?_ r
    · simp [unitExp]
    · intro j; simp [unitExp]

lemma initTrie_sound :
    Trie.WF 14 initTrie ∧ denoteTrie 14 initTrie = PowerSeries.C (lpMonom (natToExp alphaPlus)) := by
  have h := denoteTrie_fromExps [5, 5, 5, 5, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3] (by decide)
  refine ⟨h.1, ?_⟩
  change denoteTrie ([5, 5, 5, 5, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3].length)
    (Trie.fromExps [5, 5, 5, 5, 5, 4, 4, 4, 4, 3, 3, 3, 3, 3]) = _
  rw [h.2]; congr 2; ext r
  fin_cases r <;> rfl

lemma stage_advance (r : ℕ) (hr : r < 14) {t t' : Trie} {P : PS (r + 1)}
    (ht : Trie.WF (r + 1) t) (hmod : Mod11Eq (denoteTrie (r + 1) t) P)
    (hbound : ∀ i ∈ stageOps ⟨13 - r, by omega⟩, i < r)
    (hstep : stageStepTrie (stageOps ⟨13 - r, by omega⟩) r t = some t') :
    Trie.WF r t' ∧
      Mod11EqZ
        (pairT (r + 1) (applyPisPS (r + 1) (shiftedTailOps (r + 1)) P) (PowerSeries.C (lpMonom (fun _ => -1))))
        (pairT r (applyPisPS r (shiftedTailOps r) (denoteTrie r t')) (PowerSeries.C (lpMonom (fun _ => -1)))) := by
  rcases denoteTrie_stageStep r (stageOps ⟨13 - r, by omega⟩) hbound ht hmod hstep with ⟨hw', hmod'⟩
  refine ⟨hw', ?_⟩
  have htail : shiftedTailOps (r + 1) =
      stageOps ⟨13 - r, by omega⟩ ++ (shiftedTailOps r).map (· + 1) := by
    have hk : 14 - (r + 1) = 13 - r := by omega
    simp [shiftedTailOps, hk, show 13 - r < 14 by omega]
  rw [htail, applyPisPS_append, pairT_eq_pairT_elimHead, elimHead_applyPisPS_shift]
  have hfold : ∀ (L : List ℕ) (Q₁ Q₂ : PS r), Mod11Eq Q₁ Q₂ →
      Mod11Eq (applyPisPS r L Q₁) (applyPisPS r L Q₂) := by
    intro L; induction L with
    | nil => intro _ _ hQ; exact hQ
    | cons j L' ihL =>
      intro Q₁ Q₂ hQ
      simp only [applyPisPS, List.foldl_cons]
      apply ihL; split_ifs
      · exact hQ.psMapLP _
      · exact hQ
  have hmod_arg := hfold (shiftedTailOps r) _ _ hmod'.symm
  unfold pairT
  exact ((hmod_arg.mul (Mod11Eq.refl _)).mul (Mod11Eq.refl _)).psConstTerm

theorem pairT_alpha14_coeff_10 :
    PowerSeries.coeff 10
      (pairT 14 (PowerSeries.C (toLP 14 (demazureKey alpha14)))
        (PowerSeries.C (lpMonom (fun _ => -1)))) = -1 := by
  have hkey : PowerSeries.C (toLP 14 (demazureKey alpha14)) =
      applyPisPS 14 (shiftedTailOps 14) (denoteTrie 14 initTrie) := by
    rcases checkAscentChainList_sound 14 _ _ _ rfl checkAscentChain_alpha14 with ⟨_, hcs⟩
    have ha14 : (fun k : Fin 14 => [0, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 2].getD k.val 0) = alpha14 := by
      funext k; fin_cases k <;> rfl
    have hap : (fun k : Fin 14 => [2, 2, 2, 2, 2, 1, 1, 1, 1, 0, 0, 0, 0, 0].getD k.val 0) = alphaPlus := by
      funext k; fin_cases k <;> rfl
    rw [ha14, hap, toLP_demazureKey_antitone alphaPlus_antitone, ← initTrie_sound.2] at hcs
    exact hcs
  rw [hkey]
  have heval := evalAllTrie_eq
  simp only [evalAllTrie, Option.bind_eq_bind, Option.bind_eq_some_iff] at heval
  rcases heval with ⟨t0, h0, t1, h1, t2, h2, t3, h3, t4, h4, t5, h5, t6, h6,
    t7, h7, t8, h8, t9, h9, t10, h10, t11, h11, t12, h12, h13⟩
  rcases stage_advance 13 (by omega) initTrie_sound.1 (Mod11Eq.refl _) (by decide) h0 with ⟨w0, m0⟩
  rcases stage_advance 12 (by omega) w0 (Mod11Eq.refl _) (by decide) h1 with ⟨w1, m1⟩
  rcases stage_advance 11 (by omega) w1 (Mod11Eq.refl _) (by decide) h2 with ⟨w2, m2⟩
  rcases stage_advance 10 (by omega) w2 (Mod11Eq.refl _) (by decide) h3 with ⟨w3, m3⟩
  rcases stage_advance 9 (by omega) w3 (Mod11Eq.refl _) (by decide) h4 with ⟨w4, m4⟩
  rcases stage_advance 8 (by omega) w4 (Mod11Eq.refl _) (by decide) h5 with ⟨w5, m5⟩
  rcases stage_advance 7 (by omega) w5 (Mod11Eq.refl _) (by decide) h6 with ⟨w6, m6⟩
  rcases stage_advance 6 (by omega) w6 (Mod11Eq.refl _) (by decide) h7 with ⟨w7, m7⟩
  rcases stage_advance 5 (by omega) w7 (Mod11Eq.refl _) (by decide) h8 with ⟨w8, m8⟩
  rcases stage_advance 4 (by omega) w8 (Mod11Eq.refl _) (by decide) h9 with ⟨w9, m9⟩
  rcases stage_advance 3 (by omega) w9 (Mod11Eq.refl _) (by decide) h10 with ⟨w10, m10⟩
  rcases stage_advance 2 (by omega) w10 (Mod11Eq.refl _) (by decide) h11 with ⟨w11, m11⟩
  rcases stage_advance 1 (by omega) w11 (Mod11Eq.refl _) (by decide) h12 with ⟨w12, m12⟩
  rcases stage_advance 0 (by omega) w12 (Mod11Eq.refl _) (by decide) h13 with ⟨_, m13⟩
  have mall := m0.trans (m1.trans (m2.trans (m3.trans (m4.trans (m5.trans (m6.trans
    (m7.trans (m8.trans (m9.trans (m10.trans (m11.trans (m12.trans m13))))))))))))
  have h10 := mall 10 (by omega)
  rw [h10]
  simp only [shiftedTailOps, applyPisPS, List.foldl_nil, pairT_zero_eq_psConstTerm,
    denoteTrie, psConstTerm_coeff, psScalar_coeff, lpCoeff_smul, Poly10.coeff_toPS]
  rw [← lpMonom_zero, lpMonom, lpCoeff_single, if_pos rfl, mul_one, dif_pos (by omega)]
  rfl

end

end Arxiv250609015

/-!
## Section 5: Disproof of Conjecture 6.6.1 (arXiv:2506.09015)
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2506_09015.main) := by
  intro hmain
  have hnonneg := Arxiv250609015.isAtomPositive_pair0_nonneg
    (Arxiv250609015.alpha14 ∘ finCongr (Arxiv250609015.totalRows_nu 14)) 81
    (hmain (Arxiv250609015.nu 14))
  have heq := Arxiv250609015.pair0_mvCoeffT_flaggedLLT_nu 14
    Arxiv250609015.alpha14 Arxiv250609015.alpha14_sum 81 (by decide)
  rw [heq, show Nat.choose 14 2 - 81 = 10 from rfl, Arxiv250609015.pairT_alpha14_coeff_10] at hnonneg
  omega
