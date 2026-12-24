import OMAStatements.S_mo_390987
import Mathlib

open OMA.S_mo_390987
open Finset BigOperators

namespace OMA.P_mo_390987

theorem sumFin (n : ℕ) (f : Fin n → ℚ) : finSum n f = ∑ i, f i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => rw [finSum, ih, Fin.sum_univ_castSucc]; rfl

variable {n k : ℕ}
abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℚ

abbrev asSq (A : Mat n) : Sq n := Matrix.of A

theorem asSq_inj : Function.Injective (asSq (n := n)) := by
  intro A B h
  funext i j
  exact congrArg (fun C : Sq n => C i j) h

theorem oneMat : asSq (matOne n) = (1 : Sq n) := by
  ext i j
  simp [matOne, Matrix.one_apply]

theorem mulMat (A B : Mat n) : asSq (matMul A B) = asSq A * asSq B := by
  ext i j
  simp [matMul, Matrix.mul_apply, sumFin]

theorem powerMat (A : Mat n) (m : ℕ) : asSq (matPow A m) = asSq A ^ m := by
  induction m with
  | zero => rw [matPow, pow_zero, oneMat]
  | succ m ih => rw [matPow, pow_succ, mulMat, ih]

theorem nil_eigen (N H : Sq n) (hn : IsNilpotent N) (a b : ℚ)
    (he : a • (H + H * N) = b • (H + N * H)) (hab : a ≠ b) : H = 0 := by
  let L := LinearMap.mulLeft ℚ N
  let R := LinearMap.mulRight ℚ N
  let T := a • R - b • L
  have hT : IsNilpotent T := by
    have hL : IsNilpotent L := (LinearMap.isNilpotent_mulLeft_iff ℚ N).mpr hn
    have hR : IsNilpotent R := (LinearMap.isNilpotent_mulRight_iff ℚ N).mpr hn
    exact (((LinearMap.commute_mulLeft_right N N).symm.smul_left a).smul_right b).isNilpotent_sub
      (hR.smul a) (hL.smul b)
  have hTH : T H = (b - a) • H := by
    change a • (H * N) - b • (N * H) = (b - a) • H
    rw [smul_add, smul_add] at he
    rw [sub_smul]
    exact sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm, add_left_comm, add_assoc] using he)
  obtain ⟨m, hm⟩ := hT
  have hp (j : ℕ) : (T ^ j) H = ((b - a) ^ j) • H := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hTH, smul_smul, pow_succ]
  have hz : ((b - a) ^ m) • H = 0 := by rw [← hp, hm]; rfl
  exact (smul_eq_zero.mp hz).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hab.symm))

abbrev mask (B : BlockJordan n k) (u v : Fin k) (H : Sq n) : Sq n :=
  fun i j => if B.blk i = u ∧ B.blk j = v then H i j else 0

theorem mask_mul (B : BlockJordan n k) (u v : Fin k) (H : Sq n) :
    mask B u v (H * asSq B.N) = mask B u v H * asSq B.N ∧
    mask B u v (asSq B.N * H) = asSq B.N * mask B u v H := by
  constructor <;> funext i j <;> simp only [mask, Matrix.mul_apply]
  · by_cases hi : B.blk i = u <;> by_cases hj : B.blk j = v <;>
      simp only [hi, hj, true_and, false_and, and_false, ↓reduceIte]
    · apply sum_congr rfl
      intro l _
      by_cases h : B.blk l = B.blk j
      · simp [h, hj]
      · simp [B.N_block l j h]
    · symm
      apply sum_eq_zero
      intro l _
      by_cases h : B.blk l = B.blk j
      · simp [h, hj]
      · simp [B.N_block l j h]
    all_goals simp
  · by_cases hi : B.blk i = u <;> by_cases hj : B.blk j = v <;>
      simp only [hi, hj, true_and, false_and, and_false, ↓reduceIte]
    · apply sum_congr rfl
      intro l _
      by_cases h : B.blk i = B.blk l
      · simp [← h, hi]
      · simp [B.N_block i l h]
    · simp
    · symm
      apply sum_eq_zero
      intro l _
      by_cases h : B.blk i = B.blk l
      · simp [← h, hi]
      · simp [B.N_block i l h]
    · simp

theorem interMatrix (B : BlockJordan n k) (x y : Fin k → ℚ) (hy : ∀ c, y c ≠ 0) (H : Sq n) :
    H * asSq (diagBlock B x) = asSq (diagBlock B y) * H ↔
      (∀ i j, x (B.blk j) ≠ y (B.blk i) → H i j = 0) ∧
      H * asSq B.N = asSq B.N * H := by
  have right (i j : Fin n) : (H * asSq (diagBlock B x)) i j =
      x (B.blk j) * (H i j + (H * asSq B.N) i j) := by
    have h : (H * ((1 : Sq n) + asSq B.N)) i j = H i j + (H * asSq B.N) i j := by simp [mul_add]
    rw [← h, Matrix.mul_apply, Matrix.mul_apply, mul_sum]
    apply sum_congr rfl
    intro l _
    by_cases he : B.blk l = B.blk j
    · simp [diagBlock, he, matOne, Matrix.one_apply, Matrix.add_apply]; ring
    · have hn : l ≠ j := fun e => he (congrArg B.blk e)
      simp [diagBlock, matOne, Matrix.one_apply, hn, B.N_block l j he]
  have left (i j : Fin n) : (asSq (diagBlock B y) * H) i j =
      y (B.blk i) * (H i j + (asSq B.N * H) i j) := by
    have h : (((1 : Sq n) + asSq B.N) * H) i j = H i j + (asSq B.N * H) i j := by simp [add_mul]
    rw [← h, Matrix.mul_apply, Matrix.mul_apply, mul_sum]
    apply sum_congr rfl
    intro l _
    simp [diagBlock, matOne, Matrix.one_apply, Matrix.add_apply]; ring
  have hn : IsNilpotent (asSq B.N) := ⟨B.nilpDeg, by
    rw [← powerMat, B.N_nilp]
    rfl⟩
  constructor
  · intro he
    have eq (u v : Fin k) : x v • (mask B u v H + mask B u v H * asSq B.N) =
        y u • (mask B u v H + asSq B.N * mask B u v H) := by
      rw [← (mask_mul B u v H).1, ← (mask_mul B u v H).2]
      funext i j
      have hij := congrFun (congrFun he i) j
      rw [right, left] at hij
      by_cases h : B.blk i = u ∧ B.blk j = v
      · simpa [Matrix.smul_apply, Matrix.add_apply, mask, h, h.1, h.2] using
          (show x v * _ = y u * _ by simpa [h.1, h.2] using hij)
      · simp [Matrix.smul_apply, Matrix.add_apply, mask, h]
    have hz (u v : Fin k) (h : x v ≠ y u) : mask B u v H = 0 := nil_eigen _ _ hn _ _ (eq u v) h
    refine ⟨fun i j hij => ?_, ?_⟩
    · simpa [mask] using congrFun (congrFun (hz (B.blk i) (B.blk j) hij) i) j
    · funext i j
      by_cases hij : x (B.blk j) = y (B.blk i)
      · have e := congrFun (congrFun he i) j
        rw [right, left, hij] at e
        exact add_left_cancel ((mul_right_inj' (hy _)).mp e)
      · have h := hz (B.blk i) (B.blk j) hij
        have h1 := (mask_mul B (B.blk i) (B.blk j) H).1
        have h2 := (mask_mul B (B.blk i) (B.blk j) H).2
        rw [h, zero_mul] at h1
        rw [h, mul_zero] at h2
        simpa [mask] using congrFun (congrFun (h1.trans h2.symm) i) j
  · rintro ⟨hs, hc⟩
    ext i j
    rw [right, left, hc]
    by_cases hij : x (B.blk j) = y (B.blk i)
    · rw [hij]
    · simp only [hs i j hij, zero_add, Matrix.mul_apply, Matrix.of_apply, mul_sum]
      apply sum_congr rfl
      intro l _
      by_cases h : B.blk i = B.blk l
      · rw [hs l j (by simpa [← h] using hij), mul_zero, mul_zero, mul_zero]
      · simp [B.N_block i l h]

theorem inter (B : BlockJordan n k) (x y : Fin k → ℚ) (hy : ∀ c, y c ≠ 0) (H : Mat n) :
    matMul H (diagBlock B x) = matMul (diagBlock B y) H ↔
      (∀ i j, x (B.blk j) ≠ y (B.blk i) → H i j = 0) ∧
      matMul H B.N = matMul B.N H := by
  rw [← asSq_inj.eq_iff (a := matMul H (diagBlock B x)),
      ← asSq_inj.eq_iff (a := matMul H B.N)]
  simp only [mulMat]
  exact interMatrix B x y hy (asSq H)

theorem first : Part1 := by
  classical
  intro n k B x y hx hy H hH
  have ix : Function.Injective x := fun _ _ h => by_contra fun hn => hx.2 _ _ hn h
  have iy : Function.Injective y := fun _ _ h => by_contra fun hn => hy.2 _ _ hn h
  refine ⟨?_, ?_, fun _ f g hf hg => funext fun c => iy ((hf c).trans (hg c).symm)⟩
  · refine (inter B x x hx.1 H).trans ?_
    simp [IsBlockDiag, ix.eq_iff, ne_comm]
  · refine (inter B x y hy.1 H).trans ?_
    constructor
    · rintro ⟨hs, hc⟩
      have matchVal (c : Fin k) : ∃ d, y d = x c := by
        obtain ⟨j, hj⟩ := B.nonempty c
        obtain ⟨G, _, hGH⟩ := hH
        by_contra h
        have z (i : Fin n) : H i j = 0 := hs i j (by
          rw [hj]; exact fun e => h ⟨_, e.symm⟩)
        have e := congrFun (congrFun hGH j) j
        simp [matMul, sumFin, z, matOne] at e
      let f := fun c => Classical.choose (matchVal c)
      have hf (c : Fin k) : y (f c) = x c := Classical.choose_spec (matchVal c)
      have hinj : Function.Injective f := fun u v e => ix (by rw [← hf u, ← hf v, e])
      have surj := Finite.injective_iff_surjective.mp hinj
      let g := Function.surjInv surj
      have hg : Function.RightInverse g f := Function.rightInverse_surjInv surj
      refine ⟨f, g, (fun c => hinj (hg (f c))), hg, hf, ?_, hc⟩
      exact fun i j h => hs i j (fun e => h (iy (e.symm.trans (hf _).symm)))
    · rintro ⟨f, g, _, _, hf, hs, hc⟩
      exact ⟨fun i j h => hs i j (fun e => h (by rw [e, hf])), hc⟩

theorem entries {p q : ℕ} {M : Fin p → Fin q → ℚ} (h : Intertwines p q M)
    (i j : ℕ) (hi : i < p) (hj : j < q) :
    M ⟨i, hi⟩ ⟨j, hj⟩ = if h' : i ≤ j then M ⟨0, by omega⟩ ⟨j-i, by omega⟩ else 0 := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    have e := h ⟨i, by omega⟩ ⟨j, hj⟩
    cases j with
    | zero => simpa [hi] using e
    | succ j =>
      simpa [hi, ih j (by omega) (by omega), Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub] using e

theorem toeplitz : (∀ p q (v : Fin (min p q) → ℚ),
    Intertwines p q (toeplitzBuild p q v) ∧ toeplitzParam p q (toeplitzBuild p q v) = v) ∧
    (∀ p q (M : Fin p → Fin q → ℚ),
      Intertwines p q M → toeplitzBuild p q (toeplitzParam p q M) = M) := by
  constructor
  · intro p q v
    constructor
    · intro ⟨i, hi⟩ ⟨j, hj⟩
      simp only [toeplitzBuild]
      split <;> split
      all_goals repeat' split
      all_goals first | rfl | (exfalso; omega) | (congr 2; omega)
    · funext ⟨t, ht⟩
      unfold toeplitzParam toeplitzBuild
      rw [dif_pos (by change 0 + q ≤ q - 1 - t + min p q; omega)]
      congr 1
      apply Fin.ext
      dsimp
      omega
  · intro p q M h
    funext ⟨i, hi⟩ ⟨j, hj⟩
    have e := entries h i j hi hj
    unfold toeplitzBuild
    split
    · rename_i hb
      have hle : i ≤ j := by dsimp at hb; omega
      rw [e, dif_pos hle]
      unfold toeplitzParam
      congr 1
      apply Fin.ext
      dsimp
      omega
    · rename_i hb
      rw [e]
      split
      · rename_i hle
        have hcol : j - i + p < q := by dsimp at hb; omega
        have last := h ⟨p-1, by omega⟩ ⟨j-i+p, hcol⟩
        have hz : M ⟨p-1, by omega⟩ ⟨j-i+p-1, by omega⟩ = 0 := by
          simpa [show ¬ (p - 1 + 1 < p) by omega, show 0 < j-i+p by omega] using last.symm
        rw [entries h, dif_pos (by omega)] at hz
        convert hz.symm using 3 <;> omega
      · rfl

theorem countSum (l : List ℕ) (m : ℕ) :
    (l.map (fun a => if m < a then 1 else 0)).sum = conjPart l m := by
  unfold conjPart
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : m < a <;> simp [h, ih, Nat.add_comm]

theorem truncated (l : List ℕ) (m : ℕ) :
    (l.map (fun a => (l.map (fun b => min m (min a b))).sum)).sum = conjSqSum l m := by
  induction m with
  | zero => simp [conjSqSum]
  | succ m ih =>
    have e (a b : ℕ) : min (m+1) (min a b) =
        min m (min a b) + (if m < a then 1 else 0) * (if m < b then 1 else 0) := by
      split <;> split <;> simp <;> omega
    simp_rw [e, List.sum_map_add, List.sum_map_mul_left, List.sum_map_mul_right, countSum]
    rw [ih, conjSqSum]

theorem dims (l : List ℕ) (m : ℕ) (hm : ∀ a ∈ l, a ≤ m) :
    centDimSum l = conjSqSum l m ∧ centDimSum l ≤ l.sum * l.sum := by
  unfold centDimSum
  constructor
  · rw [← truncated]
    congr 1
    apply List.map_congr_left
    intro a ha
    congr 1
    apply List.map_congr_left
    intro b _
    exact (min_eq_right ((min_le_left a b).trans (hm a ha))).symm
  · have h (a : ℕ) : (l.map (min a)).sum ≤ a * l.sum := by
      have hle (b : ℕ) : min a b ≤ a * b := by
        cases b with
        | zero => simp
        | succ b => exact (min_le_left _ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos b))
      have e := List.sum_le_sum (l := l) (f := min a) (g := fun b => a * b) (fun b _ => hle b)
      exact e.trans (le_of_eq (by simpa using (List.sum_map_mul_left l id a)))
    have e := List.sum_le_sum (l := l) (f := fun a => (l.map (min a)).sum)
        (g := fun a => a * l.sum) (fun a _ => h a)
    simpa [List.sum_map_mul_right] using e

open Polynomial

noncomputable def polynomial (p : QPoly) : ℚ[X] :=
  ofFn (p.bound + 1) (fun i => p.coeff i)

@[simp] theorem polynomial_coeff (p : QPoly) (i : ℕ) : (polynomial p).coeff i = p.coeff i := by
  by_cases h : i < p.bound + 1
  · simp [polynomial, h]
  · rw [polynomial, ofFn_coeff_eq_zero_of_ge _ (by omega), p.above _ (by omega)]

theorem convolution (P Q : ℕ → ℚ) (m k : ℕ) :
    convSum P Q m k = ∑ i ∈ range (m+1), P i * Q (k-i) := by
  induction m with
  | zero => simp [convSum]
  | succ m ih => rw [convSum, sum_range_succ, ih]

@[simp] theorem polynomial_mul (P Q : QPoly) :
    polynomial (polyMul P Q) = polynomial P * polynomial Q := by
  ext i
  rw [polynomial_coeff, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j k => (polynomial P).coeff j * (polynomial Q).coeff k)]
  simp [polyMul, convolution]

abbrev Fraction := _root_.RatFunc ℚ
noncomputable abbrev into := algebraMap ℚ[X] Fraction

noncomputable def value (r : OMA.S_mo_390987.RatFun) : Fraction := into (polynomial r.1) / into (polynomial r.2)

theorem denominator (r : OMA.S_mo_390987.RatFun) (h : IsRatFun r) :
    into (polynomial r.2) ≠ 0 := by
  obtain ⟨i, hi⟩ := h
  intro e
  have z := _root_.RatFunc.algebraMap_injective ℚ (e.trans (map_zero into).symm)
  exact hi (by simpa using congrArg (fun p : ℚ[X] => p.coeff i) z)

theorem rf_equal (a b : OMA.S_mo_390987.RatFun) (ha : IsRatFun a) (hb : IsRatFun b) :
    rfEq a b ↔ value a = value b := by
  unfold rfEq PolyEq value
  rw [div_eq_div_iff (denominator a ha) (denominator b hb), ← map_mul, ← map_mul,
    (_root_.RatFunc.algebraMap_injective ℚ).eq_iff, ← polynomial_mul, ← polynomial_mul]
  constructor
  · intro h
    ext i
    simpa only [polynomial_coeff] using h i
  · intro h i
    simpa only [polynomial_coeff] using congrArg (fun p : ℚ[X] => p.coeff i) h

@[simp] theorem val_mul (a b : OMA.S_mo_390987.RatFun) :
    value (rfMul a b) = value a * value b := by simp [value, rfMul, div_mul_div_comm]

theorem valid_mul (a b : OMA.S_mo_390987.RatFun) (ha : IsRatFun a) (hb : IsRatFun b) :
    IsRatFun (rfMul a b) := by
  unfold IsRatFun PolyNonzero
  by_contra! h
  have hz : polynomial (polyMul a.2 b.2) = 0 := by
    ext i
    simpa only [polynomial_coeff, coeff_zero, rfMul] using h i
  have e := congrArg into hz
  simp only [polynomial_mul, map_mul, map_zero] at e
  exact mul_ne_zero (denominator a ha) (denominator b hb) e

theorem third : Part3 := by
  classical
  rintro ⟨a,b,c,d,u,v,ha,hb,hc,hd,hu,hv,hdet,h1,h2,h3,h4⟩
  have ht : IsRatFun rfT := ⟨0, by norm_num [rfT, polyOne]⟩
  have hX : polynomial polyT = (X : ℚ[X]) := by
    ext i
    simp [polyT, coeff_X, eq_comm]
  have hOne : polynomial polyOne = (1 : ℚ[X]) := by ext i; simp [polyOne, coeff_one]
  have t : value rfT = (_root_.RatFunc.X : Fraction) := by
    simp [value, rfT, hX, hOne, _root_.RatFunc.algebraMap_X]
  have eqv (a b c d : OMA.S_mo_390987.RatFun)
      (ha : IsRatFun a) (hb : IsRatFun b) (hc : IsRatFun c) (hd : IsRatFun d)
      (h1 : rfEq (rfMul a b) (rfMul c d)) : value a * value b = value c * value d := by
    simpa using (rf_equal _ _ (valid_mul _ _ ha hb) (valid_mul _ _ hc hd)).mp h1
  have vanish (b a u : Fraction) (h₁ : (_root_.RatFunc.X : Fraction) * b = a*u)
      (h₂ : a = b*u) : b = 0 := by
    by_contra hn
    have hsq : (_root_.RatFunc.X : Fraction) = u*u := (mul_right_cancel₀ hn) (by rw [h₁, h₂]; ring)
    have hu : u ≠ 0 := by
      intro e
      exact _root_.RatFunc.X_ne_zero (by simpa [e] using hsq)
    have := congrArg _root_.RatFunc.intDegree hsq
    rw [_root_.RatFunc.intDegree_X, _root_.RatFunc.intDegree_mul hu hu] at this
    omega
  have e3 := (rf_equal _ _ ha (valid_mul _ _ hc hu)).mp h3
  have e4 := (rf_equal _ _ hb (valid_mul _ _ hd hv)).mp h4
  have zc := vanish _ _ _ (by simpa [t] using eqv _ _ _ _ ht hc ha hu h1) (by simpa using e3)
  have zd := vanish _ _ _ (by simpa [t] using eqv _ _ _ _ ht hd hb hv h2) (by simpa using e4)
  apply hdet
  apply (rf_equal _ _ (valid_mul _ _ ha hd) (valid_mul _ _ hb hc)).mpr
  simp [zc, zd]

theorem fourth : Part4 := by
  rintro ⟨a,b,c,d⟩ x y hxy htr hdet
  change a + d = x + y at htr
  change a*d - b*c = x*y at hdet
  have e : d = x + y - a := by linarith
  subst d
  have hd : b*c = a*(x+y-a) - x*y := by linarith
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩, by
    by_cases h : a = y
    · exact Or.inr (fun e => hxy (e.symm.trans h))
    · exact Or.inl h⟩
  · change (a-y)*(x+y-a-x) - b*c ≠ 0
    rw [hd, show (a-y)*(x+y-a-x) - (a*(x+y-a)-x*y) = (a-y)*(y-x) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr h) (sub_ne_zero.mpr hxy.symm)
  · simp only [sec1, mat2Mul, mat2Diag, Mat2.mk.injEq]
    and_intros <;> nlinarith only [hd]
  · change b*c - (a-x)*(x+y-a-y) ≠ 0
    rw [hd, show a*(x+y-a)-x*y - (a-x)*(x+y-a-y) = (a-x)*(y-x) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr h) (sub_ne_zero.mpr hxy.symm)
  · simp only [sec2, mat2Mul, mat2Diag, Mat2.mk.injEq]
    and_intros <;> nlinarith only [hd]

end OMA.P_mo_390987

open OMA.P_mo_390987

theorem OMA.solution : type_of% @OMA.S_mo_390987.main :=
  ⟨first, ⟨toeplitz.1, toeplitz.2, dims⟩, third, fourth⟩
