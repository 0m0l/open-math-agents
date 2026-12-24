import OMAReductions.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib

namespace WeightSevenRebalance

open Finset Matrix Module

abbrev F := ZMod 5

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def nzSet {I : Type*} [Fintype I] (x : I → F) : Finset I :=
  univ.filter fun i => x i ≠ 0

def values {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (x : Fin n → F) : (Fin n ⊕ Fin n) → F :=
  Sum.elim x (A.mulVec x)

def leftRows {n : ℕ} (A : Matrix (Fin n) (Fin n) F) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F :=
  fromBlocks 1 0 A 0

def rightRows {n : ℕ} (A : Matrix (Fin n) (Fin n) F) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F :=
  fromBlocks 0 1 0 A

def mask {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (K : Finset (Fin n ⊕ Fin n)) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F :=
  K.piecewise (rightRows A) (leftRows A)

def projection {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (K : Finset (Fin n ⊕ Fin n)) :
    (Fin n → F) →ₗ[F] (K → F) where
  toFun x k := values A x k.val
  map_add' x y := by
    funext k
    obtain ⟨i, _⟩ := k
    cases i <;> simp [values, Matrix.mulVec_add]
  map_smul' c x := by
    funext k
    obtain ⟨i, _⟩ := k
    cases i <;> simp [values, Matrix.mulVec_smul]

private theorem mask_val {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (K : Finset (Fin n ⊕ Fin n))
    (u : (Fin n ⊕ Fin n) → F) (j : Fin n ⊕ Fin n) :
    (mask A K).mulVec u j =
      if j ∈ K then values A (u ∘ Sum.inr) j else values A (u ∘ Sum.inl) j := by
  classical
  by_cases hj : j ∈ K
  · rw [if_pos hj]
    change dotProduct (if j ∈ K then (rightRows A) j else (leftRows A) j) u = _
    rw [if_pos hj]
    change (rightRows A).mulVec u j = _
    rw [rightRows, fromBlocks_mulVec]
    simp [values]
  · rw [if_neg hj]
    change dotProduct (if j ∈ K then (rightRows A) j else (leftRows A) j) u = _
    rw [if_neg hj]
    change (leftRows A).mulVec u j = _
    rw [leftRows, fromBlocks_mulVec]
    simp [values]

private theorem projection_bijective {n : ℕ} (A : Matrix (Fin n) (Fin n) F)
    (K : Finset (Fin n ⊕ Fin n)) (h : (mask A K).det ≠ 0) :
    Function.Bijective (projection A K) ∧ Function.Bijective (projection A Kᶜ) := by
  classical
  let M := mask A K
  have unit : IsUnit M.det := isUnit_iff_ne_zero.mpr h
  have inj : Function.Injective M.mulVec := by
    intro x y eqn
    have hh := congrArg M⁻¹.mulVec eqn
    rwa [mulVec_mulVec, mulVec_mulVec, M.nonsing_inv_mul unit, one_mulVec, one_mulVec] at hh
  have onto : Function.Surjective M.mulVec := fun y =>
    ⟨M⁻¹.mulVec y, by rw [mulVec_mulVec, M.mul_nonsing_inv unit, one_mulVec]⟩
  have rightEq (x : Fin n → F) (i : Fin n ⊕ Fin n) :
      M.mulVec (Sum.elim 0 x) i = if i ∈ K then values A x i else 0 := by
    rw [mask_val]
    simp [values]
  have leftEq (x : Fin n → F) (i : Fin n ⊕ Fin n) :
      M.mulVec (Sum.elim x 0) i = if i ∈ K then 0 else values A x i := by
    rw [mask_val]
    simp [values]
  constructor
  · constructor
    · intro x y eqn
      have e : M.mulVec (Sum.elim 0 x) = M.mulVec (Sum.elim 0 y) := by
        funext i
        rw [rightEq, rightEq]
        split_ifs with hi
        · exact congrFun eqn ⟨i, hi⟩
        · rfl
      exact funext fun i => congrFun (inj e) (.inr i)
    · intro y
      obtain ⟨w, hw⟩ := onto (fun i => if hi : i ∈ K then y ⟨i, hi⟩ else 0)
      refine ⟨w ∘ Sum.inr, funext fun i => ?_⟩
      have eqn := congrFun hw i.val
      simpa [M, mask_val, i.property, projection] using eqn
  · constructor
    · intro x y eqn
      have e : M.mulVec (Sum.elim x 0) = M.mulVec (Sum.elim y 0) := by
        funext i
        rw [leftEq, leftEq]
        split_ifs with hi
        · rfl
        · exact congrFun eqn ⟨i, mem_compl.mpr hi⟩
      exact funext fun i => congrFun (inj e) (.inl i)
    · intro y
      obtain ⟨w, hw⟩ := onto (fun i => if hi : i ∈ Kᶜ then y ⟨i, hi⟩ else 0)
      refine ⟨w ∘ Sum.inl, funext fun i => ?_⟩
      have eqn := congrFun hw i.val
      simpa [M, mask_val, i.property, mem_compl.mp i.property, projection] using eqn

private theorem marked {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (v : Fin n → F)
    (i : Fin n ⊕ Fin n) :
    i ∈ (nzSet v).disjSum (nzSet (A.mulVec v)) ↔ values A v i ≠ 0 := by
  cases i <;> simp [values, nzSet]

private theorem nzSet_reindex {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (v : Fin n → F)
    (K : Finset (Fin n ⊕ Fin n)) (e : Fin n ≃ K) :
    (nzSet (fun i => values A v (e i).val)).card =
      (K ∩ (nzSet v).disjSum (nzSet (A.mulVec v))).card := by
  classical
  let red := (nzSet v).disjSum (nzSet (A.mulVec v))
  let eqv : {i : Fin n // values A v (e i).val ≠ 0} ≃ (K ∩ red : Finset (Fin n ⊕ Fin n)) :=
    { toFun := fun i => ⟨(e i.val).val, mem_inter.mpr ⟨(e i.val).property, (marked A v _).mpr i.property⟩⟩
      invFun := fun j => ⟨e.symm ⟨j.val, (mem_inter.mp j.property).1⟩, by
        simpa using (marked A v _).mp (mem_inter.mp j.property).2⟩
      left_inv := fun i => Subtype.ext (e.symm_apply_apply _)
      right_inv := fun j => Subtype.ext (by simp) }
  calc
    (nzSet (fun i => values A v (e i).val)).card
      = Fintype.card {i : Fin n // values A v (e i).val ≠ 0} := by
        simp [nzSet, Fintype.card_subtype]
    _ = Fintype.card (K ∩ red : Finset (Fin n ⊕ Fin n)) := Fintype.card_congr eqv
    _ = (K ∩ red).card := Fintype.card_coe _

private theorem split_card {I : Type*} [Fintype I] [DecidableEq I] (K R : Finset I) :
    (K ∩ R).card + (Kᶜ ∩ R).card = R.card := by
  have sub : Kᶜ ∩ R = R \ K := by
    ext
    simp
    tauto
  rw [sub, inter_comm, card_inter_add_card_sdiff]

private theorem rebalance_of_bijective {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (v : Fin n → F)
    (h7 : (nzSet v).card + (nzSet (A.mulVec v)).card = 7)
    (K : Finset (Fin n ⊕ Fin n))
    (bijK : Function.Bijective (projection A K))
    (bijC : Function.Bijective (projection A Kᶜ))
    (h3 : (K ∩ (nzSet v).disjSum (nzSet (A.mulVec v))).card = 3) :
    ∃ B : Matrix (Fin n) (Fin n) F, IsUnit B.det ∧ ∃ u : Fin n → F,
      (nzSet u).card = 3 ∧ (nzSet (B.mulVec u)).card = 4 ∧
      ((∃ x y : Fin n → F, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ B.mulVec x = y) →
       (∃ x y : Fin n → F, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ A.mulVec x = y)) := by
  classical
  let S := nzSet v
  let T := nzSet (A.mulVec v)
  let RX := LinearEquiv.ofBijective (projection A K) bijK
  let RY := LinearEquiv.ofBijective (projection A Kᶜ) bijC
  let e : Fin n ≃ K := Fintype.equivOfCardEq (by
    simpa only [finrank_fintype_fun_eq_card] using RX.finrank_eq)
  let f : Fin n ≃ (Kᶜ : Finset (Fin n ⊕ Fin n)) := Fintype.equivOfCardEq (by
    simpa only [finrank_fintype_fun_eq_card] using RY.finrank_eq)
  let X := RX.trans (LinearEquiv.funCongrLeft F F e)
  let Y := RY.trans (LinearEquiv.funCongrLeft F F f)
  let L := X.symm.trans Y
  let B := L.toLinearMap.toMatrix'
  have bval (x : Fin n → F) : B.mulVec x = L x := L.toLinearMap.toMatrix'_mulVec x
  have bu : IsUnit B.det :=
    (Matrix.isUnit_iff_isUnit_det B).mp
      (Matrix.mulVec_injective_iff_isUnit.mp fun x y h =>
        L.injective (by simpa only [bval] using h))
  have link (x : Fin n → F) : B.mulVec (X x) = Y x := by
    rw [bval]
    simp [L]
  have hu3 : (nzSet (X v)).card = 3 := (nzSet_reindex A v K e).trans h3
  have hparts : (K ∩ S.disjSum T).card + (Kᶜ ∩ S.disjSum T).card = 7 := by
    rw [split_card K (S.disjSum T), card_disjSum]
    exact h7
  have hBu4 : (nzSet (B.mulVec (X v))).card = 4 := by
    rw [link]
    have hY : (nzSet (Y v)).card = (Kᶜ ∩ S.disjSum T).card := nzSet_reindex A v Kᶜ f
    have h3' : (K ∩ S.disjSum T).card = 3 := h3
    omega
  refine ⟨B, bu, X v, hu3, hBu4, ?_⟩
  rintro ⟨x, y, hx, hy, hxy⟩
  let w := X.symm x
  have xw : X w = x := X.apply_symm_apply x
  have yw : Y w = y := by rw [← link, xw, hxy]
  have allnz (j : Fin n ⊕ Fin n) : values A w j ≠ 0 := by
    by_cases hj : j ∈ K
    · obtain ⟨i, hi⟩ := e.surjective ⟨j, hj⟩
      have eqn := congrFun xw i
      change values A w (e i).val = x i at eqn
      rw [hi] at eqn
      exact fun hz => hx i (eqn.symm.trans hz)
    · obtain ⟨i, hi⟩ := f.surjective ⟨j, mem_compl.mpr hj⟩
      have eqn := congrFun yw i
      change values A w (f i).val = y i at eqn
      rw [hi] at eqn
      exact fun hz => hy i (eqn.symm.trans hz)
  exact ⟨w, A.mulVec w, fun i => allnz (.inl i), fun i => allnz (.inr i), rfl⟩

private theorem rebalance_of_mask {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (v : Fin n → F)
    (h7 : (nzSet v).card + (nzSet (A.mulVec v)).card = 7)
    (K : Finset (Fin n ⊕ Fin n)) (hdet : (mask A K).det ≠ 0)
    (h34 : (K ∩ (nzSet v).disjSum (nzSet (A.mulVec v))).card = 3 ∨
           (K ∩ (nzSet v).disjSum (nzSet (A.mulVec v))).card = 4) :
    ∃ B : Matrix (Fin n) (Fin n) F, IsUnit B.det ∧ ∃ u : Fin n → F,
      (nzSet u).card = 3 ∧ (nzSet (B.mulVec u)).card = 4 ∧
      ((∃ x y : Fin n → F, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ B.mulVec x = y) →
       (∃ x y : Fin n → F, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ A.mulVec x = y)) := by
  obtain ⟨bijK, bijC⟩ := projection_bijective A K hdet
  rcases h34 with h3 | h4
  · exact rebalance_of_bijective A v h7 K bijK bijC h3
  · have h3' : (Kᶜ ∩ (nzSet v).disjSum (nzSet (A.mulVec v))).card = 3 := by
      have hparts := (split_card K ((nzSet v).disjSum (nzSet (A.mulVec v)))).trans
        (card_disjSum (nzSet v) (nzSet (A.mulVec v)))
      omega
    exact rebalance_of_bijective A v h7 Kᶜ bijC (by rwa [compl_compl]) h3'

private theorem exists_balanced_mask_16 {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (ha : IsUnit A.det)
    (S T : Finset (Fin n)) (hS : S.card = 1) (hT : T.card = 6) :
    ∃ K : Finset (Fin n ⊕ Fin n),
      ((K ∩ S.disjSum T).card = 3 ∨ (K ∩ S.disjSum T).card = 4) ∧ (mask A K).det ≠ 0 := by
  classical
  obtain ⟨Y, hYT, hYcard⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ T.card)
  let U : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n → F) := fun i =>
    match i with
    | .inl j => (-1 : F) • rightRows A (.inl j)
    | .inr k => if k ∈ Y then rightRows A (.inr k) else 0
  let V : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n → F) := fun i =>
    match i with
    | .inl j => leftRows A (.inl j)
    | .inr k => if k ∈ Y then 0 else leftRows A (.inr k)
  have hUV : Matrix.of (U + V) =
      fromBlocks (1 : Matrix (Fin n) (Fin n) F) (-1)
        (Matrix.of fun k j => if k ∈ Y then 0 else A k j)
        (Matrix.of fun k j => if k ∈ Y then A k j else 0) := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => simp [U, V, leftRows, rightRows]
      | inr j => simp [U, V, leftRows, rightRows]
    | inr i =>
      cases j with
      | inl j => by_cases hi : i ∈ Y <;> simp [U, V, leftRows, rightRows, hi]
      | inr j => by_cases hi : i ∈ Y <;> simp [U, V, leftRows, rightRows, hi]
  have hdetUV : (Matrix.of (U + V)).det = A.det := by
    rw [hUV, det_fromBlocks_one₁₁]
    congr 1
    ext k j
    by_cases hk : k ∈ Y <;> simp [hk]
  let D := (Matrix.detRowAlternating : ((Fin n ⊕ Fin n) → F) [⋀^Fin n ⊕ Fin n]→ₗ[F] F)
  have hsum : ∑ K : Finset (Fin n ⊕ Fin n), D (K.piecewise U V) = A.det := by
    rw [← D.map_add_univ U V]
    exact hdetUV
  have hex : ∃ K : Finset (Fin n ⊕ Fin n), D (K.piecewise U V) ≠ 0 := by
    by_contra! hall
    have hzero : A.det = 0 := by
      rw [← hsum]
      exact sum_eq_zero fun K _ => hall K
    exact ha.ne_zero hzero
  obtain ⟨K, hK⟩ := hex
  have hinr : ∀ k : Fin n, Sum.inr k ∈ K ↔ k ∈ Y := by
    intro k
    constructor
    · intro hk
      by_contra hnot
      have hrow : K.piecewise U V (.inr k) = 0 := by
        simp [Finset.piecewise, hk, U, hnot]
      exact hK (Matrix.det_eq_zero_of_row_eq_zero (.inr k) (fun j => congrFun hrow j))
    · intro hk
      by_contra hnot
      have hrow : K.piecewise U V (.inr k) = 0 := by
        simp [Finset.piecewise, hnot, V, hk]
      exact hK (Matrix.det_eq_zero_of_row_eq_zero (.inr k) (fun j => congrFun hrow j))
  let r : (Fin n ⊕ Fin n) → F := fun i =>
    match i with
    | .inl _ => if i ∈ K then -1 else 1
    | .inr _ => 1
  have hpiece : K.piecewise U V = fun i => r i • fun j => mask A K i j := by
    funext i
    cases i with
    | inl j =>
      by_cases hi : Sum.inl j ∈ K <;> simp [Finset.piecewise, hi, U, V, r, mask]
    | inr k =>
      by_cases hi : Sum.inr k ∈ K
      · have hk : k ∈ Y := (hinr k).mp hi
        simp [Finset.piecewise, hi, U, r, mask, hk]
      · have hk : k ∉ Y := fun h => hi ((hinr k).mpr h)
        simp [Finset.piecewise, hi, V, r, mask, hk]
  have hmask : (mask A K).det ≠ 0 := by
    intro hz
    apply hK
    rw [hpiece, D.map_smul_univ]
    change (∏ i, r i) * (mask A K).det = 0
    rw [hz, mul_zero]
  have hinter : K ∩ S.disjSum T = (S.filter fun j => Sum.inl j ∈ K).disjSum Y := by
    ext i
    cases i with
    | inl j => simp [and_comm]
    | inr k =>
      simp [hinr]
      exact fun h => hYT h
  have hcard : (K ∩ S.disjSum T).card = (S.filter fun j => Sum.inl j ∈ K).card + 3 := by
    rw [hinter, card_disjSum, hYcard]
  have hle : (S.filter fun j => Sum.inl j ∈ K).card ≤ 1 :=
    (card_filter_le S _).trans_eq hS
  exact ⟨K, by omega, hmask⟩

def factor25 (h : ℕ) (z t : F) : F :=
  (z * (1 + t)) ^ h * (z + t) ^ (2 - h) * (1 + t * z) ^ (5 - h) * (1 + t) ^ (12 - (7 - h))

def factorIn (m a b h : ℕ) (z t : F) : F :=
  (z * (1 + t)) ^ h * (z + t) ^ (a - h) * (1 + t * z) ^ (b - h) * (1 + t) ^ (m - (a + b - h))

def normalize (m : ℕ) (t : F) : F :=
  (1 + t) ^ 12 / (1 + t) ^ m

def extract (k : ℕ) (f : F → F → F) (t : F) : F :=
  ∑ z : F, z ^ (4 - k) * f z t

def score25 (f : F → F → F) : F :=
  2 * extract 3 f 3 + 2 * extract 4 f 2

private theorem table25 : ∀ h : Fin 3, score25 (factor25 h.val) = 1 := by decide

private theorem factor_score25 (h : ℕ) (hh : h ≤ 2) : score25 (factor25 h) = 1 :=
  table25 ⟨h, by omega⟩

private theorem orth3_table :
    ∀ d : Fin 8, d.val ≠ 3 → d.val ≠ 7 → (∑ z : F, z ^ (4 - 3) * z ^ d.val) = 0 := by decide

private theorem orth4_table :
    ∀ d : Fin 8, d.val ≠ 4 → (∑ z : F, z ^ (4 - 4) * z ^ d.val) = 0 := by decide

private theorem normalize_factor25 (m h : ℕ) (hh : h ≤ 2) (hm : 7 - h ≤ m) (z t : F) :
    normalize m t * factorIn m 2 5 h z t = factor25 h z t := by
  let c := 1 + t
  have tail : c ^ 12 / c ^ m * c ^ (m - (7 - h)) = c ^ (12 - (7 - h)) := by
    by_cases hc : c = 0
    · simp [hc, zero_pow (by omega : 12 - (7 - h) ≠ 0)]
    · rw [div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ hc), ← pow_add, ← pow_add]
      congr 1
      omega
  unfold normalize factorIn factor25
  change c ^ 12 / c ^ m * (_ * c ^ (m - (7 - h))) = _ * c ^ (12 - (7 - h))
  rw [← tail]
  ring

def mark {I : Type*} [DecidableEq I] (S : Finset I) (z : F) (i : I) : F :=
  if i ∈ S then z else 1

def pencil {N : Type*} [Fintype N] [DecidableEq N]
    (A : Matrix N N F) (S T : Finset N) (z t : F) : Matrix N N F :=
  Matrix.of fun i j => A i j * (mark S z j + t * mark T z i)

private theorem product_factor {N : Type*} [Fintype N] [DecidableEq N]
    (S Q : Finset N) (z t : F) :
    (∏ i, (mark S z i + t * mark Q z i)) =
      factorIn (Fintype.card N) S.card Q.card (S ∩ Q).card z t := by
  classical
  have form (i : N) : mark S z i + t * mark Q z i =
      if i ∈ S then (if i ∈ Q then z * (1 + t) else z + t)
      else (if i ∈ Q then 1 + t * z else 1 + t) := by
    unfold mark
    split_ifs <;> ring
  simp_rw [form]
  rw [Finset.prod_ite, Finset.prod_ite, Finset.prod_ite]
  have e1 : (univ.filter fun i : N => i ∈ S) = S := by ext; simp
  have e2 : (univ.filter fun i : N => i ∉ S) = Sᶜ := by ext; simp
  have inter : Sᶜ ∩ Q = Q \ S := by ext; simp; tauto
  have complement : Sᶜ \ Q = (S ∪ Q)ᶜ := by ext; simp
  have count := card_inter_add_card_union S Q
  have h1 := card_le_card (inter_subset_left (s₁ := S) (s₂ := Q))
  have other : Fintype.card N - (S ∪ Q).card = Fintype.card N - (S.card + Q.card - (S ∩ Q).card) := by
    omega
  rw [e1, e2]
  simp only [Finset.filter_mem_eq_inter, ← Finset.sdiff_eq_filter, prod_const,
    inter, complement, card_compl, card_sdiff, other, factorIn, Finset.inter_comm Q S]
  ring

private theorem extract_sum {ι : Type*} [Fintype ι] (k : ℕ) (g : ι → F → F → F) (t : F) :
    extract k (fun z t => ∑ i, g i z t) t = ∑ i, extract k (g i) t := by
  unfold extract
  simp_rw [mul_sum]
  rw [sum_comm]

private theorem score25_sum {ι : Type*} [Fintype ι] (g : ι → F → F → F) :
    score25 (fun z t => ∑ i, g i z t) = ∑ i, score25 (g i) := by
  simp only [score25, extract_sum, mul_sum, sum_add_distrib]

private theorem score25_mul (c : F) (g : F → F → F) :
    score25 (fun z t => c * g z t) = c * score25 g := by
  have extc (k : ℕ) (t : F) :
      extract k (fun z t => c * g z t) t = c * extract k g t := by
    unfold extract
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  simp only [score25, extc]
  ring

private theorem pencil_score25 {n : ℕ} (A : Matrix (Fin n) (Fin n) F)
    (S T : Finset (Fin n)) (hS : S.card = 2) (hT : T.card = 5) :
    score25 (fun z t => normalize n t * (pencil A S T z t).det) = A.det := by
  classical
  let Q (s : Equiv.Perm (Fin n)) := T.map s.symm.toEmbedding
  let h (s : Equiv.Perm (Fin n)) := (S ∩ Q s).card
  let c (s : Equiv.Perm (Fin n)) := ((Equiv.Perm.sign s : ℤ) : F) * ∏ i, A (s i) i
  have hc (s) : (Q s).card = 5 := (Finset.card_map _).trans hT
  have hle (s) : h s ≤ 2 := (card_le_card inter_subset_left).trans_eq hS
  have hdim (s) : 7 - h s ≤ n := by
    have hu : (S ∪ Q s).card ≤ n := by simpa using card_le_univ (S ∪ Q s)
    have hi := card_inter_add_card_union S (Q s)
    have hq := hc s
    change 7 - (S ∩ Q s).card ≤ n
    omega
  have expan (z t : F) :
      normalize n t * (pencil A S T z t).det =
        ∑ s : Equiv.Perm (Fin n), c s * factor25 (h s) z t := by
    rw [Matrix.det_apply', mul_sum]
    apply sum_congr rfl
    intro s _
    have meq (i : Fin n) : mark T z (s i) = mark (Q s) z i := by simp [Q, mark]
    simp only [pencil, Matrix.of_apply, prod_mul_distrib, meq, c, mul_assoc]
    rw [product_factor S (Q s) z t, Fintype.card_fin, hS, hc s]
    have nf := normalize_factor25 n (h s) (hle s) (hdim s) z t
    change _ * (_ * (_ * factorIn n 2 5 (h s) z t)) = _ * (_ * factor25 (h s) z t)
    rw [← nf]
    ring
  simp_rw [expan]
  rw [score25_sum, Matrix.det_apply']
  apply sum_congr rfl
  intro s _
  rw [score25_mul, factor_score25 (h s) (hle s), mul_one]

private theorem expand_det {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]
    (L B : Matrix I I R) (c : I → R) (T : Finset I) (z : R) :
    (L + Matrix.of fun i j => (c i * (if i ∈ T then z else 1)) * B i j).det =
      ∑ K : Finset I, z ^ (K ∩ T).card * ((∏ i ∈ K, c i) *
        (Matrix.of (K.piecewise (fun i => B i) (fun i => L i))).det) := by
  classical
  let D := (Matrix.detRowAlternating : (I → R) [⋀^I]→ₗ[R] R)
  let u (i : I) := c i * (if i ∈ T then z else 1)
  let U := fun i : I => u i • B i
  let V := fun i : I => L i
  have eqn : L + (Matrix.of fun i j => (c i * (if i ∈ T then z else 1)) * B i j) =
      Matrix.of (U + V) := by
    ext i j
    exact add_comm _ _
  have split : (Matrix.of (U + V)).det = ∑ K : Finset I, D (K.piecewise U V) :=
    D.map_add_univ U V
  rw [eqn, split]
  apply sum_congr rfl
  intro K _
  let v := K.piecewise (fun i => B i) (fun i => L i)
  let r (i : I) := if i ∈ K then u i else 1
  have piece : K.piecewise U V = fun i => r i • v i := by
    funext i
    by_cases hi : i ∈ K <;> simp [U, V, v, r, Finset.piecewise, hi]
  rw [piece, D.map_smul_univ]
  have weight : (∏ i, r i) = (∏ i ∈ K, c i) * z ^ (K ∩ T).card := by
    simp only [r, u, prod_ite_mem, univ_inter, prod_mul_distrib, prod_const]
  rw [weight, smul_eq_mul]
  change ((∏ i ∈ K, c i) * z ^ (K ∩ T).card) * (Matrix.of v).det =
    z ^ (K ∩ T).card * ((∏ i ∈ K, c i) * (Matrix.of v).det)
  ring

private def rowCoeff {n : ℕ} (t : F) : (Fin n ⊕ Fin n) → F :=
  Sum.elim (fun _ => -1) (fun _ => t)

private def amplitude {n : ℕ} (K : Finset (Fin n ⊕ Fin n)) (t : F) : F :=
  ∏ i ∈ K, rowCoeff t i

private theorem block_pencil {n : ℕ} (A : Matrix (Fin n) (Fin n) F)
    (S T : Finset (Fin n)) (z t : F) :
    (pencil A S T z t).det =
      (leftRows A + (Matrix.of fun i j => rowCoeff t i * mark (S.disjSum T) z i *
        rightRows A i j)).det := by
  have mat : leftRows A + (Matrix.of fun i j => rowCoeff t i * mark (S.disjSum T) z i *
      rightRows A i j) = fromBlocks 1 (-diagonal (mark S z)) A
        (diagonal (fun i => t * mark T z i) * A) := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => simp [leftRows, rightRows, rowCoeff]
      | inr j =>
        by_cases eqn : i = j
        · simp [leftRows, rightRows, rowCoeff, mark, eqn]
          split <;> rfl
        · simp [leftRows, rightRows, rowCoeff, mark, eqn]
    | inr i =>
      cases j <;> simp [leftRows, rightRows, rowCoeff, mark, diagonal_mul, mul_assoc]
  rw [mat, det_fromBlocks_one₁₁]
  congr 1
  ext i j
  simp [pencil, diagonal_mul, mul_diagonal]
  ring

private theorem mask_expansion {n : ℕ} (A : Matrix (Fin n) (Fin n) F)
    (S T : Finset (Fin n)) (z t : F) :
    (pencil A S T z t).det = ∑ K : Finset (Fin n ⊕ Fin n),
      z ^ (K ∩ S.disjSum T).card * (amplitude K t * (mask A K).det) := by
  rw [block_pencil]
  exact expand_det (leftRows A) (rightRows A) (rowCoeff t) (S.disjSum T) z

private theorem mask_det_zero_of_full {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (v : Fin n → F)
    (hv : v ≠ 0) (K : Finset (Fin n ⊕ Fin n))
    (hfull : (K ∩ (nzSet v).disjSum (nzSet (A.mulVec v))).card =
      ((nzSet v).disjSum (nzSet (A.mulVec v))).card) :
    (mask A K).det = 0 := by
  classical
  by_contra hne
  have bijC := (projection_bijective A K hne).2
  let R := (nzSet v).disjSum (nzSet (A.mulVec v))
  have hsub : K ∩ R = R := eq_of_subset_of_card_le inter_subset_right hfull.ge
  have hRK : R ⊆ K := by
    intro i hi
    exact (mem_inter.mp (hsub.symm ▸ hi)).1
  have hproj : projection A Kᶜ v = projection A Kᶜ 0 := by
    funext k
    have hnot : k.val ∉ R := fun hr => (mem_compl.mp k.property) (hRK hr)
    have hval : values A v k.val = 0 := by
      by_contra hnz
      exact hnot ((marked A v k.val).mpr hnz)
    change values A v k.val = values A 0 k.val
    cases hk : k.val <;> simp [hk, values] at hval ⊢ <;> exact hval
  exact hv (bijC.1 hproj)

private theorem exists_balanced_mask_25 {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (ha : IsUnit A.det)
    (v : Fin n → F) (hS : (nzSet v).card = 2) (hT : (nzSet (A.mulVec v)).card = 5) :
    ∃ K : Finset (Fin n ⊕ Fin n),
      ((K ∩ (nzSet v).disjSum (nzSet (A.mulVec v))).card = 3 ∨
       (K ∩ (nzSet v).disjSum (nzSet (A.mulVec v))).card = 4) ∧ (mask A K).det ≠ 0 := by
  classical
  let S := nzSet v
  let T := nzSet (A.mulVec v)
  have hv : v ≠ 0 := by
    intro h0
    have hS0 : (nzSet v).card = 0 := by simp [nzSet, h0]
    omega
  by_contra! bad
  have hcardST : (S.disjSum T).card = 7 := by
    rw [card_disjSum]
    change (nzSet v).card + (nzSet (A.mulVec v)).card = 7
    omega
  have ext3 : extract 3 (fun z t => (pencil A S T z t).det) 3 = 0 := by
    unfold extract
    simp_rw [mask_expansion, mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro K _
    by_cases h3 : (K ∩ S.disjSum T).card = 3
    · simp [bad K (Or.inl h3)]
    · by_cases h7 : (K ∩ S.disjSum T).card = 7
      · have hz := mask_det_zero_of_full A v hv K (h7.trans hcardST.symm)
        simp [hz]
      · simp_rw [← mul_assoc, ← Finset.sum_mul]
        have hle : (K ∩ S.disjSum T).card ≤ 7 :=
          (card_le_card inter_subset_right).trans_eq hcardST
        have horth := orth3_table ⟨(K ∩ S.disjSum T).card, by omega⟩ h3 h7
        simp only [horth, zero_mul]
  have ext4 : extract 4 (fun z t => (pencil A S T z t).det) 2 = 0 := by
    unfold extract
    simp_rw [mask_expansion, mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro K _
    by_cases h4 : (K ∩ S.disjSum T).card = 4
    · simp [bad K (Or.inr h4)]
    · simp_rw [← mul_assoc, ← Finset.sum_mul]
      have hle : (K ∩ S.disjSum T).card ≤ 7 :=
        (card_le_card inter_subset_right).trans_eq hcardST
      have horth := orth4_table ⟨(K ∩ S.disjSum T).card, by omega⟩ h4
      simp only [horth, zero_mul]
  have ext_scale (k : ℕ) (t : F) (h0 : extract k (fun z t => (pencil A S T z t).det) t = 0) :
      extract k (fun z t => normalize n t * (pencil A S T z t).det) t = 0 := by
    calc
      _ = normalize n t * extract k (fun z t => (pencil A S T z t).det) t := by
        unfold extract
        rw [mul_sum]
        apply sum_congr rfl
        intro z _
        ring
      _ = 0 := by rw [h0, mul_zero]
  have hscore := pencil_score25 A S T hS hT
  simp only [score25, ext_scale 3 3 ext3, ext_scale 4 2 ext4, mul_zero, add_zero] at hscore
  exact ha.ne_zero hscore.symm

private theorem pos_weight {I : Type*} [Fintype I] (v : I → F) (hv : v ≠ 0) :
    0 < (nzSet v).card := by
  classical
  apply card_pos.mpr
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩

private theorem rebalance_le {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (ha : IsUnit A.det)
    (v : Fin n → F) (h7 : (nzSet v).card + (nzSet (A.mulVec v)).card = 7)
    (hle : (nzSet v).card ≤ (nzSet (A.mulVec v)).card) :
    ∃ B : Matrix (Fin n) (Fin n) F, IsUnit B.det ∧ ∃ u : Fin n → F,
      (nzSet u).card = 3 ∧ (nzSet (B.mulVec u)).card = 4 ∧
      ((∃ x y : Fin n → F, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ B.mulVec x = y) →
       (∃ x y : Fin n → F, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ A.mulVec x = y)) := by
  have hv : v ≠ 0 := by
    intro h0
    have h1 : (nzSet v).card = 0 := by simp [nzSet, h0]
    have h2 : (nzSet (A.mulVec v)).card = 0 := by simp [nzSet, h0]
    omega
  have ha_pos : 0 < (nzSet v).card := pos_weight v hv
  have hcases :
      ((nzSet v).card = 1 ∧ (nzSet (A.mulVec v)).card = 6) ∨
      ((nzSet v).card = 2 ∧ (nzSet (A.mulVec v)).card = 5) ∨
      ((nzSet v).card = 3 ∧ (nzSet (A.mulVec v)).card = 4) := by
    omega
  rcases hcases with ⟨h1, h6⟩ | ⟨h2, h5⟩ | ⟨h3, h4⟩
  · obtain ⟨K, h34, hdet⟩ := exists_balanced_mask_16 A ha (nzSet v) (nzSet (A.mulVec v)) h1 h6
    exact rebalance_of_mask A v h7 K hdet h34
  · obtain ⟨K, h34, hdet⟩ := exists_balanced_mask_25 A ha v h2 h5
    exact rebalance_of_mask A v h7 K hdet h34
  · exact ⟨A, ha, v, h3, h4, id⟩

end WeightSevenRebalance

theorem OMA.solution :
    OMA.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro n A ha v h7
  change (WeightSevenRebalance.nzSet v).card + (WeightSevenRebalance.nzSet (A.mulVec v)).card = 7 at h7
  by_cases hle : (WeightSevenRebalance.nzSet v).card ≤ (WeightSevenRebalance.nzSet (A.mulVec v)).card
  · exact WeightSevenRebalance.rebalance_le A ha v h7 hle
  · have hinv_mul : A⁻¹ * A = 1 := A.nonsing_inv_mul ha
    have hmul_inv : A * A⁻¹ = 1 := A.mul_nonsing_inv ha
    have ha' : IsUnit (A⁻¹).det := by
      have hdet : A.det * (A⁻¹).det = 1 := by rw [← Matrix.det_mul, hmul_inv, Matrix.det_one]
      exact isUnit_iff_exists_inv'.mpr ⟨A.det, hdet⟩
    have hAv : A⁻¹.mulVec (A.mulVec v) = v := by
      rw [Matrix.mulVec_mulVec, hinv_mul, Matrix.one_mulVec]
    have h7' : (WeightSevenRebalance.nzSet (A.mulVec v)).card +
        (WeightSevenRebalance.nzSet (A⁻¹.mulVec (A.mulVec v))).card = 7 := by
      rw [hAv]
      omega
    have hle' : (WeightSevenRebalance.nzSet (A.mulVec v)).card ≤
        (WeightSevenRebalance.nzSet (A⁻¹.mulVec (A.mulVec v))).card := by
      rw [hAv]
      omega
    obtain ⟨B, hB, u, hu3, hBu4, hlift⟩ :=
      WeightSevenRebalance.rebalance_le A⁻¹ ha' (A.mulVec v) h7' hle'
    refine ⟨B, hB, u, hu3, hBu4, ?_⟩
    intro hw
    obtain ⟨x, y, hx, hy, hxy⟩ := hlift hw
    refine ⟨y, x, hy, hx, ?_⟩
    rw [← hxy, Matrix.mulVec_mulVec, hmul_inv, Matrix.one_mulVec]
