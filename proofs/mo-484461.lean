import OMAStatements.S_mo_484461
import Mathlib

namespace R484461

open Polynomial Matrix OMA.S_mo_484461

lemma det_L1 {R : Type*} [CommRing R] {m : ℕ} (A : Matrix (Fin (m+2)) (Fin (m+2)) R)
    (h1 : ∀ j : Fin m, A 0 j.succ.succ = 0) (h2 : ∀ j : Fin m, A j.succ.succ 0 = 0) :
    A.det = A 0 0 * (A.submatrix Fin.succ Fin.succ).det -
      A 0 1 * A 1 0 * (A.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ)).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [h1, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.succAbove_zero,
    Fin.val_zero, pow_zero, one_mul, Fin.val_succ, zero_add, pow_one]
  rw [Matrix.det_succ_column_zero (A.submatrix Fin.succ (Fin.succAbove (Fin.succ (0 : Fin (m+1))))),
    Fin.sum_univ_succ]
  simp only [Matrix.submatrix_apply, Fin.succAbove_zero]
  have e0 : (Fin.succAbove (Fin.succ (0 : Fin (m+1))) (0 : Fin (m+1))) = 0 := rfl
  simp only [e0, Fin.val_zero, pow_zero, one_mul, Fin.val_succ]
  have hz : ∀ i : Fin m, A i.succ.succ 0 = 0 := h2
  simp only [hz, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  have e1 : ((A.submatrix Fin.succ (Fin.succAbove (Fin.succ (0 : Fin (m+1))))).submatrix
      Fin.succ Fin.succ) = A.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ) := by
    ext i j
    simp only [Matrix.submatrix_apply, Function.comp_apply]
    congr 1
    all_goals (ext; simp [Fin.succAbove, Fin.lt_def])
  rw [e1]
  simp only [Fin.succ_zero_eq_one]
  ring

lemma det_L2 {R : Type*} [CommRing R] {m : ℕ} (A : Matrix (Fin (m+2)) (Fin (m+2)) R)
    (h1 : ∀ j : Fin m, A 0 j.succ.succ = A 1 j.succ.succ)
    (h2 : ∀ j : Fin m, A j.succ.succ 0 = A j.succ.succ 1) :
    A.det = (A 0 0 - A 1 0 - A 0 1 + A 1 1) * (A.submatrix Fin.succ Fin.succ).det -
      (A 0 1 - A 1 1) * (A 1 0 - A 1 1) *
        (A.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ)).det := by
  have h01 : (0 : Fin (m+2)) ≠ 1 := by simp
  set A1 := updateRow A 0 (A 0 + (-1 : R) • A 1) with hA1
  set A2 := updateCol A1 0 (fun k => A1 k 0 + (-1 : R) • A1 k 1) with hA2
  have d1 : A1.det = A.det := det_updateRow_add_smul_self A h01 (-1)
  have d2 : A2.det = A1.det := det_updateCol_add_smul_self A1 h01 (-1)
  have hs : ∀ i : Fin (m+1), i.succ ≠ 0 := fun i => Fin.succ_ne_zero i
  have s1 : A2.submatrix Fin.succ Fin.succ = A.submatrix Fin.succ Fin.succ := by
    ext i j
    simp [hA2, hA1, updateCol_apply, updateRow_apply, hs]
  have s2 : A2.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ) =
      A.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ) := by
    ext i j
    simp [hA2, hA1, updateCol_apply, updateRow_apply, hs]
  have L := det_L1 A2 (fun j => by
      simp [hA2, hA1, updateCol_apply, updateRow_apply, hs, h1 j])
    (fun j => by simp [hA2, hA1, updateCol_apply, updateRow_apply, hs, h2 j])
  rw [← d1, ← d2, L, s1, s2]
  simp [hA2, hA1, updateCol_apply, updateRow_apply, h01, h01.symm]
  ring

noncomputable def Mx (c : List ℕ) : Matrix (Fin c.length) (Fin c.length) ℤ[X] :=
  (X : ℤ[X]) • (cartan c).map Polynomial.C + (cartan c)ᵀ.map Polynomial.C

noncomputable def F (c : List ℕ) : ℤ[X] := (Mx c).det

lemma cartan_cons (x : ℕ) (d : List ℕ) (i j : Fin d.length) :
    cartan (x :: d) i.succ j.succ = cartan d i j := by
  unfold cartan
  simp only [Fin.val_succ, List.get_eq_getElem, List.getElem_cons_succ]
  split_ifs with h1 h2 h2 <;> first | rfl | omega

lemma Mx_cons (x : ℕ) (d : List ℕ) : (Mx (x :: d)).submatrix Fin.succ Fin.succ = Mx d := by
  ext i j
  simp [Mx, cartan_cons]

lemma Mx_cons2 (x y : ℕ) (d : List ℕ) :
    (Mx (x :: y :: d)).submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ) = Mx d := by
  ext i j
  simp [Mx, cartan_cons]

lemma Mx_apply (c : List ℕ) (i j : Fin c.length) :
    Mx c i j = X * Polynomial.C (cartan c i j) + Polynomial.C (cartan c j i) := by
  simp [Mx]

lemma F_two (d : List ℕ) (y : ℕ) (d' : List ℕ) (hd : d = y :: d') :
    F (2 :: d) = (X + 1) * F d - X * F d' := by
  subst hd
  unfold F
  rw [det_L1 (Mx (2 :: y :: d')), Mx_cons, Mx_cons2]
  · simp [Mx_apply, cartan]
    try ring
  · intro j; simp [Mx_apply, cartan]
  · intro j; simp [Mx_apply, cartan]

lemma F_step (y : ℕ) (hy : 2 ≤ y) (d : List ℕ) :
    F ((y+1) :: y :: d) = (X + 1) * F (y :: d) - X * F d := by
  unfold F
  have hy0 : y ≠ 0 := by omega
  have hy1 : 1 < 1 + y := by omega
  have hy2 : 1 < y + 1 := by omega
  rw [det_L2 (Mx ((y+1) :: y :: d)), Mx_cons, Mx_cons2]
  · have a00 : Mx ((y+1) :: y :: d) 0 0 = X + 1 := by simp [Mx_apply, cartan]
    have a01 : Mx ((y+1) :: y :: d) 0 1 = X := by simp [Mx_apply, cartan, hy0, hy1, hy2]
    have a10 : Mx ((y+1) :: y :: d) 1 0 = 1 := by simp [Mx_apply, cartan, hy0, hy1, hy2]
    have a11 : Mx ((y+1) :: y :: d) 1 1 = X + 1 := by
      simp [Mx_apply, cartan, hy0, hy1, hy2]
    rw [a00, a01, a10, a11]
    ring
  · intro j
    simp only [Mx_apply, cartan]
    simp
    split_ifs <;> first | rfl | omega
  · intro j
    simp only [Mx_apply, cartan]
    simp
    split_ifs <;> first | rfl | omega

inductive Good : List ℕ → Prop
  | one : Good [1]
  | two (d : List ℕ) : Good d → Good (2 :: d)
  | step (y : ℕ) (d : List ℕ) : 2 ≤ y → Good (y :: d) → Good ((y+1) :: y :: d)

lemma Good.ne_nil {c : List ℕ} (h : Good c) : ∃ y d, c = y :: d := by
  cases h with
  | one => exact ⟨1, [], rfl⟩
  | two d _ => exact ⟨2, d, rfl⟩
  | step y d _ _ => exact ⟨y+1, y :: d, rfl⟩

lemma Good.pos {c : List ℕ} (h : Good c) : ∀ x ∈ c, 1 ≤ x := by
  induction h with
  | one => simp
  | two d _ ih => intro x hx; simp at hx; rcases hx with rfl | hx; omega; exact ih x hx
  | step y d hy _ ih =>
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · omega
    · exact ih x (by simpa using hx)

noncomputable def geom (n : ℕ) : ℤ[X] := ∑ k ∈ Finset.range (n+1), (X : ℤ[X]) ^ k

lemma geom_rec (n : ℕ) : geom (n+2) = (X + 1) * geom (n+1) - X * geom n := by
  simp only [geom, Finset.sum_range_succ _ (n+2)]
  rw [Finset.sum_range_succ _ (n+1)]
  ring

lemma geom_succ (n : ℕ) : geom (n+1) = 1 + X * geom n := by
  unfold geom
  rw [Finset.sum_range_succ' _ (n+1), Finset.mul_sum]
  simp [pow_succ, mul_comm]
  ring

lemma F_nil : F [] = 1 := by simp [F]

lemma F_one : F [1] = X + 1 := by
  simp [F, Matrix.det_unique, Mx_apply, cartan]
  try ring

lemma key {c : List ℕ} (h : Good c) : F c = geom c.length ∧ F c.tail = geom (c.length - 1) := by
  induction h with
  | one => exact ⟨by rw [F_one]; simp [geom]; try ring, by simp [F_nil, geom]⟩
  | two d hd ih =>
    obtain ⟨y, d', rfl⟩ := hd.ne_nil
    refine ⟨?_, ih.1⟩
    rw [F_two _ y d' rfl, ih.1]
    simp only [List.tail_cons] at ih
    rw [ih.2]
    simp only [List.length_cons]
    rw [show d'.length + 1 + 1 = d'.length + 2 by ring, geom_rec]
    simp
  | step y d hy _ ih =>
    refine ⟨?_, ih.1⟩
    rw [F_step y hy d, ih.1]
    simp only [List.tail_cons] at ih
    rw [ih.2]
    simp only [List.length_cons]
    rw [geom_rec]
    simp

lemma det_cartan (c : List ℕ) (hc : ∀ x ∈ c, 1 ≤ x) : (cartan c).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · apply Finset.prod_eq_one
    intro i _
    have := hc _ (List.get_mem c i)
    simp only [cartan]
    rw [if_pos ⟨le_rfl, by omega⟩]
  · intro i j hij
    simp only [cartan]
    rw [if_neg]
    intro h
    exact absurd h.1 (not_le.2 hij)

lemma cp_eq (c : List ℕ) (hc : ∀ x ∈ c, 1 ≤ x) : (coxeter c).charpoly = F c := by
  set C := cartan c with hC
  have hd : C.det = 1 := det_cartan c hc
  have hu : IsUnit C.det := by rw [hd]; exact isUnit_one
  have hinv : C * C⁻¹ = 1 := Matrix.mul_nonsing_inv C hu
  have hmul : (Polynomial.C : ℤ →+* ℤ[X]).mapMatrix C *
      (charmatrix (coxeter c)) = Mx c := by
    rw [charmatrix, coxeter, Mx, Matrix.mul_sub, map_neg, Matrix.mul_neg, map_mul,
      ← Matrix.mul_assoc, ← map_mul, hinv, map_one, Matrix.one_mul, sub_neg_eq_add]
    congr 1
    ext i j
    simp [Matrix.mul_diagonal, RingHom.mapMatrix_apply, hC, mul_comm]
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, ← RingHom.map_det, hd, map_one, one_mul] at hdet
  exact hdet

def blk : ℕ → List ℕ
  | 0 => []
  | a+1 => (a+2) :: blk a

lemma blk_eq (a : ℕ) : ((List.range a).reverse.map (fun i => i + 2)) = blk a := by
  induction a with
  | zero => rfl
  | succ a ih => simp [List.range_succ, blk, ih]

lemma blk_good (d : List ℕ) (hd : Good d) (a : ℕ) : Good (blk (a+1) ++ d) := by
  induction a with
  | zero => exact Good.two d hd
  | succ a ih =>
    show Good ((a+3) :: (a+2) :: (blk a ++ d))
    exact Good.step (a+2) (blk a ++ d) (by omega) ih

lemma series_good (bl : List ℕ) (h : ∀ a ∈ bl, 0 < a) : Good (series bl) := by
  induction bl with
  | nil => exact Good.one
  | cons a rest ih =>
    have ha := h a (by simp)
    have hr : Good (series rest) := ih fun x hx => h x (by simp [hx])
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    have e : series ((a'+1) :: rest) = blk (a'+1) ++ series rest := by
      simp only [series, List.flatMap_cons, blk_eq, List.append_assoc]
    rw [e]
    exact blk_good _ hr a'

end R484461

open R484461 in
theorem OMA.solution : type_of% @OMA.S_mo_484461.main := by
  intro blocks hpos
  have hg := series_good blocks hpos
  have hp := hg.pos
  have hpt : ∀ x ∈ (OMA.S_mo_484461.series blocks).tail, 1 ≤ x :=
    fun x hx => hp x (List.mem_of_mem_tail hx)
  rw [cp_eq _ hp, cp_eq _ hpt, (key hg).1, (key hg).2]
  obtain ⟨y, d, he⟩ := hg.ne_nil
  rw [he]
  simp only [List.length_cons, Nat.add_sub_cancel]
  exact geom_succ _
