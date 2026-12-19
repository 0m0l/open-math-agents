import OMAStatements.S_mo_513380
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

open OMA.S_mo_513380 Matrix
namespace Tors
variable {R : Type} [CommRing R] {C D : BasedComplex4 R}

lemma independent (g f : ChainContraction C) :
    IsUnit (reidemeisterTorsion C g) ∧
    reidemeisterTorsion C f = reidemeisterTorsion C g := by
  let N := (fromBlocks g.Γ₀ C.d₂ 0 g.Γ₂).submatrix (evenToOddEquiv C) id
  have aux (t : ChainContraction C) : reidemeisterTorsion C t * N.det = 1 := by
    have e : C.d₂ * (t.Γ₁ - g.Γ₁) = (g.Γ₀ - t.Γ₀) * C.d₁ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, eq_sub_iff_add_eq'.mpr t.h₁,
        eq_sub_iff_add_eq'.mpr g.h₁]
      abel
    have h : t.Γ₁ * C.d₂ + C.d₃ * g.Γ₂ = 1 + (t.Γ₁ - g.Γ₁) * C.d₂ := by
      rw [Matrix.sub_mul, ← g.h₂]
      abel
    unfold reidemeisterTorsion torsionMatrix N
    rw [← det_mul, submatrix_mul_equiv, submatrix_id_id, fromBlocks_multiply,
      g.h₀, C.d₁₂, h, Matrix.zero_mul, Matrix.zero_mul, add_zero, add_zero,
      det_fromBlocks_zero₁₂, det_one, one_mul, det_one_add_mul_comm, e,
      det_one_add_mul_comm, Matrix.mul_sub, g.h₀, t.h₀, sub_self, add_zero, det_one]
  have u : IsUnit N.det := ⟨⟨_, _, (mul_comm ..).trans (aux g), aux g⟩, rfl⟩
  exact ⟨⟨⟨_, _, aux g, (mul_comm ..).trans (aux g)⟩, rfl⟩,
    u.mul_left_inj.mp ((aux f).trans (aux g).symm)⟩

variable (S : BasedSES C D) (g : ChainContraction C) (f : ChainContraction D)

lemma subadd {m n : Type} (A B : Matrix m m R) (i : n → m) :
    (A + B).submatrix i i = A.submatrix i i + B.submatrix i i := rfl

def lift : ChainContraction S.total where
  Γ₀ := reindex finSumFinEquiv finSumFinEquiv
    (fromBlocks g.Γ₀ (-(g.Γ₀ * S.φ₁ * f.Γ₀)) 0 f.Γ₀)
  Γ₁ := reindex finSumFinEquiv finSumFinEquiv
    (fromBlocks g.Γ₁ (-(g.Γ₁ * S.φ₂ * f.Γ₁)) 0 f.Γ₁)
  Γ₂ := reindex finSumFinEquiv finSumFinEquiv
    (fromBlocks g.Γ₂ (-(g.Γ₂ * S.φ₃ * f.Γ₂)) 0 f.Γ₂)
  h₀ := by
    unfold BasedSES.total
    simp only [reindex_apply]
    repeat rw [submatrix_mul_equiv, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_neg,
      ← Matrix.mul_assoc, g.h₀, f.h₀, Matrix.one_mul, neg_add_cancel, neg_zero, fromBlocks_one,
      submatrix_one_equiv]
  h₁ := by
    have e : g.Γ₀ * S.φ₁ + -(g.Γ₀ * S.φ₁ * f.Γ₀) * D.d₁ +
        (C.d₂ * -(g.Γ₁ * S.φ₂ * f.Γ₁) + S.φ₂ * f.Γ₁) = 0 := by
      rw [Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        eq_sub_iff_add_eq'.mpr g.h₁, Matrix.sub_mul, Matrix.one_mul,
        Matrix.mul_assoc g.Γ₀ C.d₁, eq_neg_of_add_eq_zero_left S.h₁₂,
        Matrix.mul_neg, Matrix.sub_mul, Matrix.neg_mul,
        Matrix.mul_assoc (g.Γ₀ * S.φ₁), eq_sub_iff_add_eq.mpr f.h₁,
        Matrix.mul_sub, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
      abel
    unfold BasedSES.total
    simp only [reindex_apply]
    repeat rw [submatrix_mul_equiv, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [← subadd]
    rw [fromBlocks_add, g.h₁, f.h₁, e, zero_add, fromBlocks_one, submatrix_one_equiv]
  h₂ := by
    have e : g.Γ₁ * S.φ₂ + -(g.Γ₁ * S.φ₂ * f.Γ₁) * D.d₂ +
        (C.d₃ * -(g.Γ₂ * S.φ₃ * f.Γ₂) + S.φ₃ * f.Γ₂) = 0 := by
      rw [Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        eq_sub_iff_add_eq'.mpr g.h₂, Matrix.sub_mul, Matrix.one_mul,
        Matrix.mul_assoc g.Γ₁ C.d₂, eq_neg_of_add_eq_zero_left S.h₂₃,
        Matrix.mul_neg, Matrix.sub_mul, Matrix.neg_mul,
        Matrix.mul_assoc (g.Γ₁ * S.φ₂), eq_sub_iff_add_eq.mpr f.h₂,
        Matrix.mul_sub, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
      abel
    unfold BasedSES.total
    simp only [reindex_apply]
    repeat rw [submatrix_mul_equiv, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [← subadd]
    rw [fromBlocks_add, g.h₂, f.h₂, e, zero_add, fromBlocks_one, submatrix_one_equiv]
  h₃ := by
    unfold BasedSES.total
    simp only [reindex_apply]
    repeat rw [submatrix_mul_equiv, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.neg_mul,
      Matrix.mul_assoc, g.h₃, f.h₃, Matrix.mul_one, add_neg_cancel, fromBlocks_one,
      submatrix_one_equiv]

section
variable {a b c d : ℕ}

def inc (a b : ℕ) : Matrix (Fin (a+b)) (Fin a) R :=
  (fromRows (1 : Matrix (Fin a) (Fin a) R) (0 : Matrix (Fin b) (Fin a) R)).submatrix
    finSumFinEquiv.symm id

def pr (X : Matrix (Fin a) (Fin b) R) : Matrix (Fin a) (Fin (a+b)) R :=
  (fromCols (1 : Matrix (Fin a) (Fin a) R) X).submatrix id finSumFinEquiv.symm

lemma piEq (X : Matrix (Fin a) (Fin b) R) : pr X * inc (R := R) a b = 1 := by
  unfold pr inc
  rw [submatrix_mul_equiv, submatrix_id_id]
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

lemma iEq (A : Matrix (Fin a) (Fin c) R) (B : Matrix (Fin a) (Fin d) R)
    (E : Matrix (Fin b) (Fin d) R) :
    reindex finSumFinEquiv finSumFinEquiv (fromBlocks A B 0 E) * inc c d = inc a b * A := by
  unfold inc
  rw [reindex_apply, submatrix_mul_equiv]
  ext i j
  simp only [submatrix_apply, Matrix.mul_apply, Fintype.sum_sum_type, id_eq]
  cases finSumFinEquiv.symm i <;> simp [Matrix.one_apply]

lemma pEq (A : Matrix (Fin a) (Fin c) R) (B : Matrix (Fin a) (Fin d) R)
    (E : Matrix (Fin b) (Fin d) R) (X : Matrix (Fin a) (Fin b) R)
    (Y : Matrix (Fin c) (Fin d) R) (h : B + X * E = A * Y) :
    pr X * reindex finSumFinEquiv finSumFinEquiv (fromBlocks A B 0 E) = A * pr Y := by
  unfold pr
  rw [reindex_apply, submatrix_mul_equiv]
  ext i j
  simp only [submatrix_apply, Matrix.mul_apply, Fintype.sum_sum_type, id_eq]
  cases finSumFinEquiv.symm j with
  | inl k => simp [Matrix.one_apply]
  | inr k => simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrArg (fun M => M i) h) k

end

def descend (t : ChainContraction S.total) : ChainContraction C := by
  let A₁ := reindex finSumFinEquiv finSumFinEquiv (fromBlocks C.d₁ S.φ₁ 0 D.d₁)
  let B₀ : Matrix (Fin (C.n₁ + D.n₁)) (Fin (C.n₀ + D.n₀)) R := t.Γ₀
  let A₂ := reindex finSumFinEquiv finSumFinEquiv (fromBlocks C.d₂ S.φ₂ 0 D.d₂)
  let B₁ : Matrix (Fin (C.n₂ + D.n₂)) (Fin (C.n₁ + D.n₁)) R := t.Γ₁
  let A₃ := reindex finSumFinEquiv finSumFinEquiv (fromBlocks C.d₃ S.φ₃ 0 D.d₃)
  let B₂ : Matrix (Fin (C.n₃ + D.n₃)) (Fin (C.n₂ + D.n₂)) R := t.Γ₂
  have h₀ : A₁ * B₀ = 1 := t.h₀
  have h₁ : B₀ * A₁ + A₂ * B₁ = 1 := t.h₁
  have h₂ : B₁ * A₂ + A₃ * B₂ = 1 := t.h₂
  have h₃ : B₂ * A₃ = 1 := t.h₃
  let X := -(S.φ₁ * f.Γ₀)
  let Y := -(S.φ₂ * f.Γ₁)
  let Z := -(S.φ₃ * f.Γ₂)
  let W : Matrix (Fin C.n₃) (Fin D.n₃) R := 0
  have p₁ : pr X * A₁ = C.d₁ * pr Y := by
    apply pEq
    unfold X Y
    rw [Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc,
      eq_neg_of_add_eq_zero_left S.h₁₂, Matrix.neg_mul, neg_neg,
      Matrix.mul_assoc, Matrix.mul_assoc, eq_sub_iff_add_eq'.mpr f.h₁,
      Matrix.mul_sub, Matrix.mul_one, sub_eq_add_neg]
  have p₂ : pr Y * A₂ = C.d₂ * pr Z := by
    apply pEq
    unfold Y Z
    rw [Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc,
      eq_neg_of_add_eq_zero_left S.h₂₃, Matrix.neg_mul, neg_neg,
      Matrix.mul_assoc, Matrix.mul_assoc, eq_sub_iff_add_eq'.mpr f.h₂,
      Matrix.mul_sub, Matrix.mul_one, sub_eq_add_neg]
  have p₃ : pr Z * A₃ = C.d₃ * pr W := by
    apply pEq
    unfold Z W
    rw [Matrix.neg_mul, Matrix.mul_assoc, f.h₃, Matrix.mul_one, add_neg_cancel, Matrix.mul_zero]
  have i₁ : A₁ * inc C.n₁ D.n₁ = inc C.n₀ D.n₀ * C.d₁ := iEq _ _ _
  have i₂ : A₂ * inc C.n₂ D.n₂ = inc C.n₁ D.n₁ * C.d₂ := iEq _ _ _
  have i₃ : A₃ * inc C.n₃ D.n₃ = inc C.n₂ D.n₂ * C.d₃ := iEq _ _ _
  refine ⟨pr Y * B₀ * inc C.n₀ D.n₀, pr Z * B₁ * inc C.n₁ D.n₁,
    pr W * B₂ * inc C.n₂ D.n₂, ?_, ?_, ?_, ?_⟩
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← p₁, Matrix.mul_assoc (pr X),
      h₀, Matrix.mul_one, piEq]
  · rw [Matrix.mul_assoc, ← i₁, ← Matrix.mul_assoc, Matrix.mul_assoc (pr Y) B₀,
      ← Matrix.mul_assoc C.d₂, ← Matrix.mul_assoc C.d₂, ← p₂,
      Matrix.mul_assoc (pr Y) A₂, ← Matrix.add_mul, ← Matrix.mul_add,
      h₁, Matrix.mul_one, piEq]
  · rw [Matrix.mul_assoc, ← i₂, ← Matrix.mul_assoc, Matrix.mul_assoc (pr Z) B₁,
      ← Matrix.mul_assoc C.d₃, ← Matrix.mul_assoc C.d₃, ← p₃,
      Matrix.mul_assoc (pr Z) A₃, ← Matrix.add_mul, ← Matrix.mul_add,
      h₂, Matrix.mul_one, piEq]
  · rw [Matrix.mul_assoc, ← i₃, ← Matrix.mul_assoc, Matrix.mul_assoc (pr W) B₂,
      h₃, Matrix.mul_one, piEq]

def shuffle (a b c d : ℕ) :
    ((Fin a ⊕ Fin b) ⊕ (Fin c ⊕ Fin d)) ≃ (Fin (a+c) ⊕ Fin (b+d)) :=
  (Equiv.sumSumSumComm _ _ _ _).trans (Equiv.sumCongr finSumFinEquiv finSumFinEquiv)

lemma shll {a b c d : ℕ} (i : Fin a) :
    shuffle a b c d (Sum.inl (Sum.inl i)) = Sum.inl (finSumFinEquiv (Sum.inl i)) := rfl
lemma shlr {a b c d : ℕ} (i : Fin b) :
    shuffle a b c d (Sum.inl (Sum.inr i)) = Sum.inr (finSumFinEquiv (Sum.inl i)) := rfl
lemma shrl {a b c d : ℕ} (i : Fin c) :
    shuffle a b c d (Sum.inr (Sum.inl i)) = Sum.inl (finSumFinEquiv (Sum.inr i)) := rfl
lemma shrr {a b c d : ℕ} (i : Fin d) :
    shuffle a b c d (Sum.inr (Sum.inr i)) = Sum.inr (finSumFinEquiv (Sum.inr i)) := rfl

lemma signDet {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
    (M : Matrix m m R) (e f : n ≃ m) :
    ∃ ε : R, (ε = 1 ∨ ε = -1) ∧ M.det = ε * (M.submatrix e f).det := by
  let p := e.trans f.symm
  have h : (M.submatrix e f).submatrix id p = M.submatrix e e := by
    ext i j
    simp [p, submatrix_apply]
  have z := det_permute' p (M.submatrix e f)
  rw [h, det_submatrix_equiv_self] at z
  rcases Int.units_eq_one_or (Equiv.Perm.sign p) with a | a
  · exact ⟨1, Or.inl rfl, by simpa [a] using z⟩
  · exact ⟨-1, Or.inr rfl, by simpa [a] using z⟩

lemma product (t : ChainContraction S.total) :
    ∃ ε : R, (ε = 1 ∨ ε = -1) ∧ reidemeisterTorsion S.total t =
      ε * reidemeisterTorsion C g * reidemeisterTorsion D f := by
  rw [(independent (lift S g f) t).2]
  let e : _ ≃ (Fin S.total.n₀ ⊕ Fin S.total.n₂) := shuffle C.n₀ C.n₂ D.n₀ D.n₂
  let o : _ ≃ (Fin S.total.n₁ ⊕ Fin S.total.n₃) := shuffle C.n₁ C.n₃ D.n₁ D.n₃
  let q := Equiv.sumCongr (evenToOddEquiv C) (evenToOddEquiv D)
  let r := (q.trans o).trans (evenToOddEquiv S.total).symm
  let M := torsionMatrix S.total (lift S g f)
  let B := (fromBlocks S.φ₁ 0 (-(g.Γ₁ * S.φ₂ * f.Γ₁)) S.φ₃).submatrix id (evenToOddEquiv D)
  have h : M.submatrix e r = fromBlocks (torsionMatrix C g) B 0 (torsionMatrix D f) := by
    ext i j
    have hr : evenToOddEquiv S.total (r j) = o (q j) :=
      (evenToOddEquiv S.total).apply_symm_apply (o (q j))
    simp only [M, torsionMatrix, submatrix_apply]
    rw [hr]
    change fromBlocks
      (reindex finSumFinEquiv finSumFinEquiv (fromBlocks C.d₁ S.φ₁ 0 D.d₁)) 0
      (reindex finSumFinEquiv finSumFinEquiv
        (fromBlocks g.Γ₁ (-(g.Γ₁ * S.φ₂ * f.Γ₁)) 0 f.Γ₁))
      (reindex finSumFinEquiv finSumFinEquiv (fromBlocks C.d₃ S.φ₃ 0 D.d₃))
      (shuffle C.n₀ C.n₂ D.n₀ D.n₂ i) (shuffle C.n₁ C.n₃ D.n₁ D.n₃ (q j)) = _
    clear hr
    rcases i with (i|i)|(i|i) <;> rcases j with j|j <;>
      simp only [q, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, B, submatrix_apply,
        fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        Matrix.zero_apply, id_eq] <;>
      first | cases evenToOddEquiv C j | cases evenToOddEquiv D j
    all_goals
      simp only [shll, shlr, shrl, shrr, reindex_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        submatrix_apply, Equiv.symm_apply_apply, Matrix.zero_apply]
  obtain ⟨ε, a, b⟩ := signDet M e r
  rw [h, det_fromBlocks_zero₂₁, ← mul_assoc] at b
  exact ⟨ε, a, b⟩

variable (U : TrivialUnits R)

lemma elementary (k : Fin 3) (u : Rˣ) (hu : U.mem u.1) :
    ∃ t : ChainContraction (elemComplex R k u), U.mem (reidemeisterTorsion _ t) := by
  fin_cases k
  · simp only [elemComplex]
    refine ⟨⟨Matrix.of (fun _ _ => u⁻¹.1), 0, 0, ?_, ?_, ?_, ?_⟩, ?_⟩
    all_goals first
      | exact Subsingleton.elim _ _
      | (ext i j; simp [Matrix.mul_apply, Matrix.one_apply, Subsingleton.elim i j])
      | (unfold reidemeisterTorsion
         rw [det_eq_elem_of_card_eq_one (by simp) (Sum.inl 0)]
         exact hu)
  · simp only [elemComplex]
    refine ⟨⟨0, Matrix.of (fun _ _ => u⁻¹.1), 0, ?_, ?_, ?_, ?_⟩, ?_⟩
    all_goals first
      | exact Subsingleton.elim _ _
      | (ext i j; simp [Matrix.mul_apply, Matrix.one_apply, Subsingleton.elim i j])
      | (unfold reidemeisterTorsion
         rw [det_eq_elem_of_card_eq_one (by simp) (Sum.inr 0)]
         exact U.inv_mem u hu)
  · simp only [elemComplex]
    refine ⟨⟨0, 0, Matrix.of (fun _ _ => u⁻¹.1), ?_, ?_, ?_, ?_⟩, ?_⟩
    all_goals first
      | exact Subsingleton.elim _ _
      | (ext i j; simp [Matrix.mul_apply, Matrix.one_apply, Subsingleton.elim i j])
      | (unfold reidemeisterTorsion
         rw [det_eq_elem_of_card_eq_one (by simp) (Sum.inr 0)]
         exact hu)

def Rel (a b : R) := ∃ u, U.mem u ∧ b = u * a

variable {U} {a b c : R}

lemma Rel.trans (h : Rel U a b) (k : Rel U b c) : Rel U a c := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨v, hv, rfl⟩ := k
  exact ⟨_, U.mul_mem hv hu, (mul_assoc ..).symm⟩

lemma Rel.rev (h : Rel U a b) (hb : IsUnit b) : Rel U b a := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨x, hx⟩ := hb.exists_right_inv
  obtain ⟨v, rfl⟩ := IsUnit.of_mul_eq_one (a * x) ((mul_assoc ..).symm.trans hx)
  exact ⟨_, U.inv_mem v hu, by rw [← mul_assoc, v.inv_mul, one_mul]⟩

lemma signMem {x : R} (h : x = 1 ∨ x = -1) : U.mem x := by
  rcases h with rfl | rfl
  · exact U.one_mem
  · exact U.neg_one_mem

lemma acyclic (h : SimpleHomotopyEquiv U C D) :
    Nonempty (ChainContraction C) ↔ Nonempty (ChainContraction D) := by
  induction h with
  | refl => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ i j => exact i.trans j
  | expand A k u hu T =>
    obtain ⟨w, _⟩ := elementary U k u hu
    exact ⟨fun ⟨v⟩ => ⟨lift T v w⟩, fun ⟨t⟩ => ⟨descend T w t⟩⟩

lemma invariant (h : SimpleHomotopyEquiv U C D) (v : ChainContraction C)
    (w : ChainContraction D) : Rel U (reidemeisterTorsion _ v) (reidemeisterTorsion _ w) := by
  induction h with
  | refl => exact ⟨1, U.one_mem, by rw [one_mul, (independent v w).2]⟩
  | symm _ ih => exact (ih w v).rev (independent v v).1
  | trans h _ i j =>
    obtain ⟨z⟩ := (acyclic h).mp ⟨v⟩
    exact (i v z).trans (j z w)
  | expand A k u hu T =>
    obtain ⟨z, hz⟩ := elementary U k u hu
    obtain ⟨s, hs, e⟩ := product T v z w
    exact ⟨_, U.mul_mem (signMem hs) hz, by rw [e, mul_right_comm]⟩

lemma combined (t : ChainContraction S.total) :
    Rel U (reidemeisterTorsion C g * reidemeisterTorsion D f) (reidemeisterTorsion _ t) := by
  obtain ⟨s, hs, e⟩ := product S g f t
  exact ⟨s, signMem hs, by rw [e, mul_assoc]⟩

lemma lens (q : ℕ) (x y : ZMod 29)
    (hx : (7 ^ q - 1) * x = 1) (hy : (7 ^ q - 1 : ZMod 29) * (7 - 1) = y) :
    ∃ t : ChainContraction (lensComplex q), reidemeisterTorsion _ t = y := by
  have hz : (7 - 1 : ZMod 29) * 5 = 1 := by decide
  unfold lensComplex
  refine ⟨⟨Matrix.of (fun _ _ => x), 0, Matrix.of (fun _ _ => 5), ?_, ?_, ?_, ?_⟩, ?_⟩
  · ext i j
    simpa [Matrix.mul_apply, Matrix.one_apply, Subsingleton.elim i j] using hx
  · ext i j
    simpa [Matrix.mul_apply, Matrix.one_apply, Subsingleton.elim i j, mul_comm] using hx
  · ext i j
    simpa [Matrix.mul_apply, Matrix.one_apply, Subsingleton.elim i j] using hz
  · ext i j
    simpa [Matrix.mul_apply, Matrix.one_apply, Subsingleton.elim i j, mul_comm] using hz
  · let A : Matrix (Fin 1) (Fin 1) (ZMod 29) := Matrix.of (fun _ _ => 7 ^ q - 1)
    let B : Matrix (Fin 1) (Fin 1) (ZMod 29) := Matrix.of (fun _ _ => 7 - 1)
    have h : evenToOddEquiv (lensComplex q) = Equiv.refl (Fin 1 ⊕ Fin 1) := by
      ext i
      rcases i with i|i <;> fin_cases i <;> rfl
    change ((fromBlocks A 0 0 B).submatrix id (evenToOddEquiv (lensComplex q))).det = y
    erw [h]
    change (fromBlocks A 0 0 B).det = y
    rw [det_fromBlocks_zero₁₂, det_unique, det_unique]
    exact hy

end Tors

open Tors

theorem OMA.solution : type_of% @OMA.S_mo_513380.main := by
  refine ⟨fun _ _ _ g f => independent g f, fun _ _ _ _ S g f =>
    ⟨⟨lift S g f⟩, product S g f⟩, fun _ _ _ _ _ h => invariant h, ?_, ?_⟩
  · intro R _ U L₁ Q₁ L₂ Q₂ S T h k a b c d
    have r := (combined S a c (lift S a c)).trans (invariant k (lift S a c) (lift T b d))
    have s := (combined (U := U) T b d (lift T b d)).rev
      (independent (lift T b d) (lift T b d)).1
    obtain ⟨u, hu, e⟩ := r.trans s
    obtain ⟨v, hv, p⟩ := (invariant h a b).rev (independent b b).1
    refine ⟨u * v, U.mul_mem hu hv, (independent b b).1.mul_right_inj.mp ?_⟩
    rw [e, p]
    ac_rfl
  · obtain ⟨a, ha⟩ := lens 1 5 7 (by decide) (by decide)
    obtain ⟨b, hb⟩ := lens 2 26 27 (by decide) (by decide)
    refine ⟨⟨a, ha⟩, ⟨b, hb⟩, ?_⟩
    intro h
    obtain ⟨u, ⟨i, hi⟩, e⟩ := invariant h a b
    rw [ha, hb] at e
    have hn : ∀ j : Fin 7, (27 : ZMod 29) ≠ 7 ^ j.val * 7 ∧
        (27 : ZMod 29) ≠ -(7 ^ j.val) * 7 := by decide
    rcases hi with rfl | rfl
    · exact (hn i).1 e
    · exact (hn i).2 e
