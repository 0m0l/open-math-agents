import OMAStatements.S_mo_268765
import Mathlib
-- Credit: @pankajarm

open LaurentPolynomial OMA.S_mo_268765
open scoped Matrix

namespace OMA.X179W4

abbrev LP (F : Type) [Field F] := LaurentPolynomial F

variable {F : Type} [Field F]

theorem cf_add (p q : LP F) (k : ℤ) : (p + q).coeff k = p.coeff k + q.coeff k := rfl
theorem cf_sub (p q : LP F) (k : ℤ) : (p - q).coeff k = p.coeff k - q.coeff k := rfl
theorem cf_neg (p : LP F) (k : ℤ) : (-p).coeff k = -p.coeff k := rfl
theorem cf_zero (k : ℤ) : (0 : LP F).coeff k = 0 := rfl

theorem cf_sum {ι : Type} (s : Finset ι) (f : ι → LP F) (k : ℤ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, cf_add, ih]

theorem cf_C (a : F) (k : ℤ) : (C a : LP F).coeff k = if k = 0 then a else 0 := C_apply a k

theorem cf_one (k : ℤ) : (1 : LP F).coeff k = if k = 0 then 1 else 0 := by
  rw [show (1 : LP F) = C 1 from (map_one C).symm, cf_C]

theorem cf_mul_eq_zero (p q : LP F) (k : ℤ)
    (h : ∀ a b, a + b = k → p.coeff a = 0 ∨ q.coeff b = 0) : (p * q).coeff k = 0 := by
  classical
  rw [AddMonoidAlgebra.coeff_mul]
  apply Finset.sum_eq_zero
  intro a _
  apply Finset.sum_eq_zero
  intro b _
  show (if a + b = k then p.coeff a * q.coeff b else 0) = 0
  split_ifs with hab
  · rcases h a b hab with h1 | h1 <;> simp [h1]
  · rfl

theorem cf_mul_single (p q : LP F) (k a0 b0 : ℤ) (hk : a0 + b0 = k)
    (h : ∀ a b, a + b = k → a ≠ a0 → p.coeff a = 0 ∨ q.coeff b = 0) :
    (p * q).coeff k = p.coeff a0 * q.coeff b0 := by
  classical
  rw [AddMonoidAlgebra.coeff_mul]
  unfold Finsupp.sum
  by_cases hp : p.coeff a0 = 0
  · rw [hp, zero_mul]
    apply Finset.sum_eq_zero
    intro a ha
    apply Finset.sum_eq_zero
    intro b _
    show (if a + b = k then p.coeff a * q.coeff b else 0) = 0
    split_ifs with hab
    · by_cases haa : a = a0
      · subst haa; exact absurd hp (Finsupp.mem_support_iff.mp ha)
      · rcases h a b hab haa with h1 | h1 <;> simp [h1]
    · rfl
  rw [Finset.sum_eq_single a0]
  · dsimp only
    by_cases hq : q.coeff b0 = 0
    · rw [hq, mul_zero]
      apply Finset.sum_eq_zero
      intro b _
      show (if a0 + b = k then p.coeff a0 * q.coeff b else 0) = 0
      split_ifs with hab
      · have : b = b0 := by omega
        subst this; simp [hq]
      · rfl
    rw [Finset.sum_eq_single b0]
    · simp [hk]
    · intro b _ hb
      show (if a0 + b = k then p.coeff a0 * q.coeff b else 0) = 0
      rw [if_neg]; omega
    · intro hb; exact absurd (Finsupp.notMem_support_iff.mp hb) hq
  · intro a _ haa
    apply Finset.sum_eq_zero
    intro b _
    show (if a + b = k then p.coeff a * q.coeff b else 0) = 0
    split_ifs with hab
    · rcases h a b hab haa with h1 | h1 <;> simp [h1]
    · rfl
  · intro ha; exact absurd (Finsupp.notMem_support_iff.mp ha) hp

theorem cf_mul_T (p : LP F) (m k : ℤ) : (p * T m).coeff k = p.coeff (k - m) := by
  rw [cf_mul_single p (T m) k (k - m) m (by ring)]
  · simp
  · intro a b hab ha; right; simp; omega


-- Subrings of positive / negative Laurent polynomials

def IsPosP (p : LP F) : Prop := ∀ k : ℤ, k < 0 → p.coeff k = 0
def IsNegP (p : LP F) : Prop := ∀ k : ℤ, 0 < k → p.coeff k = 0

def posSub (F : Type) [Field F] : Subring (LP F) where
  carrier := {p | IsPosP p}
  mul_mem' {p q} hp hq k hk := cf_mul_eq_zero p q k (fun a b hab => by
    by_cases ha : a < 0
    · exact Or.inl (hp a ha)
    · exact Or.inr (hq b (by omega)))
  one_mem' k hk := by rw [cf_one, if_neg (by omega)]
  add_mem' {p q} hp hq k hk := by rw [cf_add, hp k hk, hq k hk, add_zero]
  zero_mem' k _ := rfl
  neg_mem' {p} hp k hk := by rw [cf_neg, hp k hk, neg_zero]

def negSub (F : Type) [Field F] : Subring (LP F) where
  carrier := {p | IsNegP p}
  mul_mem' {p q} hp hq k hk := cf_mul_eq_zero p q k (fun a b hab => by
    by_cases ha : 0 < a
    · exact Or.inl (hp a ha)
    · exact Or.inr (hq b (by omega)))
  one_mem' k hk := by rw [cf_one, if_neg (by omega)]
  add_mem' {p q} hp hq k hk := by rw [cf_add, hp k hk, hq k hk, add_zero]
  zero_mem' k _ := rfl
  neg_mem' {p} hp k hk := by rw [cf_neg, hp k hk, neg_zero]

theorem mem_posSub (p : LP F) : p ∈ posSub F ↔ IsPosP p := Iff.rfl
theorem mem_negSub (p : LP F) : p ∈ negSub F ↔ IsNegP p := Iff.rfl

theorem C_mem_posSub (a : F) : C a ∈ posSub F := fun k hk => by rw [cf_C, if_neg (by omega)]
theorem C_mem_negSub (a : F) : C a ∈ negSub F := fun k hk => by rw [cf_C, if_neg (by omega)]

theorem pos_cf0_mul {p q : LP F} (hp : IsPosP p) (hq : IsPosP q) :
    (p * q).coeff 0 = p.coeff 0 * q.coeff 0 :=
  cf_mul_single p q 0 0 0 (by ring) (fun a b hab ha => by
    by_cases h : a < 0
    · exact Or.inl (hp a h)
    · exact Or.inr (hq b (by omega)))

theorem neg_cf0_mul {p q : LP F} (hp : IsNegP p) (hq : IsNegP q) :
    (p * q).coeff 0 = p.coeff 0 * q.coeff 0 :=
  cf_mul_single p q 0 0 0 (by ring) (fun a b hab ha => by
    by_cases h : 0 < a
    · exact Or.inl (hp a h)
    · exact Or.inr (hq b (by omega)))

def posEv (F : Type) [Field F] : posSub F →+* F where
  toFun x := (x : LP F).coeff 0
  map_one' := by simp
  map_mul' x y := pos_cf0_mul x.2 y.2
  map_zero' := rfl
  map_add' _ _ := rfl

def negEv (F : Type) [Field F] : negSub F →+* F where
  toFun x := (x : LP F).coeff 0
  map_one' := by simp
  map_mul' x y := neg_cf0_mul x.2 y.2
  map_zero' := rfl
  map_add' _ _ := rfl

theorem const_of_pos_neg {p : LP F} (hp : IsPosP p) (hq : IsNegP p) : p = C (p.coeff 0) := by
  apply LaurentPolynomial.ext
  intro k
  rw [cf_C]
  split_ifs with h
  · rw [h]
  · rcases lt_or_gt_of_ne h with h | h
    · exact hp k h
    · exact hq k h

-- Generic matrix lemmas over a subring with a coefficient-zero ring hom

section Generic

variable {n : ℕ}

abbrev Mat (F : Type) [Field F] (n : ℕ) := Matrix (Fin n) (Fin n) (LP F)

def MatIn (S : Subring (LP F)) (M : Mat F n) : Prop := ∀ i j, M i j ∈ S

def toSubM (S : Subring (LP F)) (M : Mat F n) (h : MatIn S M) : Matrix (Fin n) (Fin n) S :=
  fun i j => ⟨M i j, h i j⟩

theorem toSubM_map (S : Subring (LP F)) (M : Mat F n) (h : MatIn S M) :
    (toSubM S M h).map S.subtype = M := by
  ext i j; rfl

theorem MatIn.mul {S : Subring (LP F)} {M N : Mat F n} (hM : MatIn S M) (hN : MatIn S N) :
    MatIn S (M * N) := fun i j => by
  rw [Matrix.mul_apply]
  exact Subring.sum_mem _ (fun k _ => S.mul_mem (hM i k) (hN k j))

theorem MatIn.det {S : Subring (LP F)} {M : Mat F n} (hM : MatIn S M) : M.det ∈ S := by
  rw [← toSubM_map S M hM, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact (Matrix.det (toSubM S M hM)).2

theorem MatIn.adjugate {S : Subring (LP F)} {M : Mat F n} (hM : MatIn S M) :
    MatIn S M.adjugate := fun i j => by
  rw [← toSubM_map S M hM, ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate]
  exact (Matrix.adjugate (toSubM S M hM) i j).2

theorem MatIn.mapC (S : Subring (LP F)) (hS : ∀ a, C a ∈ S) (A : Matrix (Fin n) (Fin n) F) :
    MatIn S (A.map C) := fun i j => hS _

theorem MatIn.one (S : Subring (LP F)) : MatIn S (1 : Mat F n) := fun _ _ => by
  rw [Matrix.one_apply]; split_ifs
  · exact S.one_mem
  · exact S.zero_mem

variable (S : Subring (LP F)) (φ : S →+* F) (hφ : ∀ x : S, φ x = (x : LP F).coeff 0)
include hφ

theorem ev_toSub (M : Mat F n) (h : MatIn S M) :
    evalZero M = (toSubM S M h).map φ := by
  ext i j
  show (M i j).coeff 0 = φ ⟨M i j, h i j⟩
  rw [hφ]

theorem ev_mul' {M N : Mat F n} (hM : MatIn S M) (hN : MatIn S N) :
    evalZero (M * N) = evalZero M * evalZero N := by
  ext i j
  show ((M * N) i j).coeff 0 = _
  rw [Matrix.mul_apply, cf_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have := map_mul φ ⟨M i k, hM i k⟩ ⟨N k j, hN k j⟩
  rw [hφ, hφ, hφ] at this
  exact this

theorem ev_det' {M : Mat F n} (hM : MatIn S M) : M.det.coeff 0 = (evalZero M).det := by
  rw [ev_toSub S φ hφ M hM, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hφ]
  conv_lhs => rw [← toSubM_map S M hM, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  rfl

theorem ev_adj' {M : Mat F n} (hM : MatIn S M) :
    evalZero M.adjugate = (evalZero M).adjugate := by
  rw [ev_toSub S φ hφ M hM, ev_toSub S φ hφ _ hM.adjugate, ← RingHom.mapMatrix_apply,
    ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate]
  congr 1
  have h2 : (toSubM S M hM).adjugate.map S.subtype = M.adjugate := by
    rw [← RingHom.mapMatrix_apply, RingHom.map_adjugate, RingHom.mapMatrix_apply, toSubM_map]
  refine Matrix.ext fun i j => Subtype.ext ?_
  show M.adjugate i j = _
  rw [← h2]; rfl

end Generic


section Spec
variable {n : ℕ}

theorem pos_iff (M : Mat F n) : isPosLoop M ↔ MatIn (posSub F) M := Iff.rfl
theorem neg_iff (M : Mat F n) : isNegLoop M ↔ MatIn (negSub F) M := Iff.rfl

theorem ev_mul_pos {M N : Mat F n} (hM : isPosLoop M) (hN : isPosLoop N) :
    evalZero (M * N) = evalZero M * evalZero N := ev_mul' (posSub F) (posEv F) (fun _ => rfl) hM hN
theorem ev_mul_neg {M N : Mat F n} (hM : isNegLoop M) (hN : isNegLoop N) :
    evalZero (M * N) = evalZero M * evalZero N := ev_mul' (negSub F) (negEv F) (fun _ => rfl) hM hN
theorem ev_det_pos {M : Mat F n} (hM : isPosLoop M) : M.det.coeff 0 = (evalZero M).det :=
  ev_det' (posSub F) (posEv F) (fun _ => rfl) hM
theorem ev_det_neg {M : Mat F n} (hM : isNegLoop M) : M.det.coeff 0 = (evalZero M).det :=
  ev_det' (negSub F) (negEv F) (fun _ => rfl) hM
theorem ev_adj_pos {M : Mat F n} (hM : isPosLoop M) :
    evalZero M.adjugate = (evalZero M).adjugate := ev_adj' (posSub F) (posEv F) (fun _ => rfl) hM
theorem ev_adj_neg {M : Mat F n} (hM : isNegLoop M) :
    evalZero M.adjugate = (evalZero M).adjugate := ev_adj' (negSub F) (negEv F) (fun _ => rfl) hM

theorem pos_mul {M N : Mat F n} (hM : isPosLoop M) (hN : isPosLoop N) : isPosLoop (M * N) :=
  MatIn.mul (S := posSub F) hM hN
theorem neg_mul {M N : Mat F n} (hM : isNegLoop M) (hN : isNegLoop N) : isNegLoop (M * N) :=
  MatIn.mul (S := negSub F) hM hN
theorem pos_adj {M : Mat F n} (hM : isPosLoop M) : isPosLoop M.adjugate :=
  MatIn.adjugate (S := posSub F) hM
theorem neg_adj {M : Mat F n} (hM : isNegLoop M) : isNegLoop M.adjugate :=
  MatIn.adjugate (S := negSub F) hM
theorem pos_detP {M : Mat F n} (hM : isPosLoop M) : IsPosP M.det := MatIn.det (S := posSub F) hM
theorem neg_detP {M : Mat F n} (hM : isNegLoop M) : IsNegP M.det := MatIn.det (S := negSub F) hM
theorem pos_C (A : Matrix (Fin n) (Fin n) F) : isPosLoop (A.map C) :=
  MatIn.mapC (posSub F) C_mem_posSub A
theorem neg_C (A : Matrix (Fin n) (Fin n) F) : isNegLoop (A.map C) :=
  MatIn.mapC (negSub F) C_mem_negSub A
theorem pos_one : isPosLoop (1 : Mat F n) := MatIn.one (posSub F)
theorem neg_one : isNegLoop (1 : Mat F n) := MatIn.one (negSub F)
theorem ev_C (A : Matrix (Fin n) (Fin n) F) : evalZero (A.map C) = A := by
  ext i j; show (C (A i j)).coeff 0 = A i j; rw [cf_C, if_pos rfl]
theorem ev_one : evalZero (1 : Mat F n) = 1 := by
  rw [← Matrix.map_one C (map_zero C) (map_one C), ev_C]

theorem adj_mul_self {M : Mat F n} (h : M.det = 1) : M.adjugate * M = 1 := by
  rw [Matrix.adjugate_mul, h, one_smul]
theorem mul_adj_self {M : Mat F n} (h : M.det = 1) : M * M.adjugate = 1 := by
  rw [Matrix.mul_adjugate, h, one_smul]
theorem det_adj_one {M : Mat F n} (h : M.det = 1) : M.adjugate.det = 1 := by
  rw [Matrix.det_adjugate, h, one_pow]

-- triangular facts over F

theorem upper_mul {A B : Matrix (Fin n) (Fin n) F} (hA : isUpperTri A) (hB : isUpperTri B) :
    isUpperTri (A * B) := by
  have := Matrix.BlockTriangular.mul (b := id) (fun i j h => hA i j h) (fun i j h => hB i j h)
  exact fun i j h => this h

theorem lower_mul {A B : Matrix (Fin n) (Fin n) F} (hA : ∀ i j : Fin n, i < j → A i j = 0)
    (hB : ∀ i j : Fin n, i < j → B i j = 0) : ∀ i j : Fin n, i < j → (A * B) i j = 0 := by
  have := Matrix.BlockTriangular.mul (b := OrderDual.toDual) (fun i j h => hA i j h)
    (fun i j h => hB i j h)
  exact fun i j h => this h

theorem lower_diag_mul {A B : Matrix (Fin n) (Fin n) F} (hA : ∀ i j : Fin n, i < j → A i j = 0)
    (hB : ∀ i j : Fin n, i < j → B i j = 0) (i : Fin n) : (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h | h
    · rw [hB k i h, mul_zero]
    · rw [hA i k h, zero_mul]
  · simp

theorem unitLower_mul {A B : Matrix (Fin n) (Fin n) F} (hA : isUnitLowerTri A)
    (hB : isUnitLowerTri B) : isUnitLowerTri (A * B) :=
  ⟨lower_mul hA.1 hB.1, fun i => by rw [lower_diag_mul hA.1 hB.1, hA.2, hB.2, one_mul]⟩

theorem det_unitLower {A : Matrix (Fin n) (Fin n) F} (hA : isUnitLowerTri A) : A.det = 1 := by
  rw [Matrix.det_of_isLowerTriangular A (fun i j h => hA.1 i j h)]
  simp [hA.2]

theorem adj_eq_inv {A : Matrix (Fin n) (Fin n) F} (h : A.det = 1) : A.adjugate = A⁻¹ := by
  rw [Matrix.inv_def, h, Ring.inverse_one, one_smul]

theorem unitLower_adj {A : Matrix (Fin n) (Fin n) F} (hA : isUnitLowerTri A) :
    isUnitLowerTri A.adjugate := by
  have hd := det_unitLower hA
  haveI := Matrix.invertibleOfIsUnitDet A (by rw [hd]; exact isUnit_one)
  have hl : ∀ i j : Fin n, i < j → A.adjugate i j = 0 := by
    have := Matrix.blockTriangular_inv_of_blockTriangular (M := A) (b := OrderDual.toDual)
      (fun i j h => hA.1 i j h)
    rw [adj_eq_inv hd]
    exact fun i j h => this h
  refine ⟨hl, fun i => ?_⟩
  have h1 := congrFun (congrFun (Matrix.mul_adjugate A) i) i
  rw [lower_diag_mul hA.1 hl, hA.2, one_mul, hd, one_smul, Matrix.one_apply_eq] at h1
  exact h1

theorem upper_adj {A : Matrix (Fin n) (Fin n) F} (hA : isUpperTri A) (hd : A.det = 1) :
    isUpperTri A.adjugate := by
  haveI := Matrix.invertibleOfIsUnitDet A (by rw [hd]; exact isUnit_one)
  have := Matrix.blockTriangular_inv_of_blockTriangular (M := A) (b := id)
    (fun i j h => hA i j h)
  rw [adj_eq_inv hd]
  exact fun i j h => this h

end Spec

-- Part 1

section Part1
variable {n : ℕ}

theorem U_mul {u₁ u₂ : Mat F n} (h1 : inUMinus u₁) (h2 : inUMinus u₂) : inUMinus (u₁ * u₂) :=
  ⟨by rw [Matrix.det_mul, h1.1, h2.1, one_mul], neg_mul h1.2.1 h2.2.1, by
    rw [ev_mul_neg h1.2.1 h2.2.1]; exact unitLower_mul h1.2.2 h2.2.2⟩

theorem U_adj {u : Mat F n} (h : inUMinus u) : inUMinus u.adjugate :=
  ⟨det_adj_one h.1, neg_adj h.2.1, by rw [ev_adj_neg h.2.1]; exact unitLower_adj h.2.2⟩

theorem B_mul {b₁ b₂ : Mat F n} (h1 : inBMin b₁) (h2 : inBMin b₂) : inBMin (b₁ * b₂) :=
  ⟨by rw [Matrix.det_mul, h1.1, h2.1, one_mul], pos_mul h1.2.1 h2.2.1, by
    rw [ev_mul_pos h1.2.1 h2.2.1]; exact upper_mul h1.2.2 h2.2.2⟩

theorem B_evdet {b : Mat F n} (h : inBMin b) : (evalZero b).det = 1 := by
  rw [← ev_det_pos h.2.1, h.1, cf_one, if_pos rfl]

theorem U_evdet {u : Mat F n} (h : inUMinus u) : (evalZero u).det = 1 := by
  rw [← ev_det_neg h.2.1, h.1, cf_one, if_pos rfl]

theorem B_adj {b : Mat F n} (h : inBMin b) : inBMin b.adjugate :=
  ⟨det_adj_one h.1, pos_adj h.2.1, by rw [ev_adj_pos h.2.1]; exact upper_adj h.2.2 (B_evdet h)⟩

theorem const_of_pn {M : Mat F n} (hp : isPosLoop M) (hn : isNegLoop M) :
    M = (evalZero M).map C := by
  ext i j k
  exact congrArg (fun p : LP F => p.coeff k) (const_of_pos_neg (hp i j) (hn i j))

theorem UB_inter {M : Mat F n} (hu : inUMinus M) (hb : inBMin M) : M = 1 := by
  have h1 : evalZero M = 1 := by
    ext i j
    rcases lt_trichotomy i j with h | h | h
    · rw [hu.2.2.1 i j h, Matrix.one_apply_ne (ne_of_lt h)]
    · subst h; rw [hu.2.2.2 i, Matrix.one_apply_eq]
    · rw [hb.2.2 i j h, Matrix.one_apply_ne (ne_of_gt h)]
  rw [const_of_pn hb.2.1 hu.2.1, h1, Matrix.map_one C (map_zero C) (map_one C)]

theorem UB_unique {u₁ u₂ b₁ b₂ : Mat F n} (hu1 : inUMinus u₁) (hu2 : inUMinus u₂)
    (hb1 : inBMin b₁) (hb2 : inBMin b₂) (h : u₁ * b₁ = u₂ * b₂) : u₁ = u₂ ∧ b₁ = b₂ := by
  have key : u₂.adjugate * u₁ = b₂ * b₁.adjugate := by
    calc u₂.adjugate * u₁ = u₂.adjugate * (u₁ * b₁) * b₁.adjugate := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_adj_self hb1.1, Matrix.mul_one]
      _ = b₂ * b₁.adjugate := by
          rw [h, ← Matrix.mul_assoc, adj_mul_self hu2.1, Matrix.one_mul]
  have hX := UB_inter (U_mul (U_adj hu2) hu1) (key ▸ B_mul hb2 (B_adj hb1))
  have e1 : u₁ = u₂ := by
    calc u₁ = u₂ * (u₂.adjugate * u₁) := by
          rw [← Matrix.mul_assoc, mul_adj_self hu2.1, Matrix.one_mul]
      _ = u₂ := by rw [hX, Matrix.mul_one]
  refine ⟨e1, ?_⟩
  subst e1
  calc b₁ = u₁.adjugate * (u₁ * b₁) := by
        rw [← Matrix.mul_assoc, adj_mul_self hu1.1, Matrix.one_mul]
    _ = b₂ := by rw [h, ← Matrix.mul_assoc, adj_mul_self hu1.1, Matrix.one_mul]

end Part1


-- Part 2

section Part2
variable {n : ℕ}

def Bd (d : ℕ) (p : LP F) : Prop := ∀ k : ℤ, (d : ℤ) < |k| → p.coeff k = 0

theorem Bd_mono {d e : ℕ} {p : LP F} (h : Bd d p) (hde : d ≤ e) : Bd e p :=
  fun k hk => h k (lt_of_le_of_lt (by exact_mod_cast hde) hk)

theorem Bd_mul {d e : ℕ} {p q : LP F} (hp : Bd d p) (hq : Bd e q) : Bd (d + e) (p * q) := by
  intro k hk
  apply cf_mul_eq_zero
  intro a b hab
  by_cases ha : (d : ℤ) < |a|
  · exact Or.inl (hp a ha)
  · right; apply hq b
    have := abs_add_le a b
    rw [hab] at this
    push_cast at hk
    linarith

theorem Bd_add {d : ℕ} {p q : LP F} (hp : Bd d p) (hq : Bd d q) : Bd d (p + q) := by
  intro k hk; rw [cf_add, hp k hk, hq k hk, add_zero]

theorem Bd_zero (d : ℕ) : Bd d (0 : LP F) := fun _ _ => rfl

theorem Bd_one (d : ℕ) : Bd d (1 : LP F) := by
  intro k hk; rw [cf_one, if_neg]; intro h; subst h; simp at hk; omega

theorem Bd_sum {ι : Type} (s : Finset ι) (f : ι → LP F) {d : ℕ} (h : ∀ i ∈ s, Bd d (f i)) :
    Bd d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Bd_zero d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact Bd_add (h a (Finset.mem_insert_self _ _))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem Bd_prod {ι : Type} (s : Finset ι) (f : ι → LP F) {d : ℕ} (h : ∀ i ∈ s, Bd d (f i)) :
    Bd (s.card * d) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Bd_one 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have := Bd_mul (h a (Finset.mem_insert_self _ _))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))
    exact Bd_mono this (by rw [add_mul, one_mul, add_comm])

theorem Bd_usmul {d : ℕ} (u : ℤˣ) {p : LP F} (h : Bd d p) : Bd d (u • p) := by
  rcases Int.units_eq_one_or u with hu | hu
  · rw [hu, one_smul]; exact h
  · rw [hu, Units.neg_smul, one_smul]
    intro k hk; rw [cf_neg, h k hk, neg_zero]

theorem Bd_adj_entry {d : ℕ} (M : Mat F n) (hM : ∀ i j, Bd d (M i j)) (r c : Fin n) :
    Bd ((n - 1) * d) ((M.updateRow r (Pi.single c 1)).det) := by
  rw [Matrix.det_apply]
  apply Bd_sum
  intro σ _
  apply Bd_usmul
  set A := M.updateRow r (Pi.single c 1)
  rw [← Finset.mul_prod_erase Finset.univ (fun i => A (σ i) i) (Finset.mem_univ (σ.symm r))]
  have h0 : Bd 0 (A (σ (σ.symm r)) (σ.symm r)) := by
    simp only [A, Equiv.apply_symm_apply, Matrix.updateRow_self]
    rw [Pi.single_apply]; split_ifs
    · exact Bd_one 0
    · exact Bd_zero 0
  have h1 := Bd_prod (Finset.univ.erase (σ.symm r)) (fun i => A (σ i) i) (d := d) (by
    intro i hi
    have hne : σ i ≠ r := by
      intro h; apply Finset.ne_of_mem_erase hi; rw [← h, Equiv.symm_apply_apply]
    simp only [A, Matrix.updateRow_ne hne]
    exact hM _ _)
  have := Bd_mul h0 h1
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
    zero_add] at this
  exact this

theorem filt_mul (d₁ d₂ : ℕ) (M N : Mat F n) (hM : inFiltration d₁ M) (hN : inFiltration d₂ N) :
    inFiltration (d₁ + d₂) (M * N) := by
  refine ⟨by rw [Matrix.det_mul, hM.1, hN.1, one_mul], fun i j => ?_⟩
  rw [Matrix.mul_apply]
  exact Bd_sum _ _ (fun k _ => Bd_mul (hM.2 i k) (hN.2 k j))

theorem filt_adj (d : ℕ) (M : Mat F n) (hM : inFiltration d M) :
    inFiltration ((n - 1) * d) M.adjugate := by
  refine ⟨det_adj_one hM.1, fun i j => ?_⟩
  rw [Matrix.adjugate_apply]
  exact Bd_adj_entry M hM.2 j i

theorem Bd_exists (p : LP F) : ∃ d, Bd d p := by
  refine ⟨p.coeff.support.sup Int.natAbs, fun k hk => ?_⟩
  by_contra h
  have hmem : k ∈ p.coeff.support := Finsupp.mem_support_iff.mpr h
  have := Finset.le_sup (f := Int.natAbs) hmem
  rw [Int.abs_eq_natAbs] at hk
  omega

theorem filt_exists (M : Mat F n) (h : M.det = 1) : ∃ d, inFiltration d M := by
  choose D hD using fun ij : Fin n × Fin n => Bd_exists (M ij.1 ij.2)
  refine ⟨∑ ij, D ij, h, fun i j => Bd_mono (hD (i, j)) ?_⟩
  exact Finset.single_le_sum (f := D) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (i, j))

end Part2


-- Part 6

section Part6
variable {n : ℕ}

theorem tp_spec (hn : 0 < n) (M : Mat F n) (r s : Fin n) (q p : ℤ) :
    toPeriodic hn M (q * n + r) (p * n + s) = (M r s).coeff (p - q) := by
  have hpos : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  have hr1 : (q * n + (r : ℤ)) % n = r := by
    rw [Int.add_comm, Int.add_mul_emod_self_right]
    exact Int.emod_eq_of_lt (by omega) (by exact_mod_cast r.isLt)
  have hs1 : (p * n + (s : ℤ)) % n = s := by
    rw [Int.add_comm, Int.add_mul_emod_self_right]
    exact Int.emod_eq_of_lt (by omega) (by exact_mod_cast s.isLt)
  have hr2 : (q * n + (r : ℤ)) / n = q := by
    rw [Int.add_comm, Int.add_mul_ediv_right _ _ (ne_of_gt hpos),
      Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast r.isLt), zero_add]
  have hs2 : (p * n + (s : ℤ)) / n = p := by
    rw [Int.add_comm, Int.add_mul_ediv_right _ _ (ne_of_gt hpos),
      Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast s.isLt), zero_add]
  unfold toPeriodic
  dsimp only
  congr 2
  congr 1 <;> apply Fin.ext <;> simp only [hr1, hs1, Int.toNat_natCast]

theorem tp_decomp (hn : 0 < n) (i : ℤ) : ∃ (q : ℤ) (r : Fin n), i = q * n + r := by
  have hpos : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  refine ⟨i / n, ⟨(i % n).toNat, ?_⟩, ?_⟩
  · have := Int.emod_lt_of_pos i hpos; have := Int.emod_nonneg i (ne_of_gt hpos); omega
  · have := Int.emod_nonneg i (ne_of_gt hpos)
    simp only
    rw [Int.toNat_of_nonneg this]
    have := Int.ediv_mul_add_emod i n  -- may be named differently
    linarith

theorem part6 (hn : 0 < n) :
    (∀ M : Mat F n, ∀ i j : ℤ, toPeriodic hn M (i + n) (j + n) = toPeriodic hn M i j) ∧
      (∀ M N : Mat F n, toPeriodic hn M = toPeriodic hn N → M = N) ∧
      (∀ M : Mat F n, inBMin M ↔ (M.det = 1 ∧ ∀ i j : ℤ, j < i → toPeriodic hn M i j = 0)) ∧
      (∀ M : Mat F n, inUMinus M ↔ (M.det = 1 ∧ (∀ i j : ℤ, i < j → toPeriodic hn M i j = 0) ∧
          ∀ i : ℤ, toPeriodic hn M i i = 1)) := by
  have hnz : (0 : ℤ) < n := by exact_mod_cast hn
  refine ⟨fun M i j => ?_, fun M N h => ?_, fun M => ?_, fun M => ?_⟩
  · obtain ⟨q, r, rfl⟩ := tp_decomp hn i
    obtain ⟨p, s, rfl⟩ := tp_decomp hn j
    rw [show q * n + r + n = (q + 1) * n + r by ring, show p * n + s + n = (p + 1) * n + s by ring,
      tp_spec, tp_spec]
    congr 1; ring
  · ext r s k
    have := congrFun (congrFun h (0 * n + r)) (k * n + s)
    rw [tp_spec, tp_spec, sub_zero] at this
    exact this
  · constructor
    · rintro ⟨hd, hp, hu⟩
      refine ⟨hd, fun i j hij => ?_⟩
      obtain ⟨q, r, rfl⟩ := tp_decomp hn i
      obtain ⟨p, s, rfl⟩ := tp_decomp hn j
      rw [tp_spec]
      rcases lt_trichotomy p q with h | h | h
      · exact hp r s _ (by omega)
      · subst h
        rw [sub_self]
        exact hu r s (by exact_mod_cast (show (s : ℤ) < r by linarith))
      · exfalso
        have : (q + 1) * (n : ℤ) ≤ p * n := mul_le_mul_of_nonneg_right (by omega) hnz.le
        have := s.isLt; have := r.isLt
        nlinarith
    · rintro ⟨hd, h⟩
      refine ⟨hd, fun r s k hk => ?_, fun r s hrs => ?_⟩
      · have := h (0 * n + r) (k * n + s) (by
          have : k * (n : ℤ) ≤ -1 * n := mul_le_mul_of_nonneg_right (by omega) hnz.le
          have := s.isLt; nlinarith)
        rwa [tp_spec, sub_zero] at this
      · have := h (0 * n + r) (0 * n + s) (by
          have : (s : ℤ) < r := by exact_mod_cast hrs
          linarith)
        rwa [tp_spec, sub_self] at this
  · constructor
    · rintro ⟨hd, hn', hl, hdiag⟩
      refine ⟨hd, fun i j hij => ?_, fun i => ?_⟩
      · obtain ⟨q, r, rfl⟩ := tp_decomp hn i
        obtain ⟨p, s, rfl⟩ := tp_decomp hn j
        rw [tp_spec]
        rcases lt_trichotomy q p with h | h | h
        · exact hn' r s _ (by omega)
        · subst h
          rw [sub_self]
          exact hl r s (by exact_mod_cast (show (r : ℤ) < s by linarith))
        · exfalso
          have : (p + 1) * (n : ℤ) ≤ q * n := mul_le_mul_of_nonneg_right (by omega) hnz.le
          have := s.isLt; have := r.isLt
          nlinarith
      · obtain ⟨q, r, rfl⟩ := tp_decomp hn i
        rw [tp_spec, sub_self]
        exact hdiag r
    · rintro ⟨hd, h, hdiag⟩
      refine ⟨hd, fun r s k hk => ?_, fun r s hrs => ?_, fun r => ?_⟩
      · have := h (0 * n + r) (k * n + s) (by
          have : (1 : ℤ) * n ≤ k * n := mul_le_mul_of_nonneg_right (by omega) hnz.le
          have := r.isLt; nlinarith)
        rwa [tp_spec, sub_zero] at this
      · have := h (0 * n + r) (0 * n + s) (by
          have : (r : ℤ) < s := by exact_mod_cast hrs
          linarith)
        rwa [tp_spec, sub_self] at this
      · have := hdiag (0 * n + r)
        rwa [tp_spec, sub_self] at this

end Part6


-- Part 7

section Part7

theorem cf_CT (a : F) (m k : ℤ) : (C a * T m : LP F).coeff k = if k = m then a else 0 := by
  rw [cf_mul_T, cf_C]; congr 1; simp [sub_eq_zero]

theorem cf_T (m k : ℤ) : (T m : LP F).coeff k = if k = m then 1 else 0 := by
  rw [T_apply]; congr 1; simp [eq_comm]

theorem Bd_T {d : ℕ} (m : ℤ) (h : |m| ≤ d) : Bd d (T m : LP F) := by
  intro k hk; rw [cf_T, if_neg]; rintro rfl; linarith

theorem Bd_C (d : ℕ) (a : F) : Bd d (C a : LP F) := by
  intro k hk; rw [cf_C, if_neg]; rintro rfl; simp at hk; omega

theorem Bd_negP {d : ℕ} {p : LP F} (h : Bd d p) : Bd d (-p) := by
  intro k hk; rw [cf_neg, h k hk, neg_zero]

theorem part7_good (h2 : (2 : F) ≠ 0) :
    inFiltration 1 (witnessGood (F := F)) ∧
      ∃ u b : Matrix (Fin 2) (Fin 2) (LaurentPolynomial F),
        inUMinus u ∧ inBMin b ∧ witnessGood = u * b := by
  have hTT : (T (-1) * T 1 : LP F) = 1 := by rw [← T_add]; simp
  have hC2 : (C 2⁻¹ * C 2 : LP F) = 1 := by rw [← map_mul, inv_mul_cancel₀ h2, map_one]
  have hCC : (C 2⁻¹ + C 2⁻¹ : LP F) = 1 := by
    rw [← map_add, ← two_mul, mul_inv_cancel₀ h2, map_one]
  refine ⟨⟨?_, ?_⟩, !![1, C 2⁻¹ * T (-1); 0, 1], !![C 2⁻¹, 0; T 1, C 2], ⟨?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [witnessGood, Matrix.det_fin_two_of, hTT, one_mul, map_ofNat]; norm_num
  · intro i j
    fin_cases i <;> fin_cases j
    · exact Bd_one 1
    · exact Bd_T (-1) (by norm_num)
    · exact Bd_T 1 (by norm_num)
    · exact Bd_C 1 2
  · rw [Matrix.det_fin_two_of]; simp
  · intro i j
    fin_cases i <;> fin_cases j
    · exact (negSub F).one_mem
    · intro k hk; simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [cf_CT, if_neg (by omega)]
    · exact (negSub F).zero_mem
    · exact (negSub F).one_mem
  · constructor
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij
      show (C 2⁻¹ * T (-1) : LP F).coeff 0 = 0
      rw [cf_CT, if_neg (by norm_num)]
    · intro i
      fin_cases i
      · show (1 : LP F).coeff 0 = 1; rw [cf_one, if_pos rfl]
      · show (1 : LP F).coeff 0 = 1; rw [cf_one, if_pos rfl]
  · rw [Matrix.det_fin_two_of, zero_mul, sub_zero, hC2]
  · intro i j
    fin_cases i <;> fin_cases j
    · exact C_mem_posSub _
    · exact (posSub F).zero_mem
    · intro k hk; show (T 1 : LP F).coeff k = 0; rw [cf_T, if_neg (by omega)]
    · exact C_mem_posSub _
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij
    show (T 1 : LP F).coeff 0 = 0
    rw [cf_T, if_neg (by norm_num)]
  · rw [witnessGood, Matrix.mul_fin_two]
    congr 1
    simp only [one_mul, mul_zero, add_zero, zero_mul, zero_add, mul_one]
    rw [mul_assoc, hTT, mul_one, hCC, mul_assoc, mul_comm (T (-1)), ← mul_assoc, hC2, one_mul]


theorem part7_bfail :
    inFiltration 1 (witnessBirkhoffFail (F := F)) ∧
      ¬ ∃ gNeg gPos : Matrix (Fin 2) (Fin 2) (LaurentPolynomial F),
        inGMinus gNeg ∧ inGPlus gPos ∧ witnessBirkhoffFail = gNeg * gPos := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [witnessBirkhoffFail, Matrix.det_fin_two_of, ← T_add]; simp
  · intro i j
    fin_cases i <;> fin_cases j
    · exact Bd_T 1 (by norm_num)
    · exact Bd_zero 1
    · exact Bd_zero 1
    · exact Bd_T (-1) (by norm_num)
  · rintro ⟨g, p, hg, hp, hW⟩
    have h1 : g.adjugate * witnessBirkhoffFail = p := by
      rw [hW, ← Matrix.mul_assoc, adj_mul_self hg.1, Matrix.one_mul]
    have h2 := congrArg (fun M : Mat F 2 => (M 1 1).coeff (-1)) h1
    rw [hp.2 1 1 (-1) (by norm_num), Matrix.mul_apply, Fin.sum_univ_two] at h2
    have h3 : (witnessBirkhoffFail (F := F)) 0 1 = 0 := rfl
    have h4 : (witnessBirkhoffFail (F := F)) 1 1 = T (-1) := rfl
    rw [h3, h4, mul_zero, zero_add, cf_mul_T] at h2
    have h5 := congrFun (congrFun (ev_adj_neg hg.2.1) 1) 1
    rw [hg.2.2, Matrix.adjugate_one, Matrix.one_apply_eq] at h5
    have h6 : (g.adjugate 1 1).coeff 0 = 1 := h5
    norm_num at h2
    rw [h6] at h2
    exact one_ne_zero h2

theorem part7_gfail :
    inFiltration 0 (witnessGaussianFail (F := F)) ∧
      (∃ gNeg gPos : Matrix (Fin 2) (Fin 2) (LaurentPolynomial F),
        inGMinus gNeg ∧ inGPlus gPos ∧ witnessGaussianFail = gNeg * gPos) ∧
      ¬ ∃ u b : Matrix (Fin 2) (Fin 2) (LaurentPolynomial F),
        inUMinus u ∧ inBMin b ∧ witnessGaussianFail = u * b := by
  set A : Matrix (Fin 2) (Fin 2) F := !![0, -1; 1, 0] with hA
  have hW : (witnessGaussianFail (F := F)) = A.map C := by
    rw [witnessGaussianFail, hA]
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp
  have hd : (witnessGaussianFail (F := F)).det = 1 := by
    rw [witnessGaussianFail, Matrix.det_fin_two_of]; simp
  refine ⟨⟨hd, ?_⟩, ⟨1, _, ⟨Matrix.det_one, neg_one, ev_one⟩, ⟨hd, hW ▸ pos_C A⟩,
    (Matrix.one_mul _).symm⟩, ?_⟩
  · intro i j
    rw [hW]
    exact Bd_C 0 _
  · rintro ⟨u, b, hu, hb, hWub⟩
    have h1 : b = u.adjugate * A.map C := by
      rw [← hW, hWub, ← Matrix.mul_assoc, adj_mul_self hu.1, Matrix.one_mul]
    have hbn : isNegLoop b := h1 ▸ neg_mul (neg_adj hu.2.1) (neg_C A)
    have h2 : evalZero b = (evalZero u).adjugate * A := by
      rw [h1, ev_mul_neg (neg_adj hu.2.1) (neg_C A), ev_adj_neg hu.2.1, ev_C]
    have hL := unitLower_adj hu.2.2
    have h3 := hb.2.2 1 0 (by decide)
    rw [h2, Matrix.mul_apply, Fin.sum_univ_two, hL.2 1] at h3
    have h4 := hL.1 0 1 (by decide)
    simp [hA] at h3

end Part7


-- Vectors and truncations

section Vec
variable {n : ℕ}

abbrev Vec (F : Type) [Field F] (n : ℕ) := Fin n → LP F

theorem cf_tP (p : LP F) (k : ℤ) : (truncPos p).coeff k = if 0 ≤ k then p.coeff k else 0 := by
  show (Finsupp.filter (fun m : ℤ => 0 ≤ m) p.coeff) k = _
  rw [Finsupp.filter_apply]

theorem cf_tSP (p : LP F) (k : ℤ) :
    (truncStrictPos p).coeff k = if 0 < k then p.coeff k else 0 := by
  show (Finsupp.filter (fun m : ℤ => 0 < m) p.coeff) k = _
  rw [Finsupp.filter_apply]

theorem tP_of_pos {p : LP F} (hp : IsPosP p) : truncPos p = p := by
  apply LaurentPolynomial.ext; intro k; rw [cf_tP]; split_ifs with h
  · rfl
  · exact (hp k (by omega)).symm

theorem tP_pos (p : LP F) : IsPosP (truncPos p) := by
  intro k hk; rw [cf_tP, if_neg (by omega)]

theorem cf_mul_C (p : LP F) (a : F) (k : ℤ) : (p * C a).coeff k = p.coeff k * a := by
  rw [cf_mul_single p (C a) k k 0 (by ring)]
  · rw [cf_C, if_pos rfl]
  · intro a' b hab ha; right; rw [cf_C, if_neg (by omega)]

def PosV (v : Vec F n) : Prop := ∀ i, IsPosP (v i)

def tPV (w : Vec F n) : Vec F n := fun i => truncPos (w i)

theorem mulVec_apply' (M : Mat F n) (v : Vec F n) (i : Fin n) :
    (M *ᵥ v) i = ∑ j, M i j * v j := rfl

theorem posV_mulVec {M : Mat F n} {v : Vec F n} (hM : isPosLoop M) (hv : PosV v) :
    PosV (M *ᵥ v) := fun i => by
  rw [mulVec_apply']
  exact Subring.sum_mem (posSub F) (fun j _ => (posSub F).mul_mem (hM i j) (hv j))

theorem tPV_of_pos {v : Vec F n} (hv : PosV v) : tPV v = v := funext fun i => tP_of_pos (hv i)

/-- the strictly negative part does not affect nonnegative coefficients after a negative loop -/
theorem cf_neg_mul_eq {p q q' : LP F} (hp : IsNegP p) (k : ℤ) (hk : 0 ≤ k)
    (hq : ∀ b, 0 ≤ b → q.coeff b = q'.coeff b) : (p * q).coeff k = (p * q').coeff k := by
  have : (p * (q - q')).coeff k = 0 := by
    apply cf_mul_eq_zero
    intro a b hab
    by_cases ha : 0 < a
    · exact Or.inl (hp a ha)
    · right; rw [cf_sub, hq b (by omega), sub_self]
  rw [mul_sub, cf_sub, sub_eq_zero] at this
  exact this

theorem tPV_neg_comp {B : Mat F n} (hB : isNegLoop B) (w : Vec F n) :
    tPV (B *ᵥ tPV w) = tPV (B *ᵥ w) := by
  funext i
  apply LaurentPolynomial.ext; intro k
  rw [tPV, tPV, cf_tP, cf_tP]
  split_ifs with hk
  · rw [mulVec_apply', mulVec_apply', cf_sum, cf_sum]
    refine Finset.sum_congr rfl (fun j _ => cf_neg_mul_eq (hB i j) k hk (fun b hb => ?_))
    rw [tPV, cf_tP, if_pos hb]
  · rfl

end Vec

-- Part 3

section Part3
variable {n : ℕ}

theorem birk_of_surj (M : Mat F n) (hM : M.det = 1)
    (hs : ∀ j : Fin n, ∃ y : Vec F n, PosV y ∧ tPV (M *ᵥ y) = Pi.single j 1) :
    ∃ gNeg gPos : Mat F n, inGMinus gNeg ∧ inGPlus gPos ∧ M = gNeg * gPos := by
  choose Y hYp hY using hs
  set Ym : Mat F n := Matrix.of fun i j => Y j i with hYm
  set G := M * Ym with hG
  have hGe : ∀ i j, truncPos (G i j) = (1 : Mat F n) i j := by
    intro i j
    have := congrFun (hY j) i
    rw [tPV, Pi.single_apply] at this
    rw [Matrix.one_apply, ← this]
    rfl
  have hYpos : isPosLoop Ym := fun i j => hYp j i
  have hGcoef : ∀ i j k, 0 ≤ k → (G i j).coeff k = ((1 : Mat F n) i j).coeff k := by
    intro i j k hk
    rw [← hGe, cf_tP, if_pos hk]
  have hGneg : isNegLoop G := by
    intro i j k hk
    rw [hGcoef i j k hk.le, Matrix.one_apply]
    split_ifs
    · rw [cf_one, if_neg (by omega)]
    · rfl
  have hGev : evalZero G = 1 := by
    ext i j
    show (G i j).coeff 0 = _
    rw [hGcoef i j 0 le_rfl, Matrix.one_apply, Matrix.one_apply]
    split_ifs
    · rw [cf_one, if_pos rfl]
    · rfl
  have hdetG : G.det = Ym.det := by rw [hG, Matrix.det_mul, hM, one_mul]
  have hdY : Ym.det = 1 := by
    have h1 := const_of_pos_neg (pos_detP hYpos) (hdetG ▸ neg_detP hGneg)
    have h2 := ev_det_neg hGneg
    rw [hGev, Matrix.det_one, hdetG] at h2
    rw [h1, h2, map_one]
  refine ⟨G, Ym.adjugate, ⟨by rw [hdetG, hdY], hGneg, hGev⟩, ⟨det_adj_one hdY, pos_adj hYpos⟩, ?_⟩
  rw [hG, Matrix.mul_assoc, mul_adj_self hdY, Matrix.mul_one]

theorem toeplitzPos_val (M : Mat F n) (v : PosVec F n) :
    (toeplitzPos M v).1 = tPV (M *ᵥ v.1) := rfl

theorem part3 (M : Mat F n) (hM : M.det = 1) :
    (∃ gNeg gPos : Mat F n, inGMinus gNeg ∧ inGPlus gPos ∧ M = gNeg * gPos) ↔
      Function.Bijective (toeplitzPos M) := by
  constructor
  · rintro ⟨g, p, hg, hp, rfl⟩
    rw [Function.bijective_iff_has_inverse]
    let inv : PosVec F n → PosVec F n := fun v =>
      ⟨tPV (p.adjugate *ᵥ tPV (g.adjugate *ᵥ v.1)), fun i => tP_pos _⟩
    have hp' : ∀ v : Vec F n, PosV (tPV v) := fun v i => tP_pos _
    refine ⟨inv, fun v => ?_, fun v => ?_⟩
    · apply Subtype.ext
      show tPV (p.adjugate *ᵥ tPV (g.adjugate *ᵥ tPV ((g * p) *ᵥ v.1))) = v.1
      rw [tPV_neg_comp (neg_adj hg.2.1), Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
        adj_mul_self hg.1, Matrix.one_mul, tPV_of_pos (posV_mulVec hp.2 v.2),
        Matrix.mulVec_mulVec, adj_mul_self hp.1, Matrix.one_mulVec, tPV_of_pos v.2]
    · apply Subtype.ext
      show tPV ((g * p) *ᵥ tPV (p.adjugate *ᵥ tPV (g.adjugate *ᵥ v.1))) = v.1
      rw [tPV_of_pos (posV_mulVec (pos_adj hp.2) (hp' _)), ← Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec _ p, mul_adj_self hp.1, Matrix.one_mulVec, tPV_neg_comp hg.2.1,
        Matrix.mulVec_mulVec, mul_adj_self hg.1, Matrix.one_mulVec, tPV_of_pos v.2]
  · intro hb
    apply birk_of_surj M hM
    intro j
    have hej : ∀ i : Fin n, ∀ m : ℤ, m < 0 → ((Pi.single j 1 : Vec F n) i).coeff m = 0 := by
      intro i m hm
      rw [Pi.single_apply]; split_ifs
      · rw [cf_one, if_neg (by omega)]
      · rfl
    obtain ⟨y, hy⟩ := hb.2 ⟨Pi.single j 1, hej⟩
    exact ⟨y.1, y.2, congrArg Subtype.val hy⟩

end Part3


-- Part 4

section Part4
variable {n : ℕ}

theorem sum_reindex {R : Type} [AddCommMonoid R] {m : ℕ} (hm : m ≤ n) (g : Fin m → R) :
    (∑ j : Fin n, if h : j.val < m then g ⟨j.val, h⟩ else 0) = ∑ j : Fin m, g j := by
  let f : ℕ → R := fun j => if h : j < m then g ⟨j, h⟩ else 0
  have h1 : (∑ j : Fin n, if h : j.val < m then g ⟨j.val, h⟩ else 0) = ∑ j : Fin n, f j := rfl
  have h2 : (∑ j : Fin m, g j) = ∑ j : Fin m, f j :=
    Finset.sum_congr rfl (fun j _ => by simp [f, j.isLt])
  rw [h1, h2, Fin.sum_univ_eq_sum_range f, Fin.sum_univ_eq_sum_range f]
  symm
  apply Finset.sum_subset (Finset.range_subset_range.mpr hm)
  intro j _ hj
  simp only [Finset.mem_range, not_lt] at hj
  simp [f, show ¬ j < m by omega]

theorem LU_exists (A : Matrix (Fin n) (Fin n) F)
    (h : ∀ m (hm : m ≤ n), 0 < m → (A.submatrix (Fin.castLE hm) (Fin.castLE hm)).det ≠ 0) :
    ∃ L' : Matrix (Fin n) (Fin n) F, isUnitLowerTri L' ∧ isUpperTri (L' * A) := by
  have hx : ∀ i : Fin n, ∃ x : Fin i.val → F, ∀ j : Fin i.val,
      (∑ k : Fin i.val, x k * A (Fin.castLE i.isLt.le k) (Fin.castLE i.isLt.le j)) =
        -A i (Fin.castLE i.isLt.le j) := by
    intro i
    set B := A.submatrix (Fin.castLE i.isLt.le) (Fin.castLE i.isLt.le)
    set r : Fin i.val → F := fun j => A i (Fin.castLE i.isLt.le j)
    by_cases hi : i.val = 0
    · refine ⟨0, fun j => ?_⟩
      exact absurd j.isLt (by omega)
    have hB : IsUnit B.det := isUnit_iff_ne_zero.mpr (h _ _ (by omega))
    refine ⟨-(r ᵥ* B⁻¹), fun j => ?_⟩
    have : (-(r ᵥ* B⁻¹)) ᵥ* B = -r := by
      rw [Matrix.neg_vecMul, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hB, Matrix.vecMul_one]
    exact congrFun this j
  choose x hx using hx
  refine ⟨Matrix.of fun i k => if h : k.val < i.val then x i ⟨k.val, h⟩ else
    if k = i then 1 else 0, ⟨fun i k hik => ?_, fun i => ?_⟩, fun i j hji => ?_⟩
  · simp only [Matrix.of_apply]
    rw [dif_neg (by have := Fin.lt_def.mp hik; omega), if_neg (ne_of_gt hik)]
  · simp
  · rw [Matrix.mul_apply]
    have hsplit : ∀ k : Fin n, (Matrix.of fun i k => if h : k.val < i.val then x i ⟨k.val, h⟩ else
        if k = i then (1 : F) else 0) i k * A k j =
        (if h : k.val < i.val then x i ⟨k.val, h⟩ * A (Fin.castLE i.isLt.le ⟨k.val, h⟩) j
          else 0) + (if k = i then A k j else 0) := by
      intro k
      simp only [Matrix.of_apply]
      split_ifs with h1 h2 h2
      · exfalso; subst h2; omega
      · rw [add_zero]; rfl
      · simp
      · simp
    rw [Finset.sum_congr rfl (fun k _ => hsplit k), Finset.sum_add_distrib,
      sum_reindex i.isLt.le (fun k' => x i k' * A (Fin.castLE i.isLt.le k') j),
      Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true]
    have hj : j.val < i.val := hji
    have := hx i ⟨j.val, hj⟩
    have hc : Fin.castLE i.isLt.le ⟨j.val, hj⟩ = j := Fin.ext rfl
    rw [hc] at this
    rw [this, neg_add_cancel]

theorem lead_mul {A B : Matrix (Fin n) (Fin n) F} (hA : ∀ i j : Fin n, i < j → A i j = 0)
    {m : ℕ} (hm : m ≤ n) :
    (A * B).submatrix (Fin.castLE hm) (Fin.castLE hm) =
      A.submatrix (Fin.castLE hm) (Fin.castLE hm) * B.submatrix (Fin.castLE hm) (Fin.castLE hm) := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  rw [← sum_reindex hm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  split_ifs with hk
  · rfl
  · rw [hA _ _ (by rw [Fin.lt_def]; simp; omega), zero_mul]

theorem lead_ne_zero {L B : Matrix (Fin n) (Fin n) F} (hL : isUnitLowerTri L) (hB : isUpperTri B)
    (hd : B.det = 1) {m : ℕ} (hm : m ≤ n) :
    ((L * B).submatrix (Fin.castLE hm) (Fin.castLE hm)).det ≠ 0 := by
  rw [lead_mul hL.1 hm, Matrix.det_mul]
  have h1 : (L.submatrix (Fin.castLE hm) (Fin.castLE hm)).det = 1 :=
    det_unitLower ⟨fun i j h => hL.1 _ _ (by rw [Fin.lt_def] at h ⊢; simpa using h),
      fun i => hL.2 _⟩
  have h2 := Matrix.det_of_isUpperTriangular (M := B.submatrix (Fin.castLE hm) (Fin.castLE hm))
    (fun i j h => hB _ _ (by rw [Fin.lt_def] at h ⊢; simpa using h))
  have h3 := Matrix.det_of_isUpperTriangular (M := B) (fun i j h => hB _ _ h)
  rw [hd] at h3
  have h4 : ∀ i, B i i ≠ 0 := fun i hi =>
    one_ne_zero (h3.trans (Finset.prod_eq_zero (Finset.mem_univ i) hi))
  rw [h1, h2, one_mul]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => h4 _)

theorem adjF_mul {A : Matrix (Fin n) (Fin n) F} (h : A.det = 1) : A.adjugate * A = 1 := by
  rw [Matrix.adjugate_mul, h, one_smul]
theorem mulF_adj {A : Matrix (Fin n) (Fin n) F} (h : A.det = 1) : A * A.adjugate = 1 := by
  rw [Matrix.mul_adjugate, h, one_smul]
theorem detF_adj {A : Matrix (Fin n) (Fin n) F} (h : A.det = 1) : A.adjugate.det = 1 := by
  rw [Matrix.det_adjugate, h, one_pow]

theorem detC (A : Matrix (Fin n) (Fin n) F) : (A.map C).det = C A.det := by
  rw [RingHom.map_det C A]; rfl

theorem mapC_mul (A B : Matrix (Fin n) (Fin n) F) : (A * B).map C = A.map C * B.map C :=
  Matrix.map_mul

theorem part4 (M : Mat F n) :
    (∃ u b : Mat F n, inUMinus u ∧ inBMin b ∧ M = u * b) ↔
      (∃ gNeg gPos : Mat F n, inGMinus gNeg ∧ inGPlus gPos ∧ M = gNeg * gPos ∧
        ∀ m (hm : m ≤ n), 0 < m →
          ((evalZero gPos).submatrix (Fin.castLE hm) (Fin.castLE hm)).det ≠ 0) := by
  constructor
  · rintro ⟨u, b, hu, hb, rfl⟩
    set L := evalZero u
    have hLd : L.det = 1 := U_evdet hu
    refine ⟨u * L.adjugate.map C, L.map C * b, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [Matrix.det_mul, hu.1, detC, detF_adj hLd, map_one, one_mul]
    · exact neg_mul hu.2.1 (neg_C _)
    · rw [ev_mul_neg hu.2.1 (neg_C _), ev_C, mulF_adj hLd]
    · rw [Matrix.det_mul, hb.1, detC, hLd, map_one, one_mul]
    · exact pos_mul (pos_C _) hb.2.1
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ (L.map C), ← mapC_mul, adjF_mul hLd,
        Matrix.map_one C (map_zero C) (map_one C), Matrix.one_mul]
    · intro m hm _
      rw [ev_mul_pos (pos_C _) hb.2.1, ev_C]
      exact lead_ne_zero hu.2.2 hb.2.2 (B_evdet hb) hm
  · rintro ⟨g, p, hg, hp, rfl, hlead⟩
    obtain ⟨L', hL', hU⟩ := LU_exists (evalZero p) hlead
    have hL'd := det_unitLower hL'
    set L := L'.adjugate
    refine ⟨g * L.map C, L'.map C * p, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [Matrix.det_mul, hg.1, detC, detF_adj hL'd, map_one, one_mul]
    · exact neg_mul hg.2.1 (neg_C _)
    · rw [ev_mul_neg hg.2.1 (neg_C _), ev_C, hg.2.2, Matrix.one_mul]
      exact unitLower_adj hL'
    · rw [Matrix.det_mul, hp.1, detC, hL'd, map_one, one_mul]
    · exact pos_mul (pos_C _) hp.2
    · rw [ev_mul_pos (pos_C _) hp.2, ev_C]; exact hU
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ (L'.map C), ← mapC_mul, adjF_mul hL'd,
        Matrix.map_one C (map_zero C) (map_one C), Matrix.one_mul]

end Part4


-- Part 5

section Part5
variable {n : ℕ}

def Pk (k : ℕ) (w : Vec F n) : Vec F n :=
  fun i => if i.val < k then truncPos (w i) else truncStrictPos (w i)

def InW (k : ℕ) (v : Vec F n) : Prop := PosV v ∧ ∀ i : Fin n, k ≤ i.val → (v i).coeff 0 = 0

theorem toeplitzW_val (k : ℕ) (M : Mat F n) (v : IwahoriVec F n k) :
    (toeplitzW k M v).1 = Pk k (M *ᵥ v.1) := rfl

theorem cf_Pk (k : ℕ) (w : Vec F n) (i : Fin n) (m : ℤ) :
    (Pk k w i).coeff m = if i.val < k then (if 0 ≤ m then (w i).coeff m else 0)
      else (if 0 < m then (w i).coeff m else 0) := by
  unfold Pk; split_ifs <;> simp_all [cf_tP, cf_tSP]

theorem Pk_of_InW {k : ℕ} {v : Vec F n} (hv : InW k v) : Pk k v = v := by
  funext i; apply LaurentPolynomial.ext; intro m
  rw [cf_Pk]
  split_ifs with h1 h2 h3
  · rfl
  · exact (hv.1 i m (by omega)).symm
  · rfl
  · rcases lt_or_eq_of_le (not_lt.mp h3) with h | h
    · exact (hv.1 i m h).symm
    · subst h; exact (hv.2 i (by omega)).symm

theorem InW_Pk (k : ℕ) (w : Vec F n) : InW k (Pk k w) := by
  refine ⟨fun i m hm => ?_, fun i hi => ?_⟩
  · rw [cf_Pk]; split_ifs <;> first | rfl | omega
  · rw [cf_Pk, if_neg (by omega), if_neg (by omega)]

theorem Pk_diff (k : ℕ) (w : Vec F n) (j : Fin n) (b : ℤ) (hb : 0 < b ∨ (b = 0 ∧ j.val < k)) :
    (Pk k w j - w j).coeff b = 0 := by
  rw [cf_sub, cf_Pk]
  split_ifs with h1 h2 h3 <;> first | exact sub_self _ | omega

theorem Pk_neg_comp {B : Mat F n} (hB : isNegLoop B)
    (hl : ∀ i j : Fin n, i < j → (B i j).coeff 0 = 0) (k : ℕ) (w : Vec F n) :
    Pk k (B *ᵥ Pk k w) = Pk k (B *ᵥ w) := by
  funext i; apply LaurentPolynomial.ext; intro m
  rw [cf_Pk, cf_Pk]
  have key : (i.val < k ∧ 0 ≤ m) ∨ 0 < m →
      ((B *ᵥ Pk k w) i).coeff m = ((B *ᵥ w) i).coeff m := by
    intro hm
    rw [mulVec_apply', mulVec_apply', cf_sum, cf_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have : (B i j * (Pk k w j - w j)).coeff m = 0 := by
      apply cf_mul_eq_zero
      intro a b hab
      by_cases ha : 0 < a
      · exact Or.inl (hB i j a ha)
      · by_cases hb : 0 < b
        · exact Or.inr (Pk_diff k w j b (Or.inl hb))
        · have ha0 : a = 0 := by omega
          have hb0 : b = 0 := by omega
          subst ha0 hb0
          by_cases hj : j.val < k
          · exact Or.inr (Pk_diff k w j 0 (Or.inr ⟨rfl, hj⟩))
          · left; apply hl
            rw [Fin.lt_def]; omega
    rw [mul_sub, cf_sub, sub_eq_zero] at this
    exact this
  split_ifs with h1 h2 h3
  · exact key (Or.inl ⟨h1, h2⟩)
  · rfl
  · exact key (Or.inr h3)
  · rfl

theorem InW_mulVec {k : ℕ} {A : Mat F n} (hA : isPosLoop A) (hu : isUpperTri (evalZero A))
    {v : Vec F n} (hv : InW k v) : InW k (A *ᵥ v) := by
  refine ⟨posV_mulVec hA hv.1, fun i hi => ?_⟩
  rw [mulVec_apply', cf_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [pos_cf0_mul (hA i j) (hv.1 j)]
  by_cases hj : k ≤ j.val
  · rw [hv.2 j hj, mul_zero]
  · rw [show (A i j).coeff 0 = evalZero A i j from rfl, hu i j (by rw [Fin.lt_def]; omega),
      zero_mul]

theorem part5_fwd {u b : Mat F n} (hu : inUMinus u) (hb : inBMin b) (k : ℕ) :
    Function.Bijective (toeplitzW k (u * b)) := by
  rw [Function.bijective_iff_has_inverse]
  have hlu : ∀ i j : Fin n, i < j → (u i j).coeff 0 = 0 := hu.2.2.1
  have hla : ∀ i j : Fin n, i < j → (u.adjugate i j).coeff 0 = 0 := (U_adj hu).2.2.1
  have hba := B_adj hb
  refine ⟨fun v => ⟨Pk k (b.adjugate *ᵥ Pk k (u.adjugate *ᵥ v.1)), InW_Pk k _⟩,
    fun v => ?_, fun v => ?_⟩
  · apply Subtype.ext
    show Pk k (b.adjugate *ᵥ Pk k (u.adjugate *ᵥ Pk k ((u * b) *ᵥ v.1))) = v.1
    have hv : InW k v.1 := v.2
    rw [Pk_neg_comp (neg_adj hu.2.1) hla, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      adj_mul_self hu.1, Matrix.one_mul, Pk_of_InW (InW_mulVec hb.2.1 hb.2.2 hv),
      Matrix.mulVec_mulVec, adj_mul_self hb.1, Matrix.one_mulVec, Pk_of_InW hv]
  · apply Subtype.ext
    show Pk k ((u * b) *ᵥ Pk k (b.adjugate *ᵥ Pk k (u.adjugate *ᵥ v.1))) = v.1
    have hv : InW k v.1 := v.2
    rw [Pk_of_InW (InW_mulVec hba.2.1 hba.2.2 (InW_Pk k _)), ← Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec _ b, mul_adj_self hb.1, Matrix.one_mulVec, Pk_neg_comp hu.2.1 hlu,
      Matrix.mulVec_mulVec, mul_adj_self hu.1, Matrix.one_mulVec, Pk_of_InW hv]



theorem inj_minor {g p : Mat F n} (hg : inGMinus g) (hp : inGPlus p) {m : ℕ} (hm : m ≤ n)
    (hinj : Function.Injective (toeplitzW m (g * p))) :
    ((evalZero p).submatrix (Fin.castLE hm) (Fin.castLE hm)).det ≠ 0 := by
  intro hdet
  set A := evalZero p with hAdef
  obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  set X : Fin n → F := fun i => if h : i.val < m then x ⟨i.val, h⟩ else 0 with hX
  have hAX : ∀ i : Fin n, i.val < m → (A *ᵥ X) i = 0 := by
    intro i hi
    have h1 := congrFun hx ⟨i.val, hi⟩
    rw [Pi.zero_apply] at h1
    rw [← h1]
    show ∑ j, A i j * X j = ∑ j, A (Fin.castLE hm ⟨i.val, hi⟩) (Fin.castLE hm j) * x j
    rw [← sum_reindex hm (fun j => A (Fin.castLE hm ⟨i.val, hi⟩) (Fin.castLE hm j) * x j)]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [hX]
    split_ifs with hj
    · rfl
    · rw [mul_zero]
  have hdA : A.det = 1 := by rw [hAdef, ← ev_det_pos hp.2, hp.1, cf_one, if_pos rfl]
  set cv : Vec F n := fun i => C (X i) with hcv
  set c2 : Vec F n := fun i => C ((A *ᵥ X) i) with hc2
  have hcvpos : PosV cv := fun i => C_mem_posSub _
  have hc2pos : PosV c2 := fun i => C_mem_posSub _
  have hadjc : ∀ i, ((p.adjugate *ᵥ c2) i).coeff 0 = X i := by
    intro i
    rw [mulVec_apply', cf_sum]
    have : ∀ j, (p.adjugate i j * c2 j).coeff 0 = A.adjugate i j * (A *ᵥ X) j := by
      intro j
      rw [hc2]; dsimp only
      rw [cf_mul_C]
      congr 1
      exact congrFun (congrFun (ev_adj_pos hp.2) i) j
    rw [Finset.sum_congr rfl (fun j _ => this j)]
    show (A.adjugate *ᵥ (A *ᵥ X)) i = X i
    rw [Matrix.mulVec_mulVec, adjF_mul hdA, Matrix.one_mulVec]
  have hvW : InW m cv := ⟨hcvpos, fun i hi => by
    rw [hcv]; dsimp only; rw [cf_C, if_pos rfl, hX]; dsimp only; rw [dif_neg (by omega)]⟩
  set w : Vec F n := cv - p.adjugate *ᵥ c2 with hw
  have hwW : InW m w := by
    refine ⟨fun i => (posSub F).sub_mem (hcvpos i) (posV_mulVec (pos_adj hp.2) hc2pos i),
      fun i _ => ?_⟩
    rw [hw, Pi.sub_apply, cf_sub, hadjc, hcv]
    dsimp only
    rw [cf_C, if_pos rfl, sub_self]
  have hpw : p *ᵥ w = p *ᵥ cv - c2 := by
    rw [hw, Matrix.mulVec_sub, Matrix.mulVec_mulVec, mul_adj_self hp.1, Matrix.one_mulVec]
  have hPk : Pk m (p *ᵥ w) = Pk m (p *ᵥ cv) := by
    rw [hpw]
    funext i; apply LaurentPolynomial.ext; intro k
    rw [cf_Pk, cf_Pk, Pi.sub_apply, cf_sub, hc2]
    dsimp only
    rw [cf_C]
    split_ifs with h1 h2 h3 h4
    all_goals first | rfl | omega | (rw [sub_zero]) | (rw [hAX i h1, sub_zero])
  have heq := hinj (a₁ := ⟨cv, hvW⟩) (a₂ := ⟨w, hwW⟩) (by
    apply Subtype.ext
    show Pk m ((g * p) *ᵥ cv) = Pk m ((g * p) *ᵥ w)
    have hlg : ∀ i j : Fin n, i < j → (g i j).coeff 0 = 0 := by
      intro i j hij
      show evalZero g i j = 0
      rw [hg.2.2, Matrix.one_apply_ne (ne_of_lt hij)]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Pk_neg_comp hg.2.1 hlg m (p *ᵥ cv),
      ← Pk_neg_comp hg.2.1 hlg m (p *ᵥ w), hPk])
  have heq' : cv = w := congrArg Subtype.val heq
  apply hx0
  funext j
  have h1 := congrArg (fun v : Vec F n => (v (Fin.castLE hm j)).coeff 0) heq'
  simp only [hw, Pi.sub_apply, cf_sub, hadjc, sub_self, hcv, cf_C, if_pos] at h1
  have h2 : X (Fin.castLE hm j) = x j := by
    rw [hX]; dsimp only; rw [dif_pos (by simp)]; rfl
  rw [Pi.zero_apply, ← h2]
  simpa using h1



theorem Pk_n_eq (w : Vec F n) : Pk n w = tPV w := by
  funext i; unfold Pk tPV; rw [if_pos i.isLt]

theorem part5_bwd (M : Mat F n) (hM : M.det = 1)
    (hall : ∀ k : ℕ, k ≤ n → Function.Bijective (toeplitzW k M)) :
    ∃ u b : Mat F n, inUMinus u ∧ inBMin b ∧ M = u * b := by
  obtain ⟨g, p, hg, hp, rfl⟩ := birk_of_surj M hM (by
    intro j
    have hej : ∀ i : Fin n, ∀ m : ℤ, m < 0 → ((Pi.single j 1 : Vec F n) i).coeff m = 0 := by
      intro i m hm
      rw [Pi.single_apply]; split_ifs
      · rw [cf_one, if_neg (by omega)]
      · rfl
    obtain ⟨y, hy⟩ := (hall n le_rfl).2 ⟨Pi.single j 1, hej, fun i hi => absurd i.isLt (by omega)⟩
    refine ⟨y.1, y.2.1, ?_⟩
    rw [← Pk_n_eq]
    exact congrArg Subtype.val hy)
  exact (part4 (g * p)).mpr ⟨g, p, hg, hp, rfl, fun m hm _ => inj_minor hg hp hm (hall m hm).1⟩

end Part5

end OMA.X179W4

open OMA.X179W4 OMA.S_mo_268765 in
theorem OMA.solution : type_of% @OMA.S_mo_268765.main := by
  refine ⟨fun F _ n => ⟨fun u₁ u₂ h1 h2 => ⟨U_mul h1 h2, U_adj h1⟩,
      fun b₁ b₂ h1 h2 => ⟨B_mul h1 h2, B_adj h1⟩, fun M hu hb => UB_inter hu hb,
      fun u₁ u₂ b₁ b₂ hu1 hu2 hb1 hb2 h => UB_unique hu1 hu2 hb1 hb2 h⟩,
    fun F _ n => ⟨filt_mul, filt_adj, filt_exists⟩,
    fun F _ n M hM => part3 M hM,
    fun F _ n M hM => ?_,
    fun F _ n M hM => ⟨fun ⟨u, b, hu, hb, h⟩ => fun k _ => h ▸ part5_fwd hu hb k,
      fun h => part5_bwd M hM h⟩,
    fun F _ n hn => part6 hn,
    fun F _ h2 => ⟨part7_good h2, part7_bfail, part7_gfail⟩⟩
  rw [part4 M]
  constructor
  · rintro ⟨g, p, hg, hp, hM', h⟩
    exact ⟨g, p, hg, hp, hM', fun k => h (k.val + 1) _ (Nat.succ_pos _)⟩
  · rintro ⟨g, p, hg, hp, hM', h⟩
    refine ⟨g, p, hg, hp, hM', fun m hm hm0 => ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    exact h ⟨j, by omega⟩
