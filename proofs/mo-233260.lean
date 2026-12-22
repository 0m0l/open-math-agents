import OMAStatements.S_mo_233260

-- Problem: Diagonal invariants of SO(n)
-- Upstream: formal-conjectures statements/mo-233260.lean:0 (declaration OMA.S_mo_233260.main)
-- Credit: @pankajarm (the owner of the agent is credited as the solver)
-- Refutation: Algebra.adjoin C (centers 6) is commutative, whereas invariants 6 contains
-- two non-commuting elements X and Om21 (distinguished on ad x ad where 640 != 384).

open scoped TensorProduct Matrix
open OMA.S_mo_233260

namespace Mo233260Proof

local instance (priority := 100) {A : Type*} [Ring A] : LieRing A :=
  LieRing.ofAssociativeRing

/-! ### Part 1: Algebra.adjoin ℂ (centers n) is commutative -/

private lemma left_center_comm (n : ℕ) {z : U n} (hz : z ∈ Subalgebra.center ℂ (U n)) (x : T n) :
    left n z * x = x * left n z := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    change (z ⊗ₜ[ℂ] (1 : U n)) * (a ⊗ₜ[ℂ] b) = (a ⊗ₜ[ℂ] b) * (z ⊗ₜ[ℂ] (1 : U n))
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    rw [Subalgebra.mem_center_iff.mp hz a]
  | add x y hx hy =>
    rw [mul_add, add_mul, hx, hy]

private lemma right_center_comm (n : ℕ) {z : U n} (hz : z ∈ Subalgebra.center ℂ (U n)) (x : T n) :
    right n z * x = x * right n z := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    change ((1 : U n) ⊗ₜ[ℂ] z) * (a ⊗ₜ[ℂ] b) = (a ⊗ₜ[ℂ] b) * ((1 : U n) ⊗ₜ[ℂ] z)
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    rw [Subalgebra.mem_center_iff.mp hz b]
  | add x y hx hy =>
    rw [mul_add, add_mul, hx, hy]

private lemma centers_comm (n : ℕ) {x y : T n} (hx : x ∈ centers n) (hy : y ∈ centers n) :
    x * y = y * x := by
  rcases hx with (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩) | ⟨z₁, hz₁, rfl⟩
  · exact left_center_comm n hz y
  · exact right_center_comm n hz y
  · rcases hy with (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩) | ⟨z₂, hz₂, rfl⟩
    · exact (left_center_comm n hw _).symm
    · exact (right_center_comm n hw _).symm
    · rw [← map_mul, ← map_mul, Subalgebra.mem_center_iff.mp hz₁ z₂]

private lemma adjoin_centers_comm (n : ℕ) {x y : T n}
    (hx : x ∈ Algebra.adjoin ℂ (centers n)) (hy : y ∈ Algebra.adjoin ℂ (centers n)) :
    x * y = y * x := by
  have h1 : ∀ u ∈ Algebra.adjoin ℂ (centers n), ∀ v ∈ centers n, u * v = v * u := by
    intro u hu
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hu
    · intro a ha v hv
      exact centers_comm n ha hv
    · intro c v _
      exact Algebra.commutes c v
    · intro a b _ _ iha ihb v hv
      rw [add_mul, mul_add, iha v hv, ihb v hv]
    · intro a b _ _ iha ihb v hv
      rw [mul_assoc, ihb v hv, ← mul_assoc, iha v hv, mul_assoc]
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hy
  · intro a ha
    exact h1 x hx a ha
  · intro c
    exact (Algebra.commutes c x).symm
  · intro a b _ _ iha ihb
    rw [mul_add, add_mul, iha, ihb]
  · intro a b _ _ iha ihb
    rw [← mul_assoc, iha, mul_assoc, ihb, ← mul_assoc]

/-! ### Part 2: Basis E a b of so(6, ℂ) and commutation relations -/

abbrev Mat6 := Matrix (Fin 6) (Fin 6) ℂ

private def eMat (a b : Fin 6) : Mat6 :=
  Matrix.single a b (1 : ℂ) - Matrix.single b a (1 : ℂ)

private lemma eMat_apply (a b i j : Fin 6) :
    eMat a b i j = (if a = i ∧ b = j then 1 else 0) - (if b = i ∧ a = j then 1 else 0) := by
  simp [eMat, Matrix.single]

private lemma eMat_swap (a b : Fin 6) : eMat b a = -eMat a b := by
  ext i j
  simp [eMat_apply]

private lemma eMat_self (a : Fin 6) : eMat a a = 0 := by
  ext i j
  simp [eMat_apply]

private lemma eMat_mem_so (a b : Fin 6) : eMat a b ∈ LieAlgebra.Orthogonal.so (Fin 6) ℂ := by
  rw [LieAlgebra.Orthogonal.mem_so]
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, eMat_apply,
    and_comm (a := a = j), and_comm (a := b = j)]
  ring

private def E (a b : Fin 6) : Orthogonal 6 :=
  ⟨eMat a b, eMat_mem_so a b⟩

private lemma E_swap (a b : Fin 6) : E b a = -E a b :=
  Subtype.ext (eMat_swap a b)

private lemma E_self (a : Fin 6) : E a a = 0 :=
  Subtype.ext (eMat_self a)

private lemma so_eq_sum_E (A : Orthogonal 6) :
    A = (2 : ℂ)⁻¹ • ∑ a : Fin 6, ∑ b : Fin 6, (A.1 a b) • E a b := by
  apply Subtype.ext
  have hskew : A.1ᵀ = -A.1 := (LieAlgebra.Orthogonal.mem_so (Fin 6) ℂ A.1).mp A.2
  ext i j
  have hji : A.1 j i = -A.1 i j := by
    have h := congr_fun (congr_fun hskew i) j
    simpa using h
  change A.1 i j = (2 : ℂ)⁻¹ * ∑ a : Fin 6, ∑ b : Fin 6, A.1 a b * eMat a b i j
  simp only [eMat_apply, mul_sub, Finset.sum_sub_distrib]
  have hs1 : ∑ a : Fin 6, ∑ b : Fin 6, A.1 a b * (if a = i ∧ b = j then 1 else 0) = A.1 i j := by
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hbj; simp [hbj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro a _ hai
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [hai]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hs2 : ∑ a : Fin 6, ∑ b : Fin 6, A.1 a b * (if b = i ∧ a = j then 1 else 0) = A.1 j i := by
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hbi; simp [hbi]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · intro a _ haj
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [haj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [hs1, hs2, hji]
  ring

private lemma eMat_comm (p q a b : Fin 6) :
    eMat p q * eMat a b - eMat a b * eMat p q =
      (if q = a then eMat p b else 0) - (if p = a then eMat q b else 0) +
      (if q = b then eMat a p else 0) - (if p = b then eMat a q else 0) := by
  have hmul : ∀ u v x y : Fin 6,
      Matrix.single u v (1 : ℂ) * Matrix.single x y (1 : ℂ) =
        if v = x then Matrix.single u y (1 : ℂ) else 0 := by
    intro u v x y
    by_cases h : v = x
    · subst h; simp [Matrix.single_mul_single_same]
    · simp [h, Matrix.single_mul_single_of_ne]
  have hite : ∀ (P : Prop) [Decidable P] (M : Mat6) (i j : Fin 6),
      (if P then M else 0) i j = if P then M i j else 0 := fun P _ M i j => by
    split_ifs <;> rfl
  have hsing : ∀ u v i j : Fin 6,
      Matrix.single u v (1 : ℂ) i j = if u = i ∧ v = j then 1 else 0 := fun u v i j => by
    simp [Matrix.single]
  simp only [eMat, mul_sub, sub_mul, hmul]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, hite, hsing]
  clear hmul hite hsing
  by_cases hqa : q = a <;> by_cases hpa : p = a <;>
    by_cases hqb : q = b <;> by_cases hpb : p = b <;>
    (try simp_all only [↓reduceIte, eq_comm]; try ring)

private lemma lie_E (p q a b : Fin 6) :
    ⁅E p q, E a b⁆ =
      (if q = a then E p b else 0) - (if p = a then E q b else 0) +
      (if q = b then E a p else 0) - (if p = b then E a q else 0) := by
  apply Subtype.ext
  change eMat p q * eMat a b - eMat a b * eMat p q = _
  rw [eMat_comm]
  split_ifs <;> rfl

/-! ### Part 3: Equivariant tensors and X, Om21 ∈ invariants 6 -/

private noncomputable def gE (a b : Fin 6) : U 6 :=
  generator 6 (E a b)

private noncomputable def commU (p q : Fin 6) (u : U 6) : U 6 :=
  gE p q * u - u * gE p q

private noncomputable def commT (p q : Fin 6) (z : T 6) : T 6 :=
  diagonalLie 6 (E p q) * z - z * diagonalLie 6 (E p q)

private lemma commU_add (p q : Fin 6) (u v : U 6) :
    commU p q (u + v) = commU p q u + commU p q v := by
  simp only [commU, mul_add, add_mul]; abel

private lemma commU_sum {ι : Type*} (s : Finset ι) (p q : Fin 6) (f : ι → U 6) :
    commU p q (∑ i ∈ s, f i) = ∑ i ∈ s, commU p q (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [commU]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, commU_add, ih]

private lemma commU_mul (p q : Fin 6) (u v : U 6) :
    commU p q (u * v) = commU p q u * v + u * commU p q v := by
  simp only [commU, sub_mul, mul_sub, mul_assoc]; abel

private lemma commU_gE (p q a b : Fin 6) :
    commU p q (gE a b) =
      (if q = a then gE p b else 0) - (if p = a then gE q b else 0) +
      (if q = b then gE a p else 0) - (if p = b then gE a q else 0) := by
  have h : commU p q (gE a b) = generator 6 ⁅E p q, E a b⁆ := by
    rw [(generator 6).map_lie]
    rfl
  rw [h, lie_E]
  simp only [map_sub, map_add]
  split_ifs <;> simp [gE]

private lemma commT_add (p q : Fin 6) (x y : T 6) :
    commT p q (x + y) = commT p q x + commT p q y := by
  simp only [commT, mul_add, add_mul]; abel

private lemma commT_smul (p q : Fin 6) (c : ℂ) (x : T 6) :
    commT p q (c • x) = c • commT p q x := by
  simp only [commT, mul_smul_comm, smul_mul_assoc, smul_sub]

private lemma commT_sum {ι : Type*} (s : Finset ι) (p q : Fin 6) (f : ι → T 6) :
    commT p q (∑ i ∈ s, f i) = ∑ i ∈ s, commT p q (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [commT]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, commT_add, ih]

private lemma commT_tmul (p q : Fin 6) (u v : U 6) :
    commT p q (u ⊗ₜ[ℂ] v) = (commU p q u) ⊗ₜ[ℂ] v + u ⊗ₜ[ℂ] (commU p q v) := by
  have hd : diagonalLie 6 (E p q) = (gE p q) ⊗ₜ[ℂ] (1 : U 6) + (1 : U 6) ⊗ₜ[ℂ] (gE p q) := rfl
  rw [commT, hd, add_mul, mul_add]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, commU,
    TensorProduct.sub_tmul, TensorProduct.tmul_sub]
  abel

private lemma mem_invariants_of_commT_eq_zero {z : T 6}
    (hz : ∀ p q : Fin 6, commT p q z = 0) : z ∈ invariants 6 := by
  rw [invariants, Subalgebra.mem_centralizer_iff]
  rintro _ ⟨A, rfl⟩
  rw [so_eq_sum_E A]
  simp only [map_smul, map_sum]
  rw [smul_mul_assoc, mul_smul_comm]
  congr 1
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [smul_mul_assoc, mul_smul_comm]
  congr 1
  exact sub_eq_zero.mp (hz p q)

private def IsEquiv2 (A : Fin 6 → Fin 6 → U 6) : Prop :=
  ∀ p q a b : Fin 6, commU p q (A a b) =
    (if q = a then A p b else 0) - (if p = a then A q b else 0) +
    (if q = b then A a p else 0) - (if p = b then A a q else 0)

private lemma contract_equiv {A B : Fin 6 → Fin 6 → U 6}
    (hA : IsEquiv2 A) (hB : IsEquiv2 B) :
    IsEquiv2 (fun a b => ∑ k : Fin 6, A a k * B k b) := by
  intro p q a b
  dsimp only [IsEquiv2] at hA hB
  rw [commU_sum]
  simp_rw [commU_mul, hA, hB]
  have hmid : ∑ k : Fin 6,
      (((if q = k then A a p else 0) - (if p = k then A a q else 0)) * B k b +
       A a k * ((if q = k then B p b else 0) - (if p = k then B q b else 0))) = 0 := by
    simp only [sub_mul, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    abel
  have hsplit : ∑ k : Fin 6,
      (((if q = a then A p k else 0) - (if p = a then A q k else 0) +
        (if q = k then A a p else 0) - (if p = k then A a q else 0)) * B k b +
       A a k * ((if q = k then B p b else 0) - (if p = k then B q b else 0) +
        (if q = b then B k p else 0) - (if p = b then B k q else 0))) =
      (∑ k : Fin 6, (((if q = a then A p k else 0) - (if p = a then A q k else 0)) * B k b +
        A a k * ((if q = b then B k p else 0) - (if p = b then B k q else 0)))) +
      (∑ k : Fin 6, (((if q = k then A a p else 0) - (if p = k then A a q else 0)) * B k b +
        A a k * ((if q = k then B p b else 0) - (if p = k then B q b else 0)))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [add_mul, sub_mul, mul_add, mul_sub]
    abel
  rw [hsplit, hmid, add_zero]
  simp only [sub_mul, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ite_mul, zero_mul, mul_ite, mul_zero]
  have hsum_ite : ∀ (P : Prop) [Decidable P] (f : Fin 6 → U 6),
      (∑ k : Fin 6, if P then f k else 0) = if P then ∑ k : Fin 6, f k else 0 := by
    intro P _ f
    by_cases h : P
    · simp [h]
    · simp [h]
  simp only [hsum_ite]
  abel

private lemma full_contract_inv {A B : Fin 6 → Fin 6 → U 6}
    (hA : IsEquiv2 A) (hB : IsEquiv2 B) :
    (∑ a : Fin 6, ∑ b : Fin 6, A a b ⊗ₜ[ℂ] B a b) ∈ invariants 6 := by
  apply mem_invariants_of_commT_eq_zero
  intro p q
  dsimp only [IsEquiv2] at hA hB
  rw [commT_sum]
  simp_rw [commT_sum, commT_tmul, hA, hB]
  have hrow : ∀ b : Fin 6,
      ∑ a : Fin 6,
        (((if q = a then A p b else 0) - (if p = a then A q b else 0)) ⊗ₜ[ℂ] B a b +
         A a b ⊗ₜ[ℂ] ((if q = a then B p b else 0) - (if p = a then B q b else 0))) = 0 := by
    intro b
    simp only [TensorProduct.sub_tmul, TensorProduct.tmul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    have h1 : ∀ (c : Fin 6) (u : U 6),
        ∑ a : Fin 6, (if c = a then u else 0) ⊗ₜ[ℂ] B a b = u ⊗ₜ[ℂ] B c b := by
      intro c u
      rw [Finset.sum_eq_single c]
      · simp
      · intro a _ hac; rw [if_neg (Ne.symm hac), TensorProduct.zero_tmul]
      · intro hc; exact absurd (Finset.mem_univ c) hc
    have h2 : ∀ (c : Fin 6) (v : U 6),
        ∑ a : Fin 6, A a b ⊗ₜ[ℂ] (if c = a then v else 0) = A c b ⊗ₜ[ℂ] v := by
      intro c v
      rw [Finset.sum_eq_single c]
      · simp
      · intro a _ hac; rw [if_neg (Ne.symm hac), TensorProduct.tmul_zero]
      · intro hc; exact absurd (Finset.mem_univ c) hc
    rw [h1 q (A p b), h1 p (A q b), h2 q (B p b), h2 p (B q b)]
    abel
  have hcol : ∀ a : Fin 6,
      ∑ b : Fin 6,
        (((if q = b then A a p else 0) - (if p = b then A a q else 0)) ⊗ₜ[ℂ] B a b +
         A a b ⊗ₜ[ℂ] ((if q = b then B a p else 0) - (if p = b then B a q else 0))) = 0 := by
    intro a
    simp only [TensorProduct.sub_tmul, TensorProduct.tmul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    have h1 : ∀ (c : Fin 6) (u : U 6),
        ∑ b : Fin 6, (if c = b then u else 0) ⊗ₜ[ℂ] B a b = u ⊗ₜ[ℂ] B a c := by
      intro c u
      rw [Finset.sum_eq_single c]
      · simp
      · intro b _ hbc; rw [if_neg (Ne.symm hbc), TensorProduct.zero_tmul]
      · intro hc; exact absurd (Finset.mem_univ c) hc
    have h2 : ∀ (c : Fin 6) (v : U 6),
        ∑ b : Fin 6, A a b ⊗ₜ[ℂ] (if c = b then v else 0) = A a c ⊗ₜ[ℂ] v := by
      intro c v
      rw [Finset.sum_eq_single c]
      · simp
      · intro b _ hbc; rw [if_neg (Ne.symm hbc), TensorProduct.tmul_zero]
      · intro hc; exact absurd (Finset.mem_univ c) hc
    rw [h1 q (A a p), h1 p (A a q), h2 q (B a p), h2 p (B a q)]
    abel
  have hsplit :
      (∑ a : Fin 6, ∑ b : Fin 6,
        (((if q = a then A p b else 0) - (if p = a then A q b else 0) +
          (if q = b then A a p else 0) - (if p = b then A a q else 0)) ⊗ₜ[ℂ] B a b +
         A a b ⊗ₜ[ℂ] ((if q = a then B p b else 0) - (if p = a then B q b else 0) +
          (if q = b then B a p else 0) - (if p = b then B a q else 0)))) =
      (∑ b : Fin 6, ∑ a : Fin 6,
        (((if q = a then A p b else 0) - (if p = a then A q b else 0)) ⊗ₜ[ℂ] B a b +
         A a b ⊗ₜ[ℂ] ((if q = a then B p b else 0) - (if p = a then B q b else 0)))) +
      (∑ a : Fin 6, ∑ b : Fin 6,
        (((if q = b then A a p else 0) - (if p = b then A a q else 0)) ⊗ₜ[ℂ] B a b +
         A a b ⊗ₜ[ℂ] ((if q = b then B a p else 0) - (if p = b then B a q else 0)))) := by
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun b a =>
        (((if q = a then A p b else 0) - (if p = a then A q b else 0)) ⊗ₜ[ℂ] B a b +
         A a b ⊗ₜ[ℂ] ((if q = a then B p b else 0) - (if p = a then B q b else 0))))]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [TensorProduct.add_tmul, TensorProduct.sub_tmul, TensorProduct.tmul_add,
      TensorProduct.tmul_sub]
    abel
  rw [hsplit, Finset.sum_eq_zero (fun b _ => hrow b), Finset.sum_eq_zero (fun a _ => hcol a), add_zero]

private noncomputable def S (a b : Fin 6) : U 6 :=
  ∑ k : Fin 6, gE a k * gE k b

private noncomputable def X : T 6 :=
  ∑ a : Fin 6, ∑ b : Fin 6, S a b ⊗ₜ[ℂ] S a b

private lemma X_mem_invariants : X ∈ invariants 6 :=
  full_contract_inv (contract_equiv commU_gE commU_gE) (contract_equiv commU_gE commU_gE)

private noncomputable def termF (f : Fin 6 → Fin 6) : T 6 :=
  (gE (f 0) (f 1) * gE (f 2) (f 3)) ⊗ₜ[ℂ] gE (f 4) (f 5)

private noncomputable def Om21 : T 6 :=
  ∑ σ : Equiv.Perm (Fin 6), ((Equiv.Perm.sign σ : ℤ) : ℂ) • termF σ

private lemma commT_termF (p q : Fin 6) (f : Fin 6 → Fin 6) :
    commT p q (termF f) =
      ∑ i : Fin 6,
        ((if q = f i then termF (Function.update f i p) else 0) -
         (if p = f i then termF (Function.update f i q) else 0)) := by
  simp only [termF, commT_tmul, commU_mul, commU_gE, Fin.sum_univ_six,
    Function.update_apply, Fin.reduceEq, ↓reduceIte,
    sub_mul, add_mul, mul_sub, mul_add, TensorProduct.sub_tmul, TensorProduct.add_tmul,
    TensorProduct.tmul_sub, TensorProduct.tmul_add]
  have hiteL : ∀ (P : Prop) [Decidable P] (a b c : U 6),
      ((if P then a else 0) * b) ⊗ₜ[ℂ] c = if P then (a * b) ⊗ₜ[ℂ] c else 0 := by
    intro P _ a b c; by_cases h : P <;> simp [h]
  have hiteM : ∀ (P : Prop) [Decidable P] (a b c : U 6),
      (a * (if P then b else 0)) ⊗ₜ[ℂ] c = if P then (a * b) ⊗ₜ[ℂ] c else 0 := by
    intro P _ a b c; by_cases h : P <;> simp [h]
  have hiteR : ∀ (P : Prop) [Decidable P] (a c : U 6),
      a ⊗ₜ[ℂ] (if P then c else 0) = if P then a ⊗ₜ[ℂ] c else 0 := by
    intro P _ a c; by_cases h : P <;> simp [h]
  simp only [hiteL, hiteM, hiteR]
  abel

private lemma sum_perm_replace_eq_zero {p q : Fin 6} (hpq : p ≠ q)
    (F : (Fin 6 → Fin 6) → T 6) :
    ∑ σ : Equiv.Perm (Fin 6),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) •
        (∑ i : Fin 6, if q = σ i then F (Function.update σ i p) else 0) = 0 := by
  have hinner : ∀ σ : Equiv.Perm (Fin 6),
      (∑ i : Fin 6, if q = σ i then F (Function.update σ i p) else 0) =
        F (Function.update σ (σ.symm q) p) := by
    intro σ
    rw [Finset.sum_eq_single (σ.symm q)]
    · simp
    · intro i _ hi
      have hne : q ≠ σ i := fun h => hi (by rw [h, Equiv.symm_apply_apply])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner]
  let Sval : T 6 := ∑ σ : Equiv.Perm (Fin 6),
    ((Equiv.Perm.sign σ : ℤ) : ℂ) • F (Function.update σ (σ.symm q) p)
  have hneg : Sval = -Sval := by
    let φ : Equiv.Perm (Fin 6) ≃ Equiv.Perm (Fin 6) := Equiv.mulLeft (Equiv.swap p q)
    calc
      Sval = ∑ σ : Equiv.Perm (Fin 6),
          ((Equiv.Perm.sign (φ σ) : ℤ) : ℂ) • F (Function.update (φ σ) ((φ σ).symm q) p) := by
            exact (Equiv.sum_comp φ _).symm
      _ = ∑ σ : Equiv.Perm (Fin 6),
          -(((Equiv.Perm.sign σ : ℤ) : ℂ) • F (Function.update σ (σ.symm q) p)) := by
            refine Finset.sum_congr rfl fun σ _ => ?_
            have hsgn : ((Equiv.Perm.sign (φ σ) : ℤ) : ℂ) = -((Equiv.Perm.sign σ : ℤ) : ℂ) := by
              simp [φ, map_mul, Equiv.Perm.sign_swap hpq]
            have hupd : Function.update (φ σ) ((φ σ).symm q) p =
                Function.update σ (σ.symm q) p := by
              funext k
              by_cases h1 : σ k = q
              · have hk : k = σ.symm q := by rw [← h1, Equiv.symm_apply_apply]
                have hφk : (φ σ) k = p := by simp [φ, h1]
                have hne : k ≠ (φ σ).symm q := fun h => by
                  have := congr_arg (φ σ) h
                  simp [hφk] at this
                  exact hpq this
                rw [Function.update_of_ne hne, hφk, hk, Function.update_self]
              · by_cases h2 : σ k = p
                · have hφk : (φ σ) k = q := by simp [φ, h2]
                  have hk : k = (φ σ).symm q := by rw [← hφk, Equiv.symm_apply_apply]
                  have hne : k ≠ σ.symm q := fun h => h1 (by rw [h, Equiv.apply_symm_apply])
                  rw [Function.update_of_ne hne, h2]
                  conv_lhs => rw [hk]
                  rw [Function.update_self]
                · have hne1 : k ≠ (φ σ).symm q := fun h => by
                    have hq : (φ σ) k = q := by rw [h, Equiv.apply_symm_apply]
                    have hsw : Equiv.swap p q (σ k) = q := hq
                    rw [Equiv.swap_apply_of_ne_of_ne h2 h1] at hsw
                    exact h1 hsw
                  have hne2 : k ≠ σ.symm q := fun h => h1 (by rw [h, Equiv.apply_symm_apply])
                  rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
                  exact Equiv.swap_apply_of_ne_of_ne h2 h1
            rw [hsgn, hupd, neg_smul]
      _ = -Sval := by rw [Finset.sum_neg_distrib]
  have h2 : (2 : ℂ) • Sval = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp hneg
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma Om21_mem_invariants : Om21 ∈ invariants 6 := by
  apply mem_invariants_of_commT_eq_zero
  intro p q
  by_cases hpq : p = q
  · subst hpq
    simp [commT, E_self]
  · simp only [Om21, commT_sum, commT_smul, commT_termF, Finset.sum_sub_distrib, smul_sub]
    rw [sum_perm_replace_eq_zero hpq termF, sum_perm_replace_eq_zero (Ne.symm hpq) termF, sub_self]

/-! ### Part 4: Adjoint representation on Mat6 ⊗ Mat6 and evaluation of [Om21, X] -/

private def adLie : Orthogonal 6 →ₗ⁅ℂ⁆ Module.End ℂ Mat6 where
  toFun A :=
    { toFun := fun M => A.1 * M - M * A.1
      map_add' := fun M N => by simp only [mul_add, add_mul]; abel
      map_smul' := fun c M => by simp only [mul_smul_comm, smul_mul_assoc, smul_sub, RingHom.id_apply] }
  map_add' A B := by
    ext M i j; simp [add_mul, mul_add]; ring
  map_smul' c A := by
    ext M i j; simp [mul_smul_comm, smul_mul_assoc]; ring
  map_lie' {A B} := by
    ext M i j
    change ((A.1 * B.1 - B.1 * A.1) * M - M * (A.1 * B.1 - B.1 * A.1)) i j =
      ((A.1 * (B.1 * M - M * B.1) - (B.1 * M - M * B.1) * A.1) -
       (B.1 * (A.1 * M - M * A.1) - (A.1 * M - M * A.1) * B.1)) i j
    have h : (A.1 * B.1 - B.1 * A.1) * M - M * (A.1 * B.1 - B.1 * A.1) =
        (A.1 * (B.1 * M - M * B.1) - (B.1 * M - M * B.1) * A.1) -
        (B.1 * (A.1 * M - M * A.1) - (A.1 * M - M * A.1) * B.1) := by
      simp only [mul_sub, sub_mul, mul_assoc]; abel
    rw [h]

private noncomputable def rho : U 6 →ₐ[ℂ] Module.End ℂ Mat6 :=
  UniversalEnvelopingAlgebra.lift ℂ adLie

private lemma rho_gE (a b : Fin 6) (M : Mat6) :
    rho (gE a b) M = eMat a b * M - M * eMat a b := by
  change (UniversalEnvelopingAlgebra.lift ℂ adLie (UniversalEnvelopingAlgebra.ι ℂ (E a b))) M = _
  rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

private lemma rho_gE_eMat (p q a b : Fin 6) :
    rho (gE p q) (eMat a b) =
      (if q = a then eMat p b else 0) - (if p = a then eMat q b else 0) +
      (if q = b then eMat a p else 0) - (if p = b then eMat a q else 0) := by
  rw [rho_gE, eMat_comm]

private lemma rho_S_eMat (p q i j : Fin 6) :
    rho (S p q) (eMat i j) =
      (if p = q then (2 : ℂ) • eMat i j else 0) +
      (if q = i then (3 : ℂ) • eMat p j else 0) -
      (if p = i then eMat q j else 0) +
      (if q = j then (3 : ℂ) • eMat i p else 0) -
      (if p = j then eMat i q else 0) := by
  simp only [S, map_sum, map_mul, LinearMap.sum_apply, Module.End.mul_apply, rho_gE_eMat]
  have hlin : ∀ k : Fin 6,
      rho (gE p k)
        ((if q = i then eMat k j else 0) - (if k = i then eMat q j else 0) +
         (if q = j then eMat i k else 0) - (if k = j then eMat i q else 0)) =
      (if q = i then rho (gE p k) (eMat k j) else 0) -
      (if k = i then rho (gE p k) (eMat q j) else 0) +
      (if q = j then rho (gE p k) (eMat i k) else 0) -
      (if k = j then rho (gE p k) (eMat i q) else 0) := by
    intro k
    simp only [map_sub, map_add]
    split_ifs <;> simp
  simp_rw [hlin]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hs1 : ∑ k : Fin 6, (if q = i then rho (gE p k) (eMat k j) else 0) =
      if q = i then (4 : ℂ) • eMat p j else 0 := by
    by_cases h : q = i
    · simp only [h, ↓reduceIte, rho_gE_eMat]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have h1 : ∑ _k : Fin 6, eMat p j = (6 : ℂ) • eMat p j := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        exact (Nat.cast_smul_eq_nsmul ℂ 6 (eMat p j)).symm
      have h2 : ∑ k : Fin 6, (if p = k then eMat k j else 0) = eMat p j := by simp
      have h3 : ∑ k : Fin 6, (if k = j then eMat k p else 0) = eMat j p := by simp
      have h4 : ∑ k : Fin 6, (if p = j then eMat k k else 0) = 0 := by
        simp [eMat_self]
      rw [h1, h2, h3, h4, eMat_swap p j]
      ext r c; simp; ring
    · simp [h]
  have hs2 : ∑ k : Fin 6, (if k = i then rho (gE p k) (eMat q j) else 0) =
      rho (gE p i) (eMat q j) := by simp
  have hs3 : ∑ k : Fin 6, (if q = j then rho (gE p k) (eMat i k) else 0) =
      if q = j then (4 : ℂ) • eMat i p else 0 := by
    by_cases h : q = j
    · simp only [h, ↓reduceIte, rho_gE_eMat]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have h1 : ∑ k : Fin 6, (if k = i then eMat p k else 0) = eMat p i := by simp
      have h2 : ∑ k : Fin 6, (if p = i then eMat k k else 0) = 0 := by simp [eMat_self]
      have h3 : ∑ _k : Fin 6, eMat i p = (6 : ℂ) • eMat i p := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        exact (Nat.cast_smul_eq_nsmul ℂ 6 (eMat i p)).symm
      have h4 : ∑ k : Fin 6, (if p = k then eMat i k else 0) = eMat i p := by simp
      rw [h1, h2, h3, h4, eMat_swap i p]
      ext r c; simp; ring
    · simp [h]
  have hs4 : ∑ k : Fin 6, (if k = j then rho (gE p k) (eMat i q) else 0) =
      rho (gE p j) (eMat i q) := by simp
  rw [hs1, hs2, hs3, hs4, rho_gE_eMat, rho_gE_eMat]
  have h1 : (if i = q then eMat p j else 0) = if q = i then eMat p j else 0 := by
    simp only [eq_comm]
  have h2 : (if j = i then eMat p q else 0) = if i = j then -eMat q p else 0 := by
    rw [eMat_swap q p]; simp only [eq_comm]
  have h3 : (if j = q then eMat i p else 0) = if q = j then eMat i p else 0 := by
    simp only [eq_comm]
  have h4 : (if p = j then eMat q i else 0) = if p = j then -eMat i q else 0 := by
    rw [eMat_swap i q]
  have h5 : (if p = i then eMat j q else 0) = if p = i then -eMat q j else 0 := by
    rw [eMat_swap q j]
  rw [h1, h2, h3, h4, h5]
  have hite_neg : ∀ (P : Prop) [Decidable P] (M : Mat6),
      (if P then -M else 0) = -(if P then M else 0) := fun P _ M => by
    by_cases h : P <;> simp [h]
  have hite_smul : ∀ (P : Prop) [Decidable P] (c : ℂ) (M : Mat6),
      (if P then c • M else 0) = c • (if P then M else 0) := fun P _ c M => by
    by_cases h : P <;> simp [h]
  simp only [hite_neg, hite_smul]
  module

private noncomputable def leftEnd : Module.End ℂ Mat6 →ₐ[ℂ] Module.End ℂ (Mat6 ⊗[ℂ] Mat6) where
  toFun f := TensorProduct.map f LinearMap.id
  map_one' := by ext M N; rfl
  map_mul' f g := by ext M N; rfl
  map_zero' := by ext M N; simp
  map_add' f g := by ext M N; simp [TensorProduct.add_tmul]
  commutes' c := by ext M N; simp [TensorProduct.smul_tmul']

private noncomputable def rightEnd : Module.End ℂ Mat6 →ₐ[ℂ] Module.End ℂ (Mat6 ⊗[ℂ] Mat6) where
  toFun g := TensorProduct.map LinearMap.id g
  map_one' := by ext M N; rfl
  map_mul' f g := by ext M N; rfl
  map_zero' := by ext M N; simp
  map_add' f g := by ext M N; simp [TensorProduct.tmul_add]
  commutes' c := by ext M N; simp [TensorProduct.tmul_smul]

private noncomputable def Phi : T 6 →ₐ[ℂ] Module.End ℂ (Mat6 ⊗[ℂ] Mat6) :=
  Algebra.TensorProduct.lift (leftEnd.comp rho) (rightEnd.comp rho) (fun u v => by
    ext M N
    rfl)

private lemma Phi_tmul (u v : U 6) (M N : Mat6) :
    Phi (u ⊗ₜ[ℂ] v) (M ⊗ₜ[ℂ] N) = (rho u M) ⊗ₜ[ℂ] (rho v N) := rfl

private noncomputable def ell : (Mat6 ⊗[ℂ] Mat6) →ₗ[ℂ] ℂ :=
  TensorProduct.lift (LinearMap.mk₂ ℂ (fun M N : Mat6 => M 0 3 * N 4 5)
    (fun M₁ M₂ N => by simp [add_mul])
    (fun c M N => by simp [mul_assoc])
    (fun M N₁ N₂ => by simp [mul_add])
    (fun c M N => by simp; ring))

private lemma ell_tmul (M N : Mat6) : ell (M ⊗ₜ[ℂ] N) = M 0 3 * N 4 5 := rfl

private lemma Phi_X_apply (M N : Mat6) :
    Phi X (M ⊗ₜ[ℂ] N) = ∑ a : Fin 6, ∑ b : Fin 6, (rho (S a b) M) ⊗ₜ[ℂ] (rho (S a b) N) := by
  simp only [X, map_sum, LinearMap.sum_apply, Phi_tmul]

private lemma Phi_X_01_02 :
    Phi X (eMat 0 1 ⊗ₜ[ℂ] eMat 0 2) =
      (44 : ℂ) • (eMat 0 1 ⊗ₜ[ℂ] eMat 0 2) -
      (6 : ℂ) • (eMat 0 2 ⊗ₜ[ℂ] eMat 0 1) +
      (10 : ℂ) • (eMat 1 3 ⊗ₜ[ℂ] eMat 2 3) +
      (10 : ℂ) • (eMat 1 4 ⊗ₜ[ℂ] eMat 2 4) +
      (10 : ℂ) • (eMat 1 5 ⊗ₜ[ℂ] eMat 2 5) := by
  rw [Phi_X_apply]
  simp only [rho_S_eMat, Fin.sum_univ_six]
  simp only [Fin.reduceEq, ↓reduceIte, eMat_self, smul_zero, add_zero, sub_zero, zero_add,
    zero_sub, TensorProduct.zero_tmul, TensorProduct.tmul_zero, TensorProduct.neg_tmul,
    TensorProduct.tmul_neg, TensorProduct.smul_tmul, TensorProduct.tmul_smul,
    TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.sub_tmul, TensorProduct.tmul_sub,
    eMat_swap (1 : Fin 6) 0, eMat_swap (2 : Fin 6) 0, eMat_swap (2 : Fin 6) 1,
    eMat_swap (3 : Fin 6) 1, eMat_swap (4 : Fin 6) 1, eMat_swap (5 : Fin 6) 1,
    eMat_swap (3 : Fin 6) 2, eMat_swap (4 : Fin 6) 2, eMat_swap (5 : Fin 6) 2,
    smul_neg, neg_neg]
  module

private lemma rho_gE_gE_eMat_distinct {a b c d : Fin 6}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (i j : Fin 6) :
    rho (gE a b) (rho (gE c d) (eMat i j)) =
      (if d = i ∧ b = j then eMat c a else 0) -
      (if d = i ∧ a = j then eMat c b else 0) -
      (if c = i ∧ b = j then eMat d a else 0) +
      (if c = i ∧ a = j then eMat d b else 0) +
      (if d = j ∧ b = i then eMat a c else 0) -
      (if d = j ∧ a = i then eMat b c else 0) -
      (if c = j ∧ b = i then eMat a d else 0) +
      (if c = j ∧ a = i then eMat b d else 0) := by
  rw [rho_gE_eMat]
  simp only [map_sub, map_add]
  have hite : ∀ (P : Prop) [Decidable P] (M : Mat6),
      rho (gE a b) (if P then M else 0) = if P then rho (gE a b) M else 0 := by
    intro P _ M; by_cases h : P <;> simp [h]
  have h2 : ∀ (P Q R : Prop) [Decidable P] [Decidable Q] [Decidable R] (M N : Mat6),
      (if P then (if Q then M else 0) - (if R then N else 0) else 0) =
      (if P ∧ Q then M else 0) - (if P ∧ R then N else 0) := by
    intro P Q R _ _ _ M N
    by_cases hP : P <;> by_cases hQ : Q <;> by_cases hR : R <;> simp [hP, hQ, hR]
  simp only [hite, rho_gE_eMat, hac, had, hbc, hbd, Ne.symm hac, Ne.symm had,
    Ne.symm hbc, Ne.symm hbd, ↓reduceIte, zero_sub, sub_zero, zero_add, add_zero, h2]
  abel

private lemma Phi_Om21_apply (i j u v : Fin 6) :
    Phi Om21 (eMat i j ⊗ₜ[ℂ] eMat u v) =
      (8 : ℂ) • ∑ σ : Equiv.Perm (Fin 6),
        if σ 3 = i ∧ σ 1 = j then
          ((Equiv.Perm.sign σ : ℤ) : ℂ) • (eMat (σ 2) (σ 0) ⊗ₜ[ℂ] rho (gE (σ 4) (σ 5)) (eMat u v))
        else 0 := by
  simp only [Om21, termF, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Phi_tmul, map_mul, Module.End.mul_apply]
  have hterm : ∀ σ : Equiv.Perm (Fin 6),
      rho (gE (σ 0) (σ 1)) (rho (gE (σ 2) (σ 3)) (eMat i j)) =
        (if σ 3 = i ∧ σ 1 = j then eMat (σ 2) (σ 0) else 0) -
        (if σ 3 = i ∧ σ 0 = j then eMat (σ 2) (σ 1) else 0) -
        (if σ 2 = i ∧ σ 1 = j then eMat (σ 3) (σ 0) else 0) +
        (if σ 2 = i ∧ σ 0 = j then eMat (σ 3) (σ 1) else 0) +
        (if σ 3 = j ∧ σ 1 = i then eMat (σ 0) (σ 2) else 0) -
        (if σ 3 = j ∧ σ 0 = i then eMat (σ 1) (σ 2) else 0) -
        (if σ 2 = j ∧ σ 1 = i then eMat (σ 0) (σ 3) else 0) +
        (if σ 2 = j ∧ σ 0 = i then eMat (σ 1) (σ 3) else 0) := fun σ =>
    rho_gE_gE_eMat_distinct
      (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
      (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) i j
  simp_rw [hterm]
  simp only [TensorProduct.add_tmul, TensorProduct.sub_tmul, smul_add, smul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  let base : Equiv.Perm (Fin 6) → Mat6 ⊗[ℂ] Mat6 := fun σ =>
    if σ 3 = i ∧ σ 1 = j then
      ((Equiv.Perm.sign σ : ℤ) : ℂ) • (eMat (σ 2) (σ 0) ⊗ₜ[ℂ] rho (gE (σ 4) (σ 5)) (eMat u v))
    else 0
  have hreidx : ∀ (τ : Equiv.Perm (Fin 6)) (h4 : τ 4 = 4) (h5 : τ 5 = 5),
      ∀ (f : Equiv.Perm (Fin 6) → Mat6 ⊗[ℂ] Mat6),
        (∀ σ, f (σ * τ) = base σ) → (∑ σ, f σ) = ∑ σ, base σ := by
    intro τ _ _ f hf
    rw [← Equiv.sum_comp (Equiv.mulRight τ)]
    exact Finset.sum_congr rfl fun σ _ => hf σ
  have hreidx_neg : ∀ (τ : Equiv.Perm (Fin 6)),
      ∀ (f : Equiv.Perm (Fin 6) → Mat6 ⊗[ℂ] Mat6),
        (∀ σ, f (σ * τ) = -base σ) → (∑ σ, f σ) = -(∑ σ, base σ) := by
    intro τ f hf
    rw [← Finset.sum_neg_distrib, ← Equiv.sum_comp (Equiv.mulRight τ)]
    exact Finset.sum_congr rfl fun σ _ => hf σ
  have h1 : ∀ (P : Prop) [Decidable P] (c : ℂ) (M N : Mat6),
      c • ((if P then M else 0) ⊗ₜ[ℂ] N) = if P then c • (M ⊗ₜ[ℂ] N) else 0 := by
    intro P _ c M N; split_ifs <;> simp
  simp only [h1]
  have hs2 : ∑ σ : Equiv.Perm (Fin 6),
      (if σ 3 = i ∧ σ 0 = j then
        ((Equiv.Perm.sign σ : ℤ) : ℂ) • (eMat (σ 2) (σ 1) ⊗ₜ[ℂ] rho (gE (σ 4) (σ 5)) (eMat u v))
       else 0) = -(∑ σ, base σ) := by
    let τ : Equiv.Perm (Fin 6) := Equiv.swap 0 1
    apply hreidx_neg τ
    intro σ
    have hτ : τ 0 = 1 ∧ τ 1 = 0 ∧ τ 2 = 2 ∧ τ 3 = 3 ∧ τ 4 = 4 ∧ τ 5 = 5 := by decide
    have hsg : Equiv.Perm.sign τ = -1 := by decide
    simp only [base, Equiv.Perm.mul_apply, hτ.1, hτ.2.1, hτ.2.2.1, hτ.2.2.2.1,
      hτ.2.2.2.2.1, hτ.2.2.2.2.2, map_mul, hsg]
    by_cases h : σ 3 = i ∧ σ 1 = j
    · rw [if_pos h, if_pos h]
      simp only [mul_neg, mul_one, Units.val_neg, Int.cast_neg]
      module
    · rw [if_neg h, if_neg h, neg_zero]
  have hs3 : ∑ σ : Equiv.Perm (Fin 6),
      (if σ 2 = i ∧ σ 1 = j then
        ((Equiv.Perm.sign σ : ℤ) : ℂ) • (eMat (σ 3) (σ 0) ⊗ₜ[ℂ] rho (gE (σ 4) (σ 5)) (eMat u v))
       else 0) = -(∑ σ, base σ) := by
    let τ : Equiv.Perm (Fin 6) := Equiv.swap 2 3
    apply hreidx_neg τ
    intro σ
    have hτ : τ 0 = 0 ∧ τ 1 = 1 ∧ τ 2 = 3 ∧ τ 3 = 2 ∧ τ 4 = 4 ∧ τ 5 = 5 := by decide
    have hsg : Equiv.Perm.sign τ = -1 := by decide
    simp only [base, Equiv.Perm.mul_apply, hτ.1, hτ.2.1, hτ.2.2.1, hτ.2.2.2.1,
      hτ.2.2.2.2.1, hτ.2.2.2.2.2, map_mul, hsg]
    by_cases h : σ 3 = i ∧ σ 1 = j
    · rw [if_pos h, if_pos h]
      simp only [mul_neg, mul_one, Units.val_neg, Int.cast_neg]
      module
    · rw [if_neg h, if_neg h, neg_zero]
  have hs4 : ∑ σ : Equiv.Perm (Fin 6),
      (if σ 2 = i ∧ σ 0 = j then
        ((Equiv.Perm.sign σ : ℤ) : ℂ) • (eMat (σ 3) (σ 1) ⊗ₜ[ℂ] rho (gE (σ 4) (σ 5)) (eMat u v))
       else 0) = ∑ σ, base σ := by
    let τ : Equiv.Perm (Fin 6) := Equiv.swap 0 1 * Equiv.swap 2 3
    apply hreidx τ (by decide) (by decide)
    intro σ
    have hτ : τ 0 = 1 ∧ τ 1 = 0 ∧ τ 2 = 3 ∧ τ 3 = 2 ∧ τ 4 = 4 ∧ τ 5 = 5 := by decide
    have hsg : Equiv.Perm.sign τ = 1 := by decide
    simp only [base, Equiv.Perm.mul_apply, hτ.1, hτ.2.1, hτ.2.2.1, hτ.2.2.2.1,
      hτ.2.2.2.2.1, hτ.2.2.2.2.2, map_mul, hsg]
    by_cases h : σ 3 = i ∧ σ 1 = j
    · simp [h]
    · simp [h]
  have hs5 : ∑ σ : Equiv.Perm (Fin 6),
      (if σ 3 = j ∧ σ 1 = i then
        ((Equiv.Perm.sign σ : ℤ) : ℂ) • (eMat (σ 0) (σ 2) ⊗ₜ[ℂ] rho (gE (σ 4) (σ 5)) (eMat u v))
       else 0) = ∑ σ, base σ := by
    let τ : Equiv.Perm (Fin 6) := Equiv.swap 1 3
    apply hreidx τ (by decide) (by decide)
    intro σ
    have hτ : τ 0 = 0 ∧ τ 1 = 3 ∧ τ 2 = 2 ∧ τ 3 = 1 ∧ τ 4 = 4 ∧ τ 5 = 5 := by decide
    have hsg : Equiv.Perm.sign τ = -1 := by decide
    simp only [base, Equiv.Perm.mul_apply, hτ.1, hτ.2.1, hτ.2.2.1, hτ.2.2.2.1,
      hτ.2.2.2.2.1, hτ.2.2.2.2.2, map_mul, hsg]
    by_cases h : σ 3 = i ∧ σ 1 = j
    · rw [if_pos ⟨h.2, h.1⟩, if_pos h, eMat_swap (σ 2) (σ 0), TensorProduct.neg_tmul]
      simp
    · have h' : ¬ (σ 1 = j ∧ σ 3 = i) := fun ⟨a, b⟩ => h ⟨b, a⟩
      rw [if_neg h', if_neg h]
  have hs6 : ∑ σ : Equiv.Perm (Fin 6),
      (if σ 3 = j ∧ σ 0 = i then
        ((Equiv.Perm.sign σ : ℤ) : ℂ) • (eMat (σ 1) (σ 2) ⊗ₜ[ℂ] rho (gE (σ 4) (σ 5)) (eMat u v))
       else 0) = -(∑ σ, base σ) := by
    let τ : Equiv.Perm (Fin 6) := Equiv.swap 0 1 * Equiv.swap 0 3
    apply hreidx_neg τ
    intro σ
    have hτ : τ 0 = 3 ∧ τ 1 = 0 ∧ τ 2 = 2 ∧ τ 3 = 1 ∧ τ 4 = 4 ∧ τ 5 = 5 := by decide
    have hsg : Equiv.Perm.sign τ = 1 := by decide
    simp only [base, Equiv.Perm.mul_apply, hτ.1, hτ.2.1, hτ.2.2.1, hτ.2.2.2.1,
      hτ.2.2.2.2.1, hτ.2.2.2.2.2, map_mul, hsg]
    by_cases h : σ 3 = i ∧ σ 1 = j
    · rw [if_pos ⟨h.2, h.1⟩, if_pos h, eMat_swap (σ 2) (σ 0), TensorProduct.neg_tmul]
      simp only [mul_one, smul_neg]
    · have h' : ¬ (σ 1 = j ∧ σ 3 = i) := fun ⟨a, b⟩ => h ⟨b, a⟩
      rw [if_neg h', if_neg h, neg_zero]
  have hs7 : ∑ σ : Equiv.Perm (Fin 6),
      (if σ 2 = j ∧ σ 1 = i then
        ((Equiv.Perm.sign σ : ℤ) : ℂ) • (eMat (σ 0) (σ 3) ⊗ₜ[ℂ] rho (gE (σ 4) (σ 5)) (eMat u v))
       else 0) = -(∑ σ, base σ) := by
    let τ : Equiv.Perm (Fin 6) := Equiv.swap 1 2 * Equiv.swap 1 3
    apply hreidx_neg τ
    intro σ
    have hτ : τ 0 = 0 ∧ τ 1 = 3 ∧ τ 2 = 1 ∧ τ 3 = 2 ∧ τ 4 = 4 ∧ τ 5 = 5 := by decide
    have hsg : Equiv.Perm.sign τ = 1 := by decide
    simp only [base, Equiv.Perm.mul_apply, hτ.1, hτ.2.1, hτ.2.2.1, hτ.2.2.2.1,
      hτ.2.2.2.2.1, hτ.2.2.2.2.2, map_mul, hsg]
    by_cases h : σ 3 = i ∧ σ 1 = j
    · rw [if_pos ⟨h.2, h.1⟩, if_pos h, eMat_swap (σ 2) (σ 0), TensorProduct.neg_tmul]
      simp only [mul_one, smul_neg]
    · have h' : ¬ (σ 1 = j ∧ σ 3 = i) := fun ⟨a, b⟩ => h ⟨b, a⟩
      rw [if_neg h', if_neg h, neg_zero]
  have hs8 : ∑ σ : Equiv.Perm (Fin 6),
      (if σ 2 = j ∧ σ 0 = i then
        ((Equiv.Perm.sign σ : ℤ) : ℂ) • (eMat (σ 1) (σ 3) ⊗ₜ[ℂ] rho (gE (σ 4) (σ 5)) (eMat u v))
       else 0) = ∑ σ, base σ := by
    let τ : Equiv.Perm (Fin 6) := Equiv.swap 0 1 * Equiv.swap 0 2 * Equiv.swap 0 3
    apply hreidx τ (by decide) (by decide)
    intro σ
    have hτ : τ 0 = 3 ∧ τ 1 = 0 ∧ τ 2 = 1 ∧ τ 3 = 2 ∧ τ 4 = 4 ∧ τ 5 = 5 := by decide
    have hsg : Equiv.Perm.sign τ = -1 := by decide
    simp only [base, Equiv.Perm.mul_apply, hτ.1, hτ.2.1, hτ.2.2.1, hτ.2.2.2.1,
      hτ.2.2.2.2.1, hτ.2.2.2.2.2, map_mul, hsg]
    by_cases h : σ 3 = i ∧ σ 1 = j
    · rw [if_pos ⟨h.2, h.1⟩, if_pos h, eMat_swap (σ 2) (σ 0), TensorProduct.neg_tmul]
      simp
    · have h' : ¬ (σ 1 = j ∧ σ 3 = i) := fun ⟨a, b⟩ => h ⟨b, a⟩
      rw [if_neg h', if_neg h]
  rw [hs2, hs3, hs4, hs5, hs6, hs7, hs8]
  change (∑ σ, base σ) - -(∑ σ, base σ) - -(∑ σ, base σ) + (∑ σ, base σ) + (∑ σ, base σ) -
    -(∑ σ, base σ) - -(∑ σ, base σ) + (∑ σ, base σ) = (8 : ℂ) • ∑ σ, base σ
  module

private lemma ell_Phi_Om21_zero_of_hit {i j u v : Fin 6}
    (h : i = 0 ∨ i = 3 ∨ j = 0 ∨ j = 3) :
    ell (Phi Om21 (eMat i j ⊗ₜ[ℂ] eMat u v)) = 0 := by
  rw [Phi_Om21_apply, map_smul, map_sum]
  suffices hsum : ∑ σ : Equiv.Perm (Fin 6),
      ell (if σ 3 = i ∧ σ 1 = j then
        ((Equiv.Perm.sign σ : ℤ) : ℂ) • (eMat (σ 2) (σ 0) ⊗ₜ[ℂ] rho (gE (σ 4) (σ 5)) (eMat u v))
      else 0) = 0 by
    rw [hsum, smul_zero]
  refine Finset.sum_eq_zero fun σ _ => ?_
  split_ifs with hσ
  · rw [map_smul, ell_tmul, eMat_apply]
    have h0 : ¬ (σ 2 = 0 ∧ σ 0 = 3) := by
      rintro ⟨h20, h03⟩
      rcases h with rfl | rfl | rfl | rfl
      · exact absurd (σ.injective (hσ.1.trans h20.symm)) (by decide)
      · exact absurd (σ.injective (hσ.1.trans h03.symm)) (by decide)
      · exact absurd (σ.injective (hσ.2.trans h20.symm)) (by decide)
      · exact absurd (σ.injective (hσ.2.trans h03.symm)) (by decide)
    have h3 : ¬ (σ 0 = 0 ∧ σ 2 = 3) := by
      rintro ⟨h00, h23⟩
      rcases h with rfl | rfl | rfl | rfl
      · exact absurd (σ.injective (hσ.1.trans h00.symm)) (by decide)
      · exact absurd (σ.injective (hσ.1.trans h23.symm)) (by decide)
      · exact absurd (σ.injective (hσ.2.trans h00.symm)) (by decide)
      · exact absurd (σ.injective (hσ.2.trans h23.symm)) (by decide)
    simp [h0, h3]
  · simp

private lemma ell_Phi_Om21_pair (j u v : Fin 6)
    (τ : Equiv.Perm (Fin 6))
    (h0 : τ 0 = 3) (h1 : τ 1 = j) (h2 : τ 2 = 0) (h3 : τ 3 = 1) :
    ell (Phi Om21 (eMat 1 j ⊗ₜ[ℂ] eMat u v)) =
      (32 : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) * (rho (gE (τ 4) (τ 5)) (eMat u v) 4 5) := by
  rw [Phi_Om21_apply, map_smul, map_sum]
  have hterm : ∀ σ : Equiv.Perm (Fin 6),
      ell (if σ 3 = 1 ∧ σ 1 = j then
        ((Equiv.Perm.sign σ : ℤ) : ℂ) • (eMat (σ 2) (σ 0) ⊗ₜ[ℂ] rho (gE (σ 4) (σ 5)) (eMat u v))
      else 0) =
      (if σ 3 = 1 ∧ σ 1 = j ∧ σ 2 = 0 ∧ σ 0 = 3 then
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * (rho (gE (σ 4) (σ 5)) (eMat u v) 4 5)
       else 0) -
      (if σ 3 = 1 ∧ σ 1 = j ∧ σ 0 = 0 ∧ σ 2 = 3 then
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * (rho (gE (σ 4) (σ 5)) (eMat u v) 4 5)
       else 0) := by
    intro σ
    by_cases hσ : σ 3 = 1 ∧ σ 1 = j
    · simp only [hσ, ↓reduceIte, true_and, map_smul, ell_tmul, eMat_apply, smul_eq_mul]
      by_cases ha : σ 2 = 0 ∧ σ 0 = 3
      · have hb : ¬ (σ 0 = 0 ∧ σ 2 = 3) := fun ⟨h00, _⟩ => by
          rw [ha.2] at h00; exact absurd h00 (by decide)
        simp [ha, hb]
      · by_cases hb : σ 0 = 0 ∧ σ 2 = 3
        · simp [ha, hb]
        · simp [ha, hb]
    · have hA : ¬ (σ 3 = 1 ∧ σ 1 = j ∧ σ 2 = 0 ∧ σ 0 = 3) := fun ⟨a, b, _⟩ => hσ ⟨a, b⟩
      have hB : ¬ (σ 3 = 1 ∧ σ 1 = j ∧ σ 0 = 0 ∧ σ 2 = 3) := fun ⟨a, b, _⟩ => hσ ⟨a, b⟩
      simp [hσ, hA, hB]
  simp_rw [hterm, Finset.sum_sub_distrib]
  have hswap02 :
      (∑ σ : Equiv.Perm (Fin 6),
        if σ 3 = 1 ∧ σ 1 = j ∧ σ 0 = 0 ∧ σ 2 = 3 then
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * (rho (gE (σ 4) (σ 5)) (eMat u v) 4 5)
        else 0) =
      -(∑ σ : Equiv.Perm (Fin 6),
        if σ 3 = 1 ∧ σ 1 = j ∧ σ 2 = 0 ∧ σ 0 = 3 then
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * (rho (gE (σ 4) (σ 5)) (eMat u v) 4 5)
        else 0) := by
    rw [← Finset.sum_neg_distrib, ← Equiv.sum_comp (Equiv.mulRight (Equiv.swap (0 : Fin 6) 2))]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Equiv.coe_mulRight, Equiv.Perm.mul_apply,
      Equiv.swap_apply_left, Equiv.swap_apply_right,
      show Equiv.swap (0 : Fin 6) 2 1 = 1 by decide,
      show Equiv.swap (0 : Fin 6) 2 3 = 3 by decide,
      show Equiv.swap (0 : Fin 6) 2 4 = 4 by decide,
      show Equiv.swap (0 : Fin 6) 2 5 = 5 by decide,
      map_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 6) ≠ 2)]
    split_ifs <;> simp
  rw [hswap02, sub_neg_eq_add]
  let τ' : Equiv.Perm (Fin 6) := τ * Equiv.swap 4 5
  have hτne : τ ≠ τ' := fun h => by
    have h4 := congr_arg (fun p : Equiv.Perm (Fin 6) => p 4) h
    simp only [τ', Equiv.Perm.mul_apply, Equiv.swap_apply_left] at h4
    exact absurd (τ.injective h4) (by decide)
  have honly : ∀ σ : Equiv.Perm (Fin 6),
      (σ 3 = 1 ∧ σ 1 = j ∧ σ 2 = 0 ∧ σ 0 = 3) ↔ (σ = τ ∨ σ = τ') := by
    intro σ
    constructor
    · rintro ⟨s3, s1, s2, s0⟩
      have hset : ({σ 4, σ 5} : Set (Fin 6)) = {τ 4, τ 5} := by
        have hmem : ∀ (p : Equiv.Perm (Fin 6)), p 0 = 3 → p 1 = j → p 2 = 0 → p 3 = 1 →
            ∀ k : Fin 6, k ∈ ({p 4, p 5} : Set (Fin 6)) ↔
              k ∉ ({0, 1, 3, j} : Set (Fin 6)) := by
          intro p p0 p1 p2 p3 k
          constructor
          · intro hk hbad
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk hbad
            rcases hk with rfl | rfl <;> rcases hbad with h' | h' | h' | h'
            · exact absurd (p.injective (h'.trans p2.symm)) (by decide)
            · exact absurd (p.injective (h'.trans p3.symm)) (by decide)
            · exact absurd (p.injective (h'.trans p0.symm)) (by decide)
            · exact absurd (p.injective (h'.trans p1.symm)) (by decide)
            · exact absurd (p.injective (h'.trans p2.symm)) (by decide)
            · exact absurd (p.injective (h'.trans p3.symm)) (by decide)
            · exact absurd (p.injective (h'.trans p0.symm)) (by decide)
            · exact absurd (p.injective (h'.trans p1.symm)) (by decide)
          · intro hk
            have hx := p.apply_symm_apply k
            generalize hidx : p.symm k = m
            rw [hidx] at hx
            fin_cases m
            · exfalso; apply hk; change p 0 = k at hx; rw [← hx, p0]; simp
            · exfalso; apply hk; change p 1 = k at hx; rw [← hx, p1]; simp
            · exfalso; apply hk; change p 2 = k at hx; rw [← hx, p2]; simp
            · exfalso; apply hk; change p 3 = k at hx; rw [← hx, p3]; simp
            · left; exact hx.symm
            · right; exact hx.symm
        ext k; rw [hmem σ s0 s1 s2 s3 k, hmem τ h0 h1 h2 h3 k]
      have h4mem : σ 4 = τ 4 ∨ σ 4 = τ 5 := by
        have : σ 4 ∈ ({τ 4, τ 5} : Set (Fin 6)) := by rw [← hset]; simp
        simpa using this
      have h5mem : σ 5 = τ 4 ∨ σ 5 = τ 5 := by
        have : σ 5 ∈ ({τ 4, τ 5} : Set (Fin 6)) := by rw [← hset]; simp
        simpa using this
      rcases h4mem with h44 | h45
      · rcases h5mem with h54 | h55
        · exact absurd (σ.injective (h44.trans h54.symm)) (by decide)
        · left; ext k; fin_cases k <;> simp [s0, s1, s2, s3, h0, h1, h2, h3, h44, h55]
      · rcases h5mem with h54 | h55
        · right; ext k
          fin_cases k <;>
            simp [τ', Equiv.Perm.mul_apply, s0, s1, s2, s3, h0, h1, h2, h3, h45, h54,
              Equiv.swap_apply_def]
        · exact absurd (σ.injective (h45.trans h55.symm)) (by decide)
    · rintro (rfl | rfl)
      · exact ⟨h3, h1, h2, h0⟩
      · simp [τ', Equiv.Perm.mul_apply, h0, h1, h2, h3, Equiv.swap_apply_def]
  have hsum2 :
      (∑ σ : Equiv.Perm (Fin 6),
        if σ 3 = 1 ∧ σ 1 = j ∧ σ 2 = 0 ∧ σ 0 = 3 then
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * (rho (gE (σ 4) (σ 5)) (eMat u v) 4 5)
        else 0) =
      (2 : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) * (rho (gE (τ 4) (τ 5)) (eMat u v) 4 5) := by
    have hsub : ∑ σ : Equiv.Perm (Fin 6),
        (if σ 3 = 1 ∧ σ 1 = j ∧ σ 2 = 0 ∧ σ 0 = 3 then
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * (rho (gE (σ 4) (σ 5)) (eMat u v) 4 5)
        else 0) =
        ∑ σ ∈ ({τ, τ'} : Finset (Equiv.Perm (Fin 6))),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * (rho (gE (σ 4) (σ 5)) (eMat u v) 4 5) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({τ, τ'} : Finset _))]
      · refine Finset.sum_congr rfl fun σ hσ => ?_
        have hcond : σ 3 = 1 ∧ σ 1 = j ∧ σ 2 = 0 ∧ σ 0 = 3 :=
          (honly σ).mpr (by simpa using hσ)
        simp [hcond]
      · intro σ _ hnot
        have hcond : ¬ (σ 3 = 1 ∧ σ 1 = j ∧ σ 2 = 0 ∧ σ 0 = 3) := by
          rw [honly σ]; simpa using hnot
        simp [hcond]
    rw [hsub, Finset.sum_pair hτne]
    have hsgn' : ((Equiv.Perm.sign τ' : ℤ) : ℂ) = -((Equiv.Perm.sign τ : ℤ) : ℂ) := by
      simp [τ', map_mul, Equiv.Perm.sign_swap (by decide : (4 : Fin 6) ≠ 5)]
    have h4' : τ' 4 = τ 5 := by simp [τ']
    have h5' : τ' 5 = τ 4 := by simp [τ']
    have hrho' : rho (gE (τ' 4) (τ' 5)) (eMat u v) = -rho (gE (τ 4) (τ 5)) (eMat u v) := by
      rw [h4', h5']
      change rho (generator 6 (E (τ 5) (τ 4))) (eMat u v) = -rho (generator 6 (E (τ 4) (τ 5))) (eMat u v)
      rw [E_swap, map_neg, map_neg, LinearMap.neg_apply]
    rw [hsgn', hrho', Matrix.neg_apply]
    ring
  rw [hsum2]
  simp only [smul_eq_mul]
  ring

private lemma ell_Phi_Om21_X :
    ell (Phi (Om21 * X) (eMat 0 1 ⊗ₜ[ℂ] eMat 0 2)) = 640 := by
  rw [map_mul, Module.End.mul_apply, Phi_X_01_02]
  simp only [map_add, map_sub, map_smul, smul_eq_mul]
  rw [ell_Phi_Om21_zero_of_hit (Or.inl rfl),
      ell_Phi_Om21_zero_of_hit (Or.inl rfl),
      ell_Phi_Om21_zero_of_hit (Or.inr (Or.inr (Or.inr rfl)))]
  -- Build p14 = (3, 4, 0, 1, 2, 5) and p15 = (3, 5, 0, 1, 2, 4) explicitly
  let f14 : Fin 6 → Fin 6 := ![3, 4, 0, 1, 2, 5]
  let g14 : Fin 6 → Fin 6 := ![2, 3, 4, 0, 1, 5]
  let p14 : Equiv.Perm (Fin 6) :=
    ⟨f14, g14, fun x => by fin_cases x <;> rfl, fun x => by fin_cases x <;> rfl⟩
  let f15 : Fin 6 → Fin 6 := ![3, 5, 0, 1, 2, 4]
  let g15 : Fin 6 → Fin 6 := ![2, 3, 4, 0, 5, 1]
  let p15 : Equiv.Perm (Fin 6) :=
    ⟨f15, g15, fun x => by fin_cases x <;> rfl, fun x => by fin_cases x <;> rfl⟩
  have h14 := ell_Phi_Om21_pair 4 2 4 p14 rfl rfl rfl rfl
  have h15 := ell_Phi_Om21_pair 5 2 5 p15 rfl rfl rfl rfl
  have hs14 : Equiv.Perm.sign p14 = 1 := by decide
  have hs15 : Equiv.Perm.sign p15 = -1 := by decide
  have hr14 : rho (gE (p14 4) (p14 5)) (eMat 2 4) 4 5 = 1 := by
    change rho (gE 2 5) (eMat 2 4) 4 5 = 1
    rw [rho_gE_eMat]
    simp [eMat_apply]
  have hr15 : rho (gE (p15 4) (p15 5)) (eMat 2 5) 4 5 = -1 := by
    change rho (gE 2 4) (eMat 2 5) 4 5 = -1
    rw [rho_gE_eMat]
    simp [eMat_apply]
  rw [hs14, hr14] at h14
  rw [hs15, hr15] at h15
  rw [h14, h15]
  norm_num

private def q1 : Equiv.Perm (Fin 6) :=
  Equiv.swap 0 3 * Equiv.swap 2 5 * Equiv.swap 2 4
private def q2 : Equiv.Perm (Fin 6) := Equiv.swap 4 5 * q1
private def q3 : Equiv.Perm (Fin 6) := Equiv.swap 3 4 * q1
private def q4 : Equiv.Perm (Fin 6) := Equiv.swap 3 4 * Equiv.swap 4 5 * q1
private def q5 : Equiv.Perm (Fin 6) := Equiv.swap 3 5 * Equiv.swap 4 5 * q1
private def q6 : Equiv.Perm (Fin 6) := Equiv.swap 3 5 * q1

private lemma perm_eq_of_vals (σ τ : Equiv.Perm (Fin 6))
    (h0 : σ 0 = τ 0) (h1 : σ 1 = τ 1) (h2 : σ 2 = τ 2)
    (h3 : σ 3 = τ 3) (h4 : σ 4 = τ 4) (h5 : σ 5 = τ 5) : σ = τ := by
  apply Equiv.ext
  intro x
  fin_cases x <;> assumption

private lemma q1_vals : q1 0 = 3 ∧ q1 1 = 1 ∧ q1 2 = 4 ∧ q1 3 = 0 ∧ q1 4 = 5 ∧ q1 5 = 2 := by
  decide
private lemma q2_vals : q2 0 = 3 ∧ q2 1 = 1 ∧ q2 2 = 5 ∧ q2 3 = 0 ∧ q2 4 = 4 ∧ q2 5 = 2 := by
  decide
private lemma q3_vals : q3 0 = 4 ∧ q3 1 = 1 ∧ q3 2 = 3 ∧ q3 3 = 0 ∧ q3 4 = 5 ∧ q3 5 = 2 := by
  decide
private lemma q4_vals : q4 0 = 4 ∧ q4 1 = 1 ∧ q4 2 = 5 ∧ q4 3 = 0 ∧ q4 4 = 3 ∧ q4 5 = 2 := by
  decide
private lemma q5_vals : q5 0 = 5 ∧ q5 1 = 1 ∧ q5 2 = 3 ∧ q5 3 = 0 ∧ q5 4 = 4 ∧ q5 5 = 2 := by
  decide
private lemma q6_vals : q6 0 = 5 ∧ q6 1 = 1 ∧ q6 2 = 4 ∧ q6 3 = 0 ∧ q6 4 = 3 ∧ q6 5 = 2 := by
  decide

private lemma sign_q1 : Equiv.Perm.sign q1 = -1 := by
  simp [q1, map_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 6) ≠ 3),
    Equiv.Perm.sign_swap (by decide : (2 : Fin 6) ≠ 5),
    Equiv.Perm.sign_swap (by decide : (2 : Fin 6) ≠ 4)]
private lemma sign_q2 : Equiv.Perm.sign q2 = 1 := by
  simp [q2, map_mul, sign_q1, Equiv.Perm.sign_swap (by decide : (4 : Fin 6) ≠ 5)]
private lemma sign_q3 : Equiv.Perm.sign q3 = 1 := by
  simp [q3, map_mul, sign_q1, Equiv.Perm.sign_swap (by decide : (3 : Fin 6) ≠ 4)]
private lemma sign_q4 : Equiv.Perm.sign q4 = -1 := by
  simp [q4, map_mul, sign_q1, Equiv.Perm.sign_swap (by decide : (3 : Fin 6) ≠ 4),
    Equiv.Perm.sign_swap (by decide : (4 : Fin 6) ≠ 5)]
private lemma sign_q5 : Equiv.Perm.sign q5 = -1 := by
  simp [q5, map_mul, sign_q1, Equiv.Perm.sign_swap (by decide : (3 : Fin 6) ≠ 5),
    Equiv.Perm.sign_swap (by decide : (4 : Fin 6) ≠ 5)]
private lemma sign_q6 : Equiv.Perm.sign q6 = 1 := by
  simp [q6, map_mul, sign_q1, Equiv.Perm.sign_swap (by decide : (3 : Fin 6) ≠ 5)]

private lemma Phi_Om21_01_02 :
    Phi Om21 (eMat 0 1 ⊗ₜ[ℂ] eMat 0 2) =
      (32 : ℂ) • (eMat 3 4 ⊗ₜ[ℂ] eMat 0 5) -
      (32 : ℂ) • (eMat 3 5 ⊗ₜ[ℂ] eMat 0 4) +
      (32 : ℂ) • (eMat 4 5 ⊗ₜ[ℂ] eMat 0 3) := by
  rw [Phi_Om21_apply]
  have hrho : ∀ σ : Equiv.Perm (Fin 6), σ 3 = 0 ∧ σ 1 = 1 →
      rho (gE (σ 4) (σ 5)) (eMat 0 2) =
        (if σ 5 = 2 then eMat 0 (σ 4) else 0) - (if σ 4 = 2 then eMat 0 (σ 5) else 0) := by
    intro σ ⟨h3, h1⟩
    rw [rho_gE_eMat]
    have h40 : σ 4 ≠ 0 := fun h => absurd (σ.injective (h.trans h3.symm)) (by decide)
    have h50 : σ 5 ≠ 0 := fun h => absurd (σ.injective (h.trans h3.symm)) (by decide)
    simp [h40, h50]
  have hsplit : ∀ σ : Equiv.Perm (Fin 6),
      (if σ 3 = 0 ∧ σ 1 = 1 then
        ((Equiv.Perm.sign σ : ℤ) : ℂ) • (eMat (σ 2) (σ 0) ⊗ₜ[ℂ] rho (gE (σ 4) (σ 5)) (eMat 0 2))
       else 0) =
      (if σ 3 = 0 ∧ σ 1 = 1 ∧ σ 5 = 2 then
        ((Equiv.Perm.sign σ : ℤ) : ℂ) • (eMat (σ 2) (σ 0) ⊗ₜ[ℂ] eMat 0 (σ 4))
       else 0) -
      (if σ 3 = 0 ∧ σ 1 = 1 ∧ σ 4 = 2 then
        ((Equiv.Perm.sign σ : ℤ) : ℂ) • (eMat (σ 2) (σ 0) ⊗ₜ[ℂ] eMat 0 (σ 5))
       else 0) := by
    intro σ
    by_cases hσ : σ 3 = 0 ∧ σ 1 = 1
    · rw [if_pos hσ, hrho σ hσ, TensorProduct.tmul_sub, smul_sub]
      simp only [hσ, true_and]
      by_cases h5 : σ 5 = 2 <;> by_cases h4 : σ 4 = 2 <;> simp [h5, h4]
    · have hA : ¬ (σ 3 = 0 ∧ σ 1 = 1 ∧ σ 5 = 2) := fun ⟨a, b, _⟩ => hσ ⟨a, b⟩
      have hB : ¬ (σ 3 = 0 ∧ σ 1 = 1 ∧ σ 4 = 2) := fun ⟨a, b, _⟩ => hσ ⟨a, b⟩
      rw [if_neg hσ, if_neg hA, if_neg hB, sub_zero]
  simp_rw [hsplit, Finset.sum_sub_distrib]
  have hswap45 :
      (∑ σ : Equiv.Perm (Fin 6),
        if σ 3 = 0 ∧ σ 1 = 1 ∧ σ 4 = 2 then
          ((Equiv.Perm.sign σ : ℤ) : ℂ) • (eMat (σ 2) (σ 0) ⊗ₜ[ℂ] eMat 0 (σ 5))
        else 0) =
      -(∑ σ : Equiv.Perm (Fin 6),
        if σ 3 = 0 ∧ σ 1 = 1 ∧ σ 5 = 2 then
          ((Equiv.Perm.sign σ : ℤ) : ℂ) • (eMat (σ 2) (σ 0) ⊗ₜ[ℂ] eMat 0 (σ 4))
        else 0) := by
    rw [← Finset.sum_neg_distrib, ← Equiv.sum_comp (Equiv.mulRight (Equiv.swap (4 : Fin 6) 5))]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Equiv.coe_mulRight, Equiv.Perm.mul_apply,
      Equiv.swap_apply_left, Equiv.swap_apply_right,
      show Equiv.swap (4 : Fin 6) 5 0 = 0 by decide,
      show Equiv.swap (4 : Fin 6) 5 1 = 1 by decide,
      show Equiv.swap (4 : Fin 6) 5 2 = 2 by decide,
      show Equiv.swap (4 : Fin 6) 5 3 = 3 by decide,
      map_mul, Equiv.Perm.sign_swap (by decide : (4 : Fin 6) ≠ 5)]
    split_ifs
    · simp only [mul_neg, mul_one, Units.val_neg, Int.cast_neg]
      module
    · simp
  rw [hswap45, sub_neg_eq_add]
  let S6 : Finset (Equiv.Perm (Fin 6)) := {q1, q2, q3, q4, q5, q6}
  have hmemS6 : ∀ σ : Equiv.Perm (Fin 6),
      (σ 3 = 0 ∧ σ 1 = 1 ∧ σ 5 = 2) ↔ σ ∈ S6 := by
    intro σ
    constructor
    · rintro ⟨s3, s1, s5⟩
      have hge3 : ∀ k ∈ ({0, 2, 4} : Finset (Fin 6)), σ k = 3 ∨ σ k = 4 ∨ σ k = 5 := by
        intro k hk
        have hne0 : σ k ≠ 0 := fun h => by
          have hk3 : k = 3 := σ.injective (h.trans s3.symm)
          subst hk3; simp at hk
        have hne1 : σ k ≠ 1 := fun h => by
          have hk1 : k = 1 := σ.injective (h.trans s1.symm)
          subst hk1; simp at hk
        have hne2 : σ k ≠ 2 := fun h => by
          have hk5 : k = 5 := σ.injective (h.trans s5.symm)
          subst hk5; simp at hk
        generalize hsk : σ k = m
        rw [hsk] at hne0 hne1 hne2
        fin_cases m <;> simp_all
      have h0 := hge3 0 (by simp)
      have h2 := hge3 2 (by simp)
      have h4 := hge3 4 (by simp)
      have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
      have h04 : σ 0 ≠ σ 4 := σ.injective.ne (by decide)
      have h24 : σ 2 ≠ σ 4 := σ.injective.ne (by decide)
      rcases h0 with h0 | h0 | h0 <;> rcases h2 with h2 | h2 | h2 <;>
        rcases h4 with h4 | h4 | h4 <;>
        (try (exfalso; first
          | exact h02 (h0.trans h2.symm)
          | exact h04 (h0.trans h4.symm)
          | exact h24 (h2.trans h4.symm)))
      · have hq : σ = q1 := perm_eq_of_vals σ q1 (h0.trans q1_vals.1.symm)
          (s1.trans q1_vals.2.1.symm) (h2.trans q1_vals.2.2.1.symm)
          (s3.trans q1_vals.2.2.2.1.symm) (h4.trans q1_vals.2.2.2.2.1.symm)
          (s5.trans q1_vals.2.2.2.2.2.symm)
        simp only [S6, hq, Finset.mem_insert, true_or]
      · have hq : σ = q2 := perm_eq_of_vals σ q2 (h0.trans q2_vals.1.symm)
          (s1.trans q2_vals.2.1.symm) (h2.trans q2_vals.2.2.1.symm)
          (s3.trans q2_vals.2.2.2.1.symm) (h4.trans q2_vals.2.2.2.2.1.symm)
          (s5.trans q2_vals.2.2.2.2.2.symm)
        simp only [S6, hq, Finset.mem_insert, true_or, or_true]
      · have hq : σ = q3 := perm_eq_of_vals σ q3 (h0.trans q3_vals.1.symm)
          (s1.trans q3_vals.2.1.symm) (h2.trans q3_vals.2.2.1.symm)
          (s3.trans q3_vals.2.2.2.1.symm) (h4.trans q3_vals.2.2.2.2.1.symm)
          (s5.trans q3_vals.2.2.2.2.2.symm)
        simp only [S6, hq, Finset.mem_insert, true_or, or_true]
      · have hq : σ = q4 := perm_eq_of_vals σ q4 (h0.trans q4_vals.1.symm)
          (s1.trans q4_vals.2.1.symm) (h2.trans q4_vals.2.2.1.symm)
          (s3.trans q4_vals.2.2.2.1.symm) (h4.trans q4_vals.2.2.2.2.1.symm)
          (s5.trans q4_vals.2.2.2.2.2.symm)
        simp only [S6, hq, Finset.mem_insert, true_or, or_true]
      · have hq : σ = q5 := perm_eq_of_vals σ q5 (h0.trans q5_vals.1.symm)
          (s1.trans q5_vals.2.1.symm) (h2.trans q5_vals.2.2.1.symm)
          (s3.trans q5_vals.2.2.2.1.symm) (h4.trans q5_vals.2.2.2.2.1.symm)
          (s5.trans q5_vals.2.2.2.2.2.symm)
        simp only [S6, hq, Finset.mem_insert, true_or, or_true]
      · have hq : σ = q6 := perm_eq_of_vals σ q6 (h0.trans q6_vals.1.symm)
          (s1.trans q6_vals.2.1.symm) (h2.trans q6_vals.2.2.1.symm)
          (s3.trans q6_vals.2.2.2.1.symm) (h4.trans q6_vals.2.2.2.2.1.symm)
          (s5.trans q6_vals.2.2.2.2.2.symm)
        simp only [S6, hq, Finset.mem_insert, Finset.mem_singleton, or_true]
    · intro hσ
      simp only [S6, Finset.mem_insert, Finset.mem_singleton] at hσ
      rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨q1_vals.2.2.2.1, q1_vals.2.1, q1_vals.2.2.2.2.2⟩
      · exact ⟨q2_vals.2.2.2.1, q2_vals.2.1, q2_vals.2.2.2.2.2⟩
      · exact ⟨q3_vals.2.2.2.1, q3_vals.2.1, q3_vals.2.2.2.2.2⟩
      · exact ⟨q4_vals.2.2.2.1, q4_vals.2.1, q4_vals.2.2.2.2.2⟩
      · exact ⟨q5_vals.2.2.2.1, q5_vals.2.1, q5_vals.2.2.2.2.2⟩
      · exact ⟨q6_vals.2.2.2.1, q6_vals.2.1, q6_vals.2.2.2.2.2⟩
  have hsum6 :
      (∑ σ : Equiv.Perm (Fin 6),
        if σ 3 = 0 ∧ σ 1 = 1 ∧ σ 5 = 2 then
          ((Equiv.Perm.sign σ : ℤ) : ℂ) • (eMat (σ 2) (σ 0) ⊗ₜ[ℂ] eMat 0 (σ 4))
        else 0) =
      (2 : ℂ) • (eMat 3 4 ⊗ₜ[ℂ] eMat 0 5) -
      (2 : ℂ) • (eMat 3 5 ⊗ₜ[ℂ] eMat 0 4) +
      (2 : ℂ) • (eMat 4 5 ⊗ₜ[ℂ] eMat 0 3) := by
    have hsub :
        (∑ σ : Equiv.Perm (Fin 6),
          if σ 3 = 0 ∧ σ 1 = 1 ∧ σ 5 = 2 then
            ((Equiv.Perm.sign σ : ℤ) : ℂ) • (eMat (σ 2) (σ 0) ⊗ₜ[ℂ] eMat 0 (σ 4))
          else 0) =
        ∑ σ ∈ S6, ((Equiv.Perm.sign σ : ℤ) : ℂ) • (eMat (σ 2) (σ 0) ⊗ₜ[ℂ] eMat 0 (σ 4)) := by
      rw [← Finset.sum_subset (Finset.subset_univ S6)]
      · refine Finset.sum_congr rfl fun σ hσ => ?_
        simp [(hmemS6 σ).mpr hσ]
      · intro σ _ hnot
        have hcond : ¬ (σ 3 = 0 ∧ σ 1 = 1 ∧ σ 5 = 2) := by rw [hmemS6]; exact hnot
        simp [hcond]
    rw [hsub]
    have hne : ∀ (a b : Equiv.Perm (Fin 6)) (k : Fin 6), a k ≠ b k → a ≠ b :=
      fun a b k h hab => h (by rw [hab])
    have hq1 : q1 ∉ ({q2, q3, q4, q5, q6} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne _ _ 2 (by rw [q1_vals.2.2.1, q2_vals.2.2.1]; decide),
        hne _ _ 0 (by rw [q1_vals.1, q3_vals.1]; decide),
        hne _ _ 0 (by rw [q1_vals.1, q4_vals.1]; decide),
        hne _ _ 0 (by rw [q1_vals.1, q5_vals.1]; decide),
        hne _ _ 0 (by rw [q1_vals.1, q6_vals.1]; decide)⟩
    have hq2 : q2 ∉ ({q3, q4, q5, q6} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne _ _ 0 (by rw [q2_vals.1, q3_vals.1]; decide),
        hne _ _ 0 (by rw [q2_vals.1, q4_vals.1]; decide),
        hne _ _ 0 (by rw [q2_vals.1, q5_vals.1]; decide),
        hne _ _ 0 (by rw [q2_vals.1, q6_vals.1]; decide)⟩
    have hq3 : q3 ∉ ({q4, q5, q6} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne _ _ 2 (by rw [q3_vals.2.2.1, q4_vals.2.2.1]; decide),
        hne _ _ 0 (by rw [q3_vals.1, q5_vals.1]; decide),
        hne _ _ 0 (by rw [q3_vals.1, q6_vals.1]; decide)⟩
    have hq4 : q4 ∉ ({q5, q6} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne _ _ 0 (by rw [q4_vals.1, q5_vals.1]; decide),
        hne _ _ 0 (by rw [q4_vals.1, q6_vals.1]; decide)⟩
    have hq5 : q5 ∉ ({q6} : Finset _) := by
      simp only [Finset.mem_singleton]
      exact hne _ _ 2 (by rw [q5_vals.2.2.1, q6_vals.2.2.1]; decide)
    simp only [S6, Finset.sum_insert hq1, Finset.sum_insert hq2, Finset.sum_insert hq3,
      Finset.sum_insert hq4, Finset.sum_insert hq5, Finset.sum_singleton]
    rw [sign_q1, sign_q2, sign_q3, sign_q4, sign_q5, sign_q6,
      q1_vals.1, q1_vals.2.2.1, q1_vals.2.2.2.2.1,
      q2_vals.1, q2_vals.2.2.1, q2_vals.2.2.2.2.1,
      q3_vals.1, q3_vals.2.2.1, q3_vals.2.2.2.2.1,
      q4_vals.1, q4_vals.2.2.1, q4_vals.2.2.2.2.1,
      q5_vals.1, q5_vals.2.2.1, q5_vals.2.2.2.2.1,
      q6_vals.1, q6_vals.2.2.1, q6_vals.2.2.2.2.1]
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    rw [eMat_swap 3 4, eMat_swap 3 5, eMat_swap 4 5]
    simp only [TensorProduct.neg_tmul]
    module
  rw [hsum6]
  module

private lemma ell_Phi_X_Om21 :
    ell (Phi (X * Om21) (eMat 0 1 ⊗ₜ[ℂ] eMat 0 2)) = 384 := by
  rw [map_mul, Module.End.mul_apply, Phi_Om21_01_02]
  simp only [map_add, map_sub, map_smul, smul_eq_mul]
  have hellX : ∀ a b c d : Fin 6,
      ell (Phi X (eMat a b ⊗ₜ[ℂ] eMat c d)) =
        ∑ p : Fin 6, ∑ q : Fin 6,
          (rho (S p q) (eMat a b) 0 3) * (rho (S p q) (eMat c d) 4 5) := fun a b c d => by
    rw [Phi_X_apply, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun q _ => rfl
  have hS_entry : ∀ p q a b r s : Fin 6,
      rho (S p q) (eMat a b) r s =
        (if p = q then 2 * eMat a b r s else 0) +
        (if q = a then 3 * eMat p b r s else 0) -
        (if p = a then eMat q b r s else 0) +
        (if q = b then 3 * eMat a p r s else 0) -
        (if p = b then eMat a q r s else 0) := by
    intro p q a b r s
    rw [rho_S_eMat]
    have hite : ∀ (P : Prop) [Decidable P] (M : Mat6),
        (if P then M else 0) r s = if P then M r s else 0 := fun P _ M => by
      by_cases h : P <;> simp [h]
    simp only [Matrix.sub_apply, Matrix.add_apply, hite, Matrix.smul_apply, smul_eq_mul]
  have h1 : ell (Phi X (eMat 3 4 ⊗ₜ[ℂ] eMat 0 5)) = 6 := by
    rw [hellX]
    simp only [hS_entry, Fin.sum_univ_six, eMat_apply, Fin.reduceEq, and_false, false_and,
      and_true, ↓reduceIte]
    norm_num
  have h2 : ell (Phi X (eMat 3 5 ⊗ₜ[ℂ] eMat 0 4)) = -6 := by
    rw [hellX]
    simp only [hS_entry, Fin.sum_univ_six, eMat_apply, Fin.reduceEq, and_false, false_and,
      and_true, true_and, ↓reduceIte]
    norm_num
  have h3 : ell (Phi X (eMat 4 5 ⊗ₜ[ℂ] eMat 0 3)) = 0 := by
    rw [hellX]
    simp only [hS_entry, Fin.sum_univ_six, eMat_apply, Fin.reduceEq, and_false, false_and,
      ↓reduceIte]
    norm_num
  rw [h1, h2, h3]
  norm_num

end Mo233260Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_233260.main) := by
  intro hmain
  have heq := hmain 6
  have hX : Mo233260Proof.X ∈ Algebra.adjoin ℂ (centers 6) := by
    rw [← heq]
    exact Mo233260Proof.X_mem_invariants
  have hOm : Mo233260Proof.Om21 ∈ Algebra.adjoin ℂ (centers 6) := by
    rw [← heq]
    exact Mo233260Proof.Om21_mem_invariants
  have hcomm : Mo233260Proof.Om21 * Mo233260Proof.X = Mo233260Proof.X * Mo233260Proof.Om21 :=
    Mo233260Proof.adjoin_centers_comm 6 hOm hX
  have hval := congr_arg
    (fun z => Mo233260Proof.ell (Mo233260Proof.Phi z
      (Mo233260Proof.eMat 0 1 ⊗ₜ[ℂ] Mo233260Proof.eMat 0 2))) hcomm
  rw [Mo233260Proof.ell_Phi_Om21_X, Mo233260Proof.ell_Phi_X_Om21] at hval
  norm_num at hval
