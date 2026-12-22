import OMAReductions.R_mo_369515_R1_H2_R1
import Mathlib

namespace OMA.P_mo_369515_R1_H2_R1_H1

open Finset Polynomial
open OMA.S_mo_369515 (M)

noncomputable section

private abbrev QPoly := Polynomial ℚ

private def factors (p : QPoly) : Finset QPoly :=
  (UniqueFactorizationMonoid.normalizedFactors p).toFinset

private def entry (d i j : ℕ) : ℚ :=
  Nat.choose i j + if i ≤ j then Nat.choose (d - i) (j - i) else 0

private def block (d : ℕ) (sign : ℚ) : Matrix (Fin ((d + 1) / 2)) (Fin ((d + 1) / 2)) ℚ :=
  fun i j => entry d i j + sign * entry d i (d - j)

private def dimension (i : ℕ) : ℕ := 2 * i + 5

private def baseRoot : Fin 4 → ℚ := ![0, 1, 3, 7]

private def baseAt (i : Fin 4) : QPoly := X - Polynomial.C (baseRoot i)

private def baseFactors : Finset QPoly := univ.image baseAt

private def layerFactors (k : ℕ) : Finset QPoly :=
  baseFactors ∪ (range k).biUnion (fun i =>
    factors (block (dimension i) 1).charpoly ∪ factors (block (dimension i) (-1)).charpoly)

private abbrev zeta (n : ℕ) := OMA.S_mo_369515.C n

private lemma fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> decide

private lemma one_ne_zero_fin2 : (1 : Fin 2) ≠ 0 := by decide

private lemma mul_choose_succ (a b : ℕ) :
    (a + 1) * Nat.choose a b = Nat.choose (a + 1) (b + 1) * (b + 1) := by
  by_cases h : b ≤ a
  · have hpos : 0 < Nat.factorial b * Nat.factorial (a - b) :=
      Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    apply Nat.mul_right_cancel hpos
    have h1 := Nat.choose_mul_factorial_mul_factorial h
    have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.add_le_add_right h 1)
    have hsub : (a + 1) - (b + 1) = a - b := by omega
    rw [hsub] at h2
    calc (a + 1) * Nat.choose a b * (Nat.factorial b * Nat.factorial (a - b))
        = (a + 1) * (Nat.choose a b * Nat.factorial b * Nat.factorial (a - b)) := by ring
      _ = (a + 1) * Nat.factorial a := by rw [h1]
      _ = Nat.factorial (a + 1) := by rw [Nat.factorial_succ]
      _ = Nat.choose (a + 1) (b + 1) * Nat.factorial (b + 1) * Nat.factorial (a - b) := h2.symm
      _ = Nat.choose (a + 1) (b + 1) * ((b + 1) * Nat.factorial b) * Nat.factorial (a - b) := by
            rw [Nat.factorial_succ]
      _ = Nat.choose (a + 1) (b + 1) * (b + 1) * (Nat.factorial b * Nat.factorial (a - b)) := by
            ring
  · have h1 : a < b := by omega
    have h2 : a + 1 < b + 1 := by omega
    rw [Nat.choose_eq_zero_of_lt h1, Nat.choose_eq_zero_of_lt h2]
    simp

/-! ### Model matrices `U d`, `L d`, `A d` -/

private def U (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ :=
  fun i j => if i.val ≤ j.val then (Nat.choose (d - i.val) (j.val - i.val) : ℚ) else 0

private def L (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ :=
  fun i j => (Nat.choose i.val j.val : ℚ)

private def A (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ :=
  fun i j => entry d i.val j.val

private lemma U_add_L (d : ℕ) : U d + L d = A d := by
  ext i j
  simp [U, L, A, entry, add_comm]

private lemma choose_sub_eq_ite_nat {d i j : ℕ} (hi : i ≤ d) (hj : j ≤ d) :
    (if i ≤ j then Nat.choose (d - i) (j - i) else 0) = Nat.choose (d - i) (d - j) := by
  split_ifs with h
  · have h1 : d - j ≤ d - i := Nat.sub_le_sub_left h d
    have h2 : d - i - (d - j) = j - i := by omega
    rw [← Nat.choose_symm h1, h2]
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm

private lemma U_apply_eq (d : ℕ) (i j : Fin (d + 1)) :
    U d i j = (Nat.choose (d - i.val) (d - j.val) : ℚ) := by
  have h := congrArg (fun n : ℕ => (n : ℚ))
    (choose_sub_eq_ite_nat (Nat.lt_succ_iff.mp i.isLt) (Nat.lt_succ_iff.mp j.isLt))
  simpa [U, apply_ite Nat.cast] using h

private lemma entry_eq_choose_add {d i j : ℕ} (hi : i ≤ d) (hj : j ≤ d) :
    entry d i j = (Nat.choose i j : ℚ) + (Nat.choose (d - i) (d - j) : ℚ) := by
  simp only [entry, choose_sub_eq_ite_nat hi hj]

private lemma entry_rev {d i j : ℕ} (hi : i ≤ d) (hj : j ≤ d) :
    entry d (d - i) (d - j) = entry d i j := by
  rw [entry_eq_choose_add (Nat.sub_le d i) (Nat.sub_le d j),
    entry_eq_choose_add hi hj, Nat.sub_sub_self hi, Nat.sub_sub_self hj, add_comm]

/-! ### Kronecker product and characteristic polynomial helpers -/

private def kron {α β γ δ : Type} (A : Matrix α β ℚ) (B : Matrix γ δ ℚ) :
    Matrix (α × γ) (β × δ) ℚ :=
  fun p q => A p.1 q.1 * B p.2 q.2

private lemma kron_mul {α β ε γ δ ζ : Type} [Fintype β] [Fintype δ]
    (A₁ : Matrix α β ℚ) (A₂ : Matrix β ε ℚ) (B₁ : Matrix γ δ ℚ) (B₂ : Matrix δ ζ ℚ) :
    kron A₁ B₁ * kron A₂ B₂ = kron (A₁ * A₂) (B₁ * B₂) := by
  ext ⟨a, c⟩ ⟨e, z⟩
  simp only [Matrix.mul_apply, kron, Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => by ring

private lemma kron_one {α γ : Type} [DecidableEq α] [DecidableEq γ] :
    kron (1 : Matrix α α ℚ) (1 : Matrix γ γ ℚ) = 1 := by
  ext ⟨a, c⟩ ⟨b, d⟩
  simp only [kron, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : a = b <;> by_cases h2 : c = d <;> simp [h1, h2]

private lemma charpoly_fromBlocks_zero {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (M₁ : Matrix α α ℚ) (M₂ : Matrix β β ℚ) :
    (Matrix.fromBlocks M₁ 0 0 M₂).charpoly = M₁.charpoly * M₂.charpoly := by
  unfold Matrix.charpoly
  have hcm : (Matrix.fromBlocks M₁ 0 0 M₂).charmatrix =
      Matrix.fromBlocks M₁.charmatrix 0 0 M₂.charmatrix := by
    ext (i | i) (j | j) <;>
      simp [Matrix.charmatrix, Matrix.scalar_apply, Matrix.diagonal_apply]
  rw [hcm, Matrix.det_fromBlocks_zero₂₁]

private lemma charpoly_sim {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (hcard : Fintype.card α = Fintype.card β)
    (P : Matrix α β ℚ) (Q : Matrix β α ℚ) (X : Matrix α α ℚ)
    (hPQ : P * Q = 1) :
    (Q * X * P).charpoly = X.charpoly := by
  let e : α ≃ β := Fintype.equivOfCardEq hcard
  let P' : Matrix β β ℚ := Matrix.reindex e (Equiv.refl β) P
  let Q' : Matrix β β ℚ := Matrix.reindex (Equiv.refl β) e Q
  let X' : Matrix β β ℚ := Matrix.reindex e e X
  have h1 : Q * X * P = Q' * X' * P' := by
    ext b₁ b₂
    simp only [Matrix.mul_apply, P', Q', X', Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.refl_symm, Equiv.coe_refl, id_eq]
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    simp only [Equiv.symm_apply_apply]
    congr 1
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun a₂ _ => ?_
    simp only [Equiv.symm_apply_apply]
  have h2 : P' * Q' = 1 := by
    ext b₁ b₂
    simp only [Matrix.mul_apply, P', Q', Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.refl_symm, Equiv.coe_refl, id_eq, Matrix.one_apply]
    have h := congrFun (congrFun hPQ (e.symm b₁)) (e.symm b₂)
    simp only [Matrix.mul_apply, Matrix.one_apply] at h
    rw [h]
    simp [e.symm.injective.eq_iff]
  rw [h1, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, h2, Matrix.one_mul,
    Matrix.charpoly_reindex]

/-! ### Recursive model decomposition `HasModel` -/

private inductive HasModel :
    ∀ {α : Type} [Fintype α] [DecidableEq α],
      Matrix α α ℚ → Matrix α α ℚ → List ℕ → Prop
  | single (d : ℕ) : HasModel (U d) (L d) [d]
  | sum {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
      {X₁ Y₁ : Matrix α α ℚ} {X₂ Y₂ : Matrix β β ℚ} {ds₁ ds₂ : List ℕ} :
      HasModel X₁ Y₁ ds₁ → HasModel X₂ Y₂ ds₂ →
      HasModel (Matrix.fromBlocks X₁ 0 0 X₂) (Matrix.fromBlocks Y₁ 0 0 Y₂) (ds₁ ++ ds₂)
  | reindex {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
      {X Y : Matrix α α ℚ} {ds : List ℕ} (e : α ≃ β) :
      HasModel (Matrix.reindex e e X) (Matrix.reindex e e Y) ds → HasModel X Y ds
  | sim {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
      {X Y : Matrix α α ℚ} {X' Y' : Matrix β β ℚ} {ds : List ℕ}
      (hcard : Fintype.card α = Fintype.card β)
      (P : Matrix α β ℚ) (Q : Matrix β α ℚ) :
      P * Q = 1 → Q * P = 1 →
      Q * X * P = X' →
      Q * Y * P = Y' →
      HasModel X' Y' ds → HasModel X Y ds

private lemma HasModel_charpoly {α : Type} [Fintype α] [DecidableEq α]
    {X Y : Matrix α α ℚ} {ds : List ℕ} (h : HasModel X Y ds) :
    (X + Y).charpoly = (ds.map (fun d => (A d).charpoly)).prod := by
  induction h with
  | single d =>
    simp [U_add_L]
  | sum _ _ ih₁ ih₂ =>
    rw [Matrix.fromBlocks_add, zero_add, zero_add, charpoly_fromBlocks_zero, ih₁, ih₂,
      List.map_append, List.prod_append]
  | @reindex _ _ _ _ _ _ X₀ Y₀ _ e _ ih =>
    rw [← Matrix.charpoly_reindex e (X₀ + Y₀)]
    have hadd : Matrix.reindex e e (X₀ + Y₀) = Matrix.reindex e e X₀ + Matrix.reindex e e Y₀ := by
      ext i j; simp
    rw [hadd, ih]
  | @sim _ _ _ _ _ _ X₀ Y₀ _ _ _ hcard P Q hPQ _ hX hY _ ih =>
    rw [← charpoly_sim hcard P Q (X₀ + Y₀) hPQ]
    have hadd : Q * (X₀ + Y₀) * P = Q * X₀ * P + Q * Y₀ * P := by
      rw [Matrix.mul_add, Matrix.add_mul]
    rw [hadd, hX, hY, ih]

/-! ### Clebsch-Gordan step for `J2` and `U d`, `L d` -/

private def J2 : Matrix (Fin 2) (Fin 2) ℚ :=
  fun a b => if a ≤ b then 1 else 0

private def stepList (ds : List ℕ) : List ℕ :=
  ds.flatMap fun d =>
    match d with
    | 0 => [1]
    | m + 1 => [m + 2, m]

private lemma stepList_append (ds₁ ds₂ : List ℕ) :
    stepList (ds₁ ++ ds₂) = stepList ds₁ ++ stepList ds₂ := by
  simp [stepList, List.flatMap_append]

private lemma HasModel_kron_zero :
    HasModel (kron J2 (U 0)) (kron J2.transpose (L 0)) [1] := by
  let e0 : Fin 2 × Fin 1 ≃ Fin 2 :=
    { toFun := fun p => p.1
      invFun := fun a => (a, 0)
      left_inv := fun ⟨a, b⟩ => by fin_cases b; rfl
      right_inv := fun _ => rfl }
  apply HasModel.reindex e0
  have hU : Matrix.reindex e0 e0 (kron J2 (U 0)) = U 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e0, kron, J2, U]
  have hL : Matrix.reindex e0 e0 (kron J2.transpose (L 0)) = L 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e0, kron, J2, L]
  rw [hU, hL]
  exact HasModel.single 1

private def cgP (m : ℕ) : Matrix (Fin 2 × Fin (m + 2)) (Fin (m + 3) ⊕ Fin (m + 1)) ℚ
  | ⟨a, i⟩, Sum.inl j =>
      if a = 0 then (if i.val = j.val then 1 else 0)
      else (if i.val + 1 = j.val then 1 else 0)
  | ⟨a, i⟩, Sum.inr j =>
      if a = 0 then (if i.val = j.val + 1 then -((j.val + 1 : ℕ) : ℚ) else 0)
      else (if i.val = j.val then ((m + 1 - j.val : ℕ) : ℚ) else 0)

private def cgQ (m : ℕ) : Matrix (Fin (m + 3) ⊕ Fin (m + 1)) (Fin 2 × Fin (m + 2)) ℚ
  | Sum.inl j, ⟨a, i⟩ =>
      if a = 0 then (if i.val = j.val then ((m + 2 - j.val : ℕ) : ℚ) / ((m + 2 : ℕ) : ℚ) else 0)
      else (if i.val + 1 = j.val then ((j.val : ℕ) : ℚ) / ((m + 2 : ℕ) : ℚ) else 0)
  | Sum.inr j, ⟨a, i⟩ =>
      if a = 0 then (if i.val = j.val + 1 then -(1 : ℚ) / ((m + 2 : ℕ) : ℚ) else 0)
      else (if i.val = j.val then (1 : ℚ) / ((m + 2 : ℕ) : ℚ) else 0)

private lemma cgP_mul_cgQ (m : ℕ) : cgP m * cgQ m = 1 := by
  have hD : ((m + 2 : ℕ) : ℚ) ≠ 0 := by positivity
  ext ⟨a, i⟩ ⟨b, k⟩
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl
  · -- (0, i) and (0, k)
    have s1 : ∑ j : Fin (m + 3), cgP m (0, i) (Sum.inl j) * cgQ m (Sum.inl j) (0, k) =
        if i = k then ((m + 2 - i.val : ℕ) : ℚ) / ((m + 2 : ℕ) : ℚ) else 0 := by
      rw [Finset.sum_eq_single ⟨i.val, by omega⟩]
      · simp only [cgP, cgQ, ↓reduceIte, one_mul]
        by_cases h : i = k
        · subst h; simp
        · have hne : k.val ≠ i.val := fun hv => h (Fin.ext hv.symm)
          simp [h, hne]
      · intro j _ hj
        have hne : i.val ≠ j.val := fun hv => hj (Fin.ext (by dsimp; omega))
        simp [cgP, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have s2 : ∑ j : Fin (m + 1), cgP m (0, i) (Sum.inr j) * cgQ m (Sum.inr j) (0, k) =
        if i = k then ((i.val : ℕ) : ℚ) / ((m + 2 : ℕ) : ℚ) else 0 := by
      by_cases hi0 : i.val = 0
      · have hzero : ∀ j : Fin (m + 1), cgP m (0, i) (Sum.inr j) * cgQ m (Sum.inr j) (0, k) = 0 := by
          intro j; simp [cgP, hi0]
        rw [Finset.sum_eq_zero (fun j _ => hzero j)]
        simp [hi0]
      · rw [Finset.sum_eq_single ⟨i.val - 1, by omega⟩]
        · have hsub : i.val - 1 + 1 = i.val := by omega
          simp only [cgP, cgQ, ↓reduceIte, hsub]
          by_cases h : i = k
          · subst h; simp; ring
          · have hne : k.val ≠ i.val := fun hv => h (Fin.ext hv.symm)
            simp [h, hne]
        · intro j _ hj
          have hne : i.val ≠ j.val + 1 := fun hv => hj (Fin.ext (by dsimp; omega))
          simp [cgP, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
    rw [s1, s2]
    by_cases h : i = k
    · subst h
      simp only [↓reduceIte]
      have hcast : ((m + 2 - i.val : ℕ) : ℚ) + ((i.val : ℕ) : ℚ) = ((m + 2 : ℕ) : ℚ) := by
        exact_mod_cast Nat.sub_add_cancel (by omega : i.val ≤ m + 2)
      field_simp [hD]
      linarith
    · simp [h]
  · -- (0, i) and (1, k)
    have s1 : ∑ j : Fin (m + 3), cgP m (0, i) (Sum.inl j) * cgQ m (Sum.inl j) (1, k) =
        if k.val + 1 = i.val then ((i.val : ℕ) : ℚ) / ((m + 2 : ℕ) : ℚ) else 0 := by
      rw [Finset.sum_eq_single ⟨i.val, by omega⟩]
      · simp [cgP, cgQ]
      · intro j _ hj
        have hne : i.val ≠ j.val := fun hv => hj (Fin.ext (by dsimp; omega))
        simp [cgP, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have s2 : ∑ j : Fin (m + 1), cgP m (0, i) (Sum.inr j) * cgQ m (Sum.inr j) (1, k) =
        if k.val + 1 = i.val then -((i.val : ℕ) : ℚ) / ((m + 2 : ℕ) : ℚ) else 0 := by
      by_cases hi0 : i.val = 0
      · rw [Finset.sum_eq_zero]
        · have : ¬ k.val + 1 = i.val := by omega
          simp [this]
        · intro j _; simp [cgP, hi0]
      · rw [Finset.sum_eq_single ⟨i.val - 1, by omega⟩]
        · have hsub : i.val - 1 + 1 = i.val := by omega
          simp only [cgP, cgQ, ↓reduceIte, one_ne_zero_fin2, hsub]
          by_cases h : k.val + 1 = i.val
          · have hk : k.val = i.val - 1 := by omega
            rw [if_pos h, if_pos hk]; ring
          · have hk : k.val ≠ i.val - 1 := by omega
            simp [h, hk]
        · intro j _ hj
          have hne : i.val ≠ j.val + 1 := fun hv => hj (Fin.ext (by dsimp; omega))
          simp [cgP, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
    rw [s1, s2]
    have h01 : ((0 : Fin 2), i) ≠ (1, k) := by simp
    simp only [h01, ↓reduceIte]
    split_ifs <;> ring
  · -- (1, i) and (0, k)
    have s1 : ∑ j : Fin (m + 3), cgP m (1, i) (Sum.inl j) * cgQ m (Sum.inl j) (0, k) =
        if k.val = i.val + 1 then ((m + 1 - i.val : ℕ) : ℚ) / ((m + 2 : ℕ) : ℚ) else 0 := by
      rw [Finset.sum_eq_single ⟨i.val + 1, by omega⟩]
      · have hsub : m + 2 - (i.val + 1) = m + 1 - i.val := by omega
        simp [cgP, cgQ, hsub]
      · intro j _ hj
        have hne : i.val + 1 ≠ j.val := fun hv => hj (Fin.ext (by dsimp; omega))
        simp [cgP, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have s2 : ∑ j : Fin (m + 1), cgP m (1, i) (Sum.inr j) * cgQ m (Sum.inr j) (0, k) =
        if k.val = i.val + 1 then -((m + 1 - i.val : ℕ) : ℚ) / ((m + 2 : ℕ) : ℚ) else 0 := by
      by_cases hi : i.val < m + 1
      · rw [Finset.sum_eq_single ⟨i.val, hi⟩]
        · simp only [cgP, cgQ, ↓reduceIte, one_ne_zero_fin2]
          split_ifs <;> ring
        · intro j _ hj
          have hne : i.val ≠ j.val := fun hv => hj (Fin.ext (by dsimp; omega))
          simp [cgP, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_zero]
        · have : ¬ k.val = i.val + 1 := by omega
          simp [this]
        · intro j _
          have hne : i.val ≠ j.val := by omega
          simp [cgP, hne]
    rw [s1, s2]
    have h10 : ((1 : Fin 2), i) ≠ (0, k) := by simp
    simp only [h10, ↓reduceIte]
    split_ifs <;> ring
  · -- (1, i) and (1, k)
    have s1 : ∑ j : Fin (m + 3), cgP m (1, i) (Sum.inl j) * cgQ m (Sum.inl j) (1, k) =
        if i = k then ((i.val + 1 : ℕ) : ℚ) / ((m + 2 : ℕ) : ℚ) else 0 := by
      rw [Finset.sum_eq_single ⟨i.val + 1, by omega⟩]
      · simp only [cgP, cgQ, ↓reduceIte, one_ne_zero_fin2, one_mul]
        by_cases h : i = k
        · subst h; simp
        · have hne : k.val ≠ i.val := fun hv => h (Fin.ext hv.symm)
          simp [h, hne]
      · intro j _ hj
        have hne : i.val + 1 ≠ j.val := fun hv => hj (Fin.ext (by dsimp; omega))
        simp [cgP, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have s2 : ∑ j : Fin (m + 1), cgP m (1, i) (Sum.inr j) * cgQ m (Sum.inr j) (1, k) =
        if i = k then ((m + 1 - i.val : ℕ) : ℚ) / ((m + 2 : ℕ) : ℚ) else 0 := by
      by_cases hi : i.val < m + 1
      · rw [Finset.sum_eq_single ⟨i.val, hi⟩]
        · simp only [cgP, cgQ, ↓reduceIte, one_ne_zero_fin2]
          by_cases h : i = k
          · subst h; simp; ring
          · have hne : k.val ≠ i.val := fun hv => h (Fin.ext hv.symm)
            simp [h, hne]
        · intro j _ hj
          have hne : i.val ≠ j.val := fun hv => hj (Fin.ext (by dsimp; omega))
          simp [cgP, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hi_eq : i.val = m + 1 := by omega
        rw [Finset.sum_eq_zero]
        · simp [hi_eq]
        · intro j _
          have hne : i.val ≠ j.val := by omega
          simp [cgP, hne]
    rw [s1, s2]
    by_cases h : i = k
    · subst h
      simp only [↓reduceIte]
      have hcast : ((i.val + 1 : ℕ) : ℚ) + ((m + 1 - i.val : ℕ) : ℚ) = ((m + 2 : ℕ) : ℚ) := by
        exact_mod_cast (by omega : i.val + 1 + (m + 1 - i.val) = m + 2)
      field_simp [hD]
      linarith
    · simp [h]

private lemma cgQ_mul_cgP (m : ℕ) : cgQ m * cgP m = 1 := by
  have hD : ((m + 2 : ℕ) : ℚ) ≠ 0 := by positivity
  ext (j | j) (k | k)
  · -- inl j, inl k
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply]
    have s0 : ∑ i : Fin (m + 2), cgQ m (Sum.inl j) (0, i) * cgP m (0, i) (Sum.inl k) =
        if j = k then ((m + 2 - j.val : ℕ) : ℚ) / ((m + 2 : ℕ) : ℚ) else 0 := by
      by_cases hj : j.val < m + 2
      · rw [Finset.sum_eq_single ⟨j.val, hj⟩]
        · simp only [cgQ, cgP, ↓reduceIte]
          by_cases h : j = k
          · subst h; simp
          · have hne : j.val ≠ k.val := fun hv => h (Fin.ext hv)
            simp [h, hne]
        · intro i _ hi
          have hne : i.val ≠ j.val := fun hv => hi (Fin.ext (by dsimp; omega))
          simp [cgQ, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hjeq : j.val = m + 2 := by omega
        rw [Finset.sum_eq_zero]
        · simp [hjeq]
        · intro i _
          have hne : i.val ≠ j.val := by omega
          simp [cgQ, hne]
    have s1 : ∑ i : Fin (m + 2), cgQ m (Sum.inl j) (1, i) * cgP m (1, i) (Sum.inl k) =
        if j = k then ((j.val : ℕ) : ℚ) / ((m + 2 : ℕ) : ℚ) else 0 := by
      by_cases hj0 : j.val = 0
      · rw [Finset.sum_eq_zero]
        · simp [hj0]
        · intro i _; simp [cgQ, hj0]
      · rw [Finset.sum_eq_single ⟨j.val - 1, by omega⟩]
        · have hsub : j.val - 1 + 1 = j.val := by omega
          simp only [cgQ, cgP, ↓reduceIte, one_ne_zero_fin2, hsub]
          by_cases h : j = k
          · subst h; simp
          · have hne : j.val ≠ k.val := fun hv => h (Fin.ext hv)
            simp [h, hne]
        · intro i _ hi
          have hne : i.val + 1 ≠ j.val := fun hv => hi (Fin.ext (by dsimp; omega))
          simp [cgQ, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
    rw [s0, s1]
    by_cases h : j = k
    · subst h
      simp only [↓reduceIte]
      have hcast : ((m + 2 - j.val : ℕ) : ℚ) + ((j.val : ℕ) : ℚ) = ((m + 2 : ℕ) : ℚ) := by
        exact_mod_cast Nat.sub_add_cancel (by omega : j.val ≤ m + 2)
      field_simp [hD]
      linarith
    · simp [h]
  · -- inl j, inr k
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply]
    have s0 : ∑ i : Fin (m + 2), cgQ m (Sum.inl j) (0, i) * cgP m (0, i) (Sum.inr k) =
        if j.val = k.val + 1 then
          -(((m + 1 - k.val : ℕ) : ℚ) * ((k.val + 1 : ℕ) : ℚ)) / ((m + 2 : ℕ) : ℚ)
        else 0 := by
      rw [Finset.sum_eq_single ⟨k.val + 1, by omega⟩]
      · simp only [cgQ, cgP, ↓reduceIte]
        by_cases h : j.val = k.val + 1
        · have hsub : m + 2 - j.val = m + 1 - k.val := by omega
          rw [if_pos h, if_pos h.symm, hsub]; ring
        · rw [if_neg h, if_neg (Ne.symm h)]; ring
      · intro i _ hi
        have hne : i.val ≠ k.val + 1 := fun hv => hi (Fin.ext (by dsimp; omega))
        simp [cgP, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have s1 : ∑ i : Fin (m + 2), cgQ m (Sum.inl j) (1, i) * cgP m (1, i) (Sum.inr k) =
        if j.val = k.val + 1 then
          (((m + 1 - k.val : ℕ) : ℚ) * ((k.val + 1 : ℕ) : ℚ)) / ((m + 2 : ℕ) : ℚ)
        else 0 := by
      rw [Finset.sum_eq_single ⟨k.val, by omega⟩]
      · simp only [cgQ, cgP, ↓reduceIte, one_ne_zero_fin2]
        by_cases h : j.val = k.val + 1
        · rw [if_pos h, if_pos h.symm, h]; ring
        · rw [if_neg h, if_neg (Ne.symm h)]; ring
      · intro i _ hi
        have hne : i.val ≠ k.val := fun hv => hi (Fin.ext (by dsimp; omega))
        simp [cgP, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [s0, s1]
    simp only [reduceCtorEq, ↓reduceIte]
    split_ifs <;> ring
  · -- inr j, inl k
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply]
    have s0 : ∑ i : Fin (m + 2), cgQ m (Sum.inr j) (0, i) * cgP m (0, i) (Sum.inl k) =
        if k.val = j.val + 1 then -(1 : ℚ) / ((m + 2 : ℕ) : ℚ) else 0 := by
      rw [Finset.sum_eq_single ⟨j.val + 1, by omega⟩]
      · simp only [cgQ, cgP, ↓reduceIte]
        by_cases h : k.val = j.val + 1
        · rw [if_pos h, if_pos h.symm]; ring
        · rw [if_neg h, if_neg (Ne.symm h)]; ring
      · intro i _ hi
        have hne : i.val ≠ j.val + 1 := fun hv => hi (Fin.ext (by dsimp; omega))
        simp [cgQ, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have s1 : ∑ i : Fin (m + 2), cgQ m (Sum.inr j) (1, i) * cgP m (1, i) (Sum.inl k) =
        if k.val = j.val + 1 then (1 : ℚ) / ((m + 2 : ℕ) : ℚ) else 0 := by
      rw [Finset.sum_eq_single ⟨j.val, by omega⟩]
      · simp only [cgQ, cgP, ↓reduceIte, one_ne_zero_fin2]
        by_cases h : k.val = j.val + 1
        · rw [if_pos h, if_pos h.symm]; ring
        · rw [if_neg h, if_neg (Ne.symm h)]; ring
      · intro i _ hi
        have hne : i.val ≠ j.val := fun hv => hi (Fin.ext (by dsimp; omega))
        simp [cgQ, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [s0, s1]
    simp only [reduceCtorEq, ↓reduceIte]
    split_ifs <;> ring
  · -- inr j, inr k
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply]
    have s0 : ∑ i : Fin (m + 2), cgQ m (Sum.inr j) (0, i) * cgP m (0, i) (Sum.inr k) =
        if j = k then ((j.val + 1 : ℕ) : ℚ) / ((m + 2 : ℕ) : ℚ) else 0 := by
      rw [Finset.sum_eq_single ⟨j.val + 1, by omega⟩]
      · simp only [cgQ, cgP, ↓reduceIte]
        by_cases h : j = k
        · subst h; simp only [↓reduceIte]; ring
        · have hne : j.val ≠ k.val := fun hv => h (Fin.ext hv)
          simp [h, hne]
      · intro i _ hi
        have hne : i.val ≠ j.val + 1 := fun hv => hi (Fin.ext (by dsimp; omega))
        simp [cgQ, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have s1 : ∑ i : Fin (m + 2), cgQ m (Sum.inr j) (1, i) * cgP m (1, i) (Sum.inr k) =
        if j = k then ((m + 1 - j.val : ℕ) : ℚ) / ((m + 2 : ℕ) : ℚ) else 0 := by
      rw [Finset.sum_eq_single ⟨j.val, by omega⟩]
      · simp only [cgQ, cgP, ↓reduceIte, one_ne_zero_fin2]
        by_cases h : j = k
        · subst h; simp only [↓reduceIte]; ring
        · have hne : j.val ≠ k.val := fun hv => h (Fin.ext hv)
          simp [h, hne]
      · intro i _ hi
        have hne : i.val ≠ j.val := fun hv => hi (Fin.ext (by dsimp; omega))
        simp [cgQ, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [s0, s1]
    by_cases h : j = k
    · subst h
      simp only [↓reduceIte]
      have hcast : ((j.val + 1 : ℕ) : ℚ) + ((m + 1 - j.val : ℕ) : ℚ) = ((m + 2 : ℕ) : ℚ) := by
        exact_mod_cast (by omega : j.val + 1 + (m + 1 - j.val) = m + 2)
      field_simp [hD]
      linarith
    · simp [h]

private lemma choose_mul_succ_eq (a b : ℕ) :
    ((b + 1 : ℕ) : ℚ) * (Nat.choose a (b + 1) : ℚ) =
      ((a : ℚ) - (b : ℚ)) * (Nat.choose a b : ℚ) := by
  by_cases h : b ≤ a
  · have hnat : Nat.choose a (b + 1) * (b + 1) = Nat.choose a b * (a - b) := by
      have h1 := Nat.choose_succ_right_eq a b
      linarith
    have hq : (Nat.choose a (b + 1) : ℚ) * ((b + 1 : ℕ) : ℚ) =
        (Nat.choose a b : ℚ) * ((a - b : ℕ) : ℚ) := by exact_mod_cast hnat
    rw [Nat.cast_sub h] at hq
    linarith
  · have h1 : a < b := by omega
    have h2 : a < b + 1 := by omega
    rw [Nat.choose_eq_zero_of_lt h1, Nat.choose_eq_zero_of_lt h2]
    simp

private lemma cg_intertwine_U (m : ℕ) :
    kron J2 (U (m + 1)) * cgP m =
      cgP m * Matrix.fromBlocks (U (m + 2)) 0 0 (U m) := by
  ext ⟨a, i⟩ (j | j)
  · -- col inl j
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.mul_apply,
      Fintype.sum_sum_type]
    have r2 : ∑ k : Fin (m + 1), cgP m (a, i) (Sum.inr k) *
        Matrix.fromBlocks (U (m + 2)) 0 0 (U m) (Sum.inr k) (Sum.inl j) = 0 := by
      simp
    rw [r2, add_zero]
    simp only [Matrix.fromBlocks_apply₁₁]
    rcases fin2_cases a with rfl | rfl
    · -- row (0, i), col inl j
      have rhs : ∑ k : Fin (m + 3), cgP m (0, i) (Sum.inl k) * U (m + 2) k j =
          U (m + 2) ⟨i.val, by omega⟩ j := by
        rw [Finset.sum_eq_single ⟨i.val, by omega⟩]
        · simp [cgP]
        · intro k _ hk
          have hne : i.val ≠ k.val := fun hv => hk (Fin.ext (by dsimp; omega))
          simp [cgP, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [rhs]
      have l0 : ∑ k : Fin (m + 2), kron J2 (U (m + 1)) (0, i) (0, k) * cgP m (0, k) (Sum.inl j) =
          if hj : j.val < m + 2 then U (m + 1) i ⟨j.val, hj⟩ else 0 := by
        split_ifs with hj
        · rw [Finset.sum_eq_single ⟨j.val, hj⟩]
          · simp [kron, J2, cgP]
          · intro k _ hk
            have hne : k.val ≠ j.val := fun hv => hk (Fin.ext (by dsimp; omega))
            simp [cgP, hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_zero]
          intro k _
          have hne : k.val ≠ j.val := by omega
          simp [cgP, hne]
      have l1 : ∑ k : Fin (m + 2), kron J2 (U (m + 1)) (0, i) (1, k) * cgP m (1, k) (Sum.inl j) =
          if hj : 0 < j.val then U (m + 1) i ⟨j.val - 1, by omega⟩ else 0 := by
        split_ifs with hj
        · rw [Finset.sum_eq_single ⟨j.val - 1, by omega⟩]
          · have hsub : j.val - 1 + 1 = j.val := by omega
            simp [kron, J2, cgP, hsub]
          · intro k _ hk
            have hne : k.val + 1 ≠ j.val := fun hv => hk (Fin.ext (by dsimp; omega))
            simp [cgP, hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_zero]
          intro k _
          have hne : k.val + 1 ≠ j.val := by omega
          simp [cgP, hne]
      rw [l0, l1, U_apply_eq]
      by_cases hj0 : j.val = 0
      · have hlt : j.val < m + 2 := by omega
        have hnot : ¬ 0 < j.val := by omega
        rw [dif_pos hlt, dif_neg hnot, add_zero, U_apply_eq]
        dsimp only
        rw [hj0, Nat.sub_zero, Nat.sub_zero]
        by_cases hi0 : i.val = 0
        · simp [hi0]
        · have h1 : m + 1 - i.val < m + 1 := by omega
          have h2 : m + 2 - i.val < m + 2 := by omega
          rw [Nat.choose_eq_zero_of_lt h1, Nat.choose_eq_zero_of_lt h2]
      · by_cases hjm : j.val = m + 2
        · have hnot : ¬ j.val < m + 2 := by omega
          have hpos : 0 < j.val := by omega
          rw [dif_neg hnot, dif_pos hpos, zero_add, U_apply_eq]
          simp [hjm]
        · have hlt : j.val < m + 2 := by omega
          have hpos : 0 < j.val := by omega
          simp only [hlt, hpos, ↓reduceDIte, U_apply_eq]
          have h1 : m + 2 - i.val = (m + 1 - i.val) + 1 := by omega
          have h2 : m + 2 - j.val = (m + 1 - j.val) + 1 := by omega
          have h3 : m + 1 - (j.val - 1) = (m + 1 - j.val) + 1 := by omega
          rw [h1, h2, h3, Nat.choose_succ_succ]
          push_cast; ring
    · -- row (1, i), col inl j
      have rhs : ∑ k : Fin (m + 3), cgP m (1, i) (Sum.inl k) * U (m + 2) k j =
          U (m + 2) ⟨i.val + 1, by omega⟩ j := by
        rw [Finset.sum_eq_single ⟨i.val + 1, by omega⟩]
        · simp [cgP]
        · intro k _ hk
          have hne : i.val + 1 ≠ k.val := fun hv => hk (Fin.ext (by dsimp; omega))
          simp [cgP, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [rhs]
      have l0 : ∑ k : Fin (m + 2), kron J2 (U (m + 1)) (1, i) (0, k) * cgP m (0, k) (Sum.inl j) = 0 := by
        rw [Finset.sum_eq_zero]
        intro k _
        simp [kron, J2]
      have l1 : ∑ k : Fin (m + 2), kron J2 (U (m + 1)) (1, i) (1, k) * cgP m (1, k) (Sum.inl j) =
          if hj : 0 < j.val then U (m + 1) i ⟨j.val - 1, by omega⟩ else 0 := by
        split_ifs with hj
        · rw [Finset.sum_eq_single ⟨j.val - 1, by omega⟩]
          · have hsub : j.val - 1 + 1 = j.val := by omega
            simp [kron, J2, cgP, hsub]
          · intro k _ hk
            have hne : k.val + 1 ≠ j.val := fun hv => hk (Fin.ext (by dsimp; omega))
            simp [cgP, hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_zero]
          intro k _
          have hne : k.val + 1 ≠ j.val := by omega
          simp [cgP, hne]
      rw [l0, zero_add, l1, U_apply_eq]
      split_ifs with hj
      · rw [U_apply_eq]
        have h1 : m + 2 - (i.val + 1) = m + 1 - i.val := by omega
        have h2 : m + 2 - j.val = m + 1 - (j.val - 1) := by omega
        rw [h1, h2]
      · have hj0 : j.val = 0 := by omega
        have hlt : m + 2 - (i.val + 1) < m + 2 - j.val := by omega
        rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]
  · -- col inr j
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.mul_apply,
      Fintype.sum_sum_type]
    have r1 : ∑ k : Fin (m + 3), cgP m (a, i) (Sum.inl k) *
        Matrix.fromBlocks (U (m + 2)) 0 0 (U m) (Sum.inl k) (Sum.inr j) = 0 := by
      simp
    rw [r1, zero_add]
    simp only [Matrix.fromBlocks_apply₂₂]
    rcases fin2_cases a with rfl | rfl
    · -- row (0, i), col inr j
      have l0 : ∑ k : Fin (m + 2), kron J2 (U (m + 1)) (0, i) (0, k) * cgP m (0, k) (Sum.inr j) =
          -((j.val + 1 : ℕ) : ℚ) * U (m + 1) i ⟨j.val + 1, by omega⟩ := by
        rw [Finset.sum_eq_single ⟨j.val + 1, by omega⟩]
        · simp [kron, J2, cgP]; ring
        · intro k _ hk
          have hne : k.val ≠ j.val + 1 := fun hv => hk (Fin.ext (by dsimp; omega))
          simp [cgP, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have l1 : ∑ k : Fin (m + 2), kron J2 (U (m + 1)) (0, i) (1, k) * cgP m (1, k) (Sum.inr j) =
          ((m + 1 - j.val : ℕ) : ℚ) * U (m + 1) i ⟨j.val, by omega⟩ := by
        rw [Finset.sum_eq_single ⟨j.val, by omega⟩]
        · simp [kron, J2, cgP]; ring
        · intro k _ hk
          have hne : k.val ≠ j.val := fun hv => hk (Fin.ext (by dsimp; omega))
          simp [cgP, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have rhs : ∑ k : Fin (m + 1), cgP m (0, i) (Sum.inr k) * U m k j =
          if hi : 0 < i.val then -((i.val : ℕ) : ℚ) * U m ⟨i.val - 1, by omega⟩ j else 0 := by
        split_ifs with hi
        · rw [Finset.sum_eq_single ⟨i.val - 1, by omega⟩]
          · have hsub : i.val - 1 + 1 = i.val := by omega
            simp [cgP, hsub]
          · intro k _ hk
            have hne : i.val ≠ k.val + 1 := fun hv => hk (Fin.ext (by dsimp; omega))
            simp [cgP, hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_zero]
          intro k _
          have hne : i.val ≠ k.val + 1 := by omega
          simp [cgP, hne]
      rw [l0, l1, rhs, U_apply_eq, U_apply_eq]
      have h1 : m + 1 - (j.val + 1) = m - j.val := by omega
      have h2 : m + 1 - j.val = (m - j.val) + 1 := by omega
      rw [h1, h2, choose_mul_succ_eq (m + 1 - i.val) (m - j.val)]
      have hsub1 : ((m + 1 - i.val : ℕ) : ℚ) = (m : ℚ) + 1 - (i.val : ℚ) := by
        rw [Nat.cast_sub (by omega : i.val ≤ m + 1)]; push_cast; ring
      have hsub2 : ((m - j.val : ℕ) : ℚ) = (m : ℚ) - (j.val : ℚ) := by
        rw [Nat.cast_sub (by omega : j.val ≤ m)]
      split_ifs with hi
      · rw [U_apply_eq]
        have h3 : m - (i.val - 1) = m + 1 - i.val := by omega
        rw [h3, hsub1, hsub2]
        push_cast; ring
      · have hi0 : i.val = 0 := by omega
        rw [hsub1, hsub2, hi0]
        push_cast; ring
    · -- row (1, i), col inr j
      have l0 : ∑ k : Fin (m + 2), kron J2 (U (m + 1)) (1, i) (0, k) * cgP m (0, k) (Sum.inr j) = 0 := by
        rw [Finset.sum_eq_zero]
        intro k _
        simp [kron, J2]
      have l1 : ∑ k : Fin (m + 2), kron J2 (U (m + 1)) (1, i) (1, k) * cgP m (1, k) (Sum.inr j) =
          ((m + 1 - j.val : ℕ) : ℚ) * U (m + 1) i ⟨j.val, by omega⟩ := by
        rw [Finset.sum_eq_single ⟨j.val, by omega⟩]
        · simp [kron, J2, cgP]; ring
        · intro k _ hk
          have hne : k.val ≠ j.val := fun hv => hk (Fin.ext (by dsimp; omega))
          simp [cgP, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have rhs : ∑ k : Fin (m + 1), cgP m (1, i) (Sum.inr k) * U m k j =
          if hi : i.val < m + 1 then ((m + 1 - i.val : ℕ) : ℚ) * U m ⟨i.val, hi⟩ j else 0 := by
        split_ifs with hi
        · rw [Finset.sum_eq_single ⟨i.val, hi⟩]
          · simp [cgP]
          · intro k _ hk
            have hne : i.val ≠ k.val := fun hv => hk (Fin.ext (by dsimp; omega))
            simp [cgP, hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_zero]
          intro k _
          have hne : i.val ≠ k.val := by omega
          simp [cgP, hne]
      rw [l0, zero_add, l1, rhs, U_apply_eq]
      split_ifs with hi
      · rw [U_apply_eq]
        have h1 : m + 1 - i.val = (m - i.val) + 1 := by omega
        have h2 : m + 1 - j.val = (m - j.val) + 1 := by omega
        rw [h1, h2]
        have hnat := mul_choose_succ (m - i.val) (m - j.val)
        have hq : (((m - i.val) + 1 : ℕ) : ℚ) * (Nat.choose (m - i.val) (m - j.val) : ℚ) =
            (Nat.choose ((m - i.val) + 1) ((m - j.val) + 1) : ℚ) * (((m - j.val) + 1 : ℕ) : ℚ) := by
          exact_mod_cast hnat
        linarith
      · have hlt : m + 1 - i.val < m + 1 - j.val := by omega
        rw [Nat.choose_eq_zero_of_lt hlt]
        simp

private lemma cg_intertwine_L (m : ℕ) :
    kron J2.transpose (L (m + 1)) * cgP m =
      cgP m * Matrix.fromBlocks (L (m + 2)) 0 0 (L m) := by
  ext ⟨a, i⟩ (j | j)
  · -- col inl j
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.mul_apply,
      Fintype.sum_sum_type]
    have r2 : ∑ k : Fin (m + 1), cgP m (a, i) (Sum.inr k) *
        Matrix.fromBlocks (L (m + 2)) 0 0 (L m) (Sum.inr k) (Sum.inl j) = 0 := by
      simp
    rw [r2, add_zero]
    simp only [Matrix.fromBlocks_apply₁₁]
    rcases fin2_cases a with rfl | rfl
    · -- row (0, i), col inl j
      have rhs : ∑ k : Fin (m + 3), cgP m (0, i) (Sum.inl k) * L (m + 2) k j =
          L (m + 2) ⟨i.val, by omega⟩ j := by
        rw [Finset.sum_eq_single ⟨i.val, by omega⟩]
        · simp [cgP]
        · intro k _ hk
          have hne : i.val ≠ k.val := fun hv => hk (Fin.ext (by dsimp; omega))
          simp [cgP, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have l0 : ∑ k : Fin (m + 2), kron J2.transpose (L (m + 1)) (0, i) (0, k) *
          cgP m (0, k) (Sum.inl j) =
          if hj : j.val < m + 2 then L (m + 1) i ⟨j.val, hj⟩ else 0 := by
        split_ifs with hj
        · rw [Finset.sum_eq_single ⟨j.val, hj⟩]
          · simp [kron, J2, cgP]
          · intro k _ hk
            have hne : k.val ≠ j.val := fun hv => hk (Fin.ext (by dsimp; omega))
            simp [cgP, hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_zero]
          intro k _
          have hne : k.val ≠ j.val := by omega
          simp [cgP, hne]
      have l1 : ∑ k : Fin (m + 2), kron J2.transpose (L (m + 1)) (0, i) (1, k) *
          cgP m (1, k) (Sum.inl j) = 0 := by
        rw [Finset.sum_eq_zero]
        intro k _
        simp [kron, J2]
      rw [rhs, l0, l1, add_zero]
      split_ifs with hj
      · simp [L]
      · simp only [L]
        have hlt : i.val < j.val := by omega
        rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]
    · -- row (1, i), col inl j
      have rhs : ∑ k : Fin (m + 3), cgP m (1, i) (Sum.inl k) * L (m + 2) k j =
          L (m + 2) ⟨i.val + 1, by omega⟩ j := by
        rw [Finset.sum_eq_single ⟨i.val + 1, by omega⟩]
        · simp [cgP]
        · intro k _ hk
          have hne : i.val + 1 ≠ k.val := fun hv => hk (Fin.ext (by dsimp; omega))
          simp [cgP, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have l0 : ∑ k : Fin (m + 2), kron J2.transpose (L (m + 1)) (1, i) (0, k) *
          cgP m (0, k) (Sum.inl j) =
          if hj : j.val < m + 2 then L (m + 1) i ⟨j.val, hj⟩ else 0 := by
        split_ifs with hj
        · rw [Finset.sum_eq_single ⟨j.val, hj⟩]
          · simp [kron, J2, cgP]
          · intro k _ hk
            have hne : k.val ≠ j.val := fun hv => hk (Fin.ext (by dsimp; omega))
            simp [cgP, hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_zero]
          intro k _
          have hne : k.val ≠ j.val := by omega
          simp [cgP, hne]
      have l1 : ∑ k : Fin (m + 2), kron J2.transpose (L (m + 1)) (1, i) (1, k) *
          cgP m (1, k) (Sum.inl j) =
          if hj : 0 < j.val then L (m + 1) i ⟨j.val - 1, by omega⟩ else 0 := by
        split_ifs with hj
        · rw [Finset.sum_eq_single ⟨j.val - 1, by omega⟩]
          · have hsub : j.val - 1 + 1 = j.val := by omega
            simp [kron, J2, cgP, hsub]
          · intro k _ hk
            have hne : k.val + 1 ≠ j.val := fun hv => hk (Fin.ext (by dsimp; omega))
            simp [cgP, hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_zero]
          intro k _
          have hne : k.val + 1 ≠ j.val := by omega
          simp [cgP, hne]
      rw [rhs, l0, l1]
      by_cases hj0 : j.val = 0
      · have hlt : j.val < m + 2 := by omega
        have hnot : ¬ 0 < j.val := by omega
        rw [dif_pos hlt, dif_neg hnot, add_zero]
        simp [L, hj0]
      · by_cases hjm : j.val = m + 2
        · have hnot : ¬ j.val < m + 2 := by omega
          have hpos : 0 < j.val := by omega
          rw [dif_neg hnot, dif_pos hpos, zero_add]
          simp only [L, hjm]
          have h1 : m + 2 - 1 = m + 1 := by omega
          rw [h1]
          by_cases hi : i.val = m + 1
          · simp [hi]
          · have hlt1 : i.val < m + 1 := by omega
            have hlt2 : i.val + 1 < m + 2 := by omega
            rw [Nat.choose_eq_zero_of_lt hlt1, Nat.choose_eq_zero_of_lt hlt2]
        · have hlt : j.val < m + 2 := by omega
          have hpos : 0 < j.val := by omega
          rw [dif_pos hlt, dif_pos hpos]
          simp only [L]
          have hj : j.val = (j.val - 1) + 1 := by omega
          conv_rhs => rw [hj, Nat.choose_succ_succ]
          rw [Nat.succ_eq_add_one, ← hj]
          push_cast; ring
  · -- col inr j
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.mul_apply,
      Fintype.sum_sum_type]
    have r1 : ∑ k : Fin (m + 3), cgP m (a, i) (Sum.inl k) *
        Matrix.fromBlocks (L (m + 2)) 0 0 (L m) (Sum.inl k) (Sum.inr j) = 0 := by
      simp
    rw [r1, zero_add]
    simp only [Matrix.fromBlocks_apply₂₂]
    rcases fin2_cases a with rfl | rfl
    · -- row (0, i), col inr j
      have l0 : ∑ k : Fin (m + 2), kron J2.transpose (L (m + 1)) (0, i) (0, k) *
          cgP m (0, k) (Sum.inr j) =
          -((j.val + 1 : ℕ) : ℚ) * L (m + 1) i ⟨j.val + 1, by omega⟩ := by
        rw [Finset.sum_eq_single ⟨j.val + 1, by omega⟩]
        · simp [kron, J2, cgP]; ring
        · intro k _ hk
          have hne : k.val ≠ j.val + 1 := fun hv => hk (Fin.ext (by dsimp; omega))
          simp [cgP, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have l1 : ∑ k : Fin (m + 2), kron J2.transpose (L (m + 1)) (0, i) (1, k) *
          cgP m (1, k) (Sum.inr j) = 0 := by
        rw [Finset.sum_eq_zero]
        intro k _
        simp [kron, J2]
      have rhs : ∑ k : Fin (m + 1), cgP m (0, i) (Sum.inr k) * L m k j =
          if hi : 0 < i.val then -((i.val : ℕ) : ℚ) * L m ⟨i.val - 1, by omega⟩ j else 0 := by
        split_ifs with hi
        · rw [Finset.sum_eq_single ⟨i.val - 1, by omega⟩]
          · have hsub : i.val - 1 + 1 = i.val := by omega
            simp [cgP, hsub]
          · intro k _ hk
            have hne : i.val ≠ k.val + 1 := fun hv => hk (Fin.ext (by dsimp; omega))
            simp [cgP, hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_zero]
          intro k _
          have hne : i.val ≠ k.val + 1 := by omega
          simp [cgP, hne]
      rw [l0, l1, add_zero, rhs]
      split_ifs with hi
      · simp only [L]
        have hnat := mul_choose_succ (i.val - 1) j.val
        have hsub : (i.val - 1) + 1 = i.val := by omega
        rw [hsub] at hnat
        have hq : (i.val : ℚ) * (Nat.choose (i.val - 1) j.val : ℚ) =
            (Nat.choose i.val (j.val + 1) : ℚ) * ((j.val + 1 : ℕ) : ℚ) := by
          exact_mod_cast hnat
        linarith
      · have hi0 : i.val = 0 := by omega
        simp [L, hi0]
    · -- row (1, i), col inr j
      have l0 : ∑ k : Fin (m + 2), kron J2.transpose (L (m + 1)) (1, i) (0, k) *
          cgP m (0, k) (Sum.inr j) =
          -((j.val + 1 : ℕ) : ℚ) * L (m + 1) i ⟨j.val + 1, by omega⟩ := by
        rw [Finset.sum_eq_single ⟨j.val + 1, by omega⟩]
        · simp [kron, J2, cgP]; ring
        · intro k _ hk
          have hne : k.val ≠ j.val + 1 := fun hv => hk (Fin.ext (by dsimp; omega))
          simp [cgP, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have l1 : ∑ k : Fin (m + 2), kron J2.transpose (L (m + 1)) (1, i) (1, k) *
          cgP m (1, k) (Sum.inr j) =
          ((m + 1 - j.val : ℕ) : ℚ) * L (m + 1) i ⟨j.val, by omega⟩ := by
        rw [Finset.sum_eq_single ⟨j.val, by omega⟩]
        · simp [kron, J2, cgP]; ring
        · intro k _ hk
          have hne : k.val ≠ j.val := fun hv => hk (Fin.ext (by dsimp; omega))
          simp [cgP, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have rhs : ∑ k : Fin (m + 1), cgP m (1, i) (Sum.inr k) * L m k j =
          if hi : i.val < m + 1 then ((m + 1 - i.val : ℕ) : ℚ) * L m ⟨i.val, hi⟩ j else 0 := by
        split_ifs with hi
        · rw [Finset.sum_eq_single ⟨i.val, hi⟩]
          · simp [cgP]
          · intro k _ hk
            have hne : i.val ≠ k.val := fun hv => hk (Fin.ext (by dsimp; omega))
            simp [cgP, hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_zero]
          intro k _
          have hne : i.val ≠ k.val := by omega
          simp [cgP, hne]
      rw [l0, l1, rhs]
      simp only [L]
      have hmul := choose_mul_succ_eq i.val j.val
      have hsub1 : ((m + 1 - j.val : ℕ) : ℚ) = (m : ℚ) + 1 - (j.val : ℚ) := by
        rw [Nat.cast_sub (by omega : j.val ≤ m + 1)]; push_cast; ring
      split_ifs with hi
      · have hsub2 : ((m + 1 - i.val : ℕ) : ℚ) = (m : ℚ) + 1 - (i.val : ℚ) := by
          rw [Nat.cast_sub (by omega : i.val ≤ m + 1)]; push_cast; ring
        rw [hsub1, hsub2]
        linarith
      · have hieq : i.val = m + 1 := by omega
        rw [hsub1]
        have hiq : (i.val : ℚ) = (m : ℚ) + 1 := by exact_mod_cast hieq
        rw [hiq] at hmul
        linarith

private lemma HasModel_kron_succ (m : ℕ) :
    HasModel (kron J2 (U (m + 1))) (kron J2.transpose (L (m + 1))) [m + 2, m] := by
  have hcard : Fintype.card (Fin 2 × Fin (m + 2)) =
      Fintype.card (Fin (m + 3) ⊕ Fin (m + 1)) := by
    simp; omega
  apply HasModel.sim hcard (cgP m) (cgQ m) (cgP_mul_cgQ m) (cgQ_mul_cgP m)
  · rw [Matrix.mul_assoc, cg_intertwine_U, ← Matrix.mul_assoc, cgQ_mul_cgP, Matrix.one_mul]
  · rw [Matrix.mul_assoc, cg_intertwine_L, ← Matrix.mul_assoc, cgQ_mul_cgP, Matrix.one_mul]
  · exact HasModel.sum (HasModel.single (m + 2)) (HasModel.single m)

private lemma HasModel_kron {α : Type} [Fintype α] [DecidableEq α]
    {X Y : Matrix α α ℚ} {ds : List ℕ} (h : HasModel X Y ds) :
    HasModel (kron J2 X) (kron J2.transpose Y) (stepList ds) := by
  induction h with
  | single d =>
    cases d with
    | zero => exact HasModel_kron_zero
    | succ m => exact HasModel_kron_succ m
  | @sum α₁ β₁ _ _ _ _ X₁ Y₁ X₂ Y₂ _ _ _ _ ih₁ ih₂ =>
    rw [stepList_append]
    apply HasModel.reindex (Equiv.prodSumDistrib (Fin 2) α₁ β₁)
    have hX : Matrix.reindex (Equiv.prodSumDistrib (Fin 2) α₁ β₁)
        (Equiv.prodSumDistrib (Fin 2) α₁ β₁) (kron J2 (Matrix.fromBlocks X₁ 0 0 X₂)) =
        Matrix.fromBlocks (kron J2 X₁) 0 0 (kron J2 X₂) := by
      ext (⟨a, i⟩ | ⟨a, i⟩) (⟨b, j⟩ | ⟨b, j⟩) <;> simp [kron]
    have hY : Matrix.reindex (Equiv.prodSumDistrib (Fin 2) α₁ β₁)
        (Equiv.prodSumDistrib (Fin 2) α₁ β₁) (kron J2.transpose (Matrix.fromBlocks Y₁ 0 0 Y₂)) =
        Matrix.fromBlocks (kron J2.transpose Y₁) 0 0 (kron J2.transpose Y₂) := by
      ext (⟨a, i⟩ | ⟨a, i⟩) (⟨b, j⟩ | ⟨b, j⟩) <;> simp [kron]
    rw [hX, hY]
    exact HasModel.sum ih₁ ih₂
  | @reindex _ _ _ _ _ _ X₀ Y₀ _ e _ ih =>
    apply HasModel.reindex (Equiv.prodCongr (Equiv.refl (Fin 2)) e)
    have hX : Matrix.reindex (Equiv.prodCongr (Equiv.refl (Fin 2)) e)
        (Equiv.prodCongr (Equiv.refl (Fin 2)) e) (kron J2 X₀) =
        kron J2 (Matrix.reindex e e X₀) := by
      ext ⟨a, i⟩ ⟨b, j⟩; simp [kron]
    have hY : Matrix.reindex (Equiv.prodCongr (Equiv.refl (Fin 2)) e)
        (Equiv.prodCongr (Equiv.refl (Fin 2)) e) (kron J2.transpose Y₀) =
        kron J2.transpose (Matrix.reindex e e Y₀) := by
      ext ⟨a, i⟩ ⟨b, j⟩; simp [kron]
    rw [hX, hY]
    exact ih
  | @sim α₀ β₀ _ _ _ _ _ _ _ _ _ hcard P Q hPQ hQP hX hY _ ih =>
    have hcard' : Fintype.card (Fin 2 × α₀) = Fintype.card (Fin 2 × β₀) := by
      simp [hcard]
    apply HasModel.sim hcard' (kron (1 : Matrix (Fin 2) (Fin 2) ℚ) P)
      (kron (1 : Matrix (Fin 2) (Fin 2) ℚ) Q)
    · rw [kron_mul, Matrix.one_mul, hPQ, kron_one]
    · rw [kron_mul, Matrix.one_mul, hQP, kron_one]
    · rw [kron_mul, kron_mul, Matrix.one_mul, Matrix.mul_one, hX]
    · rw [kron_mul, kron_mul, Matrix.one_mul, Matrix.mul_one, hY]
    · exact ih

/-! ### Decomposition of `(zeta n, (zeta n)ᵀ)` -/

private def dimsList : ℕ → List ℕ
  | 0 => [0]
  | n + 1 => stepList (dimsList n)

private def splitFinset (n : ℕ) : Finset (Fin (n + 1)) ≃ Fin 2 × Finset (Fin n) where
  toFun S :=
    (if Fin.last n ∈ S then 1 else 0,
      Finset.univ.filter (fun y : Fin n => y.castSucc ∈ S))
  invFun p :=
    if p.1 = 0 then p.2.map Fin.castSuccEmb
    else insert (Fin.last n) (p.2.map Fin.castSuccEmb)
  left_inv S := by
    ext x
    by_cases hl : Fin.last n ∈ S
    · simp only [hl, ↓reduceIte, one_ne_zero_fin2, Finset.mem_insert, Finset.mem_map,
        Finset.mem_filter, Finset.mem_univ, true_and, Fin.castSuccEmb_apply]
      by_cases hx : x = Fin.last n
      · subst hx; simp [hl]
      · have hlt : x.val < n := by
          have := x.isLt
          have : x.val ≠ n := fun h => hx (Fin.ext h)
          omega
        simp only [hx, false_or]
        constructor
        · rintro ⟨y, hy, rfl⟩; exact hy
        · intro hxS
          refine ⟨⟨x.val, hlt⟩, ?_, Fin.ext rfl⟩
          have : (⟨x.val, hlt⟩ : Fin n).castSucc = x := Fin.ext rfl
          rwa [this]
    · simp only [hl, ↓reduceIte, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.castSuccEmb_apply]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact hy
      · intro hxS
        have hx : x ≠ Fin.last n := fun h => hl (h ▸ hxS)
        have hlt : x.val < n := by
          have := x.isLt
          have : x.val ≠ n := fun h => hx (Fin.ext h)
          omega
        refine ⟨⟨x.val, hlt⟩, ?_, Fin.ext rfl⟩
        have : (⟨x.val, hlt⟩ : Fin n).castSucc = x := Fin.ext rfl
        rwa [this]
  right_inv p := by
    rcases p with ⟨a, S⟩
    have hlast : Fin.last n ∉ S.map Fin.castSuccEmb := by
      simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
      intro x _ h
      have := congrArg Fin.val h
      simp only [Fin.val_castSucc, Fin.val_last] at this
      omega
    rcases fin2_cases a with rfl | rfl
    · simp only [↓reduceIte, Prod.mk.injEq]
      refine ⟨by simp [hlast], ?_⟩
      ext y
      simp [Finset.mem_map, Fin.castSuccEmb_apply]
    · simp only [one_ne_zero_fin2, ↓reduceIte, Finset.mem_insert_self, Prod.mk.injEq, true_and]
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_map, Fin.castSuccEmb_apply]
      have hne : y.castSucc ≠ Fin.last n := by
        intro h
        have := congrArg Fin.val h
        simp only [Fin.val_castSucc, Fin.val_last] at this
        omega
      simp [hne]

private lemma splitFinset_symm_subset (n : ℕ) (p q : Fin 2 × Finset (Fin n)) :
    (splitFinset n).symm p ⊆ (splitFinset n).symm q ↔ p.1 ≤ q.1 ∧ p.2 ⊆ q.2 := by
  rcases p with ⟨a, S⟩
  rcases q with ⟨b, T⟩
  have hlast (R : Finset (Fin n)) : Fin.last n ∉ R.map Fin.castSuccEmb := by
    simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
    intro x _ h
    have := congrArg Fin.val h
    simp only [Fin.val_castSucc, Fin.val_last] at this
    omega
  rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl
  · simp [splitFinset, Finset.map_subset_map]
  · simp only [splitFinset, Equiv.coe_fn_symm_mk, ↓reduceIte, one_ne_zero_fin2, Fin.zero_le,
      true_and]
    constructor
    · intro h x hx
      have hx' : x.castSucc ∈ insert (Fin.last n) (T.map Fin.castSuccEmb) :=
        h (Finset.mem_map.mpr ⟨x, hx, rfl⟩)
      rcases Finset.mem_insert.mp hx' with hEq | hMem
      · have := congrArg Fin.val hEq
        simp only [Fin.val_castSucc, Fin.val_last] at this
        omega
      · exact (Finset.mem_map' Fin.castSuccEmb).mp hMem
    · intro h x hx
      exact Finset.mem_insert_of_mem (Finset.map_subset_map.mpr h hx)
  · simp only [splitFinset, Equiv.coe_fn_symm_mk, one_ne_zero_fin2, ↓reduceIte]
    constructor
    · intro h
      exact absurd (h (Finset.mem_insert_self _ _)) (hlast T)
    · rintro ⟨hle, _⟩
      exact absurd hle (by decide)
  · simp only [splitFinset, Equiv.coe_fn_symm_mk, one_ne_zero_fin2, ↓reduceIte, le_refl, true_and]
    constructor
    · intro h x hx
      have hx' : x.castSucc ∈ insert (Fin.last n) (T.map Fin.castSuccEmb) :=
        h (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨x, hx, rfl⟩))
      rcases Finset.mem_insert.mp hx' with hEq | hMem
      · have := congrArg Fin.val hEq
        simp only [Fin.val_castSucc, Fin.val_last] at this
        omega
      · exact (Finset.mem_map' Fin.castSuccEmb).mp hMem
    · intro h
      exact Finset.insert_subset_insert _ (Finset.map_subset_map.mpr h)

private lemma HasModel_C (n : ℕ) : HasModel (zeta n) (zeta n).transpose (dimsList n) := by
  induction n with
  | zero =>
    let e0 : Finset (Fin 0) ≃ Fin 1 :=
      { toFun := fun _ => 0
        invFun := fun _ => ∅
        left_inv := fun S => by ext x; exact Fin.elim0 x
        right_inv := fun i => by fin_cases i; rfl }
    apply HasModel.reindex e0
    have hU : Matrix.reindex e0 e0 (zeta 0) = U 0 := by
      ext i j; fin_cases i; fin_cases j; simp [e0, zeta, OMA.S_mo_369515.C, U]
    have hL : Matrix.reindex e0 e0 (zeta 0).transpose = L 0 := by
      ext i j; fin_cases i; fin_cases j; simp [e0, zeta, OMA.S_mo_369515.C, L]
    rw [hU, hL]
    exact HasModel.single 0
  | succ n ih =>
    apply HasModel.reindex (splitFinset n)
    have hC : Matrix.reindex (splitFinset n) (splitFinset n) (zeta (n + 1)) = kron J2 (zeta n) := by
      ext p q
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, zeta, OMA.S_mo_369515.C, kron, J2,
        splitFinset_symm_subset]
      by_cases h1 : p.1 ≤ q.1 <;> by_cases h2 : p.2 ⊆ q.2 <;> simp [h1, h2]
    have hCT : Matrix.reindex (splitFinset n) (splitFinset n) (zeta (n + 1)).transpose =
        kron J2.transpose (zeta n).transpose := by
      ext p q
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.transpose_apply,
        zeta, OMA.S_mo_369515.C, kron, J2, splitFinset_symm_subset]
      by_cases h1 : q.1 ≤ p.1 <;> by_cases h2 : q.2 ⊆ p.2 <;> simp [h1, h2]
    rw [hC, hCT]
    exact HasModel_kron ih

private lemma mem_dimsList (n d : ℕ) : d ∈ dimsList n ↔ d ≤ n ∧ d % 2 = n % 2 := by
  induction n generalizing d with
  | zero =>
    simp [dimsList]
    omega
  | succ n ih =>
    simp only [dimsList, stepList, List.mem_flatMap, ih]
    constructor
    · rintro ⟨x, ⟨hxn, hxmod⟩, hd⟩
      cases x with
      | zero =>
        simp only [List.mem_singleton] at hd
        omega
      | succ m =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        omega
    · rintro ⟨hdle, hdmod⟩
      by_cases hd0 : d = 0
      · subst hd0
        refine ⟨1, ⟨by omega, by omega⟩, ?_⟩
        simp
      · refine ⟨d - 1, ⟨by omega, by omega⟩, ?_⟩
        cases h : d - 1 with
        | zero =>
          have : d = 1 := by omega
          simp [this]
        | succ m =>
          have : d = m + 2 := by omega
          simp [this]

/-! ### Reversal splitting of `A (2 * m + 1)` -/

private def revP (m : ℕ) :
    Matrix (Fin (2 * m + 2)) (Fin ((2 * m + 1 + 1) / 2) ⊕ Fin ((2 * m + 1 + 1) / 2)) ℚ
  | i, Sum.inl j =>
      (if i.val = j.val then 1 else 0) + (if i.val + j.val = 2 * m + 1 then 1 else 0)
  | i, Sum.inr j =>
      (if i.val = j.val then 1 else 0) - (if i.val + j.val = 2 * m + 1 then 1 else 0)

private def revQ (m : ℕ) :
    Matrix (Fin ((2 * m + 1 + 1) / 2) ⊕ Fin ((2 * m + 1 + 1) / 2)) (Fin (2 * m + 2)) ℚ
  | Sum.inl j, i =>
      (1 / 2 : ℚ) * ((if i.val = j.val then 1 else 0) + (if i.val + j.val = 2 * m + 1 then 1 else 0))
  | Sum.inr j, i =>
      (1 / 2 : ℚ) * ((if i.val = j.val then 1 else 0) - (if i.val + j.val = 2 * m + 1 then 1 else 0))

private lemma revP_mul_revQ (m : ℕ) : revP m * revQ m = 1 := by
  have hhalf : (2 * m + 1 + 1) / 2 = m + 1 := by omega
  ext i k
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  by_cases hi : i.val ≤ m
  · have hidx : i.val < (2 * m + 1 + 1) / 2 := by omega
    rw [Finset.sum_eq_single ⟨i.val, hidx⟩, Finset.sum_eq_single ⟨i.val, hidx⟩]
    · simp only [revP, revQ, ↓reduceIte]
      have hne1 : i.val + i.val ≠ 2 * m + 1 := by omega
      simp only [hne1, ↓reduceIte, add_zero, sub_zero, one_mul]
      by_cases hik : i = k
      · subst hik; simp only [hne1, ↓reduceIte, add_zero, sub_zero]; ring
      · have hne2 : k.val ≠ i.val := fun hv => hik (Fin.ext hv.symm)
        simp only [hik, hne2, ↓reduceIte, zero_add, zero_sub]
        split_ifs <;> ring
    · intro j _ hj
      have h1 : i.val ≠ j.val := fun hv => hj (Fin.ext (by dsimp; omega))
      have h2 : i.val + j.val ≠ 2 * m + 1 := by omega
      simp [revP, h1, h2]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro j _ hj
      have h1 : i.val ≠ j.val := fun hv => hj (Fin.ext (by dsimp; omega))
      have h2 : i.val + j.val ≠ 2 * m + 1 := by omega
      simp [revP, h1, h2]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hidx : 2 * m + 1 - i.val < (2 * m + 1 + 1) / 2 := by omega
    rw [Finset.sum_eq_single ⟨2 * m + 1 - i.val, hidx⟩,
      Finset.sum_eq_single ⟨2 * m + 1 - i.val, hidx⟩]
    · have hne1 : i.val ≠ 2 * m + 1 - i.val := by omega
      have heq1 : i.val + (2 * m + 1 - i.val) = 2 * m + 1 := by omega
      simp only [revP, revQ, hne1, heq1, ↓reduceIte, zero_add, zero_sub]
      by_cases hik : i = k
      · subst hik; simp only [hne1, heq1, ↓reduceIte, zero_add, zero_sub]; ring
      · have hne2 : k.val + (2 * m + 1 - i.val) ≠ 2 * m + 1 := fun hv =>
          hik (Fin.ext (by omega))
        simp only [hik, hne2, ↓reduceIte, add_zero, sub_zero]
        split_ifs <;> ring
    · intro j _ hj
      have h1 : i.val ≠ j.val := by omega
      have h2 : i.val + j.val ≠ 2 * m + 1 := fun hv => hj (Fin.ext (by dsimp; omega))
      simp [revP, h1, h2]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro j _ hj
      have h1 : i.val ≠ j.val := by omega
      have h2 : i.val + j.val ≠ 2 * m + 1 := fun hv => hj (Fin.ext (by dsimp; omega))
      simp [revP, h1, h2]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma revQ_mul_revP (m : ℕ) : revQ m * revP m = 1 := by
  have hhalf : (2 * m + 1 + 1) / 2 = m + 1 := by omega
  ext (j | j) (k | k)
  all_goals
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hj_lt : j.val < 2 * m + 2 := by omega
    have hj'_lt : 2 * m + 1 - j.val < 2 * m + 2 := by omega
    have hne : (⟨j.val, hj_lt⟩ : Fin (2 * m + 2)) ≠ ⟨2 * m + 1 - j.val, hj'_lt⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hsum : ∀ f : Fin (2 * m + 2) → ℚ,
        (∀ i : Fin (2 * m + 2), i ≠ ⟨j.val, hj_lt⟩ → i ≠ ⟨2 * m + 1 - j.val, hj'_lt⟩ → f i = 0) →
        ∑ i : Fin (2 * m + 2), f i = f ⟨j.val, hj_lt⟩ + f ⟨2 * m + 1 - j.val, hj'_lt⟩ := by
      intro f hf
      rw [← Finset.sum_subset (Finset.subset_univ ({⟨j.val, hj_lt⟩, ⟨2 * m + 1 - j.val, hj'_lt⟩} :
        Finset (Fin (2 * m + 2))))]
      · rw [Finset.sum_pair hne]
      · intro i _ hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        exact hf i hi.1 hi.2
    rw [hsum]
    · have h1 : j.val + j.val ≠ 2 * m + 1 := by omega
      have h2 : 2 * m + 1 - j.val ≠ j.val := by omega
      have h3 : (2 * m + 1 - j.val) + j.val = 2 * m + 1 := by omega
      have h4 : j.val + k.val ≠ 2 * m + 1 := by omega
      have h5 : 2 * m + 1 - j.val ≠ k.val := by omega
      have h6 : (2 * m + 1 - j.val) + k.val = 2 * m + 1 ↔ j = k := by
        constructor
        · intro h; exact Fin.ext (by omega)
        · intro h; subst h; omega
      by_cases hjk : j = k
      · subst hjk
        simp [revQ, revP, h1, h2, h3]
        try ring
      · have hjk' : j.val ≠ k.val := fun hv => hjk (Fin.ext hv)
        have h6' : (2 * m + 1 - j.val) + k.val ≠ 2 * m + 1 := fun hv => hjk (h6.mp hv)
        simp [revQ, revP, h1, h2, h3, h4, h5, hjk, hjk', h6']
    · intro i h1 h2
      have hi1 : i.val ≠ j.val := fun hv => h1 (Fin.ext (by dsimp; omega))
      have hi2 : i.val + j.val ≠ 2 * m + 1 := fun hv => h2 (Fin.ext (by dsimp; omega))
      simp [revQ, hi1, hi2]

private lemma rev_intertwine (m : ℕ) :
    A (2 * m + 1) * revP m =
      revP m * Matrix.fromBlocks (block (2 * m + 1) 1) 0 0 (block (2 * m + 1) (-1)) := by
  have hhalf : (2 * m + 1 + 1) / 2 = m + 1 := by omega
  ext i (j | j)
  · -- col inl j
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sum_type]
    have r2 : ∑ k : Fin ((2 * m + 1 + 1) / 2), revP m i (Sum.inr k) *
        Matrix.fromBlocks (block (2 * m + 1) 1) 0 0 (block (2 * m + 1) (-1))
          (Sum.inr k) (Sum.inl j) = 0 := by simp
    rw [r2, add_zero]
    simp only [Matrix.fromBlocks_apply₁₁]
    have hj1 : j.val < 2 * m + 2 := by omega
    have hj2 : 2 * m + 1 - j.val < 2 * m + 2 := by omega
    have hne : (⟨j.val, hj1⟩ : Fin (2 * m + 2)) ≠ ⟨2 * m + 1 - j.val, hj2⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have lhs : ∑ k : Fin (2 * m + 2), A (2 * m + 1) i k * revP m k (Sum.inl j) =
        entry (2 * m + 1) i.val j.val + entry (2 * m + 1) i.val (2 * m + 1 - j.val) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({⟨j.val, hj1⟩, ⟨2 * m + 1 - j.val, hj2⟩} :
        Finset (Fin (2 * m + 2))))]
      · rw [Finset.sum_pair hne]
        have h1 : j.val + j.val ≠ 2 * m + 1 := by omega
        have h2 : 2 * m + 1 - j.val ≠ j.val := by omega
        have h3 : (2 * m + 1 - j.val) + j.val = 2 * m + 1 := by omega
        simp [A, revP, h1, h2, h3]
      · intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        have hk1 : k.val ≠ j.val := fun hv => hk.1 (Fin.ext (by dsimp; omega))
        have hk2 : k.val + j.val ≠ 2 * m + 1 := fun hv => hk.2 (Fin.ext (by dsimp; omega))
        simp [revP, hk1, hk2]
    rw [lhs]
    by_cases hi : i.val ≤ m
    · rw [Finset.sum_eq_single ⟨i.val, by omega⟩]
      · have h1 : i.val + i.val ≠ 2 * m + 1 := by omega
        simp [revP, block, h1]
      · intro k _ hk
        have h1 : i.val ≠ k.val := fun hv => hk (Fin.ext (by dsimp; omega))
        have h2 : i.val + k.val ≠ 2 * m + 1 := by omega
        simp [revP, h1, h2]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_single ⟨2 * m + 1 - i.val, by omega⟩]
      · have h1 : i.val ≠ 2 * m + 1 - i.val := by omega
        have h2 : i.val + (2 * m + 1 - i.val) = 2 * m + 1 := by omega
        simp only [revP, block, h1, h2, ↓reduceIte, zero_add, one_mul]
        have hr1 : entry (2 * m + 1) (2 * m + 1 - i.val) j.val =
            entry (2 * m + 1) i.val (2 * m + 1 - j.val) := by
          have := entry_rev (d := 2 * m + 1) (i := i.val) (j := 2 * m + 1 - j.val)
            (by omega) (by omega)
          rw [Nat.sub_sub_self (by omega : j.val ≤ 2 * m + 1)] at this
          exact this
        have hr2 : entry (2 * m + 1) (2 * m + 1 - i.val) (2 * m + 1 - j.val) =
            entry (2 * m + 1) i.val j.val :=
          entry_rev (by omega) (by omega)
        rw [hr1, hr2]; ring
      · intro k _ hk
        have h1 : i.val ≠ k.val := by omega
        have h2 : i.val + k.val ≠ 2 * m + 1 := fun hv => hk (Fin.ext (by dsimp; omega))
        simp [revP, h1, h2]
      · intro h; exact absurd (Finset.mem_univ _) h
  · -- col inr j
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sum_type]
    have r1 : ∑ k : Fin ((2 * m + 1 + 1) / 2), revP m i (Sum.inl k) *
        Matrix.fromBlocks (block (2 * m + 1) 1) 0 0 (block (2 * m + 1) (-1))
          (Sum.inl k) (Sum.inr j) = 0 := by simp
    rw [r1, zero_add]
    simp only [Matrix.fromBlocks_apply₂₂]
    have hj1 : j.val < 2 * m + 2 := by omega
    have hj2 : 2 * m + 1 - j.val < 2 * m + 2 := by omega
    have hne : (⟨j.val, hj1⟩ : Fin (2 * m + 2)) ≠ ⟨2 * m + 1 - j.val, hj2⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have lhs : ∑ k : Fin (2 * m + 2), A (2 * m + 1) i k * revP m k (Sum.inr j) =
        entry (2 * m + 1) i.val j.val - entry (2 * m + 1) i.val (2 * m + 1 - j.val) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({⟨j.val, hj1⟩, ⟨2 * m + 1 - j.val, hj2⟩} :
        Finset (Fin (2 * m + 2))))]
      · rw [Finset.sum_pair hne]
        have h1 : j.val + j.val ≠ 2 * m + 1 := by omega
        have h2 : 2 * m + 1 - j.val ≠ j.val := by omega
        have h3 : (2 * m + 1 - j.val) + j.val = 2 * m + 1 := by omega
        simp [A, revP, h1, h2, h3]; ring
      · intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        have hk1 : k.val ≠ j.val := fun hv => hk.1 (Fin.ext (by dsimp; omega))
        have hk2 : k.val + j.val ≠ 2 * m + 1 := fun hv => hk.2 (Fin.ext (by dsimp; omega))
        simp [revP, hk1, hk2]
    rw [lhs]
    by_cases hi : i.val ≤ m
    · rw [Finset.sum_eq_single ⟨i.val, by omega⟩]
      · have h1 : i.val + i.val ≠ 2 * m + 1 := by omega
        simp [revP, block, h1]; ring
      · intro k _ hk
        have h1 : i.val ≠ k.val := fun hv => hk (Fin.ext (by dsimp; omega))
        have h2 : i.val + k.val ≠ 2 * m + 1 := by omega
        simp [revP, h1, h2]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_single ⟨2 * m + 1 - i.val, by omega⟩]
      · have h1 : i.val ≠ 2 * m + 1 - i.val := by omega
        have h2 : i.val + (2 * m + 1 - i.val) = 2 * m + 1 := by omega
        simp only [revP, block, h1, h2, ↓reduceIte, zero_sub]
        have hr1 : entry (2 * m + 1) (2 * m + 1 - i.val) j.val =
            entry (2 * m + 1) i.val (2 * m + 1 - j.val) := by
          have := entry_rev (d := 2 * m + 1) (i := i.val) (j := 2 * m + 1 - j.val)
            (by omega) (by omega)
          rw [Nat.sub_sub_self (by omega : j.val ≤ 2 * m + 1)] at this
          exact this
        have hr2 : entry (2 * m + 1) (2 * m + 1 - i.val) (2 * m + 1 - j.val) =
            entry (2 * m + 1) i.val j.val :=
          entry_rev (by omega) (by omega)
        rw [hr1, hr2]; ring
      · intro k _ hk
        have h1 : i.val ≠ k.val := by omega
        have h2 : i.val + k.val ≠ 2 * m + 1 := fun hv => hk (Fin.ext (by dsimp; omega))
        simp [revP, h1, h2]
      · intro h; exact absurd (Finset.mem_univ _) h

private lemma A_odd_charpoly (m : ℕ) :
    (A (2 * m + 1)).charpoly =
      (block (2 * m + 1) 1).charpoly * (block (2 * m + 1) (-1)).charpoly := by
  have hcard : Fintype.card (Fin (2 * m + 2)) =
      Fintype.card (Fin ((2 * m + 1 + 1) / 2) ⊕ Fin ((2 * m + 1 + 1) / 2)) := by
    simp; omega
  rw [← charpoly_fromBlocks_zero, ← charpoly_sim hcard (revP m) (revQ m) (A (2 * m + 1))
    (revP_mul_revQ m)]
  rw [Matrix.mul_assoc, rev_intertwine, ← Matrix.mul_assoc, revQ_mul_revP, Matrix.one_mul]

/-! ### Factors of products and base cases `d = 1`, `d = 3` -/

private lemma factors_mul {p q : QPoly} (hp : p ≠ 0) (hq : q ≠ 0) :
    factors (p * q) = factors p ∪ factors q := by
  simp only [factors, UniqueFactorizationMonoid.normalizedFactors_mul hp hq, Multiset.toFinset_add]

private lemma factors_one : factors 1 = ∅ := by
  simp [factors]

private lemma factors_X_sub_C (r : ℚ) :
    factors (X - Polynomial.C r) = {X - Polynomial.C r} := by
  have hirr : Irreducible (X - Polynomial.C r : QPoly) := Polynomial.irreducible_X_sub_C r
  have hmon : (X - Polynomial.C r : QPoly).Monic := Polynomial.monic_X_sub_C r
  simp [factors, UniqueFactorizationMonoid.normalizedFactors_irreducible hirr,
    hmon.normalize_eq_self]

private lemma factors_list_map_prod (ds : List ℕ) (f : ℕ → QPoly)
    (hne : ∀ d ∈ ds, f d ≠ 0) :
    factors (ds.map f).prod = ds.toFinset.biUnion (fun d => factors (f d)) := by
  induction ds with
  | nil => simp [factors_one]
  | cons d ds ih =>
    have hd : f d ≠ 0 := hne d (by simp)
    have hds : ∀ x ∈ ds, f x ≠ 0 := fun x hx => hne x (by simp [hx])
    have hprod : (ds.map f).prod ≠ 0 :=
      List.prod_ne_zero (by rintro h; rcases List.mem_map.mp h with ⟨x, hx, h0⟩; exact hds x hx h0)
    rw [List.map_cons, List.prod_cons, factors_mul hd hprod, ih hds, List.toFinset_cons,
      Finset.biUnion_insert]

private lemma A1_charpoly :
    (A 1).charpoly = (X - Polynomial.C 3) * (X - Polynomial.C 1) := by
  have hmat : A 1 = !![(2 : ℚ), 1; 1, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, entry] <;> norm_num
  rw [hmat, Matrix.charpoly, Matrix.det_fin_two]
  simp [Matrix.charmatrix, map_ofNat]
  ring

private lemma block3_pos_charpoly :
    (block 3 1).charpoly = (X - Polynomial.C 0) * (X - Polynomial.C 7) := by
  have hmat : block 3 1 = !![(3 : ℚ), 6; 2, 4] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [block, entry] <;> norm_num [Nat.choose]
  rw [hmat, Matrix.charpoly, Matrix.det_fin_two]
  simp [Matrix.charmatrix, map_ofNat]
  ring

private lemma block3_neg_charpoly :
    (block 3 (-1)).charpoly = (X - Polynomial.C 0) * (X - Polynomial.C 1) := by
  have hmat : block 3 (-1) = !![(1 : ℚ), 0; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [block, entry] <;> norm_num [Nat.choose]
  rw [hmat, Matrix.charpoly, Matrix.det_fin_two]
  simp [Matrix.charmatrix]
  ring

private lemma factors_A1_union_A3 :
    factors (A 1).charpoly ∪ factors (A 3).charpoly = baseFactors := by
  have h3 : (A 3).charpoly = (block 3 1).charpoly * (block 3 (-1)).charpoly := A_odd_charpoly 1
  rw [A1_charpoly, h3, block3_pos_charpoly, block3_neg_charpoly]
  have hne : ∀ r : ℚ, (X - Polynomial.C r : QPoly) ≠ 0 := fun r =>
    (Polynomial.monic_X_sub_C r).ne_zero
  rw [factors_mul (hne 3) (hne 1),
    factors_mul (mul_ne_zero (hne 0) (hne 7)) (mul_ne_zero (hne 0) (hne 1)),
    factors_mul (hne 0) (hne 7),
    factors_mul (hne 0) (hne 1),
    factors_X_sub_C, factors_X_sub_C, factors_X_sub_C, factors_X_sub_C]
  ext p
  simp only [baseFactors, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro ((rfl | rfl) | ((rfl | rfl) | (rfl | rfl)))
    · exact ⟨2, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact Or.inr (Or.inl (Or.inl rfl))
    · exact Or.inl (Or.inr rfl)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr (Or.inl (Or.inr rfl))

private theorem h1_proof : ∀ k : ℕ, factors (M (2 * k + 3)).charpoly = layerFactors k := by
  intro k
  have hM : M (2 * k + 3) = zeta (2 * k + 3) + (zeta (2 * k + 3)).transpose := rfl
  rw [hM, HasModel_charpoly (HasModel_C (2 * k + 3))]
  rw [factors_list_map_prod _ _ (fun d _ => (Matrix.charpoly_monic _).ne_zero)]
  ext p
  simp only [layerFactors, Finset.mem_biUnion, List.mem_toFinset, mem_dimsList,
    Finset.mem_union, Finset.mem_range, ← factors_A1_union_A3]
  constructor
  · rintro ⟨d, ⟨hdle, hdmod⟩, hp⟩
    by_cases hd1 : d = 1
    · subst hd1; exact Or.inl (Or.inl hp)
    · by_cases hd3 : d = 3
      · subst hd3; exact Or.inl (Or.inr hp)
      · right
        have hge5 : 5 ≤ d := by omega
        refine ⟨(d - 5) / 2, by omega, ?_⟩
        have hdim : dimension ((d - 5) / 2) = d := by unfold dimension; omega
        rw [hdim]
        have hd_odd : d = 2 * ((d - 1) / 2) + 1 := by omega
        rw [hd_odd] at hp ⊢
        rw [A_odd_charpoly, factors_mul (Matrix.charpoly_monic _).ne_zero
          (Matrix.charpoly_monic _).ne_zero] at hp
        exact Finset.mem_union.mp hp
  · rintro ((hp | hp) | ⟨i, hi, hp⟩)
    · exact ⟨1, ⟨by omega, by omega⟩, hp⟩
    · exact ⟨3, ⟨by omega, by omega⟩, hp⟩
    · refine ⟨dimension i, ⟨by unfold dimension; omega, by unfold dimension; omega⟩, ?_⟩
      have hdim : dimension i = 2 * (i + 2) + 1 := by unfold dimension; omega
      rw [hdim] at hp ⊢
      rw [A_odd_charpoly, factors_mul (Matrix.charpoly_monic _).ne_zero
        (Matrix.charpoly_monic _).ne_zero]
      exact Finset.mem_union.mpr hp

end

end OMA.P_mo_369515_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_369515_R1_H2_R1.H1 :=
  OMA.P_mo_369515_R1_H2_R1_H1.h1_proof
