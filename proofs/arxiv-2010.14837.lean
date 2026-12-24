import OMAStatements.S_arxiv_2010_14837
import Mathlib

open scoped Matrix
open OMA.S_arxiv_2010_14837

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by fin_cases x <;> rfl
private lemma zmod2_mul_self (x : ZMod 2) : x * x = x := by fin_cases x <;> rfl
private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma mat2_add_self {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) : A + A = 0 := by
  ext i j; exact zmod2_add_self (A i j)

private lemma strictUpper_pow_zero {n : ℕ} (N : Matrix (Fin n) (Fin n) (ZMod 2))
    (hN : ∀ i j : Fin n, j ≤ i → N i j = 0) :
    ∀ (k : ℕ) (i j : Fin n), j.1 < i.1 + k → (N ^ k) i j = 0 := by
  intro k
  induction k with
  | zero =>
    intro i j hij
    rw [pow_zero, Matrix.one_apply_ne (ne_of_gt (Fin.lt_def.mpr (by omega)))]
  | succ k ih =>
    intro i j hij
    cases k with
    | zero => rw [pow_one]; exact hN i j (Fin.le_def.mpr (by omega))
    | succ k' =>
      rw [pow_succ, Matrix.mul_apply]
      apply Finset.sum_eq_zero; intro t _
      by_cases ht : t.1 < i.1 + (k' + 1)
      · rw [ih i t ht, zero_mul]
      · rw [hN t j (Fin.le_def.mpr (by omega)), mul_zero]

private lemma rGroup_isPGroup (n : ℕ) :
    let _ : Group (RGroup n) := rGroupInstance n
    IsPGroup 2 (RGroup n) := by
  letI : Group (RGroup n) := rGroupInstance n
  show ∀ g : RGroup n, ∃ k : ℕ, g ^ 2 ^ k = 1
  intro g
  refine ⟨n + 1, ?_⟩
  have hpow2 : ∀ (m : ℕ) (A : Matrix (Fin n) (Fin n) (ZMod 2)),
      (1 + A) ^ (2 ^ m) = 1 + A ^ (2 ^ m) := by
    intro m
    induction m with
    | zero => intro A; simp
    | succ m ih =>
      intro A
      rw [pow_succ, pow_mul, ih A, sq, mul_add, add_mul, add_mul, one_mul, mul_one, one_mul,
          ← pow_add, show 2 ^ m + 2 ^ m = 2 ^ m * 2 by ring, ← pow_succ,
          add_assoc (1 : Matrix (Fin n) (Fin n) (ZMod 2)),
          ← add_assoc (A ^ 2 ^ m) (A ^ 2 ^ m), mat2_add_self, zero_add]
  have hN : ∀ i j : Fin n, j ≤ i → (g.2.1 - 1) i j = 0 := by
    intro i j hji
    change g.2.1 i j - (1 : Matrix (Fin n) (Fin n) (ZMod 2)) i j = 0
    rcases lt_or_eq_of_le hji with hlt | rfl
    · rw [g.2.2.2 i j hlt, Matrix.one_apply_ne (ne_of_gt hlt), sub_self]
    · rw [g.2.2.1 j, Matrix.one_apply_eq, sub_self]
  have hNpow : (g.2.1 - 1) ^ (2 ^ n) = 0 := by
    ext i j
    have hle : n ≤ 2 ^ n := Nat.le_of_lt Nat.lt_two_pow_self
    exact strictUpper_pow_zero (g.2.1 - 1) hN (2 ^ n) i j (by omega)
  have hXeq : g.2.1 = 1 + (g.2.1 - 1) := by ext i j; simp
  have hXpow : g.2.1 ^ (2 ^ n) = 1 := by rw [hXeq, hpow2 n, hNpow, add_zero]
  have hproj : ∀ (k : ℕ) (a : RGroup n), (a ^ k).2.1 = a.2.1 ^ k := by
    intro k a
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, pow_succ]; exact congrArg (· * a.2.1) ih
  set h := g ^ (2 ^ n)
  have hh2 : h.2.1 = 1 := (hproj (2 ^ n) g).trans hXpow
  rw [pow_succ, pow_mul, show g ^ 2 ^ n = h from rfl, sq]
  apply Prod.ext <;> apply Subtype.ext
  · change h.1.1 + h.2.1 * h.1.1 * h.2.1ᵀ = 0
    rw [hh2, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    exact mat2_add_self h.1.1
  · change h.2.1 * h.2.1 = 1
    rw [hh2, Matrix.one_mul]

private def zeroSym (n : ℕ) : SymMat2 n := ⟨0, Matrix.transpose_zero⟩

private def oneUni (n : ℕ) : Unitri2 n :=
  ⟨1, fun i => Matrix.one_apply_eq i, fun i j h => Matrix.one_apply_ne (ne_of_gt h)⟩

private def mkSymPair {n : ℕ} (i j : Fin n) : SymMat2 n :=
  ⟨Matrix.single i j (1 : ZMod 2) + Matrix.single j i (1 : ZMod 2), by
    rw [Matrix.transpose_add, Matrix.transpose_single, Matrix.transpose_single, add_comm]⟩

private def mkDiag {n : ℕ} (i : Fin n) : SymMat2 n :=
  ⟨Matrix.single i i (1 : ZMod 2), Matrix.transpose_single i i 1⟩

private def mkElem {n : ℕ} (p q : Fin n) (hpq : p < q) : Unitri2 n :=
  ⟨1 + Matrix.single p q (1 : ZMod 2),
   ⟨fun i => by
      simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.single_apply, add_eq_left]
      exact if_neg fun ⟨h1, h2⟩ => (ne_of_lt hpq) (h1.trans h2.symm),
    fun _ _ hji => by
      simp only [Matrix.add_apply, Matrix.one_apply_ne (ne_of_gt hji), zero_add,
        Matrix.single_apply]
      split_ifs with h
      · exact (lt_irrefl _ (lt_trans hpq (h.1 ▸ h.2 ▸ hji))).elim
      · rfl⟩⟩

private lemma mkElem_mul_self {n : ℕ} (p q : Fin n) (hpq : p < q) :
    (mkElem p q hpq).1 * (mkElem p q hpq).1 = 1 := by
  dsimp [mkElem]
  have hsq : Matrix.single p q (1 : ZMod 2) * Matrix.single p q (1 : ZMod 2) = 0 :=
    by simp [hpq.ne']
  rw [mul_add, add_mul, add_mul, one_mul, mul_one, one_mul, hsq, add_zero, add_assoc,
      mat2_add_self, add_zero]

private lemma mkElem_comm_mem {n : ℕ} (i m j : Fin n) (him : i < m) (hmj : m < j) :
    let _ : Group (RGroup n) := rGroupInstance n
    (zeroSym n, mkElem i j (lt_trans him hmj)) ∈ commutator (RGroup n) := by
  letI : Group (RGroup n) := rGroupInstance n
  show (zeroSym n, mkElem i j (lt_trans him hmj)) ∈ commutator (RGroup n)
  have hinv : ∀ (a b : Fin n) (h : a < b), ((zeroSym n, mkElem a b h) : RGroup n)⁻¹ = (zeroSym n, mkElem a b h) := fun a b h => by
    apply inv_eq_of_mul_eq_one_right
    apply Prod.ext <;> apply Subtype.ext
    · change 0 + (mkElem a b h).1 * 0 * (mkElem a b h).1ᵀ = 0; simp
    · exact mkElem_mul_self a b h
  have hcomm : (zeroSym n, mkElem i m him) * (zeroSym n, mkElem m j hmj) *
      (zeroSym n, mkElem i m him)⁻¹ * (zeroSym n, mkElem m j hmj)⁻¹ =
      (zeroSym n, mkElem i j (lt_trans him hmj)) := by
    rw [hinv, hinv]
    apply Prod.ext <;> apply Subtype.ext
    · change (((0 + _ * 0 * _) + _ * 0 * _) + _ * 0 * _) = 0; simp
    · change (mkElem i m him).1 * (mkElem m j hmj).1 * (mkElem i m him).1 * (mkElem m j hmj).1 =
        (mkElem i j (lt_trans him hmj)).1
      dsimp [mkElem]
      have h1 : Matrix.single i m (1 : ZMod 2) * Matrix.single m j 1 = Matrix.single i j 1 := by
        simp [Matrix.single_mul_single_same]
      have h2 : Matrix.single m j (1 : ZMod 2) * Matrix.single i m 1 = 0 :=
        by simp [(lt_trans him hmj).ne']
      have h3 : Matrix.single i m (1 : ZMod 2) * Matrix.single i m 1 = 0 :=
        by simp [him.ne']
      have h4 : Matrix.single i j (1 : ZMod 2) * Matrix.single i m 1 = 0 :=
        by simp [(lt_trans him hmj).ne']
      have h5 : Matrix.single m j (1 : ZMod 2) * Matrix.single m j 1 = 0 :=
        by simp [hmj.ne']
      have h6 : Matrix.single i j (1 : ZMod 2) * Matrix.single m j 1 = 0 :=
        by simp [hmj.ne']
      let I1 : Matrix (Fin n) (Fin n) (ZMod 2) := 1
      let A1 : Matrix (Fin n) (Fin n) (ZMod 2) := Matrix.single i m 1
      let B1 : Matrix (Fin n) (Fin n) (ZMod 2) := Matrix.single m j 1
      let C1 : Matrix (Fin n) (Fin n) (ZMod 2) := Matrix.single i j 1
      have h1' : A1 * B1 = C1 := h1
      have h2' : B1 * A1 = 0 := h2
      have h3' : A1 * A1 = 0 := h3
      have h4' : C1 * A1 = 0 := h4
      have h5' : B1 * B1 = 0 := h5
      have h6' : C1 * B1 = 0 := h6
      change (I1 + A1) * (I1 + B1) * (I1 + A1) * (I1 + B1) = I1 + C1
      calc (I1 + A1) * (I1 + B1) * (I1 + A1) * (I1 + B1)
          = (I1 + A1 + B1 + C1) * (I1 + A1) * (I1 + B1) := by
            congr 2; dsimp [I1]
            rw [mul_add, add_mul, add_mul, one_mul, mul_one, one_mul, h1']; abel
        _ = (I1 + B1 + C1) * (I1 + B1) := by
            congr 1; dsimp [I1]
            rw [mul_add, mul_one, add_mul, add_mul, add_mul, one_mul, h3', h2', h4',
                add_zero, add_zero, add_zero]
            have : (1 + A1 + B1 + C1) + A1 = 1 + (A1 + A1) + B1 + C1 := by abel
            rw [this, mat2_add_self, add_zero]
        _ = I1 + C1 := by
            dsimp [I1]
            rw [mul_add, mul_one, add_mul, add_mul, one_mul, h5', h6', add_zero, add_zero]
            have : (1 + B1 + C1) + B1 = 1 + (B1 + B1) + C1 := by abel
            rw [this, mat2_add_self, add_zero]
  show (zeroSym n, mkElem i j (lt_trans him hmj)) ∈ ⁅(⊤ : Subgroup (RGroup n)), ⊤⁆
  rw [← hcomm]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

private lemma sym_comm_mem {n : ℕ} (A : SymMat2 n) (X : Unitri2 n) :
    let _ : Group (RGroup n) := rGroupInstance n
    (⟨A.1 + X.1 * A.1 * X.1ᵀ, by
        rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
            Matrix.transpose_transpose, A.2, Matrix.mul_assoc]⟩, oneUni n) ∈ commutator (RGroup n) := by
  letI : Group (RGroup n) := rGroupInstance n
  show (⟨A.1 + X.1 * A.1 * X.1ᵀ, _⟩, oneUni n) ∈ commutator (RGroup n)
  let D : RGroup n :=
    (⟨A.1 + X.1 * A.1 * X.1ᵀ, by
        rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
            Matrix.transpose_transpose, A.2, Matrix.mul_assoc]⟩, oneUni n)
  have hmul : D * ((zeroSym n, X) * (A, oneUni n)) = (A, oneUni n) * (zeroSym n, X) := by
    apply Prod.ext <;> apply Subtype.ext
    · change (A.1 + X.1 * A.1 * X.1ᵀ) + 1 * (0 + X.1 * A.1 * X.1ᵀ) * (1 : Matrix (Fin n) (Fin n) (ZMod 2))ᵀ =
        A.1 + 1 * 0 * (1 : Matrix (Fin n) (Fin n) (ZMod 2))ᵀ
      simp only [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, zero_add, Matrix.mul_zero,
        add_zero, add_assoc, mat2_add_self]
    · change (1 : Matrix (Fin n) (Fin n) (ZMod 2)) * (X.1 * 1) = 1 * X.1
      simp
  have heq : D = (A, oneUni n) * (zeroSym n, X) * (A, oneUni n)⁻¹ * (zeroSym n, X)⁻¹ := by
    rw [← hmul]
    group
  show D ∈ ⁅(⊤ : Subgroup (RGroup n)), ⊤⁆
  rw [heq]
  exact Subgroup.commutator_mem_commutator (g₁ := (A, oneUni n)) (g₂ := (zeroSym n, X)) (Subgroup.mem_top _) (Subgroup.mem_top _)

private lemma abelianization_equiv (n : ℕ) (hn : 2 ≤ n) :
    let _ : Group (RGroup n) := rGroupInstance n
    Nonempty (Abelianization (RGroup n) ≃* (Fin (n + 1) → Multiplicative (ZMod 2))) := by
  letI : Group (RGroup n) := rGroupInstance n
  show Nonempty (Abelianization (RGroup n) ≃* (Fin (n + 1) → Multiplicative (ZMod 2)))
  let i1 : Fin n := ⟨n - 1, by omega⟩
  let i2 : Fin n := ⟨n - 2, by omega⟩
  have hi12 : i2 ≠ i1 := by intro h; simp only [i1, i2, Fin.ext_iff] at h; omega
  have hi21_lt : i2 < i1 := Fin.lt_def.mpr (by dsimp [i1, i2]; omega)
  let ψ : RGroup n →* (Fin (n + 1) → Multiplicative (ZMod 2)) :=
    { toFun := fun g k =>
        if k.1 = 0 then Multiplicative.ofAdd (g.1.1 i1 i1)
        else if k.1 = 1 then Multiplicative.ofAdd (g.1.1 i2 i2 + g.1.1 i2 i1)
        else Multiplicative.ofAdd (g.2.1 ⟨k.1 - 2, by omega⟩ ⟨k.1 - 1, by omega⟩)
      map_one' := by
        funext k
        split_ifs with h0 h1
        · rfl
        · change Multiplicative.ofAdd (0 + 0) = 1; simp
        · change Multiplicative.ofAdd ((1 : Matrix (Fin n) (Fin n) (ZMod 2)) ⟨k.1 - 2, _⟩ ⟨k.1 - 1, _⟩) = 1
          rw [Matrix.one_apply_ne (by intro h; simp only [Fin.ext_iff] at h; omega)]; rfl
      map_mul' := fun a b => by
        funext k
        have hXrow1 : ∀ j : Fin n, a.2.1 i1 j = if j = i1 then 1 else 0 := fun j => by
          split_ifs with hj
          · rw [hj, a.2.2.1 i1]
          · exact a.2.2.2 i1 j (lt_of_le_of_ne (Fin.le_def.mpr (by dsimp [i1]; omega)) hj)
        have hXrow2 : ∀ j : Fin n, a.2.1 i2 j =
            if j = i2 then 1 else if j = i1 then a.2.1 i2 i1 else 0 := fun j => by
          by_cases h1 : j = i2
          · simp [h1, a.2.2.1 i2]
          · by_cases h2 : j = i1
            · rw [if_neg h1, if_pos h2, h2]
            · simp [h1, h2]
              exact a.2.2.2 i2 j (by
                have : j.1 < n := j.2
                have : j.1 ≠ n - 2 := fun hh => h1 (Fin.ext hh)
                have : j.1 ≠ n - 1 := fun hh => h2 (Fin.ext hh)
                exact Fin.lt_def.mpr (by dsimp [i2]; omega))
        by_cases h0 : k.1 = 0
        · simp only [Pi.mul_apply, h0, ↓reduceIte]
          apply Multiplicative.toAdd.injective
          change (a.1.1 + a.2.1 * b.1.1 * a.2.1ᵀ) i1 i1 = a.1.1 i1 i1 + b.1.1 i1 i1
          rw [Matrix.add_apply, Matrix.mul_apply, Finset.sum_eq_single i1]
          · rw [Matrix.transpose_apply, hXrow1 i1, if_pos rfl, mul_one, Matrix.mul_apply,
                Finset.sum_eq_single i1]
            · rw [hXrow1 i1, if_pos rfl, one_mul]
            · intro q _ hq; rw [hXrow1 q, if_neg hq, zero_mul]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro p _ hp; rw [Matrix.transpose_apply, hXrow1 p, if_neg hp, mul_zero]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · by_cases h1 : k.1 = 1
          · simp only [Pi.mul_apply, h1, ↓reduceIte]
            apply Multiplicative.toAdd.injective
            change (a.1.1 + a.2.1 * b.1.1 * a.2.1ᵀ) i2 i2 +
              (a.1.1 + a.2.1 * b.1.1 * a.2.1ᵀ) i2 i1 =
              (a.1.1 i2 i2 + a.1.1 i2 i1) + (b.1.1 i2 i2 + b.1.1 i2 i1)
            set t := a.2.1 i2 i1
            have hrow2_mul : ∀ p : Fin n, (a.2.1 * b.1.1) i2 p = b.1.1 i2 p + t * b.1.1 i1 p := fun p => by
              rw [Matrix.mul_apply, ← Finset.sum_subset (s₁ := ({i2, i1} : Finset (Fin n))) (Finset.subset_univ _)]
              · rw [Finset.sum_pair hi12, a.2.2.1 i2, one_mul]
              · intro q _ hq
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
                rw [hXrow2 q, if_neg hq.1, if_neg hq.2, zero_mul]
            have hc1 : (a.2.1 * b.1.1 * a.2.1ᵀ) i2 i2 = b.1.1 i2 i2 + t * b.1.1 i1 i1 := by
              rw [Matrix.mul_apply, ← Finset.sum_subset (s₁ := ({i2, i1} : Finset (Fin n))) (Finset.subset_univ _)]
              · rw [Finset.sum_pair hi12, Matrix.transpose_apply, Matrix.transpose_apply,
                    a.2.2.1 i2, mul_one, hrow2_mul i2, hrow2_mul i1]
                have hsym : b.1.1 i1 i2 = b.1.1 i2 i1 := by
                  have := congrArg (fun M => M i2 i1) b.1.2
                  simpa [Matrix.transpose_apply] using this
                rw [hsym]
                calc b.1.1 i2 i2 + t * b.1.1 i2 i1 + (b.1.1 i2 i1 + t * b.1.1 i1 i1) * t
                    = b.1.1 i2 i2 + (t * b.1.1 i2 i1 + t * b.1.1 i2 i1) +
                      (t * t) * b.1.1 i1 i1 := by ring
                  _ = b.1.1 i2 i2 + 0 + t * b.1.1 i1 i1 := by rw [zmod2_add_self, zmod2_mul_self]
                  _ = b.1.1 i2 i2 + t * b.1.1 i1 i1 := by rw [add_zero]
              · intro q _ hq
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
                rw [Matrix.transpose_apply, hXrow2 q, if_neg hq.1, if_neg hq.2, mul_zero]
            have hc2 : (a.2.1 * b.1.1 * a.2.1ᵀ) i2 i1 = b.1.1 i2 i1 + t * b.1.1 i1 i1 := by
              rw [Matrix.mul_apply, Finset.sum_eq_single i1]
              · rw [Matrix.transpose_apply, hXrow1 i1, if_pos rfl, mul_one, hrow2_mul i1]
              · intro q _ hq; rw [Matrix.transpose_apply, hXrow1 q, if_neg hq, mul_zero]
              · intro h; exact (h (Finset.mem_univ _)).elim
            rw [Matrix.add_apply, Matrix.add_apply, hc1, hc2]
            calc a.1.1 i2 i2 + (b.1.1 i2 i2 + t * b.1.1 i1 i1) +
                  (a.1.1 i2 i1 + (b.1.1 i2 i1 + t * b.1.1 i1 i1))
                = (a.1.1 i2 i2 + a.1.1 i2 i1) + (b.1.1 i2 i2 + b.1.1 i2 i1) +
                  (t * b.1.1 i1 i1 + t * b.1.1 i1 i1) := by ring
              _ = (a.1.1 i2 i2 + a.1.1 i2 i1) + (b.1.1 i2 i2 + b.1.1 i2 i1) := by
                  rw [zmod2_add_self, add_zero]
          · simp only [Pi.mul_apply, h0, h1, ↓reduceIte]
            apply Multiplicative.toAdd.injective
            let p : Fin n := ⟨k.1 - 2, by omega⟩
            let q : Fin n := ⟨k.1 - 1, by omega⟩
            have hpq : p ≠ q := by intro h; simp only [p, q, Fin.ext_iff] at h; omega
            change (a.2.1 * b.2.1) p q = a.2.1 p q + b.2.1 p q
            rw [Matrix.mul_apply, ← Finset.sum_subset (s₁ := ({p, q} : Finset (Fin n))) (Finset.subset_univ _)]
            · rw [Finset.sum_pair hpq, a.2.2.1 p, one_mul, b.2.2.1 q, mul_one, add_comm]
            · intro r _ hr
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
              have hlt_or_gt : r.1 < p.1 ∨ q.1 < r.1 := by
                have h1' : r.1 ≠ p.1 := fun hh => hr.1 (Fin.ext hh)
                have h2' : r.1 ≠ q.1 := fun hh => hr.2 (Fin.ext hh)
                dsimp [p, q] at h1' h2' ⊢; omega
              rcases hlt_or_gt with hlt | hgt
              · rw [a.2.2.2 p r (Fin.lt_def.mpr hlt), zero_mul]
              · rw [b.2.2.2 r q (Fin.lt_def.mpr hgt), mul_zero] }
  have hψ_surj : Function.Surjective ψ := by
    intro v
    let S : SymMat2 n :=
      ⟨(Multiplicative.toAdd (v ⟨0, by omega⟩)) • (mkDiag i1).1 +
       (Multiplicative.toAdd (v ⟨1, by omega⟩)) • (mkDiag i2).1, by
        rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
            (mkDiag i1).2, (mkDiag i2).2]⟩
    let X : Unitri2 n :=
      ⟨1 + Matrix.of (fun i j : Fin n =>
          if h : j.1 = i.1 + 1 then Multiplicative.toAdd (v ⟨i.1 + 2, by have := j.2; omega⟩) else 0),
       ⟨fun i => by simp,
        fun _ _ hji => by
          rw [Matrix.add_apply, Matrix.one_apply_ne (ne_of_gt hji), zero_add, Matrix.of_apply,
              dif_neg (by have := Fin.lt_def.mp hji; omega)]⟩⟩
    refine ⟨(S, X), funext fun k => ?_⟩
    dsimp only [ψ, MonoidHom.coe_mk, OneHom.coe_mk]
    split_ifs with h0 h1
    · have hk : k = ⟨0, by omega⟩ := Fin.ext h0
      rw [hk]; apply Multiplicative.toAdd.injective
      change S.1 i1 i1 = _
      simp [S, mkDiag, hi12]
    · have hk : k = ⟨1, by omega⟩ := Fin.ext h1
      rw [hk]; apply Multiplicative.toAdd.injective
      change S.1 i2 i2 + S.1 i2 i1 = _
      simp [S, mkDiag, hi12, hi12.symm]
    · apply Multiplicative.toAdd.injective
      change X.1 ⟨k.1 - 2, by omega⟩ ⟨k.1 - 1, by omega⟩ = _
      have hidx : (⟨k.1 - 1, by omega⟩ : Fin n) = ⟨k.1 - 2 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hne : (⟨k.1 - 2, by omega⟩ : Fin n) ≠ ⟨k.1 - 2 + 1, by omega⟩ := by
        intro h; simp only [Fin.ext_iff] at h; omega
      have hk_eq : (⟨k.1 - 2 + 2, by omega⟩ : Fin (n + 1)) = k := Fin.ext (by dsimp only; omega)
      rw [hidx]
      simp only [X, Matrix.add_apply, Matrix.one_apply_ne hne, zero_add, Matrix.of_apply,
        ↓reduceDIte, hk_eq]
  let φ : Abelianization (RGroup n) →* (Fin (n + 1) → Multiplicative (ZMod 2)) :=
    Abelianization.lift ψ
  have hφ_surj : Function.Surjective φ := fun v => by
    rcases hψ_surj v with ⟨g, rfl⟩; exact ⟨Abelianization.of g, rfl⟩
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro q hq
    induction q using QuotientGroup.induction_on with | H g =>
    have hg : ψ g = 1 := hq
    change Abelianization.of g = 1
    rw [show Abelianization.of g = 1 ↔ g ∈ commutator (RGroup n) from
      QuotientGroup.eq_one_iff g]
    have hsplit_g : g = (g.1, oneUni n) * (zeroSym n, g.2) := by
      apply Prod.ext <;> apply Subtype.ext
      · change g.1.1 = g.1.1 + 1 * 0 * (1 : Matrix (Fin n) (Fin n) (ZMod 2))ᵀ; simp
      · change g.2.1 = 1 * g.2.1; simp
    rw [hsplit_g]
    apply mul_mem
    · -- Part A: (g.1, 1) ∈ commutator (RGroup n)
      have hK_zero : (zeroSym n, oneUni n) ∈ commutator (RGroup n) := one_mem _
      have hK_add : ∀ A B : SymMat2 n, (A, oneUni n) ∈ commutator (RGroup n) →
          (B, oneUni n) ∈ commutator (RGroup n) →
          (⟨A.1 + B.1, by rw [Matrix.transpose_add, A.2, B.2]⟩, oneUni n) ∈ commutator (RGroup n) := by
        intro A B hA hB
        have heq : (A, oneUni n) * (B, oneUni n) =
            (⟨A.1 + B.1, by rw [Matrix.transpose_add, A.2, B.2]⟩, oneUni n) := by
          apply Prod.ext <;> apply Subtype.ext
          · change A.1 + 1 * B.1 * (1 : Matrix (Fin n) (Fin n) (ZMod 2))ᵀ = A.1 + B.1; simp
          · change (1 : Matrix (Fin n) (Fin n) (ZMod 2)) * 1 = 1; simp
        rw [← heq]; exact mul_mem hA hB
      have hK_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → SymMat2 n),
          (∀ i ∈ s, (f i, oneUni n) ∈ commutator (RGroup n)) →
          (⟨∑ i ∈ s, (f i).1, by rw [Matrix.transpose_sum]; exact Finset.sum_congr rfl fun i _ => (f i).2⟩,
            oneUni n) ∈ commutator (RGroup n) := by
        intro ι s f hf
        classical
        induction s using Finset.induction_on with
        | empty =>
          convert hK_zero using 1; apply Prod.ext <;> apply Subtype.ext <;> simp [zeroSym]
        | @insert a s ha ih =>
          have h1 := hK_add (f a)
            ⟨∑ i ∈ s, (f i).1, by rw [Matrix.transpose_sum]; exact Finset.sum_congr rfl fun i _ => (f i).2⟩
            (hf a (Finset.mem_insert_self a s))
            (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
          convert h1 using 1; apply Prod.ext <;> apply Subtype.ext
          · simp [Finset.sum_insert ha]
          · rfl
      have hK_smul : ∀ (c : ZMod 2) (A : SymMat2 n), (A, oneUni n) ∈ commutator (RGroup n) →
          (⟨c • A.1, by rw [Matrix.transpose_smul, A.2]⟩, oneUni n) ∈ commutator (RGroup n) := by
        intro c A hA
        rcases zmod2_eq_zero_or_one c with rfl | rfl
        · convert hK_zero using 1; apply Prod.ext <;> apply Subtype.ext <;> simp [zeroSym]
        · convert hA using 1; apply Prod.ext <;> apply Subtype.ext <;> simp
      have hsym_pair_gen : ∀ (p q r : Fin n) (hpq : p < q) (hrp : r ≠ p) (hrq : r ≠ q),
          (mkSymPair p r, oneUni n) ∈ commutator (RGroup n) := by
        intro p q r hpq hrp hrq
        have hc := sym_comm_mem (mkSymPair q r) (mkElem p q hpq)
        convert hc using 1
        apply Prod.ext <;> apply Subtype.ext
        · change (mkSymPair p r).1 =
            (mkSymPair q r).1 + (mkElem p q hpq).1 * (mkSymPair q r).1 * (mkElem p q hpq).1ᵀ
          dsimp [mkSymPair, mkElem]
          rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_single]
          have hE1 : Matrix.single p q (1 : ZMod 2) * Matrix.single q r 1 = Matrix.single p r 1 := by
            simp [Matrix.single_mul_single_same]
          have hE2 : Matrix.single p q (1 : ZMod 2) * Matrix.single r q 1 = 0 :=
            by simp [hrq.symm]
          have hE3 : Matrix.single q r (1 : ZMod 2) * Matrix.single q p 1 = 0 :=
            by simp [hrq]
          have hE4 : Matrix.single r q (1 : ZMod 2) * Matrix.single q p 1 = Matrix.single r p 1 := by
            simp [Matrix.single_mul_single_same]
          have hE5 : Matrix.single p r (1 : ZMod 2) * Matrix.single q p 1 = 0 :=
            by simp [hrq]
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hE1, hE2, hE3, hE4,
            hE5, add_zero, zero_add]
          calc Matrix.single p r (1 : ZMod 2) + Matrix.single r p 1
              = 0 + (Matrix.single p r 1 + Matrix.single r p 1) := (zero_add _).symm
            _ = ((Matrix.single q r 1 + Matrix.single r q 1) + (Matrix.single q r 1 + Matrix.single r q 1)) +
                (Matrix.single p r 1 + Matrix.single r p 1) := by rw [mat2_add_self]
            _ = _ := by abel
        · rfl
      have hdiag_pair_gen : ∀ (p q : Fin n) (hpq : p < q),
          (⟨(mkDiag p).1 + (mkSymPair p q).1, by rw [Matrix.transpose_add, (mkDiag p).2, (mkSymPair p q).2]⟩,
            oneUni n) ∈ commutator (RGroup n) := by
        intro p q hpq
        have hc := sym_comm_mem (mkDiag q) (mkElem p q hpq)
        convert hc using 1
        apply Prod.ext <;> apply Subtype.ext
        · change (mkDiag p).1 + (mkSymPair p q).1 =
            (mkDiag q).1 + (mkElem p q hpq).1 * (mkDiag q).1 * (mkElem p q hpq).1ᵀ
          dsimp [mkDiag, mkSymPair, mkElem]
          rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_single]
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
            Matrix.single_mul_single_same, mul_one]
          rw [show Matrix.single q q (1 : ZMod 2) +
              (Matrix.single q q 1 + Matrix.single p q 1 + (Matrix.single q p 1 + Matrix.single p p 1)) =
              (Matrix.single q q 1 + Matrix.single q q 1) +
              (Matrix.single p p 1 + (Matrix.single p q 1 + Matrix.single q p 1)) by abel,
              mat2_add_self, zero_add]
        · rfl
      have h_i11_0 : g.1.1 i1 i1 = 0 := by
        have h := congrFun hg ⟨0, by omega⟩
        exact congrArg Multiplicative.toAdd h
      have h_i2_eq : g.1.1 i2 i2 = g.1.1 i2 i1 := by
        have h := congrFun hg ⟨1, by omega⟩
        have hadd : g.1.1 i2 i2 + g.1.1 i2 i1 = 0 := congrArg Multiplicative.toAdd h
        have := congrArg (· + g.1.1 i2 i1) hadd
        simpa [add_assoc, zmod2_add_self] using this
      have hsym_g : ∀ a b : Fin n, g.1.1 b a = g.1.1 a b := fun a b => by
        have := congrArg (fun M => M a b) g.1.2
        simpa [Matrix.transpose_apply] using this
      let S1 := Finset.univ.filter (fun i : Fin n => i.1 < n - 2)
      let S2 := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1.1 < p.2.1 ∧ p.2.1 < n - 1)
      let A1 : SymMat2 n :=
        ⟨∑ i ∈ S1, g.1.1 i i • (mkDiag i).1, by
          rw [Matrix.transpose_sum]; exact Finset.sum_congr rfl fun i _ => by rw [Matrix.transpose_smul, (mkDiag i).2]⟩
      let A2 : SymMat2 n :=
        ⟨∑ p ∈ S2, g.1.1 p.1 p.2 • (mkSymPair p.1 p.2).1, by
          rw [Matrix.transpose_sum]; exact Finset.sum_congr rfl fun p _ => by rw [Matrix.transpose_smul, (mkSymPair p.1 p.2).2]⟩
      let A3 : SymMat2 n :=
        ⟨∑ i ∈ S1, g.1.1 i i1 • (mkSymPair i i1).1, by
          rw [Matrix.transpose_sum]; exact Finset.sum_congr rfl fun i _ => by rw [Matrix.transpose_smul, (mkSymPair i i1).2]⟩
      let A4 : SymMat2 n :=
        ⟨g.1.1 i2 i2 • ((mkDiag i2).1 + (mkSymPair i2 i1).1), by
          rw [Matrix.transpose_smul, Matrix.transpose_add, (mkDiag i2).2, (mkSymPair i2 i1).2]⟩
      have hA1 : (A1, oneUni n) ∈ commutator (RGroup n) :=
        hK_sum S1 (fun i => ⟨g.1.1 i i • (mkDiag i).1, by rw [Matrix.transpose_smul, (mkDiag i).2]⟩)
          fun i hi => by
            apply hK_smul
            have hilt : i.1 < n - 2 := (Finset.mem_filter.mp hi).2
            have hi_i1 : i < i1 := Fin.lt_def.mpr (by dsimp [i1]; omega)
            have hi_i2 : i < i2 := Fin.lt_def.mpr (by dsimp [i2]; omega)
            have hd := hdiag_pair_gen i i1 hi_i1
            have hs := hsym_pair_gen i i2 i1 hi_i2 (ne_of_gt hi_i1) (ne_of_gt hi21_lt)
            convert hK_add _ _ hd hs using 1
            apply Prod.ext <;> apply Subtype.ext
            · change (mkDiag i).1 = ((mkDiag i).1 + (mkSymPair i i1).1) + (mkSymPair i i1).1
              rw [add_assoc, mat2_add_self, add_zero]
            · rfl
      have hA2 : (A2, oneUni n) ∈ commutator (RGroup n) :=
        hK_sum S2 (fun p => ⟨g.1.1 p.1 p.2 • (mkSymPair p.1 p.2).1, by rw [Matrix.transpose_smul, (mkSymPair p.1 p.2).2]⟩)
          fun p hp => by
            apply hK_smul
            have hcond := (Finset.mem_filter.mp hp).2
            exact hsym_pair_gen p.1 i1 p.2
              (Fin.lt_def.mpr (by dsimp [i1]; omega))
              (ne_of_gt (Fin.lt_def.mpr hcond.1))
              (ne_of_lt (Fin.lt_def.mpr (by dsimp [i1]; omega)))
      have hA3 : (A3, oneUni n) ∈ commutator (RGroup n) :=
        hK_sum S1 (fun i => ⟨g.1.1 i i1 • (mkSymPair i i1).1, by rw [Matrix.transpose_smul, (mkSymPair i i1).2]⟩)
          fun i hi => by
            apply hK_smul
            have hilt : i.1 < n - 2 := (Finset.mem_filter.mp hi).2
            have hi_i1 : i < i1 := Fin.lt_def.mpr (by dsimp [i1]; omega)
            have hi_i2 : i < i2 := Fin.lt_def.mpr (by dsimp [i2]; omega)
            exact hsym_pair_gen i i2 i1 hi_i2 (ne_of_gt hi_i1) (ne_of_gt hi21_lt)
      have hA4 : (A4, oneUni n) ∈ commutator (RGroup n) :=
        hK_smul _ _ (hdiag_pair_gen i2 i1 hi21_lt)
      have hge_eq : g.1.1 = A1.1 + A2.1 + A3.1 + A4.1 := by
        ext a b
        have hA1_e : A1.1 a b = if a = b ∧ a.1 < n - 2 then g.1.1 a a else 0 := by
          dsimp [A1]; rw [Matrix.sum_apply]
          by_cases h : a = b ∧ a.1 < n - 2
          · rw [if_pos h, Finset.sum_eq_single a]
            · simp [mkDiag, h.1]
            · intro i _ hia; simp [mkDiag, hia]
            · intro hn'; exact (hn' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩)).elim
          · rw [if_neg h]
            apply Finset.sum_eq_zero; intro i hi
            have hilt : i.1 < n - 2 := (Finset.mem_filter.mp hi).2
            simp only [Matrix.smul_apply, mkDiag, Matrix.single_apply, smul_eq_mul]
            split_ifs with heq
            · exfalso; exact h ⟨heq.1.symm.trans heq.2, heq.1 ▸ hilt⟩
            · simp
        have hA2_e : A2.1 a b =
            if a.1 < b.1 ∧ b.1 < n - 1 then g.1.1 a b
            else if b.1 < a.1 ∧ a.1 < n - 1 then g.1.1 b a else 0 := by
          dsimp [A2]; rw [Matrix.sum_apply]
          by_cases h1 : a.1 < b.1 ∧ b.1 < n - 1
          · rw [if_pos h1, Finset.sum_eq_single (a, b)]
            · simp [mkSymPair, Fin.ne_of_lt (Fin.lt_def.mpr h1.1)]
            · intro p hp hne
              have hc := (Finset.mem_filter.mp hp).2
              simp only [Matrix.smul_apply, Matrix.add_apply, mkSymPair, Matrix.single_apply, smul_eq_mul]
              have hne1 : ¬(p.1 = a ∧ p.2 = b) := fun hh => hne (Prod.ext hh.1 hh.2)
              have hne2 : ¬(p.2 = a ∧ p.1 = b) := fun hh => by
                have := hc.1; rw [hh.1, hh.2] at this; omega
              rw [if_neg hne1, if_neg hne2, add_zero, mul_zero]
            · intro hn'; exact (hn' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)).elim
          · rw [if_neg h1]
            by_cases h2 : b.1 < a.1 ∧ a.1 < n - 1
            · rw [if_pos h2, Finset.sum_eq_single (b, a)]
              · simp [mkSymPair, Fin.ne_of_gt (Fin.lt_def.mpr h2.1)]
              · intro p hp hne
                have hc := (Finset.mem_filter.mp hp).2
                simp only [Matrix.smul_apply, Matrix.add_apply, mkSymPair, Matrix.single_apply, smul_eq_mul]
                have hne1 : ¬(p.1 = a ∧ p.2 = b) := fun hh => by
                  have := hc.1; rw [hh.1, hh.2] at this; omega
                have hne2 : ¬(p.2 = a ∧ p.1 = b) := fun hh => hne (Prod.ext hh.2 hh.1)
                rw [if_neg hne1, if_neg hne2, add_zero, mul_zero]
              · intro hn'; exact (hn' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)).elim
            · rw [if_neg h2]
              apply Finset.sum_eq_zero; intro p hp
              have hc := (Finset.mem_filter.mp hp).2
              simp only [Matrix.smul_apply, Matrix.add_apply, mkSymPair, Matrix.single_apply, smul_eq_mul]
              have hne1 : ¬(p.1 = a ∧ p.2 = b) := fun hh => h1 (by rw [← hh.1, ← hh.2]; exact hc)
              have hne2 : ¬(p.2 = a ∧ p.1 = b) := fun hh => h2 (by rw [← hh.2, ← hh.1]; exact hc)
              rw [if_neg hne1, if_neg hne2, add_zero, mul_zero]
        have hA3_e : A3.1 a b =
            if b = i1 ∧ a.1 < n - 2 then g.1.1 a i1
            else if a = i1 ∧ b.1 < n - 2 then g.1.1 b i1 else 0 := by
          dsimp [A3]; rw [Matrix.sum_apply]
          by_cases h1 : b = i1 ∧ a.1 < n - 2
          · rw [if_pos h1, Finset.sum_eq_single a]
            · have ha1 : a ≠ i1 := by intro hh; rw [hh] at h1; dsimp [i1] at h1; omega
              simp [mkSymPair, h1.1, ha1]
            · intro i hi hia
              have hilt := (Finset.mem_filter.mp hi).2
              simp only [Matrix.smul_apply, Matrix.add_apply, mkSymPair, Matrix.single_apply, smul_eq_mul]
              have hn1 : ¬(i = a ∧ i1 = b) := fun hh => hia hh.1
              have hn2 : ¬(i1 = a ∧ i = b) := fun hh => by rw [← hh.1] at h1; dsimp [i1] at h1; omega
              rw [if_neg hn1, if_neg hn2, add_zero, mul_zero]
            · intro hn'; exact (hn' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.2⟩)).elim
          · rw [if_neg h1]
            by_cases h2 : a = i1 ∧ b.1 < n - 2
            · rw [if_pos h2, Finset.sum_eq_single b]
              · have hb1 : b ≠ i1 := by intro hh; rw [hh] at h2; dsimp [i1] at h2; omega
                simp [mkSymPair, h2.1, hb1]
              · intro i hi hib
                have hilt := (Finset.mem_filter.mp hi).2
                simp only [Matrix.smul_apply, Matrix.add_apply, mkSymPair, Matrix.single_apply, smul_eq_mul]
                have hn1 : ¬(i = a ∧ i1 = b) := fun hh => by rw [← hh.2] at h2; dsimp [i1] at h2; omega
                have hn2 : ¬(i1 = a ∧ i = b) := fun hh => hib hh.2
                rw [if_neg hn1, if_neg hn2, add_zero, mul_zero]
              · intro hn'; exact (hn' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2.2⟩)).elim
            · rw [if_neg h2]
              apply Finset.sum_eq_zero; intro i hi
              have hilt := (Finset.mem_filter.mp hi).2
              simp only [Matrix.smul_apply, Matrix.add_apply, mkSymPair, Matrix.single_apply, smul_eq_mul]
              have hn1 : ¬(i = a ∧ i1 = b) := fun hh => h1 ⟨hh.2.symm, hh.1 ▸ hilt⟩
              have hn2 : ¬(i1 = a ∧ i = b) := fun hh => h2 ⟨hh.1.symm, hh.2 ▸ hilt⟩
              rw [if_neg hn1, if_neg hn2, add_zero, mul_zero]
        have hA4_e : A4.1 a b =
            if (a = i2 ∧ b = i2) ∨ (a = i2 ∧ b = i1) ∨ (a = i1 ∧ b = i2)
            then g.1.1 i2 i2 else 0 := by
          dsimp [A4, mkDiag, mkSymPair]
          simp only [Matrix.single_apply]
          by_cases h1 : a = i2 ∧ b = i2
          · rcases h1 with ⟨rfl, rfl⟩; simp [hi12, hi12.symm]
          · by_cases h2 : a = i2 ∧ b = i1
            · rw [h2.1, h2.2]; simp [hi12, hi12.symm]
            · by_cases h3 : a = i1 ∧ b = i2
              · rw [h3.1, h3.2]; simp [hi12, hi12.symm]
              · simp [h1, h2, h3, show ¬(i2 = a ∧ i2 = b) from fun hh => h1 ⟨hh.1.symm, hh.2.symm⟩,
                  show ¬(i2 = a ∧ i1 = b) from fun hh => h2 ⟨hh.1.symm, hh.2.symm⟩,
                  show ¬(i1 = a ∧ i2 = b) from fun hh => h3 ⟨hh.1.symm, hh.2.symm⟩]
        simp only [Matrix.add_apply, hA1_e, hA2_e, hA3_e, hA4_e]
        have ha_cases : a.1 < n - 2 ∨ a = i2 ∨ a = i1 := by
          by_cases h : a.1 < n - 2
          · exact Or.inl h
          · by_cases h' : a.1 = n - 2
            · exact Or.inr (Or.inl (Fin.ext h'))
            · exact Or.inr (Or.inr (Fin.ext (by dsimp [i1]; omega)))
        have hb_cases : b.1 < n - 2 ∨ b = i2 ∨ b = i1 := by
          by_cases h : b.1 < n - 2
          · exact Or.inl h
          · by_cases h' : b.1 = n - 2
            · exact Or.inr (Or.inl (Fin.ext h'))
            · exact Or.inr (Or.inr (Fin.ext (by dsimp [i1]; omega)))
        rcases ha_cases with ha | rfl | rfl <;> rcases hb_cases with hb | rfl | rfl
        · by_cases hab : a = b
          · subst hab; simp [ha, show a ≠ i2 by intro h; rw [h] at ha; dsimp [i2] at ha; omega,
              show a ≠ i1 by intro h; rw [h] at ha; dsimp [i1] at ha; omega]
          · rcases lt_or_gt_of_ne hab with hlt | hgt
            · have hlt' : a.1 < b.1 := Fin.lt_def.mp hlt
              simp [hab, hlt', show b.1 < n - 1 by omega,
                show b ≠ i1 by intro h; rw [h] at hb; dsimp [i1] at hb; omega,
                show a ≠ i1 by intro h; rw [h] at ha; dsimp [i1] at ha; omega,
                show a ≠ i2 by intro h; rw [h] at ha; dsimp [i2] at ha; omega]
            · have hgt' : b.1 < a.1 := Fin.lt_def.mp hgt
              simp [hab, hgt', show ¬(a.1 < b.1) by omega, show a.1 < n - 1 by omega,
                show b ≠ i1 by intro h; rw [h] at hb; dsimp [i1] at hb; omega,
                show a ≠ i1 by intro h; rw [h] at ha; dsimp [i1] at ha; omega,
                show a ≠ i2 by intro h; rw [h] at ha; dsimp [i2] at ha; omega, hsym_g a b]
        · have hne : a ≠ i2 := by intro h; rw [h] at ha; dsimp [i2] at ha; omega
          simp [hne, show a.1 < i2.1 by dsimp [i2]; omega, show i2.1 < n - 1 by dsimp [i2]; omega,
            show a ≠ i1 by intro h; rw [h] at ha; dsimp [i1] at ha; omega, hi12]
        · have hne1 : a ≠ i1 := by intro h; rw [h] at ha; dsimp [i1] at ha; omega
          have hne2 : a ≠ i2 := by intro h; rw [h] at ha; dsimp [i2] at ha; omega
          simp [hne1, hne2, ha, show ¬(i1.1 < n - 1) by dsimp [i1]; omega,
            show ¬(i1.1 < a.1) by dsimp [i1]; omega]
        · have hne : i2 ≠ b := by intro h; rw [← h] at hb; dsimp [i2] at hb; omega
          simp [hne, hne.symm, show b.1 < i2.1 by dsimp [i2]; omega, show i2.1 < n - 1 by dsimp [i2]; omega,
            show ¬(i2.1 < b.1) by dsimp [i2]; omega,
            show b ≠ i1 by intro h; rw [h] at hb; dsimp [i1] at hb; omega, hi12, hsym_g i2 b]
        · simp [show ¬(i2.1 < n - 2) by dsimp [i2]; omega, hi12]
        · simp [show ¬(i2.1 < n - 2) by dsimp [i2]; omega,
            show ¬(i1.1 < n - 1) by dsimp [i1]; omega,
            show ¬(i1.1 < n - 2) by dsimp [i1]; omega,
            show ¬(i1.1 < i2.1) by dsimp [i1, i2]; omega, hi12, h_i2_eq]
        · have hne1 : i1 ≠ b := by intro h; rw [← h] at hb; dsimp [i1] at hb; omega
          have hne2 : b ≠ i2 := by intro h; rw [h] at hb; dsimp [i2] at hb; omega
          simp [hne1, hne2, hb, show ¬(i1.1 < n - 2) by dsimp [i1]; omega,
            show ¬(i1.1 < n - 1) by dsimp [i1]; omega,
            show ¬(i1.1 < b.1) by dsimp [i1]; omega, hi12.symm, hsym_g i1 b]
        · simp [show ¬(i1.1 < n - 2) by dsimp [i1]; omega,
            show ¬(i2.1 < n - 2) by dsimp [i2]; omega,
            show ¬(i1.1 < n - 1) by dsimp [i1]; omega,
            show ¬(i1.1 < i2.1) by dsimp [i1, i2]; omega, hi12.symm, h_i2_eq, hsym_g i1 i2]
        · simp [show ¬(i1.1 < n - 2) by dsimp [i1]; omega,
            show ¬(i1.1 < n - 1) by dsimp [i1]; omega, hi12.symm, h_i11_0]
      have htot := hK_add _ _ (hK_add _ _ (hK_add _ _ hA1 hA2) hA3) hA4
      convert htot using 1
      apply Prod.ext <;> apply Subtype.ext
      · exact hge_eq
      · rfl
    · -- Part B: (0, g.2) ∈ commutator (RGroup n)
      have hU_mem : ∀ (Y : Unitri2 n),
          (∀ i j : Fin n, i.1 < j.1 → j.1 < i.1 + 2 → Y.1 i j = 0) →
          (zeroSym n, Y) ∈ commutator (RGroup n) := by
        -- Induct on d = n - k for k = 2..n
        have hstep_all : ∀ (d k : ℕ), 2 ≤ k → n - k = d → ∀ Y : Unitri2 n,
            (∀ i j : Fin n, i.1 < j.1 → j.1 < i.1 + k → Y.1 i j = 0) →
            (zeroSym n, Y) ∈ commutator (RGroup n) := by
          intro d
          induction d with
          | zero =>
            intro k hk hdk Y hY
            have hkn : n ≤ k := by omega
            have hY1 : Y = oneUni n := by
              apply Subtype.ext; ext i j
              rcases lt_trichotomy i j with hlt | rfl | hgt
              · have hlt' : i.1 < j.1 := Fin.lt_def.mp hlt
                exact (hY i j hlt' (by omega)).trans (Matrix.one_apply_ne (ne_of_lt hlt)).symm
              · exact (Y.2.1 i).trans (Matrix.one_apply_eq i).symm
              · exact (Y.2.2 i j hgt).trans (Matrix.one_apply_ne (ne_of_gt hgt)).symm
            rw [hY1]; exact one_mem _
          | succ d ih =>
            intro k hk hdk Y hY
            have hkn : k < n := by omega
            -- Clear diagonal k row by row using left multiplication by mkElem ⟨c,_⟩ ⟨c+k,_⟩
            have hclear : ∀ (r c : ℕ), n - c = r → ∀ Z : Unitri2 n,
                (∀ i j : Fin n, i.1 < j.1 → j.1 < i.1 + k → Z.1 i j = 0) →
                (∀ i : Fin n, i.1 < c → ∀ h : i.1 + k < n, Z.1 i ⟨i.1 + k, h⟩ = 0) →
                (zeroSym n, Z) ∈ commutator (RGroup n) := by
              intro r
              induction r with
              | zero =>
                intro c hcr Z hZ hZc
                apply ih (k + 1) (by omega) (by omega) Z
                intro i j hij hjk
                by_cases hlt : j.1 < i.1 + k
                · exact hZ i j hij hlt
                · have hbound : i.1 + k < n := by have := j.2; omega
                  have hj_eq : j = ⟨i.1 + k, hbound⟩ := Fin.ext (by dsimp only; omega)
                  rw [hj_eq]
                  exact hZc i (by have := i.2; omega) hbound
              | succ r ihr =>
                intro c hcr Z hZ hZc
                have hcn : c < n := by omega
                by_cases hck : c + k < n
                · let p : Fin n := ⟨c, hcn⟩
                  let q : Fin n := ⟨c + k, hck⟩
                  have hpq : p < q := Fin.lt_def.mpr (by dsimp [p, q]; omega)
                  rcases zmod2_eq_zero_or_one (Z.1 p q) with h0 | h1
                  · apply ihr (c + 1) (by omega) Z hZ
                    intro i hi h
                    by_cases hic : i.1 = c
                    · have hip : i = p := Fin.ext hic
                      subst hip; exact h0
                    · exact hZc i (by omega) h
                  · let E := mkElem p q hpq
                    let Z' : Unitri2 n :=
                      ⟨E.1 * Z.1, (⟨E, Z⟩ : Unitri2 n × Unitri2 n) |> fun _ => by
                        have := ((zeroSym n, E) * (zeroSym n, Z)).2.2
                        exact this⟩
                    have hmul_eq : (zeroSym n, Z) = (zeroSym n, E) * (zeroSym n, Z') := by
                      apply Prod.ext <;> apply Subtype.ext
                      · change 0 = 0 + E.1 * 0 * E.1ᵀ; simp
                      · change Z.1 = E.1 * (E.1 * Z.1)
                        rw [← Matrix.mul_assoc, mkElem_mul_self p q hpq, Matrix.one_mul]
                    rw [hmul_eq]
                    apply mul_mem
                    · exact mkElem_comm_mem p ⟨c + 1, by omega⟩ q
                        (Fin.lt_def.mpr (by dsimp [p]; omega))
                        (Fin.lt_def.mpr (by dsimp [q]; omega))
                    · have hZ'_entry : ∀ i j : Fin n,
                          Z'.1 i j = Z.1 i j + (if i = p then Z.1 q j else 0) := by
                        intro i j
                        change ((1 + Matrix.single p q (1 : ZMod 2)) * Z.1) i j = _
                        rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply]
                        congr 1
                        rw [Matrix.mul_apply, Finset.sum_eq_single q]
                        · simp only [Matrix.single_apply]
                          by_cases hip : i = p <;> simp [hip, Ne.symm]
                        · intro t _ htq
                          simp [Ne.symm htq]
                        · intro h; exact (h (Finset.mem_univ q)).elim
                      apply ihr (c + 1) (by omega) Z'
                      · intro i j hij hjk
                        rw [hZ'_entry, hZ i j hij hjk, zero_add]
                        split_ifs with hip
                        · subst hip
                          exact Z.2.2 q j (Fin.lt_def.mpr (by dsimp [p, q] at hjk ⊢; omega))
                        · rfl
                      · intro i hi h
                        rw [hZ'_entry]
                        by_cases hip : i = p
                        · subst hip
                          have hjeq : (⟨p.1 + k, h⟩ : Fin n) = q := rfl
                          rw [hjeq, h1, if_pos rfl, Z.2.1 q, zmod2_add_self]
                        · rw [if_neg hip, add_zero]
                          exact hZc i (by have : i.1 ≠ c := fun hh => hip (Fin.ext hh); omega) h
                · apply ihr (c + 1) (by omega) Z hZ
                  intro i hi h; exact hZc i (by omega) h
            exact hclear n 0 (by omega) Y hY (fun i hi => (Nat.not_lt_zero _ hi).elim)
        intro Y hY; exact hstep_all (n - 2) 2 (le_refl 2) rfl Y hY
      apply hU_mem g.2
      intro i j hij hjk
      have h := congrFun hg ⟨i.1 + 2, by omega⟩
      have hval : g.2.1 ⟨i.1 + 2 - 2, by omega⟩ ⟨i.1 + 2 - 1, by omega⟩ = 0 := by
        have h1 : ¬(i.1 + 2 = 0) := by omega
        have h2 : ¬(i.1 + 2 = 1) := by omega
        simp only [ψ, MonoidHom.coe_mk, OneHom.coe_mk, h1, h2, ↓reduceIte] at h
        exact congrArg Multiplicative.toAdd h
      have hj : j = ⟨i.1 + 2 - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hi : i = ⟨i.1 + 2 - 2, by omega⟩ := Fin.ext (by dsimp only; omega)
      calc g.2.1 i j = g.2.1 ⟨i.1 + 2 - 2, by omega⟩ ⟨i.1 + 2 - 1, by omega⟩ :=
            congrArg₂ g.2.1 hi hj
        _ = 0 := hval
  exact ⟨MulEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩⟩

-- Schur's lemma for complex irreducible finite-dimensional representations
private lemma schur_scalar {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) [Representation.IsIrreducible ρ]
    (hV : Nontrivial V) (f : Representation.IntertwiningMap ρ ρ) :
    ∃ c : ℂ, ∀ v : V, f v = c • v := by
  rcases Module.End.exists_eigenvalue f.toLinearMap with ⟨c, hc⟩
  rcases hc.exists_hasEigenvector with ⟨v, hv⟩
  let g : Representation.IntertwiningMap ρ ρ := f - c • Representation.IntertwiningMap.id ρ
  have hg_v : g v = 0 := by
    change f.toLinearMap v - c • v = 0
    rw [hv.apply_eq_smul, sub_self]
  have hnot_bij : ¬ Function.Bijective g := fun hb =>
    hv.2 (hb.1 (hg_v.trans (map_zero g).symm))
  have hg0 : g = 0 := (Representation.IsIrreducible.bijective_or_eq_zero g).resolve_left hnot_bij
  refine ⟨c, fun w => ?_⟩
  have : f w - c • w = 0 := congrArg (fun h : Representation.IntertwiningMap ρ ρ => h w) hg0
  exact sub_eq_zero.mp this

-- Every odd-degree irreducible complex representation of a finite 2-group is 1-dimensional
private lemma odd_irrep_finrank_one {G V : Type} [Group G] [Finite G] (hG : IsPGroup 2 G)
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) [Representation.IsIrreducible ρ]
    (hodd : Odd (Module.finrank ℂ V)) :
    Module.finrank ℂ V = 1 := by
  have hVpos : 0 < Module.finrank ℂ V := by rcases hodd with ⟨k, hk⟩; omega
  have hVnt : Nontrivial V := Module.nontrivial_of_finrank_pos hVpos
  -- Pass to faithful quotient Q := G ⧸ ρ.ker
  let Q := G ⧸ ρ.ker
  have hQ_p : IsPGroup 2 Q := hG.to_quotient ρ.ker
  let ρ' : Representation ℂ Q V :=
    QuotientGroup.lift ρ.ker ρ (fun _ hg => hg)
  have hρ'_faith : Function.Injective ρ' := by
    rw [injective_iff_map_eq_one]
    intro q hq
    induction q using QuotientGroup.induction_on with | H g =>
    exact (QuotientGroup.eq_one_iff g).mpr hq
  let subIso : Subrepresentation ρ' ≃o Subrepresentation ρ :=
    { toFun := fun W => ⟨W.toSubmodule, fun g _ hv => W.apply_mem_toSubmodule (QuotientGroup.mk g) hv⟩
      invFun := fun W => ⟨W.toSubmodule, fun q _ hv => by
        induction q using QuotientGroup.induction_on with | H g => exact W.apply_mem_toSubmodule g hv⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  have hρ'_irr : Representation.IsIrreducible ρ' :=
    subIso.isSimpleOrder_iff.mpr inferInstance
  -- Show Q is commutative
  have hQ_comm : ∀ x y : Q, x * y = y * x := by
    by_contra hnc
    push Not at hnc
    let Z : Subgroup Q := Subgroup.center Q
    have hQZ_nt : Nontrivial (Q ⧸ Z) := by
      rcases hnc with ⟨x, y, hxy⟩
      refine ⟨QuotientGroup.mk x, 1, fun h1 => hxy ?_⟩
      have hxZ : x ∈ Z := (QuotientGroup.eq_one_iff x).mp h1
      exact (Subgroup.mem_center_iff.mp hxZ y).symm
    have hQZ_p : IsPGroup 2 (Q ⧸ Z) := hQ_p.to_quotient Z
    have hZ2_nt : Nontrivial (Subgroup.center (Q ⧸ Z)) := hQZ_p.center_nontrivial
    rcases exists_ne (1 : Subgroup.center (Q ⧸ Z)) with ⟨⟨abar0, habar0_mem⟩, habar0_ne⟩
    have habar0_ne1 : abar0 ≠ 1 := fun h => habar0_ne (Subtype.ext h)
    rcases hQZ_p abar0 with ⟨r, hr⟩
    have hr_pos : 0 < r := by
      by_contra h0; push Not at h0; interval_cases r; simp at hr; exact habar0_ne1 hr
    -- Get element abar of exact order 2 in Z(Q / Z)
    set k := orderOf abar0
    have hk_ne1 : k ≠ 1 := fun h => habar0_ne1 (orderOf_eq_one_iff.mp h)
    have hk_dvd : k ∣ 2 ^ r := orderOf_dvd_iff_pow_eq_one.mpr hr
    have hk_even : 2 ∣ k := by
      rcases (Nat.dvd_prime_pow Nat.prime_two).mp hk_dvd with ⟨s, _, hs⟩
      rw [hs]; exact dvd_pow_self 2 (by intro h0; subst h0; simp at hs; exact hk_ne1 hs)
    let abar : Q ⧸ Z := abar0 ^ (k / 2)
    have habar_mem : abar ∈ Subgroup.center (Q ⧸ Z) := pow_mem habar0_mem _
    have habar_sq : abar ^ 2 = 1 := by
      dsimp [abar]; rw [← pow_mul, Nat.div_mul_cancel hk_even, pow_orderOf_eq_one]
    have habar_ne1 : abar ≠ 1 := by
      intro h1
      have hkd : k ∣ k / 2 := orderOf_dvd_iff_pow_eq_one.mpr h1
      have hk_pos : 0 < k := Nat.pos_of_ne_zero (by intro h0; rw [h0] at hk_dvd; exact pow_ne_zero r (by decide) (eq_zero_of_zero_dvd hk_dvd))
      have : k ≤ k / 2 := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hk_pos hk_even) (by decide)) hkd
      omega
    -- Lift abar to a : Q
    have ha_rep : ∃ a : Q, QuotientGroup.mk a = abar := by
      induction abar using QuotientGroup.induction_on with | H a => exact ⟨a, rfl⟩
    rcases ha_rep with ⟨a, ha⟩
    have ha_notZ : a ∉ Z := fun h => habar_ne1 (by rw [← ha]; exact (QuotientGroup.eq_one_iff a).mpr h)
    have ha2_Z : a ^ 2 ∈ Z := (QuotientGroup.eq_one_iff (a ^ 2)).mp (by rw [QuotientGroup.mk_pow, ha, habar_sq])
    -- Every z ∈ Z acts by a scalar χ z
    have hcenter_sc : ∀ z ∈ Z, ∃ c : ℂ, ∀ v : V, ρ' z v = c • v := fun z hz => by
      let fz : Representation.IntertwiningMap ρ' ρ' :=
        { toLinearMap := ρ' z
          isIntertwining' := fun g => by
            ext v
            change ρ' z (ρ' g v) = ρ' g (ρ' z v)
            rw [show ρ' z (ρ' g v) = ρ' (z * g) v by rw [map_mul]; rfl,
                show ρ' g (ρ' z v) = ρ' (g * z) v by rw [map_mul]; rfl,
                Subgroup.mem_center_iff.mp hz g] }
      exact schur_scalar ρ' hVnt fz
    choose χ hχ using fun z : Z => hcenter_sc z.1 z.2
    have hχ_mul : ∀ z₁ z₂ : Z, χ (z₁ * z₂) = χ z₁ * χ z₂ := fun z₁ z₂ => by
      rcases exists_ne (0 : V) with ⟨v, hv⟩
      have h1 : ρ' (z₁ * z₂) v = χ (z₁ * z₂) • v := hχ (z₁ * z₂) v
      have h2 : ρ' (z₁ * z₂) v = (χ z₁ * χ z₂) • v := by
        rw [map_mul]; change ρ' z₁ (ρ' z₂ v) = _
        rw [hχ z₂ v, map_smul, hχ z₁ v, smul_smul, mul_comm]
      exact smul_left_injective ℂ hv (show χ (z₁ * z₂) • v = (χ z₁ * χ z₂) • v from h1.symm.trans h2)
    have hχ_one : χ 1 = 1 := by
      rcases exists_ne (0 : V) with ⟨v, hv⟩
      have h1 : ρ' 1 v = χ 1 • v := hχ 1 v
      rw [map_one] at h1
      exact (smul_left_injective ℂ hv (h1.symm.trans (one_smul ℂ v).symm))
    have hc_ne0 : χ ⟨a ^ 2, ha2_Z⟩ ≠ 0 := by
      intro h0
      rcases exists_ne (0 : V) with ⟨v, hv⟩
      have h1 : ρ' (a ^ 2) v = 0 := by rw [hχ ⟨a ^ 2, ha2_Z⟩ v, h0, zero_smul]
      have h2 : ρ' ((a ^ 2)⁻¹) (ρ' (a ^ 2) v) = v := by
        rw [show ρ' ((a ^ 2)⁻¹) (ρ' (a ^ 2) v) = ρ' ((a ^ 2)⁻¹ * a ^ 2) v by rw [map_mul]; rfl,
            inv_mul_cancel, map_one]; rfl
      rw [h1, map_zero] at h2
      exact hv h2.symm
    -- Pick μ : ℂ with μ^2 = χ(a^2)
    rcases IsAlgClosed.exists_pow_nat_eq (χ ⟨a ^ 2, ha2_Z⟩) (show 0 < 2 by decide) with ⟨μ, hμ⟩
    have hμ_ne0 : μ ≠ 0 := fun h0 => hc_ne0 (by rw [← hμ, h0]; simp)
    -- Split V = Vp ⊕ Vm
    let Vp : Submodule ℂ V := LinearMap.ker (ρ' a - μ • LinearMap.id)
    let Vm : Submodule ℂ V := LinearMap.ker (ρ' a + μ • LinearMap.id)
    have hdisj : Disjoint Vp Vm := by
      rw [Submodule.disjoint_def]
      intro v hvp hvm
      have h1 : ρ' a v = μ • v := sub_eq_zero.mp hvp
      have h2 : ρ' a v = -(μ • v) := eq_neg_of_add_eq_zero_left hvm
      have h3 : (2 * μ) • v = 0 := by
        rw [two_mul, add_smul]
        have := h1.symm.trans h2
        exact add_eq_zero_iff_eq_neg.mpr this
      exact (smul_eq_zero.mp h3).resolve_left (mul_ne_zero (by norm_num) hμ_ne0)
    have hsup : Vp ⊔ Vm = ⊤ := by
      rw [eq_top_iff]; intro v _
      let vp := (2 * μ)⁻¹ • (ρ' a v + μ • v)
      let vm := (2 * μ)⁻¹ • (μ • v - ρ' a v)
      have ha2v : ρ' a (ρ' a v) = (μ ^ 2) • v := by
        have : ρ' a (ρ' a v) = ρ' (a ^ 2) v := by rw [sq, map_mul]; rfl
        rw [this, hχ ⟨a ^ 2, ha2_Z⟩ v, hμ]
      have hvp_mem : vp ∈ Vp := by
        change ρ' a vp - μ • vp = 0
        dsimp [vp]
        rw [map_smul, map_add, map_smul, ha2v, smul_comm μ (2 * μ)⁻¹, ← smul_sub]
        have : μ ^ 2 • v + μ • ρ' a v - μ • (ρ' a v + μ • v) = 0 := by
          rw [smul_add, smul_smul, ← sq]; abel
        rw [this, smul_zero]
      have hvm_mem : vm ∈ Vm := by
        change ρ' a vm + μ • vm = 0
        dsimp [vm]
        rw [map_smul, map_sub, map_smul, ha2v, smul_comm μ (2 * μ)⁻¹, ← smul_add]
        have : μ • ρ' a v - μ ^ 2 • v + μ • (μ • v - ρ' a v) = 0 := by
          rw [smul_sub, smul_smul, ← sq]; abel
        rw [this, smul_zero]
      have hsum : vp + vm = v := by
        dsimp [vp, vm]; rw [← smul_add]
        have : ρ' a v + μ • v + (μ • v - ρ' a v) = (2 * μ) • v := by
          rw [two_mul, add_smul]; abel
        rw [this, smul_smul, inv_mul_cancel₀ (mul_ne_zero (by norm_num) hμ_ne0), one_smul]
      rw [← hsum]
      exact Submodule.add_mem_sup hvp_mem hvm_mem
    have hVp_ne : Vp ≠ ⊥ := by
      intro hbot
      have hVm_top : Vm = ⊤ := by rwa [hbot, bot_sup_eq] at hsup
      have ha_sc : ∀ v : V, ρ' a v = (-μ) • v := fun v => by
        have hv : v ∈ Vm := by rw [hVm_top]; trivial
        have h0 : ρ' a v + μ • v = 0 := hv
        rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h0
      apply ha_notZ
      rw [Subgroup.mem_center_iff]; intro g
      apply hρ'_faith; ext v
      rw [map_mul, map_mul]; change ρ' g (ρ' a v) = ρ' a (ρ' g v)
      rw [ha_sc v, map_smul, ha_sc (ρ' g v)]
    have hVm_ne : Vm ≠ ⊥ := by
      intro hbot
      have hVp_top : Vp = ⊤ := by rwa [hbot, sup_bot_eq] at hsup
      have ha_sc : ∀ v : V, ρ' a v = μ • v := fun v => by
        have hv : v ∈ Vp := by rw [hVp_top]; trivial
        exact sub_eq_zero.mp hv
      apply ha_notZ
      rw [Subgroup.mem_center_iff]; intro g
      apply hρ'_faith; ext v
      rw [map_mul, map_mul]; change ρ' g (ρ' a v) = ρ' a (ρ' g v)
      rw [ha_sc v, map_smul, ha_sc (ρ' g v)]
    -- For every g ∈ Q, g⁻¹ a g = z_g * a with z_g ∈ Z and χ(z_g) = ±1
    have hconj : ∀ g : Q, ∃ z : Z, g⁻¹ * a * g = z.1 * a ∧ (χ z = 1 ∨ χ z = -1) := fun g => by
      have hz_mem : g⁻¹ * a * g * a⁻¹ ∈ Z := by
        apply (QuotientGroup.eq_one_iff _).mp
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
            QuotientGroup.mk_inv, QuotientGroup.mk_inv, ha]
        have hc := Subgroup.mem_center_iff.mp habar_mem (QuotientGroup.mk g)⁻¹
        rw [hc]; group
      let z : Z := ⟨g⁻¹ * a * g * a⁻¹, hz_mem⟩
      have hzeq : g⁻¹ * a * g = z.1 * a := by dsimp [z]; group
      have hz2 : z * z = 1 := by
        apply Subtype.ext
        change z.1 * z.1 = 1
        have h1 : g⁻¹ * a ^ 2 * g = a ^ 2 := by
          have := Subgroup.mem_center_iff.mp ha2_Z g
          calc g⁻¹ * a ^ 2 * g = g⁻¹ * (g * a ^ 2) := by rw [this, mul_assoc]
            _ = a ^ 2 := by group
        have h2 : g⁻¹ * a ^ 2 * g = (z.1 * z.1) * a ^ 2 := by
          calc g⁻¹ * a ^ 2 * g = (g⁻¹ * a * g) * (g⁻¹ * a * g) := by rw [sq]; group
            _ = (z.1 * a) * (z.1 * a) := by rw [hzeq]
            _ = z.1 * (a * z.1) * a := by group
            _ = z.1 * (z.1 * a) * a := by rw [Subgroup.mem_center_iff.mp z.2 a]
            _ = (z.1 * z.1) * a ^ 2 := by rw [sq]; group
        exact mul_right_cancel (h2.symm.trans (h1.trans (one_mul _).symm))
      have hχ2 : χ z * χ z = 1 := by rw [← hχ_mul, hz2, hχ_one]
      have hpm : χ z = 1 ∨ χ z = -1 := by
        have := mul_self_eq_one_iff.mp hχ2; exact this
      exact ⟨z, hzeq, hpm⟩
    -- Either every g fixes Vp (contradicting irreducibility) or some g swaps Vp ↔ Vm (contradicting odd finrank)
    by_cases hall : ∀ g : Q, ∀ v ∈ Vp, ρ' g v ∈ Vp
    · have htop_or_bot : (⟨Vp, fun g _ hv => hall g _ hv⟩ : Subrepresentation ρ') = ⊥ ∨ (⟨Vp, fun g _ hv => hall g _ hv⟩ : Subrepresentation ρ') = ⊤ := eq_bot_or_eq_top _
      rcases htop_or_bot with hb | ht
      · exact hVp_ne (congrArg Subrepresentation.toSubmodule hb)
      · apply hVm_ne
        have ht' : Vp = ⊤ := congrArg Subrepresentation.toSubmodule ht
        rw [ht', top_disjoint] at hdisj
        exact hdisj
    · push Not at hall
      rcases hall with ⟨g, v₀, hv₀, hnot_vp⟩
      rcases hconj g with ⟨z, hzeq, hpm⟩
      have ha_g : a * g = g * (z.1 * a) := by
        calc a * g = g * (g⁻¹ * a * g) := by group
          _ = g * (z.1 * a) := by rw [hzeq]
      have hz_inv : z.1⁻¹ = z.1 := by
        have h1 : g⁻¹ * a ^ 2 * g = a ^ 2 := by
          have := Subgroup.mem_center_iff.mp ha2_Z g
          calc g⁻¹ * a ^ 2 * g = g⁻¹ * (g * a ^ 2) := by rw [this, mul_assoc]
            _ = a ^ 2 := by group
        have h2 : g⁻¹ * a ^ 2 * g = (z.1 * z.1) * a ^ 2 := by
          calc g⁻¹ * a ^ 2 * g = (g⁻¹ * a * g) * (g⁻¹ * a * g) := by rw [sq]; group
            _ = (z.1 * a) * (z.1 * a) := by rw [hzeq]
            _ = z.1 * (a * z.1) * a := by group
            _ = z.1 * (z.1 * a) * a := by rw [Subgroup.mem_center_iff.mp z.2 a]
            _ = (z.1 * z.1) * a ^ 2 := by rw [sq]; group
        have hsq : z.1 * z.1 = 1 := mul_right_cancel (h2.symm.trans (h1.trans (one_mul _).symm))
        exact inv_eq_of_mul_eq_one_right hsq
      have ha_ginv : a * g⁻¹ = g⁻¹ * (z.1 * a) := by
        have hcomm_z : g⁻¹ * z.1 = z.1 * g⁻¹ := Subgroup.mem_center_iff.mp z.2 g⁻¹
        calc a * g⁻¹ = g⁻¹ * (g * a * g⁻¹) := by group
          _ = g⁻¹ * (z.1 * a) := by
            congr 1
            have := congrArg (fun x => g * x * g⁻¹) hzeq
            have hl : g * (g⁻¹ * a * g) * g⁻¹ = a := by group
            rw [hl] at this
            have hr : g * (z.1 * a) * g⁻¹ = z.1 * (g * a * g⁻¹) := by
              calc g * (z.1 * a) * g⁻¹ = (g * z.1) * a * g⁻¹ := by group
                _ = (z.1 * g) * a * g⁻¹ := by rw [Subgroup.mem_center_iff.mp z.2 g]
                _ = z.1 * (g * a * g⁻¹) := by group
            rw [hr] at this
            have := congrArg (z.1⁻¹ * ·) this
            calc g * a * g⁻¹ = z.1⁻¹ * (z.1 * (g * a * g⁻¹)) := by group
              _ = z.1⁻¹ * a := by rw [← this]
              _ = z.1 * a := by rw [hz_inv]
      have hswap : χ z = -1 := by
        rcases hpm with h1 | hm1
        · exfalso; apply hnot_vp
          change ρ' a (ρ' g v₀) - μ • ρ' g v₀ = 0
          have hcomp : ρ' a (ρ' g v₀) = ρ' g (ρ' (z.1 * a) v₀) := by
            rw [show ρ' a (ρ' g v₀) = ρ' (a * g) v₀ by rw [map_mul]; rfl,
                show ρ' g (ρ' (z.1 * a) v₀) = ρ' (g * (z.1 * a)) v₀ by rw [map_mul ρ' g (z.1 * a)]; rfl, ha_g]
          rw [hcomp, map_mul]; change ρ' g (ρ' z.1 (ρ' a v₀)) - μ • ρ' g v₀ = 0
          rw [sub_eq_zero.mp hv₀]
          simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul, hχ z v₀, h1, one_smul, sub_self]
        · exact hm1
      have hmap_pm : ∀ v ∈ Vp, ρ' g v ∈ Vm := fun v hv => by
        change ρ' a (ρ' g v) + μ • ρ' g v = 0
        have hcomp : ρ' a (ρ' g v) = ρ' g (ρ' (z.1 * a) v) := by
          rw [show ρ' a (ρ' g v) = ρ' (a * g) v by rw [map_mul]; rfl,
              show ρ' g (ρ' (z.1 * a) v) = ρ' (g * (z.1 * a)) v by rw [map_mul ρ' g (z.1 * a)]; rfl, ha_g]
        rw [hcomp, map_mul]; change ρ' g (ρ' z.1 (ρ' a v)) + μ • ρ' g v = 0
        rw [sub_eq_zero.mp hv]
        simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul, hχ z v, hswap, smul_smul]
        rw [show μ * (-1 : ℂ) = -μ by ring, neg_smul, neg_add_cancel]
      have hmap_mp : ∀ v ∈ Vm, ρ' g⁻¹ v ∈ Vp := fun v hv => by
        change ρ' a (ρ' g⁻¹ v) - μ • ρ' g⁻¹ v = 0
        have hcomp : ρ' a (ρ' g⁻¹ v) = ρ' g⁻¹ (ρ' (z.1 * a) v) := by
          rw [show ρ' a (ρ' g⁻¹ v) = ρ' (a * g⁻¹) v by rw [map_mul]; rfl,
              show ρ' g⁻¹ (ρ' (z.1 * a) v) = ρ' (g⁻¹ * (z.1 * a)) v by rw [map_mul ρ' g⁻¹ (z.1 * a)]; rfl, ha_ginv]
        rw [hcomp, map_mul]; change ρ' g⁻¹ (ρ' z.1 (ρ' a v)) - μ • ρ' g⁻¹ v = 0
        rw [eq_neg_of_add_eq_zero_left hv]
        simp only [LinearMap.smul_apply, LinearMap.id_apply, map_neg, map_smul, hχ z v, hswap,
          neg_smul, smul_neg, neg_neg, one_smul, sub_self]
      -- ρ' g restricts to a linear equivalence Vp ≃ₗ[ℂ] Vm
      let e : Vp ≃ₗ[ℂ] Vm :=
        { toFun := fun v => ⟨ρ' g v.1, hmap_pm v.1 v.2⟩
          invFun := fun v => ⟨ρ' g⁻¹ v.1, hmap_mp v.1 v.2⟩
          left_inv := fun v => Subtype.ext (by
            dsimp only
            rw [show ρ' g⁻¹ (ρ' g v.1) = ρ' (g⁻¹ * g) v.1 by rw [map_mul]; rfl, inv_mul_cancel, map_one]; rfl)
          right_inv := fun v => Subtype.ext (by
            dsimp only
            rw [show ρ' g (ρ' g⁻¹ v.1) = ρ' (g * g⁻¹) v.1 by rw [map_mul]; rfl, mul_inv_cancel, map_one]; rfl)
          map_add' := fun u v => Subtype.ext (map_add (ρ' g) u.1 v.1)
          map_smul' := fun c v => Subtype.ext (map_smul (ρ' g) c v.1) }
      have hdim_eq : Module.finrank ℂ Vp = Module.finrank ℂ Vm := e.finrank_eq
      have hdim_sum := Submodule.finrank_sup_add_finrank_inf_eq Vp Vm
      rw [hsup, hdisj.eq_bot, finrank_top, finrank_bot, add_zero, hdim_eq] at hdim_sum
      rcases hodd with ⟨m, hm⟩
      omega
  -- Q is commutative, so every ρ' q is a scalar, hence finrank V = 1
  have hQ_sc : ∀ q : Q, ∃ c : ℂ, ∀ v : V, ρ' q v = c • v := fun q => by
    let fq : Representation.IntertwiningMap ρ' ρ' :=
      { toLinearMap := ρ' q
        isIntertwining' := fun g => by
          ext v; rw [LinearMap.comp_apply, LinearMap.comp_apply,
            show ρ' q (ρ' g v) = ρ' (q * g) v by rw [map_mul]; rfl,
            show ρ' g (ρ' q v) = ρ' (g * q) v by rw [map_mul]; rfl, hQ_comm q g] }
    exact schur_scalar ρ' hVnt fq
  rcases exists_ne (0 : V) with ⟨v₀, hv₀⟩
  let L : Submodule ℂ V := Submodule.span ℂ {v₀}
  have hL_inv : ∀ q : Q, ∀ v ∈ L, ρ' q v ∈ L := fun q v hv => by
    rcases hQ_sc q with ⟨c, hc⟩
    rw [hc v]; exact L.smul_mem c hv
  have hL_ne : L ≠ ⊥ := by
    intro hb; exact hv₀ ((Submodule.mem_bot ℂ).mp (hb ▸ Submodule.subset_span (Set.mem_singleton v₀)))
  have hL_top : L = ⊤ := congrArg Subrepresentation.toSubmodule ((eq_bot_or_eq_top (⟨L, fun q _ hv => hL_inv q _ hv⟩ : Subrepresentation ρ')).resolve_left (fun hb => hL_ne (congrArg Subrepresentation.toSubmodule hb)))
  have hfr : Module.finrank ℂ L = 1 := finrank_span_singleton hv₀
  rw [hL_top, finrank_top] at hfr
  exact hfr

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_14837.main := by
  intro n hn
  letI : Group (RGroup n) := rGroupInstance n
  have hab := abelianization_equiv n hn
  refine ⟨hab, ?_⟩
  intro V _ _ _ ρ _ hodd σ g
  have hfin1 : Module.finrank ℂ V = 1 :=
    odd_irrep_finrank_one (rGroup_isPGroup n) ρ hodd
  have hVnt : Nontrivial V := Module.nontrivial_of_finrank_pos (show 0 < Module.finrank ℂ V by rw [hfin1]; decide)
  -- Since finrank ℂ V = 1, every endomorphism is a scalar
  have hend_sc : ∀ f : Module.End ℂ V, ∃ c : ℂ, ∀ v : V, f v = c • v := fun f => by
    rcases exists_ne (0 : V) with ⟨v₀, hv₀⟩
    have hspan : Submodule.span ℂ {v₀} = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_singleton hv₀, hfin1]
    have hfv : f v₀ ∈ Submodule.span ℂ {v₀} := by rw [hspan]; trivial
    rcases Submodule.mem_span_singleton.mp hfv with ⟨c, hc⟩
    refine ⟨c, fun v => ?_⟩
    have hv : v ∈ Submodule.span ℂ {v₀} := by rw [hspan]; trivial
    rcases Submodule.mem_span_singleton.mp hv with ⟨t, rfl⟩
    rw [map_smul, ← hc, smul_comm]
  choose c hc using fun a : RGroup n => hend_sc (ρ a)
  rcases exists_ne (0 : V) with ⟨v₀, hv₀⟩
  have hc_one : c 1 = 1 := by
    have := hc 1 v₀; rw [map_one] at this
    exact smul_left_injective ℂ hv₀ (this.symm.trans (one_smul ℂ v₀).symm)
  have hc_mul : ∀ a b : RGroup n, c (a * b) = c a * c b := fun a b => by
    have h1 := hc (a * b) v₀
    have h2 : ρ (a * b) v₀ = (c a * c b) • v₀ := by
      rw [map_mul]; change ρ a (ρ b v₀) = _; rw [hc b v₀, map_smul, hc a v₀, smul_smul, mul_comm]
    exact smul_left_injective ℂ hv₀ (show c (a * b) • v₀ = (c a * c b) • v₀ from h1.symm.trans h2)
  let cHom : RGroup n →* ℂ :=
    { toFun := c, map_one' := hc_one, map_mul' := hc_mul }
  let cUnit : RGroup n →* ℂˣ :=
    { toFun := fun a => ⟨c a, c a⁻¹, by rw [← hc_mul, mul_inv_cancel, hc_one],
        by rw [← hc_mul, inv_mul_cancel, hc_one]⟩
      map_one' := Units.ext hc_one
      map_mul' := fun a b => Units.ext (hc_mul a b) }
  rcases hab with ⟨e⟩
  have hsq1 : (cUnit g) ^ 2 = 1 := by
    have hfac : cUnit = (Abelianization.lift cUnit).comp Abelianization.of := by
      ext a; rfl
    rw [hfac, MonoidHom.comp_apply, ← map_pow]
    have hab_sq : (Abelianization.of g) ^ 2 = 1 := by
      apply e.injective
      rw [map_pow, map_one]
      funext k
      change (e (Abelianization.of g) k) ^ 2 = 1
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow]
      change (2 : ℕ) • Multiplicative.toAdd (e (Abelianization.of g) k) = 0
      rw [nsmul_eq_mul, show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul]
    rw [hab_sq, map_one]
  have hc_pm : c g = 1 ∨ c g = -1 := by
    have : c g * c g = 1 := by
      have := congrArg Units.val hsq1
      simpa [sq, cUnit] using this
    exact mul_self_eq_one_iff.mp this
  have hchar : ρ.character g = c g := by
    change LinearMap.trace ℂ V (ρ g) = c g
    have heq : ρ g = c g • LinearMap.id := LinearMap.ext (hc g)
    rw [heq, map_smul, LinearMap.trace_id, hfin1, Nat.cast_one, smul_eq_mul, mul_one]
  rw [hchar]
  rcases hc_pm with h1 | hm1
  · rw [h1, map_one]
  · rw [hm1, map_neg, map_one]
