import OMAStatements.S_mo_296014
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

open OMA.S_mo_296014

/-! ### Private Helpers: GradedDGA Basics -/

private lemma d_zero {Ω : Type} [Ring Ω] [Algebra ℚ Ω] (D : GradedDGA Ω) : D.d 0 = 0 := by
  have h := D.d_smul 0 (0 : Ω)
  simpa using h

private lemma d_neg {Ω : Type} [Ring Ω] [Algebra ℚ Ω] (D : GradedDGA Ω) (a : Ω) :
    D.d (-a) = -(D.d a) := by
  have h := D.d_smul (-1 : ℚ) a
  simpa using h

private lemma d_zsmul {Ω : Type} [Ring Ω] [Algebra ℚ Ω] (D : GradedDGA Ω) (n : ℤ) (a : Ω) :
    D.d (n • a) = n • D.d a := by
  have h1 : n • a = (n : ℚ) • a := by
    rw [← Int.cast_smul_eq_zsmul ℚ n a]
  have h2 : n • D.d a = (n : ℚ) • D.d a := by
    rw [← Int.cast_smul_eq_zsmul ℚ n (D.d a)]
  rw [h1, D.d_smul, ← h2]

private lemma d_sum {ι Ω : Type} [Ring Ω] [Algebra ℚ Ω] (D : GradedDGA Ω)
    (s : Finset ι) (f : ι → Ω) :
    D.d (∑ i ∈ s, f i) = ∑ i ∈ s, D.d (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [d_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, D.d_add, ih, Finset.sum_insert ha]

private lemma σ_zero {Ω : Type} [Ring Ω] [Algebra ℚ Ω] (D : GradedDGA Ω) : D.σ 0 = 0 := by
  have h := D.σ_smul 0 (0 : Ω)
  simpa using h

private lemma σ_neg {Ω : Type} [Ring Ω] [Algebra ℚ Ω] (D : GradedDGA Ω) (a : Ω) :
    D.σ (-a) = -(D.σ a) := by
  have h := D.σ_smul (-1 : ℚ) a
  simpa using h

private lemma σ_sum {ι Ω : Type} [Ring Ω] [Algebra ℚ Ω] (D : GradedDGA Ω)
    (s : Finset ι) (f : ι → Ω) :
    D.σ (∑ i ∈ s, f i) = ∑ i ∈ s, D.σ (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [σ_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, D.σ_add, ih, Finset.sum_insert ha]

private lemma isDeg_sum {ι Ω : Type} [Ring Ω] [Algebra ℚ Ω] (D : GradedDGA Ω)
    (k : ℕ) (s : Finset ι) (f : ι → Ω) (hf : ∀ i ∈ s, D.IsDeg k (f i)) :
    D.IsDeg k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using D.zero_mem k
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact D.add_mem k (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma σ_isDeg {Ω : Type} [Ring Ω] [Algebra ℚ Ω] (D : GradedDGA Ω)
    {k : ℕ} {a : Ω} (ha : D.IsDeg k a) :
    D.IsDeg k (D.σ a) := by
  rw [D.σ_deg ha]
  have h : ((-1 : ℤ) ^ k) • a = (((-1 : ℤ) ^ k : ℤ) : ℚ) • a := by
    rw [← Int.cast_smul_eq_zsmul ℚ]
  rw [h]
  exact D.smul_mem k _ ha

/-! ### Private Helpers: Supermatrix Algebra & Parity Involution -/

private def sMatPar {p q : ℕ} {Ω : Type} [Ring Ω] [Algebra ℚ Ω] (D : GradedDGA Ω)
    (M : SMat p q Ω) : SMat p q Ω :=
  fun i j => if idxPar i = idxPar j then D.σ (M i j) else -(D.σ (M i j))

private lemma σ_apply_par {p q : ℕ} {Ω : Type} [Ring Ω] [Algebra ℚ Ω] (D : GradedDGA Ω)
    (i j k : Fin p ⊕ Fin q) (x : Ω) :
    (if idxPar i = idxPar j then (if idxPar j = idxPar k then x else D.σ x)
     else D.σ (if idxPar j = idxPar k then x else D.σ x)) =
    (if idxPar i = idxPar k then x else D.σ x) := by
  cases i <;> cases j <;> cases k <;> simp [idxPar, D.σ_invol]

private lemma sMatMul_assoc {p q : ℕ} {Ω : Type} [Ring Ω] [Algebra ℚ Ω] (D : GradedDGA Ω)
    (M N P : SMat p q Ω) :
    sMatMul D (sMatMul D M N) P = sMatMul D M (sMatMul D N P) := by
  funext i l
  unfold sMatMul
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have hsplit : (if idxPar i = idxPar j then
      ∑ k : Fin p ⊕ Fin q, N j k * (if idxPar j = idxPar k then P k l else D.σ (P k l))
    else D.σ (∑ k : Fin p ⊕ Fin q, N j k * (if idxPar j = idxPar k then P k l else D.σ (P k l)))) =
    ∑ k : Fin p ⊕ Fin q,
      (if idxPar i = idxPar j then N j k else D.σ (N j k)) *
      (if idxPar i = idxPar k then P k l else D.σ (P k l)) := by
    split_ifs with hij
    · apply Finset.sum_congr rfl
      intro k _
      congr 1
      have h := σ_apply_par D i j k (P k l)
      rw [if_pos hij] at h
      exact h
    · rw [σ_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [D.σ_mul]
      congr 1
      have h := σ_apply_par D i j k (P k l)
      rw [if_neg hij] at h
      exact h
  rw [hsplit, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_assoc]

private lemma sMatMul_id_left {p q : ℕ} {Ω : Type} [Ring Ω] [Algebra ℚ Ω] (D : GradedDGA Ω)
    (M : SMat p q Ω) : sMatMul D sMatId M = M := by
  funext i k
  unfold sMatMul sMatId
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Ne.symm hji]
  · intro h; exact (h (Finset.mem_univ i)).elim

private lemma sMatMul_id_right {p q : ℕ} {Ω : Type} [Ring Ω] [Algebra ℚ Ω] (D : GradedDGA Ω)
    (M : SMat p q Ω) : sMatMul D M sMatId = M := by
  funext i k
  unfold sMatMul sMatId
  rw [Finset.sum_eq_single k]
  · simp [D.σ_one]
  · intro j _ hjk
    have h0 : (if idxPar i = idxPar j then (if j = k then (1 : Ω) else 0)
        else D.σ (if j = k then (1 : Ω) else 0)) = 0 := by
      rw [if_neg hjk]; split_ifs <;> simp [σ_zero]
    rw [h0, mul_zero]
  · intro h; exact (h (Finset.mem_univ k)).elim

private lemma sMatMul_zero_left {p q : ℕ} {Ω : Type} [Ring Ω] [Algebra ℚ Ω] (D : GradedDGA Ω)
    (M : SMat p q Ω) : sMatMul D 0 M = 0 := by
  funext i k; unfold sMatMul; simp

private lemma sMatMul_zero_right {p q : ℕ} {Ω : Type} [Ring Ω] [Algebra ℚ Ω] (D : GradedDGA Ω)
    (M : SMat p q Ω) : sMatMul D M 0 = 0 := by
  funext i k; unfold sMatMul
  apply Finset.sum_eq_zero; intro j _
  have h : (if idxPar i = idxPar j then (0 : Ω) else D.σ 0) = 0 := by
    split_ifs <;> simp [σ_zero]
  change M i j * (if idxPar i = idxPar j then (0 : Ω) else D.σ 0) = 0
  rw [h, mul_zero]

private lemma sMatMul_add_left {p q : ℕ} {Ω : Type} [Ring Ω] [Algebra ℚ Ω] (D : GradedDGA Ω)
    (M₁ M₂ N : SMat p q Ω) :
    sMatMul D (M₁ + M₂) N = sMatMul D M₁ N + sMatMul D M₂ N := by
  funext i k; unfold sMatMul
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma sMatMul_add_right {p q : ℕ} {Ω : Type} [Ring Ω] [Algebra ℚ Ω] (D : GradedDGA Ω)
    (M N₁ N₂ : SMat p q Ω) :
    sMatMul D M (N₁ + N₂) = sMatMul D M N₁ + sMatMul D M N₂ := by
  funext i k; unfold sMatMul
  simp only [Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> simp [D.σ_add, mul_add]

private lemma sMatMul_neg_left {p q : ℕ} {Ω : Type} [Ring Ω] [Algebra ℚ Ω] (D : GradedDGA Ω)
    (M N : SMat p q Ω) : sMatMul D (-M) N = -(sMatMul D M N) := by
  funext i k; unfold sMatMul
  simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

private lemma sMatMul_neg_right {p q : ℕ} {Ω : Type} [Ring Ω] [Algebra ℚ Ω] (D : GradedDGA Ω)
    (M N : SMat p q Ω) : sMatMul D M (-N) = -(sMatMul D M N) := by
  funext i k; unfold sMatMul
  simp only [Pi.neg_apply, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> simp [σ_neg]

private lemma sMatMul_sub_left {p q : ℕ} {Ω : Type} [Ring Ω] [Algebra ℚ Ω] (D : GradedDGA Ω)
    (M₁ M₂ N : SMat p q Ω) :
    sMatMul D (M₁ - M₂) N = sMatMul D M₁ N - sMatMul D M₂ N := by
  rw [sub_eq_add_neg, sMatMul_add_left, sMatMul_neg_left, ← sub_eq_add_neg]

private lemma sMatMul_sub_right {p q : ℕ} {Ω : Type} [Ring Ω] [Algebra ℚ Ω] (D : GradedDGA Ω)
    (M N₁ N₂ : SMat p q Ω) :
    sMatMul D M (N₁ - N₂) = sMatMul D M N₁ - sMatMul D M N₂ := by
  rw [sub_eq_add_neg, sMatMul_add_right, sMatMul_neg_right, ← sub_eq_add_neg]

private lemma sMatDiff_add {p q : ℕ} {Ω : Type} [Ring Ω] [Algebra ℚ Ω] (D : GradedDGA Ω)
    (M N : SMat p q Ω) :
    sMatDiff D (M + N) = sMatDiff D M + sMatDiff D N := by
  funext i j; exact D.d_add (M i j) (N i j)

private lemma sMatDiff_sq {p q : ℕ} {Ω : Type} [Ring Ω] [Algebra ℚ Ω] (D : GradedDGA Ω)
    (M : SMat p q Ω) : sMatDiff D (sMatDiff D M) = 0 := by
  funext i j; exact D.d_sq (M i j)

private lemma sMatDiff_id {p q : ℕ} {Ω : Type} [Ring Ω] [Algebra ℚ Ω] (D : GradedDGA Ω) :
    sMatDiff D (sMatId : SMat p q Ω) = 0 := by
  funext i j
  unfold sMatDiff sMatId
  split_ifs
  · have h1 := D.d_mul 1 1
    rw [one_mul, D.σ_one, one_mul, mul_one] at h1
    have h2 : D.d (1 : Ω) + D.d (1 : Ω) = D.d (1 : Ω) + 0 := by rw [add_zero]; exact h1.symm
    exact add_left_cancel h2
  · exact d_zero D

private lemma sMatDiff_mul {p q : ℕ} {Ω : Type} [Ring Ω] [Algebra ℚ Ω] (D : GradedDGA Ω)
    (M N : SMat p q Ω) :
    sMatDiff D (sMatMul D M N) =
      sMatMul D (sMatDiff D M) N + sMatMul D (sMatPar D M) (sMatDiff D N) := by
  funext i k
  unfold sMatDiff sMatMul sMatPar
  dsimp only [Pi.add_apply]
  rw [d_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [D.d_mul]
  congr 1
  split_ifs with hij
  · rfl
  · rw [D.d_σ, mul_neg, neg_mul]

private lemma sMatPar_add {p q : ℕ} {Ω : Type} [Ring Ω] [Algebra ℚ Ω] (D : GradedDGA Ω)
    (M N : SMat p q Ω) : sMatPar D (M + N) = sMatPar D M + sMatPar D N := by
  funext i j; unfold sMatPar
  simp only [Pi.add_apply, D.σ_add]
  split_ifs
  · rfl
  · abel

private lemma sMatPar_smul {p q : ℕ} {Ω : Type} [Ring Ω] [Algebra ℚ Ω] (D : GradedDGA Ω)
    (c : ℚ) (M : SMat p q Ω) : sMatPar D (c • M) = c • sMatPar D M := by
  funext i j; unfold sMatPar
  simp only [Pi.smul_apply, D.σ_smul]
  split_ifs <;> simp

private lemma sMatPar_id {p q : ℕ} {Ω : Type} [Ring Ω] [Algebra ℚ Ω] (D : GradedDGA Ω) :
    sMatPar D (sMatId : SMat p q Ω) = sMatId := by
  funext i j; unfold sMatPar sMatId
  by_cases h : i = j
  · subst h; simp [D.σ_one]
  · simp [h, σ_zero]

private lemma sMatPar_zero {p q : ℕ} {Ω : Type} [Ring Ω] [Algebra ℚ Ω] (D : GradedDGA Ω) :
    sMatPar D (0 : SMat p q Ω) = 0 := by
  funext i j; unfold sMatPar; split_ifs <;> simp [σ_zero]

private lemma sMatPar_diff {p q : ℕ} {Ω : Type} [Ring Ω] [Algebra ℚ Ω] (D : GradedDGA Ω)
    (M : SMat p q Ω) : sMatPar D (sMatDiff D M) = -(sMatDiff D (sMatPar D M)) := by
  funext i j; unfold sMatPar sMatDiff
  simp only [Pi.neg_apply]
  split_ifs
  · rw [D.d_σ, neg_neg]
  · rw [d_neg, D.d_σ, neg_neg]

private lemma sMatPar_mul {p q : ℕ} {Ω : Type} [Ring Ω] [Algebra ℚ Ω] (D : GradedDGA Ω)
    (M N : SMat p q Ω) : sMatPar D (sMatMul D M N) = sMatMul D (sMatPar D M) (sMatPar D N) := by
  funext i k
  unfold sMatPar sMatMul
  split_ifs with hik
  · rw [σ_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [D.σ_mul]
    cases i <;> cases j <;> cases k <;> simp [idxPar, D.σ_invol, σ_neg] at hik ⊢
  · rw [σ_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [D.σ_mul]
    cases i <;> cases j <;> cases k <;> simp [idxPar, D.σ_invol] at hik ⊢

private lemma sMatPar_even_deg1 {p q : ℕ} {Ω : Type} [Ring Ω] [Algebra ℚ Ω] (D : GradedDGA Ω)
    {A : SMat p q Ω} (hblk : IsEvenBlock A) (hdeg : IsMatDeg D 1 A) :
    sMatPar D A = -A := by
  funext i j; unfold sMatPar
  simp only [Pi.neg_apply]
  split_ifs with hij
  · rw [D.σ_deg (hdeg i j)]; simp
  · rw [hblk i j hij, σ_zero, neg_zero]

private lemma sMatPar_odd_deg0 {p q : ℕ} {Ω : Type} [Ring Ω] [Algebra ℚ Ω] (D : GradedDGA Ω)
    {v : SMat p q Ω} (hblk : IsOddBlock v) (hdeg : IsMatDeg D 0 v) :
    sMatPar D v = -v := by
  funext i j; unfold sMatPar
  simp only [Pi.neg_apply]
  split_ifs with hij
  · rw [hblk i j hij, σ_zero, neg_zero]
  · rw [D.σ_deg (hdeg i j)]; simp

private lemma sMatPar_curv_of_odd {p q : ℕ} {Ω : Type} [Ring Ω] [Algebra ℚ Ω] (D : GradedDGA Ω)
    {B : SMat p q Ω} (hB : sMatPar D B = -B) :
    sMatPar D (sMatDiff D B + sMatMul D B B) = sMatDiff D B + sMatMul D B B := by
  rw [sMatPar_add, sMatPar_diff, sMatPar_mul, hB]
  have h1 : -(sMatDiff D (-B)) = sMatDiff D B := by
    funext i j; unfold sMatDiff; simp [d_neg]
  rw [h1, sMatMul_neg_left, sMatMul_neg_right, neg_neg]

private lemma sMatPar_covDiff_of_odd {p q : ℕ} {Ω : Type} [Ring Ω] [Algebra ℚ Ω] (D : GradedDGA Ω)
    {A v : SMat p q Ω} (hA : sMatPar D A = -A) (hv : sMatPar D v = -v) :
    sMatPar D (covDiff D A v) = covDiff D A v := by
  unfold covDiff
  rw [sMatPar_add, sMatPar_add, sMatPar_diff, sMatPar_mul, sMatPar_mul, hA, hv]
  have h1 : -(sMatDiff D (-v)) = sMatDiff D v := by
    funext i j; unfold sMatDiff; simp [d_neg]
  rw [h1, sMatMul_neg_left, sMatMul_neg_right, neg_neg,
    sMatMul_neg_left, sMatMul_neg_right, neg_neg]

private lemma sMatPar_ncPowCoeff {p q : ℕ} {Ω : Type} [Ring Ω] [Algebra ℚ Ω] (D : GradedDGA Ω)
    {X Y : SMat p q Ω} (hX : sMatPar D X = X) (hY : sMatPar D Y = Y) :
    ∀ k r, sMatPar D (ncPowCoeff D X Y k r) = ncPowCoeff D X Y k r
  | 0, 0 => sMatPar_id D
  | 0, _ + 1 => sMatPar_zero D
  | k + 1, 0 => by
    simp only [ncPowCoeff]
    rw [sMatPar_mul, hX, sMatPar_ncPowCoeff D hX hY k 0]
  | k + 1, r + 1 => by
    simp only [ncPowCoeff]
    rw [sMatPar_add, sMatPar_mul, sMatPar_mul, hX, hY,
      sMatPar_ncPowCoeff D hX hY k (r + 1), sMatPar_ncPowCoeff D hX hY k r]

/-! ### Private Helpers: Supertrace & Graded Cyclicity -/

private lemma sMatStr_add {p q : ℕ} {Ω : Type} [AddCommGroup Ω] (M N : SMat p q Ω) :
    sMatStr (M + N) = sMatStr M + sMatStr N := by
  unfold sMatStr
  simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]

private lemma sMatStr_neg {p q : ℕ} {Ω : Type} [AddCommGroup Ω] (M : SMat p q Ω) :
    sMatStr (-M) = -(sMatStr M) := by
  unfold sMatStr
  simp only [Pi.neg_apply, smul_neg, Finset.sum_neg_distrib]

private lemma sMatStr_sub {p q : ℕ} {Ω : Type} [AddCommGroup Ω] (M N : SMat p q Ω) :
    sMatStr (M - N) = sMatStr M - sMatStr N := by
  rw [sub_eq_add_neg, sMatStr_add, sMatStr_neg, ← sub_eq_add_neg]

private lemma sMatStr_zero {p q : ℕ} {Ω : Type} [AddCommGroup Ω] :
    sMatStr (0 : SMat p q Ω) = 0 := by
  unfold sMatStr; simp

private lemma d_sMatStr {p q : ℕ} {Ω : Type} [Ring Ω] [Algebra ℚ Ω] (D : GradedDGA Ω)
    (M : SMat p q Ω) : D.d (sMatStr M) = sMatStr (sMatDiff D M) := by
  unfold sMatStr sMatDiff
  rw [d_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact d_zsmul D (idxSign i) (M i i)

private lemma sMatStr_mul_comm_even_left {p q : ℕ} {Ω : Type} [Ring Ω] [Algebra ℚ Ω]
    (D : GradedDGA Ω) {M N : SMat p q Ω} (hM : sMatPar D M = M) :
    sMatStr (sMatMul D M N) = sMatStr (sMatMul D N M) := by
  unfold sMatStr sMatMul
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  have hMij : (if idxPar i = idxPar j then D.σ (M i j) else -(D.σ (M i j))) = M i j :=
    congrFun (congrFun hM i) j
  cases i <;> cases j <;> simp only [idxPar, idxSign, ↓reduceIte, one_smul, neg_smul,
    reduceCtorEq] at hMij ⊢
  · exact D.comm_even_left hMij
  · have hσM : D.σ (M _ _) = -(M _ _) := neg_eq_iff_eq_neg.mp hMij
    -- Write N j i = even + odd via (1/2)(N + σ N) + (1/2)(N - σ N)
    set a := M _ _
    set b := N _ _
    have hdec : b = (1 / 2 : ℚ) • (b + D.σ b) + (1 / 2 : ℚ) • (b - D.σ b) := by
      rw [← smul_add, add_add_sub_cancel, ← two_smul ℚ b, smul_smul]; norm_num
    have hσb : D.σ b = (1 / 2 : ℚ) • (b + D.σ b) - (1 / 2 : ℚ) • (b - D.σ b) := by
      rw [← smul_sub, add_sub_sub_cancel, ← two_smul ℚ (D.σ b), smul_smul]; norm_num
    have heven : D.σ (b + D.σ b) = b + D.σ b := by rw [D.σ_add, D.σ_invol, add_comm]
    have hodd : D.σ (b - D.σ b) = -(b - D.σ b) := by
      rw [sub_eq_add_neg, D.σ_add, σ_neg, D.σ_invol]; abel
    have hc1 : a * (b + D.σ b) = (b + D.σ b) * a := (D.comm_even_left heven).symm
    have hc2 : a * (b - D.σ b) = -((b - D.σ b) * a) := D.anticomm_odd hσM hodd
    have hLHS : a * D.σ b = (1 / 2 : ℚ) • ((b + D.σ b) * a) + (1 / 2 : ℚ) • ((b - D.σ b) * a) := by
      conv_lhs => rw [hσb]
      rw [mul_sub, Algebra.mul_smul_comm, Algebra.mul_smul_comm, hc1, hc2, smul_neg, sub_neg_eq_add]
    have hRHS : b * (-a) = -((1 / 2 : ℚ) • ((b + D.σ b) * a) + (1 / 2 : ℚ) • ((b - D.σ b) * a)) := by
      conv_lhs => rw [hdec]
      rw [mul_neg, add_mul, smul_mul_assoc, smul_mul_assoc]
    rw [hLHS, hσM, hRHS, neg_neg]
  · have hσM : D.σ (M _ _) = -(M _ _) := neg_eq_iff_eq_neg.mp hMij
    set a := M _ _
    set b := N _ _
    have hdec : b = (1 / 2 : ℚ) • (b + D.σ b) + (1 / 2 : ℚ) • (b - D.σ b) := by
      rw [← smul_add, add_add_sub_cancel, ← two_smul ℚ b, smul_smul]; norm_num
    have hσb : D.σ b = (1 / 2 : ℚ) • (b + D.σ b) - (1 / 2 : ℚ) • (b - D.σ b) := by
      rw [← smul_sub, add_sub_sub_cancel, ← two_smul ℚ (D.σ b), smul_smul]; norm_num
    have heven : D.σ (b + D.σ b) = b + D.σ b := by rw [D.σ_add, D.σ_invol, add_comm]
    have hodd : D.σ (b - D.σ b) = -(b - D.σ b) := by
      rw [sub_eq_add_neg, D.σ_add, σ_neg, D.σ_invol]; abel
    have hc1 : a * (b + D.σ b) = (b + D.σ b) * a := (D.comm_even_left heven).symm
    have hc2 : a * (b - D.σ b) = -((b - D.σ b) * a) := D.anticomm_odd hσM hodd
    have hLHS : -(a * D.σ b) = -((1 / 2 : ℚ) • ((b + D.σ b) * a) + (1 / 2 : ℚ) • ((b - D.σ b) * a)) := by
      conv_lhs => rw [hσb]
      rw [mul_sub, Algebra.mul_smul_comm, Algebra.mul_smul_comm, hc1, hc2, smul_neg, sub_neg_eq_add]
    have hRHS : b * (-a) = -((1 / 2 : ℚ) • ((b + D.σ b) * a) + (1 / 2 : ℚ) • ((b - D.σ b) * a)) := by
      conv_lhs => rw [hdec]
      rw [mul_neg, add_mul, smul_mul_assoc, smul_mul_assoc]
    rw [hLHS, hσM, hRHS]
  · rw [D.comm_even_left hMij]

private lemma sMatStr_mul_anticomm_odd {p q : ℕ} {Ω : Type} [Ring Ω] [Algebra ℚ Ω]
    (D : GradedDGA Ω) {M N : SMat p q Ω} (hM : sMatPar D M = -M) (hN : sMatPar D N = -N) :
    sMatStr (sMatMul D M N) = -(sMatStr (sMatMul D N M)) := by
  unfold sMatStr sMatMul
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hMij : (if idxPar i = idxPar j then D.σ (M i j) else -(D.σ (M i j))) = -(M i j) :=
    congrFun (congrFun hM i) j
  have hNji : (if idxPar j = idxPar i then D.σ (N j i) else -(D.σ (N j i))) = -(N j i) :=
    congrFun (congrFun hN j) i
  cases i <;> cases j <;> simp only [idxPar, idxSign, ↓reduceIte, one_smul, neg_smul,
    reduceCtorEq] at hMij hNji ⊢
  · exact D.anticomm_odd hMij hNji
  · have hσM : D.σ (M _ _) = M _ _ := neg_inj.mp hMij
    have hσN : D.σ (N _ _) = N _ _ := neg_inj.mp hNji
    rw [hσM, hσN, neg_neg, D.comm_even_left hσM]
  · have hσM : D.σ (M _ _) = M _ _ := neg_inj.mp hMij
    have hσN : D.σ (N _ _) = N _ _ := neg_inj.mp hNji
    rw [hσM, hσN, D.comm_even_left hσM]
  · rw [D.anticomm_odd hMij hNji, neg_neg]

private lemma d_sMatStr_eq_cov {p q : ℕ} {Ω : Type} [Ring Ω] [Algebra ℚ Ω] (D : GradedDGA Ω)
    {A C : SMat p q Ω} (hA : sMatPar D A = -A) (hC : sMatPar D C = -C) :
    D.d (sMatStr C) = sMatStr (sMatDiff D C + sMatMul D A C + sMatMul D C A) := by
  rw [sMatStr_add, sMatStr_add, sMatStr_mul_anticomm_odd D hA hC,
    add_assoc, neg_add_cancel, add_zero, d_sMatStr]

/-! ### Private Helpers: Super-Bianchi & Noncommutative Word Calculus -/

private lemma super_bianchi {p q : ℕ} {Ω : Type} [Ring Ω] [Algebra ℚ Ω] (D : GradedDGA Ω)
    {B : SMat p q Ω} (hB : sMatPar D B = -B) :
    let F := sMatDiff D B + sMatMul D B B
    sMatDiff D F + sMatMul D B F - sMatMul D F B = 0 := by
  intro F
  have hdF : sMatDiff D F = sMatMul D (sMatDiff D B) B - sMatMul D B (sMatDiff D B) := by
    show sMatDiff D (sMatDiff D B + sMatMul D B B) = _
    rw [sMatDiff_add, sMatDiff_sq, zero_add, sMatDiff_mul, hB, sMatMul_neg_left, ← sub_eq_add_neg]
  have hBF : sMatMul D B F = sMatMul D B (sMatDiff D B) + sMatMul D B (sMatMul D B B) :=
    sMatMul_add_right D B (sMatDiff D B) (sMatMul D B B)
  have hFB : sMatMul D F B = sMatMul D (sMatDiff D B) B + sMatMul D (sMatMul D B B) B :=
    sMatMul_add_left D (sMatDiff D B) (sMatMul D B B) B
  rw [hdF, hBF, hFB, sMatMul_assoc]
  abel

private def wordProd {p q : ℕ} {Ω : Type} [Ring Ω] [Algebra ℚ Ω] (D : GradedDGA Ω)
    (X Y : SMat p q Ω) : (k : ℕ) → Finset (Fin k) → SMat p q Ω
  | 0, _ => sMatId
  | k + 1, s =>
    let head := if (0 : Fin (k + 1)) ∈ s then Y else X
    let tail := Finset.univ.filter (fun j : Fin k => Fin.succ j ∈ s)
    sMatMul D head (wordProd D X Y k tail)

private lemma ncPowCoeff_eq_sum_wordProd {p q : ℕ} {Ω : Type} [Ring Ω] [Algebra ℚ Ω]
    (D : GradedDGA Ω) (X Y : SMat p q Ω) :
    ∀ k r, ncPowCoeff D X Y k r =
      ∑ s ∈ (Finset.univ : Finset (Fin k)).powersetCard r, wordProd D X Y k s
  | 0, 0 => by
    simp [ncPowCoeff, wordProd]
  | 0, r + 1 => by
    have h0 : ((Finset.univ : Finset (Fin 0)).powersetCard (r + 1)) = ∅ := by
      rw [Finset.powersetCard_eq_empty]; simp
    simp only [ncPowCoeff]; rw [h0, Finset.sum_empty]
  | k + 1, 0 => by
    have h1 : ((Finset.univ : Finset (Fin (k + 1))).powersetCard 0) = {∅} := by
      simp
    have h2 : ((Finset.univ : Finset (Fin k)).powersetCard 0) = {∅} := by
      simp
    simp only [ncPowCoeff, h1, Finset.sum_singleton, wordProd, Finset.notMem_empty, ↓reduceIte]
    rw [ncPowCoeff_eq_sum_wordProd D X Y k 0, h2, Finset.sum_singleton]
    have hpre : Finset.univ.filter (fun _ : Fin k => False) = ∅ := by
      ext x; simp
    rw [hpre]
  | k + 1, r + 1 => by
    simp only [ncPowCoeff]
    rw [ncPowCoeff_eq_sum_wordProd D X Y k (r + 1), ncPowCoeff_eq_sum_wordProd D X Y k r]
    set S := (Finset.univ : Finset (Fin (k + 1))).powersetCard (r + 1)
    have hsplit : ∑ s ∈ S, wordProd D X Y (k + 1) s =
        (∑ s ∈ S.filter (fun s => (0 : Fin (k + 1)) ∉ s), wordProd D X Y (k + 1) s) +
        (∑ s ∈ S.filter (fun s => (0 : Fin (k + 1)) ∈ s), wordProd D X Y (k + 1) s) := by
      have h := Finset.sum_filter_add_sum_filter_not S (fun s => (0 : Fin (k + 1)) ∈ s) (wordProd D X Y (k + 1))
      rw [add_comm] at h; exact h.symm
    rw [hsplit]
    congr 1
    · -- 0 ∉ s corresponds to s' ⊆ Fin k of card r + 1 via Fin.succ
      have hmul : sMatMul D X (∑ s' ∈ (Finset.univ : Finset (Fin k)).powersetCard (r + 1),
          wordProd D X Y k s') =
          ∑ s' ∈ (Finset.univ : Finset (Fin k)).powersetCard (r + 1),
            sMatMul D X (wordProd D X Y k s') := by
        generalize (Finset.univ : Finset (Fin k)).powersetCard (r + 1) = T
        classical
        induction T using Finset.induction with
        | empty => simp [sMatMul_zero_right]
        | insert a t ha ih => rw [Finset.sum_insert ha, sMatMul_add_right, ih, Finset.sum_insert ha]
      rw [hmul]
      apply Finset.sum_nbij'
        (fun s' => s'.map ⟨Fin.succ, Fin.succ_injective k⟩)
        (fun s => Finset.univ.filter (fun j : Fin k => Fin.succ j ∈ s))
      · intro s' hs'
        simp only [S, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hs' ⊢
        refine ⟨by rw [Finset.card_map]; exact hs', ?_⟩
        simp
      · intro s hs
        simp only [S, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hs ⊢
        have hbij : (Finset.univ.filter (fun j : Fin k => Fin.succ j ∈ s)).map
            ⟨Fin.succ, Fin.succ_injective k⟩ = s := by
          ext x
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨y, hy, rfl⟩; exact hy
          · revert x
            refine Fin.cases ?_ (fun y hy => ⟨y, hy, rfl⟩)
            intro h0; exact (hs.2 h0).elim
        rw [← Finset.card_map ⟨Fin.succ, Fin.succ_injective k⟩, hbij]
        exact hs.1
      · intro s' _; ext x; simp
      · intro s hs
        simp only [S, Finset.mem_filter] at hs
        ext x
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨y, hy, rfl⟩; exact hy
        · revert x
          refine Fin.cases ?_ (fun y hy => ⟨y, hy, rfl⟩)
          intro h0; exact (hs.2 h0).elim
      · intro s' _
        conv_rhs => unfold wordProd; dsimp only
        have h0 : (0 : Fin (k + 1)) ∉ s'.map ⟨Fin.succ, Fin.succ_injective k⟩ := by simp
        have hpre : Finset.univ.filter (fun j : Fin k => Fin.succ j ∈ s'.map ⟨Fin.succ, Fin.succ_injective k⟩) = s' := by ext x; simp
        rw [if_neg h0, hpre]
    · -- 0 ∈ s corresponds to s' ⊆ Fin k of card r via insert 0 (map Fin.succ s')
      have hmul : sMatMul D Y (∑ s' ∈ (Finset.univ : Finset (Fin k)).powersetCard r,
          wordProd D X Y k s') =
          ∑ s' ∈ (Finset.univ : Finset (Fin k)).powersetCard r,
            sMatMul D Y (wordProd D X Y k s') := by
        generalize (Finset.univ : Finset (Fin k)).powersetCard r = T
        classical
        induction T using Finset.induction with
        | empty => simp [sMatMul_zero_right]
        | insert a t ha ih => rw [Finset.sum_insert ha, sMatMul_add_right, ih, Finset.sum_insert ha]
      rw [hmul]
      apply Finset.sum_nbij'
        (fun s' => insert (0 : Fin (k + 1)) (s'.map ⟨Fin.succ, Fin.succ_injective k⟩))
        (fun s => Finset.univ.filter (fun j : Fin k => Fin.succ j ∈ s))
      · intro s' hs'
        simp only [S, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hs' ⊢
        refine ⟨?_, Finset.mem_insert_self _ _⟩
        rw [Finset.card_insert_of_notMem (by simp), Finset.card_map, hs']
      · intro s hs
        simp only [S, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hs ⊢
        have hbij : insert (0 : Fin (k + 1))
            ((Finset.univ.filter (fun j : Fin k => Fin.succ j ∈ s)).map
              ⟨Fin.succ, Fin.succ_injective k⟩) = s := by
          ext x
          simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Function.Embedding.coeFn_mk]
          constructor
          · rintro (rfl | ⟨y, hy, rfl⟩)
            · exact hs.2
            · exact hy
          · revert x
            exact Fin.cases (fun _ => Or.inl rfl) (fun y hy => Or.inr ⟨y, hy, rfl⟩)
        have hcard : (Finset.univ.filter (fun j : Fin k => Fin.succ j ∈ s)).card + 1 = r + 1 := by
          rw [← Finset.card_map ⟨Fin.succ, Fin.succ_injective k⟩,
            ← Finset.card_insert_of_notMem (a := (0 : Fin (k + 1))) (by simp), hbij, hs.1]
        omega
      · intro s' _; ext x; simp
      · intro s hs
        simp only [S, Finset.mem_filter] at hs
        ext x
        simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro (rfl | ⟨y, hy, rfl⟩)
          · exact hs.2
          · exact hy
        · revert x
          exact Fin.cases (fun _ => Or.inl rfl) (fun y hy => Or.inr ⟨y, hy, rfl⟩)
      · intro s' _
        conv_rhs => unfold wordProd; dsimp only
        have h0 : (0 : Fin (k + 1)) ∈ insert (0 : Fin (k + 1))
            (s'.map ⟨Fin.succ, Fin.succ_injective k⟩) := Finset.mem_insert_self _ _
        have hpre : Finset.univ.filter (fun j : Fin k => Fin.succ j ∈ insert (0 : Fin (k + 1)) (s'.map ⟨Fin.succ, Fin.succ_injective k⟩)) = s' := by ext x; simp
        rw [if_pos h0, hpre]

private lemma wordProd_par {p q : ℕ} {Ω : Type} [Ring Ω] [Algebra ℚ Ω] (D : GradedDGA Ω)
    {X Y : SMat p q Ω} (hX : sMatPar D X = X) (hY : sMatPar D Y = Y) :
    ∀ k s, sMatPar D (wordProd D X Y k s) = wordProd D X Y k s
  | 0, _ => sMatPar_id D
  | k + 1, s => by
    unfold wordProd
    rw [sMatPar_mul, wordProd_par D hX hY k _]
    split_ifs <;> simp [hX, hY]

/-- Cyclic shift of `Fin (k + 1)` by one step: `0 ↦ last`, `succ i ↦ castSucc i`. -/
private def finRot1 (k : ℕ) : Equiv.Perm (Fin (k + 1)) where
  toFun i := Fin.cases (Fin.last k) Fin.castSucc i
  invFun i := Fin.lastCases 0 Fin.succ i
  left_inv i := by
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j; simp
  right_inv i := by
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j; simp

private lemma wordProd_append_last {p q : ℕ} {Ω : Type} [Ring Ω] [Algebra ℚ Ω] (D : GradedDGA Ω)
    (X Y : SMat p q Ω) :
    ∀ k (s : Finset (Fin (k + 1))),
      wordProd D X Y (k + 1) s =
        sMatMul D (wordProd D X Y k (Finset.univ.filter (fun j : Fin k => Fin.castSucc j ∈ s)))
          (if Fin.last k ∈ s then Y else X)
  | 0, s => by
    have h0 : Fin.last 0 = (0 : Fin 1) := rfl
    simp only [wordProd]
    rw [sMatMul_id_right, sMatMul_id_left, h0]
  | k + 1, s => by
    conv_lhs => unfold wordProd; dsimp only
    conv_rhs => rw [wordProd]
    have hlast : Fin.last (k + 1) = Fin.succ (Fin.last k) := rfl
    have hcast0 : Fin.castSucc (0 : Fin (k + 1)) = (0 : Fin (k + 2)) := rfl
    rw [wordProd_append_last D X Y k _, ← sMatMul_assoc]
    congr 1
    · congr 1
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcast0]
      · congr 1
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have : Fin.succ (Fin.castSucc x) = Fin.castSucc (Fin.succ x) := rfl
        rw [this]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hlast]

private lemma sMatStr_wordProd_rot1 {p q : ℕ} {Ω : Type} [Ring Ω] [Algebra ℚ Ω] (D : GradedDGA Ω)
    {X Y : SMat p q Ω} (hX : sMatPar D X = X) (hY : sMatPar D Y = Y)
    (k : ℕ) (s : Finset (Fin (k + 1))) :
    sMatStr (wordProd D X Y (k + 1) (s.map (finRot1 k).toEmbedding)) =
      sMatStr (wordProd D X Y (k + 1) s) := by
  rw [wordProd_append_last D X Y k (s.map (finRot1 k).toEmbedding)]
  have heven : sMatPar D (wordProd D X Y k
      (Finset.univ.filter (fun j : Fin k => Fin.castSucc j ∈ s.map (finRot1 k).toEmbedding))) =
      wordProd D X Y k
        (Finset.univ.filter (fun j : Fin k => Fin.castSucc j ∈ s.map (finRot1 k).toEmbedding)) :=
    wordProd_par D hX hY k _
  rw [sMatStr_mul_comm_even_left D heven]
  congr 1
  conv_rhs => unfold wordProd; dsimp only
  congr 1
  · have hmem : Fin.last k ∈ s.map (finRot1 k).toEmbedding ↔ (0 : Fin (k + 1)) ∈ s := by
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨a, ha, hfa⟩
        have h0 : finRot1 k 0 = Fin.last k := rfl
        rw [← h0] at hfa
        exact (finRot1 k).injective hfa ▸ ha
      · intro h0
        exact ⟨0, h0, rfl⟩
    rw [if_congr hmem rfl rfl]
  · congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨a, ha, hfa⟩
      have hsucc : finRot1 k (Fin.succ x) = Fin.castSucc x := rfl
      rw [← hsucc] at hfa
      exact (finRot1 k).injective hfa ▸ ha
    · intro hx
      exact ⟨Fin.succ x, hx, rfl⟩

private lemma sMatStr_wordProd_rot_iter {p q : ℕ} {Ω : Type} [Ring Ω] [Algebra ℚ Ω]
    (D : GradedDGA Ω) {X Y : SMat p q Ω} (hX : sMatPar D X = X) (hY : sMatPar D Y = Y)
    (k : ℕ) :
    ∀ (n : ℕ) (s : Finset (Fin (k + 1))),
      sMatStr (wordProd D X Y (k + 1) (s.map ((finRot1 k) ^ n).toEmbedding)) =
        sMatStr (wordProd D X Y (k + 1) s)
  | 0, s => by
    have hmap : s.map ((finRot1 k) ^ 0).toEmbedding = s := by
      ext x
      simp only [pow_zero, Finset.mem_map, Equiv.coe_toEmbedding, Equiv.Perm.coe_one, id_eq,
        exists_eq_right]
    rw [hmap]
  | n + 1, s => by
    have hpow : s.map ((finRot1 k) ^ (n + 1)).toEmbedding =
        (s.map ((finRot1 k) ^ n).toEmbedding).map (finRot1 k).toEmbedding := by
      ext x
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, pow_succ', Equiv.Perm.mul_apply]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ⟨((finRot1 k) ^ n) a, ⟨a, ha, rfl⟩, rfl⟩
      · rintro ⟨b, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩
    rw [hpow, sMatStr_wordProd_rot1 D hX hY k, sMatStr_wordProd_rot_iter D hX hY k n s]

private lemma finRot1_pow_val (k : ℕ) :
    ∀ (n : ℕ) (i : Fin (k + 1)),
      (((finRot1 k) ^ n) i).val = (i.val + (k + 1) - n % (k + 1)) % (k + 1)
  | 0, i => by
    simp only [pow_zero, Equiv.Perm.coe_one, id_eq, Nat.zero_mod, Nat.sub_zero]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  | n + 1, i => by
    rw [pow_succ', Equiv.Perm.mul_apply]
    have ih := finRot1_pow_val k n i
    set x := ((finRot1 k) ^ n) i
    change (finRot1 k x).val = _
    have hstep : (finRot1 k x).val = (x.val + k) % (k + 1) := by
      refine Fin.cases ?_ ?_ x
      · simp [finRot1, Nat.mod_eq_of_lt]
      · intro j
        have hj : j.val < k := j.isLt
        have h1 : (finRot1 k j.succ).val = j.val := by simp [finRot1]
        rw [h1]
        have h2 : j.succ.val + k = j.val + (k + 1) := by simp; omega
        rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.lt_succ_of_lt hj)]
    rw [hstep, ih, Nat.mod_add_mod]
    rcases k with _ | k'
    · simp
    · have hlt1 : n % (k' + 2) < k' + 2 := Nat.mod_lt n (Nat.succ_pos _)
      have hhi : i.val < k' + 2 := i.isLt
      have h1mod : 1 % (k' + 2) = 1 := Nat.mod_eq_of_lt (by omega)
      by_cases hkn : n % (k' + 2) = k' + 1
      · have hmod : (n + 1) % (k' + 2) = 0 := by
          rw [Nat.add_mod, hkn, h1mod, Nat.mod_self]
        rw [hkn, hmod, Nat.sub_zero]
        have : i.val + (k' + 2) - (k' + 1) + (k' + 1) = i.val + (k' + 2) := by omega
        rw [this]
      · have hmod : (n + 1) % (k' + 2) = n % (k' + 2) + 1 := by
          rw [Nat.add_mod, h1mod, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        have : i.val + (k' + 2) - n % (k' + 2) + (k' + 1) =
            (i.val + (k' + 2) - (n % (k' + 2) + 1)) + (k' + 2) := by omega
        rw [this, Nat.add_mod_right]

private lemma finRot1_to_zero (k : ℕ) (i : Fin (k + 1)) :
    ((finRot1 k) ^ i.val) i = 0 := by
  apply Fin.ext
  rw [finRot1_pow_val k i.val i, Nat.mod_eq_of_lt i.isLt]
  have : i.val + (k + 1) - i.val = k + 1 := by omega
  rw [this, Nat.mod_self]
  rfl

private lemma sMatStr_cyclic_ncPowCoeff {p q : ℕ} {Ω : Type} [Ring Ω] [Algebra ℚ Ω]
    (D : GradedDGA Ω) {X Y : SMat p q Ω} (hX : sMatPar D X = X) (hY : sMatPar D Y = Y)
    (k r : ℕ) :
    ((k + 1 : ℕ) : ℚ) • sMatStr (sMatMul D Y (ncPowCoeff D X Y k r)) =
      ((r + 1 : ℕ) : ℚ) • sMatStr (ncPowCoeff D X Y (k + 1) (r + 1)) := by
  have hnat : (k + 1) • sMatStr (sMatMul D Y (ncPowCoeff D X Y k r)) =
      (r + 1) • sMatStr (ncPowCoeff D X Y (k + 1) (r + 1)) := by
    rw [ncPowCoeff_eq_sum_wordProd D X Y k r, ncPowCoeff_eq_sum_wordProd D X Y (k + 1) (r + 1)]
    have hmul : sMatMul D Y (∑ s' ∈ (Finset.univ : Finset (Fin k)).powersetCard r,
        wordProd D X Y k s') =
        ∑ s' ∈ (Finset.univ : Finset (Fin k)).powersetCard r,
          sMatMul D Y (wordProd D X Y k s') := by
      generalize (Finset.univ : Finset (Fin k)).powersetCard r = T
      classical
      induction T using Finset.induction with
      | empty => simp [sMatMul_zero_right]
      | insert a t ha ih => rw [Finset.sum_insert ha, sMatMul_add_right, ih, Finset.sum_insert ha]
    have hstr_sum : ∀ {α : Type} (T : Finset α) (f : α → SMat p q Ω),
        sMatStr (∑ a ∈ T, f a) = ∑ a ∈ T, sMatStr (f a) := by
      intro α T f
      classical
      induction T using Finset.induction with
      | empty => simp [sMatStr_zero]
      | insert a t ha ih => rw [Finset.sum_insert ha, sMatStr_add, ih, Finset.sum_insert ha]
    rw [hmul, hstr_sum, hstr_sum]
    -- Double-count pairs (i, s) with i ∈ s, |s| = r + 1
    let S := (Finset.univ : Finset (Fin (k + 1))).powersetCard (r + 1)
    let T := (Finset.univ : Finset (Fin k)).powersetCard r
    have hRHS : (r + 1) • ∑ s ∈ S, sMatStr (wordProd D X Y (k + 1) s) =
        ∑ p ∈ S.sigma (fun s => s), sMatStr (wordProd D X Y (k + 1) p.1) := by
      rw [Finset.sum_sigma, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro s hs
      simp only [S, Finset.mem_powersetCard] at hs
      dsimp only
      rw [Finset.sum_const, hs.2]
    have hLHS : (k + 1) • ∑ s' ∈ T, sMatStr (sMatMul D Y (wordProd D X Y k s')) =
        ∑ p ∈ (Finset.univ : Finset (Fin (k + 1))) ×ˢ T,
          sMatStr (sMatMul D Y (wordProd D X Y k p.2)) := by
      rw [Finset.sum_product]; dsimp only; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [hLHS, hRHS]
    -- Bijection: (i, s') ↦ (rot^{-i}(insert 0 (succ s')), i)
    let toPair : Fin (k + 1) × Finset (Fin k) → (s : Finset (Fin (k + 1))) × Fin (k + 1) :=
      fun p =>
        let s0 := insert (0 : Fin (k + 1)) (p.2.map ⟨Fin.succ, Fin.succ_injective k⟩)
        ⟨s0.map (((finRot1 k) ^ p.1.val).symm).toEmbedding, p.1⟩
    let ofPair : ((s : Finset (Fin (k + 1))) × Fin (k + 1)) → Fin (k + 1) × Finset (Fin k) :=
      fun p =>
        let s0 := p.1.map ((finRot1 k) ^ p.2.val).toEmbedding
        (p.2, Finset.univ.filter (fun j : Fin k => Fin.succ j ∈ s0))
    apply Finset.sum_nbij' toPair ofPair
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_univ, true_and, T, Finset.mem_powersetCard,
        Finset.subset_univ] at hp
      simp only [toPair, Finset.mem_sigma, S, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      refine ⟨?_, ?_⟩
      · rw [Finset.card_map, Finset.card_insert_of_notMem (by simp), Finset.card_map, hp]
      · simp only [Finset.mem_map, Equiv.coe_toEmbedding]
        refine ⟨0, Finset.mem_insert_self _ _, ?_⟩
        rw [Equiv.symm_apply_eq]
        exact (finRot1_to_zero k p.1).symm
    · intro p hp
      simp only [Finset.mem_sigma, S, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hp
      simp only [ofPair, Finset.mem_product, Finset.mem_univ, true_and, T, Finset.mem_powersetCard,
        Finset.subset_univ]
      set s0 := p.1.map ((finRot1 k) ^ p.2.val).toEmbedding
      have h0 : (0 : Fin (k + 1)) ∈ s0 := by
        simp only [s0, Finset.mem_map, Equiv.coe_toEmbedding]
        exact ⟨p.2, hp.2, finRot1_to_zero k p.2⟩
      have hbij : insert (0 : Fin (k + 1))
          ((Finset.univ.filter (fun j : Fin k => Fin.succ j ∈ s0)).map
            ⟨Fin.succ, Fin.succ_injective k⟩) = s0 := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro (rfl | ⟨y, hy, rfl⟩)
          · exact h0
          · exact hy
        · revert x
          exact Fin.cases (fun _ => Or.inl rfl) (fun y hy => Or.inr ⟨y, hy, rfl⟩)
      have hcard : (Finset.univ.filter (fun j : Fin k => Fin.succ j ∈ s0)).card + 1 = r + 1 := by
        rw [← Finset.card_map ⟨Fin.succ, Fin.succ_injective k⟩,
          ← Finset.card_insert_of_notMem (a := (0 : Fin (k + 1))) (by simp), hbij, Finset.card_map, hp.1]
      omega
    · intro p _
      simp only [ofPair, toPair]
      apply Prod.ext
      · rfl
      · ext x
        simp
    · intro p hp
      simp only [Finset.mem_sigma] at hp
      simp only [toPair, ofPair]
      apply Sigma.ext
      · set s0 := p.1.map ((finRot1 k) ^ p.2.val).toEmbedding
        have h0 : (0 : Fin (k + 1)) ∈ s0 := by
          simp only [s0, Finset.mem_map, Equiv.coe_toEmbedding]
          exact ⟨p.2, hp.2, finRot1_to_zero k p.2⟩
        have hbij : insert (0 : Fin (k + 1))
            ((Finset.univ.filter (fun j : Fin k => Fin.succ j ∈ s0)).map
              ⟨Fin.succ, Fin.succ_injective k⟩) = s0 := by
          ext x
          simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Function.Embedding.coeFn_mk]
          constructor
          · rintro (rfl | ⟨y, hy, rfl⟩)
            · exact h0
            · exact hy
          · revert x
            exact Fin.cases (fun _ => Or.inl rfl) (fun y hy => Or.inr ⟨y, hy, rfl⟩)
        rw [hbij]
        ext x
        simp [s0]
      · exact HEq.rfl
    · intro p _
      simp only [toPair]
      set s0 := insert (0 : Fin (k + 1)) (p.2.map ⟨Fin.succ, Fin.succ_injective k⟩)
      have hrot := sMatStr_wordProd_rot_iter D hX hY k p.1.val
        (s0.map (((finRot1 k) ^ p.1.val).symm).toEmbedding)
      have hcancel : (s0.map (((finRot1 k) ^ p.1.val).symm).toEmbedding).map
          ((finRot1 k) ^ p.1.val).toEmbedding = s0 := by
        ext x; simp
      rw [hcancel] at hrot
      rw [← hrot]
      congr 1
      conv_rhs => unfold wordProd; dsimp only
      have h0 : (0 : Fin (k + 1)) ∈ s0 := Finset.mem_insert_self _ _
      have hpre : Finset.univ.filter (fun j : Fin k => Fin.succ j ∈ s0) = p.2 := by
        ext x; simp [s0]
      rw [if_pos h0, hpre]
  have h1 : ((k + 1 : ℕ) : ℚ) • sMatStr (sMatMul D Y (ncPowCoeff D X Y k r)) =
      (k + 1) • sMatStr (sMatMul D Y (ncPowCoeff D X Y k r)) := by
    rw [← Nat.cast_smul_eq_nsmul ℚ]
  have h2 : ((r + 1 : ℕ) : ℚ) • sMatStr (ncPowCoeff D X Y (k + 1) (r + 1)) =
      (r + 1) • sMatStr (ncPowCoeff D X Y (k + 1) (r + 1)) := by
    rw [← Nat.cast_smul_eq_nsmul ℚ]
  rw [h1, h2, hnat]

private lemma ncPowCoeff_zero_of_lt {p q : ℕ} {Ω : Type} [Ring Ω] [Algebra ℚ Ω] (D : GradedDGA Ω)
    (X Y : SMat p q Ω) :
    ∀ k r, k < r → ncPowCoeff D X Y k r = 0
  | 0, 0, h => (Nat.lt_irrefl 0 h).elim
  | 0, _ + 1, _ => rfl
  | k + 1, 0, h => (Nat.not_lt_zero _ h).elim
  | k + 1, r + 1, h => by
    simp only [ncPowCoeff]
    rw [ncPowCoeff_zero_of_lt D X Y k (r + 1) (by omega),
      ncPowCoeff_zero_of_lt D X Y k r (by omega),
      sMatMul_zero_right, sMatMul_zero_right, add_zero]

private lemma isMatDeg_mul {p q : ℕ} {Ω : Type} [Ring Ω] [Algebra ℚ Ω] (D : GradedDGA Ω)
    {d1 d2 : ℕ} {M N : SMat p q Ω} (hM : IsMatDeg D d1 M) (hN : IsMatDeg D d2 N) :
    IsMatDeg D (d1 + d2) (sMatMul D M N) := by
  intro i k
  unfold sMatMul
  apply isDeg_sum
  intro j _
  apply D.mul_mem (hM i j)
  split_ifs
  · exact hN j k
  · exact σ_isDeg D (hN j k)

private lemma isMatDeg_ncPowCoeff {p q : ℕ} {Ω : Type} [Ring Ω] [Algebra ℚ Ω] (D : GradedDGA Ω)
    {X Y : SMat p q Ω} (hX : IsMatDeg D 2 X) (hY : IsMatDeg D 1 Y) :
    ∀ k r, r ≤ k → IsMatDeg D (2 * k - r) (ncPowCoeff D X Y k r)
  | 0, 0, _ => by
    intro i j; unfold ncPowCoeff sMatId
    split_ifs
    · exact D.one_mem
    · exact D.zero_mem 0
  | 0, r + 1, h => (Nat.not_succ_le_zero r h).elim
  | k + 1, 0, _ => by
    simp only [ncPowCoeff]
    have hdeg : 2 + (2 * k - 0) = 2 * (k + 1) - 0 := by omega
    rw [← hdeg]
    exact isMatDeg_mul D hX (isMatDeg_ncPowCoeff D hX hY k 0 (Nat.zero_le k))
  | k + 1, r + 1, h => by
    simp only [ncPowCoeff]
    by_cases hr : r + 1 ≤ k
    · have h1 := isMatDeg_mul D hX (isMatDeg_ncPowCoeff D hX hY k (r + 1) hr)
      have h2 := isMatDeg_mul D hY (isMatDeg_ncPowCoeff D hX hY k r (by omega))
      have hd1 : 2 + (2 * k - (r + 1)) = 2 * (k + 1) - (r + 1) := by omega
      have hd2 : 1 + (2 * k - r) = 2 * (k + 1) - (r + 1) := by omega
      rw [hd1] at h1
      rw [hd2] at h2
      intro i j
      exact D.add_mem _ (h1 i j) (h2 i j)
    · rw [ncPowCoeff_zero_of_lt D X Y k (r + 1) (by omega), sMatMul_zero_right, zero_add]
      have h2 := isMatDeg_mul D hY (isMatDeg_ncPowCoeff D hX hY k r (by omega))
      have hd2 : 1 + (2 * k - r) = 2 * (k + 1) - (r + 1) := by omega
      rw [hd2] at h2
      exact h2

private lemma ncPowCoeff_vanish_dim {p q : ℕ} {Ω : Type} [Ring Ω] [Algebra ℚ Ω] (D : GradedDGA Ω)
    {X Y : SMat p q Ω} (hX : IsMatDeg D 2 X) (hY : IsMatDeg D 1 Y)
    {k r : ℕ} (hk : D.dim < k) :
    ncPowCoeff D X Y k r = 0 := by
  by_cases hr : r ≤ k
  · funext i j
    exact D.vanish_above (by omega) (isMatDeg_ncPowCoeff D hX hY k r hr i j)
  · exact ncPowCoeff_zero_of_lt D X Y k r (by omega)

private lemma ncPowCoeff_zero_col {p q : ℕ} {Ω : Type} [Ring Ω] [Algebra ℚ Ω] (D : GradedDGA Ω)
    (X Y : SMat p q Ω) :
    ∀ k, ncPowCoeff D X Y k 0 = sMatPow D X k
  | 0 => rfl
  | k + 1 => by simp [ncPowCoeff, sMatPow, ncPowCoeff_zero_col D X Y k]

private lemma ncPowCoeff_bianchi {p q : ℕ} {Ω : Type} [Ring Ω] [Algebra ℚ Ω] (D : GradedDGA Ω)
    {A v : SMat p q Ω} (hA : sMatPar D A = -A) (hv : sMatPar D v = -v)
    (hv2 : sMatMul D v v = sMatId) :
    let R := curv D A
    let Dv := covDiff D A v
    let nab : SMat p q Ω → SMat p q Ω := fun M => sMatDiff D M + sMatMul D A M - sMatMul D M A
    let cv : SMat p q Ω → SMat p q Ω := fun M => sMatMul D v M - sMatMul D M v
    (∀ k, nab (ncPowCoeff D R Dv k 0) = 0) ∧
    (∀ k r, nab (ncPowCoeff D R Dv k (r + 1)) + cv (ncPowCoeff D R Dv k r) = 0) := by
  intro R Dv nab cv
  have hR_par : sMatPar D R = R := sMatPar_curv_of_odd D hA
  have hDv_par : sMatPar D Dv = Dv := sMatPar_covDiff_of_odd D hA hv
  have hnab_mul : ∀ M N : SMat p q Ω, sMatPar D M = M →
      nab (sMatMul D M N) = sMatMul D (nab M) N + sMatMul D M (nab N) := by
    intro M N hM
    simp only [nab]
    rw [sMatDiff_mul, hM, sMatMul_sub_left, sMatMul_add_left,
      sMatMul_sub_right, sMatMul_add_right]
    simp_rw [sMatMul_assoc]
    abel
  have hcv_mul : ∀ M N : SMat p q Ω,
      cv (sMatMul D M N) = sMatMul D (cv M) N + sMatMul D M (cv N) := by
    intro M N
    simp only [cv]
    rw [sMatMul_sub_left, sMatMul_sub_right, sMatMul_assoc, sMatMul_assoc, sMatMul_assoc]
    abel
  have hnab_R : nab R = 0 := super_bianchi D hA
  have hnab_Dv : nab Dv + cv R = 0 := by
    -- Compute d(Dv) + A⋆Dv - Dv⋆A + v⋆R - R⋆v = 0
    have hdDv : sMatDiff D Dv =
        sMatMul D (sMatDiff D A) v - sMatMul D A (sMatDiff D v) +
        sMatMul D (sMatDiff D v) A - sMatMul D v (sMatDiff D A) := by
      show sMatDiff D (sMatDiff D v + sMatMul D A v + sMatMul D v A) = _
      rw [sMatDiff_add, sMatDiff_add, sMatDiff_sq, zero_add,
        sMatDiff_mul, sMatDiff_mul, hA, hv, sMatMul_neg_left, sMatMul_neg_left]
      abel
    have hADv : sMatMul D A Dv =
        sMatMul D A (sMatDiff D v) + sMatMul D A (sMatMul D A v) + sMatMul D A (sMatMul D v A) := by
      show sMatMul D A (sMatDiff D v + sMatMul D A v + sMatMul D v A) = _
      rw [sMatMul_add_right, sMatMul_add_right]
    have hDvA : sMatMul D Dv A =
        sMatMul D (sMatDiff D v) A + sMatMul D (sMatMul D A v) A + sMatMul D (sMatMul D v A) A := by
      show sMatMul D (sMatDiff D v + sMatMul D A v + sMatMul D v A) A = _
      rw [sMatMul_add_left, sMatMul_add_left]
    have hvR : sMatMul D v R = sMatMul D v (sMatDiff D A) + sMatMul D v (sMatMul D A A) :=
      sMatMul_add_right D v (sMatDiff D A) (sMatMul D A A)
    have hRv : sMatMul D R v = sMatMul D (sMatDiff D A) v + sMatMul D (sMatMul D A A) v :=
      sMatMul_add_left D (sMatDiff D A) (sMatMul D A A) v
    simp only [nab, cv]
    rw [hdDv, hADv, hDvA, hvR, hRv]
    simp_rw [sMatMul_assoc]
    abel
  have hcv_Dv : cv Dv = 0 := by
    have hI : nab (sMatMul D v v) = 0 := by
      rw [hv2]
      simp only [nab]
      rw [sMatDiff_id, sMatMul_id_right, sMatMul_id_left, zero_add, sub_self]
    have hexp : nab (sMatMul D v v) = sMatMul D Dv v - sMatMul D v Dv := by
      simp only [nab, Dv, covDiff]
      rw [sMatDiff_mul, hv, sMatMul_neg_left,
        sMatMul_add_left, sMatMul_add_left, sMatMul_add_right, sMatMul_add_right]
      simp_rw [sMatMul_assoc]
      abel
    rw [hexp] at hI
    simp only [cv]
    have : sMatMul D v Dv - sMatMul D Dv v = -(sMatMul D Dv v - sMatMul D v Dv) := by abel
    rw [this, hI, neg_zero]
  have h0 : ∀ k, nab (ncPowCoeff D R Dv k 0) = 0 := by
    intro k
    induction k with
    | zero =>
      simp only [ncPowCoeff, nab]
      rw [sMatDiff_id, sMatMul_id_right, sMatMul_id_left, zero_add, sub_self]
    | succ k ih =>
      simp only [ncPowCoeff]
      rw [hnab_mul R _ hR_par, hnab_R, ih, sMatMul_zero_left, sMatMul_zero_right, add_zero]
  refine ⟨h0, ?_⟩
  intro k
  induction k with
  | zero =>
    intro r
    cases r with
    | zero =>
      simp only [ncPowCoeff, nab, cv]
      have h0d : sMatDiff D (0 : SMat p q Ω) = 0 := by funext i j; exact d_zero D
      rw [h0d, sMatMul_zero_right, sMatMul_zero_left, sMatMul_id_right, sMatMul_id_left]
      abel
    | succ r =>
      simp only [ncPowCoeff, nab, cv]
      have h0d : sMatDiff D (0 : SMat p q Ω) = 0 := by funext i j; exact d_zero D
      simp_rw [h0d, sMatMul_zero_right, sMatMul_zero_left]
      abel
  | succ k ih =>
    intro r
    have hnab_add : ∀ M N : SMat p q Ω, nab (M + N) = nab M + nab N := by
      intro M N; simp only [nab]
      rw [sMatDiff_add, sMatMul_add_right, sMatMul_add_left]; abel
    have hcv_add : ∀ M N : SMat p q Ω, cv (M + N) = cv M + cv N := by
      intro M N; simp only [cv]
      rw [sMatMul_add_right, sMatMul_add_left]; abel
    cases r with
    | zero =>
      simp only [ncPowCoeff]
      rw [hnab_add, hnab_mul R _ hR_par, hnab_mul Dv _ hDv_par, hnab_R, sMatMul_zero_left, zero_add]
      rw [hcv_mul R _, h0 k, sMatMul_zero_right, add_zero]
      have h1 : sMatMul D R (nab (ncPowCoeff D R Dv k 1)) +
          sMatMul D R (cv (ncPowCoeff D R Dv k 0)) = 0 := by
        rw [← sMatMul_add_right, ih 0, sMatMul_zero_right]
      have h2 : sMatMul D (nab Dv) (ncPowCoeff D R Dv k 0) +
          sMatMul D (cv R) (ncPowCoeff D R Dv k 0) = 0 := by
        rw [← sMatMul_add_left, hnab_Dv, sMatMul_zero_left]
      calc
        sMatMul D R (nab (ncPowCoeff D R Dv k 1)) +
            sMatMul D (nab Dv) (ncPowCoeff D R Dv k 0) +
            (sMatMul D (cv R) (ncPowCoeff D R Dv k 0) +
              sMatMul D R (cv (ncPowCoeff D R Dv k 0)))
            = (sMatMul D R (nab (ncPowCoeff D R Dv k 1)) +
                sMatMul D R (cv (ncPowCoeff D R Dv k 0))) +
              (sMatMul D (nab Dv) (ncPowCoeff D R Dv k 0) +
                sMatMul D (cv R) (ncPowCoeff D R Dv k 0)) := by abel
        _ = 0 + 0 := by rw [h1, h2]
        _ = 0 := add_zero 0
    | succ r =>
      simp only [ncPowCoeff]
      rw [hnab_add, hnab_mul R _ hR_par, hnab_mul Dv _ hDv_par, hnab_R, sMatMul_zero_left, zero_add]
      rw [hcv_add, hcv_mul R _, hcv_mul Dv _, hcv_Dv, sMatMul_zero_left, zero_add]
      have h1 : sMatMul D R (nab (ncPowCoeff D R Dv k (r + 2))) +
          sMatMul D R (cv (ncPowCoeff D R Dv k (r + 1))) = 0 := by
        rw [← sMatMul_add_right, ih (r + 1), sMatMul_zero_right]
      have h2 : sMatMul D (nab Dv) (ncPowCoeff D R Dv k (r + 1)) +
          sMatMul D (cv R) (ncPowCoeff D R Dv k (r + 1)) = 0 := by
        rw [← sMatMul_add_left, hnab_Dv, sMatMul_zero_left]
      have h3 : sMatMul D Dv (nab (ncPowCoeff D R Dv k (r + 1))) +
          sMatMul D Dv (cv (ncPowCoeff D R Dv k r)) = 0 := by
        rw [← sMatMul_add_right, ih r, sMatMul_zero_right]
      calc
        sMatMul D R (nab (ncPowCoeff D R Dv k (r + 2))) +
            (sMatMul D (nab Dv) (ncPowCoeff D R Dv k (r + 1)) +
              sMatMul D Dv (nab (ncPowCoeff D R Dv k (r + 1)))) +
            (sMatMul D (cv R) (ncPowCoeff D R Dv k (r + 1)) +
              sMatMul D R (cv (ncPowCoeff D R Dv k (r + 1))) +
              sMatMul D Dv (cv (ncPowCoeff D R Dv k r)))
            = (sMatMul D R (nab (ncPowCoeff D R Dv k (r + 2))) +
                sMatMul D R (cv (ncPowCoeff D R Dv k (r + 1)))) +
              (sMatMul D (nab Dv) (ncPowCoeff D R Dv k (r + 1)) +
                sMatMul D (cv R) (ncPowCoeff D R Dv k (r + 1))) +
              (sMatMul D Dv (nab (ncPowCoeff D R Dv k (r + 1))) +
                sMatMul D Dv (cv (ncPowCoeff D R Dv k r))) := by abel
        _ = 0 + 0 + 0 := by rw [h1, h2, h3]
        _ = 0 := by simp

private lemma pillar1_transgression {p q : ℕ} {Ω : Type} [Ring Ω] [Algebra ℚ Ω]
    (D : GradedDGA Ω) (A v : SMat p q Ω)
    (hAe : IsEvenBlock A) (hAd : IsMatDeg D 1 A)
    (hvo : IsOddBlock v) (hvd : IsMatDeg D 0 v)
    (hv2 : sMatMul D v v = sMatId) :
    quillenP D A v 0 = chernChar D A ∧
    (∀ r : ℕ,
      D.d (quillenQ D A v (r + 1)) =
        (2 : ℚ) • quillenP D A v r - ((r + 2 : ℕ) : ℚ) • quillenP D A v (r + 2)) ∧
    D.d (quillenTransgression D A v) = chernChar D A := by
  have hA : sMatPar D A = -A := sMatPar_even_deg1 D hAe hAd
  have hv : sMatPar D v = -v := sMatPar_odd_deg0 D hvo hvd
  set R := curv D A
  set Dv := covDiff D A v
  have hR_par : sMatPar D R = R := sMatPar_curv_of_odd D hA
  have hDv_par : sMatPar D Dv = Dv := sMatPar_covDiff_of_odd D hA hv
  have hR_deg : IsMatDeg D 2 R := by
    intro i j
    exact D.add_mem 2 (D.d_deg (hAd i j)) (isMatDeg_mul D hAd hAd i j)
  have hDv_deg : IsMatDeg D 1 Dv := by
    intro i j
    have h1 : IsMatDeg D 1 (sMatMul D A v) := isMatDeg_mul D hAd hvd
    have h2 : IsMatDeg D 1 (sMatMul D v A) := by
      have := isMatDeg_mul D hvd hAd
      simpa using this
    exact D.add_mem 1 (D.add_mem 1 (D.d_deg (hvd i j)) (h1 i j)) (h2 i j)
  have hP0 : quillenP D A v 0 = chernChar D A := by
    unfold quillenP chernChar
    apply Finset.sum_congr rfl
    intro k _
    rw [ncPowCoeff_zero_col]
  have hrec : ∀ r : ℕ,
      D.d (quillenQ D A v (r + 1)) =
        (2 : ℚ) • quillenP D A v r - ((r + 2 : ℕ) : ℚ) • quillenP D A v (r + 2) := by
    intro r
    have hbianchi := (ncPowCoeff_bianchi D hA hv hv2).2
    -- For each k, d(str(v ⋆ W(k, r+1))) = str(Dv ⋆ W(k, r+1)) + 2 • str(W(k, r))
    have hterm : ∀ k : ℕ,
        D.d (sMatStr (sMatMul D v (ncPowCoeff D R Dv k (r + 1)))) =
          sMatStr (sMatMul D Dv (ncPowCoeff D R Dv k (r + 1))) +
            (2 : ℚ) • sMatStr (ncPowCoeff D R Dv k r) := by
      intro k
      set W1 := ncPowCoeff D R Dv k (r + 1)
      set W0 := ncPowCoeff D R Dv k r
      have hW1_par : sMatPar D W1 = W1 := sMatPar_ncPowCoeff D hR_par hDv_par k (r + 1)
      have hW0_par : sMatPar D W0 = W0 := sMatPar_ncPowCoeff D hR_par hDv_par k r
      have hC_par : sMatPar D (sMatMul D v W1) = -(sMatMul D v W1) := by
        rw [sMatPar_mul, hv, hW1_par, sMatMul_neg_left]
      rw [d_sMatStr_eq_cov D hA hC_par]
      have hcov : sMatDiff D (sMatMul D v W1) + sMatMul D A (sMatMul D v W1) +
            sMatMul D (sMatMul D v W1) A =
          sMatMul D Dv W1 -
            sMatMul D v (sMatDiff D W1 + sMatMul D A W1 - sMatMul D W1 A) := by
        rw [sMatDiff_mul, hv, sMatMul_neg_left, sMatMul_sub_right, sMatMul_add_right]
        show sMatMul D (sMatDiff D v) W1 + -(sMatMul D v (sMatDiff D W1)) +
            sMatMul D A (sMatMul D v W1) + sMatMul D (sMatMul D v W1) A =
          sMatMul D (sMatDiff D v + sMatMul D A v + sMatMul D v A) W1 - _
        simp_rw [sMatMul_add_left, sMatMul_assoc]
        abel
      rw [hcov]
      have hsub : -(sMatDiff D W1 + sMatMul D A W1 - sMatMul D W1 A) =
          sMatMul D v W0 - sMatMul D W0 v := by
        have hb := hbianchi k r
        exact (eq_neg_of_add_eq_zero_right hb).symm
      rw [sub_eq_add_neg, ← sMatMul_neg_right, hsub, sMatStr_add]
      congr 1
      rw [sMatMul_sub_right, ← sMatMul_assoc, hv2, sMatMul_id_left, sMatStr_sub]
      have hW0v_par : sMatPar D (sMatMul D W0 v) = -(sMatMul D W0 v) := by
        rw [sMatPar_mul, hW0_par, hv, sMatMul_neg_right]
      rw [sMatStr_mul_anticomm_odd D hv hW0v_par, sMatMul_assoc, hv2, sMatMul_id_right,
        sub_neg_eq_add, ← two_smul ℚ]
    unfold quillenQ quillenP
    rw [d_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    have hsplit : ∑ k ∈ Finset.range (D.dim + 1),
        D.d ((((-1 : ℚ) ^ k) / (Nat.factorial k : ℚ)) •
          sMatStr (sMatMul D v (ncPowCoeff D R Dv k (r + 1)))) =
        (∑ k ∈ Finset.range (D.dim + 1),
          (((-1 : ℚ) ^ k) / (Nat.factorial k : ℚ)) •
            sMatStr (sMatMul D Dv (ncPowCoeff D R Dv k (r + 1)))) +
        (∑ k ∈ Finset.range (D.dim + 1),
          (2 : ℚ) • ((((-1 : ℚ) ^ k) / (Nat.factorial k : ℚ)) •
            sMatStr (ncPowCoeff D R Dv k r))) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      rw [D.d_smul, hterm k, smul_add, smul_comm (2 : ℚ)]
    rw [hsplit, Finset.sum_sub_distrib]
    rw [add_comm, sub_eq_add_neg]
    congr 1
    -- Show ∑_{k=0}^m ((-1)^k / k!) str(Dv ⋆ W(k, r+1)) = - (r+2) ∑_{k=0}^m ((-1)^k / k!) str(W(k, r+2))
    have hterm2 : ∀ k : ℕ,
        (((-1 : ℚ) ^ k) / (Nat.factorial k : ℚ)) •
          sMatStr (sMatMul D Dv (ncPowCoeff D R Dv k (r + 1))) =
        -(((r + 2 : ℕ) : ℚ) •
          ((((-1 : ℚ) ^ (k + 1)) / (Nat.factorial (k + 1) : ℚ)) •
            sMatStr (ncPowCoeff D R Dv (k + 1) (r + 2)))) := by
      intro k
      have hk_ne : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hfac : (Nat.factorial (k + 1) : ℚ) = ((k + 1 : ℕ) : ℚ) * (Nat.factorial k : ℚ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      have hcyc := sMatStr_cyclic_ncPowCoeff D hR_par hDv_par k (r + 1)
      have hcoeff : ((-1 : ℚ) ^ k) / (Nat.factorial k : ℚ) =
          -(((((-1 : ℚ) ^ (k + 1)) / (Nat.factorial (k + 1) : ℚ))) * ((k + 1 : ℕ) : ℚ)) := by
        rw [pow_succ, hfac]
        field_simp [hk_ne]
      rw [hcoeff, neg_smul, mul_smul, hcyc, smul_comm]
    simp_rw [hterm2, Finset.sum_neg_distrib]
    congr 1
    -- Reindex ∑_{k=0}^m f(k+1) = ∑_{k=0}^m f(k) using f(0) = 0 and f(m+1) = 0
    let f : ℕ → Ω := fun k =>
      ((r + 2 : ℕ) : ℚ) • ((((-1 : ℚ) ^ k) / (Nat.factorial k : ℚ)) •
        sMatStr (ncPowCoeff D R Dv k (r + 2)))
    have hf0 : f 0 = 0 := by
      simp [f, ncPowCoeff, sMatStr_zero]
    have hfm : f (D.dim + 1) = 0 := by
      simp [f, ncPowCoeff_vanish_dim D hR_deg hDv_deg (Nat.lt_succ_self D.dim), sMatStr_zero]
    have hshift : ∑ k ∈ Finset.range (D.dim + 1), f (k + 1) =
        ∑ k ∈ Finset.range (D.dim + 1), f k := by
      have h1 := Finset.sum_range_succ f (D.dim + 1)
      have h2 := Finset.sum_range_succ' f (D.dim + 1)
      rw [hfm, add_zero] at h1
      rw [hf0, add_zero] at h2
      rw [← h2, h1]
    exact hshift
  refine ⟨hP0, hrec, ?_⟩
  -- Telescope ∑_{j=0}^m (j!/2) d(Q_{2j+1}) = P_0 - (m+1)! P_{2(m+1)} = ch(∇)
  unfold quillenTransgression
  rw [d_sum]
  have htel : ∀ j : ℕ,
      D.d (((Nat.factorial j : ℚ) / 2) • quillenQ D A v (2 * j + 1)) =
        (Nat.factorial j : ℚ) • quillenP D A v (2 * j) -
          (Nat.factorial (j + 1) : ℚ) • quillenP D A v (2 * (j + 1)) := by
    intro j
    rw [D.d_smul, hrec (2 * j), smul_sub, smul_smul, smul_smul]
    have h1 : (Nat.factorial j : ℚ) / 2 * 2 = (Nat.factorial j : ℚ) := by ring
    have h2 : (Nat.factorial j : ℚ) / 2 * ((2 * j + 2 : ℕ) : ℚ) =
        (Nat.factorial (j + 1) : ℚ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
      push_cast
      ring
    rw [h1, h2]
    have hidx : 2 * j + 2 = 2 * (j + 1) := by omega
    rw [hidx]
  simp_rw [htel]
  have hsum_tel : ∀ n : ℕ,
      ∑ j ∈ Finset.range n,
        ((Nat.factorial j : ℚ) • quillenP D A v (2 * j) -
          (Nat.factorial (j + 1) : ℚ) • quillenP D A v (2 * (j + 1))) =
      (Nat.factorial 0 : ℚ) • quillenP D A v 0 -
        (Nat.factorial n : ℚ) • quillenP D A v (2 * n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      abel
  rw [hsum_tel (D.dim + 1)]
  have hvan : quillenP D A v (2 * (D.dim + 1)) = 0 := by
    unfold quillenP
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_range] at hk
    rw [ncPowCoeff_zero_of_lt D R Dv k (2 * (D.dim + 1)) (by omega), sMatStr_zero, smul_zero]
  rw [hvan, smul_zero, sub_zero, Nat.factorial_zero, Nat.cast_one, one_smul, hP0]

/-! ### Private Helpers: Mapping Cone Equivalence & Identities -/

private def coneIdxInv {pE qE pF qF : ℕ} :
    (Fin pE ⊕ Fin qE) ⊕ (Fin pF ⊕ Fin qF) → Fin (qE + pF) ⊕ Fin (pE + qF)
  | .inl (.inl a) => .inr (Fin.castAdd qF a)
  | .inl (.inr b) => .inl (Fin.castAdd pF b)
  | .inr (.inl c) => .inl (Fin.natAdd qE c)
  | .inr (.inr d) => .inr (Fin.natAdd pE d)

private lemma coneIdx_left_inv {pE qE pF qF : ℕ}
    (i : Fin (qE + pF) ⊕ Fin (pE + qF)) :
    coneIdxInv (coneIdx i) = i := by
  cases i with
  | inl x =>
    refine Fin.addCases (fun a => ?_) (fun b => ?_) x
    · simp [coneIdx, coneIdxInv]
    · simp [coneIdx, coneIdxInv]
  | inr y =>
    refine Fin.addCases (fun a => ?_) (fun b => ?_) y
    · simp [coneIdx, coneIdxInv]
    · simp [coneIdx, coneIdxInv]

private lemma coneIdx_right_inv {pE qE pF qF : ℕ}
    (x : (Fin pE ⊕ Fin qE) ⊕ (Fin pF ⊕ Fin qF)) :
    coneIdx (coneIdxInv x) = x := by
  rcases x with (a | b) | (c | d) <;> simp [coneIdx, coneIdxInv]

private def coneEquiv (pE qE pF qF : ℕ) :
    (Fin (qE + pF) ⊕ Fin (pE + qF)) ≃ ((Fin pE ⊕ Fin qE) ⊕ (Fin pF ⊕ Fin qF)) where
  toFun := coneIdx
  invFun := coneIdxInv
  left_inv := coneIdx_left_inv
  right_inv := coneIdx_right_inv

private lemma idxPar_coneIdxInv_E {pE qE pF qF : ℕ} (a : Fin pE ⊕ Fin qE) :
    idxPar (coneIdxInv (pE := pE) (qE := qE) (pF := pF) (qF := qF) (.inl a)) = 1 - idxPar a := by
  cases a <;> rfl

private lemma idxPar_coneIdxInv_F {pE qE pF qF : ℕ} (b : Fin pF ⊕ Fin qF) :
    idxPar (coneIdxInv (pE := pE) (qE := qE) (pF := pF) (qF := qF) (.inr b)) = idxPar b := by
  cases b <;> rfl

private lemma idxSign_coneIdxInv_E {pE qE pF qF : ℕ} (a : Fin pE ⊕ Fin qE) :
    idxSign (coneIdxInv (pE := pE) (qE := qE) (pF := pF) (qF := qF) (.inl a)) = -(idxSign a) := by
  cases a <;> rfl

private lemma idxSign_coneIdxInv_F {pE qE pF qF : ℕ} (b : Fin pF ⊕ Fin qF) :
    idxSign (coneIdxInv (pE := pE) (qE := qE) (pF := pF) (qF := qF) (.inr b)) = idxSign b := by
  cases b <;> rfl

private lemma idxPar_eq_cone_E {pE qE pF qF : ℕ} (a b : Fin pE ⊕ Fin qE) :
    (idxPar (coneIdxInv (pE := pE) (qE := qE) (pF := pF) (qF := qF) (.inl a)) =
      idxPar (coneIdxInv (pE := pE) (qE := qE) (pF := pF) (qF := qF) (.inl b))) ↔
    idxPar a = idxPar b := by
  cases a <;> cases b <;> simp [coneIdxInv, idxPar]

private lemma idxPar_eq_cone_F {pE qE pF qF : ℕ} (a b : Fin pF ⊕ Fin qF) :
    (idxPar (coneIdxInv (pE := pE) (qE := qE) (pF := pF) (qF := qF) (.inr a)) =
      idxPar (coneIdxInv (pE := pE) (qE := qE) (pF := pF) (qF := qF) (.inr b))) ↔
    idxPar a = idxPar b := by
  cases a <;> cases b <;> simp [coneIdxInv, idxPar]

private lemma coneConn_diff {pE qE pF qF : ℕ} {Ω : Type} [Ring Ω] [Algebra ℚ Ω] (D : GradedDGA Ω)
    (AE : SMat pE qE Ω) (AF : SMat pF qF Ω) :
    sMatDiff D (coneConn AE AF) = coneConn (sMatDiff D AE) (sMatDiff D AF) := by
  funext i j
  unfold sMatDiff coneConn
  cases coneIdx i <;> cases coneIdx j <;> simp [d_zero]

private lemma coneConn_mul {pE qE pF qF : ℕ} {Ω : Type} [Ring Ω] [Algebra ℚ Ω] (D : GradedDGA Ω)
    (XE YE : SMat pE qE Ω) (XF YF : SMat pF qF Ω) :
    sMatMul D (coneConn XE XF) (coneConn YE YF) =
      coneConn (sMatMul D XE YE) (sMatMul D XF YF) := by
  funext i k
  unfold sMatMul
  rw [← (coneEquiv pE qE pF qF).symm.sum_comp, Fintype.sum_sum_type]
  set inv := coneIdxInv (pE := pE) (qE := qE) (pF := pF) (qF := qF)
  have hsymm : ∀ x, (coneEquiv pE qE pF qF).symm x = inv x := fun _ => rfl
  simp_rw [hsymm]
  have hi : i = inv (coneIdx i) := (coneIdx_left_inv i).symm
  cases hci : coneIdx i with
  | inl a =>
    cases hck : coneIdx k with
    | inl c =>
      have hright : ∑ b : Fin pF ⊕ Fin qF,
          coneConn XE XF i (inv (.inr b)) *
            (if idxPar i = idxPar (inv (.inr b)) then coneConn YE YF (inv (.inr b)) k
             else D.σ (coneConn YE YF (inv (.inr b)) k)) = 0 := by
        apply Finset.sum_eq_zero; intro b _
        simp [coneConn, hci, inv, coneIdx_right_inv]
      rw [hright, add_zero]
      simp only [coneConn, hci, hck, inv, coneIdx_right_inv]
      apply Finset.sum_congr rfl
      intro b _
      congr 1
      rw [hi, hci]
      simp only [inv, idxPar_eq_cone_E]
    | inr c =>
      have h1 : ∑ b : Fin pE ⊕ Fin qE,
          coneConn XE XF i (inv (.inl b)) *
            (if idxPar i = idxPar (inv (.inl b)) then coneConn YE YF (inv (.inl b)) k
             else D.σ (coneConn YE YF (inv (.inl b)) k)) = 0 := by
        apply Finset.sum_eq_zero; intro b _
        simp [coneConn, hck, inv, coneIdx_right_inv, σ_zero]
      have h2 : ∑ b : Fin pF ⊕ Fin qF,
          coneConn XE XF i (inv (.inr b)) *
            (if idxPar i = idxPar (inv (.inr b)) then coneConn YE YF (inv (.inr b)) k
             else D.σ (coneConn YE YF (inv (.inr b)) k)) = 0 := by
        apply Finset.sum_eq_zero; intro b _
        simp [coneConn, hci, inv, coneIdx_right_inv]
      rw [h1, h2, add_zero]
      simp [coneConn, hci, hck]
  | inr a =>
    cases hck : coneIdx k with
    | inl c =>
      have h1 : ∑ b : Fin pE ⊕ Fin qE,
          coneConn XE XF i (inv (.inl b)) *
            (if idxPar i = idxPar (inv (.inl b)) then coneConn YE YF (inv (.inl b)) k
             else D.σ (coneConn YE YF (inv (.inl b)) k)) = 0 := by
        apply Finset.sum_eq_zero; intro b _
        simp [coneConn, hci, inv, coneIdx_right_inv]
      have h2 : ∑ b : Fin pF ⊕ Fin qF,
          coneConn XE XF i (inv (.inr b)) *
            (if idxPar i = idxPar (inv (.inr b)) then coneConn YE YF (inv (.inr b)) k
             else D.σ (coneConn YE YF (inv (.inr b)) k)) = 0 := by
        apply Finset.sum_eq_zero; intro b _
        simp [coneConn, hck, inv, coneIdx_right_inv, σ_zero]
      rw [h1, h2, add_zero]
      simp [coneConn, hci, hck]
    | inr c =>
      have hleft : ∑ b : Fin pE ⊕ Fin qE,
          coneConn XE XF i (inv (.inl b)) *
            (if idxPar i = idxPar (inv (.inl b)) then coneConn YE YF (inv (.inl b)) k
             else D.σ (coneConn YE YF (inv (.inl b)) k)) = 0 := by
        apply Finset.sum_eq_zero; intro b _
        simp [coneConn, hci, inv, coneIdx_right_inv]
      rw [hleft, zero_add]
      simp only [coneConn, hci, hck, inv, coneIdx_right_inv]
      apply Finset.sum_congr rfl
      intro b _
      congr 1
      rw [hi, hci]
      simp only [inv, idxPar_eq_cone_F]

private lemma coneConn_add {pE qE pF qF : ℕ} {Ω : Type} [AddCommGroup Ω]
    (XE YE : SMat pE qE Ω) (XF YF : SMat pF qF Ω) :
    coneConn XE XF + coneConn YE YF = coneConn (XE + YE) (XF + YF) := by
  funext i j; simp only [Pi.add_apply, coneConn]
  cases coneIdx i <;> cases coneIdx j <;> simp

private lemma coneConn_id {pE qE pF qF : ℕ} {Ω : Type} [Zero Ω] [One Ω] :
    coneConn (sMatId : SMat pE qE Ω) (sMatId : SMat pF qF Ω) = sMatId := by
  funext i j; unfold coneConn sMatId
  by_cases h : i = j
  · subst h
    cases coneIdx i <;> simp
  · have hne : coneIdx i ≠ coneIdx j := fun heq => h ((coneEquiv pE qE pF qF).injective heq)
    rw [if_neg h]
    cases hi : coneIdx i with
    | inl a =>
      cases hj : coneIdx j with
      | inl b =>
        have hab : a ≠ b := fun h' => hne (by rw [hi, hj, h'])
        simp [hab]
      | inr b => rfl
    | inr a =>
      cases hj : coneIdx j with
      | inl b => rfl
      | inr b =>
        have hab : a ≠ b := fun h' => hne (by rw [hi, hj, h'])
        simp [hab]

private lemma coneConn_pow {pE qE pF qF : ℕ} {Ω : Type} [Ring Ω] [Algebra ℚ Ω] (D : GradedDGA Ω)
    (XE : SMat pE qE Ω) (XF : SMat pF qF Ω) :
    ∀ k, sMatPow D (coneConn XE XF) k = coneConn (sMatPow D XE k) (sMatPow D XF k)
  | 0 => coneConn_id.symm
  | k + 1 => by
    simp only [sMatPow]
    rw [coneConn_pow D XE XF k, coneConn_mul]

private lemma sMatStr_coneConn {pE qE pF qF : ℕ} {Ω : Type} [AddCommGroup Ω]
    (XE : SMat pE qE Ω) (XF : SMat pF qF Ω) :
    sMatStr (coneConn XE XF) = sMatStr XF - sMatStr XE := by
  unfold sMatStr
  rw [← (coneEquiv pE qE pF qF).symm.sum_comp, Fintype.sum_sum_type]
  dsimp only [coneEquiv, Equiv.coe_fn_symm_mk]
  have hE : ∑ a : Fin pE ⊕ Fin qE,
      idxSign (coneIdxInv (pE := pE) (qE := qE) (pF := pF) (qF := qF) (.inl a)) •
        coneConn XE XF (coneIdxInv (.inl a)) (coneIdxInv (.inl a)) =
      -(∑ a : Fin pE ⊕ Fin qE, idxSign a • XE a a) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a _
    simp [coneConn, coneIdx_right_inv, idxSign_coneIdxInv_E]
  have hF : ∑ b : Fin pF ⊕ Fin qF,
      idxSign (coneIdxInv (pE := pE) (qE := qE) (pF := pF) (qF := qF) (.inr b)) •
        coneConn XE XF (coneIdxInv (.inr b)) (coneIdxInv (.inr b)) =
      ∑ b : Fin pF ⊕ Fin qF, idxSign b • XF b b := by
    apply Finset.sum_congr rfl
    intro b _
    simp [coneConn, coneIdx_right_inv, idxSign_coneIdxInv_F]
  rw [hE, hF, add_comm, ← sub_eq_add_neg]

/-! ### Private Helpers: Concrete 2D de Rham Algebra ToyForm -/

private def toyZero : ToyForm := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
private def toyOne : ToyForm := ⟨1, 0, 0, 0, 0, 0, 0, 0⟩

private def toyAdd (a b : ToyForm) : ToyForm :=
  ⟨a.f0 + b.f0, a.f1 + b.f1, a.fx0 + b.fx0, a.fx1 + b.fx1,
   a.fy0 + b.fy0, a.fy1 + b.fy1, a.fxy0 + b.fxy0, a.fxy1 + b.fxy1⟩

private def toyNeg (a : ToyForm) : ToyForm :=
  ⟨-a.f0, -a.f1, -a.fx0, -a.fx1, -a.fy0, -a.fy1, -a.fxy0, -a.fxy1⟩

private def toySmul (q : ℚ) (a : ToyForm) : ToyForm :=
  ⟨q * a.f0, q * a.f1, q * a.fx0, q * a.fx1, q * a.fy0, q * a.fy1, q * a.fxy0, q * a.fxy1⟩

/-- Graded-commutative product in `(ℚ[x] ⊗ Λ^•(dx, dy)) / (x^2, x dx)` extended by two
square-zero generators (`fx1` of degree 1, `fxy1` of degree 2). -/
private def toyMul (a b : ToyForm) : ToyForm :=
  ⟨a.f0 * b.f0,
   a.f0 * b.f1 + a.f1 * b.f0,
   a.f0 * b.fx0 + a.fx0 * b.f0,
   a.f0 * b.fx1 + a.fx1 * b.f0,
   a.f0 * b.fy0 + a.fy0 * b.f0,
   a.f0 * b.fy1 + a.f1 * b.fy0 + a.fy0 * b.f1 + a.fy1 * b.f0,
   a.f0 * b.fxy0 + a.fxy0 * b.f0 + a.fx0 * b.fy0 - a.fy0 * b.fx0,
   a.f0 * b.fxy1 + a.fxy1 * b.f0⟩

private lemma toyForm_ext {a b : ToyForm}
    (h1 : a.f0 = b.f0) (h2 : a.f1 = b.f1) (h3 : a.fx0 = b.fx0) (h4 : a.fx1 = b.fx1)
    (h5 : a.fy0 = b.fy0) (h6 : a.fy1 = b.fy1) (h7 : a.fxy0 = b.fxy0) (h8 : a.fxy1 = b.fxy1) :
    a = b := by
  cases a; cases b; simp only [ToyForm.mk.injEq] at *; exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

private lemma toyAdd_assoc (a b c : ToyForm) : toyAdd (toyAdd a b) c = toyAdd a (toyAdd b c) := by
  apply toyForm_ext <;> dsimp [toyAdd] <;> ring

private lemma toyZero_add (a : ToyForm) : toyAdd toyZero a = a := by
  apply toyForm_ext <;> dsimp [toyAdd, toyZero] <;> ring

private lemma toyAdd_zero (a : ToyForm) : toyAdd a toyZero = a := by
  apply toyForm_ext <;> dsimp [toyAdd, toyZero] <;> ring

private lemma toyAdd_comm (a b : ToyForm) : toyAdd a b = toyAdd b a := by
  apply toyForm_ext <;> dsimp [toyAdd] <;> ring

private lemma toyNeg_add_cancel (a : ToyForm) : toyAdd (toyNeg a) a = toyZero := by
  apply toyForm_ext <;> dsimp [toyAdd, toyNeg, toyZero] <;> ring

private lemma toyMul_assoc (a b c : ToyForm) : toyMul (toyMul a b) c = toyMul a (toyMul b c) := by
  apply toyForm_ext <;> dsimp [toyMul] <;> ring

private lemma toyOne_mul (a : ToyForm) : toyMul toyOne a = a := by
  apply toyForm_ext <;> dsimp [toyMul, toyOne] <;> ring

private lemma toyMul_one (a : ToyForm) : toyMul a toyOne = a := by
  apply toyForm_ext <;> dsimp [toyMul, toyOne] <;> ring

private lemma toyLeft_distrib (a b c : ToyForm) :
    toyMul a (toyAdd b c) = toyAdd (toyMul a b) (toyMul a c) := by
  apply toyForm_ext <;> dsimp [toyMul, toyAdd] <;> ring

private lemma toyRight_distrib (a b c : ToyForm) :
    toyMul (toyAdd a b) c = toyAdd (toyMul a c) (toyMul b c) := by
  apply toyForm_ext <;> dsimp [toyMul, toyAdd] <;> ring

private lemma toyZero_mul (a : ToyForm) : toyMul toyZero a = toyZero := by
  apply toyForm_ext <;> dsimp [toyMul, toyZero] <;> ring

private lemma toyMul_zero (a : ToyForm) : toyMul a toyZero = toyZero := by
  apply toyForm_ext <;> dsimp [toyMul, toyZero] <;> ring

private local instance toyRing : Ring ToyForm where
  zero := toyZero
  one := toyOne
  add := toyAdd
  neg := toyNeg
  mul := toyMul
  nsmul n a := toySmul (n : ℚ) a
  zsmul n a := toySmul (n : ℚ) a
  add_assoc := toyAdd_assoc
  zero_add := toyZero_add
  add_zero := toyAdd_zero
  add_comm := toyAdd_comm
  neg_add_cancel := toyNeg_add_cancel
  nsmul_zero a := by apply toyForm_ext <;> change (0 : ℚ) * _ = 0 <;> ring
  nsmul_succ n a := by apply toyForm_ext <;> change ((n + 1 : ℕ) : ℚ) * _ = ((n : ℕ) : ℚ) * _ + _ <;> push_cast <;> ring
  zsmul_zero' a := by apply toyForm_ext <;> change ((0 : ℤ) : ℚ) * _ = 0 <;> ring
  zsmul_succ' n a := by apply toyForm_ext <;> change (((n.succ : ℕ) : ℤ) : ℚ) * _ = (((n : ℕ) : ℤ) : ℚ) * _ + _ <;> push_cast <;> ring
  zsmul_neg' n a := by apply toyForm_ext <;> change ((Int.negSucc n : ℤ) : ℚ) * _ = -((((n.succ : ℕ) : ℤ) : ℚ) * _) <;> push_cast <;> ring
  mul_assoc := toyMul_assoc
  one_mul := toyOne_mul
  mul_one := toyMul_one
  left_distrib := toyLeft_distrib
  right_distrib := toyRight_distrib
  zero_mul := toyZero_mul
  mul_zero := toyMul_zero

private local instance toyAlgebra : Algebra ℚ ToyForm := by
  refine
    { smul := toySmul
      algebraMap :=
        { toFun := fun q => ⟨q, 0, 0, 0, 0, 0, 0, 0⟩
          map_one' := rfl
          map_mul' := fun x y => by
            change (⟨x * y, 0, 0, 0, 0, 0, 0, 0⟩ : ToyForm) = toyMul ⟨x, 0, 0, 0, 0, 0, 0, 0⟩ ⟨y, 0, 0, 0, 0, 0, 0, 0⟩
            apply toyForm_ext <;> dsimp [toyMul] <;> ring
          map_zero' := rfl
          map_add' := fun x y => by
            change (⟨x + y, 0, 0, 0, 0, 0, 0, 0⟩ : ToyForm) = toyAdd ⟨x, 0, 0, 0, 0, 0, 0, 0⟩ ⟨y, 0, 0, 0, 0, 0, 0, 0⟩
            apply toyForm_ext <;> dsimp [toyAdd] <;> ring }
      commutes' := fun r x => by
        change toyMul ⟨r, 0, 0, 0, 0, 0, 0, 0⟩ x = toyMul x ⟨r, 0, 0, 0, 0, 0, 0, 0⟩
        apply toyForm_ext <;> dsimp [toyMul] <;> ring
      smul_def' := fun r x => by
        change toySmul r x = toyMul ⟨r, 0, 0, 0, 0, 0, 0, 0⟩ x
        apply toyForm_ext <;> dsimp [toySmul, toyMul] <;> ring }

private def toyIsDeg : ℕ → ToyForm → Prop
  | 0, a => a.fx0 = 0 ∧ a.fx1 = 0 ∧ a.fy0 = 0 ∧ a.fy1 = 0 ∧ a.fxy0 = 0 ∧ a.fxy1 = 0
  | 1, a => a.f0 = 0 ∧ a.f1 = 0 ∧ a.fxy0 = 0 ∧ a.fxy1 = 0
  | 2, a => a.f0 = 0 ∧ a.f1 = 0 ∧ a.fx0 = 0 ∧ a.fx1 = 0 ∧ a.fy0 = 0 ∧ a.fy1 = 0
  | _ + 3, a => a = toyZero

private def toySigma (a : ToyForm) : ToyForm :=
  ⟨a.f0, a.f1, -a.fx0, -a.fx1, -a.fy0, -a.fy1, a.fxy0, a.fxy1⟩

private def toyDiff (a : ToyForm) : ToyForm :=
  ⟨0, 0, a.f1, 0, 0, 0, a.fy1, 0⟩

private def toyDGA : GradedDGA ToyForm := by
  refine
    { dim := 2
      IsDeg := toyIsDeg
      zero_mem := fun k => by
        match k with
        | 0 => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        | 1 => exact ⟨rfl, rfl, rfl, rfl⟩
        | 2 => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        | _ + 3 => rfl
      one_mem := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      add_mem := fun k {a b} ha hb => by
        match k with
        | 0 =>
          rcases ha with ⟨h1, h2, h3, h4, h5, h6⟩
          rcases hb with ⟨g1, g2, g3, g4, g5, g6⟩
          exact ⟨by change a.fx0 + b.fx0 = 0; simp [h1, g1],
                 by change a.fx1 + b.fx1 = 0; simp [h2, g2],
                 by change a.fy0 + b.fy0 = 0; simp [h3, g3],
                 by change a.fy1 + b.fy1 = 0; simp [h4, g4],
                 by change a.fxy0 + b.fxy0 = 0; simp [h5, g5],
                 by change a.fxy1 + b.fxy1 = 0; simp [h6, g6]⟩
        | 1 =>
          rcases ha with ⟨h1, h2, h3, h4⟩
          rcases hb with ⟨g1, g2, g3, g4⟩
          exact ⟨by change a.f0 + b.f0 = 0; simp [h1, g1],
                 by change a.f1 + b.f1 = 0; simp [h2, g2],
                 by change a.fxy0 + b.fxy0 = 0; simp [h3, g3],
                 by change a.fxy1 + b.fxy1 = 0; simp [h4, g4]⟩
        | 2 =>
          rcases ha with ⟨h1, h2, h3, h4, h5, h6⟩
          rcases hb with ⟨g1, g2, g3, g4, g5, g6⟩
          exact ⟨by change a.f0 + b.f0 = 0; simp [h1, g1],
                 by change a.f1 + b.f1 = 0; simp [h2, g2],
                 by change a.fx0 + b.fx0 = 0; simp [h3, g3],
                 by change a.fx1 + b.fx1 = 0; simp [h4, g4],
                 by change a.fy0 + b.fy0 = 0; simp [h5, g5],
                 by change a.fy1 + b.fy1 = 0; simp [h6, g6]⟩
        | _ + 3 =>
          change toyAdd a b = toyZero
          rw [ha, hb]; exact toyAdd_zero toyZero
      neg_mem := fun k {a} ha => by
        match k with
        | 0 =>
          rcases ha with ⟨h1, h2, h3, h4, h5, h6⟩
          exact ⟨by change -a.fx0 = 0; simp [h1], by change -a.fx1 = 0; simp [h2],
                 by change -a.fy0 = 0; simp [h3], by change -a.fy1 = 0; simp [h4],
                 by change -a.fxy0 = 0; simp [h5], by change -a.fxy1 = 0; simp [h6]⟩
        | 1 =>
          rcases ha with ⟨h1, h2, h3, h4⟩
          exact ⟨by change -a.f0 = 0; simp [h1], by change -a.f1 = 0; simp [h2],
                 by change -a.fxy0 = 0; simp [h3], by change -a.fxy1 = 0; simp [h4]⟩
        | 2 =>
          rcases ha with ⟨h1, h2, h3, h4, h5, h6⟩
          exact ⟨by change -a.f0 = 0; simp [h1], by change -a.f1 = 0; simp [h2],
                 by change -a.fx0 = 0; simp [h3], by change -a.fx1 = 0; simp [h4],
                 by change -a.fy0 = 0; simp [h5], by change -a.fy1 = 0; simp [h6]⟩
        | _ + 3 =>
          change toyNeg a = toyZero
          rw [ha]; rfl
      smul_mem := fun k q {a} ha => by
        match k with
        | 0 =>
          rcases ha with ⟨h1, h2, h3, h4, h5, h6⟩
          exact ⟨by change q * a.fx0 = 0; simp [h1], by change q * a.fx1 = 0; simp [h2],
                 by change q * a.fy0 = 0; simp [h3], by change q * a.fy1 = 0; simp [h4],
                 by change q * a.fxy0 = 0; simp [h5], by change q * a.fxy1 = 0; simp [h6]⟩
        | 1 =>
          rcases ha with ⟨h1, h2, h3, h4⟩
          exact ⟨by change q * a.f0 = 0; simp [h1], by change q * a.f1 = 0; simp [h2],
                 by change q * a.fxy0 = 0; simp [h3], by change q * a.fxy1 = 0; simp [h4]⟩
        | 2 =>
          rcases ha with ⟨h1, h2, h3, h4, h5, h6⟩
          exact ⟨by change q * a.f0 = 0; simp [h1], by change q * a.f1 = 0; simp [h2],
                 by change q * a.fx0 = 0; simp [h3], by change q * a.fx1 = 0; simp [h4],
                 by change q * a.fy0 = 0; simp [h5], by change q * a.fy1 = 0; simp [h6]⟩
        | _ + 3 =>
          change toySmul q a = toyZero
          rw [ha]; apply toyForm_ext <;> dsimp [toySmul, toyZero] <;> ring
      mul_mem := fun {p q a b} ha hb => by
        match p, q with
        | 0, 0 =>
          rcases ha with ⟨h1, h2, h3, h4, h5, h6⟩
          rcases hb with ⟨g1, g2, g3, g4, g5, g6⟩
          change toyIsDeg 0 (toyMul a b)
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp [toyMul] <;> simp [h1, h2, h3, h4, h5, h6, g1, g2, g3, g4, g5, g6]
        | 0, 1 =>
          rcases ha with ⟨h1, _, h3, _, h5, h6⟩
          rcases hb with ⟨g1, g2, g3, g4⟩
          change toyIsDeg 1 (toyMul a b)
          refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [toyMul] <;> simp [h1, h3, h5, h6, g1, g2, g3, g4]
        | 1, 0 =>
          rcases ha with ⟨h1, h2, h3, h4⟩
          rcases hb with ⟨g1, _, g3, _, g5, g6⟩
          change toyIsDeg 1 (toyMul a b)
          refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [toyMul] <;> simp [h1, h2, h3, h4, g1, g3, g5, g6]
        | 0, 2 =>
          rcases ha with ⟨h1, h2, h3, h4, _, _⟩
          rcases hb with ⟨g1, g2, g3, g4, g5, g6⟩
          change toyIsDeg 2 (toyMul a b)
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp [toyMul] <;> simp [h1, h2, h3, h4, g1, g2, g3, g4, g5, g6]
        | 2, 0 =>
          rcases ha with ⟨h1, h2, h3, h4, h5, h6⟩
          rcases hb with ⟨g1, g2, g3, g4, _, _⟩
          change toyIsDeg 2 (toyMul a b)
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp [toyMul] <;> simp [h1, h2, h3, h4, h5, h6, g1, g2, g3, g4]
        | 1, 1 =>
          rcases ha with ⟨h1, h2, _, _⟩
          rcases hb with ⟨g1, g2, _, _⟩
          change toyIsDeg 2 (toyMul a b)
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp [toyMul] <;> simp [h1, h2, g1, g2]
        | 1, 2 =>
          rcases ha with ⟨h1, h2, h3, h4⟩
          rcases hb with ⟨g1, g2, g3, g4, g5, g6⟩
          change toyMul a b = toyZero
          apply toyForm_ext <;> dsimp [toyMul, toyZero] <;> simp [h1, h2, h3, h4, g1, g2, g3, g4, g5, g6]
        | 2, 1 =>
          rcases ha with ⟨h1, h2, h3, h4, h5, h6⟩
          rcases hb with ⟨g1, g2, g3, g4⟩
          change toyMul a b = toyZero
          apply toyForm_ext <;> dsimp [toyMul, toyZero] <;> simp [h1, h2, h3, h4, h5, h6, g1, g2, g3, g4]
        | 2, 2 =>
          rcases ha with ⟨h1, h2, h3, h4, h5, h6⟩
          rcases hb with ⟨g1, g2, g3, g4, g5, g6⟩
          change toyMul a b = toyZero
          apply toyForm_ext <;> dsimp [toyMul, toyZero] <;> simp [h1, h2, h3, h4, h5, h6, g1, g2, g3, g4, g5, g6]
        | n + 3, m =>
          have hge : n + 3 + m = (n + m) + 3 := by omega
          rw [hge]
          change toyMul a b = toyZero
          rw [ha]; exact toyZero_mul b
        | 0, m + 3 | 1, m + 3 | 2, m + 3 =>
          change toyMul a b = toyZero
          rw [hb]; exact toyMul_zero a
      vanish_above := fun {k a} hk ha => by
        match k with
        | 0 | 1 | 2 => omega
        | _ + 3 => exact ha
      σ := toySigma
      σ_add := fun a b => by
        change toySigma (toyAdd a b) = toyAdd (toySigma a) (toySigma b)
        apply toyForm_ext <;> dsimp [toySigma, toyAdd] <;> ring
      σ_mul := fun a b => by
        change toySigma (toyMul a b) = toyMul (toySigma a) (toySigma b)
        apply toyForm_ext <;> dsimp [toySigma, toyMul] <;> ring
      σ_one := rfl
      σ_smul := fun q a => by
        change toySigma (toySmul q a) = toySmul q (toySigma a)
        apply toyForm_ext <;> dsimp [toySigma, toySmul] <;> ring
      σ_invol := fun a => by apply toyForm_ext <;> dsimp [toySigma] <;> ring
      σ_deg := fun {k a} ha => by
        match k with
        | 0 =>
          rcases ha with ⟨h1, h2, h3, h4, _, _⟩
          simp only [pow_zero, one_smul]
          apply toyForm_ext <;> dsimp [toySigma] <;> simp [h1, h2, h3, h4]
        | 1 =>
          rcases ha with ⟨h1, h2, h3, h4⟩
          simp only [pow_one, neg_smul, one_smul]
          change toySigma a = toyNeg a
          apply toyForm_ext <;> dsimp [toySigma, toyNeg] <;> simp [h1, h2, h3, h4]
        | 2 =>
          rcases ha with ⟨_, _, h3, h4, h5, h6⟩
          have hsq : (-1 : ℤ) ^ (2 : ℕ) = 1 := by norm_num
          rw [hsq, one_smul]
          apply toyForm_ext <;> dsimp [toySigma] <;> simp [h3, h4, h5, h6]
        | n + 3 =>
          have ha0 : a = (0 : ToyForm) := ha
          rw [ha0, smul_zero]
          rfl
      comm_even_left := fun {a b} ha => by
        have h1 : -a.fx0 = a.fx0 := congrArg ToyForm.fx0 ha
        have h2 : -a.fx1 = a.fx1 := congrArg ToyForm.fx1 ha
        have h3 : -a.fy0 = a.fy0 := congrArg ToyForm.fy0 ha
        have h4 : -a.fy1 = a.fy1 := congrArg ToyForm.fy1 ha
        have hx0 : a.fx0 = 0 := by linarith
        have hx1 : a.fx1 = 0 := by linarith
        have hy0 : a.fy0 = 0 := by linarith
        have hy1 : a.fy1 = 0 := by linarith
        change toyMul a b = toyMul b a
        apply toyForm_ext <;> dsimp [toyMul] <;> (try simp only [hx0, hx1, hy0, hy1]) <;> ring
      anticomm_odd := fun {a b} ha hb => by
        have ha0 : a.f0 = 0 := by have := congrArg ToyForm.f0 ha; change a.f0 = -a.f0 at this; linarith
        have ha1 : a.f1 = 0 := by have := congrArg ToyForm.f1 ha; change a.f1 = -a.f1 at this; linarith
        have ha2 : a.fxy0 = 0 := by have := congrArg ToyForm.fxy0 ha; change a.fxy0 = -a.fxy0 at this; linarith
        have ha3 : a.fxy1 = 0 := by have := congrArg ToyForm.fxy1 ha; change a.fxy1 = -a.fxy1 at this; linarith
        have hb0 : b.f0 = 0 := by have := congrArg ToyForm.f0 hb; change b.f0 = -b.f0 at this; linarith
        have hb1 : b.f1 = 0 := by have := congrArg ToyForm.f1 hb; change b.f1 = -b.f1 at this; linarith
        have hb2 : b.fxy0 = 0 := by have := congrArg ToyForm.fxy0 hb; change b.fxy0 = -b.fxy0 at this; linarith
        have hb3 : b.fxy1 = 0 := by have := congrArg ToyForm.fxy1 hb; change b.fxy1 = -b.fxy1 at this; linarith
        change toyMul a b = toyNeg (toyMul b a)
        apply toyForm_ext <;> (dsimp [toyMul, toyNeg]; simp [ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3]; try ring)
      d := toyDiff
      d_add := fun a b => by
        change toyDiff (toyAdd a b) = toyAdd (toyDiff a) (toyDiff b)
        apply toyForm_ext <;> dsimp [toyDiff, toyAdd] <;> ring
      d_smul := fun q a => by
        change toyDiff (toySmul q a) = toySmul q (toyDiff a)
        apply toyForm_ext <;> dsimp [toyDiff, toySmul] <;> ring
      d_sq := fun a => rfl
      d_deg := fun {k a} ha => by
        match k with
        | 0 =>
          rcases ha with ⟨_, _, _, h4, _, _⟩
          exact ⟨rfl, rfl, h4, rfl⟩
        | 1 =>
          rcases ha with ⟨_, h2, _, _⟩
          exact ⟨rfl, rfl, h2, rfl, rfl, rfl⟩
        | 2 =>
          rcases ha with ⟨_, h2, _, _, _, h6⟩
          change toyDiff a = toyZero
          apply toyForm_ext <;> dsimp [toyDiff, toyZero] <;> simp [h2, h6]
        | _ + 3 =>
          change toyDiff a = toyZero
          rw [ha]; rfl
      d_σ := fun a => by
        change toyDiff (toySigma a) = toyNeg (toySigma (toyDiff a))
        apply toyForm_ext <;> (dsimp [toyDiff, toySigma, toyNeg]; try ring)
      d_mul := fun a b => by
        change toyDiff (toyMul a b) = toyAdd (toyMul (toyDiff a) b) (toyMul (toySigma a) (toyDiff b))
        apply toyForm_ext <;> dsimp [toyDiff, toySigma, toyMul, toyAdd] <;> ring }

/-- Complete first-principles proof of MO 296014. -/
theorem OMA.solution : type_of% @OMA.S_mo_296014.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- Pillar 1: Quillen superconnection calculus & exact rational Gaussian-moment transgression
    intro Ω _ _ D p q A v hAe hAd hvo hvd
    have hA : sMatPar D A = -A := sMatPar_even_deg1 D hAe hAd
    have hv : sMatPar D v = -v := sMatPar_odd_deg0 D hvo hvd
    refine ⟨?_, ?_⟩
    · intro t
      have hAt : sMatPar D (A + t • v) = -(A + t • v) := by
        rw [sMatPar_add, sMatPar_smul, hA, hv]
        funext i j; simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_neg]; abel
      exact super_bianchi D hAt
    · intro hv2
      exact pillar1_transgression D A v hAe hAd hvo hvd hv2
  · -- Pillar 2: Mapping cone reduction & explicit transgression for quasi-isomorphic complexes
    intro Ω _ _ D pE qE pF qF dE AE dF AF φ hdEo hdEd hdE2 hAEe hAEd hdFo hdFd hdF2 hAFe hAFd
      hφe hφd hφchain
    have hdC_odd : IsOddBlock (coneDiff dE dF φ) := by
      intro i j hij
      unfold coneDiff
      have hi : i = coneIdxInv (coneIdx i) := (coneIdx_left_inv i).symm
      have hj : j = coneIdxInv (coneIdx j) := (coneIdx_left_inv j).symm
      cases hci : coneIdx i with
      | inl a =>
        cases hcj : coneIdx j with
        | inl b =>
          rw [hi, hj, hci, hcj, idxPar_eq_cone_E] at hij
          dsimp only; rw [hdEo a b hij, neg_zero]
        | inr b => rfl
      | inr a =>
        cases hcj : coneIdx j with
        | inl b =>
          rw [hi, hj, hci, hcj, idxPar_coneIdxInv_F, idxPar_coneIdxInv_E] at hij
          have hne : idxPar a ≠ idxPar b := by cases a <;> cases b <;> simp [idxPar] at hij ⊢
          exact hφe a b hne
        | inr b =>
          rw [hi, hj, hci, hcj, idxPar_eq_cone_F] at hij
          exact hdFo a b hij
    have hdC_deg : IsMatDeg D 0 (coneDiff dE dF φ) := by
      intro i j
      unfold coneDiff
      cases coneIdx i with
      | inl a =>
        cases coneIdx j with
        | inl b => exact D.neg_mem 0 (hdEd a b)
        | inr _ => exact D.zero_mem 0
      | inr a =>
        cases coneIdx j with
        | inl b => exact hφd a b
        | inr b => exact hdFd a b
    have hAC_even : IsEvenBlock (coneConn AE AF) := by
      intro i j hij
      unfold coneConn
      have hi : i = coneIdxInv (coneIdx i) := (coneIdx_left_inv i).symm
      have hj : j = coneIdxInv (coneIdx j) := (coneIdx_left_inv j).symm
      cases hci : coneIdx i with
      | inl a =>
        cases hcj : coneIdx j with
        | inl b =>
          rw [hi, hj, hci, hcj] at hij
          exact hAEe a b (mt (idxPar_eq_cone_E a b).mpr hij)
        | inr _ => rfl
      | inr a =>
        cases hcj : coneIdx j with
        | inl _ => rfl
        | inr b =>
          rw [hi, hj, hci, hcj] at hij
          exact hAFe a b (mt (idxPar_eq_cone_F a b).mpr hij)
    have hAC_deg : IsMatDeg D 1 (coneConn AE AF) := by
      intro i j
      unfold coneConn
      cases coneIdx i with
      | inl a =>
        cases coneIdx j with
        | inl b => exact hAEd a b
        | inr _ => exact D.zero_mem 1
      | inr a =>
        cases coneIdx j with
        | inl _ => exact D.zero_mem 1
        | inr b => exact hAFd a b
    have hdC2 : sMatMul D (coneDiff dE dF φ) (coneDiff dE dF φ) = 0 := by
      funext i k
      unfold sMatMul
      have hsimp : ∀ j,
          (if idxPar i = idxPar j then coneDiff dE dF φ j k
           else D.σ (coneDiff dE dF φ j k)) = coneDiff dE dF φ j k := by
        intro j
        split_ifs
        · rfl
        · rw [D.σ_deg (hdC_deg j k)]; simp
      simp_rw [hsimp]
      rw [← (coneEquiv pE qE pF qF).symm.sum_comp, Fintype.sum_sum_type]
      set inv := coneIdxInv (pE := pE) (qE := qE) (pF := pF) (qF := qF)
      have hsymm : ∀ x, (coneEquiv pE qE pF qF).symm x = inv x := fun _ => rfl
      simp_rw [hsymm]
      cases hci : coneIdx i with
      | inl a =>
        cases hck : coneIdx k with
        | inl c =>
          have hright : ∑ b : Fin pF ⊕ Fin qF,
              coneDiff dE dF φ i (inv (.inr b)) *
                coneDiff dE dF φ (inv (.inr b)) k = 0 := by
            apply Finset.sum_eq_zero; intro b _
            simp [coneDiff, hci, inv, coneIdx_right_inv]
          rw [hright, add_zero]
          have hE2 := congrFun (congrFun hdE2 a) c
          simp only [sMatMul, Pi.zero_apply] at hE2
          have hE2' : ∑ b : Fin pE ⊕ Fin qE, dE a b * dE b c = 0 := by
            convert hE2 using 1
            apply Finset.sum_congr rfl; intro b _
            congr 1; split_ifs
            · rfl
            · rw [D.σ_deg (hdEd b c)]; simp
          simp only [coneDiff, hci, hck, inv, coneIdx_right_inv, neg_mul_neg, Pi.zero_apply]
          exact hE2'
        | inr c =>
          have h1 : ∑ b : Fin pE ⊕ Fin qE,
              coneDiff dE dF φ i (inv (.inl b)) *
                coneDiff dE dF φ (inv (.inl b)) k = 0 := by
            apply Finset.sum_eq_zero; intro b _
            simp [coneDiff, hck, inv, coneIdx_right_inv]
          have h2 : ∑ b : Fin pF ⊕ Fin qF,
              coneDiff dE dF φ i (inv (.inr b)) *
                coneDiff dE dF φ (inv (.inr b)) k = 0 := by
            apply Finset.sum_eq_zero; intro b _
            simp [coneDiff, hci, inv, coneIdx_right_inv]
          rw [h1, h2, add_zero]; rfl
      | inr a =>
        cases hck : coneIdx k with
        | inl c =>
          simp only [coneDiff, hci, hck, inv, coneIdx_right_inv, mul_neg, Finset.sum_neg_distrib,
            Pi.zero_apply]
          rw [← hφchain a c, neg_add_cancel]
        | inr c =>
          have hleft : ∑ b : Fin pE ⊕ Fin qE,
              coneDiff dE dF φ i (inv (.inl b)) *
                coneDiff dE dF φ (inv (.inl b)) k = 0 := by
            apply Finset.sum_eq_zero; intro b _
            simp [coneDiff, hck, inv, coneIdx_right_inv]
          rw [hleft, zero_add]
          have hF2 := congrFun (congrFun hdF2 a) c
          simp only [sMatMul, Pi.zero_apply] at hF2
          have hF2' : ∑ b : Fin pF ⊕ Fin qF, dF a b * dF b c = 0 := by
            convert hF2 using 1
            apply Finset.sum_congr rfl; intro b _
            congr 1; split_ifs
            · rfl
            · rw [D.σ_deg (hdFd b c)]; simp
          simp only [coneDiff, hci, hck, inv, coneIdx_right_inv, Pi.zero_apply]
          exact hF2'
    have hchC : chernChar D (coneConn AE AF) = chernChar D AF - chernChar D AE := by
      unfold chernChar
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      have hcurv : curv D (coneConn AE AF) = coneConn (curv D AE) (curv D AF) := by
        unfold curv
        rw [coneConn_diff, coneConn_mul, coneConn_add]
      rw [hcurv, coneConn_pow, sMatStr_coneConn, smul_sub]
    refine ⟨hdC2, hchC, ?_⟩
    intro h hh_odd hh_deg hhom hh2
    set dC := coneDiff dE dF φ
    set AC := coneConn AE AF
    have hv_odd : IsOddBlock (dC + h) := fun i j hij => by
      change dC i j + h i j = 0; rw [hdC_odd i j hij, hh_odd i j hij, add_zero]
    have hv_deg : IsMatDeg D 0 (dC + h) := fun i j => D.add_mem 0 (hdC_deg i j) (hh_deg i j)
    have hv2 : sMatMul D (dC + h) (dC + h) = sMatId := by
      rw [sMatMul_add_left, sMatMul_add_right, sMatMul_add_right, hdC2, hh2, zero_add, add_zero]
      exact hhom
    have htr := (pillar1_transgression D AC (dC + h) hAC_even hAC_deg hv_odd hv_deg hv2).2.2
    rw [d_neg, htr, hchC, neg_sub]
  · -- Pillar 3: Concrete non-vacuous realization on ToyForm
    refine ⟨toyRing, toyAlgebra, toyDGA, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · intro h
      have h1 : (1 : ℚ) = 0 := congrArg ToyForm.fxy0 h
      norm_num at h1
    · let AE : SMat 1 0 ToyForm := fun _ _ => toyXdy
      let AF : SMat 1 0 ToyForm := 0
      have hR : curv toyDGA AE = fun _ _ => toyDxDy := by
        funext i j
        rcases i with i | i; swap; exact i.elim0
        rcases j with j | j; swap; exact j.elim0
        fin_cases i; fin_cases j
        unfold curv sMatDiff sMatMul AE
        simp only [Pi.add_apply, Fintype.sum_sum_type, Finset.univ_eq_empty, Finset.sum_empty,
          add_zero, Fintype.sum_unique, idxPar, ↓reduceIte]
        change toyAdd (toyDiff toyXdy) (toyMul toyXdy toyXdy) = toyDxDy
        apply toyForm_ext <;> dsimp [toyDiff, toyAdd, toyMul, toyXdy, toyDxDy] <;> ring
      have hR2 : sMatPow toyDGA (curv toyDGA AE) 2 = 0 := by
        rw [hR]
        funext i j
        rcases i with i | i; swap; exact i.elim0
        rcases j with j | j; swap; exact j.elim0
        fin_cases i; fin_cases j
        rw [sMatPow, sMatPow, sMatPow, sMatMul_id_right]
        unfold sMatMul
        simp only [Fintype.sum_sum_type, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
          Fintype.sum_unique, idxPar, ↓reduceIte]
        change toyMul toyDxDy toyDxDy = toyZero
        apply toyForm_ext <;> dsimp [toyMul, toyZero, toyDxDy] <;> ring
      have hs0 : sMatStr (sMatPow toyDGA (curv toyDGA AE) 0) = (1 : ToyForm) := by
        unfold sMatPow sMatStr sMatId
        simp only [Fintype.sum_sum_type, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
          Fintype.sum_unique, idxSign, ↓reduceIte, one_smul]
      have hs1 : sMatStr (sMatPow toyDGA (curv toyDGA AE) 1) = toyDxDy := by
        rw [sMatPow, sMatPow, sMatMul_id_right, hR]
        unfold sMatStr
        simp only [Fintype.sum_sum_type, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
          Fintype.sum_unique, idxSign, one_smul]
      have hchE : chernChar toyDGA AE = (1 : ToyForm) - toyDxDy := by
        unfold chernChar
        change ∑ k ∈ Finset.range 3, _ = _
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
        rw [hR2, sMatStr_zero, hs0, hs1]
        norm_num
        rw [sub_eq_add_neg]
      have hchF : chernChar toyDGA AF = (1 : ToyForm) := by
        unfold chernChar
        change ∑ k ∈ Finset.range 3, _ = _
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
        have hRF : curv toyDGA AF = 0 := by
          funext i j
          unfold curv sMatDiff sMatMul AF
          simp only [Pi.add_apply, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
          exact d_zero toyDGA
        rw [hRF]
        have hs0F : sMatStr (sMatPow toyDGA (0 : SMat 1 0 ToyForm) 0) = (1 : ToyForm) := by
          unfold sMatPow sMatStr sMatId
          simp only [Fintype.sum_sum_type, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
            Fintype.sum_unique, idxSign, ↓reduceIte, one_smul]
        have hs1F : sMatPow toyDGA (0 : SMat 1 0 ToyForm) 1 = 0 := sMatMul_zero_left toyDGA _
        have hs2F : sMatPow toyDGA (0 : SMat 1 0 ToyForm) 2 = 0 := sMatMul_zero_left toyDGA _
        rw [hs0F, hs1F, hs2F, sMatStr_zero]
        norm_num
      rw [hchE, hchF]
      abel
    · intro h
      have hR : curv toyDGA (fun (_ _ : Fin 1 ⊕ Fin 0) => toyXdy) = fun _ _ => toyDxDy := by
        funext i j
        rcases i with i | i; swap; exact i.elim0
        rcases j with j | j; swap; exact j.elim0
        fin_cases i; fin_cases j
        unfold curv sMatDiff sMatMul
        simp only [Pi.add_apply, Fintype.sum_sum_type, Finset.univ_eq_empty, Finset.sum_empty,
          add_zero, Fintype.sum_unique, idxPar, ↓reduceIte]
        change toyAdd (toyDiff toyXdy) (toyMul toyXdy toyXdy) = toyDxDy
        apply toyForm_ext <;> dsimp [toyDiff, toyAdd, toyMul, toyXdy, toyDxDy] <;> ring
      have hR2 : sMatPow toyDGA (curv toyDGA (fun (_ _ : Fin 1 ⊕ Fin 0) => toyXdy)) 2 = 0 := by
        rw [hR]
        funext i j
        rcases i with i | i; swap; exact i.elim0
        rcases j with j | j; swap; exact j.elim0
        fin_cases i; fin_cases j
        rw [sMatPow, sMatPow, sMatPow, sMatMul_id_right]
        unfold sMatMul
        simp only [Fintype.sum_sum_type, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
          Fintype.sum_unique, idxPar, ↓reduceIte]
        change toyMul toyDxDy toyDxDy = toyZero
        apply toyForm_ext <;> dsimp [toyMul, toyZero, toyDxDy] <;> ring
      have hRF : curv toyDGA (0 : SMat 1 0 ToyForm) = 0 := by
        funext i j; unfold curv sMatDiff sMatMul
        simp only [Pi.add_apply, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
        exact d_zero toyDGA
      have hs0 : sMatStr (sMatPow toyDGA (curv toyDGA (fun (_ _ : Fin 1 ⊕ Fin 0) => toyXdy)) 0) =
          (1 : ToyForm) := by
        unfold sMatPow sMatStr sMatId
        simp only [Fintype.sum_sum_type, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
          Fintype.sum_unique, idxSign, ↓reduceIte, one_smul]
      have hs1 : sMatStr (sMatPow toyDGA (curv toyDGA (fun (_ _ : Fin 1 ⊕ Fin 0) => toyXdy)) 1) =
          toyDxDy := by
        rw [sMatPow, sMatPow, sMatMul_id_right, hR]
        unfold sMatStr
        simp only [Fintype.sum_sum_type, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
          Fintype.sum_unique, idxSign, one_smul]
      have hs0F : sMatStr (sMatPow toyDGA (0 : SMat 1 0 ToyForm) 0) = (1 : ToyForm) := by
        unfold sMatPow sMatStr sMatId
        simp only [Fintype.sum_sum_type, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
          Fintype.sum_unique, idxSign, ↓reduceIte, one_smul]
      have hch : chernChar toyDGA (fun (_ _ : Fin 1 ⊕ Fin 0) => toyXdy) -
          chernChar toyDGA (0 : SMat 1 0 ToyForm) = -toyDxDy := by
        unfold chernChar
        change (∑ k ∈ Finset.range 3, _) - (∑ k ∈ Finset.range 3, _) = _
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
        have hs1F : sMatPow toyDGA (0 : SMat 1 0 ToyForm) 1 = 0 := sMatMul_zero_left toyDGA _
        have hs2F : sMatPow toyDGA (0 : SMat 1 0 ToyForm) 2 = 0 := sMatMul_zero_left toyDGA _
        rw [hR2, hRF, hs0, hs1, hs0F, hs1F, hs2F, sMatStr_zero]
        norm_num
      rw [hch] at h
      have h1 : (-1 : ℚ) = 0 := congrArg ToyForm.fxy0 h
      norm_num at h1
    · let AE : SMat 1 0 ToyForm := fun _ _ => toyXdy
      let AF : SMat 1 0 ToyForm := 0
      let φ : (Fin 1 ⊕ Fin 0) → (Fin 1 ⊕ Fin 0) → ToyForm := fun _ _ => 1
      let h : SMat (0 + 1) (1 + 0) ToyForm :=
        fun i j => match i, j with | .inr _, .inl _ => 1 | _, _ => 0
      have hAEe : IsEvenBlock AE := fun i j hij => by
        rcases i with i | i; swap; exact i.elim0
        rcases j with j | j; swap; exact j.elim0
        exact (hij rfl).elim
      have hAEd : IsMatDeg toyDGA 1 AE := fun _ _ => ⟨rfl, rfl, rfl, rfl⟩
      have hAFe : IsEvenBlock AF := fun _ _ _ => rfl
      have hAFd : IsMatDeg toyDGA 1 AF := fun _ _ => toyDGA.zero_mem 1
      have hAC_even : IsEvenBlock (coneConn AE AF) := by
        intro i j hij; unfold coneConn
        have hi : i = coneIdxInv (coneIdx i) := (coneIdx_left_inv i).symm
        have hj : j = coneIdxInv (coneIdx j) := (coneIdx_left_inv j).symm
        cases hci : coneIdx i with
        | inl a =>
          cases hcj : coneIdx j with
          | inl b => rw [hi, hj, hci, hcj] at hij; exact hAEe a b (mt (idxPar_eq_cone_E a b).mpr hij)
          | inr _ => rfl
        | inr a =>
          cases hcj : coneIdx j with
          | inl _ => rfl
          | inr b => rw [hi, hj, hci, hcj] at hij; exact hAFe a b (mt (idxPar_eq_cone_F a b).mpr hij)
      have hAC_deg : IsMatDeg toyDGA 1 (coneConn AE AF) := by
        intro i j; unfold coneConn
        cases coneIdx i with
        | inl a => cases coneIdx j with | inl b => exact hAEd a b | inr _ => exact toyDGA.zero_mem 1
        | inr a => cases coneIdx j with | inl _ => exact toyDGA.zero_mem 1 | inr b => exact hAFd a b
      have hci0 : coneIdx (pE := 1) (qE := 0) (pF := 1) (qF := 0) (.inl 0) = .inr (.inl 0) := rfl
      have hci1 : coneIdx (pE := 1) (qE := 0) (pF := 1) (qF := 0) (.inr 0) = .inl (.inl 0) := rfl
      have hv_odd : IsOddBlock (coneDiff (0 : SMat 1 0 ToyForm) (0 : SMat 1 0 ToyForm) φ + h) := by
        intro i j hij
        cases i with
        | inl i =>
          cases j with
          | inl j =>
            fin_cases i; fin_cases j
            change coneDiff (0 : SMat 1 0 ToyForm) (0 : SMat 1 0 ToyForm) φ (.inl 0) (.inl 0) + 0 = 0
            simp only [coneDiff, hci0, add_zero]; rfl
          | inr j => exact absurd hij (by simp [idxPar])
        | inr i =>
          cases j with
          | inl j => exact absurd hij (by simp [idxPar])
          | inr j =>
            fin_cases i; fin_cases j
            change coneDiff (0 : SMat 1 0 ToyForm) (0 : SMat 1 0 ToyForm) φ (.inr 0) (.inr 0) + 0 = 0
            simp only [coneDiff, hci1, add_zero]; rfl
      have hv_deg : IsMatDeg toyDGA 0 (coneDiff (0 : SMat 1 0 ToyForm) (0 : SMat 1 0 ToyForm) φ + h) := by
        intro i j
        have h1 : IsMatDeg toyDGA 0 (coneDiff (0 : SMat 1 0 ToyForm) (0 : SMat 1 0 ToyForm) φ) := by
          intro a b; unfold coneDiff
          cases coneIdx a with
          | inl _ => cases coneIdx b with | inl _ => exact toyDGA.neg_mem 0 (toyDGA.zero_mem 0) | inr _ => exact toyDGA.zero_mem 0
          | inr _ => cases coneIdx b with | inl _ => exact toyDGA.one_mem | inr _ => exact toyDGA.zero_mem 0
        have h2 : IsMatDeg toyDGA 0 h := by
          intro a b; cases a <;> cases b <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact toyDGA.add_mem 0 (h1 i j) (h2 i j)
      have hv2 : sMatMul toyDGA (coneDiff (0 : SMat 1 0 ToyForm) (0 : SMat 1 0 ToyForm) φ + h)
          (coneDiff (0 : SMat 1 0 ToyForm) (0 : SMat 1 0 ToyForm) φ + h) = sMatId := by
        have hsum01 : ∀ (f : Fin (0 + 1) → ToyForm), (∑ x, f x) = f 0 := fun f => by
          rw [show (Finset.univ : Finset (Fin (0 + 1))) = {0} from rfl, Finset.sum_singleton]
        have hsum10 : ∀ (f : Fin (1 + 0) → ToyForm), (∑ x, f x) = f 0 := fun f => by
          rw [show (Finset.univ : Finset (Fin (1 + 0))) = {0} from rfl, Finset.sum_singleton]
        have h0 : ∀ x : Fin (0 + 1), x = 0 := fun x => Fin.ext (by omega)
        have h1 : ∀ x : Fin (1 + 0), x = 0 := fun x => Fin.ext (by omega)
        funext i j
        rcases i with i | i <;> rcases j with j | j
        · rw [h0 i, h0 j]
          unfold sMatMul sMatId; rw [Fintype.sum_sum_type, hsum01, hsum10]
          simp only [Pi.add_apply, coneDiff, hci0, hci1, h, φ, idxPar, ↓reduceIte,
            Pi.zero_apply, zero_add, add_zero, zero_mul, one_mul, toyDGA.σ_one]
          rfl
        · rw [h0 i, h1 j]
          unfold sMatMul sMatId; rw [Fintype.sum_sum_type, hsum01, hsum10]
          simp only [Pi.add_apply, coneDiff, hci0, hci1, h, φ, idxPar, ↓reduceIte,
            Pi.zero_apply, neg_zero, add_zero, σ_zero, mul_zero, zero_mul, reduceCtorEq]
        · rw [h1 i, h0 j]
          unfold sMatMul sMatId; rw [Fintype.sum_sum_type, hsum01, hsum10]
          simp only [Pi.add_apply, coneDiff, hci0, hci1, h, φ, idxPar, ↓reduceIte,
            Pi.zero_apply, neg_zero, add_zero, σ_zero, mul_zero, zero_mul, reduceCtorEq]
        · rw [h1 i, h1 j]
          unfold sMatMul sMatId; rw [Fintype.sum_sum_type, hsum01, hsum10]
          simp only [Pi.add_apply, coneDiff, hci0, hci1, h, φ, idxPar, ↓reduceIte,
            Pi.zero_apply, neg_zero, zero_add, add_zero, mul_zero, one_mul, toyDGA.σ_one]
          rfl
      have hchC : chernChar toyDGA (coneConn AE AF) = chernChar toyDGA AF - chernChar toyDGA AE := by
        unfold chernChar
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro k _
        have hcurv : curv toyDGA (coneConn AE AF) = coneConn (curv toyDGA AE) (curv toyDGA AF) := by
          unfold curv; rw [coneConn_diff, coneConn_mul, coneConn_add]
        rw [hcurv, coneConn_pow, sMatStr_coneConn, smul_sub]
      have htr := (pillar1_transgression toyDGA (coneConn AE AF)
        (coneDiff (0 : SMat 1 0 ToyForm) (0 : SMat 1 0 ToyForm) φ + h)
        hAC_even hAC_deg hv_odd hv_deg hv2).2.2
      dsimp only [AE, AF, φ, h] at htr hchC
      rw [d_neg, ← neg_sub (chernChar toyDGA 0), ← hchC, ← htr]
      congr 4
