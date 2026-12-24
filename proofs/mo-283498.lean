import OMAStatements.S_mo_283498

namespace OMA.P_mo_283498

open OMA.S_mo_283498

/-! ## Section 1: Finite Sums (`finSum`) and Matrix Algebra -/

private theorem finSumAux_congr {k n : Nat} (h : k ≤ n) (f g : Fin n → Int)
    (hfg : ∀ i : Fin n, i.val < k → f i = g i) :
    finSumAux k n h f = finSumAux k n h g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [finSumAux]
    rw [ih (Nat.le_of_succ_le h) (fun i hi => hfg i (Nat.lt_trans hi (Nat.lt_succ_self k)))]
    rw [hfg ⟨k, h⟩ (Nat.lt_succ_self k)]

private theorem finSum_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i : Fin n, f i = g i) :
    finSum f = finSum g :=
  finSumAux_congr (Nat.le_refl n) f g (fun i _ => h i)

private theorem finSumAux_zero {k n : Nat} (h : k ≤ n) :
    finSumAux k n h (fun _ => 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [finSumAux, ih (Nat.le_of_succ_le h), Int.add_zero]

private theorem finSum_zero {n : Nat} : finSum (fun _ : Fin n => (0 : Int)) = 0 :=
  finSumAux_zero (Nat.le_refl n)

private theorem finSumAux_add {k n : Nat} (h : k ≤ n) (f g : Fin n → Int) :
    finSumAux k n h (fun i => f i + g i) = finSumAux k n h f + finSumAux k n h g := by
  induction k with
  | zero => simp [finSumAux]
  | succ k ih =>
    simp only [finSumAux, ih (Nat.le_of_succ_le h)]
    omega

private theorem finSum_add {n : Nat} (f g : Fin n → Int) :
    finSum (fun i => f i + g i) = finSum f + finSum g :=
  finSumAux_add (Nat.le_refl n) f g

private theorem finSumAux_neg {k n : Nat} (h : k ≤ n) (f : Fin n → Int) :
    finSumAux k n h (fun i => -f i) = -finSumAux k n h f := by
  induction k with
  | zero => simp [finSumAux]
  | succ k ih =>
    simp only [finSumAux, ih (Nat.le_of_succ_le h)]
    omega

private theorem finSum_neg {n : Nat} (f : Fin n → Int) :
    finSum (fun i => -f i) = -finSum f :=
  finSumAux_neg (Nat.le_refl n) f

private theorem finSumAux_mul_left {k n : Nat} (h : k ≤ n) (c : Int) (f : Fin n → Int) :
    finSumAux k n h (fun i => c * f i) = c * finSumAux k n h f := by
  induction k with
  | zero => simp [finSumAux]
  | succ k ih =>
    simp only [finSumAux, ih (Nat.le_of_succ_le h), Int.mul_add]

private theorem finSum_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    finSum (fun i => c * f i) = c * finSum f :=
  finSumAux_mul_left (Nat.le_refl n) c f

private theorem finSumAux_mul_right {k n : Nat} (h : k ≤ n) (f : Fin n → Int) (c : Int) :
    finSumAux k n h (fun i => f i * c) = finSumAux k n h f * c := by
  induction k with
  | zero => simp [finSumAux]
  | succ k ih =>
    simp only [finSumAux, ih (Nat.le_of_succ_le h), Int.add_mul]

private theorem finSum_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    finSum (fun i => f i * c) = finSum f * c :=
  finSumAux_mul_right (Nat.le_refl n) f c

private theorem finSumAux_comm {k m n : Nat} (h : k ≤ m) (f : Fin m → Fin n → Int) :
    finSumAux k m h (fun i => finSum (fun j => f i j)) =
      finSum (fun j => finSumAux k m h (fun i => f i j)) := by
  induction k with
  | zero =>
    simp only [finSumAux]
    exact finSum_zero.symm
  | succ k ih =>
    simp only [finSumAux]
    rw [ih (Nat.le_of_succ_le h), ← finSum_add]

private theorem finSum_comm {m n : Nat} (f : Fin m → Fin n → Int) :
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j)) :=
  finSumAux_comm (Nat.le_refl m) f

private theorem finSumAux_ite_eq {k n : Nat} (h : k ≤ n) (p : Fin n) (v : Int) :
    finSumAux k n h (fun i => if i = p then v else 0) = if p.val < k then v else 0 := by
  induction k with
  | zero =>
    simp [finSumAux]
  | succ k ih =>
    simp only [finSumAux, ih (Nat.le_of_succ_le h)]
    by_cases hlt : p.val < k
    · have hne : (⟨k, h⟩ : Fin n) ≠ p := by
        intro heq; rw [← heq] at hlt; exact Nat.lt_irrefl k hlt
      have hlt2 : p.val < k + 1 := Nat.lt_trans hlt (Nat.lt_succ_self k)
      simp [hlt, hne, hlt2]
    · by_cases heq : p.val = k
      · have hfin : (⟨k, h⟩ : Fin n) = p := Fin.ext heq.symm
        have hlt2 : p.val < k + 1 := by omega
        simp [hlt, hfin, hlt2]
      · have hne : (⟨k, h⟩ : Fin n) ≠ p := by
          intro hfin; apply heq; exact (congrArg Fin.val hfin).symm
        have hlt2 : ¬ (p.val < k + 1) := by omega
        simp [hlt, hne, hlt2]

private theorem finSum_ite_eq {n : Nat} (p : Fin n) (v : Int) :
    finSum (fun i => if i = p then v else 0) = v := by
  unfold finSum
  rw [finSumAux_ite_eq (Nat.le_refl n) p v]
  simp [p.isLt]

private theorem finSum_ite_eq' {n : Nat} (p : Fin n) (v : Int) :
    finSum (fun i => if p = i then v else 0) = v := by
  rw [finSum_congr (g := fun i => if i = p then v else 0) (fun i => by by_cases h : i = p <;> simp [h, Ne.symm])]
  exact finSum_ite_eq p v

private theorem finSumAux_succ_first {k n : Nat} (h : k ≤ n) (f : Fin (n + 1) → Int) :
    finSumAux (k + 1) (n + 1) (Nat.succ_le_succ h) f =
      f 0 + finSumAux k n h (fun i => f i.succ) := by
  induction k with
  | zero =>
    simp [finSumAux]
  | succ k ih =>
    change finSumAux (k + 1) (n + 1) (Nat.succ_le_succ (Nat.le_of_succ_le h)) f + f ⟨k + 1, Nat.succ_le_succ h⟩ =
      f 0 + (finSumAux k n (Nat.le_of_succ_le h) (fun i => f i.succ) + f (⟨k, h⟩ : Fin n).succ)
    rw [ih (Nat.le_of_succ_le h)]
    have hsucc : (⟨k + 1, Nat.succ_le_succ h⟩ : Fin (n + 1)) = (⟨k, h⟩ : Fin n).succ := rfl
    rw [hsucc]
    omega

private theorem finSum_succ_first {n : Nat} (f : Fin (n + 1) → Int) :
    finSum f = f 0 + finSum (fun i : Fin n => f i.succ) :=
  finSumAux_succ_first (Nat.le_refl n) f

private theorem skipIdx_lt {n : Nat} (p : Fin (n + 1)) (i : Fin n) (h : i.val < p.val) :
    (skipIdx p i).val = i.val := by
  unfold skipIdx; simp [h]

private theorem skipIdx_ge {n : Nat} (p : Fin (n + 1)) (i : Fin n) (h : ¬ i.val < p.val) :
    (skipIdx p i).val = i.val + 1 := by
  unfold skipIdx; simp [h]

private theorem skipIdx_zero {n : Nat} (i : Fin n) : skipIdx (0 : Fin (n + 1)) i = i.succ := by
  apply Fin.ext
  unfold skipIdx
  simp

private theorem skipIdx_ne {n : Nat} (p : Fin (n + 1)) (i : Fin n) : skipIdx p i ≠ p := by
  intro h
  have hv := congrArg Fin.val h
  unfold skipIdx at hv
  split at hv <;> simp at hv <;> omega

private theorem skipIdx_inj {n : Nat} (p : Fin (n + 1)) {i j : Fin n}
    (h : skipIdx p i = skipIdx p j) : i = j := by
  have hv := congrArg Fin.val h
  unfold skipIdx at hv
  apply Fin.ext
  split at hv <;> split at hv <;> simp at hv <;> omega

private theorem finSumAux_split_at {k n : Nat} (h : k ≤ n) (p : Fin (n + 1)) (f : Fin (n + 1) → Int) :
    finSumAux (k + 1) (n + 1) (Nat.succ_le_succ h) f =
      if p.val ≤ k then f p + finSumAux k n h (fun i => f (skipIdx p i))
      else finSumAux k n h (fun i => f (skipIdx p i)) + f ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (Nat.succ_le_succ h)⟩ := by
  induction k with
  | zero =>
    simp only [finSumAux, Int.zero_add]
    by_cases hp : p.val ≤ 0
    · have hp0 : p = ⟨0, Nat.succ_le_succ h⟩ := Fin.ext (Nat.eq_zero_of_le_zero hp)
      simp [hp0]
    · simp [hp]
  | succ k ih =>
    change finSumAux (k + 1) (n + 1) (Nat.succ_le_succ (Nat.le_of_succ_le h)) f + f ⟨k + 1, Nat.succ_le_succ h⟩ =
      if p.val ≤ k + 1 then f p + (finSumAux k n (Nat.le_of_succ_le h) (fun i => f (skipIdx p i)) + f (skipIdx p ⟨k, h⟩))
      else (finSumAux k n (Nat.le_of_succ_le h) (fun i => f (skipIdx p i)) + f (skipIdx p ⟨k, h⟩)) + f ⟨k + 1, Nat.succ_le_succ h⟩
    rw [ih (Nat.le_of_succ_le h)]
    by_cases hpk : p.val ≤ k
    · have hpk1 : p.val ≤ k + 1 := Nat.le_succ_of_le hpk
      have hskip : skipIdx p ⟨k, h⟩ = ⟨k + 1, Nat.succ_le_succ h⟩ := by
        apply Fin.ext; unfold skipIdx
        have hnot : ¬ k < p.val := by omega
        simp [hnot]
      simp only [hpk, hpk1, ↓reduceIte, hskip]
      omega
    · by_cases hpeq : p.val = k + 1
      · have hpk1 : p.val ≤ k + 1 := by omega
        have hpfin : p = ⟨k + 1, Nat.succ_le_succ h⟩ := Fin.ext hpeq
        have hskip : skipIdx p ⟨k, h⟩ = ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (Nat.succ_le_succ (Nat.le_of_succ_le h))⟩ := by
          apply Fin.ext; unfold skipIdx
          have hlt : k < p.val := by omega
          simp [hlt]
        rw [hskip, hpfin]
        have hlt_k : ¬ k + 1 ≤ k := by omega
        have hle_k1 : k + 1 ≤ k + 1 := Nat.le_refl _
        simp only [hlt_k, hle_k1, ↓reduceIte]
        omega
      · have hpk1 : ¬ p.val ≤ k + 1 := by omega
        have hskip : skipIdx p ⟨k, h⟩ = ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (Nat.succ_le_succ (Nat.le_of_succ_le h))⟩ := by
          apply Fin.ext; unfold skipIdx
          have hlt : k < p.val := by omega
          simp [hlt]
        simp only [hpk, hpk1, ↓reduceIte, hskip]

private theorem finSum_split_at {n : Nat} (p : Fin (n + 1)) (f : Fin (n + 1) → Int) :
    finSum f = f p + finSum (fun i : Fin n => f (skipIdx p i)) := by
  unfold finSum
  rw [finSumAux_split_at (Nat.le_refl n) p f]
  have hp : p.val ≤ n := Nat.le_of_lt_succ p.isLt
  simp [hp]

private theorem matMul_id_left {m n : Nat} (A : Fin m → Fin n → Int) :
    matMul (matId m) A = A := by
  funext i k
  unfold matMul matId
  rw [finSum_congr (g := fun j => if i = j then A i k else 0) (fun j => by by_cases h : i = j <;> simp [h])]
  exact finSum_ite_eq' i (A i k)

private theorem matMul_id_right {m n : Nat} (A : Fin m → Fin n → Int) :
    matMul A (matId n) = A := by
  funext i k
  unfold matMul matId
  rw [finSum_congr (g := fun j => if j = k then A i k else 0) (fun j => by by_cases h : j = k <;> simp [h])]
  exact finSum_ite_eq k (A i k)

private theorem matMul_assoc {m n p q : Nat}
    (A : Fin m → Fin n → Int) (B : Fin n → Fin p → Int) (C : Fin p → Fin q → Int) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i l
  unfold matMul
  calc (finSum fun k => (finSum fun j => A i j * B j k) * C k l)
      = finSum fun k => finSum fun j => A i j * B j k * C k l := by
        apply finSum_congr; intro k; rw [← finSum_mul_right]
    _ = finSum fun j => finSum fun k => A i j * B j k * C k l := finSum_comm _
    _ = finSum fun j => A i j * finSum fun k => B j k * C k l := by
        apply finSum_congr; intro j
        rw [← finSum_mul_left]
        apply finSum_congr; intro k
        exact Int.mul_assoc (A i j) (B j k) (C k l)

private theorem matTranspose_mul {m n p : Nat}
    (A : Fin m → Fin n → Int) (B : Fin n → Fin p → Int) :
    matTranspose (matMul A B) = matMul (matTranspose B) (matTranspose A) := by
  funext i k
  unfold matTranspose matMul
  apply finSum_congr; intro j
  exact Int.mul_comm (A k j) (B j i)

private theorem matVec_mul {m n p : Nat}
    (A : Fin m → Fin n → Int) (B : Fin n → Fin p → Int) (v : Fin p → Int) :
    matVec (matMul A B) v = matVec A (matVec B v) := by
  funext i
  unfold matVec matMul
  calc (finSum fun k => (finSum fun j => A i j * B j k) * v k)
      = finSum fun k => finSum fun j => A i j * B j k * v k := by
        apply finSum_congr; intro k; rw [← finSum_mul_right]
    _ = finSum fun j => finSum fun k => A i j * B j k * v k := finSum_comm _
    _ = finSum fun j => A i j * finSum fun k => B j k * v k := by
        apply finSum_congr; intro j
        rw [← finSum_mul_left]
        apply finSum_congr; intro k
        exact Int.mul_assoc (A i j) (B j k) (v k)

private theorem matVec_stdBasis {m n : Nat} (M : Fin m → Fin n → Int) (j : Fin n) :
    matVec M (stdBasis j) = fun i => M i j := by
  funext i
  unfold matVec stdBasis
  rw [finSum_congr (g := fun k => if k = j then M i j else 0) (fun k => by by_cases h : k = j <;> simp [h])]
  exact finSum_ite_eq j (M i j)

private def matTrace {n : Nat} (A : Fin n → Fin n → Int) : Int :=
  finSum fun i => A i i

private theorem matTrace_mul_comm {n : Nat} (A B : Fin n → Fin n → Int) :
    matTrace (matMul A B) = matTrace (matMul B A) := by
  unfold matTrace matMul
  rw [finSum_comm]
  apply finSum_congr; intro j
  apply finSum_congr; intro i
  exact Int.mul_comm (A i j) (B j i)

/-! ## Section 2: General-`n` Determinant Theory (`matDet_mul`, `matDet_transpose`, `adjugate`) -/

private def updateRow {n : Nat} (A : Fin n → Fin n → Int) (r : Fin n) (v : Fin n → Int) :
    Fin n → Fin n → Int :=
  fun i => if i = r then v else A i

private def signInt (k : Nat) : Int :=
  if k % 2 = 0 then 1 else -1

private theorem signInt_succ (k : Nat) : signInt (k + 1) = -signInt k := by
  unfold signInt
  have h : (k + 1) % 2 = 0 ↔ k % 2 ≠ 0 := by omega
  by_cases hk : k % 2 = 0
  · have hk1 : (k + 1) % 2 ≠ 0 := by omega
    simp [hk, hk1]
  · have hk1 : (k + 1) % 2 = 0 := by omega
    simp [hk, hk1]

private theorem signInt_mul_self (k : Nat) : signInt k * signInt k = 1 := by
  unfold signInt; split <;> decide

private theorem matDet_succ_eq {n : Nat} (A : Fin (n + 1) → Fin (n + 1) → Int) :
    matDet (n + 1) A = finSum fun j : Fin (n + 1) => signInt j.val * A 0 j * matDet n (matMinor A 0 j) :=
  rfl

private theorem matDet_updateRow_add :
    ∀ {n : Nat} (A : Fin n → Fin n → Int) (r : Fin n) (u v : Fin n → Int),
      matDet n (updateRow A r (fun j => u j + v j)) =
        matDet n (updateRow A r u) + matDet n (updateRow A r v)
  | 0, _, r, _, _ => Fin.elim0 r
  | n + 1, A, r, u, v => by
    rw [matDet_succ_eq, matDet_succ_eq, matDet_succ_eq, ← finSum_add]
    apply finSum_congr; intro j
    by_cases hr : r = 0
    · subst hr
      have hminor1 : matMinor (updateRow A 0 (fun j => u j + v j)) 0 j = matMinor A 0 j := by
        funext a b; unfold matMinor updateRow
        have hne : skipIdx (0 : Fin (n + 1)) a ≠ 0 := skipIdx_ne 0 a
        simp [hne]
      have hminor2 : matMinor (updateRow A 0 u) 0 j = matMinor A 0 j := by
        funext a b; unfold matMinor updateRow
        have hne : skipIdx (0 : Fin (n + 1)) a ≠ 0 := skipIdx_ne 0 a
        simp [hne]
      have hminor3 : matMinor (updateRow A 0 v) 0 j = matMinor A 0 j := by
        funext a b; unfold matMinor updateRow
        have hne : skipIdx (0 : Fin (n + 1)) a ≠ 0 := skipIdx_ne 0 a
        simp [hne]
      rw [hminor1, hminor2, hminor3]
      simp only [updateRow, ↓reduceIte]
      rw [Int.mul_add, Int.add_mul]
    · obtain ⟨r', hr'⟩ : ∃ r' : Fin n, r = r'.succ := by
        have hnz : r.val ≠ 0 := fun h => hr (Fin.ext h)
        refine ⟨⟨r.val - 1, by omega⟩, Fin.ext (by simp; omega)⟩
      subst hr'
      have h0ne : (0 : Fin (n + 1)) ≠ r'.succ := by
        intro h; have := congrArg Fin.val h; simp at this
      have hrow0 : ∀ w, updateRow A r'.succ w 0 j = A 0 j := fun w => by
        unfold updateRow; simp [h0ne]
      have hminor : ∀ w, matMinor (updateRow A r'.succ w) 0 j =
          updateRow (matMinor A 0 j) r' (fun b => w (skipIdx j b)) := fun w => by
        funext a b; unfold matMinor updateRow
        dsimp only
        rw [skipIdx_zero]
        by_cases ha : a = r'
        · subst ha; simp
        · have hne : a.succ ≠ r'.succ := fun h => ha (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
          simp [ha, hne]
      rw [hrow0, hrow0, hrow0, hminor, hminor, hminor]
      rw [matDet_updateRow_add (matMinor A 0 j) r' (fun b => u (skipIdx j b)) (fun b => v (skipIdx j b))]
      rw [Int.mul_add]

private theorem matDet_updateRow_smul :
    ∀ {n : Nat} (A : Fin n → Fin n → Int) (r : Fin n) (c : Int) (u : Fin n → Int),
      matDet n (updateRow A r (fun j => c * u j)) = c * matDet n (updateRow A r u)
  | 0, _, r, _, _ => Fin.elim0 r
  | n + 1, A, r, c, u => by
    rw [matDet_succ_eq, matDet_succ_eq, ← finSum_mul_left]
    apply finSum_congr; intro j
    by_cases hr : r = 0
    · subst hr
      have hminor1 : matMinor (updateRow A 0 (fun j => c * u j)) 0 j = matMinor A 0 j := by
        funext a b; unfold matMinor updateRow; simp [skipIdx_ne 0 a]
      have hminor2 : matMinor (updateRow A 0 u) 0 j = matMinor A 0 j := by
        funext a b; unfold matMinor updateRow; simp [skipIdx_ne 0 a]
      rw [hminor1, hminor2]
      simp only [updateRow, ↓reduceIte]
      rw [← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc]
      congr 1; congr 1
      rw [Int.mul_comm (signInt j.val) c]
    · obtain ⟨r', hr'⟩ : ∃ r' : Fin n, r = r'.succ := by
        have hnz : r.val ≠ 0 := fun h => hr (Fin.ext h)
        refine ⟨⟨r.val - 1, by omega⟩, Fin.ext (by simp; omega)⟩
      subst hr'
      have h0ne : (0 : Fin (n + 1)) ≠ r'.succ := by
        intro h; have := congrArg Fin.val h; simp at this
      have hrow0 : ∀ w, updateRow A r'.succ w 0 j = A 0 j := fun w => by
        unfold updateRow; simp [h0ne]
      have hminor : ∀ w, matMinor (updateRow A r'.succ w) 0 j =
          updateRow (matMinor A 0 j) r' (fun b => w (skipIdx j b)) := fun w => by
        funext a b; unfold matMinor updateRow
        dsimp only
        rw [skipIdx_zero]
        by_cases ha : a = r'
        · subst ha; simp
        · have hne : a.succ ≠ r'.succ := fun h => ha (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
          simp [ha, hne]
      rw [hrow0, hrow0, hminor, hminor]
      rw [matDet_updateRow_smul (matMinor A 0 j) r' c (fun b => u (skipIdx j b))]
      rw [← Int.mul_assoc, Int.mul_comm (signInt j.val * A 0 j) c, Int.mul_assoc]

private theorem skipIdx_skipIdx_comm {n : Nat} (j : Fin (n + 2)) (k : Fin (n + 1)) :
    ∀ x : Fin n,
      skipIdx j (skipIdx k x) =
        skipIdx (skipIdx j k) (skipIdx (if h : k.val < j.val then ⟨j.val - 1, by omega⟩ else ⟨j.val, by omega⟩) x) := by
  intro x
  apply Fin.ext
  unfold skipIdx
  by_cases hkj : k.val < j.val
  · simp only [hkj, ↓reduceDIte]
    by_cases hxk : x.val < k.val
    · have hxj : x.val < j.val := Nat.lt_trans hxk hkj
      have hxj1 : x.val < j.val - 1 := by omega
      simp [hxk, hxj, hxj1]
    · by_cases hxj1 : x.val < j.val - 1
      · have hxj : x.val + 1 < j.val := by omega
        simp [hxk, hxj1, hxj]
      · have hnot1 : ¬ x.val + 1 < j.val := by omega
        have hnot2 : ¬ x.val + 1 < k.val := by omega
        simp [hxk, hxj1, hnot1, hnot2]
  · simp only [hkj, ↓reduceDIte]
    by_cases hxj : x.val < j.val
    · have hxk : x.val < k.val := by omega
      have hxk1 : x.val < k.val + 1 := by omega
      simp [hxj, hxk, hxk1]
    · by_cases hxk : x.val < k.val
      · have hxk1 : x.val + 1 < k.val + 1 := by omega
        simp [hxj, hxk, hxk1]
      · have hnot : ¬ x.val + 1 < k.val + 1 := by omega
        have hnotj : ¬ x.val + 1 < j.val := by omega
        simp [hxj, hxk, hnot, hnotj]

/-- Double-sum cancellation for skew-symmetric terms `f j k = -f k j` with `f j j = 0`. -/
private theorem finSum_double_skew {n : Nat} (f : Fin n → Fin n → Int)
    (hskew : ∀ j k : Fin n, f j k = -f k j) :
    finSum (fun j => finSum (fun k => f j k)) = 0 := by
  have h1 : finSum (fun j => finSum (fun k => f j k)) =
      -finSum (fun j => finSum (fun k => f j k)) := by
    calc finSum (fun j => finSum (fun k => f j k))
        = finSum (fun k => finSum (fun j => f j k)) := finSum_comm f
      _ = finSum (fun k => finSum (fun j => -f k j)) := by
          apply finSum_congr; intro k; apply finSum_congr; intro j; exact hskew j k
      _ = finSum (fun k => -finSum (fun j => f k j)) := by
          apply finSum_congr; intro k; exact finSum_neg _
      _ = -finSum (fun k => finSum (fun j => f k j)) := finSum_neg _
  omega

/-- If two adjacent rows `r` and `r + 1` of `A` are equal, then `matDet n A = 0`. -/
private theorem matDet_eq_zero_of_adj_eq :
    ∀ {n : Nat} (A : Fin (n + 2) → Fin (n + 2) → Int) (r : Fin (n + 1)),
      A ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩ = A r.succ → matDet (n + 2) A = 0
  | n, A, r, heq => by
    by_cases hr : r.val = 0
    · -- Row 0 equals Row 1: expand twice along row 0 and cancel pairwise!
      have hr0 : A 0 = A ⟨1, by omega⟩ := by
        have h0 : (⟨r.val, Nat.lt_succ_of_lt r.isLt⟩ : Fin (n + 2)) = 0 := Fin.ext hr
        have h1 : r.succ = ⟨1, by omega⟩ := Fin.ext (by simp [hr])
        rw [← h0, ← h1]; exact heq
      rw [matDet_succ_eq]
      -- Expand each (n+1)-minor along row 0 (which is row 1 of A = row 0 of A)
      have hterm : ∀ j : Fin (n + 2),
          signInt j.val * A 0 j * matDet (n + 1) (matMinor A 0 j) =
            finSum fun l : Fin (n + 2) =>
              if hjl : j = l then 0
              else (if j.val < l.val then signInt (j.val + l.val - 1) else -signInt (j.val + l.val - 1)) *
                (A 0 j * A 0 l) *
                matDet n (fun a b =>
                  A a.succ.succ (if hlt : j.val < l.val then skipIdx j (skipIdx ⟨l.val - 1, by omega⟩ b)
                                 else skipIdx l (skipIdx ⟨j.val - 1, by omega⟩ b))) := by
        intro j
        rw [matDet_succ_eq, ← finSum_mul_left]
        rw [finSum_split_at j]
        simp only [↓reduceDIte, Int.zero_add]
        apply finSum_congr; intro k
        have hne : j ≠ skipIdx j k := (skipIdx_ne j k).symm
        simp only [hne, ↓reduceDIte]
        have hm0 : matMinor A 0 j 0 k = A 0 (skipIdx j k) := by
          unfold matMinor
          have hs0 : skipIdx (0 : Fin (n + 2)) (0 : Fin (n + 1)) = ⟨1, by omega⟩ := by
            apply Fin.ext; unfold skipIdx; simp
          rw [hs0, ← hr0]
        rw [hm0]
        -- Compare the double-minor and the signs
        by_cases hkj : k.val < j.val
        · have hsl : (skipIdx j k).val = k.val := skipIdx_lt j k hkj
          have hnotlt : ¬ j.val < (skipIdx j k).val := by omega
          simp only [hnotlt, ↓reduceDIte]
          have hminor_eq : matMinor (matMinor A 0 j) 0 k =
              (fun a b => A a.succ.succ (skipIdx (skipIdx j k) (skipIdx ⟨j.val - 1, by omega⟩ b))) := by
            funext a b
            unfold matMinor
            rw [skipIdx_zero, skipIdx_zero]
            have hc := skipIdx_skipIdx_comm j k b
            simp only [hkj, ↓reduceDIte] at hc
            rw [hc]
          rw [hminor_eq]
          have hsign : signInt j.val * signInt k.val = -signInt (j.val + (skipIdx j k).val - 1) := by
            rw [hsl]
            unfold signInt
            have h1 : (j.val + k.val - 1) % 2 = 0 ↔ (j.val + k.val) % 2 ≠ 0 := by omega
            by_cases hj2 : j.val % 2 = 0 <;> by_cases hk2 : k.val % 2 = 0 <;> simp [hj2, hk2] <;> omega
          have h1 : signInt j.val * A 0 j * (signInt k.val * A 0 (skipIdx j k) *
              matDet n (fun a b => A a.succ.succ (skipIdx (skipIdx j k) (skipIdx ⟨j.val - 1, by omega⟩ b)))) =
              (signInt j.val * signInt k.val) * (A 0 j * A 0 (skipIdx j k)) *
              matDet n (fun a b => A a.succ.succ (skipIdx (skipIdx j k) (skipIdx ⟨j.val - 1, by omega⟩ b))) := by
            rw [← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc]
            congr 1
            rw [Int.mul_assoc (signInt j.val) (A 0 j) (signInt k.val),
                Int.mul_comm (A 0 j) (signInt k.val), ← Int.mul_assoc, Int.mul_assoc]
          rw [h1, hsign]; simp
        · have hsl : (skipIdx j k).val = k.val + 1 := skipIdx_ge j k hkj
          have hlt : j.val < (skipIdx j k).val := by omega
          simp only [hlt, ↓reduceDIte]
          have hminor_eq : matMinor (matMinor A 0 j) 0 k =
              (fun a b => A a.succ.succ (skipIdx j (skipIdx ⟨(skipIdx j k).val - 1, by omega⟩ b))) := by
            funext a b
            unfold matMinor
            rw [skipIdx_zero, skipIdx_zero]
            have hk_eq : (⟨(skipIdx j k).val - 1, by omega⟩ : Fin (n + 1)) = k := Fin.ext (by dsimp; omega)
            rw [hk_eq]
          rw [hminor_eq]
          have hsign : signInt j.val * signInt k.val = signInt (j.val + (skipIdx j k).val - 1) := by
            rw [hsl]
            unfold signInt
            by_cases hj2 : j.val % 2 = 0 <;> by_cases hk2 : k.val % 2 = 0 <;> simp [hj2, hk2] <;> omega
          have h1 : signInt j.val * A 0 j * (signInt k.val * A 0 (skipIdx j k) *
              matDet n (fun a b => A a.succ.succ (skipIdx j (skipIdx ⟨(skipIdx j k).val - 1, by omega⟩ b)))) =
              (signInt j.val * signInt k.val) * (A 0 j * A 0 (skipIdx j k)) *
              matDet n (fun a b => A a.succ.succ (skipIdx j (skipIdx ⟨(skipIdx j k).val - 1, by omega⟩ b))) := by
            rw [← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc]
            congr 1
            rw [Int.mul_assoc (signInt j.val) (A 0 j) (signInt k.val),
                Int.mul_comm (A 0 j) (signInt k.val), ← Int.mul_assoc, Int.mul_assoc]
          rw [h1, hsign]; simp
      rw [finSum_congr hterm]
      apply finSum_double_skew
      intro j l
      by_cases hjl : j = l
      · subst hjl; simp
      · have hlj : l ≠ j := Ne.symm hjl
        simp only [hjl, hlj, ↓reduceDIte]
        by_cases hlt : j.val < l.val
        · have hnot : ¬ l.val < j.val := by omega
          simp only [hlt, hnot, ↓reduceDIte, ↓reduceIte]
          have hadd : l.val + j.val - 1 = j.val + l.val - 1 := by omega
          rw [hadd, Int.mul_comm (A 0 l) (A 0 j)]
          simp only [Int.neg_mul, Int.neg_neg]
        · have hlt2 : l.val < j.val := by omega
          simp only [hlt, hlt2, ↓reduceDIte, ↓reduceIte]
          have hadd : l.val + j.val - 1 = j.val + l.val - 1 := by omega
          rw [hadd, Int.mul_comm (A 0 l) (A 0 j)]
          simp only [Int.neg_mul]
    · -- r.val > 0: every (0, j)-minor has two equal adjacent rows, so by IH each minor has det = 0!
      match n with
      | 0 => omega
      | n' + 1 =>
        rw [matDet_succ_eq]
        rw [finSum_congr (fun j => by
          have hminor : matDet (n' + 2) (matMinor A 0 j) = 0 := by
            apply matDet_eq_zero_of_adj_eq (matMinor A 0 j) ⟨r.val - 1, by omega⟩
            funext b
            unfold matMinor
            rw [skipIdx_zero, skipIdx_zero]
            have h1 : (⟨r.val - 1, by omega⟩ : Fin (n' + 2)).succ = ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩ :=
              Fin.ext (by change (r.val - 1) + 1 = r.val; omega)
            have h2 : (⟨r.val - 1, by omega⟩ : Fin (n' + 1)).succ.succ = r.succ :=
              Fin.ext (by change ((r.val - 1) + 1) + 1 = r.val + 1; omega)
            rw [h1, h2]
            exact congrFun heq (skipIdx j b)
          rw [hminor, Int.mul_zero])]
        exact finSum_zero

private def swapRows {n : Nat} (A : Fin n → Fin n → Int) (r₁ r₂ : Fin n) :
    Fin n → Fin n → Int :=
  fun i => if i = r₁ then A r₂ else if i = r₂ then A r₁ else A i

/-- Swapping two adjacent rows negates `matDet`. -/
private theorem matDet_swap_adj {n : Nat} (A : Fin (n + 2) → Fin (n + 2) → Int) (r : Fin (n + 1)) :
    matDet (n + 2) (swapRows A ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩ r.succ) = -matDet (n + 2) A := by
  let r0 : Fin (n + 2) := ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩
  let r1 : Fin (n + 2) := r.succ
  have hne : r0 ≠ r1 := by intro h; have := congrArg Fin.val h; simp [r0, r1] at this
  let u := A r0
  let v := A r1
  -- Set both rows r0 and r1 to u + v: det = 0
  let M := updateRow (updateRow A r0 (fun j => u j + v j)) r1 (fun j => u j + v j)
  have hM0 : matDet (n + 2) M = 0 := by
    apply matDet_eq_zero_of_adj_eq M r
    funext j; simp [M, updateRow, r0, r1, hne]
  -- Expand M by bilinearity in rows r0 and r1
  have hexp : matDet (n + 2) M =
      matDet (n + 2) (updateRow (updateRow A r0 u) r1 u) +
      matDet (n + 2) (updateRow (updateRow A r0 u) r1 v) +
      matDet (n + 2) (updateRow (updateRow A r0 v) r1 u) +
      matDet (n + 2) (updateRow (updateRow A r0 v) r1 v) := by
    have hcomm : ∀ w₁ w₂,
        updateRow (updateRow A r0 w₁) r1 w₂ = updateRow (updateRow A r1 w₂) r0 w₁ := fun w₁ w₂ => by
      funext i j; unfold updateRow
      by_cases hi1 : i = r1 <;> by_cases hi0 : i = r0
      · exfalso; exact hne (hi0.symm.trans hi1)
      · subst hi1; simp [Ne.symm hne]
      · subst hi0; simp [hne]
      · simp [hi1, hi0]
    dsimp only [M]
    rw [matDet_updateRow_add]
    rw [hcomm _ u, hcomm _ v, matDet_updateRow_add, matDet_updateRow_add]
    rw [← hcomm u u, ← hcomm v u, ← hcomm u v, ← hcomm v v]
    omega
  have huu : matDet (n + 2) (updateRow (updateRow A r0 u) r1 u) = 0 := by
    apply matDet_eq_zero_of_adj_eq _ r
    funext j; simp [updateRow, r0, r1, hne]
  have hvv : matDet (n + 2) (updateRow (updateRow A r0 v) r1 v) = 0 := by
    apply matDet_eq_zero_of_adj_eq _ r
    funext j; simp [updateRow, r0, r1, hne]
  have huv : updateRow (updateRow A r0 u) r1 v = A := by
    funext i j; unfold updateRow
    by_cases hi1 : i = r1
    · subst hi1; simp [v]
    · by_cases hi0 : i = r0
      · subst hi0; simp [u, hi1]
      · simp [hi0, hi1]
  have hvu : updateRow (updateRow A r0 v) r1 u = swapRows A r0 r1 := by
    funext i j; unfold updateRow swapRows
    by_cases hi1 : i = r1
    · subst hi1; simp [u, Ne.symm hne]
    · by_cases hi0 : i = r0
      · subst hi0; simp [v, hi1]
      · simp [hi0, hi1]
  rw [huu, hvv, huv, hvu] at hexp
  change matDet (n + 2) (swapRows A r0 r1) = -matDet (n + 2) A
  omega

/-- Moving row `r` up to row `0` via `r.val` adjacent swaps multiplies `matDet` by `signInt r.val`. -/
private def moveRowToTop {n : Nat} (A : Fin (n + 1) → Fin (n + 1) → Int) (r : Fin (n + 1)) :
    Fin (n + 1) → Fin (n + 1) → Int :=
  fun i =>
    if h0 : i.val = 0 then A r
    else A (skipIdx r ⟨i.val - 1, by omega⟩)

private theorem matDet_moveRowToTop :
    ∀ {n : Nat} (A : Fin (n + 1) → Fin (n + 1) → Int) (r : Fin (n + 1)),
      matDet (n + 1) (moveRowToTop A r) = signInt r.val * matDet (n + 1) A
  | 0, A, r => by
    have hr0 : r = 0 := Fin.ext (by omega)
    subst hr0
    have heq : moveRowToTop A 0 = A := by
      funext i j; unfold moveRowToTop
      have hi0 : i.val = 0 := by omega
      have hi : i = 0 := Fin.ext hi0
      simp [hi]
    rw [heq]; simp [signInt]
  | n + 1, A, r => by
    -- Induction on r.val
    suffices ∀ (k : Nat) (hk : k < n + 2) (A : Fin (n + 2) → Fin (n + 2) → Int),
        matDet (n + 2) (moveRowToTop A ⟨k, hk⟩) = signInt k * matDet (n + 2) A from
      this r.val r.isLt A
    intro k
    induction k with
    | zero =>
      intro hk A
      have heq : moveRowToTop A ⟨0, hk⟩ = A := by
        funext i j; unfold moveRowToTop
        by_cases hi : i.val = 0
        · have hi0 : i = ⟨0, hk⟩ := Fin.ext hi
          simp [hi0]
        · simp only [hi, ↓reduceDIte]
          have hs : skipIdx (⟨0, hk⟩ : Fin (n + 2)) ⟨i.val - 1, by omega⟩ = i := by
            apply Fin.ext; unfold skipIdx
            have hnot : ¬ i.val - 1 < 0 := Nat.not_lt_zero _
            simp [hnot]; omega
          rw [hs]
      rw [heq]; simp [signInt]
    | succ k ih =>
      intro hk A
      let r' : Fin (n + 1) := ⟨k, by omega⟩
      have hswap : moveRowToTop A ⟨k + 1, hk⟩ =
          moveRowToTop (swapRows A ⟨r'.val, Nat.lt_succ_of_lt r'.isLt⟩ r'.succ) ⟨k, by omega⟩ := by
        funext i j
        unfold moveRowToTop swapRows
        by_cases hi : i.val = 0
        · simp only [hi, ↓reduceDIte]
          have h1 : (⟨k, by omega⟩ : Fin (n + 2)) = ⟨r'.val, Nat.lt_succ_of_lt r'.isLt⟩ := rfl
          simp [h1, r']
        · simp only [hi, ↓reduceDIte]
          unfold skipIdx
          by_cases hlt : i.val - 1 < k
          · have hlt1 : i.val - 1 < k + 1 := by omega
            simp only [hlt, hlt1, ↓reduceDIte]
            have hne1 : (⟨i.val - 1, by omega⟩ : Fin (n + 2)) ≠ ⟨r'.val, Nat.lt_succ_of_lt r'.isLt⟩ := by
              intro h; have := congrArg Fin.val h; simp [r'] at this; omega
            have hne2 : (⟨i.val - 1, by omega⟩ : Fin (n + 2)) ≠ r'.succ := by
              intro h; have := congrArg Fin.val h; simp [r'] at this; omega
            simp [hne1, hne2]
          · by_cases heq : i.val - 1 = k
            · have hlt1 : i.val - 1 < k + 1 := by omega
              simp only [hlt, hlt1, ↓reduceDIte]
              have heq1 : (⟨i.val - 1 + 1, by omega⟩ : Fin (n + 2)) = r'.succ := Fin.ext (by simp [r']; omega)
              have hne1 : r'.succ ≠ ⟨r'.val, Nat.lt_succ_of_lt r'.isLt⟩ := by
                intro h; have := congrArg Fin.val h; simp [r'] at this
              simp only [heq1, hne1, ↓reduceIte]
              have hidx : (⟨i.val - 1, by omega⟩ : Fin (n + 2)) = ⟨r'.val, Nat.lt_succ_of_lt r'.isLt⟩ :=
                Fin.ext (by simp [r']; omega)
              rw [hidx]
            · have hnot1 : ¬ i.val - 1 < k + 1 := by omega
              simp only [hlt, hnot1, ↓reduceDIte]
              have hne1 : (⟨i.val - 1 + 1, by omega⟩ : Fin (n + 2)) ≠ ⟨r'.val, Nat.lt_succ_of_lt r'.isLt⟩ := by
                intro h; have := congrArg Fin.val h; simp [r'] at this; omega
              have hne2 : (⟨i.val - 1 + 1, by omega⟩ : Fin (n + 2)) ≠ r'.succ := by
                intro h; have := congrArg Fin.val h; simp [r'] at this; omega
              simp [hne1, hne2]
      rw [hswap, ih (by omega), matDet_swap_adj A r', signInt_succ]
      simp [Int.mul_neg, Int.neg_mul]

/-- If ANY two distinct rows `r₁ ≠ r₂` of `A` are equal, then `matDet n A = 0`. -/
private theorem matDet_eq_zero_of_row_eq {n : Nat} (A : Fin n → Fin n → Int)
    {r₁ r₂ : Fin n} (hne : r₁ ≠ r₂) (heq : A r₁ = A r₂) : matDet n A = 0 := by
  match n with
  | 0 => exact Fin.elim0 r₁
  | 1 =>
    exfalso; apply hne; apply Fin.ext; omega
  | n' + 2 =>
    -- Move r₁ to top, then move r₂'s new position to row 1 (or move r₁, r₂ to adjacent rows 0, 1)
    have h1 := matDet_moveRowToTop A r₁
    -- In B = moveRowToTop A r₁, row 0 is A r₁, and some row k.succ is A r₂ (= A r₁).
    let B := moveRowToTop A r₁
    obtain ⟨k, hk⟩ : ∃ k : Fin (n' + 1), B k.succ = B 0 := by
      by_cases hlt : r₂.val < r₁.val
      · refine ⟨⟨r₂.val, by omega⟩, ?_⟩
        funext j; unfold B moveRowToTop; simp only [Fin.val_succ]
        have hnz : r₂.val + 1 ≠ 0 := by omega
        simp only [hnz, ↓reduceDIte]
        have hs : skipIdx r₁ ⟨r₂.val + 1 - 1, by omega⟩ = r₂ := by
          apply Fin.ext; unfold skipIdx
          simp [hlt]
        rw [hs, heq]; simp
      · have hgt : r₁.val < r₂.val := by
          have hv : r₁.val ≠ r₂.val := fun h => hne (Fin.ext h)
          omega
        refine ⟨⟨r₂.val - 1, by omega⟩, ?_⟩
        funext j; unfold B moveRowToTop; simp only [Fin.val_succ]
        have hnz : r₂.val - 1 + 1 ≠ 0 := by omega
        simp only [hnz, ↓reduceDIte]
        have hs : skipIdx r₁ ⟨r₂.val - 1 + 1 - 1, by omega⟩ = r₂ := by
          apply Fin.ext; unfold skipIdx
          have hnot : ¬ r₂.val - 1 < r₁.val := by omega
          simp [hnot]; omega
        rw [hs, heq]; simp
    -- Now in B, row 0 = row k.succ. Swap k.succ down to row 1 via adjacent swaps on rows 1..k.succ!
    have hB0 : matDet (n' + 2) B = 0 := by
      suffices ∀ (m : Nat) (hm : m < n' + 1) (C : Fin (n' + 2) → Fin (n' + 2) → Int),
          C ⟨m + 1, by omega⟩ = C 0 → matDet (n' + 2) C = 0 from
        this k.val k.isLt B hk
      intro m
      induction m with
      | zero =>
        intro hm C hC
        exact matDet_eq_zero_of_adj_eq C 0 hC.symm
      | succ m ihm =>
        intro hm C hC
        let r : Fin (n' + 1) := ⟨m + 1, by omega⟩
        have hsw := matDet_swap_adj C r
        have hC' : swapRows C ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩ r.succ ⟨m + 1, by omega⟩ =
            swapRows C ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩ r.succ 0 := by
          funext j; unfold swapRows
          have h1 : (⟨m + 1, by omega⟩ : Fin (n' + 2)) = ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩ := rfl
          have h2 : (0 : Fin (n' + 2)) ≠ ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩ := by
            intro h; have := congrArg Fin.val h; simp [r] at this
          have h3 : (0 : Fin (n' + 2)) ≠ r.succ := by
            intro h; have := congrArg Fin.val h; simp [r] at this
          simp only [h1, h2, h3, ↓reduceIte]
          have hr1 : r.succ = ⟨m + 2, by omega⟩ := rfl
          rw [hr1]; exact congrFun hC j
        have h0 := ihm (by omega) _ hC'
        omega
    rw [hB0] at h1
    have hmul : signInt r₁.val * (signInt r₁.val * matDet (n' + 2) A) = 0 := by
      rw [← h1, Int.mul_zero]
    rw [← Int.mul_assoc, signInt_mul_self, Int.one_mul] at hmul
    exact hmul

/-- Laplace expansion along ANY row `r : Fin (n + 1)`. -/
private theorem matDet_expand_row {n : Nat} (A : Fin (n + 1) → Fin (n + 1) → Int) (r : Fin (n + 1)) :
    matDet (n + 1) A =
      finSum fun j : Fin (n + 1) => signInt (r.val + j.val) * A r j * matDet n (matMinor A r j) := by
  have htop := matDet_moveRowToTop A r
  have hminor : ∀ j : Fin (n + 1), matMinor (moveRowToTop A r) 0 j = matMinor A r j := by
    intro j; funext a b; unfold matMinor moveRowToTop
    rw [skipIdx_zero]
    simp
  have hrow0 : ∀ j : Fin (n + 1), moveRowToTop A r 0 j = A r j := by
    intro j; unfold moveRowToTop; simp
  have hmul : signInt r.val * matDet (n + 1) (moveRowToTop A r) = matDet (n + 1) A := by
    rw [htop, ← Int.mul_assoc, signInt_mul_self, Int.one_mul]
  rw [← hmul, matDet_succ_eq, ← finSum_mul_left]
  apply finSum_congr; intro j
  rw [hrow0 j, hminor j]
  have hsign : signInt r.val * signInt j.val = signInt (r.val + j.val) := by
    unfold signInt
    by_cases hr : r.val % 2 = 0 <;> by_cases hj : j.val % 2 = 0 <;> simp [hr, hj] <;> omega
  rw [← Int.mul_assoc, ← Int.mul_assoc, hsign]

/-- Adjugate matrix `adj(A) i j = (-1)^(i+j) * det(minor A j i)`. -/
private def matAdj : (n : Nat) → (Fin n → Fin n → Int) → (Fin n → Fin n → Int)
  | 0, _ => fun i => Fin.elim0 i
  | n + 1, A => fun i j => signInt (j.val + i.val) * matDet n (matMinor A j i)

/-- Right adjugate identity: `(A * adj A) i j = if i = j then det A else 0`. -/
private theorem matMul_adj_right :
    ∀ (n : Nat) (A : Fin n → Fin n → Int) (i j : Fin n),
      matMul A (matAdj n A) i j = if i = j then matDet n A else 0
  | 0, _, i, _ => Fin.elim0 i
  | n + 1, A, i, j => by
    unfold matMul matAdj
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      rw [matDet_expand_row A i]
      apply finSum_congr; intro k
      rw [← Int.mul_assoc, Int.mul_comm (A i k) (signInt (i.val + k.val))]
    · simp only [hij, ↓reduceIte]
      -- Replace row j of A by row i of A; expanding along row j gives our sum, and two rows are equal!
      let B := updateRow A j (A i)
      have hB0 : matDet (n + 1) B = 0 := by
        apply matDet_eq_zero_of_row_eq B hij
        funext k; unfold B updateRow; simp [hij]
      rw [matDet_expand_row B j] at hB0
      calc (finSum fun k : Fin (n + 1) => A i k * (signInt (j.val + k.val) * matDet n (matMinor A j k)))
          = finSum fun k : Fin (n + 1) => signInt (j.val + k.val) * B j k * matDet n (matMinor B j k) := by
            apply finSum_congr; intro k
            have hBj : B j k = A i k := by unfold B updateRow; simp
            have hminor : matMinor B j k = matMinor A j k := by
              funext a b; unfold matMinor B updateRow; simp [skipIdx_ne j a]
            rw [hBj, hminor, ← Int.mul_assoc, Int.mul_comm (A i k) (signInt (j.val + k.val))]
        _ = 0 := hB0

/-- Universal alternating multilinear form theorem:
    any function `F : M_n(Z) -> Z` that is multilinear in the rows and vanishes whenever
    two distinct rows are equal satisfies `F M = matDet n M * F (matId n)`. -/
private def borderMat {n : Nat} (j : Fin (n + 1)) (N : Fin n → Fin n → Int) :
    Fin (n + 1) → Fin (n + 1) → Int :=
  fun r c =>
    if h0 : r.val = 0 then (if c = j then 1 else 0)
    else if hcj : c = j then 0
    else N ⟨r.val - 1, by omega⟩ (if hlt : c.val < j.val then ⟨c.val, by omega⟩ else ⟨c.val - 1, by omega⟩)

/-- Helper: adding a multiple of row `0` to row `r > 0` preserves any alternating multilinear `F`. -/
private theorem alt_add_row0 {n : Nat} (F : (Fin (n + 1) → Fin (n + 1) → Int) → Int)
    (hadd : ∀ A r u v, F (updateRow A r (fun j => u j + v j)) = F (updateRow A r u) + F (updateRow A r v))
    (hsmul : ∀ A r c u, F (updateRow A r (fun j => c * u j)) = c * F (updateRow A r u))
    (halt : ∀ A {r₁ r₂}, r₁ ≠ r₂ → A r₁ = A r₂ → F A = 0)
    (A : Fin (n + 1) → Fin (n + 1) → Int) (r : Fin n) (c : Int) :
    F (updateRow A r.succ (fun j => A r.succ j + c * A 0 j)) = F A := by
  rw [hadd, hsmul]
  have hA : updateRow A r.succ (A r.succ) = A := by
    funext i j; unfold updateRow; by_cases h : i = r.succ <;> simp [h]
  have h0 : F (updateRow A r.succ (A 0)) = 0 := by
    apply halt _ (show (0 : Fin (n + 1)) ≠ r.succ by intro h; have := congrArg Fin.val h; simp at this)
    funext j; unfold updateRow
    have hne : (0 : Fin (n + 1)) ≠ r.succ := by intro h; have := congrArg Fin.val h; simp at this
    simp [hne]
  rw [hA, h0, Int.mul_zero, Int.add_zero]

/-- Helper: expanding row `0` of `A` as `∑ j, A 0 j • stdBasis j` under a row-linear functional `F`. -/
private theorem row0_expand {n : Nat} (F : (Fin (n + 1) → Fin (n + 1) → Int) → Int)
    (hadd : ∀ A r u v, F (updateRow A r (fun j => u j + v j)) = F (updateRow A r u) + F (updateRow A r v))
    (hsmul : ∀ A r c u, F (updateRow A r (fun j => c * u j)) = c * F (updateRow A r u))
    (A : Fin (n + 1) → Fin (n + 1) → Int) :
    F A = finSum fun j : Fin (n + 1) => A 0 j * F (updateRow A 0 (stdBasis j)) := by
  -- Induction on k: partial sum of row 0 up to k
  suffices ∀ (k : Nat) (hk : k ≤ n + 1),
      F (updateRow A 0 (fun c => if c.val < k then A 0 c else 0)) =
        finSumAux k (n + 1) hk (fun j => A 0 j * F (updateRow A 0 (stdBasis j))) by
    have hfull := this (n + 1) (Nat.le_refl (n + 1))
    have heq : updateRow A 0 (fun c => if c.val < n + 1 then A 0 c else 0) = A := by
      funext i c; unfold updateRow
      by_cases hi : i = 0
      · subst hi; simp [c.isLt]
      · simp [hi]
    rw [heq] at hfull
    exact hfull
  intro k
  induction k with
  | zero =>
    intro hk
    simp only [finSumAux]
    have h0 : (fun c : Fin (n + 1) => if c.val < 0 then A 0 c else 0) =
        (fun c => (0 : Int) * A 0 c) := by
      funext c; simp
    rw [h0, hsmul, Int.zero_mul]
  | succ k ih =>
    intro hk
    simp only [finSumAux]
    let j0 : Fin (n + 1) := ⟨k, hk⟩
    have hsplit : (fun c : Fin (n + 1) => if c.val < k + 1 then A 0 c else 0) =
        (fun c => (if c.val < k then A 0 c else 0) + A 0 j0 * stdBasis j0 c) := by
      funext c; unfold stdBasis
      by_cases hlt : c.val < k
      · have hlt1 : c.val < k + 1 := by omega
        have hne : c ≠ j0 := by intro h; rw [h] at hlt; exact Nat.lt_irrefl k hlt
        simp [hlt, hlt1, hne]
      · by_cases heq : c = j0
        · subst heq; simp [j0]
        · have hnot : ¬ c.val < k + 1 := by
            have hv : c.val ≠ k := fun h => heq (Fin.ext h)
            omega
          simp [hlt, heq, hnot]
    rw [hsplit, hadd, hsmul, ih (Nat.le_of_succ_le hk)]

/-- Zeroing out column `j` in rows `1..n` when row `0` is `stdBasis j` does not change `F`. -/
private theorem clear_col_below_row0 {n : Nat} (F : (Fin (n + 1) → Fin (n + 1) → Int) → Int)
    (hadd : ∀ A r u v, F (updateRow A r (fun j => u j + v j)) = F (updateRow A r u) + F (updateRow A r v))
    (hsmul : ∀ A r c u, F (updateRow A r (fun j => c * u j)) = c * F (updateRow A r u))
    (halt : ∀ A {r₁ r₂}, r₁ ≠ r₂ → A r₁ = A r₂ → F A = 0)
    (A : Fin (n + 1) → Fin (n + 1) → Int) (j : Fin (n + 1)) :
    F (updateRow A 0 (stdBasis j)) = F (borderMat j (matMinor A 0 j)) := by
  suffices ∀ (k : Nat) (_ : k ≤ n),
      F (updateRow A 0 (stdBasis j)) =
        F (fun r c =>
          if r.val = 0 then stdBasis j c
          else if r.val ≤ k then (if c = j then 0 else A r c)
          else A r c) by
    rw [this n (Nat.le_refl n)]
    congr 1; funext r c
    unfold borderMat matMinor stdBasis
    by_cases h0 : r.val = 0
    · simp [h0]
    · have hle : r.val ≤ n := by omega
      simp only [h0, hle, ↓reduceDIte, ↓reduceIte]
      by_cases hcj : c = j
      · simp [hcj]
      · simp only [hcj, ↓reduceDIte, ↓reduceIte]
        have hr : skipIdx (0 : Fin (n + 1)) ⟨r.val - 1, by omega⟩ = r := by
          apply Fin.ext; unfold skipIdx; simp; omega
        have hc : skipIdx j (if hlt : c.val < j.val then ⟨c.val, by omega⟩ else ⟨c.val - 1, by omega⟩) = c := by
          apply Fin.ext; unfold skipIdx
          by_cases hlt : c.val < j.val
          · simp [hlt]
          · have hgt : j.val < c.val := by
              have hv : c.val ≠ j.val := fun h => hcj (Fin.ext h)
              omega
            have hnot : ¬ c.val - 1 < j.val := by omega
            simp [hlt, hnot]; omega
        rw [hr, hc]
  intro k
  induction k with
  | zero =>
    intro _
    congr 1; funext r c; unfold updateRow
    by_cases h0 : r.val = 0
    · have hr0 : r = 0 := Fin.ext h0
      simp [hr0]
    · have hne : r ≠ 0 := fun h => h0 (congrArg Fin.val h)
      have hnot : ¬ r.val ≤ 0 := by omega
      simp [h0, hne, hnot]
  | succ k ih =>
    intro hk
    rw [ih (Nat.le_of_succ_le hk)]
    let B : Fin (n + 1) → Fin (n + 1) → Int := fun r c =>
      if r.val = 0 then stdBasis j c
      else if r.val ≤ k then (if c = j then 0 else A r c)
      else A r c
    let r0 : Fin n := ⟨k, hk⟩
    have hstep := alt_add_row0 F hadd hsmul halt B r0 (-A r0.succ j)
    rw [← hstep]
    congr 1; funext r c
    unfold updateRow B stdBasis
    by_cases hr : r = r0.succ
    · subst hr
      have hnz : r0.succ.val ≠ 0 := by simp
      have hle : r0.succ.val ≤ k + 1 := by simp [r0]
      have hnotle : ¬ r0.succ.val ≤ k := by simp [r0]
      simp only [↓reduceIte, hnz, hle, hnotle]
      by_cases hcj : c = j
      · subst hcj; simp only [↓reduceIte, Fin.val_zero, Int.mul_one]; omega
      · simp [hcj]
    · by_cases h0 : r.val = 0
      · simp [hr, h0]
      · have hneval : r.val ≠ k + 1 := fun hv => hr (Fin.ext (by simp [r0, hv]))
        have hiff : r.val ≤ k + 1 ↔ r.val ≤ k := by omega
        by_cases hle : r.val ≤ k
        · have hle1 : r.val ≤ k + 1 := by omega
          simp [hr, h0, hle, hle1]
        · have hnot1 : ¬ r.val ≤ k + 1 := by omega
          simp [hr, h0, hle, hnot1]

/-- Swapping two rows in any alternating multilinear `F` negates `F`. -/
private theorem alt_swap_rows {n : Nat} (F : (Fin n → Fin n → Int) → Int)
    (hadd : ∀ A r u v, F (updateRow A r (fun j => u j + v j)) = F (updateRow A r u) + F (updateRow A r v))
    (halt : ∀ A {r₁ r₂}, r₁ ≠ r₂ → A r₁ = A r₂ → F A = 0)
    (A : Fin n → Fin n → Int) {r₁ r₂ : Fin n} (hne : r₁ ≠ r₂) :
    F (swapRows A r₁ r₂) = -F A := by
  let u := A r₁
  let v := A r₂
  let M := updateRow (updateRow A r₁ (fun j => u j + v j)) r₂ (fun j => u j + v j)
  have hM0 : F M = 0 := by
    apply halt M hne; funext j; simp [M, updateRow, hne]
  have hcomm : ∀ w₁ w₂,
      updateRow (updateRow A r₁ w₁) r₂ w₂ = updateRow (updateRow A r₂ w₂) r₁ w₁ := fun w₁ w₂ => by
    funext i j; unfold updateRow
    by_cases hi2 : i = r₂ <;> by_cases hi1 : i = r₁
    · exfalso; exact hne (hi1.symm.trans hi2)
    · subst hi2; simp [Ne.symm hne]
    · subst hi1; simp [hne]
    · simp [hi2, hi1]
  have hexp : F M =
      F (updateRow (updateRow A r₁ u) r₂ u) +
      F (updateRow (updateRow A r₁ u) r₂ v) +
      F (updateRow (updateRow A r₁ v) r₂ u) +
      F (updateRow (updateRow A r₁ v) r₂ v) := by
    dsimp only [M]
    rw [hadd, hcomm _ u, hcomm _ v, hadd, hadd, ← hcomm u u, ← hcomm v u, ← hcomm u v, ← hcomm v v]
    omega
  have huu : F (updateRow (updateRow A r₁ u) r₂ u) = 0 := by
    apply halt _ hne; funext j; simp [updateRow, hne]
  have hvv : F (updateRow (updateRow A r₁ v) r₂ v) = 0 := by
    apply halt _ hne; funext j; simp [updateRow, hne]
  have huv : updateRow (updateRow A r₁ u) r₂ v = A := by
    funext i j; unfold updateRow
    by_cases hi2 : i = r₂
    · subst hi2; simp [v]
    · by_cases hi1 : i = r₁
      · subst hi1; simp [u, hi2]
      · simp [hi1, hi2]
  have hvu : updateRow (updateRow A r₁ v) r₂ u = swapRows A r₁ r₂ := by
    funext i j; unfold updateRow swapRows
    by_cases hi2 : i = r₂
    · subst hi2; simp [u, Ne.symm hne]
    · by_cases hi1 : i = r₁
      · subst hi1; simp [v, hi2]
      · simp [hi1, hi2]
  rw [huu, hvv, huv, hvu] at hexp
  omega

/-- `F (borderMat j (matId n)) = signInt j.val * F (matId (n + 1))`. -/
private theorem alt_borderMat_id {n : Nat} (F : (Fin (n + 1) → Fin (n + 1) → Int) → Int)
    (hadd : ∀ A r u v, F (updateRow A r (fun j => u j + v j)) = F (updateRow A r u) + F (updateRow A r v))
    (halt : ∀ A {r₁ r₂}, r₁ ≠ r₂ → A r₁ = A r₂ → F A = 0)
    (j : Fin (n + 1)) :
    F (borderMat j (matId n)) = signInt j.val * F (matId (n + 1)) := by
  -- borderMat j (matId n) = moveRowToTop (matId (n + 1)) j!
  have hbm : borderMat j (matId n) = moveRowToTop (matId (n + 1)) j := by
    funext r c
    unfold borderMat moveRowToTop matId
    by_cases h0 : r.val = 0
    · simp [h0, eq_comm]
    · simp only [h0, ↓reduceDIte]
      by_cases hcj : c = j
      · subst hcj
        have hne : skipIdx c ⟨r.val - 1, by omega⟩ ≠ c := skipIdx_ne c _
        simp [hne]
      · simp only [hcj, ↓reduceDIte]
        unfold skipIdx
        by_cases hlt1 : r.val - 1 < j.val <;> by_cases hlt2 : c.val < j.val
        · simp only [hlt1, hlt2, ↓reduceDIte]
          by_cases heq : r.val - 1 = c.val
          · have hfin1 : (⟨r.val - 1, by omega⟩ : Fin n) = ⟨c.val, by omega⟩ := Fin.ext heq
            have hfin2 : (⟨r.val - 1, by omega⟩ : Fin (n + 1)) = c := Fin.ext heq
            simp [hfin1, hfin2]
          · have hfin1 : (⟨r.val - 1, by omega⟩ : Fin n) ≠ ⟨c.val, by omega⟩ := fun h => heq (congrArg Fin.val h)
            have hfin2 : (⟨r.val - 1, by omega⟩ : Fin (n + 1)) ≠ c := fun h => heq (congrArg Fin.val h)
            simp [hfin1, hfin2]
        · simp only [hlt1, hlt2, ↓reduceDIte]
          have hgt : j.val < c.val := by
            have hv : c.val ≠ j.val := fun h => hcj (Fin.ext h)
            omega
          have hfin1 : (⟨r.val - 1, by omega⟩ : Fin n) ≠ ⟨c.val - 1, by omega⟩ := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          have hfin2 : (⟨r.val - 1, by omega⟩ : Fin (n + 1)) ≠ c := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          simp [hfin1, hfin2]
        · simp only [hlt1, hlt2, ↓reduceDIte]
          have hfin1 : (⟨r.val - 1, by omega⟩ : Fin n) ≠ ⟨c.val, by omega⟩ := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          have hfin2 : (⟨r.val - 1 + 1, by omega⟩ : Fin (n + 1)) ≠ c := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          simp [hfin1, hfin2]
        · simp only [hlt1, hlt2, ↓reduceDIte]
          have hgt : j.val < c.val := by
            have hv : c.val ≠ j.val := fun h => hcj (Fin.ext h)
            omega
          by_cases heq : r.val - 1 = c.val - 1
          · have hfin1 : (⟨r.val - 1, by omega⟩ : Fin n) = ⟨c.val - 1, by omega⟩ := Fin.ext heq
            have hfin2 : (⟨r.val - 1 + 1, by omega⟩ : Fin (n + 1)) = c := Fin.ext (by simp; omega)
            simp [hfin1, hfin2]
          · have hfin1 : (⟨r.val - 1, by omega⟩ : Fin n) ≠ ⟨c.val - 1, by omega⟩ := fun h => heq (congrArg Fin.val h)
            have hfin2 : (⟨r.val - 1 + 1, by omega⟩ : Fin (n + 1)) ≠ c := by
              intro h; have := congrArg Fin.val h; simp at this; omega
            simp [hfin1, hfin2]
  rw [hbm]
  -- Move row j of matId (n+1) to top by j.val adjacent swaps
  suffices ∀ (k : Nat) (hk : k < n + 1) (A : Fin (n + 1) → Fin (n + 1) → Int),
      F (moveRowToTop A ⟨k, hk⟩) = signInt k * F A from
    this j.val j.isLt (matId (n + 1))
  intro k
  induction k with
  | zero =>
    intro hk A
    have heq : moveRowToTop A ⟨0, hk⟩ = A := by
      funext i c; unfold moveRowToTop
      by_cases hi : i.val = 0
      · have hi0 : i = ⟨0, hk⟩ := Fin.ext hi
        simp [hi0]
      · simp only [hi, ↓reduceDIte]
        have hs : skipIdx (⟨0, hk⟩ : Fin (n + 1)) ⟨i.val - 1, by omega⟩ = i := by
          apply Fin.ext; unfold skipIdx; simp; omega
        rw [hs]
    rw [heq]; simp [signInt]
  | succ k ih =>
    intro hk A
    let r0 : Fin (n + 1) := ⟨k, by omega⟩
    let r1 : Fin (n + 1) := ⟨k + 1, hk⟩
    have hne : r0 ≠ r1 := by intro h; have := congrArg Fin.val h; simp [r0, r1] at this
    have hswap : moveRowToTop A r1 = moveRowToTop (swapRows A r0 r1) r0 := by
      funext i c; unfold moveRowToTop swapRows
      by_cases hi : i.val = 0
      · simp [hi, r0, r1]
      · simp only [hi, ↓reduceDIte]
        unfold skipIdx
        by_cases hlt : i.val - 1 < k
        · have hlt0 : i.val - 1 < r0.val := hlt
          have hlt1 : i.val - 1 < r1.val := by simp [r1]; omega
          simp only [hlt0, hlt1, ↓reduceDIte]
          have hne0 : (⟨i.val - 1, by omega⟩ : Fin (n + 1)) ≠ r0 := by intro h; have := congrArg Fin.val h; simp [r0] at this; omega
          have hne1 : (⟨i.val - 1, by omega⟩ : Fin (n + 1)) ≠ r1 := by intro h; have := congrArg Fin.val h; simp [r1] at this; omega
          simp [hne0, hne1]
        · by_cases heq : i.val - 1 = k
          · have hnot0 : ¬ i.val - 1 < r0.val := hlt
            have hlt1 : i.val - 1 < r1.val := by simp [r1]; omega
            simp only [hnot0, hlt1, ↓reduceDIte]
            have heq1 : (⟨i.val - 1 + 1, by omega⟩ : Fin (n + 1)) = r1 := Fin.ext (by simp [r1]; omega)
            simp only [heq1, Ne.symm hne, ↓reduceIte]
            have hidx : (⟨i.val - 1, by omega⟩ : Fin (n + 1)) = r0 := Fin.ext (by simp [r0]; omega)
            rw [hidx]
          · have hnot0 : ¬ i.val - 1 < r0.val := hlt
            have hnot1 : ¬ i.val - 1 < r1.val := by simp [r1]; omega
            simp only [hnot0, hnot1, ↓reduceDIte]
            have hne0 : (⟨i.val - 1 + 1, by omega⟩ : Fin (n + 1)) ≠ r0 := by intro h; have := congrArg Fin.val h; simp [r0] at this; omega
            have hne1 : (⟨i.val - 1 + 1, by omega⟩ : Fin (n + 1)) ≠ r1 := by intro h; have := congrArg Fin.val h; simp [r1] at this; omega
            simp [hne0, hne1]
    rw [hswap, ih (by omega), alt_swap_rows F hadd halt A hne, signInt_succ]
    simp [Int.mul_neg, Int.neg_mul]

/-- Universal characterization of alternating multilinear forms on `M_n(Z)`. -/
private theorem alt_multilinear_unique :
    ∀ {n : Nat} (F : (Fin n → Fin n → Int) → Int),
      (∀ A r u v, F (updateRow A r (fun j => u j + v j)) = F (updateRow A r u) + F (updateRow A r v)) →
      (∀ A r c u, F (updateRow A r (fun j => c * u j)) = c * F (updateRow A r u)) →
      (∀ A {r₁ r₂}, r₁ ≠ r₂ → A r₁ = A r₂ → F A = 0) →
      ∀ M : Fin n → Fin n → Int, F M = matDet n M * F (matId n)
  | 0, F, _, _, _, M => by
    have hM : M = matId 0 := by funext i; exact Fin.elim0 i
    rw [hM]; simp [matDet]
  | n + 1, F, hadd, hsmul, halt, M => by
    rw [row0_expand F hadd hsmul M, matDet_succ_eq, ← finSum_mul_right]
    apply finSum_congr; intro j
    rw [clear_col_below_row0 F hadd hsmul halt M j]
    -- Apply IH to G(N) = F (borderMat j N)
    let G : (Fin n → Fin n → Int) → Int := fun N => F (borderMat j N)
    have hborder_upd : ∀ (N : Fin n → Fin n → Int) (r : Fin n) (w : Fin n → Int),
        borderMat j (updateRow N r w) =
          updateRow (borderMat j N) r.succ
            (fun c => if hcj : c = j then 0
                      else w (if hlt : c.val < j.val then ⟨c.val, by omega⟩ else ⟨c.val - 1, by omega⟩)) := by
      intro N r w; funext i c; unfold borderMat updateRow
      by_cases h0 : i.val = 0
      · have hne : i ≠ r.succ := by intro h; rw [h] at h0; simp at h0
        simp [h0, hne]
      · simp only [h0, ↓reduceDIte]
        by_cases hi : i = r.succ
        · subst hi; simp
        · have hne : (⟨i.val - 1, by omega⟩ : Fin n) ≠ r := by
            intro h; apply hi; apply Fin.ext; simp; have := congrArg Fin.val h; simp at this; omega
          simp [hi, hne]
    have hG_add : ∀ N r u v, G (updateRow N r (fun c => u c + v c)) = G (updateRow N r u) + G (updateRow N r v) := by
      intro N r u v; dsimp only [G]
      rw [hborder_upd, hborder_upd, hborder_upd]
      have hfun : (fun c => if hcj : c = j then (0 : Int)
          else u (if hlt : c.val < j.val then ⟨c.val, by omega⟩ else ⟨c.val - 1, by omega⟩) +
               v (if hlt : c.val < j.val then ⟨c.val, by omega⟩ else ⟨c.val - 1, by omega⟩)) =
          (fun c => (if hcj : c = j then (0 : Int)
            else u (if hlt : c.val < j.val then ⟨c.val, by omega⟩ else ⟨c.val - 1, by omega⟩)) +
            (if hcj : c = j then (0 : Int)
            else v (if hlt : c.val < j.val then ⟨c.val, by omega⟩ else ⟨c.val - 1, by omega⟩))) := by
        funext c; split <;> simp
      rw [hfun, hadd]
    have hG_smul : ∀ N r c u, G (updateRow N r (fun k => c * u k)) = c * G (updateRow N r u) := by
      intro N r c u; dsimp only [G]
      rw [hborder_upd, hborder_upd]
      have hfun : (fun k => if hkj : k = j then (0 : Int)
          else c * u (if hlt : k.val < j.val then ⟨k.val, by omega⟩ else ⟨k.val - 1, by omega⟩)) =
          (fun k => c * (if hkj : k = j then (0 : Int)
            else u (if hlt : k.val < j.val then ⟨k.val, by omega⟩ else ⟨k.val - 1, by omega⟩))) := by
        funext k; split <;> simp
      rw [hfun, hsmul]
    have hG_alt : ∀ N {r₁ r₂ : Fin n}, r₁ ≠ r₂ → N r₁ = N r₂ → G N = 0 := by
      intro N r₁ r₂ hne heq; dsimp only [G]
      apply halt (borderMat j N) (show r₁.succ ≠ r₂.succ by
        intro h; apply hne; apply Fin.ext; have := congrArg Fin.val h; simp at this; exact this)
      funext c; unfold borderMat
      have h1 : r₁.succ.val ≠ 0 := by simp
      have h2 : r₂.succ.val ≠ 0 := by simp
      simp only [h1, h2, ↓reduceDIte]
      by_cases hcj : c = j
      · simp [hcj]
      · simp only [hcj, ↓reduceDIte]
        have hr1 : (⟨r₁.succ.val - 1, by omega⟩ : Fin n) = r₁ := Fin.ext (by simp)
        have hr2 : (⟨r₂.succ.val - 1, by omega⟩ : Fin n) = r₂ := Fin.ext (by simp)
        rw [hr1, hr2]; exact congrFun heq _
    have hIH := alt_multilinear_unique G hG_add hG_smul hG_alt (matMinor M 0 j)
    dsimp only [G] at hIH
    rw [hIH, alt_borderMat_id F hadd halt j]
    rw [← Int.mul_assoc, ← Int.mul_assoc]
    congr 1
    rw [Int.mul_assoc (M 0 j) (matDet n (matMinor M 0 j)) (signInt j.val),
        Int.mul_comm (matDet n (matMinor M 0 j)) (signInt j.val),
        ← Int.mul_assoc (M 0 j) (signInt j.val),
        Int.mul_comm (M 0 j) (signInt j.val)]

/-- Determinant of the identity matrix is `1`. -/
private theorem matDet_id : ∀ n : Nat, matDet n (matId n) = 1
  | 0 => rfl
  | n + 1 => by
    rw [matDet_succ_eq]
    have hterm : ∀ j : Fin (n + 1),
        signInt j.val * matId (n + 1) 0 j * matDet n (matMinor (matId (n + 1)) 0 j) =
          if j = 0 then 1 else 0 := by
      intro j
      by_cases hj : j = 0
      · subst hj
        have hminor : matMinor (matId (n + 1)) 0 0 = matId n := by
          funext a b; unfold matMinor matId
          rw [skipIdx_zero, skipIdx_zero]
          by_cases hab : a = b
          · subst hab; simp
          · have hne : a.succ ≠ b.succ := fun h => hab (Fin.ext (by have := congrArg Fin.val h; simp at this; exact this))
            simp [hab, hne]
        rw [hminor, matDet_id n]
        simp [signInt, matId]
      · have h0 : matId (n + 1) 0 j = 0 := by unfold matId; simp [Ne.symm hj]
        rw [h0]; simp [hj]
    rw [finSum_congr hterm]
    exact finSum_ite_eq (0 : Fin (n + 1)) 1

/-- Multiplicativity of determinant: `det(A * B) = det(A) * det(B)`. -/
private theorem matDet_mul {n : Nat} (A B : Fin n → Fin n → Int) :
    matDet n (matMul A B) = matDet n A * matDet n B := by
  let F : (Fin n → Fin n → Int) → Int := fun M => matDet n (matMul M B)
  have hmul_upd : ∀ M r w, matMul (updateRow M r w) B = updateRow (matMul M B) r (fun k => finSum fun j => w j * B j k) := by
    intro M r w; funext i k; unfold matMul updateRow
    by_cases hi : i = r <;> simp [hi]
  have hF_add : ∀ M r u v, F (updateRow M r (fun j => u j + v j)) = F (updateRow M r u) + F (updateRow M r v) := by
    intro M r u v; dsimp only [F]
    rw [hmul_upd, hmul_upd, hmul_upd]
    have hfun : (fun k => finSum fun j => (u j + v j) * B j k) =
        (fun k => (finSum fun j => u j * B j k) + (finSum fun j => v j * B j k)) := by
      funext k; rw [← finSum_add]; apply finSum_congr; intro j; exact Int.add_mul (u j) (v j) (B j k)
    rw [hfun, matDet_updateRow_add]
  have hF_smul : ∀ M r c u, F (updateRow M r (fun j => c * u j)) = c * F (updateRow M r u) := by
    intro M r c u; dsimp only [F]
    rw [hmul_upd, hmul_upd]
    have hfun : (fun k => finSum fun j => c * u j * B j k) =
        (fun k => c * (finSum fun j => u j * B j k)) := by
      funext k; rw [← finSum_mul_left]; apply finSum_congr; intro j; exact Int.mul_assoc c (u j) (B j k)
    rw [hfun, matDet_updateRow_smul]
  have hF_alt : ∀ M {r₁ r₂ : Fin n}, r₁ ≠ r₂ → M r₁ = M r₂ → F M = 0 := by
    intro M r₁ r₂ hne heq; dsimp only [F]
    apply matDet_eq_zero_of_row_eq _ hne
    funext k; unfold matMul; apply finSum_congr; intro j; rw [congrFun heq j]
  have hres := alt_multilinear_unique F hF_add hF_smul hF_alt A
  dsimp only [F] at hres
  rw [matMul_id_left] at hres
  exact hres

/-- Column-linearity & column-alternating of `matDet` (to prove `matDet (A^T) = matDet A`). -/
private def updateCol {n : Nat} (A : Fin n → Fin n → Int) (c : Fin n) (v : Fin n → Int) :
    Fin n → Fin n → Int :=
  fun i j => if j = c then v i else A i j

private theorem matDet_updateCol_add :
    ∀ {n : Nat} (A : Fin n → Fin n → Int) (c : Fin n) (u v : Fin n → Int),
      matDet n (updateCol A c (fun i => u i + v i)) =
        matDet n (updateCol A c u) + matDet n (updateCol A c v)
  | 0, _, c, _, _ => Fin.elim0 c
  | n + 1, A, c, u, v => by
    rw [matDet_succ_eq, matDet_succ_eq, matDet_succ_eq, ← finSum_add]
    apply finSum_congr; intro j
    by_cases hjc : j = c
    · subst hjc
      have hminor : ∀ w, matMinor (updateCol A j w) 0 j = matMinor A 0 j := fun w => by
        funext a b; unfold matMinor updateCol; simp [skipIdx_ne j b]
      rw [hminor, hminor, hminor]
      simp only [updateCol, ↓reduceIte]
      rw [Int.mul_add, Int.add_mul]
    · have hrow0 : ∀ w, updateCol A c w 0 j = A 0 j := fun w => by
        unfold updateCol; simp [hjc]
      let c' : Fin n := if hlt : c.val < j.val then ⟨c.val, by omega⟩ else ⟨c.val - 1, by omega⟩
      have hskipc : skipIdx j c' = c := by
        apply Fin.ext; unfold skipIdx c'
        by_cases hlt : c.val < j.val
        · simp [hlt]
        · have hgt : j.val < c.val := by
            have hv : j.val ≠ c.val := fun h => hjc (Fin.ext h)
            omega
          have hnot : ¬ c.val - 1 < j.val := by omega
          simp [hlt, hnot]; omega
      have hminor : ∀ w, matMinor (updateCol A c w) 0 j =
          updateCol (matMinor A 0 j) c' (fun a => w a.succ) := fun w => by
        funext a b; unfold matMinor updateCol
        dsimp only
        rw [skipIdx_zero]
        by_cases hb : b = c'
        · subst hb; simp [hskipc]
        · have hne : skipIdx j b ≠ c := by
            intro h; apply hb; exact skipIdx_inj j (h.trans hskipc.symm)
          simp [hb, hne]
      rw [hrow0, hrow0, hrow0, hminor, hminor, hminor]
      rw [matDet_updateCol_add (matMinor A 0 j) c' (fun a => u a.succ) (fun a => v a.succ)]
      rw [Int.mul_add]

private theorem matDet_updateCol_smul :
    ∀ {n : Nat} (A : Fin n → Fin n → Int) (c : Fin n) (s : Int) (u : Fin n → Int),
      matDet n (updateCol A c (fun i => s * u i)) = s * matDet n (updateCol A c u)
  | 0, _, c, _, _ => Fin.elim0 c
  | n + 1, A, c, s, u => by
    rw [matDet_succ_eq, matDet_succ_eq, ← finSum_mul_left]
    apply finSum_congr; intro j
    by_cases hjc : j = c
    · subst hjc
      have hminor : ∀ w, matMinor (updateCol A j w) 0 j = matMinor A 0 j := fun w => by
        funext a b; unfold matMinor updateCol; simp [skipIdx_ne j b]
      rw [hminor, hminor]
      simp only [updateCol, ↓reduceIte]
      rw [← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc]
      congr 1; congr 1
      rw [Int.mul_comm (signInt j.val) s]
    · have hrow0 : ∀ w, updateCol A c w 0 j = A 0 j := fun w => by
        unfold updateCol; simp [hjc]
      let c' : Fin n := if hlt : c.val < j.val then ⟨c.val, by omega⟩ else ⟨c.val - 1, by omega⟩
      have hskipc : skipIdx j c' = c := by
        apply Fin.ext; unfold skipIdx c'
        by_cases hlt : c.val < j.val
        · simp [hlt]
        · have hgt : j.val < c.val := by
            have hv : j.val ≠ c.val := fun h => hjc (Fin.ext h)
            omega
          have hnot : ¬ c.val - 1 < j.val := by omega
          simp [hlt, hnot]; omega
      have hminor : ∀ w, matMinor (updateCol A c w) 0 j =
          updateCol (matMinor A 0 j) c' (fun a => w a.succ) := fun w => by
        funext a b; unfold matMinor updateCol
        dsimp only
        rw [skipIdx_zero]
        by_cases hb : b = c'
        · subst hb; simp [hskipc]
        · have hne : skipIdx j b ≠ c := by
            intro h; apply hb; exact skipIdx_inj j (h.trans hskipc.symm)
          simp [hb, hne]
      rw [hrow0, hrow0, hminor, hminor]
      rw [matDet_updateCol_smul (matMinor A 0 j) c' s (fun a => u a.succ)]
      rw [← Int.mul_assoc, Int.mul_comm (signInt j.val * A 0 j) s, Int.mul_assoc]

/-- If two distinct columns `c₁ ≠ c₂` of `A` are equal, then `matDet n A = 0`. -/
private theorem matDet_eq_zero_of_col_eq :
    ∀ {n : Nat} (A : Fin n → Fin n → Int) {c₁ c₂ : Fin n},
      c₁ ≠ c₂ → (∀ i : Fin n, A i c₁ = A i c₂) → matDet n A = 0
  | 0, _, c₁, _, _, _ => Fin.elim0 c₁
  | 1, _, c₁, c₂, hne, _ => by exfalso; apply hne; apply Fin.ext; omega
  | n + 2, A, c₁, c₂, hne, heq => by
    -- By symmetry assume c₁.val < c₂.val
    suffices ∀ (A : Fin (n + 2) → Fin (n + 2) → Int) (c₁ c₂ : Fin (n + 2)),
        c₁.val < c₂.val → (∀ i, A i c₁ = A i c₂) → matDet (n + 2) A = 0 by
      by_cases hlt : c₁.val < c₂.val
      · exact this A c₁ c₂ hlt heq
      · have hgt : c₂.val < c₁.val := by
          have hv : c₁.val ≠ c₂.val := fun h => hne (Fin.ext h)
          omega
        exact this A c₂ c₁ hgt (fun i => (heq i).symm)
    intro A c₁ c₂ hlt heq
    rw [matDet_succ_eq]
    -- Every term j ∉ {c₁, c₂} has equal columns in its minor (det = 0 by IH)!
    -- The two terms j = c₁ and j = c₂ have identical minors up to (c₂ - c₁ - 1) column shifts,
    -- which cancels their signs! Even simpler: split sum at c₁, then at c₂!
    have hother : ∀ j : Fin (n + 2), j ≠ c₁ → j ≠ c₂ →
        matDet (n + 1) (matMinor A 0 j) = 0 := by
      intro j h1 h2
      let d₁ : Fin (n + 1) := if h : c₁.val < j.val then ⟨c₁.val, by omega⟩ else ⟨c₁.val - 1, by omega⟩
      let d₂ : Fin (n + 1) := if h : c₂.val < j.val then ⟨c₂.val, by omega⟩ else ⟨c₂.val - 1, by omega⟩
      have hd1 : skipIdx j d₁ = c₁ := by
        apply Fin.ext; unfold skipIdx d₁
        by_cases h : c₁.val < j.val
        · simp [h]
        · have hv : j.val ≠ c₁.val := fun e => h1 (Fin.ext e)
          have hnot : ¬ c₁.val - 1 < j.val := by omega
          simp [h, hnot]; omega
      have hd2 : skipIdx j d₂ = c₂ := by
        apply Fin.ext; unfold skipIdx d₂
        by_cases h : c₂.val < j.val
        · simp [h]
        · have hv : j.val ≠ c₂.val := fun e => h2 (Fin.ext e)
          have hnot : ¬ c₂.val - 1 < j.val := by omega
          simp [h, hnot]; omega
      have hdne : d₁ ≠ d₂ := by
        intro h; apply (show c₁ ≠ c₂ from fun e => Nat.lt_irrefl _ (e ▸ hlt))
        rw [← hd1, ← hd2, h]
      exact matDet_eq_zero_of_col_eq (matMinor A 0 j) hdne (fun i => by
        unfold matMinor; rw [hd1, hd2]; exact heq (skipIdx 0 i))
    -- Now reduce the sum to just the two terms j = c₁ and j = c₂!
    have hsum2 : finSum (fun j : Fin (n + 2) => signInt j.val * A 0 j * matDet (n + 1) (matMinor A 0 j)) =
        signInt c₁.val * A 0 c₁ * matDet (n + 1) (matMinor A 0 c₁) +
        signInt c₂.val * A 0 c₂ * matDet (n + 1) (matMinor A 0 c₂) := by
      rw [finSum_split_at c₁]
      congr 1
      let c₂' : Fin (n + 1) := ⟨c₂.val - 1, by omega⟩
      have hsc2 : skipIdx c₁ c₂' = c₂ := by
        apply Fin.ext; unfold skipIdx c₂'
        have hnot : ¬ c₂.val - 1 < c₁.val := by omega
        simp [hnot]; omega
      rw [finSum_split_at c₂', hsc2]
      have hrest : finSum (fun i : Fin n =>
          signInt (skipIdx c₁ (skipIdx c₂' i)).val * A 0 (skipIdx c₁ (skipIdx c₂' i)) *
            matDet (n + 1) (matMinor A 0 (skipIdx c₁ (skipIdx c₂' i)))) = 0 := by
        rw [finSum_congr (fun i => by
          have hne1 : skipIdx c₁ (skipIdx c₂' i) ≠ c₁ := skipIdx_ne c₁ _
          have hne2 : skipIdx c₁ (skipIdx c₂' i) ≠ c₂ := by
            rw [← hsc2]; intro h; exact skipIdx_ne c₂' i (skipIdx_inj c₁ h)
          rw [hother _ hne1 hne2, Int.mul_zero])]
        exact finSum_zero
      rw [hrest, Int.add_zero]
    rw [hsum2, heq 0]
    -- Show matDet (matMinor A 0 c₁) = (-1)^(c₂ - c₁ - 1) * matDet (matMinor A 0 c₂)!
    -- Actually, notice that matMinor A 0 c₁ is obtained from matMinor A 0 c₂ by moving column c₁
    -- to position c₂ - 1! Even simpler: let's prove by induction on (c₂.val - c₁.val) using
    -- column-swapping from matDet_updateCol_add + IH!
    -- Wait: in matMinor A 0 c₁ and matMinor A 0 c₂, since col c₁ = col c₂ in A:
    --   col k of (matMinor A 0 c₁) = col k of A for k < c₁, col (k+1) of A for k ≥ c₁
    --   col k of (matMinor A 0 c₂) = col k of A for k < c₂, col (k+1) of A for k ≥ c₂
    -- Notice that if c₂ = c₁ + 1, they are LITERALLY EQUAL!!
    -- And for general c₁ < c₂, let M₁ = matMinor A 0 c₁, M₂ = matMinor A 0 c₂.
    -- In M₁, col (c₂ - 1) is col c₂ of A = col c₁ of A; in M₂, col c₁ is col c₁ of A!
    -- All columns outside [c₁, c₂ - 1] match, and columns in [c₁, c₂ - 1] are cyclically shifted by 1!
    -- Each adjacent column swap of an (n+1)x(n+1) matrix negates matDet (proved via matDet_updateCol_add + IH)!
    have hcol_swap : ∀ (B : Fin (n + 1) → Fin (n + 1) → Int) (p q : Fin (n + 1)), p ≠ q →
        matDet (n + 1) (fun i j => if j = p then B i q else if j = q then B i p else B i j) =
          -matDet (n + 1) B := by
      intro B p q hpq
      let u := fun i => B i p
      let v := fun i => B i q
      let M := updateCol (updateCol B p (fun i => u i + v i)) q (fun i => u i + v i)
      have hM0 : matDet (n + 1) M = 0 :=
        matDet_eq_zero_of_col_eq M hpq (fun i => by simp [M, updateCol, hpq])
      have hcomm : ∀ w₁ w₂,
          updateCol (updateCol B p w₁) q w₂ = updateCol (updateCol B q w₂) p w₁ := fun w₁ w₂ => by
        funext i j; unfold updateCol
        by_cases hjq : j = q <;> by_cases hjp : j = p
        · exfalso; exact hpq (hjp.symm.trans hjq)
        · subst hjq; simp [Ne.symm hpq]
        · subst hjp; simp [hpq]
        · simp [hjq, hjp]
      have hexp : matDet (n + 1) M =
          matDet (n + 1) (updateCol (updateCol B p u) q u) +
          matDet (n + 1) (updateCol (updateCol B p u) q v) +
          matDet (n + 1) (updateCol (updateCol B p v) q u) +
          matDet (n + 1) (updateCol (updateCol B p v) q v) := by
        dsimp only [M]
        rw [matDet_updateCol_add, hcomm _ u, hcomm _ v, matDet_updateCol_add, matDet_updateCol_add,
            ← hcomm u u, ← hcomm v u, ← hcomm u v, ← hcomm v v]
        omega
      have huu : matDet (n + 1) (updateCol (updateCol B p u) q u) = 0 :=
        matDet_eq_zero_of_col_eq _ hpq (fun i => by simp [updateCol, hpq])
      have hvv : matDet (n + 1) (updateCol (updateCol B p v) q v) = 0 :=
        matDet_eq_zero_of_col_eq _ hpq (fun i => by simp [updateCol, hpq])
      have huv : updateCol (updateCol B p u) q v = B := by
        funext i j; unfold updateCol
        by_cases hjq : j = q
        · subst hjq; simp [v]
        · by_cases hjp : j = p
          · subst hjp; simp [u, hjq]
          · simp [hjp, hjq]
      have hvu : updateCol (updateCol B p v) q u =
          (fun i j => if j = p then B i q else if j = q then B i p else B i j) := by
        funext i j; unfold updateCol
        by_cases hjq : j = q
        · subst hjq; simp [u, Ne.symm hpq]
        · by_cases hjp : j = p
          · subst hjp; simp [v, hjq]
          · simp [hjp, hjq]
      rw [huu, hvv, huv, hvu] at hexp
      omega
    -- Cycle column c₁ rightwards to c₂ - 1 in M₂ = matMinor A 0 c₂ to obtain M₁ = matMinor A 0 c₁!
    have hcycle : ∀ (d : Nat) (B : Fin (n + 1) → Fin (n + 1) → Int) (a : Nat) (ha : a + d < n + 1),
        matDet (n + 1) (fun i j =>
          if h1 : a ≤ j.val ∧ j.val < a + d then B i ⟨j.val + 1, by omega⟩
          else if j.val = a + d then B i ⟨a, by omega⟩
          else B i j) = signInt d * matDet (n + 1) B := by
      intro d
      induction d with
      | zero =>
        intro B a ha
        have heqB : (fun i (j : Fin (n + 1)) =>
            if h1 : a ≤ j.val ∧ j.val < a + 0 then B i ⟨j.val + 1, by omega⟩
            else if j.val = a + 0 then B i ⟨a, by omega⟩
            else B i j) = B := by
          funext i j
          have hnot : ¬ (a ≤ j.val ∧ j.val < a + 0) := by omega
          simp only [hnot, ↓reduceDIte]
          by_cases hja : j.val = a
          · simp only [Nat.add_zero, hja, ↓reduceIte]
            have hjfin : (⟨a, ha⟩ : Fin (n + 1)) = j := Fin.ext hja.symm
            rw [hjfin]
          · simp [hja]
        rw [heqB]; simp [signInt]
      | succ d ihd =>
        intro B a ha
        let p : Fin (n + 1) := ⟨a + d, by omega⟩
        let q : Fin (n + 1) := ⟨a + d + 1, by omega⟩
        have hpq : p ≠ q := by intro h; have := congrArg Fin.val h; simp [p, q] at this
        let B1 : Fin (n + 1) → Fin (n + 1) → Int := fun i j =>
          if h1 : a ≤ j.val ∧ j.val < a + d then B i ⟨j.val + 1, by omega⟩
          else if j.val = a + d then B i ⟨a, by omega⟩
          else B i j
        have hstep : (fun i (j : Fin (n + 1)) =>
            if h1 : a ≤ j.val ∧ j.val < a + (d + 1) then B i ⟨j.val + 1, by omega⟩
            else if j.val = a + (d + 1) then B i ⟨a, by omega⟩
            else B i j) =
            (fun i j => if j = p then B1 i q else if j = q then B1 i p else B1 i j) := by
          funext i j
          by_cases hjp : j = p
          · subst hjp
            have h1 : a ≤ p.val ∧ p.val < a + (d + 1) := by dsimp [p]; omega
            simp only [h1, ↓reduceIte]
            unfold B1
            have hq1 : ¬ (a ≤ q.val ∧ q.val < a + d) := by dsimp [q]; omega
            have hq2 : q.val ≠ a + d := by dsimp [q]; omega
            simp only [hq1, hq2, ↓reduceDIte, ↓reduceIte]
            rfl
          · by_cases hjq : j = q
            · subst hjq
              have h1 : ¬ (a ≤ q.val ∧ q.val < a + (d + 1)) := by dsimp [q]; omega
              have h2 : q.val = a + (d + 1) := by dsimp [q]; omega
              simp only [h2, ↓reduceIte, Ne.symm hpq]
              unfold B1
              have hq_not : ¬ (a ≤ a + (d + 1) ∧ a + (d + 1) < a + (d + 1)) := by omega
              have hp_not : ¬ (a ≤ a + d ∧ a + d < a + d) := by omega
              have hp2 : p.val = a + d := rfl
              simp only [hp2, hq_not, hp_not, ↓reduceDIte, ↓reduceIte]
            · simp only [hjp, hjq, ↓reduceIte]
              unfold B1
              have hnep : j.val ≠ a + d := fun hv => hjp (Fin.ext (by dsimp [p]; omega))
              have hneq : j.val ≠ a + (d + 1) := fun hv => hjq (Fin.ext (by dsimp [q]; omega))
              have hiff : (a ≤ j.val ∧ j.val < a + (d + 1)) ↔ (a ≤ j.val ∧ j.val < a + d) := by omega
              by_cases h1 : a ≤ j.val ∧ j.val < a + d
              · have h1' : a ≤ j.val ∧ j.val < a + (d + 1) := hiff.mpr h1
                simp [h1, h1']
              · have h1' : ¬ (a ≤ j.val ∧ j.val < a + (d + 1)) := fun h => h1 (hiff.mp h)
                simp [h1, h1', hnep, hneq]
        rw [hstep, hcol_swap B1 p q hpq, ihd B a (by omega), signInt_succ]
        simp [Int.neg_mul]
    -- Relate matMinor A 0 c₁ to the cyclic shift of matMinor A 0 c₂
    let d := c₂.val - c₁.val - 1
    have hd : c₁.val + d < n + 1 := by omega
    have hm_eq : matMinor A 0 c₁ = (fun i j =>
        if h1 : c₁.val ≤ j.val ∧ j.val < c₁.val + d then matMinor A 0 c₂ i ⟨j.val + 1, by omega⟩
        else if j.val = c₁.val + d then matMinor A 0 c₂ i ⟨c₁.val, by omega⟩
        else matMinor A 0 c₂ i j) := by
      funext i j; unfold matMinor skipIdx
      by_cases h1 : c₁.val ≤ j.val ∧ j.val < c₁.val + d
      · have hnot1 : ¬ j.val < c₁.val := by omega
        have hlt2 : j.val + 1 < c₂.val := by omega
        simp [h1, hnot1, hlt2]
      · by_cases h2 : j.val = c₁.val + d
        · have hnot1 : ¬ j.val < c₁.val := by omega
          have hlt2 : c₁.val < c₂.val := hlt
          have hidx1 : (⟨c₁.val, by omega⟩ : Fin (n + 2)) = c₁ := Fin.ext rfl
          simp only [h2, ↓reduceIte]
          have h1' : ¬ (c₁.val ≤ c₁.val + d ∧ c₁.val + d < c₁.val + d) := by omega
          have hnot1' : ¬ c₁.val + d < c₁.val := by omega
          simp only [h1', hnot1', hlt2, ↓reduceDIte]
          have hidx' : (⟨c₁.val + d + 1, by omega⟩ : Fin (n + 2)) = c₂ := Fin.ext (by dsimp [d]; omega)
          rw [hidx', hidx1, heq]
        · simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
          by_cases hlt1 : j.val < c₁.val
          · have hlt2 : j.val < c₂.val := by omega
            simp [hlt1, hlt2]
          · have hnot2 : ¬ j.val < c₂.val := by omega
            simp [hlt1, hnot2]
    rw [hm_eq, hcycle d (matMinor A 0 c₂) c₁.val hd]
    have hsign : signInt c₁.val * signInt d = -signInt c₂.val := by
      unfold signInt
      by_cases h1 : c₁.val % 2 = 0 <;> by_cases h2 : c₂.val % 2 = 0 <;>
        simp [h1, h2, d] <;> omega
    have hrearr : signInt c₁.val * A 0 c₂ * (signInt d * matDet (n + 1) (matMinor A 0 c₂)) =
        (signInt c₁.val * signInt d) * A 0 c₂ * matDet (n + 1) (matMinor A 0 c₂) := by
      rw [← Int.mul_assoc]
      congr 1
      rw [Int.mul_assoc (signInt c₁.val) (A 0 c₂) (signInt d),
          Int.mul_comm (A 0 c₂) (signInt d), ← Int.mul_assoc]
    rw [hrearr, hsign]
    simp only [Int.neg_mul]
    omega

/-- Transpose invariance of determinant: `det(A^T) = det(A)`. -/
private theorem matDet_transpose {n : Nat} (A : Fin n → Fin n → Int) :
    matDet n (matTranspose A) = matDet n A := by
  let F : (Fin n → Fin n → Int) → Int := fun M => matDet n (matTranspose M)
  have htr_upd : ∀ (M : Fin n → Fin n → Int) (r : Fin n) (w : Fin n → Int),
      matTranspose (updateRow M r w) = updateCol (matTranspose M) r w := by
    intro M r w; funext i j; unfold matTranspose updateRow updateCol
    by_cases hj : j = r <;> simp [hj]
  have hF_add : ∀ M r u v, F (updateRow M r (fun j => u j + v j)) = F (updateRow M r u) + F (updateRow M r v) := by
    intro M r u v; dsimp only [F]; rw [htr_upd, htr_upd, htr_upd, matDet_updateCol_add]
  have hF_smul : ∀ M r c u, F (updateRow M r (fun j => c * u j)) = c * F (updateRow M r u) := by
    intro M r c u; dsimp only [F]; rw [htr_upd, htr_upd, matDet_updateCol_smul]
  have hF_alt : ∀ M {r₁ r₂ : Fin n}, r₁ ≠ r₂ → M r₁ = M r₂ → F M = 0 := by
    intro M r₁ r₂ hne heq; dsimp only [F]
    exact matDet_eq_zero_of_col_eq (matTranspose M) hne (fun i => congrFun heq i)
  have hres := alt_multilinear_unique F hF_add hF_smul hF_alt A
  dsimp only [F] at hres
  have hid : matTranspose (matId n) = matId n := by
    funext i j; unfold matTranspose matId; simp [eq_comm]
  rw [hid, matDet_id, Int.mul_one] at hres
  exact hres

/-- Left adjugate identity: `(adj A * A) i j = if i = j then det A else 0`. -/
private theorem matMul_adj_left (n : Nat) (A : Fin n → Fin n → Int) (i j : Fin n) :
    matMul (matAdj n A) A i j = if i = j then matDet n A else 0 := by
  have hadj_tr : matTranspose (matAdj n (matTranspose A)) = matAdj n A := by
    match n with
    | 0 => funext a; exact Fin.elim0 a
    | m + 1 =>
      funext a b
      change signInt (a.val + b.val) * matDet m (matMinor (matTranspose A) a b) =
        signInt (b.val + a.val) * matDet m (matMinor A b a)
      have hminor_tr : matMinor (matTranspose A) a b = matTranspose (matMinor A b a) := rfl
      rw [hminor_tr, matDet_transpose]
      have hadd : a.val + b.val = b.val + a.val := Nat.add_comm _ _
      rw [hadd]
  have h := matMul_adj_right n (matTranspose A) j i
  have htr : matMul (matTranspose A) (matAdj n (matTranspose A)) j i =
      matMul (matAdj n A) A i j := by
    calc matMul (matTranspose A) (matAdj n (matTranspose A)) j i
        = matMul (matTranspose A) (matTranspose (matAdj n A)) j i := by
          rw [← hadj_tr]; rfl
      _ = matTranspose (matMul (matAdj n A) A) j i := by
          rw [matTranspose_mul]
      _ = matMul (matAdj n A) A i j := rfl
  rw [htr, matDet_transpose] at h
  by_cases hij : i = j
  · subst hij; simpa using h
  · have hji : j ≠ i := Ne.symm hij
    simpa [hij, hji] using h

/-! ## Section 3: Part 1 — Discriminant Functoriality, Isomorphism Invariance & Content Scaling -/

private def leftMulMat {n : Nat} (R : RankRing n) (x : Fin n → Int) : Fin n → Fin n → Int :=
  fun k j => ringMul R x (stdBasis j) k

private theorem ringMul_stdBasis_right {n : Nat} (R : RankRing n) (x : Fin n → Int) (j k : Fin n) :
    ringMul R x (stdBasis j) k = finSum fun i => x i * R.c i j k := by
  unfold ringMul stdBasis
  apply finSum_congr; intro i
  rw [finSum_congr (g := fun l => if l = j then x i * R.c i j k else 0) (fun l => by
    by_cases h : l = j
    · subst h; simp
    · simp [h])]
  exact finSum_ite_eq j (x i * R.c i j k)

private theorem ringMul_stdBasis_both {n : Nat} (R : RankRing n) (i j k : Fin n) :
    ringMul R (stdBasis i) (stdBasis j) k = R.c i j k := by
  rw [ringMul_stdBasis_right]
  unfold stdBasis
  rw [finSum_congr (g := fun l => if l = i then R.c i j k else 0) (fun l => by
    by_cases h : l = i
    · subst h; simp
    · simp [h])]
  exact finSum_ite_eq i (R.c i j k)

private theorem ringMul_linear_right {n : Nat} (R : RankRing n) (x y : Fin n → Int) :
    ringMul R x y = matVec (leftMulMat R x) y := by
  funext k
  unfold matVec leftMulMat
  calc ringMul R x y k
      = finSum fun i => finSum fun j => x i * y j * R.c i j k := rfl
    _ = finSum fun j => finSum fun i => x i * y j * R.c i j k := finSum_comm _
    _ = finSum fun j => ringMul R x (stdBasis j) k * y j := by
        apply finSum_congr; intro j
        rw [ringMul_stdBasis_right, ← finSum_mul_right]
        apply finSum_congr; intro i
        rw [Int.mul_assoc (x i) (y j) (R.c i j k), Int.mul_comm (y j) (R.c i j k), ← Int.mul_assoc]

private theorem ringTrace_eq_matTrace {n : Nat} (R : RankRing n) (x : Fin n → Int) :
    ringTrace R x = matTrace (leftMulMat R x) := rfl

private theorem ringTrace_linear_comb {n : Nat} (R : RankRing n) (x : Fin n → Int) :
    ringTrace R x = finSum fun i => x i * ringTrace R (stdBasis i) := by
  unfold ringTrace
  calc (finSum fun j => ringMul R x (stdBasis j) j)
      = finSum fun j => finSum fun i => x i * R.c i j j := by
        apply finSum_congr; intro j; exact ringMul_stdBasis_right R x j j
    _ = finSum fun i => finSum fun j => x i * R.c i j j := finSum_comm _
    _ = finSum fun i => x i * finSum fun j => ringMul R (stdBasis i) (stdBasis j) j := by
        apply finSum_congr; intro i
        rw [← finSum_mul_left]
        apply finSum_congr; intro j
        rw [ringMul_stdBasis_both]

private theorem ringMul_bilin {n : Nat} (R : RankRing n) (x y : Fin n → Int) :
    ringTrace R (ringMul R x y) =
      finSum fun i => finSum fun j => x i * y j * gramMatrix R i j := by
  rw [ringTrace_linear_comb]
  unfold ringMul gramMatrix
  calc (finSum fun k => (finSum fun i => finSum fun j => x i * y j * R.c i j k) * ringTrace R (stdBasis k))
      = finSum fun k => finSum fun i => finSum fun j => x i * y j * R.c i j k * ringTrace R (stdBasis k) := by
        apply finSum_congr; intro k
        rw [← finSum_mul_right]
        apply finSum_congr; intro i
        rw [← finSum_mul_right]
    _ = finSum fun i => finSum fun k => finSum fun j => x i * y j * R.c i j k * ringTrace R (stdBasis k) :=
        finSum_comm _
    _ = finSum fun i => finSum fun j => finSum fun k => x i * y j * R.c i j k * ringTrace R (stdBasis k) := by
        apply finSum_congr; intro i; exact finSum_comm _
    _ = finSum fun i => finSum fun j => x i * y j * ringTrace R (ringMul R (stdBasis i) (stdBasis j)) := by
        apply finSum_congr; intro i
        apply finSum_congr; intro j
        rw [ringTrace_linear_comb R (ringMul R (stdBasis i) (stdBasis j)), ← finSum_mul_left]
        apply finSum_congr; intro k
        rw [ringMul_stdBasis_both, Int.mul_assoc]

/-- Trace invariance along any injective rank-`n` ring embedding (pure integer adjugate proof). -/
private theorem ringEmbedding_trace {n : Nat} {R₁ R₂ : RankRing n} (e : RingEmbedding R₁ R₂)
    (x : Fin n → Int) : ringTrace R₁ x = ringTrace R₂ (matVec e.mat x) := by
  have hconj : matMul e.mat (leftMulMat R₁ x) = matMul (leftMulMat R₂ (matVec e.mat x)) e.mat := by
    funext i j
    have hmul := congrFun (e.map_mul x (stdBasis j)) i
    rw [ringMul_linear_right R₂ (matVec e.mat x) (matVec e.mat (stdBasis j))] at hmul
    rw [← matVec_mul] at hmul
    have h1 : matVec e.mat (ringMul R₁ x (stdBasis j)) i = matMul e.mat (leftMulMat R₁ x) i j := rfl
    have h2 : matVec (matMul (leftMulMat R₂ (matVec e.mat x)) e.mat) (stdBasis j) i =
        matMul (leftMulMat R₂ (matVec e.mat x)) e.mat i j := by
      rw [matVec_stdBasis]
    rw [← h1, ← h2]
    exact hmul
  have htr : matDet n e.mat * ringTrace R₁ x = matDet n e.mat * ringTrace R₂ (matVec e.mat x) := by
    have hL : matTrace (matMul (matMul e.mat (leftMulMat R₁ x)) (matAdj n e.mat)) =
        matDet n e.mat * ringTrace R₁ x := by
      rw [matTrace_mul_comm, ← matMul_assoc, ringTrace_eq_matTrace]
      unfold matTrace
      rw [← finSum_mul_left]
      apply finSum_congr; intro i
      change finSum (fun j => matMul (matAdj n e.mat) e.mat i j * leftMulMat R₁ x j i) = _
      rw [finSum_congr (g := fun j => if i = j then matDet n e.mat * leftMulMat R₁ x i i else 0) (fun j => by
        rw [matMul_adj_left]
        by_cases h : i = j
        · subst h; simp
        · simp [h])]
      exact finSum_ite_eq' i _
    have hR : matTrace (matMul (matMul (leftMulMat R₂ (matVec e.mat x)) e.mat) (matAdj n e.mat)) =
        matDet n e.mat * ringTrace R₂ (matVec e.mat x) := by
      rw [matMul_assoc, ringTrace_eq_matTrace]
      unfold matTrace
      rw [← finSum_mul_left]
      apply finSum_congr; intro i
      change finSum (fun j => leftMulMat R₂ (matVec e.mat x) i j * matMul e.mat (matAdj n e.mat) j i) = _
      rw [finSum_congr (g := fun j => if j = i then leftMulMat R₂ (matVec e.mat x) i i * matDet n e.mat else 0) (fun j => by
        rw [matMul_adj_right]
        by_cases h : j = i
        · subst h; simp
        · simp [h])]
      rw [finSum_ite_eq i, Int.mul_comm]
    rw [← hL, ← hR, hconj]
  exact Int.eq_of_mul_eq_mul_left e.det_ne_zero htr

/-- Part 1a: Discriminant functoriality `Disc(R_1) = (det M)^2 * Disc(R_2)`. -/
private theorem part1_disc_embedding (n : Nat) (R₁ R₂ : RankRing n) (e : RingEmbedding R₁ R₂) :
    ringDisc R₁ = matDet n e.mat * matDet n e.mat * ringDisc R₂ := by
  have hgram : gramMatrix R₁ = matMul (matTranspose e.mat) (matMul (gramMatrix R₂) e.mat) := by
    funext i j
    unfold gramMatrix
    rw [ringEmbedding_trace e, e.map_mul, ringMul_bilin]
    rw [matVec_stdBasis, matVec_stdBasis]
    unfold matMul matTranspose
    apply finSum_congr; intro p
    rw [← finSum_mul_left]
    apply finSum_congr; intro q
    unfold gramMatrix; grind
  unfold ringDisc
  rw [hgram, matDet_mul, matDet_mul, matDet_transpose]; grind

/-- Part 1b: Isomorphism invariance of discriminant. -/
private theorem part1_disc_iso (n : Nat) (R₁ R₂ : RankRing n) (e : RingEmbedding R₁ R₂)
    (hunit : matDet n e.mat = 1 ∨ matDet n e.mat = -1) : ringDisc R₁ = ringDisc R₂ := by
  rw [part1_disc_embedding n R₁ R₂ e]
  rcases hunit with h | h <;> rw [h] <;> simp

/-- Diagonal matrix `diag(1, k, ..., k)` of size `(n + 1) x (n + 1)`. -/
private def contentMat (n : Nat) (k : Int) : Fin (n + 1) → Fin (n + 1) → Int :=
  fun i j => if i = j then (if i.val = 0 then 1 else k) else 0

private theorem matDet_diag :
    ∀ (n : Nat) (d : Fin n → Int),
      matDet n (fun i j => if i = j then d i else 0) =
        match n with
        | 0 => 1
        | m + 1 => d 0 * matDet m (fun i j => if i = j then d i.succ else 0)
  | 0, _ => rfl
  | m + 1, d => by
    rw [matDet_succ_eq]
    have hterm : ∀ j : Fin (m + 1),
        signInt j.val * (if (0 : Fin (m + 1)) = j then d 0 else 0) *
          matDet m (matMinor (fun i j => if i = j then d i else 0) 0 j) =
          if j = 0 then d 0 * matDet m (fun i j => if i = j then d i.succ else 0) else 0 := by
      intro j
      by_cases hj : j = 0
      · subst hj
        have hminor : matMinor (fun i j => if i = j then d i else 0) 0 0 =
            (fun i j => if i = j then d i.succ else 0) := by
          funext a b; unfold matMinor
          rw [skipIdx_zero, skipIdx_zero]
          by_cases hab : a = b
          · subst hab; simp
          · have hne : a.succ ≠ b.succ := fun h => hab (Fin.ext (by have := congrArg Fin.val h; simp at this; exact this))
            simp [hab, hne]
        rw [hminor]
        simp [signInt]
      · simp [hj, Ne.symm hj]
    rw [finSum_congr hterm]
    exact finSum_ite_eq (0 : Fin (m + 1)) _

private theorem matDet_const_diag :
    ∀ (m : Nat) (k : Int), matDet m (fun i j => if i = j then k else 0) = k ^ m
  | 0, _ => by simp [matDet]
  | m + 1, k => by
    have h := matDet_diag (m + 1) (fun _ => k)
    dsimp only at h
    rw [h, matDet_const_diag m k, Int.pow_succ, Int.mul_comm]

private theorem matDet_contentMat (n : Nat) (k : Int) : matDet (n + 1) (contentMat n k) = k ^ n := by
  have heq : contentMat n k = fun i j => if i = j then (if i.val = 0 then 1 else k) else 0 := rfl
  rw [heq, matDet_diag (n + 1)]
  simp only [Fin.val_zero, ↓reduceIte, Int.one_mul]
  have hsucc : (fun i j : Fin n => if i = j then (if i.succ.val = 0 then 1 else k) else 0) =
      (fun i j : Fin n => if i = j then k else 0) := by
    funext i j; simp
  rw [hsucc, matDet_const_diag]

/-- Helper: in a rank-`(n+1)` ring with `one = stdBasis 0`, `c 0 j m = (if m = j then 1 else 0)`. -/
private theorem c_zero_left {n : Nat} (R : RankRing (n + 1)) (h1 : R.one = stdBasis 0)
    (j m : Fin (n + 1)) : R.c 0 j m = if m = j then 1 else 0 := by
  have h := R.one_mul j m
  rw [h1] at h
  unfold stdBasis at h
  rw [finSum_congr (g := fun i => if i = 0 then R.c 0 j m else 0) (fun i => by
    by_cases hi : i = 0
    · subst hi; simp
    · simp [hi])] at h
  rw [finSum_ite_eq (0 : Fin (n + 1))] at h
  exact h

private theorem c_zero_right {n : Nat} (R : RankRing (n + 1)) (h1 : R.one = stdBasis 0)
    (i m : Fin (n + 1)) : R.c i 0 m = if m = i then 1 else 0 := by
  rw [R.c_comm]; exact c_zero_left R h1 i m

/-- Construction of the content-`k` subring `Z + k R : RankRing (n + 1)`. -/
private def mkContentSubring {n : Nat} (R : RankRing (n + 1)) (h1 : R.one = stdBasis 0) (k : Int) :
    RankRing (n + 1) where
  c := contentStruct R k
  one := stdBasis 0
  c_comm := by
    intro i j m; unfold contentStruct
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · have hi0 : i = 0 := Fin.ext hi
      have hj0 : j = 0 := Fin.ext hj
      subst hi0; subst hj0; simp
    · simp [hi, hj]
    · simp [hi, hj]
    · simp only [hi, hj, ↓reduceIte]; rw [R.c_comm]
  c_assoc := by
    intro i j l m
    by_cases hi : i.val = 0
    · have hi0 : i = 0 := Fin.ext hi; subst hi0
      have hL : finSum (fun t => contentStruct R k 0 j t * contentStruct R k t l m) = contentStruct R k j l m := by
        rw [finSum_congr (g := fun t => if t = j then contentStruct R k j l m else 0) (fun t => by
          unfold contentStruct; by_cases ht : t = j <;> simp [ht])]
        exact finSum_ite_eq j _
      have hR : finSum (fun t => contentStruct R k 0 t m * contentStruct R k j l t) = contentStruct R k j l m := by
        rw [finSum_congr (g := fun t => if m = t then contentStruct R k j l m else 0) (fun t => by
          unfold contentStruct; by_cases ht : m = t
          · subst ht; simp
          · simp [ht])]
        exact finSum_ite_eq' m _
      rw [hL, hR]
    · by_cases hj : j.val = 0
      · have hj0 : j = 0 := Fin.ext hj; subst hj0
        have hL : finSum (fun t => contentStruct R k i 0 t * contentStruct R k t l m) = contentStruct R k i l m := by
          rw [finSum_congr (g := fun t => if t = i then contentStruct R k i l m else 0) (fun t => by
            unfold contentStruct; by_cases ht : t = i <;> simp [hi, ht])]
          exact finSum_ite_eq i _
        have hR : finSum (fun t => contentStruct R k i t m * contentStruct R k 0 l t) = contentStruct R k i l m := by
          rw [finSum_congr (g := fun t => if t = l then contentStruct R k i l m else 0) (fun t => by
            unfold contentStruct; by_cases ht : t = l <;> simp [ht])]
          exact finSum_ite_eq l _
        rw [hL, hR]
      · by_cases hl : l.val = 0
        · have hl0 : l = 0 := Fin.ext hl; subst hl0
          have hL : finSum (fun t => contentStruct R k i j t * contentStruct R k t 0 m) = contentStruct R k i j m := by
            rw [finSum_congr (g := fun t => if m = t then contentStruct R k i j m else 0) (fun t => by
              by_cases ht : m = t
              · subst ht
                have h1' : contentStruct R k m 0 m = 1 := by
                  unfold contentStruct
                  by_cases hm : m.val = 0
                  · have hm0 : m = 0 := Fin.ext hm; subst hm0; simp
                  · simp [hm]
                rw [h1', Int.mul_one]; simp
              · have h0' : contentStruct R k t 0 m = 0 := by
                  unfold contentStruct
                  by_cases ht0 : t.val = 0
                  · have ht0' : t = 0 := Fin.ext ht0; subst ht0'; simp [ht]
                  · simp [ht0, ht]
                rw [h0', Int.mul_zero]; simp [ht])]
            exact finSum_ite_eq' m _
          have hR : finSum (fun t => contentStruct R k i t m * contentStruct R k j 0 t) = contentStruct R k i j m := by
            rw [finSum_congr (g := fun t => if t = j then contentStruct R k i j m else 0) (fun t => by
              unfold contentStruct; by_cases ht : t = j <;> simp [hj, ht])]
            exact finSum_ite_eq j _
          rw [hL, hR]
        · have hassoc := R.c_assoc i j l m
          by_cases hm : m.val = 0
          · have hL : finSum (fun t => contentStruct R k i j t * contentStruct R k t l m) =
                k * k * k * finSum (fun t => R.c i j t * R.c t l m) := by
              rw [← finSum_mul_left]; apply finSum_congr; intro t
              unfold contentStruct
              by_cases ht : t.val = 0
              · have ht0 : t = 0 := Fin.ext ht; subst ht0
                have hne : m ≠ l := fun h => hl (h ▸ hm)
                rw [c_zero_left R h1 l m]
                simp [hi, hj, hne]
              · simp only [hi, hj, hl, ht, hm, ↓reduceIte]; grind
            have hR : finSum (fun t => contentStruct R k i t m * contentStruct R k j l t) =
                k * k * k * finSum (fun t => R.c i t m * R.c j l t) := by
              rw [← finSum_mul_left]; apply finSum_congr; intro t
              unfold contentStruct
              by_cases ht : t.val = 0
              · have ht0 : t = 0 := Fin.ext ht; subst ht0
                have hne : m ≠ i := fun h => hi (h ▸ hm)
                rw [c_zero_right R h1 i m]
                simp [hi, hj, hl, hne]
              · simp only [hi, hj, hl, ht, hm, ↓reduceIte]; grind
            rw [hL, hR, hassoc]
          · have hL : finSum (fun t => contentStruct R k i j t * contentStruct R k t l m) =
                k * k * finSum (fun t => R.c i j t * R.c t l m) := by
              rw [← finSum_mul_left]; apply finSum_congr; intro t
              unfold contentStruct
              by_cases ht : t.val = 0
              · have ht0 : t = 0 := Fin.ext ht; subst ht0
                rw [c_zero_left R h1 l m]
                by_cases hml : m = l
                · subst hml; simp [hi, hj]
                · simp [hi, hj, hml]
              · simp only [hi, hj, hl, ht, hm, ↓reduceIte]; grind
            have hR : finSum (fun t => contentStruct R k i t m * contentStruct R k j l t) =
                k * k * finSum (fun t => R.c i t m * R.c j l t) := by
              rw [← finSum_mul_left]; apply finSum_congr; intro t
              unfold contentStruct
              by_cases ht : t.val = 0
              · have ht0 : t = 0 := Fin.ext ht; subst ht0
                rw [c_zero_right R h1 i m]
                by_cases hmi : m = i
                · subst hmi; simp [hi, hj, hl]
                · simp [hi, hj, hl, hmi]
              · simp only [hi, hj, hl, ht, hm, ↓reduceIte]; grind
            rw [hL, hR, hassoc]
  one_mul := by
    intro j m
    unfold stdBasis
    rw [finSum_congr (g := fun i => if i = 0 then (if m = j then 1 else 0) else 0) (fun i => by
      by_cases hi : i = 0
      · subst hi; simp [contentStruct]
      · simp [hi])]
    exact finSum_ite_eq (0 : Fin (n + 1)) _

/-- Part 1c: Content-`k` subring discriminant law `Disc(Z + k R) = k^(2*n) * Disc(R)`. -/
private theorem part1_content_scaling (n : Nat) (R : RankRing (n + 1)) (h1 : R.one = stdBasis 0)
    (k : Int) :
    ∃ Rc : RankRing (n + 1),
      Rc.c = contentStruct R k ∧ Rc.one = stdBasis 0 ∧
      ringDisc Rc = k ^ (2 * n) * ringDisc R := by
  refine ⟨mkContentSubring R h1 k, rfl, rfl, ?_⟩
  by_cases hk : k = 0
  · subst hk
    match n with
    | 0 =>
      have hG : gramMatrix (mkContentSubring R h1 0) = gramMatrix R := by
        funext i j
        have hi0 : i = 0 := Fin.ext (by omega)
        have hj0 : j = 0 := Fin.ext (by omega)
        subst hi0; subst hj0
        unfold gramMatrix ringTrace
        apply finSum_congr; intro t
        have ht0 : t = 0 := Fin.ext (by omega)
        subst ht0
        rw [ringMul_stdBasis_right, ringMul_stdBasis_right]
        apply finSum_congr; intro s
        have hs0 : s = 0 := Fin.ext (by omega)
        subst hs0
        rw [ringMul_stdBasis_both, ringMul_stdBasis_both]
        have hRc0 : (mkContentSubring R h1 0).c 0 0 0 = 1 := rfl
        have hR0 : R.c 0 0 0 = 1 := by simpa using c_zero_left R h1 0 0
        rw [hRc0, hR0]
      unfold ringDisc; rw [hG]; simp
    | m + 1 =>
      have hpow0 : (0 : Int) ^ (2 * (m + 1)) = 0 := by
        have hpos : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
        rw [hpos, Int.pow_succ, Int.mul_zero]
      rw [hpow0, Int.zero_mul]
      have hrow1 : ∀ j : Fin (m + 2), gramMatrix (mkContentSubring R h1 0) ⟨1, by omega⟩ j = 0 := by
        intro j
        unfold gramMatrix ringTrace
        rw [finSum_congr (g := fun _ => 0) (fun i => by
          rw [ringMul_stdBasis_right]
          rw [finSum_congr (g := fun _ => 0) (fun t => by
            rw [ringMul_stdBasis_both]
            change contentStruct R 0 ⟨1, by omega⟩ j t * contentStruct R 0 t i i = 0
            unfold contentStruct
            by_cases hj0 : j.val = 0
            · have h1nz : (⟨1, by omega⟩ : Fin (m + 2)).val ≠ 0 := by simp
              have h1eq : (⟨1, by omega⟩ : Fin (m + 2)) = (1 : Fin (m + 2)) := Fin.ext (by simp)
              simp only [h1nz, hj0, ↓reduceIte]
              by_cases ht1 : t = (1 : Fin (m + 2))
              · subst ht1
                by_cases hi0 : i.val = 0
                · have hi0' : i = 0 := Fin.ext hi0; subst hi0'
                  rw [← h1eq]; simp [h1nz]
                · rw [← h1eq]; simp [h1nz, hi0]
              · rw [h1eq]; simp [ht1]
            · simp [hj0])]
          exact finSum_zero)]
        exact finSum_zero
      unfold ringDisc
      rw [matDet_expand_row (gramMatrix (mkContentSubring R h1 0)) ⟨1, by omega⟩]
      rw [finSum_congr (g := fun _ => 0) (fun j => by rw [hrow1 j, Int.mul_zero, Int.zero_mul])]
      exact finSum_zero
  · have hdet : matDet (n + 1) (contentMat n k) = k ^ n := matDet_contentMat n k
    have hpow_ne_gen : ∀ m : Nat, k ^ m ≠ 0 := by
      intro m; induction m with
      | zero => simp
      | succ m ihm =>
        rw [Int.pow_succ]
        intro h
        rcases Int.mul_eq_zero.mp h with h1' | h2'
        · exact ihm h1'
        · exact hk h2'
    have hpow_ne : k ^ n ≠ 0 := hpow_ne_gen n
    let e : RingEmbedding (mkContentSubring R h1 k) R := {
      mat := contentMat n k
      det_ne_zero := hdet ▸ hpow_ne
      map_one := by
        funext i; rw [h1]
        change finSum (fun j => contentMat n k i j * stdBasis 0 j) = stdBasis 0 i
        unfold contentMat stdBasis
        rw [finSum_congr (g := fun j => if j = 0 then (if i = 0 then 1 else 0) else 0) (fun j => by
          by_cases hj : j = 0
          · subst hj; by_cases hi : i = 0 <;> simp [hi]
          · simp [hj])]
        exact finSum_ite_eq (0 : Fin (n + 1)) _
      map_mul := by
        intro x y; funext m
        have hmv : ∀ v : Fin (n + 1) → Int, ∀ t : Fin (n + 1),
            matVec (contentMat n k) v t = (if t.val = 0 then 1 else k) * v t := by
          intro v t; unfold matVec contentMat
          rw [finSum_congr (g := fun j => if t = j then (if t.val = 0 then 1 else k) * v t else 0) (fun j => by
            by_cases hj : t = j
            · subst hj; simp
            · simp [hj])]
          exact finSum_ite_eq' t _
        rw [hmv (ringMul (mkContentSubring R h1 k) x y) m]
        unfold ringMul
        rw [← finSum_mul_left]
        apply finSum_congr; intro i
        rw [← finSum_mul_left]
        apply finSum_congr; intro j
        rw [hmv x i, hmv y j]
        change (if m.val = 0 then 1 else k) * (x i * y j * contentStruct R k i j m) =
          (if i.val = 0 then 1 else k) * x i * ((if j.val = 0 then 1 else k) * y j) * R.c i j m
        have hsc : (if m.val = 0 then (1 : Int) else k) * contentStruct R k i j m =
            (if i.val = 0 then 1 else k) * (if j.val = 0 then 1 else k) * R.c i j m := by
          unfold contentStruct
          by_cases hi : i.val = 0
          · have hi0 : i = 0 := Fin.ext hi; subst hi0
            rw [c_zero_left R h1 j m]
            by_cases hmj : m = j
            · subst hmj; simp
            · simp [hmj]
          · by_cases hj : j.val = 0
            · have hj0 : j = 0 := Fin.ext hj; subst hj0
              rw [c_zero_right R h1 i m]
              by_cases hmi : m = i
              · subst hmi; simp [hi]
              · simp [hi, hmi]
            · by_cases hm : m.val = 0
              · simp [hi, hj, hm]
              · simp [hi, hj, hm, Int.mul_assoc]
        grind
    }
    have hdisc := part1_disc_embedding (n + 1) (mkContentSubring R h1 k) R e
    change ringDisc (mkContentSubring R h1 k) = matDet (n + 1) (contentMat n k) * matDet (n + 1) (contentMat n k) * ringDisc R at hdisc
    rw [hdisc, hdet]
    have hpow2 : k ^ n * k ^ n = k ^ (2 * n) := by
      rw [← Int.pow_add]; congr 1; omega
    rw [hpow2]

/-! ## Section 4: Part 2 — Bhargava Space `V_Z`, `GL_4 x SL_5` Actions, Pfaffians & Hodge Duality -/

private theorem part2_actions (g4 h4 : Fin 4 → Fin 4 → Int) (g5 h5 : Fin 5 → Fin 5 → Int)
    (Q : BhargavaQuadruple) :
    (IsBhargavaQuadruple Q → IsBhargavaQuadruple (actGL4 g4 Q)) ∧
    (IsBhargavaQuadruple Q → IsBhargavaQuadruple (actSL5 g5 Q)) ∧
    actGL4 (matId 4) Q = Q ∧
    actSL5 (matId 5) Q = Q ∧
    actGL4 g4 (actGL4 h4 Q) = actGL4 (matMul g4 h4) Q ∧
    actSL5 g5 (actSL5 h5 Q) = actSL5 (matMul g5 h5) Q ∧
    actGL4 g4 (actSL5 g5 Q) = actSL5 g5 (actGL4 g4 Q) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hQ k
    constructor
    · intro i; unfold actGL4
      rw [finSum_congr (g := fun _ => 0) (fun l => by rw [(hQ l).1 i, Int.mul_zero])]
      exact finSum_zero
    · intro i j; unfold actGL4
      rw [← finSum_neg]
      apply finSum_congr; intro l
      rw [(hQ l).2 i j, Int.mul_neg]
  · intro hQ k
    have hskew_sl : ∀ i j : Fin 5, actSL5 g5 Q k i j = -actSL5 g5 Q k j i := by
      intro i j; unfold actSL5 matMul matTranspose
      rw [← finSum_neg]
      calc (finSum fun q => (finSum fun p => g5 i p * Q k p q) * g5 j q)
          = finSum fun q => finSum fun p => g5 i p * Q k p q * g5 j q := by
            apply finSum_congr; intro q; rw [← finSum_mul_right]
        _ = finSum fun p => finSum fun q => g5 i p * Q k p q * g5 j q := finSum_comm _
        _ = finSum fun p => -((finSum fun q => g5 j q * Q k q p) * g5 i p) := by
            apply finSum_congr; intro p
            rw [← finSum_mul_right, ← finSum_neg]
            apply finSum_congr; intro q
            rw [(hQ k).2 p q]; grind
    constructor
    · intro i; have h := hskew_sl i i; omega
    · exact hskew_sl
  · funext k i j; unfold actGL4 matId
    rw [finSum_congr (g := fun l => if k = l then Q k i j else 0) (fun l => by
      by_cases h : k = l
      · subst h; simp
      · simp [h])]
    exact finSum_ite_eq' k _
  · funext k; unfold actSL5
    have hidT : matTranspose (matId 5) = matId 5 := by
      funext i j; unfold matTranspose matId; simp [eq_comm]
    rw [matMul_id_left, hidT, matMul_id_right]
  · funext k i j; unfold actGL4 matMul
    calc (finSum fun l => g4 k l * finSum fun m => h4 l m * Q m i j)
        = finSum fun l => finSum fun m => g4 k l * (h4 l m * Q m i j) := by
          apply finSum_congr; intro l; rw [← finSum_mul_left]
      _ = finSum fun m => finSum fun l => g4 k l * (h4 l m * Q m i j) := finSum_comm _
      _ = finSum fun m => (finSum fun l => g4 k l * h4 l m) * Q m i j := by
          apply finSum_congr; intro m; rw [← finSum_mul_right]
          apply finSum_congr; intro l; exact (Int.mul_assoc _ _ _).symm
  · funext k; unfold actSL5
    simp only [matTranspose_mul, matMul_assoc]
  · funext k i j; unfold actGL4 actSL5 matMul matTranspose
    calc (finSum fun l => g4 k l * finSum fun q => (finSum fun p => g5 i p * Q l p q) * g5 j q)
        = finSum fun l => finSum fun q => finSum fun p => g4 k l * (g5 i p * Q l p q * g5 j q) := by
          apply finSum_congr; intro l; rw [← finSum_mul_left]
          apply finSum_congr; intro q; rw [← finSum_mul_right, ← finSum_mul_left]
      _ = finSum fun q => finSum fun l => finSum fun p => g4 k l * (g5 i p * Q l p q * g5 j q) :=
          finSum_comm _
      _ = finSum fun q => finSum fun p => finSum fun l => g4 k l * (g5 i p * Q l p q * g5 j q) := by
          apply finSum_congr; intro q; exact finSum_comm _
      _ = finSum fun q => (finSum fun p => g5 i p * finSum fun l => g4 k l * Q l p q) * g5 j q := by
          apply finSum_congr; intro q; rw [← finSum_mul_right]
          apply finSum_congr; intro p; rw [← finSum_mul_left, ← finSum_mul_right]
          apply finSum_congr; intro l; grind

/-- Explicit `2 x 2` determinant formula. -/
private theorem matDet_2_eq (M : Fin 2 → Fin 2 → Int) :
    matDet 2 M = M 0 0 * M 1 1 - M 0 1 * M 1 0 := by
  have hexp : matDet 2 M =
      signInt 0 * M 0 0 * matDet 1 (matMinor M 0 0) +
      signInt 1 * M 0 1 * matDet 1 (matMinor M 0 1) := by
    rw [matDet_succ_eq]; dsimp only [finSum, finSumAux]; grind
  have h1 : ∀ N : Fin 1 → Fin 1 → Int, matDet 1 N = N 0 0 := fun N => by
    rw [matDet_succ_eq]; dsimp only [finSum, finSumAux, signInt, matDet]; grind
  rw [hexp, h1, h1]
  have s00 : skipIdx (0 : Fin 2) (0 : Fin 1) = 1 := by decide
  have s10 : skipIdx (1 : Fin 2) (0 : Fin 1) = 0 := by decide
  unfold matMinor; rw [s00, s10]; dsimp only [signInt]; grind

/-- Explicit `3 x 3` determinant formula. -/
private theorem matDet_3_eq (M : Fin 3 → Fin 3 → Int) :
    matDet 3 M =
      M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) -
      M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0) +
      M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0) := by
  have hexp : matDet 3 M =
      signInt 0 * M 0 0 * matDet 2 (matMinor M 0 0) +
      signInt 1 * M 0 1 * matDet 2 (matMinor M 0 1) +
      signInt 2 * M 0 2 * matDet 2 (matMinor M 0 2) := by
    rw [matDet_succ_eq]; dsimp only [finSum, finSumAux]; grind
  rw [hexp, matDet_2_eq, matDet_2_eq, matDet_2_eq]
  have s00 : skipIdx (0 : Fin 3) (0 : Fin 2) = 1 := by decide
  have s01 : skipIdx (0 : Fin 3) (1 : Fin 2) = 2 := by decide
  have s10 : skipIdx (1 : Fin 3) (0 : Fin 2) = 0 := by decide
  have s11 : skipIdx (1 : Fin 3) (1 : Fin 2) = 2 := by decide
  have s20 : skipIdx (2 : Fin 3) (0 : Fin 2) = 0 := by decide
  have s21 : skipIdx (2 : Fin 3) (1 : Fin 2) = 1 := by decide
  unfold matMinor; rw [s00, s01, s10, s11, s20, s21]; dsimp only [signInt]; grind

/-- Part 2b: `4 x 4` skew-symmetric determinant equals the square of the Pfaffian. -/
private theorem part2_det4_eq_pfaffian_sq (B : Fin 4 → Fin 4 → Int) (hB : IsSkew4 B) :
    matDet 4 B = pfaffian4 B * pfaffian4 B := by
  have hexp : matDet 4 B =
      signInt 0 * B 0 0 * matDet 3 (matMinor B 0 0) +
      signInt 1 * B 0 1 * matDet 3 (matMinor B 0 1) +
      signInt 2 * B 0 2 * matDet 3 (matMinor B 0 2) +
      signInt 3 * B 0 3 * matDet 3 (matMinor B 0 3) := by
    rw [matDet_succ_eq]; dsimp only [finSum, finSumAux]; grind
  rw [hexp, matDet_3_eq, matDet_3_eq, matDet_3_eq, matDet_3_eq]
  have s00 : skipIdx (0 : Fin 4) (0 : Fin 3) = 1 := by decide
  have s01 : skipIdx (0 : Fin 4) (1 : Fin 3) = 2 := by decide
  have s02 : skipIdx (0 : Fin 4) (2 : Fin 3) = 3 := by decide
  have s10 : skipIdx (1 : Fin 4) (0 : Fin 3) = 0 := by decide
  have s11 : skipIdx (1 : Fin 4) (1 : Fin 3) = 2 := by decide
  have s12 : skipIdx (1 : Fin 4) (2 : Fin 3) = 3 := by decide
  have s20 : skipIdx (2 : Fin 4) (0 : Fin 3) = 0 := by decide
  have s21 : skipIdx (2 : Fin 4) (1 : Fin 3) = 1 := by decide
  have s22 : skipIdx (2 : Fin 4) (2 : Fin 3) = 3 := by decide
  have s30 : skipIdx (3 : Fin 4) (0 : Fin 3) = 0 := by decide
  have s31 : skipIdx (3 : Fin 4) (1 : Fin 3) = 1 := by decide
  have s32 : skipIdx (3 : Fin 4) (2 : Fin 3) = 2 := by decide
  unfold matMinor pfaffian4
  rw [s00, s01, s02, s10, s11, s12, s20, s21, s22, s30, s31, s32]
  have h00 : B 0 0 = 0 := hB.1 0
  have h11 : B 1 1 = 0 := hB.1 1
  have h22 : B 2 2 = 0 := hB.1 2
  have h33 : B 3 3 = 0 := hB.1 3
  have h10 : B 1 0 = -B 0 1 := hB.2 1 0
  have h20 : B 2 0 = -B 0 2 := hB.2 2 0
  have h30 : B 3 0 = -B 0 3 := hB.2 3 0
  have h21 : B 2 1 = -B 1 2 := hB.2 2 1
  have h31 : B 3 1 = -B 1 3 := hB.2 3 1
  have h32 : B 3 2 = -B 2 3 := hB.2 3 2
  dsimp only [signInt]
  rw [h00, h11, h22, h33, h10, h20, h30, h21, h31, h32]
  grind

/-- Part 2c: `5 x 5` skew-symmetric principal Pfaffian kernel identity `A * Pf(A) = 0`. -/
private theorem part2_pfaffian5_kernel (A : Fin 5 → Fin 5 → Int) (hA : IsSkew5 A) (i : Fin 5) :
    finSum (fun j => A i j * pfaffianVec5 A j) = 0 := by
  have hd : ∀ a : Fin 5, A a a = 0 := hA.1
  have hs : ∀ a b : Fin 5, A a b = -A b a := hA.2
  have t00 : skipIdx (0 : Fin 5) (0 : Fin 4) = 1 := by decide
  have t01 : skipIdx (0 : Fin 5) (1 : Fin 4) = 2 := by decide
  have t02 : skipIdx (0 : Fin 5) (2 : Fin 4) = 3 := by decide
  have t03 : skipIdx (0 : Fin 5) (3 : Fin 4) = 4 := by decide
  have t10 : skipIdx (1 : Fin 5) (0 : Fin 4) = 0 := by decide
  have t11 : skipIdx (1 : Fin 5) (1 : Fin 4) = 2 := by decide
  have t12 : skipIdx (1 : Fin 5) (2 : Fin 4) = 3 := by decide
  have t13 : skipIdx (1 : Fin 5) (3 : Fin 4) = 4 := by decide
  have t20 : skipIdx (2 : Fin 5) (0 : Fin 4) = 0 := by decide
  have t21 : skipIdx (2 : Fin 5) (1 : Fin 4) = 1 := by decide
  have t22 : skipIdx (2 : Fin 5) (2 : Fin 4) = 3 := by decide
  have t23 : skipIdx (2 : Fin 5) (3 : Fin 4) = 4 := by decide
  have t30 : skipIdx (3 : Fin 5) (0 : Fin 4) = 0 := by decide
  have t31 : skipIdx (3 : Fin 5) (1 : Fin 4) = 1 := by decide
  have t32 : skipIdx (3 : Fin 5) (2 : Fin 4) = 2 := by decide
  have t33 : skipIdx (3 : Fin 5) (3 : Fin 4) = 4 := by decide
  have t40 : skipIdx (4 : Fin 5) (0 : Fin 4) = 0 := by decide
  have t41 : skipIdx (4 : Fin 5) (1 : Fin 4) = 1 := by decide
  have t42 : skipIdx (4 : Fin 5) (2 : Fin 4) = 2 := by decide
  have t43 : skipIdx (4 : Fin 5) (3 : Fin 4) = 3 := by decide
  have hp0 : pfaffianVec5 A 0 = A 1 2 * A 3 4 - A 1 3 * A 2 4 + A 1 4 * A 2 3 := by
    unfold pfaffianVec5 pfaffian4 matMinor; rw [t00, t01, t02, t03]
    change (1 : Int) * _ = _; exact Int.one_mul _
  have hp1 : pfaffianVec5 A 1 = -(A 0 2 * A 3 4 - A 0 3 * A 2 4 + A 0 4 * A 2 3) := by
    unfold pfaffianVec5 pfaffian4 matMinor; rw [t10, t11, t12, t13]
    change (-1 : Int) * _ = _; exact Int.neg_one_mul _
  have hp2 : pfaffianVec5 A 2 = A 0 1 * A 3 4 - A 0 3 * A 1 4 + A 0 4 * A 1 3 := by
    unfold pfaffianVec5 pfaffian4 matMinor; rw [t20, t21, t22, t23]
    change (1 : Int) * _ = _; exact Int.one_mul _
  have hp3 : pfaffianVec5 A 3 = -(A 0 1 * A 2 4 - A 0 2 * A 1 4 + A 0 4 * A 1 2) := by
    unfold pfaffianVec5 pfaffian4 matMinor; rw [t30, t31, t32, t33]
    change (-1 : Int) * _ = _; exact Int.neg_one_mul _
  have hp4 : pfaffianVec5 A 4 = A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2 := by
    unfold pfaffianVec5 pfaffian4 matMinor; rw [t40, t41, t42, t43]
    change (1 : Int) * _ = _; exact Int.one_mul _
  have hsum : finSum (fun j : Fin 5 => A i j * pfaffianVec5 A j) =
      A i 0 * pfaffianVec5 A 0 + A i 1 * pfaffianVec5 A 1 + A i 2 * pfaffianVec5 A 2 +
      A i 3 * pfaffianVec5 A 3 + A i 4 * pfaffianVec5 A 4 := by
    dsimp only [finSum, finSumAux]; grind
  rw [hsum, hp0, hp1, hp2, hp3, hp4]
  match i with
  | ⟨0, _⟩ =>
    change A 0 0 * _ + A 0 1 * _ + A 0 2 * _ + A 0 3 * _ + A 0 4 * _ = 0
    rw [hd 0]; grind
  | ⟨1, _⟩ =>
    change A 1 0 * _ + A 1 1 * _ + A 1 2 * _ + A 1 3 * _ + A 1 4 * _ = 0
    rw [hd 1, hs 1 0]; grind
  | ⟨2, _⟩ =>
    change A 2 0 * _ + A 2 1 * _ + A 2 2 * _ + A 2 3 * _ + A 2 4 * _ = 0
    rw [hd 2, hs 2 0, hs 2 1]; grind
  | ⟨3, _⟩ =>
    change A 3 0 * _ + A 3 1 * _ + A 3 2 * _ + A 3 3 * _ + A 3 4 * _ = 0
    rw [hd 3, hs 3 0, hs 3 1, hs 3 2]; grind
  | ⟨4, _⟩ =>
    change A 4 0 * _ + A 4 1 * _ + A 4 2 * _ + A 4 3 * _ + A 4 4 * _ = 0
    rw [hd 4, hs 4 0, hs 4 1, hs 4 2, hs 4 3]; grind

/-- Helper: `leviCivita5` is alternating in its `i, j, k` and `p, q` slots. -/
private theorem leviCivita5_swap_ij (p q i j k : Fin 5) :
    leviCivita5 p q j i k = -leviCivita5 p q i j k := by
  revert p q i j k; decide

private theorem leviCivita5_swap_jk (p q i j k : Fin 5) :
    leviCivita5 p q i k j = -leviCivita5 p q i j k := by
  revert p q i j k; decide

private theorem leviCivita5_diag_ij (p q i k : Fin 5) :
    leviCivita5 p q i i k = 0 := by
  revert p q i k; decide

private theorem leviCivita5_diag_jk (p q i j : Fin 5) :
    leviCivita5 p q i j j = 0 := by
  revert p q i j; decide

private theorem leviCivita5_diag_ik (p q i j : Fin 5) :
    leviCivita5 p q i j i = 0 := by
  revert p q i j; decide

private theorem leviCivita5_swap_pq (p q i j k : Fin 5) :
    leviCivita5 q p i j k = -leviCivita5 p q i j k := by
  revert p q i j k; decide

private theorem leviCivita5_diag_pq (p i j k : Fin 5) :
    leviCivita5 p p i j k = 0 := by
  revert p i j k; decide

/-- Hodge-star duality identity on `Fin 5`: for `p' < q'`,
    `∑_{i<j<k} ε(p,q,i,j,k) * ε(p',q',i,j,k) = δ_{p,p'} δ_{q,q'} - δ_{p,q'} δ_{q,p'}`. -/
private theorem hodge_ortho_2 (p q p' q' : Fin 5) (hpq' : p'.val < q'.val) :
    (finSum fun i : Fin 5 => finSum fun j : Fin 5 => finSum fun k : Fin 5 =>
      if i.val < j.val ∧ j.val < k.val then leviCivita5 p q i j k * leviCivita5 p' q' i j k else 0) =
      if p = p' ∧ q = q' then 1 else if p = q' ∧ q = p' then -1 else 0 := by
  revert p q p' q' hpq'; decide

/-- Dual Hodge-star identity on `Fin 5`: for `i' < j' < k'`. -/
private theorem hodge_ortho_3 (i j k i' j' k' : Fin 5) (hijk' : i'.val < j'.val ∧ j'.val < k'.val) :
    (finSum fun p : Fin 5 => finSum fun q : Fin 5 =>
      if p.val < q.val then leviCivita5 p q i j k * leviCivita5 p q i' j' k' else 0) =
      if i = i' ∧ j = j' ∧ k = k' then 1
      else if i = i' ∧ j = k' ∧ k = j' then -1
      else if i = j' ∧ j = i' ∧ k = k' then -1
      else if i = j' ∧ j = k' ∧ k = i' then 1
      else if i = k' ∧ j = i' ∧ k = j' then 1
      else if i = k' ∧ j = j' ∧ k = i' then -1
      else 0 := by
  revert i j k i' j' k' hijk'; decide

/-- Part 2d: Hodge-star bijection `quadrupleToResolvent` / `resolventToQuadruple` (direction 1). -/
private theorem part2_hodge_q2r (Q : BhargavaQuadruple) (hQ : IsBhargavaQuadruple Q) :
    IsAltTrilinear5to4 (quadrupleToResolvent Q) ∧
    resolventToQuadruple (quadrupleToResolvent Q) = Q := by
  constructor
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i k r; unfold quadrupleToResolvent
      rw [finSum_congr (g := fun _ => 0) (fun p => by
        rw [finSum_congr (g := fun _ => 0) (fun q => by
          by_cases h : p.val < q.val
          · simp [h, leviCivita5_diag_ij]
          · simp [h])]
        exact finSum_zero)]
      exact finSum_zero
    · intro i j r; unfold quadrupleToResolvent
      rw [finSum_congr (g := fun _ => 0) (fun p => by
        rw [finSum_congr (g := fun _ => 0) (fun q => by
          by_cases h : p.val < q.val
          · simp [h, leviCivita5_diag_jk]
          · simp [h])]
        exact finSum_zero)]
      exact finSum_zero
    · intro i j r; unfold quadrupleToResolvent
      rw [finSum_congr (g := fun _ => 0) (fun p => by
        rw [finSum_congr (g := fun _ => 0) (fun q => by
          by_cases h : p.val < q.val
          · simp [h, leviCivita5_diag_ik]
          · simp [h])]
        exact finSum_zero)]
      exact finSum_zero
    · intro i j k r; unfold quadrupleToResolvent
      rw [← finSum_neg]; apply finSum_congr; intro p
      rw [← finSum_neg]; apply finSum_congr; intro q
      by_cases h : p.val < q.val
      · rw [if_pos h, if_pos h, leviCivita5_swap_ij, Int.neg_mul]
      · simp [h]
    · intro i j k r; unfold quadrupleToResolvent
      rw [← finSum_neg]; apply finSum_congr; intro p
      rw [← finSum_neg]; apply finSum_congr; intro q
      by_cases h : p.val < q.val
      · rw [if_pos h, if_pos h, leviCivita5_swap_jk, Int.neg_mul]
      · simp [h]
  · funext r p q
    unfold resolventToQuadruple quadrupleToResolvent
    have hstep1 :
        (finSum fun i : Fin 5 => finSum fun j : Fin 5 => finSum fun k : Fin 5 =>
          if i.val < j.val ∧ j.val < k.val then
            leviCivita5 p q i j k *
              finSum fun p' : Fin 5 => finSum fun q' : Fin 5 =>
                if p'.val < q'.val then leviCivita5 p' q' i j k * Q r p' q' else 0
          else 0) =
        finSum fun p' : Fin 5 => finSum fun q' : Fin 5 =>
          if p'.val < q'.val then
            (finSum fun i : Fin 5 => finSum fun j : Fin 5 => finSum fun k : Fin 5 =>
              if i.val < j.val ∧ j.val < k.val then leviCivita5 p q i j k * leviCivita5 p' q' i j k else 0) *
              Q r p' q'
          else 0 := by
      calc (finSum fun i : Fin 5 => finSum fun j : Fin 5 => finSum fun k : Fin 5 =>
              if i.val < j.val ∧ j.val < k.val then
                leviCivita5 p q i j k *
                  finSum fun p' : Fin 5 => finSum fun q' : Fin 5 =>
                    if p'.val < q'.val then leviCivita5 p' q' i j k * Q r p' q' else 0
              else 0)
          = finSum fun i : Fin 5 => finSum fun j : Fin 5 => finSum fun k : Fin 5 =>
              finSum fun p' : Fin 5 => finSum fun q' : Fin 5 =>
                if i.val < j.val ∧ j.val < k.val then
                  (if p'.val < q'.val then leviCivita5 p q i j k * leviCivita5 p' q' i j k * Q r p' q' else 0)
                else 0 := by
            apply finSum_congr; intro i; apply finSum_congr; intro j; apply finSum_congr; intro k
            by_cases hijk : i.val < j.val ∧ j.val < k.val
            · rw [if_pos hijk]
              rw [← finSum_mul_left]; apply finSum_congr; intro p'
              rw [← finSum_mul_left]; apply finSum_congr; intro q'
              rw [if_pos hijk]
              by_cases hpq' : p'.val < q'.val
              · simp [hpq', Int.mul_assoc]
              · simp [hpq']
            · rw [if_neg hijk]
              rw [finSum_congr (g := fun _ => 0) (fun _ => by
                rw [finSum_congr (g := fun _ => 0) (fun _ => if_neg hijk), finSum_zero]), finSum_zero]
        _ = finSum fun i : Fin 5 => finSum fun j : Fin 5 => finSum fun p' : Fin 5 =>
              finSum fun k : Fin 5 => finSum fun q' : Fin 5 =>
                if i.val < j.val ∧ j.val < k.val then
                  (if p'.val < q'.val then leviCivita5 p q i j k * leviCivita5 p' q' i j k * Q r p' q' else 0)
                else 0 := by
            apply finSum_congr; intro i; apply finSum_congr; intro j; exact finSum_comm _
        _ = finSum fun i : Fin 5 => finSum fun p' : Fin 5 => finSum fun j : Fin 5 =>
              finSum fun k : Fin 5 => finSum fun q' : Fin 5 =>
                if i.val < j.val ∧ j.val < k.val then
                  (if p'.val < q'.val then leviCivita5 p q i j k * leviCivita5 p' q' i j k * Q r p' q' else 0)
                else 0 := by
            apply finSum_congr; intro i; exact finSum_comm _
        _ = finSum fun p' : Fin 5 => finSum fun i : Fin 5 => finSum fun j : Fin 5 =>
              finSum fun k : Fin 5 => finSum fun q' : Fin 5 =>
                if i.val < j.val ∧ j.val < k.val then
                  (if p'.val < q'.val then leviCivita5 p q i j k * leviCivita5 p' q' i j k * Q r p' q' else 0)
                else 0 := finSum_comm _
        _ = finSum fun p' : Fin 5 => finSum fun i : Fin 5 => finSum fun j : Fin 5 =>
              finSum fun q' : Fin 5 => finSum fun k : Fin 5 =>
                if i.val < j.val ∧ j.val < k.val then
                  (if p'.val < q'.val then leviCivita5 p q i j k * leviCivita5 p' q' i j k * Q r p' q' else 0)
                else 0 := by
            apply finSum_congr; intro p'; apply finSum_congr; intro i; apply finSum_congr; intro j
            exact finSum_comm _
        _ = finSum fun p' : Fin 5 => finSum fun i : Fin 5 => finSum fun q' : Fin 5 =>
              finSum fun j : Fin 5 => finSum fun k : Fin 5 =>
                if i.val < j.val ∧ j.val < k.val then
                  (if p'.val < q'.val then leviCivita5 p q i j k * leviCivita5 p' q' i j k * Q r p' q' else 0)
                else 0 := by
            apply finSum_congr; intro p'; apply finSum_congr; intro i; exact finSum_comm _
        _ = finSum fun p' : Fin 5 => finSum fun q' : Fin 5 => finSum fun i : Fin 5 =>
              finSum fun j : Fin 5 => finSum fun k : Fin 5 =>
                if i.val < j.val ∧ j.val < k.val then
                  (if p'.val < q'.val then leviCivita5 p q i j k * leviCivita5 p' q' i j k * Q r p' q' else 0)
                else 0 := by
            apply finSum_congr; intro p'; exact finSum_comm _
        _ = finSum fun p' : Fin 5 => finSum fun q' : Fin 5 =>
              if p'.val < q'.val then
                (finSum fun i : Fin 5 => finSum fun j : Fin 5 => finSum fun k : Fin 5 =>
                  if i.val < j.val ∧ j.val < k.val then leviCivita5 p q i j k * leviCivita5 p' q' i j k else 0) *
                  Q r p' q'
              else 0 := by
            apply finSum_congr; intro p'; apply finSum_congr; intro q'
            by_cases hpq' : p'.val < q'.val
            · rw [if_pos hpq']
              rw [← finSum_mul_right]; apply finSum_congr; intro i
              rw [← finSum_mul_right]; apply finSum_congr; intro j
              rw [← finSum_mul_right]; apply finSum_congr; intro k
              by_cases hijk : i.val < j.val ∧ j.val < k.val
              · rw [if_pos hijk, if_pos hijk, if_pos hpq']
              · rw [if_neg hijk, if_neg hijk, Int.zero_mul]
            · rw [if_neg hpq']
              rw [finSum_congr (g := fun _ => 0) (fun i => by
                rw [finSum_congr (g := fun _ => 0) (fun j => by
                  rw [finSum_congr (g := fun _ => 0) (fun k => by
                    by_cases hijk : i.val < j.val ∧ j.val < k.val
                    · rw [if_pos hijk, if_neg hpq']
                    · rw [if_neg hijk])]
                  exact finSum_zero)]
                exact finSum_zero)]
              exact finSum_zero
    rw [hstep1]
    have hstep2 :
        (finSum fun p' : Fin 5 => finSum fun q' : Fin 5 =>
          if p'.val < q'.val then
            (finSum fun i : Fin 5 => finSum fun j : Fin 5 => finSum fun k : Fin 5 =>
              if i.val < j.val ∧ j.val < k.val then leviCivita5 p q i j k * leviCivita5 p' q' i j k else 0) *
              Q r p' q'
          else 0) =
        finSum fun p' : Fin 5 => finSum fun q' : Fin 5 =>
          if p'.val < q'.val then
            (if p = p' ∧ q = q' then 1 else if p = q' ∧ q = p' then -1 else 0) * Q r p' q'
          else 0 := by
      apply finSum_congr; intro p'; apply finSum_congr; intro q'
      by_cases hpq' : p'.val < q'.val
      · rw [if_pos hpq', if_pos hpq', hodge_ortho_2 p q p' q' hpq']
      · rw [if_neg hpq', if_neg hpq']
    rw [hstep2]
    by_cases hlt : p.val < q.val
    · rw [finSum_congr (g := fun p' => if p' = p then Q r p q else 0) (fun p' => by
        by_cases hpp : p' = p
        · rw [hpp, if_pos rfl]
          rw [finSum_congr (g := fun q' => if q' = q then Q r p q else 0) (fun q' => by
            by_cases hqq : q' = q
            · rw [hqq, if_pos hlt, if_pos rfl, if_pos ⟨rfl, rfl⟩, Int.one_mul]
            · rw [if_neg hqq]
              by_cases hlt' : p.val < q'.val
              · have hne1 : ¬ (p = p ∧ q = q') := fun h => hqq h.2.symm
                have hne2 : ¬ (p = q' ∧ q = p) := fun h => by
                  have := congrArg Fin.val h.2; omega
                rw [if_pos hlt', if_neg hne1, if_neg hne2, Int.zero_mul]
              · rw [if_neg hlt'])]
          exact finSum_ite_eq q _
        · rw [if_neg hpp]
          rw [finSum_congr (g := fun _ => 0) (fun q' => by
            by_cases hlt' : p'.val < q'.val
            · have hne1 : ¬ (p = p' ∧ q = q') := fun h => hpp h.1.symm
              have hne2 : ¬ (p = q' ∧ q = p') := fun h => by
                have h1 : p.val = q'.val := congrArg Fin.val h.1
                have h2 : q.val = p'.val := congrArg Fin.val h.2
                omega
              rw [if_pos hlt', if_neg hne1, if_neg hne2, Int.zero_mul]
            · rw [if_neg hlt'])]
          exact finSum_zero)]
      exact finSum_ite_eq p _
    · by_cases hgt : q.val < p.val
      · rw [finSum_congr (g := fun p' => if p' = q then -Q r q p else 0) (fun p' => by
          by_cases hpq : p' = q
          · rw [hpq, if_pos rfl]
            rw [finSum_congr (g := fun q' => if q' = p then -Q r q p else 0) (fun q' => by
              by_cases hqp : q' = p
              · rw [hqp, if_pos hgt, if_pos rfl]
                have hne : ¬ (p = q ∧ q = p) := fun h => by
                  have := congrArg Fin.val h.1; omega
                rw [if_neg hne, if_pos ⟨rfl, rfl⟩, Int.neg_mul, Int.one_mul]
              · rw [if_neg hqp]
                by_cases hlt' : q.val < q'.val
                · have hne1 : ¬ (p = q ∧ q = q') := fun h => by
                    have := congrArg Fin.val h.1; omega
                  have hne2 : ¬ (p = q' ∧ q = q) := fun h => hqp h.1.symm
                  rw [if_pos hlt', if_neg hne1, if_neg hne2, Int.zero_mul]
                · rw [if_neg hlt'])]
            exact finSum_ite_eq p _
          · rw [if_neg hpq]
            rw [finSum_congr (g := fun _ => 0) (fun q' => by
              by_cases hlt' : p'.val < q'.val
              · have hne1 : ¬ (p = p' ∧ q = q') := fun h => by
                  have h1 : p.val = p'.val := congrArg Fin.val h.1
                  have h2 : q.val = q'.val := congrArg Fin.val h.2
                  omega
                have hne2 : ¬ (p = q' ∧ q = p') := fun h => hpq h.2.symm
                rw [if_pos hlt', if_neg hne1, if_neg hne2, Int.zero_mul]
              · rw [if_neg hlt'])]
            exact finSum_zero)]
        rw [finSum_ite_eq q, ← (hQ r).2 p q]
      · have hpq_eq : p = q := Fin.ext (by omega)
        subst hpq_eq
        rw [(hQ r).1 p]
        rw [finSum_congr (g := fun _ => 0) (fun p' => by
          rw [finSum_congr (g := fun _ => 0) (fun q' => by
            by_cases hlt' : p'.val < q'.val
            · have hne1 : ¬ (p = p' ∧ p = q') := fun h => by
                have h1 := congrArg Fin.val h.1; have h2 := congrArg Fin.val h.2; omega
              have hne2 : ¬ (p = q' ∧ p = p') := fun h => by
                have h1 := congrArg Fin.val h.1; have h2 := congrArg Fin.val h.2; omega
              rw [if_pos hlt', if_neg hne1, if_neg hne2, Int.zero_mul]
            · rw [if_neg hlt'])]
          exact finSum_zero)]
        exact finSum_zero

/-- Part 2e: Hodge-star bijection `quadrupleToResolvent` / `resolventToQuadruple` (direction 2). -/
private theorem part2_hodge_r2q (f : Fin 5 → Fin 5 → Fin 5 → Fin 4 → Int)
    (hf : IsAltTrilinear5to4 f) :
    IsBhargavaQuadruple (resolventToQuadruple f) ∧
    quadrupleToResolvent (resolventToQuadruple f) = f := by
  constructor
  · intro r
    constructor
    · intro p; unfold resolventToQuadruple
      rw [finSum_congr (g := fun _ => 0) (fun i => by
        rw [finSum_congr (g := fun _ => 0) (fun j => by
          rw [finSum_congr (g := fun _ => 0) (fun k => by
            by_cases h : i.val < j.val ∧ j.val < k.val
            · rw [if_pos h, leviCivita5_diag_pq, Int.zero_mul]
            · rw [if_neg h])]
          exact finSum_zero)]
        exact finSum_zero)]
      exact finSum_zero
    · intro p q; unfold resolventToQuadruple
      rw [← finSum_neg]; apply finSum_congr; intro i
      rw [← finSum_neg]; apply finSum_congr; intro j
      rw [← finSum_neg]; apply finSum_congr; intro k
      by_cases h : i.val < j.val ∧ j.val < k.val
      · rw [if_pos h, if_pos h, leviCivita5_swap_pq, Int.neg_mul]
      · simp [h]
  · funext i j k r
    unfold quadrupleToResolvent resolventToQuadruple
    have hstep1 :
        (finSum fun p : Fin 5 => finSum fun q : Fin 5 =>
          if p.val < q.val then
            leviCivita5 p q i j k *
              finSum fun i' : Fin 5 => finSum fun j' : Fin 5 => finSum fun k' : Fin 5 =>
                if i'.val < j'.val ∧ j'.val < k'.val then leviCivita5 p q i' j' k' * f i' j' k' r else 0
          else 0) =
        finSum fun i' : Fin 5 => finSum fun j' : Fin 5 => finSum fun k' : Fin 5 =>
          if i'.val < j'.val ∧ j'.val < k'.val then
            (finSum fun p : Fin 5 => finSum fun q : Fin 5 =>
              if p.val < q.val then leviCivita5 p q i j k * leviCivita5 p q i' j' k' else 0) *
              f i' j' k' r
          else 0 := by
      calc (finSum fun p : Fin 5 => finSum fun q : Fin 5 =>
              if p.val < q.val then
                leviCivita5 p q i j k *
                  finSum fun i' : Fin 5 => finSum fun j' : Fin 5 => finSum fun k' : Fin 5 =>
                    if i'.val < j'.val ∧ j'.val < k'.val then leviCivita5 p q i' j' k' * f i' j' k' r else 0
              else 0)
          = finSum fun p : Fin 5 => finSum fun q : Fin 5 =>
              finSum fun i' : Fin 5 => finSum fun j' : Fin 5 => finSum fun k' : Fin 5 =>
                if p.val < q.val then
                  (if i'.val < j'.val ∧ j'.val < k'.val then leviCivita5 p q i j k * leviCivita5 p q i' j' k' * f i' j' k' r else 0)
                else 0 := by
            apply finSum_congr; intro p; apply finSum_congr; intro q
            by_cases hpq : p.val < q.val
            · rw [if_pos hpq]
              rw [← finSum_mul_left]; apply finSum_congr; intro i'
              rw [← finSum_mul_left]; apply finSum_congr; intro j'
              rw [← finSum_mul_left]; apply finSum_congr; intro k'
              rw [if_pos hpq]
              by_cases hijk' : i'.val < j'.val ∧ j'.val < k'.val
              · rw [if_pos hijk', if_pos hijk', Int.mul_assoc]
              · rw [if_neg hijk', if_neg hijk', Int.mul_zero]
            · rw [if_neg hpq]
              rw [finSum_congr (g := fun _ => 0) (fun _ => by
                rw [finSum_congr (g := fun _ => 0) (fun _ => by
                  rw [finSum_congr (g := fun _ => 0) (fun _ => if_neg hpq), finSum_zero]), finSum_zero]), finSum_zero]
        _ = finSum fun p : Fin 5 => finSum fun i' : Fin 5 => finSum fun q : Fin 5 =>
              finSum fun j' : Fin 5 => finSum fun k' : Fin 5 =>
                if p.val < q.val then
                  (if i'.val < j'.val ∧ j'.val < k'.val then leviCivita5 p q i j k * leviCivita5 p q i' j' k' * f i' j' k' r else 0)
                else 0 := by
            apply finSum_congr; intro p; exact finSum_comm _
        _ = finSum fun i' : Fin 5 => finSum fun p : Fin 5 => finSum fun q : Fin 5 =>
              finSum fun j' : Fin 5 => finSum fun k' : Fin 5 =>
                if p.val < q.val then
                  (if i'.val < j'.val ∧ j'.val < k'.val then leviCivita5 p q i j k * leviCivita5 p q i' j' k' * f i' j' k' r else 0)
                else 0 := finSum_comm _
        _ = finSum fun i' : Fin 5 => finSum fun p : Fin 5 => finSum fun j' : Fin 5 =>
              finSum fun q : Fin 5 => finSum fun k' : Fin 5 =>
                if p.val < q.val then
                  (if i'.val < j'.val ∧ j'.val < k'.val then leviCivita5 p q i j k * leviCivita5 p q i' j' k' * f i' j' k' r else 0)
                else 0 := by
            apply finSum_congr; intro i'; apply finSum_congr; intro p; exact finSum_comm _
        _ = finSum fun i' : Fin 5 => finSum fun j' : Fin 5 => finSum fun p : Fin 5 =>
              finSum fun q : Fin 5 => finSum fun k' : Fin 5 =>
                if p.val < q.val then
                  (if i'.val < j'.val ∧ j'.val < k'.val then leviCivita5 p q i j k * leviCivita5 p q i' j' k' * f i' j' k' r else 0)
                else 0 := by
            apply finSum_congr; intro i'; exact finSum_comm _
        _ = finSum fun i' : Fin 5 => finSum fun j' : Fin 5 => finSum fun p : Fin 5 =>
              finSum fun k' : Fin 5 => finSum fun q : Fin 5 =>
                if p.val < q.val then
                  (if i'.val < j'.val ∧ j'.val < k'.val then leviCivita5 p q i j k * leviCivita5 p q i' j' k' * f i' j' k' r else 0)
                else 0 := by
            apply finSum_congr; intro i'; apply finSum_congr; intro j'; apply finSum_congr; intro p; exact finSum_comm _
        _ = finSum fun i' : Fin 5 => finSum fun j' : Fin 5 => finSum fun k' : Fin 5 =>
              finSum fun p : Fin 5 => finSum fun q : Fin 5 =>
                if p.val < q.val then
                  (if i'.val < j'.val ∧ j'.val < k'.val then leviCivita5 p q i j k * leviCivita5 p q i' j' k' * f i' j' k' r else 0)
                else 0 := by
            apply finSum_congr; intro i'; apply finSum_congr; intro j'; exact finSum_comm _
        _ = finSum fun i' : Fin 5 => finSum fun j' : Fin 5 => finSum fun k' : Fin 5 =>
              if i'.val < j'.val ∧ j'.val < k'.val then
                (finSum fun p : Fin 5 => finSum fun q : Fin 5 =>
                  if p.val < q.val then leviCivita5 p q i j k * leviCivita5 p q i' j' k' else 0) *
                  f i' j' k' r
              else 0 := by
            apply finSum_congr; intro i'; apply finSum_congr; intro j'; apply finSum_congr; intro k'
            by_cases hijk' : i'.val < j'.val ∧ j'.val < k'.val
            · rw [if_pos hijk']
              rw [← finSum_mul_right]; apply finSum_congr; intro p
              rw [← finSum_mul_right]; apply finSum_congr; intro q
              by_cases hpq : p.val < q.val
              · rw [if_pos hpq, if_pos hpq, if_pos hijk']
              · rw [if_neg hpq, if_neg hpq, Int.zero_mul]
            · rw [if_neg hijk']
              rw [finSum_congr (g := fun _ => 0) (fun p => by
                rw [finSum_congr (g := fun _ => 0) (fun q => by
                  by_cases hpq : p.val < q.val
                  · rw [if_pos hpq, if_neg hijk']
                  · rw [if_neg hpq])]
                exact finSum_zero)]
              exact finSum_zero
    rw [hstep1]
    have hstep2 :
        (finSum fun i' : Fin 5 => finSum fun j' : Fin 5 => finSum fun k' : Fin 5 =>
          if i'.val < j'.val ∧ j'.val < k'.val then
            (finSum fun p : Fin 5 => finSum fun q : Fin 5 =>
              if p.val < q.val then leviCivita5 p q i j k * leviCivita5 p q i' j' k' else 0) *
              f i' j' k' r
          else 0) =
        finSum fun i' : Fin 5 => finSum fun j' : Fin 5 => finSum fun k' : Fin 5 =>
          if i'.val < j'.val ∧ j'.val < k'.val then
            (if i = i' ∧ j = j' ∧ k = k' then 1
             else if i = i' ∧ j = k' ∧ k = j' then -1
             else if i = j' ∧ j = i' ∧ k = k' then -1
             else if i = j' ∧ j = k' ∧ k = i' then 1
             else if i = k' ∧ j = i' ∧ k = j' then 1
             else if i = k' ∧ j = j' ∧ k = i' then -1
             else 0) * f i' j' k' r
          else 0 := by
      apply finSum_congr; intro i'; apply finSum_congr; intro j'; apply finSum_congr; intro k'
      by_cases hijk' : i'.val < j'.val ∧ j'.val < k'.val
      · rw [if_pos hijk', if_pos hijk', hodge_ortho_3 i j k i' j' k' hijk']
      · rw [if_neg hijk', if_neg hijk']
    rw [hstep2]
    have hfin3 : ∀ (a b c : Fin 5), a.val < b.val → b.val < c.val →
        (finSum fun i' : Fin 5 => finSum fun j' : Fin 5 => finSum fun k' : Fin 5 =>
          if i'.val < j'.val ∧ j'.val < k'.val then
            (if a = i' ∧ b = j' ∧ c = k' then (1 : Int)
             else if a = i' ∧ b = k' ∧ c = j' then -1
             else if a = j' ∧ b = i' ∧ c = k' then -1
             else if a = j' ∧ b = k' ∧ c = i' then 1
             else if a = k' ∧ b = i' ∧ c = j' then 1
             else if a = k' ∧ b = j' ∧ c = i' then -1
             else 0) * f i' j' k' r
          else 0) = f a b c r := by
      intro a b c hab hbc
      rw [finSum_congr (g := fun i' => if i' = a then f a b c r else 0) (fun i' => by
        by_cases hia : i' = a
        · rw [hia, if_pos rfl]
          rw [finSum_congr (g := fun j' => if j' = b then f a b c r else 0) (fun j' => by
            by_cases hjb : j' = b
            · rw [hjb, if_pos rfl]
              rw [finSum_congr (g := fun k' => if k' = c then f a b c r else 0) (fun k' => by
                by_cases hkc : k' = c
                · rw [hkc, if_pos ⟨hab, hbc⟩, if_pos rfl, if_pos ⟨rfl, rfl, rfl⟩, Int.one_mul]
                · rw [if_neg hkc]
                  by_cases hlt : a.val < b.val ∧ b.val < k'.val
                  · rw [if_pos hlt]
                    have h1 : ¬ (a = a ∧ b = b ∧ c = k') := fun h => hkc h.2.2.symm
                    have h2 : ¬ (a = a ∧ b = k' ∧ c = b) := fun h => by have := congrArg Fin.val h.2.2; omega
                    have h3 : ¬ (a = b ∧ b = a ∧ c = k') := fun h => by have := congrArg Fin.val h.1; omega
                    have h4 : ¬ (a = b ∧ b = k' ∧ c = a) := fun h => by have := congrArg Fin.val h.1; omega
                    have h5 : ¬ (a = k' ∧ b = a ∧ c = b) := fun h => by have := congrArg Fin.val h.2.1; omega
                    have h6 : ¬ (a = k' ∧ b = b ∧ c = a) := fun h => by have := congrArg Fin.val h.2.2; omega
                    rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, Int.zero_mul]
                  · rw [if_neg hlt])]
              exact finSum_ite_eq c _
            · rw [if_neg hjb]
              rw [finSum_congr (g := fun _ => 0) (fun k' => by
                by_cases hlt : a.val < j'.val ∧ j'.val < k'.val
                · have h1 : ¬ (a = a ∧ b = j' ∧ c = k') := fun h => hjb h.2.1.symm
                  have h2 : ¬ (a = a ∧ b = k' ∧ c = j') := fun h => by
                    have h1' := congrArg Fin.val h.2.1; have h2' := congrArg Fin.val h.2.2; omega
                  have h3 : ¬ (a = j' ∧ b = a ∧ c = k') := fun h => by have := congrArg Fin.val h.1; omega
                  have h4 : ¬ (a = j' ∧ b = k' ∧ c = a) := fun h => by have := congrArg Fin.val h.1; omega
                  have h5 : ¬ (a = k' ∧ b = a ∧ c = j') := fun h => by have := congrArg Fin.val h.1; omega
                  have h6 : ¬ (a = k' ∧ b = j' ∧ c = a) := fun h => by have := congrArg Fin.val h.1; omega
                  rw [if_pos hlt, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, Int.zero_mul]
                · rw [if_neg hlt])]
              exact finSum_zero)]
          exact finSum_ite_eq b _
        · rw [if_neg hia]
          rw [finSum_congr (g := fun _ => 0) (fun j' => by
            rw [finSum_congr (g := fun _ => 0) (fun k' => by
              by_cases hlt : i'.val < j'.val ∧ j'.val < k'.val
              · have h1 : ¬ (a = i' ∧ b = j' ∧ c = k') := fun h => hia h.1.symm
                have h2 : ¬ (a = i' ∧ b = k' ∧ c = j') := fun h => hia h.1.symm
                have h3 : ¬ (a = j' ∧ b = i' ∧ c = k') := fun h => by
                  have h1' := congrArg Fin.val h.1; have h2' := congrArg Fin.val h.2.1; omega
                have h4 : ¬ (a = j' ∧ b = k' ∧ c = i') := fun h => by
                  have h1' := congrArg Fin.val h.1; have h2' := congrArg Fin.val h.2.2; omega
                have h5 : ¬ (a = k' ∧ b = i' ∧ c = j') := fun h => by
                  have h1' := congrArg Fin.val h.1; have h2' := congrArg Fin.val h.2.1; omega
                have h6 : ¬ (a = k' ∧ b = j' ∧ c = i') := fun h => by
                  have h1' := congrArg Fin.val h.1; have h2' := congrArg Fin.val h.2.2; omega
                rw [if_pos hlt, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, Int.zero_mul]
              · rw [if_neg hlt])]
            exact finSum_zero)]
          exact finSum_zero)]
      exact finSum_ite_eq a _
    have hswap01_sum : ∀ a b c : Fin 5,
        (finSum fun i' : Fin 5 => finSum fun j' : Fin 5 => finSum fun k' : Fin 5 =>
          if i'.val < j'.val ∧ j'.val < k'.val then
            (if b = i' ∧ a = j' ∧ c = k' then (1 : Int)
             else if b = i' ∧ a = k' ∧ c = j' then -1
             else if b = j' ∧ a = i' ∧ c = k' then -1
             else if b = j' ∧ a = k' ∧ c = i' then 1
             else if b = k' ∧ a = i' ∧ c = j' then 1
             else if b = k' ∧ a = j' ∧ c = i' then -1
             else 0) * f i' j' k' r
          else 0) =
        -(finSum fun i' : Fin 5 => finSum fun j' : Fin 5 => finSum fun k' : Fin 5 =>
          if i'.val < j'.val ∧ j'.val < k'.val then
            (if a = i' ∧ b = j' ∧ c = k' then (1 : Int)
             else if a = i' ∧ b = k' ∧ c = j' then -1
             else if a = j' ∧ b = i' ∧ c = k' then -1
             else if a = j' ∧ b = k' ∧ c = i' then 1
             else if a = k' ∧ b = i' ∧ c = j' then 1
             else if a = k' ∧ b = j' ∧ c = i' then -1
             else 0) * f i' j' k' r
          else 0) := by
      intro a b c
      rw [← finSum_neg]; apply finSum_congr; intro i'
      rw [← finSum_neg]; apply finSum_congr; intro j'
      rw [← finSum_neg]; apply finSum_congr; intro k'
      by_cases hlt : i'.val < j'.val ∧ j'.val < k'.val
      · rw [if_pos hlt, if_pos hlt, ← Int.neg_mul]
        congr 1
        have hcoef : ∀ (a b c i' j' k' : Fin 5), i'.val < j'.val ∧ j'.val < k'.val →
            (if b = i' ∧ a = j' ∧ c = k' then (1 : Int)
             else if b = i' ∧ a = k' ∧ c = j' then -1
             else if b = j' ∧ a = i' ∧ c = k' then -1
             else if b = j' ∧ a = k' ∧ c = i' then 1
             else if b = k' ∧ a = i' ∧ c = j' then 1
             else if b = k' ∧ a = j' ∧ c = i' then -1
             else 0) =
            -(if a = i' ∧ b = j' ∧ c = k' then (1 : Int)
              else if a = i' ∧ b = k' ∧ c = j' then -1
              else if a = j' ∧ b = i' ∧ c = k' then -1
              else if a = j' ∧ b = k' ∧ c = i' then 1
              else if a = k' ∧ b = i' ∧ c = j' then 1
              else if a = k' ∧ b = j' ∧ c = i' then -1
              else 0) := by
          intro a b c i' j' k' hlt; revert a b c i' j' k' hlt; decide
        exact hcoef a b c i' j' k' hlt
      · rw [if_neg hlt, if_neg hlt, Int.neg_zero]
    have hswap12_sum : ∀ a b c : Fin 5,
        (finSum fun i' : Fin 5 => finSum fun j' : Fin 5 => finSum fun k' : Fin 5 =>
          if i'.val < j'.val ∧ j'.val < k'.val then
            (if a = i' ∧ c = j' ∧ b = k' then (1 : Int)
             else if a = i' ∧ c = k' ∧ b = j' then -1
             else if a = j' ∧ c = i' ∧ b = k' then -1
             else if a = j' ∧ c = k' ∧ b = i' then 1
             else if a = k' ∧ c = i' ∧ b = j' then 1
             else if a = k' ∧ c = j' ∧ b = i' then -1
             else 0) * f i' j' k' r
          else 0) =
        -(finSum fun i' : Fin 5 => finSum fun j' : Fin 5 => finSum fun k' : Fin 5 =>
          if i'.val < j'.val ∧ j'.val < k'.val then
            (if a = i' ∧ b = j' ∧ c = k' then (1 : Int)
             else if a = i' ∧ b = k' ∧ c = j' then -1
             else if a = j' ∧ b = i' ∧ c = k' then -1
             else if a = j' ∧ b = k' ∧ c = i' then 1
             else if a = k' ∧ b = i' ∧ c = j' then 1
             else if a = k' ∧ b = j' ∧ c = i' then -1
             else 0) * f i' j' k' r
          else 0) := by
      intro a b c
      rw [← finSum_neg]; apply finSum_congr; intro i'
      rw [← finSum_neg]; apply finSum_congr; intro j'
      rw [← finSum_neg]; apply finSum_congr; intro k'
      by_cases hlt : i'.val < j'.val ∧ j'.val < k'.val
      · rw [if_pos hlt, if_pos hlt, ← Int.neg_mul]
        congr 1
        have hcoef : ∀ (a b c i' j' k' : Fin 5), i'.val < j'.val ∧ j'.val < k'.val →
            (if a = i' ∧ c = j' ∧ b = k' then (1 : Int)
             else if a = i' ∧ c = k' ∧ b = j' then -1
             else if a = j' ∧ c = i' ∧ b = k' then -1
             else if a = j' ∧ c = k' ∧ b = i' then 1
             else if a = k' ∧ c = i' ∧ b = j' then 1
             else if a = k' ∧ c = j' ∧ b = i' then -1
             else 0) =
            -(if a = i' ∧ b = j' ∧ c = k' then (1 : Int)
              else if a = i' ∧ b = k' ∧ c = j' then -1
              else if a = j' ∧ b = i' ∧ c = k' then -1
              else if a = j' ∧ b = k' ∧ c = i' then 1
              else if a = k' ∧ b = i' ∧ c = j' then 1
              else if a = k' ∧ b = j' ∧ c = i' then -1
              else 0) := by
          intro a b c i' j' k' hlt; revert a b c i' j' k' hlt; decide
        exact hcoef a b c i' j' k' hlt
      · rw [if_neg hlt, if_neg hlt, Int.neg_zero]
    by_cases hij : i = j
    · subst hij; rw [hf.1 i k r]; have h := hswap01_sum i i k; omega
    · by_cases hjk : j = k
      · subst hjk; rw [hf.2.1 i j r]; have h := hswap12_sum i j j; omega
      · by_cases hik : i = k
        · subst hik; rw [hf.2.2.1 i j r]
          have h1 := hswap01_sum i j i
          have h2 := hswap12_sum j i i
          omega
        · have hij_ne : i.val ≠ j.val := fun h => hij (Fin.ext h)
          have hjk_ne : j.val ≠ k.val := fun h => hjk (Fin.ext h)
          have hik_ne : i.val ≠ k.val := fun h => hik (Fin.ext h)
          by_cases h1 : i.val < j.val
          · by_cases h2 : j.val < k.val
            · exact hfin3 i j k h1 h2
            · by_cases h3 : i.val < k.val
              · rw [hswap12_sum i k j, hfin3 i k j h3 (by omega), hf.2.2.2.2 i j k]; omega
              · rw [hswap12_sum i k j, hswap01_sum k i j, hfin3 k i j (by omega) h1,
                    hf.2.2.2.1 i k j, hf.2.2.2.2 i j k]; omega
          · by_cases h2 : i.val < k.val
            · rw [hswap01_sum j i k, hfin3 j i k (by omega) h2, hf.2.2.2.1 i j k]; omega
            · by_cases h3 : j.val < k.val
              · rw [hswap01_sum j i k, hswap12_sum j k i, hfin3 j k i h3 (by omega),
                    hf.2.2.2.2 j i k, hf.2.2.2.1 i j k]; omega
              · rw [hswap01_sum j i k, hswap12_sum j k i, hswap01_sum k j i,
                    hfin3 k j i (by omega) (by omega),
                    hf.2.2.2.1 j k i, hf.2.2.2.2 j i k, hf.2.2.2.1 i j k]; omega


/-! ## Section 5: Part 3 — Split Quintic-Sextic Resolvent, Fundamental Resolvent Map & S_5 ↪ S_6 -/

private theorem ringMul_splitSextic (u v : Fin 6 → Int) (k : Fin 6) :
    ringMul splitSextic u v k = u k * v k := by
  unfold ringMul splitSextic
  rw [finSum_congr (g := fun i => if i = k then u k * v k else 0) (fun i => by
    by_cases hik : i = k
    · subst hik
      rw [finSum_congr (g := fun j => if j = i then u i * v i else 0) (fun j => by
        by_cases hji : j = i
        · subst hji; simp
        · have hij : i ≠ j := Ne.symm hji
          simp [hij, hji])]
      rw [finSum_ite_eq i, if_pos rfl]
    · rw [finSum_congr (g := fun _ => (0 : Int)) (fun j => by
        by_cases h : i = j ∧ j = k
        · exact False.elim (hik (h.1.trans h.2))
        · simp [h])]
      rw [finSum_zero, if_neg hik])]
  exact finSum_ite_eq k (u k * v k)

private theorem gramMatrix_splitQuintic : gramMatrix splitQuintic = matId 5 := by
  funext i j; revert i j; decide

private theorem gramMatrix_splitSextic : gramMatrix splitSextic = matId 6 := by
  funext i j; revert i j; decide

private theorem ringDisc_splitQuintic : ringDisc splitQuintic = 1 := by
  unfold ringDisc; rw [gramMatrix_splitQuintic]; exact matDet_id 5

private theorem ringDisc_splitSextic : ringDisc splitSextic = 1 := by
  unfold ringDisc; rw [gramMatrix_splitSextic]; exact matDet_id 6

private theorem matDet_embedSWMat : matDet 6 embedSWMat = 64 := by
  rw [matDet_succ_eq]
  have hrow0 : ∀ j : Fin 6,
      signInt j.val * embedSWMat 0 j * matDet 5 (matMinor embedSWMat 0 j) =
      if j = 0 then matDet 5 (matMinor embedSWMat 0 0) else 0 := by
    intro j
    by_cases hj : j = 0
    · subst hj
      have h0 : embedSWMat 0 0 = 1 := by decide
      rw [h0]; simp [signInt]
    · have h0 : embedSWMat 0 j = 0 := by revert j hj; decide
      rw [h0, if_neg hj]; simp
  rw [finSum_congr hrow0, finSum_ite_eq (0 : Fin 6)]
  decide

private def embedSW : RingEmbedding splitSexticResolvent splitSextic where
  mat := embedSWMat
  det_ne_zero := by rw [matDet_embedSWMat]; decide
  map_one := by funext i; revert i; decide
  map_mul := by
    intro x y
    funext k
    rw [ringMul_splitSextic]
    unfold matVec ringMul splitSexticResolvent
    dsimp only
    have hL :
        finSum (fun m : Fin 6 => embedSWMat k m *
          finSum (fun i : Fin 6 => finSum (fun j : Fin 6 => x i * y j * swStruct i j m))) =
        finSum (fun i : Fin 6 => finSum (fun j : Fin 6 =>
          x i * y j * finSum (fun m : Fin 6 => embedSWMat k m * swStruct i j m))) := by
      rw [finSum_congr (fun m => (finSum_mul_left (embedSWMat k m) _).symm), finSum_comm]
      apply finSum_congr; intro i
      rw [finSum_congr (fun m => (finSum_mul_left (embedSWMat k m) _).symm), finSum_comm]
      apply finSum_congr; intro j
      rw [← finSum_mul_left]
      apply finSum_congr; intro m; grind
    have hR :
        finSum (fun i : Fin 6 => embedSWMat k i * x i) *
        finSum (fun j : Fin 6 => embedSWMat k j * y j) =
        finSum (fun i : Fin 6 => finSum (fun j : Fin 6 =>
          x i * y j * (embedSWMat k i * embedSWMat k j))) := by
      rw [← finSum_mul_right]
      apply finSum_congr; intro i
      rw [← finSum_mul_left]
      apply finSum_congr; intro j; grind
    rw [hL, hR]
    apply finSum_congr; intro i
    apply finSum_congr; intro j
    have hcoeff : ∀ k' i' j' : Fin 6,
        finSum (fun m : Fin 6 => embedSWMat k' m * swStruct i' j' m) =
        embedSWMat k' i' * embedSWMat k' j' := by decide
    rw [hcoeff k i j]

private theorem part3_split_discs :
    ringDisc splitQuintic = 1 ∧
    ringDisc splitSextic = 1 ∧
    ringDisc splitSexticResolvent = 4096 ∧
    ringDisc splitSexticResolvent = (16 * ringDisc splitQuintic) ^ 3 ∧
    (∃ e : RingEmbedding splitSexticResolvent splitSextic,
      e.mat = embedSWMat ∧ matDet 6 e.mat = 64) := by
  have hsw : ringDisc splitSexticResolvent = 4096 := by
    have h := part1_disc_embedding 6 splitSexticResolvent splitSextic embedSW
    rw [ringDisc_splitSextic] at h
    have hd : matDet 6 embedSW.mat = 64 := matDet_embedSWMat
    rw [hd] at h; exact h
  refine ⟨ringDisc_splitQuintic, ringDisc_splitSextic, hsw, ?_, ⟨embedSW, rfl, matDet_embedSWMat⟩⟩
  rw [hsw, ringDisc_splitQuintic]; decide

private def pairEqB (a b u v : Fin 6) : Bool :=
  (u == a && v == b) || (u == b && v == a)

private def edgeInSynthemeB (r : Fin 5) (u v : Fin 6) : Bool :=
  let ((a1, b1), (a2, b2), (a3, b3)) := syntheme r
  pairEqB a1 b1 u v || pairEqB a2 b2 u v || pairEqB a3 b3 u v

private theorem pairEqB_iff (a b u v : Fin 6) :
    pairEqB a b u v = true ↔ (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
  unfold pairEqB; simp

private theorem edgeInSynthemeB_iff (r : Fin 5) (u v : Fin 6) :
    edgeInSynthemeB r u v = true ↔ edgeInSyntheme r u v := by
  unfold edgeInSynthemeB edgeInSyntheme
  dsimp only
  simp [pairEqB_iff, or_assoc]

private def findSyntheme (u v : Fin 6) : Fin 5 :=
  if edgeInSynthemeB 0 u v then 0
  else if edgeInSynthemeB 1 u v then 1
  else if edgeInSynthemeB 2 u v then 2
  else if edgeInSynthemeB 3 u v then 3
  else 4

private theorem part3_one_factorization :
    ∀ u v : Fin 6, u ≠ v → ∃ r : Fin 5, edgeInSyntheme r u v ∧ ∀ r' : Fin 5, edgeInSyntheme r' u v → r' = r := by
  have hb1 : ∀ u v : Fin 6, u ≠ v → edgeInSynthemeB (findSyntheme u v) u v = true := by decide
  have hb2 : ∀ u v : Fin 6, u ≠ v → ∀ r' : Fin 5, edgeInSynthemeB r' u v = true → r' = findSyntheme u v := by decide
  intro u v huv
  exact ⟨findSyntheme u v,
    (edgeInSynthemeB_iff _ u v).mp (hb1 u v huv),
    fun r' hr' => hb2 u v huv r' ((edgeInSynthemeB_iff r' u v).mpr hr')⟩

private theorem two_dvd_det3_of_even_row_sums
    (a11 a12 a13 a21 a22 a23 a31 a32 a33 : Int)
    (h1 : 2 ∣ a11 + a12 + a13) (h2 : 2 ∣ a21 + a22 + a23) (h3 : 2 ∣ a31 + a32 + a33) :
    2 ∣ det3 a11 a12 a13 a21 a22 a23 a31 a32 a33 := by
  rcases h1 with ⟨k1, hk1⟩
  rcases h2 with ⟨k2, hk2⟩
  rcases h3 with ⟨k3, hk3⟩
  refine ⟨k1 * (a21 * a32 - a22 * a31) - k2 * (a11 * a32 - a12 * a31) + k3 * (a11 * a22 - a12 * a21), ?_⟩
  unfold det3; grind

private theorem det3_scale_2 (a11 a12 a13 a21 a22 a23 a31 a32 a33 : Int) :
    det3 (2 * a11) (2 * a12) (2 * a13) (2 * a21) (2 * a22) (2 * a23) (2 * a31) (2 * a32) (2 * a33) =
    8 * det3 a11 a12 a13 a21 a22 a23 a31 a32 a33 := by
  unfold det3; grind

private theorem syntheme_sum_mod2 (r : Fin 5) (u : Fin 6 → Int)
    (hu0 : u 0 = 0)
    (heven : (u 1 + u 2 + u 3 + u 4 + u 5) % 2 = 0) :
    let ((a1, b1), (a2, b2), (a3, b3)) := syntheme r
    2 ∣ (u a1 - u b1) + (u a2 - u b2) + (u a3 - u b3) := by
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by revert r; decide
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · have hs : syntheme 0 = ((5, 0), (1, 4), (2, 3)) := by decide
    rw [hs]; dsimp only; rw [hu0]; omega
  · have hs : syntheme 1 = ((5, 1), (2, 0), (3, 4)) := by decide
    rw [hs]; dsimp only; rw [hu0]; omega
  · have hs : syntheme 2 = ((5, 2), (3, 1), (4, 0)) := by decide
    rw [hs]; dsimp only; rw [hu0]; omega
  · have hs : syntheme 3 = ((5, 3), (4, 2), (0, 1)) := by decide
    rw [hs]; dsimp only; rw [hu0]; omega
  · have hs : syntheme 4 = ((5, 4), (0, 3), (1, 2)) := by decide
    rw [hs]; dsimp only; rw [hu0]; omega

private theorem finSum5_expand (f : Fin 5 → Int) :
    finSum f = f 0 + f 1 + f 2 + f 3 + f 4 := by
  dsimp only [finSum, finSumAux]; grind

private theorem finSum6_expand (f : Fin 6 → Int) :
    finSum f = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  dsimp only [finSum, finSumAux]; grind

private theorem synthemeDet_div_16_of_inHyperplane (r : Fin 5) (X Y Z : Fin 6 → Int)
    (hX : inHyperplaneSubring (fun _ => true) X)
    (hY : inHyperplaneSubring (fun _ => true) Y)
    (hZ : inHyperplaneSubring (fun _ => true) Z) :
    16 ∣ synthemeDet r X Y Z := by
  let uX : Fin 6 → Int := fun i => (X i - X 0) / 2
  let uY : Fin 6 → Int := fun i => (Y i - Y 0) / 2
  let uZ : Fin 6 → Int := fun i => (Z i - Z 0) / 2
  have hXeq : ∀ a b : Fin 6, X a - X b = 2 * (uX a - uX b) := by
    intro a b; have ha := hX.1 a; have hb := hX.1 b; dsimp only [uX]; omega
  have hYeq : ∀ a b : Fin 6, Y a - Y b = 2 * (uY a - uY b) := by
    intro a b; have ha := hY.1 a; have hb := hY.1 b; dsimp only [uY]; omega
  have hZeq : ∀ a b : Fin 6, Z a - Z b = 2 * (uZ a - uZ b) := by
    intro a b; have ha := hZ.1 a; have hb := hZ.1 b; dsimp only [uZ]; omega
  have hXsum : (uX 1 + uX 2 + uX 3 + uX 4 + uX 5) % 2 = 0 := by
    have h := hX.2; rw [finSum5_expand] at h; simpa [uX] using h
  have hYsum : (uY 1 + uY 2 + uY 3 + uY 4 + uY 5) % 2 = 0 := by
    have h := hY.2; rw [finSum5_expand] at h; simpa [uY] using h
  have hZsum : (uZ 1 + uZ 2 + uZ 3 + uZ 4 + uZ 5) % 2 = 0 := by
    have h := hZ.2; rw [finSum5_expand] at h; simpa [uZ] using h
  have hX0 : uX 0 = 0 := by dsimp only [uX]; omega
  have hY0 : uY 0 = 0 := by dsimp only [uY]; omega
  have hZ0 : uZ 0 = 0 := by dsimp only [uZ]; omega
  unfold synthemeDet
  dsimp only
  rw [hXeq, hXeq, hXeq, hYeq, hYeq, hYeq, hZeq, hZeq, hZeq, det3_scale_2]
  have hd2 := two_dvd_det3_of_even_row_sums _ _ _ _ _ _ _ _ _
    (syntheme_sum_mod2 r uX hX0 hXsum)
    (syntheme_sum_mod2 r uY hY0 hYsum)
    (syntheme_sum_mod2 r uZ hZ0 hZsum)
  rcases hd2 with ⟨q, hq⟩
  exact ⟨q, by dsimp only [syntheme] at hq ⊢; rw [hq]; grind⟩

private theorem embedSWMat_inHyperplane (x : Fin 6 → Int) :
    inHyperplaneSubring (fun _ => true) (matVec embedSWMat x) := by
  have h0 : matVec embedSWMat x 0 = x 0 := by
    unfold matVec; rw [finSum6_expand]
    have e0 : embedSWMat 0 0 = 1 := by decide
    have e1 : embedSWMat 0 1 = 0 := by decide
    have e2 : embedSWMat 0 2 = 0 := by decide
    have e3 : embedSWMat 0 3 = 0 := by decide
    have e4 : embedSWMat 0 4 = 0 := by decide
    have e5 : embedSWMat 0 5 = 0 := by decide
    rw [e0, e1, e2, e3, e4, e5]; grind
  have h1 : matVec embedSWMat x 1 = x 0 + 2 * (x 1 + x 2 + x 3 + x 4 + 2 * x 5) := by
    unfold matVec; rw [finSum6_expand]
    have e0 : embedSWMat 1 0 = 1 := by decide
    have e1 : embedSWMat 1 1 = 2 := by decide
    have e2 : embedSWMat 1 2 = 2 := by decide
    have e3 : embedSWMat 1 3 = 2 := by decide
    have e4 : embedSWMat 1 4 = 2 := by decide
    have e5 : embedSWMat 1 5 = 4 := by decide
    rw [e0, e1, e2, e3, e4, e5]; grind
  have h2 : matVec embedSWMat x 2 = x 0 + 2 * x 1 := by
    unfold matVec; rw [finSum6_expand]
    have e0 : embedSWMat 2 0 = 1 := by decide
    have e1 : embedSWMat 2 1 = 2 := by decide
    have e2 : embedSWMat 2 2 = 0 := by decide
    have e3 : embedSWMat 2 3 = 0 := by decide
    have e4 : embedSWMat 2 4 = 0 := by decide
    have e5 : embedSWMat 2 5 = 0 := by decide
    rw [e0, e1, e2, e3, e4, e5]; grind
  have h3 : matVec embedSWMat x 3 = x 0 + 2 * x 2 := by
    unfold matVec; rw [finSum6_expand]
    have e0 : embedSWMat 3 0 = 1 := by decide
    have e1 : embedSWMat 3 1 = 0 := by decide
    have e2 : embedSWMat 3 2 = 2 := by decide
    have e3 : embedSWMat 3 3 = 0 := by decide
    have e4 : embedSWMat 3 4 = 0 := by decide
    have e5 : embedSWMat 3 5 = 0 := by decide
    rw [e0, e1, e2, e3, e4, e5]; grind
  have h4 : matVec embedSWMat x 4 = x 0 + 2 * x 3 := by
    unfold matVec; rw [finSum6_expand]
    have e0 : embedSWMat 4 0 = 1 := by decide
    have e1 : embedSWMat 4 1 = 0 := by decide
    have e2 : embedSWMat 4 2 = 0 := by decide
    have e3 : embedSWMat 4 3 = 2 := by decide
    have e4 : embedSWMat 4 4 = 0 := by decide
    have e5 : embedSWMat 4 5 = 0 := by decide
    rw [e0, e1, e2, e3, e4, e5]; grind
  have h5 : matVec embedSWMat x 5 = x 0 + 2 * x 4 := by
    unfold matVec; rw [finSum6_expand]
    have e0 : embedSWMat 5 0 = 1 := by decide
    have e1 : embedSWMat 5 1 = 0 := by decide
    have e2 : embedSWMat 5 2 = 0 := by decide
    have e3 : embedSWMat 5 3 = 0 := by decide
    have e4 : embedSWMat 5 4 = 2 := by decide
    have e5 : embedSWMat 5 5 = 0 := by decide
    rw [e0, e1, e2, e3, e4, e5]; grind
  constructor
  · intro i
    match i with
    | ⟨0, _⟩ => change (matVec embedSWMat x 0 - matVec embedSWMat x 0) % 2 = 0; omega
    | ⟨1, _⟩ => change (matVec embedSWMat x 1 - matVec embedSWMat x 0) % 2 = 0; rw [h1, h0]; omega
    | ⟨2, _⟩ => change (matVec embedSWMat x 2 - matVec embedSWMat x 0) % 2 = 0; rw [h2, h0]; omega
    | ⟨3, _⟩ => change (matVec embedSWMat x 3 - matVec embedSWMat x 0) % 2 = 0; rw [h3, h0]; omega
    | ⟨4, _⟩ => change (matVec embedSWMat x 4 - matVec embedSWMat x 0) % 2 = 0; rw [h4, h0]; omega
    | ⟨5, _⟩ => change (matVec embedSWMat x 5 - matVec embedSWMat x 0) % 2 = 0; rw [h5, h0]; omega
  · rw [finSum5_expand]
    change ((matVec embedSWMat x 1 - matVec embedSWMat x 0) / 2 +
            (matVec embedSWMat x 2 - matVec embedSWMat x 0) / 2 +
            (matVec embedSWMat x 3 - matVec embedSWMat x 0) / 2 +
            (matVec embedSWMat x 4 - matVec embedSWMat x 0) / 2 +
            (matVec embedSWMat x 5 - matVec embedSWMat x 0) / 2) % 2 = 0
    rw [h0, h1, h2, h3, h4, h5]; omega

private theorem sum_synthemeDet_eq_zero (X Y Z : Fin 6 → Int) :
    finSum (fun r : Fin 5 => synthemeDet r X Y Z) = 0 := by
  have hs0 : syntheme 0 = ((5, 0), (1, 4), (2, 3)) := by decide
  have hs1 : syntheme 1 = ((5, 1), (2, 0), (3, 4)) := by decide
  have hs2 : syntheme 2 = ((5, 2), (3, 1), (4, 0)) := by decide
  have hs3 : syntheme 3 = ((5, 3), (4, 2), (0, 1)) := by decide
  have hs4 : syntheme 4 = ((5, 4), (0, 3), (1, 2)) := by decide
  rw [finSum5_expand]
  unfold synthemeDet
  rw [hs0, hs1, hs2, hs3, hs4]
  unfold det3
  grind

private theorem part3_fundamental_resolvent :
    (∀ r : Fin 5, ∀ x y z : Fin 6 → Int,
      16 ∣ synthemeDet r (matVec embedSWMat x) (matVec embedSWMat y) (matVec embedSWMat z)) ∧
    (∀ x y z : Fin 6 → Int, ∀ r : Fin 5,
      splitFundamentalResolvent y x z r = -splitFundamentalResolvent x y z r ∧
      splitFundamentalResolvent x z y r = -splitFundamentalResolvent x y z r ∧
      splitFundamentalResolvent (stdBasis 0) y z r = 0) ∧
    (∀ x y z : Fin 6 → Int, finSum (splitFundamentalResolvent x y z) = 0) ∧
    (∀ v : Fin 5 → Int, finSum v = 0 →
      ∃ (a b c d : Int),
        ∀ r : Fin 5,
          v r = a * splitFundamentalResolvent (stdBasis 1) (stdBasis 4) (stdBasis 5) r +
                b * splitFundamentalResolvent (stdBasis 1) (stdBasis 3) (stdBasis 5) r +
                c * splitFundamentalResolvent (stdBasis 1) (stdBasis 3) (stdBasis 4) r +
                d * splitFundamentalResolvent (stdBasis 2) (stdBasis 3) (stdBasis 4) r) := by
  have hdiv : ∀ r : Fin 5, ∀ x y z : Fin 6 → Int,
      16 ∣ synthemeDet r (matVec embedSWMat x) (matVec embedSWMat y) (matVec embedSWMat z) :=
    fun r x y z => synthemeDet_div_16_of_inHyperplane r _ _ _
      (embedSWMat_inHyperplane x) (embedSWMat_inHyperplane y) (embedSWMat_inHyperplane z)
  refine ⟨hdiv, ?_, ?_, ?_⟩
  · intro x y z r
    have hsw1 : synthemeDet r (matVec embedSWMat y) (matVec embedSWMat x) (matVec embedSWMat z) =
        -synthemeDet r (matVec embedSWMat x) (matVec embedSWMat y) (matVec embedSWMat z) := by
      unfold synthemeDet det3; dsimp only; grind
    have hsw2 : synthemeDet r (matVec embedSWMat x) (matVec embedSWMat z) (matVec embedSWMat y) =
        -synthemeDet r (matVec embedSWMat x) (matVec embedSWMat y) (matVec embedSWMat z) := by
      unfold synthemeDet det3; dsimp only; grind
    have hzero : synthemeDet r (matVec embedSWMat (stdBasis 0)) (matVec embedSWMat y) (matVec embedSWMat z) = 0 := by
      have h1 : matVec embedSWMat (stdBasis 0) = fun _ => 1 := by funext i; revert i; decide
      rw [h1]; unfold synthemeDet det3; dsimp only; grind
    rcases hdiv r x y z with ⟨q, hq⟩
    refine ⟨?_, ?_, ?_⟩
    · unfold splitFundamentalResolvent; rw [hsw1, hq]; omega
    · unfold splitFundamentalResolvent; rw [hsw2, hq]; omega
    · unfold splitFundamentalResolvent; rw [hzero]; rfl
  · intro x y z
    rw [finSum5_expand]
    have h0 := hdiv 0 x y z; rcases h0 with ⟨q0, hq0⟩
    have h1 := hdiv 1 x y z; rcases h1 with ⟨q1, hq1⟩
    have h2 := hdiv 2 x y z; rcases h2 with ⟨q2, hq2⟩
    have h3 := hdiv 3 x y z; rcases h3 with ⟨q3, hq3⟩
    have h4 := hdiv 4 x y z; rcases h4 with ⟨q4, hq4⟩
    have hsum := sum_synthemeDet_eq_zero (matVec embedSWMat x) (matVec embedSWMat y) (matVec embedSWMat z)
    rw [finSum5_expand, hq0, hq1, hq2, hq3, hq4] at hsum
    unfold splitFundamentalResolvent
    rw [hq0, hq1, hq2, hq3, hq4]
    omega
  · intro v hv
    rw [finSum5_expand] at hv
    refine ⟨v 0, v 1, -v 1 - v 2, -v 4, ?_⟩
    have hb1 : ∀ r : Fin 5, splitFundamentalResolvent (stdBasis 1) (stdBasis 4) (stdBasis 5) r =
        if r = 0 then 1 else if r = 3 then -1 else 0 := by decide
    have hb2 : ∀ r : Fin 5, splitFundamentalResolvent (stdBasis 1) (stdBasis 3) (stdBasis 5) r =
        if r = 1 then 1 else if r = 2 then -1 else 0 := by decide
    have hb3 : ∀ r : Fin 5, splitFundamentalResolvent (stdBasis 1) (stdBasis 3) (stdBasis 4) r =
        if r = 2 then -1 else if r = 3 then 1 else 0 := by decide
    have hb4 : ∀ r : Fin 5, splitFundamentalResolvent (stdBasis 2) (stdBasis 3) (stdBasis 4) r =
        if r = 3 then 1 else if r = 4 then -1 else 0 := by decide
    intro r
    rw [hb1 r, hb2 r, hb3 r, hb4 r]
    match r with
    | ⟨0, _⟩ => change v 0 = _; simp
    | ⟨1, _⟩ => change v 1 = _; simp
    | ⟨2, _⟩ => change v 2 = _; simp; grind
    | ⟨3, _⟩ => change v 3 = _; simp; grind
    | ⟨4, _⟩ => change v 4 = _; simp

private def permId : Perm6 where
  toFun := fun i => i
  invFun := fun i => i
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private def permComp (σ τ : Perm6) : Perm6 where
  toFun := fun i => σ.toFun (τ.toFun i)
  invFun := fun i => τ.invFun (σ.invFun i)
  left_inv := fun i => by rw [σ.left_inv, τ.left_inv]
  right_inv := fun i => by rw [τ.right_inv, σ.right_inv]

private def permInv (σ : Perm6) : Perm6 where
  toFun := σ.invFun
  invFun := σ.toFun
  left_inv := σ.right_inv
  right_inv := σ.left_inv

private def permCyc : Perm6 where
  toFun := fun i => match i with
    | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 3 | ⟨3, _⟩ => 4 | ⟨4, _⟩ => 0 | ⟨5, _⟩ => 5
  invFun := fun i => match i with
    | ⟨0, _⟩ => 4 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 2 | ⟨4, _⟩ => 3 | ⟨5, _⟩ => 5
  left_inv := by decide
  right_inv := by decide

private def permSwap5 : Perm6 where
  toFun := fun i => match i with
    | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 5 | ⟨3, _⟩ => 3 | ⟨4, _⟩ => 4 | ⟨5, _⟩ => 0
  invFun := fun i => match i with
    | ⟨0, _⟩ => 5 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 3 | ⟨4, _⟩ => 4 | ⟨5, _⟩ => 2
  left_inv := by decide
  right_inv := by decide

private theorem preservesSynthemes_id : PreservesSynthemes permId :=
  fun r => ⟨r, fun _ _ => Iff.rfl⟩

private theorem preservesSynthemes_comp {σ τ : Perm6}
    (hσ : PreservesSynthemes σ) (hτ : PreservesSynthemes τ) : PreservesSynthemes (permComp σ τ) := by
  intro r
  rcases hτ r with ⟨r1, hr1⟩
  rcases hσ r1 with ⟨r2, hr2⟩
  exact ⟨r2, fun u v => (hr1 u v).trans (hr2 (τ.toFun u) (τ.toFun v))⟩

private theorem syntheme_edges_distinct (r : Fin 5) :
    let ((a1, b1), (a2, b2), (a3, b3)) := syntheme r
    a1 ≠ b1 ∧ a2 ≠ b2 ∧ a3 ≠ b3 ∧
    a1 ≠ a2 ∧ a1 ≠ b2 ∧ b1 ≠ a2 ∧ b1 ≠ b2 ∧
    a1 ≠ a3 ∧ a1 ≠ b3 ∧ b1 ≠ a3 ∧ b1 ≠ b3 ∧
    a2 ≠ a3 ∧ a2 ≠ b3 ∧ b2 ≠ a3 ∧ b2 ≠ b3 := by
  revert r; decide

private theorem preservesSynthemes_inv {σ : Perm6} (hσ : PreservesSynthemes σ) :
    PreservesSynthemes (permInv σ) := by
  intro r
  have hex_pre : ∃ r0 : Fin 5, ∀ u v : Fin 6,
      edgeInSyntheme r0 u v ↔ edgeInSyntheme r (σ.toFun u) (σ.toFun v) := by
    have he : ∃ a b : Fin 6, a ≠ b ∧ edgeInSyntheme r a b :=
      ⟨(syntheme r).1.1, (syntheme r).1.2, (syntheme_edges_distinct r).1, Or.inl (Or.inl ⟨rfl, rfl⟩)⟩
    rcases he with ⟨a, b, hab, hrab⟩
    have hne : σ.invFun a ≠ σ.invFun b := by
      intro h
      have h' : σ.toFun (σ.invFun a) = σ.toFun (σ.invFun b) := congrArg σ.toFun h
      rw [σ.right_inv, σ.right_inv] at h'
      exact hab h'
    rcases part3_one_factorization (σ.invFun a) (σ.invFun b) hne with ⟨r0, hr0, _⟩
    rcases hσ r0 with ⟨r', hr'⟩
    have hr'ab : edgeInSyntheme r' a b := by
      have := (hr' (σ.invFun a) (σ.invFun b)).mp hr0
      rw [σ.right_inv, σ.right_inv] at this
      exact this
    rcases part3_one_factorization a b hab with ⟨r_u, _, huniq⟩
    have hreq : r' = r := (huniq r' hr'ab).trans (huniq r hrab).symm
    subst hreq
    exact ⟨r0, hr'⟩
  rcases hex_pre with ⟨r0, hr0⟩
  refine ⟨r0, fun u v => ?_⟩
  have h := hr0 (σ.invFun u) (σ.invFun v)
  rw [σ.right_inv, σ.right_inv] at h
  exact h.symm

private theorem preservesSynthemes_of_bool (σ : Perm6) (img : Fin 5 → Fin 5)
    (h : ∀ r : Fin 5, ∀ u v : Fin 6, edgeInSynthemeB r u v = edgeInSynthemeB (img r) (σ.toFun u) (σ.toFun v)) :
    PreservesSynthemes σ := by
  intro r
  refine ⟨img r, fun u v => ?_⟩
  rw [← edgeInSynthemeB_iff, ← edgeInSynthemeB_iff, h r u v]

private theorem preservesSynthemes_cyc : PreservesSynthemes permCyc :=
  preservesSynthemes_of_bool permCyc
    (fun r => match r with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 3 | ⟨3, _⟩ => 4 | ⟨4, _⟩ => 0)
    (by decide)

private theorem preservesSynthemes_swap5 : PreservesSynthemes permSwap5 :=
  preservesSynthemes_of_bool permSwap5
    (fun r => match r with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 0 | ⟨3, _⟩ => 4 | ⟨4, _⟩ => 2)
    (by decide)

private def permTo (k : Fin 6) : Perm6 :=
  match k with
  | ⟨0, _⟩ => permId
  | ⟨1, _⟩ => permCyc
  | ⟨2, _⟩ => permComp permCyc permCyc
  | ⟨3, _⟩ => permComp permCyc (permComp permCyc permCyc)
  | ⟨4, _⟩ => permInv permCyc
  | ⟨5, _⟩ => permComp permSwap5 (permComp permCyc permCyc)

private theorem permTo_zero (k : Fin 6) : (permTo k).toFun 0 = k := by
  match k with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl
  | ⟨4, _⟩ => rfl
  | ⟨5, _⟩ => rfl

private theorem permTo_preserves (k : Fin 6) : PreservesSynthemes (permTo k) := by
  match k with
  | ⟨0, _⟩ => exact preservesSynthemes_id
  | ⟨1, _⟩ => exact preservesSynthemes_cyc
  | ⟨2, _⟩ => exact preservesSynthemes_comp preservesSynthemes_cyc preservesSynthemes_cyc
  | ⟨3, _⟩ =>
      exact preservesSynthemes_comp preservesSynthemes_cyc
        (preservesSynthemes_comp preservesSynthemes_cyc preservesSynthemes_cyc)
  | ⟨4, _⟩ => exact preservesSynthemes_inv preservesSynthemes_cyc
  | ⟨5, _⟩ =>
      exact preservesSynthemes_comp preservesSynthemes_swap5
        (preservesSynthemes_comp preservesSynthemes_cyc preservesSynthemes_cyc)

private theorem finSum_perm6 (σ : Perm6) (f : Fin 6 → Int) :
    finSum (fun i : Fin 6 => f (σ.toFun i)) = finSum f := by
  have h1 : finSum (fun i : Fin 6 => f (σ.toFun i)) =
      finSum (fun i : Fin 6 => finSum (fun j : Fin 6 => if j = σ.toFun i then f j else 0)) := by
    apply finSum_congr; intro i
    rw [finSum_congr (g := fun j => if j = σ.toFun i then f (σ.toFun i) else 0) (fun j => by
      by_cases hj : j = σ.toFun i
      · subst hj; simp
      · simp [hj]), finSum_ite_eq]
  rw [h1, finSum_comm]
  apply finSum_congr; intro j
  rw [finSum_congr (g := fun i : Fin 6 => if i = σ.invFun j then f j else 0) (fun i => by
    by_cases hij : i = σ.invFun j
    · subst hij; rw [if_pos (σ.right_inv j).symm, if_pos rfl]
    · have hne : j ≠ σ.toFun i := by
        intro heq; apply hij
        have := congrArg σ.invFun heq
        rw [σ.left_inv] at this; exact this.symm
      rw [if_neg hne, if_neg hij])]
  exact finSum_ite_eq (σ.invFun j) (f j)

private theorem det3_col_perm_sign (p1 p2 p3 : Fin 3)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3)
    (s1 s2 s3 : Int) (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1) (hs3 : s3 = 1 ∨ s3 = -1) :
    ∃ s : Int, (s = 1 ∨ s = -1) ∧
      ∀ (x y z : Fin 3 → Int),
        det3 (s1 * x p1) (s2 * x p2) (s3 * x p3)
             (s1 * y p1) (s2 * y p2) (s3 * y p3)
             (s1 * z p1) (s2 * z p2) (s3 * z p3) =
        s * det3 (x 0) (x 1) (x 2) (y 0) (y 1) (y 2) (z 0) (z 1) (z 2) := by
  have hbase : ∃ e : Int, (e = 1 ∨ e = -1) ∧
      ∀ (x y z : Fin 3 → Int),
        det3 (x p1) (x p2) (x p3) (y p1) (y p2) (y p3) (z p1) (z p2) (z p3) =
        e * det3 (x 0) (x 1) (x 2) (y 0) (y 1) (y 2) (z 0) (z 1) (z 2) := by
    have hfin3 : ∀ p : Fin 3, p = 0 ∨ p = 1 ∨ p = 2 := by decide
    rcases hfin3 p1 with rfl | rfl | rfl <;> rcases hfin3 p2 with rfl | rfl | rfl <;> rcases hfin3 p3 with rfl | rfl | rfl
    all_goals first
      | exact False.elim (h12 rfl)
      | exact False.elim (h13 rfl)
      | exact False.elim (h23 rfl)
      | exact ⟨1, Or.inl rfl, fun x y z => by unfold det3; grind⟩
      | exact ⟨-1, Or.inr rfl, fun x y z => by unfold det3; grind⟩
  rcases hbase with ⟨e, he, hbe⟩
  refine ⟨s1 * s2 * s3 * e, ?_, fun x y z => ?_⟩
  · rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;>
      rcases hs3 with rfl | rfl <;> rcases he with rfl | rfl <;> simp
  · have hscale :
        det3 (s1 * x p1) (s2 * x p2) (s3 * x p3)
             (s1 * y p1) (s2 * y p2) (s3 * y p3)
             (s1 * z p1) (s2 * z p2) (s3 * z p3) =
        s1 * s2 * s3 * det3 (x p1) (x p2) (x p3) (y p1) (y p2) (y p3) (z p1) (z p2) (z p3) := by
      unfold det3; grind
    rw [hscale, hbe x y z]; grind

private theorem part3_S5_in_S6 :
    (∀ i j : Fin 6, ∃ σ : Perm6, PreservesSynthemes σ ∧ σ.toFun i = j) ∧
    (∀ σ : Perm6, PreservesSynthemes σ →
      (∀ x : Fin 6 → Int,
        inHyperplaneSubring (fun _ => true) x →
        inHyperplaneSubring (fun _ => true) (fun i => x (σ.toFun i))) ∧
      (∀ r : Fin 5, ∃ r' : Fin 5, ∃ s : Int, (s = 1 ∨ s = -1) ∧
        ∀ x y z : Fin 6 → Int,
          synthemeDet r' (fun i => x (σ.invFun i)) (fun i => y (σ.invFun i)) (fun i => z (σ.invFun i)) =
            s * synthemeDet r x y z)) := by
  constructor
  · intro i j
    refine ⟨permComp (permTo j) (permInv (permTo i)),
      preservesSynthemes_comp (permTo_preserves j) (preservesSynthemes_inv (permTo_preserves i)), ?_⟩
    dsimp only [permComp, permInv]
    have h0 : (permTo i).invFun i = 0 := by
      have := congrArg (permTo i).invFun (permTo_zero i)
      rw [(permTo i).left_inv] at this; exact this.symm
    rw [h0, permTo_zero j]
  · intro σ hσ
    constructor
    · intro x hx
      let u : Fin 6 → Int := fun i => (x i - x 0) / 2
      have hxeq : ∀ i : Fin 6, x i = x 0 + 2 * u i := by
        intro i; have hi := hx.1 i; dsimp only [u]; omega
      have hu0 : u 0 = 0 := by dsimp only [u]; omega
      have husum : finSum u % 2 = 0 := by
        rw [finSum6_expand, hu0]
        have h := hx.2; rw [finSum5_expand] at h; simpa [u] using h
      constructor
      · intro i; dsimp only; rw [hxeq (σ.toFun i), hxeq (σ.toFun 0)]; omega
      · have hterm : ∀ i : Fin 5, (x (σ.toFun i.succ) - x (σ.toFun 0)) / 2 = u (σ.toFun i.succ) - u (σ.toFun 0) := by
          intro i; rw [hxeq (σ.toFun i.succ), hxeq (σ.toFun 0)]; omega
        rw [finSum_congr (g := fun i : Fin 5 => u (σ.toFun i.succ) - u (σ.toFun 0)) (fun i => by
          simp [hterm i])]
        have hsum6 := finSum_perm6 σ u
        rw [finSum6_expand] at hsum6
        rw [finSum5_expand]
        have hsum6' : u (σ.toFun 1) + u (σ.toFun 2) + u (σ.toFun 3) + u (σ.toFun 4) + u (σ.toFun 5) =
            finSum u - u (σ.toFun 0) := by
          change u (σ.toFun 0) + u (σ.toFun 1) + u (σ.toFun 2) + u (σ.toFun 3) + u (σ.toFun 4) + u (σ.toFun 5) =
            finSum u at hsum6
          omega
        change (u (σ.toFun 1) - u (σ.toFun 0) + (u (σ.toFun 2) - u (σ.toFun 0)) +
                (u (σ.toFun 3) - u (σ.toFun 0)) + (u (σ.toFun 4) - u (σ.toFun 0)) +
                (u (σ.toFun 5) - u (σ.toFun 0))) % 2 = 0
        omega
    · intro r
      rcases hσ r with ⟨r', hr'⟩
      -- Each edge (c_k, d_k) of T_{r'} pulls back via σ.invFun to an edge of T_r with a sign
      let edgesR : Fin 3 → Fin 6 × Fin 6 := fun k =>
        let ((a1, b1), (a2, b2), (a3, b3)) := syntheme r
        match k with | ⟨0, _⟩ => (a1, b1) | ⟨1, _⟩ => (a2, b2) | ⟨2, _⟩ => (a3, b3)
      let edgesR' : Fin 3 → Fin 6 × Fin 6 := fun k =>
        let ((c1, d1), (c2, d2), (c3, d3)) := syntheme r'
        match k with | ⟨0, _⟩ => (c1, d1) | ⟨1, _⟩ => (c2, d2) | ⟨2, _⟩ => (c3, d3)
      have hmatch : ∀ k : Fin 3, ∃ (p : Fin 3) (s : Int), (s = 1 ∨ s = -1) ∧
          (∀ w : Fin 6 → Int, w (σ.invFun (edgesR' k).1) - w (σ.invFun (edgesR' k).2) =
            s * (w (edgesR p).1 - w (edgesR p).2)) ∧
          ((σ.invFun (edgesR' k).1 = (edgesR p).1 ∧ σ.invFun (edgesR' k).2 = (edgesR p).2) ∨
           (σ.invFun (edgesR' k).1 = (edgesR p).2 ∧ σ.invFun (edgesR' k).2 = (edgesR p).1)) := by
        intro k
        have hmem' : edgeInSyntheme r' (edgesR' k).1 (edgesR' k).2 := by
          unfold edgeInSyntheme; dsimp only [edgesR']
          match k with
          | ⟨0, _⟩ => exact Or.inl (Or.inl ⟨rfl, rfl⟩)
          | ⟨1, _⟩ => exact Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))
          | ⟨2, _⟩ => exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        have hmem : edgeInSyntheme r (σ.invFun (edgesR' k).1) (σ.invFun (edgesR' k).2) := by
          have h := hr' (σ.invFun (edgesR' k).1) (σ.invFun (edgesR' k).2)
          rw [σ.right_inv, σ.right_inv] at h
          exact h.mpr hmem'
        unfold edgeInSyntheme at hmem
        dsimp only at hmem
        rcases hmem with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨0, 1, Or.inl rfl, fun w => by dsimp only [edgesR]; rw [h1, h2]; grind, Or.inl ⟨h1, h2⟩⟩
        · exact ⟨0, -1, Or.inr rfl, fun w => by dsimp only [edgesR]; rw [h1, h2]; grind, Or.inr ⟨h1, h2⟩⟩
        · exact ⟨1, 1, Or.inl rfl, fun w => by dsimp only [edgesR]; rw [h1, h2]; grind, Or.inl ⟨h1, h2⟩⟩
        · exact ⟨1, -1, Or.inr rfl, fun w => by dsimp only [edgesR]; rw [h1, h2]; grind, Or.inr ⟨h1, h2⟩⟩
        · exact ⟨2, 1, Or.inl rfl, fun w => by dsimp only [edgesR]; rw [h1, h2]; grind, Or.inl ⟨h1, h2⟩⟩
        · exact ⟨2, -1, Or.inr rfl, fun w => by dsimp only [edgesR]; rw [h1, h2]; grind, Or.inr ⟨h1, h2⟩⟩
      rcases hmatch 0 with ⟨p1, s1, hs1, hw1, he1⟩
      rcases hmatch 1 with ⟨p2, s2, hs2, hw2, he2⟩
      rcases hmatch 2 with ⟨p3, s3, hs3, hw3, he3⟩
      have hd' := syntheme_edges_distinct r'
      have hne_pair : ∀ (k1 k2 : Fin 3) (p : Fin 3), k1 ≠ k2 →
          ((σ.invFun (edgesR' k1).1 = (edgesR p).1 ∧ σ.invFun (edgesR' k1).2 = (edgesR p).2) ∨
           (σ.invFun (edgesR' k1).1 = (edgesR p).2 ∧ σ.invFun (edgesR' k1).2 = (edgesR p).1)) →
          ((σ.invFun (edgesR' k2).1 = (edgesR p).1 ∧ σ.invFun (edgesR' k2).2 = (edgesR p).2) ∨
           (σ.invFun (edgesR' k2).1 = (edgesR p).2 ∧ σ.invFun (edgesR' k2).2 = (edgesR p).1)) →
          False := by
        intro k1 k2 p hkne h1 h2
        have hinj : ∀ a b : Fin 6, σ.invFun a = σ.invFun b → a = b := by
          intro a b hab
          have := congrArg σ.toFun hab; rw [σ.right_inv, σ.right_inv] at this; exact this
        have hdisj : (edgesR' k1).1 ≠ (edgesR' k2).1 ∧ (edgesR' k1).1 ≠ (edgesR' k2).2 := by
          match k1, k2 with
          | ⟨0, _⟩, ⟨1, _⟩ => exact ⟨hd'.2.2.2.1, hd'.2.2.2.2.1⟩
          | ⟨0, _⟩, ⟨2, _⟩ => exact ⟨hd'.2.2.2.2.2.2.2.1, hd'.2.2.2.2.2.2.2.2.1⟩
          | ⟨1, _⟩, ⟨0, _⟩ => exact ⟨Ne.symm hd'.2.2.2.1, Ne.symm hd'.2.2.2.2.2.1⟩
          | ⟨1, _⟩, ⟨2, _⟩ => exact ⟨hd'.2.2.2.2.2.2.2.2.2.2.2.1, hd'.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
          | ⟨2, _⟩, ⟨0, _⟩ => exact ⟨Ne.symm hd'.2.2.2.2.2.2.2.1, Ne.symm hd'.2.2.2.2.2.2.2.2.2.1⟩
          | ⟨2, _⟩, ⟨1, _⟩ => exact ⟨Ne.symm hd'.2.2.2.2.2.2.2.2.2.2.2.1, Ne.symm hd'.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
          | ⟨0, _⟩, ⟨0, _⟩ => exact False.elim (hkne rfl)
          | ⟨1, _⟩, ⟨1, _⟩ => exact False.elim (hkne rfl)
          | ⟨2, _⟩, ⟨2, _⟩ => exact False.elim (hkne rfl)
        rcases h1 with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rcases h2 with ⟨hb, hc⟩ | ⟨hb, hc⟩
        · exact hdisj.1 (hinj _ _ (ha.trans hb.symm))
        · exact hdisj.2 (hinj _ _ (ha.trans hc.symm))
        · exact hdisj.2 (hinj _ _ (ha.trans hc.symm))
        · exact hdisj.1 (hinj _ _ (ha.trans hb.symm))
      have hp12 : p1 ≠ p2 := fun h => hne_pair 0 1 p1 (by decide) he1 (h ▸ he2)
      have hp13 : p1 ≠ p3 := fun h => hne_pair 0 2 p1 (by decide) he1 (h ▸ he3)
      have hp23 : p2 ≠ p3 := fun h => hne_pair 1 2 p2 (by decide) he2 (h ▸ he3)
      rcases det3_col_perm_sign p1 p2 p3 hp12 hp13 hp23 s1 s2 s3 hs1 hs2 hs3 with ⟨s, hs, hdet⟩
      refine ⟨r', s, hs, fun x y z => ?_⟩
      unfold synthemeDet
      change det3
        (x (σ.invFun (edgesR' 0).1) - x (σ.invFun (edgesR' 0).2))
        (x (σ.invFun (edgesR' 1).1) - x (σ.invFun (edgesR' 1).2))
        (x (σ.invFun (edgesR' 2).1) - x (σ.invFun (edgesR' 2).2))
        (y (σ.invFun (edgesR' 0).1) - y (σ.invFun (edgesR' 0).2))
        (y (σ.invFun (edgesR' 1).1) - y (σ.invFun (edgesR' 1).2))
        (y (σ.invFun (edgesR' 2).1) - y (σ.invFun (edgesR' 2).2))
        (z (σ.invFun (edgesR' 0).1) - z (σ.invFun (edgesR' 0).2))
        (z (σ.invFun (edgesR' 1).1) - z (σ.invFun (edgesR' 1).2))
        (z (σ.invFun (edgesR' 2).1) - z (σ.invFun (edgesR' 2).2)) =
        s * det3
          (x (edgesR 0).1 - x (edgesR 0).2) (x (edgesR 1).1 - x (edgesR 1).2) (x (edgesR 2).1 - x (edgesR 2).2)
          (y (edgesR 0).1 - y (edgesR 0).2) (y (edgesR 1).1 - y (edgesR 1).2) (y (edgesR 2).1 - y (edgesR 2).2)
          (z (edgesR 0).1 - z (edgesR 0).2) (z (edgesR 1).1 - z (edgesR 1).2) (z (edgesR 2).1 - z (edgesR 2).2)
      rw [hw1 x, hw2 x, hw3 x, hw1 y, hw2 y, hw3 y, hw1 z, hw2 z, hw3 z]
      exact hdet (fun k => x (edgesR k).1 - x (edgesR k).2)
                 (fun k => y (edgesR k).1 - y (edgesR k).2)
                 (fun k => z (edgesR k).1 - z (edgesR k).2)

/-! ## Section 6: Part 4 — Sharp Discriminant & Index Obstructions and Separating Witnesses -/

private theorem part4_disc_obstruction (dR dS : Int) (h : dS = (16 * dR) ^ 3) :
    (∃ k : Int, dS = k ^ 3) ∧ (4096 : Int) ∣ dS :=
  ⟨⟨16 * dR, h⟩, ⟨dR ^ 3, by rw [h]; grind⟩⟩

private theorem two_dvd_of_two_dvd_sq (n : Nat) (h : 2 ∣ n * n) : 2 ∣ n := by
  rcases h with ⟨k, hk⟩
  refine ⟨n / 2, ?_⟩
  have hmod : n % 2 = 0 := by
    have : (n * n) % 2 = 0 := by omega
    have hcases : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hcases with h0 | h1
    · exact h0
    · have : (n * n) % 2 = 1 := by
        have hq : n = 2 * (n / 2) + 1 := by omega
        have hsq : (2 * (n / 2) + 1) * (2 * (n / 2) + 1) = 2 * (2 * (n / 2) * (n / 2) + 2 * (n / 2)) + 1 := by grind
        rw [hq, hsq]; omega
      omega
  omega

private theorem sixtyfour_dvd_of_sq (m d : Nat) (h : m * m = 4096 * d) : 64 ∣ m := by
  have h1 : 2 ∣ m := two_dvd_of_two_dvd_sq m ⟨2048 * d, by omega⟩
  rcases h1 with ⟨m1, rfl⟩
  have h2 : 2 ∣ m1 := two_dvd_of_two_dvd_sq m1 ⟨512 * d, by grind⟩
  rcases h2 with ⟨m2, rfl⟩
  have h3 : 2 ∣ m2 := two_dvd_of_two_dvd_sq m2 ⟨128 * d, by grind⟩
  rcases h3 with ⟨m3, rfl⟩
  have h4 : 2 ∣ m3 := two_dvd_of_two_dvd_sq m3 ⟨32 * d, by grind⟩
  rcases h4 with ⟨m4, rfl⟩
  have h5 : 2 ∣ m4 := two_dvd_of_two_dvd_sq m4 ⟨8 * d, by grind⟩
  rcases h5 with ⟨m5, rfl⟩
  have h6 : 2 ∣ m5 := two_dvd_of_two_dvd_sq m5 ⟨2 * d, by grind⟩
  rcases h6 with ⟨m6, rfl⟩
  exact ⟨m6, by grind⟩

private theorem nat_sq_eq_cube_imp_cube (u d : Nat) (h : u ^ 2 = d ^ 3) : ∃ t : Nat, u = t ^ 3 := by
  by_cases hd0 : d = 0
  · subst hd0; refine ⟨0, ?_⟩
    have : u * u = 0 := by simpa [Nat.pow_succ] using h
    rcases Nat.mul_eq_zero.mp this with rfl | rfl <;> rfl
  · have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
    let g := Nat.gcd u d
    have hgpos : 0 < g := Nat.gcd_pos_of_pos_right u hdpos
    have hgu : g ∣ u := Nat.gcd_dvd_left u d
    have hgd : g ∣ d := Nat.gcd_dvd_right u d
    let a := u / g
    let b := d / g
    have hu : u = g * a := (Nat.mul_div_cancel' hgu).symm
    have hd : d = g * b := (Nat.mul_div_cancel' hgd).symm
    have hcop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hgpos
    have hmul : g ^ 2 * a ^ 2 = g ^ 2 * (g * b ^ 3) := by
      have h1 : (g * a) ^ 2 = (g * b) ^ 3 := by rw [← hu, ← hd]; exact h
      grind
    have hgsq : 0 < g ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_pos hgpos hgpos
    have ha2 : a ^ 2 = g * b ^ 3 := Nat.eq_of_mul_eq_mul_left hgsq hmul
    have hbdvd : b ∣ a * a := ⟨g * b ^ 2, by grind⟩
    have hcop_ba : Nat.Coprime b a := hcop.symm
    have hbdvd_a : b ∣ a := hcop_ba.dvd_of_dvd_mul_left hbdvd
    have hb1 : b = 1 := Nat.eq_one_of_dvd_one (by
      have : b ∣ Nat.gcd b a := Nat.dvd_gcd (Nat.dvd_refl b) hbdvd_a
      rwa [hcop_ba.gcd_eq_one] at this)
    have hga : g = a ^ 2 := by rw [hb1] at ha2; grind
    exact ⟨a, by rw [hu, hga]; grind⟩

private theorem int_natAbs_mul_self (a : Int) :
    (a.natAbs : Int) * (a.natAbs : Int) = a * a := by
  cases a with
  | ofNat n => rfl
  | negSucc n => simp [Int.natAbs]; grind

private theorem int_mul_self_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have h' := Int.mul_nonneg (a := -a) (b := -a) (by omega) (by omega)
    grind

private theorem part4_index_cube (S : RankRing 6) (e : RingEmbedding S splitSextic) :
    (∃ dR : Int, ringDisc S = (16 * dR) ^ 3) ↔
    (∃ t : Nat, t > 0 ∧ Int.natAbs (matDet 6 e.mat) = 64 * t ^ 3) := by
  have hdisc : ringDisc S = matDet 6 e.mat * matDet 6 e.mat := by
    have h := part1_disc_embedding 6 S splitSextic e
    rw [ringDisc_splitSextic, Int.mul_one] at h; exact h
  constructor
  · rintro ⟨dR, hdR⟩
    rw [hdisc] at hdR
    have hne : matDet 6 e.mat ≠ 0 := e.det_ne_zero
    let m := Int.natAbs (matDet 6 e.mat)
    have hmpos : 0 < m := Int.natAbs_pos.mpr hne
    have hmsq : (m : Int) * (m : Int) = matDet 6 e.mat * matDet 6 e.mat :=
      int_natAbs_mul_self (matDet 6 e.mat)
    have hdR_pos : 0 < dR := by
      have hpos : 0 < (16 * dR) ^ 3 := by
        rw [← hdR, ← hmsq]
        exact Int.mul_pos (Int.natCast_pos.mpr hmpos) (Int.natCast_pos.mpr hmpos)
      by_cases hle : dR ≤ 0
      · have hcube : (16 * dR) ^ 3 ≤ 0 := by
          have : 16 * dR ≤ 0 := by omega
          have hsq : 0 ≤ (16 * dR) * (16 * dR) := int_mul_self_nonneg _
          have h3 : (16 * dR) ^ 3 = (16 * dR) * ((16 * dR) * (16 * dR)) := by grind
          rw [h3]
          exact Int.mul_nonpos_of_nonpos_of_nonneg this hsq
        omega
      · omega
    let d := Int.natAbs dR
    have hd_cast : (d : Int) = dR := Int.natAbs_of_nonneg (by omega)
    have hnat_int : ((m * m : Nat) : Int) = ((4096 * d ^ 3 : Nat) : Int) := by
      rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_pow, hmsq, hdR, hd_cast]; grind
    have hnat : m * m = 4096 * d ^ 3 := Int.ofNat.inj hnat_int
    rcases sixtyfour_dvd_of_sq m (d ^ 3) hnat with ⟨u, hu⟩
    have hu2 : u ^ 2 = d ^ 3 := by
      have : 4096 * (u ^ 2) = 4096 * (d ^ 3) := by grind
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4096) this
    rcases nat_sq_eq_cube_imp_cube u d hu2 with ⟨t, rfl⟩
    have htpos : t > 0 := by
      by_cases ht0 : t = 0
      · subst ht0; simp at hu; omega
      · omega
    exact ⟨t, htpos, hu⟩
  · rintro ⟨t, _, ht⟩
    refine ⟨(t : Int) ^ 2, ?_⟩
    rw [hdisc]
    have hmsq : matDet 6 e.mat * matDet 6 e.mat = ((Int.natAbs (matDet 6 e.mat) : Int) * (Int.natAbs (matDet 6 e.mat) : Int)) :=
      (int_natAbs_mul_self (matDet 6 e.mat)).symm
    rw [hmsq, ht, Int.natCast_mul, Int.natCast_pow]; grind

private def splitSexticUnitStruct (i j k : Fin 6) : Int :=
  if i.val = 0 then (if k = j then 1 else 0)
  else if j.val = 0 then (if k = i then 1 else 0)
  else if i = j ∧ j = k then 1 else 0

private def splitSexticUnitBasis : RankRing 6 where
  c := splitSexticUnitStruct
  one := stdBasis 0
  c_comm := by decide
  c_assoc := by decide
  one_mul := by decide

private def unitBasisMat : Fin 6 → Fin 6 → Int :=
  fun row col => if col.val = 0 then 1 else if row = col then 1 else 0

private theorem matDet_unitBasisMat : matDet 6 unitBasisMat = 1 := by
  rw [matDet_succ_eq]
  have hrow0 : ∀ j : Fin 6,
      signInt j.val * unitBasisMat 0 j * matDet 5 (matMinor unitBasisMat 0 j) =
      if j = 0 then matDet 5 (matMinor unitBasisMat 0 0) else 0 := by
    intro j
    by_cases hj : j = 0
    · subst hj
      have h0 : unitBasisMat 0 0 = 1 := by decide
      rw [h0]; simp [signInt]
    · have h0 : unitBasisMat 0 j = 0 := by revert j hj; decide
      rw [h0, if_neg hj]; simp
  rw [finSum_congr hrow0, finSum_ite_eq (0 : Fin 6)]
  have hmin : matMinor unitBasisMat 0 0 = matId 5 := by funext i j; revert i j; decide
  rw [hmin]; exact matDet_id 5

private def embedUnitBasis : RingEmbedding splitSexticUnitBasis splitSextic where
  mat := unitBasisMat
  det_ne_zero := by rw [matDet_unitBasisMat]; decide
  map_one := by funext i; revert i; decide
  map_mul := by
    intro x y; funext k
    rw [ringMul_splitSextic]
    unfold matVec ringMul splitSexticUnitBasis
    dsimp only
    have hL :
        finSum (fun m : Fin 6 => unitBasisMat k m *
          finSum (fun i : Fin 6 => finSum (fun j : Fin 6 => x i * y j * splitSexticUnitStruct i j m))) =
        finSum (fun i : Fin 6 => finSum (fun j : Fin 6 =>
          x i * y j * finSum (fun m : Fin 6 => unitBasisMat k m * splitSexticUnitStruct i j m))) := by
      rw [finSum_congr (fun m => (finSum_mul_left (unitBasisMat k m) _).symm), finSum_comm]
      apply finSum_congr; intro i
      rw [finSum_congr (fun m => (finSum_mul_left (unitBasisMat k m) _).symm), finSum_comm]
      apply finSum_congr; intro j
      rw [← finSum_mul_left]
      apply finSum_congr; intro m; grind
    have hR :
        finSum (fun i : Fin 6 => unitBasisMat k i * x i) *
        finSum (fun j : Fin 6 => unitBasisMat k j * y j) =
        finSum (fun i : Fin 6 => finSum (fun j : Fin 6 =>
          x i * y j * (unitBasisMat k i * unitBasisMat k j))) := by
      rw [← finSum_mul_right]
      apply finSum_congr; intro i
      rw [← finSum_mul_left]
      apply finSum_congr; intro j; grind
    rw [hL, hR]
    apply finSum_congr; intro i
    apply finSum_congr; intro j
    have hcoeff : ∀ k' i' j' : Fin 6,
        finSum (fun m : Fin 6 => unitBasisMat k' m * splitSexticUnitStruct i' j' m) =
        unitBasisMat k' i' * unitBasisMat k' j' := by decide
    rw [hcoeff k i j]

private theorem mkContentWitness (k : Int) (hk : k ≠ 0) :
    ∃ Sk : RankRing 6,
      (∃ e : RingEmbedding Sk splitSextic, matDet 6 e.mat = k ^ 5) ∧
      ringDisc Sk = k ^ 10 := by
  rcases part1_content_scaling 5 splitSexticUnitBasis rfl k with ⟨Sk, hSc, hS1, hSdisc⟩
  have hUdisc : ringDisc splitSexticUnitBasis = 1 := by
    have h := part1_disc_embedding 6 splitSexticUnitBasis splitSextic embedUnitBasis
    dsimp only [embedUnitBasis] at h
    rw [matDet_unitBasisMat, ringDisc_splitSextic] at h; simpa using h
  rw [hUdisc, Int.mul_one] at hSdisc
  -- Embedding Sk -> splitSextic via matMul unitBasisMat (contentMat 5 k)
  let M := matMul unitBasisMat (contentMat 5 k)
  have hMdet : matDet 6 M = k ^ 5 := by
    dsimp only [M]
    rw [matDet_mul, matDet_unitBasisMat, matDet_contentMat 5 k, Int.one_mul]
  have hkne : k ^ 5 ≠ 0 := by
    intro h
    have hpow : k ^ 5 = k * (k * (k * (k * k))) := by grind
    rw [hpow] at h
    rcases Int.mul_eq_zero.mp h with h | h
    · exact hk h
    · rcases Int.mul_eq_zero.mp h with h | h
      · exact hk h
      · rcases Int.mul_eq_zero.mp h with h | h
        · exact hk h
        · rcases Int.mul_eq_zero.mp h with h | h <;> exact hk h
  have hmatVec_comp : ∀ v : Fin 6 → Int, matVec M v = matVec unitBasisMat (matVec (contentMat 5 k) v) := by
    intro v; funext i
    dsimp only [M]
    unfold matVec matMul
    rw [finSum_congr (fun j => (finSum_mul_right _ (v j)).symm), finSum_comm]
    apply finSum_congr; intro l
    rw [← finSum_mul_left]
    apply finSum_congr; intro j; grind
  have hcontent_one : matVec (contentMat 5 k) (stdBasis 0) = stdBasis 0 := by
    funext i; unfold matVec contentMat stdBasis
    rw [finSum_congr (g := fun j : Fin 6 => if j = 0 then (if i = 0 then 1 else 0) else 0) (fun j => by
      by_cases hj : j = 0
      · subst hj; by_cases hi : i = 0
        · subst hi; simp
        · simp [hi]
      · simp [hj])]
    rw [finSum_ite_eq (0 : Fin 6)]
  have hcontent_mul : ∀ x y : Fin 6 → Int,
      matVec (contentMat 5 k) (ringMul Sk x y) =
      ringMul splitSexticUnitBasis (matVec (contentMat 5 k) x) (matVec (contentMat 5 k) y) := by
    intro x y; funext m
    have hcv : ∀ v : Fin 6 → Int, ∀ j : Fin 6,
        matVec (contentMat 5 k) v j = if j.val = 0 then v j else k * v j := by
      intro v j; unfold matVec contentMat
      rw [finSum_congr (g := fun l : Fin 6 => if l = j then (if j.val = 0 then v j else k * v j) else 0) (fun l => by
        by_cases hlj : l = j
        · subst hlj; by_cases hj0 : l.val = 0 <;> simp [hj0]
        · have hjl : j ≠ l := Ne.symm hlj; simp [hjl, hlj])]
      exact finSum_ite_eq j _
    rw [hcv]
    unfold ringMul; rw [hSc]
    have hL :
        (if m.val = 0 then finSum (fun i : Fin 6 => finSum (fun j : Fin 6 => x i * y j * contentStruct splitSexticUnitBasis k i j m))
         else k * finSum (fun i : Fin 6 => finSum (fun j : Fin 6 => x i * y j * contentStruct splitSexticUnitBasis k i j m))) =
        finSum (fun i : Fin 6 => finSum (fun j : Fin 6 =>
          x i * y j * (if m.val = 0 then contentStruct splitSexticUnitBasis k i j m
                       else k * contentStruct splitSexticUnitBasis k i j m))) := by
      by_cases hm0 : m.val = 0
      · rw [if_pos hm0]; apply finSum_congr; intro i; apply finSum_congr; intro j; rw [if_pos hm0]
      · rw [if_neg hm0, ← finSum_mul_left]
        apply finSum_congr; intro i; rw [← finSum_mul_left]
        apply finSum_congr; intro j; rw [if_neg hm0]; grind
    rw [hL]
    apply finSum_congr; intro i
    apply finSum_congr; intro j
    rw [hcv x i, hcv y j]
    unfold contentStruct
    have h0m : ∀ j' m' : Fin 6, splitSexticUnitBasis.c 0 j' m' = if m' = j' then 1 else 0 := by decide
    have hm0' : ∀ i' m' : Fin 6, splitSexticUnitBasis.c i' 0 m' = if m' = i' then 1 else 0 := by decide
    by_cases hi0 : i.val = 0
    · have hi : i = 0 := Fin.ext hi0; subst hi
      have h0v : (0 : Fin 6).val = 0 := rfl
      rw [if_pos h0v, if_pos h0v, h0m j m]
      by_cases hj0 : j.val = 0
      · have hj : j = 0 := Fin.ext hj0; subst hj
        by_cases hm0 : m.val = 0
        · have hm : m = 0 := Fin.ext hm0; subst hm; simp
        · have hm : m ≠ 0 := fun h => hm0 (congrArg Fin.val h); simp [hm0, hm]
      · by_cases hmj : m = j
        · subst hmj; simp [hj0]; grind
        · by_cases hm0 : m.val = 0 <;> simp [hj0, hmj, hm0]
    · by_cases hj0 : j.val = 0
      · have hj : j = 0 := Fin.ext hj0; subst hj
        have h0v : (0 : Fin 6).val = 0 := rfl
        rw [if_neg hi0, if_pos h0v, hm0' i m]
        by_cases hmi : m = i
        · subst hmi; simp [hi0]; grind
        · by_cases hm0 : m.val = 0 <;> simp [hi0, hmi, hm0]
      · rw [if_neg hi0, if_neg hj0]
        by_cases hm0 : m.val = 0
        · rw [if_pos hm0, if_pos hm0]; grind
        · rw [if_neg hm0, if_neg hm0]; grind
  let eSk : RingEmbedding Sk splitSextic := {
    mat := M
    det_ne_zero := by rw [hMdet]; exact hkne
    map_one := by rw [hS1, hmatVec_comp, hcontent_one]; exact embedUnitBasis.map_one
    map_mul := fun x y => by
      have hmul := embedUnitBasis.map_mul (matVec (contentMat 5 k) x) (matVec (contentMat 5 k) y)
      dsimp only [embedUnitBasis] at hmul
      rw [hmatVec_comp, hcontent_mul, hmul, ← hmatVec_comp, ← hmatVec_comp]
  }
  exact ⟨Sk, ⟨eSk, hMdet⟩, hSdisc⟩

private theorem part4_witnesses :
    (¬ ∃ dR : Int, ringDisc splitSextic = (16 * dR) ^ 3) ∧
    (∃ S2 : RankRing 6, (∃ e : RingEmbedding S2 splitSextic, matDet 6 e.mat = 32) ∧
      ringDisc S2 = 1024 ∧ ¬ ∃ dR : Int, ringDisc S2 = (16 * dR) ^ 3) ∧
    (∃ S4 : RankRing 6, (∃ e : RingEmbedding S4 splitSextic, matDet 6 e.mat = 1024) ∧
      ringDisc S4 = 1048576 ∧ (4096 : Int) ∣ ringDisc S4 ∧
      ¬ ∃ dR : Int, ringDisc S4 = (16 * dR) ^ 3) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨dR, h⟩
    rw [ringDisc_splitSextic] at h
    have h4096 : (4096 : Int) ∣ 1 := (part4_disc_obstruction dR 1 h).2
    rcases h4096 with ⟨q, hq⟩; omega
  · rcases mkContentWitness 2 (by decide) with ⟨S2, ⟨e2, he2⟩, hd2⟩
    refine ⟨S2, ⟨e2, he2⟩, hd2, ?_⟩
    rintro ⟨dR, h⟩
    rw [hd2] at h
    have h4096 : (4096 : Int) ∣ 1024 := (part4_disc_obstruction dR 1024 h).2
    rcases h4096 with ⟨q, hq⟩; omega
  · rcases mkContentWitness 4 (by decide) with ⟨S4, ⟨e4, he4⟩, hd4⟩
    refine ⟨S4, ⟨e4, he4⟩, hd4, ⟨256, by rw [hd4]; decide⟩, ?_⟩
    rintro ⟨dR, h⟩
    rw [hd4] at h
    have hcube : dR * dR * dR = 256 := by
      have : 4096 * (dR * dR * dR) = 4096 * 256 := by grind
      omega
    by_cases hle : dR ≤ 6
    · by_cases hge : dR ≥ 0
      · have : dR = 0 ∨ dR = 1 ∨ dR = 2 ∨ dR = 3 ∨ dR = 4 ∨ dR = 5 ∨ dR = 6 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      · have hneg : dR * dR * dR ≤ 0 := by
          have hsq : 0 ≤ dR * dR := int_mul_self_nonneg dR
          exact Int.mul_nonpos_of_nonneg_of_nonpos hsq (by omega)
        omega
    · have hge7 : 7 ≤ dR := by omega
      have h1 : 49 ≤ dR * dR := by
        have : 7 * 7 ≤ dR * dR := Int.mul_le_mul hge7 hge7 (by decide) (by omega)
        exact this
      have h2 : 343 ≤ dR * dR * dR := by
        have : 49 * 7 ≤ dR * dR * dR := Int.mul_le_mul h1 hge7 (by decide) (by omega)
        exact this
      omega

/-! ## Section 7: Part 5 — Exact Uniqueness Among All 31 Index-64 Hyperplane Subrings -/

private theorem matDet_hyperplaneBasisMat (c : Fin 5 → Bool) (p : Fin 5) :
    matDet 6 (hyperplaneBasisMat c p) = 64 := by
  rw [matDet_succ_eq]
  have hrow0 : ∀ j : Fin 6,
      signInt j.val * hyperplaneBasisMat c p 0 j *
        matDet 5 (matMinor (hyperplaneBasisMat c p) 0 j) =
      if j = 0 then matDet 5 (matMinor (hyperplaneBasisMat c p) 0 0) else 0 := by
    intro j
    by_cases hj : j = 0
    · subst hj
      have h0 : hyperplaneBasisMat c p 0 0 = 1 := by unfold hyperplaneBasisMat; simp
      rw [h0]; simp [signInt]
    · have hjv : j.val ≠ 0 := fun h => hj (Fin.ext h)
      have h0 : hyperplaneBasisMat c p 0 j = 0 := by
        unfold hyperplaneBasisMat
        rw [if_neg hjv]
        by_cases hjp : j.val = p.val + 1
        · rw [if_pos hjp]; simp
        · rw [if_neg hjp]
          have h0j : (0 : Fin 6).val ≠ j.val := Ne.symm hjv
          have h0p : (0 : Fin 6).val ≠ p.val + 1 := by omega
          rw [if_neg h0j, if_neg h0p]
      rw [h0, if_neg hj]; simp
  rw [finSum_congr hrow0, finSum_ite_eq (0 : Fin 6)]
  let M := matMinor (hyperplaneBasisMat c p) 0 0
  change matDet 5 M = 64
  rw [← matDet_transpose M, matDet_expand_row (matTranspose M) p]
  have hskip0 : ∀ i : Fin 5, skipIdx (0 : Fin 6) i = i.succ := by
    intro i; apply Fin.ext; unfold skipIdx; simp
  have hrowp : ∀ j : Fin 5,
      signInt (p.val + j.val) * matTranspose M p j *
        matDet 4 (matMinor (matTranspose M) p j) =
      if j = p then 4 * matDet 4 (matMinor (matTranspose M) p p) else 0 := by
    intro j
    by_cases hjp : j = p
    · subst hjp
      have hpp : matTranspose M j j = 4 := by
        dsimp only [matTranspose, M, matMinor]
        rw [hskip0]
        unfold hyperplaneBasisMat
        simp
      have heven : (j.val + j.val) % 2 = 0 := by omega
      unfold signInt
      rw [if_pos heven, if_pos rfl, hpp, Int.one_mul]
    · have hval : matTranspose M p j = 0 := by
        dsimp only [matTranspose, M, matMinor]
        rw [hskip0, hskip0]
        unfold hyperplaneBasisMat
        have hne : j.val ≠ p.val := fun h => hjp (Fin.ext h)
        simp [hne]
      rw [hval, if_neg hjp]; simp
  rw [finSum_congr hrowp, finSum_ite_eq p]
  have hdiag : matMinor (matTranspose M) p p = fun i j : Fin 4 => if i = j then (2 : Int) else 0 := by
    funext i j
    dsimp only [matMinor, matTranspose, M]
    rw [hskip0, hskip0]
    unfold hyperplaneBasisMat
    have hi_ne : (skipIdx p i).val ≠ p.val := by
      unfold skipIdx; split <;> (simp; omega)
    have hj_ne : (skipIdx p j).val ≠ p.val := by
      unfold skipIdx; split <;> (simp; omega)
    have hi1 : (skipIdx p i).succ.val ≠ 0 := by simp
    have hi2 : (skipIdx p i).succ.val ≠ p.val + 1 := by simp [hi_ne]
    have hj2 : (skipIdx p j).succ.val ≠ p.val + 1 := by simp [hj_ne]
    rw [if_neg hi1, if_neg hi2]
    by_cases hij : i = j
    · subst hij; rw [if_pos rfl, if_pos rfl]
    · have hskip_ne : (skipIdx p j).succ.val ≠ (skipIdx p i).succ.val := by
        intro heq
        have h1 : skipIdx p j = skipIdx p i := Fin.ext (by simp at heq; exact heq)
        have h2 : j = i := by
          unfold skipIdx at h1
          split at h1 <;> split at h1 <;> (apply Fin.ext; simp at h1; omega)
        exact hij h2.symm
      rw [if_neg hskip_ne, if_neg hj2, if_neg hij]
  rw [hdiag, matDet_const_diag 4 2]
  decide

private theorem hyperplane_subring_props (c : Fin 5 → Bool) (p : Fin 5) (hp : c p = true) :
    inHyperplaneSubring c (fun _ => 1) ∧
    (∀ x y : Fin 6 → Int, inHyperplaneSubring c x → inHyperplaneSubring c y →
      inHyperplaneSubring c (fun i => x i + y i) ∧
      inHyperplaneSubring c (fun i => x i * y i)) ∧
    Int.natAbs (matDet 6 (hyperplaneBasisMat c p)) = 64 ∧
    (∀ v : Fin 6 → Int, inHyperplaneSubring c (matVec (hyperplaneBasisMat c p) v)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro _; dsimp only; rfl
    · rw [finSum_congr (g := fun _ => (0 : Int)) (fun i => by dsimp only; cases c i <;> rfl), finSum_zero]; rfl
  · intro x y hx hy
    let ux : Fin 6 → Int := fun i => (x i - x 0) / 2
    let uy : Fin 6 → Int := fun i => (y i - y 0) / 2
    have hxeq : ∀ i : Fin 6, x i = x 0 + 2 * ux i := by
      intro i; have h := hx.1 i; dsimp only [ux]; omega
    have hyeq : ∀ i : Fin 6, y i = y 0 + 2 * uy i := by
      intro i; have h := hy.1 i; dsimp only [uy]; omega
    constructor
    · constructor
      · intro i; dsimp only; rw [hxeq i, hyeq i]; omega
      · have hsplit :
            finSum (fun i : Fin 5 => if c i then (x i.succ + y i.succ - (x 0 + y 0)) / 2 else 0) =
            finSum (fun i : Fin 5 => if c i then ux i.succ else 0) +
            finSum (fun i : Fin 5 => if c i then uy i.succ else 0) := by
          rw [← finSum_add]
          apply finSum_congr; intro i
          by_cases hci : c i = true
          · rw [if_pos hci, if_pos hci, if_pos hci, hxeq i.succ, hyeq i.succ]; omega
          · rw [if_neg hci, if_neg hci, if_neg hci]; rfl
        rw [hsplit]
        have h1 := hx.2; have h2 := hy.2
        dsimp only [ux, uy]; omega
    · constructor
      · intro i; dsimp only; rw [hxeq i, hyeq i]
        have hmul : (x 0 + 2 * ux i) * (y 0 + 2 * uy i) - x 0 * y 0 =
            2 * (x 0 * uy i + y 0 * ux i + 2 * ux i * uy i) := by grind
        rw [hmul]; omega
      · have hsplit :
            finSum (fun i : Fin 5 => if c i then (x i.succ * y i.succ - x 0 * y 0) / 2 else 0) =
            y 0 * finSum (fun i : Fin 5 => if c i then ux i.succ else 0) +
            x 0 * finSum (fun i : Fin 5 => if c i then uy i.succ else 0) +
            2 * finSum (fun i : Fin 5 => if c i then ux i.succ * uy i.succ else 0) := by
          rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_mul_left, ← finSum_add, ← finSum_add]
          apply finSum_congr; intro i
          by_cases hci : c i = true
          · rw [if_pos hci, if_pos hci, if_pos hci, if_pos hci, hxeq i.succ, hyeq i.succ]
            have hnum : (x 0 + 2 * ux i.succ) * (y 0 + 2 * uy i.succ) - x 0 * y 0 =
                2 * (y 0 * ux i.succ + x 0 * uy i.succ + 2 * (ux i.succ * uy i.succ)) := by grind
            rw [hnum]; omega
          · rw [if_neg hci, if_neg hci, if_neg hci, if_neg hci]; grind
        rw [hsplit]
        have h1 := hx.2; have h2 := hy.2
        dsimp only [ux, uy]
        have he1 : 2 ∣ finSum (fun i : Fin 5 => if c i = true then (x i.succ - x 0) / 2 else 0) :=
          Int.dvd_of_emod_eq_zero h1
        have he2 : 2 ∣ finSum (fun i : Fin 5 => if c i = true then (y i.succ - y 0) / 2 else 0) :=
          Int.dvd_of_emod_eq_zero h2
        rcases he1 with ⟨q1, hq1⟩
        rcases he2 with ⟨q2, hq2⟩
        rw [hq1, hq2]
        have h2 : y 0 * (2 * q1) + x 0 * (2 * q2) +
            2 * finSum (fun i : Fin 5 => if c i = true then (x i.succ - x 0) / 2 * ((y i.succ - y 0) / 2) else 0) =
            2 * (y 0 * q1 + x 0 * q2 +
              finSum (fun i : Fin 5 => if c i = true then (x i.succ - x 0) / 2 * ((y i.succ - y 0) / 2) else 0)) := by grind
        rw [h2]; omega
  · rw [matDet_hyperplaneBasisMat c p]; rfl
  · intro v
    have hv0 : matVec (hyperplaneBasisMat c p) v 0 = v 0 := by
      unfold matVec
      rw [finSum_congr (g := fun j : Fin 6 => if j = 0 then v 0 else 0) (fun j => by
        by_cases hj : j = 0
        · subst hj; unfold hyperplaneBasisMat; simp
        · have hjv : j.val ≠ 0 := fun h => hj (Fin.ext h)
          have h0 : hyperplaneBasisMat c p 0 j = 0 := by
            unfold hyperplaneBasisMat
            rw [if_neg hjv]
            by_cases hjp : j.val = p.val + 1
            · rw [if_pos hjp]; simp
            · rw [if_neg hjp]
              have h0j : (0 : Fin 6).val ≠ j.val := Ne.symm hjv
              have h0p : (0 : Fin 6).val ≠ p.val + 1 := by omega
              rw [if_neg h0j, if_neg h0p]
          rw [h0, if_neg hj]; simp)]
      exact finSum_ite_eq (0 : Fin 6) (v 0)
    have hvk : ∀ k : Fin 5, k ≠ p → matVec (hyperplaneBasisMat c p) v k.succ = v 0 + 2 * v k.succ := by
      intro k hkp
      unfold matVec
      rw [finSum_succ_first]
      have h0 : hyperplaneBasisMat c p k.succ 0 = 1 := by unfold hyperplaneBasisMat; simp
      rw [h0, Int.one_mul]
      congr 1
      rw [finSum_congr (g := fun j : Fin 5 => if j = k then 2 * v k.succ else 0) (fun j => by
        by_cases hjk : j = k
        · subst hjk
          have h2 : hyperplaneBasisMat c p j.succ j.succ = 2 := by
            unfold hyperplaneBasisMat
            have h1 : j.succ.val ≠ 0 := by simp
            have h2' : j.succ.val ≠ p.val + 1 := fun h => hkp (Fin.ext (by simp at h; exact h))
            rw [if_neg h1, if_neg h2', if_pos rfl]
          rw [h2, if_pos rfl]
        · have h0' : hyperplaneBasisMat c p k.succ j.succ = 0 := by
            unfold hyperplaneBasisMat
            have h1 : j.succ.val ≠ 0 := by simp
            rw [if_neg h1]
            by_cases hjp : j.succ.val = p.val + 1
            · rw [if_pos hjp]
              have hkp' : k.succ.val ≠ p.val + 1 := fun h => hkp (Fin.ext (by simp at h; exact h))
              rw [if_neg hkp']
            · rw [if_neg hjp]
              have hkj : k.succ.val ≠ j.succ.val := fun h => hjk (Fin.ext (by simp at h; exact h.symm))
              have hkp' : k.succ.val ≠ p.val + 1 := fun h => hkp (Fin.ext (by simp at h; exact h))
              rw [if_neg hkj, if_neg hkp']
          rw [h0', if_neg hjk]; simp)]
      exact finSum_ite_eq k (2 * v k.succ)
    have hvp : matVec (hyperplaneBasisMat c p) v p.succ =
        v 0 + 4 * v p.succ +
        2 * finSum (fun j : Fin 5 => if j = p then 0 else if c j then v j.succ else 0) := by
      unfold matVec
      rw [finSum_succ_first]
      have h0 : hyperplaneBasisMat c p p.succ 0 = 1 := by unfold hyperplaneBasisMat; simp
      rw [h0, Int.one_mul, Int.add_assoc]
      congr 1
      rw [← finSum_mul_left]
      have hsplit : finSum (fun j : Fin 5 => hyperplaneBasisMat c p p.succ j.succ * v j.succ) =
          finSum (fun j : Fin 5 =>
            (if j = p then 4 * v p.succ else 0) +
            (2 * if j = p then 0 else if c j = true then v j.succ else 0)) := by
        apply finSum_congr; intro j
        by_cases hjp : j = p
        · subst hjp
          have h4 : hyperplaneBasisMat c j j.succ j.succ = 4 := by
            unfold hyperplaneBasisMat; simp
          rw [h4, if_pos rfl, if_pos rfl]; omega
        · have hvj : hyperplaneBasisMat c p p.succ j.succ = if c j then 2 else 0 := by
            unfold hyperplaneBasisMat
            have h1 : j.succ.val ≠ 0 := by simp
            have h2 : j.succ.val ≠ p.val + 1 := fun h => hjp (Fin.ext (by simp at h; exact h))
            have h3 : p.succ.val ≠ j.succ.val := fun h => hjp (Fin.ext (by simp at h; exact h.symm))
            have h4 : p.succ.val = p.val + 1 := by simp
            rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4]
            rfl
          rw [hvj, if_neg hjp, if_neg hjp]
          cases c j <;> simp
      rw [hsplit, finSum_add, finSum_ite_eq p]
    constructor
    · intro i
      match i with
      | ⟨0, _⟩ => change (matVec (hyperplaneBasisMat c p) v 0 - matVec (hyperplaneBasisMat c p) v 0) % 2 = 0; omega
      | ⟨k + 1, hk⟩ =>
        let kf : Fin 5 := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
        have hkeq : (⟨k + 1, hk⟩ : Fin 6) = kf.succ := rfl
        rw [hkeq, hv0]
        by_cases hkp : kf = p
        · subst hkp; rw [hvp]; omega
        · rw [hvk kf hkp]; omega
    · let S := finSum (fun j : Fin 5 => if j = p then 0 else if c j = true then v j.succ else 0)
      have hsum :
          finSum (fun i : Fin 5 => if c i = true then (matVec (hyperplaneBasisMat c p) v i.succ - matVec (hyperplaneBasisMat c p) v 0) / 2 else 0) =
          (2 * v p.succ + S) + S := by
        have hterm : ∀ i : Fin 5,
            (if c i = true then (matVec (hyperplaneBasisMat c p) v i.succ - matVec (hyperplaneBasisMat c p) v 0) / 2 else 0) =
            (if i = p then 2 * v p.succ + S else 0) +
            (if i = p then 0 else if c i = true then v i.succ else 0) := by
          intro i
          by_cases hip : i = p
          · subst hip; rw [if_pos hp, if_pos rfl, if_pos rfl, hvp, hv0]; dsimp only [S]; omega
          · rw [if_neg hip, if_neg hip, hvk i hip, hv0]
            cases c i <;> simp; omega
        rw [finSum_congr hterm, finSum_add, finSum_ite_eq p]
      rw [hsum]; omega

private def witnessVec (c : Fin 5 → Bool) (p j : Fin 5) : Fin 6 → Int :=
  if c j then fun i => (if i = j.succ then 2 else 0) + (if i = p.succ then 2 else 0)
  else fun i => if i = j.succ then 2 else 0

private theorem witnessVec_inHyperplane (c : Fin 5 → Bool) (p j : Fin 5) (hp : c p = true) :
    inHyperplaneSubring c (witnessVec c p j) := by
  unfold witnessVec
  by_cases hcj : c j = true
  · rw [if_pos hcj]
    have h0 : ((if (0 : Fin 6) = j.succ then (2 : Int) else 0) +
               (if (0 : Fin 6) = p.succ then 2 else 0)) = 0 := by
      have h1 : (0 : Fin 6) ≠ j.succ := Fin.succ_ne_zero j |>.symm
      have h2 : (0 : Fin 6) ≠ p.succ := Fin.succ_ne_zero p |>.symm
      rw [if_neg h1, if_neg h2]; rfl
    constructor
    · intro i; dsimp only; rw [h0]; split <;> split <;> omega
    · have hsum :
          finSum (fun i : Fin 5 => if c i = true then
            ((if i.succ = j.succ then (2 : Int) else 0) + (if i.succ = p.succ then 2 else 0) -
             ((if (0 : Fin 6) = j.succ then 2 else 0) + (if (0 : Fin 6) = p.succ then 2 else 0))) / 2 else 0) =
          finSum (fun i : Fin 5 => if i = j then (1 : Int) else 0) +
          finSum (fun i : Fin 5 => if i = p then (1 : Int) else 0) := by
        rw [← finSum_add]
        apply finSum_congr; intro i
        rw [h0]
        by_cases hij : i = j
        · subst hij; rw [if_pos hcj, if_pos rfl, if_pos rfl]
          by_cases hip : i = p
          · subst hip; rw [if_pos rfl, if_pos rfl]; decide
          · have hsne : i.succ ≠ p.succ := fun h => hip (Fin.succ_inj.mp h)
            rw [if_neg hsne, if_neg hip]; decide
        · have hsne_j : i.succ ≠ j.succ := fun h => hij (Fin.succ_inj.mp h)
          rw [if_neg hsne_j, if_neg hij]
          by_cases hip : i = p
          · subst hip; rw [if_pos hp, if_pos rfl, if_pos rfl]; decide
          · have hsne_p : i.succ ≠ p.succ := fun h => hip (Fin.succ_inj.mp h)
            rw [if_neg hsne_p, if_neg hip]
            cases c i <;> decide
      rw [hsum, finSum_ite_eq j, finSum_ite_eq p]; decide
  · rw [if_neg hcj]
    have h0 : (if (0 : Fin 6) = j.succ then (2 : Int) else 0) = 0 :=
      if_neg (Fin.succ_ne_zero j).symm
    constructor
    · intro i; dsimp only; rw [h0]; split <;> omega
    · rw [finSum_congr (g := fun _ => (0 : Int)) (fun i => by
        dsimp only; rw [h0]
        by_cases hij : i = j
        · subst hij; rw [if_neg hcj]
        · have hsne : i.succ ≠ j.succ := fun h => hij (Fin.succ_inj.mp h)
          rw [if_neg hsne]; cases c i <;> decide), finSum_zero]; rfl

private def findWitness (k p : Fin 5) : Fin 5 × Fin 5 × Fin 5 :=
  match k.val, p.val with
  | 0, 1 => (4, 2, 3)
  | 0, 2 => (2, 1, 3)
  | 0, 3 => (0, 1, 4)
  | 0, 4 => (1, 1, 2)
  | 1, 0 => (4, 2, 3)
  | 1, 2 => (0, 0, 4)
  | 1, 3 => (3, 0, 2)
  | 1, 4 => (2, 0, 3)
  | 2, 0 => (2, 1, 3)
  | 2, 1 => (0, 0, 4)
  | 2, 3 => (1, 0, 1)
  | 2, 4 => (3, 0, 1)
  | 3, 0 => (0, 1, 4)
  | 3, 1 => (3, 0, 2)
  | 3, 2 => (1, 0, 1)
  | 3, 4 => (4, 0, 2)
  | 4, 0 => (1, 1, 2)
  | 4, 1 => (2, 0, 3)
  | 4, 2 => (3, 0, 1)
  | 4, 3 => (4, 0, 2)
  | _, _ => (0, 0, 0)

private theorem witness_det_not_div16 (k p : Fin 5) (hkp : k ≠ p) :
    ∃ (r : Fin 5) (j2 j3 : Fin 5),
      ∀ (b2 b3 : Bool),
        let x : Fin 6 → Int := fun i => if i = k.succ then 2 else 0
        let y : Fin 6 → Int := if b2 then fun i => (if i = j2.succ then 2 else 0) + (if i = p.succ then 2 else 0)
                               else fun i => if i = j2.succ then 2 else 0
        let z : Fin 6 → Int := if b3 then fun i => (if i = j3.succ then 2 else 0) + (if i = p.succ then 2 else 0)
                               else fun i => if i = j3.succ then 2 else 0
        synthemeDet r x y z = 8 ∨ synthemeDet r x y z = -8 := by
  refine ⟨(findWitness k p).1, (findWitness k p).2.1, (findWitness k p).2.2, ?_⟩
  intro b2 b3
  revert k p hkp b2 b3; decide

private theorem part5_uniqueness (c : Fin 5 → Bool) (p : Fin 5) (hp : c p = true) :
    ((inHyperplaneSubring c (fun _ => 1) ∧
      (∀ x y : Fin 6 → Int, inHyperplaneSubring c x → inHyperplaneSubring c y →
        inHyperplaneSubring c (fun i => x i + y i) ∧
        inHyperplaneSubring c (fun i => x i * y i)) ∧
      Int.natAbs (matDet 6 (hyperplaneBasisMat c p)) = 64 ∧
      (∀ v : Fin 6 → Int, inHyperplaneSubring c (matVec (hyperplaneBasisMat c p) v))) ∧
    ((∀ r : Fin 5, ∀ x y z : Fin 6 → Int,
        inHyperplaneSubring c x → inHyperplaneSubring c y → inHyperplaneSubring c z →
        16 ∣ synthemeDet r x y z) ↔ (∀ i : Fin 5, c i = true))) := by
  refine ⟨hyperplane_subring_props c p hp, ?_⟩
  constructor
  · intro hall i
    cases hci : c i
    · have hip : i ≠ p := fun h => by rw [h, hp] at hci; cases hci
      rcases witness_det_not_div16 i p hip with ⟨r, j2, j3, hdet⟩
      have hx : inHyperplaneSubring c (witnessVec c p i) := witnessVec_inHyperplane c p i hp
      have hy : inHyperplaneSubring c (witnessVec c p j2) := witnessVec_inHyperplane c p j2 hp
      have hz : inHyperplaneSubring c (witnessVec c p j3) := witnessVec_inHyperplane c p j3 hp
      have hdiv := hall r (witnessVec c p i) (witnessVec c p j2) (witnessVec c p j3) hx hy hz
      have hwx : witnessVec c p i = fun a => if a = i.succ then 2 else 0 := by
        unfold witnessVec; rw [hci]; rfl
      have hwy : witnessVec c p j2 =
          (if c j2 then fun a => (if a = j2.succ then 2 else 0) + (if a = p.succ then 2 else 0)
           else fun a => if a = j2.succ then 2 else 0) := rfl
      have hwz : witnessVec c p j3 =
          (if c j3 then fun a => (if a = j3.succ then 2 else 0) + (if a = p.succ then 2 else 0)
           else fun a => if a = j3.succ then 2 else 0) := rfl
      rw [hwx, hwy, hwz] at hdiv
      rcases hdet (c j2) (c j3) with h8 | hm8
      · rw [h8] at hdiv; rcases hdiv with ⟨q, hq⟩; omega
      · rw [hm8] at hdiv; rcases hdiv with ⟨q, hq⟩; omega
    · rfl
  · intro hall r x y z hx hy hz
    have hc : c = fun _ => true := funext hall
    subst hc
    exact synthemeDet_div_16_of_inHyperplane r x y z hx hy hz

end OMA.P_mo_283498

theorem OMA.solution : type_of% @OMA.S_mo_283498.main :=
  ⟨OMA.P_mo_283498.part1_disc_embedding,
   OMA.P_mo_283498.part1_disc_iso,
   OMA.P_mo_283498.part1_content_scaling,
   OMA.P_mo_283498.part2_actions,
   OMA.P_mo_283498.part2_det4_eq_pfaffian_sq,
   OMA.P_mo_283498.part2_pfaffian5_kernel,
   OMA.P_mo_283498.part2_hodge_q2r,
   OMA.P_mo_283498.part2_hodge_r2q,
   OMA.P_mo_283498.part3_split_discs,
   OMA.P_mo_283498.part3_one_factorization,
   OMA.P_mo_283498.part3_fundamental_resolvent,
   OMA.P_mo_283498.part3_S5_in_S6,
   OMA.P_mo_283498.part4_disc_obstruction,
   OMA.P_mo_283498.part4_index_cube,
   OMA.P_mo_283498.part4_witnesses,
   OMA.P_mo_283498.part5_uniqueness⟩
