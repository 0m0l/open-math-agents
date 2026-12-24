import OMAReductions.R_mo_258124_R1
import Mathlib

/-!
# Proof of `mo-258124.R1.H1`

For any division ring `D` and `n ≤ 1`, the ring `CentralPolynomial D n` is either `D` (`n = 0`)
or `Polynomial D` (`n = 1`), both of which are left Euclidean domains in which every
left-invertible element is a unit. We prove uniformly over any such nontrivial ring `R` that
every invertible `m × m` matrix factors as a diagonal matrix of units times a product of
elementary transvections.
-/

open scoped BigOperators

namespace OMA.Mo258124H1

section Generic

variable {R : Type} [Ring R]

def transv {m : ℕ} (i j : Fin m) (c : R) : Matrix (Fin m) (Fin m) R :=
  1 + Matrix.of (fun a b => if a = i ∧ b = j then c else 0)

def IsTransv {m : ℕ} (T : Matrix (Fin m) (Fin m) R) : Prop :=
  ∃ (i j : Fin m) (c : R), i ≠ j ∧ T = transv i j c

def AllTransv {m : ℕ} (fs : List (Matrix (Fin m) (Fin m) R)) : Prop :=
  ∀ T ∈ fs, IsTransv T

private lemma allTransv_nil {m : ℕ} : AllTransv ([] : List (Matrix (Fin m) (Fin m) R)) := by
  intro _ h
  simp at h

private lemma diagonal_mul_apply {m : ℕ} (d : Fin m → R) (M : Matrix (Fin m) (Fin m) R)
    (a b : Fin m) :
    (Matrix.diagonal d * M) a b = d a * M a b := by
  rw [Matrix.mul_apply, Finset.sum_eq_single a]
  · simp [Matrix.diagonal_apply]
  · intro k _ hka
    simp [Matrix.diagonal_apply, hka.symm]
  · intro h
    exact absurd (Finset.mem_univ a) h

private lemma transv_mul_apply {m : ℕ} (i j : Fin m) (c : R) (M : Matrix (Fin m) (Fin m) R)
    (a b : Fin m) :
    (transv i j c * M) a b = M a b + if a = i then c * M j b else 0 := by
  rw [transv, add_mul, one_mul, Matrix.add_apply, Matrix.mul_apply]
  congr 1
  by_cases hai : a = i
  · rw [if_pos hai]
    rw [Finset.sum_eq_single j]
    · simp [Matrix.of_apply, hai]
    · intro k _ hkj
      simp [Matrix.of_apply, hkj]
    · intro h
      exact absurd (Finset.mem_univ j) h
  · rw [if_neg hai]
    apply Finset.sum_eq_zero
    intro k _
    simp [Matrix.of_apply, hai]

private lemma mul_transv_apply {m : ℕ} (M : Matrix (Fin m) (Fin m) R) (i j : Fin m) (c : R)
    (a b : Fin m) :
    (M * transv i j c) a b = M a b + if b = j then M a i * c else 0 := by
  rw [transv, mul_add, mul_one, Matrix.add_apply, Matrix.mul_apply]
  congr 1
  by_cases hbj : b = j
  · rw [if_pos hbj]
    rw [Finset.sum_eq_single i]
    · simp [Matrix.of_apply, hbj]
    · intro k _ hki
      simp [Matrix.of_apply, hki]
    · intro h
      exact absurd (Finset.mem_univ i) h
  · rw [if_neg hbj]
    apply Finset.sum_eq_zero
    intro k _
    simp [Matrix.of_apply, hbj]

private lemma transv_mul_neg {m : ℕ} {i j : Fin m} (hij : i ≠ j) (c : R) :
    transv i j c * transv i j (-c) = 1 := by
  ext a b
  rw [transv_mul_apply]
  simp only [transv, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply]
  by_cases hai : a = i
  · subst hai
    have hji : j ≠ a := hij.symm
    by_cases hbj : b = j
    · subst hbj
      simp [hij, hji]
    · have hjb : j ≠ b := fun h => hbj h.symm
      simp [hbj, hji, hjb]
  · simp [hai]

private lemma transv_neg_mul {m : ℕ} {i j : Fin m} (hij : i ≠ j) (c : R) :
    transv i j (-c) * transv i j c = 1 := by
  simpa using transv_mul_neg hij (-c)

private lemma allTransv_append {m : ℕ} {fs gs : List (Matrix (Fin m) (Fin m) R)}
    (hf : AllTransv fs) (hg : AllTransv gs) : AllTransv (fs ++ gs) := by
  intro T hT
  rcases List.mem_append.mp hT with h | h
  · exact hf T h
  · exact hg T h

private lemma exists_inv_of_allTransv {m : ℕ} (fs : List (Matrix (Fin m) (Fin m) R))
    (hf : AllTransv fs) :
    ∃ gs : List (Matrix (Fin m) (Fin m) R),
      AllTransv gs ∧ gs.prod * fs.prod = 1 ∧ fs.prod * gs.prod = 1 := by
  induction fs with
  | nil => exact ⟨[], allTransv_nil, by simp, by simp⟩
  | cons T ts ih =>
    obtain ⟨i, j, c, hij, rfl⟩ := hf T (List.mem_cons_self ..)
    obtain ⟨gs, hgs, hL, hR⟩ := ih (fun S hS => hf S (List.mem_cons_of_mem _ hS))
    refine ⟨gs ++ [transv i j (-c)], allTransv_append hgs ?_, ?_, ?_⟩
    · intro S hS
      rw [List.mem_singleton.mp hS]
      exact ⟨i, j, -c, hij, rfl⟩
    · rw [List.prod_append, List.prod_cons, List.prod_cons, List.prod_nil, mul_one, mul_assoc,
        ← mul_assoc (transv i j (-c)), transv_neg_mul hij c, one_mul, hL]
    · rw [List.prod_append, List.prod_cons, List.prod_cons, List.prod_nil, mul_one, mul_assoc,
        ← mul_assoc ts.prod, hR, one_mul, transv_mul_neg hij c]

private lemma transv_mul_diagonal {m : ℕ} {i j : Fin m} (hij : i ≠ j) (c : R) (d : Fin m → Rˣ) :
    transv i j c * Matrix.diagonal (fun k => (d k : R)) =
      Matrix.diagonal (fun k => (d k : R)) * transv i j ((d i).inv * c * (d j : R)) := by
  ext a b
  rw [transv_mul_apply, diagonal_mul_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
  simp only [transv, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply]
  by_cases hai : a = i
  · subst hai
    by_cases hbj : b = j
    · subst hbj
      have hmul : (d a : R) * ((d a).inv * c * (d b : R)) = c * (d b : R) := by
        rw [← mul_assoc, ← mul_assoc, (d a).val_inv, one_mul]
      simp only [hij, ↓reduceIte, true_and, zero_add]
      exact hmul.symm
    · by_cases hab : a = b
      · subst hab
        simp [hbj, hij.symm]
      · simp [hbj, Ne.symm hbj, hab]
  · by_cases hab : a = b
    · subst hab
      simp [hai]
    · simp [hai, hab]

private lemma allTransv_mul_diagonal {m : ℕ} (fs : List (Matrix (Fin m) (Fin m) R))
    (hf : AllTransv fs) (d : Fin m → Rˣ) :
    ∃ gs : List (Matrix (Fin m) (Fin m) R),
      AllTransv gs ∧
      fs.prod * Matrix.diagonal (fun k => (d k : R)) =
        Matrix.diagonal (fun k => (d k : R)) * gs.prod := by
  induction fs with
  | nil => exact ⟨[], allTransv_nil, by simp⟩
  | cons T ts ih =>
    obtain ⟨i, j, c, hij, rfl⟩ := hf T (List.mem_cons_self ..)
    obtain ⟨gs, hgs, hprod⟩ := ih (fun S hS => hf S (List.mem_cons_of_mem _ hS))
    refine ⟨transv i j ((d i).inv * c * (d j : R)) :: gs, ?_, ?_⟩
    · intro S hS
      rcases List.mem_cons.mp hS with rfl | hS
      · exact ⟨i, j, (d i).inv * c * (d j : R), hij, rfl⟩
      · exact hgs S hS
    · rw [List.prod_cons, List.prod_cons, mul_assoc, hprod, ← mul_assoc,
        transv_mul_diagonal hij c d, mul_assoc]

private def blockEmbed {m : ℕ} (M : Matrix (Fin m) (Fin m) R) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  fun i j =>
    Fin.cases
      (Fin.cases (1 : R) (fun _ => (0 : R)) j)
      (fun i' => Fin.cases (0 : R) (fun j' => M i' j') j)
      i

private lemma blockEmbed_one {m : ℕ} :
    blockEmbed (1 : Matrix (Fin m) (Fin m) R) = 1 := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;>
    simp [blockEmbed, Matrix.one_apply, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _)]

private lemma blockEmbed_mul {m : ℕ} (A B : Matrix (Fin m) (Fin m) R) :
    blockEmbed (A * B) = blockEmbed A * blockEmbed B := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;>
    simp [blockEmbed, Matrix.mul_apply]

private lemma blockEmbed_prod {m : ℕ} (fs : List (Matrix (Fin m) (Fin m) R)) :
    blockEmbed fs.prod = (fs.map blockEmbed).prod := by
  induction fs with
  | nil => simp [blockEmbed_one]
  | cons T ts ih => simp [blockEmbed_mul, ih]

private lemma blockEmbed_transv {m : ℕ} {i j : Fin m} (c : R) :
    blockEmbed (transv i j c) = transv i.succ j.succ c := by
  ext a b
  refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b <;>
    simp [blockEmbed, transv, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply,
      Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _)]

private lemma allTransv_blockEmbed {m : ℕ} (fs : List (Matrix (Fin m) (Fin m) R))
    (hf : AllTransv fs) : AllTransv (fs.map blockEmbed) := by
  intro T hT
  obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hT
  obtain ⟨i, j, c, hij, rfl⟩ := hf S hS
  exact ⟨i.succ, j.succ, c, (Fin.succ_injective m).ne hij, blockEmbed_transv c⟩

private lemma clear_col_zero {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
    (q : Fin (m + 1) → R) (hq : ∀ i : Fin (m + 1), i ≠ 0 → A i 0 = q i * A 0 0) :
    ∀ k : ℕ, k ≤ m →
      ∃ fs : List (Matrix (Fin (m + 1)) (Fin (m + 1)) R),
        AllTransv fs ∧
        (fs.prod * A) 0 0 = A 0 0 ∧
        (∀ i : Fin (m + 1), 0 < i.val → i.val ≤ k → (fs.prod * A) i 0 = 0) ∧
        (∀ i : Fin (m + 1), k < i.val → (fs.prod * A) i 0 = A i 0) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨[], allTransv_nil, by simp, fun i h1 h2 => by omega, fun _ _ => by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨fs, hfs, h00, hzero, hkeep⟩ := ih (by omega)
    let idx : Fin (m + 1) := ⟨k + 1, by omega⟩
    have hidx0 : idx ≠ 0 := by
      intro h
      have hv := congrArg Fin.val h
      simp [idx] at hv
    refine ⟨transv idx 0 (-q idx) :: fs, ?_, ?_, ?_, ?_⟩
    · intro T hT
      rcases List.mem_cons.mp hT with rfl | hT
      · exact ⟨idx, 0, -q idx, hidx0, rfl⟩
      · exact hfs T hT
    · rw [List.prod_cons, mul_assoc, transv_mul_apply, if_neg hidx0.symm, add_zero, h00]
    · intro i hi1 hi2
      rw [List.prod_cons, mul_assoc, transv_mul_apply]
      by_cases hii : i = idx
      · subst hii
        rw [if_pos rfl, h00, hkeep idx (by dsimp [idx]; omega), hq idx hidx0, neg_mul,
          add_neg_cancel]
      · rw [if_neg hii, add_zero]
        have hlt : i.val ≤ k := by
          have hne : i.val ≠ k + 1 := fun h => hii (Fin.ext h)
          omega
        exact hzero i hi1 hlt
    · intro i hi
      have hii : i ≠ idx := fun h => by
        have hv := congrArg Fin.val h
        simp [idx] at hv
        omega
      rw [List.prod_cons, mul_assoc, transv_mul_apply, if_neg hii, add_zero]
      exact hkeep i (by omega)

private lemma clear_row_zero {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (u : Rˣ)
    (h00 : M 0 0 = (u : R)) (hcol : ∀ i : Fin (m + 1), i ≠ 0 → M i 0 = 0) :
    ∀ k : ℕ, k ≤ m →
      ∃ hs : List (Matrix (Fin (m + 1)) (Fin (m + 1)) R),
        AllTransv hs ∧
        (M * hs.prod) 0 0 = (u : R) ∧
        (∀ i : Fin (m + 1), i ≠ 0 → (M * hs.prod) i 0 = 0) ∧
        (∀ j : Fin (m + 1), 0 < j.val → j.val ≤ k → (M * hs.prod) 0 j = 0) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨[], allTransv_nil, by simpa using h00, fun i hi => by simpa using hcol i hi,
      fun j h1 h2 => by omega⟩
  | succ k ih =>
    intro hk
    obtain ⟨hs, hhs, hm00, hmcol, hmzero⟩ := ih (by omega)
    let jdx : Fin (m + 1) := ⟨k + 1, by omega⟩
    have hjdx0 : (0 : Fin (m + 1)) ≠ jdx := by
      intro h
      have hv := congrArg Fin.val h
      simp [jdx] at hv
    let c : R := -(u.inv * (M * hs.prod) 0 jdx)
    refine ⟨hs ++ [transv 0 jdx c], allTransv_append hhs ?_, ?_, ?_, ?_⟩
    · intro T hT
      rw [List.mem_singleton.mp hT]
      exact ⟨0, jdx, c, hjdx0, rfl⟩
    · rw [List.prod_append, List.prod_cons, List.prod_nil, mul_one, ← mul_assoc, mul_transv_apply,
        if_neg hjdx0, add_zero, hm00]
    · intro i hi
      rw [List.prod_append, List.prod_cons, List.prod_nil, mul_one, ← mul_assoc, mul_transv_apply,
        if_neg hjdx0, add_zero]
      exact hmcol i hi
    · intro j hj1 hj2
      rw [List.prod_append, List.prod_cons, List.prod_nil, mul_one, ← mul_assoc, mul_transv_apply]
      by_cases hjj : j = jdx
      · subst hjj
        rw [if_pos rfl, hm00]
        simp only [c, mul_neg, ← mul_assoc, u.val_inv, one_mul, add_neg_cancel]
      · rw [if_neg hjj, add_zero]
        have hlt : j.val ≤ k := by
          have hne : j.val ≠ k + 1 := fun h => hjj (Fin.ext h)
          omega
        exact hmzero j hj1 hlt

theorem factor_of_leftEuclidean [Nontrivial R]
    (sz : R → ℕ)
    (hdiv : ∀ a b : R, b ≠ 0 → ∃ q r : R, a = q * b + r ∧ (r = 0 ∨ sz r < sz b))
    (hunit : ∀ a b : R, b * a = 1 → IsUnit a) :
    ∀ (m : ℕ) (X : (Matrix (Fin m) (Fin m) R)ˣ),
      ∃ (d : Fin m → Rˣ) (factors : List (Matrix (Fin m) (Fin m) R)),
        AllTransv factors ∧
        (X : Matrix (Fin m) (Fin m) R) =
          Matrix.diagonal (fun i => (d i : R)) * factors.prod := by
  classical
  intro m
  induction m with
  | zero =>
    intro X
    refine ⟨fun i => i.elim0, [], allTransv_nil, ?_⟩
    ext i
    exact i.elim0
  | succ m ih =>
    intro X
    let P : ℕ → Prop := fun k =>
      ∃ fs : List (Matrix (Fin (m + 1)) (Fin (m + 1)) R),
        AllTransv fs ∧ (fs.prod * X.val) 0 0 ≠ 0 ∧ sz ((fs.prod * X.val) 0 0) = k
    have hP : ∃ k, P k := by
      have hcol_ne : ∃ i : Fin (m + 1), X.val i 0 ≠ 0 := by
        by_contra hall
        have h0 : ∀ i : Fin (m + 1), X.val i 0 = 0 := fun i => by
          by_contra hi
          exact hall ⟨i, hi⟩
        have h1 : (X.inv * X.val) 0 0 = 1 := by
          rw [X.inv_val, Matrix.one_apply_eq]
        rw [Matrix.mul_apply] at h1
        have hsum0 : (∑ i : Fin (m + 1), X.inv 0 i * X.val i 0) = 0 :=
          Finset.sum_eq_zero fun i _ => by rw [h0 i, mul_zero]
        rw [hsum0] at h1
        exact zero_ne_one h1
      obtain ⟨i, hi⟩ := hcol_ne
      by_cases h00 : X.val 0 0 ≠ 0
      · exact ⟨sz (X.val 0 0), [], allTransv_nil, by simpa using h00, by simp⟩
      · have h00' : X.val 0 0 = 0 := by
          by_contra h
          exact h00 h
        have hi0 : (0 : Fin (m + 1)) ≠ i := by
          intro h
          subst h
          exact hi h00'
        refine ⟨sz (X.val i 0), [transv 0 i 1], ?_, ?_, ?_⟩
        · intro T hT
          rw [List.mem_singleton.mp hT]
          exact ⟨0, i, 1, hi0, rfl⟩
        · rw [List.prod_cons, List.prod_nil, mul_one, transv_mul_apply, if_pos rfl, h00',
            zero_add, one_mul]
          exact hi
        · rw [List.prod_cons, List.prod_nil, mul_one, transv_mul_apply, if_pos rfl, h00',
            zero_add, one_mul]
    let k₀ := Nat.find hP
    obtain ⟨fs₀, hfs₀, hA00_ne, hsz⟩ := Nat.find_spec hP
    set A := fs₀.prod * X.val with hAdef
    have hdiv_all : ∀ i : Fin (m + 1), i ≠ 0 → ∃ q : R, A i 0 = q * A 0 0 := by
      intro i hi0
      obtain ⟨q, r, hqr, hr⟩ := hdiv (A i 0) (A 0 0) hA00_ne
      rcases hr with rfl | hlt
      · exact ⟨q, by simpa using hqr⟩
      · by_cases hr0 : r = 0
        · exact ⟨q, by simpa [hr0] using hqr⟩
        · exfalso
          let A₁ := transv i 0 (-q) * A
          have hA₁0 : A₁ 0 0 = A 0 0 := by
            dsimp only [A₁]
            rw [transv_mul_apply, if_neg hi0.symm, add_zero]
          have hA₁i : A₁ i 0 = r := by
            dsimp only [A₁]
            rw [transv_mul_apply, if_pos rfl, hqr, neg_mul]
            abel
          let B₁ := transv 0 i 1 * A₁
          have hB₁0 : B₁ 0 0 = A 0 0 + r := by
            dsimp only [B₁]
            rw [transv_mul_apply, if_pos rfl, hA₁0, hA₁i, one_mul]
          have hB₁i : B₁ i 0 = r := by
            dsimp only [B₁]
            rw [transv_mul_apply, if_neg hi0, add_zero, hA₁i]
          let B₂ := transv i 0 (-1) * B₁
          have hB₂0 : B₂ 0 0 = A 0 0 + r := by
            dsimp only [B₂]
            rw [transv_mul_apply, if_neg hi0.symm, add_zero, hB₁0]
          have hB₂i : B₂ i 0 = -A 0 0 := by
            dsimp only [B₂]
            rw [transv_mul_apply, if_pos rfl, hB₁i, hB₁0, neg_one_mul]
            abel
          let A₂ := transv 0 i 1 * B₂
          have hA₂0 : A₂ 0 0 = r := by
            dsimp only [A₂]
            rw [transv_mul_apply, if_pos rfl, hB₂0, hB₂i, one_mul]
            abel
          let fs' : List (Matrix (Fin (m + 1)) (Fin (m + 1)) R) :=
            [transv 0 i 1, transv i 0 (-1), transv 0 i 1, transv i 0 (-q)] ++ fs₀
          have hfs' : AllTransv fs' := by
            refine allTransv_append ?_ hfs₀
            intro T hT
            simp only [List.mem_cons] at hT
            rcases hT with rfl | rfl | rfl | rfl | hnil
            · exact ⟨0, i, 1, hi0.symm, rfl⟩
            · exact ⟨i, 0, -1, hi0, rfl⟩
            · exact ⟨0, i, 1, hi0.symm, rfl⟩
            · exact ⟨i, 0, -q, hi0, rfl⟩
            · cases hnil
          have hprod' : fs'.prod * X.val = A₂ := by
            simp only [fs', A₂, B₂, B₁, A₁, hAdef, List.prod_append, List.prod_cons, List.prod_nil,
              mul_one, mul_assoc]
          have hP' : P (sz r) := ⟨fs', hfs', by rw [hprod', hA₂0]; exact hr0, by rw [hprod', hA₂0]⟩
          exact Nat.find_min hP (hsz ▸ hlt) hP'
    choose q hq using fun i : {x : Fin (m + 1) // x ≠ 0} => hdiv_all i.1 i.2
    let q' : Fin (m + 1) → R := fun i => if hi : i ≠ 0 then q ⟨i, hi⟩ else 0
    have hq' : ∀ i : Fin (m + 1), i ≠ 0 → A i 0 = q' i * A 0 0 := by
      intro i hi
      simp only [q', dif_pos hi]
      exact hq ⟨i, hi⟩
    obtain ⟨fs₁, hfs₁, hM00, hMzero, _⟩ := clear_col_zero A q' hq' m le_rfl
    let fsL := fs₁ ++ fs₀
    have hfsL : AllTransv fsL := allTransv_append hfs₁ hfs₀
    set M := fsL.prod * X.val with hMdef
    have hMA : M = fs₁.prod * A := by
      rw [hMdef, hAdef, List.prod_append, mul_assoc]
    have hMcol : ∀ i : Fin (m + 1), i ≠ 0 → M i 0 = 0 := by
      intro i hi
      rw [hMA]
      exact hMzero i (Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))) (Nat.le_of_lt_succ i.isLt)
    obtain ⟨gsL, hgsL, hgsL_L, hgsL_R⟩ := exists_inv_of_allTransv fsL hfsL
    let M_inv := X.inv * gsL.prod
    have hMinv_M : M_inv * M = 1 := by
      dsimp only [M_inv]
      rw [hMdef, mul_assoc, ← mul_assoc gsL.prod, hgsL_L, one_mul, X.inv_val]
    have hM_Minv : M * M_inv = 1 := by
      dsimp only [M_inv]
      rw [hMdef, mul_assoc, ← mul_assoc X.val, X.val_inv, one_mul, hgsL_R]
    have hleft_inv : M_inv 0 0 * M 0 0 = 1 := by
      have h1 : (M_inv * M) 0 0 = 1 := by rw [hMinv_M, Matrix.one_apply_eq]
      rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin (m + 1))] at h1
      · exact h1
      · intro k _ hk0
        rw [hMcol k hk0, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ 0) h
    obtain ⟨u, hu⟩ := hunit (M 0 0) (M_inv 0 0) hleft_inv
    obtain ⟨hsR, hhsR, hN00, hNcol, hNrow_aux⟩ := clear_row_zero M u hu.symm hMcol m le_rfl
    set N := M * hsR.prod with hNdef
    have hNrow : ∀ j : Fin (m + 1), j ≠ 0 → N 0 j = 0 := by
      intro j hj
      exact hNrow_aux j (Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))) (Nat.le_of_lt_succ j.isLt)
    obtain ⟨gsR, hgsR, hgsR_L, hgsR_R⟩ := exists_inv_of_allTransv hsR hhsR
    let N_inv := gsR.prod * M_inv
    have hN_Ninv : N * N_inv = 1 := by
      dsimp only [N_inv]
      rw [hNdef, mul_assoc, ← mul_assoc hsR.prod, hgsR_R, one_mul, hM_Minv]
    have hNinv_N : N_inv * N = 1 := by
      dsimp only [N_inv]
      rw [hNdef, mul_assoc, ← mul_assoc M_inv, hMinv_M, one_mul, hgsR_L]
    let N' : Matrix (Fin m) (Fin m) R := fun i j => N i.succ j.succ
    let N'_inv : Matrix (Fin m) (Fin m) R := fun i j => N_inv i.succ j.succ
    have hN'_mul : N' * N'_inv = 1 := by
      ext i j
      have h1 : (N * N_inv) i.succ j.succ = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) i.succ j.succ := by
        rw [hN_Ninv]
      rw [Matrix.mul_apply, Fin.sum_univ_succ, hNcol i.succ (Fin.succ_ne_zero i), zero_mul,
        zero_add, Matrix.one_apply] at h1
      rw [Matrix.mul_apply, Matrix.one_apply]
      simpa only [N', N'_inv, Fin.succ_inj] using h1
    have hN'_inv_mul : N'_inv * N' = 1 := by
      ext i j
      have h1 : (N_inv * N) i.succ j.succ = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) i.succ j.succ := by
        rw [hNinv_N]
      rw [Matrix.mul_apply, Fin.sum_univ_succ, hNrow j.succ (Fin.succ_ne_zero j), mul_zero,
        zero_add, Matrix.one_apply] at h1
      rw [Matrix.mul_apply, Matrix.one_apply]
      simpa only [N', N'_inv, Fin.succ_inj] using h1
    let X' : (Matrix (Fin m) (Fin m) R)ˣ := ⟨N', N'_inv, hN'_mul, hN'_inv_mul⟩
    obtain ⟨d', fs', hfs', hX'⟩ := ih X'
    let d : Fin (m + 1) → Rˣ := Fin.cases u d'
    have hN_eq : N = Matrix.diagonal (fun i => (d i : R)) * (fs'.map blockEmbed).prod := by
      rw [← blockEmbed_prod]
      ext i j
      rw [diagonal_mul_apply]
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [d, blockEmbed, hN00]
      · simp [d, blockEmbed, hNrow j'.succ (Fin.succ_ne_zero j')]
      · simp [d, blockEmbed, hNcol i'.succ (Fin.succ_ne_zero i')]
      · have hentry : N' i' j' = (d' i' : R) * fs'.prod i' j' := by
          have := congrFun (congrFun hX' i') j'
          simpa [X', diagonal_mul_apply] using this
        simpa [d, blockEmbed, N'] using hentry
    have hX_recover : X.val = gsL.prod * N * gsR.prod := by
      rw [hNdef, hMdef]
      calc
        X.val = 1 * X.val * 1 := by simp
        _ = (gsL.prod * fsL.prod) * X.val * (hsR.prod * gsR.prod) := by rw [hgsL_L, hgsR_R]
        _ = gsL.prod * (fsL.prod * X.val * hsR.prod) * gsR.prod := by simp only [mul_assoc]
    obtain ⟨gsL', hgsL', hcomm⟩ := allTransv_mul_diagonal gsL hgsL d
    refine ⟨d, gsL' ++ fs'.map blockEmbed ++ gsR,
      allTransv_append (allTransv_append hgsL' (allTransv_blockEmbed fs' hfs')) hgsR, ?_⟩
    rw [hX_recover, hN_eq, List.prod_append, List.prod_append, ← mul_assoc gsL.prod, hcomm]
    simp only [mul_assoc]

end Generic

section PolynomialDivision

variable {D : Type} [DivisionRing D]

private lemma coeff_monomial_mul_eq (d : ℕ) (c : D) (b : Polynomial D) (k : ℕ) :
    (Polynomial.monomial d c * b).coeff k = if d ≤ k then c * b.coeff (k - d) else 0 := by
  rw [Polynomial.coeff_mul]
  by_cases hdk : d ≤ k
  · rw [if_pos hdk, Finset.sum_eq_single (d, k - d)]
    · simp [Polynomial.coeff_monomial]
    · intro x hx hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      have hxd : x.1 ≠ d := by
        intro he
        apply hne
        exact Prod.ext he (by omega)
      simp [Polynomial.coeff_monomial, Ne.symm hxd]
    · intro hnot
      have hmem : (d, k - d) ∈ Finset.HasAntidiagonal.antidiagonal k := by
        rw [Finset.HasAntidiagonal.mem_antidiagonal]
        dsimp only
        omega
      exact absurd hmem hnot
  · rw [if_neg hdk]
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have hxd : x.1 ≠ d := by omega
    simp [Polynomial.coeff_monomial, Ne.symm hxd]

private lemma poly_div_rem :
    ∀ (s : ℕ) (a b : Polynomial D), a.natDegree ≤ s → b ≠ 0 →
      ∃ q r : Polynomial D, a = q * b + r ∧ (r = 0 ∨ r.natDegree < b.natDegree) := by
  intro s
  induction s with
  | zero =>
    intro a b ha hb
    by_cases ha0 : a = 0
    · exact ⟨0, 0, by simp [ha0], Or.inl rfl⟩
    · by_cases hdeg : b.natDegree = 0
      · let c : D := a.leadingCoeff * b.leadingCoeff⁻¹
        refine ⟨Polynomial.monomial 0 c, 0, ?_, Or.inl rfl⟩
        rw [add_zero]
        ext k
        rw [coeff_monomial_mul_eq, if_pos (Nat.zero_le k), Nat.sub_zero]
        by_cases hk0 : k = 0
        · subst hk0
          have ha0' : a.natDegree = 0 := by omega
          have hbl : b.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hb
          have hb0 : b.coeff 0 = b.leadingCoeff := by rw [← hdeg]; rfl
          have ha0c : a.coeff 0 = a.leadingCoeff := by rw [← ha0']; rfl
          rw [hb0, ha0c]
          simp [c, mul_assoc, inv_mul_cancel₀ hbl]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
      · exact ⟨0, a, by simp, Or.inr (by omega)⟩
  | succ s ih =>
    intro a b ha hb
    by_cases ha0 : a = 0
    · exact ⟨0, 0, by simp [ha0], Or.inl rfl⟩
    · by_cases hlt : a.natDegree < b.natDegree
      · exact ⟨0, a, by simp, Or.inr hlt⟩
      · let d : ℕ := a.natDegree - b.natDegree
        let c : D := a.leadingCoeff * b.leadingCoeff⁻¹
        let q₀ : Polynomial D := Polynomial.monomial d c
        let a' : Polynomial D := a - q₀ * b
        have hbl : b.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hb
        have hzero_hi : ∀ k : ℕ, a.natDegree ≤ k → a'.coeff k = 0 := by
          intro k hk
          rw [Polynomial.coeff_sub, coeff_monomial_mul_eq, if_pos (by omega : d ≤ k)]
          by_cases hkeq : k = a.natDegree
          · subst hkeq
            have hkd : a.natDegree - d = b.natDegree := by omega
            rw [hkd]
            change a.leadingCoeff - c * b.leadingCoeff = 0
            simp [c, mul_assoc, inv_mul_cancel₀ hbl]
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
              Polynomial.coeff_eq_zero_of_natDegree_lt (by dsimp [d]; omega), mul_zero, sub_zero]
        by_cases ha'0 : a' = 0
        · refine ⟨q₀, 0, ?_, Or.inl rfl⟩
          rw [add_zero]
          exact sub_eq_zero.mp ha'0
        · have ha'_lt : a'.natDegree < a.natDegree := by
            by_contra hge
            have hle : a.natDegree ≤ a'.natDegree := by omega
            have hlc : a'.leadingCoeff = 0 := hzero_hi a'.natDegree hle
            exact Polynomial.leadingCoeff_ne_zero.mpr ha'0 hlc
          obtain ⟨q₁, r, hqr, hr⟩ := ih a' b (by omega) hb
          refine ⟨q₀ + q₁, r, ?_, hr⟩
          rw [add_mul, add_assoc, ← hqr]
          dsimp only [a']
          abel

private lemma poly_unit_of_left_inv (a b : Polynomial D) (h : b * a = 1) : IsUnit a := by
  have ha0 : a ≠ 0 := by
    intro ha
    rw [ha, mul_zero] at h
    exact zero_ne_one h
  have hb0 : b ≠ 0 := by
    intro hb
    rw [hb, zero_mul] at h
    exact zero_ne_one h
  have hlead : (b * a).coeff (b.natDegree + a.natDegree) = b.leadingCoeff * a.leadingCoeff := by
    rw [Polynomial.coeff_mul, Finset.sum_eq_single (b.natDegree, a.natDegree)]
    · rfl
    · intro x hx hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      by_cases h1 : b.natDegree < x.1
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h1, zero_mul]
      · have h2 : a.natDegree < x.2 := by
          have hne1 : x.1 ≠ b.natDegree ∨ x.2 ≠ a.natDegree := by
            by_contra hboth
            exact hne (Prod.ext (by
              by_contra h1'; exact hboth (Or.inl h1')) (by
              by_contra h2'; exact hboth (Or.inr h2')))
          omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt h2, mul_zero]
    · intro hnot
      have hmem : (b.natDegree, a.natDegree) ∈ Finset.HasAntidiagonal.antidiagonal (b.natDegree + a.natDegree) := by
        rw [Finset.HasAntidiagonal.mem_antidiagonal]
      exact absurd hmem hnot
  have hne0 : b.leadingCoeff * a.leadingCoeff ≠ 0 :=
    mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hb0) (Polynomial.leadingCoeff_ne_zero.mpr ha0)
  have hdeg0 : b.natDegree + a.natDegree = 0 := by
    by_contra hpos
    have hzero : (b * a).coeff (b.natDegree + a.natDegree) = 0 := by
      rw [h, Polynomial.coeff_one, if_neg hpos]
    exact hne0 (hlead.symm.trans hzero)
  have ha_deg : a.natDegree = 0 := by omega
  set c0 : D := a.coeff 0
  have haC : a = Polynomial.C c0 := Polynomial.eq_C_of_natDegree_eq_zero ha_deg
  have ha0c : c0 ≠ 0 := by
    intro hc
    rw [hc, map_zero] at haC
    exact ha0 haC
  refine ⟨⟨a, Polynomial.C c0⁻¹, ?_, ?_⟩, rfl⟩
  · rw [haC, ← map_mul, mul_inv_cancel₀ ha0c, map_one]
  · rw [haC, ← map_mul, inv_mul_cancel₀ ha0c, map_one]

end PolynomialDivision

end OMA.Mo258124H1

theorem OMA.solution : OMA.R_mo_258124_R1.H1 := by
  intro D _ n m hn _ X
  have hcases : n = 0 ∨ n = 1 := by omega
  rcases hcases with rfl | rfl
  · exact OMA.Mo258124H1.factor_of_leftEuclidean (R := D)
      (fun _ => 0)
      (fun a b hb => ⟨a * b⁻¹, 0, by rw [add_zero, mul_assoc, inv_mul_cancel₀ hb, mul_one], Or.inl rfl⟩)
      (fun a b h => by
        have ha : a ≠ 0 := fun ha0 => by rw [ha0, mul_zero] at h; exact zero_ne_one h
        exact ⟨⟨a, a⁻¹, mul_inv_cancel₀ ha, inv_mul_cancel₀ ha⟩, rfl⟩)
      m X
  · exact OMA.Mo258124H1.factor_of_leftEuclidean (R := Polynomial D)
      (fun p => p.natDegree)
      (fun a b hb => OMA.Mo258124H1.poly_div_rem a.natDegree a b le_rfl hb)
      (fun a b h => OMA.Mo258124H1.poly_unit_of_left_inv a b h)
      m X
