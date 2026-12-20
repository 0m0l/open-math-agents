-- Credit: @longvvy
import OMAReductions.R_mo_376772_R1

namespace OMASolution_mo_376772_H2

open Matrix
open scoped commutatorElement

abbrev SL3Z := Matrix.SpecialLinearGroup (Fin 3) ℤ
abbrev SL2Z := Matrix.SpecialLinearGroup (Fin 2) ℤ

private lemma fne01 : (0 : Fin 3) ≠ 1 := by decide
private lemma fne10 : (1 : Fin 3) ≠ 0 := by decide
private lemma fne02 : (0 : Fin 3) ≠ 2 := by decide
private lemma fne20 : (2 : Fin 3) ≠ 0 := by decide
private lemma fne12 : (1 : Fin 3) ≠ 2 := by decide
private lemma fne21 : (2 : Fin 3) ≠ 1 := by decide

@[simp]
lemma sl3_mul_apply (A B : SL3Z) (i j : Fin 3) :
    ((A * B : SL3Z) : Matrix (Fin 3) (Fin 3) ℤ) i j =
      A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j := by
  change ((A : Matrix (Fin 3) (Fin 3) ℤ) * (B : Matrix (Fin 3) (Fin 3) ℤ)) i j = _
  simp [Matrix.mul_apply, Fin.sum_univ_three]

@[simp]
lemma sl2_mul_apply (A B : SL2Z) (i j : Fin 2) :
    ((A * B : SL2Z) : Matrix (Fin 2) (Fin 2) ℤ) i j =
      A i 0 * B 0 j + A i 1 * B 1 j := by
  change ((A : Matrix (Fin 2) (Fin 2) ℤ) * (B : Matrix (Fin 2) (Fin 2) ℤ)) i j = _
  simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp]
lemma sl3_mk_apply (M : Matrix (Fin 3) (Fin 3) ℤ) (h : M.det = 1) (i j : Fin 3) :
    ((⟨M, h⟩ : SL3Z) : Matrix (Fin 3) (Fin 3) ℤ) i j = M i j := rfl

@[simp]
lemma sl2_mk_apply (M : Matrix (Fin 2) (Fin 2) ℤ) (h : M.det = 1) (i j : Fin 2) :
    ((⟨M, h⟩ : SL2Z) : Matrix (Fin 2) (Fin 2) ℤ) i j = M i j := rfl

@[simp]
lemma sl3_one_apply (i j : Fin 3) :
    ((1 : SL3Z) : Matrix (Fin 3) (Fin 3) ℤ) i j = if i = j then 1 else 0 := by
  simp [Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply]

/-! ### Elementary matrices in `SL₃(ℤ)` -/

def E (i j : Fin 3) (h : i ≠ j) (c : ℤ) : SL3Z :=
  ⟨Matrix.transvection i j c, Matrix.det_transvection_of_ne i j h c⟩

lemma E_coe (i j : Fin 3) (h : i ≠ j) (c : ℤ) :
    ((E i j h c : SL3Z) : Matrix (Fin 3) (Fin 3) ℤ) = Matrix.transvection i j c := rfl

@[simp]
lemma E_apply (i j : Fin 3) (h : i ≠ j) (c : ℤ) (a b : Fin 3) :
    (E i j h c : SL3Z) a b =
      (if a = b then 1 else 0) + (if i = a ∧ j = b then c else 0) := by
  simp [E, Matrix.transvection, Matrix.one_apply, Matrix.single]

@[simp]
lemma E_zero (i j : Fin 3) (h : i ≠ j) : E i j h 0 = 1 := by
  apply Matrix.SpecialLinearGroup.ext; intro a b; simp

lemma E_mul (i j : Fin 3) (h : i ≠ j) (c d : ℤ) :
    E i j h c * E i j h d = E i j h (c + d) := by
  apply Subtype.ext
  exact Matrix.transvection_mul_transvection_same i j h c d

lemma E_inv (i j : Fin 3) (h : i ≠ j) (c : ℤ) :
    (E i j h c)⁻¹ = E i j h (-c) := by
  symm
  apply eq_inv_of_mul_eq_one_left
  rw [E_mul, neg_add_cancel, E_zero]

lemma E_zpow (i j : Fin 3) (h : i ≠ j) (c : ℤ) :
    E i j h 1 ^ c = E i j h c := by
  induction c using Int.induction_on with
  | zero => simp [E_zero]
  | succ n ih =>
    rw [_root_.zpow_add_one, ih, E_mul]
  | pred n ih =>
    rw [_root_.zpow_sub_one, ih, E_inv, E_mul]
    simp [sub_eq_add_neg]

lemma E_pow (i j : Fin 3) (h : i ≠ j) (n : ℕ) :
    E i j h 1 ^ n = E i j h (n : ℤ) := by
  simpa using E_zpow i j h (n : ℤ)

lemma E_mul_apply (i j : Fin 3) (hij : i ≠ j) (c : ℤ) (A : SL3Z) (a b : Fin 3) :
    (E i j hij c * A) a b = A a b + (if a = i then c * A j b else 0) := by
  change ((Matrix.transvection i j c) * (A : Matrix (Fin 3) (Fin 3) ℤ)) a b = _
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.mul_apply, Matrix.single_apply,
    Matrix.one_apply]
  by_cases ha : a = i
  · subst ha
    rw [Finset.sum_eq_add_of_mem a j (Finset.mem_univ a) (Finset.mem_univ j) hij]
    · simp only [↓reduceIte, true_and, hij, hij.symm, add_zero, zero_add, one_mul]
    · intro x _ hx
      simp only [hx.1.symm, hx.2.symm, ↓reduceIte, and_false, add_zero, zero_mul]
  · rw [Finset.sum_eq_single a]
    · simp only [↓reduceIte, Ne.symm ha, false_and, add_zero, one_mul, ha]
    · intro x _ hx
      simp only [hx.symm, Ne.symm ha, false_and, ↓reduceIte, add_zero, zero_mul]
    · simp only [Finset.mem_univ, not_true_eq_false, false_implies]

lemma mul_E_apply (i j : Fin 3) (hij : i ≠ j) (c : ℤ) (A : SL3Z) (a b : Fin 3) :
    (A * E i j hij c) a b = A a b + (if b = j then c * A a i else 0) := by
  change ((A : Matrix (Fin 3) (Fin 3) ℤ) * (Matrix.transvection i j c)) a b = _
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.mul_apply, Matrix.single_apply,
    Matrix.one_apply]
  by_cases hb : b = j
  · subst hb
    rw [Finset.sum_eq_add_of_mem i b (Finset.mem_univ i) (Finset.mem_univ b) hij]
    · simp only [↓reduceIte, and_true, hij, mul_one, add_zero, zero_add]
      ring
    · intro x _ hx
      simp only [hx.1.symm, hx.2, ↓reduceIte, false_and, add_zero, mul_zero]
  · rw [Finset.sum_eq_single b]
    · simp only [↓reduceIte, Ne.symm hb, and_false, add_zero, mul_one, hb]
    · intro x _ hx
      simp only [hx, Ne.symm hb, and_false, ↓reduceIte, add_zero, mul_zero]
    · simp only [Finset.mem_univ, not_true_eq_false, false_implies]

lemma E_mul_apply_same (i j : Fin 3) (hij : i ≠ j) (c : ℤ) (A : SL3Z) (b : Fin 3) :
    (E i j hij c * A) i b = A i b + c * A j b := by
  rw [E_mul_apply]; simp only [↓reduceIte]

lemma E_mul_apply_of_ne (i j k : Fin 3) (hij : i ≠ j) (hki : k ≠ i) (c : ℤ) (A : SL3Z)
    (b : Fin 3) : (E i j hij c * A) k b = A k b := by
  rw [E_mul_apply]; simp only [hki, ↓reduceIte, add_zero]

lemma mul_E_apply_same (i j : Fin 3) (hij : i ≠ j) (c : ℤ) (A : SL3Z) (a : Fin 3) :
    (A * E i j hij c) a j = A a j + c * A a i := by
  rw [mul_E_apply]; simp only [↓reduceIte]

lemma mul_E_apply_of_ne (i j k : Fin 3) (hij : i ≠ j) (hkj : k ≠ j) (c : ℤ) (A : SL3Z)
    (a : Fin 3) : (A * E i j hij c) a k = A a k := by
  rw [mul_E_apply]; simp only [hkj, ↓reduceIte, add_zero]

lemma E_comm_eq_one {i j k l : Fin 3} (hij : i ≠ j) (hkl : k ≠ l)
    (hil : i ≠ l) (hjk : j ≠ k) (c d : ℤ) :
    ⁅E i j hij c, E k l hkl d⁆ = 1 := by
  rw [commutatorElement_def, E_inv, E_inv]
  have hmul : E i j hij c * E k l hkl d = E k l hkl d * E i j hij c := by
    apply Matrix.SpecialLinearGroup.ext; intro a b
    simp only [E_mul_apply, E_apply]
    by_cases hai : a = i
    · subst hai
      by_cases hak : a = k
      · subst hak
        simp only [↓reduceIte, true_and, hil, hjk.symm, false_and, add_zero]
        split_ifs <;> ring
      · simp only [hak, ↓reduceIte, true_and, Ne.symm hak, hjk.symm, false_and, add_zero]
        split_ifs <;> ring
    · by_cases hak : a = k
      · subst hak
        simp only [hai, ↓reduceIte, true_and, Ne.symm hai, hil, false_and, add_zero]
        split_ifs <;> ring
      · simp only [hai, hak, ↓reduceIte, Ne.symm hai, Ne.symm hak, false_and, add_zero]
  calc E i j hij c * E k l hkl d * E i j hij (-c) * E k l hkl (-d)
      = E k l hkl d * (E i j hij c * E i j hij (-c)) * E k l hkl (-d) := by
          rw [hmul]; simp only [mul_assoc]
    _ = 1 := by rw [E_mul, add_neg_cancel, E_zero, mul_one, E_mul, add_neg_cancel, E_zero]

lemma E_comm_eq_E {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (c d : ℤ) :
    ⁅E i j hij c, E j k hjk d⁆ = E i k hik (c * d) := by
  rw [commutatorElement_def, E_inv, E_inv]
  have hmul : E i j hij c * E j k hjk d = E i k hik (c * d) * (E j k hjk d * E i j hij c) := by
    apply Matrix.SpecialLinearGroup.ext; intro a b
    simp only [E_mul_apply, E_apply]
    by_cases hai : a = i
    · subst hai
      simp only [↓reduceIte, true_and, hij, hik, hij.symm, false_and, add_zero, mul_add]
      by_cases hkb : k = b
      · subst hkb; simp only [↓reduceIte, hjk, hjk.symm, mul_one, mul_zero, add_zero, zero_add]
      · simp only [hkb, ↓reduceIte, mul_zero, add_zero]; split_ifs <;> ring
    · by_cases haj : a = j
      · subst haj
        simp only [↓reduceIte, true_and, hij, hik, hjk.symm, false_and, add_zero]
        split_ifs <;> ring
      · simp only [hai, haj, ↓reduceIte, Ne.symm hai, Ne.symm haj, false_and, add_zero]
  calc E i j hij c * E j k hjk d * E i j hij (-c) * E j k hjk (-d)
      = E i k hik (c * d) * E j k hjk d * (E i j hij c * E i j hij (-c)) * E j k hjk (-d) := by
          rw [hmul]; simp only [mul_assoc]
    _ = E i k hik (c * d) := by
          rw [E_mul, add_neg_cancel, E_zero, mul_one, mul_assoc, E_mul, add_neg_cancel, E_zero, mul_one]

/-! ### Part 1: `Infinite SL3Z` -/

lemma sl3z_infinite : Infinite SL3Z :=
  Infinite.of_injective (fun n : ℤ => E 0 1 fne01 n) (by
    intro a b h
    have := congrArg (fun M : SL3Z => M 0 1) h
    simpa using this)

/-! ### Part 2: `Group.ResiduallyFinite SL3Z` -/

theorem sl3z_residuallyFinite : Group.ResiduallyFinite SL3Z := by
  apply Group.residuallyFinite_of_forall_exists_finite_monoidHom
  intro A hA
  have hex : ∃ i j : Fin 3,
      (A : Matrix (Fin 3) (Fin 3) ℤ) i j ≠ (1 : Matrix (Fin 3) (Fin 3) ℤ) i j := by
    by_contra hall
    push Not at hall
    apply hA
    ext i j
    exact hall i j
  obtain ⟨i, j, hij⟩ := hex
  let d : ℤ := (A : Matrix (Fin 3) (Fin 3) ℤ) i j - (1 : Matrix (Fin 3) (Fin 3) ℤ) i j
  have hd : d ≠ 0 := sub_ne_zero.mpr hij
  let m : ℕ := d.natAbs + 1
  have : NeZero m := ⟨Nat.succ_ne_zero _⟩
  refine ⟨Matrix.SpecialLinearGroup (Fin 3) (ZMod m), inferInstance, inferInstance,
    Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod m)), ?_⟩
  intro hmap
  have heq := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 3) (ZMod m) =>
    (M : Matrix (Fin 3) (Fin 3) (ZMod m)) i j) hmap
  have hcast : ((d : ℤ) : ZMod m) = 0 := by
    have heq' : ((A i j : ℤ) : ZMod m) = (((1 : Matrix (Fin 3) (Fin 3) ℤ) i j : ℤ) : ZMod m) := by
      simpa [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.SpecialLinearGroup.coe_one,
        Matrix.one_apply] using heq
    rw [show d = A i j - (1 : Matrix (Fin 3) (Fin 3) ℤ) i j from rfl, Int.cast_sub]
    exact sub_eq_zero.mpr heq'
  have hdvd : (m : ℤ) ∣ d := (ZMod.intCast_zmod_eq_zero_iff_dvd d m).mp hcast
  have hndvd : m ∣ d.natAbs := Int.natCast_dvd.mp hdvd
  have hle : m ≤ d.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hd) hndvd
  omega

/-! ### Part 3: Elementary generation and `Group.FG SL3Z` -/

def EGenSet : Set SL3Z :=
  {M | ∃ (i j : Fin 3) (h : i ≠ j), M = E i j h 1}

lemma E_mem_closure_EGenSet (i j : Fin 3) (h : i ≠ j) (c : ℤ) :
    E i j h c ∈ Subgroup.closure EGenSet := by
  rw [← E_zpow i j h c]
  exact zpow_mem (Subgroup.subset_closure (show E i j h 1 ∈ EGenSet from ⟨i, j, h, rfl⟩)) c

/-- Weyl element `w_{ij} = E_{ij}(1) E_{ji}(-1) E_{ij}(1)`. -/
def W (i j : Fin 3) (h : i ≠ j) : SL3Z :=
  E i j h 1 * E j i h.symm (-1) * E i j h 1

lemma W_mem_closure_EGenSet (i j : Fin 3) (h : i ≠ j) :
    W i j h ∈ Subgroup.closure EGenSet :=
  mul_mem (mul_mem (E_mem_closure_EGenSet i j h 1) (E_mem_closure_EGenSet j i h.symm (-1)))
    (E_mem_closure_EGenSet i j h 1)

lemma W_01_apply (a b : Fin 3) :
    (W 0 1 fne01 : SL3Z) a b = ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 1]] a b := by
  fin_cases a <;> fin_cases b <;> simp [W]

lemma W_02_apply (a b : Fin 3) :
    (W 0 2 fne02 : SL3Z) a b = ![![0, 0, 1], ![0, 1, 0], ![-1, 0, 0]] a b := by
  fin_cases a <;> fin_cases b <;> simp [W]

lemma W_12_apply (a b : Fin 3) :
    (W 1 2 fne12 : SL3Z) a b = ![![1, 0, 0], ![0, 0, 1], ![0, -1, 0]] a b := by
  fin_cases a <;> fin_cases b <;> simp [W]

lemma W_01_inv_apply (a b : Fin 3) :
    ((W 0 1 fne01)⁻¹ : SL3Z) a b = ![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]] a b := by
  let M : SL3Z := ⟨![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]], by decide⟩
  have h : (W 0 1 fne01 : SL3Z) * M = 1 := by
    apply Matrix.SpecialLinearGroup.ext; intro r s
    fin_cases r <;> fin_cases s <;>
      simp only [sl3_one_apply, M] <;> decide
  have hM : (W 0 1 fne01 : SL3Z)⁻¹ = M := (eq_inv_of_mul_eq_one_right h).symm
  rw [hM]

lemma W_02_inv_apply (a b : Fin 3) :
    ((W 0 2 fne02)⁻¹ : SL3Z) a b = ![![0, 0, -1], ![0, 1, 0], ![1, 0, 0]] a b := by
  let M : SL3Z := ⟨![![0, 0, -1], ![0, 1, 0], ![1, 0, 0]], by decide⟩
  have h : (W 0 2 fne02 : SL3Z) * M = 1 := by
    apply Matrix.SpecialLinearGroup.ext; intro r s
    fin_cases r <;> fin_cases s <;>
      simp only [sl3_one_apply, M] <;> decide
  have hM : (W 0 2 fne02 : SL3Z)⁻¹ = M := (eq_inv_of_mul_eq_one_right h).symm
  rw [hM]

lemma W_12_inv_apply (a b : Fin 3) :
    ((W 1 2 fne12)⁻¹ : SL3Z) a b = ![![1, 0, 0], ![0, 0, -1], ![0, 1, 0]] a b := by
  let M : SL3Z := ⟨![![1, 0, 0], ![0, 0, -1], ![0, 1, 0]], by decide⟩
  have h : (W 1 2 fne12 : SL3Z) * M = 1 := by
    apply Matrix.SpecialLinearGroup.ext; intro r s
    fin_cases r <;> fin_cases s <;>
      simp only [sl3_one_apply, M] <;> decide
  have hM : (W 1 2 fne12 : SL3Z)⁻¹ = M := (eq_inv_of_mul_eq_one_right h).symm
  rw [hM]

@[simp]
lemma sl2_one_apply (i j : Fin 2) :
    ((1 : SL2Z) : Matrix (Fin 2) (Fin 2) ℤ) i j = if i = j then 1 else 0 := by
  simp [Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply]

lemma sl2_det_eq_one (B : SL2Z) : B 0 0 * B 1 1 - B 0 1 * B 1 0 = 1 := by
  have hd : ((B : Matrix (Fin 2) (Fin 2) ℤ)).det = 1 := B.2
  rw [Matrix.det_fin_two] at hd
  exact hd

def mkSL2 (a b c d : ℤ) (h : a * d - b * c = 1) : SL2Z :=
  ⟨!![a, b; c, d], by rw [Matrix.det_fin_two_of]; exact h⟩

@[simp]
lemma mkSL2_apply (a b c d : ℤ) (h : a * d - b * c = 1) (i j : Fin 2) :
    ((mkSL2 a b c d h : SL2Z) : Matrix (Fin 2) (Fin 2) ℤ) i j = ![![a, b], ![c, d]] i j := by
  fin_cases i <;> fin_cases j <;> rfl

@[simp]
lemma sl2_inv_apply (B : SL2Z) (i j : Fin 2) :
    ((B⁻¹ : SL2Z) : Matrix (Fin 2) (Fin 2) ℤ) i j = ![![B 1 1, -B 0 1], ![-B 1 0, B 0 0]] i j := by
  have hd := sl2_det_eq_one B
  let M : SL2Z := mkSL2 (B 1 1) (-B 0 1) (-B 1 0) (B 0 0) (by linarith)
  have h : B * M = 1 := by
    apply Matrix.SpecialLinearGroup.ext; intro r s
    fin_cases r <;> fin_cases s <;>
      simp only [sl2_mul_apply, mkSL2_apply, sl2_one_apply, M,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      (try norm_num) <;> linarith
  have hM : B⁻¹ = M := (eq_inv_of_mul_eq_one_right h).symm
  rw [hM]; exact mkSL2_apply _ _ _ _ _ i j

lemma col_norm_pos (A : SL3Z) :
    0 < (A 0 0).natAbs + (A 1 0).natAbs + (A 2 0).natAbs := by
  by_contra h
  have h0 : A 0 0 = 0 := by omega
  have h1 : A 1 0 = 0 := by omega
  have h2 : A 2 0 = 0 := by omega
  have hdet := Matrix.SpecialLinearGroup.det_coe A
  rw [Matrix.det_fin_three, h0, h1, h2] at hdet
  norm_num at hdet

lemma int_eq_one_or_neg_one_of_natAbs_eq_one {z : ℤ} (h : z.natAbs = 1) :
    z = 1 ∨ z = -1 := by
  omega

lemma natAbs_eq_one_of_dvd_one {z : ℤ} (h : z ∣ 1) : z.natAbs = 1 :=
  Nat.eq_one_of_dvd_one (by simpa using Int.natAbs_dvd_natAbs.mpr h)

lemma row_reduce_col0 (A : SL3Z) :
    ∃ g ∈ Subgroup.closure EGenSet,
      (g * A) 0 0 = 1 ∧ (g * A) 1 0 = 0 ∧ (g * A) 2 0 = 0 := by
  suffices h : ∀ n : ℕ, ∀ A : SL3Z,
      (A 0 0).natAbs + (A 1 0).natAbs + (A 2 0).natAbs ≤ n →
      ∃ g ∈ Subgroup.closure EGenSet,
        (g * A) 0 0 = 1 ∧ (g * A) 1 0 = 0 ∧ (g * A) 2 0 = 0 by
    exact h _ A le_rfl
  intro n
  induction n with
  | zero =>
    intro A hle
    have := col_norm_pos A
    omega
  | succ n ih =>
    intro A hle
    by_cases hnorm : (A 0 0).natAbs + (A 1 0).natAbs + (A 2 0).natAbs = 1
    · by_cases h0 : (A 0 0).natAbs = 1
      · have h1 : A 1 0 = 0 := by omega
        have h2 : A 2 0 = 0 := by omega
        rcases int_eq_one_or_neg_one_of_natAbs_eq_one h0 with hp | hm
        · exact ⟨1, one_mem _, by simpa, by simpa, by simpa⟩
        · refine ⟨W 0 1 fne01 * W 0 1 fne01,
            mul_mem (W_mem_closure_EGenSet _ _ _) (W_mem_closure_EGenSet _ _ _), ?_, ?_, ?_⟩ <;>
          simp [W_01_apply, hm, h1, h2]
      · by_cases h1 : (A 1 0).natAbs = 1
        · have h0' : A 0 0 = 0 := by omega
          have h2 : A 2 0 = 0 := by omega
          rcases int_eq_one_or_neg_one_of_natAbs_eq_one h1 with hp | hm
          · refine ⟨W 0 1 fne01, W_mem_closure_EGenSet _ _ _, ?_, ?_, ?_⟩ <;>
            simp [W_01_apply, h0', hp, h2]
          · refine ⟨(W 0 1 fne01)⁻¹, inv_mem (W_mem_closure_EGenSet _ _ _), ?_, ?_, ?_⟩ <;>
            simp [W_01_inv_apply, h0', hm, h2]
        · have h2 : (A 2 0).natAbs = 1 := by omega
          have h0' : A 0 0 = 0 := by omega
          have h1' : A 1 0 = 0 := by omega
          rcases int_eq_one_or_neg_one_of_natAbs_eq_one h2 with hp | hm
          · refine ⟨W 0 2 fne02, W_mem_closure_EGenSet _ _ _, ?_, ?_, ?_⟩ <;>
            simp [W_02_apply, h0', h1', hp]
          · refine ⟨(W 0 2 fne02)⁻¹, inv_mem (W_mem_closure_EGenSet _ _ _), ?_, ?_, ?_⟩ <;>
            simp [W_02_inv_apply, h0', h1', hm]
    · have hex_pair : ∃ (i j : Fin 3) (hij : i ≠ j),
          A i 0 ≠ 0 ∧ A j 0 ≠ 0 ∧ (A j 0).natAbs ≤ (A i 0).natAbs := by
        have hpos := col_norm_pos A
        by_cases h0 : A 0 0 = 0
        · by_cases h1 : A 1 0 = 0
          · have h2 : (A 2 0).natAbs = 1 := by
              have hdet := Matrix.SpecialLinearGroup.det_coe A
              rw [Matrix.det_fin_three, h0, h1] at hdet
              exact natAbs_eq_one_of_dvd_one ⟨A 0 1 * A 1 2 - A 0 2 * A 1 1, by linarith⟩
            exact absurd (by simp [h0, h1, h2]) hnorm
          · have h2 : A 2 0 ≠ 0 := by
              intro h2
              have hdet := Matrix.SpecialLinearGroup.det_coe A
              rw [Matrix.det_fin_three, h0, h2] at hdet
              have h1abs := natAbs_eq_one_of_dvd_one (z := A 1 0)
                ⟨-(A 0 1 * A 2 2 - A 0 2 * A 2 1), by linarith⟩
              exact absurd (by simp [h0, h1abs, h2]) hnorm
            by_cases hle' : (A 1 0).natAbs ≤ (A 2 0).natAbs
            · exact ⟨2, 1, by decide, h2, h1, hle'⟩
            · exact ⟨1, 2, by decide, h1, h2, by omega⟩
        · by_cases h1 : A 1 0 = 0
          · have h2 : A 2 0 ≠ 0 := by
              intro h2
              have hdet := Matrix.SpecialLinearGroup.det_coe A
              rw [Matrix.det_fin_three, h1, h2] at hdet
              have h0abs := natAbs_eq_one_of_dvd_one (z := A 0 0)
                ⟨A 1 1 * A 2 2 - A 1 2 * A 2 1, by linarith⟩
              exact absurd (by simp [h0abs, h1, h2]) hnorm
            by_cases hle' : (A 0 0).natAbs ≤ (A 2 0).natAbs
            · exact ⟨2, 0, by decide, h2, h0, hle'⟩
            · exact ⟨0, 2, by decide, h0, h2, by omega⟩
          · by_cases hle' : (A 1 0).natAbs ≤ (A 0 0).natAbs
            · exact ⟨0, 1, by decide, h0, h1, hle'⟩
            · exact ⟨1, 0, by decide, h1, h0, by omega⟩
      obtain ⟨i, j, hij, _, hj, hji⟩ := hex_pair
      let c := -(A i 0 / A j 0)
      let A' := E i j hij c * A
      have hval : A' i 0 = A i 0 % A j 0 := by
        rw [E_mul_apply_same]
        have := Int.mul_ediv_add_emod (A i 0) (A j 0)
        dsimp [c]; linarith
      have hlt : (A' i 0).natAbs < (A i 0).natAbs := by
        rw [hval]
        have h1 : A i 0 % A j 0 < |A j 0| := Int.emod_lt_abs (A i 0) hj
        have h2 : 0 ≤ A i 0 % A j 0 := Int.emod_nonneg (A i 0) hj
        have h3 : (A i 0 % A j 0).natAbs < (A j 0).natAbs := by
          exact Int.ofNat_lt.mp (by rw [Int.natAbs_of_nonneg h2]; simpa [Int.natCast_natAbs] using h1)
        exact lt_of_lt_of_le h3 hji
      have hnorm' : (A' 0 0).natAbs + (A' 1 0).natAbs + (A' 2 0).natAbs ≤ n := by
        fin_cases i
        · have h1 : (A' 1 0).natAbs = (A 1 0).natAbs :=
            congrArg Int.natAbs (E_mul_apply_of_ne 0 j 1 hij (by decide) c A 0)
          have h2 : (A' 2 0).natAbs = (A 2 0).natAbs :=
            congrArg Int.natAbs (E_mul_apply_of_ne 0 j 2 hij (by decide) c A 0)
          change (A' 0 0).natAbs < (A 0 0).natAbs at hlt
          omega
        · have h0 : (A' 0 0).natAbs = (A 0 0).natAbs :=
            congrArg Int.natAbs (E_mul_apply_of_ne 1 j 0 hij (by decide) c A 0)
          have h2 : (A' 2 0).natAbs = (A 2 0).natAbs :=
            congrArg Int.natAbs (E_mul_apply_of_ne 1 j 2 hij (by decide) c A 0)
          change (A' 1 0).natAbs < (A 1 0).natAbs at hlt
          omega
        · have h0 : (A' 0 0).natAbs = (A 0 0).natAbs :=
            congrArg Int.natAbs (E_mul_apply_of_ne 2 j 0 hij (by decide) c A 0)
          have h1 : (A' 1 0).natAbs = (A 1 0).natAbs :=
            congrArg Int.natAbs (E_mul_apply_of_ne 2 j 1 hij (by decide) c A 0)
          change (A' 2 0).natAbs < (A 2 0).natAbs at hlt
          omega
      obtain ⟨g, hg, hres⟩ := ih A' hnorm'
      refine ⟨g * E i j hij c, mul_mem hg (E_mem_closure_EGenSet i j hij c), ?_⟩
      simpa [A', mul_assoc] using hres

lemma row_reduce_block23 (A : SL3Z) (h00 : A 0 0 = 1) (h10 : A 1 0 = 0) (h20 : A 2 0 = 0) :
    ∃ g ∈ Subgroup.closure EGenSet,
      (g * A) 0 0 = 1 ∧ (g * A) 1 0 = 0 ∧ (g * A) 2 0 = 0 ∧
      (g * A) 1 1 = 1 ∧ (g * A) 2 1 = 0 ∧ (g * A) 2 2 = 1 := by
  suffices h : ∀ n : ℕ, ∀ A : SL3Z,
      A 0 0 = 1 → A 1 0 = 0 → A 2 0 = 0 →
      (A 1 1).natAbs + (A 2 1).natAbs ≤ n →
      ∃ g ∈ Subgroup.closure EGenSet,
        (g * A) 0 0 = 1 ∧ (g * A) 1 0 = 0 ∧ (g * A) 2 0 = 0 ∧
        (g * A) 1 1 = 1 ∧ (g * A) 2 1 = 0 ∧ (g * A) 2 2 = 1 by
    exact h _ A h00 h10 h20 le_rfl
  intro n
  induction n with
  | zero =>
    intro A h00 h10 h20 hle
    have h1 : A 1 1 = 0 := by omega
    have h2 : A 2 1 = 0 := by omega
    have hdet := Matrix.SpecialLinearGroup.det_coe A
    rw [Matrix.det_fin_three, h00, h10, h20, h1, h2] at hdet
    norm_num at hdet
  | succ n ih =>
    intro A h00 h10 h20 hle
    by_cases h2 : A 2 1 = 0
    · have hdet := Matrix.SpecialLinearGroup.det_coe A
      rw [Matrix.det_fin_three, h00, h10, h20, h2] at hdet
      have hprod : A 1 1 * A 2 2 = 1 := by linarith
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hprod with ⟨h11, h22⟩ | ⟨h11, h22⟩
      · exact ⟨1, one_mem _, by simpa, by simpa, by simpa, by simpa, by simpa, by simpa⟩
      · refine ⟨W 1 2 fne12 * W 1 2 fne12,
          mul_mem (W_mem_closure_EGenSet _ _ _) (W_mem_closure_EGenSet _ _ _),
          ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [W_12_apply, h00, h10, h20, h11, h2, h22]
    · by_cases h1 : A 1 1 = 0
      · have hdet := Matrix.SpecialLinearGroup.det_coe A
        rw [Matrix.det_fin_three, h00, h10, h20, h1] at hdet
        have h2abs := natAbs_eq_one_of_dvd_one (z := A 2 1) ⟨-A 1 2, by linarith⟩
        rcases int_eq_one_or_neg_one_of_natAbs_eq_one h2abs with hp | hm
        · have h12 : A 1 2 = -1 := by rw [hp] at hdet; linarith
          refine ⟨W 1 2 fne12, W_mem_closure_EGenSet _ _ _,
            ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp only [sl3_mul_apply, W_12_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, h00, h10, h20, h1, hp, h12] <;>
          norm_num
        · have h12 : A 1 2 = 1 := by rw [hm] at hdet; linarith
          refine ⟨(W 1 2 fne12)⁻¹, inv_mem (W_mem_closure_EGenSet _ _ _),
            ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp only [sl3_mul_apply, W_12_inv_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, h00, h10, h20, h1, hm, h12] <;>
          norm_num
      · by_cases hle' : (A 2 1).natAbs ≤ (A 1 1).natAbs
        · let c := -(A 1 1 / A 2 1)
          let A' := E 1 2 fne12 c * A
          have h00' : A' 0 0 = 1 := by
            rw [E_mul_apply_of_ne 1 2 0 (by decide) (by decide)]; exact h00
          have h10' : A' 1 0 = 0 := by
            rw [E_mul_apply_same]; simp [h10, h20]
          have h20' : A' 2 0 = 0 := by
            rw [E_mul_apply_of_ne 1 2 2 (by decide) (by decide)]; exact h20
          have h21' : A' 2 1 = A 2 1 := E_mul_apply_of_ne 1 2 2 (by decide) (by decide) c A 1
          have h11' : A' 1 1 = A 1 1 % A 2 1 := by
            rw [E_mul_apply_same]
            have := Int.mul_ediv_add_emod (A 1 1) (A 2 1)
            dsimp [c]; linarith
          have hlt : (A' 1 1).natAbs < (A 2 1).natAbs := by
            rw [h11']
            have hlt1 := Int.emod_lt_abs (A 1 1) h2
            have hnn1 := Int.emod_nonneg (A 1 1) h2
            exact Int.ofNat_lt.mp (by rw [Int.natAbs_of_nonneg hnn1]; simpa [Int.natCast_natAbs] using hlt1)
          obtain ⟨g, hg, hres⟩ := ih A' h00' h10' h20' (by omega)
          refine ⟨g * E 1 2 fne12 c, mul_mem hg (E_mem_closure_EGenSet _ _ _ c), ?_⟩
          simpa [A', mul_assoc] using hres
        · let c := -(A 2 1 / A 1 1)
          let A' := E 2 1 fne21 c * A
          have h00' : A' 0 0 = 1 := by
            rw [E_mul_apply_of_ne 2 1 0 (by decide) (by decide)]; exact h00
          have h10' : A' 1 0 = 0 := by
            rw [E_mul_apply_of_ne 2 1 1 (by decide) (by decide)]; exact h10
          have h20' : A' 2 0 = 0 := by
            rw [E_mul_apply_same]; simp [h10, h20]
          have h11' : A' 1 1 = A 1 1 := E_mul_apply_of_ne 2 1 1 (by decide) (by decide) c A 1
          have h21' : A' 2 1 = A 2 1 % A 1 1 := by
            rw [E_mul_apply_same]
            have := Int.mul_ediv_add_emod (A 2 1) (A 1 1)
            dsimp [c]; linarith
          have hlt : (A' 2 1).natAbs < (A 1 1).natAbs := by
            rw [h21']
            have hlt1 := Int.emod_lt_abs (A 2 1) h1
            have hnn1 := Int.emod_nonneg (A 2 1) h1
            exact Int.ofNat_lt.mp (by rw [Int.natAbs_of_nonneg hnn1]; simpa [Int.natCast_natAbs] using hlt1)
          obtain ⟨g, hg, hres⟩ := ih A' h00' h10' h20' (by omega)
          refine ⟨g * E 2 1 fne21 c, mul_mem hg (E_mem_closure_EGenSet _ _ _ c), ?_⟩
          simpa [A', mul_assoc] using hres

theorem closure_EGenSet_eq_top : Subgroup.closure EGenSet = ⊤ := by
  rw [eq_top_iff]
  intro A _
  obtain ⟨g₁, hg₁, h00, h10, h20⟩ := row_reduce_col0 A
  obtain ⟨g₂, hg₂, h00', h10', h20', h11', h21', h22'⟩ :=
    row_reduce_block23 (g₁ * A) h00 h10 h20
  let B := g₂ * (g₁ * A)
  have hB : B = E 1 2 fne12 (B 1 2) * E 0 2 fne02 (B 0 2) *
      E 0 1 fne01 (B 0 1) := by
    apply Matrix.SpecialLinearGroup.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp <;>
      first | exact h00' | exact h10' | exact h20' | exact h11' | exact h21' | exact h22'
  have hBmem : B ∈ Subgroup.closure EGenSet := by
    rw [hB]
    exact mul_mem (mul_mem (E_mem_closure_EGenSet _ _ _ _) (E_mem_closure_EGenSet _ _ _ _))
      (E_mem_closure_EGenSet _ _ _ _)
  have hA : A = g₁⁻¹ * (g₂⁻¹ * B) := by simp [B]
  rw [hA]
  exact mul_mem (inv_mem hg₁) (mul_mem (inv_mem hg₂) hBmem)

lemma EGenSet_finite : EGenSet.Finite := by
  let f : Fin 3 × Fin 3 → SL3Z := fun p =>
    if h : p.1 ≠ p.2 then E p.1 p.2 h 1 else 1
  refine (Set.finite_range f).subset ?_
  rintro M ⟨i, j, hij, rfl⟩
  exact ⟨(i, j), by simp [f, hij]⟩

instance sl3z_fg : Group.FG SL3Z := by
  rw [Group.fg_iff]
  exact ⟨EGenSet, closure_EGenSet_eq_top, EGenSet_finite⟩

/-! ### Part 4: The FAb property of `SL₃(ℤ)` via Mennicke symbols -/

/-- Principal congruence subgroup `Γ₃(m)`. -/
def Gamma3 (m : ℕ) : Subgroup SL3Z :=
  (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod m))).ker

/-- Elementary normal subgroup `E₃(ℤ, m)`. -/
def E3m (m : ℕ) : Subgroup SL3Z :=
  Subgroup.normalClosure {M : SL3Z | ∃ (i j : Fin 3) (h : i ≠ j), M = E i j h (m : ℤ)}

instance E3m_normal (m : ℕ) : (E3m m).Normal := Subgroup.normalClosure_normal
instance Gamma3_normal (m : ℕ) : (Gamma3 m).Normal := (Matrix.SpecialLinearGroup.map _).normal_ker

lemma Gamma3_finiteIndex (m : ℕ) [NeZero m] : (Gamma3 m).FiniteIndex :=
  Subgroup.finiteIndex_ker (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod m)))

lemma E_mul_mem_E3m (m : ℕ) (i j : Fin 3) (h : i ≠ j) {c : ℤ} (hc : (m : ℤ) ∣ c) :
    E i j h c ∈ E3m m := by
  obtain ⟨k, rfl⟩ := hc
  have hbase : E i j h (m : ℤ) ∈ E3m m :=
    Subgroup.subset_normalClosure ⟨i, j, h, rfl⟩
  have heq : E i j h (m * k) = (E i j h (m : ℤ)) ^ k := by
    rw [← E_zpow i j h (m : ℤ), ← _root_.zpow_mul, E_zpow]
  rw [heq]
  exact zpow_mem hbase k

lemma mem_Gamma3_iff (m : ℕ) (A : SL3Z) :
    A ∈ Gamma3 m ↔ ∀ i j : Fin 3,
      (m : ℤ) ∣ (A i j - (1 : Matrix (Fin 3) (Fin 3) ℤ) i j) := by
  constructor
  · intro hA i j
    have heq := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 3) (ZMod m) =>
      (M : Matrix (Fin 3) (Fin 3) (ZMod m)) i j) hA
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub]
    apply sub_eq_zero.mpr
    simpa [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.SpecialLinearGroup.coe_one,
      Matrix.one_apply] using heq
  · intro h
    apply Matrix.SpecialLinearGroup.ext; intro i j
    have h0 : ((A i j - (1 : Matrix (Fin 3) (Fin 3) ℤ) i j : ℤ) : ZMod m) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr (h i j)
    rw [Int.cast_sub] at h0
    simpa [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.SpecialLinearGroup.coe_one,
      Matrix.one_apply] using sub_eq_zero.mp h0

lemma E3m_le_Gamma3 (m : ℕ) : E3m m ≤ Gamma3 m := by
  refine Subgroup.normalClosure_le_normal ?_
  rintro M ⟨i, j, h, rfl⟩
  change E i j h (m : ℤ) ∈ Gamma3 m
  rw [mem_Gamma3_iff]
  intro a b
  simp only [E_apply, Matrix.one_apply]
  by_cases h1 : a = b
  · subst h1
    have h2 : ¬(i = a ∧ j = a) := fun ⟨hi, hj⟩ => h (hi.trans hj.symm)
    simp only [↓reduceIte, h2, add_zero, sub_self]; exact dvd_zero _
  · by_cases h2 : i = a ∧ j = b
    · simp only [h1, h2, ↓reduceIte, zero_add, sub_zero]; exact dvd_rfl
    · simp only [h1, h2, ↓reduceIte, add_zero, sub_self]; exact dvd_zero _

/-- Congruence subgroup `Γ₂(m)` as a predicate on `SL2Z`. -/
def inGamma2 (m : ℕ) (B : SL2Z) : Prop :=
  (m : ℤ) ∣ (B 0 0 - 1) ∧ (m : ℤ) ∣ B 0 1 ∧ (m : ℤ) ∣ B 1 0 ∧ (m : ℤ) ∣ (B 1 1 - 1)

def ι12 (B : SL2Z) : SL3Z :=
  ⟨!![B 0 0, B 0 1, 0; B 1 0, B 1 1, 0; 0, 0, 1], by
    have hd := sl2_det_eq_one B
    rw [Matrix.det_fin_three]; simpa using hd⟩

def ι23 (B : SL2Z) : SL3Z :=
  ⟨!![1, 0, 0; 0, B 0 0, B 0 1; 0, B 1 0, B 1 1], by
    have hd := sl2_det_eq_one B
    rw [Matrix.det_fin_three]; simpa using hd⟩

def ι13 (B : SL2Z) : SL3Z :=
  ⟨!![B 0 0, 0, B 0 1; 0, 1, 0; B 1 0, 0, B 1 1], by
    have hd := sl2_det_eq_one B
    rw [Matrix.det_fin_three]; simp; linarith⟩

@[simp] lemma ι12_apply (B : SL2Z) (i j : Fin 3) :
    ι12 B i j = ![![B 0 0, B 0 1, 0], ![B 1 0, B 1 1, 0], ![0, 0, 1]] i j := by
  fin_cases i <;> fin_cases j <;> rfl
@[simp] lemma ι23_apply (B : SL2Z) (i j : Fin 3) :
    ι23 B i j = ![![1, 0, 0], ![0, B 0 0, B 0 1], ![0, B 1 0, B 1 1]] i j := by
  fin_cases i <;> fin_cases j <;> rfl
@[simp] lemma ι13_apply (B : SL2Z) (i j : Fin 3) :
    ι13 B i j = ![![B 0 0, 0, B 0 1], ![0, 1, 0], ![B 1 0, 0, B 1 1]] i j := by
  fin_cases i <;> fin_cases j <;> rfl

lemma ι12_mul (B₁ B₂ : SL2Z) : ι12 (B₁ * B₂) = ι12 B₁ * ι12 B₂ := by
  apply Matrix.SpecialLinearGroup.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp

lemma ι12_one : ι12 1 = 1 := by
  apply Matrix.SpecialLinearGroup.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp

lemma ι12_inv (B : SL2Z) : ι12 B⁻¹ = (ι12 B)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← ι12_mul, inv_mul_cancel, ι12_one]

lemma ι12_mem_Gamma3 {m : ℕ} {B : SL2Z} (hB : inGamma2 m B) : ι12 B ∈ Gamma3 m := by
  rw [mem_Gamma3_iff]
  obtain ⟨h00, h01, h10, h11⟩ := hB
  intro i j; fin_cases i <;> fin_cases j <;> simp [ι12, h00, h01, h10, h11]

lemma ι23_mem_Gamma3 {m : ℕ} {B : SL2Z} (hB : inGamma2 m B) : ι23 B ∈ Gamma3 m := by
  rw [mem_Gamma3_iff]
  obtain ⟨h00, h01, h10, h11⟩ := hB
  intro i j; fin_cases i <;> fin_cases j <;> simp [ι23, h00, h01, h10, h11]

/-- Helper: build `B ∈ Γ₂(m)` with given coprime first column `(a, b)` where `a ≡ 1 (m), m ∣ b`. -/
lemma exists_Gamma2_col {m : ℕ} {a b : ℤ} (ha : (m : ℤ) ∣ (a - 1)) (hb : (m : ℤ) ∣ b)
    (hcop : IsCoprime a b) : ∃ B : SL2Z, inGamma2 m B ∧ B 0 0 = a ∧ B 1 0 = b := by
  obtain ⟨v, u', hvu⟩ := hcop
  let u := -u'
  have hdet0 : a * v - b * u = 1 := by dsimp [u]; linarith
  let x := u * (1 - a)
  let y := v - u * b
  have hdet : a * y - b * x = 1 := by dsimp [x, y]; linarith
  let B : SL2Z := mkSL2 a x b y (by linarith)
  refine ⟨B, ⟨by simpa [B] using ha, ?_, by simpa [B] using hb, ?_⟩,
    by simp [B], by simp [B]⟩
  · simp only [B, mkSL2_apply, Matrix.cons_val_zero, Matrix.cons_val_one, x]
    have h1a : (m : ℤ) ∣ (1 - a) := by simpa [neg_sub] using dvd_neg.mpr ha
    exact dvd_mul_of_dvd_right h1a u
  · change (m : ℤ) ∣ (v - u * b - 1)
    have h2 : v - u * b - 1 = v * (1 - a) := by linarith
    rw [h2]
    exact dvd_mul_of_dvd_right (by simpa [neg_sub] using dvd_neg.mpr ha) v

/-- Helper: Bass stable range for `ℤ` relative to `m`. -/
lemma bass_stable_range {m : ℕ} {a b c : ℤ} (ha : (m : ℤ) ∣ (a - 1))
    (hcop : IsCoprime a (Int.gcd b c : ℤ)) (ha0 : a ≠ 0) :
    ∃ k : ℤ, IsCoprime a (b + (m : ℤ) * k * c) := by
  classical
  let P : ℕ := (a.natAbs.primeFactors.filter (fun p => ¬ p ∣ b.natAbs)).prod id
  refine ⟨(P : ℤ), ?_⟩
  rw [Int.isCoprime_iff_nat_coprime]
  by_contra hnc
  obtain ⟨p, hp, hpa, hpb'⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
  have hpa_int : (p : ℤ) ∣ a := Int.natCast_dvd.mpr hpa
  have hpb'_int : (p : ℤ) ∣ (b + (m : ℤ) * (P : ℤ) * c) := Int.natCast_dvd.mpr hpb'
  have hpm : ¬ (p : ℤ) ∣ (m : ℤ) := by
    intro hpm
    have h1 : (p : ℤ) ∣ (a - 1) := dvd_trans hpm ha
    have h2 : (p : ℤ) ∣ 1 := by
      have : a - (a - 1) = 1 := by ring
      rw [← this]; exact dvd_sub hpa_int h1
    have : p = 1 := Nat.eq_one_of_dvd_one (Int.natCast_dvd.mp h2)
    exact hp.ne_one this
  by_cases hpb : p ∣ b.natAbs
  · have hpb_int : (p : ℤ) ∣ b := Int.natCast_dvd.mpr hpb
    have hpmPc : (p : ℤ) ∣ (m : ℤ) * (P : ℤ) * c := by
      have := dvd_sub hpb'_int hpb_int
      simpa using this
    have hp_not_P : ¬ p ∣ P := by
      intro hpP
      rw [Prime.dvd_finsetProd_iff hp.prime] at hpP
      obtain ⟨q, hq, hpq⟩ := hpP
      rw [Finset.mem_filter] at hq
      have hqp : q = p := ((Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hq.1)).mp hpq).symm
      exact hq.2 (hqp ▸ hpb)
    have hp_not_m : ¬ p ∣ m := fun h => hpm (Int.natCast_dvd_natCast.mpr h)
    have hpc : (p : ℤ) ∣ c := by
      have hp_nat : p ∣ m * P * c.natAbs := by
        simpa [Int.natAbs_mul] using Int.natCast_dvd.mp hpmPc
      rcases hp.dvd_mul.mp hp_nat with hmp | hc'
      · rcases hp.dvd_mul.mp hmp with hm' | hP'
        · exact absurd hm' hp_not_m
        · exact absurd hP' hp_not_P
      · exact Int.natCast_dvd.mpr hc'
    have hpg : (p : ℤ) ∣ (Int.gcd b c : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.dvd_gcd hpb (Int.natCast_dvd.mp hpc))
    have h1 : (p : ℤ) ∣ 1 := by
      obtain ⟨r, s, hrs⟩ := hcop
      rw [← hrs]
      exact dvd_add (dvd_mul_of_dvd_right hpa_int r) (dvd_mul_of_dvd_right hpg s)
    exact hp.ne_one (Nat.eq_one_of_dvd_one (Int.natCast_dvd.mp h1))
  · have hp_mem : p ∈ a.natAbs.primeFactors.filter (fun q => ¬ q ∣ b.natAbs) := by
      rw [Finset.mem_filter, Nat.mem_primeFactors]
      exact ⟨⟨hp, hpa, Int.natAbs_ne_zero.mpr ha0⟩, hpb⟩
    have hpP : p ∣ P := Finset.dvd_prod_of_mem id hp_mem
    have hpmPc : (p : ℤ) ∣ (m : ℤ) * (P : ℤ) * c :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hpP) _) _
    have hpb_int : (p : ℤ) ∣ b := by
      have := dvd_sub hpb'_int hpmPc
      simpa using this
    exact hpb (Int.natCast_dvd.mp hpb_int)

/-- Centrality of `⟦ι12 B⟧` in `SL3Z ⧸ E3m m`. -/
lemma comm_E_ι12_mem_E3m {m : ℕ} {B : SL2Z} (hB : inGamma2 m B)
    (i j : Fin 3) (hij : i ≠ j) :
    ⁅E i j hij 1, ι12 B⁆ ∈ E3m m := by
  obtain ⟨ha, hx, hb, hy⟩ := hB
  set a := B 0 0; set x := B 0 1; set b := B 1 0; set y := B 1 1
  have hdet : a * y - b * x = 1 := by
    have hd := sl2_det_eq_one B
    change a * y - x * b = 1 at hd
    linarith
  have h02 : ⁅E 0 2 fne02 1, ι12 B⁆ ∈ E3m m := by
    have heq : ⁅E 0 2 fne02 1, ι12 B⁆ =
        E 0 2 fne02 (1 - a) * E 1 2 fne12 (-b) := by
      rw [commutatorElement_def, E_inv, ← ι12_inv]
      apply Matrix.SpecialLinearGroup.ext; intro r s
      fin_cases r <;> fin_cases s <;> simp [a, b] <;> nlinarith
    rw [heq]
    exact mul_mem (E_mul_mem_E3m m 0 2 (by decide) (by simpa [neg_sub] using dvd_neg.mpr ha))
      (E_mul_mem_E3m m 1 2 (by decide) (dvd_neg.mpr hb))
  have h12 : ⁅E 1 2 fne12 1, ι12 B⁆ ∈ E3m m := by
    have heq : ⁅E 1 2 fne12 1, ι12 B⁆ =
        E 0 2 fne02 (-x) * E 1 2 fne12 (1 - y) := by
      rw [commutatorElement_def, E_inv, ← ι12_inv]
      apply Matrix.SpecialLinearGroup.ext; intro r s
      fin_cases r <;> fin_cases s <;> simp [x, y] <;> nlinarith
    rw [heq]
    exact mul_mem (E_mul_mem_E3m m 0 2 (by decide) (dvd_neg.mpr hx))
      (E_mul_mem_E3m m 1 2 (by decide) (by simpa [neg_sub] using dvd_neg.mpr hy))
  have h20 : ⁅E 2 0 fne20 1, ι12 B⁆ ∈ E3m m := by
    have heq : ⁅E 2 0 fne20 1, ι12 B⁆ =
        E 2 0 fne20 (1 - y) * E 2 1 fne21 x := by
      rw [commutatorElement_def, E_inv, ← ι12_inv]
      apply Matrix.SpecialLinearGroup.ext; intro r s
      fin_cases r <;> fin_cases s <;> simp [x, y] <;> nlinarith
    rw [heq]
    exact mul_mem (E_mul_mem_E3m m 2 0 (by decide) (by simpa [neg_sub] using dvd_neg.mpr hy))
      (E_mul_mem_E3m m 2 1 (by decide) hx)
  have h21 : ⁅E 2 1 fne21 1, ι12 B⁆ ∈ E3m m := by
    have heq : ⁅E 2 1 fne21 1, ι12 B⁆ =
        E 2 0 fne20 b * E 2 1 fne21 (1 - a) := by
      rw [commutatorElement_def, E_inv, ← ι12_inv]
      apply Matrix.SpecialLinearGroup.ext; intro r s
      fin_cases r <;> fin_cases s <;> simp [a, b] <;> nlinarith
    rw [heq]
    exact mul_mem (E_mul_mem_E3m m 2 0 (by decide) hb)
      (E_mul_mem_E3m m 2 1 (by decide) (by simpa [neg_sub] using dvd_neg.mpr ha))
  -- Use `mk' (E3m m)` so E01 and E10 follow as commutators of already-commuting elements
  let q := QuotientGroup.mk' (E3m m)
  have hcomm_of_mem : ∀ g : SL3Z, ⁅g, ι12 B⁆ ∈ E3m m ↔ Commute (q g) (q (ι12 B)) := by
    intro g
    rw [commute_iff_eq, ← mul_inv_eq_one]
    have hEq : q ⁅g, ι12 B⁆ = q g * q (ι12 B) * (q (ι12 B) * q g)⁻¹ := by
      simp [commutatorElement_def, mul_assoc]
    rw [← hEq, show q ⁅g, ι12 B⁆ = 1 ↔ ⁅g, ι12 B⁆ ∈ E3m m from QuotientGroup.eq_one_iff _]
  have hc02 : Commute (q (E 0 2 fne02 1)) (q (ι12 B)) := (hcomm_of_mem _).mp h02
  have hc12 : Commute (q (E 1 2 fne12 1)) (q (ι12 B)) := (hcomm_of_mem _).mp h12
  have hc20 : Commute (q (E 2 0 fne20 1)) (q (ι12 B)) := (hcomm_of_mem _).mp h20
  have hc21 : Commute (q (E 2 1 fne21 1)) (q (ι12 B)) := (hcomm_of_mem _).mp h21
  rw [hcomm_of_mem]
  fin_cases i <;> fin_cases j <;> (try contradiction)
  · have hE : E 0 1 fne01 1 = ⁅E 0 2 fne02 1, E 2 1 fne21 1⁆ := by
      simpa using (E_comm_eq_E (i := 0) (j := 2) (k := 1) (by decide) (by decide) (by decide) 1 1).symm
    change Commute (q (E 0 1 fne01 1)) (q (ι12 B))
    rw [hE, commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv]
    exact ((hc02.mul_left hc21).mul_left hc02.inv_left).mul_left hc21.inv_left
  · exact hc02
  · have hE : E 1 0 fne10 1 = ⁅E 1 2 fne12 1, E 2 0 fne20 1⁆ := by
      simpa using (E_comm_eq_E (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide) 1 1).symm
    change Commute (q (E 1 0 fne10 1)) (q (ι12 B))
    rw [hE, commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv]
    exact ((hc12.mul_left hc20).mul_left hc12.inv_left).mul_left hc20.inv_left
  · exact hc12
  · exact hc20
  · exact hc21

lemma ι12_central_in_quot {m : ℕ} {B : SL2Z} (hB : inGamma2 m B) :
    QuotientGroup.mk' (E3m m) (ι12 B) ∈ Subgroup.center (SL3Z ⧸ E3m m) := by
  let q := QuotientGroup.mk' (E3m m)
  rw [Subgroup.mem_center_iff]
  intro x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (E3m m) x
  have hmem : g ∈ Subgroup.closure EGenSet := by
    rw [closure_EGenSet_eq_top]; trivial
  refine Subgroup.closure_induction (fun y hy => ?_) ?_ (fun y z _ _ hy hz => ?_)
    (fun y _ hy => ?_) hmem
  · obtain ⟨i, j, hij, rfl⟩ := hy
    have hcomm := comm_E_ι12_mem_E3m hB i j hij
    have h1 : q ⁅E i j hij 1, ι12 B⁆ = 1 :=
      (QuotientGroup.eq_one_iff _).mpr hcomm
    simp only [commutatorElement_def, map_mul, map_inv] at h1
    have h2 : q (E i j hij 1) * q (ι12 B) * (q (ι12 B) * q (E i j hij 1))⁻¹ = 1 := by
      simpa [mul_assoc] using h1
    exact mul_inv_eq_one.mp h2
  · simp
  · simp only [map_mul] at hy hz ⊢
    rw [mul_assoc, hz, ← mul_assoc, hy, mul_assoc]
  · simp only [map_inv] at hy ⊢
    exact (Commute.inv_left (by exact hy)).eq

lemma ι23_eq_ι12_in_quot {m : ℕ} {B : SL2Z} (hB : inGamma2 m B) :
    QuotientGroup.mk' (E3m m) (ι23 B) = QuotientGroup.mk' (E3m m) (ι12 B) := by
  let P : SL3Z := ⟨!![0, 0, 1; 1, 0, 0; 0, 1, 0], by rw [Matrix.det_fin_three]; simp⟩
  have hP_app : ∀ i j : Fin 3, P i j = ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]] i j := by
    intro i j; fin_cases i <;> fin_cases j <;> rfl
  let Q : SL3Z := ⟨!![0, 1, 0; 0, 0, 1; 1, 0, 0], by rw [Matrix.det_fin_three]; simp⟩
  have hQ_app : ∀ i j : Fin 3, Q i j = ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]] i j := by
    intro i j; fin_cases i <;> fin_cases j <;> rfl
  have hconj : P * ι12 B * P⁻¹ = ι23 B := by
    have hPinv : P⁻¹ = Q := by
      symm; apply eq_inv_of_mul_eq_one_right
      apply Matrix.SpecialLinearGroup.ext; intro i j; fin_cases i <;> fin_cases j <;>
        simp [hP_app, hQ_app]
    rw [hPinv]; apply Matrix.SpecialLinearGroup.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [hP_app, hQ_app]
  rw [← hconj, map_mul, map_mul, map_inv]
  have hc := Subgroup.mem_center_iff.mp (ι12_central_in_quot hB) (QuotientGroup.mk' (E3m m) P)
  rw [hc, mul_inv_cancel_right]

lemma ι13_eq_ι12_in_quot {m : ℕ} {B : SL2Z} (hB : inGamma2 m B) :
    QuotientGroup.mk' (E3m m) (ι13 B) = QuotientGroup.mk' (E3m m) (ι12 B) := by
  let P : SL3Z := ⟨!![-1, 0, 0; 0, 0, -1; 0, -1, 0], by rw [Matrix.det_fin_three]; simp⟩
  have hP_app : ∀ i j : Fin 3, P i j = ![![-1, 0, 0], ![0, 0, -1], ![0, -1, 0]] i j := by
    intro i j; fin_cases i <;> fin_cases j <;> rfl
  have hconj : P * ι12 B * P⁻¹ = ι13 B := by
    have hPinv : P⁻¹ = P := by
      symm; apply eq_inv_of_mul_eq_one_right
      apply Matrix.SpecialLinearGroup.ext; intro i j; fin_cases i <;> fin_cases j <;>
        simp [hP_app]
    rw [hPinv]; apply Matrix.SpecialLinearGroup.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [hP_app]
  rw [← hconj, map_mul, map_mul, map_inv]
  have hc := Subgroup.mem_center_iff.mp (ι12_central_in_quot hB) (QuotientGroup.mk' (E3m m) P)
  rw [hc, mul_inv_cancel_right]

lemma Gamma3_central_in_quot {m : ℕ} (hm : 4 ≤ m) {A : SL3Z} (hA : A ∈ Gamma3 m) :
    QuotientGroup.mk' (E3m m) A ∈ Subgroup.center (SL3Z ⧸ E3m m) ∧
      ∃ B : SL2Z, inGamma2 m B ∧
        QuotientGroup.mk' (E3m m) A = QuotientGroup.mk' (E3m m) (ι12 B) := by
  have hm_pos : 0 < m := by omega
  have hA' := (mem_Gamma3_iff m A).mp hA
  have ha_mod : (m : ℤ) ∣ (A 0 0 - 1) := by simpa using hA' 0 0
  have hb_mod : (m : ℤ) ∣ A 1 0 := by simpa using hA' 1 0
  have hc_mod : (m : ℤ) ∣ A 2 0 := by simpa using hA' 2 0
  have ha0 : A 0 0 ≠ 0 := by
    intro h0
    have : (m : ℤ) ∣ 1 := by simpa [h0] using dvd_neg.mpr ha_mod
    have := Nat.le_of_dvd (by omega) (Int.natCast_dvd.mp this)
    omega
  have hcop_col : IsCoprime (A 0 0) (Int.gcd (A 1 0) (A 2 0) : ℤ) := by
    have hdet := Matrix.SpecialLinearGroup.det_coe A
    rw [Matrix.det_fin_three] at hdet
    have h1 : (A 1 0) = (Int.gcd (A 1 0) (A 2 0) : ℤ) * (A 1 0 / Int.gcd (A 1 0) (A 2 0)) := by
      have hd : (Int.gcd (A 1 0) (A 2 0) : ℤ) ∣ A 1 0 := Int.gcd_dvd_left _ _
      exact (Int.mul_ediv_cancel' hd).symm
    have h2 : (A 2 0) = (Int.gcd (A 1 0) (A 2 0) : ℤ) * (A 2 0 / Int.gcd (A 1 0) (A 2 0)) := by
      have hd : (Int.gcd (A 1 0) (A 2 0) : ℤ) ∣ A 2 0 := Int.gcd_dvd_right _ _
      exact (Int.mul_ediv_cancel' hd).symm
    refine ⟨A 1 1 * A 2 2 - A 1 2 * A 2 1,
      -(A 1 0 / Int.gcd (A 1 0) (A 2 0)) * (A 0 1 * A 2 2 - A 0 2 * A 2 1) +
        (A 2 0 / Int.gcd (A 1 0) (A 2 0)) * (A 0 1 * A 1 2 - A 0 2 * A 1 1), ?_⟩
    linear_combination hdet + (A 0 1 * A 2 2 - A 0 2 * A 2 1) * h1 -
      (A 0 1 * A 1 2 - A 0 2 * A 1 1) * h2
  obtain ⟨k, hcop_ab⟩ := bass_stable_range ha_mod hcop_col ha0
  let e1 : SL3Z := E 1 2 fne12 ((m : ℤ) * k)
  have he1 : e1 ∈ E3m m := E_mul_mem_E3m m 1 2 (by decide) (dvd_mul_right _ _)
  let A1 := e1 * A
  have hA1_00 : A1 0 0 = A 0 0 := E_mul_apply_of_ne 1 2 0 (by decide) (by decide) _ A 0
  have hA1_10 : A1 1 0 = A 1 0 + (m : ℤ) * k * A 2 0 := E_mul_apply_same 1 2 (by decide) _ A 0
  have hA1_20 : A1 2 0 = A 2 0 := E_mul_apply_of_ne 1 2 2 (by decide) (by decide) _ A 0
  obtain ⟨x, y, hxy⟩ := hcop_ab
  let e2 : SL3Z := E 2 0 fne20 (-(A 2 0) * x) * E 2 1 fne21 (-(A 2 0) * y)
  have he2 : e2 ∈ E3m m :=
    mul_mem (E_mul_mem_E3m m 2 0 (by decide) (dvd_mul_of_dvd_left (dvd_neg.mpr hc_mod) x))
      (E_mul_mem_E3m m 2 1 (by decide) (dvd_mul_of_dvd_left (dvd_neg.mpr hc_mod) y))
  let A2 := e2 * A1
  have hA2_00 : A2 0 0 = A 0 0 := by
    rw [show A2 = E 2 0 fne20 (-(A 2 0) * x) * (E 2 1 fne21 (-(A 2 0) * y) * A1) by
      simp [A2, e2, mul_assoc]]
    rw [E_mul_apply_of_ne 2 0 0 (by decide) (by decide),
      E_mul_apply_of_ne 2 1 0 (by decide) (by decide), hA1_00]
  have hA2_10 : A2 1 0 = A1 1 0 := by
    rw [show A2 = E 2 0 fne20 (-(A 2 0) * x) * (E 2 1 fne21 (-(A 2 0) * y) * A1) by
      simp [A2, e2, mul_assoc]]
    rw [E_mul_apply_of_ne 2 0 1 (by decide) (by decide),
      E_mul_apply_of_ne 2 1 1 (by decide) (by decide)]
  have hA2_20 : A2 2 0 = 0 := by
    rw [show A2 = E 2 0 fne20 (-(A 2 0) * x) * (E 2 1 fne21 (-(A 2 0) * y) * A1) by
      simp [A2, e2, mul_assoc]]
    rw [E_mul_apply_same, E_mul_apply_same, E_mul_apply_of_ne 2 1 0 (by decide) (by decide),
      hA1_00, hA1_10, hA1_20]
    linear_combination -(A 2 0) * hxy
  have hA1_10_mod : (m : ℤ) ∣ A1 1 0 := by
    rw [hA1_10]
    exact dvd_add hb_mod (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  obtain ⟨B1, hB1, hB1_00, hB1_10⟩ := exists_Gamma2_col ha_mod hA1_10_mod (by
    rw [hA1_10]; exact ⟨x, y, hxy⟩)
  let C := (ι12 B1)⁻¹ * A2
  have hC_mem : C ∈ Gamma3 m :=
    mul_mem (inv_mem (ι12_mem_Gamma3 hB1))
      (mul_mem (E3m_le_Gamma3 m he2) (mul_mem (E3m_le_Gamma3 m he1) hA))
  have hC_col : C 0 0 = 1 ∧ C 1 0 = 0 ∧ C 2 0 = 0 := by
    have hdet1 := sl2_det_eq_one B1
    refine ⟨?_, ?_, ?_⟩
    · simp only [C, ← ι12_inv, sl3_mul_apply, ι12_apply, sl2_inv_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one,
        hA2_00, hA2_10, hA2_20, hB1_00, hB1_10]
      rw [hB1_00, hB1_10] at hdet1
      linarith
    · simp only [C, ← ι12_inv, sl3_mul_apply, ι12_apply, sl2_inv_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one,
        hA2_00, hA2_10, hA2_20, hB1_00, hB1_10]
      ring
    · simp only [C, ← ι12_inv, sl3_mul_apply, ι12_apply, sl2_inv_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one,
        hA2_00, hA2_10, hA2_20]
      simp
  have hC' := (mem_Gamma3_iff m C).mp hC_mem
  let e3 : SL3Z := E 0 1 fne01 (-C 0 1) * E 0 2 fne02 (-C 0 2)
  have he3 : e3 ∈ E3m m :=
    mul_mem (E_mul_mem_E3m m 0 1 (by decide) (dvd_neg.mpr (by simpa using hC' 0 1)))
      (E_mul_mem_E3m m 0 2 (by decide) (dvd_neg.mpr (by simpa using hC' 0 2)))
  let D := C * e3
  have hD_det : C 1 1 * C 2 2 - C 1 2 * C 2 1 = 1 := by
    have := Matrix.SpecialLinearGroup.det_coe C
    rw [Matrix.det_fin_three, hC_col.1, hC_col.2.1, hC_col.2.2] at this
    linarith
  let B2 : SL2Z := mkSL2 (C 1 1) (C 1 2) (C 2 1) (C 2 2) hD_det
  have hB2 : inGamma2 m B2 := ⟨by simpa [B2] using hC' 1 1, by simpa [B2] using hC' 1 2,
    by simpa [B2] using hC' 2 1, by simpa [B2] using hC' 2 2⟩
  have hD_eq : D = ι23 B2 := by
    apply Matrix.SpecialLinearGroup.ext; intro r s
    fin_cases r <;> fin_cases s <;>
      simp [D, e3, B2, hC_col.1, hC_col.2.1, hC_col.2.2]
  let q := QuotientGroup.mk' (E3m m)
  have hqA : q A = q (ι12 (B1 * B2)) := by
    have hqe1 : q e1 = 1 := (QuotientGroup.eq_one_iff _).mpr he1
    have hqe2 : q e2 = 1 := (QuotientGroup.eq_one_iff _).mpr he2
    have hqe3 : q e3 = 1 := (QuotientGroup.eq_one_iff _).mpr he3
    have hqA2 : q A2 = q A := by simp [A2, A1, map_mul, hqe1, hqe2]
    have hqC : q C = q (ι23 B2) := by rw [← hD_eq]; simp [D, map_mul, hqe3]
    rw [← hqA2, show A2 = ι12 B1 * C by simp [C], map_mul, hqC, ι23_eq_ι12_in_quot hB2,
      ι12_mul, map_mul]
  have hB12 : inGamma2 m (B1 * B2) := by
    have := ι12_mem_Gamma3 hB1
    have := ι12_mem_Gamma3 hB2
    have hmem := (mem_Gamma3_iff m (ι12 (B1 * B2))).mp (by
      rw [ι12_mul]; exact mul_mem (ι12_mem_Gamma3 hB1) (ι12_mem_Gamma3 hB2))
    exact ⟨by simpa [ι12] using hmem 0 0, by simpa [ι12] using hmem 0 1,
      by simpa [ι12] using hmem 1 0, by simpa [ι12] using hmem 1 1⟩
  exact ⟨hqA ▸ ι12_central_in_quot hB12, B1 * B2, hB12, hqA⟩

/-- Mennicke symbol `ms m a b ∈ SL3Z ⧸ E3m m`. -/
noncomputable def ms (m : ℕ) (a b : ℤ) : SL3Z ⧸ E3m m :=
  if h : (m : ℤ) ∣ (a - 1) ∧ (m : ℤ) ∣ b ∧ IsCoprime a b then
    QuotientGroup.mk' (E3m m) (ι12 (Classical.choose (exists_Gamma2_col h.1 h.2.1 h.2.2)))
  else 1

lemma ms_eq_of_col {m : ℕ} {a b : ℤ} {B : SL2Z} (hB : inGamma2 m B)
    (h00 : B 0 0 = a) (h10 : B 1 0 = b) :
    ms m a b = QuotientGroup.mk' (E3m m) (ι12 B) := by
  have ha : (m : ℤ) ∣ (a - 1) := h00 ▸ hB.1
  have hb : (m : ℤ) ∣ b := h10 ▸ hB.2.2.1
  have hcop : IsCoprime a b := by
    have hd := Matrix.SpecialLinearGroup.det_coe B
    rw [Matrix.det_fin_two, h00, h10] at hd
    exact ⟨B 1 1, -B 0 1, by linarith⟩
  have hcond : (m : ℤ) ∣ (a - 1) ∧ (m : ℤ) ∣ b ∧ IsCoprime a b := ⟨ha, hb, hcop⟩
  simp only [ms, hcond]
  set B0 := Classical.choose (exists_Gamma2_col ha hb hcop)
  obtain ⟨hB0, hB0_00, hB0_10⟩ := Classical.choose_spec (exists_Gamma2_col ha hb hcop)
  let D := B0⁻¹ * B
  have hD00 : D 0 0 = 1 := by
    have hd := sl2_det_eq_one B0
    rw [hB0_00, hB0_10] at hd
    simp only [D, sl2_mul_apply, sl2_inv_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      h00, h10]; linarith
  have hD10 : D 1 0 = 0 := by
    simp only [D, sl2_mul_apply, sl2_inv_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, h00, h10]
    rw [show (B0 : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = a from hB0_00,
      show (B0 : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = b from hB0_10]
    ring
  have hD11 : D 1 1 = 1 := by
    have hd := sl2_det_eq_one D
    rw [hD00, hD10] at hd
    linarith
  have hD_eq : ι12 D = E 0 1 fne01 (D 0 1) := by
    apply Matrix.SpecialLinearGroup.ext; intro i j; fin_cases i <;> fin_cases j <;>
      simp [hD00, hD10, hD11]
  have hD_mod : (m : ℤ) ∣ D 0 1 := by
    have hmem := (mem_Gamma3_iff m (ι12 D)).mp (by
      change ι12 (B0⁻¹ * B) ∈ Gamma3 m
      rw [ι12_mul, ι12_inv]
      exact mul_mem (inv_mem (ι12_mem_Gamma3 hB0)) (ι12_mem_Gamma3 hB))
    simpa [ι12] using hmem 0 1
  have hqD : QuotientGroup.mk' (E3m m) (ι12 D) = 1 := by
    rw [hD_eq, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
    exact E_mul_mem_E3m m 0 1 (by decide) hD_mod
  have hmul : QuotientGroup.mk' (E3m m) (ι12 B0) * QuotientGroup.mk' (E3m m) (ι12 D) =
      QuotientGroup.mk' (E3m m) (ι12 B) := by
    rw [← map_mul, ← ι12_mul]; simp [D]
  rw [hqD, mul_one] at hmul
  exact hmul

lemma ms_central {m : ℕ} {a b : ℤ} :
    ms m a b ∈ Subgroup.center (SL3Z ⧸ E3m m) := by
  by_cases h : (m : ℤ) ∣ (a - 1) ∧ (m : ℤ) ∣ b ∧ IsCoprime a b
  · obtain ⟨B, hB, h00, h10⟩ := exists_Gamma2_col h.1 h.2.1 h.2.2
    rw [ms_eq_of_col hB h00 h10]
    exact ι12_central_in_quot hB
  · simp [ms, h, one_mem]

lemma ms_add_left_mul_m {m : ℕ} {a b k : ℤ} (ha : (m : ℤ) ∣ (a - 1))
    (hb : (m : ℤ) ∣ b) (hcop : IsCoprime a b) :
    ms m a (b + (m : ℤ) * k * a) = ms m a b := by
  obtain ⟨B, hB, h00, h10⟩ := exists_Gamma2_col ha hb hcop
  let e : SL3Z := E 1 0 fne10 ((m : ℤ) * k)
  let B' : SL2Z := mkSL2 (B 0 0) (B 0 1) (B 1 0 + (m : ℤ) * k * B 0 0)
    (B 1 1 + (m : ℤ) * k * B 0 1) (by have hd := sl2_det_eq_one B; linarith)
  have hB'_eq : ι12 B' = e * ι12 B := by
    apply Matrix.SpecialLinearGroup.ext; intro i j; fin_cases i <;> fin_cases j <;>
      simp [e, B'] <;> ring
  have hB' : inGamma2 m B' := by
    have hmem := (mem_Gamma3_iff m (ι12 B')).mp (by
      rw [hB'_eq]
      exact mul_mem (E3m_le_Gamma3 m (E_mul_mem_E3m m 1 0 (by decide) (dvd_mul_right _ _)))
        (ι12_mem_Gamma3 hB))
    exact ⟨by simpa [ι12] using hmem 0 0, by simpa [ι12] using hmem 0 1,
      by simpa [ι12] using hmem 1 0, by simpa [ι12] using hmem 1 1⟩
  rw [ms_eq_of_col hB' (by simp [B', h00]) (by simp [B', h00, h10]),
    ms_eq_of_col hB h00 h10, hB'_eq, map_mul]
  have he : QuotientGroup.mk' (E3m m) e = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (E_mul_mem_E3m m 1 0 (by decide) (dvd_mul_right _ _))
  rw [he, one_mul]

lemma ms_add_right {m : ℕ} {a b t : ℤ} (ha : (m : ℤ) ∣ (a - 1))
    (hb : (m : ℤ) ∣ b) (hcop : IsCoprime a b) :
    ms m (a + t * b) b = ms m a b := by
  obtain ⟨B, hB, h00, h10⟩ := exists_Gamma2_col ha hb hcop
  let e : SL3Z := E 0 1 fne01 t
  let B' : SL2Z := mkSL2 (B 0 0 + t * B 1 0) (B 0 1 + t * (B 1 1 - B 0 0) - t ^ 2 * B 1 0)
    (B 1 0) (B 1 1 - t * B 1 0) (by have hd := sl2_det_eq_one B; linarith)
  have hconj : e * ι12 B * e⁻¹ = ι12 B' := by
    rw [show e⁻¹ = E 0 1 fne01 (-t) from E_inv 0 1 (by decide) t]
    apply Matrix.SpecialLinearGroup.ext; intro i j; fin_cases i <;> fin_cases j <;>
      simp [e, B'] <;> ring
  have hB' : inGamma2 m B' := by
    obtain ⟨h0, h1, h2, h3⟩ := hB
    refine ⟨?_, ?_, by simpa [B'] using h2, ?_⟩
    · simp only [B', mkSL2_apply, Matrix.cons_val_zero,
        show B 0 0 + t * B 1 0 - 1 = (B 0 0 - 1) + t * B 1 0 by ring]
      exact dvd_add h0 (dvd_mul_of_dvd_right h2 t)
    · simp only [B', mkSL2_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have : B 0 1 + t * (B 1 1 - B 0 0) - t ^ 2 * B 1 0 =
          B 0 1 + t * ((B 1 1 - 1) - (B 0 0 - 1)) - t ^ 2 * B 1 0 := by ring
      rw [this]
      exact dvd_sub (dvd_add h1 (dvd_mul_of_dvd_right (dvd_sub h3 h0) t))
        (dvd_mul_of_dvd_right h2 _)
    · change (m : ℤ) ∣ (B 1 1 - t * B 1 0 - 1)
      rw [show B 1 1 - t * B 1 0 - 1 = (B 1 1 - 1) - t * B 1 0 by ring]
      exact dvd_sub h3 (dvd_mul_of_dvd_right h2 t)
  have hB'_00 : B' 0 0 = a + t * b := by simp [B', h00, h10]
  have hB'_10 : B' 1 0 = b := by simp [B', h10]
  rw [ms_eq_of_col hB' hB'_00 hB'_10, ms_eq_of_col hB h00 h10, ← hconj, map_mul, map_mul, map_inv]
  have hc := Subgroup.mem_center_iff.mp (ι12_central_in_quot hB) (QuotientGroup.mk' (E3m m) e)
  rw [hc, mul_inv_cancel_right]

lemma ms_one_left {m : ℕ} {b : ℤ} (hb : (m : ℤ) ∣ b) : ms m 1 b = 1 := by
  let B : SL2Z := mkSL2 1 0 b 1 (by ring)
  have hB : inGamma2 m B := ⟨by simp [B], by simp [B], by simpa [B] using hb, by simp [B]⟩
  rw [ms_eq_of_col hB (by simp [B]) (by simp [B])]
  have hEq : ι12 B = E 1 0 fne10 b := by
    apply Matrix.SpecialLinearGroup.ext; intro i j; fin_cases i <;> fin_cases j <;>
      simp [B]
  rw [hEq]
  exact (QuotientGroup.eq_one_iff _).mpr (E_mul_mem_E3m m 1 0 (by decide) hb)

lemma ms_mul_right {m : ℕ} {a b₁ b₂ : ℤ} (ha : (m : ℤ) ∣ (a - 1))
    (hb₁ : (m : ℤ) ∣ b₁) (hb₂ : (m : ℤ) ∣ b₂)
    (hcop₁ : IsCoprime a b₁) (hcop₂ : IsCoprime a b₂) :
    ms m a (b₁ * b₂) = ms m a b₁ * ms m a b₂ := by
  obtain ⟨B₁, hB₁, hB₁_00, hB₁_10⟩ := exists_Gamma2_col ha hb₁ hcop₁
  obtain ⟨B₂, hB₂, hB₂_00, hB₂_10⟩ := exists_Gamma2_col ha hb₂ hcop₂
  have hdet1 : a * B₁ 1 1 - B₁ 0 1 * b₁ = 1 := by
    have hd := sl2_det_eq_one B₁; rwa [hB₁_00, hB₁_10] at hd
  have hdet2 : a * B₂ 1 1 - B₂ 0 1 * b₂ = 1 := by
    have hd := sl2_det_eq_one B₂; rwa [hB₂_00, hB₂_10] at hd
  set x₁ := B₁ 0 1; set y₁ := B₁ 1 1; set x₂ := B₂ 0 1; set y₂ := B₂ 1 1
  let B' : SL2Z := mkSL2 a (-x₁ * x₂) (b₁ * b₂) (y₂ - b₂ * y₁ * x₂) (by
    linear_combination hdet2 - b₂ * x₂ * hdet1)
  have hB' : inGamma2 m B' := by
    refine ⟨by simpa [B'] using ha, ?_, by simpa [B'] using dvd_mul_of_dvd_left hb₁ b₂, ?_⟩
    · simp only [B', mkSL2_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact dvd_mul_of_dvd_left (dvd_neg.mpr hB₁.2.1) x₂
    · change (m : ℤ) ∣ (y₂ - b₂ * y₁ * x₂ - 1)
      rw [show y₂ - b₂ * y₁ * x₂ - 1 = (y₂ - 1) - b₂ * y₁ * x₂ by ring]
      exact dvd_sub hB₂.2.2.2 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hb₂ y₁) x₂)
  have hprod : E 0 1 fne01 (-x₁) * E 2 1 fne21 (-b₂ * y₁) *
      (E 1 0 fne10 (-b₁) * (ι23 B₂ * ι12 B₁)) * E 1 2 fne12 (-x₂) = ι13 B' := by
    have hM0 : ((ι23 B₂ * ι12 B₁ : SL3Z) : Matrix (Fin 3) (Fin 3) ℤ) =
        !![a, x₁, 0; a * b₁, a * y₁, x₂; b₂ * b₁, b₂ * y₁, y₂] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [ι12_apply, ι23_apply,
          hB₁_00, hB₁_10, hB₂_00, hB₂_10, x₁, y₁, x₂, y₂]
    have hM1 : ((E 1 0 fne10 (-b₁) * (ι23 B₂ * ι12 B₁) : SL3Z) : Matrix (Fin 3) (Fin 3) ℤ) =
        !![a, x₁, 0; 0, 1, x₂; b₂ * b₁, b₂ * y₁, y₂] := by
      change (E 1 0 fne10 (-b₁) : Matrix (Fin 3) (Fin 3) ℤ) *
        ((ι23 B₂ * ι12 B₁ : SL3Z) : Matrix (Fin 3) (Fin 3) ℤ) = _
      rw [hM0]; ext i j; fin_cases i <;> fin_cases j <;>
        (simp [Matrix.mul_apply, Fin.sum_univ_three, E_apply]; try linarith [hdet1])
    have hM2 : ((E 2 1 fne21 (-b₂ * y₁) *
        (E 1 0 fne10 (-b₁) * (ι23 B₂ * ι12 B₁)) : SL3Z) : Matrix (Fin 3) (Fin 3) ℤ) =
        !![a, x₁, 0; 0, 1, x₂; b₂ * b₁, 0, y₂ - b₂ * y₁ * x₂] := by
      change (E 2 1 fne21 (-b₂ * y₁) : Matrix (Fin 3) (Fin 3) ℤ) *
        ((E 1 0 fne10 (-b₁) * (ι23 B₂ * ι12 B₁) : SL3Z) : Matrix (Fin 3) (Fin 3) ℤ) = _
      rw [hM1]; ext i j; fin_cases i <;> fin_cases j <;>
        (simp [Matrix.mul_apply, Fin.sum_univ_three, E_apply]; try ring)
    have hM3 : ((E 0 1 fne01 (-x₁) *
        (E 2 1 fne21 (-b₂ * y₁) * (E 1 0 fne10 (-b₁) * (ι23 B₂ * ι12 B₁))) : SL3Z) :
        Matrix (Fin 3) (Fin 3) ℤ) =
        !![a, 0, -x₁ * x₂; 0, 1, x₂; b₂ * b₁, 0, y₂ - b₂ * y₁ * x₂] := by
      change (E 0 1 fne01 (-x₁) : Matrix (Fin 3) (Fin 3) ℤ) *
        ((E 2 1 fne21 (-b₂ * y₁) *
          (E 1 0 fne10 (-b₁) * (ι23 B₂ * ι12 B₁)) : SL3Z) : Matrix (Fin 3) (Fin 3) ℤ) = _
      rw [hM2]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, E_apply]
    apply Matrix.SpecialLinearGroup.ext; intro i j
    rw [mul_assoc (E 0 1 fne01 (-x₁))]
    change (((E 0 1 fne01 (-x₁) *
      (E 2 1 fne21 (-b₂ * y₁) * (E 1 0 fne10 (-b₁) * (ι23 B₂ * ι12 B₁))) : SL3Z) :
      Matrix (Fin 3) (Fin 3) ℤ) * (E 1 2 fne12 (-x₂) : Matrix (Fin 3) (Fin 3) ℤ)) i j = _
    rw [hM3]; fin_cases i <;> fin_cases j <;>
      (simp [Matrix.mul_apply, Fin.sum_univ_three, E_apply, ι13_apply, B']; try ring)
  let q := QuotientGroup.mk' (E3m m)
  have he1 : q (E 0 1 fne01 (-x₁)) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (E_mul_mem_E3m m 0 1 (by decide) (dvd_neg.mpr hB₁.2.1))
  have he2 : q (E 2 1 fne21 (-b₂ * y₁)) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr
      (E_mul_mem_E3m m 2 1 (by decide) (dvd_mul_of_dvd_left (dvd_neg.mpr hb₂) y₁))
  have he3 : q (E 1 0 fne10 (-b₁)) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (E_mul_mem_E3m m 1 0 (by decide) (dvd_neg.mpr hb₁))
  have he4 : q (E 1 2 fne12 (-x₂)) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (E_mul_mem_E3m m 1 2 (by decide) (dvd_neg.mpr hB₂.2.1))
  rw [ms_eq_of_col hB' (by simp [B']) (by simp [B']),
    ms_eq_of_col hB₁ hB₁_00 hB₁_10, ms_eq_of_col hB₂ hB₂_00 hB₂_10]
  rw [← ι13_eq_ι12_in_quot hB', ← hprod]
  change q (E 0 1 fne01 (-x₁) * E 2 1 fne21 (-b₂ * y₁) *
      (E 1 0 fne10 (-b₁) * (ι23 B₂ * ι12 B₁)) * E 1 2 fne12 (-x₂)) =
    q (ι12 B₁) * q (ι12 B₂)
  simp only [map_mul, he1, he2, he3, he4, one_mul, mul_one]
  rw [show q (ι23 B₂) = q (ι12 B₂) from ι23_eq_ι12_in_quot hB₂]
  exact (Subgroup.mem_center_iff.mp (ι12_central_in_quot hB₂) (q (ι12 B₁))).symm

lemma ms_congr_right {m : ℕ} {a b₁ b₂ : ℤ} (ha : (m : ℤ) ∣ (a - 1))
    (hb₁ : (m : ℤ) ∣ b₁) (hcop₁ : IsCoprime a b₁)
    (hdvd : (m : ℤ) * a ∣ (b₂ - b₁)) :
    ms m a b₂ = ms m a b₁ := by
  obtain ⟨k, hk⟩ := hdvd
  have hb₂ : b₂ = b₁ + (m : ℤ) * k * a := by linarith
  rw [hb₂]
  exact ms_add_left_mul_m ha hb₁ hcop₁

/-- For any `a ≡ 1 (m)` (`m ≥ 4`), `ms m a b ^ (a.natAbs.totient) = 1`. -/
lemma ms_pow_totient_eq_one {m : ℕ} (hm : 4 ≤ m) {a b : ℤ}
    (ha : (m : ℤ) ∣ (a - 1)) (hb : (m : ℤ) ∣ b) (hcop : IsCoprime a b) :
    ms m a b ^ (Nat.card (ZMod a.natAbs)ˣ) = 1 := by
  have ha0 : a ≠ 0 := by
    intro h0
    have h1 : (m : ℤ) ∣ 1 := by simpa [h0] using dvd_neg.mpr ha
    have := Nat.le_of_dvd (by omega) (Int.natCast_dvd.mp h1)
    omega
  have : NeZero a.natAbs := ⟨Int.natAbs_ne_zero.mpr ha0⟩
  have hcop_ma : IsCoprime (m : ℤ) a := by
    obtain ⟨t, ht⟩ := ha
    exact ⟨-t, 1, by linarith⟩
  obtain ⟨s, r, hsr⟩ := hcop_ma
  have hcop_am : IsCoprime a (m : ℤ) := ⟨r, s, by linarith⟩
  have hms_mod : a ∣ ((m : ℤ) * s - 1) := ⟨-r, by linarith⟩
  -- Define homomorphism `χ : (ZMod a.natAbs)ˣ →* SL3Z ⧸ E3m m`
  have hf_cop : ∀ c : ℤ, IsCoprime c a → IsCoprime a ((m : ℤ) * s * c) := by
    intro c hc
    have h2 : IsCoprime a s := ⟨r, (m : ℤ), by linarith⟩
    exact (hcop_am.mul_right h2).mul_right hc.symm
  have hf_mul : ∀ c₁ c₂ : ℤ, IsCoprime c₁ a → IsCoprime c₂ a →
      ms m a ((m : ℤ) * s * (c₁ * c₂)) =
        ms m a ((m : ℤ) * s * c₁) * ms m a ((m : ℤ) * s * c₂) := by
    intro c₁ c₂ hc₁ hc₂
    have hm1 : (m : ℤ) ∣ (m : ℤ) * s * c₁ := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    have hm2 : (m : ℤ) ∣ (m : ℤ) * s * c₂ := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    rw [← ms_mul_right ha hm1 hm2 (hf_cop c₁ hc₁) (hf_cop c₂ hc₂)]
    apply ms_congr_right ha (dvd_mul_of_dvd_left hm1 _)
      ((hf_cop c₁ hc₁).mul_right (hf_cop c₂ hc₂))
    obtain ⟨t, ht⟩ := hms_mod
    refine ⟨-s * c₁ * c₂ * t, ?_⟩
    linear_combination -(m : ℤ) * s * c₁ * c₂ * ht
  have hf_wd : ∀ c₁ c₂ : ℤ, IsCoprime c₁ a → (a ∣ c₂ - c₁) →
      ms m a ((m : ℤ) * s * c₂) = ms m a ((m : ℤ) * s * c₁) := by
    intro c₁ c₂ hc₁ hd
    apply ms_congr_right ha (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (hf_cop c₁ hc₁)
    obtain ⟨k, hk⟩ := hd
    refine ⟨s * k, ?_⟩
    linear_combination (m : ℤ) * s * hk
  let rep : (ZMod a.natAbs)ˣ → ℤ := fun u => ((u : ZMod a.natAbs).val : ℤ)
  have hrep_cop : ∀ u : (ZMod a.natAbs)ˣ, IsCoprime (rep u) a := by
    intro u
    have hu : (u : ZMod a.natAbs).val.Coprime a.natAbs := ZMod.val_coe_unit_coprime u
    rw [Int.isCoprime_iff_nat_coprime]
    exact hu
  have hrep_mul_dvd : ∀ u v : (ZMod a.natAbs)ˣ, a ∣ rep (u * v) - rep u * rep v := by
    intro u v
    have hcast : (((rep (u * v) - rep u * rep v : ℤ) : ZMod a.natAbs)) = 0 := by
      simp [rep, Units.val_mul]
    have hd : a.natAbs ∣ (rep (u * v) - rep u * rep v).natAbs :=
      Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ a.natAbs).mp hcast)
    exact Int.natAbs_dvd_natAbs.mp hd
  let χ : (ZMod a.natAbs)ˣ →* SL3Z ⧸ E3m m :=
    { toFun := fun u => ms m a ((m : ℤ) * s * rep u)
      map_one' := by
        have h1 := hf_mul 1 1 isCoprime_one_left isCoprime_one_left
        have h1_wd : ms m a ((m : ℤ) * s * rep 1) = ms m a ((m : ℤ) * s * 1) := by
          apply hf_wd 1 (rep 1) isCoprime_one_left
          have hcast : (((rep 1 - 1 : ℤ) : ZMod a.natAbs)) = 0 := by simp [rep]
          exact Int.natAbs_dvd_natAbs.mp (Int.natCast_dvd.mp
            ((ZMod.intCast_zmod_eq_zero_iff_dvd _ a.natAbs).mp hcast))
        rw [h1_wd]
        have : ms m a ((m : ℤ) * s * 1) * 1 =
            ms m a ((m : ℤ) * s * 1) * ms m a ((m : ℤ) * s * 1) := by
          simpa using h1
        exact (mul_left_cancel this).symm
      map_mul' := fun u v => by
        rw [hf_wd (rep u * rep v) (rep (u * v))
          ((hrep_cop u).mul_left (hrep_cop v)) (hrep_mul_dvd u v)]
        exact hf_mul (rep u) (rep v) (hrep_cop u) (hrep_cop v) }
  let ub : (ZMod a.natAbs)ˣ := ZMod.unitOfCoprime b.natAbs
    (by
      rw [Int.isCoprime_iff_nat_coprime] at hcop
      exact hcop.symm) |> fun u => if (b : ZMod a.natAbs) = (b.natAbs : ZMod a.natAbs) then u else -u
  have hub_val : (ub : ZMod a.natAbs) = (b : ZMod a.natAbs) := by
    dsimp [ub]
    split_ifs with hb_eq
    · simpa [ZMod.coe_unitOfCoprime] using hb_eq.symm
    · have hbn : b < 0 := by
        by_contra hnn; push Not at hnn
        apply hb_eq
        have : b = (b.natAbs : ℤ) := (Int.natAbs_of_nonneg hnn).symm
        exact (congrArg (Int.cast (R := ZMod a.natAbs)) this).trans (by simp)
      rw [Units.val_neg, ZMod.coe_unitOfCoprime]
      have hcast_b : (b : ZMod a.natAbs) = -(b.natAbs : ZMod a.natAbs) := by
        have : b = -(b.natAbs : ℤ) := by omega
        exact (congrArg (Int.cast (R := ZMod a.natAbs)) this).trans (by simp)
      exact hcast_b.symm
  have hχ_ub : χ ub = ms m a b := by
    change ms m a ((m : ℤ) * s * rep ub) = ms m a b
    have hd_sub : a ∣ rep ub - b := by
      have hcast : (((rep ub - b : ℤ) : ZMod a.natAbs)) = 0 := by
        simp [rep, hub_val]
      exact Int.natAbs_dvd_natAbs.mp (Int.natCast_dvd.mp
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ a.natAbs).mp hcast))
    rw [hf_wd b (rep ub) hcop.symm hd_sub]
    symm
    apply ms_congr_right ha (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (hf_cop b hcop.symm)
    obtain ⟨t, ht⟩ := hms_mod
    obtain ⟨b0, hb0⟩ := hb
    refine ⟨-b0 * t, ?_⟩
    linear_combination -b0 * (m : ℤ) * ht - ((m : ℤ) * s - 1) * hb0
  rw [← hχ_ub, ← map_pow, Nat.card_eq_fintype_card, pow_card_eq_one, map_one]

/-- Key theorem: every Mennicke symbol `ms m a b` has order dividing `m` (when `4 ∣ m`). -/
lemma ms_pow_m_eq_one {m : ℕ} (hm4 : 4 ∣ m) (hm_pos : 0 < m) {a b : ℤ}
    (ha : (m : ℤ) ∣ (a - 1)) (hb : (m : ℤ) ∣ b) (hcop : IsCoprime a b) :
    ms m a b ^ m = 1 := by
  have hm_ge4 : 4 ≤ m := Nat.le_of_dvd hm_pos hm4
  set d := orderOf (ms m a b)
  have hord_dvd_m : d ∣ m := by
    have hd_pos : 0 < d := by
      have ha0 : a ≠ 0 := by
        intro h0
        have h1 : (m : ℤ) ∣ 1 := by simpa [h0] using dvd_neg.mpr ha
        have := Nat.le_of_dvd (by omega) (Int.natCast_dvd.mp h1)
        omega
      have : NeZero a.natAbs := ⟨Int.natAbs_ne_zero.mpr ha0⟩
      exact orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr
        ⟨Nat.card (ZMod a.natAbs)ˣ, Nat.card_pos, ms_pow_totient_eq_one hm_ge4 ha hb hcop⟩)
    -- Show `¬ ℓ^(v_ℓ(m) + 1) ∣ d` for every prime `ℓ`
    by_contra hndvd
    have hex_p : ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ^ (padicValNat ℓ m + 1) ∣ d := by
      by_contra hall
      push Not at hall
      apply hndvd
      rw [Nat.dvd_iff_prime_pow_dvd_dvd]
      intro ℓ k hℓ hk
      have : Fact ℓ.Prime := ⟨hℓ⟩
      have hk_le : k ≤ padicValNat ℓ m := by
        by_contra hgt
        push Not at hgt
        exact hall ℓ hℓ (dvd_trans (Nat.pow_dvd_pow ℓ hgt) hk)
      exact dvd_trans (Nat.pow_dvd_pow ℓ hk_le) pow_padicValNat_dvd
    obtain ⟨ℓ, hℓ, hℓ_dvd_d⟩ := hex_p
    have : Fact ℓ.Prime := ⟨hℓ⟩
    set e := padicValNat ℓ m
    -- Replace `b` by `b'` with `¬ ℓ^(e+1) ∣ b'`
    have hex_b' : ∃ b' : ℤ, ms m a b' = ms m a b ∧ (m : ℤ) ∣ b' ∧ IsCoprime a b' ∧
        ¬ (ℓ ^ (e + 1) : ℤ) ∣ b' := by
      by_cases hb_div : (ℓ ^ (e + 1) : ℤ) ∣ b
      · refine ⟨b + (m : ℤ) * 1 * a, ms_add_left_mul_m ha hb hcop,
          dvd_add hb (dvd_mul_of_dvd_left (dvd_mul_right _ _) _), ?_, ?_⟩
        · simpa using hcop.add_mul_right_right ((m : ℤ) * 1)
        · intro hd_sum
          have hd_ma : (ℓ ^ (e + 1) : ℤ) ∣ (m : ℤ) * a := by
            have := dvd_sub hd_sum hb_div
            simpa using this
          have hℓ_not_a : ¬ (ℓ : ℤ) ∣ a := by
            intro hℓa
            have hℓb : (ℓ : ℤ) ∣ b := dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero e)) hb_div
            obtain ⟨r, s, hrs⟩ := hcop
            have : (ℓ : ℤ) ∣ 1 := by
              rw [← hrs]; exact dvd_add (dvd_mul_of_dvd_right hℓa r) (dvd_mul_of_dvd_right hℓb s)
            exact hℓ.ne_one (Nat.eq_one_of_dvd_one (Int.natCast_dvd.mp this))
          have hcop_ℓa : IsCoprime (ℓ ^ (e + 1) : ℤ) a := by
            refine IsCoprime.pow_left ?_
            rw [Int.isCoprime_iff_nat_coprime]
            exact hℓ.coprime_iff_not_dvd.mpr (fun h => hℓ_not_a (Int.natCast_dvd.mpr h))
          have hd_m : ℓ ^ (e + 1) ∣ m :=
            Int.natCast_dvd_natCast.mp (hcop_ℓa.dvd_of_dvd_mul_right hd_ma)
          have hle : e + 1 ≤ padicValNat ℓ m :=
            (padicValNat_dvd_iff_le (Nat.ne_of_gt hm_pos)).mp hd_m
          omega
      · exact ⟨b, rfl, hb, hcop, hb_div⟩
    obtain ⟨b', hms_b', hb'_m, hcop_b', hb'_ndvd⟩ := hex_b'
    have hb'_ne0 : b' ≠ 0 := fun h0 => hb'_ndvd (h0 ▸ dvd_zero _)
    have he_eq : padicValNat ℓ b'.natAbs = e := by
      have hm_dvd_b' : m ∣ b'.natAbs := Int.natCast_dvd.mp hb'_m
      have hge : e ≤ padicValNat ℓ b'.natAbs :=
        (padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr hb'_ne0)).mp
          (dvd_trans pow_padicValNat_dvd hm_dvd_b')
      have hle : padicValNat ℓ b'.natAbs ≤ e := by
        by_contra hgt
        push Not at hgt
        have : ℓ ^ (e + 1) ∣ b'.natAbs :=
          dvd_trans (Nat.pow_dvd_pow ℓ hgt) pow_padicValNat_dvd
        exact hb'_ndvd (Int.natCast_dvd.mpr this)
      omega
    set c : ℕ := b'.natAbs / ℓ ^ e
    have hb'_fact : b'.natAbs = ℓ ^ e * c := by
      have hd : ℓ ^ e ∣ b'.natAbs := by
        rw [← he_eq]; exact pow_padicValNat_dvd
      exact (Nat.mul_div_cancel' hd).symm
    have hℓ_not_c : ¬ ℓ ∣ c := by
      intro hℓc
      have : ℓ ^ (e + 1) ∣ b'.natAbs := by
        rw [hb'_fact, pow_succ]
        exact mul_dvd_mul_left (ℓ ^ e) hℓc
      exact hb'_ndvd (Int.natCast_dvd.mpr this)
    have hc_pos : 0 < c := by
      by_contra h0
      have hc0 : c = 0 := Nat.eq_zero_of_not_pos h0
      rw [hc0, mul_zero] at hb'_fact
      exact hb'_ne0 (Int.natAbs_eq_zero.mp hb'_fact)
    -- Choose target residue mod `ℓ^(e+1)`
    have hex_target : ∃ t : ℤ, IsCoprime t (ℓ ^ (e + 1) : ℕ) ∧
        (ℓ ^ e : ℤ) ∣ (t - a) ∧ ¬ (ℓ ^ (e + 1) : ℤ) ∣ (t - 1) := by
      by_cases he0 : e = 0
      · have hℓ_ne2 : ℓ ≠ 2 := by
          intro h2
          subst h2
          have h2dvd : 2 ^ 2 ∣ m := hm4
          have hge : 2 ≤ e := (padicValNat_dvd_iff_le (Nat.ne_of_gt hm_pos)).mp h2dvd
          omega
        refine ⟨2, ?_, ?_, ?_⟩
        · rw [he0, pow_one, Int.isCoprime_iff_nat_coprime]
          exact Nat.coprime_comm.mp (hℓ.coprime_iff_not_dvd.mpr (fun h =>
            hℓ_ne2 ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp h)))
        · rw [he0, pow_zero]; exact one_dvd _
        · rw [he0, pow_one]
          intro h; exact hℓ.ne_one (Nat.eq_one_of_dvd_one (Int.natCast_dvd.mp h))
      · refine ⟨1 + (ℓ ^ e : ℤ), ?_, ?_, ?_⟩
        · rw [Int.isCoprime_iff_nat_coprime]
          apply Nat.Coprime.pow_right
          apply Nat.Coprime.symm
          rw [hℓ.coprime_iff_not_dvd]
          intro h
          have h1 : ℓ ∣ (1 + ℓ ^ e) := by
            have habs : (1 + (ℓ ^ e : ℤ)).natAbs = 1 + ℓ ^ e := by
              exact_mod_cast Int.natAbs_of_nonneg (by positivity : (0 : ℤ) ≤ 1 + (ℓ ^ e : ℤ))
            simpa [habs] using h
          have h2 : ℓ ∣ ℓ ^ e := dvd_pow_self ℓ he0
          have h3 : ℓ ∣ 1 := by
            have := Nat.dvd_sub h1 h2
            simpa using this
          exact hℓ.ne_one (Nat.eq_one_of_dvd_one h3)
        · have hle_m : (ℓ ^ e : ℤ) ∣ (m : ℤ) := Int.natCast_dvd_natCast.mpr pow_padicValNat_dvd
          have ha_e : (ℓ ^ e : ℤ) ∣ (a - 1) := dvd_trans hle_m ha
          have : (1 + (ℓ ^ e : ℤ)) - a = (ℓ ^ e : ℤ) - (a - 1) := by ring
          rw [this]; exact dvd_sub dvd_rfl ha_e
        · simp only [add_sub_cancel_left]
          intro h
          have hd : ℓ ^ (e + 1) ∣ ℓ ^ e := Int.natCast_dvd_natCast.mp h
          have hle := (Nat.pow_dvd_pow_iff_le_right hℓ.one_lt).mp hd
          omega
    obtain ⟨t, ht_cop, ht_a, ht_n1⟩ := hex_target
    -- CRT to combine `x ≡ t (mod ℓ^(e+1))` and `x ≡ a (mod c)`
    have hcop_mod : IsCoprime (ℓ ^ (e + 1) : ℤ) (c : ℤ) :=
      IsCoprime.pow_left (Int.isCoprime_iff_nat_coprime.mpr (hℓ.coprime_iff_not_dvd.mpr hℓ_not_c))
    obtain ⟨u, v, huv⟩ := hcop_mod
    let x : ℤ := t * (c : ℤ) * v + a * (ℓ ^ (e + 1) : ℤ) * u
    have hx_t : (ℓ ^ (e + 1) : ℤ) ∣ (x - t) := by
      refine ⟨(a - t) * u, ?_⟩
      dsimp [x]; linear_combination t * huv
    have hx_a : (c : ℤ) ∣ (x - a) := by
      refine ⟨(t - a) * v, ?_⟩
      dsimp [x]; linear_combination a * huv
    let q : ℕ := ℓ ^ (e + 1) * c
    have hq_ne : q ≠ 0 := mul_ne_zero (pow_ne_zero _ hℓ.ne_zero) (Nat.ne_of_gt hc_pos)
    have hcop_xq : IsCoprime x (q : ℤ) := by
      push_cast [q]
      refine IsCoprime.mul_right ?_ ?_
      · obtain ⟨r1, r2, hr⟩ := ht_cop
        obtain ⟨k, hk⟩ := hx_t
        push_cast at hr
        exact ⟨r1, r2 - r1 * k, by linear_combination hr + r1 * hk⟩
      · have hcop_ac : IsCoprime a (c : ℤ) :=
          hcop_b'.of_isCoprime_of_dvd_right (by
            have : (c : ℤ) ∣ (b'.natAbs : ℤ) := Int.natCast_dvd_natCast.mpr (by rw [hb'_fact]; exact dvd_mul_left _ _)
            exact dvd_trans this (Int.natAbs_dvd.mpr dvd_rfl))
        obtain ⟨r1, r2, hr⟩ := hcop_ac
        obtain ⟨k, hk⟩ := hx_a
        exact ⟨r1, r2 - r1 * k, by linear_combination hr + r1 * hk⟩
    -- Apply Dirichlet's theorem!
    obtain ⟨p, hp_gt, hp_prime, hp_mod⟩ := Nat.forall_exists_prime_gt_and_zmodEq 1 hq_ne hcop_xq
    have hp_dvd_q : (q : ℤ) ∣ ((p : ℤ) - x) := Int.modEq_iff_dvd.mp hp_mod.symm
    have hp_dvd_l : (ℓ ^ (e + 1) : ℤ) ∣ ((p : ℤ) - x) :=
      dvd_trans (by push_cast [q]; exact dvd_mul_right _ _) hp_dvd_q
    have hp_dvd_c : (c : ℤ) ∣ ((p : ℤ) - x) :=
      dvd_trans (by push_cast [q]; exact dvd_mul_left _ _) hp_dvd_q
    have hp_n1 : ¬ (ℓ ^ (e + 1) : ℤ) ∣ ((p : ℤ) - 1) := by
      intro h
      have h1 : (ℓ ^ (e + 1) : ℤ) ∣ ((p : ℤ) - t) := by
        have := dvd_add hp_dvd_l hx_t; simpa using this
      exact ht_n1 (by have := dvd_sub h h1; simpa using this)
    have hp_a_e : (ℓ ^ e : ℤ) ∣ ((p : ℤ) - a) := by
      have h1 : (ℓ ^ e : ℤ) ∣ ((p : ℤ) - x) :=
        dvd_trans (pow_dvd_pow _ (Nat.le_succ e)) hp_dvd_l
      have h2 : (ℓ ^ e : ℤ) ∣ (x - t) :=
        dvd_trans (pow_dvd_pow _ (Nat.le_succ e)) hx_t
      have := dvd_add (dvd_add h1 h2) ht_a
      simpa using this
    have hp_a_c : (c : ℤ) ∣ ((p : ℤ) - a) := by
      have := dvd_add hp_dvd_c hx_a; simpa using this
    have hp_a_b' : b' ∣ ((p : ℤ) - a) := by
      have hcop_ec : IsCoprime (ℓ ^ e : ℤ) (c : ℤ) :=
        IsCoprime.pow_left (Int.isCoprime_iff_nat_coprime.mpr (hℓ.coprime_iff_not_dvd.mpr hℓ_not_c))
      have hd_abs : (b'.natAbs : ℤ) ∣ ((p : ℤ) - a) := by
        rw [hb'_fact]; push_cast
        exact hcop_ec.mul_dvd hp_a_e hp_a_c
      exact dvd_trans (Int.dvd_natAbs.mpr dvd_rfl) hd_abs
    obtain ⟨w, hw⟩ := hp_a_b'
    have hp_eq : (p : ℤ) = a + w * b' := by linarith
    have hms_p : ms m (p : ℤ) b' = ms m a b := by
      rw [hp_eq, ms_add_right ha hb'_m hcop_b', hms_b']
    have hp_m : (m : ℤ) ∣ ((p : ℤ) - 1) := by
      rw [hp_eq, show a + w * b' - 1 = (a - 1) + w * b' by ring]
      exact dvd_add ha (dvd_mul_of_dvd_right hb'_m w)
    have hcop_p : IsCoprime (p : ℤ) b' := by
      rw [hp_eq]; simpa using hcop_b'.add_mul_left_left w
    have hpow_p : ms m (p : ℤ) b' ^ (p - 1) = 1 := by
      have : NeZero (p : ℤ).natAbs := ⟨hp_prime.ne_zero⟩
      have hcard : Nat.card (ZMod ((p : ℤ).natAbs))ˣ = p - 1 := by
        rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
          show (p : ℤ).natAbs = p from rfl, Nat.totient_prime hp_prime]
      rw [← hcard]
      exact ms_pow_totient_eq_one hm_ge4 hp_m hb'_m hcop_p
    have hd_dvd_p1 : d ∣ (p - 1) := by
      rw [show d = orderOf (ms m (p : ℤ) b') by simp [d, hms_p]]
      exact orderOf_dvd_of_pow_eq_one hpow_p
    have hℓ_dvd_p1 : (ℓ ^ (e + 1) : ℤ) ∣ ((p : ℤ) - 1) := by
      have hd1 : ℓ ^ (e + 1) ∣ (p - 1) := dvd_trans hℓ_dvd_d hd_dvd_p1
      have : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
      rw [← this]
      exact Int.natCast_dvd_natCast.mpr hd1
    exact hp_n1 hℓ_dvd_p1
  exact orderOf_dvd_iff_pow_eq_one.mp hord_dvd_m

/-- A finitely generated abelian group of bounded exponent `m ≥ 1` is finite. -/
lemma finite_of_fg_comm_pow_eq_one {Q : Type*} [Group Q] [Group.FG Q]
    (hcomm : ∀ x y : Q, x * y = y * x) {m : ℕ} (hm : 0 < m)
    (hpow : ∀ x : Q, x ^ m = 1) : Finite Q := by
  classical
  obtain ⟨s, hs⟩ := Group.FG.out (G := Q)
  have hgen : ∀ x : Q, ∃ f : s → Fin m, x = (s.attach.toList.map (fun a => a.1 ^ (f a).val)).prod := by
    let H : Subgroup Q :=
      { carrier := {x | ∃ f : s → Fin m,
          x = (s.attach.toList.map (fun a => a.1 ^ (f a).val)).prod}
        one_mem' := ⟨fun _ => ⟨0, hm⟩, by
          symm
          apply List.prod_eq_one
          intro y hy
          rw [List.mem_map] at hy
          obtain ⟨a, _, rfl⟩ := hy
          simp⟩
        mul_mem' := fun {x y} hx hy => by
          obtain ⟨fx, hfx⟩ := hx
          obtain ⟨fy, hfy⟩ := hy
          refine ⟨fun a => ⟨((fx a).val + (fy a).val) % m, Nat.mod_lt _ hm⟩, ?_⟩
          rw [hfx, hfy]
          induction s.attach.toList with
          | nil => simp
          | cons a l ih =>
            simp only [List.map_cons, List.prod_cons]
            rw [show (a.1 ^ (fx a).val * (l.map fun b => b.1 ^ (fx b).val).prod) *
                (a.1 ^ (fy a).val * (l.map fun b => b.1 ^ (fy b).val).prod) =
                (a.1 ^ (fx a).val * a.1 ^ (fy a).val) *
                ((l.map fun b => b.1 ^ (fx b).val).prod *
                  (l.map fun b => b.1 ^ (fy b).val).prod) by
              simp only [mul_assoc]
              congr 1
              rw [← mul_assoc _ (a.1 ^ (fy a).val), hcomm _ (a.1 ^ (fy a).val), mul_assoc]]
            rw [← pow_add, ih]
            congr 1
            have h1 := Nat.div_add_mod ((fx a).val + (fy a).val) m
            change a.1 ^ ((fx a).val + (fy a).val) = a.1 ^ (((fx a).val + (fy a).val) % m)
            conv_lhs => rw [← h1]
            rw [pow_add, pow_mul, hpow a.1, one_pow, one_mul]
        inv_mem' := fun {x} hx => by
          obtain ⟨fx, hfx⟩ := hx
          refine ⟨fun a => ⟨(m - (fx a).val % m) % m, Nat.mod_lt _ hm⟩, ?_⟩
          symm
          apply eq_inv_of_mul_eq_one_right
          rw [hfx]
          induction s.attach.toList with
          | nil => simp
          | cons a l ih =>
            simp only [List.map_cons, List.prod_cons]
            rw [show (a.1 ^ (fx a).val * (l.map fun b => b.1 ^ (fx b).val).prod) *
                (a.1 ^ ((m - (fx a).val % m) % m) *
                  (l.map fun b => b.1 ^ ((m - (fx b).val % m) % m)).prod) =
                (a.1 ^ (fx a).val * a.1 ^ ((m - (fx a).val % m) % m)) *
                ((l.map fun b => b.1 ^ (fx b).val).prod *
                  (l.map fun b => b.1 ^ ((m - (fx b).val % m) % m)).prod) by
              simp only [mul_assoc]; congr 1
              rw [← mul_assoc _ (a.1 ^ _), hcomm _ (a.1 ^ _), mul_assoc]]
            rw [ih, mul_one, ← pow_add]
            have hmod : ((fx a).val + (m - (fx a).val % m) % m) % m = 0 := by
              have hlt := (fx a).isLt
              rw [Nat.mod_eq_of_lt hlt]
              by_cases h0 : (fx a).val = 0
              · simp [h0]
              · have : m - (fx a).val < m := by omega
                rw [Nat.mod_eq_of_lt this, Nat.add_sub_of_le (le_of_lt hlt), Nat.mod_self]
            rw [← Nat.div_add_mod ((fx a).val + (m - (fx a).val % m) % m) m, hmod, add_zero,
              pow_mul, hpow a.1, one_pow] }
    have hle : Subgroup.closure (s : Set Q) ≤ H := by
      rw [Subgroup.closure_le]
      intro a ha
      refine ⟨fun b => if b.1 = a then ⟨1 % m, Nat.mod_lt _ hm⟩ else ⟨0, hm⟩, ?_⟩
      have hmem : (⟨a, ha⟩ : s) ∈ s.attach.toList := by simp
      have hnodup : s.attach.toList.Nodup := Finset.nodup_toList _
      have haux : ∀ (l : List s), l.Nodup →
          (l.map (fun b => b.1 ^ (if b.1 = a then ⟨1 % m, Nat.mod_lt _ hm⟩ else ⟨0, hm⟩ : Fin m).val)).prod =
            if ⟨a, ha⟩ ∈ l then a else 1 := by
        intro l hl
        induction l with
        | nil => simp
        | cons b l ih =>
          rw [List.nodup_cons] at hl
          simp only [List.map_cons, List.prod_cons, ih hl.2, List.mem_cons]
          by_cases hba : b = ⟨a, ha⟩
          · subst hba
            have hna : ⟨a, ha⟩ ∉ l := hl.1
            simp only [true_or, ↓reduceIte, hna]
            rw [mul_one]
            by_cases hm1 : m = 1
            · subst hm1; simpa using (hpow a).symm
            · rw [Nat.mod_eq_of_lt (by omega : 1 < m), pow_one]
          · have hba' : b.1 ≠ a := fun h => hba (Subtype.ext h)
            simp [hba', Ne.symm hba]
      rw [haux _ hnodup, if_pos hmem]
    rw [hs] at hle
    exact fun x => hle (Subgroup.mem_top x)
  refine Finite.of_surjective
    (fun f : s → Fin m => (s.attach.toList.map (fun a => a.1 ^ (f a).val)).prod) ?_
  intro x
  obtain ⟨f, hf⟩ := hgen x
  exact ⟨f, hf.symm⟩

/-- Every `E3m m` with `4 ∣ m` has finite index in `SL3Z`. -/
theorem E3m_finiteIndex {m : ℕ} (hm4 : 4 ∣ m) (hm_pos : 0 < m) : (E3m m).FiniteIndex := by
  have : NeZero m := ⟨Nat.ne_of_gt hm_pos⟩
  have hm_ge4 : 4 ≤ m := Nat.le_of_dvd hm_pos hm4
  have : (Gamma3 m).FiniteIndex := Gamma3_finiteIndex m
  have : Group.FG (Gamma3 m) := Subgroup.fg_of_index_ne_zero (Gamma3 m)
  let Q := Gamma3 m ⧸ (E3m m).subgroupOf (Gamma3 m)
  have : ((E3m m).subgroupOf (Gamma3 m)).Normal := Subgroup.normal_subgroupOf
  have : Group.FG Q := Group.fg_of_surjective (QuotientGroup.mk'_surjective _)
  -- Embed `Q` into `SL3Z ⧸ E3m m`
  let incl : Q →* SL3Z ⧸ E3m m :=
    QuotientGroup.lift ((E3m m).subgroupOf (Gamma3 m))
      ((QuotientGroup.mk' (E3m m)).comp (Gamma3 m).subtype)
      (fun g hg => by
        rw [MonoidHom.mem_ker, MonoidHom.comp_apply, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
        exact hg)
  have hincl_inj : Function.Injective incl := by
    rw [injective_iff_map_eq_one]
    intro x hx
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ x
    have hg : (g : SL3Z) ∈ E3m m := by
      have : QuotientGroup.mk' (E3m m) (g : SL3Z) = 1 := hx
      exact (QuotientGroup.eq_one_iff _).mp this
    exact (QuotientGroup.eq_one_iff _).mpr hg
  have hQ_comm : ∀ x y : Q, x * y = y * x := by
    intro x y
    apply hincl_inj
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ x
    obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective _ y
    have hcent := (Gamma3_central_in_quot hm_ge4 g.2).1
    rw [map_mul, map_mul]
    exact (Subgroup.mem_center_iff.mp hcent _).symm
  have hQ_pow : ∀ x : Q, x ^ m = 1 := by
    intro x
    apply hincl_inj
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ x
    obtain ⟨_, B, hB, hqB⟩ := Gamma3_central_in_quot hm_ge4 g.2
    rw [map_pow, map_one]
    change QuotientGroup.mk' (E3m m) (g : SL3Z) ^ m = 1
    rw [hqB]
    have hcop : IsCoprime (B 0 0) (B 1 0) := by
      have hd := sl2_det_eq_one B
      exact ⟨B 1 1, -B 0 1, by linarith⟩
    rw [← ms_eq_of_col hB rfl rfl]
    exact ms_pow_m_eq_one hm4 hm_pos hB.1 hB.2.2.1 hcop
  have : Finite Q := finite_of_fg_comm_pow_eq_one hQ_comm hm_pos hQ_pow
  have hsub_fi : ((E3m m).subgroupOf (Gamma3 m)).FiniteIndex :=
    Subgroup.finiteIndex_of_finite_quotient
  have hle : E3m m ≤ Gamma3 m := E3m_le_Gamma3 m
  refine ⟨?_⟩
  rw [← Subgroup.map_subgroupOf_eq_of_le hle, Subgroup.index_map_subtype]
  exact mul_ne_zero hsub_fi.index_ne_zero (Gamma3_finiteIndex m).index_ne_zero

/-- Part 4: Every finite-index subgroup of `SL₃(ℤ)` has finite abelianization. -/
theorem sl3z_fab : ∀ K : Subgroup SL3Z, K.FiniteIndex → Finite (Abelianization K) := by
  intro K hK
  have : K.FiniteIndex := hK
  let N : Subgroup SL3Z := K.normalCore
  have : N.Normal := K.normalCore_normal
  have : N.FiniteIndex := K.finiteIndex_normalCore
  let q : ℕ := N.index
  have hq_pos : 0 < q := Nat.pos_of_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := N))
  let m : ℕ := 4 * q * q
  have hm4 : 4 ∣ m := ⟨q * q, by ring⟩
  have hm_pos : 0 < m := by positivity
  -- `E_{ij}(2q) ∈ N` for all `i ≠ j`
  have hE_2q_mem_N : ∀ (i j : Fin 3) (h : i ≠ j), E i j h (2 * (q : ℤ)) ∈ N := by
    intro i j h
    have hq_mem : E i j h (q : ℤ) ∈ N := by
      rw [← E_pow i j h q, ← QuotientGroup.eq_one_iff]
      let : Fintype (SL3Z ⧸ N) := Fintype.ofFinite _
      have hcard : Fintype.card (SL3Z ⧸ N) = q := by
        rw [← Nat.card_eq_fintype_card]; rfl
      rw [← hcard, QuotientGroup.mk_pow]
      exact pow_card_eq_one
    have : E i j h (2 * (q : ℤ)) = E i j h (q : ℤ) * E i j h (q : ℤ) := by
      rw [E_mul]; congr 1; ring
    rw [this]; exact mul_mem hq_mem hq_mem
  -- `E3m m ≤ ⁅N, N⁆`
  have hE3m_le_comm : E3m m ≤ ⁅N, N⁆ := by
    refine Subgroup.normalClosure_le_normal ?_
    rintro M ⟨i, j, hij, rfl⟩
    have hex_k : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
      fin_cases i <;> fin_cases j <;> (try contradiction)
      · exact ⟨2, by decide, by decide⟩
      · exact ⟨1, by decide, by decide⟩
      · exact ⟨2, by decide, by decide⟩
      · exact ⟨0, by decide, by decide⟩
      · exact ⟨1, by decide, by decide⟩
      · exact ⟨0, by decide, by decide⟩
    obtain ⟨k, hki, hkj⟩ := hex_k
    have hcomm_eq : E i j hij (m : ℤ) =
        ⁅E i k hki.symm (2 * (q : ℤ)), E k j hkj (2 * (q : ℤ))⁆ := by
      rw [E_comm_eq_E hki.symm hkj hij]
      congr 1; push_cast [m]; ring
    rw [hcomm_eq]
    exact Subgroup.commutator_mem_commutator (hE_2q_mem_N i k hki.symm) (hE_2q_mem_N k j hkj)
  have hfi_E : (E3m m).FiniteIndex := E3m_finiteIndex hm4 hm_pos
  have hle_K : ⁅N, N⁆ ≤ ⁅K, K⁆ := Subgroup.commutator_mono K.normalCore_le K.normalCore_le
  have hfi_commN : ⁅N, N⁆.FiniteIndex :=
    ⟨fun h0 => hfi_E.index_ne_zero (by
      have := Subgroup.index_dvd_of_le hE3m_le_comm
      rw [h0] at this; exact Nat.eq_zero_of_zero_dvd this)⟩
  have hfi_commK : ⁅K, K⁆.FiniteIndex :=
    ⟨fun h0 => hfi_commN.index_ne_zero (by
      have := Subgroup.index_dvd_of_le hle_K
      rw [h0] at this; exact Nat.eq_zero_of_zero_dvd this)⟩
  have : (commutator K).FiniteIndex := by
    refine ⟨?_⟩
    have heq : ⁅K, K⁆.index = (commutator K).index * K.index := by
      rw [← Subgroup.map_subtype_commutator, Subgroup.index_map_subtype]
    intro h0
    rw [h0, zero_mul] at heq
    exact hfi_commK.index_ne_zero heq
  exact Subgroup.finite_quotient_of_finiteIndex

end OMASolution_mo_376772_H2

/-! ### Part 5: `Group.IsFinitelyPresented SL3Z` -/

namespace OMASolution_mo_376772_H2_FP

private abbrev SL2Z := OMASolution_mo_376772_H2.SL2Z
private abbrev SL3Z := OMASolution_mo_376772_H2.SL3Z
private abbrev mkSL2 := OMASolution_mo_376772_H2.mkSL2
private abbrev E := OMASolution_mo_376772_H2.E
private lemma fne01 : (0 : Fin 3) ≠ 1 := by decide
private lemma fne10 : (1 : Fin 3) ≠ 0 := by decide
private lemma fne02 : (0 : Fin 3) ≠ 2 := by decide
private lemma fne20 : (2 : Fin 3) ≠ 0 := by decide
private lemma fne12 : (1 : Fin 3) ≠ 2 := by decide
private lemma fne21 : (2 : Fin 3) ≠ 1 := by decide

private lemma mkSL2_apply (a b c d : ℤ) (h : a * d - b * c = 1) (i j : Fin 2) :
    ((mkSL2 a b c d h : SL2Z) : Matrix (Fin 2) (Fin 2) ℤ) i j = ![![a, b], ![c, d]] i j :=
  OMASolution_mo_376772_H2.mkSL2_apply a b c d h i j

private lemma sl2_mul_apply (A B : SL2Z) (i j : Fin 2) :
    ((A * B : SL2Z) : Matrix (Fin 2) (Fin 2) ℤ) i j =
      A i 0 * B 0 j + A i 1 * B 1 j :=
  OMASolution_mo_376772_H2.sl2_mul_apply A B i j

private lemma sl3_mul_apply (A B : SL3Z) (i j : Fin 3) :
    ((A * B : SL3Z) : Matrix (Fin 3) (Fin 3) ℤ) i j =
      A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j :=
  OMASolution_mo_376772_H2.sl3_mul_apply A B i j

private lemma E_apply (i j : Fin 3) (h : i ≠ j) (t : ℤ) (r c : Fin 3) :
    ((E i j h t : SL3Z) : Matrix (Fin 3) (Fin 3) ℤ) r c =
      (if r = c then 1 else 0) + (if r = i ∧ c = j then t else 0) := by
  simp [OMASolution_mo_376772_H2.E_apply, eq_comm]

private lemma E_zero (i j : Fin 3) (h : i ≠ j) : E i j h 0 = 1 :=
  OMASolution_mo_376772_H2.E_zero i j h

private lemma E_add (i j : Fin 3) (h : i ≠ j) (s t : ℤ) :
    E i j h (s + t) = E i j h s * E i j h t :=
  (OMASolution_mo_376772_H2.E_mul i j h s t).symm

private lemma E_inv (i j : Fin 3) (h : i ≠ j) (t : ℤ) : (E i j h t)⁻¹ = E i j h (-t) :=
  OMASolution_mo_376772_H2.E_inv i j h t

private lemma E_zpow (i j : Fin 3) (h : i ≠ j) (t : ℤ) : (E i j h 1) ^ t = E i j h t :=
  OMASolution_mo_376772_H2.E_zpow i j h t

/-! ### Part 5a: Presentation of `SL₂(ℤ)` -/

def S2 : SL2Z := mkSL2 0 (-1) 1 0 (by norm_num)
def T2 : SL2Z := mkSL2 1 1 0 1 (by norm_num)

def sl2Rels : Set (FreeGroup (Fin 2)) :=
  {FreeGroup.of 0 ^ 4, (FreeGroup.of 0 * FreeGroup.of 1) ^ 3 * (FreeGroup.of 0 ^ 2)⁻¹}

abbrev SL2Pres := PresentedGroup sl2Rels

def sP : SL2Pres := PresentedGroup.of 0
def tP : SL2Pres := PresentedGroup.of 1
def bP : SL2Pres := sP * tP
def zP : SL2Pres := sP ^ 2

lemma sP_pow4 : sP ^ 4 = 1 := by
  have h : FreeGroup.of (0 : Fin 2) ^ 4 ∈ sl2Rels := by simp [sl2Rels]
  have h1 := PresentedGroup.one_of_mem h
  rw [map_pow] at h1
  exact h1

lemma bP_pow3 : bP ^ 3 = zP := by
  have h : (FreeGroup.of (0 : Fin 2) * FreeGroup.of 1) ^ 3 * (FreeGroup.of 0 ^ 2)⁻¹ ∈ sl2Rels := by
    simp [sl2Rels]
  have h1 := PresentedGroup.one_of_mem h
  simp only [map_mul, map_pow, map_inv] at h1
  exact mul_inv_eq_one.mp h1

lemma zP_sq : zP ^ 2 = 1 := by
  rw [zP, ← pow_mul]; exact sP_pow4

lemma zP_comm_sP : zP * sP = sP * zP := by
  simp [zP, sq, mul_assoc]

lemma zP_comm_bP : zP * bP = bP * zP := by
  rw [← bP_pow3]; simp [pow_succ, mul_assoc]

lemma sP_inv_eq : sP⁻¹ = zP * sP := by
  symm; apply eq_inv_of_mul_eq_one_left
  calc zP * sP * sP = sP ^ 4 := by simp [zP, pow_succ, mul_assoc]
    _ = 1 := sP_pow4

lemma bP_inv_eq : bP⁻¹ = zP * bP ^ 2 := by
  symm; apply eq_inv_of_mul_eq_one_left
  calc zP * bP ^ 2 * bP = zP * bP ^ 3 := by simp [pow_succ, mul_assoc]
    _ = zP * zP := by rw [bP_pow3]
    _ = 1 := by simpa [sq] using zP_sq

def pi2 : SL2Pres →* SL2Z :=
  PresentedGroup.toGroup (f := fun i : Fin 2 => if i = 0 then S2 else T2) (by
    intro r hr
    simp only [sl2Rels, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl
    · simp only [map_pow, FreeGroup.lift_apply_of, ↓reduceIte]
      apply Matrix.SpecialLinearGroup.ext; intro i j
      fin_cases i <;> fin_cases j <;> simp [S2, pow_succ]
    · simp only [map_mul, map_pow, map_inv, FreeGroup.lift_apply_of]
      apply mul_inv_eq_one.mpr
      apply Matrix.SpecialLinearGroup.ext; intro i j
      fin_cases i <;> fin_cases j <;> simp [S2, T2, pow_succ])

inductive SL2Atom | a | b1 | b2
deriving DecidableEq

def SL2Atom.eval : SL2Atom → SL2Pres
  | .a => sP
  | .b1 => bP
  | .b2 => bP ^ 2

def evalWord : List SL2Atom → SL2Pres
  | [] => 1
  | x :: xs => x.eval * evalWord xs

def isA : SL2Atom → Bool
  | .a => true
  | _ => false

def valid : List SL2Atom → Prop
  | [] => True
  | [_] => True
  | x :: y :: xs => isA x ≠ isA y ∧ valid (y :: xs)

lemma zP_mul_xor (k1 k2 : Bool) :
    (if k1 then zP else 1) * (if k2 then zP else 1) = if xor k1 k2 then zP else 1 := by
  cases k1 <;> cases k2 <;> simp [← sq, zP_sq]

lemma eval_sP_mul (w : List SL2Atom) (hw : valid w) :
    ∃ (k : Bool) (w' : List SL2Atom), valid w' ∧
      sP * evalWord w = (if k then zP else 1) * evalWord w' := by
  cases w with
  | nil => exact ⟨false, [.a], trivial, by simp [evalWord, SL2Atom.eval]⟩
  | cons x xs =>
    cases x with
    | a =>
      refine ⟨true, xs, ?_, ?_⟩
      · cases xs with
        | nil => trivial
        | cons _ _ => exact hw.2
      · simp [evalWord, SL2Atom.eval, zP, sq, mul_assoc]
    | b1 => exact ⟨false, .a :: .b1 :: xs, ⟨by decide, hw⟩, by simp [evalWord, SL2Atom.eval]⟩
    | b2 => exact ⟨false, .a :: .b2 :: xs, ⟨by decide, hw⟩, by simp [evalWord, SL2Atom.eval]⟩

lemma eval_bP_mul (w : List SL2Atom) (hw : valid w) :
    ∃ (k : Bool) (w' : List SL2Atom), valid w' ∧
      bP * evalWord w = (if k then zP else 1) * evalWord w' := by
  cases w with
  | nil => exact ⟨false, [.b1], trivial, by simp [evalWord, SL2Atom.eval]⟩
  | cons x xs =>
    cases x with
    | a => exact ⟨false, .b1 :: .a :: xs, ⟨by decide, hw⟩, by simp [evalWord, SL2Atom.eval]⟩
    | b1 =>
      have hxs : valid (.b2 :: xs) := by
        cases xs with
        | nil => trivial
        | cons y ys => exact ⟨by simpa [isA] using hw.1, hw.2⟩
      exact ⟨false, .b2 :: xs, hxs, by simp [evalWord, SL2Atom.eval, sq, mul_assoc]⟩
    | b2 =>
      refine ⟨true, xs, ?_, ?_⟩
      · cases xs with
        | nil => trivial
        | cons _ _ => exact hw.2
      · calc bP * (bP ^ 2 * evalWord xs) = bP ^ 3 * evalWord xs := by
              simp [pow_succ, mul_assoc]
          _ = zP * evalWord xs := by rw [bP_pow3]
          _ = _ := by simp

def InNF (x : SL2Pres) : Prop :=
  ∃ (k : Bool) (w : List SL2Atom), valid w ∧ x = (if k then zP else 1) * evalWord w

lemma InNF_one : InNF 1 := ⟨false, [], trivial, by simp [evalWord]⟩

lemma InNF_zP_mul {x : SL2Pres} (hx : InNF x) : InNF (zP * x) := by
  obtain ⟨k, w, hw, rfl⟩ := hx
  refine ⟨xor true k, w, hw, ?_⟩
  rw [← mul_assoc, ← zP_mul_xor true k]; simp

lemma InNF_sP_mul {x : SL2Pres} (hx : InNF x) : InNF (sP * x) := by
  obtain ⟨k, w, hw, rfl⟩ := hx
  obtain ⟨k', w', hw', h⟩ := eval_sP_mul w hw
  refine ⟨xor k k', w', hw', ?_⟩
  calc sP * ((if k then zP else 1) * evalWord w)
      = (if k then zP else 1) * (sP * evalWord w) := by
          cases k <;> simp [← mul_assoc, zP_comm_sP]
    _ = (if k then zP else 1) * ((if k' then zP else 1) * evalWord w') := by rw [h]
    _ = _ := by rw [← mul_assoc, zP_mul_xor]

lemma InNF_bP_mul {x : SL2Pres} (hx : InNF x) : InNF (bP * x) := by
  obtain ⟨k, w, hw, rfl⟩ := hx
  obtain ⟨k', w', hw', h⟩ := eval_bP_mul w hw
  refine ⟨xor k k', w', hw', ?_⟩
  calc bP * ((if k then zP else 1) * evalWord w)
      = (if k then zP else 1) * (bP * evalWord w) := by
          cases k <;> simp [← mul_assoc, zP_comm_bP]
    _ = (if k then zP else 1) * ((if k' then zP else 1) * evalWord w') := by rw [h]
    _ = _ := by rw [← mul_assoc, zP_mul_xor]

lemma InNF_sP_inv_mul {x : SL2Pres} (hx : InNF x) : InNF (sP⁻¹ * x) := by
  rw [sP_inv_eq, mul_assoc]; exact InNF_zP_mul (InNF_sP_mul hx)

lemma InNF_bP_inv_mul {x : SL2Pres} (hx : InNF x) : InNF (bP⁻¹ * x) := by
  rw [bP_inv_eq, mul_assoc, sq, mul_assoc]
  exact InNF_zP_mul (InNF_bP_mul (InNF_bP_mul hx))

lemma normal_form (g : SL2Pres) : InNF g := by
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective sl2Rels g
  suffices h : ∀ y, InNF y → InNF (PresentedGroup.mk sl2Rels w * y) by
    simpa using h 1 InNF_one
  induction w using FreeGroup.induction_on with
  | C1 => intro y hy; simpa using hy
  | of i =>
    intro y hy
    fin_cases i
    · exact InNF_sP_mul hy
    · have ht : tP = sP⁻¹ * bP := by simp [bP]
      change InNF (tP * y)
      rw [ht, mul_assoc]; exact InNF_sP_inv_mul (InNF_bP_mul hy)
  | inv_of i _ =>
    intro y hy
    fin_cases i
    · exact InNF_sP_inv_mul hy
    · have ht : tP⁻¹ = bP⁻¹ * sP := by
        symm; apply eq_inv_of_mul_eq_one_left; simp [bP, mul_assoc]
      change InNF (tP⁻¹ * y)
      rw [ht, mul_assoc]; exact InNF_bP_inv_mul (InNF_sP_mul hy)
  | mul u v ihu ihv =>
    intro y hy
    rw [map_mul, mul_assoc]
    exact ihu _ (ihv y hy)

def vecAct2 (M : SL2Z) (v : ℤ × ℤ) : ℤ × ℤ :=
  (M 0 0 * v.1 + M 0 1 * v.2, M 1 0 * v.1 + M 1 1 * v.2)

lemma vecAct2_mul (M N : SL2Z) (v : ℤ × ℤ) :
    vecAct2 (M * N) v = vecAct2 M (vecAct2 N v) := by
  ext <;> simp [vecAct2] <;> ring

lemma vecAct2_one (v : ℤ × ℤ) : vecAct2 1 v = v := by
  ext <;> simp [vecAct2]

lemma vecAct2_s (v : ℤ × ℤ) : vecAct2 (pi2 sP) v = (-v.2, v.1) := by
  ext <;> simp [vecAct2, pi2, sP, S2, PresentedGroup.toGroup.of]

lemma vecAct2_b1 (v : ℤ × ℤ) : vecAct2 (pi2 bP) v = (-v.2, v.1 + v.2) := by
  ext <;> simp [vecAct2, pi2, bP, sP, tP, S2, T2, PresentedGroup.toGroup.of]

lemma vecAct2_b2 (v : ℤ × ℤ) : vecAct2 (pi2 (bP ^ 2)) v = (-v.1 - v.2, v.1) := by
  rw [sq, map_mul, vecAct2_mul, vecAct2_b1, vecAct2_b1]
  ext
  · simp; ring
  · simp

lemma pingpong (w : List SL2Atom) (hw : valid w) (v : ℤ × ℤ) :
    ∀ hne : w ≠ [], v.1 * v.2 > 0 → w.getLast hne ≠ .a →
      let r := vecAct2 (pi2 (evalWord w)) v
      if isA (w.head hne) then r.1 * r.2 > 0 ∧ r.1 ≠ r.2
      else r.1 * r.2 < 0 ∧ r.1 + r.2 ≠ 0 := by
  induction w generalizing v with
  | nil => intro hne; exact absurd rfl hne
  | cons x xs ih =>
    intro _ hv hlast
    cases xs with
    | nil =>
      cases x with
      | a => exact absurd rfl hlast
      | b1 =>
        simp only [List.head_cons, isA, Bool.false_eq_true, ↓reduceIte,
          evalWord, mul_one, SL2Atom.eval, vecAct2_b1]
        have hv1 : v.1 ≠ 0 := fun h => by simp [h] at hv
        have hv2 : v.2 ≠ 0 := fun h => by simp [h] at hv
        exact ⟨by nlinarith [mul_self_pos.mpr hv2], by intro h; apply hv1; linarith⟩
      | b2 =>
        simp only [List.head_cons, isA, Bool.false_eq_true, ↓reduceIte,
          evalWord, mul_one, SL2Atom.eval, vecAct2_b2]
        have hv1 : v.1 ≠ 0 := fun h => by simp [h] at hv
        have hv2 : v.2 ≠ 0 := fun h => by simp [h] at hv
        exact ⟨by nlinarith [mul_self_pos.mpr hv1], by intro h; apply hv2; linarith⟩
    | cons y ys =>
      have hne_a : isA x ≠ isA y := hw.1
      have hlast_eq : (x :: y :: ys).getLast (by simp) = (y :: ys).getLast (by simp) := rfl
      have hrest := ih hw.2 v (by simp) hv (by simpa [hlast_eq] using hlast)
      have hsplit : vecAct2 (pi2 (evalWord (y :: ys))) v =
          vecAct2 (pi2 y.eval) (vecAct2 (pi2 (evalWord ys)) v) := by
        simp [evalWord, map_mul, vecAct2_mul]
      have helper_a : ∀ p : ℤ × ℤ, p.1 * p.2 < 0 ∧ p.1 + p.2 ≠ 0 →
          (-p.2) * p.1 > 0 ∧ -p.2 ≠ p.1 := fun p hp =>
        ⟨by linarith [hp.1], by intro h; apply hp.2; linarith⟩
      have helper_b1 : ∀ p : ℤ × ℤ, p.1 * p.2 > 0 ∧ p.1 ≠ p.2 →
          (-p.2) * (p.1 + p.2) < 0 ∧ -p.2 + (p.1 + p.2) ≠ 0 := fun p hp =>
        ⟨by have h2 : p.2 ≠ 0 := fun h => by rw [h] at hp; simp at hp
            nlinarith [mul_self_pos.mpr h2, hp.1],
         by have h1 : p.1 ≠ 0 := fun h => by rw [h] at hp; simp at hp
            intro h; apply h1; linarith⟩
      have helper_b2 : ∀ p : ℤ × ℤ, p.1 * p.2 > 0 ∧ p.1 ≠ p.2 →
          (-p.1 - p.2) * p.1 < 0 ∧ (-p.1 - p.2) + p.1 ≠ 0 := fun p hp =>
        ⟨by have h1 : p.1 ≠ 0 := fun h => by rw [h] at hp; simp at hp
            nlinarith [mul_self_pos.mpr h1, hp.1],
         by have h2 : p.2 ≠ 0 := fun h => by rw [h] at hp; simp at hp
            intro h; apply h2; linarith⟩
      cases x with
      | a =>
        have hy : isA y = false := by cases y <;> simp [isA] at hne_a ⊢
        simp only [List.head_cons, hy, Bool.false_eq_true, ↓reduceIte] at hrest
        simp only [List.head_cons, isA, ↓reduceIte, evalWord, map_mul, vecAct2_mul,
          SL2Atom.eval, vecAct2_s]
        exact helper_a _ (hsplit ▸ hrest)
      | b1 =>
        have hy : isA y = true := by cases y <;> simp [isA] at hne_a ⊢
        simp only [List.head_cons, hy, ↓reduceIte] at hrest
        simp only [List.head_cons, isA, Bool.false_eq_true, ↓reduceIte, evalWord, map_mul,
          vecAct2_mul, SL2Atom.eval, vecAct2_b1]
        exact helper_b1 _ (hsplit ▸ hrest)
      | b2 =>
        have hy : isA y = true := by cases y <;> simp [isA] at hne_a ⊢
        simp only [List.head_cons, hy, ↓reduceIte] at hrest
        simp only [List.head_cons, isA, Bool.false_eq_true, ↓reduceIte, evalWord, map_mul,
          vecAct2_mul, SL2Atom.eval, vecAct2_b2]
        exact helper_b2 _ (hsplit ▸ hrest)

lemma pi2_zP_apply : ((pi2 zP : SL2Z) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = -1 := by
  simp [pi2, zP, sP, S2, sq, PresentedGroup.toGroup.of]

lemma pi2_ne_one_of_ne_a_last (w : List SL2Atom) (hw : valid w)
    (hne : w ≠ []) (hlast : w.getLast hne ≠ .a) (k : Bool) :
    pi2 ((if k then zP else 1) * evalWord w) ≠ 1 := by
  intro h
  have hv : vecAct2 (pi2 ((if k then zP else 1) * evalWord w)) (1, 1) = (1, 1) := by
    rw [h, vecAct2_one]
  have hz_act : ∀ u : ℤ × ℤ, vecAct2 (pi2 (if k then zP else 1)) u =
      if k then (-u.1, -u.2) else u := by
    intro u; cases k
    · simp [vecAct2_one]
    · ext <;> simp [vecAct2, pi2, zP, sP, S2, sq, PresentedGroup.toGroup.of]
  rw [map_mul, vecAct2_mul, hz_act] at hv
  have hp := pingpong w hw (1, 1) hne (by norm_num) hlast
  cases hhead : isA (w.head hne) with
  | true =>
    simp only [hhead, ↓reduceIte] at hp
    cases k <;> simp only [↓reduceIte, Bool.false_eq_true] at hv <;>
      exact hp.2 (by have := congrArg Prod.fst hv; have := congrArg Prod.snd hv; linarith)
  | false =>
    simp only [hhead, Bool.false_eq_true, ↓reduceIte] at hp
    cases k <;> simp only [↓reduceIte, Bool.false_eq_true] at hv <;>
      (have := congrArg Prod.fst hv; have := congrArg Prod.snd hv; nlinarith)

theorem pi2_injective : Function.Injective pi2 := by
  rw [injective_iff_map_eq_one]
  intro g hg
  obtain ⟨k, w, hw, rfl⟩ := normal_form g
  by_cases hne : w = []
  · subst hne
    simp only [evalWord, mul_one] at hg ⊢
    cases k
    · simp
    · simp only [↓reduceIte] at hg
      have h00 := congrArg (fun M : SL2Z => M 0 0) hg
      rw [pi2_zP_apply] at h00
      simp at h00
  · by_cases hlast : w.getLast hne ≠ .a
    · exact absurd hg (pi2_ne_one_of_ne_a_last w hw hne hlast k)
    · push Not at hlast
      have hconj_eq : pi2 (sP * ((if k then zP else 1) * evalWord w) * sP⁻¹) = 1 := by
        rw [map_mul, map_mul, hg, mul_one, map_inv, mul_inv_cancel]
      cases w with
      | nil => exact absurd rfl hne
      | cons x xs =>
        cases xs with
        | nil =>
          cases x with
          | a =>
            have h01 := congrArg (fun M : SL2Z => M 0 1) hg
            cases k <;> simp [pi2, evalWord, SL2Atom.eval, zP, sP, S2, sq,
              PresentedGroup.toGroup.of] at h01
          | b1 => simp at hlast
          | b2 => simp at hlast
        | cons y ys =>
          have hrev_ne : (x :: y :: ys).dropLast ≠ [] := by simp
          have hsplit : evalWord (x :: y :: ys) =
              evalWord (x :: y :: ys).dropLast * sP := by
            have h := List.dropLast_append_getLast (l := x :: y :: ys) (by simp)
            rw [hlast] at h
            have heval_app : ∀ l1 l2 : List SL2Atom,
                evalWord (l1 ++ l2) = evalWord l1 * evalWord l2 := by
              intro l1 l2; induction l1 with
              | nil => simp [evalWord]
              | cons c l ih => simp [evalWord, ih, mul_assoc]
            conv_lhs => rw [← h, heval_app]
            simp [evalWord, SL2Atom.eval]
          have hdrop_valid : valid (x :: y :: ys).dropLast := by
            have h : ∀ l : List SL2Atom, valid l → valid l.dropLast := by
              intro l hl
              induction l with
              | nil => trivial
              | cons c l ih =>
                cases l with
                | nil => trivial
                | cons b bs =>
                  cases bs with
                  | nil => trivial
                  | cons e es => exact ⟨hl.1, ih hl.2⟩
            exact h _ hw
          have hdrop_last : (x :: y :: ys).dropLast.getLast hrev_ne ≠ .a := by
            have hlen : ∀ l : List SL2Atom, valid l →
                ∀ hne' : l ≠ [], ∀ hdl : l.dropLast ≠ [],
                  isA (l.dropLast.getLast hdl) ≠ isA (l.getLast hne') := by
              intro l hl
              induction l with
              | nil => intro h; exact absurd rfl h
              | cons c l ih =>
                cases l with
                | nil => intro _ h; exact absurd rfl h
                | cons b bs =>
                  cases bs with
                  | nil => intro _ _; exact hl.1
                  | cons e es => exact fun _ _ => ih hl.2 (by simp) (by simp)
            have hne_a := hlen (x :: y :: ys) hw (by simp) hrev_ne
            rw [hlast] at hne_a
            intro heq
            exact hne_a (congrArg isA heq)
          have hcancel : sP * ((if k then zP else 1) * evalWord (x :: y :: ys)) * sP⁻¹ =
              (if k then zP else 1) * (sP * evalWord (x :: y :: ys).dropLast) := by
            rw [hsplit]
            cases k
            · simp [mul_assoc]
            · simp only [↓reduceIte]
              calc sP * (zP * (evalWord (x :: y :: ys).dropLast * sP)) * sP⁻¹
                  = (sP * zP) * evalWord (x :: y :: ys).dropLast * (sP * sP⁻¹) := by
                    simp [mul_assoc]
                _ = zP * (sP * evalWord (x :: y :: ys).dropLast) := by
                    rw [mul_inv_cancel, mul_one, ← zP_comm_sP, mul_assoc]
          rw [hcancel] at hconj_eq
          cases hdl : (x :: y :: ys).dropLast with
          | nil => exact absurd hdl hrev_ne
          | cons d ds =>
            have hds_valid : valid (d :: ds) := hdl ▸ hdrop_valid
            have hds_last : (d :: ds).getLast (by simp) ≠ .a := by
              simpa [hdl] using hdrop_last
            cases d with
            | a =>
              cases ds with
              | nil => exact absurd rfl hds_last
              | cons e es =>
                have heq : (if k then zP else 1) * (sP * evalWord (.a :: e :: es)) =
                    (if xor k true then zP else 1) * evalWord (e :: es) := by
                  have h1 : (if k then zP else 1) * zP = if xor k true then zP else 1 := by
                    simpa using zP_mul_xor k true
                  calc (if k then zP else 1) * (sP * (sP * evalWord (e :: es)))
                      = ((if k then zP else 1) * zP) * evalWord (e :: es) := by
                        simp [zP, sq, mul_assoc]
                    _ = (if xor k true then zP else 1) * evalWord (e :: es) := by rw [h1]
                rw [hdl, heq] at hconj_eq
                exact absurd hconj_eq (pi2_ne_one_of_ne_a_last (e :: es) hds_valid.2
                  (by simp) (by simpa using hds_last) (xor k true))
            | b1 =>
              have hval' : valid (.a :: .b1 :: ds) := ⟨by decide, hds_valid⟩
              have hlast' : (SL2Atom.a :: SL2Atom.b1 :: ds).getLast (by simp) ≠ .a := by
                simpa using hds_last
              rw [hdl] at hconj_eq
              exact absurd hconj_eq (pi2_ne_one_of_ne_a_last (.a :: .b1 :: ds) hval'
                (by simp) hlast' k)
            | b2 =>
              have hval' : valid (.a :: .b2 :: ds) := ⟨by decide, hds_valid⟩
              have hlast' : (SL2Atom.a :: SL2Atom.b2 :: ds).getLast (by simp) ≠ .a := by
                simpa using hds_last
              rw [hdl] at hconj_eq
              exact absurd hconj_eq (pi2_ne_one_of_ne_a_last (.a :: .b2 :: ds) hval'
                (by simp) hlast' k)

/-! ### Part 5b: Presentation of `SL₃(ℤ)` -/

inductive SL3Gen : Type
  | e01 | e10 | e02 | e20 | e12 | e21
  deriving DecidableEq

def sl3GenToFin : SL3Gen ≃ Fin 6 where
  toFun
    | .e01 => 0 | .e10 => 1 | .e02 => 2 | .e20 => 3 | .e12 => 4 | .e21 => 5
  invFun
    | 0 => .e01 | 1 => .e10 | 2 => .e02 | 3 => .e20 | 4 => .e12 | 5 => .e21
  left_inv g := by cases g <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype SL3Gen := Fintype.ofEquiv (Fin 6) sl3GenToFin.symm

def sl3GenIdx (i j : Fin 3) (h : i ≠ j) : SL3Gen :=
  match i, j with
  | 0, 1 => .e01 | 1, 0 => .e10
  | 0, 2 => .e02 | 2, 0 => .e20
  | 1, 2 => .e12 | 2, 1 => .e21
  | 0, 0 => absurd rfl h
  | 1, 1 => absurd rfl h
  | 2, 2 => absurd rfl h

def sl3GenMat : SL3Gen → SL3Z
  | .e01 => E 0 1 fne01 1
  | .e10 => E 1 0 fne10 1
  | .e02 => E 0 2 fne02 1
  | .e20 => E 2 0 fne20 1
  | .e12 => E 1 2 fne12 1
  | .e21 => E 2 1 fne21 1

lemma sl3GenMat_idx (i j : Fin 3) (h : i ≠ j) :
    sl3GenMat (sl3GenIdx i j h) = E i j h 1 := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | rfl

def xF (i j : Fin 3) (h : i ≠ j) : FreeGroup SL3Gen :=
  FreeGroup.of (sl3GenIdx i j h)

/-- Weyl element `uF i j` mapping to `e_i ↦ e_j, e_j ↦ -e_i, e_k ↦ e_k`. -/
def uF (i j : Fin 3) (h : i ≠ j) : FreeGroup SL3Gen :=
  xF j i h.symm * (xF i j h)⁻¹ * xF j i h.symm

def sigPerm (i j : Fin 3) (r : Fin 3) : Fin 3 :=
  if r = i then j else if r = j then i else r

def sigSign (i _j : Fin 3) (r : Fin 3) : ℤ :=
  if r = i then -1 else 1

lemma sigPerm_ne {i j k l : Fin 3} (hkl : k ≠ l) :
    sigPerm i j k ≠ sigPerm i j l := by
  have hinj : ∀ a b x y : Fin 3, x ≠ y → sigPerm a b x ≠ sigPerm a b y := by decide
  exact hinj i j k l hkl

def commRelF (i j k l : Fin 3) (hij : i ≠ j) (hkl : k ≠ l) : FreeGroup SL3Gen :=
  xF i j hij * xF k l hkl * (xF i j hij)⁻¹ * (xF k l hkl)⁻¹

def stRelList : List (FreeGroup SL3Gen) :=
  -- 1. Steinberg commuting relations: [x_{ij}, x_{kl}] = 1 for i ≠ l, j ≠ k
  ((List.finRange 3).flatMap fun i =>
  (List.finRange 3).flatMap fun j =>
  (List.finRange 3).flatMap fun k =>
  (List.finRange 3).flatMap fun l =>
    if h : i ≠ j ∧ k ≠ l ∧ i ≠ l ∧ j ≠ k then
      [commRelF i j k l h.1 h.2.1]
    else [])
  ++
  -- 2. Steinberg commutator relations: [x_{ij}, x_{jk}] = x_{ik} for distinct i, j, k
  ((List.finRange 3).flatMap fun i =>
  (List.finRange 3).flatMap fun j =>
  (List.finRange 3).flatMap fun k =>
    if h : i ≠ j ∧ j ≠ k ∧ i ≠ k then
      [commRelF i j j k h.1 h.2.1 * (xF i k h.2.2)⁻¹]
    else [])
  ++
  -- 3. SL₂ Weyl relation on (1,2): u_{12}^4 = 1 and (u_{12} x_{12})^3 = u_{12}^2
  [uF 1 2 fne12 ^ 4,
   (uF 1 2 fne12 * xF 1 2 fne12) ^ 3 * (uF 1 2 fne12 ^ 2)⁻¹]
  ++
  -- 3b. Finite Weyl group relations (making W = {wOfUnit c s * u_{12}^k} trivial!)
  [uF 0 1 fne01 ^ 4,
   uF 0 2 fne02 ^ 4,
   uF 0 1 fne01 ^ 2 * (uF 0 2 fne02 ^ 2 * uF 1 2 fne12 ^ 2)⁻¹,
   uF 0 1 fne01 * uF 0 2 fne02 * (uF 0 2 fne02 * uF 1 2 fne12)⁻¹,
   uF 1 2 fne12 * uF 0 1 fne01 * (uF 0 2 fne02 * uF 1 2 fne12)⁻¹,
   uF 0 2 fne02 * uF 0 1 fne01 * (uF 0 1 fne01 * (uF 1 2 fne12)⁻¹)⁻¹,
   uF 1 2 fne12 * uF 0 2 fne02 * ((uF 0 1 fne01)⁻¹ * uF 1 2 fne12)⁻¹]
  ++
  -- 4. Weyl identities for all i ≠ j: u_{ij}⁻¹ = u_{ji}, and u_{ij} x_{kl} u_{ij}⁻¹ = x_{σ(k),σ(l)}^{ε}
  ((List.finRange 3).flatMap fun i =>
  (List.finRange 3).flatMap fun j =>
    if h : i ≠ j then
      [uF i j h * uF j i h.symm] ++
      ((List.finRange 3).flatMap fun k =>
      (List.finRange 3).flatMap fun l =>
        if hkl : k ≠ l then
          let s := sigSign j i k * sigSign j i l
          [uF i j h * xF k l hkl * (uF i j h)⁻¹ * (xF (sigPerm i j k) (sigPerm i j l) (sigPerm_ne hkl) ^ s)⁻¹]
        else [])
    else [])

def stRels : Set (FreeGroup SL3Gen) := {r | r ∈ stRelList}

lemma stRels_finite : stRels.Finite := stRelList.finite_toSet

abbrev SL3Pres := PresentedGroup stRels

def xg (i j : Fin 3) (h : i ≠ j) : SL3Pres :=
  PresentedGroup.of (sl3GenIdx i j h)

def ug (i j : Fin 3) (h : i ≠ j) : SL3Pres :=
  xg j i h.symm * (xg i j h)⁻¹ * xg j i h.symm

lemma uF_eq_ug (i j : Fin 3) (h : i ≠ j) :
    PresentedGroup.mk stRels (uF i j h) = ug i j h := by
  simp [uF, xF, ug, xg, map_mul, map_inv]; rfl

lemma lift_sl3GenMat_uF (i j : Fin 3) (h : i ≠ j) :
    FreeGroup.lift sl3GenMat (uF i j h) =
      E j i h.symm 1 * E i j h (-1) * E j i h.symm 1 := by
  simp [uF, xF, sl3GenMat_idx, E_inv]

def uMat (i j : Fin 3) (h : i ≠ j) : SL3Z :=
  E j i h.symm 1 * E i j h (-1) * E j i h.symm 1

lemma uMat_apply (i j : Fin 3) (h : i ≠ j) (r c : Fin 3) :
    ((uMat i j h : SL3Z) : Matrix (Fin 3) (Fin 3) ℤ) r c =
      if c = sigPerm i j r then (if r = i then -1 else 1) else 0 := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h |
    (fin_cases r <;> fin_cases c <;>
      simp only [uMat, OMASolution_mo_376772_H2.sl3_mul_apply, OMASolution_mo_376772_H2.E_apply,
        sigPerm, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;>
      rfl)

lemma uMat_mul_vec (i j : Fin 3) (h : i ≠ j) (v : Fin 3 → ℤ) (r : Fin 3) :
    ((uMat i j h : Matrix (Fin 3) (Fin 3) ℤ).mulVec v) r =
      (if r = i then -1 else 1) * v (sigPerm i j r) := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, uMat_apply]
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h |
    (fin_cases r <;> dsimp only [sigPerm] <;>
      simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceEqDiff,
        ↓reduceIte, one_mul, neg_one_mul, zero_mul, add_zero, zero_add] <;> rfl)

lemma uMat_mul_symm (i j : Fin 3) (h : i ≠ j) : uMat i j h * uMat j i h.symm = 1 := by
  apply Matrix.SpecialLinearGroup.ext; intro r c
  simp only [OMASolution_mo_376772_H2.sl3_mul_apply, uMat_apply, OMASolution_mo_376772_H2.sl3_one_apply]
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h |
    (fin_cases r <;> fin_cases c <;>
      simp only [sigPerm, ↓reduceIte] <;> rfl)

lemma uMat_conj_E (i j k l : Fin 3) (h : i ≠ j) (hkl : k ≠ l) :
    uMat i j h * E k l hkl 1 * (uMat i j h)⁻¹ =
      E (sigPerm i j k) (sigPerm i j l) (sigPerm_ne hkl) (sigSign j i k * sigSign j i l) := by
  have hinv : (uMat i j h)⁻¹ = uMat j i h.symm := by
    symm; apply eq_inv_of_mul_eq_one_right; exact uMat_mul_symm i j h
  rw [hinv]
  have hss : ∀ x : Fin 3, sigSign i j x * sigSign j i (sigPerm i j x) = 1 :=
    (by decide : ∀ a b x : Fin 3, sigSign a b x * sigSign b a (sigPerm a b x) = 1) i j
  have hpinj : ∀ x y : Fin 3, sigPerm i j x = sigPerm i j y ↔ x = y :=
    (by decide : ∀ a b x y : Fin 3, sigPerm a b x = sigPerm a b y ↔ x = y) i j
  have hsp : ∀ x : Fin 3, sigPerm i j (sigPerm i j x) = x :=
    (by decide : ∀ a b x : Fin 3, sigPerm a b (sigPerm a b x) = x) i j
  apply Matrix.SpecialLinearGroup.ext; intro r c
  have hsum : ∀ (A : Matrix (Fin 3) (Fin 3) ℤ),
      ((uMat i j h : SL3Z) : Matrix (Fin 3) (Fin 3) ℤ) r 0 * A 0 c +
      ((uMat i j h : SL3Z) : Matrix (Fin 3) (Fin 3) ℤ) r 1 * A 1 c +
      ((uMat i j h : SL3Z) : Matrix (Fin 3) (Fin 3) ℤ) r 2 * A 2 c =
        sigSign i j r * A (sigPerm i j r) c := by
    intro A
    have h1 := fun x => uMat_apply i j h r x
    simp only [h1, sigSign]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl h |
      (fin_cases r <;> dsimp only [sigPerm] <;>
        simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceEqDiff,
          ↓reduceIte, one_mul, neg_one_mul, zero_mul, add_zero, zero_add] <;> rfl)
  have hsum2 :
      ((E k l hkl 1 : SL3Z) : Matrix (Fin 3) (Fin 3) ℤ) (sigPerm i j r) 0 * ((uMat j i h.symm : SL3Z) : Matrix (Fin 3) (Fin 3) ℤ) 0 c +
      ((E k l hkl 1 : SL3Z) : Matrix (Fin 3) (Fin 3) ℤ) (sigPerm i j r) 1 * ((uMat j i h.symm : SL3Z) : Matrix (Fin 3) (Fin 3) ℤ) 1 c +
      ((E k l hkl 1 : SL3Z) : Matrix (Fin 3) (Fin 3) ℤ) (sigPerm i j r) 2 * ((uMat j i h.symm : SL3Z) : Matrix (Fin 3) (Fin 3) ℤ) 2 c =
        sigSign j i (sigPerm i j c) * ((E k l hkl 1 : SL3Z) : Matrix (Fin 3) (Fin 3) ℤ) (sigPerm i j r) (sigPerm i j c) := by
    have h1 := fun x => uMat_apply j i h.symm x c
    simp only [h1, sigSign]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl h |
      (fin_cases c <;> dsimp only [sigPerm] <;>
        simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceEqDiff,
          ↓reduceIte, mul_one, mul_neg, mul_zero, add_zero, zero_add, neg_mul, one_mul] <;> rfl)
  have hL : ((uMat i j h * E k l hkl 1 * uMat j i h.symm : SL3Z) : Matrix (Fin 3) (Fin 3) ℤ) r c =
      sigSign i j r * sigSign j i (sigPerm i j c) *
        ((E k l hkl 1 : SL3Z) : Matrix (Fin 3) (Fin 3) ℤ) (sigPerm i j r) (sigPerm i j c) := by
    rw [mul_assoc, sl3_mul_apply, hsum, sl3_mul_apply, hsum2, mul_assoc]
  rw [hL]
  simp only [E_apply, hpinj, mul_add]
  by_cases hrc : r = c
  · subst hrc; simp only [↓reduceIte, mul_one, hss]
    have hne1 : ¬(r = sigPerm i j k ∧ r = sigPerm i j l) := fun ⟨a, b⟩ => sigPerm_ne hkl (a.symm.trans b)
    have hne2 : ¬(sigPerm i j r = k ∧ sigPerm i j r = l) := fun ⟨a, b⟩ => hkl (a.symm.trans b)
    simp [hne1, hne2]
  · simp only [hrc, ↓reduceIte, mul_zero, zero_add]
    by_cases h1 : sigPerm i j r = k ∧ sigPerm i j c = l
    · have h2 : r = sigPerm i j k ∧ c = sigPerm i j l := ⟨by rw [← h1.1, hsp], by rw [← h1.2, hsp]⟩
      have hkey : sigSign i j r = sigSign j i (sigPerm i j r) :=
        (by decide : ∀ a b x : Fin 3, sigSign a b x = sigSign b a (sigPerm a b x)) i j r
      rw [hkey, h1.1, h1.2]
      simp [h2]
    · have h2 : ¬(r = sigPerm i j k ∧ c = sigPerm i j l) := fun ⟨hr, hc⟩ =>
        h1 ⟨by rw [hr, hsp], by rw [hc, hsp]⟩
      simp [h1, h2]

/-! ### Part 5c: `pi3 : SL3Pres →* SL3Z` and Relations in `SL3Pres` -/

lemma E_comm_disjoint (i j k l : Fin 3) (hij : i ≠ j) (hkl : k ≠ l)
    (hil : i ≠ l) (hjk : j ≠ k) :
    E i j hij 1 * E k l hkl 1 * (E i j hij 1)⁻¹ * (E k l hkl 1)⁻¹ = 1 := by
  simpa only [commutatorElement_def] using
    OMASolution_mo_376772_H2.E_comm_eq_one hij hkl hil hjk 1 1

lemma E_comm_chain (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    E i j hij 1 * E j k hjk 1 * (E i j hij 1)⁻¹ * (E j k hjk 1)⁻¹ * (E i k hik 1)⁻¹ = 1 := by
  have h := OMASolution_mo_376772_H2.E_comm_eq_E hij hjk hik 1 1
  rw [commutatorElement_def, one_mul] at h
  exact mul_inv_eq_one.mpr h

lemma lift_sl3GenMat_uF' (i j : Fin 3) (h : i ≠ j) :
    FreeGroup.lift sl3GenMat (uF i j h) = uMat i j h := lift_sl3GenMat_uF i j h

lemma uMat_inv_eq (i j : Fin 3) (h : i ≠ j) : (uMat i j h)⁻¹ = uMat j i h.symm := by
  symm; apply eq_inv_of_mul_eq_one_right; exact uMat_mul_symm i j h

def pi3 : SL3Pres →* SL3Z :=
  PresentedGroup.toGroup (f := sl3GenMat) (by
    intro r hr
    simp only [stRels, Set.mem_ofPred_eq, stRelList, List.mem_append, List.mem_flatMap,
      List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with ((((⟨i, j, k, l, hmem⟩ | ⟨i, j, k, hmem⟩) | (rfl | rfl)) |
      (rfl | rfl | rfl | rfl | rfl | rfl | rfl)) | ⟨i, j, hmem⟩)
    · split_ifs at hmem with h
      · simp only [List.mem_singleton] at hmem; subst hmem
        simp only [commRelF, xF, map_mul, map_inv, FreeGroup.lift_apply_of, sl3GenMat_idx]
        exact E_comm_disjoint i j k l h.1 h.2.1 h.2.2.1 h.2.2.2
      · simp at hmem
    · split_ifs at hmem with h
      · simp only [List.mem_singleton] at hmem; subst hmem
        simp only [commRelF, xF, map_mul, map_inv, FreeGroup.lift_apply_of, sl3GenMat_idx]
        exact E_comm_chain i j k h.1 h.2.1 h.2.2
      · simp at hmem
    · rw [map_pow, lift_sl3GenMat_uF']
      apply Matrix.SpecialLinearGroup.ext; intro a b
      simp only [pow_succ, pow_zero, one_mul, OMASolution_mo_376772_H2.sl3_mul_apply,
        uMat_apply, OMASolution_mo_376772_H2.sl3_one_apply]
      fin_cases a <;> fin_cases b <;> simp only [sigPerm, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;> rfl
    · simp only [map_mul, map_pow, map_inv, lift_sl3GenMat_uF', xF, FreeGroup.lift_apply_of,
        sl3GenMat_idx]
      apply mul_inv_eq_one.mpr
      apply Matrix.SpecialLinearGroup.ext; intro a b
      simp only [pow_succ, pow_zero, one_mul, OMASolution_mo_376772_H2.sl3_mul_apply,
        uMat_apply, OMASolution_mo_376772_H2.E_apply]
      fin_cases a <;> fin_cases b <;>
        simp only [sigPerm, Fin.isValue, Fin.reduceEq, and_true, and_false, true_and, false_and, ↓reduceIte] <;> rfl
    · rw [map_pow, lift_sl3GenMat_uF']
      apply Matrix.SpecialLinearGroup.ext; intro a b
      simp only [pow_succ, pow_zero, one_mul, OMASolution_mo_376772_H2.sl3_mul_apply,
        uMat_apply, OMASolution_mo_376772_H2.sl3_one_apply]
      fin_cases a <;> fin_cases b <;> simp only [sigPerm, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;> rfl
    · rw [map_pow, lift_sl3GenMat_uF']
      apply Matrix.SpecialLinearGroup.ext; intro a b
      simp only [pow_succ, pow_zero, one_mul, OMASolution_mo_376772_H2.sl3_mul_apply,
        uMat_apply, OMASolution_mo_376772_H2.sl3_one_apply]
      fin_cases a <;> fin_cases b <;> simp only [sigPerm, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;> rfl
    · simp only [map_mul, map_pow, map_inv, lift_sl3GenMat_uF']
      apply mul_inv_eq_one.mpr; apply Matrix.SpecialLinearGroup.ext; intro a b
      simp only [pow_succ, pow_zero, one_mul, OMASolution_mo_376772_H2.sl3_mul_apply, uMat_apply]
      fin_cases a <;> fin_cases b <;> simp only [sigPerm, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;> rfl
    · simp only [map_mul, map_inv, lift_sl3GenMat_uF']
      apply mul_inv_eq_one.mpr; apply Matrix.SpecialLinearGroup.ext; intro a b
      simp only [OMASolution_mo_376772_H2.sl3_mul_apply, uMat_apply]
      fin_cases a <;> fin_cases b <;> simp only [sigPerm, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;> rfl
    · simp only [map_mul, map_inv, lift_sl3GenMat_uF']
      apply mul_inv_eq_one.mpr; apply Matrix.SpecialLinearGroup.ext; intro a b
      simp only [OMASolution_mo_376772_H2.sl3_mul_apply, uMat_apply]
      fin_cases a <;> fin_cases b <;> simp only [sigPerm, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;> rfl
    · simp only [map_mul, map_inv, lift_sl3GenMat_uF', uMat_inv_eq]
      apply mul_inv_eq_one.mpr; apply Matrix.SpecialLinearGroup.ext; intro a b
      simp only [OMASolution_mo_376772_H2.sl3_mul_apply, uMat_apply]
      fin_cases a <;> fin_cases b <;> simp only [sigPerm, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;> rfl
    · simp only [map_mul, map_inv, lift_sl3GenMat_uF', uMat_inv_eq]
      apply mul_inv_eq_one.mpr; apply Matrix.SpecialLinearGroup.ext; intro a b
      simp only [OMASolution_mo_376772_H2.sl3_mul_apply, uMat_apply]
      fin_cases a <;> fin_cases b <;> simp only [sigPerm, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;> rfl
    · split_ifs at hmem with h
      · simp only [List.mem_append, List.mem_singleton, List.mem_flatMap,
          List.mem_finRange, true_and] at hmem
        rcases hmem with rfl | ⟨k, l, hmem2⟩
        · rw [map_mul, lift_sl3GenMat_uF', lift_sl3GenMat_uF']
          exact uMat_mul_symm i j h
        · split_ifs at hmem2 with hkl
          · simp only [List.mem_singleton] at hmem2; subst hmem2
            simp only [map_mul, map_inv, map_zpow, lift_sl3GenMat_uF', xF,
              FreeGroup.lift_apply_of, sl3GenMat_idx, E_zpow]
            apply mul_inv_eq_one.mpr
            exact uMat_conj_E i j k l h hkl
          · simp at hmem2
      · simp at hmem)

@[simp]
lemma pi3_xg (i j : Fin 3) (h : i ≠ j) : pi3 (xg i j h) = E i j h 1 := by
  simp [pi3, xg, PresentedGroup.toGroup.of, sl3GenMat_idx]

@[simp]
lemma pi3_ug (i j : Fin 3) (h : i ≠ j) : pi3 (ug i j h) = uMat i j h := by
  simp [ug, uMat, E_inv]

lemma xg_comm_disjoint (i j k l : Fin 3) (hij : i ≠ j) (hkl : k ≠ l)
    (hil : i ≠ l) (hjk : j ≠ k) :
    xg i j hij * xg k l hkl = xg k l hkl * xg i j hij := by
  have hmem : commRelF i j k l hij hkl ∈ stRels := by
    simp only [stRels, Set.mem_ofPred_eq, stRelList, List.mem_append, List.mem_flatMap,
      List.mem_finRange, true_and]
    left; left; left; left
    exact ⟨i, j, k, l, by simp [hij, hkl, hil, hjk]⟩
  have h1 := PresentedGroup.one_of_mem hmem
  simp only [commRelF, xF, map_mul, map_inv] at h1
  change xg i j hij * xg k l hkl * (xg i j hij)⁻¹ * (xg k l hkl)⁻¹ = 1 at h1
  calc xg i j hij * xg k l hkl
      = (xg i j hij * xg k l hkl * (xg i j hij)⁻¹ * (xg k l hkl)⁻¹) *
        (xg k l hkl * xg i j hij) := by group
    _ = xg k l hkl * xg i j hij := by rw [h1, one_mul]

lemma xg_comm_chain (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    xg i j hij * xg j k hjk * (xg i j hij)⁻¹ * (xg j k hjk)⁻¹ = xg i k hik := by
  have hmem : commRelF i j j k hij hjk * (xF i k hik)⁻¹ ∈ stRels := by
    simp only [stRels, Set.mem_ofPred_eq, stRelList, List.mem_append, List.mem_flatMap,
      List.mem_finRange, true_and]
    left; left; left; right
    exact ⟨i, j, k, by simp [hij, hjk, hik]⟩
  have h1 := PresentedGroup.one_of_mem hmem
  simp only [commRelF, xF, map_mul, map_inv] at h1
  exact mul_inv_eq_one.mp h1

lemma xg_zpow_comm_disjoint (i j k l : Fin 3) (hij : i ≠ j) (hkl : k ≠ l)
    (hil : i ≠ l) (hjk : j ≠ k) (a b : ℤ) :
    xg i j hij ^ a * xg k l hkl ^ b = xg k l hkl ^ b * xg i j hij ^ a :=
  (Commute.zpow_zpow (show Commute (xg i j hij) (xg k l hkl) from
    xg_comm_disjoint i j k l hij hkl hil hjk) a b).eq

lemma xg_zpow_comm_chain (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (a b : ℤ) :
    xg i j hij ^ a * xg j k hjk ^ b * (xg i j hij ^ a)⁻¹ * (xg j k hjk ^ b)⁻¹ =
      xg i k hik ^ (a * b) := by
  have hc_ik_ij : Commute (xg i k hik) (xg i j hij) :=
    xg_comm_disjoint i k i j hik hij hij hik.symm
  have hc_ik_jk : Commute (xg i k hik) (xg j k hjk) :=
    xg_comm_disjoint i k j k hik hjk hik hjk.symm
  have hrel : xg i j hij * xg j k hjk = xg i k hik * xg j k hjk * xg i j hij := by
    have h := xg_comm_chain i j k hij hjk hik
    calc xg i j hij * xg j k hjk
        = (xg i j hij * xg j k hjk * (xg i j hij)⁻¹ * (xg j k hjk)⁻¹) *
          (xg j k hjk * xg i j hij) := by group
      _ = xg i k hik * (xg j k hjk * xg i j hij) := by rw [h]
      _ = _ := by group
  have h1 : ∀ n : ℤ, xg i j hij ^ n * xg j k hjk * (xg i j hij ^ n)⁻¹ =
      xg i k hik ^ n * xg j k hjk := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ m ih =>
      rw [_root_.zpow_add_one, _root_.zpow_add_one, mul_inv_rev]
      calc xg i j hij ^ (m : ℤ) * xg i j hij * xg j k hjk *
            ((xg i j hij)⁻¹ * (xg i j hij ^ (m : ℤ))⁻¹)
          = xg i j hij ^ (m : ℤ) * (xg i j hij * xg j k hjk * (xg i j hij)⁻¹) *
            (xg i j hij ^ (m : ℤ))⁻¹ := by group
        _ = xg i j hij ^ (m : ℤ) * (xg i k hik * xg j k hjk) *
            (xg i j hij ^ (m : ℤ))⁻¹ := by
              rw [hrel]; group
        _ = (xg i j hij ^ (m : ℤ) * xg i k hik * (xg i j hij ^ (m : ℤ))⁻¹) *
            (xg i j hij ^ (m : ℤ) * xg j k hjk * (xg i j hij ^ (m : ℤ))⁻¹) := by group
        _ = xg i k hik * (xg i k hik ^ (m : ℤ) * xg j k hjk) := by
              rw [ih]
              have hcomm : xg i j hij ^ (m : ℤ) * xg i k hik * (xg i j hij ^ (m : ℤ))⁻¹ = xg i k hik := by
                have hc1 : xg i j hij ^ (m : ℤ) * xg i k hik = xg i k hik * xg i j hij ^ (m : ℤ) :=
                  ((hc_ik_ij.symm).zpow_left (m : ℤ)).eq
                rw [hc1]; group
              rw [hcomm]
        _ = _ := by
              rw [← mul_assoc, show xg i k hik * xg i k hik ^ (m : ℤ) = xg i k hik ^ (m : ℤ) * xg i k hik from
                ((Commute.refl _).zpow_right (m : ℤ)).eq]
    | pred m ih =>
      rw [_root_.zpow_sub_one, _root_.zpow_sub_one, mul_inv_rev, inv_inv]
      have hrel' : (xg i j hij)⁻¹ * xg j k hjk * xg i j hij = (xg i k hik)⁻¹ * xg j k hjk := by
        calc (xg i j hij)⁻¹ * xg j k hjk * xg i j hij
            = (xg i j hij)⁻¹ * (xg i k hik)⁻¹ * (xg i k hik * xg j k hjk * xg i j hij) := by group
          _ = (xg i j hij)⁻¹ * (xg i k hik)⁻¹ * (xg i j hij * xg j k hjk) := by rw [← hrel]
          _ = (xg i k hik)⁻¹ * xg j k hjk := by
                calc (xg i j hij)⁻¹ * (xg i k hik)⁻¹ * (xg i j hij * xg j k hjk)
                    = ((xg i k hik)⁻¹ * (xg i j hij)⁻¹) * (xg i j hij * xg j k hjk) := by
                        rw [hc_ik_ij.symm.inv_left.inv_right.eq]
                  _ = _ := by group
      calc xg i j hij ^ (-(m : ℤ)) * (xg i j hij)⁻¹ * xg j k hjk *
            (xg i j hij * (xg i j hij ^ (-(m : ℤ)))⁻¹)
          = xg i j hij ^ (-(m : ℤ)) * ((xg i j hij)⁻¹ * xg j k hjk * xg i j hij) *
            (xg i j hij ^ (-(m : ℤ)))⁻¹ := by group
        _ = xg i j hij ^ (-(m : ℤ)) * ((xg i k hik)⁻¹ * xg j k hjk) *
            (xg i j hij ^ (-(m : ℤ)))⁻¹ := by rw [hrel']
        _ = (xg i j hij ^ (-(m : ℤ)) * (xg i k hik)⁻¹ * (xg i j hij ^ (-(m : ℤ)))⁻¹) *
            (xg i j hij ^ (-(m : ℤ)) * xg j k hjk * (xg i j hij ^ (-(m : ℤ)))⁻¹) := by group
        _ = (xg i k hik)⁻¹ * (xg i k hik ^ (-(m : ℤ)) * xg j k hjk) := by
              rw [ih]
              have hcomm : xg i j hij ^ (-(m : ℤ)) * (xg i k hik)⁻¹ * (xg i j hij ^ (-(m : ℤ)))⁻¹ = (xg i k hik)⁻¹ := by
                have hc1 : xg i j hij ^ (-(m : ℤ)) * (xg i k hik)⁻¹ = (xg i k hik)⁻¹ * xg i j hij ^ (-(m : ℤ)) :=
                  ((hc_ik_ij.inv_left.symm).zpow_left (-(m : ℤ))).eq
                rw [hc1]; group
              rw [hcomm]
        _ = _ := by
              rw [← mul_assoc, show (xg i k hik)⁻¹ * xg i k hik ^ (-(m : ℤ)) = xg i k hik ^ (-(m : ℤ)) * (xg i k hik)⁻¹ from
                ((Commute.refl _).inv_left.zpow_right (-(m : ℤ))).eq]
  have h2 : xg i j hij ^ a * xg j k hjk ^ b * (xg i j hij ^ a)⁻¹ =
      xg i k hik ^ (a * b) * xg j k hjk ^ b := by
    have hc_pow : Commute (xg i k hik ^ a) (xg j k hjk) :=
      (hc_ik_jk.zpow_left a)
    have hconj : xg i j hij ^ a * xg j k hjk ^ b * (xg i j hij ^ a)⁻¹ =
        (xg i j hij ^ a * xg j k hjk * (xg i j hij ^ a)⁻¹) ^ b := by
      simpa only [MulAut.conj_apply] using map_zpow (MulAut.conj (xg i j hij ^ a)) (xg j k hjk) b
    rw [hconj, h1 a]
    have hmul_zpow : (xg i k hik ^ a * xg j k hjk) ^ b =
        (xg i k hik ^ a) ^ b * xg j k hjk ^ b := hc_pow.mul_zpow b
    rw [hmul_zpow, ← _root_.zpow_mul]
  calc xg i j hij ^ a * xg j k hjk ^ b * (xg i j hij ^ a)⁻¹ * (xg j k hjk ^ b)⁻¹
      = (xg i k hik ^ (a * b) * xg j k hjk ^ b) * (xg j k hjk ^ b)⁻¹ := by rw [h2]
    _ = xg i k hik ^ (a * b) := by group

lemma ug_pow4_12 : ug 1 2 fne12 ^ 4 = 1 := by
  have hmem : uF 1 2 fne12 ^ 4 ∈ stRels := by
    simp only [stRels, Set.mem_ofPred_eq, stRelList, List.mem_append, List.mem_cons, or_true, true_or]
  have h1 := PresentedGroup.one_of_mem hmem
  rwa [map_pow, uF_eq_ug] at h1

lemma ug_b_pow3_12 : (ug 1 2 fne12 * xg 1 2 fne12) ^ 3 = ug 1 2 fne12 ^ 2 := by
  have hmem : (uF 1 2 fne12 * xF 1 2 fne12) ^ 3 * (uF 1 2 fne12 ^ 2)⁻¹ ∈ stRels := by
    simp only [stRels, Set.mem_ofPred_eq, stRelList, List.mem_append, List.mem_cons, or_true, true_or]
  have h1 := PresentedGroup.one_of_mem hmem
  simp only [map_mul, map_pow, map_inv, uF_eq_ug] at h1
  exact mul_inv_eq_one.mp h1

lemma ug_mul_symm (i j : Fin 3) (h : i ≠ j) : ug i j h * ug j i h.symm = 1 := by
  have hmem : uF i j h * uF j i h.symm ∈ stRels := by
    simp only [stRels, Set.mem_ofPred_eq, stRelList, List.mem_append, List.mem_flatMap,
      List.mem_finRange, true_and]
    right
    exact ⟨i, j, by simp [h]⟩
  have h1 := PresentedGroup.one_of_mem hmem
  simp only [map_mul, uF_eq_ug] at h1
  exact h1

lemma ug_inv (i j : Fin 3) (h : i ≠ j) : (ug i j h)⁻¹ = ug j i h.symm := by
  symm; apply eq_inv_of_mul_eq_one_right; exact ug_mul_symm i j h

lemma ug_conj_xg (i j k l : Fin 3) (h : i ≠ j) (hkl : k ≠ l) :
    ug i j h * xg k l hkl * (ug i j h)⁻¹ =
      xg (sigPerm i j k) (sigPerm i j l) (sigPerm_ne hkl) ^ (sigSign j i k * sigSign j i l) := by
  have hmem : uF i j h * xF k l hkl * (uF i j h)⁻¹ *
      (xF (sigPerm i j k) (sigPerm i j l) (sigPerm_ne hkl) ^ (sigSign j i k * sigSign j i l))⁻¹ ∈ stRels := by
    simp only [stRels, Set.mem_ofPred_eq, stRelList, List.mem_append, List.mem_flatMap,
      List.mem_finRange, true_and]
    right
    refine ⟨i, j, ?_⟩
    rw [dif_pos h]
    simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
    right
    exact ⟨k, l, by rw [dif_pos hkl]; simp [sigSign, sigPerm]⟩
  have h1 := PresentedGroup.one_of_mem hmem
  simp only [map_mul, map_inv, map_zpow, uF_eq_ug] at h1
  exact mul_inv_eq_one.mp h1

lemma ug_conj_xg_zpow (i j k l : Fin 3) (h : i ≠ j) (hkl : k ≠ l) (t : ℤ) :
    ug i j h * xg k l hkl ^ t * (ug i j h)⁻¹ =
      xg (sigPerm i j k) (sigPerm i j l) (sigPerm_ne hkl) ^ (t * (sigSign j i k * sigSign j i l)) := by
  have hconj : ug i j h * xg k l hkl ^ t * (ug i j h)⁻¹ =
      (ug i j h * xg k l hkl * (ug i j h)⁻¹) ^ t := by
    simpa only [MulAut.conj_apply] using map_zpow (MulAut.conj (ug i j h)) (xg k l hkl) t
  rw [hconj, ug_conj_xg, ← _root_.zpow_mul, mul_comm]

/-- Useful SL₂ word identity in `SL3Pres`: `x_{ab}^δ = x_{ba}^δ * u_{ab}^{-δ} * x_{ba}^δ`. -/
lemma xg_swap_id (a b : Fin 3) (h : a ≠ b) (δ : ℤ) (hδ : δ = 1 ∨ δ = -1) :
    xg a b h ^ δ = xg b a h.symm ^ δ * ug a b h ^ (-δ) * xg b a h.symm ^ δ := by
  rcases hδ with rfl | rfl
  · simp only [zpow_one, zpow_neg_one, ug]; group
  · simp only [zpow_neg_one, neg_neg, zpow_one, ug]; group

/-- Useful SL₂ word identity: `x_{ba}^ε * x_{ab}^{-ε} = u_{ab}^ε * x_{ba}^{-ε}`. -/
lemma xg_eq_abs_id (a b : Fin 3) (h : a ≠ b) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    xg b a h.symm ^ ε * xg a b h ^ (-ε) = ug a b h ^ ε * xg b a h.symm ^ (-ε) := by
  rcases hε with rfl | rfl
  · simp only [zpow_one, zpow_neg_one, ug]; group
  · simp only [zpow_neg_one, neg_neg, zpow_one, ug]; group

/-! ### Part 5d: Stabilizer subgroup `Q₀ = ⟨x₀₁, x₀₂, x₁₂, x₂₁⟩` and injectivity of `pi3|_{Q₀}` -/

def Q0 : Subgroup SL3Pres :=
  Subgroup.closure {xg 0 1 fne01, xg 0 2 fne02, xg 1 2 fne12, xg 2 1 fne21}

def H2 : Subgroup SL3Pres :=
  Subgroup.closure {xg 1 2 fne12, xg 2 1 fne21}

def sl2ToQ : SL2Pres →* SL3Pres :=
  PresentedGroup.toGroup (f := fun i : Fin 2 => if i = 0 then ug 1 2 fne12 else xg 1 2 fne12) (by
    intro r hr
    simp only [sl2Rels, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl
    · simp only [map_pow, FreeGroup.lift_apply_of, ↓reduceIte]
      exact ug_pow4_12
    · simp only [map_mul, map_pow, map_inv, FreeGroup.lift_apply_of, if_true, Fin.reduceEq, if_false]
      rw [ug_b_pow3_12, mul_inv_cancel])

def ι23Hom : SL2Z →* SL3Z where
  toFun B := ⟨!![1, 0, 0; 0, B 0 0, B 0 1; 0, B 1 0, B 1 1], by
    rw [Matrix.det_fin_three]; have := B.2; rw [Matrix.det_fin_two] at this; simp only [Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; linarith⟩
  map_one' := by
    apply Matrix.SpecialLinearGroup.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp
  map_mul' A B := by
    apply Matrix.SpecialLinearGroup.ext; intro i j
    change (!![1, 0, 0; 0, (A * B : SL2Z) 0 0, (A * B : SL2Z) 0 1;
        0, (A * B : SL2Z) 1 0, (A * B : SL2Z) 1 1] : Matrix (Fin 3) (Fin 3) ℤ) i j =
      ((!![1, 0, 0; 0, A 0 0, A 0 1; 0, A 1 0, A 1 1] : Matrix (Fin 3) (Fin 3) ℤ) *
       (!![1, 0, 0; 0, B 0 0, B 0 1; 0, B 1 0, B 1 1] : Matrix (Fin 3) (Fin 3) ℤ)) i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three]

lemma pi3_sl2ToQ (g : SL2Pres) :
    ∀ r c : Fin 2, ((pi3 (sl2ToQ g) : SL3Z) : Matrix (Fin 3) (Fin 3) ℤ) r.succ c.succ =
      ((pi2 g : SL2Z) : Matrix (Fin 2) (Fin 2) ℤ) r c := by
  have hhom : pi3.comp sl2ToQ = ι23Hom.comp pi2 := by
    apply MonoidHom.ext; intro x
    obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective sl2Rels x
    induction w using FreeGroup.induction_on with
    | C1 => simp
    | of i =>
      fin_cases i
      · change pi3 (sl2ToQ (PresentedGroup.of 0)) = ι23Hom (pi2 (PresentedGroup.of 0))
        simp only [sl2ToQ, pi2, PresentedGroup.toGroup.of, if_true, pi3_ug, S2]
        apply Matrix.SpecialLinearGroup.ext; intro a b
        change ((uMat 1 2 (by decide) : SL3Z) : Matrix (Fin 3) (Fin 3) ℤ) a b =
          (!![1, 0, 0; 0, (mkSL2 0 (-1) 1 0 (by norm_num) : SL2Z) 0 0,
                (mkSL2 0 (-1) 1 0 (by norm_num) : SL2Z) 0 1;
              0, (mkSL2 0 (-1) 1 0 (by norm_num) : SL2Z) 1 0,
                (mkSL2 0 (-1) 1 0 (by norm_num) : SL2Z) 1 1] : Matrix (Fin 3) (Fin 3) ℤ) a b
        fin_cases a <;> fin_cases b <;> simp [uMat_apply, sigPerm]
      · change pi3 (sl2ToQ (PresentedGroup.of 1)) = ι23Hom (pi2 (PresentedGroup.of 1))
        simp only [sl2ToQ, pi2, PresentedGroup.toGroup.of, Fin.reduceEq, if_false, pi3_xg, T2]
        apply Matrix.SpecialLinearGroup.ext; intro a b
        change ((E 1 2 fne12 1 : SL3Z) : Matrix (Fin 3) (Fin 3) ℤ) a b =
          (!![1, 0, 0; 0, (mkSL2 1 1 0 1 (by norm_num) : SL2Z) 0 0,
                (mkSL2 1 1 0 1 (by norm_num) : SL2Z) 0 1;
              0, (mkSL2 1 1 0 1 (by norm_num) : SL2Z) 1 0,
                (mkSL2 1 1 0 1 (by norm_num) : SL2Z) 1 1] : Matrix (Fin 3) (Fin 3) ℤ) a b
        fin_cases a <;> fin_cases b <;> simp
    | inv_of i ih =>
      simp only [map_inv] at ih ⊢; exact congrArg Inv.inv ih
    | mul u v ihu ihv =>
      simp only [map_mul] at ihu ihv ⊢; rw [ihu, ihv]
  intro r c
  have h := congrArg (fun M : SL3Z => (M : Matrix (Fin 3) (Fin 3) ℤ) r.succ c.succ)
    (congrFun (congrArg DFunLike.coe hhom) g)
  change ((pi3 (sl2ToQ g) : SL3Z) : Matrix (Fin 3) (Fin 3) ℤ) r.succ c.succ =
    ((ι23Hom (pi2 g) : SL3Z) : Matrix (Fin 3) (Fin 3) ℤ) r.succ c.succ at h
  rw [h]; fin_cases r <;> fin_cases c <;> rfl

lemma sl2ToQ_injective : Function.Injective sl2ToQ := by
  rw [injective_iff_map_eq_one]
  intro g hg
  apply pi2_injective
  rw [map_one]
  apply Matrix.SpecialLinearGroup.ext; intro r c
  have h := pi3_sl2ToQ g r c
  rw [hg, map_one] at h
  simpa [Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply] using h.symm

lemma sl2ToQ_mem_H2 (g : SL2Pres) : sl2ToQ g ∈ H2 := by
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective sl2Rels g
  induction w using FreeGroup.induction_on with
  | C1 => exact one_mem _
  | of i =>
    fin_cases i
    · change ug 1 2 fne12 ∈ H2
      exact mul_mem (mul_mem (Subgroup.subset_closure (Or.inr rfl))
        (inv_mem (Subgroup.subset_closure (Or.inl rfl))))
        (Subgroup.subset_closure (Or.inr rfl))
    · exact Subgroup.subset_closure (Or.inl rfl)
  | inv_of i ih =>
    simpa [map_inv] using inv_mem ih
  | mul u v ihu ihv =>
    simpa [map_mul] using mul_mem ihu ihv

lemma xg21_mem_range_sl2ToQ : xg 2 1 fne21 ∈ sl2ToQ.range := by
  refine ⟨sP * tP⁻¹ * sP⁻¹, ?_⟩
  have h1 : sl2ToQ (sP * tP⁻¹ * sP⁻¹) = ug 1 2 fne12 * (xg 1 2 fne12) ^ (-1 : ℤ) * (ug 1 2 fne12)⁻¹ := by
    simp [sl2ToQ, sP, tP, PresentedGroup.toGroup.of]
  rw [h1, ug_conj_xg_zpow 1 2 1 2 (by decide) (by decide) (-1)]
  simp [sigPerm, sigSign]

lemma H2_le_range_sl2ToQ : H2 ≤ sl2ToQ.range := by
  rw [H2, Subgroup.closure_le]
  intro x hx
  rcases hx with rfl | rfl
  · exact ⟨tP, by simp [sl2ToQ, tP, PresentedGroup.toGroup.of]⟩
  · exact xg21_mem_range_sl2ToQ

lemma pi3_injective_on_H2 {h : SL3Pres} (hh : h ∈ H2) (hpi : pi3 h = 1) : h = 1 := by
  obtain ⟨g, rfl⟩ := H2_le_range_sl2ToQ hh
  have hg : pi2 g = 1 := by
    apply Matrix.SpecialLinearGroup.ext; intro r c
    have h1 := pi3_sl2ToQ g r c
    rw [hpi] at h1
    simpa [Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply] using h1.symm
  have : g = 1 := pi2_injective (by rw [hg, map_one])
  simp [this]

lemma H2_normalizes_U :
    ∀ h ∈ H2, ∀ (m n : ℤ),
      ∃ (m' n' : ℤ), h * (xg 0 1 fne01 ^ m * xg 0 2 fne02 ^ n) =
        (xg 0 1 fne01 ^ m' * xg 0 2 fne02 ^ n') * h := by
  have hc01_02 : Commute (xg 0 1 fne01) (xg 0 2 fne02) :=
    xg_comm_disjoint 0 1 0 2 (by decide) (by decide) (by decide) (by decide)
  have hgen1 : ∀ (a b : ℤ),
      xg 1 2 fne12 * (xg 0 1 fne01 ^ a * xg 0 2 fne02 ^ b) =
        (xg 0 1 fne01 ^ a * xg 0 2 fne02 ^ (b - a)) * xg 1 2 fne12 := by
    intro a b
    have h1 : xg 0 1 fne01 ^ a * xg 1 2 fne12 =
        xg 0 2 fne02 ^ a * xg 1 2 fne12 * xg 0 1 fne01 ^ a := by
      have := xg_zpow_comm_chain 0 1 2 (by decide) (by decide) (by decide) a 1
      simp only [zpow_one, mul_one] at this
      calc xg 0 1 fne01 ^ a * xg 1 2 fne12
          = (xg 0 1 fne01 ^ a * xg 1 2 fne12 * (xg 0 1 fne01 ^ a)⁻¹ *
              (xg 1 2 fne12)⁻¹) * (xg 1 2 fne12 * xg 0 1 fne01 ^ a) := by group
        _ = _ := by rw [this]; group
    have h2 : xg 1 2 fne12 * xg 0 1 fne01 ^ a =
        xg 0 1 fne01 ^ a * xg 0 2 fne02 ^ (-a) * xg 1 2 fne12 := by
      have hcomm12_02 : Commute (xg 1 2 fne12) (xg 0 2 fne02) :=
        xg_comm_disjoint 1 2 0 2 (by decide) (by decide) (by decide) (by decide)
      calc xg 1 2 fne12 * xg 0 1 fne01 ^ a
          = xg 0 2 fne02 ^ (-a) * (xg 0 2 fne02 ^ a * xg 1 2 fne12 * xg 0 1 fne01 ^ a) := by
              rw [show xg 0 2 fne02 ^ (-a) * (xg 0 2 fne02 ^ a * xg 1 2 fne12 * xg 0 1 fne01 ^ a) =
                (xg 0 2 fne02 ^ (-a) * xg 0 2 fne02 ^ a) * xg 1 2 fne12 * xg 0 1 fne01 ^ a by group,
                ← _root_.zpow_add]; simp
        _ = xg 0 2 fne02 ^ (-a) * (xg 0 1 fne01 ^ a * xg 1 2 fne12) := by
              rw [← h1]
        _ = xg 0 1 fne01 ^ a * xg 0 2 fne02 ^ (-a) * xg 1 2 fne12 := by
              rw [← mul_assoc, ((hc01_02.zpow_left a).zpow_right (-a)).eq]
    have hcomm12_02 : Commute (xg 1 2 fne12) (xg 0 2 fne02) :=
      xg_comm_disjoint 1 2 0 2 (by decide) (by decide) (by decide) (by decide)
    calc xg 1 2 fne12 * (xg 0 1 fne01 ^ a * xg 0 2 fne02 ^ b)
        = (xg 1 2 fne12 * xg 0 1 fne01 ^ a) * xg 0 2 fne02 ^ b := by group
      _ = xg 0 1 fne01 ^ a * xg 0 2 fne02 ^ (-a) * (xg 1 2 fne12 * xg 0 2 fne02 ^ b) := by
            rw [h2]; group
      _ = xg 0 1 fne01 ^ a * (xg 0 2 fne02 ^ (-a) * xg 0 2 fne02 ^ b) * xg 1 2 fne12 := by
            rw [(hcomm12_02.zpow_right b).eq]; group
      _ = _ := by rw [← _root_.zpow_add, show -a + b = b - a by ring]
  have hgen2 : ∀ (a b : ℤ),
      xg 2 1 fne21 * (xg 0 1 fne01 ^ a * xg 0 2 fne02 ^ b) =
        (xg 0 1 fne01 ^ (a - b) * xg 0 2 fne02 ^ b) * xg 2 1 fne21 := by
    intro a b
    have h1 : xg 0 2 fne02 ^ b * xg 2 1 fne21 =
        xg 0 1 fne01 ^ b * xg 2 1 fne21 * xg 0 2 fne02 ^ b := by
      have := xg_zpow_comm_chain 0 2 1 (by decide) (by decide) (by decide) b 1
      simp only [zpow_one, mul_one] at this
      calc xg 0 2 fne02 ^ b * xg 2 1 fne21
          = (xg 0 2 fne02 ^ b * xg 2 1 fne21 * (xg 0 2 fne02 ^ b)⁻¹ *
              (xg 2 1 fne21)⁻¹) * (xg 2 1 fne21 * xg 0 2 fne02 ^ b) := by group
        _ = _ := by rw [this]; group
    have h2 : xg 2 1 fne21 * xg 0 2 fne02 ^ b =
        xg 0 1 fne01 ^ (-b) * xg 0 2 fne02 ^ b * xg 2 1 fne21 := by
      calc xg 2 1 fne21 * xg 0 2 fne02 ^ b
          = xg 0 1 fne01 ^ (-b) * (xg 0 1 fne01 ^ b * xg 2 1 fne21 * xg 0 2 fne02 ^ b) := by
              rw [show xg 0 1 fne01 ^ (-b) * (xg 0 1 fne01 ^ b * xg 2 1 fne21 * xg 0 2 fne02 ^ b) =
                (xg 0 1 fne01 ^ (-b) * xg 0 1 fne01 ^ b) * xg 2 1 fne21 * xg 0 2 fne02 ^ b by group,
                ← _root_.zpow_add]; simp
        _ = xg 0 1 fne01 ^ (-b) * (xg 0 2 fne02 ^ b * xg 2 1 fne21) := by rw [← h1]
        _ = _ := by group
    have hcomm21_01 : Commute (xg 2 1 fne21) (xg 0 1 fne01) :=
      xg_comm_disjoint 2 1 0 1 (by decide) (by decide) (by decide) (by decide)
    calc xg 2 1 fne21 * (xg 0 1 fne01 ^ a * xg 0 2 fne02 ^ b)
        = (xg 2 1 fne21 * xg 0 1 fne01 ^ a) * xg 0 2 fne02 ^ b := by group
      _ = xg 0 1 fne01 ^ a * (xg 2 1 fne21 * xg 0 2 fne02 ^ b) := by
            rw [(hcomm21_01.zpow_right a).eq]; group
      _ = (xg 0 1 fne01 ^ a * xg 0 1 fne01 ^ (-b)) * xg 0 2 fne02 ^ b * xg 2 1 fne21 := by
            rw [h2]; group
      _ = _ := by rw [← _root_.zpow_add, show a + -b = a - b by ring]
  have hgen1_inv : ∀ (a b : ℤ),
      (xg 1 2 fne12)⁻¹ * (xg 0 1 fne01 ^ a * xg 0 2 fne02 ^ b) =
        (xg 0 1 fne01 ^ a * xg 0 2 fne02 ^ (b + a)) * (xg 1 2 fne12)⁻¹ := by
    intro a b
    have h := hgen1 a (b + a)
    simp only [add_sub_cancel_right] at h
    calc (xg 1 2 fne12)⁻¹ * (xg 0 1 fne01 ^ a * xg 0 2 fne02 ^ b)
        = (xg 1 2 fne12)⁻¹ * ((xg 0 1 fne01 ^ a * xg 0 2 fne02 ^ b) * xg 1 2 fne12) *
          (xg 1 2 fne12)⁻¹ := by group
      _ = (xg 1 2 fne12)⁻¹ * (xg 1 2 fne12 * (xg 0 1 fne01 ^ a * xg 0 2 fne02 ^ (b + a))) *
          (xg 1 2 fne12)⁻¹ := by rw [← h]
      _ = _ := by group
  have hgen2_inv : ∀ (a b : ℤ),
      (xg 2 1 fne21)⁻¹ * (xg 0 1 fne01 ^ a * xg 0 2 fne02 ^ b) =
        (xg 0 1 fne01 ^ (a + b) * xg 0 2 fne02 ^ b) * (xg 2 1 fne21)⁻¹ := by
    intro a b
    have h := hgen2 (a + b) b
    simp only [add_sub_cancel_right] at h
    calc (xg 2 1 fne21)⁻¹ * (xg 0 1 fne01 ^ a * xg 0 2 fne02 ^ b)
        = (xg 2 1 fne21)⁻¹ * ((xg 0 1 fne01 ^ a * xg 0 2 fne02 ^ b) * xg 2 1 fne21) *
          (xg 2 1 fne21)⁻¹ := by group
      _ = (xg 2 1 fne21)⁻¹ * (xg 2 1 fne21 * (xg 0 1 fne01 ^ (a + b) * xg 0 2 fne02 ^ b)) *
          (xg 2 1 fne21)⁻¹ := by rw [← h]
      _ = _ := by group
  intro h hh
  refine (Subgroup.closure_induction
    (p := fun h _ =>
      (∀ m n : ℤ, ∃ m' n' : ℤ,
        h * (xg 0 1 fne01 ^ m * xg 0 2 fne02 ^ n) =
          (xg 0 1 fne01 ^ m' * xg 0 2 fne02 ^ n') * h) ∧
      (∀ m n : ℤ, ∃ m' n' : ℤ,
        h⁻¹ * (xg 0 1 fne01 ^ m * xg 0 2 fne02 ^ n) =
          (xg 0 1 fne01 ^ m' * xg 0 2 fne02 ^ n') * h⁻¹))
    (fun y hy => ?_)
    ⟨fun m n => ⟨m, n, by simp⟩, fun m n => ⟨m, n, by simp⟩⟩
    (fun y1 y2 _ _ ih1 ih2 => ?_)
    (fun y _ ih => ⟨by simpa using ih.2, by simpa using ih.1⟩) hh).1
  · rcases hy with rfl | rfl
    · exact ⟨fun m n => ⟨m, n - m, hgen1 m n⟩, fun m n => ⟨m, n + m, hgen1_inv m n⟩⟩
    · exact ⟨fun m n => ⟨m - n, n, hgen2 m n⟩, fun m n => ⟨m + n, n, hgen2_inv m n⟩⟩
  · refine ⟨fun m n => ?_, fun m n => ?_⟩
    · obtain ⟨m1, n1, h1⟩ := ih2.1 m n
      obtain ⟨m2, n2, h2⟩ := ih1.1 m1 n1
      exact ⟨m2, n2, by rw [mul_assoc, h1, ← mul_assoc, h2, mul_assoc]⟩
    · rw [mul_inv_rev]
      obtain ⟨m1, n1, h1⟩ := ih1.2 m n
      obtain ⟨m2, n2, h2⟩ := ih2.2 m1 n1
      exact ⟨m2, n2, by rw [mul_assoc, h1, ← mul_assoc, h2, mul_assoc]⟩

lemma Q0_decomp (q : SL3Pres) (hq : q ∈ Q0) :
    ∃ (m n : ℤ) (h : SL3Pres), h ∈ H2 ∧
      q = (xg 0 1 fne01 ^ m * xg 0 2 fne02 ^ n) * h := by
  have hc01_02 : Commute (xg 0 1 fne01) (xg 0 2 fne02) :=
    xg_comm_disjoint 0 1 0 2 (by decide) (by decide) (by decide) (by decide)
  have hU_mul : ∀ m1 n1 m2 n2 : ℤ,
      (xg 0 1 fne01 ^ m1 * xg 0 2 fne02 ^ n1) *
      (xg 0 1 fne01 ^ m2 * xg 0 2 fne02 ^ n2) =
      xg 0 1 fne01 ^ (m1 + m2) * xg 0 2 fne02 ^ (n1 + n2) := by
    intro m1 n1 m2 n2
    calc _ = xg 0 1 fne01 ^ m1 *
              (xg 0 2 fne02 ^ n1 * xg 0 1 fne01 ^ m2) * xg 0 2 fne02 ^ n2 := by group
      _ = xg 0 1 fne01 ^ m1 *
              (xg 0 1 fne01 ^ m2 * xg 0 2 fne02 ^ n1) * xg 0 2 fne02 ^ n2 := by
            rw [((hc01_02.zpow_left m2).zpow_right n1).eq.symm]
      _ = (xg 0 1 fne01 ^ m1 * xg 0 1 fne01 ^ m2) *
          (xg 0 2 fne02 ^ n1 * xg 0 2 fne02 ^ n2) := by group
      _ = _ := by rw [← _root_.zpow_add, ← _root_.zpow_add]
  refine Subgroup.closure_induction
    (p := fun q _ => ∃ (m n : ℤ) (h : SL3Pres), h ∈ H2 ∧
      q = (xg 0 1 fne01 ^ m * xg 0 2 fne02 ^ n) * h)
    (fun y hy => ?_) ⟨0, 0, 1, one_mem _, by simp⟩
    (fun y1 y2 _ _ ih1 ih2 => ?_) (fun y _ ih => ?_) hq
  · rcases hy with rfl | rfl | rfl | rfl
    · exact ⟨1, 0, 1, one_mem _, by simp⟩
    · exact ⟨0, 1, 1, one_mem _, by simp⟩
    · exact ⟨0, 0, xg 1 2 fne12, Subgroup.subset_closure (Or.inl rfl), by simp⟩
    · exact ⟨0, 0, xg 2 1 fne21, Subgroup.subset_closure (Or.inr rfl), by simp⟩
  · obtain ⟨m1, n1, h1, hh1, rfl⟩ := ih1
    obtain ⟨m2, n2, h2, hh2, rfl⟩ := ih2
    obtain ⟨m2', n2', hcomm⟩ := H2_normalizes_U h1 hh1 m2 n2
    refine ⟨m1 + m2', n1 + n2', h1 * h2, mul_mem hh1 hh2, ?_⟩
    calc xg 0 1 fne01 ^ m1 * xg 0 2 fne02 ^ n1 * h1 *
            (xg 0 1 fne01 ^ m2 * xg 0 2 fne02 ^ n2 * h2)
        = xg 0 1 fne01 ^ m1 * xg 0 2 fne02 ^ n1 *
            (h1 * (xg 0 1 fne01 ^ m2 * xg 0 2 fne02 ^ n2)) * h2 := by group
      _ = xg 0 1 fne01 ^ m1 * xg 0 2 fne02 ^ n1 *
            (xg 0 1 fne01 ^ m2' * xg 0 2 fne02 ^ n2' * h1) * h2 := by rw [hcomm]
      _ = (xg 0 1 fne01 ^ m1 * xg 0 2 fne02 ^ n1 *
            (xg 0 1 fne01 ^ m2' * xg 0 2 fne02 ^ n2')) * (h1 * h2) := by group
      _ = _ := by rw [hU_mul]
  · obtain ⟨m, n, h, hh, rfl⟩ := ih
    obtain ⟨m', n', hcomm⟩ := H2_normalizes_U h⁻¹ (inv_mem hh) (-m) (-n)
    refine ⟨m', n', h⁻¹, inv_mem hh, ?_⟩
    rw [mul_inv_rev, mul_inv_rev, ← zpow_neg, ← zpow_neg]
    have hswap : xg 0 2 fne02 ^ (-n) * xg 0 1 fne01 ^ (-m) =
        xg 0 1 fne01 ^ (-m) * xg 0 2 fne02 ^ (-n) :=
      ((hc01_02.zpow_left (-m)).zpow_right (-n)).eq.symm
    rw [hswap, hcomm]

lemma pi3_injective_on_Q0 {q : SL3Pres} (hq : q ∈ Q0) (hpi : pi3 q = 1) : q = 1 := by
  obtain ⟨m, n, h, hh, rfl⟩ := Q0_decomp q hq
  have hH2_row : ∀ x ∈ H2, ∀ r : Fin 3,
      ((pi3 x : SL3Z) : Matrix (Fin 3) (Fin 3) ℤ) 0 r = if r = 0 then 1 else 0 := by
    intro x hx
    refine Subgroup.closure_induction
      (p := fun x _ => ∀ r : Fin 3, ((pi3 x : SL3Z) : Matrix (Fin 3) (Fin 3) ℤ) 0 r = if r = 0 then 1 else 0)
      (fun y hy r => ?_) (fun r => by simp [eq_comm])
      (fun y1 y2 _ _ ih1 ih2 r => by
        rw [map_mul, sl3_mul_apply, ih1 0, ih1 1, ih1 2]; simpa using ih2 r)
      (fun y _ ih r => by
        have h1 := congrArg (fun M : SL3Z => (M : Matrix (Fin 3) (Fin 3) ℤ) 0 r)
          (show pi3 y * (pi3 y)⁻¹ = 1 by simp)
        rw [sl3_mul_apply, ih 0, ih 1, ih 2] at h1
        simpa [map_inv, Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply, eq_comm] using h1) hx
    rcases hy with rfl | rfl <;> fin_cases r <;> simp
  have hH2_col : ∀ x ∈ H2, ∀ s : Fin 3,
      ((pi3 x : SL3Z) : Matrix (Fin 3) (Fin 3) ℤ) s 0 = if s = 0 then 1 else 0 := by
    intro x hx
    refine Subgroup.closure_induction
      (p := fun x _ => ∀ s : Fin 3, ((pi3 x : SL3Z) : Matrix (Fin 3) (Fin 3) ℤ) s 0 = if s = 0 then 1 else 0)
      (fun y hy s => ?_) (fun s => by simp)
      (fun y1 y2 _ _ ih1 ih2 s => by
        rw [map_mul, sl3_mul_apply, ih2 0, ih2 1, ih2 2]; simpa using ih1 s)
      (fun y _ ih s => by
        have h1 := congrArg (fun M : SL3Z => (M : Matrix (Fin 3) (Fin 3) ℤ) s 0)
          (show (pi3 y)⁻¹ * pi3 y = 1 by simp)
        rw [sl3_mul_apply, ih 0, ih 1, ih 2] at h1
        simpa [map_inv, Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply, eq_comm] using h1) hx
    rcases hy with rfl | rfl <;> fin_cases s <;> simp
  have hpi_h : pi3 h = 1 := by
    have hU00 : ∀ r c : Fin 3,
        ((pi3 (xg 0 1 fne01 ^ m * xg 0 2 fne02 ^ n) : SL3Z) :
          Matrix (Fin 3) (Fin 3) ℤ) r c =
          if r = c then 1 else if r = 0 ∧ c = 1 then m else if r = 0 ∧ c = 2 then n else 0 := by
      intro r c
      simp only [map_mul, map_zpow, pi3_xg, E_zpow]
      fin_cases r <;> fin_cases c <;> simp
    apply Matrix.SpecialLinearGroup.ext; intro r c
    have hmul := congrArg (fun M : SL3Z => (M : Matrix (Fin 3) (Fin 3) ℤ) r c) hpi
    rw [map_mul, sl3_mul_apply, hU00 r 0, hU00 r 1, hU00 r 2] at hmul
    fin_cases r <;> fin_cases c
    · simpa [Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply] using hH2_row h hh 0
    · simpa [Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply] using hH2_row h hh 1
    · simpa [Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply] using hH2_row h hh 2
    · simpa [Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply] using hH2_col h hh 1
    · simpa [Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply] using hmul
    · simpa [Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply] using hmul
    · simpa [Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply] using hH2_col h hh 2
    · simpa [Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply] using hmul
    · simpa [Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply] using hmul
  have hh1 : h = 1 := pi3_injective_on_H2 hh hpi_h
  subst h
  rw [mul_one] at hpi ⊢
  have hm : m = 0 := by
    have := congrArg (fun M : SL3Z => (M : Matrix (Fin 3) (Fin 3) ℤ) 0 1) hpi
    simp [map_mul, map_zpow, pi3_xg, E_zpow,
      ] at this
    exact this
  have hn : n = 0 := by
    have := congrArg (fun M : SL3Z => (M : Matrix (Fin 3) (Fin 3) ℤ) 0 2) hpi
    simp [map_mul, map_zpow, pi3_xg, E_zpow,
      ] at this
    exact this
  simp [hm, hn]

/-! ### Part 5e: The Weyl group `W`, primitive vectors, and section `qVec` -/

lemma ug_pow4_01 : ug 0 1 fne01 ^ 4 = 1 := by
  have hmem : uF 0 1 fne01 ^ 4 ∈ stRels := by simp only [stRels, Set.mem_ofPred_eq, stRelList, List.mem_append, List.mem_cons, or_true, true_or]
  have h1 := PresentedGroup.one_of_mem hmem
  rwa [map_pow, uF_eq_ug] at h1

lemma ug_pow4_02 : ug 0 2 fne02 ^ 4 = 1 := by
  have hmem : uF 0 2 fne02 ^ 4 ∈ stRels := by simp only [stRels, Set.mem_ofPred_eq, stRelList, List.mem_append, List.mem_cons, or_true, true_or]
  have h1 := PresentedGroup.one_of_mem hmem
  rwa [map_pow, uF_eq_ug] at h1

lemma ug_sq_rel : ug 0 1 fne01 ^ 2 = ug 0 2 fne02 ^ 2 * ug 1 2 fne12 ^ 2 := by
  have hmem : uF 0 1 fne01 ^ 2 * (uF 0 2 fne02 ^ 2 * uF 1 2 fne12 ^ 2)⁻¹ ∈ stRels := by
    simp only [stRels, Set.mem_ofPred_eq, stRelList, List.mem_append, List.mem_cons, or_true, true_or]
  have h1 := PresentedGroup.one_of_mem hmem
  simp only [map_mul, map_pow, map_inv, uF_eq_ug] at h1
  exact mul_inv_eq_one.mp h1

lemma ug_01_02 : ug 0 1 fne01 * ug 0 2 fne02 = ug 0 2 fne02 * ug 1 2 fne12 := by
  have hmem : uF 0 1 fne01 * uF 0 2 fne02 * (uF 0 2 fne02 * uF 1 2 fne12)⁻¹ ∈ stRels := by
    simp only [stRels, Set.mem_ofPred_eq, stRelList, List.mem_append, List.mem_cons, or_true, true_or]
  have h1 := PresentedGroup.one_of_mem hmem
  simp only [map_mul, map_inv, uF_eq_ug] at h1
  exact mul_inv_eq_one.mp h1

lemma ug_12_01 : ug 1 2 fne12 * ug 0 1 fne01 = ug 0 2 fne02 * ug 1 2 fne12 := by
  have hmem : uF 1 2 fne12 * uF 0 1 fne01 * (uF 0 2 fne02 * uF 1 2 fne12)⁻¹ ∈ stRels := by
    simp only [stRels, Set.mem_ofPred_eq, stRelList, List.mem_append, List.mem_cons, or_true, true_or]
  have h1 := PresentedGroup.one_of_mem hmem
  simp only [map_mul, map_inv, uF_eq_ug] at h1
  exact mul_inv_eq_one.mp h1

lemma ug_02_01 : ug 0 2 fne02 * ug 0 1 fne01 = ug 0 1 fne01 * (ug 1 2 fne12)⁻¹ := by
  have hmem : uF 0 2 fne02 * uF 0 1 fne01 * (uF 0 1 fne01 * (uF 1 2 fne12)⁻¹)⁻¹ ∈ stRels := by
    simp only [stRels, Set.mem_ofPred_eq, stRelList, List.mem_append, List.mem_cons, or_true, true_or]
  have h1 := PresentedGroup.one_of_mem hmem
  simp only [map_mul, map_inv, uF_eq_ug] at h1
  exact mul_inv_eq_one.mp h1

lemma ug_12_02 : ug 1 2 fne12 * ug 0 2 fne02 = (ug 0 1 fne01)⁻¹ * ug 1 2 fne12 := by
  have hmem : uF 1 2 fne12 * uF 0 2 fne02 * ((uF 0 1 fne01)⁻¹ * uF 1 2 fne12)⁻¹ ∈ stRels := by
    simp only [stRels, Set.mem_ofPred_eq, stRelList, List.mem_append, List.mem_cons, or_true, true_or]
  have h1 := PresentedGroup.one_of_mem hmem
  simp only [map_mul, map_inv, uF_eq_ug] at h1
  exact mul_inv_eq_one.mp h1

/-- Useful SL₂ word identity in `SL3Pres`: `x_{ab}^δ = x_{ba}^δ * u_{ab}^{-δ} * x_{ba}^δ`. -/
lemma xg_swap_id' (a b : Fin 3) (h : a ≠ b) (δ : ℤ) (hδ : δ = 1 ∨ δ = -1) :
    xg a b h ^ δ = xg b a h.symm ^ δ * ug a b h ^ (-δ) * xg b a h.symm ^ δ :=
  xg_swap_id a b h δ hδ

abbrev Vec3 := Fin 3 → ℤ

def vnorm (v : Vec3) : ℕ :=
  (v 0).natAbs + (v 1).natAbs + (v 2).natAbs

def act3 (M : SL3Z) (v : Vec3) : Vec3 :=
  (M : Matrix (Fin 3) (Fin 3) ℤ).mulVec v

@[simp]
lemma act3_one (v : Vec3) : act3 1 v = v := by simp [act3]

lemma act3_mul (A B : SL3Z) (v : Vec3) : act3 (A * B) v = act3 A (act3 B v) := by
  simp [act3, Matrix.mulVec_mulVec]

lemma act3_E (i j : Fin 3) (h : i ≠ j) (t : ℤ) (v : Vec3) (r : Fin 3) :
    act3 (E i j h t) v r = if r = i then v i + t * v j else v r := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h |
    (fin_cases r <;> simp [act3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring)

lemma act3_uMat (i j : Fin 3) (h : i ≠ j) (v : Vec3) (r : Fin 3) :
    act3 (uMat i j h) v r = (if r = i then -1 else 1) * v (sigPerm i j r) :=
  uMat_mul_vec i j h v r

lemma vnorm_uMat (i j : Fin 3) (h : i ≠ j) (v : Vec3) :
    vnorm (act3 (uMat i j h) v) = vnorm v := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h |
    (simp [vnorm, act3_uMat, sigPerm]; omega)

def isPrim (v : Vec3) : Prop :=
  ∃ c : Fin 3 → ℤ, c 0 * v 0 + c 1 * v 1 + c 2 * v 2 = 1

lemma isPrim_act3 {v : Vec3} (hv : isPrim v) (M : SL3Z) : isPrim (act3 M v) := by
  obtain ⟨c, hc⟩ := hv
  refine ⟨fun i => ((M⁻¹ : SL3Z) : Matrix (Fin 3) (Fin 3) ℤ).vecMul c i, ?_⟩
  have hdot : dotProduct (Matrix.vecMul c ((M⁻¹ : SL3Z) : Matrix (Fin 3) (Fin 3) ℤ))
      (act3 M v) = dotProduct c v := by
    simp only [act3, Matrix.dotProduct_mulVec]
    rw [Matrix.vecMul_vecMul]
    have h1 : ((M⁻¹ : SL3Z) : Matrix (Fin 3) (Fin 3) ℤ) * (M : Matrix (Fin 3) (Fin 3) ℤ) = 1 :=
      congrArg Subtype.val (inv_mul_cancel M)
    rw [h1, Matrix.vecMul_one]
  exact (by simpa [dotProduct, Fin.sum_univ_three] using hdot :
    _ = c 0 * v 0 + c 1 * v 1 + c 2 * v 2).trans hc

lemma vnorm_pos_of_isPrim {v : Vec3} (hv : isPrim v) : 1 ≤ vnorm v := by
  obtain ⟨c, hc⟩ := hv
  by_contra h
  have hv0 : v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 := by unfold vnorm at h; omega
  rw [hv0.1, hv0.2.1, hv0.2.2] at hc; norm_num at hc

def e0 : Vec3 := ![1, 0, 0]

def wOfUnit (c : Fin 3) (s : Bool) : SL3Pres :=
  match c, s with
  | 0, false => 1
  | 0, true => ug 0 1 fne01 ^ 2
  | 1, false => ug 0 1 fne01
  | 1, true => (ug 0 1 fne01)⁻¹
  | 2, false => ug 0 2 fne02
  | 2, true => (ug 0 2 fne02)⁻¹

lemma act3_wOfUnit (c : Fin 3) (s : Bool) (r : Fin 3) :
    act3 (pi3 (wOfUnit c s)) e0 r = if r = c then (if s then -1 else 1) else 0 := by
  fin_cases c <;> cases s <;> fin_cases r <;>
    simp [wOfUnit, e0, sq, ug_inv, act3_uMat, act3_mul, sigPerm]

lemma wOfUnit_conj_Q0 {c b : Fin 3} (s : Bool) (hcb : c ≠ b) {a : Fin 3} (hab : a ≠ b)
    (δ : ℤ) :
    (wOfUnit c s)⁻¹ * xg a b hab ^ δ * wOfUnit c s ∈ Q0 := by
  have hmem_Q0 : ∀ (p q : Fin 3) (hpq : p ≠ q) (hq0 : q ≠ 0) (t : ℤ),
      xg p q hpq ^ t ∈ Q0 := by
    intro p q hpq hq0 t
    fin_cases p <;> fin_cases q <;> first | exact absurd rfl hpq | exact absurd rfl hq0 |
      (exact zpow_mem (Subgroup.subset_closure (by simp)) t)
  have hu_conj_inv : ∀ (i j k l : Fin 3) (hij : i ≠ j) (hkl : k ≠ l) (t : ℤ),
      (ug i j hij)⁻¹ * xg k l hkl ^ t * ug i j hij =
        xg (sigPerm j i k) (sigPerm j i l) (sigPerm_ne hkl) ^ (t * (sigSign i j k * sigSign i j l)) := by
    intro i j k l hij hkl t
    rw [ug_inv, show ug i j hij = (ug j i hij.symm)⁻¹ by rw [ug_inv]]
    exact ug_conj_xg_zpow j i k l hij.symm hkl t
  fin_cases c <;> cases s <;>
    simp only [wOfUnit, inv_one, one_mul, mul_one, sq, mul_inv_rev, inv_inv]
  · exact hmem_Q0 a b hab hcb.symm δ
  · rw [show (ug 0 1 fne01)⁻¹ * (ug 0 1 fne01)⁻¹ * xg a b hab ^ δ *
          (ug 0 1 fne01 * ug 0 1 fne01) =
          (ug 0 1 fne01)⁻¹ * ((ug 0 1 fne01)⁻¹ * xg a b hab ^ δ * ug 0 1 fne01) *
          ug 0 1 fne01 by group,
      hu_conj_inv, hu_conj_inv]
    exact hmem_Q0 _ _ _ (by fin_cases b <;> simp [sigPerm] at hcb ⊢) _
  · rw [hu_conj_inv]
    exact hmem_Q0 _ _ _ (by fin_cases b <;> simp [sigPerm] at hcb ⊢) _
  · rw [ug_conj_xg_zpow]
    exact hmem_Q0 _ _ _ (by fin_cases b <;> simp [sigPerm] at hcb ⊢) _
  · rw [hu_conj_inv]
    exact hmem_Q0 _ _ _ (by fin_cases b <;> simp [sigPerm] at hcb ⊢) _
  · rw [ug_conj_xg_zpow]
    exact hmem_Q0 _ _ _ (by fin_cases b <;> simp [sigPerm] at hcb ⊢) _

lemma ug_inv_eq_pow3_01 : (ug 0 1 fne01)⁻¹ = ug 0 1 fne01 ^ 3 := by
  symm; apply eq_inv_of_mul_eq_one_left; rw [← pow_succ]; exact ug_pow4_01

lemma ug_inv_eq_pow3_02 : (ug 0 2 fne02)⁻¹ = ug 0 2 fne02 ^ 3 := by
  symm; apply eq_inv_of_mul_eq_one_left; rw [← pow_succ]; exact ug_pow4_02

lemma ug_inv_eq_pow3_12 : (ug 1 2 fne12)⁻¹ = ug 1 2 fne12 ^ 3 := by
  symm; apply eq_inv_of_mul_eq_one_left; rw [← pow_succ]; exact ug_pow4_12

lemma ug_mul_wOfUnit_eq (i j : Fin 3) (hij : i ≠ j)
    (hi : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2))
    (c : Fin 3) (s : Bool) :
    ∃ (c' : Fin 3) (s' : Bool) (k : ℕ),
      ug i j hij * wOfUnit c s = wOfUnit c' s' * ug 1 2 fne12 ^ k := by
  have hsq_01 : ug 0 1 fne01 * ug 0 1 fne01 = ug 0 1 fne01 ^ 2 := (sq _).symm
  have hsq_02 : ug 0 2 fne02 * ug 0 2 fne02 = ug 0 2 fne02 ^ 2 := (sq _).symm
  have h01_sq_inv : ug 0 1 fne01 ^ 2 * (ug 0 1 fne01)⁻¹ = ug 0 1 fne01 := by
    rw [sq, mul_assoc, mul_inv_cancel, mul_one]
  have h02_sq_inv : ug 0 2 fne02 ^ 2 * (ug 0 2 fne02)⁻¹ = ug 0 2 fne02 := by
    rw [sq, mul_assoc, mul_inv_cancel, mul_one]
  have h01_3 : ug 0 1 fne01 * ug 0 1 fne01 ^ 2 = (ug 0 1 fne01)⁻¹ := by
    rw [← pow_succ']; exact ug_inv_eq_pow3_01.symm
  have h02_3 : ug 0 2 fne02 * ug 0 2 fne02 ^ 2 = (ug 0 2 fne02)⁻¹ := by
    rw [← pow_succ']; exact ug_inv_eq_pow3_02.symm
  have h02_sq_eq : ug 0 2 fne02 ^ 2 = ug 0 1 fne01 ^ 2 * ug 1 2 fne12 ^ 2 := by
    have h4 := ug_pow4_12
    calc ug 0 2 fne02 ^ 2
        = ug 0 2 fne02 ^ 2 * (ug 1 2 fne12 ^ 2 * ug 1 2 fne12 ^ 2) := by
            rw [← pow_add, h4, mul_one]
      _ = (ug 0 2 fne02 ^ 2 * ug 1 2 fne12 ^ 2) * ug 1 2 fne12 ^ 2 := by group
      _ = ug 0 1 fne01 ^ 2 * ug 1 2 fne12 ^ 2 := by rw [← ug_sq_rel]
  have h02_inv_01 : ug 0 2 fne02 * (ug 0 1 fne01)⁻¹ = (ug 0 1 fne01)⁻¹ * ug 1 2 fne12 := by
    have h := congrArg (fun x => (ug 0 1 fne01)⁻¹ * x * (ug 0 1 fne01)⁻¹) ug_02_01
    calc ug 0 2 fne02 * (ug 0 1 fne01)⁻¹
        = (ug 0 1 fne01)⁻¹ * (ug 0 1 fne01 * ug 0 2 fne02) * (ug 0 1 fne01)⁻¹ := by group
      _ = (ug 0 1 fne01)⁻¹ * (ug 0 2 fne02 * ug 1 2 fne12) * (ug 0 1 fne01)⁻¹ := by
            rw [ug_01_02]
      _ = (ug 0 1 fne01)⁻¹ * (ug 1 2 fne12 * ug 0 1 fne01) * (ug 0 1 fne01)⁻¹ := by
            rw [← ug_12_01]
      _ = _ := by group
  have h12_01_inv : ug 1 2 fne12 * (ug 0 1 fne01)⁻¹ = (ug 0 2 fne02)⁻¹ * ug 1 2 fne12 := by
    have h := ug_02_01
    calc ug 1 2 fne12 * (ug 0 1 fne01)⁻¹
        = (ug 0 2 fne02)⁻¹ * (ug 0 2 fne02 * ug 1 2 fne12) * (ug 0 1 fne01)⁻¹ := by group
      _ = (ug 0 2 fne02)⁻¹ * (ug 1 2 fne12 * ug 0 1 fne01) * (ug 0 1 fne01)⁻¹ := by
            rw [← ug_12_01]
      _ = _ := by group
  have h12_02_inv : ug 1 2 fne12 * (ug 0 2 fne02)⁻¹ = ug 0 1 fne01 * ug 1 2 fne12 := by
    calc ug 1 2 fne12 * (ug 0 2 fne02)⁻¹
        = ug 0 1 fne01 * ((ug 0 1 fne01)⁻¹ * ug 1 2 fne12) * (ug 0 2 fne02)⁻¹ := by group
      _ = ug 0 1 fne01 * (ug 1 2 fne12 * ug 0 2 fne02) * (ug 0 2 fne02)⁻¹ := by
            rw [← ug_12_02]
      _ = _ := by group
  have h12_01_sq : ug 1 2 fne12 * ug 0 1 fne01 ^ 2 = ug 0 1 fne01 ^ 2 * ug 1 2 fne12 ^ 3 := by
    have h1 : ug 1 2 fne12 * ug 0 1 fne01 ^ 2 = ug 0 2 fne02 ^ 2 * ug 1 2 fne12 := by
      rw [sq, ← mul_assoc, ug_12_01, mul_assoc, ug_12_01, ← mul_assoc, ← sq]
    rw [h1, h02_sq_eq, mul_assoc, ← pow_succ]
  have h01_02_inv_fix : ug 0 1 fne01 * (ug 0 2 fne02)⁻¹ = (ug 0 2 fne02)⁻¹ * ug 1 2 fne12 ^ 3 := by
    have h12_02_sq : ug 1 2 fne12 * ug 0 2 fne02 ^ 2 = ug 0 2 fne02 ^ 2 * ug 1 2 fne12 ^ 3 := by
      have h1 : ug 1 2 fne12 * ug 0 2 fne02 ^ 2 = (ug 0 1 fne01)⁻¹ ^ 2 * ug 1 2 fne12 := by
        rw [sq, ← mul_assoc, ug_12_02, mul_assoc, ug_12_02, ← mul_assoc, ← sq]
      rw [h1, inv_pow,
        (eq_inv_of_mul_eq_one_left (by rw [← pow_add]; exact ug_pow4_01)).symm,
        ug_sq_rel, mul_assoc, ← pow_succ]
    calc ug 0 1 fne01 * (ug 0 2 fne02)⁻¹
        = (ug 0 1 fne01 * ug 0 2 fne02) * ug 0 2 fne02 ^ 2 := by
            rw [ug_inv_eq_pow3_02]; group
      _ = ug 0 2 fne02 * (ug 1 2 fne12 * ug 0 2 fne02 ^ 2) := by rw [ug_01_02, mul_assoc]
      _ = ug 0 2 fne02 * (ug 0 2 fne02 ^ 2 * ug 1 2 fne12 ^ 3) := by rw [h12_02_sq]
      _ = (ug 0 2 fne02)⁻¹ * ug 1 2 fne12 ^ 3 := by
            rw [← mul_assoc, ← pow_succ', ← ug_inv_eq_pow3_02]
  have h02_01_sq : ug 0 2 fne02 * ug 0 1 fne01 ^ 2 = (ug 0 2 fne02)⁻¹ * ug 1 2 fne12 ^ 2 := by
    rw [ug_sq_rel, ← mul_assoc, ← pow_succ', ← ug_inv_eq_pow3_02]
  rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · fin_cases c <;> cases s <;> simp only [wOfUnit, mul_one]
    · exact ⟨1, false, 0, by simp⟩
    · exact ⟨1, true, 0, h01_3⟩
    · exact ⟨0, true, 0, by simp [sq]⟩
    · exact ⟨0, false, 0, by simp⟩
    · exact ⟨2, false, 1, by simpa using ug_01_02⟩
    · exact ⟨2, true, 3, h01_02_inv_fix⟩
  · fin_cases c <;> cases s <;> simp only [wOfUnit, mul_one]
    · exact ⟨2, false, 0, by simp⟩
    · exact ⟨2, true, 2, h02_01_sq⟩
    · exact ⟨1, false, 3, by rw [ug_02_01, ug_inv_eq_pow3_12]⟩
    · exact ⟨1, true, 1, h02_inv_01⟩
    · exact ⟨0, true, 2, by rw [← sq, h02_sq_eq]⟩
    · exact ⟨0, false, 0, by simp⟩
  · fin_cases c <;> cases s <;> simp only [wOfUnit, mul_one]
    · exact ⟨0, false, 1, by simp⟩
    · exact ⟨0, true, 3, h12_01_sq⟩
    · exact ⟨2, false, 1, by simpa using ug_12_01⟩
    · exact ⟨2, true, 1, by simpa using h12_01_inv⟩
    · exact ⟨1, true, 1, by simpa using ug_12_02⟩
    · exact ⟨1, false, 1, by simpa using h12_02_inv⟩

def Wsub : Subgroup SL3Pres :=
  Subgroup.closure {ug 0 1 fne01, ug 0 2 fne02, ug 1 2 fne12}

lemma ug_mem_Wsub (i j : Fin 3) (h : i ≠ j) : ug i j h ∈ Wsub :=
  match i, j, h with
  | 0, 1, _ => Subgroup.subset_closure (Or.inl rfl)
  | 0, 2, _ => Subgroup.subset_closure (Or.inr (Or.inl rfl))
  | 1, 2, _ => Subgroup.subset_closure (Or.inr (Or.inr rfl))
  | 1, 0, h => by
    rw [show ug 1 0 h = (ug 0 1 fne01)⁻¹ by rw [ug_inv]]
    exact inv_mem (Subgroup.subset_closure (Or.inl rfl))
  | 2, 0, h => by
    rw [show ug 2 0 h = (ug 0 2 fne02)⁻¹ by rw [ug_inv]]
    exact inv_mem (Subgroup.subset_closure (Or.inr (Or.inl rfl)))
  | 2, 1, h => by
    rw [show ug 2 1 h = (ug 1 2 fne12)⁻¹ by rw [ug_inv]]
    exact inv_mem (Subgroup.subset_closure (Or.inr (Or.inr rfl)))
  | 0, 0, h => absurd rfl h
  | 1, 1, h => absurd rfl h
  | 2, 2, h => absurd rfl h

lemma wOfUnit_mem_Wsub (c : Fin 3) (s : Bool) : wOfUnit c s ∈ Wsub := by
  fin_cases c <;> cases s <;> simp only [wOfUnit]
  · exact one_mem _
  · exact pow_mem (ug_mem_Wsub 0 1 (by decide)) 2
  · exact ug_mem_Wsub 0 1 (by decide)
  · exact inv_mem (ug_mem_Wsub 0 1 (by decide))
  · exact ug_mem_Wsub 0 2 (by decide)
  · exact inv_mem (ug_mem_Wsub 0 2 (by decide))

lemma ug_12_mem_Q0 : ug 1 2 fne12 ∈ Q0 :=
  mul_mem (mul_mem (Subgroup.subset_closure (by simp))
    (inv_mem (Subgroup.subset_closure (by simp))))
    (Subgroup.subset_closure (by simp))

lemma Wsub_decomp {w : SL3Pres} (hw : w ∈ Wsub) :
    ∃ (c : Fin 3) (s : Bool) (k : ℕ),
      w = wOfUnit c s * ug 1 2 fne12 ^ k := by
  have hgen : ∀ (i j : Fin 3) (hij : i ≠ j),
      (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) →
      ∀ x, (∃ c s k, x = wOfUnit c s * ug 1 2 fne12 ^ k) →
        ∃ c' s' k', ug i j hij * x = wOfUnit c' s' * ug 1 2 fne12 ^ k' := by
    intro i j hij hi x hx
    obtain ⟨c, s, k, hx⟩ := hx
    obtain ⟨c', s', k', h⟩ := ug_mul_wOfUnit_eq i j hij hi c s
    exact ⟨c', s', k' + k, by rw [hx, ← mul_assoc, h, mul_assoc, ← pow_add]⟩
  have hgen_inv : ∀ (i j : Fin 3) (hij : i ≠ j),
      (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) →
      ∀ x, (∃ c s k, x = wOfUnit c s * ug 1 2 fne12 ^ k) →
        ∃ c' s' k', (ug i j hij)⁻¹ * x = wOfUnit c' s' * ug 1 2 fne12 ^ k' := by
    intro i j hij hi x hx
    have hinv3 : (ug i j hij)⁻¹ = ug i j hij * ug i j hij * ug i j hij := by
      symm; apply eq_inv_of_mul_eq_one_left
      have h4 : ug i j hij ^ 4 = 1 := by
        rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ug_pow4_01
        · exact ug_pow4_02
        · exact ug_pow4_12
      simpa [pow_succ, mul_assoc] using h4
    rw [hinv3, mul_assoc, mul_assoc]
    exact hgen i j hij hi _ (hgen i j hij hi _ (hgen i j hij hi _ hx))
  have hW_mem : ∀ w ∈ Wsub,
      (∀ x, (∃ c s k, x = wOfUnit c s * ug 1 2 fne12 ^ k) →
        ∃ c' s' k', w * x = wOfUnit c' s' * ug 1 2 fne12 ^ k') ∧
      (∀ x, (∃ c s k, x = wOfUnit c s * ug 1 2 fne12 ^ k) →
        ∃ c' s' k', w⁻¹ * x = wOfUnit c' s' * ug 1 2 fne12 ^ k') := by
    intro w hw
    refine Subgroup.closure_induction
      (p := fun w _ =>
        (∀ x, (∃ c s k, x = wOfUnit c s * ug 1 2 fne12 ^ k) →
          ∃ c' s' k', w * x = wOfUnit c' s' * ug 1 2 fne12 ^ k') ∧
        (∀ x, (∃ c s k, x = wOfUnit c s * ug 1 2 fne12 ^ k) →
          ∃ c' s' k', w⁻¹ * x = wOfUnit c' s' * ug 1 2 fne12 ^ k'))
      (fun y hy => ?_)
      ⟨fun x hx => by simpa using hx, fun x hx => by simpa using hx⟩
      (fun y1 y2 _ _ ih1 ih2 =>
        ⟨fun x hx => by rw [mul_assoc]; exact ih1.1 _ (ih2.1 x hx),
         fun x hx => by rw [mul_inv_rev, mul_assoc]; exact ih2.2 _ (ih1.2 x hx)⟩)
      (fun y _ ih => ⟨by simpa using ih.2, by simpa using ih.1⟩) hw
    rcases hy with rfl | rfl | rfl
    · exact ⟨hgen 0 1 (by decide) (Or.inl ⟨rfl, rfl⟩), hgen_inv 0 1 (by decide) (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨hgen 0 2 (by decide) (Or.inr (Or.inl ⟨rfl, rfl⟩)), hgen_inv 0 2 (by decide) (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    · exact ⟨hgen 1 2 (by decide) (Or.inr (Or.inr ⟨rfl, rfl⟩)), hgen_inv 1 2 (by decide) (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
  obtain ⟨c, s, k, hk⟩ := (hW_mem w hw).1 1 ⟨0, false, 0, by simp [wOfUnit]⟩
  exact ⟨c, s, k, by simpa using hk⟩

lemma Wsub_mem_Q0_of_fix_e0 {w : SL3Pres} (hw : w ∈ Wsub) (hfix : act3 (pi3 w) e0 = e0) :
    w ∈ Q0 := by
  obtain ⟨c, s, k, rfl⟩ := Wsub_decomp hw
  have hu12_fix : act3 (pi3 (ug 1 2 fne12 ^ k)) e0 = e0 := by
    clear hw hfix
    induction k with
    | zero => simp
    | succ n ih =>
      have h1 : act3 (uMat 1 2 (by decide)) e0 = e0 := by
        ext r; fin_cases r <;> simp [act3_uMat, sigPerm, e0]
      rw [pow_succ, map_mul, act3_mul, pi3_ug, h1]
      exact ih
  rw [map_mul, act3_mul, hu12_fix] at hfix
  have hc : c = 0 ∧ s = false := by
    have h0 := congrFun hfix 0; have h1 := congrFun hfix 1; have h2 := congrFun hfix 2
    rw [act3_wOfUnit] at h0 h1 h2
    fin_cases c <;> cases s <;> simp [e0] at h0 h1 h2 ⊢
  rw [hc.1, hc.2, show wOfUnit 0 false = 1 from rfl, one_mul]
  exact pow_mem ug_12_mem_Q0 k

/-- Two nonzero-sum steps exist for any primitive vector of norm `> 1`. -/
lemma exists_dec_step {v : Vec3} (hv : 1 < vnorm v) (hp : isPrim v) :
    ∃ (i j : Fin 3) (h : i ≠ j) (ε : ℤ),
      (ε = 1 ∨ ε = -1) ∧
      (v i).natAbs ≥ (v j).natAbs ∧ (v j).natAbs > 0 ∧
      vnorm (act3 (E i j h ε) v) < vnorm v := by
  have htwo : (v 0 ≠ 0 ∧ v 1 ≠ 0) ∨ (v 0 ≠ 0 ∧ v 2 ≠ 0) ∨ (v 1 ≠ 0 ∧ v 2 ≠ 0) := by
    by_contra h
    push Not at h
    obtain ⟨c, hc⟩ := hp
    by_cases h0 : v 0 = 0
    · by_cases h1 : v 1 = 0
      · have hdvd : v 2 ∣ 1 := ⟨c 2, by rw [h0, h1] at hc; linarith⟩
        have hd : (v 2).natAbs = 1 :=
          (Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd)).elim (fun h => by simp [h]) (fun h => by simp [h])
        unfold vnorm at hv; rw [h0, h1] at hv; simp [hd] at hv
      · have h2 := h.2.2 h1
        have hdvd : v 1 ∣ 1 := ⟨c 1, by rw [h0, h2] at hc; linarith⟩
        have hd : (v 1).natAbs = 1 :=
          (Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd)).elim (fun h => by simp [h]) (fun h => by simp [h])
        unfold vnorm at hv; rw [h0, h2] at hv; simp [hd] at hv
    · have h1 := h.1 h0; have h2 := h.2.1 h0
      have hdvd : v 0 ∣ 1 := ⟨c 0, by rw [h1, h2] at hc; linarith⟩
      have hd : (v 0).natAbs = 1 :=
        (Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd)).elim (fun h => by simp [h]) (fun h => by simp [h])
      unfold vnorm at hv; rw [h1, h2] at hv; simp [hd] at hv
  have hmk : ∀ (i j : Fin 3) (h : i ≠ j), (v i).natAbs ≥ (v j).natAbs → (v j).natAbs > 0 →
      ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ vnorm (act3 (E i j h ε) v) < vnorm v := by
    intro i j h hge hpos
    by_cases hs : (v i > 0 ∧ v j > 0) ∨ (v i < 0 ∧ v j < 0)
    · refine ⟨-1, Or.inr rfl, ?_⟩
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl h |
        (simp [vnorm, act3_E] at hge hpos hs ⊢; omega)
    · refine ⟨1, Or.inl rfl, ?_⟩
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl h |
        (simp [vnorm, act3_E] at hge hpos hs ⊢; omega)
  rcases htwo with ⟨h0, h1⟩ | ⟨h0, h2⟩ | ⟨h1, h2⟩
  · by_cases hle : (v 0).natAbs ≥ (v 1).natAbs
    · obtain ⟨ε, hε, hlt⟩ := hmk 0 1 (by decide) hle (Int.natAbs_pos.mpr h1)
      exact ⟨0, 1, by decide, ε, hε, hle, Int.natAbs_pos.mpr h1, hlt⟩
    · obtain ⟨ε, hε, hlt⟩ := hmk 1 0 (by decide) (by omega) (Int.natAbs_pos.mpr h0)
      exact ⟨1, 0, by decide, ε, hε, by omega, Int.natAbs_pos.mpr h0, hlt⟩
  · by_cases hle : (v 0).natAbs ≥ (v 2).natAbs
    · obtain ⟨ε, hε, hlt⟩ := hmk 0 2 (by decide) hle (Int.natAbs_pos.mpr h2)
      exact ⟨0, 2, by decide, ε, hε, hle, Int.natAbs_pos.mpr h2, hlt⟩
    · obtain ⟨ε, hε, hlt⟩ := hmk 2 0 (by decide) (by omega) (Int.natAbs_pos.mpr h0)
      exact ⟨2, 0, by decide, ε, hε, by omega, Int.natAbs_pos.mpr h0, hlt⟩
  · by_cases hle : (v 1).natAbs ≥ (v 2).natAbs
    · obtain ⟨ε, hε, hlt⟩ := hmk 1 2 (by decide) hle (Int.natAbs_pos.mpr h2)
      exact ⟨1, 2, by decide, ε, hε, hle, Int.natAbs_pos.mpr h2, hlt⟩
    · obtain ⟨ε, hε, hlt⟩ := hmk 2 1 (by decide) (by omega) (Int.natAbs_pos.mpr h1)
      exact ⟨2, 1, by decide, ε, hε, by omega, Int.natAbs_pos.mpr h1, hlt⟩

noncomputable def wOfNorm1 (v : Vec3) : SL3Pres :=
  if (v 0).natAbs = 1 then wOfUnit 0 (decide (v 0 < 0))
  else if (v 1).natAbs = 1 then wOfUnit 1 (decide (v 1 < 0))
  else wOfUnit 2 (decide (v 2 < 0))

lemma act3_wOfNorm1 {v : Vec3} (hn : vnorm v = 1) :
    act3 (pi3 (wOfNorm1 v)) e0 = v := by
  ext r; unfold wOfNorm1
  split_ifs with h0 h1
  · have hz : v 1 = 0 ∧ v 2 = 0 := by unfold vnorm at hn; omega
    rw [act3_wOfUnit]; fin_cases r <;> (simp [hz.1, hz.2]; try omega)
  · have hz : v 0 = 0 ∧ v 2 = 0 := by unfold vnorm at hn; omega
    rw [act3_wOfUnit]; fin_cases r <;> (simp [hz.1, hz.2]; try omega)
  · have hz : v 0 = 0 ∧ v 1 = 0 ∧ (v 2).natAbs = 1 := by unfold vnorm at hn; omega
    rw [act3_wOfUnit]; fin_cases r <;> (simp [hz.1, hz.2.1]; try omega)

lemma wOfNorm1_mem_Wsub (v : Vec3) : wOfNorm1 v ∈ Wsub := by
  unfold wOfNorm1; split_ifs <;> exact wOfUnit_mem_Wsub _ _

lemma wOfNorm1_conj_Q0 {v : Vec3} (hn : vnorm v = 1) {a b : Fin 3} (hab : a ≠ b)
    (hvb : v b = 0) (δ : ℤ) :
    (wOfNorm1 v)⁻¹ * xg a b hab ^ δ * wOfNorm1 v ∈ Q0 := by
  unfold wOfNorm1
  split_ifs with h0 h1
  · exact wOfUnit_conj_Q0 _ (by intro h; subst h; simp [hvb] at h0) hab δ
  · exact wOfUnit_conj_Q0 _ (by intro h; subst h; simp [hvb] at h1) hab δ
  · have h2 : (v 2).natAbs = 1 := by unfold vnorm at hn; omega
    exact wOfUnit_conj_Q0 _ (by intro h; subst h; simp [hvb] at h2) hab δ

open scoped Classical in
/-- Chosen section `qVec : Vec3 → SL3Pres` defined by strong recursion on `vnorm v`. -/
noncomputable def qVec (v : Vec3) : SL3Pres :=
  if h : 1 < vnorm v ∧ isPrim v then
    let i := Classical.choose (exists_dec_step h.1 h.2)
    let j := Classical.choose (Classical.choose_spec (exists_dec_step h.1 h.2))
    let hij := Classical.choose (Classical.choose_spec (Classical.choose_spec (exists_dec_step h.1 h.2)))
    let ε := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (exists_dec_step h.1 h.2))))
    xg i j hij ^ (-ε) * qVec (act3 (E i j hij ε) v)
  else
    wOfNorm1 v
termination_by vnorm v
decreasing_by
  exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (exists_dec_step h.1 h.2))))).2.2.2

lemma qVec_of_norm1 {v : Vec3} (hn : vnorm v = 1) : qVec v = wOfNorm1 v := by
  rw [qVec]; simp [hn]

lemma qVec_of_gt1 {v : Vec3} (hv : 1 < vnorm v) (hp : isPrim v) :
    ∃ (i j : Fin 3) (h : i ≠ j) (ε : ℤ),
      (ε = 1 ∨ ε = -1) ∧
      (v i).natAbs ≥ (v j).natAbs ∧ (v j).natAbs > 0 ∧
      vnorm (act3 (E i j h ε) v) < vnorm v ∧
      qVec v = xg i j h ^ (-ε) * qVec (act3 (E i j h ε) v) := by
  have h : 1 < vnorm v ∧ isPrim v := ⟨hv, hp⟩
  have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (exists_dec_step h.1 h.2))))
  refine ⟨_, _, _, _, hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2, ?_⟩
  rw [qVec]; simp [h]

lemma act3_qVec {v : Vec3} (hp : isPrim v) : act3 (pi3 (qVec v)) e0 = v := by
  induction hn : vnorm v using Nat.strong_induction_on generalizing v with
  | h n ih =>
    by_cases h1 : 1 < vnorm v
    · obtain ⟨i, j, hij, ε, _, _, _, hlt, hq⟩ := qVec_of_gt1 h1 hp
      rw [hq, map_mul, map_zpow, pi3_xg, E_zpow, act3_mul,
        ih _ (hn ▸ hlt) (isPrim_act3 hp _) rfl, ← act3_mul, ← E_add]
      simp
    · have hpos := vnorm_pos_of_isPrim hp
      have heq : vnorm v = 1 := by omega
      rw [qVec_of_norm1 heq]
      exact act3_wOfNorm1 heq

/-! ### Part 5f: `coset_rel`, `H_fix`, `H_dec`, `H_W`, `H_E`, and `pi3_injective` -/

def SameCoset (x y : SL3Pres) : Prop := x⁻¹ * y ∈ Q0

lemma SameCoset.refl (x : SL3Pres) : SameCoset x x := by simp [SameCoset]
lemma SameCoset.symm {x y : SL3Pres} (h : SameCoset x y) : SameCoset y x := by
  simpa [SameCoset, mul_inv_rev] using inv_mem h
lemma SameCoset.trans {x y z : SL3Pres} (h1 : SameCoset x y) (h2 : SameCoset y z) :
    SameCoset x z := by
  simpa [SameCoset, mul_assoc] using mul_mem h1 h2
lemma SameCoset.mul_left (g : SL3Pres) {x y : SL3Pres} (h : SameCoset x y) :
    SameCoset (g * x) (g * y) := by
  simpa [SameCoset, mul_assoc] using h

lemma SameCoset_step_inv {g : SL3Pres} {v : Vec3}
    (h : SameCoset (g * qVec v) (qVec (act3 (pi3 g) v))) :
    SameCoset (g⁻¹ * qVec (act3 (pi3 g) v)) (qVec v) := by
  have h1 := SameCoset.mul_left g⁻¹ h.symm
  simpa [mul_assoc] using h1

lemma SameCoset_xg_inv {a b : Fin 3} (hab : a ≠ b) (ε : ℤ) {v : Vec3}
    (h : SameCoset (xg a b hab ^ ε * qVec v) (qVec (act3 (E a b hab ε) v))) :
    SameCoset (xg a b hab ^ (-ε) * qVec (act3 (E a b hab ε) v)) (qVec v) := by
  have hpi : pi3 (xg a b hab ^ ε) = E a b hab ε := by rw [map_zpow, pi3_xg, E_zpow]
  have h1 : SameCoset (xg a b hab ^ ε * qVec v) (qVec (act3 (pi3 (xg a b hab ^ ε)) v)) := by
    rw [hpi]; exact h
  have h2 := SameCoset_step_inv h1
  rw [hpi, ← zpow_neg] at h2
  exact h2

/-- `H_fix`: if `v b = 0`, then `x_{ab}^δ * qVec v` lies in `qVec v * Q0`. -/
lemma H_fix : ∀ (n : ℕ) {v : Vec3}, vnorm v ≤ n → isPrim v →
    ∀ (a b : Fin 3) (hab : a ≠ b) (δ : ℤ), (δ = 1 ∨ δ = -1) → v b = 0 →
      SameCoset (xg a b hab ^ δ * qVec v) (qVec v) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro v hvn hp a b hab δ hδ hvb
    by_cases hgt : 1 < vnorm v
    · obtain ⟨i, j, hij, ε, hε, hge, hpos, hlt, hq⟩ := qVec_of_gt1 hgt hp
      set v' := act3 (E i j hij ε) v
      have hv'_norm : vnorm v' < n := by omega
      have hv'_prim : isPrim v' := isPrim_act3 hp _
      have hv'_b : v' b = 0 := by
        have hbi : b ≠ i := by intro h; subst h; rw [hvb] at hge; simp at hge; omega
        simp [v', act3_E, hbi, hvb]
      have hbj : b ≠ j := by intro h; subst h; simp [hvb] at hpos
      rw [hq]
      suffices hconj : SameCoset ((xg i j hij ^ ε * xg a b hab ^ δ * xg i j hij ^ (-ε)) * qVec v') (qVec v') by
        have := SameCoset.mul_left (xg i j hij ^ (-ε)) hconj
        simpa [mul_assoc, ← _root_.zpow_add] using this
      by_cases haj : a = j
      · subst haj
        have hbi : b ≠ i := by intro h; subst h; rw [hvb] at hge; simp at hge; omega
        have hik : i ≠ b := hbi.symm
        have hcomm_eq : xg i a hij ^ ε * xg a b hab ^ δ * xg i a hij ^ (-ε) =
            xg i b hik ^ (ε * δ) * xg a b hab ^ δ := by
          have hc := xg_zpow_comm_chain i a b hij hab hik ε δ
          calc xg i a hij ^ ε * xg a b hab ^ δ * xg i a hij ^ (-ε)
              = (xg i a hij ^ ε * xg a b hab ^ δ * (xg i a hij ^ ε)⁻¹ * (xg a b hab ^ δ)⁻¹) *
                xg a b hab ^ δ := by rw [zpow_neg]; group
            _ = _ := by rw [hc]
        rw [hcomm_eq]
        have h1 : SameCoset (xg a b hab ^ δ * qVec v') (qVec v') :=
          ih _ hv'_norm le_rfl hv'_prim a b hab δ hδ hv'_b
        have h2 : SameCoset (xg i b hik ^ (ε * δ) * qVec v') (qVec v') :=
          ih _ hv'_norm le_rfl hv'_prim i b hik (ε * δ) (by rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;> simp) hv'_b
        rw [mul_assoc]
        exact (SameCoset.mul_left (xg i b hik ^ (ε * δ)) h1).trans h2
      · have hbi : b ≠ i := by intro h; subst h; rw [hvb] at hge; simp at hge; omega
        have hcomm_eq : xg i j hij ^ ε * xg a b hab ^ δ * xg i j hij ^ (-ε) = xg a b hab ^ δ := by
          rw [xg_zpow_comm_disjoint i j a b hij hab hbi.symm (Ne.symm haj) ε δ,
            mul_assoc, ← _root_.zpow_add]; simp
        rw [hcomm_eq]
        exact ih _ hv'_norm le_rfl hv'_prim a b hab δ hδ hv'_b
    · have heq : vnorm v = 1 := by have := vnorm_pos_of_isPrim hp; omega
      rw [qVec_of_norm1 heq]
      show (xg a b hab ^ δ * wOfNorm1 v)⁻¹ * wOfNorm1 v ∈ Q0
      have hmem := wOfNorm1_conj_Q0 heq hab hvb (-δ)
      simpa [mul_inv_rev, zpow_neg, mul_assoc] using hmem

lemma vnorm_act3_E (p q : Fin 3) (hpq : p ≠ q) (t : ℤ) (u : Vec3) :
    vnorm (act3 (E p q hpq t) u) + (u p).natAbs = vnorm u + (u p + t * u q).natAbs := by
  simp only [vnorm, act3_E]
  match p, q with
  | 0, 0 | 1, 1 | 2, 2 => exact absurd rfl hpq
  | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 =>
    simp only [Fin.reduceEq, ↓reduceIte]; omega

private lemma int_dec_char {x y s : ℤ} (hs : s = 1 ∨ s = -1)
    (hge : x.natAbs ≥ y.natAbs) (hpos : y.natAbs > 0)
    (hlt : (x + s * y).natAbs < x.natAbs) :
    (x + s * y).natAbs = x.natAbs - y.natAbs ∧
    (s * y > 0 ∧ x < 0 ∨ s * y < 0 ∧ x > 0) := by
  rcases hs with rfl | rfl <;> omega

private lemma int_dec_unique {x y ε δ : ℤ} (hε : ε = 1 ∨ ε = -1) (hδ : δ = 1 ∨ δ = -1)
    (_hpos : y.natAbs > 0)
    (h1 : (x + ε * y).natAbs < x.natAbs) (h2 : (x + δ * y).natAbs < x.natAbs) :
    δ = ε := by
  rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;> omega

private lemma int_sign_same_first_aux {x y z ε δ : ℤ} (hε : ε = 1 ∨ ε = -1) (hδ : δ = 1 ∨ δ = -1)
    (s1 : (ε * z > 0 ∧ x < 0) ∨ (ε * z < 0 ∧ x > 0))
    (s2 : (δ * y > 0 ∧ x < 0) ∨ (δ * y < 0 ∧ x > 0)) :
    (-(ε * δ) * z > 0 ∧ y < 0) ∨ (-(ε * δ) * z < 0 ∧ y > 0) := by
  rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;> omega

private lemma int_sign_opp_aux {x y z ε δ : ℤ} (hε : ε = 1 ∨ ε = -1) (hδ : δ = 1 ∨ δ = -1)
    (s1 : (ε * z > 0 ∧ y < 0) ∨ (ε * z < 0 ∧ y > 0))
    (s2 : (δ * y > 0 ∧ x < 0) ∨ (δ * y < 0 ∧ x > 0)) :
    (-(ε * δ) * z > 0 ∧ x < 0) ∨ (-(ε * δ) * z < 0 ∧ x > 0) := by
  rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;> omega

private lemma int_c5_sign_or_zero {x y z ε δ : ℤ} (hε : ε = 1 ∨ ε = -1) (hδ : δ = 1 ∨ δ = -1)
    (hzy : z.natAbs ≤ y.natAbs)
    (s1 : (ε * z > 0 ∧ y < 0) ∨ (ε * z < 0 ∧ y > 0))
    (s2 : (δ * y > 0 ∧ x < 0) ∨ (δ * y < 0 ∧ x > 0)) :
    y + ε * z = 0 ∨ (δ * (y + ε * z) > 0 ∧ x < 0) ∨ (δ * (y + ε * z) < 0 ∧ x > 0) := by
  rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;> omega

private lemma int_c5_sign_ne {x y z ε δ : ℤ} (hε : ε = 1 ∨ ε = -1) (hδ : δ = 1 ∨ δ = -1)
    (hzy : z.natAbs ≤ y.natAbs) (hne : y + ε * z ≠ 0)
    (s1 : (ε * z > 0 ∧ y < 0) ∨ (ε * z < 0 ∧ y > 0))
    (s2 : (δ * y > 0 ∧ x < 0) ∨ (δ * y < 0 ∧ x > 0)) :
    (δ * (y + ε * z) > 0 ∧ x < 0) ∨ (δ * (y + ε * z) < 0 ∧ x > 0) := by
  rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;> omega

private lemma int_c5_1a_abs {x y z ε δ : ℤ} (hε : ε = 1 ∨ ε = -1) (hδ : δ = 1 ∨ δ = -1)
    (_hzy : z.natAbs ≤ y.natAbs) (hyx : y.natAbs ≤ x.natAbs)
    (s1 : (ε * z > 0 ∧ y < 0) ∨ (ε * z < 0 ∧ y > 0))
    (s2 : (δ * y > 0 ∧ x < 0) ∨ (δ * y < 0 ∧ x > 0)) :
    (x + δ * (y + ε * z)).natAbs = x.natAbs - y.natAbs + z.natAbs := by
  rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;> omega

/-- Helper: sign relation when `E i j ε` strictly decreases `vnorm v` with `|v i| ≥ |v j| > 0`. -/
lemma dec_step_char {v : Vec3} {i j : Fin 3} (hij : i ≠ j) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hge : (v i).natAbs ≥ (v j).natAbs) (hpos : (v j).natAbs > 0)
    (hlt : vnorm (act3 (E i j hij ε) v) < vnorm v) :
    (v i + ε * v j).natAbs = (v i).natAbs - (v j).natAbs ∧
    vnorm (act3 (E i j hij ε) v) = vnorm v - (v j).natAbs ∧
    (ε * v j > 0 ∧ v i < 0 ∨ ε * v j < 0 ∧ v i > 0) := by
  have h1 := vnorm_act3_E i j hij ε v
  have hlt' : (v i + ε * v j).natAbs < (v i).natAbs := by omega
  obtain ⟨ha, hs⟩ := int_dec_char hε hge hpos hlt'
  exact ⟨ha, by omega, hs⟩

lemma dec_step_unique_sign {v : Vec3} {i j : Fin 3} (hij : i ≠ j) {ε δ : ℤ}
    (hε : ε = 1 ∨ ε = -1) (hδ : δ = 1 ∨ δ = -1)
    (hpos : (v j).natAbs > 0)
    (hlt1 : vnorm (act3 (E i j hij ε) v) < vnorm v)
    (hlt2 : vnorm (act3 (E i j hij δ) v) < vnorm v) :
    δ = ε := by
  have h1 := vnorm_act3_E i j hij ε v
  have h2 := vnorm_act3_E i j hij δ v
  exact int_dec_unique (x := v i) (y := v j) hε hδ hpos (by omega) (by omega)

lemma H_fix_of_any {v : Vec3} (hp : isPrim v) {a b : Fin 3} (hab : a ≠ b)
    {δ : ℤ} (hδ : δ = 1 ∨ δ = -1) (hvb : v b = 0) :
    SameCoset (xg a b hab ^ δ * qVec v) (qVec v) :=
  H_fix (vnorm v) le_rfl hp a b hab δ hδ hvb

private lemma abs_add_signed_eq {x y s : ℤ} (hs1 : s = 1 ∨ s = -1) (hge : x.natAbs ≥ y.natAbs)
    (hs : (s * y > 0 ∧ x < 0) ∨ (s * y < 0 ∧ x > 0)) :
    (x + s * y).natAbs = x.natAbs - y.natAbs := by
  rcases hs1 with rfl | rfl <;> rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

lemma act3_E_comm_disjoint (p q r s : Fin 3) (hpq : p ≠ q) (hrs : r ≠ s)
    (hps : p ≠ s) (hqr : q ≠ r) (a b : ℤ) (u : Vec3) :
    act3 (E p q hpq a) (act3 (E r s hrs b) u) = act3 (E r s hrs b) (act3 (E p q hpq a) u) := by
  have h1 : E p q hpq a * E r s hrs b = E r s hrs b * E p q hpq a := by
    have := xg_zpow_comm_disjoint p q r s hpq hrs hps hqr a b
    have hpi := congrArg pi3 this
    simpa [map_mul, map_zpow, pi3_xg, E_zpow] using hpi
  rw [← act3_mul, h1, act3_mul]

lemma act3_E_comm_chain (p q r : Fin 3) (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r)
    (a b : ℤ) (u : Vec3) :
    act3 (E p q hpq a) (act3 (E q r hqr b) u) =
      act3 (E p r hpr (a * b)) (act3 (E q r hqr b) (act3 (E p q hpq a) u)) := by
  have h1 : E p q hpq a * E q r hqr b = E p r hpr (a * b) * (E q r hqr b * E p q hpq a) := by
    have hc := xg_zpow_comm_chain p q r hpq hqr hpr a b
    have hpi := congrArg pi3 hc
    simp only [map_mul, map_inv, map_zpow, pi3_xg, E_zpow] at hpi
    calc E p q hpq a * E q r hqr b
        = (E p q hpq a * E q r hqr b * (E p q hpq a)⁻¹ * (E q r hqr b)⁻¹) *
          (E q r hqr b * E p q hpq a) := by group
      _ = _ := by rw [hpi]
  rw [← act3_mul, h1, act3_mul, act3_mul]

/-- Helper: inductive hypothesis for strictly decreasing elementary steps below norm `N`. -/
private abbrev DecLT (N : ℕ) : Prop :=
  ∀ {u : Vec3}, vnorm u < N → isPrim u →
    ∀ (p q : Fin 3) (hpq : p ≠ q) (η : ℤ), (η = 1 ∨ η = -1) →
      (u p).natAbs ≥ (u q).natAbs → (u q).natAbs > 0 →
      vnorm (act3 (E p q hpq η) u) < vnorm u →
      SameCoset (xg p q hpq ^ η * qVec u) (qVec (act3 (E p q hpq η) u))

private abbrev WLT (N : ℕ) : Prop :=
  ∀ {u : Vec3}, vnorm u < N → isPrim u →
    ∀ (p q : Fin 3) (hpq : p ≠ q),
      SameCoset (ug p q hpq * qVec u) (qVec (act3 (uMat p q hpq) u))

private lemma DecLT_inv {N : ℕ} (hstep_dec : DecLT N) {u : Vec3} (hu : vnorm u < N)
    (hpu : isPrim u) (p q : Fin 3) (hpq : p ≠ q) (η : ℤ) (hη : η = 1 ∨ η = -1)
    (hge : (u p).natAbs ≥ (u q).natAbs) (hpos : (u q).natAbs > 0)
    (hlt : vnorm (act3 (E p q hpq η) u) < vnorm u) :
    SameCoset (xg p q hpq ^ (-η) * qVec (act3 (E p q hpq η) u)) (qVec u) :=
  SameCoset_xg_inv hpq η (hstep_dec hu hpu p q hpq η hη hge hpos hlt)

private lemma H_case3a {N : ℕ} (hstep_dec : DecLT N)
    {v : Vec3} (hvn : vnorm v ≤ N) (hp : isPrim v)
    {i j b : Fin 3} (hij : i ≠ j) (hab : i ≠ b) (hbj : ¬b = j)
    {ε δ : ℤ} (hε : ε = 1 ∨ ε = -1) (hδ : δ = 1 ∨ δ = -1)
    (hge_ij : (v i).natAbs ≥ (v j).natAbs) (hpos_j : (v j).natAbs > 0)
    (hge_ab : (v i).natAbs ≥ (v b).natAbs) (hpos_b : (v b).natAbs > 0)
    (hlt_ij : vnorm (act3 (E i j hij ε) v) < vnorm v)
    (hlt_ab : vnorm (act3 (E i b hab δ) v) < vnorm v)
    (hq : qVec v = xg i j hij ^ (-ε) * qVec (act3 (E i j hij ε) v))
    (hkj_le : (v b).natAbs ≥ (v j).natAbs) :
    SameCoset (xg i b hab ^ δ * qVec v) (qVec (act3 (E i b hab δ) v)) := by
  have hstep_dec_inv := @DecLT_inv N hstep_dec
  set v' := act3 (E i j hij ε) v
  set v'' := act3 (E i b hab δ) v
  have hv'_norm : vnorm v' < N := Nat.lt_of_lt_of_le hlt_ij hvn
  have hv''_norm : vnorm v'' < N := Nat.lt_of_lt_of_le hlt_ab hvn
  have hv'_prim : isPrim v' := isPrim_act3 hp _
  have hv''_prim : isPrim v'' := isPrim_act3 hp _
  have hchar_ij := dec_step_char hij hε hge_ij hpos_j hlt_ij
  have hchar_ab := dec_step_char hab hδ hge_ab hpos_b hlt_ab
  have hkj : b ≠ j := hbj
  let γ : ℤ := -(ε * δ)
  have hγ : γ = 1 ∨ γ = -1 := by rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;> simp [γ]
  have hsign_opp : (γ * v j > 0 ∧ v b < 0) ∨ (γ * v j < 0 ∧ v b > 0) :=
    int_sign_same_first_aux hε hδ hchar_ij.2.2 hchar_ab.2.2
  rw [hq, ← mul_assoc]
  have hrel : xg i b hab ^ δ * xg i j hij ^ (-ε) =
      xg b j hkj ^ (-γ) * xg i b hab ^ δ * xg b j hkj ^ γ := by
    have hc := xg_zpow_comm_chain i b j hab hkj hij δ (-γ)
    have hprod : δ * (-γ) = ε := by rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;> simp [γ]
    rw [hprod] at hc
    have hc' : xg i b hab ^ δ * xg b j hkj ^ (-γ) =
        xg i j hij ^ ε * xg b j hkj ^ (-γ) * xg i b hab ^ δ := by
      calc xg i b hab ^ δ * xg b j hkj ^ (-γ)
          = (xg i b hab ^ δ * xg b j hkj ^ (-γ) * (xg i b hab ^ δ)⁻¹ * (xg b j hkj ^ (-γ))⁻¹) *
            (xg b j hkj ^ (-γ) * xg i b hab ^ δ) := by group
        _ = _ := by rw [hc]; group
    have hcomm := xg_zpow_comm_disjoint i j i b hij hab hab hij.symm (-ε) δ
    calc xg i b hab ^ δ * xg i j hij ^ (-ε)
        = xg i j hij ^ (-ε) * xg i b hab ^ δ := hcomm.symm
      _ = xg i j hij ^ (-ε) * (xg i b hab ^ δ * xg b j hkj ^ (-γ)) * xg b j hkj ^ γ := by
            rw [mul_assoc, mul_assoc, ← _root_.zpow_add, neg_add_cancel, zpow_zero, mul_one]
      _ = xg i j hij ^ (-ε) * (xg i j hij ^ ε * xg b j hkj ^ (-γ) * xg i b hab ^ δ) * xg b j hkj ^ γ := by
            rw [hc']
      _ = xg b j hkj ^ (-γ) * xg i b hab ^ δ * xg b j hkj ^ γ := by
            rw [show xg i j hij ^ (-ε) * (xg i j hij ^ ε * xg b j hkj ^ (-γ) * xg i b hab ^ δ) =
              (xg i j hij ^ (-ε) * xg i j hij ^ ε) * xg b j hkj ^ (-γ) * xg i b hab ^ δ by group,
              ← _root_.zpow_add, neg_add_cancel, zpow_zero, one_mul]
  rw [hrel]
  set v1 := act3 (E b j hkj γ) v'
  have hvb' : v' b = v b := by simp [v', act3_E, hab.symm]
  have hvj' : v' j = v j := by simp [v', act3_E, hij.symm]
  have hvb_γ : (v b + γ * v j).natAbs = (v b).natAbs - (v j).natAbs :=
    abs_add_signed_eq hγ hkj_le hsign_opp
  have hlt1 : vnorm v1 < vnorm v' := by
    have h1 := vnorm_act3_E b j hkj γ v'
    change vnorm v1 + (v' b).natAbs = vnorm v' + (v' b + γ * v' j).natAbs at h1
    rw [hvb', hvj', hvb_γ] at h1; omega
  have hv1_norm : vnorm v1 < N := lt_trans hlt1 hv'_norm
  have hv1_prim : isPrim v1 := isPrim_act3 hv'_prim _
  have hstep1 : SameCoset (xg b j hkj ^ γ * qVec v') (qVec v1) :=
    hstep_dec hv'_norm hv'_prim b j hkj γ hγ (by rw [hvb', hvj']; exact hkj_le)
      (by rw [hvj']; exact hpos_j) hlt1
  set v2 := act3 (E i b hab δ) v1
  have hv2_eq : v2 = act3 (E b j hkj γ) v'' := by
    ext r
    have hv1_i : v1 i = v i + ε * v j := by simp [v1, v', act3_E, hab]
    have hv1_b : v1 b = v b + γ * v j := by simp [v1, act3_E, hvb', hvj']
    have hdg : δ * γ = -ε := by rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;> simp [γ]
    by_cases hri : r = i
    · subst r; simp only [v2, v'', act3_E, ↓reduceIte, hab, hv1_i, hv1_b]
      linear_combination v j * hdg
    · by_cases hrb : r = b
      · subst r; simp only [v2, v'', act3_E, hri, ↓reduceIte, hv1_b, hij.symm]
      · simp [v2, v1, v', v'', act3_E, hri, hrb]
  have hstep2 : SameCoset (xg i b hab ^ δ * qVec v1) (qVec v2) := by
    by_cases hv1_b0 : v1 b = 0
    · have hv2_eq1 : v2 = v1 := by ext r; rw [show v2 = act3 (E i b hab δ) v1 from rfl, act3_E]; by_cases h : r = i <;> simp [h, hv1_b0]
      rw [hv2_eq1]; exact H_fix_of_any hv1_prim hab hδ hv1_b0
    · have hv1_i : v1 i = v i + ε * v j := by simp [v1, v', act3_E, hab]
      have hv1_b : v1 b = v b + γ * v j := by simp [v1, act3_E, hvb', hvj']
      have hdg : δ * γ = -ε := by rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;> simp [γ]
      have hv2_i : v1 i + δ * v1 b = v i + δ * v b := by
        rw [hv1_i, hv1_b]; linear_combination v j * hdg
      have h1 := vnorm_act3_E i b hab δ v1
      change vnorm v2 + (v1 i).natAbs = vnorm v1 + (v1 i + δ * v1 b).natAbs at h1
      have hv1_b_pos : (v b).natAbs - (v j).natAbs > 0 := by
        have := Int.natAbs_pos.mpr hv1_b0; rwa [hv1_b, hvb_γ] at this
      rw [hv2_i, hchar_ab.1, hv1_i, hchar_ij.1] at h1
      refine hstep_dec hv1_norm hv1_prim i b hab δ hδ
        (by rw [hv1_i, hv1_b, hchar_ij.1, hvb_γ]; omega) (Int.natAbs_pos.mpr hv1_b0)
        (by change vnorm v2 < vnorm v1; omega)
  have hstep3 : SameCoset (xg b j hkj ^ (-γ) * qVec v2) (qVec v'') := by
    have hvb'' : v'' b = v b := by simp [v'', act3_E, hab.symm]
    have hvj'' : v'' j = v j := by simp [v'', act3_E, hij.symm]
    have h1 := vnorm_act3_E b j hkj γ v''
    rw [← hv2_eq] at h1
    rw [hvb'', hvj'', hvb_γ] at h1
    rw [hv2_eq]
    have hlt3 : vnorm v2 < vnorm v'' := by
      have h2 := vnorm_act3_E i b hab δ v1
      change vnorm v2 + (v1 i).natAbs = vnorm v1 + (v1 i + δ * v1 b).natAbs at h2
      have hv1_i : v1 i = v i + ε * v j := by simp [v1, v', act3_E, hab]
      have hv1_b : v1 b = v b + γ * v j := by simp [v1, act3_E, hvb', hvj']
      have hdg : δ * γ = -ε := by rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;> simp [γ]
      have hv2_i : v1 i + δ * v1 b = v i + δ * v b := by
        rw [hv1_i, hv1_b]; linear_combination v j * hdg
      rw [hv2_i, hchar_ab.1, hv1_i, hchar_ij.1] at h2
      omega
    exact hstep_dec_inv hv''_norm hv''_prim b j hkj γ hγ
      (by rw [hvb'', hvj'']; exact hkj_le) (by rw [hvj'']; exact hpos_j) (by rwa [← hv2_eq])
  rw [mul_assoc, mul_assoc]
  exact (SameCoset.mul_left _ (SameCoset.mul_left _ hstep1)).trans
    ((SameCoset.mul_left _ hstep2).trans hstep3)

private lemma H_case3b {N : ℕ} (hstep_dec : DecLT N)
    {v : Vec3} (hvn : vnorm v ≤ N) (hp : isPrim v)
    {i j b : Fin 3} (hij : i ≠ j) (hab : i ≠ b) (hbj : ¬b = j)
    {ε δ : ℤ} (hε : ε = 1 ∨ ε = -1) (hδ : δ = 1 ∨ δ = -1)
    (hge_ij : (v i).natAbs ≥ (v j).natAbs) (hpos_j : (v j).natAbs > 0)
    (hge_ab : (v i).natAbs ≥ (v b).natAbs) (hpos_b : (v b).natAbs > 0)
    (hlt_ij : vnorm (act3 (E i j hij ε) v) < vnorm v)
    (hlt_ab : vnorm (act3 (E i b hab δ) v) < vnorm v)
    (hq : qVec v = xg i j hij ^ (-ε) * qVec (act3 (E i j hij ε) v))
    (hnot_le : ¬ (v b).natAbs ≥ (v j).natAbs) :
    SameCoset (xg i b hab ^ δ * qVec v) (qVec (act3 (E i b hab δ) v)) := by
  have hstep_dec_inv := @DecLT_inv N hstep_dec
  set v' := act3 (E i j hij ε) v
  set v'' := act3 (E i b hab δ) v
  have hv'_norm : vnorm v' < N := Nat.lt_of_lt_of_le hlt_ij hvn
  have hv''_norm : vnorm v'' < N := Nat.lt_of_lt_of_le hlt_ab hvn
  have hv'_prim : isPrim v' := isPrim_act3 hp _
  have hv''_prim : isPrim v'' := isPrim_act3 hp _
  have hchar_ij := dec_step_char hij hε hge_ij hpos_j hlt_ij
  have hchar_ab := dec_step_char hab hδ hge_ab hpos_b hlt_ab
  have hjk : j ≠ b := Ne.symm hbj
  let γ : ℤ := -(ε * δ)
  have hγ : γ = 1 ∨ γ = -1 := by rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;> simp [γ]
  rw [hq, ← mul_assoc]
  have hjk_gt : (v j).natAbs > (v b).natAbs := by omega
  have hrel : xg i b hab ^ δ * xg i j hij ^ (-ε) =
      xg j b hjk ^ (-γ) * xg i j hij ^ (-ε) * xg j b hjk ^ γ := by
    have hc := xg_zpow_comm_chain i j b hij hjk hab (-ε) (-γ)
    have hprod : (-ε) * (-γ) = -δ := by rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;> simp [γ]
    rw [hprod] at hc
    have hc' : xg i j hij ^ (-ε) * xg j b hjk ^ (-γ) =
        xg i b hab ^ (-δ) * xg j b hjk ^ (-γ) * xg i j hij ^ (-ε) := by
      calc xg i j hij ^ (-ε) * xg j b hjk ^ (-γ)
          = (xg i j hij ^ (-ε) * xg j b hjk ^ (-γ) * (xg i j hij ^ (-ε))⁻¹ * (xg j b hjk ^ (-γ))⁻¹) *
            (xg j b hjk ^ (-γ) * xg i j hij ^ (-ε)) := by group
        _ = _ := by rw [hc]; group
    calc xg i b hab ^ δ * xg i j hij ^ (-ε)
        = xg i b hab ^ δ * (xg i j hij ^ (-ε) * xg j b hjk ^ (-γ)) * xg j b hjk ^ γ := by
            rw [mul_assoc, mul_assoc, ← _root_.zpow_add, neg_add_cancel, zpow_zero, mul_one]
      _ = xg i b hab ^ δ * (xg i b hab ^ (-δ) * xg j b hjk ^ (-γ) * xg i j hij ^ (-ε)) * xg j b hjk ^ γ := by
            rw [hc']
      _ = xg j b hjk ^ (-γ) * xg i j hij ^ (-ε) * xg j b hjk ^ γ := by
            rw [show xg i b hab ^ δ * (xg i b hab ^ (-δ) * xg j b hjk ^ (-γ) * xg i j hij ^ (-ε)) =
              (xg i b hab ^ δ * xg i b hab ^ (-δ)) * xg j b hjk ^ (-γ) * xg i j hij ^ (-ε) by group,
              ← _root_.zpow_add, add_neg_cancel, zpow_zero, one_mul]
  rw [hrel]
  set v1 := act3 (E j b hjk γ) v'
  have hvb' : v' b = v b := by simp [v', act3_E, hab.symm]
  have hvj' : v' j = v j := by simp [v', act3_E, hij.symm]
  have hvj_γ : (v j + γ * v b).natAbs = (v j).natAbs - (v b).natAbs :=
    abs_add_signed_eq hγ (Nat.le_of_lt hjk_gt)
      (by
        have h := int_sign_same_first_aux hδ hε hchar_ab.2.2 hchar_ij.2.2
        simpa only [γ, mul_comm δ ε] using h)
  have hlt1 : vnorm v1 < vnorm v' := by
    have h1 := vnorm_act3_E j b hjk γ v'
    change vnorm v1 + (v' j).natAbs = vnorm v' + (v' j + γ * v' b).natAbs at h1
    rw [hvb', hvj', hvj_γ] at h1; omega
  have hv1_norm : vnorm v1 < N := lt_trans hlt1 hv'_norm
  have hv1_prim : isPrim v1 := isPrim_act3 hv'_prim _
  have hstep1 : SameCoset (xg j b hjk ^ γ * qVec v') (qVec v1) :=
    hstep_dec hv'_norm hv'_prim j b hjk γ hγ
      (by rw [hvb', hvj']; exact Nat.le_of_lt hjk_gt) (by rw [hvb']; exact hpos_b) hlt1
  set v2 := act3 (E j b hjk γ) v''
  have hvb'' : v'' b = v b := by simp [v'', act3_E, hab.symm]
  have hvj'' : v'' j = v j := by simp [v'', act3_E, hij.symm]
  have hlt3 : vnorm v2 < vnorm v'' := by
    have h1 := vnorm_act3_E j b hjk γ v''
    change vnorm v2 + (v'' j).natAbs = vnorm v'' + (v'' j + γ * v'' b).natAbs at h1
    rw [hvb'', hvj'', hvj_γ] at h1; omega
  have hv2_norm : vnorm v2 < N := lt_trans hlt3 hv''_norm
  have hv2_prim : isPrim v2 := isPrim_act3 hv''_prim _
  have hv1_eq : v1 = act3 (E i j hij ε) v2 := by
    ext r
    have heg : ε * γ = -δ := by rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;> simp [γ]
    by_cases hri : r = i
    · subst r; simp only [v1, v2, v', v'', act3_E, ↓reduceIte, hij, hij.symm, hab.symm]
      rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;> simp [γ] <;> ring
    · by_cases hrj : r = j
      · subst r; simp [v1, v2, v', v'', act3_E, hri, hab.symm]
      · simp [v1, v2, v', v'', act3_E, hri, hrj]
  have hstep2 : SameCoset (xg i j hij ^ (-ε) * qVec v1) (qVec v2) := by
    have hv2_i : v2 i = v i + δ * v b := by simp [v2, v'', act3_E, hij]
    have hv2_j : v2 j = v j + γ * v b := by simp [v2, act3_E, hvb'', hvj'']
    have heg : ε * γ = -δ := by rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;> simp [γ]
    have hv1_i : v2 i + ε * v2 j = v i + ε * v j := by
      rw [hv2_i, hv2_j]; linear_combination v b * heg
    have h1 := vnorm_act3_E i j hij ε v2
    rw [← hv1_eq] at h1
    rw [hv1_i, hv2_i, hchar_ij.1, hchar_ab.1] at h1
    rw [hv1_eq]
    exact hstep_dec_inv hv2_norm hv2_prim i j hij ε hε
      (by rw [hv2_i, hv2_j, hchar_ab.1, hvj_γ]; omega) (by rw [hv2_j, hvj_γ]; omega)
      (by rw [← hv1_eq]; omega)
  have hstep3 : SameCoset (xg j b hjk ^ (-γ) * qVec v2) (qVec v'') :=
    hstep_dec_inv hv''_norm hv''_prim j b hjk γ hγ
      (by rw [hvb'', hvj'']; exact Nat.le_of_lt hjk_gt) (by rw [hvb'']; exact hpos_b) hlt3
  rw [mul_assoc, mul_assoc]
  exact (SameCoset.mul_left _ (SameCoset.mul_left _ hstep1)).trans
    ((SameCoset.mul_left _ hstep2).trans hstep3)

private lemma H_case2 {N : ℕ} (hstep_W : WLT N)
    {v : Vec3} (hvn : vnorm v ≤ N) (hp : isPrim v)
    {i j : Fin 3} (hij : i ≠ j)
    {ε δ : ℤ} (hε : ε = 1 ∨ ε = -1) (hδ : δ = 1 ∨ δ = -1)
    (hge_ij : (v i).natAbs ≥ (v j).natAbs) (hpos_j : (v j).natAbs > 0)
    (hge_ab : (v j).natAbs ≥ (v i).natAbs) (hpos_b : (v i).natAbs > 0)
    (hlt_ij : vnorm (act3 (E i j hij ε) v) < vnorm v)
    (hlt_ab : vnorm (act3 (E j i hij.symm δ) v) < vnorm v)
    (hq : qVec v = xg i j hij ^ (-ε) * qVec (act3 (E i j hij ε) v)) :
    SameCoset (xg j i hij.symm ^ δ * qVec v) (qVec (act3 (E j i hij.symm δ) v)) := by
  set v' := act3 (E i j hij ε) v
  set v'' := act3 (E j i hij.symm δ) v
  have hv'_norm : vnorm v' < N := Nat.lt_of_lt_of_le hlt_ij hvn
  have hv'_prim : isPrim v' := isPrim_act3 hp _
  have hchar_ij := dec_step_char hij hε hge_ij hpos_j hlt_ij
  have hchar_ab := dec_step_char hij.symm hδ hge_ab hpos_b hlt_ab
  have heq_abs : (v i).natAbs = (v j).natAbs := by omega
  have hde : δ = ε := by
    have s1 := hchar_ij.2.2; have s2 := hchar_ab.2.2
    rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;> omega
  subst δ
  rw [hq, ← mul_assoc, xg_eq_abs_id i j hij ε hε, mul_assoc]
  have hv'_i0 : v' i = 0 := by
    have h := hchar_ij.1; simp only [v', act3_E, ↓reduceIte]; omega
  have hv''_eq : act3 (uMat i j hij ^ ε) v' = v'' := by
    ext r
    have hvi_eq : v i = -ε * v j := by
      have := hv'_i0; simp only [v', act3_E, ↓reduceIte] at this; linarith
    by_cases hri : r = i
    · subst r; simp only [v'', act3_E, hij, ↓reduceIte]
      rcases hε with rfl | rfl <;>
        (simp only [zpow_one, zpow_neg_one, uMat_inv_eq, act3_uMat, sigPerm, hij,
          ↓reduceIte, neg_mul, one_mul]; simp [v', act3_E, hvi_eq, hij.symm])
    · by_cases hrj : r = j
      · subst r; simp only [v'', act3_E, ↓reduceIte]
        rcases hε with rfl | rfl <;>
          (simp only [zpow_one, zpow_neg_one, uMat_inv_eq, act3_uMat, sigPerm, hij.symm,
            ↓reduceIte, neg_mul, one_mul]; simp [v', hvi_eq, hv'_i0])
      · rcases hε with rfl | rfl <;>
          simp [v', v'', uMat_inv_eq, act3_E, act3_uMat, sigPerm, hri, hrj]
  have hfix1 : SameCoset (xg j i hij.symm ^ (-ε) * qVec v') (qVec v') :=
    H_fix_of_any hv'_prim hij.symm (by rcases hε with rfl | rfl <;> simp) hv'_i0
  have hW1 : SameCoset (ug i j hij ^ ε * qVec v') (qVec v'') := by
    rcases hε with rfl | rfl
    · rw [zpow_one, ← hv''_eq]; simpa [zpow_one] using hstep_W hv'_norm hv'_prim i j hij
    · rw [zpow_neg_one, ug_inv]
      have h := hstep_W hv'_norm hv'_prim j i hij.symm
      have hv''_eq' : act3 (uMat j i hij.symm) v' = v'' := by
        rw [← uMat_inv_eq i j hij]; simpa [zpow_neg_one] using hv''_eq
      rwa [hv''_eq'] at h
  exact (SameCoset.mul_left _ hfix1).trans hW1

private lemma H_case4 {N : ℕ} (hstep_dec : DecLT N)
    {v : Vec3} (hvn : vnorm v ≤ N) (hp : isPrim v)
    {i j b : Fin 3} (hij : i ≠ j) (hab : j ≠ b) (hbi : ¬b = i)
    {ε δ : ℤ} (hε : ε = 1 ∨ ε = -1) (hδ : δ = 1 ∨ δ = -1)
    (hge_ij : (v i).natAbs ≥ (v j).natAbs) (hpos_j : (v j).natAbs > 0)
    (hge_ab : (v j).natAbs ≥ (v b).natAbs) (hpos_b : (v b).natAbs > 0)
    (hlt_ij : vnorm (act3 (E i j hij ε) v) < vnorm v)
    (hlt_ab : vnorm (act3 (E j b hab δ) v) < vnorm v)
    (hq : qVec v = xg i j hij ^ (-ε) * qVec (act3 (E i j hij ε) v)) :
    SameCoset (xg j b hab ^ δ * qVec v) (qVec (act3 (E j b hab δ) v)) := by
  have hstep_dec_inv := @DecLT_inv N hstep_dec
  set v' := act3 (E i j hij ε) v
  set v'' := act3 (E j b hab δ) v
  have hv'_norm : vnorm v' < N := Nat.lt_of_lt_of_le hlt_ij hvn
  have hv''_norm : vnorm v'' < N := Nat.lt_of_lt_of_le hlt_ab hvn
  have hv'_prim : isPrim v' := isPrim_act3 hp _
  have hv''_prim : isPrim v'' := isPrim_act3 hp _
  have hchar_ij := dec_step_char hij hε hge_ij hpos_j hlt_ij
  have hchar_ab := dec_step_char hab hδ hge_ab hpos_b hlt_ab
  have hjk : j ≠ b := hab
  have hik : i ≠ b := Ne.symm hbi
  have hrel : xg j b hjk ^ δ * xg i j hij ^ (-ε) =
      xg i b hik ^ (ε * δ) * xg i j hij ^ (-ε) * xg j b hjk ^ δ := by
    have hc := xg_zpow_comm_chain i j b hij hjk hik (-ε) δ
    rw [show (-ε) * δ = -(ε * δ) by ring] at hc
    calc xg j b hjk ^ δ * xg i j hij ^ (-ε)
        = xg i b hik ^ (ε * δ) * (xg i b hik ^ (-(ε * δ)) * (xg j b hjk ^ δ * xg i j hij ^ (-ε))) := by
            rw [← mul_assoc, ← _root_.zpow_add]; simp
      _ = xg i b hik ^ (ε * δ) * ((xg i j hij ^ (-ε) * xg j b hjk ^ δ * (xg i j hij ^ (-ε))⁻¹ * (xg j b hjk ^ δ)⁻¹) *
            (xg j b hjk ^ δ * xg i j hij ^ (-ε))) := by rw [← hc]
      _ = xg i b hik ^ (ε * δ) * xg i j hij ^ (-ε) * xg j b hjk ^ δ := by group
  rw [hq, ← mul_assoc, hrel, mul_assoc, mul_assoc]
  set v1 := act3 (E j b hjk δ) v'
  have hvb' : v' b = v b := by simp [v', act3_E, hik.symm]
  have hvj' : v' j = v j := by simp [v', act3_E, hij.symm]
  have hlt1 : vnorm v1 < vnorm v' := by
    have h1 := vnorm_act3_E j b hjk δ v'
    change vnorm v1 + (v' j).natAbs = vnorm v' + (v' j + δ * v' b).natAbs at h1
    rw [hvb', hvj', hchar_ab.1] at h1; omega
  have hv1_norm : vnorm v1 < N := lt_trans hlt1 hv'_norm
  have hv1_prim : isPrim v1 := isPrim_act3 hv'_prim _
  have hstep1 : SameCoset (xg j b hjk ^ δ * qVec v') (qVec v1) :=
    hstep_dec hv'_norm hv'_prim j b hjk δ hδ (by rw [hvb', hvj']; exact hge_ab)
      (by rw [hvb']; exact hpos_b) hlt1
  set v2 := act3 (E i b hik (-(ε * δ))) v''
  have hvi'' : v'' i = v i := by simp [v'', act3_E, hij]
  have hvb'' : v'' b = v b := by simp [v'', act3_E, hjk.symm]
  have hsign_ib : (-(ε * δ) * v b > 0 ∧ v i < 0) ∨ (-(ε * δ) * v b < 0 ∧ v i > 0) :=
    int_sign_opp_aux hδ hε hchar_ab.2.2 hchar_ij.2.2 |> fun h => by
      simpa only [mul_comm δ ε] using h
  have hvi_ed : (v i + -(ε * δ) * v b).natAbs = (v i).natAbs - (v b).natAbs :=
    abs_add_signed_eq (by rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;> simp)
      (by omega) hsign_ib
  have hlt3 : vnorm v2 < vnorm v'' := by
    have h1 := vnorm_act3_E i b hik (-(ε * δ)) v''
    change vnorm v2 + (v'' i).natAbs = vnorm v'' + (v'' i + -(ε * δ) * v'' b).natAbs at h1
    rw [hvi'', hvb'', hvi_ed] at h1; omega
  have hv2_norm : vnorm v2 < N := lt_trans hlt3 hv''_norm
  have hv2_prim : isPrim v2 := isPrim_act3 hv''_prim _
  have hv1_eq : v1 = act3 (E i j hij ε) v2 := by
    ext r
    by_cases hri : r = i
    · subst r; simp only [v1, v2, v', v'', act3_E, ↓reduceIte, hij, hjk.symm, hij.symm]
      ring
    · by_cases hrj : r = j
      · subst r; simp [v1, v2, v', v'', act3_E, hri, hik.symm]
      · simp [v1, v2, v', v'', act3_E, hri, hrj]
  have hstep2 : SameCoset (xg i j hij ^ (-ε) * qVec v1) (qVec v2) := by
    by_cases hv2_j0 : v2 j = 0
    · have hv1_eq2 : v1 = v2 := by
        rw [hv1_eq]; ext r; rw [act3_E]; by_cases h : r = i <;> simp [h, hv2_j0]
      rw [hv1_eq2]; exact H_fix_of_any hv2_prim hij (by rcases hε with rfl | rfl <;> simp) hv2_j0
    · have hv2_i : v2 i = v i + -(ε * δ) * v b := by simp [v2, act3_E, hvi'', hvb'']
      have hv2_j : v2 j = v j + δ * v b := by simp [v2, v'', act3_E, hij.symm]
      have h1 := vnorm_act3_E i j hij ε v2
      have hv1_i : v2 i + ε * v2 j = v i + ε * v j := by
        rw [hv2_i, hv2_j]; rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;> ring
      have hv2_j_pos : (v j).natAbs - (v b).natAbs > 0 := by
        have := Int.natAbs_pos.mpr hv2_j0; rwa [hv2_j, hchar_ab.1] at this
      rw [← hv1_eq] at h1
      rw [hv1_i, hchar_ij.1, hv2_i, hvi_ed] at h1
      rw [hv1_eq]
      exact hstep_dec_inv hv2_norm hv2_prim i j hij ε hε
        (by rw [hv2_i, hv2_j, hvi_ed, hchar_ab.1]; omega) (Int.natAbs_pos.mpr hv2_j0)
        (by rw [← hv1_eq]; omega)
  have hstep3 : SameCoset (xg i b hik ^ (ε * δ) * qVec v2) (qVec v'') := by
    have hεd : -(ε * δ) = 1 ∨ -(ε * δ) = -1 := by rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;> simp
    have h := hstep_dec_inv hv''_norm hv''_prim i b hik (-(ε * δ)) hεd
      (by rw [hvi'', hvb'']; omega) (by rw [hvb'']; exact hpos_b) hlt3
    simpa [neg_neg] using h
  exact (SameCoset.mul_left _ (SameCoset.mul_left _ hstep1)).trans
    ((SameCoset.mul_left _ hstep2).trans hstep3)

private lemma H_case5 {N : ℕ} (hstep_dec : DecLT N)
    {v : Vec3} (hvn : vnorm v ≤ N) (hp : isPrim v)
    {i j a : Fin 3} (hij : i ≠ j) (hab : a ≠ i) (hki : a ≠ i) (hkj : a ≠ j)
    {ε δ : ℤ} (hε : ε = 1 ∨ ε = -1) (hδ : δ = 1 ∨ δ = -1)
    (hge_ij : (v i).natAbs ≥ (v j).natAbs) (hpos_j : (v j).natAbs > 0)
    (hge_ab : (v a).natAbs ≥ (v i).natAbs) (hpos_b : (v i).natAbs > 0)
    (hlt_ij : vnorm (act3 (E i j hij ε) v) < vnorm v)
    (hlt_ab : vnorm (act3 (E a i hab δ) v) < vnorm v)
    (hq : qVec v = xg i j hij ^ (-ε) * qVec (act3 (E i j hij ε) v)) :
    SameCoset (xg a i hab ^ δ * qVec v) (qVec (act3 (E a i hab δ) v)) := by
  have hstep_dec_inv := @DecLT_inv N hstep_dec
  set v' := act3 (E i j hij ε) v
  set v'' := act3 (E a i hab δ) v
  have hv'_norm : vnorm v' < N := Nat.lt_of_lt_of_le hlt_ij hvn
  have hv''_norm : vnorm v'' < N := Nat.lt_of_lt_of_le hlt_ab hvn
  have hv'_prim : isPrim v' := isPrim_act3 hp _
  have hv''_prim : isPrim v'' := isPrim_act3 hp _
  have hchar_ij := dec_step_char hij hε hge_ij hpos_j hlt_ij
  have hchar_ab := dec_step_char hab hδ hge_ab hpos_b hlt_ab
  have hrel : xg a i hab ^ δ * xg i j hij ^ (-ε) =
      xg i j hij ^ (-ε) * xg a j hkj ^ (-(ε * δ)) * xg a i hab ^ δ := by
    have hc := xg_zpow_comm_chain a i j hab hij hkj δ (-ε)
    rw [show δ * (-ε) = -(ε * δ) by ring] at hc
    have hcomm_kj_ij := xg_zpow_comm_disjoint a j i j hkj hij hkj hij.symm (-(ε * δ)) (-ε)
    calc xg a i hab ^ δ * xg i j hij ^ (-ε)
        = (xg a i hab ^ δ * xg i j hij ^ (-ε) * (xg a i hab ^ δ)⁻¹ * (xg i j hij ^ (-ε))⁻¹) *
          (xg i j hij ^ (-ε) * xg a i hab ^ δ) := by group
      _ = xg a j hkj ^ (-(ε * δ)) * xg i j hij ^ (-ε) * xg a i hab ^ δ := by rw [hc]; group
      _ = _ := by rw [hcomm_kj_ij]
  rw [hq, ← mul_assoc, hrel, mul_assoc, mul_assoc]
  set v1 := act3 (E a i hab δ) v'
  have hva' : v' a = v a := by simp [v', act3_E, hki]
  have hvi' : v' i = v i + ε * v j := by simp [v', act3_E]
  have hvj' : v' j = v j := by simp [v', act3_E, hij.symm]
  have hvi'_abs : (v' i).natAbs = (v i).natAbs - (v j).natAbs := by rw [hvi']; exact hchar_ij.1
  have hstep1_norm : vnorm v1 ≤ vnorm v' := by
    have h1 := vnorm_act3_E a i hab δ v'
    change vnorm v1 + (v' a).natAbs = vnorm v' + (v' a + δ * v' i).natAbs at h1
    have hsign_i' : v' i = 0 ∨ (δ * v' i > 0 ∧ v a < 0) ∨ (δ * v' i < 0 ∧ v a > 0) := by
      rw [hvi']
      exact int_c5_sign_or_zero hε hδ hge_ij hchar_ij.2.2 hchar_ab.2.2
    have habs_le : ∀ (x y : ℤ), (y = 0 ∨ (y > 0 ∧ x < 0) ∨ (y < 0 ∧ x > 0)) →
        y.natAbs ≤ x.natAbs → (x + y).natAbs ≤ x.natAbs := by
      intro x y h hy; rcases h with rfl | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    rw [hva'] at h1
    have hvi'_le : (δ * v' i).natAbs ≤ (v a).natAbs := by
      rw [Int.natAbs_mul, show δ.natAbs = 1 by rcases hδ with rfl | rfl <;> rfl, one_mul, hvi'_abs]
      omega
    have := habs_le (v a) (δ * v' i) (by
      rcases hsign_i' with h0 | h | h
      · left; simp [h0]
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)) hvi'_le
    omega
  have hv1_norm : vnorm v1 < N := Nat.lt_of_le_of_lt hstep1_norm hv'_norm
  have hv1_prim : isPrim v1 := isPrim_act3 hv'_prim _
  have hstep1 : SameCoset (xg a i hab ^ δ * qVec v') (qVec v1) := by
    by_cases hv'_i0 : v' i = 0
    · have hv1_eq' : v1 = v' := by
        ext r; rw [show v1 = act3 (E a i hab δ) v' from rfl, act3_E]; by_cases h : r = a <;> simp [h, hv'_i0]
      rw [hv1_eq']; exact H_fix_of_any hv'_prim hab hδ hv'_i0
    · have h1 := vnorm_act3_E a i hab δ v'
      change vnorm v1 + (v' a).natAbs = vnorm v' + (v' a + δ * v' i).natAbs at h1
      have hsign_i' : (δ * v' i > 0 ∧ v a < 0) ∨ (δ * v' i < 0 ∧ v a > 0) := by
        rw [hvi'] at hv'_i0 ⊢
        exact int_c5_sign_ne hε hδ hge_ij hv'_i0 hchar_ij.2.2 hchar_ab.2.2
      have hv'_i_abs : (v' i).natAbs ≤ (v a).natAbs := by omega
      have hlt1 : vnorm v1 < vnorm v' := by
        rw [hva'] at h1
        have hpos_i : (δ * v' i).natAbs > 0 := by
          rw [Int.natAbs_mul, show δ.natAbs = 1 by rcases hδ with rfl | rfl <;> rfl, one_mul]
          exact Int.natAbs_pos.mpr hv'_i0
        have hle_i : (δ * v' i).natAbs ≤ (v a).natAbs := by
          rw [Int.natAbs_mul, show δ.natAbs = 1 by rcases hδ with rfl | rfl <;> rfl, one_mul]
          exact hv'_i_abs
        have : (v a + δ * v' i).natAbs < (v a).natAbs := by
          rcases hsign_i' with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        omega
      exact hstep_dec hv'_norm hv'_prim a i hab δ hδ (by rw [hva']; omega)
        (Int.natAbs_pos.mpr hv'_i0) hlt1
  set v2 := act3 (E a j hkj (-(ε * δ))) v1
  have hv2_eq : v2 = act3 (E i j hij ε) v'' := by
    ext r
    by_cases hra : r = a
    · subst r; simp only [v2, v1, v'', v', act3_E, ↓reduceIte, hki, hij.symm, hkj.symm]; ring
    · by_cases hri : r = i
      · subst r; simp [v2, v1, v'', v', act3_E, hra, hkj.symm]
      · simp [v2, v1, v'', v', act3_E, hra, hri]
  have hstep2 : SameCoset (xg a j hkj ^ (-(ε * δ)) * qVec v1) (qVec v2) := by
    have hv1_a : v1 a = v a + δ * (v i + ε * v j) := by simp [v1, act3_E, hva', hvi']
    have hv1_j : v1 j = v j := by simp [v1, act3_E, hkj.symm, hvj']
    have hv2_a : v1 a + -(ε * δ) * v1 j = v a + δ * v i := by rw [hv1_a, hv1_j]; ring
    have h1a_abs : (v1 a).natAbs = (v a).natAbs - (v i).natAbs + (v j).natAbs := by
      rw [hv1_a]
      exact int_c5_1a_abs hε hδ hge_ij hge_ab hchar_ij.2.2 hchar_ab.2.2
    have h1 := vnorm_act3_E a j hkj (-(ε * δ)) v1
    change vnorm v2 + (v1 a).natAbs = vnorm v1 + (v1 a + -(ε * δ) * v1 j).natAbs at h1
    rw [hv2_a, hchar_ab.1] at h1
    exact hstep_dec hv1_norm hv1_prim a j hkj (-(ε * δ))
      (by rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;> simp)
      (by rw [hv1_j]; omega) (by rw [hv1_j]; exact hpos_j) (by change vnorm v2 < vnorm v1; omega)
  have hstep3 : SameCoset (xg i j hij ^ (-ε) * qVec v2) (qVec v'') := by
    have hvi'' : v'' i = v i := by simp [v'', act3_E, hki.symm]
    have hvj'' : v'' j = v j := by simp [v'', act3_E, hkj.symm]
    have h1 := vnorm_act3_E i j hij ε v''
    rw [← hv2_eq, hvi'', hvj'', hchar_ij.1] at h1
    rw [hv2_eq]
    exact hstep_dec_inv hv''_norm hv''_prim i j hij ε hε
      (by rw [hvi'', hvj'']; exact hge_ij) (by rw [hvj'']; exact hpos_j) (by rw [← hv2_eq]; omega)
  exact (SameCoset.mul_left _ (SameCoset.mul_left _ hstep1)).trans
    ((SameCoset.mul_left _ hstep2).trans hstep3)

private lemma H_case6 {N : ℕ} (hstep_dec : DecLT N)
    {v : Vec3} (hvn : vnorm v ≤ N) (hp : isPrim v)
    {i j a b : Fin 3} (hij : i ≠ j) (hab : a ≠ b) (hki : a ≠ i) (hkj : a ≠ j) (hbi : ¬b = i)
    {ε δ : ℤ} (hε : ε = 1 ∨ ε = -1) (hδ : δ = 1 ∨ δ = -1)
    (hge_ij : (v i).natAbs ≥ (v j).natAbs) (hpos_j : (v j).natAbs > 0)
    (hge_ab : (v a).natAbs ≥ (v b).natAbs) (hpos_b : (v b).natAbs > 0)
    (hlt_ij : vnorm (act3 (E i j hij ε) v) < vnorm v)
    (hlt_ab : vnorm (act3 (E a b hab δ) v) < vnorm v)
    (hq : qVec v = xg i j hij ^ (-ε) * qVec (act3 (E i j hij ε) v)) :
    SameCoset (xg a b hab ^ δ * qVec v) (qVec (act3 (E a b hab δ) v)) := by
  have hstep_dec_inv := @DecLT_inv N hstep_dec
  set v' := act3 (E i j hij ε) v
  set v'' := act3 (E a b hab δ) v
  have hv'_norm : vnorm v' < N := Nat.lt_of_lt_of_le hlt_ij hvn
  have hv''_norm : vnorm v'' < N := Nat.lt_of_lt_of_le hlt_ab hvn
  have hv'_prim : isPrim v' := isPrim_act3 hp _
  have hv''_prim : isPrim v'' := isPrim_act3 hp _
  have hchar_ij := dec_step_char hij hε hge_ij hpos_j hlt_ij
  have hchar_ab := dec_step_char hab hδ hge_ab hpos_b hlt_ab
  have hbj : b = j :=
    (by decide : ∀ p q r s : Fin 3, p ≠ q → r ≠ s → r ≠ p → r ≠ q → s ≠ p → s = q)
      i j a b hij hab hki hkj hbi
  subst b
  rw [hq, ← mul_assoc, xg_zpow_comm_disjoint a j i j hkj hij hkj hij.symm δ (-ε), mul_assoc]
  set v1 := act3 (E a j hkj δ) v'
  have hv1_eq : v1 = act3 (E i j hij ε) v'' := by
    ext r
    by_cases hra : r = a
    · subst r; simp [v1, v', v'', act3_E, hki, hij.symm]
    · by_cases hri : r = i
      · subst r; simp [v1, v', v'', act3_E, hra, hkj.symm]
      · simp [v1, v', v'', act3_E, hra, hri]
  have hva' : v' a = v a := by simp [v', act3_E, hki]
  have hvj' : v' j = v j := by simp [v', act3_E, hij.symm]
  have hlt1 : vnorm v1 < vnorm v' := by
    have h1 := vnorm_act3_E a j hkj δ v'
    change vnorm v1 + (v' a).natAbs = vnorm v' + (v' a + δ * v' j).natAbs at h1
    rw [hva', hvj', hchar_ab.1] at h1; omega
  have hstep1 : SameCoset (xg a j hkj ^ δ * qVec v') (qVec v1) :=
    hstep_dec hv'_norm hv'_prim a j hkj δ hδ (by rw [hva', hvj']; exact hge_ab)
      (by rw [hvj']; exact hpos_j) hlt1
  have hstep2 : SameCoset (xg i j hij ^ (-ε) * qVec v1) (qVec v'') := by
    have hvi'' : v'' i = v i := by simp [v'', act3_E, hki.symm]
    have hvj'' : v'' j = v j := by simp [v'', act3_E, hkj.symm]
    have h1 := vnorm_act3_E i j hij ε v''
    rw [← hv1_eq, hvi'', hvj'', hchar_ij.1] at h1
    rw [hv1_eq]
    exact hstep_dec_inv hv''_norm hv''_prim i j hij ε hε
      (by rw [hvi'', hvj'']; exact hge_ij) (by rw [hvj'']; exact hpos_j) (by rw [← hv1_eq]; omega)
  exact (SameCoset.mul_left _ hstep1).trans hstep2

private lemma H_W_step {N : ℕ} (hW : WLT N)
    (hdec : ∀ {v : Vec3}, vnorm v ≤ N → isPrim v →
      ∀ (a b : Fin 3) (hab : a ≠ b) (δ : ℤ), (δ = 1 ∨ δ = -1) →
        (v a).natAbs ≥ (v b).natAbs → (v b).natAbs > 0 →
        vnorm (act3 (E a b hab δ) v) < vnorm v →
        SameCoset (xg a b hab ^ δ * qVec v) (qVec (act3 (E a b hab δ) v)))
    {v : Vec3} (hvn : vnorm v ≤ N) (hp : isPrim v)
    (a b : Fin 3) (hab : a ≠ b) :
    SameCoset (ug a b hab * qVec v) (qVec (act3 (uMat a b hab) v)) := by
  have hstep1_aux : ∀ {u : Vec3}, vnorm u < N → isPrim u →
      SameCoset (ug a b hab * qVec u) (qVec (act3 (uMat a b hab) u)) :=
    fun hu hpu => hW hu hpu a b hab
  by_cases hgt1 : 1 < vnorm v
  · obtain ⟨i, j, hij, ε, hε, hge, hpos, hlt, hq⟩ := qVec_of_gt1 hgt1 hp
    set v' := act3 (E i j hij ε) v
    have hv'_norm : vnorm v' < N := Nat.lt_of_lt_of_le hlt hvn
    have hv'_prim : isPrim v' := isPrim_act3 hp _
    have hconj := ug_conj_xg_zpow a b i j hab hij (-ε)
    set i' := sigPerm a b i
    set j' := sigPerm a b j
    have hi'j' : i' ≠ j' := sigPerm_ne hij
    set ε' : ℤ := ε * (sigSign b a i * sigSign b a j)
    have hε' : ε' = 1 ∨ ε' = -1 := by
      have hss : ∀ x y r : Fin 3, sigSign x y r = 1 ∨ sigSign x y r = -1 := by
        intro x y r; dsimp [sigSign]; split_ifs <;> simp
      rcases hε with rfl | rfl <;> rcases hss b a i with h1 | h1 <;> rcases hss b a j with h2 | h2 <;>
        simp [ε', h1, h2]
    have hstep1 : SameCoset (ug a b hab * qVec v') (qVec (act3 (uMat a b hab) v')) :=
      hstep1_aux hv'_norm hv'_prim
    have hact_eq : act3 (uMat a b hab) v' = act3 (E i' j' hi'j' ε') (act3 (uMat a b hab) v) := by
      have hmat : uMat a b hab * E i j hij ε = E i' j' hi'j' ε' * uMat a b hab := by
        have hc := uMat_conj_E a b i j hab hij
        calc uMat a b hab * E i j hij ε
            = (uMat a b hab * E i j hij ε * (uMat a b hab)⁻¹) * uMat a b hab := by group
          _ = (uMat a b hab * E i j hij 1 * (uMat a b hab)⁻¹) ^ ε * uMat a b hab := by
                rw [← E_zpow, show (uMat a b hab * E i j hij 1 ^ ε * (uMat a b hab)⁻¹) =
                  (uMat a b hab * E i j hij 1 * (uMat a b hab)⁻¹) ^ ε by
                  simpa only [MulAut.conj_apply] using map_zpow (MulAut.conj (uMat a b hab)) (E i j hij 1) ε]
          _ = E i' j' hi'j' ε' * uMat a b hab := by rw [hc, ← E_zpow, ← _root_.zpow_mul, mul_comm, E_zpow]
      simp [v', ← act3_mul, hmat]
    have hstep2 : SameCoset (xg i' j' hi'j' ^ (-ε') * qVec (act3 (uMat a b hab) v'))
        (qVec (act3 (uMat a b hab) v)) := by
      rw [hact_eq]
      have hsp : ∀ x : Fin 3, sigPerm a b (sigPerm a b x) = x :=
        (by decide : ∀ p q x : Fin 3, sigPerm p q (sigPerm p q x) = x) a b
      refine SameCoset_xg_inv hi'j' ε' (hdec ?_ (isPrim_act3 hp _) i' j' hi'j' ε' hε' ?_ ?_ ?_)
      · rwa [vnorm_uMat]
      · simp only [i', j', act3_uMat, hsp]
        split_ifs <;> simp [hge]
      · simp only [j', act3_uMat, hsp]
        split_ifs <;> simp [hpos]
      · rw [← hact_eq, vnorm_uMat, vnorm_uMat]; exact hlt
    rw [hq, ← mul_assoc,
      show ug a b hab * xg i j hij ^ (-ε) = xg i' j' hi'j' ^ (-ε') * ug a b hab by
        have := congrArg (· * ug a b hab) hconj
        simpa [i', j', ε', mul_assoc, neg_mul] using this,
      mul_assoc]
    exact (SameCoset.mul_left _ hstep1).trans hstep2
  · have heq : vnorm v = 1 := by have := vnorm_pos_of_isPrim hp; omega
    have hnorm_w : vnorm (act3 (uMat a b hab) v) = 1 := by rw [vnorm_uMat]; exact heq
    rw [qVec_of_norm1 heq, qVec_of_norm1 hnorm_w]
    show (ug a b hab * wOfNorm1 v)⁻¹ * wOfNorm1 (act3 (uMat a b hab) v) ∈ Q0
    apply Wsub_mem_Q0_of_fix_e0
    · exact mul_mem (inv_mem (mul_mem (ug_mem_Wsub a b hab) (wOfNorm1_mem_Wsub v)))
        (wOfNorm1_mem_Wsub _)
    · rw [map_mul, map_inv, map_mul, act3_mul, act3_wOfNorm1 hnorm_w, pi3_ug]
      have h := act3_wOfNorm1 heq
      calc act3 ((uMat a b hab * pi3 (wOfNorm1 v))⁻¹) (act3 (uMat a b hab) v)
          = act3 ((uMat a b hab * pi3 (wOfNorm1 v))⁻¹) (act3 (uMat a b hab) (act3 (pi3 (wOfNorm1 v)) e0)) := by
              rw [h]
        _ = act3 ((uMat a b hab * pi3 (wOfNorm1 v))⁻¹ * (uMat a b hab * pi3 (wOfNorm1 v))) e0 := by
              rw [← act3_mul, ← act3_mul, mul_assoc]
        _ = e0 := by simp

/-- Mutual strong induction proving `H_dec(N)` and `H_W(N)` for all `N`. -/
lemma H_dec_and_W : ∀ N : ℕ,
    (∀ {v : Vec3}, vnorm v ≤ N → isPrim v →
      ∀ (a b : Fin 3) (hab : a ≠ b) (δ : ℤ), (δ = 1 ∨ δ = -1) →
        (v a).natAbs ≥ (v b).natAbs → (v b).natAbs > 0 →
        vnorm (act3 (E a b hab δ) v) < vnorm v →
        SameCoset (xg a b hab ^ δ * qVec v) (qVec (act3 (E a b hab δ) v))) ∧
    (∀ {v : Vec3}, vnorm v ≤ N → isPrim v →
      ∀ (i j : Fin 3) (hij : i ≠ j),
        SameCoset (ug i j hij * qVec v) (qVec (act3 (uMat i j hij) v))) := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    have hstep_dec : DecLT N := fun hu => (ih _ hu).1 le_rfl
    have hstep_W : WLT N := fun hu => (ih _ hu).2 le_rfl
    have hdec : ∀ {v : Vec3}, vnorm v ≤ N → isPrim v →
        ∀ (a b : Fin 3) (hab : a ≠ b) (δ : ℤ), (δ = 1 ∨ δ = -1) →
          (v a).natAbs ≥ (v b).natAbs → (v b).natAbs > 0 →
          vnorm (act3 (E a b hab δ) v) < vnorm v →
          SameCoset (xg a b hab ^ δ * qVec v) (qVec (act3 (E a b hab δ) v)) := by
      intro v hvn hp a b hab δ hδ hge_ab hpos_b hlt_ab
      have hgt1 : 1 < vnorm v := by
        have := vnorm_pos_of_isPrim (isPrim_act3 hp (E a b hab δ)); omega
      obtain ⟨i, j, hij, ε, hε, hge_ij, hpos_j, hlt_ij, hq⟩ := qVec_of_gt1 hgt1 hp
      by_cases hai : a = i
      · subst a
        by_cases hbj : b = j
        · subst b
          have hde : δ = ε := dec_step_unique_sign hij hε hδ hpos_j hlt_ij hlt_ab
          subst δ
          rw [hq, ← mul_assoc, ← _root_.zpow_add, add_neg_cancel, zpow_zero, one_mul]
          exact SameCoset.refl _
        · by_cases hkj_le : (v b).natAbs ≥ (v j).natAbs
          · exact H_case3a hstep_dec hvn hp hij hab hbj hε hδ hge_ij hpos_j hge_ab hpos_b hlt_ij hlt_ab hq hkj_le
          · exact H_case3b hstep_dec hvn hp hij hab hbj hε hδ hge_ij hpos_j hge_ab hpos_b hlt_ij hlt_ab hq hkj_le
      · by_cases haj : a = j
        · subst a
          by_cases hbi : b = i
          · subst b
            exact H_case2 hstep_W hvn hp hij hε hδ hge_ij hpos_j hge_ab hpos_b hlt_ij hlt_ab hq
          · exact H_case4 hstep_dec hvn hp hij hab hbi hε hδ hge_ij hpos_j hge_ab hpos_b hlt_ij hlt_ab hq
        · by_cases hbi : b = i
          · subst b
            exact H_case5 hstep_dec hvn hp hij hab hai haj hε hδ hge_ij hpos_j hge_ab hpos_b hlt_ij hlt_ab hq
          · exact H_case6 hstep_dec hvn hp hij hab hai haj hbi hε hδ hge_ij hpos_j hge_ab hpos_b hlt_ij hlt_ab hq
    exact ⟨hdec, fun hvn hp a b hab => H_W_step hstep_W hdec hvn hp a b hab⟩

lemma H_dec_all {v : Vec3} (hp : isPrim v) {a b : Fin 3} (hab : a ≠ b)
    {δ : ℤ} (hδ : δ = 1 ∨ δ = -1)
    (hge : (v a).natAbs ≥ (v b).natAbs) (hpos : (v b).natAbs > 0)
    (hlt : vnorm (act3 (E a b hab δ) v) < vnorm v) :
    SameCoset (xg a b hab ^ δ * qVec v) (qVec (act3 (E a b hab δ) v)) :=
  (H_dec_and_W (vnorm v)).1 le_rfl hp a b hab δ hδ hge hpos hlt

lemma H_W_all {v : Vec3} (hp : isPrim v) (a b : Fin 3) (hab : a ≠ b) :
    SameCoset (ug a b hab * qVec v) (qVec (act3 (uMat a b hab) v)) :=
  (H_dec_and_W (vnorm v)).2 le_rfl hp a b hab

lemma H_E_le {v : Vec3} (hp : isPrim v) (a b : Fin 3) (hab : a ≠ b)
    (δ : ℤ) (hδ : δ = 1 ∨ δ = -1)
    (hle : vnorm (act3 (E a b hab δ) v) ≤ vnorm v) :
    SameCoset (xg a b hab ^ δ * qVec v) (qVec (act3 (E a b hab δ) v)) := by
  have hvn_E := vnorm_act3_E
  by_cases hvb0 : v b = 0
  · have heq : act3 (E a b hab δ) v = v := by
      ext r; rw [act3_E]; by_cases hri : r = a <;> simp [hri, hvb0]
    rw [heq]; exact H_fix_of_any hp hab hδ hvb0
  · have hpos_b : (v b).natAbs > 0 := Int.natAbs_pos.mpr hvb0
    have hle_coord : (v a + δ * v b).natAbs ≤ (v a).natAbs := by
      have := hvn_E a b hab δ v; omega
    by_cases hge : (v a).natAbs ≥ (v b).natAbs
    · have hlt : vnorm (act3 (E a b hab δ) v) < vnorm v := by
        have := hvn_E a b hab δ v
        rcases hδ with rfl | rfl <;> omega
      exact H_dec_all hp hab hδ hge hpos_b hlt
    · -- |v b| > |v a|, use x_{ab}^δ = x_{ba}^δ * u_{ab}^{-δ} * x_{ba}^δ!
      have hgt : (v b).natAbs > (v a).natAbs := by omega
      have hva0 : v a ≠ 0 := by
        intro h0
        rcases hδ with rfl | rfl <;> (simp [h0] at hle_coord; omega)
      have hpos_a : (v a).natAbs > 0 := Int.natAbs_pos.mpr hva0
      have hlt_b : (v b + δ * v a).natAbs = (v b).natAbs - (v a).natAbs := by
        rcases hδ with rfl | rfl <;> omega
      rw [xg_swap_id a b hab δ hδ, mul_assoc, mul_assoc]
      set v1 := act3 (E b a hab.symm δ) v
      have hv1_prim : isPrim v1 := isPrim_act3 hp _
      have hv1_norm : vnorm v1 < vnorm v := by
        have h1 := hvn_E b a hab.symm δ v
        change vnorm v1 + (v b).natAbs = vnorm v + (v b + δ * v a).natAbs at h1
        omega
      have hstep1 : SameCoset (xg b a hab.symm ^ δ * qVec v) (qVec v1) :=
        H_dec_all hp hab.symm hδ (Nat.le_of_lt hgt) hpos_a hv1_norm
      set v2 := act3 (uMat a b hab ^ (-δ)) v1
      have hv2_prim : isPrim v2 := isPrim_act3 hv1_prim _
      have hstep2 : SameCoset (ug a b hab ^ (-δ) * qVec v1) (qVec v2) := by
        rcases hδ with rfl | rfl
        · rw [zpow_neg_one, ug_inv]
          have h := H_W_all hv1_prim b a hab.symm
          have heq : uMat b a hab.symm = (uMat a b hab)⁻¹ := (uMat_inv_eq a b hab).symm
          simpa [v2, zpow_neg_one, heq] using h
        · simpa [v2, zpow_one] using H_W_all hv1_prim a b hab
      set v3 := act3 (E a b hab δ) v
      have hv3_prim : isPrim v3 := isPrim_act3 hp _
      have hv2_eq : v2 = act3 (E b a hab.symm (-δ)) v3 := by
        have hmat : uMat a b hab ^ (-δ) * E b a hab.symm δ =
            E b a hab.symm (-δ) * E a b hab δ := by
          apply Matrix.SpecialLinearGroup.ext; intro r c
          fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab |
            (rcases hδ with rfl | rfl
             · simp only [zpow_neg_one, uMat_inv_eq, OMASolution_mo_376772_H2.sl3_mul_apply, uMat_apply,
                 OMASolution_mo_376772_H2.E_apply]
               fin_cases r <;> fin_cases c <;>
                 simp only [sigPerm, ↓reduceIte] <;> rfl
             · simp only [neg_neg, zpow_one, OMASolution_mo_376772_H2.sl3_mul_apply, uMat_apply,
                 OMASolution_mo_376772_H2.E_apply]
               fin_cases r <;> fin_cases c <;>
                 simp only [sigPerm, ↓reduceIte] <;> rfl)
        change act3 (uMat a b hab ^ (-δ)) (act3 (E b a hab.symm δ) v) =
          act3 (E b a hab.symm (-δ)) (act3 (E a b hab δ) v)
        rw [← act3_mul, ← act3_mul, hmat]
      have hv3_a_le : (v3 a).natAbs ≤ (v a).natAbs := by
        simpa [v3, act3_E] using hle_coord
      have hv3_b_eq : v3 b = v b := by simp [v3, act3_E, hab.symm]
      have hstep3 : SameCoset (xg b a hab.symm ^ δ * qVec v2) (qVec v3) := by
        by_cases hv3_a0 : v3 a = 0
        · have hv2_eq3 : v2 = v3 := by
            rw [hv2_eq]; ext r; rw [act3_E]; by_cases hrb : r = b <;> simp [hrb, hv3_a0]
          rw [hv2_eq3]; exact H_fix_of_any hv3_prim hab.symm hδ hv3_a0
        · have hge3 : (v3 b).natAbs ≥ (v3 a).natAbs := by omega
          have hpos3 : (v3 a).natAbs > 0 := Int.natAbs_pos.mpr hv3_a0
          have hlt3 : vnorm (act3 (E b a hab.symm (-δ)) v3) < vnorm v3 := by
            have h1 := hvn_E b a hab.symm (-δ) v3
            have h3a_def : v3 a = v a + δ * v b := by simp [v3, act3_E]
            rw [hv3_b_eq] at h1
            rw [h3a_def] at h1 hv3_a0
            rcases hδ with rfl | rfl <;> omega
          have h := H_dec_all hv3_prim hab.symm (by rcases hδ with rfl | rfl <;> simp) hge3 hpos3 hlt3
          have hinv := SameCoset_xg_inv hab.symm (-δ) h
          rw [← hv2_eq, neg_neg] at hinv
          exact hinv
      exact (SameCoset.mul_left _ (SameCoset.mul_left _ hstep1)).trans
        ((SameCoset.mul_left _ hstep2).trans hstep3)

lemma H_E_all {v : Vec3} (hp : isPrim v) (a b : Fin 3) (hab : a ≠ b)
    (δ : ℤ) (hδ : δ = 1 ∨ δ = -1) :
    SameCoset (xg a b hab ^ δ * qVec v) (qVec (act3 (E a b hab δ) v)) := by
  by_cases hle : vnorm (act3 (E a b hab δ) v) ≤ vnorm v
  · exact H_E_le hp a b hab δ hδ hle
  · have hback : act3 (E a b hab (-δ)) (act3 (E a b hab δ) v) = v := by
      rw [← act3_mul, ← E_add]; simp
    have h := H_E_le (isPrim_act3 hp (E a b hab δ)) a b hab (-δ)
      (by rcases hδ with rfl | rfl <;> simp)
      (by rw [hback]; omega)
    have hinv := SameCoset_xg_inv hab (-δ) h
    rw [hback, neg_neg] at hinv
    exact hinv

lemma H_gen_all (x : SL3Pres) {w : Vec3} (hw : isPrim w) :
    SameCoset (x * qVec w) (qVec (act3 (pi3 x) w)) := by
  obtain ⟨t, rfl⟩ := PresentedGroup.mk_surjective stRels x
  induction t using FreeGroup.induction_on generalizing w with
  | C1 => simp [SameCoset.refl]
  | of s =>
    have hof : ∀ (a b : Fin 3) (hab : a ≠ b), s = sl3GenIdx a b hab →
        SameCoset (PresentedGroup.mk stRels (FreeGroup.of s) * qVec w)
          (qVec (act3 (pi3 (PresentedGroup.mk stRels (FreeGroup.of s))) w)) := by
      intro a b hab hs; subst hs
      have h1 : PresentedGroup.mk stRels (FreeGroup.of (sl3GenIdx a b hab)) = xg a b hab := rfl
      rw [h1, pi3_xg]
      simpa only [zpow_one] using H_E_all hw a b hab 1 (Or.inl rfl)
    cases s with
    | e01 => exact hof 0 1 (by decide) rfl
    | e10 => exact hof 1 0 (by decide) rfl
    | e02 => exact hof 0 2 (by decide) rfl
    | e20 => exact hof 2 0 (by decide) rfl
    | e12 => exact hof 1 2 (by decide) rfl
    | e21 => exact hof 2 1 (by decide) rfl
  | inv_of s _ =>
    have hinv : ∀ (a b : Fin 3) (hab : a ≠ b), s = sl3GenIdx a b hab →
        SameCoset (PresentedGroup.mk stRels (FreeGroup.of s)⁻¹ * qVec w)
          (qVec (act3 (pi3 (PresentedGroup.mk stRels (FreeGroup.of s)⁻¹)) w)) := by
      intro a b hab hs; subst hs
      have h1 : PresentedGroup.mk stRels (FreeGroup.of (sl3GenIdx a b hab))⁻¹ = xg a b hab ^ (-1 : ℤ) := by
        rw [map_inv, zpow_neg_one]; rfl
      have h2 : pi3 (xg a b hab ^ (-1 : ℤ)) = E a b hab (-1) := by
        rw [map_zpow, pi3_xg, E_zpow]
      rw [h1, h2]
      exact H_E_all hw a b hab (-1) (Or.inr rfl)
    cases s with
    | e01 => exact hinv 0 1 (by decide) rfl
    | e10 => exact hinv 1 0 (by decide) rfl
    | e02 => exact hinv 0 2 (by decide) rfl
    | e20 => exact hinv 2 0 (by decide) rfl
    | e12 => exact hinv 1 2 (by decide) rfl
    | e21 => exact hinv 2 1 (by decide) rfl
  | mul a b iha ihb =>
    rw [map_mul, map_mul, act3_mul, mul_assoc]
    exact (SameCoset.mul_left _ (ihb hw)).trans (iha (isPrim_act3 hw _))

theorem pi3_injective : Function.Injective pi3 := by
  rw [injective_iff_map_eq_one]
  intro g hg
  have hprim : isPrim e0 := ⟨![1, 0, 0], by simp [e0]⟩
  have he0 : qVec e0 = 1 := by
    rw [qVec_of_norm1 (by decide)]
    simp [wOfNorm1, e0, wOfUnit]
  have hc := H_gen_all g hprim
  rw [hg, act3_one, he0, mul_one] at hc
  have hgQ0 : g ∈ Q0 := by simpa [SameCoset] using inv_mem hc
  exact pi3_injective_on_Q0 hgQ0 hg


lemma pi3_surjective : Function.Surjective pi3 := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← OMASolution_mo_376772_H2.closure_EGenSet_eq_top,
    Subgroup.closure_le]
  rintro _ ⟨i, j, hij, rfl⟩
  exact ⟨xg i j hij, pi3_xg i j hij⟩

noncomputable def sl3PresEquiv : SL3Pres ≃* SL3Z :=
  MulEquiv.ofBijective pi3 ⟨pi3_injective, pi3_surjective⟩

theorem sl3z_isFinitelyPresented : Group.IsFinitelyPresented SL3Z := by
  have : Finite stRels := stRels_finite.to_subtype
  exact Group.IsFinitelyPresented.equiv sl3PresEquiv

end OMASolution_mo_376772_H2_FP

theorem OMA.solution : OMA.R_mo_376772_R1.H2 :=
  ⟨OMASolution_mo_376772_H2.SL3Z, inferInstance,
   OMASolution_mo_376772_H2.sl3z_infinite,
   OMASolution_mo_376772_H2.sl3z_residuallyFinite,
   OMASolution_mo_376772_H2_FP.sl3z_isFinitelyPresented,
   OMASolution_mo_376772_H2.sl3z_fab⟩
