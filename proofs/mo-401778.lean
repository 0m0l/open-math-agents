import OMAStatements.S_mo_401778
import Mathlib

-- Adapted from the Apache-2.0 open batch PR #191930 by xor2k.

namespace OMA.P_mo_401778

open S_mo_401778 Matrix Polynomial
open scoped BigOperators

private theorem pow_apply_eq_zero {n : ℕ} (A : Mat n ℕ) (hA : Ordered A) :
    ∀ (k : ℕ) (i j : Fin n), j.val < i.val + k → (A ^ k) i j = 0 := by
  intro k
  induction k with
  | zero =>
    intro i j h
    rw [pow_zero, one_apply_ne]
    exact Fin.ne_of_gt h
  | succ k ih =>
    intro i j hij
    rw [pow_succ, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro l _
    by_cases h : l.val < i.val + k
    · simp [ih i l h]
    · have h' : j ≤ l := by
        change j.val ≤ l.val
        omega
      simp [hA l j h']

private theorem cartan_diag {n : ℕ} (A : Mat n ℕ) (hA : Ordered A) (i : Fin n) :
    cartan A i i = 1 := by
  rw [cartan, Matrix.sum_apply, Finset.sum_eq_single 0]
  · simp
  · intro l _ hl
    exact pow_apply_eq_zero A hA l i i (by omega)
  · simp

private theorem cartan_left_inverse {n : ℕ} (A : Mat n ℕ) (hA : Ordered A) :
    (1 - integral A) * integral (cartan A) = 1 := by
  have hp : A ^ (n + 1) = 0 := by
    ext i j
    exact pow_apply_eq_zero A hA _ i j (by have := j.isLt; omega)
  have hc : integral (cartan A) = ∑ l ∈ Finset.range (n + 1), (integral A) ^ l := by
    change (Nat.castRingHom ℤ).mapMatrix (cartan A) = _
    rw [cartan, map_sum]
    exact Finset.sum_congr rfl fun l _ => map_pow (Nat.castRingHom ℤ).mapMatrix A l
  have hp' : (integral A) ^ (n + 1) = 0 := by
    change ((Nat.castRingHom ℤ).mapMatrix A) ^ (n + 1) = 0
    rw [← map_pow, hp, map_zero]
  rw [hc, mul_neg_geom_sum, hp', sub_zero]

private theorem cartan_inverse {n : ℕ} (A : Mat n ℕ) (hA : Ordered A) :
    (integral (cartan A))⁻¹ = 1 - integral A :=
  Matrix.inv_eq_left_inv (cartan_left_inverse A hA)

private def entryBound (d : List (ℕ × Bool)) : ℕ :=
  (d.length - 1) + (d.getD (d.length - 2) (0, false)).1

private theorem coefficientData_length (p : ℤ[X]) :
    (coefficientData p).length = p.natDegree + 1 := by simp [coefficientData]

private theorem coefficientData_getD (p : ℤ[X]) (k : ℕ) (hk : k ≤ p.natDegree) :
    (coefficientData p).getD k (0, false) =
      ((p.coeff k).natAbs, decide (p.coeff k < 0)) := by
  have hk' : k < (coefficientData p).length := by rw [coefficientData_length]; omega
  rw [List.getD_eq_getElem _ _ hk']
  simp [coefficientData]

/-- The diagonal of the Cartan matrix is one, and each summand in the trace
correction is the product of an arrow multiplicity and a path count. -/
private theorem bound_realization (p : ℤ[X]) (A : Mat p.natDegree ℕ)
    (hA : realizes p A) (i j : Fin p.natDegree) :
    A i j ≤ entryBound (coefficientData p) := by
  let n := p.natDegree
  have hn : 0 < n := hA.2.1.1
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let C := integral (cartan A)
  let U := integral A
  have htrace : trace (coxeter A) = -(n : ℤ) + ∑ a, ∑ b, U a b * C a b := by
    rw [coxeter, cartan_inverse A hA.1, sub_mul, one_mul, neg_sub,
      trace_sub, trace_transpose]
    have hC : trace C = (n : ℤ) := by
      simp [Matrix.trace, C, integral, cartan_diag A hA.1, n]
    rw [hC, sub_eq_neg_add]
    simp [Matrix.trace, Matrix.mul_apply, U, C]
  have hcoeff : trace (coxeter A) = -p.coeff (n - 1) := by
    have hp : (coxeter A).charpoly = p := hA.2.2
    simpa [hp, n] using Matrix.trace_eq_neg_charpoly_coeff (coxeter A)
  have hcartan : A i j ≤ cartan A i j := by
    rw [cartan, Matrix.sum_apply]
    have h := Finset.single_le_sum (f := fun l => (A ^ l) i j)
      (fun l _ => Nat.zero_le _) (Finset.mem_range.mpr (show 1 < n + 1 by omega))
    simpa only [pow_one] using h
  have hnonneg (a b : Fin n) : 0 ≤ U a b * C a b := by
    change 0 ≤ (A a b : ℤ) * (cartan A a b : ℤ)
    positivity
  have hterm : U i j * C i j ≤ ∑ a, ∑ b, U a b * C a b :=
    (Finset.single_le_sum (fun b _ => hnonneg i b) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => hnonneg a b)
        (Finset.mem_univ i))
  have hentry : (A i j : ℤ) ≤ U i j * C i j := by
    change (A i j : ℤ) ≤ (A i j : ℤ) * (cartan A i j : ℤ)
    by_cases hz : A i j = 0
    · simp [hz]
    · have hp : (1 : ℤ) ≤ (cartan A i j : ℤ) := by omega
      simpa using mul_le_mul_of_nonneg_left hp (Int.natCast_nonneg (A i j))
  have hb : -(p.coeff (n - 1)) ≤ ((p.coeff (n - 1)).natAbs : ℤ) := by omega
  have he := hentry.trans hterm
  unfold entryBound
  rw [coefficientData_length, show n + 1 - 1 = n by omega,
    show n + 1 - 2 = n - 1 by omega,
    coefficientData_getD p _ (by dsimp [n]; omega)]
  omega

/-- Multiplication by the transpose of the inverse Cartan matrix reduces the
characteristic determinant to the adjacency matrix and its transpose. -/
private theorem polynomial_eval {n : ℕ} (A : Mat n ℕ) (hA : Ordered A) (t : ℤ) :
    (polynomial A).eval t =
      (t • (1 - integral A)ᵀ + (1 - integral A)).det := by
  let C := integral (cartan A)
  let U := (1 : Mat n ℤ) - integral A
  have hU : U * C = 1 := cartan_left_inverse A hA
  have hdet : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular]
    · simp [U, integral, hA _ _ le_rfl]
    · intro i j h
      change j < i at h
      simp [U, integral, hA i j h.le, show i ≠ j from ne_of_gt h]
  have hT : Cᵀ * Uᵀ = 1 := by rw [← transpose_mul, hU, transpose_one]
  rw [polynomial, Matrix.eval_charpoly, coxeter, cartan_inverse A hA, sub_neg_eq_add]
  change (Matrix.scalar (Fin n) t + U * Cᵀ).det = _
  have hm : (Matrix.scalar (Fin n) t + U * Cᵀ) * Uᵀ = t • Uᵀ + U := by
    rw [add_mul, Matrix.mul_assoc, hT, mul_one]
    rw [Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul]
  rw [← hm, det_mul, det_transpose, hdet, mul_one]

private abbrev Grid (α : Type) := List (List α)
private abbrev Raw := Grid ℕ

private def tab {α : Type} (n : ℕ) (f : ℕ → α) : List α := (List.range n).map f

private theorem tab_eq {α : Type} (n : ℕ) (f : ℕ → α) :
    tab n f = List.ofFn (fun i : Fin n => f i) := by
  apply List.ext_getElem
  · simp [tab]
  · intro i hi hj
    simp [tab]

private theorem tab_get {α : Type} {n i : ℕ} {f : ℕ → α} (d : α) (hi : i < n) :
    (tab n f).getD i d = f i := by
  rw [tab_eq, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_ofFn]

private def square {α : Type} (n : ℕ) (f : ℕ → ℕ → α) : Grid α :=
  tab n fun i => tab n (f i)

private def atEntry {α : Type} (d : α) (m : Grid α) (i j : ℕ) : α :=
  (m.getD i []).getD j d

private theorem square_get {α : Type} {n i j : ℕ} {f : ℕ → ℕ → α} (d : α)
    (hi : i < n) (hj : j < n) : atEntry d (square n f) i j = f i j := by
  rw [atEntry, square, tab_get [] hi, tab_get d hj]

private def pack {n : ℕ} (A : Mat n ℕ) : Raw :=
  List.ofFn fun i => List.ofFn (A i)

private def unpack (n : ℕ) (a : Raw) : Mat n ℕ := fun i j => atEntry 0 a i j

@[simp] private theorem unpack_pack {n : ℕ} (A : Mat n ℕ) : unpack n (pack A) = A := by
  ext i j
  simp [unpack, pack, atEntry]

private def words {α : Type} (xs : List α) : ℕ → List (List α)
  | 0 => [[]]
  | k + 1 => xs.flatMap fun x => (words xs k).map (List.cons x)

private theorem mem_words {α : Type} {xs : List α} {l : List α} {k : ℕ} :
    l ∈ words xs k ↔ l.length = k ∧ ∀ x ∈ l, x ∈ xs := by
  induction k generalizing l with
  | zero => cases l <;> simp [words]
  | succ k ih =>
    cases l with
    | nil => simp [words]
    | cons x l => simp [words, ih, and_assoc, and_left_comm, and_comm]

private def allMatrices (n bound : ℕ) : List Raw :=
  words (words (List.range (bound + 1)) n) n

private theorem pack_mem {n bound : ℕ} {A : Mat n ℕ} (h : ∀ i j, A i j ≤ bound) :
    pack A ∈ allMatrices n bound := by
  simp [pack, allMatrices, mem_words, List.mem_ofFn, h]

private theorem pack_unpack {n b : ℕ} {a : Raw} (ha : a ∈ allMatrices n b) :
    pack (unpack n a) = a := by
  have ⟨hl, hr⟩ := mem_words.mp ha
  apply List.ext_getElem
  · simpa [pack] using hl.symm
  · intro i hi hi'
    have hrow := (mem_words.mp (hr a[i] (List.getElem_mem hi'))).1
    have hi'' : i < n := by simpa [hl] using hi'
    simp only [pack, List.getElem_ofFn]
    apply List.ext_getElem
    · simpa using hrow.symm
    · intro j hj hj'
      simp only [List.getElem_ofFn, unpack, atEntry, List.getD_eq_getElem _ _ hi',
        List.getD_eq_getElem _ _ hj']

/-- Integer arithmetic represented by differences of pairs of natural numbers. -/
private abbrev Signed := ℕ × ℕ

private def value (a : Signed) : ℤ := (a.1 : ℤ) - a.2
private def sAdd (a b : Signed) : Signed := (a.1 + b.1, a.2 + b.2)
private def sNeg (a : Signed) : Signed := (a.2, a.1)
private def sMul (a b : Signed) : Signed := (a.1 * b.1 + a.2 * b.2, a.1 * b.2 + a.2 * b.1)
private def sEq (a b : Signed) : Bool := (a.1 + b.2 == b.1 + a.2)

@[simp] private theorem value_add (a b : Signed) :
    value (sAdd a b) = value a + value b := by simp [value, sAdd]; ring

@[simp] private theorem value_neg (a : Signed) : value (sNeg a) = -value a := by
  simp [sNeg, value]

@[simp] private theorem value_mul (a b : Signed) :
    value (sMul a b) = value a * value b := by simp [value, sMul]; ring

@[simp] private theorem sEq_true (a b : Signed) : sEq a b = true ↔ value a = value b := by
  simp [sEq, value]; omega

private def sSum (l : List Signed) : Signed := l.foldr sAdd (0, 0)

private theorem value_sum (l : List Signed) : value (sSum l) = (l.map value).sum := by
  induction l with
  | nil => simp [sSum, value]
  | cons _ l ih =>
    simp only [sSum, List.foldr_cons, value_add, List.map_cons, List.sum_cons]
    rw [← ih]
    rfl

private theorem value_tab_sum (n : ℕ) (f : ℕ → Signed) :
    value (sSum (tab n f)) = ∑ i : Fin n, value (f i) := by
  simp [value_sum, tab_eq, List.map_ofFn, List.sum_ofFn]

private def coeffPair (a : ℕ × Bool) : Signed := if a.2 then (0, a.1) else (a.1, 0)

private theorem value_coeffPair (z : ℤ) :
    value (coeffPair (z.natAbs, decide (z < 0))) = z := by
  cases z with
  | ofNat n => simp [value, coeffPair, show ¬ (n : ℤ) < 0 by omega]
  | negSucc n =>
    simp [value, coeffPair]
    omega

private def evalData (d : List (ℕ × Bool)) (t : ℕ) : Signed :=
  sSum (tab d.length fun i => sMul (coeffPair (d.getD i (0, false))) (t ^ i, 0))

private theorem evalData_correct (p : ℤ[X]) (t : ℕ) :
    value (evalData (coefficientData p) t) = p.eval (t : ℤ) := by
  rw [evalData, coefficientData_length, value_tab_sum]
  conv_rhs => rw [p.as_sum_range, eval_finsetSum, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [value_mul, coefficientData_getD p i (Nat.le_of_lt_succ i.isLt), value_coeffPair,
    eval_monomial]
  simp [value, mul_comm]

private def minorCode (n : ℕ) (m : Grid Signed) (j : ℕ) : Grid Signed :=
  square n fun i k => atEntry (0, 0) m (i + 1) (if k < j then k else k + 1)

private def signedTerm (m : Grid Signed) (j : ℕ) (v : Signed) : Signed :=
  let w := sMul (atEntry (0, 0) m 0 j) v
  if j % 2 == 0 then w else sNeg w

private def detCode : ℕ → Grid Signed → Signed
  | 0, _ => (1, 0)
  | n + 1, m => sSum (tab (n + 1) fun j => signedTerm m j (detCode n (minorCode n m j)))

private theorem minor_index {n : ℕ} (j : Fin (n + 1)) (k : Fin n) :
    ((j.succAbove k : Fin (n + 1)) : ℕ) = if k.val < j.val then k.val else k.val + 1 := by
  by_cases h : k.val < j.val
  · rw [if_pos h, Fin.succAbove_of_castSucc_lt _ _ h]
    rfl
  · rw [if_neg h, Fin.succAbove_of_le_castSucc _ _ (Nat.le_of_not_gt h)]
    rfl

private theorem value_signedTerm (m : Grid Signed) (j : ℕ) (v : Signed) :
    value (signedTerm m j v) =
      (-1 : ℤ) ^ j * value (atEntry (0, 0) m 0 j) * value v := by
  have hpar (h : ¬ j % 2 = 0) : j = 2 * (j / 2) + 1 := by omega
  by_cases h : j % 2 = 0
  · have he : j = 2 * (j / 2) := by omega
    rw [show (-1 : ℤ) ^ j = 1 by conv_lhs => rw [he]; simp [pow_mul]]
    simp [signedTerm, h]
  · rw [show (-1 : ℤ) ^ j = -1 by conv_lhs => rw [hpar h]; simp [pow_add, pow_mul]]
    simp [signedTerm, h, neg_mul]

private theorem detCode_correct (n : ℕ) (m : Grid Signed) :
    value (detCode n m) =
      (Matrix.of fun i j : Fin n => value (atEntry (0, 0) m i j)).det := by
  induction n generalizing m with
  | zero => simp [detCode, value]
  | succ n ih =>
    rw [detCode, value_tab_sum, Matrix.det_succ_row_zero]
    apply Finset.sum_congr rfl
    intro j _
    rw [value_signedTerm, ih]
    congr 1
    apply congrArg Matrix.det
    ext i k
    simp [minorCode, square_get, minor_index]

private def evalMatrix (n : ℕ) (a : Raw) (t : ℕ) : Grid Signed :=
  square n fun i j =>
    sAdd (sMul (t, 0) (if i == j then 1 else 0, atEntry 0 a j i))
      (if i == j then 1 else 0, atEntry 0 a i j)

private theorem evalMatrix_correct (n : ℕ) (a : Raw) (t : ℕ) :
    value (detCode n (evalMatrix n a t)) =
      ((t : ℤ) • (1 - integral (unpack n a))ᵀ + (1 - integral (unpack n a))).det := by
  rw [detCode_correct]
  apply congrArg Matrix.det
  ext i j
  rw [Matrix.of_apply]
  rw [evalMatrix, square_get _ i.isLt j.isLt, value_add, value_mul]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply, Matrix.sub_apply,
    smul_eq_mul]
  by_cases h : i = j
  · subst j
    simp [unpack, integral, value]
  · have h' : i.val ≠ j.val := fun h' => h (Fin.val_injective h')
    simp [h, Ne.symm h, h', unpack, integral, value]

private def allN (n : ℕ) (f : ℕ → Bool) : Bool := (List.range n).all f
private def anyN (n : ℕ) (f : ℕ → Bool) : Bool := (List.range n).any f

@[simp] private theorem allN_true {n : ℕ} {f : ℕ → Bool} :
    allN n f = true ↔ ∀ i : Fin n, f i = true := by
  simp only [allN, List.all_eq_true, List.mem_range]
  exact ⟨fun h i => h i i.isLt, fun h i hi => h ⟨i, hi⟩⟩

@[simp] private theorem anyN_true {n : ℕ} {f : ℕ → Bool} :
    anyN n f = true ↔ ∃ i : Fin n, f i = true := by
  simp only [anyN, List.any_eq_true, List.mem_range]
  exact ⟨fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, h⟩, fun ⟨i, h⟩ => ⟨i, i.isLt, h⟩⟩

private def orderedTest (n : ℕ) (a : Raw) : Bool :=
  allN n fun i => allN n fun j => !decide (j ≤ i) || (atEntry 0 a i j == 0)

private theorem orderedTest_true (n : ℕ) (a : Raw) :
    orderedTest n a = true ↔ Ordered (unpack n a) := by
  classical
  simp only [orderedTest, allN_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, beq_iff_eq, Ordered]
  exact forall_congr' fun i => forall_congr' fun j => by
    change (¬ j ≤ i ∨ unpack n a i j = 0) ↔ _
    tauto

private def crosses (n : ℕ) (a : Raw) (s : List ℕ) : Bool :=
  anyN n fun i => s.contains i && anyN n fun j => !s.contains j &&
    (!(atEntry 0 a i j == 0) || !(atEntry 0 a j i == 0))

private def connectedTest (n : ℕ) (a : Raw) : Bool :=
  !(n == 0) && (List.range n).sublists.all fun s =>
    s.isEmpty || allN n (fun i => s.contains i) || crosses n a s

private theorem connectedTest_true (n : ℕ) (a : Raw) :
    connectedTest n a = true ↔ Connected (unpack n a) := by
  classical
  simp only [connectedTest, Connected, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    beq_eq_false_iff_ne, List.all_eq_true, allN_true, List.contains_iff_mem,
    crosses, anyN_true, List.isEmpty_iff, unpack]
  rw [Nat.pos_iff_ne_zero]
  constructor
  · rintro ⟨hn, h⟩
    refine ⟨hn, ?_⟩
    intro S hS hproper
    let s := (List.range n).filter fun i => decide (i ∈ S.map Fin.valEmbedding)
    have hs (i : Fin n) : i.val ∈ s ↔ i ∈ S := by simp [s, Finset.mem_map, Fin.valEmbedding, Fin.val_inj]
    have hm : s ∈ (List.range n).sublists := List.mem_sublists.mpr List.filter_sublist
    rcases h s hm with (hempty | hfull) | hcross
    · obtain ⟨i, hi⟩ := hS
      have hh := (hs i).mpr hi
      simp [hempty] at hh
    · exact (hproper (Finset.eq_univ_of_forall fun i => (hs i).mp (hfull i))).elim
    · obtain ⟨i, hi, j, hj, hij⟩ := hcross
      refine ⟨i, (hs i).mp hi, j, ?_, hij⟩
      simpa [List.contains_eq_mem, hs j] using hj
  · rintro ⟨hn, h⟩
    refine ⟨hn, ?_⟩
    intro s hsub
    by_cases hnil : s = []
    · exact Or.inl (Or.inl hnil)
    by_cases hfull : ∀ i : Fin n, i.val ∈ s
    · exact Or.inl (Or.inr hfull)
    · right
      let S : Finset (Fin n) := Finset.univ.filter fun i => i.val ∈ s
      have hs (i : Fin n) : i ∈ S ↔ i.val ∈ s := by simp [S]
      have hSn : S.Nonempty := by
        obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil s hnil
        have hi' := (List.mem_sublists.mp hsub).subset hi
        exact ⟨⟨i, List.mem_range.mp hi'⟩, (hs _).mpr hi⟩
      have hSp : S ≠ Finset.univ := by
        intro he
        exact hfull fun i => (hs i).mp (he ▸ Finset.mem_univ i)
      obtain ⟨i, hi, j, hj, hij⟩ := h S hSn hSp
      refine ⟨i, (hs i).mp hi, j, ?_, hij⟩
      simpa [List.contains_eq_mem, hs j] using hj

private def polyTest (n : ℕ) (a : Raw) (d : List (ℕ × Bool)) : Bool :=
  allN (n + 1) fun t => sEq (detCode n (evalMatrix n a t)) (evalData d t)

private theorem polyTest_true (p : ℤ[X]) (a : Raw)
    (h : Ordered (unpack p.natDegree a)) :
    polyTest p.natDegree a (coefficientData p) = true ↔
      polynomial (unpack p.natDegree a) = p := by
  simp only [polyTest, allN_true, sEq_true, evalMatrix_correct, evalData_correct,
    ← polynomial_eval _ h]
  refine ⟨fun he => ?_, fun he => by simp [he]⟩
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq (f := fun i : Fin (p.natDegree + 1) =>
    (i.val : ℤ))
  · intro i j hij
    exact Fin.val_injective (Int.natCast_inj.mp hij)
  · exact he
  · simp [polynomial, Matrix.charpoly_natDegree_eq_dim]

private def candidates (d : List (ℕ × Bool)) : List Raw :=
  let n := d.length - 1
  (allMatrices n (entryBound d)).filter fun a =>
    orderedTest n a && connectedTest n a && polyTest n a d

private theorem candidate_realizes (p : ℤ[X]) {a : Raw}
    (ha : a ∈ candidates (coefficientData p)) : realizes p (unpack p.natDegree a) := by
  have ht := (List.mem_filter.mp (show a ∈ (allMatrices p.natDegree
      (entryBound (coefficientData p))).filter (fun a =>
        orderedTest p.natDegree a && connectedTest p.natDegree a &&
          polyTest p.natDegree a (coefficientData p)) by
    simpa [candidates, coefficientData_length] using ha)).2
  simp only [Bool.and_eq_true] at ht
  have ho := (orderedTest_true _ _).mp ht.1.1
  exact ⟨ho, (connectedTest_true _ _).mp ht.1.2, (polyTest_true p a ho).mp ht.2⟩

private theorem candidate_bound (p : ℤ[X]) {a : Raw}
    (ha : a ∈ candidates (coefficientData p)) :
    a ∈ allMatrices p.natDegree (entryBound (coefficientData p)) := by
  simpa [candidates, coefficientData_length] using List.mem_of_mem_filter ha

private theorem pack_candidate (p : ℤ[X]) (A : Mat p.natDegree ℕ) (hA : realizes p A) :
    pack A ∈ candidates (coefficientData p) := by
  have ho : Ordered (unpack p.natDegree (pack A)) := by simpa using hA.1
  have hc : Connected (unpack p.natDegree (pack A)) := by simpa using hA.2.1
  have hp : polynomial (unpack p.natDegree (pack A)) = p := by simpa using hA.2.2
  simpa only [candidates, coefficientData_length, Nat.add_sub_cancel, List.mem_filter,
    Bool.and_eq_true] using
    And.intro (pack_mem (bound_realization p A hA))
      (And.intro ⟨(orderedTest_true _ _).mpr ho, (connectedTest_true _ _).mpr hc⟩
        ((polyTest_true p (pack A) ho).mpr hp))

private def buildData (d : List (ℕ × Bool)) : List ℕ :=
  ((candidates d).head?.getD []).flatten

private theorem buildData_correct (p : ℤ[X]) (h : ∃ A, realizes p A) :
    ∃ A, realizes p A ∧ entries A = buildData (coefficientData p) := by
  obtain ⟨A, hA⟩ := h
  have hm := pack_candidate p A hA
  cases hc : candidates (coefficientData p) with
  | nil => simp [hc] at hm
  | cons a l =>
    have ha : a ∈ candidates (coefficientData p) := by simp [hc]
    refine ⟨unpack p.natDegree a, candidate_realizes p ha, ?_⟩
    change (pack (unpack p.natDegree a)).flatten = _
    rw [pack_unpack (candidate_bound p ha)]
    simp [buildData, hc]

private def Step {n : ℕ} (U V : Mat n ℕ) : Prop :=
  (∃ σ : Equiv.Perm (Fin n), ∀ i j, V i j = U (σ i) (σ j)) ∨
    (∃ v, ((∀ w, U v w = 0) ∨ (∀ w, U w v = 0)) ∧
      ∀ i j, V i j = if i = v ∨ j = v then U j i else U i j)

private theorem step_bound {n b : ℕ} {U V : Mat n ℕ}
    (h : Step U V) (hb : ∀ i j, U i j ≤ b) : ∀ i j, V i j ≤ b := by
  intro i j
  rcases h with ⟨σ, hσ⟩ | ⟨v, _, hv⟩
  · rw [hσ]; exact hb _ _
  · rw [hv]; split <;> apply hb

private theorem unpack_bound {n b : ℕ} {a : Raw} (ha : a ∈ allMatrices n b) :
    ∀ i j, unpack n a i j ≤ b := by
  intro i j
  have ⟨hl, hr⟩ := mem_words.mp ha
  have hi : i.val < a.length := hl.symm ▸ i.isLt
  have ⟨hrow, hc⟩ := mem_words.mp (hr a[i.val] (List.getElem_mem hi))
  have hj : j.val < a[i.val].length := hrow.symm ▸ j.isLt
  have hx := hc a[i.val][j.val] (List.getElem_mem hj)
  rw [List.mem_range] at hx
  simpa only [unpack, atEntry, List.getD_eq_getElem _ _ hi,
    List.getD_eq_getElem _ _ hj] using Nat.lt_succ_iff.mp hx

private def permTest (n : ℕ) (u v : Raw) : Bool :=
  (words (List.range n) n).any fun s =>
    allN n (fun i => anyN n fun j => s.getD j 0 == i) &&
      allN n fun i => allN n fun j =>
        atEntry 0 v i j == atEntry 0 u (s.getD i 0) (s.getD j 0)

private theorem permTest_true (n : ℕ) (u v : Raw) :
    permTest n u v = true ↔
      ∃ σ : Equiv.Perm (Fin n), ∀ i j, unpack n v i j = unpack n u (σ i) (σ j) := by
  simp only [permTest, List.any_eq_true, allN_true, anyN_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨s, hs, hsurj, he⟩
    have ⟨hl, hr⟩ := mem_words.mp hs
    have hlt (i : Fin n) : s.getD i.val 0 < n := by
      have hi : i.val < s.length := hl.symm ▸ i.isLt
      rw [List.getD_eq_getElem _ _ hi, ← List.mem_range]
      exact hr _ (List.getElem_mem hi)
    let f (i : Fin n) : Fin n := ⟨s.getD i.val 0, hlt i⟩
    have hf : Function.Surjective f := fun i =>
      let ⟨j, hj⟩ := hsurj i
      ⟨j, Fin.val_injective hj⟩
    exact ⟨Equiv.ofBijective f (Finite.surjective_iff_bijective.mp hf), he⟩
  · rintro ⟨σ, hσ⟩
    let s := List.ofFn fun i : Fin n => (σ i).val
    have hs (i : Fin n) : s.getD i.val 0 = (σ i).val := by simp [s]
    refine ⟨s, ?_, ?_, ?_⟩
    · simp [s, mem_words, List.mem_ofFn]
    · intro i
      obtain ⟨j, hj⟩ := σ.surjective i
      exact ⟨j, by rw [hs, hj]⟩
    · intro i j
      rw [hs, hs]
      exact hσ i j

private def reflectTest (n : ℕ) (u v : Raw) : Bool :=
  anyN n fun k =>
    (allN n (fun w => atEntry 0 u k w == 0) || allN n (fun w => atEntry 0 u w k == 0)) &&
      allN n fun i => allN n fun j =>
        atEntry 0 v i j == (if (i == k) || (j == k) then atEntry 0 u j i else atEntry 0 u i j)

private theorem reflectTest_true (n : ℕ) (u v : Raw) :
    reflectTest n u v = true ↔
      ∃ k : Fin n, ((∀ w, unpack n u k w = 0) ∨ (∀ w, unpack n u w k = 0)) ∧
        ∀ i j, unpack n v i j =
          if i = k ∨ j = k then unpack n u j i else unpack n u i j := by
  simp [reflectTest, unpack, Fin.val_inj]

private def stepTest (n : ℕ) (u v : Raw) : Bool := permTest n u v || reflectTest n u v

private theorem stepTest_true (n : ℕ) (u v : Raw) :
    stepTest n u v = true ↔ Step (unpack n u) (unpack n v) := by
  simp only [stepTest, Bool.or_eq_true, permTest_true, reflectTest_true, Step]

private def closedTest (n : ℕ) (u s : List Raw) : Bool :=
  u.all fun a => !(s.contains a) ||
    u.all fun b => !stepTest n a b || s.contains b

/-- A vertex lies in the reflexive transitive closure from a given vertex
exactly when it belongs to every closed subset containing that vertex. -/
private def reachTest (n : ℕ) (u : List Raw) (a b : Raw) : Bool :=
  u.sublists.all fun s => !(s.contains a) || !closedTest n u s || s.contains b

private theorem closedTest_true (n : ℕ) (u s : List Raw) :
    closedTest n u s = true ↔
      ∀ a ∈ u, a ∈ s → ∀ b ∈ u, Step (unpack n a) (unpack n b) → b ∈ s := by
  classical
  simp only [closedTest, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true_eq_eq_false,
    List.contains_eq_mem, ← Bool.eq_false_eq_not_eq_true, stepTest_true,
    decide_eq_true_eq, or_iff_not_imp_left, not_not]

private theorem reachTest_true {n b : ℕ} {A B : Mat n ℕ}
    (hA : ∀ i j, A i j ≤ b) (hB : ∀ i j, B i j ≤ b) :
    reachTest n (allMatrices n b) (pack A) (pack B) = true ↔ sameClass A B := by
  classical
  let u := allMatrices n b
  have ha : pack A ∈ u := pack_mem hA
  have hb : pack B ∈ u := pack_mem hB
  change reachTest n u (pack A) (pack B) = true ↔ Relation.ReflTransGen Step A B
  simp only [reachTest, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true_eq_eq_false,
    ← Bool.eq_false_eq_not_eq_true, List.contains_iff_mem, closedTest_true]
  constructor
  · intro h
    let s := u.filter fun a => decide (Relation.ReflTransGen Step A (unpack n a))
    have hsub : s ∈ u.sublists := List.mem_sublists.mpr List.filter_sublist
    have hmem {a : Raw} : a ∈ s ↔ a ∈ u ∧ Relation.ReflTransGen Step A (unpack n a) := by
      simp [s]
    have hsa : pack A ∈ s := hmem.mpr ⟨ha, by rw [unpack_pack]⟩
    have hsc : ∀ a ∈ u, a ∈ s → ∀ b ∈ u, Step (unpack n a) (unpack n b) → b ∈ s := by
      intro a _ has b hbu he
      exact hmem.mpr ⟨hbu, (hmem.mp has).2.tail he⟩
    rcases h s hsub with (hna | hnc) | hbs
    · exact (hna hsa).elim
    · exact (hnc hsc).elim
    · simpa using (hmem.mp hbs).2
  · intro h s _
    by_cases hsa : pack A ∈ s
    · by_cases hsc : ∀ a ∈ u, a ∈ s → ∀ b ∈ u, Step (unpack n a) (unpack n b) → b ∈ s
      · right
        suffices pack B ∈ u ∧ pack B ∈ s from this.2
        clear hB hb
        induction h with
        | refl => exact ⟨ha, hsa⟩
        | @tail X Y _ hxy ih =>
          have hy : pack Y ∈ u := pack_mem (step_bound hxy (by
            simpa using unpack_bound ih.1))
          exact ⟨hy, hsc (pack X) ih.1 ih.2 (pack Y) hy (by simpa using hxy)⟩
      · exact Or.inl (Or.inr hsc)
    · exact Or.inl (Or.inl hsa)

private def classifyData (d : List (ℕ × Bool)) : Bool :=
  let n := d.length - 1
  let u := allMatrices n (entryBound d)
  let c := candidates d
  c.all fun a => c.all fun b => reachTest n u a b

private theorem classifyData_correct (p : ℤ[X]) :
    classifyData (coefficientData p) = true ↔
      ∀ A B, realizes p A → realizes p B → sameClass A B := by
  simp only [classifyData, coefficientData_length, Nat.add_sub_cancel, List.all_eq_true]
  constructor
  · intro h A B hA hB
    exact (reachTest_true (bound_realization p A hA) (bound_realization p B hB)).mp
      (h _ (pack_candidate p A hA) _ (pack_candidate p B hB))
  · intro h a ha b hb
    have hau := candidate_bound p ha
    have hbu := candidate_bound p hb
    rw [← pack_unpack hau, ← pack_unpack hbu]
    exact (reachTest_true (unpack_bound hau) (unpack_bound hbu)).mpr
      (h _ _ (candidate_realizes p ha) (candidate_realizes p hb))

section PrimitiveRecursion

open Primrec

private theorem pr_beq {α : Type} [Primcodable α] [BEq α] [LawfulBEq α] :
    Primrec₂ (fun a b : α => a == b) := by
  classical
  refine (Primrec.eq (α := α)).decide.of_eq ?_
  intro a b
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, beq_iff_eq]

private theorem pr_pow : Primrec₂ (fun a b : ℕ => a ^ b) :=
  Primrec₂.unpaired'.mp Nat.Primrec.pow

private theorem pr_bool_ite {α β : Type} [Primcodable α] [Primcodable β]
    {c : α → Bool} {f g : α → β} (hc : Primrec c) (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => if c a then f a else g a) :=
  (Primrec.cond hc hf hg).of_eq fun a => by cases c a <;> rfl

private theorem pr_lt_ite {α β : Type} [Primcodable α] [Primcodable β]
    {f g : α → ℕ} {u v : α → β} (hf : Primrec f) (hg : Primrec g)
    (hu : Primrec u) (hv : Primrec v) :
    Primrec (fun a => if f a < g a then u a else v a) :=
  Primrec.ite (Primrec.nat_lt.comp hf hg) hu hv

private theorem pr_map {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : α → List β} {g : α → β → γ} (hf : Primrec f)
    (hg : Primrec (fun a : α × β => g a.1 a.2)) :
    Primrec (fun a => (f a).map (g a)) :=
  Primrec.list_map hf hg.to₂

private theorem pr_flatMap {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : α → List β} {g : α → β → List γ} (hf : Primrec f)
    (hg : Primrec (fun a : α × β => g a.1 a.2)) :
    Primrec (fun a => (f a).flatMap (g a)) :=
  Primrec.list_flatMap hf hg.to₂

private theorem pr_all {α β : Type} [Primcodable α] [Primcodable β]
    {f : α → List β} {g : α → β → Bool} (hf : Primrec f)
    (hg : Primrec (fun a : α × β => g a.1 a.2)) :
    Primrec (fun a => (f a).all (g a)) :=
  (Primrec.list_foldr hf (.const true)
    (Primrec.and.comp (hg.comp (Primrec.pair Primrec.fst (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun a => by
        induction f a <;> simp [*]

private theorem pr_any {α β : Type} [Primcodable α] [Primcodable β]
    {f : α → List β} {g : α → β → Bool} (hf : Primrec f)
    (hg : Primrec (fun a : α × β => g a.1 a.2)) :
    Primrec (fun a => (f a).any (g a)) :=
  (Primrec.list_foldr hf (.const false)
    (Primrec.or.comp (hg.comp (Primrec.pair Primrec.fst (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun a => by
        induction f a <;> simp [*]

private theorem pr_filter {α β : Type} [Primcodable α] [Primcodable β]
    {f : α → List β} {g : α → β → Bool} (hf : Primrec f)
    (hg : Primrec (fun a : α × β => g a.1 a.2)) :
    Primrec (fun a => (f a).filter (g a)) := by
  have hr : PrimrecRel (fun b a => g a b = true) := by
    refine ⟨fun _ => inferInstance, ?_⟩
    exact (hg.comp (Primrec.pair Primrec.snd Primrec.fst)).of_eq (fun _ => by simp)
  exact (Primrec₂.comp (PrimrecRel.listFilter hr) hf Primrec.id).of_eq (by simp)

private theorem pr_contains {α : Type} [Primcodable α] [BEq α] [LawfulBEq α] :
    Primrec₂ (fun (l : List α) (a : α) => l.contains a) :=
  Primrec₂.mk <| (pr_any (f := fun z : List α × α => z.1)
    (g := fun z b => z.2 == b) Primrec.fst
    ((pr_beq (α := α)).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)).of_eq
      (fun _ => List.contains_eq_any_beq.symm)

private theorem pr_empty {α : Type} [Primcodable α] : Primrec (@List.isEmpty α) :=
  (Primrec.list_casesOn Primrec.id (.const true) (Primrec.const false).to₂).of_eq
    fun l => by cases l <;> rfl

private theorem pr_sAdd : Primrec₂ sAdd :=
  Primrec.pair
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
    (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))

private theorem pr_sMul : Primrec₂ sMul := by
  have a₁ : Primrec (fun a : Signed × Signed => a.1.1) := Primrec.fst.comp Primrec.fst
  have a₂ : Primrec (fun a : Signed × Signed => a.1.2) := Primrec.snd.comp Primrec.fst
  have b₁ : Primrec (fun a : Signed × Signed => a.2.1) := Primrec.fst.comp Primrec.snd
  have b₂ : Primrec (fun a : Signed × Signed => a.2.2) := Primrec.snd.comp Primrec.snd
  exact Primrec.pair
    (Primrec.nat_add.comp (Primrec.nat_mul.comp a₁ b₁) (Primrec.nat_mul.comp a₂ b₂))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp a₁ b₂) (Primrec.nat_mul.comp a₂ b₁))

private theorem pr_sEq : Primrec₂ sEq :=
  pr_beq.comp
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))

private theorem pr_sNeg : Primrec sNeg := Primrec.pair Primrec.snd Primrec.fst

private theorem pr_signedSum : Primrec sSum :=
  Primrec.list_foldr (f := @id (List Signed)) (h := fun _ p => sAdd p.1 p.2)
    Primrec.id (.const (0, 0)) (Primrec₂.mk ((pr_sAdd.comp Primrec.fst Primrec.snd).comp Primrec.snd))

private theorem pr_words {α : Type} [Primcodable α] :
    Primrec₂ (@words α) := by
  refine (Primrec.nat_rec (g := fun xs p => xs.flatMap fun x => p.2.map (List.cons x))
    (Primrec.const [[]]) ?_).of_eq ?_
  · apply Primrec₂.mk
    apply pr_flatMap Primrec.fst
    exact pr_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
  · intro xs n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [words]
      exact congrArg (fun l => xs.flatMap fun x => l.map (List.cons x)) ih

private theorem pr_sublists {α : Type} [Primcodable α] :
    Primrec (@List.sublists α) := by
  refine (Primrec.list_foldr (f := @id (List α))
    (h := fun _ p => p.2.flatMap fun l => [l, p.1 :: l])
    Primrec.id (Primrec.const [[]]) ?_).of_eq ?_
  · apply Primrec₂.mk
    apply pr_flatMap (Primrec.snd.comp Primrec.snd)
    exact Primrec.list_cons.comp Primrec.snd (Primrec.list_cons.comp
      (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)
      (.const []))
  · intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [id_eq] at ih ⊢
      rw [List.foldr_cons, ih, List.sublists_cons, List.bind_eq_flatMap]

private theorem pr_tab {α β : Type} [Primcodable α] [Primcodable β]
    {n : α → ℕ} {f : α → ℕ → β} (hn : Primrec n)
    (hf : Primrec (fun z : α × ℕ => f z.1 z.2)) :
    Primrec (fun z => tab (n z) (f z)) :=
  pr_map (Primrec.list_range.comp hn) hf

private theorem pr_square {α β : Type} [Primcodable α] [Primcodable β]
    {n : α → ℕ} {f : α → ℕ → ℕ → β} (hn : Primrec n)
    (hf : Primrec (fun z : (α × ℕ) × ℕ => f z.1.1 z.1.2 z.2)) :
    Primrec (fun z => square (n z) (f z)) :=
  pr_tab hn (pr_tab (hn.comp Primrec.fst) hf)

private theorem pr_allN {α : Type} [Primcodable α] {n : α → ℕ} {f : α → ℕ → Bool}
    (hn : Primrec n) (hf : Primrec (fun z : α × ℕ => f z.1 z.2)) :
    Primrec (fun z => allN (n z) (f z)) :=
  pr_all (Primrec.list_range.comp hn) hf

private theorem pr_anyN {α : Type} [Primcodable α] {n : α → ℕ} {f : α → ℕ → Bool}
    (hn : Primrec n) (hf : Primrec (fun z : α × ℕ => f z.1 z.2)) :
    Primrec (fun z => anyN (n z) (f z)) :=
  pr_any (Primrec.list_range.comp hn) hf

private theorem pr_atEntry {α β : Type} [Primcodable α] [Primcodable β] (d : β)
    {m : α → Grid β} {i j : α → ℕ} (hm : Primrec m) (hi : Primrec i) (hj : Primrec j) :
    Primrec (fun z => atEntry d (m z) (i z) (j z)) :=
  (Primrec.list_getD d).comp ((Primrec.list_getD []).comp hm hi) hj

private theorem pr_bound : Primrec entryBound := by
  have hlen : Primrec (@List.length (ℕ × Bool)) := Primrec.list_length
  exact Primrec.nat_add.comp (Primrec.nat_sub.comp hlen (.const 1))
    (Primrec.fst.comp ((Primrec.list_getD (0, false)).comp Primrec.id
      (Primrec.nat_sub.comp hlen (.const 2))))

private theorem pr_allMatrices : Primrec₂ allMatrices :=
  pr_words.comp
    (pr_words.comp
      (Primrec.list_range.comp (Primrec.nat_add.comp Primrec.snd (.const 1))) Primrec.fst)
    Primrec.fst

private theorem pr_coeff : Primrec coeffPair :=
  pr_bool_ite Primrec.snd (Primrec.pair (.const 0) Primrec.fst)
    (Primrec.pair Primrec.fst (.const 0))

private theorem pr_evalData : Primrec₂ evalData := by
  apply Primrec₂.mk
  apply pr_signedSum.comp
  apply pr_tab (Primrec.list_length.comp Primrec.fst)
  exact pr_sMul.comp
    (pr_coeff.comp ((Primrec.list_getD (0, false)).comp
      (Primrec.fst.comp Primrec.fst) Primrec.snd))
    (Primrec.pair (pr_pow.comp (Primrec.snd.comp Primrec.fst) Primrec.snd) (.const 0))

private theorem pr_minor {α : Type} [Primcodable α]
    {n : α → ℕ} {m : α → Grid Signed} {j : α → ℕ}
    (hn : Primrec n) (hm : Primrec m) (hj : Primrec j) :
    Primrec (fun z => minorCode (n z) (m z) (j z)) := by
  apply pr_square hn
  exact pr_atEntry (0, 0) (hm.comp (Primrec.fst.comp Primrec.fst))
    (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) (.const 1))
    (pr_lt_ite Primrec.snd (hj.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd
      (Primrec.nat_add.comp Primrec.snd (.const 1)))

private theorem pr_signedTerm {α : Type} [Primcodable α]
    {m : α → Grid Signed} {j : α → ℕ} {s : α → Signed}
    (hm : Primrec m) (hj : Primrec j) (hs : Primrec s) :
    Primrec (fun z => signedTerm (m z) (j z) (s z)) :=
  let hw := pr_sMul.comp (pr_atEntry (0, 0) hm (.const 0) hj) hs
  pr_bool_ite (pr_beq.comp (Primrec.nat_mod.comp hj (.const 2)) (.const 0))
    hw (pr_sNeg.comp hw)

private def detChildren (z : ℕ × Grid Signed) : List (ℕ × Grid Signed) :=
  tab z.1 fun j => (z.1 - 1, minorCode (z.1 - 1) z.2 j)

private def detCombine (z : (ℕ × Grid Signed) × List Signed) : Option Signed :=
  some (if z.1.1 == 0 then (1, 0) else
    sSum (tab z.1.1 fun j => signedTerm z.1.2 j (z.2.getD j (0, 0))))

private theorem pr_det : Primrec₂ detCode := by
  apply Primrec₂.mk
  refine Primrec.nat_omega_rec' _ (m := Prod.fst) (l := detChildren) (g := fun a l => detCombine (a, l))
    Primrec.fst ?_ ?_ ?_ ?_
  · unfold detChildren
    apply pr_tab Primrec.fst
    have hn : Primrec (fun a : (ℕ × Grid Signed) × ℕ => a.1.1 - 1) :=
      Primrec.nat_sub.comp (Primrec.fst.comp Primrec.fst) (.const 1)
    exact Primrec.pair hn (pr_minor hn (Primrec.snd.comp Primrec.fst) Primrec.snd)
  · apply Primrec₂.mk
    unfold detCombine
    have hn : Primrec (fun a : (ℕ × Grid Signed) × List Signed => a.1.1) :=
      Primrec.fst.comp Primrec.fst
    apply Primrec.option_some.comp
    apply pr_bool_ite (pr_beq.comp hn (.const 0)) (.const (1, 0))
    apply pr_signedSum.comp
    apply pr_tab hn
    exact pr_signedTerm (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd
      ((Primrec.list_getD (0, 0)).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
  · rintro ⟨n, m⟩ b hb
    simp only [detChildren, tab, List.mem_map, List.mem_range] at hb
    obtain ⟨j, hj, rfl⟩ := hb
    dsimp
    omega
  · rintro ⟨n, m⟩
    cases n with
    | zero => rfl
    | succ n =>
      have hc : (detChildren (n + 1, m)).map (fun p => detCode p.1 p.2) =
          tab (n + 1) (fun j => detCode n (minorCode n m j)) := by
        simp [detChildren, tab, List.map_map, Function.comp_def]
      rw [hc, detCombine, detCode]
      simp only [Nat.succ_ne_zero, beq_iff_eq, if_false, Option.some.injEq]
      congr 1
      unfold tab
      apply List.map_congr_left
      intro j hj
      congr 1
      exact tab_get (0, 0) (List.mem_range.mp hj)

private theorem pr_evalMatrix {α : Type} [Primcodable α]
    {n : α → ℕ} {a : α → Raw} {t : α → ℕ}
    (hn : Primrec n) (ha : Primrec a) (ht : Primrec t) :
    Primrec (fun z => evalMatrix (n z) (a z) (t z)) := by
  unfold evalMatrix
  apply pr_square hn
  have hi : Primrec (fun z : (α × ℕ) × ℕ => z.1.2) := Primrec.snd.comp Primrec.fst
  have hj : Primrec (fun z : (α × ℕ) × ℕ => z.2) := Primrec.snd
  have hk := pr_bool_ite (pr_beq.comp hi hj) (Primrec.const (1 : ℕ)) (Primrec.const 0)
  have hc : Primrec (fun z : (α × ℕ) × ℕ => a z.1.1) :=
    ha.comp (Primrec.fst.comp Primrec.fst)
  exact pr_sAdd.comp
    (pr_sMul.comp (Primrec.pair (ht.comp (Primrec.fst.comp Primrec.fst)) (.const 0))
      (Primrec.pair hk (pr_atEntry 0 hc hj hi)))
    (Primrec.pair hk (pr_atEntry 0 hc hi hj))

private theorem pr_ordered : Primrec₂ orderedTest := by
  apply Primrec₂.mk
  unfold orderedTest
  apply pr_allN Primrec.fst
  apply pr_allN (Primrec.fst.comp Primrec.fst)
  have hi : Primrec (fun z : ((ℕ × Raw) × ℕ) × ℕ => z.1.2) :=
    Primrec.snd.comp Primrec.fst
  have hj : Primrec (fun z : ((ℕ × Raw) × ℕ) × ℕ => z.2) := Primrec.snd
  exact Primrec.or.comp (Primrec.not.comp (Primrec.nat_le.decide.comp hj hi))
    (pr_beq.comp (pr_atEntry 0 (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) hi hj)
      (.const 0))

private theorem pr_crosses {α : Type} [Primcodable α]
    {n : α → ℕ} {a : α → Raw} {s : α → List ℕ}
    (hn : Primrec n) (ha : Primrec a) (hs : Primrec s) :
    Primrec (fun z => crosses (n z) (a z) (s z)) := by
  unfold crosses
  apply pr_anyN hn
  apply Primrec.and.comp (pr_contains.comp (hs.comp Primrec.fst) Primrec.snd)
  apply pr_anyN (hn.comp Primrec.fst)
  have hi : Primrec (fun z : (α × ℕ) × ℕ => z.1.2) := Primrec.snd.comp Primrec.fst
  have hj : Primrec (fun z : (α × ℕ) × ℕ => z.2) := Primrec.snd
  have ha' : Primrec (fun z : (α × ℕ) × ℕ => a z.1.1) :=
    ha.comp (Primrec.fst.comp Primrec.fst)
  exact Primrec.and.comp (Primrec.not.comp
    (pr_contains.comp (hs.comp (Primrec.fst.comp Primrec.fst)) hj))
    (Primrec.or.comp
      (Primrec.not.comp (pr_beq.comp (pr_atEntry 0 ha' hi hj) (.const 0)))
      (Primrec.not.comp (pr_beq.comp (pr_atEntry 0 ha' hj hi) (.const 0))))

private theorem pr_connected : Primrec₂ connectedTest := by
  apply Primrec₂.mk
  unfold connectedTest
  apply Primrec.and.comp (Primrec.not.comp (pr_beq.comp Primrec.fst (.const 0)))
  apply pr_all (pr_sublists.comp (Primrec.list_range.comp Primrec.fst))
  have hn : Primrec (fun z : (ℕ × Raw) × List ℕ => z.1.1) :=
    Primrec.fst.comp Primrec.fst
  exact Primrec.or.comp
    (Primrec.or.comp (pr_empty.comp Primrec.snd)
      (pr_allN hn (pr_contains.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)))
    (pr_crosses hn (Primrec.snd.comp Primrec.fst) Primrec.snd)

private theorem pr_poly {α : Type} [Primcodable α]
    {n : α → ℕ} {a : α → Raw} {d : α → List (ℕ × Bool)}
    (hn : Primrec n) (ha : Primrec a) (hd : Primrec d) :
    Primrec (fun z => polyTest (n z) (a z) (d z)) := by
  unfold polyTest
  apply pr_allN (Primrec.nat_add.comp hn (.const 1))
  exact pr_sEq.comp (pr_det.comp (hn.comp Primrec.fst)
    (pr_evalMatrix (hn.comp Primrec.fst) (ha.comp Primrec.fst) Primrec.snd))
    (pr_evalData.comp (hd.comp Primrec.fst) Primrec.snd)

private theorem pr_dim : Primrec (fun d : List (ℕ × Bool) => d.length - 1) :=
  Primrec.nat_sub.comp Primrec.list_length (.const 1)

private theorem pr_candidates : Primrec candidates := by
  unfold candidates
  apply pr_filter (pr_allMatrices.comp pr_dim pr_bound)
  have hn := pr_dim.comp (Primrec.fst (β := Raw))
  exact Primrec.and.comp
    (Primrec.and.comp (pr_ordered.comp hn Primrec.snd) (pr_connected.comp hn Primrec.snd))
    (pr_poly hn Primrec.snd Primrec.fst)

private theorem pr_build : Primrec buildData :=
  Primrec.list_flatten.comp (Primrec.option_getD.comp
    (Primrec.list_head?.comp pr_candidates) (.const []))

private theorem pr_perm {α : Type} [Primcodable α]
    {n : α → ℕ} {u v : α → Raw} (hn : Primrec n) (hu : Primrec u) (hv : Primrec v) :
    Primrec (fun z => permTest (n z) (u z) (v z)) := by
  unfold permTest
  apply pr_any (pr_words.comp (Primrec.list_range.comp hn) hn)
  have hn' : Primrec (fun z : α × List ℕ => n z.1) := hn.comp Primrec.fst
  apply Primrec.and.comp
  · apply pr_allN hn'
    apply pr_anyN (hn'.comp Primrec.fst)
    exact pr_beq.comp ((Primrec.list_getD 0).comp
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
      (Primrec.snd.comp Primrec.fst)
  · apply pr_allN hn'
    apply pr_allN (hn'.comp Primrec.fst)
    let β := ((α × List ℕ) × ℕ) × ℕ
    have hc : Primrec (fun z : β => z.1.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have hs : Primrec (fun z : β => z.1.1.2) :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have hi : Primrec (fun z : β => z.1.2) := Primrec.snd.comp Primrec.fst
    have hj : Primrec (fun z : β => z.2) := Primrec.snd
    exact pr_beq.comp (pr_atEntry 0 (hv.comp hc) hi hj)
      (pr_atEntry 0 (hu.comp hc) ((Primrec.list_getD 0).comp hs hi)
        ((Primrec.list_getD 0).comp hs hj))

private theorem pr_reflect {α : Type} [Primcodable α]
    {n : α → ℕ} {u v : α → Raw} (hn : Primrec n) (hu : Primrec u) (hv : Primrec v) :
    Primrec (fun z => reflectTest (n z) (u z) (v z)) := by
  unfold reflectTest
  apply pr_anyN hn
  have hn' : Primrec (fun z : α × ℕ => n z.1) := hn.comp Primrec.fst
  apply Primrec.and.comp
  · apply Primrec.or.comp <;> apply pr_allN hn'
    · exact pr_beq.comp (pr_atEntry 0 (hu.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.snd.comp Primrec.fst) Primrec.snd) (.const 0)
    · exact pr_beq.comp (pr_atEntry 0 (hu.comp (Primrec.fst.comp Primrec.fst))
        Primrec.snd (Primrec.snd.comp Primrec.fst)) (.const 0)
  · apply pr_allN hn'
    apply pr_allN (hn'.comp Primrec.fst)
    let β := ((α × ℕ) × ℕ) × ℕ
    have hc : Primrec (fun z : β => z.1.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have hk : Primrec (fun z : β => z.1.1.2) :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have hi : Primrec (fun z : β => z.1.2) := Primrec.snd.comp Primrec.fst
    have hj : Primrec (fun z : β => z.2) := Primrec.snd
    exact pr_beq.comp (pr_atEntry 0 (hv.comp hc) hi hj)
      (pr_bool_ite (Primrec.or.comp (pr_beq.comp hi hk) (pr_beq.comp hj hk))
        (pr_atEntry 0 (hu.comp hc) hj hi) (pr_atEntry 0 (hu.comp hc) hi hj))

private theorem pr_step {α : Type} [Primcodable α]
    {n : α → ℕ} {u v : α → Raw} (hn : Primrec n) (hu : Primrec u) (hv : Primrec v) :
    Primrec (fun z => stepTest (n z) (u z) (v z)) :=
  Primrec.or.comp (pr_perm hn hu hv) (pr_reflect hn hu hv)

private theorem pr_closed {α : Type} [Primcodable α]
    {n : α → ℕ} {u s : α → List Raw} (hn : Primrec n) (hu : Primrec u) (hs : Primrec s) :
    Primrec (fun z => closedTest (n z) (u z) (s z)) := by
  unfold closedTest
  apply pr_all hu
  apply Primrec.or.comp (Primrec.not.comp (pr_contains.comp (hs.comp Primrec.fst) Primrec.snd))
  apply pr_all (hu.comp Primrec.fst)
  exact Primrec.or.comp (Primrec.not.comp (pr_step (hn.comp (Primrec.fst.comp Primrec.fst))
    (Primrec.snd.comp Primrec.fst) Primrec.snd))
    (pr_contains.comp (hs.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)

private theorem pr_reach {α : Type} [Primcodable α]
    {n : α → ℕ} {u : α → List Raw} {a b : α → Raw}
    (hn : Primrec n) (hu : Primrec u) (ha : Primrec a) (hb : Primrec b) :
    Primrec (fun z => reachTest (n z) (u z) (a z) (b z)) := by
  unfold reachTest
  apply pr_all (pr_sublists.comp hu)
  exact Primrec.or.comp
    (Primrec.or.comp (Primrec.not.comp (pr_contains.comp Primrec.snd (ha.comp Primrec.fst)))
      (Primrec.not.comp (pr_closed (hn.comp Primrec.fst) (hu.comp Primrec.fst) Primrec.snd)))
    (pr_contains.comp Primrec.snd (hb.comp Primrec.fst))

private theorem pr_classify : Primrec classifyData := by
  unfold classifyData
  apply pr_all pr_candidates
  apply pr_all (pr_candidates.comp Primrec.fst)
  have hd : Primrec (fun z : (List (ℕ × Bool) × Raw) × Raw => z.1.1) :=
    Primrec.fst.comp Primrec.fst
  have hn := pr_dim.comp hd
  exact pr_reach hn (pr_allMatrices.comp hn (pr_bound.comp hd))
    (Primrec.snd.comp Primrec.fst) Primrec.snd

end PrimitiveRecursion

end OMA.P_mo_401778

theorem OMA.solution : type_of% @OMA.S_mo_401778.main := by
  exact ⟨⟨OMA.P_mo_401778.buildData, OMA.P_mo_401778.pr_build.to_comp,
      OMA.P_mo_401778.buildData_correct⟩,
    ⟨OMA.P_mo_401778.classifyData, OMA.P_mo_401778.pr_classify.to_comp,
      fun p _ => OMA.P_mo_401778.classifyData_correct p⟩⟩
