import OMAStatements.S_mo_366759

-- Problem: Algebras with symmetric Cartan matrix
-- Upstream: formal-conjectures statements/mo-366759.lean (declaration OMA.S_mo_366759.main)
-- Credit: @laurilehtinen
-- Uses: #2575485
-- Independent Lean 4 disproof via the 14-dimensional quadratic monomial algebra over Q
-- with symmetric Cartan matrix [[2,1,2],[1,1,1],[2,1,3]] and global dimension 3.

namespace MO366759

/-- Basis index for the 14-dimensional quadratic monomial algebra over `ℚ`:
`0..2` = vertices `e0, e1, e2`;
`3..7` = arrows `a:0→1, b:0→2, c:1→0, d:1→2, e:2→0`;
`8..11` = length-2 paths `ac, ad, ea, eb`;
`12..13` = length-3 paths `eac, ead`.
Forbidden length-2 substrings: `be, ca, cb, de`. -/
abbrev B14 : Type := Fin 14

namespace B14

def bE0 : B14 := 0
def bE1 : B14 := 1
def bE2 : B14 := 2
def bA : B14 := 3
def bB : B14 := 4
def bC : B14 := 5
def bD : B14 := 6
def bE : B14 := 7
def bAC : B14 := 8
def bAD : B14 := 9
def bEA : B14 := 10
def bEB : B14 := 11
def bEAC : B14 := 12
def bEAD : B14 := 13

def vertOf : Fin 3 → B14
  | 0 => bE0
  | 1 => bE1
  | 2 => bE2

def src (k : B14) : Fin 3 :=
  match k.val with
  | 0 => 0 | 1 => 1 | 2 => 2
  | 3 => 0 | 4 => 0 | 5 => 1 | 6 => 1 | 7 => 2
  | 8 => 0 | 9 => 0 | 10 => 2 | 11 => 2
  | 12 => 2 | _ => 2

def tgt (k : B14) : Fin 3 :=
  match k.val with
  | 0 => 0 | 1 => 1 | 2 => 2
  | 3 => 1 | 4 => 2 | 5 => 0 | 6 => 2 | 7 => 0
  | 8 => 0 | 9 => 2 | 10 => 1 | 11 => 2
  | 12 => 0 | _ => 2

def deg (k : B14) : ℕ :=
  match k.val with
  | 0 | 1 | 2 => 0
  | 3 | 4 | 5 | 6 | 7 => 1
  | 8 | 9 | 10 | 11 => 2
  | _ => 3

def isVert (k : B14) : Bool := k.val < 3

def mulOpt (x y : B14) : Option B14 :=
  if x.val = 0 then (if src y = 0 then some y else none)
  else if x.val = 1 then (if src y = 1 then some y else none)
  else if x.val = 2 then (if src y = 2 then some y else none)
  else if y.val = 0 then (if tgt x = 0 then some x else none)
  else if y.val = 1 then (if tgt x = 1 then some x else none)
  else if y.val = 2 then (if tgt x = 2 then some x else none)
  else match x.val, y.val with
    | 3, 5 => some bAC
    | 3, 6 => some bAD
    | 7, 3 => some bEA
    | 7, 4 => some bEB
    | 7, 8 => some bEAC
    | 7, 9 => some bEAD
    | 10, 5 => some bEAC
    | 10, 6 => some bEAD
    | _, _ => none

lemma mulOpt_assoc (x y z : B14) :
    (mulOpt x y).bind (fun xy => mulOpt xy z) =
    (mulOpt y z).bind (fun yz => mulOpt x yz) := by
  revert x y z; decide

lemma mulOpt_deg (x y z : B14) (h : mulOpt x y = some z) :
    deg z = deg x + deg y := by
  revert x y z; decide

lemma deg_le_three (x : B14) : deg x ≤ 3 := by
  revert x; decide

lemma mulOpt_left_vert (i j k : B14) :
    (mulOpt i j = some k ∧ isVert i = true) ↔ (i = vertOf (src k) ∧ j = k) := by
  revert i j k; decide

lemma mulOpt_right_vert (i j k : B14) :
    (mulOpt i j = some k ∧ isVert j = true) ↔ (i = k ∧ j = vertOf (tgt k)) := by
  revert i j k; decide

lemma mulOpt_eq_vertOf (v : Fin 3) (i j : B14) :
    mulOpt i j = some (vertOf v) ↔ (i = vertOf v ∧ j = vertOf v) := by
  revert v i j; decide

end B14

/-- The 14-dimensional algebra over `ℚ` wrapped as a structure to avoid `Pi.ring` clashes. -/
structure Alg14 : Type where
  coeff : B14 → ℚ

namespace Alg14

lemma ext {x y : Alg14} (h : ∀ k : B14, x.coeff k = y.coeff k) : x = y := by
  cases x; cases y; congr; funext k; exact h k

instance : Zero Alg14 := ⟨⟨0⟩⟩
instance : Add Alg14 := ⟨fun x y => ⟨x.coeff + y.coeff⟩⟩
instance : Neg Alg14 := ⟨fun x => ⟨-x.coeff⟩⟩
instance : Sub Alg14 := ⟨fun x y => ⟨x.coeff - y.coeff⟩⟩
instance : SMul ℚ Alg14 := ⟨fun q x => ⟨q • x.coeff⟩⟩

@[simp] lemma zero_coeff (k : B14) : (0 : Alg14).coeff k = 0 := rfl
@[simp] lemma add_coeff (x y : Alg14) (k : B14) : (x + y).coeff k = x.coeff k + y.coeff k := rfl
@[simp] lemma neg_coeff (x : Alg14) (k : B14) : (-x).coeff k = -x.coeff k := rfl
@[simp] lemma sub_coeff (x y : Alg14) (k : B14) : (x - y).coeff k = x.coeff k - y.coeff k := rfl
@[simp] lemma smul_coeff (q : ℚ) (x : Alg14) (k : B14) : (q • x).coeff k = q * x.coeff k := rfl

instance instAddCommGroup : AddCommGroup Alg14 where
  add_assoc x y z := ext fun k => add_assoc _ _ _
  zero_add x := ext fun k => zero_add _
  add_zero x := ext fun k => add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := ext fun k => neg_add_cancel _
  add_comm x y := ext fun k => add_comm _ _
  sub_eq_add_neg x y := ext fun k => sub_eq_add_neg _ _

instance instModuleQ : Module ℚ Alg14 where
  one_smul _ := ext fun _ => one_mul _
  mul_smul _ _ _ := ext fun _ => mul_assoc _ _ _
  smul_zero _ := ext fun _ => mul_zero _
  smul_add _ _ _ := ext fun _ => mul_add _ _ _
  add_smul _ _ _ := ext fun _ => add_mul _ _ _
  zero_smul _ := ext fun _ => zero_mul _

/-- Linear equivalence between `Alg14` and `B14 → ℚ`. -/
def toPiEquiv : Alg14 ≃ₗ[ℚ] (B14 → ℚ) where
  toFun := Alg14.coeff
  invFun := Alg14.mk
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

instance instFiniteDimensional : FiniteDimensional ℚ Alg14 :=
  Module.Finite.equiv toPiEquiv.symm

/-- Standard basis vector for `b : B14`. -/
def basisVec (b : B14) : Alg14 := ⟨fun k => if k = b then 1 else 0⟩

@[simp] lemma basisVec_coeff (b k : B14) : (basisVec b).coeff k = if k = b then 1 else 0 := rfl

/-- Algebra multiplication induced by `B14.mulOpt`. -/
def mul (x y : Alg14) : Alg14 := ⟨fun k =>
  ∑ i : B14, ∑ j : B14, if B14.mulOpt i j = some k then x.coeff i * y.coeff j else 0⟩

/-- Multiplicative identity `e0 + e1 + e2`. -/
def one : Alg14 := ⟨fun k => if B14.isVert k then 1 else 0⟩

instance : Mul Alg14 := ⟨mul⟩
instance : One Alg14 := ⟨one⟩

lemma mul_coeff (x y : Alg14) (k : B14) :
    (x * y).coeff k =
      ∑ i : B14, ∑ j : B14, if B14.mulOpt i j = some k then x.coeff i * y.coeff j else 0 := rfl

lemma one_coeff (k : B14) : (1 : Alg14).coeff k = if B14.isVert k then 1 else 0 := rfl

lemma mul_assoc_alg (x y z : Alg14) : (x * y) * z = x * (y * z) := by
  refine ext fun k => ?_
  simp only [mul_coeff]
  have lhs_eq :
      ∑ ij : B14, ∑ p3 : B14, (if B14.mulOpt ij p3 = some k then
        (∑ p1 : B14, ∑ p2 : B14, if B14.mulOpt p1 p2 = some ij then x.coeff p1 * y.coeff p2 else 0) *
          z.coeff p3 else 0) =
      ∑ p1 : B14, ∑ p2 : B14, ∑ p3 : B14,
        if (B14.mulOpt p1 p2).bind (fun ij => B14.mulOpt ij p3) = some k
        then x.coeff p1 * y.coeff p2 * z.coeff p3 else 0 := by
    calc
      _ = ∑ ij : B14, ∑ p3 : B14, ∑ p1 : B14, ∑ p2 : B14,
            if B14.mulOpt ij p3 = some k ∧ B14.mulOpt p1 p2 = some ij
            then x.coeff p1 * y.coeff p2 * z.coeff p3 else 0 := by
          refine Finset.sum_congr rfl fun ij _ => Finset.sum_congr rfl fun p3 _ => ?_
          by_cases h1 : B14.mulOpt ij p3 = some k
          · simp only [h1, ↓reduceIte, true_and, Finset.sum_mul]
            refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ => ?_
            split_ifs <;> ring
          · simp [h1]
      _ = ∑ p1 : B14, ∑ p2 : B14, ∑ p3 : B14, ∑ ij : B14,
            if B14.mulOpt ij p3 = some k ∧ B14.mulOpt p1 p2 = some ij
            then x.coeff p1 * y.coeff p2 * z.coeff p3 else 0 := by
          trans (∑ p3 : B14, ∑ ij : B14, ∑ p1 : B14, ∑ p2 : B14,
            if B14.mulOpt ij p3 = some k ∧ B14.mulOpt p1 p2 = some ij
            then x.coeff p1 * y.coeff p2 * z.coeff p3 else 0)
          · exact Finset.sum_comm
          trans (∑ p3 : B14, ∑ p1 : B14, ∑ p2 : B14, ∑ ij : B14,
            if B14.mulOpt ij p3 = some k ∧ B14.mulOpt p1 p2 = some ij
            then x.coeff p1 * y.coeff p2 * z.coeff p3 else 0)
          · refine Finset.sum_congr rfl fun p3 _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p1 _ => Finset.sum_comm
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p1 _ => Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ =>
            Finset.sum_congr rfl fun p3 _ => ?_
          cases hab : B14.mulOpt p1 p2 with
          | none => simp
          | some ij0 =>
            simp only [Option.bind_some, Option.some.injEq]
            rw [Finset.sum_eq_single ij0]
            · simp
            · intro ij _ hij; simp [hij.symm]
            · intro h; exact absurd (Finset.mem_univ ij0) h
  have rhs_eq :
      ∑ p1 : B14, ∑ jk : B14, (if B14.mulOpt p1 jk = some k then
        x.coeff p1 * (∑ p2 : B14, ∑ p3 : B14, if B14.mulOpt p2 p3 = some jk
          then y.coeff p2 * z.coeff p3 else 0) else 0) =
      ∑ p1 : B14, ∑ p2 : B14, ∑ p3 : B14,
        if (B14.mulOpt p2 p3).bind (fun jk => B14.mulOpt p1 jk) = some k
        then x.coeff p1 * y.coeff p2 * z.coeff p3 else 0 := by
    calc
      _ = ∑ p1 : B14, ∑ jk : B14, ∑ p2 : B14, ∑ p3 : B14,
            if B14.mulOpt p1 jk = some k ∧ B14.mulOpt p2 p3 = some jk
            then x.coeff p1 * y.coeff p2 * z.coeff p3 else 0 := by
          refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun jk _ => ?_
          by_cases h1 : B14.mulOpt p1 jk = some k
          · simp only [h1, ↓reduceIte, true_and, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p2 _ => Finset.sum_congr rfl fun p3 _ => ?_
            split_ifs <;> ring
          · simp [h1]
      _ = ∑ p1 : B14, ∑ p2 : B14, ∑ p3 : B14, ∑ jk : B14,
            if B14.mulOpt p1 jk = some k ∧ B14.mulOpt p2 p3 = some jk
            then x.coeff p1 * y.coeff p2 * z.coeff p3 else 0 := by
          refine Finset.sum_congr rfl fun p1 _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p2 _ => Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ =>
            Finset.sum_congr rfl fun p3 _ => ?_
          cases hbc : B14.mulOpt p2 p3 with
          | none => simp
          | some jk0 =>
            simp only [Option.bind_some, Option.some.injEq]
            rw [Finset.sum_eq_single jk0]
            · simp
            · intro jk _ hne; simp [hne.symm]
            · intro h; exact absurd (Finset.mem_univ jk0) h
  rw [lhs_eq, rhs_eq]
  refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ =>
    Finset.sum_congr rfl fun p3 _ => ?_
  rw [B14.mulOpt_assoc]

lemma one_mul_alg (x : Alg14) : (1 : Alg14) * x = x := by
  refine ext fun k => ?_
  simp only [mul_coeff, one_coeff]
  have hk : ∀ i j : B14,
      (if B14.mulOpt i j = some k then (if B14.isVert i = true then (1 : ℚ) else 0) * x.coeff j else 0) =
      if i = B14.vertOf (B14.src k) ∧ j = k then x.coeff k else 0 := by
    intro i j
    by_cases h : i = B14.vertOf (B14.src k) ∧ j = k
    · have h' := (B14.mulOpt_left_vert i j k).mpr h
      rw [h'.1, h'.2, h.2]; simp [h.1]
    · simp only [h, ↓reduceIte]
      by_cases h1 : B14.mulOpt i j = some k
      · have h2 : B14.isVert i ≠ true := fun ht => h ((B14.mulOpt_left_vert i j k).mp ⟨h1, ht⟩)
        simp [h1, h2]
      · simp [h1]
  simp_rw [hk]
  rw [Finset.sum_eq_single (B14.vertOf (B14.src k))]
  · simp
  · intro i _ hi; simp [hi]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma mul_one_alg (x : Alg14) : x * (1 : Alg14) = x := by
  refine ext fun k => ?_
  simp only [mul_coeff, one_coeff]
  have hk : ∀ i j : B14,
      (if B14.mulOpt i j = some k then x.coeff i * (if B14.isVert j = true then (1 : ℚ) else 0) else 0) =
      if i = k ∧ j = B14.vertOf (B14.tgt k) then x.coeff k else 0 := by
    intro i j
    by_cases h : i = k ∧ j = B14.vertOf (B14.tgt k)
    · have h' := (B14.mulOpt_right_vert i j k).mpr h
      rw [h'.1, h'.2, h.1]; simp [h.2]
    · simp only [h, ↓reduceIte]
      by_cases h1 : B14.mulOpt i j = some k
      · have h2 : B14.isVert j ≠ true := fun ht => h ((B14.mulOpt_right_vert i j k).mp ⟨h1, ht⟩)
        simp [h1, h2]
      · simp [h1]
  simp_rw [hk]
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hi; simp [hi]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma left_distrib_alg (x y z : Alg14) : x * (y + z) = x * y + x * z := by
  refine ext fun k => ?_
  simp only [mul_coeff, add_coeff, mul_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

lemma right_distrib_alg (x y z : Alg14) : (x + y) * z = x * z + y * z := by
  refine ext fun k => ?_
  simp only [mul_coeff, add_coeff, add_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

lemma zero_mul_alg (x : Alg14) : (0 : Alg14) * x = 0 := by
  refine ext fun k => ?_; simp [mul_coeff]

lemma mul_zero_alg (x : Alg14) : x * (0 : Alg14) = 0 := by
  refine ext fun k => ?_; simp [mul_coeff]

instance instRing : Ring Alg14 where
  mul := mul
  one := one
  mul_assoc := mul_assoc_alg
  one_mul := one_mul_alg
  mul_one := mul_one_alg
  left_distrib := left_distrib_alg
  right_distrib := right_distrib_alg
  zero_mul := zero_mul_alg
  mul_zero := mul_zero_alg
  npow := npowRec

lemma smul_mul_assoc_alg (q : ℚ) (x y : Alg14) : (q • x) * y = q • (x * y) := by
  refine ext fun k => ?_
  simp only [mul_coeff, smul_coeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

lemma mul_smul_comm_alg (q : ℚ) (x y : Alg14) : x * (q • y) = q • (x * y) := by
  refine ext fun k => ?_
  simp only [mul_coeff, smul_coeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

instance instAlgebra : Algebra ℚ Alg14 :=
  Algebra.ofModule (R := ℚ) (A := Alg14) smul_mul_assoc_alg mul_smul_comm_alg

/-- Vertex coordinate ring homomorphisms `π_v : Alg14 →+* ℚ`. -/
def piVert (v : Fin 3) : Alg14 →+* ℚ where
  toFun x := x.coeff (B14.vertOf v)
  map_one' := by fin_cases v <;> rfl
  map_mul' x y := by
    simp only [mul_coeff]
    have h : ∀ i j : B14,
        (if B14.mulOpt i j = some (B14.vertOf v) then x.coeff i * y.coeff j else 0) =
        if i = B14.vertOf v ∧ j = B14.vertOf v then x.coeff (B14.vertOf v) * y.coeff (B14.vertOf v) else 0 := by
      intro i j
      by_cases h0 : i = B14.vertOf v ∧ j = B14.vertOf v
      · have hm := (B14.mulOpt_eq_vertOf v i j).mpr h0
        rw [hm, h0.1, h0.2]; simp
      · have h1 : B14.mulOpt i j ≠ some (B14.vertOf v) :=
          fun hh => h0 ((B14.mulOpt_eq_vertOf v i j).mp hh)
        simp [h0, h1]
    simp_rw [h]
    rw [Finset.sum_eq_single (B14.vertOf v)]
    · simp
    · intro i _ hi; simp [hi]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  map_zero' := rfl
  map_add' _ _ := rfl

lemma piVert_surjective (v : Fin 3) : Function.Surjective (piVert v) := by
  intro q
  refine ⟨q • basisVec (B14.vertOf v), ?_⟩
  simp [piVert]

/-- The positive-degree radical ideal `{x | x e0 = 0 ∧ x e1 = 0 ∧ x e2 = 0}`. -/
def radSet : Set Alg14 := {x | ∀ k : B14, B14.deg k = 0 → x.coeff k = 0}

lemma mem_radSet_iff (x : Alg14) :
    x ∈ radSet ↔ x.coeff B14.bE0 = 0 ∧ x.coeff B14.bE1 = 0 ∧ x.coeff B14.bE2 = 0 := by
  constructor
  · intro h; exact ⟨h B14.bE0 rfl, h B14.bE1 rfl, h B14.bE2 rfl⟩
  · rintro ⟨h0, h1, h2⟩ k hk
    fin_cases k
    · exact h0
    · exact h1
    · exact h2
    all_goals cases hk

lemma mul_vanish_deg {m n : ℕ} {x y : Alg14}
    (hx : ∀ k : B14, B14.deg k < m → x.coeff k = 0)
    (hy : ∀ k : B14, B14.deg k < n → y.coeff k = 0) :
    ∀ k : B14, B14.deg k < m + n → (x * y).coeff k = 0 := by
  intro k hk
  rw [mul_coeff]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  split_ifs with h
  · have hdeg := B14.mulOpt_deg i j k h
    by_cases hi : B14.deg i < m
    · simp [hx i hi]
    · have hj : B14.deg j < n := by omega
      simp [hy j hj]
  · rfl

lemma rad_mul_left {x r : Alg14} (hr : r ∈ radSet) : x * r ∈ radSet := by
  have hx : ∀ k : B14, B14.deg k < 0 → x.coeff k = 0 := fun _ h => absurd h (Nat.not_lt_zero _)
  have hr' : ∀ k : B14, B14.deg k < 1 → r.coeff k = 0 := fun k h => hr k (Nat.lt_one_iff.mp h)
  intro k hk
  exact mul_vanish_deg hx hr' k (by omega)

lemma rad_mul_right {r x : Alg14} (hr : r ∈ radSet) : r * x ∈ radSet := by
  have hx : ∀ k : B14, B14.deg k < 0 → x.coeff k = 0 := fun _ h => absurd h (Nat.not_lt_zero _)
  have hr' : ∀ k : B14, B14.deg k < 1 → r.coeff k = 0 := fun k h => hr k (Nat.lt_one_iff.mp h)
  intro k hk
  exact mul_vanish_deg hr' hx k (by omega)

lemma rad_mul_four {r1 r2 r3 r4 : Alg14}
    (h1 : r1 ∈ radSet) (h2 : r2 ∈ radSet) (h3 : r3 ∈ radSet) (h4 : r4 ∈ radSet) :
    r1 * r2 * r3 * r4 = 0 := by
  have f : ∀ {r : Alg14}, r ∈ radSet → ∀ k : B14, B14.deg k < 1 → r.coeff k = 0 :=
    fun hr k hk => hr k (Nat.lt_one_iff.mp hk)
  have h12 := mul_vanish_deg (f h1) (f h2)
  have h123 := mul_vanish_deg h12 (f h3)
  have h1234 := mul_vanish_deg h123 (f h4)
  refine ext fun k => ?_
  exact h1234 k (by have := B14.deg_le_three k; omega)

lemma isUnit_one_sub_rad {r : Alg14} (hr : r ∈ radSet) : IsUnit (1 - r) := by
  have hr4 : r * r * r * r = 0 := rad_mul_four hr hr hr hr
  refine ⟨⟨1 - r, 1 + r + r * r + r * r * r, ?_, ?_⟩, rfl⟩
  · have : (1 - r) * (1 + r + r * r + r * r * r) = 1 - r * r * r * r := by noncomm_ring
    rw [this, hr4, sub_zero]
  · have : (1 + r + r * r + r * r * r) * (1 - r) = 1 - r * r * r * r := by noncomm_ring
    rw [this, hr4, sub_zero]

lemma isUnit_one_add_rad {r : Alg14} (hr : r ∈ radSet) : IsUnit (1 + r) := by
  have hneg : -r ∈ radSet := fun k hk => by simp [hr k hk]
  simpa [sub_neg_eq_add] using isUnit_one_sub_rad hneg

lemma basisVec_vert_mul (u v : Fin 3) :
    basisVec (B14.vertOf u) * basisVec (B14.vertOf v) =
    if u = v then basisVec (B14.vertOf u) else 0 := by
  refine ext fun k => ?_
  rw [mul_coeff]
  have h1 : ∀ i j : B14,
      (if B14.mulOpt i j = some k then
        (basisVec (B14.vertOf u)).coeff i * (basisVec (B14.vertOf v)).coeff j else 0) =
      if i = B14.vertOf u ∧ j = B14.vertOf v ∧ u = v ∧ k = B14.vertOf u then 1 else 0 := by
    intro i j
    have hd : (B14.mulOpt i j = some k ∧ i = B14.vertOf u ∧ j = B14.vertOf v) ↔
        (i = B14.vertOf u ∧ j = B14.vertOf v ∧ u = v ∧ k = B14.vertOf u) := by
      revert u v i j k; decide
    by_cases h0 : i = B14.vertOf u ∧ j = B14.vertOf v ∧ u = v ∧ k = B14.vertOf u
    · have hm := (hd.mpr h0).1
      rw [hm]; simp [h0.1, h0.2.1, h0.2.2.1, h0.2.2.2]
    · simp only [h0, ↓reduceIte]
      by_cases hij : i = B14.vertOf u ∧ j = B14.vertOf v
      · have hne : B14.mulOpt i j ≠ some k := fun hm => h0 (hd.mp ⟨hm, hij.1, hij.2⟩)
        simp [hne]
      · by_cases hi : i = B14.vertOf u
        · have hj : j ≠ B14.vertOf v := fun hjj => hij ⟨hi, hjj⟩
          simp [hi, hj]
        · simp [hi]
  simp_rw [h1]
  rw [Finset.sum_eq_single (B14.vertOf u)]
  · rw [Finset.sum_eq_single (B14.vertOf v)]
    · by_cases huv : u = v <;> simp [huv]
    · intro j _ hj; simp [hj]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro i _ hi; simp [hi]
  · intro hm; exact absurd (Finset.mem_univ _) hm

lemma diag_mul_diag (a0 a1 a2 b0 b1 b2 : ℚ) :
    (a0 • basisVec B14.bE0 + a1 • basisVec B14.bE1 + a2 • basisVec B14.bE2) *
    (b0 • basisVec B14.bE0 + b1 • basisVec B14.bE1 + b2 • basisVec B14.bE2) =
    (a0 * b0) • basisVec B14.bE0 + (a1 * b1) • basisVec B14.bE1 + (a2 * b2) • basisVec B14.bE2 := by
  change (a0 • basisVec (B14.vertOf 0) + a1 • basisVec (B14.vertOf 1) + a2 • basisVec (B14.vertOf 2)) *
    (b0 • basisVec (B14.vertOf 0) + b1 • basisVec (B14.vertOf 1) + b2 • basisVec (B14.vertOf 2)) =
    (a0 * b0) • basisVec (B14.vertOf 0) + (a1 * b1) • basisVec (B14.vertOf 1) +
      (a2 * b2) • basisVec (B14.vertOf 2)
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, basisVec_vert_mul]
  simp [smul_smul, mul_comm]

lemma sum_basisVec_vert :
    basisVec B14.bE0 + basisVec B14.bE1 + basisVec B14.bE2 = (1 : Alg14) := by
  refine ext fun k => ?_
  fin_cases k <;> simp [basisVec, one_coeff, B14.isVert, B14.bE0, B14.bE1, B14.bE2]

lemma isUnit_iff_piVert_ne_zero (x : Alg14) :
    IsUnit x ↔ piVert 0 x ≠ 0 ∧ piVert 1 x ≠ 0 ∧ piVert 2 x ≠ 0 := by
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨?_, ?_, ?_⟩ <;> intro h
    · have := congrArg (piVert 0) u.mul_inv
      rw [map_mul, map_one, h, zero_mul] at this
      exact zero_ne_one this
    · have := congrArg (piVert 1) u.mul_inv
      rw [map_mul, map_one, h, zero_mul] at this
      exact zero_ne_one this
    · have := congrArg (piVert 2) u.mul_inv
      rw [map_mul, map_one, h, zero_mul] at this
      exact zero_ne_one this
  · rintro ⟨h0, h1, h2⟩
    have h0' : x.coeff B14.bE0 ≠ 0 := h0
    have h1' : x.coeff B14.bE1 ≠ 0 := h1
    have h2' : x.coeff B14.bE2 ≠ 0 := h2
    let d : Alg14 := (x.coeff B14.bE0)⁻¹ • basisVec B14.bE0 +
      (x.coeff B14.bE1)⁻¹ • basisVec B14.bE1 + (x.coeff B14.bE2)⁻¹ • basisVec B14.bE2
    let dInv : Alg14 := x.coeff B14.bE0 • basisVec B14.bE0 +
      x.coeff B14.bE1 • basisVec B14.bE1 + x.coeff B14.bE2 • basisVec B14.bE2
    have hdd : d * dInv = 1 := by
      rw [diag_mul_diag, inv_mul_cancel₀ h0', inv_mul_cancel₀ h1', inv_mul_cancel₀ h2',
        one_smul, one_smul, one_smul, sum_basisVec_vert]
    have hdd' : dInv * d = 1 := by
      rw [diag_mul_diag, mul_inv_cancel₀ h0', mul_inv_cancel₀ h1', mul_inv_cancel₀ h2',
        one_smul, one_smul, one_smul, sum_basisVec_vert]
    have hd : IsUnit d := ⟨⟨d, dInv, hdd, hdd'⟩, rfl⟩
    have hrad : d * x - 1 ∈ radSet := by
      rw [mem_radSet_iff]
      have hp0 : piVert 0 (d * x) = 1 := by
        rw [map_mul]
        have : piVert 0 d = (x.coeff B14.bE0)⁻¹ := by simp [d, piVert, B14.vertOf, B14.bE0, B14.bE1, B14.bE2]
        rw [this]; exact inv_mul_cancel₀ h0'
      have hp1 : piVert 1 (d * x) = 1 := by
        rw [map_mul]
        have : piVert 1 d = (x.coeff B14.bE1)⁻¹ := by simp [d, piVert, B14.vertOf, B14.bE0, B14.bE1, B14.bE2]
        rw [this]; exact inv_mul_cancel₀ h1'
      have hp2 : piVert 2 (d * x) = 1 := by
        rw [map_mul]
        have : piVert 2 d = (x.coeff B14.bE2)⁻¹ := by simp [d, piVert, B14.vertOf, B14.bE0, B14.bE1, B14.bE2]
        rw [this]; exact inv_mul_cancel₀ h2'
      exact ⟨sub_eq_zero.mpr hp0, sub_eq_zero.mpr hp1, sub_eq_zero.mpr hp2⟩
    have hdx : IsUnit (d * x) := by
      simpa using isUnit_one_add_rad hrad
    rcases hd with ⟨ud, hdu⟩
    have hx_eq : ((ud⁻¹ : Alg14ˣ) : Alg14) * (d * x) = x := by
      rw [← hdu, ← mul_assoc, Units.inv_mul, one_mul]
    rw [← hx_eq]
    exact (ud⁻¹).isUnit.mul hdx

/-- Exact characterization of the Jacobson radical of `Alg14`. -/
lemma mem_jacobson_iff (x : Alg14) : x ∈ Ring.jacobson Alg14 ↔ x ∈ radSet := by
  constructor
  · intro hx
    rw [mem_radSet_iff]
    have hpi : ∀ v : Fin 3, piVert v x = 0 := by
      intro v
      have : RingHomSurjective (piVert v) := ⟨piVert_surjective v⟩
      have hle := Ring.le_comap_jacobson (f := piVert v) hx
      have hbot : Ring.jacobson ℚ = ⊥ := IsSemisimpleRing.jacobson_eq_bot ℚ
      rw [hbot] at hle
      exact hle
    exact ⟨hpi 0, hpi 1, hpi 2⟩
  · intro hx
    rw [Ring.jacobson_eq_sInf_isMaximal, Ideal.mem_sInf]
    rintro I hI
    by_contra hxnI
    have hmax : I.IsMaximal := hI
    have hlt : I < I ⊔ Ideal.span {x} :=
      lt_of_le_of_ne le_sup_left (fun h => hxnI (h ▸ Submodule.mem_sup_right (Ideal.subset_span (Set.mem_singleton x))))
    have htop : I ⊔ Ideal.span {x} = ⊤ := hmax.1.2 (I ⊔ Ideal.span {x}) hlt
    have h1 : (1 : Alg14) ∈ I ⊔ Ideal.span {x} := by rw [htop]; trivial
    rcases Submodule.mem_sup.mp h1 with ⟨a, ha, b, hb, hab⟩
    rcases Submodule.mem_span_singleton.mp hb with ⟨y, rfl⟩
    change a + y * x = 1 at hab
    have ha_eq : a = 1 - y * x := by
      calc a = (a + y * x) - y * x := by abel
        _ = 1 - y * x := by rw [hab]
    have hu : IsUnit a := by
      rw [ha_eq]
      exact isUnit_one_sub_rad (rad_mul_left hx)
    exact hmax.ne_top (I.eq_top_of_isUnit_mem ha hu)

end Alg14

end MO366759

namespace MO366759

namespace Alg14

open OMA.S_mo_366759

/-- Vertex idempotent element `e_v` in `Alg14`. -/
def vertIdem (v : Fin 3) : Alg14 := basisVec (B14.vertOf v)

lemma mul_vertIdem_coeff (x : Alg14) (v : Fin 3) (k : B14) :
    (x * vertIdem v).coeff k = if B14.tgt k = v then x.coeff k else 0 := by
  rw [mul_coeff]
  have h : ∀ i j : B14,
      (if B14.mulOpt i j = some k then x.coeff i * (vertIdem v).coeff j else 0) =
      if i = k ∧ j = B14.vertOf v ∧ B14.tgt k = v then x.coeff k else 0 := by
    intro i j
    have hd : (B14.mulOpt i j = some k ∧ j = B14.vertOf v) ↔
        (i = k ∧ j = B14.vertOf v ∧ B14.tgt k = v) := by
      revert i j k v; decide
    by_cases h1 : i = k ∧ j = B14.vertOf v ∧ B14.tgt k = v
    · have h2 := (hd.mpr h1).1
      rw [h2]; simp [h1.1, h1.2.1, h1.2.2, vertIdem]
    · simp only [h1, ↓reduceIte]
      by_cases hj : j = B14.vertOf v
      · have hne : B14.mulOpt i j ≠ some k := fun hm => h1 (hd.mp ⟨hm, hj⟩)
        simp [hne]
      · simp [vertIdem, hj]
  simp_rw [h]
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single (B14.vertOf v)]
    · by_cases hkv : B14.tgt k = v <;> simp [hkv]
    · intro j _ hj; simp [hj]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro i _ hi; simp [hi]
  · intro hm; exact absurd (Finset.mem_univ _) hm

lemma vertIdem_mul_coeff (v : Fin 3) (x : Alg14) (k : B14) :
    (vertIdem v * x).coeff k = if B14.src k = v then x.coeff k else 0 := by
  rw [mul_coeff]
  have h : ∀ i j : B14,
      (if B14.mulOpt i j = some k then (vertIdem v).coeff i * x.coeff j else 0) =
      if i = B14.vertOf v ∧ j = k ∧ B14.src k = v then x.coeff k else 0 := by
    intro i j
    have hd : (B14.mulOpt i j = some k ∧ i = B14.vertOf v) ↔
        (i = B14.vertOf v ∧ j = k ∧ B14.src k = v) := by
      revert i j k v; decide
    by_cases h1 : i = B14.vertOf v ∧ j = k ∧ B14.src k = v
    · have h2 := (hd.mpr h1).1
      rw [h2]; simp [h1.1, h1.2.1, h1.2.2, vertIdem]
    · simp only [h1, ↓reduceIte]
      by_cases hi : i = B14.vertOf v
      · have hne : B14.mulOpt i j ≠ some k := fun hm => h1 (hd.mp ⟨hm, hi⟩)
        simp [hne]
      · simp [vertIdem, hi]
  simp_rw [h]
  rw [Finset.sum_eq_single (B14.vertOf v)]
  · rw [Finset.sum_eq_single k]
    · by_cases hkv : B14.src k = v <;> simp [hkv]
    · intro j _ hj; simp [hj]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro i _ hi; simp [hi]
  · intro hm; exact absurd (Finset.mem_univ _) hm

lemma vertIdem_mul_vertIdem (u v : Fin 3) :
    vertIdem u * vertIdem v = if u = v then vertIdem u else 0 := by
  refine ext fun k => ?_
  rw [vertIdem_mul_coeff]
  fin_cases u <;> fin_cases v <;> fin_cases k <;> decide

lemma vertIdem_isIdempotent (v : Fin 3) : IsIdempotentElem (vertIdem v) := by
  change vertIdem v * vertIdem v = vertIdem v
  rw [vertIdem_mul_vertIdem]; simp

lemma vertIdem_ne_zero (v : Fin 3) : vertIdem v ≠ 0 := by
  intro h
  have := congrArg (fun a : Alg14 => a.coeff (B14.vertOf v)) h
  simp [vertIdem] at this

lemma sum_vertIdem : vertIdem 0 + vertIdem 1 + vertIdem 2 = (1 : Alg14) :=
  sum_basisVec_vert

/-- The degree-0 (vertex) part of an element `x : Alg14`. -/
def vertPart (x : Alg14) : Alg14 :=
  x.coeff B14.bE0 • vertIdem 0 + x.coeff B14.bE1 • vertIdem 1 + x.coeff B14.bE2 • vertIdem 2

lemma piVert_vertPart (x : Alg14) (v : Fin 3) : piVert v (vertPart x) = piVert v x := by
  fin_cases v <;> simp [piVert, vertPart, vertIdem, B14.vertOf, B14.bE0, B14.bE1, B14.bE2]

lemma idempotent_piVert_zero_or_one {e : Alg14} (he : IsIdempotentElem e) (v : Fin 3) :
    piVert v e = 0 ∨ piVert v e = 1 := by
  have h : piVert v e * piVert v e = piVert v e := by
    rw [← map_mul]; exact congrArg (piVert v) he
  have h0 : piVert v e * (piVert v e - 1) = 0 := by linarith
  rcases mul_eq_zero.mp h0 with h1 | h2
  · left; exact h1
  · right; linarith

lemma vertPart_isIdempotent {e : Alg14} (he : IsIdempotentElem e) :
    IsIdempotentElem (vertPart e) := by
  have h0 : e.coeff B14.bE0 = 0 ∨ e.coeff B14.bE0 = 1 := idempotent_piVert_zero_or_one he 0
  have h1 : e.coeff B14.bE1 = 0 ∨ e.coeff B14.bE1 = 1 := idempotent_piVert_zero_or_one he 1
  have h2 : e.coeff B14.bE2 = 0 ∨ e.coeff B14.bE2 = 1 := idempotent_piVert_zero_or_one he 2
  change vertPart e * vertPart e = vertPart e
  simp only [vertPart, vertIdem, B14.vertOf]
  rw [diag_mul_diag]
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    simp [h0, h1, h2]

/-- Every idempotent in `Alg14` is conjugate by a unit to its vertex part. -/
lemma exists_unit_conj_vertPart {e : Alg14} (he : IsIdempotentElem e) :
    ∃ U : Alg14ˣ, e = (U : Alg14) * vertPart e * ((U⁻¹ : Alg14ˣ) : Alg14) := by
  let e0 := vertPart e
  have he0 : IsIdempotentElem e0 := vertPart_isIdempotent he
  let u : Alg14 := e * e0 + (1 - e) * (1 - e0)
  have hu_pi : ∀ v : Fin 3, piVert v u = 1 := by
    intro v
    have hpi : piVert v e0 = piVert v e := piVert_vertPart e v
    have h01 := idempotent_piVert_zero_or_one he v
    have : piVert v u = piVert v e * piVert v e + (1 - piVert v e) * (1 - piVert v e) := by
      simp [u, map_add, map_mul, map_sub, map_one, hpi]
    rw [this]
    rcases h01 with h | h <;> rw [h] <;> norm_num
  have hu : IsUnit u := (isUnit_iff_piVert_ne_zero u).mpr
    ⟨by rw [hu_pi 0]; norm_num, by rw [hu_pi 1]; norm_num, by rw [hu_pi 2]; norm_num⟩
  rcases hu with ⟨U, hU⟩
  refine ⟨U, ?_⟩
  have hcomm : e * u = u * e0 := by
    have he' : e * e = e := he
    have he0' : e0 * e0 = e0 := he0
    calc e * u = e * (e * e0 + (1 - e) * (1 - e0)) := rfl
      _ = (e * e) * e0 + (e - e * e) * (1 - e0) := by noncomm_ring
      _ = e * e0 := by rw [he', sub_self, zero_mul, add_zero]
      _ = e * (e0 * e0) + (1 - e) * (e0 - e0 * e0) := by rw [he0', sub_self, mul_zero, add_zero]
      _ = (e * e0 + (1 - e) * (1 - e0)) * e0 := by noncomm_ring
      _ = u * e0 := rfl
  have hcommU : e * (U : Alg14) = (U : Alg14) * e0 := by rw [hU]; exact hcomm
  calc e = e * ((U : Alg14) * ((U⁻¹ : Alg14ˣ) : Alg14)) := by simp
    _ = (e * (U : Alg14)) * ((U⁻¹ : Alg14ˣ) : Alg14) := by rw [mul_assoc]
    _ = (U : Alg14) * e0 * ((U⁻¹ : Alg14ˣ) : Alg14) := by rw [hcommU]

lemma isPrimitiveIdem_of_unit_conj {e e0 : Alg14} {U : Alg14ˣ}
    (h : e = (U : Alg14) * e0 * ((U⁻¹ : Alg14ˣ) : Alg14))
    (he : IsPrimitiveIdem e) : IsPrimitiveIdem e0 := by
  rcases he with ⟨heid, hne, hprim⟩
  have he0_eq : e0 = ((U⁻¹ : Alg14ˣ) : Alg14) * e * (U : Alg14) := by
    rw [h]; simp [mul_assoc]
  refine ⟨?_, ?_, ?_⟩
  · change e0 * e0 = e0
    rw [he0_eq]
    have : (((U⁻¹ : Alg14ˣ) : Alg14) * e * (U : Alg14)) *
        (((U⁻¹ : Alg14ˣ) : Alg14) * e * (U : Alg14)) =
        ((U⁻¹ : Alg14ˣ) : Alg14) * (e * ((U : Alg14) * ((U⁻¹ : Alg14ˣ) : Alg14)) * e) *
        (U : Alg14) := by
      simp only [mul_assoc]
    rw [this, Units.mul_inv, mul_one, heid]
  · intro h0
    apply hne
    rw [h, h0, mul_zero, zero_mul]
  · intro f g hf hg hfg hgf hsum
    let f' : Alg14 := (U : Alg14) * f * ((U⁻¹ : Alg14ˣ) : Alg14)
    let g' : Alg14 := (U : Alg14) * g * ((U⁻¹ : Alg14ˣ) : Alg14)
    have hf' : IsIdempotentElem f' := by
      change f' * f' = f'
      simp only [f', mul_assoc, Units.inv_mul_cancel_left]
      have : f * (f * ((U⁻¹ : Alg14ˣ) : Alg14)) = (f * f) * ((U⁻¹ : Alg14ˣ) : Alg14) :=
        (mul_assoc _ _ _).symm
      rw [this, hf]
    have hg' : IsIdempotentElem g' := by
      change g' * g' = g'
      simp only [g', mul_assoc, Units.inv_mul_cancel_left]
      have : g * (g * ((U⁻¹ : Alg14ˣ) : Alg14)) = (g * g) * ((U⁻¹ : Alg14ˣ) : Alg14) :=
        (mul_assoc _ _ _).symm
      rw [this, hg]
    have hfg' : f' * g' = 0 := by
      simp only [f', g', mul_assoc, Units.inv_mul_cancel_left]
      have : f * (g * ((U⁻¹ : Alg14ˣ) : Alg14)) = (f * g) * ((U⁻¹ : Alg14ˣ) : Alg14) :=
        (mul_assoc _ _ _).symm
      rw [this, hfg, zero_mul, mul_zero]
    have hgf' : g' * f' = 0 := by
      simp only [f', g', mul_assoc, Units.inv_mul_cancel_left]
      have : g * (f * ((U⁻¹ : Alg14ˣ) : Alg14)) = (g * f) * ((U⁻¹ : Alg14ˣ) : Alg14) :=
        (mul_assoc _ _ _).symm
      rw [this, hgf, zero_mul, mul_zero]
    have hsum' : f' + g' = e := by
      rw [h, ← hsum]; simp only [f', g']; noncomm_ring
    rcases hprim f' g' hf' hg' hfg' hgf' hsum' with hf0 | hg0
    · left
      have : f = ((U⁻¹ : Alg14ˣ) : Alg14) * f' * (U : Alg14) := by simp [f', mul_assoc]
      rw [this, hf0, mul_zero, zero_mul]
    · right
      have : g = ((U⁻¹ : Alg14ˣ) : Alg14) * g' * (U : Alg14) := by simp [g', mul_assoc]
      rw [this, hg0, mul_zero, zero_mul]

/-- Every primitive idempotent of `Alg14` is conjugate to one of `vertIdem 0, 1, 2`. -/
lemma primitiveIdem_conj_vertIdem {e : Alg14} (he : IsPrimitiveIdem e) :
    ∃ (v : Fin 3) (U : Alg14ˣ), e = (U : Alg14) * vertIdem v * ((U⁻¹ : Alg14ˣ) : Alg14) := by
  obtain ⟨U, hU⟩ := exists_unit_conj_vertPart he.1
  have hprim := isPrimitiveIdem_of_unit_conj hU he
  have h0 : e.coeff B14.bE0 = 0 ∨ e.coeff B14.bE0 = 1 := idempotent_piVert_zero_or_one he.1 0
  have h1 : e.coeff B14.bE1 = 0 ∨ e.coeff B14.bE1 = 1 := idempotent_piVert_zero_or_one he.1 1
  have h2 : e.coeff B14.bE2 = 0 ∨ e.coeff B14.bE2 = 1 := idempotent_piVert_zero_or_one he.1 2
  have hsplit : ∀ (a b : Alg14), IsIdempotentElem a → IsIdempotentElem b →
      a * b = 0 → b * a = 0 → a ≠ 0 → b ≠ 0 → vertPart e = a + b → False := by
    intro a b ha hb hab hba ha0 hb0 heq
    rcases hprim.2.2 a b ha hb hab hba heq.symm with h | h
    · exact ha0 h
    · exact hb0 h
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exfalso; apply hprim.2.1; simp [vertPart, h0, h1, h2]
  · refine ⟨2, U, ?_⟩; simpa [vertPart, h0, h1, h2] using hU
  · refine ⟨1, U, ?_⟩; simpa [vertPart, h0, h1, h2] using hU
  · exfalso
    refine hsplit (vertIdem 1) (vertIdem 2) (vertIdem_isIdempotent 1) (vertIdem_isIdempotent 2)
      (by rw [vertIdem_mul_vertIdem]; simp) (by rw [vertIdem_mul_vertIdem]; simp)
      (vertIdem_ne_zero 1) (vertIdem_ne_zero 2) (by simp [vertPart, h0, h1, h2])
  · refine ⟨0, U, ?_⟩; simpa [vertPart, h0, h1, h2] using hU
  · exfalso
    refine hsplit (vertIdem 0) (vertIdem 2) (vertIdem_isIdempotent 0) (vertIdem_isIdempotent 2)
      (by rw [vertIdem_mul_vertIdem]; simp) (by rw [vertIdem_mul_vertIdem]; simp)
      (vertIdem_ne_zero 0) (vertIdem_ne_zero 2) (by simp [vertPart, h0, h1, h2])
  · exfalso
    refine hsplit (vertIdem 0) (vertIdem 1) (vertIdem_isIdempotent 0) (vertIdem_isIdempotent 1)
      (by rw [vertIdem_mul_vertIdem]; simp) (by rw [vertIdem_mul_vertIdem]; simp)
      (vertIdem_ne_zero 0) (vertIdem_ne_zero 1) (by simp [vertPart, h0, h1, h2])
  · exfalso
    have h12_id : IsIdempotentElem (vertIdem 1 + vertIdem 2) := by
      change (vertIdem 1 + vertIdem 2) * (vertIdem 1 + vertIdem 2) = vertIdem 1 + vertIdem 2
      simp [add_mul, mul_add, vertIdem_mul_vertIdem]
    have h12_ne : vertIdem 1 + vertIdem 2 ≠ 0 := by
      intro hz
      have := congrArg (fun a : Alg14 => a.coeff B14.bE1) hz
      simp [vertIdem, B14.vertOf, B14.bE1, B14.bE2] at this
    refine hsplit (vertIdem 0) (vertIdem 1 + vertIdem 2) (vertIdem_isIdempotent 0) h12_id
      (by simp [mul_add, vertIdem_mul_vertIdem])
      (by simp [add_mul, vertIdem_mul_vertIdem])
      (vertIdem_ne_zero 0) h12_ne (by simp [vertPart, h0, h1, h2, add_assoc])

/-- Linear equivalence `x ↦ U⁻¹ * x * V` on `Alg14`. -/
def conjEquiv (U V : Alg14ˣ) : Alg14 ≃ₗ[ℚ] Alg14 where
  toFun x := ((U⁻¹ : Alg14ˣ) : Alg14) * x * (V : Alg14)
  invFun y := (U : Alg14) * y * ((V⁻¹ : Alg14ˣ) : Alg14)
  map_add' x y := by noncomm_ring
  map_smul' _ _ := by simp
  left_inv x := by simp [mul_assoc]
  right_inv y := by simp [mul_assoc]

lemma cornerDim_unit_conj (e0 f0 : Alg14) (U V : Alg14ˣ) :
    cornerDim ℚ ((U : Alg14) * e0 * ((U⁻¹ : Alg14ˣ) : Alg14))
      ((V : Alg14) * f0 * ((V⁻¹ : Alg14ˣ) : Alg14)) = cornerDim ℚ e0 f0 := by
  unfold cornerDim
  let S1 : Submodule ℚ Alg14 :=
    LinearMap.range ((LinearMap.mulLeft ℚ ((U : Alg14) * e0 * ((U⁻¹ : Alg14ˣ) : Alg14))).comp
      (LinearMap.mulRight ℚ ((V : Alg14) * f0 * ((V⁻¹ : Alg14ˣ) : Alg14))))
  let S2 : Submodule ℚ Alg14 :=
    LinearMap.range ((LinearMap.mulLeft ℚ e0).comp (LinearMap.mulRight ℚ f0))
  have hmap : S1.map (conjEquiv U V).toLinearMap = S2 := by
    ext y
    simp only [S1, S2, Submodule.mem_map, LinearMap.mem_range, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      refine ⟨((U⁻¹ : Alg14ˣ) : Alg14) * a * (V : Alg14), ?_⟩
      simp [conjEquiv, mul_assoc]
    · rintro ⟨b, rfl⟩
      refine ⟨_, ⟨(U : Alg14) * b * ((V⁻¹ : Alg14ˣ) : Alg14), rfl⟩, ?_⟩
      simp [conjEquiv, mul_assoc]
  have hfin : Module.finrank ℚ S1 = Module.finrank ℚ (S1.map (conjEquiv U V).toLinearMap) :=
    ((conjEquiv U V).submoduleMap S1).finrank_eq
  rw [hfin, hmap]

lemma radCornerDim_unit_conj (e0 : Alg14) (U : Alg14ˣ) :
    radCornerDim ℚ ((U : Alg14) * e0 * ((U⁻¹ : Alg14ˣ) : Alg14)) = radCornerDim ℚ e0 := by
  unfold radCornerDim
  let S1 : Submodule ℚ Alg14 :=
    Submodule.map ((LinearMap.mulLeft ℚ ((U : Alg14) * e0 * ((U⁻¹ : Alg14ˣ) : Alg14))).comp
      (LinearMap.mulRight ℚ ((U : Alg14) * e0 * ((U⁻¹ : Alg14ˣ) : Alg14))))
      ((Ring.jacobson Alg14).restrictScalars ℚ)
  let S2 : Submodule ℚ Alg14 :=
    Submodule.map ((LinearMap.mulLeft ℚ e0).comp (LinearMap.mulRight ℚ e0))
      ((Ring.jacobson Alg14).restrictScalars ℚ)
  have hmap : S1.map (conjEquiv U U).toLinearMap = S2 := by
    ext y
    simp only [S1, S2, Submodule.mem_map, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, Submodule.restrictScalars_mem, LinearEquiv.coe_coe,
      mem_jacobson_iff]
    constructor
    · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
      refine ⟨((U⁻¹ : Alg14ˣ) : Alg14) * r * (U : Alg14), rad_mul_right (rad_mul_left hr), ?_⟩
      simp [conjEquiv, mul_assoc]
    · rintro ⟨r, hr, rfl⟩
      refine ⟨_, ⟨(U : Alg14) * r * ((U⁻¹ : Alg14ˣ) : Alg14), rad_mul_right (rad_mul_left hr), rfl⟩, ?_⟩
      simp [conjEquiv, mul_assoc]
  have hfin : Module.finrank ℚ S1 = Module.finrank ℚ (S1.map (conjEquiv U U).toLinearMap) :=
    ((conjEquiv U U).submoduleMap S1).finrank_eq
  rw [hfin, hmap]

lemma cornerDim_vertIdem (i j : Fin 3) :
    cornerDim ℚ (vertIdem i) (vertIdem j) =
      Fintype.card {k : B14 // B14.src k = i ∧ B14.tgt k = j} := by
  unfold cornerDim
  let S := LinearMap.range
    ((LinearMap.mulLeft ℚ (vertIdem i)).comp (LinearMap.mulRight ℚ (vertIdem j)))
  have hmem : ∀ x : Alg14, x ∈ S ↔ ∀ k : B14, ¬ (B14.src k = i ∧ B14.tgt k = j) → x.coeff k = 0 := by
    intro x
    simp only [S, LinearMap.mem_range, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply]
    constructor
    · rintro ⟨a, rfl⟩ k hk
      rw [vertIdem_mul_coeff, mul_vertIdem_coeff]
      by_cases h1 : B14.src k = i
      · have h2 : B14.tgt k ≠ j := fun ht => hk ⟨h1, ht⟩
        simp [h1, h2]
      · simp [h1]
    · intro hx
      refine ⟨x, ext fun k => ?_⟩
      rw [vertIdem_mul_coeff, mul_vertIdem_coeff]
      by_cases h1 : B14.src k = i
      · by_cases h2 : B14.tgt k = j
        · simp [h1, h2]
        · simp [h1, h2, hx k (fun hh => h2 hh.2)]
      · simp [h1, hx k (fun hh => h1 hh.1)]
  let eqv : S ≃ₗ[ℚ] ({k : B14 // B14.src k = i ∧ B14.tgt k = j} → ℚ) :=
    { toFun := fun x k => x.1.coeff k.1
      invFun := fun f => ⟨⟨fun k => if h : B14.src k = i ∧ B14.tgt k = j then f ⟨k, h⟩ else 0⟩,
        (hmem _).mpr (fun k hk => dif_neg hk)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun x => Subtype.ext <| ext fun k => by
        by_cases h : B14.src k = i ∧ B14.tgt k = j
        · simp [h]
        · simp [h, (hmem x.1).mp x.2 k h]
      right_inv := fun f => funext fun k => by simp [k.2] }
  rw [eqv.finrank_eq, Module.finrank_pi]

lemma radCornerDim_vertIdem (i : Fin 3) :
    radCornerDim ℚ (vertIdem i) =
      Fintype.card {k : B14 // B14.src k = i ∧ B14.tgt k = i ∧ B14.deg k ≠ 0} := by
  unfold radCornerDim
  let S := Submodule.map
    ((LinearMap.mulLeft ℚ (vertIdem i)).comp (LinearMap.mulRight ℚ (vertIdem i)))
    ((Ring.jacobson Alg14).restrictScalars ℚ)
  have hmem : ∀ x : Alg14,
      x ∈ S ↔ ∀ k : B14, ¬ (B14.src k = i ∧ B14.tgt k = i ∧ B14.deg k ≠ 0) → x.coeff k = 0 := by
    intro x
    simp only [S, Submodule.mem_map, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, Submodule.restrictScalars_mem, mem_jacobson_iff]
    constructor
    · rintro ⟨r, hr, rfl⟩ k hk
      rw [vertIdem_mul_coeff, mul_vertIdem_coeff]
      by_cases h1 : B14.src k = i
      · by_cases h2 : B14.tgt k = i
        · have h3 : B14.deg k = 0 := by
            by_contra hne; exact hk ⟨h1, h2, hne⟩
          simp [h1, h2, hr k h3]
        · simp [h1, h2]
      · simp [h1]
    · intro hx
      refine ⟨x, ?_, ext fun k => ?_⟩
      · intro k hk
        exact hx k (fun hh => hh.2.2 hk)
      · rw [vertIdem_mul_coeff, mul_vertIdem_coeff]
        by_cases h1 : B14.src k = i
        · by_cases h2 : B14.tgt k = i
          · simp [h1, h2]
          · simp [h1, h2, hx k (fun hh => h2 hh.2.1)]
        · simp [h1, hx k (fun hh => h1 hh.1)]
  let eqv : S ≃ₗ[ℚ] ({k : B14 // B14.src k = i ∧ B14.tgt k = i ∧ B14.deg k ≠ 0} → ℚ) :=
    { toFun := fun x k => x.1.coeff k.1
      invFun := fun f => ⟨⟨fun k => if h : B14.src k = i ∧ B14.tgt k = i ∧ B14.deg k ≠ 0
          then f ⟨k, h⟩ else 0⟩,
        (hmem _).mpr (fun k hk => dif_neg hk)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun x => Subtype.ext <| ext fun k => by
        by_cases h : B14.src k = i ∧ B14.tgt k = i ∧ B14.deg k ≠ 0
        · simp [h]
        · simp [h, (hmem x.1).mp x.2 k h]
      right_inv := fun f => funext fun k => by simp [k.2] }
  rw [eqv.finrank_eq, Module.finrank_pi]

/-- The Cartan matrix of `Alg14` is symmetric: `[[2, 1, 2], [1, 1, 1], [2, 1, 3]]`. -/
theorem cartanSymm : CartanSymm ℚ Alg14 := by
  have hsym : ∀ i j : Fin 3,
      Fintype.card {k : B14 // B14.src k = i ∧ B14.tgt k = j} =
      Fintype.card {k : B14 // B14.src k = j ∧ B14.tgt k = i} := by decide
  have hden : ∀ i : Fin 3,
      Fintype.card {k : B14 // B14.src k = i ∧ B14.tgt k = i} =
      Fintype.card {k : B14 // B14.src k = i ∧ B14.tgt k = i ∧ B14.deg k ≠ 0} + 1 := by decide
  intro e f he hf
  obtain ⟨i, U, rfl⟩ := primitiveIdem_conj_vertIdem he
  obtain ⟨j, V, rfl⟩ := primitiveIdem_conj_vertIdem hf
  unfold cartan
  rw [cornerDim_unit_conj, cornerDim_unit_conj, cornerDim_unit_conj, cornerDim_unit_conj,
    radCornerDim_unit_conj, radCornerDim_unit_conj]
  rw [cornerDim_vertIdem, cornerDim_vertIdem, cornerDim_vertIdem, cornerDim_vertIdem,
    radCornerDim_vertIdem, radCornerDim_vertIdem]
  rw [hsym j i, hden j, hden i]
  push_cast
  ring

end Alg14

end MO366759

namespace MO366759

namespace Alg14

open CategoryTheory OMA.S_mo_366759

/-- Coordinate formula for multiplying `x` on the right by a basis vector `b`. -/
lemma mul_basisVec_coeff (x : Alg14) (b k : B14) :
    (x * basisVec b).coeff k = ∑ i : B14, if B14.mulOpt i b = some k then x.coeff i else 0 := by
  rw [mul_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single b]
  · simp
  · intro j _ hj; simp [hj]
  · intro hm; exact absurd (Finset.mem_univ _) hm

lemma basisVec_mul_basisVec (a b : B14) :
    basisVec a * basisVec b = match B14.mulOpt a b with
      | some k => basisVec k
      | none => 0 := by
  refine ext fun k => ?_
  rw [mul_basisVec_coeff, Finset.sum_eq_single a]
  · cases h : B14.mulOpt a b with
    | none => simp
    | some k0 =>
      simp only [Option.some.injEq, basisVec_coeff]
      by_cases hk : k0 = k
      · subst hk; simp
      · have hk' : k ≠ k0 := fun h' => hk h'.symm
        simp [hk, hk']
  · intro i _ hi; simp [hi]
  · intro hm; exact absurd (Finset.mem_univ _) hm

lemma sum_eq_of_unique_preimage {P : B14 → Prop} [DecidablePred P] (f : B14 → ℚ) (i0 : B14)
    (h : ∀ i : B14, P i ↔ i = i0) :
    (∑ i : B14, if P i then f i else 0) = f i0 := by
  rw [Finset.sum_eq_single i0]
  · simp [(h i0).mpr rfl]
  · intro i _ hi
    have hnp : ¬ P i := fun hp => hi ((h i).mp hp)
    simp [hnp]
  · intro hm; exact absurd (Finset.mem_univ _) hm

lemma sum_eq_zero_of_no_preimage {P : B14 → Prop} [DecidablePred P] (f : B14 → ℚ)
    (h : ∀ i : B14, ¬ P i) :
    (∑ i : B14, if P i then f i else 0) = 0 :=
  Finset.sum_eq_zero fun i _ => by simp [h i]

lemma mul_basisVec_coeff_eq (x : Alg14) (b k i0 : B14)
    (h : ∀ i : B14, B14.mulOpt i b = some k ↔ i = i0) :
    (x * basisVec b).coeff k = x.coeff i0 := by
  rw [mul_basisVec_coeff]
  exact sum_eq_of_unique_preimage _ i0 h

lemma mul_basisVec_coeff_eq_zero (x : Alg14) (b k : B14)
    (h : ∀ i : B14, B14.mulOpt i b ≠ some k) :
    (x * basisVec b).coeff k = 0 := by
  rw [mul_basisVec_coeff]
  exact sum_eq_zero_of_no_preimage _ h

lemma mul_bA_coeff (x : Alg14) (k : B14) :
    (x * basisVec B14.bA).coeff k =
      if k = B14.bA then x.coeff B14.bE0
      else if k = B14.bEA then x.coeff B14.bE
      else 0 := by
  fin_cases k
  all_goals dsimp only [B14.bA, B14.bEA]; split_ifs
  all_goals first
    | exact mul_basisVec_coeff_eq x B14.bA _ B14.bE0 (by decide)
    | exact mul_basisVec_coeff_eq x B14.bA _ B14.bE (by decide)
    | exact mul_basisVec_coeff_eq_zero x B14.bA _ (by decide)

lemma mul_bC_coeff (x : Alg14) (k : B14) :
    (x * basisVec B14.bC).coeff k =
      if k = B14.bC then x.coeff B14.bE1
      else if k = B14.bAC then x.coeff B14.bA
      else if k = B14.bEAC then x.coeff B14.bEA
      else 0 := by
  fin_cases k
  all_goals dsimp only [B14.bC, B14.bAC, B14.bEAC]; split_ifs
  all_goals first
    | exact mul_basisVec_coeff_eq x B14.bC _ B14.bE1 (by decide)
    | exact mul_basisVec_coeff_eq x B14.bC _ B14.bA (by decide)
    | exact mul_basisVec_coeff_eq x B14.bC _ B14.bEA (by decide)
    | exact mul_basisVec_coeff_eq_zero x B14.bC _ (by decide)

lemma mul_bD_coeff (x : Alg14) (k : B14) :
    (x * basisVec B14.bD).coeff k =
      if k = B14.bD then x.coeff B14.bE1
      else if k = B14.bAD then x.coeff B14.bA
      else if k = B14.bEAD then x.coeff B14.bEA
      else 0 := by
  fin_cases k
  all_goals dsimp only [B14.bD, B14.bAD, B14.bEAD]; split_ifs
  all_goals first
    | exact mul_basisVec_coeff_eq x B14.bD _ B14.bE1 (by decide)
    | exact mul_basisVec_coeff_eq x B14.bD _ B14.bA (by decide)
    | exact mul_basisVec_coeff_eq x B14.bD _ B14.bEA (by decide)
    | exact mul_basisVec_coeff_eq_zero x B14.bD _ (by decide)

lemma mul_bE_coeff (x : Alg14) (k : B14) :
    (x * basisVec B14.bE).coeff k =
      if k = B14.bE then x.coeff B14.bE2 else 0 := by
  fin_cases k
  all_goals dsimp only [B14.bE]; split_ifs
  all_goals first
    | exact mul_basisVec_coeff_eq x B14.bE _ B14.bE2 (by decide)
    | exact mul_basisVec_coeff_eq_zero x B14.bE _ (by decide)

lemma mul_bB_coeff (x : Alg14) (k : B14) :
    (x * basisVec B14.bB).coeff k =
      if k = B14.bB then x.coeff B14.bE0
      else if k = B14.bEB then x.coeff B14.bE
      else 0 := by
  fin_cases k
  all_goals dsimp only [B14.bB, B14.bEB]; split_ifs
  all_goals first
    | exact mul_basisVec_coeff_eq x B14.bB _ B14.bE0 (by decide)
    | exact mul_basisVec_coeff_eq x B14.bB _ B14.bE (by decide)
    | exact mul_basisVec_coeff_eq_zero x B14.bB _ (by decide)

lemma mul_bEA_coeff (x : Alg14) (k : B14) :
    (x * basisVec B14.bEA).coeff k =
      if k = B14.bEA then x.coeff B14.bE2 else 0 := by
  fin_cases k
  all_goals dsimp only [B14.bEA]; split_ifs
  all_goals first
    | exact mul_basisVec_coeff_eq x B14.bEA _ B14.bE2 (by decide)
    | exact mul_basisVec_coeff_eq_zero x B14.bEA _ (by decide)

lemma mul_bEB_coeff (x : Alg14) (k : B14) :
    (x * basisVec B14.bEB).coeff k =
      if k = B14.bEB then x.coeff B14.bE2 else 0 := by
  fin_cases k
  all_goals dsimp only [B14.bEB]; split_ifs
  all_goals first
    | exact mul_basisVec_coeff_eq x B14.bEB _ B14.bE2 (by decide)
    | exact mul_basisVec_coeff_eq_zero x B14.bEB _ (by decide)

lemma mul_bE_eq (x : Alg14) : x * basisVec B14.bE = piVert 2 x • basisVec B14.bE := by
  refine ext fun k => ?_
  rw [mul_bE_coeff, smul_coeff, basisVec_coeff]
  by_cases hk : k = B14.bE <;> simp [hk, piVert, B14.vertOf]

/-- Indecomposable projective left ideals `P_v = A * e_v`. -/
def PSub (v : Fin 3) : Submodule Alg14 Alg14 where
  carrier := {x | x * vertIdem v = x}
  add_mem' ha hb := by dsimp at *; rw [add_mul, ha, hb]
  zero_mem' := zero_mul _
  smul_mem' r x hx := by change r * x * vertIdem v = r * x; rw [mul_assoc, hx]

lemma mem_PSub_iff (v : Fin 3) (x : Alg14) :
    x ∈ PSub v ↔ ∀ k : B14, B14.tgt k ≠ v → x.coeff k = 0 := by
  change x * vertIdem v = x ↔ _
  constructor
  · intro hx k hk
    have := congrArg (fun a : Alg14 => a.coeff k) hx
    rw [mul_vertIdem_coeff, if_neg hk] at this
    exact this.symm
  · intro hx
    refine ext fun k => ?_
    rw [mul_vertIdem_coeff]
    by_cases hk : B14.tgt k = v
    · simp [hk]
    · simp [hk, hx k hk]

lemma PSub_eq_of_coords {v : Fin 3} {x y : PSub v}
    (h : ∀ k : B14, B14.tgt k = v → x.1.coeff k = y.1.coeff k) : x = y := by
  refine Subtype.ext (ext fun k => ?_)
  by_cases hk : B14.tgt k = v
  · exact h k hk
  · rw [(mem_PSub_iff v x.1).mp x.2 k hk, (mem_PSub_iff v y.1).mp y.2 k hk]

/-- Retraction `A →ₗ[A] P_v` showing `P_v` is projective. -/
def toPSub (v : Fin 3) : Alg14 →ₗ[Alg14] PSub v where
  toFun x := ⟨x * vertIdem v, by
    change x * vertIdem v * vertIdem v = x * vertIdem v
    rw [mul_assoc, vertIdem_isIdempotent v]⟩
  map_add' x y := Subtype.ext (add_mul x y (vertIdem v))
  map_smul' r x := Subtype.ext (mul_assoc r x (vertIdem v))

instance instProjectivePSub (v : Fin 3) : Module.Projective Alg14 (PSub v) :=
  Module.Projective.of_split (PSub v).subtype (toPSub v) (LinearMap.ext fun x => Subtype.ext x.2)

instance instCatProjectivePSub (v : Fin 3) :
    CategoryTheory.Projective (ModuleCat.of Alg14 (PSub v)) :=
  (IsProjective.iff_projective (R := Alg14) (PSub v)).mp (instProjectivePSub v)

/-- Simple left `Alg14`-module `S_v` supported at vertex `v : Fin 3`. -/
structure SimpleMod (v : Fin 3) : Type where
  val : ℚ

namespace SimpleMod

lemma ext {v : Fin 3} {x y : SimpleMod v} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

instance (v : Fin 3) : Zero (SimpleMod v) := ⟨⟨0⟩⟩
instance (v : Fin 3) : Add (SimpleMod v) := ⟨fun x y => ⟨x.val + y.val⟩⟩
instance (v : Fin 3) : Neg (SimpleMod v) := ⟨fun x => ⟨-x.val⟩⟩
instance (v : Fin 3) : Sub (SimpleMod v) := ⟨fun x y => ⟨x.val - y.val⟩⟩

instance (v : Fin 3) : AddCommGroup (SimpleMod v) where
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := ext (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)

instance (v : Fin 3) : Module Alg14 (SimpleMod v) where
  smul r x := ⟨piVert v r * x.val⟩
  one_smul x := ext (by change piVert v 1 * x.val = x.val; rw [map_one, one_mul])
  mul_smul r s x := ext (by
    change piVert v (r * s) * x.val = piVert v r * (piVert v s * x.val)
    rw [map_mul, mul_assoc])
  smul_zero _ := ext (mul_zero _)
  smul_add _ _ _ := ext (mul_add _ _ _)
  add_smul r s x := ext (by
    change piVert v (r + s) * x.val = piVert v r * x.val + piVert v s * x.val
    rw [map_add, add_mul])
  zero_smul x := ext (by change piVert v 0 * x.val = 0; rw [map_zero, zero_mul])

instance (v : Fin 3) : Module.Finite Alg14 (SimpleMod v) := by
  refine Module.Finite.of_surjective
    (LinearMap.toSpanSingleton Alg14 (SimpleMod v) ⟨1⟩) fun x => ?_
  obtain ⟨r, hr⟩ := piVert_surjective v x.val
  refine ⟨r, ext ?_⟩
  change piVert v r * 1 = x.val
  rw [mul_one, hr]

end SimpleMod

/-- Canonical projection `P_v →ₗ[A] S_v`. -/
def piPSub (v : Fin 3) : PSub v →ₗ[Alg14] SimpleMod v where
  toFun x := ⟨piVert v x.1⟩
  map_add' _ _ := SimpleMod.ext (map_add _ _ _)
  map_smul' _ _ := SimpleMod.ext (map_mul _ _ _)

lemma piPSub_surjective (v : Fin 3) : Function.Surjective (piPSub v) := by
  intro q
  refine ⟨⟨q.val • vertIdem v, by
    change (q.val • vertIdem v) * vertIdem v = q.val • vertIdem v
    rw [smul_mul_assoc, vertIdem_isIdempotent v]⟩, SimpleMod.ext ?_⟩
  change piVert v (q.val • vertIdem v) = q.val
  simp [piVert, vertIdem]

/-- Helper to certify `ShortComplex.ShortExact` in `ModuleCat.{0} Alg14`. -/
lemma shortExact_moduleCatMk {X₁ X₂ X₃ : Type}
    [AddCommGroup X₁] [AddCommGroup X₂] [AddCommGroup X₃]
    [Module Alg14 X₁] [Module Alg14 X₂] [Module Alg14 X₃]
    (f : X₁ →ₗ[Alg14] X₂) (g : X₂ →ₗ[Alg14] X₃)
    (hfg : g.comp f = 0)
    (hinj : Function.Injective f)
    (hsurj : Function.Surjective g)
    (hex : ∀ x : X₂, g x = 0 → ∃ y : X₁, f y = x) :
    (ShortComplex.moduleCatMk f g hfg).ShortExact where
  exact := (ShortComplex.moduleCat_exact_iff _).mpr hex
  mono_f := (ModuleCat.mono_iff_injective (ModuleCat.ofHom f)).mpr hinj
  epi_g := (ModuleCat.epi_iff_surjective (ModuleCat.ofHom g)).mpr hsurj

/-- Binary product preserves `HasProjectiveDimensionLT`. -/
lemma hasProjectiveDimensionLT_prod {X Y : Type}
    [AddCommGroup X] [AddCommGroup Y] [Module Alg14 X] [Module Alg14 Y] (n : ℕ)
    [hX : HasProjectiveDimensionLT (ModuleCat.of Alg14 X) n]
    [hY : HasProjectiveDimensionLT (ModuleCat.of Alg14 Y) n] :
    HasProjectiveDimensionLT (ModuleCat.of Alg14 (X × Y)) n := by
  have hfg : (LinearMap.snd Alg14 X Y).comp (LinearMap.inl Alg14 X Y) = 0 := by
    ext x; rfl
  have hse := shortExact_moduleCatMk (LinearMap.inl Alg14 X Y) (LinearMap.snd Alg14 X Y) hfg
    (fun _ _ h => congrArg Prod.fst h)
    (fun y => ⟨(0, y), rfl⟩)
    (fun p hp => ⟨p.1, Prod.ext rfl hp.symm⟩)
  exact hse.hasProjectiveDimensionLT_X₂ n hX hY

lemma hasProjectiveDimensionLT_fst_of_prod {X Y : Type}
    [AddCommGroup X] [AddCommGroup Y] [Module Alg14 X] [Module Alg14 Y] (n : ℕ)
    [HasProjectiveDimensionLT (ModuleCat.of Alg14 (X × Y)) n] :
    HasProjectiveDimensionLT (ModuleCat.of Alg14 X) n :=
  Retract.hasProjectiveDimensionLT
    { i := ModuleCat.ofHom (LinearMap.inl Alg14 X Y)
      r := ModuleCat.ofHom (LinearMap.fst Alg14 X Y)
      retract := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl) } n

lemma hasProjectiveDimensionLT_snd_of_prod {X Y : Type}
    [AddCommGroup X] [AddCommGroup Y] [Module Alg14 X] [Module Alg14 Y] (n : ℕ)
    [HasProjectiveDimensionLT (ModuleCat.of Alg14 (X × Y)) n] :
    HasProjectiveDimensionLT (ModuleCat.of Alg14 Y) n :=
  Retract.hasProjectiveDimensionLT
    { i := ModuleCat.ofHom (LinearMap.inr Alg14 X Y)
      r := ModuleCat.ofHom (LinearMap.snd Alg14 X Y)
      retract := ModuleCat.hom_ext (LinearMap.ext fun _ => rfl) } n

/-- The 2-dimensional radical submodule `M14 = ker(P₁ → S₁) = A * a ⊆ P₁`. -/
abbrev M14 : Submodule Alg14 (PSub 1) := LinearMap.ker (piPSub 1)

lemma mem_M14_eq (m : M14) :
    m.1.1 = m.1.1.coeff B14.bA • basisVec B14.bA + m.1.1.coeff B14.bEA • basisVec B14.bEA := by
  have hP := (mem_PSub_iff 1 m.1.1).mp m.1.2
  have hE1 : m.1.1.coeff B14.bE1 = 0 := congrArg SimpleMod.val m.2
  refine ext fun k => ?_
  by_cases h1 : k = B14.bA
  · subst h1; simp [B14.bA, B14.bEA]
  · by_cases h2 : k = B14.bEA
    · subst h2; simp [B14.bA, B14.bEA]
    · by_cases h3 : k = B14.bE1
      · subst h3; rw [hE1]; simp [B14.bE1, B14.bA, B14.bEA]
      · have hne : B14.tgt k ≠ 1 := by
          revert k h1 h2 h3; decide
        simp [hP k hne, h1, h2]

/-- Right multiplication by `c` maps `P₁ →ₗ[A] P₀`. -/
def mulCMap : PSub 1 →ₗ[Alg14] PSub 0 where
  toFun x := ⟨x.1 * basisVec B14.bC, (mem_PSub_iff 0 _).mpr fun k hk => by
    rw [mul_bC_coeff]
    split_ifs with h1 h2 h3
    · subst h1; exact absurd rfl hk
    · subst h2; exact absurd rfl hk
    · subst h3; exact absurd rfl hk
    · rfl⟩
  map_add' x y := Subtype.ext (add_mul x.1 y.1 _)
  map_smul' r x := Subtype.ext (mul_assoc r x.1 _)

/-- Right multiplication by `a` maps `P₀ →ₗ[A] M14`. -/
def mulAMap : PSub 0 →ₗ[Alg14] M14 where
  toFun x := ⟨⟨x.1 * basisVec B14.bA, (mem_PSub_iff 1 _).mpr fun k hk => by
    rw [mul_bA_coeff]
    split_ifs with h1 h2
    · subst h1; exact absurd rfl hk
    · subst h2; exact absurd rfl hk
    · rfl⟩, SimpleMod.ext (by
      change (x.1 * basisVec B14.bA).coeff B14.bE1 = 0
      rw [mul_bA_coeff]; simp [B14.bE1, B14.bA, B14.bEA])⟩
  map_add' x y := Subtype.ext (Subtype.ext (add_mul x.1 y.1 _))
  map_smul' r x := Subtype.ext (Subtype.ext (mul_assoc r x.1 _))

lemma mulAMap_comp_mulCMap : mulAMap.comp mulCMap = 0 := by
  refine LinearMap.ext fun x => Subtype.ext (Subtype.ext (ext fun k => ?_))
  change ((x.1 * basisVec B14.bC) * basisVec B14.bA).coeff k = 0
  rw [mul_assoc, basisVec_mul_basisVec]
  have h0 : B14.mulOpt B14.bC B14.bA = none := by decide
  rw [h0, mul_zero]; rfl

/-- SES 1: `0 → P₁ → P₀ → M14 → 0`. -/
lemma shortExact_SES1 :
    (ShortComplex.moduleCatMk mulCMap mulAMap mulAMap_comp_mulCMap).ShortExact := by
  refine shortExact_moduleCatMk mulCMap mulAMap mulAMap_comp_mulCMap ?_ ?_ ?_
  · intro x₁ x₂ h
    have hcoeff : ∀ k, (x₁.1 * basisVec B14.bC).coeff k = (x₂.1 * basisVec B14.bC).coeff k :=
      fun k => congrArg (fun a : PSub 0 => a.1.coeff k) h
    have hE1 := hcoeff B14.bC
    rw [mul_bC_coeff, mul_bC_coeff] at hE1; simp at hE1
    have hA := hcoeff B14.bAC
    rw [mul_bC_coeff, mul_bC_coeff] at hA; simp [B14.bAC, B14.bC] at hA
    have hEA := hcoeff B14.bEAC
    rw [mul_bC_coeff, mul_bC_coeff] at hEA; simp [B14.bEAC, B14.bC, B14.bAC] at hEA
    refine PSub_eq_of_coords fun k hk => ?_
    have hcases : k = B14.bE1 ∨ k = B14.bA ∨ k = B14.bEA := by revert k hk; decide
    rcases hcases with rfl | rfl | rfl
    · exact hE1
    · exact hA
    · exact hEA
  · intro m
    let y : Alg14 := m.1.1.coeff B14.bA • basisVec B14.bE0 + m.1.1.coeff B14.bEA • basisVec B14.bE
    have hy : y ∈ PSub 0 := (mem_PSub_iff 0 y).mpr fun k hk => by
      have hne1 : k ≠ B14.bE0 := fun h => hk (h ▸ rfl)
      have hne2 : k ≠ B14.bE := fun h => hk (h ▸ rfl)
      simp [y, hne1, hne2]
    refine ⟨⟨y, hy⟩, Subtype.ext (Subtype.ext (ext fun k => ?_))⟩
    have hm := congrArg (fun a : Alg14 => a.coeff k) (mem_M14_eq m)
    rw [hm]; change (y * basisVec B14.bA).coeff k = _
    rw [mul_bA_coeff]
    by_cases h1 : k = B14.bA
    · subst h1; simp [y, B14.bA, B14.bEA, B14.bE0, B14.bE]
    · by_cases h2 : k = B14.bEA
      · subst h2; simp [y, B14.bA, B14.bEA, B14.bE0, B14.bE]
      · simp [h1, h2]
  · intro x hx
    have hxA : (x.1 * basisVec B14.bA).coeff B14.bA = 0 :=
      congrArg (fun m : M14 => m.1.1.coeff B14.bA) hx
    have hxEA : (x.1 * basisVec B14.bA).coeff B14.bEA = 0 :=
      congrArg (fun m : M14 => m.1.1.coeff B14.bEA) hx
    rw [mul_bA_coeff] at hxA hxEA
    simp [B14.bA, B14.bEA] at hxA hxEA
    let y : Alg14 := x.1.coeff B14.bC • basisVec B14.bE1 +
      x.1.coeff B14.bAC • basisVec B14.bA + x.1.coeff B14.bEAC • basisVec B14.bEA
    have hy : y ∈ PSub 1 := (mem_PSub_iff 1 y).mpr fun k hk => by
      have hne1 : k ≠ B14.bE1 := fun h => hk (h ▸ rfl)
      have hne2 : k ≠ B14.bA := fun h => hk (h ▸ rfl)
      have hne3 : k ≠ B14.bEA := fun h => hk (h ▸ rfl)
      simp [y, hne1, hne2, hne3]
    refine ⟨⟨y, hy⟩, PSub_eq_of_coords fun k hk => ?_⟩
    change (y * basisVec B14.bC).coeff k = x.1.coeff k
    rw [mul_bC_coeff]
    have hcases : k = B14.bE0 ∨ k = B14.bC ∨ k = B14.bE ∨ k = B14.bAC ∨ k = B14.bEAC := by
      revert k hk; decide
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · rw [hxA]; simp [B14.bE0, B14.bC, B14.bAC, B14.bEAC]
    · simp [y, B14.bC, B14.bAC, B14.bEAC, B14.bE1, B14.bA, B14.bEA]
    · rw [hxEA]; simp [B14.bE, B14.bC, B14.bAC, B14.bEAC]
    · simp [y, B14.bC, B14.bAC, B14.bEAC, B14.bE1, B14.bA, B14.bEA]
    · simp [y, B14.bC, B14.bAC, B14.bEAC, B14.bE1, B14.bA, B14.bEA]

/-- SES 2: `0 → M14 → P₁ → S₁ → 0`. -/
lemma shortExact_SES2 :
    (ShortComplex.moduleCatMk M14.subtype (piPSub 1)
      (LinearMap.ext fun m => m.2)).ShortExact :=
  shortExact_moduleCatMk M14.subtype (piPSub 1) (LinearMap.ext fun m => m.2)
    Subtype.val_injective (piPSub_surjective 1) (fun x hx => ⟨⟨x, hx⟩, rfl⟩)

/-- Isomorphic embedding `M14 = A*a →ₗ[A] P₂` sending `a ↦ b, ea ↦ eb`. -/
def mToBMap : M14 →ₗ[Alg14] PSub 2 where
  toFun m := ⟨m.1.1.coeff B14.bA • basisVec B14.bB + m.1.1.coeff B14.bEA • basisVec B14.bEB,
    (mem_PSub_iff 2 _).mpr fun k hk => by
      have hne1 : k ≠ B14.bB := fun h => hk (h ▸ rfl)
      have hne2 : k ≠ B14.bEB := fun h => hk (h ▸ rfl)
      simp [hne1, hne2]⟩
  map_add' m₁ m₂ := Subtype.ext (ext fun k => by
    change (m₁.1.1.coeff B14.bA + m₂.1.1.coeff B14.bA) * (basisVec B14.bB).coeff k +
        (m₁.1.1.coeff B14.bEA + m₂.1.1.coeff B14.bEA) * (basisVec B14.bEB).coeff k =
      (m₁.1.1.coeff B14.bA * (basisVec B14.bB).coeff k + m₁.1.1.coeff B14.bEA * (basisVec B14.bEB).coeff k) +
      (m₂.1.1.coeff B14.bA * (basisVec B14.bB).coeff k + m₂.1.1.coeff B14.bEA * (basisVec B14.bEB).coeff k)
    ring)
  map_smul' r m := by
    refine Subtype.ext (ext fun k => ?_)
    have hm := mem_M14_eq m
    have hrm : r * m.1.1 = m.1.1.coeff B14.bA • (r * basisVec B14.bA) +
        m.1.1.coeff B14.bEA • (r * basisVec B14.bEA) := by
      conv_lhs => rw [hm]
      rw [mul_add, mul_smul_comm, mul_smul_comm]
    have hrmA : (r * m.1.1).coeff B14.bA = r.coeff B14.bE0 * m.1.1.coeff B14.bA := by
      rw [hrm, add_coeff, smul_coeff, smul_coeff, mul_bA_coeff, mul_bEA_coeff]
      simp [B14.bA, B14.bEA]; ring
    have hrmEA : (r * m.1.1).coeff B14.bEA =
        r.coeff B14.bE * m.1.1.coeff B14.bA + r.coeff B14.bE2 * m.1.1.coeff B14.bEA := by
      rw [hrm, add_coeff, smul_coeff, smul_coeff, mul_bA_coeff, mul_bEA_coeff]
      simp [B14.bA, B14.bEA]; ring
    change (r * m.1.1).coeff B14.bA * (basisVec B14.bB).coeff k +
        (r * m.1.1).coeff B14.bEA * (basisVec B14.bEB).coeff k =
      (r * (m.1.1.coeff B14.bA • basisVec B14.bB + m.1.1.coeff B14.bEA • basisVec B14.bEB)).coeff k
    rw [hrmA, hrmEA, mul_add, mul_smul_comm, mul_smul_comm, add_coeff, smul_coeff, smul_coeff,
      mul_bB_coeff, mul_bEB_coeff]
    by_cases h1 : k = B14.bB
    · subst h1; simp [B14.bB, B14.bEB]; ring
    · by_cases h2 : k = B14.bEB
      · subst h2; simp [B14.bB, B14.bEB]; ring
      · simp [h1, h2]

/-- Right multiplication by `d` maps `P₁ →ₗ[A] P₂`. -/
def mulDMap : PSub 1 →ₗ[Alg14] PSub 2 where
  toFun x := ⟨x.1 * basisVec B14.bD, (mem_PSub_iff 2 _).mpr fun k hk => by
    rw [mul_bD_coeff]
    split_ifs with h1 h2 h3
    · subst h1; exact absurd rfl hk
    · subst h2; exact absurd rfl hk
    · subst h3; exact absurd rfl hk
    · rfl⟩
  map_add' x y := Subtype.ext (add_mul x.1 y.1 _)
  map_smul' r x := Subtype.ext (mul_assoc r x.1 _)

/-- Combined map `M14 × P₁ →ₗ[A] P₂` for SES 3. -/
def ses3Map : M14 × PSub 1 →ₗ[Alg14] PSub 2 :=
  mToBMap.comp (LinearMap.fst Alg14 M14 (PSub 1)) +
  mulDMap.comp (LinearMap.snd Alg14 M14 (PSub 1))

lemma piPSub2_comp_ses3Map : (piPSub 2).comp ses3Map = 0 := by
  refine LinearMap.ext fun ⟨m, p⟩ => SimpleMod.ext ?_
  change ((mToBMap m).1 + (mulDMap p).1).coeff B14.bE2 = 0
  rw [add_coeff]
  have h1 : (mToBMap m).1.coeff B14.bE2 = 0 := by simp [mToBMap, B14.bE2, B14.bB, B14.bEB]
  have h2 : (mulDMap p).1.coeff B14.bE2 = 0 := by
    change (p.1 * basisVec B14.bD).coeff B14.bE2 = 0
    rw [mul_bD_coeff]; simp [B14.bE2, B14.bD, B14.bAD, B14.bEAD]
  rw [h1, h2, add_zero]

/-- SES 3: `0 → M14 × P₁ → P₂ → S₂ → 0`. -/
lemma shortExact_SES3 :
    (ShortComplex.moduleCatMk ses3Map (piPSub 2) piPSub2_comp_ses3Map).ShortExact := by
  refine shortExact_moduleCatMk ses3Map (piPSub 2) piPSub2_comp_ses3Map ?_ (piPSub_surjective 2) ?_
  · rintro ⟨m₁, p₁⟩ ⟨m₂, p₂⟩ h
    have hcoeff : ∀ k, (mToBMap m₁).1.coeff k + (p₁.1 * basisVec B14.bD).coeff k =
        (mToBMap m₂).1.coeff k + (p₂.1 * basisVec B14.bD).coeff k :=
      fun k => congrArg (fun a : PSub 2 => a.1.coeff k) h
    have hB := hcoeff B14.bB
    rw [mul_bD_coeff, mul_bD_coeff] at hB
    simp [mToBMap, B14.bB, B14.bEB, B14.bD, B14.bAD, B14.bEAD] at hB
    have hEB := hcoeff B14.bEB
    rw [mul_bD_coeff, mul_bD_coeff] at hEB
    simp [mToBMap, B14.bB, B14.bEB, B14.bD, B14.bAD, B14.bEAD] at hEB
    have hD := hcoeff B14.bD
    rw [mul_bD_coeff, mul_bD_coeff] at hD
    simp [mToBMap, B14.bB, B14.bEB, B14.bD] at hD
    have hAD := hcoeff B14.bAD
    rw [mul_bD_coeff, mul_bD_coeff] at hAD
    simp [mToBMap, B14.bB, B14.bEB, B14.bD, B14.bAD] at hAD
    have hEAD := hcoeff B14.bEAD
    rw [mul_bD_coeff, mul_bD_coeff] at hEAD
    simp [mToBMap, B14.bB, B14.bEB, B14.bD, B14.bAD, B14.bEAD] at hEAD
    refine Prod.ext ?_ ?_
    · refine Subtype.ext (Subtype.ext ?_)
      rw [mem_M14_eq m₁, mem_M14_eq m₂, hB, hEB]
    · refine PSub_eq_of_coords fun k hk => ?_
      have hcases : k = B14.bE1 ∨ k = B14.bA ∨ k = B14.bEA := by revert k hk; decide
      rcases hcases with rfl | rfl | rfl
      · exact hD
      · exact hAD
      · exact hEAD
  · intro x hx
    have hxE2 : x.1.coeff B14.bE2 = 0 := congrArg SimpleMod.val hx
    let mVal : Alg14 := x.1.coeff B14.bB • basisVec B14.bA + x.1.coeff B14.bEB • basisVec B14.bEA
    have hmP : mVal ∈ PSub 1 := (mem_PSub_iff 1 mVal).mpr fun k hk => by
      have hne1 : k ≠ B14.bA := fun h => hk (h ▸ rfl)
      have hne2 : k ≠ B14.bEA := fun h => hk (h ▸ rfl)
      simp [mVal, hne1, hne2]
    have hmK : (⟨mVal, hmP⟩ : PSub 1) ∈ M14 := SimpleMod.ext (by
      change mVal.coeff B14.bE1 = 0; simp [mVal, B14.bE1, B14.bA, B14.bEA])
    let pVal : Alg14 := x.1.coeff B14.bD • basisVec B14.bE1 +
      x.1.coeff B14.bAD • basisVec B14.bA + x.1.coeff B14.bEAD • basisVec B14.bEA
    have hpP : pVal ∈ PSub 1 := (mem_PSub_iff 1 pVal).mpr fun k hk => by
      have hne1 : k ≠ B14.bE1 := fun h => hk (h ▸ rfl)
      have hne2 : k ≠ B14.bA := fun h => hk (h ▸ rfl)
      have hne3 : k ≠ B14.bEA := fun h => hk (h ▸ rfl)
      simp [pVal, hne1, hne2, hne3]
    refine ⟨(⟨⟨mVal, hmP⟩, hmK⟩, ⟨pVal, hpP⟩), PSub_eq_of_coords fun k hk => ?_⟩
    change (mToBMap ⟨⟨mVal, hmP⟩, hmK⟩).1.coeff k + (pVal * basisVec B14.bD).coeff k = x.1.coeff k
    rw [mul_bD_coeff]
    have hcases : k = B14.bE2 ∨ k = B14.bB ∨ k = B14.bD ∨ k = B14.bAD ∨
        k = B14.bEB ∨ k = B14.bEAD := by revert k hk; decide
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hxE2]; simp [mToBMap, B14.bE2, B14.bB, B14.bEB, B14.bD, B14.bAD, B14.bEAD]
    · simp [mToBMap, mVal, B14.bB, B14.bEB, B14.bD, B14.bAD, B14.bEAD, B14.bA, B14.bEA]
    · simp [mToBMap, pVal, B14.bB, B14.bEB, B14.bD, B14.bAD, B14.bEAD, B14.bE1, B14.bA, B14.bEA]
    · simp [mToBMap, pVal, B14.bB, B14.bEB, B14.bD, B14.bAD, B14.bEAD, B14.bE1, B14.bA, B14.bEA]
    · simp [mToBMap, mVal, B14.bB, B14.bEB, B14.bD, B14.bAD, B14.bEAD, B14.bA, B14.bEA]
    · simp [mToBMap, pVal, B14.bB, B14.bEB, B14.bD, B14.bAD, B14.bEAD, B14.bE1, B14.bA, B14.bEA]

/-- Embedding `S₂ →ₗ[A] P₀` sending `q ↦ q • e`. -/
def s2ToEMap : SimpleMod 2 →ₗ[Alg14] PSub 0 where
  toFun q := ⟨q.val • basisVec B14.bE, (mem_PSub_iff 0 _).mpr fun k hk => by
    have hne : k ≠ B14.bE := fun h => hk (h ▸ rfl)
    simp [hne]⟩
  map_add' q₁ q₂ := Subtype.ext (add_smul q₁.val q₂.val _)
  map_smul' r q := Subtype.ext (by
    change (piVert 2 r * q.val) • basisVec B14.bE = r * (q.val • basisVec B14.bE)
    rw [mul_smul_comm, mul_bE_eq, smul_smul, mul_comm])

/-- Combined map `P₁ × S₂ →ₗ[A] P₀` for SES 4. -/
def ses4Map : PSub 1 × SimpleMod 2 →ₗ[Alg14] PSub 0 :=
  mulCMap.comp (LinearMap.fst Alg14 (PSub 1) (SimpleMod 2)) +
  s2ToEMap.comp (LinearMap.snd Alg14 (PSub 1) (SimpleMod 2))

lemma piPSub0_comp_ses4Map : (piPSub 0).comp ses4Map = 0 := by
  refine LinearMap.ext fun ⟨p, q⟩ => SimpleMod.ext ?_
  change ((mulCMap p).1 + (s2ToEMap q).1).coeff B14.bE0 = 0
  rw [add_coeff]
  have h1 : (mulCMap p).1.coeff B14.bE0 = 0 := by
    change (p.1 * basisVec B14.bC).coeff B14.bE0 = 0
    rw [mul_bC_coeff]; simp [B14.bE0, B14.bC, B14.bAC, B14.bEAC]
  have h2 : (s2ToEMap q).1.coeff B14.bE0 = 0 := by simp [s2ToEMap, B14.bE0, B14.bE]
  rw [h1, h2, add_zero]

/-- SES 4: `0 → P₁ × S₂ → P₀ → S₀ → 0`. -/
lemma shortExact_SES4 :
    (ShortComplex.moduleCatMk ses4Map (piPSub 0) piPSub0_comp_ses4Map).ShortExact := by
  refine shortExact_moduleCatMk ses4Map (piPSub 0) piPSub0_comp_ses4Map ?_ (piPSub_surjective 0) ?_
  · rintro ⟨p₁, q₁⟩ ⟨p₂, q₂⟩ h
    have hcoeff : ∀ k, (p₁.1 * basisVec B14.bC).coeff k + (q₁.val • basisVec B14.bE).coeff k =
        (p₂.1 * basisVec B14.bC).coeff k + (q₂.val • basisVec B14.bE).coeff k :=
      fun k => congrArg (fun a : PSub 0 => a.1.coeff k) h
    have hC := hcoeff B14.bC
    rw [mul_bC_coeff, mul_bC_coeff] at hC
    simp [B14.bC, B14.bE] at hC
    have hAC := hcoeff B14.bAC
    rw [mul_bC_coeff, mul_bC_coeff] at hAC
    simp [B14.bC, B14.bAC, B14.bE] at hAC
    have hEAC := hcoeff B14.bEAC
    rw [mul_bC_coeff, mul_bC_coeff] at hEAC
    simp [B14.bC, B14.bAC, B14.bEAC, B14.bE] at hEAC
    have hE := hcoeff B14.bE
    rw [mul_bC_coeff, mul_bC_coeff] at hE
    simp [B14.bC, B14.bAC, B14.bEAC, B14.bE] at hE
    refine Prod.ext ?_ (SimpleMod.ext hE)
    refine PSub_eq_of_coords fun k hk => ?_
    have hcases : k = B14.bE1 ∨ k = B14.bA ∨ k = B14.bEA := by revert k hk; decide
    rcases hcases with rfl | rfl | rfl
    · exact hC
    · exact hAC
    · exact hEAC
  · intro x hx
    have hxE0 : x.1.coeff B14.bE0 = 0 := congrArg SimpleMod.val hx
    let pVal : Alg14 := x.1.coeff B14.bC • basisVec B14.bE1 +
      x.1.coeff B14.bAC • basisVec B14.bA + x.1.coeff B14.bEAC • basisVec B14.bEA
    have hpP : pVal ∈ PSub 1 := (mem_PSub_iff 1 pVal).mpr fun k hk => by
      have hne1 : k ≠ B14.bE1 := fun h => hk (h ▸ rfl)
      have hne2 : k ≠ B14.bA := fun h => hk (h ▸ rfl)
      have hne3 : k ≠ B14.bEA := fun h => hk (h ▸ rfl)
      simp [pVal, hne1, hne2, hne3]
    refine ⟨(⟨pVal, hpP⟩, ⟨x.1.coeff B14.bE⟩), PSub_eq_of_coords fun k hk => ?_⟩
    change (pVal * basisVec B14.bC).coeff k + (x.1.coeff B14.bE • basisVec B14.bE).coeff k = x.1.coeff k
    rw [mul_bC_coeff]
    have hcases : k = B14.bE0 ∨ k = B14.bC ∨ k = B14.bE ∨ k = B14.bAC ∨ k = B14.bEAC := by
      revert k hk; decide
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · rw [hxE0]; simp [B14.bE0, B14.bC, B14.bAC, B14.bEAC, B14.bE]
    · simp [pVal, B14.bC, B14.bAC, B14.bEAC, B14.bE, B14.bE1, B14.bA, B14.bEA]
    · simp [B14.bC, B14.bAC, B14.bEAC, B14.bE]
    · simp [pVal, B14.bC, B14.bAC, B14.bEAC, B14.bE, B14.bE1, B14.bA, B14.bEA]
    · simp [pVal, B14.bC, B14.bAC, B14.bEAC, B14.bE, B14.bE1, B14.bA, B14.bEA]

/-- Projective dimension upper bounds from SES 1..4. -/
lemma pdim_M14_le_1 : HasProjectiveDimensionLE (ModuleCat.of Alg14 M14) 1 :=
  shortExact_SES1.hasProjectiveDimensionLT_X₃ 1
    (show HasProjectiveDimensionLT (ModuleCat.of Alg14 (PSub 1)) 1 from inferInstance)
    (show HasProjectiveDimensionLT (ModuleCat.of Alg14 (PSub 0)) 2 from inferInstance)

lemma pdim_S1_le_2 : HasProjectiveDimensionLE (ModuleCat.of Alg14 (SimpleMod 1)) 2 :=
  shortExact_SES2.hasProjectiveDimensionLT_X₃ 2 pdim_M14_le_1
    (show HasProjectiveDimensionLT (ModuleCat.of Alg14 (PSub 1)) 3 from inferInstance)

lemma pdim_S2_le_2 : HasProjectiveDimensionLE (ModuleCat.of Alg14 (SimpleMod 2)) 2 := by
  have : HasProjectiveDimensionLE (ModuleCat.of Alg14 M14) 1 := pdim_M14_le_1
  have hprod : HasProjectiveDimensionLT (ModuleCat.of Alg14 (M14 × PSub 1)) 2 :=
    hasProjectiveDimensionLT_prod 2
  exact shortExact_SES3.hasProjectiveDimensionLT_X₃ 2 hprod
    (show HasProjectiveDimensionLT (ModuleCat.of Alg14 (PSub 2)) 3 from inferInstance)

lemma pdim_S0_le_3 : HasProjectiveDimensionLE (ModuleCat.of Alg14 (SimpleMod 0)) 3 := by
  have : HasProjectiveDimensionLE (ModuleCat.of Alg14 (SimpleMod 2)) 2 := pdim_S2_le_2
  have hprod : HasProjectiveDimensionLT (ModuleCat.of Alg14 (PSub 1 × SimpleMod 2)) 3 :=
    hasProjectiveDimensionLT_prod 3
  exact shortExact_SES4.hasProjectiveDimensionLT_X₃ 3 hprod
    (show HasProjectiveDimensionLT (ModuleCat.of Alg14 (PSub 0)) 4 from inferInstance)

lemma pdim_SimpleMod_le_3 (v : Fin 3) :
    HasProjectiveDimensionLE (ModuleCat.of Alg14 (SimpleMod v)) 3 := by
  fin_cases v
  · exact pdim_S0_le_3
  · exact @hasProjectiveDimensionLT_of_ge _ _ _ (ModuleCat.of Alg14 (SimpleMod 1)) 3 4 (by omega)
      pdim_S1_le_2
  · exact @hasProjectiveDimensionLT_of_ge _ _ _ (ModuleCat.of Alg14 (SimpleMod 2)) 3 4 (by omega)
      pdim_S2_le_2

/-- Every finitely generated left `Alg14`-module has projective dimension `≤ 3`. -/
theorem glDimLE_three : GlDimLE Alg14 3 := by
  intro M _ _ _
  let _ : Module ℚ M := Module.compHom M (algebraMap ℚ Alg14)
  have : IsScalarTower ℚ Alg14 M :=
    { smul_assoc := fun q a m => by
        change (q • a) • m = (algebraMap ℚ Alg14 q) • (a • m)
        rw [← mul_smul, Algebra.smul_def] }
  have : Module.Finite ℚ M := Module.Finite.trans Alg14 M
  suffices ∀ (n : ℕ) (N : Type) [AddCommGroup N] [Module Alg14 N] [Module ℚ N]
      [IsScalarTower ℚ Alg14 N] [Module.Finite ℚ N],
      Module.finrank ℚ N = n → HasProjectiveDimensionLE (ModuleCat.of Alg14 N) 3 by
    exact this (Module.finrank ℚ M) M rfl
  intro n
  induction n with
  | zero =>
    intro N _ _ _ _ _ hfin
    have hsub : Subsingleton N := Module.finrank_zero_iff.mp hfin
    have hzero : Limits.IsZero (ModuleCat.of Alg14 N) :=
      ModuleCat.isZero_iff_subsingleton.mpr hsub
    have hlt0 : HasProjectiveDimensionLT (ModuleCat.of Alg14 N) 0 := hzero.hasProjectiveDimensionLT_zero
    exact @hasProjectiveDimensionLT_of_ge _ _ _ (ModuleCat.of Alg14 N) 0 4 (by omega) hlt0
  | succ n ih =>
    intro N _ _ _ _ _ hfin
    have hnt : Nontrivial N := by
      by_contra h
      have : Subsingleton N := not_nontrivial_iff_subsingleton.mp h
      have : Module.finrank ℚ N = 0 := Module.finrank_zero_of_subsingleton
      omega
    obtain ⟨x0, hx0⟩ := exists_ne (0 : N)
    have hex_y : ∃ y : N, y ≠ 0 ∧ ∀ r ∈ radSet, r • y = 0 := by
      by_cases h1 : ∀ r ∈ radSet, r • x0 = 0
      · exact ⟨x0, hx0, h1⟩
      · push Not at h1
        rcases h1 with ⟨r1, hr1, hx1⟩
        by_cases h2 : ∀ r ∈ radSet, r • (r1 • x0) = 0
        · exact ⟨r1 • x0, hx1, h2⟩
        · push Not at h2
          rcases h2 with ⟨r2, hr2, hx2⟩
          by_cases h3 : ∀ r ∈ radSet, r • (r2 • (r1 • x0)) = 0
          · exact ⟨r2 • (r1 • x0), hx2, h3⟩
          · push Not at h3
            rcases h3 with ⟨r3, hr3, hx3⟩
            refine ⟨r3 • (r2 • (r1 • x0)), hx3, fun r4 hr4 => ?_⟩
            rw [← mul_smul, ← mul_smul, ← mul_smul, rad_mul_four hr4 hr3 hr2 hr1, zero_smul]
    obtain ⟨y, hy0, hyrad⟩ := hex_y
    have hsum_y : vertIdem 0 • y + vertIdem 1 • y + vertIdem 2 • y = y := by
      rw [← add_smul, ← add_smul, sum_vertIdem, one_smul]
    have hex_v : ∃ v : Fin 3, vertIdem v • y ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hy0
      rw [← hsum_y, hall 0, hall 1, hall 2, add_zero, add_zero]
    obtain ⟨v, hz0⟩ := hex_v
    let z : N := vertIdem v • y
    have hact : ∀ r : Alg14, r • z = (piVert v r) • z := by
      intro r
      have hrad_elem : r * vertIdem v - piVert v r • vertIdem v ∈ radSet := by
        rw [mem_radSet_iff]
        refine ⟨?_, ?_, ?_⟩ <;> {
          rw [sub_coeff, mul_vertIdem_coeff, smul_coeff, vertIdem, basisVec_coeff]
          fin_cases v <;> simp [piVert, B14.vertOf, B14.tgt, B14.bE0, B14.bE1, B14.bE2]
        }
      have hzero : (r * vertIdem v - piVert v r • vertIdem v) • y = 0 := hyrad _ hrad_elem
      rw [sub_smul, mul_smul, smul_assoc] at hzero
      exact sub_eq_zero.mp hzero
    let L : Submodule Alg14 N := Submodule.span Alg14 {z}
    have hL_mem : ∀ w : N, w ∈ L ↔ ∃ q : ℚ, q • z = w := by
      intro w
      rw [Submodule.mem_span_singleton]
      constructor
      · rintro ⟨r, rfl⟩
        exact ⟨piVert v r, (hact r).symm⟩
      · rintro ⟨q, rfl⟩
        refine ⟨q • vertIdem v, ?_⟩
        rw [hact]
        have : piVert v (q • vertIdem v) = q := by simp [piVert, vertIdem]
        rw [this]
    let eL : SimpleMod v ≃ₗ[Alg14] L :=
      LinearEquiv.ofBijective
        { toFun := fun q => ⟨q.val • z, (hL_mem _).mpr ⟨q.val, rfl⟩⟩
          map_add' := fun q₁ q₂ => Subtype.ext (add_smul q₁.val q₂.val z)
          map_smul' := fun r q => Subtype.ext (by
            change (piVert v r * q.val) • z = r • (q.val • z)
            rw [smul_comm r q.val z, hact r, ← mul_smul, mul_comm]) }
        ⟨fun q₁ q₂ h => SimpleMod.ext (by
          have h1 : (q₁.val - q₂.val) • z = 0 := by
            rw [sub_smul, sub_eq_zero]
            exact congrArg Subtype.val h
          rcases smul_eq_zero.mp h1 with hq | hz
          · exact sub_eq_zero.mp hq
          · exact absurd hz hz0),
         fun w => by
          obtain ⟨q, hq⟩ := (hL_mem w.1).mp w.2
          exact ⟨⟨q⟩, Subtype.ext hq⟩⟩
    have : HasProjectiveDimensionLE (ModuleCat.of Alg14 (SimpleMod v)) 3 :=
      pdim_SimpleMod_le_3 v
    have hL_pdim : HasProjectiveDimensionLE (ModuleCat.of Alg14 L) 3 :=
      ModuleCat.hasProjectiveDimensionLE_of_linearEquiv
        (M := ModuleCat.of Alg14 (SimpleMod v)) (N := ModuleCat.of Alg14 L) eL 3
    let eLQ : ℚ ≃ₗ[ℚ] L.restrictScalars ℚ :=
      LinearEquiv.ofBijective
        { toFun := fun q => ⟨q • z, (hL_mem _).mpr ⟨q, rfl⟩⟩
          map_add' := fun q₁ q₂ => Subtype.ext (add_smul q₁ q₂ z)
          map_smul' := fun q₁ q₂ => Subtype.ext (mul_smul q₁ q₂ z) }
        ⟨fun q₁ q₂ h => by
          have h1 : (q₁ - q₂) • z = 0 := by
            rw [sub_smul, sub_eq_zero]
            exact congrArg Subtype.val h
          rcases smul_eq_zero.mp h1 with hq | hz
          · exact sub_eq_zero.mp hq
          · exact absurd hz hz0,
         fun w => by
          obtain ⟨q, hq⟩ := (hL_mem w.1).mp w.2
          exact ⟨q, Subtype.ext hq⟩⟩
    have hfinL : Module.finrank ℚ (L.restrictScalars ℚ) = 1 := by
      rw [← eLQ.finrank_eq, Module.finrank_self]
    have : Module.Finite ℚ (N ⧸ L) := Module.Finite.of_surjective (L.mkQ.restrictScalars ℚ)
      L.mkQ_surjective
    have hfinQ : Module.finrank ℚ (N ⧸ L) = n := by
      let qMap : (N ⧸ L.restrictScalars ℚ) →ₗ[ℚ] (N ⧸ L) :=
        Submodule.liftQ (L.restrictScalars ℚ) (L.mkQ.restrictScalars ℚ)
          (fun a ha => (Submodule.Quotient.mk_eq_zero L).mpr ha)
      have hqBij : Function.Bijective qMap := by
        constructor
        · intro x y hxy
          induction x using Submodule.Quotient.induction_on with | H a =>
          induction y using Submodule.Quotient.induction_on with | H b =>
          have hsub : L.mkQ (a - b) = 0 := by
            rw [map_sub, sub_eq_zero]; exact hxy
          have hmem : a - b ∈ L := (Submodule.Quotient.mk_eq_zero L).mp hsub
          exact (Submodule.Quotient.eq (L.restrictScalars ℚ)).mpr hmem
        · intro y
          induction y using Submodule.Quotient.induction_on with | H a =>
          exact ⟨(L.restrictScalars ℚ).mkQ a, rfl⟩
      let hqeq : (N ⧸ L.restrictScalars ℚ) ≃ₗ[ℚ] (N ⧸ L) := LinearEquiv.ofBijective qMap hqBij
      have hadd := Submodule.finrank_quotient_add_finrank (L.restrictScalars ℚ)
      rw [hqeq.finrank_eq, hfinL, hfin] at hadd
      omega
    have hQ_pdim : HasProjectiveDimensionLE (ModuleCat.of Alg14 (N ⧸ L)) 3 := ih (N ⧸ L) hfinQ
    have hse : (ShortComplex.moduleCatMk L.subtype L.mkQ
        (LinearMap.ext fun w => (Submodule.Quotient.mk_eq_zero L).mpr w.2)).ShortExact :=
      shortExact_moduleCatMk L.subtype L.mkQ
        (LinearMap.ext fun w => (Submodule.Quotient.mk_eq_zero L).mpr w.2)
        Subtype.val_injective L.mkQ_surjective
        (fun w hw => ⟨⟨w, (Submodule.Quotient.mk_eq_zero L).mp hw⟩, rfl⟩)
    exact hse.hasProjectiveDimensionLT_X₂ 4 hL_pdim hQ_pdim

/-- `M14` is NOT projective: the cover `P₀ → M14` does not split. -/
lemma not_projective_M14 : ¬ Module.Projective Alg14 M14 := by
  intro hproj
  have hsurj : Function.Surjective mulAMap := shortExact_SES1.moduleCat_surjective_g
  obtain ⟨s, hs⟩ := Module.projective_lifting_property mulAMap LinearMap.id hsurj
  have hba_P : basisVec B14.bA ∈ PSub 1 := (mem_PSub_iff 1 _).mpr fun k hk => by
    have hne : k ≠ B14.bA := fun h => hk (h ▸ rfl)
    simp [hne]
  have hba_M : (⟨basisVec B14.bA, hba_P⟩ : PSub 1) ∈ M14 := SimpleMod.ext (by
    change (basisVec B14.bA).coeff B14.bE1 = 0
    simp [B14.bE1, B14.bA])
  let aM : M14 := ⟨⟨basisVec B14.bA, hba_P⟩, hba_M⟩
  let y : PSub 0 := s aM
  have hya : (y.1 * basisVec B14.bA).coeff B14.bA = 1 := by
    have h1 : mulAMap y = aM := congrArg (fun f => f aM) hs
    have h2 := congrArg (fun m : M14 => m.1.1.coeff B14.bA) h1
    simpa [aM, mulAMap] using h2
  rw [mul_bA_coeff] at hya
  simp [B14.bA] at hya
  have hca : basisVec B14.bC • aM = 0 := by
    refine Subtype.ext (Subtype.ext ?_)
    change basisVec B14.bC * basisVec B14.bA = 0
    rw [basisVec_mul_basisVec]
    have : B14.mulOpt B14.bC B14.bA = none := by decide
    rw [this]
  have hcy : basisVec B14.bC * y.1 = 0 := by
    have h1 : basisVec B14.bC • y = 0 := by
      calc basisVec B14.bC • y = s (basisVec B14.bC • aM) := (s.map_smul _ _).symm
        _ = s 0 := by rw [hca]
        _ = 0 := s.map_zero
    exact congrArg Subtype.val h1
  have hcyC : (basisVec B14.bC * y.1).coeff B14.bC = 0 := congrArg (fun a => a.coeff B14.bC) hcy
  have hcyC' : (basisVec B14.bC * y.1).coeff B14.bC = y.1.coeff B14.bE0 := by
    rw [mul_coeff, Finset.sum_eq_single B14.bC]
    · simp only [basisVec_coeff, ↓reduceIte, one_mul]
      exact sum_eq_of_unique_preimage (fun j => y.1.coeff j) B14.bE0 (by decide)
    · intro i _ hi; simp [hi]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hcyC', hya] at hcyC
  exact one_ne_zero hcyC

/-- `Alg14` does NOT have global dimension `≤ 2`. -/
theorem not_glDimLE_two : ¬ GlDimLE Alg14 2 := by
  intro hgl2
  have hS0 : HasProjectiveDimensionLE (ModuleCat.of Alg14 (SimpleMod 0)) 2 := hgl2 (SimpleMod 0)
  have h4 : HasProjectiveDimensionLT (ModuleCat.of Alg14 (PSub 1 × SimpleMod 2)) 2 :=
    (shortExact_SES4.hasProjectiveDimensionLT_X₃_iff 1 (instCatProjectivePSub 0)).mp hS0
  have : HasProjectiveDimensionLT (ModuleCat.of Alg14 (PSub 1 × SimpleMod 2)) 2 := h4
  have hS2 : HasProjectiveDimensionLT (ModuleCat.of Alg14 (SimpleMod 2)) 2 :=
    hasProjectiveDimensionLT_snd_of_prod (X := PSub 1) (Y := SimpleMod 2) 2
  have h3 : HasProjectiveDimensionLT (ModuleCat.of Alg14 (M14 × PSub 1)) 1 :=
    (shortExact_SES3.hasProjectiveDimensionLT_X₃_iff 0 (instCatProjectivePSub 2)).mp hS2
  have : HasProjectiveDimensionLT (ModuleCat.of Alg14 (M14 × PSub 1)) 1 := h3
  have hM14 : HasProjectiveDimensionLT (ModuleCat.of Alg14 M14) 1 :=
    hasProjectiveDimensionLT_fst_of_prod (X := M14) (Y := PSub 1) 1
  have hcatM : CategoryTheory.Projective (ModuleCat.of Alg14 M14) :=
    projective_iff_hasProjectiveDimensionLT_one.mpr hM14
  have hM14_proj : Module.Projective Alg14 M14 :=
    (IsProjective.iff_projective (R := Alg14) M14).mpr hcatM
  exact not_projective_M14 hM14_proj

/-- Main disproof of `OMA.S_mo_366759.main`. -/
theorem disproof_main : ¬ (∀ (K A : Type) [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A],
    CartanSymm K A → (∃ d : ℕ, GlDimLE A d) →
      (∀ n : ℕ, GlDimLE A (2 * n + 1) → GlDimLE A (2 * n)) ∧
        ∀ n : ℕ, DomDimGE A (2 * n + 1) (ModuleCat.of A A) →
          DomDimGE A (2 * n + 2) (ModuleCat.of A A)) := by
  intro hmain
  have h := (hmain ℚ Alg14 cartanSymm ⟨3, glDimLE_three⟩).1 1 glDimLE_three
  exact not_glDimLE_two h

end Alg14

end MO366759

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_366759.main) :=
  MO366759.Alg14.disproof_main
