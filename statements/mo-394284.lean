import Mathlib.Init

/-!
# Formal Statement for mo-394284: Bialgebras from Mixed Bruhat Sheaves

Reference: MathOverflow 394284 ("Bialgebras from mixed Bruhat sheaves"),
Kapranov-Schechtman, *Parabolic induction and perverse sheaves on h/W* (arXiv:2006.04285,
Def. 1.9, Def. 2.1, Thm. 2.6, Sec. 8.A), and Kapranov-Schechtman,
*Contingency tables with variable margins* (SIGMA 16, 2020, 062).

## Mathematical Resolution Formalized

In Kapranov-Schechtman's double Coxeter stratification of `Sym^n(C) = h_n / S_n`,
cells `U_M` are indexed by contingency matrices `M = (m_{ij})` of weight `n`
(nonnegative integer matrices with no zero rows, no zero columns, and entry sum `n`).
Two partial orders `<= '` (merging adjacent columns) and `<= ''` (merging adjacent rows)
record cell incidence. A contraction `M -> N` is **anodyne** (Def. 1.9) precisely when
`U_M` and `U_N` lie in the same complex multiplicity stratum of `Sym^n(C)`, i.e., when
`M` and `N` have the same multiset of positive entries.

For `n = 3`, the question considers four contingency matrices:
- `M1 = [[2, 0], [0, 1]]`
- `M2 = [[1, 1], [1, 0]]`
- `M3 = [[2], [1]]`
- `M4 = [[2, 1]]`

and asks why assuming all contractions among them are anodyne forces the impossible
isomorphism `E_3(A)(M1) ~= E_3(A)(M3) ~= E_3(A)(M2)`.

The theorem establishes four complete results:
1. **General Anodyne Characterization (all `n`)**: An elementary horizontal (resp. vertical)
   contraction of a contingency matrix `M` is anodyne if and only if no two positive entries
   collide in the merged columns (resp. rows), if and only if the number of nonzero entries
   is preserved.
2. **Exact Diagnosis of the `n = 3` Fallacy**: `M1, M3, M4` lie in the `{2, 1}` stratum
   (2 distinct points), and `M1 ->' M3`, `M1 ->'' M4` are anodyne; by contrast, `M2` has
   three nonzero entries `{1, 1, 1}` and lies in the open stratum (3 distinct points), so
   both `M2 ->' M3` and `M2 ->'' M4` are non-anodyne.
3. **Complete Enumeration of the `{2, 1}` Stratum in `CM_3`**: The `{2, 1}` complex stratum
   is refined into precisely 8 (not 4) contingency matrices of weight 3 (2 of size `1 x 2`,
   2 of size `2 x 1`, and 4 of size `2 x 2`), pairwise distinct and excluding `M2`.
4. **Mixed Bruhat Sheaf `E_3(A)` and Graded Bialgebra Counterexample**: For every graded
   bialgebra `A` in any preadditive braided monoidal category `V`, the anodyne structure
   maps `E_3(A)(M1) -> E_3(A)(M3)`, `E_3(A)(M4) -> E_3(A)(M1)`, and the braided anodyne map
   `E_3(A)([[1, 2]]) -> E_3(A)([[0, 2], [1, 0]])` are isomorphisms; yet there exists a
   preadditive braided monoidal category `V` and a graded bialgebra `A` in `V`
   (concretely the exterior graded bialgebra `F_2[x]/(x^2)` in `FinVec(F_2)`) for which
   `E_3(A)(M2)` is not isomorphic to `E_3(A)(M3)` or `E_3(A)(M4)`, and the non-anodyne
   multiplication/comultiplication structure maps fail to be isomorphisms.
-/

namespace OMA.S_mo_394284

/-! ## Section 1: Contingency Matrices, Contractions, and Anodyne Inequalities -/

/-- Sum of `f i` for `i : Fin n`. -/
def finSum : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => f ⟨0, Nat.zero_lt_succ n⟩ + finSum (fun i : Fin n => f i.succ)

/-- A contingency matrix of total weight `n`: a `p x q` nonnegative integer matrix
    with no zero rows, no zero columns, and total entry sum equal to `n`. -/
structure ContingencyMatrix (n : Nat) where
  p : Nat
  q : Nat
  entry : Fin p → Fin q → Nat
  row_pos : ∀ i : Fin p, 0 < finSum (fun j => entry i j)
  col_pos : ∀ j : Fin q, 0 < finSum (fun i => entry i j)
  total_eq : finSum (fun i => finSum (fun j => entry i j)) = n

/-- Equality of contingency matrices up to dimension and entry values. -/
def cmEq {n : Nat} (M N : ContingencyMatrix n) : Prop :=
  ∃ (hp : M.p = N.p) (hq : M.q = N.q),
    ∀ (i : Fin M.p) (j : Fin M.q),
      M.entry i j = N.entry ⟨i.val, hp ▸ i.isLt⟩ ⟨j.val, hq ▸ j.isLt⟩

/-- Multiplicity of positive integer `k` among the entries of `M` (0 for `k = 0`).
    This function encodes the unordered multiplicity partition `lambda(M)` of `n`,
    i.e., the complex stratum of `Sym^n(C)` containing the cell `U_M`. -/
def stratumCount {n : Nat} (M : ContingencyMatrix n) (k : Nat) : Nat :=
  if k = 0 then 0
  else finSum (fun i => finSum (fun j => if M.entry i j = k then 1 else 0))

/-- Number of nonzero entries of `M`, equal to the number of distinct points in `C`
    (the complex dimension of the multiplicity stratum containing `U_M`). -/
def numPoints {n : Nat} (M : ContingencyMatrix n) : Nat :=
  finSum (fun i => finSum (fun j => if 0 < M.entry i j then 1 else 0))

/-- Kapranov-Schechtman Definition 1.9: two contingency matrices lie in the same
    complex stratum (so any incidence relation between them is anodyne) iff they
    have the exact same multiset of positive entries. -/
def IsAnodyne {n : Nat} (M N : ContingencyMatrix n) : Prop :=
  stratumCount M = stratumCount N

/-- Elementary horizontal contraction `M ->' N` (merging adjacent columns `c` and `c + 1`
    by adding their entries). -/
def HorStep {n : Nat} (M N : ContingencyMatrix n) : Prop :=
  ∃ (hp : M.p = N.p) (hq : M.q = N.q + 1) (c : Fin N.q),
    ∀ (i : Fin M.p) (j : Fin N.q),
      N.entry ⟨i.val, hp ▸ i.isLt⟩ j =
        if j.val < c.val then
          M.entry i ⟨j.val, by omega⟩
        else if j.val = c.val then
          M.entry i ⟨c.val, by omega⟩ + M.entry i ⟨c.val + 1, by omega⟩
        else
          M.entry i ⟨j.val + 1, by omega⟩

/-- Elementary vertical contraction `M ->'' N` (merging adjacent rows `r` and `r + 1`
    by adding their entries). -/
def VerStep {n : Nat} (M N : ContingencyMatrix n) : Prop :=
  ∃ (hp : M.p = N.p + 1) (hq : M.q = N.q) (r : Fin N.p),
    ∀ (i : Fin N.p) (j : Fin M.q),
      N.entry i ⟨j.val, hq ▸ j.isLt⟩ =
        if i.val < r.val then
          M.entry ⟨i.val, by omega⟩ j
        else if i.val = r.val then
          M.entry ⟨r.val, by omega⟩ j + M.entry ⟨r.val + 1, by omega⟩ j
        else
          M.entry ⟨i.val + 1, by omega⟩ j

/-- No two positive entries collide when merging adjacent columns `c` and `c + 1`. -/
def HorNoCollision {n : Nat} (M : ContingencyMatrix n) (c : Nat) (hc : c + 1 < M.q) : Prop :=
  ∀ i : Fin M.p, M.entry i ⟨c, by omega⟩ = 0 ∨ M.entry i ⟨c + 1, hc⟩ = 0

/-- No two positive entries collide when merging adjacent rows `r` and `r + 1`. -/
def VerNoCollision {n : Nat} (M : ContingencyMatrix n) (r : Nat) (hr : r + 1 < M.p) : Prop :=
  ∀ j : Fin M.q, M.entry ⟨r, by omega⟩ j = 0 ∨ M.entry ⟨r + 1, hr⟩ j = 0

/-! ## Section 2: The Weight-3 Contingency Matrices and the `{2, 1}` Stratum -/

/-- Helper to construct a `1 x 2` contingency matrix of weight 3. -/
def mk1x2 (a b : Nat) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 3) : ContingencyMatrix 3 where
  p := 1
  q := 2
  entry := fun _ j => if j.val = 0 then a else b
  row_pos := fun _ => by dsimp [finSum]; omega
  col_pos := fun j => by
    rcases j with ⟨j, hj⟩
    cases j with
    | zero => dsimp [finSum]; omega
    | succ j' => cases j' with | zero => dsimp [finSum]; omega | succ _ => omega
  total_eq := by dsimp [finSum]; omega

/-- Helper to construct a `2 x 1` contingency matrix of weight 3. -/
def mk2x1 (a b : Nat) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 3) : ContingencyMatrix 3 where
  p := 2
  q := 1
  entry := fun i _ => if i.val = 0 then a else b
  row_pos := fun i => by
    rcases i with ⟨i, hi⟩
    cases i with
    | zero => dsimp [finSum]; omega
    | succ i' => cases i' with | zero => dsimp [finSum]; omega | succ _ => omega
  col_pos := fun _ => by dsimp [finSum]; omega
  total_eq := by dsimp [finSum]; omega

/-- Helper to construct a `2 x 2` contingency matrix of weight 3. -/
def mk2x2 (a b c d : Nat) (hr0 : 0 < a + b) (hr1 : 0 < c + d)
    (hc0 : 0 < a + c) (hc1 : 0 < b + d) (htot : a + b + (c + d) = 3) : ContingencyMatrix 3 where
  p := 2
  q := 2
  entry := fun i j =>
    if i.val = 0 then (if j.val = 0 then a else b)
    else (if j.val = 0 then c else d)
  row_pos := fun i => by
    rcases i with ⟨i, hi⟩
    cases i with
    | zero => dsimp [finSum]; omega
    | succ i' => cases i' with | zero => dsimp [finSum]; omega | succ _ => omega
  col_pos := fun j => by
    rcases j with ⟨j, hj⟩
    cases j with
    | zero => dsimp [finSum]; omega
    | succ j' => cases j' with | zero => dsimp [finSum]; omega | succ _ => omega
  total_eq := by dsimp [finSum]; omega

/-- `M1 = [[2, 0], [0, 1]]` (stratum `{2, 1}`, real cell dimension 4). -/
def M1 : ContingencyMatrix 3 :=
  mk2x2 2 0 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `M2 = [[1, 1], [1, 0]]` (stratum `{1, 1, 1}`, 3 distinct points — NOT in `{2, 1}`). -/
def M2 : ContingencyMatrix 3 :=
  mk2x2 1 1 1 0 (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `M3 = [[2], [1]]` (stratum `{2, 1}`, real cell dimension 3). -/
def M3 : ContingencyMatrix 3 :=
  mk2x1 2 1 (by decide) (by decide) (by decide)

/-- `M4 = [[2, 1]]` (stratum `{2, 1}`, real cell dimension 3). -/
def M4 : ContingencyMatrix 3 :=
  mk1x2 2 1 (by decide) (by decide) (by decide)

/-- The remaining five contingency matrices in the `{2, 1}` stratum of `CM_3`. -/
def M1_swap : ContingencyMatrix 3 :=
  mk2x2 1 0 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)

def M1_anti21 : ContingencyMatrix 3 :=
  mk2x2 0 2 1 0 (by decide) (by decide) (by decide) (by decide) (by decide)

def M1_anti12 : ContingencyMatrix 3 :=
  mk2x2 0 1 2 0 (by decide) (by decide) (by decide) (by decide) (by decide)

def M3_swap : ContingencyMatrix 3 :=
  mk2x1 1 2 (by decide) (by decide) (by decide)

def M4_swap : ContingencyMatrix 3 :=
  mk1x2 1 2 (by decide) (by decide) (by decide)

/-- The complete list of all 8 contingency matrices of weight 3 in the `{2, 1}` stratum. -/
def stratum21List : List (ContingencyMatrix 3) :=
  [M1, M1_swap, M1_anti21, M1_anti12, M3, M3_swap, M4, M4_swap]

/-! ## Section 3: Preadditive Braided Monoidal Categories and Graded Bialgebras -/

/-- A preadditive braided monoidal category (commutative-monoid-enriched Hom sets,
    sufficient for graded bialgebras in any characteristic, including char 2). -/
structure PreaddBraidedMonCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id Y) = f
  comp_assoc : ∀ {W X Y Z} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)
  zero : ∀ X Y, Hom X Y
  add : ∀ {X Y}, Hom X Y → Hom X Y → Hom X Y
  zero_add : ∀ {X Y} (f : Hom X Y), add (zero X Y) f = f
  add_zero : ∀ {X Y} (f : Hom X Y), add f (zero X Y) = f
  add_assoc : ∀ {X Y} (f g h : Hom X Y), add (add f g) h = add f (add g h)
  add_comm : ∀ {X Y} (f g : Hom X Y), add f g = add g f
  comp_zero : ∀ {X Y Z} (f : Hom X Y), comp f (zero Y Z) = zero X Z
  zero_comp : ∀ {X Y Z} (g : Hom Y Z), comp (zero X Y) g = zero X Z
  comp_add : ∀ {X Y Z} (f : Hom X Y) (g₁ g₂ : Hom Y Z),
    comp f (add g₁ g₂) = add (comp f g₁) (comp f g₂)
  add_comp : ∀ {X Y Z} (f₁ f₂ : Hom X Y) (g : Hom Y Z),
    comp (add f₁ f₂) g = add (comp f₁ g) (comp f₂ g)
  unitObj : Obj
  tensorObj : Obj → Obj → Obj
  tensorHom : ∀ {X₁ Y₁ X₂ Y₂}, Hom X₁ Y₁ → Hom X₂ Y₂ →
    Hom (tensorObj X₁ X₂) (tensorObj Y₁ Y₂)
  tensor_id : ∀ X Y, tensorHom (id X) (id Y) = id (tensorObj X Y)
  tensor_comp : ∀ {X₁ Y₁ Z₁ X₂ Y₂ Z₂}
    (f₁ : Hom X₁ Y₁) (g₁ : Hom Y₁ Z₁) (f₂ : Hom X₂ Y₂) (g₂ : Hom Y₂ Z₂),
    tensorHom (comp f₁ g₁) (comp f₂ g₂) = comp (tensorHom f₁ f₂) (tensorHom g₁ g₂)
  tensor_zero_l : ∀ {X₁ Y₁ X₂ Y₂} (g : Hom X₂ Y₂),
    tensorHom (zero X₁ Y₁) g = zero (tensorObj X₁ X₂) (tensorObj Y₁ Y₂)
  tensor_zero_r : ∀ {X₁ Y₁ X₂ Y₂} (f : Hom X₁ Y₁),
    tensorHom f (zero X₂ Y₂) = zero (tensorObj X₁ X₂) (tensorObj Y₁ Y₂)
  tensor_add_l : ∀ {X₁ Y₁ X₂ Y₂} (f₁ f₂ : Hom X₁ Y₁) (g : Hom X₂ Y₂),
    tensorHom (add f₁ f₂) g = add (tensorHom f₁ g) (tensorHom f₂ g)
  tensor_add_r : ∀ {X₁ Y₁ X₂ Y₂} (f : Hom X₁ Y₁) (g₁ g₂ : Hom X₂ Y₂),
    tensorHom f (add g₁ g₂) = add (tensorHom f g₁) (tensorHom f g₂)
  assocHom : ∀ X Y Z, Hom (tensorObj (tensorObj X Y) Z) (tensorObj X (tensorObj Y Z))
  assocInv : ∀ X Y Z, Hom (tensorObj X (tensorObj Y Z)) (tensorObj (tensorObj X Y) Z)
  assoc_hom_inv : ∀ X Y Z, comp (assocHom X Y Z) (assocInv X Y Z) = id (tensorObj (tensorObj X Y) Z)
  assoc_inv_hom : ∀ X Y Z, comp (assocInv X Y Z) (assocHom X Y Z) = id (tensorObj X (tensorObj Y Z))
  lunitHom : ∀ X, Hom (tensorObj unitObj X) X
  lunitInv : ∀ X, Hom X (tensorObj unitObj X)
  lunit_hom_inv : ∀ X, comp (lunitHom X) (lunitInv X) = id (tensorObj unitObj X)
  lunit_inv_hom : ∀ X, comp (lunitInv X) (lunitHom X) = id X
  runitHom : ∀ X, Hom (tensorObj X unitObj) X
  runitInv : ∀ X, Hom X (tensorObj X unitObj)
  runit_hom_inv : ∀ X, comp (runitHom X) (runitInv X) = id (tensorObj X unitObj)
  runit_inv_hom : ∀ X, comp (runitInv X) (runitHom X) = id X
  braidHom : ∀ X Y, Hom (tensorObj X Y) (tensorObj Y X)
  braidInv : ∀ X Y, Hom (tensorObj Y X) (tensorObj X Y)
  braid_hom_inv : ∀ X Y, comp (braidHom X Y) (braidInv X Y) = id (tensorObj X Y)
  braid_inv_hom : ∀ X Y, comp (braidInv X Y) (braidHom X Y) = id (tensorObj Y X)

/-- Isomorphism predicate on morphisms in a `PreaddBraidedMonCat`. -/
def IsIso (V : PreaddBraidedMonCat) {X Y : V.Obj} (f : V.Hom X Y) : Prop :=
  ∃ g : V.Hom Y X, V.comp f g = V.id X ∧ V.comp g f = V.id Y

/-- Finite sum of morphisms in a `PreaddBraidedMonCat`. -/
def sumHom (V : PreaddBraidedMonCat) {X Y : V.Obj} : List (V.Hom X Y) → V.Hom X Y
  | [] => V.zero X Y
  | f :: fs => V.add f (sumHom V fs)

/-- Middle-four interchange `((A ⊗ B) ⊗ (C ⊗ D)) -> ((A ⊗ C) ⊗ (B ⊗ D))` using the braiding. -/
def midSwap (V : PreaddBraidedMonCat) (A B C D : V.Obj) :
    V.Hom (V.tensorObj (V.tensorObj A B) (V.tensorObj C D))
          (V.tensorObj (V.tensorObj A C) (V.tensorObj B D)) :=
  V.comp (V.assocHom A B (V.tensorObj C D))
    (V.comp (V.tensorHom (V.id A) (V.assocInv B C D))
      (V.comp (V.tensorHom (V.id A) (V.tensorHom (V.braidHom B C) (V.id D)))
        (V.comp (V.tensorHom (V.id A) (V.assocHom C B D))
          (V.assocInv A C (V.tensorObj B D)))))

/-- List of all `2 x 2` nonnegative integer tables `((a, b), (c, d))` with
    row sums `(p, q)` and column sums `(r, s)` (used to express the exact
    homogeneous bialgebra compatibility equation). -/
def bialgSplitList (p q r s : Nat) : List (Nat × Nat × Nat × Nat) :=
  (List.range (p + 1)).flatMap fun a =>
    let b := p - a
    if a ≤ r ∧ b ≤ s then
      let c := r - a
      let d := s - b
      if c + d = q then [(a, b, c, d)] else []
    else []

/-- Cast a morphism across an equality of object indices. -/
def objCast {V : PreaddBraidedMonCat} {X Y X' Y' : V.Obj}
    (hX : X = X') (hY : Y = Y') (f : V.Hom X Y) : V.Hom X' Y' :=
  hX ▸ hY ▸ f

/-- A connected `Nat`-graded bialgebra `A = bigoplus_{n >= 0} A_n` (with `A_0 = 1`)
    in a preadditive braided monoidal category `V`, following Kapranov-Schechtman Sec. 8.A. -/
structure GradedBialgebra (V : PreaddBraidedMonCat) where
  obj : Nat → V.Obj
  obj_zero : obj 0 = V.unitObj
  mul : ∀ p q : Nat, V.Hom (V.tensorObj (obj p) (obj q)) (obj (p + q))
  comul : ∀ p q : Nat, V.Hom (obj (p + q)) (V.tensorObj (obj p) (obj q))
  mul_assoc : ∀ p q r : Nat,
    V.comp (V.tensorHom (mul p q) (V.id (obj r))) (mul (p + q) r) =
      V.comp (V.assocHom (obj p) (obj q) (obj r))
        (V.comp (V.tensorHom (V.id (obj p)) (mul q r))
          (objCast rfl (congrArg obj (Nat.add_assoc p q r).symm) (mul p (q + r))))
  comul_coassoc : ∀ p q r : Nat,
    V.comp (comul (p + q) r) (V.tensorHom (comul p q) (V.id (obj r))) =
      V.comp (objCast (congrArg obj (Nat.add_assoc p q r).symm) rfl (comul p (q + r)))
        (V.comp (V.tensorHom (V.id (obj p)) (comul q r))
          (V.assocInv (obj p) (obj q) (obj r)))
  mul_unit_l : ∀ p : Nat,
    mul 0 p = objCast (congrArg (fun U => V.tensorObj U (obj p)) obj_zero.symm)
      (congrArg obj (Nat.zero_add p).symm) (V.lunitHom (obj p))
  mul_unit_r : ∀ p : Nat,
    mul p 0 = objCast (congrArg (fun U => V.tensorObj (obj p) U) obj_zero.symm)
      rfl (V.runitHom (obj p))
  comul_counit_l : ∀ p : Nat,
    comul 0 p = objCast (congrArg obj (Nat.zero_add p).symm)
      (congrArg (fun U => V.tensorObj U (obj p)) obj_zero.symm) (V.lunitInv (obj p))
  comul_counit_r : ∀ p : Nat,
    comul p 0 = objCast rfl
      (congrArg (fun U => V.tensorObj (obj p) U) obj_zero.symm) (V.runitInv (obj p))
  bialg_compat : ∀ (p q r s : Nat) (h : p + q = r + s),
    V.comp (mul p q) (objCast (congrArg obj h.symm) rfl (comul r s)) =
      sumHom V ((bialgSplitList p q r s).map fun t =>
        let a := t.1
        let b := t.2.1
        let c := t.2.2.1
        let d := t.2.2.2
        if hsplit : a + b = p ∧ c + d = q ∧ a + c = r ∧ b + d = s then
          V.comp
            (V.tensorHom
              (objCast (congrArg obj hsplit.1) rfl (comul a b))
              (objCast (congrArg obj hsplit.2.1) rfl (comul c d)))
            (V.comp (midSwap V (obj a) (obj b) (obj c) (obj d))
              (V.tensorHom
                (objCast rfl (congrArg obj hsplit.2.2.1) (mul a c))
                (objCast rfl (congrArg obj hsplit.2.2.2) (mul b d))))
        else
          V.zero (V.tensorObj (obj p) (obj q)) (V.tensorObj (obj r) (obj s)))

/-! ## Section 4: Mixed Bruhat Sheaf Stalks `E_n(A)(M)` and Structure Maps for `n = 3` -/

/-- Collect all nonzero entries of a contingency matrix `M` in row-major order. -/
def rowNonzero {p q : Nat} (e : Fin p → Fin q → Nat) (i : Fin p) : List Nat :=
  (List.finRange q).filterMap fun j =>
    let v := e i j
    if 0 < v then some v else none

def nonzeroEntries {n : Nat} (M : ContingencyMatrix n) : List Nat :=
  (List.finRange M.p).flatMap (rowNonzero M.entry)

/-- Iterated tensor product of a list of objects in `V`. -/
def listTensor (V : PreaddBraidedMonCat) : List V.Obj → V.Obj
  | [] => V.unitObj
  | [X] => X
  | X :: Y :: rest => V.tensorObj X (listTensor V (Y :: rest))

/-- The stalk `E_n(A)(M) = bigotimes_{m_{ij} > 0} A_{m_{ij}}` of the mixed Bruhat sheaf
    associated to a graded bialgebra `A` (Kapranov-Schechtman Sec. 8.A). -/
def bruhatStalk (V : PreaddBraidedMonCat) (A : GradedBialgebra V) {n : Nat}
    (M : ContingencyMatrix n) : V.Obj :=
  listTensor V ((nonzeroEntries M).map A.obj)

/-- Anodyne horizontal structure map `E_3(A)(M1) -> E_3(A)(M3)` (no collision). -/
def bruhatHorMap_M1_M3 (V : PreaddBraidedMonCat) (A : GradedBialgebra V) :
    V.Hom (bruhatStalk V A M1) (bruhatStalk V A M3) :=
  V.id (V.tensorObj (A.obj 2) (A.obj 1))

/-- Anodyne vertical structure map `E_3(A)(M4) -> E_3(A)(M1)` (no collision). -/
def bruhatVerMap_M1_M4 (V : PreaddBraidedMonCat) (A : GradedBialgebra V) :
    V.Hom (bruhatStalk V A M4) (bruhatStalk V A M1) :=
  V.id (V.tensorObj (A.obj 2) (A.obj 1))

/-- Braided anodyne vertical structure map `E_3(A)([[1, 2]]) -> E_3(A)([[0, 2], [1, 0]])`. -/
def bruhatVerMap_braid (V : PreaddBraidedMonCat) (A : GradedBialgebra V) :
    V.Hom (bruhatStalk V A M4_swap) (bruhatStalk V A M1_anti21) :=
  V.braidHom (A.obj 1) (A.obj 2)

/-- Non-anodyne horizontal structure map `E_3(A)(M2) -> E_3(A)(M3)` given by `mu_{1,1} ⊗ id`. -/
def bruhatHorMap_M2_M3 (V : PreaddBraidedMonCat) (A : GradedBialgebra V) :
    V.Hom (bruhatStalk V A M2) (bruhatStalk V A M3) :=
  V.comp (V.assocInv (A.obj 1) (A.obj 1) (A.obj 1))
    (V.tensorHom (A.mul 1 1) (V.id (A.obj 1)))

/-- Non-anodyne vertical structure map `E_3(A)(M4) -> E_3(A)(M2)` given by
    `(Delta_{1,1} ⊗ id)` followed by braiding the last two factors into row-major order. -/
def bruhatVerMap_M2_M4 (V : PreaddBraidedMonCat) (A : GradedBialgebra V) :
    V.Hom (bruhatStalk V A M4) (bruhatStalk V A M2) :=
  V.comp (V.tensorHom (A.comul 1 1) (V.id (A.obj 1)))
    (V.comp (V.assocHom (A.obj 1) (A.obj 1) (A.obj 1))
      (V.tensorHom (V.id (A.obj 1)) (V.braidHom (A.obj 1) (A.obj 1))))

/-! ## Section 5: Main Theorem -/

/-- Complete formal resolution of MathOverflow 394284:
    (1) General characterization of anodyne horizontal and vertical contractions for all `n`;
    (2) Exact diagnosis of Hemelsoet's `n = 3` contradiction (`M2` lies in the open
        `{1, 1, 1}` stratum rather than `{2, 1}`, so `M2 ->' M3` and `M2 ->'' M4` are non-anodyne);
    (3) Exact enumeration of the `{2, 1}` stratum in `CM_3` (precisely 8 pairwise distinct
        contingency matrices, none equal to `M2`);
    (4) For every graded bialgebra `A`, the anodyne structure maps among `{M1, M3, M4}` and
        `{M4_swap, M1_anti21}` are isomorphisms, whereas there exists a graded bialgebra `A`
        in a preadditive braided monoidal category `V` whose non-anodyne maps involving `M2`
        fail to be isomorphisms (with `E_3(A)(M2)` non-isomorphic to `E_3(A)(M3)` and `E_3(A)(M4)`). -/
theorem main :
    -- (1) General characterization of anodyne contractions for all weights `n`
    (∀ (n : Nat) (M N : ContingencyMatrix n) (hp : M.p = N.p) (hq : M.q = N.q + 1) (c : Fin N.q),
      (∀ (i : Fin M.p) (j : Fin N.q),
        N.entry ⟨i.val, hp ▸ i.isLt⟩ j =
          if j.val < c.val then M.entry i ⟨j.val, by omega⟩
          else if j.val = c.val then M.entry i ⟨c.val, by omega⟩ + M.entry i ⟨c.val + 1, by omega⟩
          else M.entry i ⟨j.val + 1, by omega⟩) →
      (IsAnodyne M N ↔ HorNoCollision M c.val (by omega)) ∧
      (IsAnodyne M N ↔ numPoints M = numPoints N)) ∧
    (∀ (n : Nat) (M N : ContingencyMatrix n) (hp : M.p = N.p + 1) (hq : M.q = N.q) (r : Fin N.p),
      (∀ (i : Fin N.p) (j : Fin M.q),
        N.entry i ⟨j.val, hq ▸ j.isLt⟩ =
          if i.val < r.val then M.entry ⟨i.val, by omega⟩ j
          else if i.val = r.val then M.entry ⟨r.val, by omega⟩ j + M.entry ⟨r.val + 1, by omega⟩ j
          else M.entry ⟨i.val + 1, by omega⟩ j) →
      (IsAnodyne M N ↔ VerNoCollision M r.val (by omega)) ∧
      (IsAnodyne M N ↔ numPoints M = numPoints N)) ∧
    -- (2) Exact diagnosis of the `n = 3` fallacy
    (HorStep M1 M3 ∧ IsAnodyne M1 M3 ∧
     VerStep M1 M4 ∧ IsAnodyne M1 M4 ∧
     HorStep M2 M3 ∧ ¬ IsAnodyne M2 M3 ∧
     VerStep M2 M4 ∧ ¬ IsAnodyne M2 M4 ∧
     stratumCount M1 = stratumCount M3 ∧
     stratumCount M1 = stratumCount M4 ∧
     stratumCount M2 ≠ stratumCount M1 ∧
     numPoints M1 = 2 ∧ numPoints M3 = 2 ∧ numPoints M4 = 2 ∧ numPoints M2 = 3) ∧
    -- (3) Complete exact enumeration of the `{2, 1}` stratum in `CM_3` (8 distinct matrices)
    (stratum21List.length = 8 ∧
     (∀ M : ContingencyMatrix 3,
       stratumCount M = stratumCount M1 ↔ ∃ K ∈ stratum21List, cmEq M K) ∧
     (∀ i j : Fin stratum21List.length,
       cmEq (stratum21List.get i) (stratum21List.get j) → i = j)) ∧
    -- (4) Mixed Bruhat sheaf anodyne isomorphisms vs. non-anodyne counterexample
    ((∀ (V : PreaddBraidedMonCat) (A : GradedBialgebra V),
        IsIso V (bruhatHorMap_M1_M3 V A) ∧
        IsIso V (bruhatVerMap_M1_M4 V A) ∧
        IsIso V (bruhatVerMap_braid V A)) ∧
     (∃ (V : PreaddBraidedMonCat) (A : GradedBialgebra V),
        ¬ IsIso V (bruhatHorMap_M2_M3 V A) ∧
        ¬ IsIso V (bruhatVerMap_M2_M4 V A) ∧
        ¬ (∃ f : V.Hom (bruhatStalk V A M2) (bruhatStalk V A M3), IsIso V f) ∧
        ¬ (∃ f : V.Hom (bruhatStalk V A M4) (bruhatStalk V A M2), IsIso V f))) := by
  sorry

end OMA.S_mo_394284
