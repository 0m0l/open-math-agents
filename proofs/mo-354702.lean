import OMAStatements.S_mo_354702
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_354702
namespace Levels

def rational : CharZeroField where
  carrier := ℚ
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  inv := Inv.inv
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  neg_add_cancel := neg_add_cancel
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  mul_add := mul_add
  mul_inv_cancel := fun _ => mul_inv_cancel₀
  ofInt := fun n => n
  ofInt_zero := Int.cast_zero
  ofInt_one := Int.cast_one
  ofInt_add := Int.cast_add
  ofInt_mul := Int.cast_mul
  ofInt_inj := fun _ _ h => Int.cast_injective h

variable (K : CharZeroField)
local instance : Zero K.carrier := ⟨K.zero⟩
local instance : One K.carrier := ⟨K.one⟩
local instance : Add K.carrier := ⟨K.add⟩
local instance : Neg K.carrier := ⟨K.neg⟩
local instance : Mul K.carrier := ⟨K.mul⟩
local instance : CommRing K.carrier :=
  CommRing.ofMinimalAxioms K.add_assoc K.zero_add K.neg_add_cancel
    K.mul_assoc K.mul_comm K.one_mul K.mul_add

@[simp] lemma z : K.zero = 0 := rfl
@[simp] lemma o : K.one = 1 := rfl
@[simp] lemma a (x y) : K.add x y = x + y := rfl
@[simp] lemma m (x y) : K.mul x y = x * y := rfl
@[simp] lemma n (x) : K.neg x = -x := rfl
@[simp] lemma iz : K.ofInt 0 = 0 := K.ofInt_zero
@[simp] lemma io : K.ofInt 1 = 1 := K.ofInt_one
@[simp] lemma ia (x y) : K.ofInt (x+y) = K.ofInt x + K.ofInt y := K.ofInt_add x y
lemma im (x y) : K.ofInt (x*y) = K.ofInt x * K.ofInt y := K.ofInt_mul x y
@[simp] lemma ine (x) : K.ofInt (-x) = -K.ofInt x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← ia, neg_add_cancel, iz]

lemma nz : (1 : K.carrier) ≠ 0 := by
  intro h
  rw [← io, ← iz] at h
  exact one_ne_zero (K.ofInt_inj _ _ h)

abbrev sl : LieAlg K where
  dim := 3
  bracket := su2Bracket K
  bracket_add_left := by
    intros
    funext i
    fin_cases i <;> simp [su2Bracket, vecAdd] <;> ring
  bracket_smul_left := by
    intros
    funext i
    fin_cases i <;> simp [su2Bracket, vecSmul] <;> ring
  bracket_self := by
    intros
    funext i
    fin_cases i <;> simp [su2Bracket, vecZero] <;> ring
  bracket_antisymm := by
    intros
    funext i
    fin_cases i <;> simp [su2Bracket, vecNeg] <;> ring
  jacobi := by
    intros
    funext i
    fin_cases i <;> simp [su2Bracket, vecAdd, vecZero] <;> ring

abbrev ul : LieAlg K where
  dim := 4
  bracket := u2Bracket K
  bracket_add_left := by
    intros
    funext i
    fin_cases i <;> simp [u2Bracket, vecAdd] <;> ring
  bracket_smul_left := by
    intros
    funext i
    fin_cases i <;> simp [u2Bracket, vecSmul] <;> ring
  bracket_self := by
    intros
    funext i
    fin_cases i <;> simp [u2Bracket, vecZero] <;> ring
  bracket_antisymm := by
    intros
    funext i
    fin_cases i <;> simp [u2Bracket, vecNeg] <;> ring
  jacobi := by
    intros
    funext i
    fin_cases i <;> simp [u2Bracket, vecAdd, vecZero] <;> ring

variable {K} {r : Nat} {G H : CompactLieData K} {L : LieAlg K}

lemma ext {d e : DiffH3 G}
    (h : ∀ X Y, d.toInv.toSym.eval X Y = e.toInv.toSym.eval X Y) : d = e := by
  rcases d with ⟨⟨⟨f, _, _, _⟩, _⟩, _⟩
  rcases e with ⟨⟨⟨g, _, _, _⟩, _⟩, _⟩
  have : f = g := funext fun X => funext (h X)
  subst g
  rfl

lemma zeroL (B : SymForm (K := K) r) (Y) : B.eval (vecZero K r) Y = 0 := by
  have h := B.smul_left 0 (vecZero K r) Y
  have e : vecSmul K 0 (vecZero K r) = vecZero K r := by
    funext i
    simp [vecSmul, vecZero]
  simpa [e] using h

lemma zeroR (B : SymForm (K := K) r) X : B.eval X (vecZero K r) = 0 := by
  rw [B.symm, zeroL]

lemma negL (B : SymForm (K := K) r) X Y : B.eval (vecNeg K X) Y = -B.eval X Y := by
  have e : vecSmul K (-1) X = vecNeg K X := by
    funext i
    simp [vecSmul, vecNeg]
  simpa [e] using B.smul_left (-1) X Y

lemma addR (B : SymForm (K := K) r) X Y Z :
    B.eval X (vecAdd K Y Z) = B.eval X Y + B.eval X Z := by
  rw [B.symm, B.add_left, B.symm Y, B.symm Z]
  rfl

lemma mulR (B : SymForm (K := K) r) c X Y :
    B.eval X (vecSmul K c Y) = c * B.eval X Y := by
  rw [B.symm, B.smul_left, B.symm Y]
  rfl

lemma orth (B : InvSymForm L) u v (hu : InDerived L u) (hv : InCenter L v) :
    B.toSym.eval u v = K.zero := by
  induction hu with
  | zero => exact zeroL _ _
  | bracket x y => simpa [hv x, zeroR] using B.ad_inv x y v
  | add _ _ h g => simp [B.toSym.add_left, h, g]
  | smul _ _ h => simp [B.toSym.smul_left, h]

lemma abZero (ha : IsAbelian L) {X} (h : InDerived L X) : X = vecZero K L.dim := by
  induction h with
  | zero => rfl
  | bracket x y => exact ha x y
  | add _ _ h g => rw [h, g]; funext i; simp [vecAdd, vecZero]
  | smul _ _ h => rw [h]; funext i; simp [vecSmul, vecZero]

def torForm (ha : IsAbelian G.L) (B : SymForm (K := K) G.L.dim) : DiffH3 G where
  toInv := ⟨B, by intros; simp [ha _ _, zeroL, zeroR]⟩
  integral_on_derived := by
    intro x _ h
    refine ⟨0, ?_⟩
    change B.eval x x = _
    rw [abZero ha h]
    simp [zeroL]

lemma cyclic (B : InvSymForm L) X Y Z :
    B.toSym.eval (L.bracket X Y) Z = B.toSym.eval X (L.bracket Y Z) := by
  have h := B.ad_inv Y X Z
  rw [L.bracket_antisymm X Y, negL, a, z] at h
  exact neg_add_eq_zero.mp h

lemma alt (B : InvSymForm L) X Y :
    cartanThreeForm B X X Y = K.zero ∧ cartanThreeForm B X Y X = K.zero ∧
    cartanThreeForm B Y X X = K.zero := by
  unfold cartanThreeForm
  have h : B.toSym.eval (L.bracket Y X) X = 0 := by
    rw [cyclic, L.bracket_self, zeroR]
  simp [L.bracket_self, zeroL, h, L.bracket_antisymm Y X, negL]

lemma closed (B : InvSymForm L) X Y Z W :
    ceDiffThree (cartanThreeForm B) X Y Z W = K.zero := by
  have h := congrArg (fun v => B.toSym.eval v W) (L.jacobi X Y Z)
  rw [B.toSym.add_left, B.toSym.add_left, zeroL, a, a] at h
  have t (u v) : B.toSym.eval (L.bracket u v) W = -B.toSym.eval v (L.bracket u W) :=
    eq_neg_of_add_eq_zero_left (B.ad_inv u v W)
  rw [t, t Y, t Z, L.bracket_antisymm X Z, negL] at h
  unfold ceDiffThree cartanThreeForm
  have pair (u v w s) := cyclic B (L.bracket u v) w s
  simp only [pair, a, n, z]
  rw [B.toSym.symm (L.bracket X W), B.toSym.symm (L.bracket Y W),
    B.toSym.symm (L.bracket Z W)]
  linear_combination 2 * h

def dz (G : CompactLieData K) : DiffH3 G where
  toInv := ⟨⟨fun _ _ => 0, by simp, by simp, by simp⟩, by simp⟩
  integral_on_derived := by intros; exact ⟨0, by simp⟩

def da (d e : DiffH3 G) : DiffH3 G where
  toInv := {
    toSym := {
      eval := fun X Y => d.toInv.toSym.eval X Y + e.toInv.toSym.eval X Y
      add_left := by
        intros
        simp only [d.toInv.toSym.add_left, e.toInv.toSym.add_left, a]
        ring
      smul_left := by simp [d.toInv.toSym.smul_left, e.toInv.toSym.smul_left, mul_add]
      symm := by intro X Y; rw [d.toInv.toSym.symm X, e.toInv.toSym.symm X] }
    ad_inv := by
      intro X Y Z
      simp only [a, z]
      have h := d.toInv.ad_inv X Y Z
      have g := e.toInv.ad_inv X Y Z
      simp only [a, z] at h g
      linear_combination h + g }
  integral_on_derived := by
    intro X l h
    obtain ⟨i, hi⟩ := d.integral_on_derived X l h
    obtain ⟨j, hj⟩ := e.integral_on_derived X l h
    exact ⟨i+j, by simp [hi, hj, mul_add]⟩

def dn (d : DiffH3 G) : DiffH3 G where
  toInv := {
    toSym := {
      eval := fun X Y => -d.toInv.toSym.eval X Y
      add_left := by simp [d.toInv.toSym.add_left, add_comm]
      smul_left := by simp [d.toInv.toSym.smul_left]
      symm := by intro X Y; rw [d.toInv.toSym.symm X] }
    ad_inv := by
      intro X Y Z
      have h := d.toInv.ad_inv X Y Z
      simp only [a, z] at h ⊢
      linear_combination -h }
  integral_on_derived := by
    intro X l h
    obtain ⟨i, hi⟩ := d.integral_on_derived X l h
    exact ⟨-i, by simp [hi]⟩

lemma mapped (f : CompactLieHom G H) {X} (h : InDerived G.L X) :
    InDerived H.L (f.toFun X) := by
  induction h with
  | zero =>
    rw [← G.L.bracket_self (vecZero K G.L.dim), f.map_bracket]
    exact .bracket _ _
  | bracket x y => rw [f.map_bracket]; exact .bracket _ _
  | add _ _ h g => rw [f.map_add]; exact .add h g
  | smul c _ h => rw [f.map_smul]; exact .smul c h

def pull (f : CompactLieHom G H) (d : DiffH3 H) : DiffH3 G where
  toInv := {
    toSym := {
      eval := fun X Y => d.toInv.toSym.eval (f.toFun X) (f.toFun Y)
      add_left := by intros; rw [f.map_add, d.toInv.toSym.add_left]
      smul_left := by intros; rw [f.map_smul, d.toInv.toSym.smul_left]
      symm := fun _ _ => d.toInv.toSym.symm _ _ }
    ad_inv := by
      intro X Y Z
      simp only [f.map_bracket]
      exact d.toInv.ad_inv _ _ _ }
  integral_on_derived := fun X l h =>
    d.integral_on_derived _ (f.map_lattice X l) (mapped f h)

variable (K)

abbrev tl (r : Nat) : LieAlg K where
  dim := r
  bracket := fun _ _ => vecZero K r
  bracket_add_left := by intros; funext i; simp [vecZero, vecAdd]
  bracket_smul_left := by intros; funext i; simp [vecZero, vecSmul]
  bracket_self := by intros; rfl
  bracket_antisymm := by intros; funext i; simp [vecZero, vecNeg]
  jacobi := by intros; funext i; simp [vecZero, vecAdd]

abbrev S : CompactLieData K where
  L := sl K
  inLattice := fun X => ∃ j : Int, X = vecSmul K (K.ofInt j) (stdBasis K (2 : Fin 3))
  lattice_zero := by
    refine ⟨0, ?_⟩
    funext i
    simp [vecZero, vecSmul]
  lattice_add := by
    rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
    refine ⟨p+q, ?_⟩
    funext i
    simp [vecSmul, vecAdd, add_mul]
  lattice_neg := by
    rintro _ ⟨p, rfl⟩
    refine ⟨-p, ?_⟩
    funext i
    simp [vecSmul, vecNeg]

abbrev U : CompactLieData K where
  L := ul K
  inLattice := fun X => ∃ p q : Int, X = vecAdd K
    (vecSmul K (K.ofInt p) (stdBasis K (2 : Fin 4)))
    (vecSmul K (K.ofInt q) (stdBasis K (3 : Fin 4)))
  lattice_zero := by
    refine ⟨0, 0, ?_⟩
    funext i
    simp [vecZero, vecSmul, vecAdd]
  lattice_add := by
    rintro _ _ ⟨p, q, rfl⟩ ⟨s, t, rfl⟩
    refine ⟨p+s, q+t, ?_⟩
    funext i
    simp [vecSmul, vecAdd]
    ring
  lattice_neg := by
    rintro _ ⟨p, q, rfl⟩
    refine ⟨-p, -q, ?_⟩
    funext i
    simp [vecSmul, vecNeg, vecAdd, add_comm]

abbrev T (r : Nat) : CompactLieData K where
  L := tl K r
  inLattice := fun X => ∀ i, ∃ p, X i = K.ofInt p
  lattice_zero := fun _ => ⟨0, K.ofInt_zero.symm⟩
  lattice_add := by
    intro X Y h g i
    obtain ⟨p, hp⟩ := h i
    obtain ⟨q, hq⟩ := g i
    exact ⟨p+q, by simp [vecAdd, hp, hq]⟩
  lattice_neg := by
    intro X h i
    obtain ⟨p, hp⟩ := h i
    exact ⟨-p, by simp [vecNeg, hp]⟩

lemma tor1 : IsTorus1Data K (T K 1) := by
  refine ⟨rfl, fun _ _ => rfl, fun X => ⟨fun h => h 0, ?_⟩⟩
  intro h i
  change Fin 1 at i
  fin_cases i
  exact h

lemma tor2 : IsTorus2Data K (T K 2) := by
  refine ⟨rfl, fun _ _ => rfl, fun X => ⟨fun h => ⟨h 0, h 1⟩, ?_⟩⟩
  intro h i
  change Fin 2 at i
  fin_cases i
  · exact h.1
  · exact h.2

def ts : CompactLieHom (T K 1) (S K) where
  toFun := fun X => ![0, 0, X 0]
  map_add := by
    intros
    funext i
    change Fin 3 at i
    fin_cases i <;> simp [vecAdd]
  map_smul := by
    intros
    funext i
    change Fin 3 at i
    fin_cases i <;> simp [vecSmul]
  map_bracket := by
    intros
    funext i
    change Fin 3 at i
    fin_cases i <;> simp [su2Bracket, vecZero]
  map_lattice := by
    intro X h
    obtain ⟨j, hj⟩ := h 0
    refine ⟨j, ?_⟩
    funext i
    change Fin 3 at i
    fin_cases i <;> simp [vecSmul, stdBasis, hj]

def su : CompactLieHom (S K) (U K) where
  toFun := fun X => ![X 0, X 1, X 2, 0]
  map_add := by
    intros
    funext i
    change Fin 4 at i
    fin_cases i <;> simp [vecAdd]
  map_smul := by
    intros
    funext i
    change Fin 4 at i
    fin_cases i <;> simp [vecSmul]
  map_bracket := by
    intros
    funext i
    change Fin 4 at i
    fin_cases i <;> rfl
  map_lattice := by
    rintro _ ⟨j, rfl⟩
    refine ⟨j, 0, ?_⟩
    funext i
    change Fin 4 at i
    fin_cases i <;> simp [vecSmul, vecAdd, stdBasis]

def tu : CompactLieHom (T K 2) (U K) where
  toFun := fun X => ![0, 0, X 0, X 1]
  map_add := by
    intros
    funext i
    change Fin 4 at i
    fin_cases i <;> simp [vecAdd]
  map_smul := by
    intros
    funext i
    change Fin 4 at i
    fin_cases i <;> simp [vecSmul]
  map_bracket := by
    intros
    funext i
    change Fin 4 at i
    fin_cases i <;> simp [u2Bracket, vecZero]
  map_lattice := by
    intro X h
    obtain ⟨j, hj⟩ := h 0
    obtain ⟨l, hl⟩ := h 1
    refine ⟨j, l, ?_⟩
    funext i
    change Fin 4 at i
    fin_cases i <;> simp [vecSmul, vecAdd, stdBasis, hj, hl]

lemma tsi : IsInjectiveHom (ts K) := by
  intro X Y h
  funext i
  change Fin 1 at i
  fin_cases i
  exact congrFun h 2

lemma sui : IsInjectiveHom (su K) := by
  intro X Y h
  funext i
  change Fin 3 at i
  fin_cases i
  · exact congrFun h 0
  · exact congrFun h 1
  · exact congrFun h 2

lemma tui : IsInjectiveHom (tu K) := by
  intro X Y h
  funext i
  change Fin 2 at i
  fin_cases i
  · exact congrFun h 2
  · exact congrFun h 3

abbrev x := stdBasis K (0 : Fin 3)
abbrev y := stdBasis K (1 : Fin 3)
abbrev w := stdBasis K (2 : Fin 3)
abbrev v := stdBasis K (3 : Fin 4)

lemma xy : (S K).L.bracket (x K) (y K) = w K := by
  funext i
  change Fin 3 at i
  fin_cases i <;> simp [x, y, w, stdBasis, su2Bracket]

lemma yw : (S K).L.bracket (y K) (w K) = x K := by
  funext i
  change Fin 3 at i
  fin_cases i <;> simp [x, y, w, stdBasis, su2Bracket]

lemma wx : (S K).L.bracket (w K) (x K) = y K := by
  funext i
  change Fin 3 at i
  fin_cases i <;> simp [x, y, w, stdBasis, su2Bracket]

lemma splitS (X : Vec K 3) : X = vecAdd K
    (vecAdd K (vecSmul K (X 0) (x K)) (vecSmul K (X 1) (y K)))
    (vecSmul K (X 2) (w K)) := by
  funext i
  fin_cases i <;> simp [vecAdd, vecSmul, x, y, w, stdBasis]

lemma semi : IsSemisimple (S K).L := by
  intro X
  rw [splitS K X]
  refine .add (.add (.smul _ ?_) (.smul _ ?_)) (.smul _ ?_)
  · rw [← yw]; exact .bracket _ _
  · rw [← wx]; exact .bracket _ _
  · rw [← xy]; exact .bracket _ _

lemma lastZero {X} (h : InDerived (U K).L X) : X 3 = 0 := by
  induction h with
  | zero => rfl
  | bracket => rfl
  | add _ _ h g => simp [vecAdd, h, g]
  | smul _ _ h => simp [vecSmul, h]

lemma mixed : ¬ IsSemisimple (U K).L := by
  intro h
  apply nz K
  simpa [v, stdBasis] using lastZero K (h (v K))

lemma nonab : ¬ IsAbelian (U K).L := by
  intro h
  have g := (su K).map_bracket (x K) (y K)
  rw [xy, h] at g
  apply nz K
  simpa [su, w, stdBasis, vecZero] using congrFun g 2

lemma center : InCenter (U K).L (v K) := by
  intro X
  funext i
  change Fin 4 at i
  fin_cases i <;> simp [v, stdBasis, u2Bracket, vecZero]

lemma splitU (X : Vec K 4) :
    X = vecAdd K ((su K).toFun ![X 0, X 1, X 2]) (vecSmul K (X 3) (v K)) := by
  funext i
  fin_cases i <;> simp [su, vecAdd, vecSmul, v, stdBasis]

lemma axis (d : DiffH3 (S K)) :
    ∃ j : Int, d.toInv.toSym.eval (w K) (w K) = K.ofInt (2*j) := by
  apply d.integral_on_derived _ _ (semi K _)
  refine ⟨1, ?_⟩
  funext i
  simp [vecSmul, w]

lemma entries (B : InvSymForm (S K).L) (P Q R : Vec K 3)
    (pq : (S K).L.bracket P Q = R) (qr : (S K).L.bracket Q R = P) :
    B.toSym.eval R Q = 0 ∧ B.toSym.eval Q R = 0 ∧
    B.toSym.eval R R = B.toSym.eval P P := by
  have h : B.toSym.eval R Q = 0 := by
    rw [← pq, cyclic, (S K).L.bracket_self, zeroR]
  refine ⟨h, (B.toSym.symm _ _).trans h, ?_⟩
  exact (congrArg (fun Z => B.toSym.eval Z R) pq.symm).trans
    ((cyclic B P Q R).trans (congrArg (B.toSym.eval P) qr))

lemma expandS (B : InvSymForm (S K).L) (X Y : Vec K 3) :
    B.toSym.eval X Y = B.toSym.eval (w K) (w K) *
      (X 0 * Y 0 + X 1 * Y 1 + X 2 * Y 2) := by
  obtain ⟨h₁,h₂,h₃⟩ := entries K B _ _ _ (xy K) (yw K)
  obtain ⟨h₄,h₅,_⟩ := entries K B _ _ _ (yw K) (wx K)
  obtain ⟨h₆,h₇,h₈⟩ := entries K B _ _ _ (wx K) (xy K)
  conv_lhs => rw [splitS K X, splitS K Y]
  simp only [B.toSym.add_left, B.toSym.smul_left, addR, mulR, a, m,
    h₁, h₂, ← h₃, h₄, h₅, h₆, h₇, h₈]
  ring

lemma expandU (d : DiffH3 (U K)) (X Y : Vec K 4) :
    d.toInv.toSym.eval X Y =
      (pull (su K) d).toInv.toSym.eval ![X 0, X 1, X 2] ![Y 0, Y 1, Y 2] +
      d.toInv.toSym.eval (v K) (v K) * X 3 * Y 3 := by
  have h (P : Vec K 3) := orth d.toInv _ _ (mapped (su K) (semi K P)) (center K)
  have g (P : Vec K 3) := (d.toInv.toSym.symm (v K) ((su K).toFun P)).trans (h P)
  conv_lhs => rw [splitU K X, splitU K Y]
  simp only [d.toInv.toSym.add_left, d.toInv.toSym.smul_left, addR, mulR, a, m,
    h, g, z, pull]
  ring

def es (j : Int) : DiffH3 (S K) where
  toInv := {
    toSym := {
      eval := fun X Y => K.ofInt (2*j) * (X 0 * Y 0 + X 1 * Y 1 + X 2 * Y 2)
      add_left := by intros; simp only [vecAdd, a]; ring
      smul_left := by intros; simp only [vecSmul, m]; ring
      symm := by intros; ring }
    ad_inv := by intros; simp [su2Bracket]; ring }
  integral_on_derived := by
    rintro _ ⟨p, rfl⟩ _
    refine ⟨j*(p*p), ?_⟩
    simp [vecSmul, stdBasis, ← mul_assoc, im]

def eu (p : Int × K.carrier) : DiffH3 (U K) where
  toInv := {
    toSym := {
      eval := fun X Y => K.ofInt (2*p.1) * (X 0 * Y 0 + X 1 * Y 1 + X 2 * Y 2) +
        p.2 * X 3 * Y 3
      add_left := by intros; simp only [vecAdd, a]; ring
      smul_left := by intros; simp only [vecSmul, m]; ring
      symm := by intros; ring }
    ad_inv := by intros; simp [u2Bracket]; ring }
  integral_on_derived := by
    intro X l h
    have g := lastZero K h
    obtain ⟨i, j, rfl⟩ := l
    refine ⟨p.1*(i*i), ?_⟩
    simp [vecSmul, vecAdd, stdBasis] at g
    simp [vecSmul, vecAdd, stdBasis, g, ← mul_assoc, im]

def et (c : K.carrier) : DiffH3 (T K 1) :=
  torForm (fun _ _ => rfl) {
    eval := fun X Y => c * X 0 * Y 0
    add_left := by intros; simp only [vecAdd, a]; ring
    smul_left := by intros; simp only [vecSmul, m]; ring
    symm := by intros; ring }

lemma esSurj (d : DiffH3 (S K)) : ∃ j, es K j = d := by
  obtain ⟨j,h⟩ := axis K d
  refine ⟨j, ext fun X Y => ?_⟩
  rw [expandS K d.toInv, h]
  rfl

lemma esInj (i j) (h : es K i = es K j) : i = j := by
  have g : K.ofInt (2*i) = K.ofInt (2*j) := by
    simpa [es, w, stdBasis] using
      congrArg (fun d : DiffH3 (S K) => d.toInv.toSym.eval (w K) (w K)) h
  have := K.ofInt_inj _ _ g
  omega

lemma esAdd (i j) : es K (i+j) = da (es K i) (es K j) := by
  apply ext
  intros
  simp [es, da, mul_add, add_mul]
  ring

lemma nonzero : ∃ X Y Z, cartanThreeForm (es K 1).toInv X Y Z ≠ K.zero := by
  refine ⟨x K, y K, w K, ?_⟩
  unfold cartanThreeForm
  rw [xy]
  have h : K.ofInt 2 ≠ K.zero := fun g => by
    have := K.ofInt_inj _ _ (g.trans K.ofInt_zero.symm)
    omega
  simpa [es, w, stdBasis] using h

lemma etInj (c b) (h : et K c = et K b) : c = b := by
  simpa [et, torForm] using
    congrArg (fun d : DiffH3 (T K 1) => d.toInv.toSym.eval ![1] ![1]) h

lemma etSurj (d : DiffH3 (T K 1)) : ∃ c, et K c = d := by
  have decomp (X : Vec K 1) : X = vecSmul K (X 0) ![1] := by
    funext i
    fin_cases i
    simp [vecSmul]
  refine ⟨d.toInv.toSym.eval ![1] ![1], ext fun X Y => ?_⟩
  conv_rhs => rw [decomp X, decomp Y, d.toInv.toSym.smul_left, mulR]
  simp only [et, torForm, m]
  ring

lemma etAdd (c b) : et K (K.add c b) = da (et K c) (et K b) := by
  apply ext
  intros
  simp [et, torForm, da, add_mul]

lemma restrictT (j) : pull (ts K) (es K j) = et K (K.ofInt (2*j)) := by
  apply ext
  intros
  simp [pull, ts, es, et, torForm, mul_assoc]

lemma missed (d : DiffH3 (S K)) : pull (ts K) d ≠ et K K.one := by
  obtain ⟨j, rfl⟩ := esSurj K d
  rw [restrictT]
  intro h
  have := K.ofInt_inj _ _ ((etInj K _ _ h).trans K.ofInt_one.symm)
  omega

lemma restrictS (j c) : pull (su K) (eu K (j,c)) = es K j := by
  apply ext
  intros
  simp [pull, su, eu, es]

lemma euSurj (d : DiffH3 (U K)) : ∃ p, eu K p = d := by
  obtain ⟨j, hj⟩ := esSurj K (pull (su K) d)
  refine ⟨(j, d.toInv.toSym.eval (v K) (v K)), ext fun X Y => ?_⟩
  rw [expandU K d X Y, ← hj]
  rfl

lemma euInj (p q) (h : eu K p = eu K q) : p = q := by
  apply Prod.ext
  · apply esInj K
    rw [← restrictS K p.1 p.2, ← restrictS K q.1 q.2]
    exact congrArg (pull (su K)) h
  · simpa [eu, stdBasis, v] using
      congrArg (fun d : DiffH3 (U K) => d.toInv.toSym.eval (v K) (v K)) h

lemma euAdd (p q : Int × K.carrier) :
    eu K (p.1+q.1, K.add p.2 q.2) = da (eu K p) (eu K q) := by
  apply ext
  intros
  simp [eu, da, mul_add, add_mul]
  ring

lemma torValues (j : Int) (c : K.carrier) (hdim : (T K 2).L.dim = 2) :
    (pull (tu K) (eu K (j,c))).toInv.toSym.eval
      (hdim.symm ▸ stdBasis K (0 : Fin 2)) (hdim.symm ▸ stdBasis K (0 : Fin 2)) =
        K.ofInt (2*j) ∧
    (pull (tu K) (eu K (j,c))).toInv.toSym.eval
      (hdim.symm ▸ stdBasis K (1 : Fin 2)) (hdim.symm ▸ stdBasis K (1 : Fin 2)) = c ∧
    (pull (tu K) (eu K (j,c))).toInv.toSym.eval
      (hdim.symm ▸ stdBasis K (0 : Fin 2)) (hdim.symm ▸ stdBasis K (1 : Fin 2)) = K.zero := by
  rw [show hdim = rfl from rfl]
  simp [pull, tu, eu, stdBasis]

end Levels

open Levels

theorem OMA.solution : type_of% @OMA.S_mo_354702.main := by
  refine ⟨⟨rational⟩, fun K =>
    ⟨dz, @da K, @dn K, @pull K, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro G d e f
    exact ⟨Levels.ext fun _ _ => K.add_assoc _ _ _,
      Levels.ext fun _ _ => K.add_comm _ _,
      Levels.ext fun _ _ => K.zero_add _,
      Levels.ext fun _ _ => K.neg_add_cancel _⟩
  · intros
    exact ⟨rfl, rfl, rfl⟩
  · intros
    rfl
  · intros
    rfl
  · intro G
    refine ⟨?_, ?_, orth, fun B => ⟨alt B, closed B, ?_⟩⟩
    · intro hs B
      constructor
      · rintro ⟨d, rfl⟩ X l
        exact d.integral_on_derived X l (hs X)
      · intro h
        exact ⟨⟨B, fun X l _ => h X l⟩, rfl⟩
    · intro ha B
      refine ⟨⟨torForm ha B, rfl⟩, ?_⟩
      intro d e hd he
      apply Levels.ext
      intro X Y
      rw [hd, he]
    · intro ha X Y Z
      unfold cartanThreeForm
      rw [ha X Y]
      exact zeroL _ _
  · exact ⟨S K, T K 1, U K, T K 2, ts K, su K, tu K, es K, et K, eu K,
      ⟨rfl, fun _ _ => rfl, fun _ => Iff.rfl⟩, tor1 K,
      ⟨rfl, fun _ _ => rfl, fun _ => Iff.rfl⟩, tor2 K,
      semi K, fun _ _ => rfl, mixed K, nonab K, tsi K, sui K, tui K,
      esAdd K, esInj K, esSurj K, nonzero K, etAdd K, etInj K, etSurj K,
      restrictT K, missed K, euAdd K, euInj K, euSurj K, restrictS K, torValues K⟩
