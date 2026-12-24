import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Fin
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Order.Floor.Div

-- Own component: AbstractBorderV3.lean

namespace U1MatrixDual
open scoped BigOperators
variable {K I J : Type*} [Field K] [Fintype I] [Fintype J]

lemma functional_coordinates [DecidableEq I] (f : (I → K) →ₗ[K] K) (x : I → K) :
    f x = ∑ i, f (Pi.single i 1) * x i := by
  classical
  have hx : (∑ i, Pi.single i (x i)) = x := by ext i; simp
  conv_lhs => rw [← hx, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h : Pi.single i (x i) = x i • (Pi.single i (1 : K)) := by
    ext j
    by_cases hij : j = i <;> simp [hij]
  rw [h, map_smul, smul_eq_mul, mul_comm]

lemma surjective_of_left_kernel (M : Matrix I J K)
    (h : ∀ v : I → K, (∀ j, ∑ i, v i * M i j = 0) → v = 0) :
    Function.Surjective M.mulVec := by
  classical
  apply (LinearMap.dualMap_injective_iff (f := M.mulVecLin)).mp
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  let v : I → K := fun i => f (Pi.single i 1)
  have hv : v = 0 := by
    apply h
    intro j
    have he := congrArg (fun q : Module.Dual K (J → K) => q (Pi.single j 1)) hf
    change f (M.mulVec (Pi.single j 1)) = 0 at he
    rw [functional_coordinates] at he
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply, v] using he
  apply LinearMap.ext
  intro x
  rw [functional_coordinates]
  change (∑ i, v i * x i) = 0
  simp [hv]

end U1MatrixDual


namespace U1MatrixDual
open scoped BigOperators
variable {K I J : Type*} [Field K] [Fintype I] [Fintype J]

lemma left_kernel_of_surjective (M : Matrix I J K) (hs : Function.Surjective M.mulVec)
    (v : I → K) (h : ∀ j, ∑ i, v i * M i j = 0) : v = 0 := by
  classical
  have hz : Matrix.vecMul v M = 0 := funext h
  ext i
  obtain ⟨u, hu⟩ := hs (Pi.single i 1)
  have hh : dotProduct v (M.mulVec u) = 0 := by
    rw [Matrix.dotProduct_mulVec, hz]
    simp
  simpa only [hu, dotProduct_single_one, Pi.zero_apply] using hh

lemma surjective_iff_left_kernel (M : Matrix I J K) :
    Function.Surjective M.mulVec ↔
      ∀ v : I → K, (∀ j, ∑ i, v i * M i j = 0) → v = 0 :=
  ⟨left_kernel_of_surjective M, surjective_of_left_kernel M⟩
end U1MatrixDual

namespace U1Tangent
section Semiring
open scoped BigOperators
variable {K I J L R : Type*} [CommSemiring K] [Fintype I] [Fintype J] [Fintype L] [Fintype R]
variable [DecidableEq I] [DecidableEq J] [DecidableEq L]

def matrix (x : R → I → K) (y : R → J → K) (z : R → L → K) :
    Matrix (I × J × L) (R × (I ⊕ (J ⊕ L))) K := fun row col =>
  col.2.elim
    (fun i => if i = row.1 then y col.1 row.2.1 * z col.1 row.2.2 else 0)
    (Sum.elim
      (fun j => if j = row.2.1 then x col.1 row.1 * z col.1 row.2.2 else 0)
      (fun l => if l = row.2.2 then x col.1 row.1 * y col.1 row.2.1 else 0))

def Spans (x : R → I → K) (y : R → J → K) (z : R → L → K) : Prop :=
  ∀ T : I → J → L → K, ∃ u : R → I → K, ∃ v : R → J → K, ∃ w : R → L → K,
    ∀ i j l, T i j l = ∑ t, (u t i * (y t j * z t l) +
      x t i * (v t j * z t l) + x t i * (y t j * w t l))

def Normal (x : R → I → K) (y : R → J → K) (z : R → L → K)
    (A : I → J → L → K) : Prop :=
  (∀ t i, ∑ j, ∑ l, A i j l * y t j * z t l = 0) ∧
  (∀ t j, ∑ i, ∑ l, A i j l * x t i * z t l = 0) ∧
  (∀ t l, ∑ i, ∑ j, A i j l * x t i * y t j = 0)

lemma matrix_eval (x : R → I → K) (y : R → J → K) (z : R → L → K)
    (q : R × (I ⊕ (J ⊕ L)) → K) (i : I) (j : J) (l : L) :
    (matrix x y z).mulVec q (i,j,l) =
      ∑ t, (q (t,.inl i) * (y t j * z t l) +
        x t i * (q (t,.inr (.inl j)) * z t l) +
        x t i * (y t j * q (t,.inr (.inr l)))) := by
  classical
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [matrix, ite_mul, Finset.sum_ite_eq']
  ring

lemma spans_iff_surjective (x : R → I → K) (y : R → J → K) (z : R → L → K) :
    Spans x y z ↔ Function.Surjective (matrix x y z).mulVec := by
  constructor
  · intro hs T
    obtain ⟨u,v,w,hh⟩ := hs (fun i j l => T (i,j,l))
    refine ⟨fun t => t.2.elim (u t.1) (Sum.elim (v t.1) (w t.1)), ?_⟩
    ext row
    rcases row with ⟨i,j,l⟩
    rw [matrix_eval, hh]
    rfl
  · intro hs T
    obtain ⟨q,hq⟩ := hs (fun row => T row.1 row.2.1 row.2.2)
    refine ⟨fun t i => q (t,.inl i), fun t j => q (t,.inr (.inl j)),
      fun t l => q (t,.inr (.inr l)), ?_⟩
    intro i j l
    have hh := congrFun hq (i,j,l)
    rw [matrix_eval] at hh
    exact hh.symm

lemma normal_iff_left_kernel (x : R → I → K) (y : R → J → K) (z : R → L → K)
    (A : I → J → L → K) :
    Normal x y z A ↔ ∀ col, ∑ row, A row.1 row.2.1 row.2.2 * matrix x y z row col = 0 := by
  have hu (t : R) (i : I) :
      (∑ row, A row.1 row.2.1 row.2.2 * matrix x y z row (t,.inl i)) =
        ∑ j, ∑ l, A i j l * y t j * z t l := by
    simp [matrix, Fintype.sum_prod_type, mul_ite, Finset.sum_ite_eq', mul_assoc]
  have hv (t : R) (j : J) :
      (∑ row, A row.1 row.2.1 row.2.2 * matrix x y z row (t,.inr (.inl j))) =
        ∑ i, ∑ l, A i j l * x t i * z t l := by
    simp [matrix, Fintype.sum_prod_type, mul_ite, Finset.sum_ite_eq', mul_assoc]
  have hw (t : R) (l : L) :
      (∑ row, A row.1 row.2.1 row.2.2 * matrix x y z row (t,.inr (.inr l))) =
        ∑ i, ∑ j, A i j l * x t i * y t j := by
    simp [matrix, Fintype.sum_prod_type, mul_ite, Finset.sum_ite_eq', mul_assoc]
  constructor
  · rintro ⟨h1,h2,h3⟩ ⟨t,i | j | l⟩
    · rw [hu]; exact h1 t i
    · rw [hv]; exact h2 t j
    · rw [hw]; exact h3 t l
  · intro hh
    exact ⟨fun t i => (hu t i).symm.trans (hh _),
      fun t j => (hv t j).symm.trans (hh _), fun t l => (hw t l).symm.trans (hh _)⟩

end Semiring
section Field
open scoped BigOperators
variable {K I J L R : Type*} [Field K] [Fintype I] [Fintype J] [Fintype L] [Fintype R]
variable [DecidableEq I] [DecidableEq J] [DecidableEq L]

lemma spans_iff_normals (x : R → I → K) (y : R → J → K) (z : R → L → K) :
    Spans x y z ↔ ∀ A : I → J → L → K, Normal x y z A → A = 0 := by
  rw [spans_iff_surjective, U1MatrixDual.surjective_iff_left_kernel]
  constructor
  · intro hs A ha
    have hh := hs (fun row => A row.1 row.2.1 row.2.2) ((normal_iff_left_kernel x y z A).mp ha)
    funext i j l
    exact congrFun hh (i,j,l)
  · intro hs A ha
    have hh := hs (fun i j l => A (i,j,l)) ((normal_iff_left_kernel x y z _).mpr ha)
    funext row
    exact congrFun (congrFun (congrFun hh row.1) row.2.1) row.2.2

end Field
end U1Tangent


namespace U1Border
section Semiring
open scoped BigOperators
variable {K I J L R : Type*} [CommSemiring K] [Fintype I] [Fintype J] [Fintype L] [Fintype R]
variable [DecidableEq I] [DecidableEq J] [DecidableEq L]

def pad (y : J → K) : (Fin 2 ⊕ J) → K := Sum.elim (fun _ => 0) y

def fullX (x : R → I → K) : (R ⊕ I) → I → K :=
  Sum.elim x (fun t i => if t = i then 1 else 0)

def fullY (y : R → J → K) (Y : I → (Fin 2 ⊕ J) → K) : (R ⊕ I) → (Fin 2 ⊕ J) → K :=
  Sum.elim (fun t => pad (y t)) Y

def Good (x : R → I → K) (y : R → J → K) (z : R → L → K)
    (Y : I → (Fin 2 ⊕ J) → K) (Z : I → (Fin 2 ⊕ L) → K) : Prop :=
  ∀ A : I → (Fin 2 ⊕ J) → (Fin 2 ⊕ L) → K,
    (∀ i j l, A i (.inr j) (.inr l) = 0) →
    U1Tangent.Normal (fullX x) (fullY y Y) (fullY z Z) A → A = 0

def augmented (x : R → I → K) (y : R → J → K) (z : R → L → K)
    (Y : I → (Fin 2 ⊕ J) → K) (Z : I → (Fin 2 ⊕ L) → K) :
    Matrix (I × (Fin 2 ⊕ J) × (Fin 2 ⊕ L))
      (((R ⊕ I) × (I ⊕ ((Fin 2 ⊕ J) ⊕ (Fin 2 ⊕ L)))) ⊕ (I × J × L)) K :=
  fun row col => col.elim
    (fun q => U1Tangent.matrix (fullX x) (fullY y Y) (fullY z Z) row q)
    (fun q => if row = (q.1,Sum.inr q.2.1,Sum.inr q.2.2) then 1 else 0)

lemma old_normal (x : R → I → K) (y : R → J → K) (z : R → L → K)
    (Y : I → (Fin 2 ⊕ J) → K) (Z : I → (Fin 2 ⊕ L) → K)
    (A : I → (Fin 2 ⊕ J) → (Fin 2 ⊕ L) → K)
    (hA : U1Tangent.Normal (fullX x) (fullY y Y) (fullY z Z) A) :
    U1Tangent.Normal x y z (fun i j l => A i (.inr j) (.inr l)) := by
  rcases hA with ⟨h1,h2,h3⟩
  refine ⟨?_, ?_, ?_⟩
  · intro t i
    simpa [fullY, pad] using h1 (.inl t) i
  · intro t j
    simpa [fullX, fullY, pad] using h2 (.inl t) (.inr j)
  · intro t l
    simpa [fullX, fullY, pad] using h3 (.inl t) (.inr l)

end Semiring
section Field
open scoped BigOperators
variable {K I J L R : Type*} [Field K] [Fintype I] [Fintype J] [Fintype L] [Fintype R]
variable [DecidableEq I] [DecidableEq J] [DecidableEq L]

lemma glue_same_data (x : R → I → K) (y : R → J → K) (z : R → L → K)
    (Y : I → (Fin 2 ⊕ J) → K) (Z : I → (Fin 2 ⊕ L) → K)
    (old : U1Tangent.Spans x y z) (border : Good x y z Y Z) :
    U1Tangent.Spans (fullX x) (fullY y Y) (fullY z Z) := by
  apply (U1Tangent.spans_iff_normals _ _ _).mpr
  intro A hA
  have hz := (U1Tangent.spans_iff_normals x y z).mp old _ (old_normal x y z Y Z A hA)
  apply border A _ hA
  intro i j l
  exact congrFun (congrFun (congrFun hz i) j) l

lemma good_iff_augmented (x : R → I → K) (y : R → J → K) (z : R → L → K)
    (Y : I → (Fin 2 ⊕ J) → K) (Z : I → (Fin 2 ⊕ L) → K) :
    Good x y z Y Z ↔ Function.Surjective (augmented x y z Y Z).mulVec := by
  classical
  rw [U1MatrixDual.surjective_iff_left_kernel]
  constructor
  · intro hb v hv
    have hn : U1Tangent.Normal (fullX x) (fullY y Y) (fullY z Z)
        (fun i j l => v (i,j,l)) := by
      apply (U1Tangent.normal_iff_left_kernel _ _ _ _).mpr
      exact fun q => hv (.inl q)
    have hz : ∀ i j l, v (i,.inr j,.inr l) = 0 := by
      intro i j l
      simpa [augmented, mul_ite] using hv (.inr (i,j,l))
    have hh := hb (fun i j l => v (i,j,l)) hz hn
    funext row
    exact congrFun (congrFun (congrFun hh row.1) row.2.1) row.2.2
  · intro hk A hold hn
    have hnormal := (U1Tangent.normal_iff_left_kernel _ _ _ A).mp hn
    have hh := hk (fun row => A row.1 row.2.1 row.2.2) (fun col => by
      rcases col with q | q
      · exact hnormal q
      · simpa [augmented, mul_ite] using hold q.1 q.2.1 q.2.2)
    funext i j l
    exact congrFun hh (i,j,l)

end Field
end U1Border

-- Own component: NormalMatrixV4.lean

namespace U1BorderNormal
open scoped BigOperators
variable {K J L : Type*} [Field K] [Fintype J] [Fintype L]

def head (s : K) (i : Fin 2) : K := if i = 0 then 1 else s

def normalMatrix (s t : K) (Y : J → K) (Z : L → K) (c : K)
    (f : L → K) (g : J → K) : (Fin 2 ⊕ J) → (Fin 2 ⊕ L) → K := fun a b =>
  match a, b with
  | .inl i, .inl k =>
    if i = 0 then
      if k = 0 then s * t * c + s * (∑ l, f l * Z l) + t * (∑ j, g j * Y j)
      else -s * c - ∑ j, g j * Y j
    else if k = 0 then -t * c - ∑ l, f l * Z l else c
  | .inl i, .inr l => if i = 0 then -s * f l else f l
  | .inr j, .inl k => if k = 0 then -t * g j else g j
  | .inr _, .inr _ => 0

lemma reconstruction (s t : K) (Y : J → K) (Z : L → K)
    (A : (Fin 2 ⊕ J) → (Fin 2 ⊕ L) → K)
    (hold : ∀ j l, A (.inr j) (.inr l) = 0)
    (hR : ∀ a, ∑ b, A a b * Sum.elim (head t) Z b = 0)
    (hC : ∀ b, ∑ a, Sum.elim (head s) Y a * A a b = 0) :
    A = normalMatrix s t Y Z (A (.inl 1) (.inl 1))
      (fun l => A (.inl 1) (.inr l)) (fun j => A (.inr j) (.inl 1)) := by
  classical
  let c := A (.inl 1) (.inl 1)
  let f : L → K := fun l => A (.inl 1) (.inr l)
  let g : J → K := fun j => A (.inr j) (.inl 1)
  change A = normalMatrix s t Y Z c f g
  have hrow : ∀ j, A (.inr j) (.inl 0) = -t * g j := by
    intro j
    have he := hR (.inr j)
    simp [head, Fin.sum_univ_two, hold] at he
    change A (.inr j) (.inl 0) + g j * t = 0 at he
    linear_combination he
  have hcol : ∀ l, A (.inl 0) (.inr l) = -s * f l := by
    intro l
    have he := hC (.inr l)
    simp [head, Fin.sum_univ_two, hold] at he
    change A (.inl 0) (.inr l) + s * f l = 0 at he
    linear_combination he
  have h10 : A (.inl 1) (.inl 0) = -t * c - ∑ l, f l * Z l := by
    have he := hR (.inl 1)
    simp [head, Fin.sum_univ_two] at he
    change A (.inl 1) (.inl 0) + c * t + (∑ l, f l * Z l) = 0 at he
    linear_combination he
  have h01 : A (.inl 0) (.inl 1) = -s * c - ∑ j, g j * Y j := by
    have he := hC (.inl 1)
    simp [head, Fin.sum_univ_two] at he
    have heq : (∑ j, Y j * A (.inr j) (.inl 1)) = ∑ j, g j * Y j := by
      apply Finset.sum_congr rfl
      intro j _
      dsimp [g]
      ring
    rw [heq] at he
    change A (.inl 0) (.inl 1) + s * c + (∑ j, g j * Y j) = 0 at he
    linear_combination he
  have h00 : A (.inl 0) (.inl 0) =
      s * t * c + s * (∑ l, f l * Z l) + t * (∑ j, g j * Y j) := by
    have he := hR (.inl 0)
    simp [head, Fin.sum_univ_two] at he
    have heq : (∑ l, A (.inl 0) (.inr l) * Z l) = -s * (∑ l, f l * Z l) := by
      simp_rw [hcol]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      ring
    rw [heq, h01] at he
    linear_combination he
  funext a b
  rcases a with i | j
  · rcases b with k | l
    · fin_cases i <;> fin_cases k
      · simpa [normalMatrix] using h00
      · simpa [normalMatrix] using h01
      · simpa [normalMatrix] using h10
      · rfl
    · fin_cases i
      · simpa [normalMatrix] using hcol l
      · rfl
  · rcases b with k | l
    · fin_cases k
      · simpa [normalMatrix] using hrow j
      · rfl
    · exact hold j l

end U1BorderNormal


namespace U1BorderNormal
open scoped BigOperators
variable {K J L : Type*} [Field K] [Fintype J] [Fintype L]

def bilin (A : J → L → K) (y : J → K) (z : L → K) : K :=
  ∑ j, ∑ l, A j l * y j * z l


lemma bilin_add (A B : J → L → K) (y : J → K) (z : L → K) :
    bilin (fun j l => A j l + B j l) y z = bilin A y z + bilin B y z := by
  simp [bilin, add_mul, Finset.sum_add_distrib]

lemma bilin_outer (a y : J → K) (b z : L → K) :
    bilin (fun j l => a j * b l) y z = (∑ j, a j * y j) * (∑ l, b l * z l) := by
  rw [bilin, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  ring

def eta (s : K) : (Fin 2 ⊕ J) → K := Sum.elim (fun i => if i = 0 then -s else 1) (fun _ => 0)
def shifted (f Y : J → K) : (Fin 2 ⊕ J) → K :=
  Sum.elim (fun i => if i = 0 then -(∑ j, f j * Y j) else 0) f

lemma normal_decomp (s t : K) (Y : J → K) (Z : L → K) (c : K)
    (f : L → K) (g : J → K) :
    normalMatrix s t Y Z c f g = fun a b =>
      (c * eta s a) * eta t b + eta s a * shifted f Z b + shifted g Y a * eta t b := by
  funext a b
  rcases a with i | j <;> rcases b with k | l
  · fin_cases i <;> fin_cases k <;> norm_num [normalMatrix, eta, shifted] <;> ring
  · fin_cases i <;> norm_num [normalMatrix, eta, shifted] <;> ring
  · fin_cases k <;> norm_num [normalMatrix, eta, shifted] <;> ring
  · simp [normalMatrix, eta, shifted]

lemma eval_eta (s : K) (y : (Fin 2 ⊕ J) → K) :
    (∑ a, eta s a * y a) = y (.inl 1) - s * y (.inl 0) := by
  simp [eta, Fin.sum_univ_two]
  ring

lemma eval_shifted (f Y : J → K) (y : (Fin 2 ⊕ J) → K) :
    (∑ a, shifted f Y a * y a) = ∑ j, f j * (y (.inr j) - Y j * y (.inl 0)) := by
  simp [shifted, Fin.sum_univ_two, mul_sub, Finset.sum_sub_distrib, ← mul_assoc,
    ← Finset.sum_mul]
  ring

lemma eval_normal (s t : K) (Y : J → K) (Z : L → K) (c : K)
    (f : L → K) (g : J → K) (y : (Fin 2 ⊕ J) → K) (z : (Fin 2 ⊕ L) → K) :
    bilin (normalMatrix s t Y Z c f g) y z =
      c * (y (.inl 1) - s * y (.inl 0)) * (z (.inl 1) - t * z (.inl 0)) +
      (y (.inl 1) - s * y (.inl 0)) *
        (∑ l, f l * (z (.inr l) - Z l * z (.inl 0))) +
      (z (.inl 1) - t * z (.inl 0)) *
        (∑ j, g j * (y (.inr j) - Y j * y (.inl 0))) := by
  rw [normal_decomp]
  change bilin (fun a b => ((c * eta s a) * eta t b + eta s a * shifted f Z b) +
      shifted g Y a * eta t b) y z = _
  rw [bilin_add, bilin_add, bilin_outer, bilin_outer, bilin_outer]
  rw [show (∑ a, c * eta s a * y a) = c * (∑ a, eta s a * y a) by
    simp only [mul_assoc, Finset.mul_sum]]
  rw [eval_eta, eval_eta, eval_shifted, eval_shifted]
  ring

end U1BorderNormal

-- Own component: PairKernelV2.lean

namespace U1PairKernel
variable {K : Type*} [Field K]

lemma quadratic_two_roots (a b c d e : K) (hab : a ≠ b)
    (ha : c * a ^ 2 + d * a + e = 0) (hb : c * b ^ 2 + d * b + e = 0) :
    d = -c * (a + b) ∧ e = c * a * b := by
  have hprod : (a - b) * (c * (a + b) + d) = 0 := by
    linear_combination ha - hb
  have hd : c * (a + b) + d = 0 :=
    (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hab)
  constructor
  · linear_combination hd
  · linear_combination ha - a * hd

lemma normal_coefficients {I : Type*} (k z : I) (s c : K) (A B f g : I → K)
    (gz : g z = 0)
    (hlin : ∀ j, f j + g j - g k = -c * A j)
    (hconst : ∀ j, -c * s ^ 2 - s * f k + s * (g j - g k) = c * B j) :
    (∀ j, s * g j = c * (B j - B z)) ∧
    (∀ j, s * f j = c * (B k - B j - s * A j)) := by
  have hg : ∀ j, s * g j = c * (B j - B z) := by
    intro j
    linear_combination hconst j - hconst z + s * gz
  refine ⟨hg, ?_⟩
  intro j
  linear_combination s * hlin j - hg j + hg k

def r0 (a u : K) : K := a * (a + 1) - (2 * u + 1) * a - u * (u + 1)
def r1 (a u : K) : K := a * (a + 1) - (2 * u + 1) * (a + 1) - u * (u + 1)
def r2 (a u : K) : K := (a + 2) * (a + 3) - (2 * u + 1) * (a + 2) - u * (u + 1)
def r3 (a u : K) : K := (a + 2) * (a + 3) - (2 * u + 1) * (a + 3) - u * (u + 1)

/-- The old-point four-colour block is nonsingular away from its two anchor pairs. -/
lemma four_moments (a u w0 w1 w2 w3 : K)
    (hdelta : 4 * a + 6 ≠ 0) (hsep : 4 * (a - u) * (a - u + 2) ≠ 0)
    (h0 : w0 + w1 + w2 + w3 = 0)
    (h2 : a ^ 2 * w0 + (a + 1) ^ 2 * w1 + (a + 2) ^ 2 * w2 + (a + 3) ^ 2 * w3 = 0)
    (hf : r0 a u * w0 + r1 a u * w1 + r2 a u * w2 + r3 a u * w3 = 0)
    (hsf : a * r0 a u * w0 + (a + 1) * r1 a u * w1 +
      (a + 2) * r2 a u * w2 + (a + 3) * r3 a u * w3 = 0) :
    w0 = 0 ∧ w1 = 0 ∧ w2 = 0 ∧ w3 = 0 := by
  dsimp only [r0, r1, r2, r3] at hf hsf
  have hm1prod : (4 * (a - u) * (a - u + 2)) *
      (a * w0 + (a + 1) * w1 + (a + 2) * w2 + (a + 3) * w3) = 0 := by
    linear_combination ((4 * a + 6) - 4 * (2 * u + 1)) * h2 +
      (4 * a + 6) * hf - 4 * hsf +
      (4 * a + 6) * (u * (u + 1)) * h0
  have hm1 : a * w0 + (a + 1) * w1 + (a + 2) * w2 + (a + 3) * w3 = 0 :=
    (mul_eq_zero.mp hm1prod).resolve_left hsep
  have huprod : (4 * a + 6) * (w2 + w3) = 0 := by
    linear_combination hf + (2 * u + 1) * hm1 + (u * (u + 1) - a * (a + 1)) * h0
  have hvprod : (4 * a + 6) * ((a + 2) * w2 + (a + 3) * w3) = 0 := by
    linear_combination hsf - (a * (a + 1) - u * (u + 1)) * hm1 + (2 * u + 1) * h2
  have hU : w2 + w3 = 0 := (mul_eq_zero.mp huprod).resolve_left hdelta
  have hV : (a + 2) * w2 + (a + 3) * w3 = 0 :=
    (mul_eq_zero.mp hvprod).resolve_left hdelta
  have hw3 : w3 = 0 := by linear_combination hV - (a + 2) * hU
  have hw2 : w2 = 0 := by linear_combination hU - hw3
  have hw1 : w1 = 0 := by linear_combination hm1 - a * h0 - 2 * hw2 - 3 * hw3
  have hw0 : w0 = 0 := by linear_combination h0 - hw1 - hw2 - hw3
  exact ⟨hw0, hw1, hw2, hw3⟩

lemma two_moments (a w0 w1 : K) (ha : 2 * a + 1 ≠ 0)
    (h0 : w0 + w1 = 0) (h2 : a ^ 2 * w0 + (a + 1) ^ 2 * w1 = 0) :
    w0 = 0 ∧ w1 = 0 := by
  have hp : (2 * a + 1) * w1 = 0 := by linear_combination h2 - a ^ 2 * h0
  have hw1 := (mul_eq_zero.mp hp).resolve_left ha
  exact ⟨by linear_combination h0 - hw1, hw1⟩

end U1PairKernel

-- Own component: PairNormalsV3.lean
namespace U1PairNormals
open scoped BigOperators
open U1BorderNormal
variable {K J : Type*} [Field K] [Fintype J] [DecidableEq J]

def extend (last : J) (g : {j : J // j ≠ last} → K) (j : J) : K :=
  if h : j = last then 0 else g ⟨j, h⟩

def anchorY (last : J) (s : K) (j : J) : (Fin 2 ⊕ {k : J // k ≠ last}) → K :=
  Sum.elim (head s) (fun k => if k.val = j then 1 else 0)

def anchorZ (s : K) (j : J) : (Fin 2 ⊕ J) → K :=
  Sum.elim (head (s ^ 2)) (fun k => if k = j then s else 0)

lemma sum_y (last j : J) (g : {k : J // k ≠ last} → K) :
    (∑ k : {k : J // k ≠ last}, g k * (if k.val = j then 1 else 0)) = extend last g j := by
  classical
  by_cases hj : j = last
  · subst j
    simp only [extend, dif_pos rfl]
    apply Finset.sum_eq_zero
    intro k _
    rw [if_neg k.property, mul_zero]
  · let jj : {k : J // k ≠ last} := ⟨j, hj⟩
    have he (k : {k : J // k ≠ last}) : k.val = j ↔ k = jj :=
      ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    simp [he, extend, hj, jj, mul_ite, Finset.sum_ite_eq']

lemma eval_pair (last k j : J) (s t c : K) (f : J → K)
    (g : {j : J // j ≠ last} → K) :
    bilin (normalMatrix s (s ^ 2)
      (fun q : {q : J // q ≠ last} => if q.val = k then 1 else 0)
      (fun q : J => if q = k then s else 0) c f g)
      (anchorY last t j) (anchorZ t j) =
      (t - s) * (c * t ^ 2 + (f j + extend last g j - extend last g k) * t +
        (-c * s ^ 2 - s * f k + s * (extend last g j - extend last g k))) := by
  rw [eval_normal]
  have hf : (∑ l, f l * ((if l = j then t else 0) - (if l = k then s else 0))) =
      t * f j - s * f k := by
    simp [mul_sub, Finset.sum_sub_distrib, mul_ite, Finset.sum_ite_eq', mul_comm]
  have hg : (∑ q : {q : J // q ≠ last},
      g q * ((if q.val = j then 1 else 0) - (if q.val = k then 1 else 0))) =
      extend last g j - extend last g k := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [sum_y, sum_y]
  norm_num [anchorY, anchorZ, head]
  rw [hf, hg]
  ring

lemma coefficients (last : J) (p : J × Fin 2 → K) (hp : Function.Injective p)
    (i : J × Fin 2) (c : K) (f : J → K) (g : {j : J // j ≠ last} → K)
    (hz : ∀ j e, bilin (normalMatrix (p i) ((p i) ^ 2)
      (fun q : {q : J // q ≠ last} => if q.val = i.1 then 1 else 0)
      (fun q : J => if q = i.1 then p i else 0) c f g)
      (anchorY last (p (j,e)) j) (anchorZ (p (j,e)) j) = 0) :
    (∀ j, p i * extend last g j = c *
      (p (j,0) * p (j,1) - p (last,0) * p (last,1))) ∧
    (∀ j, p i * f j = c *
      (p (i.1,0) * p (i.1,1) - p (j,0) * p (j,1) - p i * (p (j,0) + p (j,1)))) := by
  have hq (j : J) (e : Fin 2) :
      c * p (j,e) ^ 2 + (f j + extend last g j - extend last g i.1) * p (j,e) +
        (-c * (p i) ^ 2 - p i * f i.1 + p i * (extend last g j - extend last g i.1)) = 0 := by
    have he := hz j e
    rw [eval_pair] at he
    by_cases hs : p (j,e) = p i
    · have hji : j = i.1 := congrArg Prod.fst (hp hs)
      rw [hs, hji]
      ring
    · exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hs)
  have hlin (j : J) : f j + extend last g j - extend last g i.1 =
      -c * (p (j,0) + p (j,1)) := by
    exact (U1PairKernel.quadratic_two_roots _ _ _ _ _
      (fun h => by have hh := congrArg Prod.snd (hp h); exact Fin.zero_ne_one hh)
      (hq j 0) (hq j 1)).1
  have hconst (j : J) : -c * (p i) ^ 2 - p i * f i.1 +
      p i * (extend last g j - extend last g i.1) = c * (p (j,0) * p (j,1)) := by
    simpa only [mul_assoc] using (U1PairKernel.quadratic_two_roots _ _ _ _ _
      (fun h => by have hh := congrArg Prod.snd (hp h); exact Fin.zero_ne_one hh)
      (hq j 0) (hq j 1)).2
  exact U1PairKernel.normal_coefficients i.1 last (p i) c
    (fun j => p (j,0) + p (j,1)) (fun j => p (j,0) * p (j,1)) f (extend last g)
    (by simp [extend]) hlin hconst

end U1PairNormals

-- Own component: PairModelV1.lean
namespace U1PairModel
open scoped BigOperators
open U1BorderNormal U1PairNormals
variable {K J R : Type*} [Field K] [Fintype J] [Fintype R] [DecidableEq J]

def Y (last : J) (p : J × Fin 2 → K) (i : J × Fin 2) := anchorY last (p i) i.1
def Z (p : J × Fin 2 → K) (i : J × Fin 2) := anchorZ (p i) i.1

lemma reconstruct (last : J) (p : J × Fin 2 → K)
    (x : R → J × Fin 2 → K) (y : R → {j : J // j ≠ last} → K) (z : R → J → K)
    (A : (J × Fin 2) → (Fin 2 ⊕ {j : J // j ≠ last}) → (Fin 2 ⊕ J) → K)
    (hold : ∀ i j l, A i (.inr j) (.inr l) = 0)
    (hn : U1Tangent.Normal (U1Border.fullX x) (U1Border.fullY y (Y last p))
      (U1Border.fullY z (Z p)) A) (i : J × Fin 2) :
    A i = normalMatrix (p i) ((p i) ^ 2)
      (fun q : {q : J // q ≠ last} => if q.val = i.1 then 1 else 0)
      (fun q : J => if q = i.1 then p i else 0)
      (A i (.inl 1) (.inl 1)) (fun q => A i (.inl 1) (.inr q))
      (fun q => A i (.inr q) (.inl 1)) := by
  apply U1BorderNormal.reconstruction
  · exact hold i
  · intro a
    have he := hn.2.1 (.inr i) a
    simpa [U1Border.fullX, U1Border.fullY, Y, Z, anchorY, anchorZ, mul_ite,
      Finset.sum_ite_eq'] using he
  · intro b
    have he := hn.2.2 (.inr i) b
    simpa [U1Border.fullX, U1Border.fullY, Y, Z, anchorY, anchorZ, mul_ite,
      Finset.sum_ite_eq', mul_comm] using he

lemma coefficients (last : J) (p : J × Fin 2 → K) (hp : Function.Injective p)
    (x : R → J × Fin 2 → K) (y : R → {j : J // j ≠ last} → K) (z : R → J → K)
    (A : (J × Fin 2) → (Fin 2 ⊕ {j : J // j ≠ last}) → (Fin 2 ⊕ J) → K)
    (hold : ∀ i j l, A i (.inr j) (.inr l) = 0)
    (hn : U1Tangent.Normal (U1Border.fullX x) (U1Border.fullY y (Y last p))
      (U1Border.fullY z (Z p)) A) (i : J × Fin 2) :
    (∀ j, p i * extend last (fun q => A i (.inr q) (.inl 1)) j =
      A i (.inl 1) (.inl 1) * (p (j,0) * p (j,1) - p (last,0) * p (last,1))) ∧
    (∀ j, p i * A i (.inl 1) (.inr j) = A i (.inl 1) (.inl 1) *
      (p (i.1,0) * p (i.1,1) - p (j,0) * p (j,1) - p i * (p (j,0) + p (j,1)))) := by
  apply U1PairNormals.coefficients last p hp i
  intro j e
  rw [← reconstruct last p x y z A hold hn i]
  exact hn.1 (.inr (j,e)) i

lemma zero_of_corner_zero (last : J) (p : J × Fin 2 → K) (hp : Function.Injective p)
    (hs : ∀ i, p i ≠ 0)
    (x : R → J × Fin 2 → K) (y : R → {j : J // j ≠ last} → K) (z : R → J → K)
    (A : (J × Fin 2) → (Fin 2 ⊕ {j : J // j ≠ last}) → (Fin 2 ⊕ J) → K)
    (hold : ∀ i j l, A i (.inr j) (.inr l) = 0)
    (hn : U1Tangent.Normal (U1Border.fullX x) (U1Border.fullY y (Y last p))
      (U1Border.fullY z (Z p)) A)
    (hc : ∀ i, A i (.inl 1) (.inl 1) = 0) : A = 0 := by
  funext i
  have hcoef := coefficients last p hp x y z A hold hn i
  have hf : (fun q : J => A i (.inl 1) (.inr q)) = 0 := by
    funext q
    have he := hcoef.2 q
    rw [hc i, zero_mul] at he
    exact (mul_eq_zero.mp he).resolve_left (hs i)
  have hg : (fun q : {q : J // q ≠ last} => A i (.inr q) (.inl 1)) = 0 := by
    funext q
    have he := hcoef.1 q.val
    rw [hc i, zero_mul] at he
    simp only [extend, dif_neg q.property] at he
    exact (mul_eq_zero.mp he).resolve_left (hs i)
  rw [reconstruct last p x y z A hold hn i, hc i, hf, hg]
  funext a b
  rcases a with a | a <;> rcases b with b | b <;> simp [normalMatrix]

end U1PairModel

-- Own component: PairMomentsV2.lean
namespace U1PairModel
open scoped BigOperators
open U1BorderNormal U1PairNormals
variable {K J R : Type*} [Field K] [Fintype J] [Fintype R] [DecidableEq J]

lemma regular_moments (last : J) (p : J × Fin 2 → K)
    (x : R → J × Fin 2 → K) (y : R → {j : J // j ≠ last} → K) (z : R → J → K)
    (A : (J × Fin 2) → (Fin 2 ⊕ {j : J // j ≠ last}) → (Fin 2 ⊕ J) → K)
    (hold : ∀ i j l, A i (.inr j) (.inr l) = 0)
    (hn : U1Tangent.Normal (U1Border.fullX x) (U1Border.fullY y (Y last p))
      (U1Border.fullY z (Z p)) A) (t : R) (j0 : {j : J // j ≠ last}) (l : J)
    (hy : y t = Pi.single j0 1) (hz : z t = Pi.single l 1) :
    (∑ i, x t i * A i (.inl 1) (.inr l) = 0) ∧
    (∑ i, x t i * p i * A i (.inl 1) (.inr l) = 0) ∧
    (∑ i, x t i * A i (.inr j0) (.inl 1) = 0) ∧
    (∑ i, x t i * (p i) ^ 2 * A i (.inr j0) (.inl 1) = 0) := by
  have ha0 (i : J × Fin 2) : A i (.inl 0) (.inr l) = -p i * A i (.inl 1) (.inr l) := by
    have he := congrFun (congrFun (reconstruct last p x y z A hold hn i) (.inl 0)) (.inr l)
    simpa [normalMatrix] using he
  have hb0 (i : J × Fin 2) : A i (.inr j0) (.inl 0) = -(p i) ^ 2 * A i (.inr j0) (.inl 1) := by
    have he := congrFun (congrFun (reconstruct last p x y z A hold hn i) (.inr j0)) (.inl 0)
    simpa [normalMatrix] using he
  have he1 : (∑ i, A i (.inl 1) (.inr l) * x t i) = 0 := by
    simpa [U1Border.fullX, U1Border.fullY, U1Border.pad, hz, Pi.single_apply, mul_ite]
      using hn.2.1 (.inl t) (.inl 1)
  have he0 : (∑ i, A i (.inl 0) (.inr l) * x t i) = 0 := by
    simpa [U1Border.fullX, U1Border.fullY, U1Border.pad, hz, Pi.single_apply, mul_ite]
      using hn.2.1 (.inl t) (.inl 0)
  have hg1 : (∑ i, A i (.inr j0) (.inl 1) * x t i) = 0 := by
    simpa [U1Border.fullX, U1Border.fullY, U1Border.pad, hy, Pi.single_apply, mul_ite]
      using hn.2.2 (.inl t) (.inl 1)
  have hg0 : (∑ i, A i (.inr j0) (.inl 0) * x t i) = 0 := by
    simpa [U1Border.fullX, U1Border.fullY, U1Border.pad, hy, Pi.single_apply, mul_ite]
      using hn.2.2 (.inl t) (.inl 0)
  simp_rw [ha0, neg_mul] at he0
  rw [Finset.sum_neg_distrib, neg_eq_zero] at he0
  simp_rw [hb0, neg_mul] at hg0
  rw [Finset.sum_neg_distrib, neg_eq_zero] at hg0
  exact ⟨by simpa [mul_comm] using he1,
    by simpa [mul_assoc, mul_left_comm, mul_comm] using he0,
    by simpa [mul_comm] using hg1,
    by simpa [mul_assoc, mul_left_comm, mul_comm] using hg0⟩

end U1PairModel

namespace U1ScaledBlock
open scoped BigOperators
variable {K : Type*} [Field K]

def R (a u : K) (e : Fin 4) : K :=
  (if e.val < 2 then a * (a + 1) else (a + 2) * (a + 3)) -
    (2 * u + 1) * (a + (e.val : K)) - u * (u + 1)

lemma solve_scaled (s c f r : K) (hs : s ≠ 0) (he : s * f = c * r) : f = c / s * r := by
  calc
    f = (c * r) / s := (eq_div_iff hs).mpr (by simpa [mul_comm] using he)
    _ = c / s * r := by ring

lemma four (a u D : K) (c f g : Fin 4 → K)
    (hs : ∀ e : Fin 4, a + (e.val : K) ≠ 0) (hD : D ≠ 0)
    (hdelta : 4 * a + 6 ≠ 0) (hsep : 4 * (a - u) * (a - u + 2) ≠ 0)
    (hcf : ∀ e, (a + (e.val : K)) * f e = c e * R a u e)
    (hcg : ∀ e, (a + (e.val : K)) * g e = c e * D)
    (hf : ∑ e, f e = 0) (hsf : ∑ e, (a + (e.val : K)) * f e = 0)
    (hg : ∑ e, g e = 0) (hsg : ∑ e, (a + (e.val : K)) ^ 2 * g e = 0) : c = 0 := by
  let w : Fin 4 → K := fun e => c e / (a + (e.val : K))
  have hfe (e : Fin 4) : f e = w e * R a u e := solve_scaled _ _ _ _ (hs e) (hcf e)
  have hge (e : Fin 4) : g e = w e * D := solve_scaled _ _ _ _ (hs e) (hcg e)
  have hw0 : (∑ e, w e) = 0 := by
    apply (mul_eq_zero.mp (show D * (∑ e, w e) = 0 from ?_)).resolve_left hD
    rw [Finset.mul_sum]
    simpa [hge, mul_comm] using hg
  have hw2 : (∑ e, (a + (e.val : K)) ^ 2 * w e) = 0 := by
    apply (mul_eq_zero.mp (show D * (∑ e, (a + (e.val : K)) ^ 2 * w e) = 0 from ?_)).resolve_left hD
    rw [Finset.mul_sum]
    simpa [hge, mul_assoc, mul_left_comm, mul_comm] using hsg
  have hwf : (∑ e, R a u e * w e) = 0 := by simpa [hfe, mul_comm] using hf
  have hwsf : (∑ e, (a + (e.val : K)) * R a u e * w e) = 0 := by
    simpa [hfe, mul_assoc, mul_left_comm, mul_comm] using hsf
  have h4 := U1PairKernel.four_moments a u (w 0) (w 1) (w 2) (w 3) hdelta hsep
    (by simpa [Fin.sum_univ_succ, add_assoc] using hw0)
    (by norm_num [Fin.sum_univ_succ] at hw2; simpa [add_assoc] using hw2)
    (by norm_num [Fin.sum_univ_succ, R] at hwf
        simpa [U1PairKernel.r0, U1PairKernel.r1, U1PairKernel.r2, U1PairKernel.r3, add_assoc] using hwf)
    (by norm_num [Fin.sum_univ_succ, R] at hwsf
        simpa [U1PairKernel.r0, U1PairKernel.r1, U1PairKernel.r2, U1PairKernel.r3, add_assoc, mul_assoc] using hwsf)
  have hw : ∀ e, w e = 0 := by intro e; fin_cases e; exact h4.1; exact h4.2.1; exact h4.2.2.1; exact h4.2.2.2
  funext e
  have hh := div_mul_cancel₀ (c e) (hs e)
  change w e * (a + (e.val : K)) = c e at hh
  rw [hw e, zero_mul] at hh
  exact hh.symm

lemma two (a D : K) (c g : Fin 2 → K) (hD : D ≠ 0) (ha : 2 * a + 1 ≠ 0)
    (hcg : ∀ e, (a + (e.val : K)) * g e = c e * D)
    (hg : ∑ e, g e = 0) (hsg : ∑ e, (a + (e.val : K)) ^ 2 * g e = 0) : c = 0 := by
  have h2 := U1PairKernel.two_moments a (g 0) (g 1) ha
    (by simpa [Fin.sum_univ_two] using hg) (by simpa [Fin.sum_univ_two] using hsg)
  have hz : ∀ e, g e = 0 := by intro e; fin_cases e; exact h2.1; exact h2.2
  funext e
  have he := hcg e
  rw [hz e, mul_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_right hD

end U1ScaledBlock

-- Own component: PairIndicesV5.lean

namespace U1PairIndices
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]

def value {h : Nat} (i : Fin h × Fin 2) : K := ((2 * i.1.val + i.2.val + 1 : Nat) : K)

lemma value_injective (h : Nat) : Function.Injective (value (K := K) (h := h)) := by
  intro i j he
  have hn : 2 * i.1.val + i.2.val + 1 = 2 * j.1.val + j.2.val + 1 := Nat.cast_injective he
  have hi := i.2.isLt
  have hj := j.2.isLt
  apply Prod.ext <;> apply Fin.ext <;> omega

lemma value_ne_zero {h : Nat} (i : Fin h × Fin 2) : value (K := K) i ≠ 0 := by
  apply Nat.cast_ne_zero.mpr
  omega

def first (h : Nat) (hh : 4 ≤ h) : Fin h := ⟨0, by omega⟩
def last (h : Nat) (hh : 4 ≤ h) : Fin h := ⟨h - 1, by omega⟩
def oldFirst (h : Nat) (hh : 4 ≤ h) : {j : Fin h // j ≠ last h hh} :=
  ⟨first h hh, by intro he; have hv := congrArg Fin.val he; dsimp [first, last] at hv; omega⟩

def left {h : Nat} (g : Fin (h / 2)) : Fin h := ⟨2 * g.val, by have := g.isLt; omega⟩
def right {h : Nat} (g : Fin (h / 2)) : Fin h := ⟨2 * g.val + 1, by have := g.isLt; omega⟩
def quad {h : Nat} (g : Fin (h / 2)) : Fin 4 → Fin h × Fin 2 :=
  ![(left g,0), (left g,1), (right g,0), (right g,1)]

def other (h : Nat) (hh : 4 ≤ h) (g : Fin (h / 2)) : Fin h :=
  if he : 2 * g.val + 2 < h then ⟨2 * g.val + 2, he⟩ else first h hh

lemma other_ne_left {h : Nat} (hh : 4 ≤ h) (g : Fin (h / 2)) : other h hh g ≠ left g := by
  intro he
  have hv : (other h hh g).val = 2 * g.val := congrArg Fin.val he
  simp only [other] at hv
  split at hv <;> simp only [first] at hv <;> omega

lemma other_ne_right {h : Nat} (hh : 4 ≤ h) (g : Fin (h / 2)) : other h hh g ≠ right g := by
  intro he
  have hv : (other h hh g).val = 2 * g.val + 1 := congrArg Fin.val he
  simp only [other] at hv
  split at hv <;> simp only [first] at hv <;> omega

lemma quad_value {h : Nat} (g : Fin (h / 2)) (e : Fin 4) :
    value (K := K) (quad g e) = (4 * (g.val : K) + 1) + (e.val : K) := by
  fin_cases e <;> norm_num [quad, value, left, right, Nat.cast_add, Nat.cast_mul] <;> ring

lemma quad_pair_product {h : Nat} (g : Fin (h / 2)) (e : Fin 4) :
    value (K := K) ((quad g e).1,0) * value ((quad g e).1,1) =
      if e.val < 2 then (4 * (g.val : K) + 1) * (4 * (g.val : K) + 2)
      else (4 * (g.val : K) + 3) * (4 * (g.val : K) + 4) := by
  fin_cases e <;> norm_num [quad, value, left, right, Nat.cast_add, Nat.cast_mul] <;> ring

lemma pair_product_gap {h : Nat} (hh : 4 ≤ h) :
    value (K := K) (first h hh,0) * value (first h hh,1) -
      value (last h hh,0) * value (last h hh,1) ≠ 0 := by
  apply sub_ne_zero.mpr
  intro he
  have hn : (2 * 0 + 0 + 1) * (2 * 0 + 1 + 1) =
      (2 * (h - 1) + 0 + 1) * (2 * (h - 1) + 1 + 1) := by
    apply Nat.cast_injective (R := K)
    simpa [value, first, last, Nat.cast_mul] using he
  have hs : h - 1 ≥ 3 := by omega
  nlinarith

lemma separated_four {h : Nat} (hh : 4 ≤ h) (g : Fin (h / 2)) :
    4 * ((4 * (g.val : K) + 1) - (2 * ((other h hh g).val : K) + 1)) *
      ((4 * (g.val : K) + 1) - (2 * ((other h hh g).val : K) + 1) + 2) ≠ 0 := by
  apply mul_ne_zero
  · apply mul_ne_zero (by norm_num : (4 : K) ≠ 0)
    apply sub_ne_zero.mpr
    intro he
    have hv : 2 * g.val = (other h hh g).val := by
      have hx : 4 * g.val + 1 = 2 * (other h hh g).val + 1 := by exact_mod_cast he
      omega
    exact other_ne_left hh g (Fin.ext hv.symm)
  · have hhx : (4 * (g.val : K) + 1) - (2 * ((other h hh g).val : K) + 1) + 2 =
        (4 * (g.val : K) + 3) - (2 * ((other h hh g).val : K) + 1) := by ring
    rw [hhx]
    apply sub_ne_zero.mpr
    intro he
    have hv : 2 * g.val + 1 = (other h hh g).val := by
      have hx : 4 * g.val + 3 = 2 * (other h hh g).val + 1 := by exact_mod_cast he
      omega
    exact other_ne_right hh g (Fin.ext hv.symm)

lemma delta_ne_zero (g : Nat) : 4 * (4 * (g : K) + 1) + 6 ≠ 0 := by
  have hx : 4 * (4 * (g : K) + 1) + 6 = ((16 * g + 10 : Nat) : K) := by push_cast; ring
  rw [hx]
  apply Nat.cast_ne_zero.mpr
  omega

lemma cloud_sum {I E : Type*} [Fintype I] [Fintype E] [DecidableEq I]
    (q : E → I) (F : I → K) :
    (∑ i, (∑ e, (Pi.single (q e) (1 : K) : I → K) i) * F i) = ∑ e, F (q e) := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [Pi.single_apply, ite_mul]


lemma value_formula {h : Nat} (j : Fin h) (e : Fin 2) :
    value (K := K) (j,e) = 2 * (j.val : K) + 1 + (e.val : K) := by
  simp only [value, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  ring

lemma quad_cover {h : Nat} (hh : 4 ≤ h) (i : Fin h × Fin 2) :
    (∃ g : Fin (h / 2), ∃ e : Fin 4, quad g e = i) ∨
      (h % 2 = 1 ∧ i.1 = last h hh) := by
  by_cases hi : i.1.val < 2 * (h / 2)
  · left
    let g : Fin (h / 2) := ⟨i.1.val / 2, by omega⟩
    let e : Fin 4 := ⟨2 * (i.1.val % 2) + i.2.val, by have := i.2.isLt; omega⟩
    refine ⟨g,e,?_⟩
    apply value_injective (K := Rat) h
    rw [quad_value]
    have hn : 4 * g.val + 1 + e.val = 2 * i.1.val + i.2.val + 1 := by dsimp [g,e]; omega
    calc
      (4 * (g.val : Rat) + 1) + (e.val : Rat) = ((4 * g.val + 1 + e.val : Nat) : Rat) := by push_cast; ring
      _ = value i := by rw [hn]; rfl
  · right
    constructor
    · omega
    · apply Fin.ext
      change i.1.val = h - 1
      omega

end U1PairIndices

-- Own component: EvenSeedV2.lean
namespace U1EvenSeed
open scoped BigOperators
open U1PairIndices
variable {K : Type*} [Field K] [CharZero K]

abbrev Points (h : Nat) := Fin (h / 2) ⊕ Fin (h % 2)
abbrev Colour (h : Nat) := Fin h × Fin 2
abbrev OldY (h : Nat) (hh : 4 ≤ h) := {j : Fin h // j ≠ last h hh}

def ell (h : Nat) (hh : 4 ≤ h) : Points h → Fin h :=
  Sum.elim (other h hh) (fun _ => first h hh)

def x (h : Nat) (hh : 4 ≤ h) : Points h → Colour h → K :=
  Sum.elim
    (fun g i => ∑ e : Fin 4, (Pi.single (quad g e) (1 : K) : Colour h → K) i)
    (fun _ i => ∑ e : Fin 2, (Pi.single (last h hh,e) (1 : K) : Colour h → K) i)

def y (h : Nat) (hh : 4 ≤ h) : Points h → OldY h hh → K :=
  fun _ => Pi.single (oldFirst h hh) 1

def z (h : Nat) (hh : 4 ≤ h) : Points h → Fin h → K :=
  fun t => Pi.single (ell h hh t) 1

lemma R_value {h : Nat} (hh : 4 ≤ h) (g : Fin (h / 2)) (e : Fin 4) :
    value (K := K) ((quad g e).1,0) * value ((quad g e).1,1) -
      value (other h hh g,0) * value (other h hh g,1) -
      value (quad g e) * (value (other h hh g,0) + value (other h hh g,1)) =
    U1ScaledBlock.R (4 * (g.val : K) + 1) (2 * ((other h hh g).val : K) + 1) e := by
  rw [quad_pair_product, quad_value]
  by_cases he : e.val < 2 <;>
    norm_num [U1ScaledBlock.R, he, value, Nat.cast_add, Nat.cast_mul] <;> ring

lemma quad_corners {h : Nat} (hh : 4 ≤ h)
    (A : Colour h → (Fin 2 ⊕ OldY h hh) → (Fin 2 ⊕ Fin h) → K)
    (hold : ∀ i j l, A i (.inr j) (.inr l) = 0)
    (hn : U1Tangent.Normal (U1Border.fullX (x h hh))
      (U1Border.fullY (y h hh) (U1PairModel.Y (last h hh) value))
      (U1Border.fullY (z h hh) (U1PairModel.Z value)) A)
    (g : Fin (h / 2)) (e : Fin 4) : A (quad g e) (.inl 1) (.inl 1) = 0 := by
  let a : K := 4 * (g.val : K) + 1
  let u : K := 2 * ((other h hh g).val : K) + 1
  let D : K := value (first h hh,0) * value (first h hh,1) - value (last h hh,0) * value (last h hh,1)
  let c : Fin 4 → K := fun e => A (quad g e) (.inl 1) (.inl 1)
  let f : Fin 4 → K := fun e => A (quad g e) (.inl 1) (.inr (other h hh g))
  let G : Fin 4 → K := fun e => A (quad g e) (.inr (oldFirst h hh)) (.inl 1)
  have hc := U1PairModel.coefficients (last h hh) value (value_injective (K := K) h)
    (x h hh) (y h hh) (z h hh) A hold hn
  have hcf (e : Fin 4) : (a + (e.val : K)) * f e = c e * U1ScaledBlock.R a u e := by
    have he := (hc (quad g e)).2 (other h hh g)
    rw [R_value hh g e, quad_value] at he
    exact he
  have hcg (e : Fin 4) : (a + (e.val : K)) * G e = c e * D := by
    have he := (hc (quad g e)).1 (first h hh)
    have hfirst : first h hh ≠ last h hh := (oldFirst h hh).property
    rw [U1PairNormals.extend, dif_neg hfirst] at he
    rw [quad_value] at he
    exact he
  have hm := U1PairModel.regular_moments (last h hh) value (x h hh) (y h hh) (z h hh)
    A hold hn (.inl g) (oldFirst h hh) (other h hh g) rfl rfl
  have hf : (∑ e, f e) = 0 := by
    simpa only [x, ell, Sum.elim_inl, cloud_sum] using hm.1
  have hsf : (∑ e, (a + (e.val : K)) * f e) = 0 := by
    have he := hm.2.1
    simp only [x, ell, Sum.elim_inl, mul_assoc, cloud_sum] at he
    simpa only [quad_value] using he
  have hg : (∑ e, G e) = 0 := by
    simpa only [x, ell, Sum.elim_inl, cloud_sum] using hm.2.2.1
  have hsg : (∑ e, (a + (e.val : K)) ^ 2 * G e) = 0 := by
    have he := hm.2.2.2
    simp only [x, ell, Sum.elim_inl, mul_assoc, cloud_sum] at he
    simpa only [quad_value] using he
  have hs (e : Fin 4) : a + (e.val : K) ≠ 0 := by
    simpa only [quad_value] using (value_ne_zero (K := K) (quad g e))
  have h4 := U1ScaledBlock.four a u D c f G hs (pair_product_gap hh)
    (delta_ne_zero g.val) (separated_four hh g) hcf hcg hf hsf hg hsg
  exact congrFun h4 e

lemma tail_corners {h : Nat} (hh : 4 ≤ h) (hmod : h % 2 = 1)
    (A : Colour h → (Fin 2 ⊕ OldY h hh) → (Fin 2 ⊕ Fin h) → K)
    (hold : ∀ i j l, A i (.inr j) (.inr l) = 0)
    (hn : U1Tangent.Normal (U1Border.fullX (x h hh))
      (U1Border.fullY (y h hh) (U1PairModel.Y (last h hh) value))
      (U1Border.fullY (z h hh) (U1PairModel.Z value)) A)
    (e : Fin 2) : A (last h hh,e) (.inl 1) (.inl 1) = 0 := by
  let a : K := 2 * ((last h hh).val : K) + 1
  let D : K := value (first h hh,0) * value (first h hh,1) - value (last h hh,0) * value (last h hh,1)
  let c : Fin 2 → K := fun e => A (last h hh,e) (.inl 1) (.inl 1)
  let G : Fin 2 → K := fun e => A (last h hh,e) (.inr (oldFirst h hh)) (.inl 1)
  let t : Fin (h % 2) := ⟨0, by omega⟩
  have hc := U1PairModel.coefficients (last h hh) value (value_injective (K := K) h)
    (x h hh) (y h hh) (z h hh) A hold hn
  have hcg (e : Fin 2) : (a + (e.val : K)) * G e = c e * D := by
    have he := (hc (last h hh,e)).1 (first h hh)
    have hfirst : first h hh ≠ last h hh := (oldFirst h hh).property
    rw [U1PairNormals.extend, dif_neg hfirst] at he
    rw [value_formula] at he
    exact he
  have hm := U1PairModel.regular_moments (last h hh) value (x h hh) (y h hh) (z h hh)
    A hold hn (.inr t) (oldFirst h hh) (first h hh) rfl rfl
  have hg : (∑ e, G e) = 0 := by
    simpa only [x, ell, Sum.elim_inr, cloud_sum] using hm.2.2.1
  have hsg : (∑ e, (a + (e.val : K)) ^ 2 * G e) = 0 := by
    have he := hm.2.2.2
    simp only [x, ell, Sum.elim_inr, mul_assoc, cloud_sum] at he
    simpa only [value_formula] using he
  have ha : 2 * a + 1 ≠ 0 := by
    have he : 2 * a + 1 = ((4 * (last h hh).val + 3 : Nat) : K) := by dsimp [a]; push_cast; ring
    rw [he]
    apply Nat.cast_ne_zero.mpr
    omega
  exact congrFun (U1ScaledBlock.two a D c G (pair_product_gap hh) ha hcg hg hsg) e

lemma good {h : Nat} (hh : 4 ≤ h) :
    U1Border.Good (x (K := K) h hh) (y h hh) (z h hh)
      (U1PairModel.Y (last h hh) value) (U1PairModel.Z value) := by
  intro A hold hn
  apply U1PairModel.zero_of_corner_zero (last h hh) value (value_injective h) value_ne_zero
    (x h hh) (y h hh) (z h hh) A hold hn
  intro i
  rcases quad_cover hh i with ⟨g,e,he⟩ | ⟨hmod,hlast⟩
  · rw [← he]
    exact quad_corners hh A hold hn g e
  · have he : i = (last h hh,i.2) := Prod.ext hlast rfl
    rw [he]
    exact tail_corners hh hmod A hold hn i.2

end U1EvenSeed

-- Own component: OddPolynomialV2.lean

open Polynomial
namespace U1ChartSeed

lemma zero_of_roots_and_one_derivative {ι : Type*} [Fintype ι]
    (p : ι → ℂ) (hp : Function.Injective p) (i : ι) (H : ℂ[X])
    (degree_bound : H.natDegree ≤ Fintype.card ι)
    (roots : ∀ j, H.eval (p j) = 0)
    (double_root : H.derivative.eval (p i) = 0) : H = 0 := by
  classical
  by_contra hH
  obtain ⟨Q,hQ⟩ := (dvd_iff_isRoot.mpr (roots i))
  have Dne : (X-C (p i) : ℂ[X]) ≠ 0 := X_sub_C_ne_zero (p i)
  have Qne : Q ≠ 0 := by
    intro h
    simp [h] at hQ
    exact hH hQ
  have Qdegree : Q.natDegree < Fintype.card ι := by
    have degrees := natDegree_mul Dne Qne
    rw [← hQ, natDegree_X_sub_C] at degrees
    omega
  have at_i : Q.eval (p i) = 0 := by
    rw [hQ] at double_root
    simpa [derivative_mul] using double_root
  have all : ∀ j, Q.eval (p j) = 0 := by
    intro j
    by_cases eq : j=i
    · simpa [eq] using at_i
    · have distinct : p j-p i ≠ 0 := sub_ne_zero.mpr (fun e => eq (hp e))
      have h := roots j
      rw [hQ, eval_mul, eval_sub, eval_X, eval_C] at h
      exact (mul_eq_zero.mp h).resolve_left distinct
  exact Qne (eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q hp all Qdegree)

lemma zero_of_divisibility_and_degree (S G : ℂ[X]) (a : ℂ)
    (hS : S ≠ 0) (hdeg : G.natDegree ≤ S.natDegree)
    (hdiv : S ∣ G) (hG : G.eval a = 0) (hSa : S.eval a ≠ 0) : G = 0 := by
  by_contra hGne
  obtain ⟨Q,hQ⟩ := hdiv
  have hQne : Q ≠ 0 := by
    intro h
    simp [h] at hQ
    exact hGne hQ
  have degrees := natDegree_mul hS hQne
  rw [← hQ] at degrees
  have Qdegree : Q.natDegree ≤ 0 := by omega
  have constant := eq_C_of_natDegree_le_zero Qdegree
  rw [hQ, constant, eval_mul, eval_C] at hG
  have coeff_zero : Q.coeff 0 = 0 := (mul_eq_zero.mp hG).resolve_left hSa
  apply hGne
  rw [hQ, constant, coeff_zero]
  simp

end U1ChartSeed

namespace U1OddPolynomial
open Polynomial

lemma zero_of_sub_eval (F : ℂ[X]) (s : ℂ) (h0 : F.coeff 0 = 0)
    (hF : F - C (F.eval s) = 0) : F = 0 := by
  have he := congrArg (fun P : ℂ[X] => P.coeff 0) hF
  have hv : F.eval s = 0 := by simpa [h0] using he
  simpa [hv] using hF

lemma normal_polynomial_zero (a : Nat) (ha : 1 ≤ a) (s c : ℂ) (hs : s ≠ 0)
    (F G : ℂ[X]) (hFdeg : F.natDegree ≤ a) (hGdeg : G.natDegree ≤ a - 1)
    (hF0 : F.coeff 0 = 0) (hG0 : G.coeff 0 = 0)
    (h : (X ^ a - C (s ^ a)) * (F - C (F.eval s)) +
      (X ^ (a + 1) - C (s ^ (a + 1))) * (G - C (G.eval s)) +
      C c * (X ^ a - C (s ^ a)) * (X ^ (a + 1) - C (s ^ (a + 1))) = 0) :
    c = 0 ∧ F = 0 ∧ G = 0 := by
  let A : ℂ[X] := X ^ a - C (s ^ a)
  let B : ℂ[X] := X ^ (a + 1) - C (s ^ (a + 1))
  let Fd := F - C (F.eval s)
  let Gd := G - C (G.eval s)
  have hAne : A ≠ 0 := X_pow_sub_C_ne_zero (by omega) _
  have hroot : A.eval s = 0 := by simp [A]
  obtain ⟨S, hAS⟩ := dvd_iff_isRoot.mpr hroot
  have hSne : S ≠ 0 := by intro he; simp [he] at hAS; exact hAne hAS
  have hSdeg : S.natDegree = a - 1 := by
    have hd := natDegree_mul (X_sub_C_ne_zero s) hSne
    rw [← hAS, natDegree_X_sub_C, show A.natDegree = a from natDegree_X_pow_sub_C] at hd
    omega
  have hSval : S.eval s = (a : ℂ) * s ^ (a - 1) := by
    have he := congrArg (fun P : ℂ[X] => P.derivative.eval s) hAS
    simpa only [A, derivative_sub, derivative_X_pow, derivative_C, derivative_mul,
      derivative_X, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C, map_zero,
      sub_self, zero_mul, mul_zero, sub_zero, one_mul, add_zero, zero_add] using he.symm
  have hSvalne : S.eval s ≠ 0 := by
    rw [hSval]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ hs)
  have hBidentity : B = X * A + C (s ^ a) * (X - C s) := by
    dsimp [A,B]
    simp only [pow_succ, map_mul]
    ring
  have hBS : B = (X - C s) * (X * S + C (s ^ a)) := by rw [hBidentity, hAS]; ring
  have hraw : A * (Fd + C c * B) + B * Gd = 0 := by
    dsimp [A,B,Fd,Gd]
    linear_combination h
  have hfactor : (X - C s) * (S * (Fd + C c * B) + (X * S + C (s ^ a)) * Gd) = 0 := by
    calc
      _ = A * (Fd + C c * B) + B * Gd := by rw [hAS, hBS]; ring
      _ = 0 := hraw
  have hsmall : S * (Fd + C c * B) + (X * S + C (s ^ a)) * Gd = 0 :=
    (mul_eq_zero.mp hfactor).resolve_left (X_sub_C_ne_zero s)
  have hdiv : S ∣ C (s ^ a) * Gd := by
    refine ⟨-(Fd + C c * B + X * Gd), ?_⟩
    linear_combination hsmall
  have hdivG : S ∣ Gd := by
    obtain ⟨Q,hQ⟩ := hdiv
    refine ⟨C ((s ^ a)⁻¹) * Q, ?_⟩
    calc
      Gd = C ((s ^ a)⁻¹) * (C (s ^ a) * Gd) := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (pow_ne_zero _ hs), map_one, one_mul]
      _ = S * (C ((s ^ a)⁻¹) * Q) := by rw [hQ]; ring
  have hGd : Gd = 0 := U1ChartSeed.zero_of_divisibility_and_degree S Gd s hSne
    (by simpa [Gd, natDegree_sub_C, hSdeg] using hGdeg) hdivG (by simp [Gd]) hSvalne
  have hG : G = 0 := zero_of_sub_eval G s hG0 hGd
  have hFbig : Fd + C c * B = 0 := by
    rw [hGd, mul_zero, add_zero] at hraw
    exact (mul_eq_zero.mp hraw).resolve_left hAne
  have hFc : F.coeff (a + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hc : c = 0 := by
    have he := congrArg (fun P : ℂ[X] => P.coeff (a + 1)) hFbig
    simp only [Fd, B, coeff_add, coeff_sub, coeff_C_mul, hFc, coeff_X_pow, coeff_C,
      coeff_zero] at he
    simpa using he
  have hFd : Fd = 0 := by simpa [hc] using hFbig
  exact ⟨hc, zero_of_sub_eval F s hF0 hFd, hG⟩

end U1OddPolynomial

-- Own component: OddFiniteV2.lean
namespace U1OddPolynomial
open Polynomial
open scoped BigOperators

lemma finite_normal_zero {I : Type*} [Fintype I] (a : Nat) (ha : 1 ≤ a)
    (hcard : Fintype.card I = 2 * a + 1) (p : I → ℂ) (hp : Function.Injective p)
    (i : I) (hs : p i ≠ 0) (c : ℂ) (F G : ℂ[X])
    (hFdeg : F.natDegree ≤ a) (hGdeg : G.natDegree ≤ a - 1)
    (hF0 : F.coeff 0 = 0) (hG0 : G.coeff 0 = 0)
    (hz : ∀ j, (p j ^ a - p i ^ a) * (F.eval (p j) - F.eval (p i)) +
      (p j ^ (a + 1) - p i ^ (a + 1)) * (G.eval (p j) - G.eval (p i)) +
      c * (p j ^ a - p i ^ a) * (p j ^ (a + 1) - p i ^ (a + 1)) = 0) :
    c = 0 ∧ F = 0 ∧ G = 0 := by
  let A : ℂ[X] := X ^ a - C (p i ^ a)
  let B : ℂ[X] := X ^ (a + 1) - C (p i ^ (a + 1))
  let Fd := F - C (F.eval (p i))
  let Gd := G - C (G.eval (p i))
  let H := A * Fd + B * Gd + C c * A * B
  have hA : A.natDegree ≤ a := le_of_eq natDegree_X_pow_sub_C
  have hB : B.natDegree ≤ a + 1 := le_of_eq natDegree_X_pow_sub_C
  have hFd : Fd.natDegree ≤ a := by simpa [Fd, natDegree_sub_C] using hFdeg
  have hGd : Gd.natDegree ≤ a - 1 := by simpa [Gd, natDegree_sub_C] using hGdeg
  have h1 : (A * Fd).natDegree ≤ 2 * a + 1 :=
    (natDegree_mul_le_of_le hA hFd).trans (by omega)
  have h2 : (B * Gd).natDegree ≤ 2 * a + 1 :=
    (natDegree_mul_le_of_le hB hGd).trans (by omega)
  have h3 : (C c * A * B).natDegree ≤ 2 * a + 1 := by
    have hcA : (C c * A).natDegree ≤ a := (natDegree_C_mul_le c A).trans hA
    exact (natDegree_mul_le_of_le hcA hB).trans (by omega)
  have hdeg : H.natDegree ≤ Fintype.card I := by
    rw [hcard]
    apply (natDegree_add_le _ _).trans
    apply max_le _ h3
    exact (natDegree_add_le _ _).trans (max_le h1 h2)
  have hroots (j : I) : H.eval (p j) = 0 := by
    simpa [H,A,B,Fd,Gd] using hz j
  have hderiv : H.derivative.eval (p i) = 0 := by simp [H,A,B,Fd,Gd,derivative_mul]
  have hH := U1ChartSeed.zero_of_roots_and_one_derivative p hp i H hdeg hroots hderiv
  exact normal_polynomial_zero a ha (p i) c hs F G hFdeg hGdeg hF0 hG0 hH

noncomputable def positivePoly {b : Nat} (f : Fin b → ℂ) : ℂ[X] :=
  ∑ j, C (f j) * X ^ (j.val + 1)

lemma positivePoly_degree {b : Nat} (f : Fin b → ℂ) : (positivePoly f).natDegree ≤ b := by
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact (natDegree_C_mul_X_pow_le _ _).trans (by have := j.isLt; omega)

lemma positivePoly_zero {b : Nat} (f : Fin b → ℂ) : (positivePoly f).coeff 0 = 0 := by
  simp [positivePoly, finsetSum_coeff, coeff_C_mul_X_pow]

lemma positivePoly_eval {b : Nat} (f : Fin b → ℂ) (s : ℂ) :
    (positivePoly f).eval s = ∑ j, f j * s ^ (j.val + 1) := by
  simp [positivePoly, eval_finsetSum]

lemma positivePoly_coeff {b : Nat} (f : Fin b → ℂ) (j : Fin b) :
    (positivePoly f).coeff (j.val + 1) = f j := by
  simp [positivePoly, finsetSum_coeff, coeff_C_mul_X_pow, ← Fin.ext_iff]

lemma positivePoly_injective_zero {b : Nat} (f : Fin b → ℂ) (hf : positivePoly f = 0) : f = 0 := by
  funext j
  have he := congrArg (fun P : ℂ[X] => P.coeff (j.val + 1)) hf
  simpa only [positivePoly_coeff, coeff_zero, Pi.zero_apply] using he

end U1OddPolynomial

-- Own component: OddSeedV2.lean
namespace U1OddSeed
open scoped BigOperators
open U1BorderNormal U1OddPolynomial
variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def Y (a : Nat) (p : I → ℂ) (i : I) : (Fin 2 ⊕ Fin (a - 1)) → ℂ :=
  Sum.elim (head (p i ^ a)) (fun j => p i ^ (j.val + 1))
noncomputable def Z (a : Nat) (p : I → ℂ) (i : I) : (Fin 2 ⊕ Fin a) → ℂ :=
  Sum.elim (head (p i ^ (a + 1))) (fun j => p i ^ (j.val + 1))

def emptyX : Fin 0 → I → ℂ := Fin.elim0
def emptyY (a : Nat) : Fin 0 → Fin (a - 1) → ℂ := Fin.elim0
def emptyZ (a : Nat) : Fin 0 → Fin a → ℂ := Fin.elim0

lemma good (a : Nat) (ha : 1 ≤ a) (hcard : Fintype.card I = 2 * a + 1)
    (p : I → ℂ) (hp : Function.Injective p) (hs : ∀ i, p i ≠ 0) :
    U1Border.Good emptyX (emptyY a) (emptyZ a) (Y a p) (Z a p) := by
  intro A hold hn
  funext i
  let c := A i (.inl 1) (.inl 1)
  let f : Fin a → ℂ := fun l => A i (.inl 1) (.inr l)
  let g : Fin (a - 1) → ℂ := fun j => A i (.inr j) (.inl 1)
  have hrec : A i = normalMatrix (p i ^ a) (p i ^ (a + 1))
      (fun j : Fin (a - 1) => p i ^ (j.val + 1))
      (fun l : Fin a => p i ^ (l.val + 1)) c f g := by
    apply reconstruction
    · exact hold i
    · intro j
      simpa [U1Border.fullX, U1Border.fullY, Y, Z, mul_ite] using hn.2.1 (.inr i) j
    · intro l
      simpa [U1Border.fullX, U1Border.fullY, Y, Z, mul_ite, mul_comm] using hn.2.2 (.inr i) l
  let F := positivePoly f
  let G := positivePoly g
  have hz (j : I) : (p j ^ a - p i ^ a) * (F.eval (p j) - F.eval (p i)) +
      (p j ^ (a + 1) - p i ^ (a + 1)) * (G.eval (p j) - G.eval (p i)) +
      c * (p j ^ a - p i ^ a) * (p j ^ (a + 1) - p i ^ (a + 1)) = 0 := by
    have he := hn.1 (.inr j) i
    change bilin (A i) (Y a p j) (Z a p j) = 0 at he
    rw [hrec, eval_normal] at he
    norm_num [Y,Z,head] at he
    have hfEval : (∑ l : Fin a, f l * (p j ^ (l.val + 1) - p i ^ (l.val + 1))) =
        F.eval (p j) - F.eval (p i) := by
      simp only [F, positivePoly_eval, mul_sub, Finset.sum_sub_distrib]
    have hgEval : (∑ l : Fin (a - 1), g l * (p j ^ (l.val + 1) - p i ^ (l.val + 1))) =
        G.eval (p j) - G.eval (p i) := by
      simp only [G, positivePoly_eval, mul_sub, Finset.sum_sub_distrib]
    rw [hfEval, hgEval] at he
    linear_combination he
  have hzero := finite_normal_zero a ha hcard p hp i (hs i) c F G
    (positivePoly_degree f) (positivePoly_degree g) (positivePoly_zero f) (positivePoly_zero g) hz
  have hf : f = 0 := positivePoly_injective_zero f hzero.2.1
  have hg : g = 0 := positivePoly_injective_zero g hzero.2.2
  rw [hrec, hzero.1, hf, hg]
  funext j l
  rcases j with j | j <;> rcases l with l | l <;> simp [normalMatrix]

end U1OddSeed

-- Own component: WingGrowV1.lean
namespace U1Wing
open scoped BigOperators
variable {K I J L E R U : Type*} [Field K]
variable [Fintype I] [Fintype J] [Fintype L] [Fintype E] [Fintype R] [Fintype U]
variable [DecidableEq I] [DecidableEq J] [DecidableEq L] [DecidableEq E]

def Good (s : I → K) (X : U → I → K) (V : U → E → K) : Prop :=
  ∀ C : I → Fin 2 → E → K,
    (∀ i e, C i 0 e + s i * C i 1 e = 0) →
    (∀ u j, ∑ i, ∑ e, C i j e * X u i * V u e = 0) → C = 0

def anchor (Y : I → (Fin 2 ⊕ J) → K) : I → (Fin 2 ⊕ (J ⊕ E)) → K :=
  fun i => Sum.elim (fun j => Y i (.inl j)) (Sum.elim (fun j => Y i (.inr j)) (fun _ => 0))

def data (y : R → J → K) (V : U → E → K) : (R ⊕ U) → (J ⊕ E) → K :=
  Sum.elim (fun r => Sum.elim (y r) (fun _ => 0)) (fun u => Sum.elim (fun _ => 0) (V u))

def embed : (Fin 2 ⊕ J) → (Fin 2 ⊕ (J ⊕ E)) := Sum.map id Sum.inl

lemma restrict_normal (x : R → I → K) (y : R → J → K) (z : R → L → K)
    (Y : I → (Fin 2 ⊕ J) → K) (Z : I → (Fin 2 ⊕ L) → K)
    (X : U → I → K) (V W : U → E → K)
    (A : I → (Fin 2 ⊕ (J ⊕ E)) → (Fin 2 ⊕ (L ⊕ E)) → K)
    (hn : U1Tangent.Normal (U1Border.fullX (Sum.elim x X))
      (U1Border.fullY (data y V) (anchor Y)) (U1Border.fullY (data z W) (anchor Z)) A) :
    U1Tangent.Normal (U1Border.fullX x) (U1Border.fullY y Y) (U1Border.fullY z Z)
      (fun i j l => A i (embed j) (embed l)) := by
  refine ⟨?_,?_,?_⟩
  · intro t i
    rcases t with t | t
    · simpa [U1Border.fullX, U1Border.fullY, U1Border.pad, data, anchor, embed,
        Fintype.sum_sum_type] using hn.1 (.inl (.inl t)) i
    · simpa [U1Border.fullX, U1Border.fullY, U1Border.pad, data, anchor, embed,
        Fintype.sum_sum_type] using hn.1 (.inr t) i
  · intro t j
    rcases t with t | t
    · simpa [U1Border.fullX, U1Border.fullY, U1Border.pad, data, anchor, embed,
        Fintype.sum_sum_type] using hn.2.1 (.inl (.inl t)) (embed j)
    · simpa [U1Border.fullX, U1Border.fullY, U1Border.pad, data, anchor, embed,
        Fintype.sum_sum_type] using hn.2.1 (.inr t) (embed j)
  · intro t l
    rcases t with t | t
    · simpa [U1Border.fullX, U1Border.fullY, U1Border.pad, data, anchor, embed,
        Fintype.sum_sum_type] using hn.2.2 (.inl (.inl t)) (embed l)
    · simpa [U1Border.fullX, U1Border.fullY, U1Border.pad, data, anchor, embed,
        Fintype.sum_sum_type] using hn.2.2 (.inr t) (embed l)

lemma grow (x : R → I → K) (y : R → J → K) (z : R → L → K)
    (Y : I → (Fin 2 ⊕ J) → K) (Z : I → (Fin 2 ⊕ L) → K)
    (s t : I → K) (hY0 : ∀ i, Y i (.inl 0) = 1) (hY1 : ∀ i, Y i (.inl 1) = s i)
    (hZ0 : ∀ i, Z i (.inl 0) = 1) (hZ1 : ∀ i, Z i (.inl 1) = t i)
    (X : U → I → K) (V W : U → E → K)
    (old : U1Border.Good x y z Y Z) (wy : Good s X W) (wz : Good t X V) :
    U1Border.Good (Sum.elim x X) (data y V) (data z W) (anchor Y) (anchor Z) := by
  intro A hold hn
  have hrest := old (fun i j l => A i (embed j) (embed l))
    (fun i j l => hold i (.inl j) (.inl l)) (restrict_normal x y z Y Z X V W A hn)
  have hbase (i : I) (j : Fin 2 ⊕ J) (l : Fin 2 ⊕ L) : A i (embed j) (embed l) = 0 :=
    congrFun (congrFun (congrFun hrest i) j) l
  let C : I → Fin 2 → E → K := fun i j e => A i (.inl j) (.inr (.inr e))
  let D : I → Fin 2 → E → K := fun i l e => A i (.inr (.inr e)) (.inl l)
  have hc0 : C = 0 := by
    apply wy C
    · intro i e
      have he := hn.2.2 (.inr i) (.inr (.inr e))
      simpa [U1Border.fullX, U1Border.fullY, anchor, C, hold, Fintype.sum_sum_type,
        Fin.sum_univ_two, mul_ite, hY0, hY1, mul_comm] using he
    · intro u j
      simpa [U1Border.fullX, U1Border.fullY, U1Border.pad, data, C, Fintype.sum_sum_type]
        using hn.2.1 (.inl (.inr u)) (.inl j)
  have hd0 : D = 0 := by
    apply wz D
    · intro i e
      have he := hn.2.1 (.inr i) (.inr (.inr e))
      simpa [U1Border.fullX, U1Border.fullY, anchor, D, hold, Fintype.sum_sum_type,
        Fin.sum_univ_two, mul_ite, hZ0, hZ1, mul_comm] using he
    · intro u l
      simpa [U1Border.fullX, U1Border.fullY, U1Border.pad, data, D, Fintype.sum_sum_type]
        using hn.2.2 (.inl (.inr u)) (.inl l)
  funext i j l
  rcases j with j | j | e <;> rcases l with l | l | f
  · exact hbase i (.inl j) (.inl l)
  · exact hbase i (.inl j) (.inr l)
  · exact congrFun (congrFun (congrFun hc0 i) j) f
  · exact hbase i (.inr j) (.inl l)
  · exact hold i (.inl j) (.inl l)
  · exact hold i (.inl j) (.inr f)
  · exact congrFun (congrFun (congrFun hd0 i) l) e
  · exact hold i (.inr e) (.inl l)
  · exact hold i (.inr e) (.inr f)

end U1Wing

-- Own component: CycleWingV3.lean

namespace U1CycleWing

variable {K : Type*} [Field K]

lemma two_evaluations (a b r s : K) (hab : a ≠ b) :
    ∃ u v : K, v - a * u = r ∧ v - b * u = s := by
  refine ⟨(r - s) / (b - a), r + a * ((r - s) / (b - a)), ?_, ?_⟩
  · ring
  · field_simp [sub_ne_zero.mpr hab.symm]
    <;> ring

lemma two_vectors (l m q0 q1 : K) (hlm : l ≠ m) :
    ∃ a b : K, a + b = q0 ∧ l * a + m * b = q1 := by
  refine ⟨(q1 - m * q0) / (l - m), q0 - (q1 - m * q0) / (l - m), ?_, ?_⟩
  · ring
  · field_simp [sub_ne_zero.mpr hlm]
    <;> ring

def vec (x : K) (j : Fin 2) : K := if j = 0 then 1 else x

/-- A cycle of two-coordinate regular-point directions fills the quotient wings. -/
lemma cycle_wing {I : Type*} (sigma : I ≃ I) (l y : I → K)
    (hl : ∀ i, l i ≠ l (sigma.symm i))
    (hy : ∀ i, y i ≠ y (sigma i)) (C : I → Fin 2 → Fin 2 → K) :
    ∃ U B : I → Fin 2 → K, ∀ i j k,
      C i j k = vec (y i) j * B i k +
        U i j * vec (l i) k + U (sigma.symm i) j * vec (l (sigma.symm i)) k := by
  classical
  have hdecomp : ∀ i, ∃ a b : K,
      a + b = C i 1 0 - y i * C i 0 0 ∧
      l i * a + l (sigma.symm i) * b = C i 1 1 - y i * C i 0 1 := by
    intro i
    exact two_vectors _ _ _ _ (hl i)
  choose a b ha hb using hdecomp
  have hinterp : ∀ i, ∃ u v : K,
      v - y i * u = a i ∧ v - y (sigma i) * u = b (sigma i) := by
    intro i
    exact two_evaluations _ _ _ _ (hy i)
  choose u v hu hv using hinterp
  let U : I → Fin 2 → K := fun i j => if j = 0 then u i else v i
  let B : I → Fin 2 → K := fun i k => C i 0 k -
    u i * vec (l i) k - u (sigma.symm i) * vec (l (sigma.symm i)) k
  refine ⟨U, B, ?_⟩
  intro i j k
  have hpred : v (sigma.symm i) - y i * u (sigma.symm i) = b i := by
    simpa only [sigma.apply_symm_apply] using hv (sigma.symm i)
  fin_cases j <;> fin_cases k
  · norm_num [vec, U, B]
    <;> ring
  · norm_num [vec, U, B]
    <;> ring
  · norm_num [vec, U, B]
    linear_combination -(ha i) - (hu i) - hpred
  · norm_num [vec, U, B]
    linear_combination -(hb i) - l i * (hu i) - l (sigma.symm i) * hpred

end U1CycleWing

-- Own component: CycleGoodV1.lean
namespace U1CycleWing
variable {K I : Type*} [Field K]

lemma normal_zero (sigma : I ≃ I) (l y : I → K)
    (hl : ∀ i, l i ≠ l (sigma.symm i)) (hy : ∀ i, y i ≠ y (sigma i))
    (A : I → Fin 2 → Fin 2 → K)
    (ho : ∀ i k, A i 0 k + y i * A i 1 k = 0)
    (he : ∀ t j, A t j 0 + l t * A t j 1 +
      A (sigma t) j 0 + l t * A (sigma t) j 1 = 0) : A = 0 := by
  have hq (i : I) : A i 1 0 + l i * A i 1 1 = 0 := by
    have hp : (y i - y (sigma i)) * (A i 1 0 + l i * A i 1 1) = 0 := by
      linear_combination ho i 0 + l i * ho i 1 + ho (sigma i) 0 + l i * ho (sigma i) 1 -
        he i 0 - y (sigma i) * he i 1
    exact (mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr (hy i))
  have hr (i : I) : A (sigma i) 1 0 + l i * A (sigma i) 1 1 = 0 := by
    linear_combination he i 1 - hq i
  funext i
  have hpred : A i 1 0 + l (sigma.symm i) * A i 1 1 = 0 := by
    simpa only [sigma.apply_symm_apply] using hr (sigma.symm i)
  have h11 : A i 1 1 = 0 := by
    have hp : (l i - l (sigma.symm i)) * A i 1 1 = 0 := by linear_combination hq i - hpred
    exact (mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr (hl i))
  have h10 : A i 1 0 = 0 := by linear_combination hq i - l i * h11
  have h00 : A i 0 0 = 0 := by linear_combination ho i 0 - y i * h10
  have h01 : A i 0 1 = 0 := by linear_combination ho i 1 - y i * h11
  funext j k
  fin_cases j <;> fin_cases k
  · exact h00
  · exact h01
  · exact h10
  · exact h11

variable [Fintype I] [DecidableEq I]
def cycleX (sigma : I ≃ I) (t i : I) : K :=
  (if i = t then 1 else 0) + (if i = sigma t then 1 else 0)

lemma cycle_good (sigma : I ≃ I) (l y : I → K)
    (hl : ∀ i, l i ≠ l (sigma.symm i)) (hy : ∀ i, y i ≠ y (sigma i)) :
    U1Wing.Good y (cycleX sigma) (fun t => vec (l t)) := by
  intro A ho he
  apply normal_zero sigma l y hl hy A ho
  intro t j
  have hh := he t j
  norm_num [cycleX, vec, Fin.sum_univ_two, mul_add, add_mul, mul_ite,
    Finset.sum_add_distrib] at hh
  linear_combination hh

end U1CycleWing

-- Own component: MatchingGoodV1.lean
namespace U1Matching
open scoped BigOperators
variable {K I U V : Type*} [Field K] [Fintype I] [Fintype U] [Fintype V] [DecidableEq I]

def X (pair : U → Fin 2 → I) (single : V → I) : (U ⊕ V) → I → K :=
  Sum.elim (fun u i => (if i = pair u 0 then 1 else 0) + (if i = pair u 1 then 1 else 0))
    (fun v i => if i = single v then 1 else 0)

lemma two_colours (s t a0 a1 b0 b1 : K) (hst : s ≠ t)
    (ha : a0 + s * a1 = 0) (hb : b0 + t * b1 = 0)
    (h0 : a0 + b0 = 0) (h1 : a1 + b1 = 0) : a0 = 0 ∧ a1 = 0 ∧ b0 = 0 ∧ b1 = 0 := by
  have hp : (s - t) * a1 = 0 := by linear_combination ha + hb - h0 - t * h1
  have ha1 : a1 = 0 := (mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hst)
  have ha0 : a0 = 0 := by linear_combination ha - s * ha1
  have hb1 : b1 = 0 := by linear_combination h1 - ha1
  have hb0 : b0 = 0 := by linear_combination h0 - ha0
  exact ⟨ha0,ha1,hb0,hb1⟩

lemma good (s : I → K) (pair : U → Fin 2 → I) (single : V → I)
    (hsep : ∀ u, s (pair u 0) ≠ s (pair u 1))
    (cover : ∀ i, (∃ u b, pair u b = i) ∨ (∃ v, single v = i)) :
    U1Wing.Good s (X pair single) (fun (_ : U ⊕ V) (_ : Fin 1) => (1 : K)) := by
  intro A ho hr
  have hp (u : U) (b : Fin 2) (j : Fin 2) : A (pair u b) j 0 = 0 := by
    have he (j : Fin 2) : A (pair u 0) j 0 + A (pair u 1) j 0 = 0 := by
      have hh := hr (.inl u) j
      simpa [X, Fin.sum_univ_one, mul_add, mul_ite, Finset.sum_add_distrib] using hh
    have h4 := two_colours _ _ _ _ _ _ (hsep u) (ho (pair u 0) 0) (ho (pair u 1) 0) (he 0) (he 1)
    fin_cases b <;> fin_cases j
    · exact h4.1
    · exact h4.2.1
    · exact h4.2.2.1
    · exact h4.2.2.2
  have hs (v : V) (j : Fin 2) : A (single v) j 0 = 0 := by
    have hh := hr (.inr v) j
    simpa [X, Fin.sum_univ_one, mul_ite] using hh
  funext i j e
  have he : e = 0 := Subsingleton.elim e 0
  subst e
  rcases cover i with ⟨u,b,hh⟩ | ⟨v,hh⟩
  · rw [← hh]; exact hp u b j
  · rw [← hh]; exact hs v j

end U1Matching

namespace U1CycleWing

lemma rotate_ne_self {n : Nat} (hn : 2 ≤ n) (i : Fin n) : finRotate n i ≠ i := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  intro he
  by_cases hi : i = Fin.last k
  · subst i
    have hv := congrArg Fin.val he
    rw [finRotate_last] at hv
    simp only [Fin.val_zero, Fin.val_last] at hv
    omega
  · have hv := congrArg Fin.val he
    rw [coe_finRotate_of_ne_last hi] at hv
    omega

lemma two_exists {I : Type*} [Fintype I] [DecidableEq I]
    (hn : 2 ≤ Fintype.card I) (s t : I → ℂ) (hs : Function.Injective s) (ht : Function.Injective t) :
    ∃ X : I → I → ℂ, ∃ V : I → Fin 2 → ℂ, U1Wing.Good s X V ∧ U1Wing.Good t X V := by
  let e := Fintype.equivFin I
  let sigma : I ≃ I := e.trans ((finRotate (Fintype.card I)).trans e.symm)
  let l : I → ℂ := fun i => ((e i).val : ℂ)
  have hsig (i : I) : sigma i ≠ i := by
    intro he
    have hh := congrArg e he
    have hbad : finRotate (Fintype.card I) (e i) = e i := by simpa [sigma] using hh
    exact rotate_ne_self hn (e i) hbad
  have hl (i : I) : l i ≠ l (sigma.symm i) := by
    intro he
    have hv : (e i).val = (e (sigma.symm i)).val := Nat.cast_injective he
    have hi : i = sigma.symm i := e.injective (Fin.ext hv)
    have hfix : sigma i = i := by simpa only [sigma.apply_symm_apply] using congrArg sigma hi
    exact hsig i hfix
  have hy (i : I) : s i ≠ s (sigma i) := fun he => hsig i (hs he).symm
  have hz (i : I) : t i ≠ t (sigma i) := fun he => hsig i (ht he).symm
  exact ⟨cycleX sigma, (fun i => vec (l i)), cycle_good sigma l s hl hy, cycle_good sigma l t hl hz⟩

end U1CycleWing

-- Own component: TransportPaddingV1.lean
namespace U1Tangent
open scoped BigOperators
variable {K I J L R I' J' L' R' : Type*} [CommSemiring K]
variable [Fintype R] [Fintype R']

lemma transport (eI : I' ≃ I) (eJ : J' ≃ J) (eL : L' ≃ L) (eR : R' ≃ R)
    (x : R → I → K) (y : R → J → K) (z : R → L → K) (hs : Spans x y z) :
    Spans (fun r i => x (eR r) (eI i)) (fun r j => y (eR r) (eJ j))
      (fun r l => z (eR r) (eL l)) := by
  intro T
  obtain ⟨u,v,w,hh⟩ := hs (fun i j l => T (eI.symm i) (eJ.symm j) (eL.symm l))
  refine ⟨fun r i => u (eR r) (eI i), fun r j => v (eR r) (eJ j), fun r l => w (eR r) (eL l), ?_⟩
  intro i j l
  have he := hh (eI i) (eJ j) (eL l)
  have hsum := eR.sum_comp (fun r : R => u r (eI i) * (y r (eJ j) * z r (eL l)) +
    x r (eI i) * (v r (eJ j) * z r (eL l)) + x r (eI i) * (y r (eJ j) * w r (eL l)))
  rw [← hsum] at he
  simpa only [eI.symm_apply_apply, eJ.symm_apply_apply, eL.symm_apply_apply] using he

end U1Tangent

namespace U1Border
variable {K I J L R S : Type*} [Field K]
variable [Fintype I] [Fintype J] [Fintype L] [Fintype R] [Fintype S]
variable [DecidableEq I] [DecidableEq J] [DecidableEq L]

lemma pad_points (x : R → I → K) (y : R → J → K) (z : R → L → K)
    (Y : I → (Fin 2 ⊕ J) → K) (Z : I → (Fin 2 ⊕ L) → K) (hb : Good x y z Y Z) :
    Good (Sum.elim x (fun (_ : S) _ => 0))
      (Sum.elim y (fun (_ : S) _ => 0)) (Sum.elim z (fun (_ : S) _ => 0)) Y Z := by
  intro A hold hn
  apply hb A hold
  refine ⟨?_,?_,?_⟩
  · intro t i
    rcases t with t | t
    · simpa [fullX, fullY] using hn.1 (.inl (.inl t)) i
    · simpa [fullX, fullY] using hn.1 (.inr t) i
  · intro t j
    rcases t with t | t
    · simpa [fullX, fullY] using hn.2.1 (.inl (.inl t)) j
    · simpa [fullX, fullY] using hn.2.1 (.inr t) j
  · intro t l
    rcases t with t | t
    · simpa [fullX, fullY] using hn.2.2 (.inl (.inl t)) l
    · simpa [fullX, fullY] using hn.2.2 (.inr t) l

end U1Border

-- Own component: DataGenericV2.lean
namespace U1Configuration

structure Data (I J L R : Type) [Fintype I] [Fintype J] [Fintype L] [Fintype R]
    [DecidableEq I] [DecidableEq J] [DecidableEq L] where
  x : R → I → ℂ
  y : R → J → ℂ
  z : R → L → ℂ
  Y : I → (Fin 2 ⊕ J) → ℂ
  Z : I → (Fin 2 ⊕ L) → ℂ
  s : I → ℂ
  t : I → ℂ
  good : U1Border.Good x y z Y Z
  hY0 : ∀ i, Y i (.inl 0) = 1
  hY1 : ∀ i, Y i (.inl 1) = s i
  hZ0 : ∀ i, Z i (.inl 0) = 1
  hZ1 : ∀ i, Z i (.inl 1) = t i
  hs : Function.Injective s
  ht : Function.Injective t

namespace Data
variable {I J L R U V S : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype R]
variable [DecidableEq I] [DecidableEq J] [DecidableEq L]

lemma two (B : Data I J L R) (hn : 2 ≤ Fintype.card I) :
    Nonempty (Data I (J ⊕ Fin 2) (L ⊕ Fin 2) (R ⊕ I)) := by
  obtain ⟨X,W,hS,hT⟩ := U1CycleWing.two_exists hn B.s B.t B.hs B.ht
  exact ⟨{
    x := Sum.elim B.x X
    y := U1Wing.data B.y W
    z := U1Wing.data B.z W
    Y := U1Wing.anchor B.Y
    Z := U1Wing.anchor B.Z
    s := B.s
    t := B.t
    good := U1Wing.grow B.x B.y B.z B.Y B.Z B.s B.t B.hY0 B.hY1 B.hZ0 B.hZ1 X W W B.good hS hT
    hY0 := B.hY0
    hY1 := B.hY1
    hZ0 := B.hZ0
    hZ1 := B.hZ1
    hs := B.hs
    ht := B.ht }⟩

variable [Fintype U] [Fintype V]
noncomputable def one (B : Data I J L R) (pair : U → Fin 2 → I) (single : V → I)
    (hpair : ∀ u, pair u 0 ≠ pair u 1)
    (cover : ∀ i, (∃ u b, pair u b = i) ∨ (∃ v, single v = i)) :
    Data I (J ⊕ Fin 1) (L ⊕ Fin 1) (R ⊕ (U ⊕ V)) where
  x := Sum.elim B.x (U1Matching.X pair single)
  y := U1Wing.data B.y (fun _ _ => 1)
  z := U1Wing.data B.z (fun _ _ => 1)
  Y := U1Wing.anchor B.Y
  Z := U1Wing.anchor B.Z
  s := B.s
  t := B.t
  good := U1Wing.grow B.x B.y B.z B.Y B.Z B.s B.t B.hY0 B.hY1 B.hZ0 B.hZ1
    (U1Matching.X pair single) (fun _ _ => 1) (fun _ _ => 1) B.good
    (U1Matching.good B.s pair single (fun u he => hpair u (B.hs he)) cover)
    (U1Matching.good B.t pair single (fun u he => hpair u (B.ht he)) cover)
  hY0 := B.hY0
  hY1 := B.hY1
  hZ0 := B.hZ0
  hZ1 := B.hZ1
  hs := B.hs
  ht := B.ht

variable [Fintype S]
def pad (B : Data I J L R) : Data I J L (R ⊕ S) where
  x := Sum.elim B.x (fun _ _ => 0)
  y := Sum.elim B.y (fun _ _ => 0)
  z := Sum.elim B.z (fun _ _ => 0)
  Y := B.Y
  Z := B.Z
  s := B.s
  t := B.t
  good := U1Border.pad_points B.x B.y B.z B.Y B.Z B.good
  hY0 := B.hY0
  hY1 := B.hY1
  hZ0 := B.hZ0
  hZ1 := B.hZ1
  hs := B.hs
  ht := B.ht

end Data

structure Bundle where
  I : Type
  J : Type
  L : Type
  R : Type
  fi : Fintype I
  fj : Fintype J
  fl : Fintype L
  fr : Fintype R
  di : DecidableEq I
  dj : DecidableEq J
  dl : DecidableEq L
  model : letI := fi; letI := fj; letI := fl; letI := fr;
    letI := di; letI := dj; letI := dl; Data I J L R

variable {I J L R : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype R]
variable [DecidableEq I] [DecidableEq J] [DecidableEq L]
def wrap (B : Data I J L R) : Bundle where
  I := I
  J := J
  L := L
  R := R
  fi := inferInstance
  fj := inferInstance
  fl := inferInstance
  fr := inferInstance
  di := inferInstance
  dj := inferInstance
  dl := inferInstance
  model := B

namespace Bundle
lemma two (B : Bundle) (hn : 2 ≤ Nat.card B.I) :
    ∃ C : Bundle, Nat.card C.I = Nat.card B.I ∧ Nat.card C.J = Nat.card B.J + 2 ∧
      Nat.card C.L = Nat.card B.L + 2 ∧ Nat.card C.R = Nat.card B.R + Nat.card B.I := by
  letI := B.fi
  letI := B.fj
  letI := B.fl
  letI := B.fr
  letI := B.di
  letI := B.dj
  letI := B.dl
  obtain ⟨C⟩ := B.model.two (by simpa only [Nat.card_eq_fintype_card] using hn)
  refine ⟨wrap C, ?_, ?_, ?_, ?_⟩ <;> simp [wrap, Nat.card_eq_fintype_card]

lemma iterate_two (B : Bundle) (hn : 2 ≤ Nat.card B.I) (k : Nat) :
    ∃ C : Bundle, Nat.card C.I = Nat.card B.I ∧ Nat.card C.J = Nat.card B.J + 2 * k ∧
      Nat.card C.L = Nat.card B.L + 2 * k ∧ Nat.card C.R = Nat.card B.R + Nat.card B.I * k := by
  induction k with
  | zero => exact ⟨B, by simp⟩
  | succ k ih =>
    obtain ⟨C,hI,hJ,hL,hR⟩ := ih
    obtain ⟨D,gI,gJ,gL,gR⟩ := C.two (by omega)
    refine ⟨D, by omega, by omega, by omega, ?_⟩
    rw [gR,hR,hI,Nat.mul_succ]
    omega

end Bundle
end U1Configuration

-- Own component: PolynomialMapsV2.lean
namespace U1Tangent
variable {K S I J L R : Type*} [CommSemiring K] [CommSemiring S]
variable [DecidableEq I] [DecidableEq J] [DecidableEq L]

lemma map_matrix (f : K →+* S) (x : R → I → K) (y : R → J → K) (z : R → L → K) :
    (matrix x y z).map f = matrix (fun t i => f (x t i))
      (fun t j => f (y t j)) (fun t l => f (z t l)) := by
  ext row col
  rcases col with ⟨t,i | j | l⟩
  · by_cases h : i = row.1 <;> simp [matrix, Matrix.map_apply, h]
  · by_cases h : j = row.2.1 <;> simp [matrix, Matrix.map_apply, h]
  · by_cases h : l = row.2.2 <;> simp [matrix, Matrix.map_apply, h]

end U1Tangent
namespace U1Border
variable {K S I J L R : Type*} [CommSemiring K] [CommSemiring S]
variable [DecidableEq I] [DecidableEq J] [DecidableEq L]

lemma map_fullX (f : K →+* S) (x : R → I → K) :
    (fun t i => f (fullX x t i)) = fullX (fun t i => f (x t i)) := by
  funext t i
  rcases t with t | t
  · rfl
  · by_cases h : t = i <;> simp [fullX, h]

lemma map_fullY (f : K →+* S) (y : R → J → K) (Y : I → (Fin 2 ⊕ J) → K) :
    (fun t j => f (fullY y Y t j)) =
      fullY (fun t j => f (y t j)) (fun t j => f (Y t j)) := by
  funext t j
  rcases t with t | t
  · rcases j with j | j <;> simp [fullY, pad]
  · rfl

lemma map_augmented (f : K →+* S) (x : R → I → K) (y : R → J → K) (z : R → L → K)
    (Y : I → (Fin 2 ⊕ J) → K) (Z : I → (Fin 2 ⊕ L) → K) :
    (augmented x y z Y Z).map f =
      augmented (fun t i => f (x t i)) (fun t j => f (y t j)) (fun t l => f (z t l))
        (fun i j => f (Y i j)) (fun i l => f (Z i l)) := by
  have ht := U1Tangent.map_matrix f (fullX x) (fullY y Y) (fullY z Z)
  rw [map_fullX, map_fullY, map_fullY] at ht
  ext row col
  rcases col with q | q
  · exact congrFun (congrFun ht row) q
  · by_cases h : row = (q.1,Sum.inr q.2.1,Sum.inr q.2.2) <;>
      simp [augmented, Matrix.map_apply, h]

end U1Border

-- Own component: RankOpenV1.lean

/- The polynomial-minor intersection method is the same ingredient used by
   @mattdorman in merged PR #14831; this generic interface is written here
   for the new border construction, not as a proof of the target. -/
namespace U1RankOpen
open MvPolynomial
variable {K A B C D V : Type*} [Field K] [Infinite K]
variable [Fintype A] [Fintype B] [Fintype C] [Fintype D]

lemma certificate (M : Matrix A B (MvPolynomial V K)) (p0 : V → K)
    (h0 : Function.Surjective (M.map (eval p0)).mulVec) :
    ∃ F : MvPolynomial V K, F ≠ 0 ∧ ∀ p : V → K,
      eval p F ≠ 0 → Function.Surjective (M.map (eval p)).mulVec := by
  classical
  obtain ⟨B, hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp h0
  let Q := M * B.map (MvPolynomial.C : K →+* MvPolynomial V K)
  have heval (p : V → K) : eval p Q.det = (M.map (eval p) * B).det := by
    have hconst : (B.map (MvPolynomial.C : K →+* MvPolynomial V K)).map (eval p) = B := by
      ext i j
      simp [Matrix.map_apply]
    rw [RingHom.map_det, RingHom.mapMatrix_apply, show Q = _ from rfl, Matrix.map_mul, hconst]
  have hne : Q.det ≠ 0 := by
    intro he
    have h1 : eval p0 Q.det = 1 := by rw [heval, hB, Matrix.det_one]
    simpa [he] using h1
  refine ⟨Q.det, hne, ?_⟩
  intro p hp
  have hs : Function.Surjective (M.map (eval p) * B).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (by rwa [heval] at hp)))
  intro t
  obtain ⟨u, hu⟩ := hs t
  exact ⟨B.mulVec u, (Matrix.mulVec_mulVec ..).trans hu⟩

lemma common_surjectivity (M : Matrix A B (MvPolynomial V K))
    (N : Matrix C D (MvPolynomial V K)) (p0 q0 : V → K)
    (hM : Function.Surjective (M.map (eval p0)).mulVec)
    (hN : Function.Surjective (N.map (eval q0)).mulVec) :
    ∃ p : V → K, Function.Surjective (M.map (eval p)).mulVec ∧
      Function.Surjective (N.map (eval p)).mulVec := by
  obtain ⟨F,hF,hMF⟩ := certificate M p0 hM
  obtain ⟨G,hG,hNG⟩ := certificate N q0 hN
  have hex : ∃ p : V → K, eval p (F * G) ≠ 0 := by
    by_contra! hh
    apply mul_ne_zero hF hG
    apply MvPolynomial.funext
    intro p
    simpa only [map_zero] using hh p
  obtain ⟨p,hp⟩ := hex
  rw [map_mul] at hp
  exact ⟨p,hMF p (mul_ne_zero_iff.mp hp).1,hNG p (mul_ne_zero_iff.mp hp).2⟩

end U1RankOpen

-- Own component: CompatibleWitnessV1.lean
namespace U1Border
open MvPolynomial
variable {K I J L R : Type*} [Field K] [Infinite K]
variable [Fintype I] [Fintype J] [Fintype L] [Fintype R]
variable [DecidableEq I] [DecidableEq J] [DecidableEq L]

lemma compatible_witness (x1 x0 : R → I → K) (y1 y0 : R → J → K) (z1 z0 : R → L → K)
    (Y : I → (Fin 2 ⊕ J) → K) (Z : I → (Fin 2 ⊕ L) → K)
    (h1 : U1Tangent.Spans x1 y1 z1) (h0 : Good x0 y0 z0 Y Z) :
    ∃ x : R → I → K, ∃ y : R → J → K, ∃ z : R → L → K,
      U1Tangent.Spans (fullX x) (fullY y Y) (fullY z Z) := by
  classical
  let V := R × (I ⊕ (J ⊕ L))
  let px : R → I → MvPolynomial V K := fun t i => X (t,.inl i)
  let py : R → J → MvPolynomial V K := fun t j => X (t,.inr (.inl j))
  let pz : R → L → MvPolynomial V K := fun t l => X (t,.inr (.inr l))
  let M := U1Tangent.matrix px py pz
  let N := augmented px py pz (fun i j => C (Y i j)) (fun i l => C (Z i l))
  let encode (x : R → I → K) (y : R → J → K) (z : R → L → K) : V → K :=
    fun q => q.2.elim (x q.1) (Sum.elim (y q.1) (z q.1))
  have hM (p : V → K) : M.map (eval p) = U1Tangent.matrix
      (fun t i => p (t,.inl i)) (fun t j => p (t,.inr (.inl j)))
      (fun t l => p (t,.inr (.inr l))) := by
    simpa [M, px, py, pz] using U1Tangent.map_matrix (eval p) px py pz
  have hN (p : V → K) : N.map (eval p) = augmented
      (fun t i => p (t,.inl i)) (fun t j => p (t,.inr (.inl j)))
      (fun t l => p (t,.inr (.inr l))) Y Z := by
    simpa [N, px, py, pz] using U1Border.map_augmented (eval p) px py pz
      (fun i j => C (Y i j)) (fun i l => C (Z i l))
  have hm0 : Function.Surjective (M.map (eval (encode x1 y1 z1))).mulVec := by
    rw [hM]
    simpa only [encode, Sum.elim_inl, Sum.elim_inr] using
      (U1Tangent.spans_iff_surjective x1 y1 z1).mp h1
  have hn0 : Function.Surjective (N.map (eval (encode x0 y0 z0))).mulVec := by
    rw [hN]
    simpa only [encode, Sum.elim_inl, Sum.elim_inr] using
      (good_iff_augmented x0 y0 z0 Y Z).mp h0
  obtain ⟨p, hpM, hpN⟩ := U1RankOpen.common_surjectivity M N
    (encode x1 y1 z1) (encode x0 y0 z0) hm0 hn0
  rw [hM] at hpM
  rw [hN] at hpN
  exact ⟨_,_,_, glue_same_data _ _ _ Y Z
    ((U1Tangent.spans_iff_surjective _ _ _).mpr hpM)
    ((good_iff_augmented _ _ _ Y Z).mpr hpN)⟩

end U1Border
namespace U1Configuration

lemma nat_power_injective {I : Type} (q : I → Nat) (hq : Function.Injective q)
    (a : Nat) (ha : a ≠ 0) : Function.Injective (fun i => (q i : ℂ) ^ a) := by
  intro i j he
  apply hq
  apply Nat.pow_left_injective ha
  apply Nat.cast_injective (R := ℂ)
  simpa only [Nat.cast_pow] using he

noncomputable def evenData (h : Nat) (hh : 4 ≤ h) :
    Data (Fin h × Fin 2) (U1EvenSeed.OldY h hh) (Fin h) (U1EvenSeed.Points h) where
  x := U1EvenSeed.x h hh
  y := U1EvenSeed.y h hh
  z := U1EvenSeed.z h hh
  Y := U1PairModel.Y (U1PairIndices.last h hh) U1PairIndices.value
  Z := U1PairModel.Z U1PairIndices.value
  s := U1PairIndices.value
  t := fun i => (U1PairIndices.value i) ^ 2
  good := U1EvenSeed.good hh
  hY0 := by intro i; norm_num [U1PairModel.Y, U1PairNormals.anchorY, U1BorderNormal.head]
  hY1 := by intro i; norm_num [U1PairModel.Y, U1PairNormals.anchorY, U1BorderNormal.head]
  hZ0 := by intro i; norm_num [U1PairModel.Z, U1PairNormals.anchorZ, U1BorderNormal.head]
  hZ1 := by intro i; norm_num [U1PairModel.Z, U1PairNormals.anchorZ, U1BorderNormal.head]
  hs := U1PairIndices.value_injective h
  ht := by
    let q : Fin h × Fin 2 → Nat := fun i => 2 * i.1.val + i.2.val + 1
    have hq : Function.Injective q := by
      intro i j he
      apply U1PairIndices.value_injective (K := ℂ) h
      exact congrArg (fun n : Nat => (n : ℂ)) he
    exact nat_power_injective q hq 2 (by decide)

noncomputable def oddData {I : Type} [Fintype I] [DecidableEq I]
    (a : Nat) (ha : 1 ≤ a) (hcard : Fintype.card I = 2 * a + 1) :
    Data I (Fin (a - 1)) (Fin a) (Fin 0) := by
  let q : I → Nat := fun i => (Fintype.equivFin I i).val + 1
  let p : I → ℂ := fun i => (q i : ℂ)
  have hq : Function.Injective q := by
    intro i j he
    apply (Fintype.equivFin I).injective
    apply Fin.ext
    dsimp [q] at he
    omega
  have hp : Function.Injective p := by intro i j he; exact hq (Nat.cast_injective he)
  have hs (i : I) : p i ≠ 0 := Nat.cast_ne_zero.mpr (by dsimp [q]; omega)
  exact {
    x := U1OddSeed.emptyX
    y := U1OddSeed.emptyY a
    z := U1OddSeed.emptyZ a
    Y := U1OddSeed.Y a p
    Z := U1OddSeed.Z a p
    s := fun i => p i ^ a
    t := fun i => p i ^ (a + 1)
    good := U1OddSeed.good a ha hcard p hp hs
    hY0 := by intro i; norm_num [U1OddSeed.Y, U1BorderNormal.head]
    hY1 := by intro i; norm_num [U1OddSeed.Y, U1BorderNormal.head]
    hZ0 := by intro i; norm_num [U1OddSeed.Z, U1BorderNormal.head]
    hZ1 := by intro i; norm_num [U1OddSeed.Z, U1BorderNormal.head]
    hs := nat_power_injective q hq a (by omega)
    ht := nat_power_injective q hq (a + 1) (by omega) }

def Fits (B : Bundle) (n m r : Nat) : Prop :=
  Nat.card B.I = n ∧ Nat.card B.J = m ∧ Nat.card B.L = m + 1 ∧ Nat.card B.R = r

lemma even_seeds (h : Nat) (hh : 4 ≤ h) :
    ∃ B C : Bundle, Fits B (2 * h) (h - 1) ((h + 1) / 2) ∧
      Fits C (2 * h) h ((h + 1) / 2 + h) := by
  classical
  let B := evenData h hh
  let pair : Fin h → Fin 2 → (Fin h × Fin 2) := fun u b => (u,b)
  let single : Fin 0 → (Fin h × Fin 2) := Fin.elim0
  have hpair (u : Fin h) : pair u 0 ≠ pair u 1 := by
    intro he
    exact Fin.zero_ne_one (congrArg Prod.snd he)
  have cover (i : Fin h × Fin 2) : (∃ u b, pair u b = i) ∨ (∃ v, single v = i) :=
    Or.inl ⟨i.1,i.2,rfl⟩
  let C := B.one pair single hpair cover
  have hJ : Fintype.card (U1EvenSeed.OldY h hh) = h - 1 := by
    unfold U1EvenSeed.OldY
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
  have hR : Fintype.card (U1EvenSeed.Points h) = (h + 1) / 2 := by
    simp only [U1EvenSeed.Points, Fintype.card_sum, Fintype.card_fin]
    omega
  refine ⟨wrap B, wrap C, ?_, ?_⟩
  · simp only [Fits, wrap, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, hJ, hR]
    exact ⟨by omega, trivial, by omega, trivial⟩
  · simp only [Fits, wrap, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_sum, hJ, hR]
    exact ⟨by omega, by omega, trivial, by omega⟩

lemma odd_seeds (a : Nat) (ha : 3 ≤ a) :
    ∃ B C : Bundle, Fits B (2 * a + 1) (a - 1) 0 ∧ Fits C (2 * a + 1) a (a + 1) := by
  classical
  let I := (Fin a × Fin 2) ⊕ Fin 1
  have hcard : Fintype.card I = 2 * a + 1 := by simp [I, Nat.mul_comm]
  let B := oddData a (by omega) hcard
  let pair : Fin a → Fin 2 → I := fun u b => .inl (u,b)
  let single : Fin 1 → I := Sum.inr
  have hpair (u : Fin a) : pair u 0 ≠ pair u 1 := by
    intro he
    exact Fin.zero_ne_one (congrArg Prod.snd (Sum.inl_injective he))
  have cover (i : I) : (∃ u b, pair u b = i) ∨ (∃ v, single v = i) := by
    rcases i with i | v
    · exact Or.inl ⟨i.1,i.2,rfl⟩
    · exact Or.inr ⟨v,rfl⟩
  let C := B.one pair single hpair cover
  refine ⟨wrap B, wrap C, ?_, ?_⟩
  · simp only [Fits, wrap, Nat.card_eq_fintype_card, hcard, Fintype.card_fin]
    exact ⟨trivial, trivial, by omega, trivial⟩
  · simp only [Fits, wrap, Nat.card_eq_fintype_card, hcard, Fintype.card_fin, Fintype.card_sum]
    exact ⟨trivial, by omega, trivial, by omega⟩

end U1Configuration

namespace U1Configuration

lemma exists_of_capacity (n m r : Nat) (hn : 7 ≤ n) (hm : n ≤ m)
    (hcap : n * (2 * m + 3 - n) ≤ 4 * r) :
    ∃ B : Bundle, Nat.card B.I = n ∧ Nat.card B.J = m ∧ Nat.card B.L = m + 1 ∧ Nat.card B.R ≤ r := by
  by_cases heven : n % 2 = 0
  · let h := n / 2
    have hh : 4 ≤ h := by dsimp [h]; omega
    have hnval : n = 2 * h := by dsimp [h]; omega
    obtain ⟨B0,B1,b0,b1⟩ := even_seeds h hh
    rcases b0 with ⟨bI,bJ,bL,bR⟩
    rcases b1 with ⟨cI,cJ,cL,cR⟩
    let k := (m - (h - 1)) / 2
    have hfloor : 2 * ((h + 1) / 2) ≤ h + 1 := Nat.mul_div_le (h + 1) 2
    by_cases hp : (m - (h - 1)) % 2 = 0
    · have hmval : m = (h - 1) + 2 * k := by dsimp [k]; omega
      have hlin : 2 * m + 3 - n = 4 * k + 1 := by omega
      obtain ⟨B,hI,hJ,hL,hR⟩ := B0.iterate_two (by omega) k
      refine ⟨B, by omega, by omega, by omega, ?_⟩
      rw [bR,bI] at hR
      have hbound : 4 * Nat.card B.R ≤ n * (2 * m + 3 - n) + 2 := by
        rw [hlin,hnval]
        nlinarith only [hR,hfloor]
      omega
    · have hmval : m = h + 2 * k := by dsimp [k]; omega
      have hlin : 2 * m + 3 - n = 4 * k + 3 := by omega
      obtain ⟨B,hI,hJ,hL,hR⟩ := B1.iterate_two (by omega) k
      refine ⟨B, by omega, by omega, by omega, ?_⟩
      rw [cR,cI] at hR
      have hbound : 4 * Nat.card B.R ≤ n * (2 * m + 3 - n) + 2 := by
        rw [hlin,hnval]
        nlinarith only [hR,hfloor]
      omega
  · let a := n / 2
    have ha : 3 ≤ a := by dsimp [a]; omega
    have hnval : n = 2 * a + 1 := by dsimp [a]; omega
    obtain ⟨B0,B1,b0,b1⟩ := odd_seeds a ha
    rcases b0 with ⟨bI,bJ,bL,bR⟩
    rcases b1 with ⟨cI,cJ,cL,cR⟩
    let k := (m - (a - 1)) / 2
    by_cases hp : (m - (a - 1)) % 2 = 0
    · have hmval : m = (a - 1) + 2 * k := by dsimp [k]; omega
      have hlin : 2 * m + 3 - n = 4 * k := by omega
      obtain ⟨B,hI,hJ,hL,hR⟩ := B0.iterate_two (by omega) k
      refine ⟨B, by omega, by omega, by omega, ?_⟩
      rw [bR,bI] at hR
      have hbound : 4 * Nat.card B.R ≤ n * (2 * m + 3 - n) + 2 := by
        rw [hlin,hnval]
        nlinarith only [hR]
      omega
    · have hmval : m = a + 2 * k := by dsimp [k]; omega
      have hlin : 2 * m + 3 - n = 4 * k + 2 := by omega
      obtain ⟨B,hI,hJ,hL,hR⟩ := B1.iterate_two (by omega) k
      refine ⟨B, by omega, by omega, by omega, ?_⟩
      rw [cR,cI] at hR
      have hbound : 4 * Nat.card B.R ≤ n * (2 * m + 3 - n) + 2 := by
        rw [hlin,hnval]
        nlinarith only [hR]
      omega

end U1Configuration

namespace U1Configuration

lemma tangent_growth (n m r : Nat) (hn : 7 ≤ n) (hm : n ≤ m)
    (hcap : n * (2 * m + 3 - n) ≤ 4 * r)
    (old : ∃ x : Fin r → Fin n → ℂ, ∃ y : Fin r → Fin m → ℂ, ∃ z : Fin r → Fin (m + 1) → ℂ,
      U1Tangent.Spans x y z) :
    ∃ x : Fin (r + n) → Fin n → ℂ, ∃ y : Fin (r + n) → Fin (m + 2) → ℂ,
      ∃ z : Fin (r + n) → Fin (m + 3) → ℂ, U1Tangent.Spans x y z := by
  classical
  letI : Infinite ℂ := Infinite.of_injective (fun n : Nat => (n : ℂ)) Nat.cast_injective
  obtain ⟨B,hI,hJ,hL,hR⟩ := exists_of_capacity n m r hn hm hcap
  letI := B.fi
  letI := B.fj
  letI := B.fl
  letI := B.fr
  letI := B.di
  letI := B.dj
  letI := B.dl
  have hi : Fintype.card B.I = n := by simpa only [Nat.card_eq_fintype_card] using hI
  have hj : Fintype.card B.J = m := by simpa only [Nat.card_eq_fintype_card] using hJ
  have hl : Fintype.card B.L = m + 1 := by simpa only [Nat.card_eq_fintype_card] using hL
  have hr : Fintype.card B.R ≤ r := by simpa only [Nat.card_eq_fintype_card] using hR
  let S := B.R ⊕ Fin (r - Fintype.card B.R)
  have hS : Fintype.card S = r := by
    simp only [S,Fintype.card_sum,Fintype.card_fin]
    omega
  let C : Data B.I B.J B.L S := B.model.pad
  let ei : B.I ≃ Fin n := Fintype.equivOfCardEq (by simpa using hi)
  let ej : B.J ≃ Fin m := Fintype.equivOfCardEq (by simpa using hj)
  let el : B.L ≃ Fin (m + 1) := Fintype.equivOfCardEq (by simpa using hl)
  let er : S ≃ Fin r := Fintype.equivOfCardEq (by simpa using hS)
  obtain ⟨x0,y0,z0,hold⟩ := old
  have holdC := U1Tangent.transport ei ej el er x0 y0 z0 hold
  obtain ⟨x,y,z,hnew⟩ := U1Border.compatible_witness
    (fun t i => x0 (er t) (ei i)) C.x (fun t j => y0 (er t) (ej j)) C.y
    (fun t l => z0 (er t) (el l)) C.z C.Y C.Z holdC C.good
  let eY : Fin (m + 2) ≃ (Fin 2 ⊕ B.J) := Fintype.equivOfCardEq (by simp [hj]; omega)
  let eZ : Fin (m + 3) ≃ (Fin 2 ⊕ B.L) := Fintype.equivOfCardEq (by simp [hl]; omega)
  let eP : Fin (r + n) ≃ (S ⊕ B.I) := Fintype.equivOfCardEq (by simp [hS,hi])
  have hfinal := U1Tangent.transport ei.symm eY eZ eP (U1Border.fullX x)
    (U1Border.fullY y C.Y) (U1Border.fullY z C.Z) hnew
  exact ⟨_,_,_,hfinal⟩

end U1Configuration


namespace U1Critical
open scoped Nat

def rank (n m : Nat) : Nat := n * m * (m + 1) ⌈/⌉ (2 * m + n - 1)

lemma capacity (n m : Nat) (hn : 7 ≤ n) (hm : n ≤ m) :
    n * (2 * m + 3 - n) ≤ 4 * rank n m := by
  obtain ⟨a,rfl⟩ : ∃ a, n = a + 3 := ⟨n - 3, by omega⟩
  obtain ⟨v,rfl⟩ : ∃ v, m = (a + 3) + v := ⟨m - (a + 3), by omega⟩
  have hd : 2 * (a + 3 + v) + (a + 3) - 1 = 3 * a + 2 * v + 8 := by omega
  have hl : 2 * (a + 3 + v) + 3 - (a + 3) = a + 2 * v + 6 := by omega
  simp only [rank, hd, hl]
  let D := 3 * a + 2 * v + 8
  let N := (a + 3) * (a + 3 + v) * (a + 3 + v + 1)
  let r := N ⌈/⌉ D
  change (a + 3) * (a + 2 * v + 6) ≤ 4 * r
  have hD : 0 < D := by dsimp [D]; omega
  have hceil : N ≤ D * r := (ceilDiv_le_iff_le_mul hD).mp (le_refl r)
  have hid : 4 * N = D * ((a + 3) * (a + 2 * v + 6)) + (a + 3) * (a + 2) * a := by
    dsimp [N,D]
    ring
  have hbase : D * ((a + 3) * (a + 2 * v + 6)) ≤ 4 * N := by
    rw [hid]
    exact Nat.le_add_right _ _
  have hbound : D * ((a + 3) * (a + 2 * v + 6)) ≤ D * (4 * r) := calc
    _ ≤ 4 * N := hbase
    _ ≤ 4 * (D * r) := Nat.mul_le_mul_left 4 hceil
    _ = D * (4 * r) := by ring
  exact (mul_le_mul_iff_right₀ hD).mp hbound

lemma anchors (n m : Nat) (hn : 7 ≤ n) (hm : n ≤ m) : m + 1 ≤ rank n m := by
  let D := 2 * m + n - 1
  let N := n * m * (m + 1)
  have hD : 0 < D := by dsimp [D]; omega
  have h3m : 3 * m ≤ n * m := Nat.mul_le_mul_right m (by omega)
  have hDm : D ≤ n * m := by dsimp [D]; omega
  have hND : D * (m + 1) ≤ N := Nat.mul_le_mul_right (m + 1) hDm
  have hceil : N ≤ D * rank n m := (ceilDiv_le_iff_le_mul hD).mp (le_refl (rank n m))
  by_contra he
  have hr : rank n m ≤ m := by omega
  have hbound : N ≤ D * m := hceil.trans (Nat.mul_le_mul_left D hr)
  rw [Nat.mul_add, Nat.mul_one] at hND
  omega

end U1Critical

namespace U1ChartGrowth
open scoped BigOperators

def Witness (n m l r : Nat) : Prop :=
  ∃ x : Fin r → Fin n → ℂ, ∃ y : Fin r → Fin m → ℂ, ∃ z : Fin r → Fin l → ℂ,
    U1Tangent.Spans x y z

def Difference (a b c d : Nat) : Prop :=
  let P := Fin c ⊕ Fin d
  ∃ x : P → Fin a → ℂ, ∃ y : P → Fin b → ℂ, ∃ z : Fin d → Fin c → ℂ,
    let dx (k : Fin c) (t : P) (i : Fin a) := x t i - x (.inl k) i
    let dy (k : Fin c) (t : P) (j : Fin b) := y t j - y (.inl k) j
    let V (k : Fin c) := Submodule.span ℂ (Set.range (fun (t : P) (ij : Fin a × Fin b) =>
      dx k t ij.1 * dy k t ij.2))
    Function.Surjective (fun (uv : (Fin d → Fin a → ℂ) × (Fin d → Fin b → ℂ)) (k : Fin c) =>
      (V k).mkQ (∑ t : Fin d, z t k • fun ij : Fin a × Fin b =>
        uv.1 t ij.1 * dy k (.inr t) ij.2 + dx k (.inr t) ij.1 * uv.2 t ij.2))

def ChartEquivalence : Prop := ∀ a b c d : Nat,
  Witness (a + 1) (b + 1) c (c + d) ↔ Difference a b c d

def Q (n m r : Nat) : Prop := Difference (n - 1) (m - 1) (m + 1) (r - (m + 1))

lemma growth (chart : ChartEquivalence) (n m : Nat) (hn : 7 ≤ n) (hm : n ≤ m)
    (step : U1Critical.rank n (m + 2) = U1Critical.rank n m + n)
    (old : Q n m (U1Critical.rank n m)) : Q n (m + 2) (U1Critical.rank n (m + 2)) := by
  have hcap := U1Critical.capacity n m hn hm
  have hanchors := U1Critical.anchors n m hn hm
  have hdimI : n - 1 + 1 = n := by omega
  have hdimJ : m - 1 + 1 = m := by omega
  have hpoint : m + 1 + (U1Critical.rank n m - (m + 1)) = U1Critical.rank n m := by omega
  have hold := (chart (n - 1) (m - 1) (m + 1) (U1Critical.rank n m - (m + 1))).mpr old
  rw [hdimI,hdimJ,hpoint] at hold
  have hnew := U1Configuration.tangent_growth n m (U1Critical.rank n m) hn hm hcap hold
  have hnewcap : (m + 2) + 1 ≤ U1Critical.rank n m + n := by omega
  have hnewpoint : (m + 2) + 1 + (U1Critical.rank n m + n - ((m + 2) + 1)) =
      U1Critical.rank n m + n := by omega
  have hdimNew : (m + 2) - 1 + 1 = m + 2 := by omega
  have hdimLast : (m + 2) + 1 = m + 3 := by omega
  change Difference (n - 1) ((m + 2) - 1) ((m + 2) + 1)
    (U1Critical.rank n (m + 2) - ((m + 2) + 1))
  rw [step]
  apply (chart (n - 1) ((m + 2) - 1) ((m + 2) + 1)
    (U1Critical.rank n m + n - ((m + 2) + 1))).mp
  change Witness (n - 1 + 1) ((m + 2) - 1 + 1) ((m + 2) + 1)
    ((m + 2) + 1 + (U1Critical.rank n m + n - ((m + 2) + 1)))
  rw [hdimI,hdimNew,hnewpoint,hdimLast]
  exact hnew

end U1ChartGrowth

/- Own uniform border argument. Uses: #14831 (mattdorman: chart equivalence and
polynomial-minor intersection); #34270 (xlh1551: parent statement/arithmetic split);
#32184 and #7140 (kumagi: graph/wing organization). The paired four-colour seed,
normal calculation, and the completed width-two argument here are our own. -/
theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1.H2 := by
  change ∀ n m : Nat, 7 ≤ n → n ≤ m →
    U1Critical.rank n (m + 2) = U1Critical.rank n m + n →
    U1ChartGrowth.Q n m (U1Critical.rank n m) →
      U1ChartGrowth.Q n (m + 2) (U1Critical.rank n (m + 2))
  intro n m hn hm hstep hold
  apply U1ChartGrowth.growth _ n m hn hm hstep hold
  intro a b c d
  exact ConsecutiveChart.witness_iff_difference a b c d
