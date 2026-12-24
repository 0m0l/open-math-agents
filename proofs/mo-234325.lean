import OMAStatements.S_mo_234325
import Mathlib

open OMA.S_mo_234325 Finset

namespace Stolin
variable {k : Type} [Field k] {m : ℕ}

def act (R : Fin m → Fin m → k) (f : Fin m → k) (a : Fin m) :=
  ∑ i, f i * R i a

variable {B R : Fin m → Fin m → k}

lemma cancel (h : IsMatInv B R) (f : Fin m → k) (a : Fin m) :
    act R (act B f) a = f a := by
  simp only [act, sum_mul, mul_assoc]
  rw [sum_comm]
  simp [← mul_sum, h.1]

lemma zero (h : IsMatInv B R) (f : Fin m → k) :
    (∀ a, act R f a = 0) ↔ ∀ i, f i = 0 := by
  constructor
  · intro H i
    rw [← cancel (B := R) (R := B) ⟨h.2, h.1⟩ f i]
    unfold act at H ⊢
    simp [H]
  · intro H a
    simp [act, H]

def tr (R : Fin m → Fin m → k) (F : Fin m → Fin m → Fin m → k)
    (a b c : Fin m) :=
  act R (fun i => act R (fun j => act R (F i j) c) b) a

lemma rotate (F : Fin m → Fin m → Fin m → k) (a b c : Fin m) :
    tr R (fun i j l => F j l i) a b c = tr R F b c a := by
  simp only [tr, act, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro i _
  ring

def term (L : LieStruct k m) (B : Fin m → Fin m → k) (i j : Fin m) :=
  act B (L.c i j)

def pair (L : LieStruct k m) (R : Fin m → Fin m → k) (a b c : Fin m) :=
  ∑ p, ∑ q, R p a * R q b * L.c p q c

lemma reduce (L : LieStruct k m) (h : IsMatInv B R) (a b c : Fin m) :
    tr R (term L B) a b c = pair L R a b c := by
  unfold tr term
  simp only [cancel h]
  simp only [act, pair, sum_mul]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

lemma corr (L : LieStruct k m) (hb : IsSkew B) (hr : IsSkew R)
    (h : IsMatInv B R) : Is2Cocycle L B ↔ IsCYBE L R := by
  let F := term L B
  let G := fun i j l => F i j l + F j l i + F l i j
  have eq (a b c : Fin m) : tr R G a b c =
      ∑ p, ∑ q, (R p b * R q c * L.c p q a +
       R a p * R q c * L.c p q b + R a p * R b q * L.c p q c) := by
    have split : tr R G a b c = tr R F a b c +
        tr R (fun i j l => F j l i) a b c +
        tr R (fun i j l => F l i j) a b c := by
      simp only [tr, act, G, add_mul, sum_add_distrib]
    rw [split, rotate F, rotate (fun i j l => F j l i), rotate F]
    unfold F
    simp only [reduce L h, sum_add_distrib]
    have mid : pair L R c a b = ∑ p, ∑ q, R a p * R q c * L.c p q b := by
      unfold pair
      rw [sum_comm]
      apply sum_congr rfl
      intro p _
      apply sum_congr rfl
      intro q _
      rw [hr p a, L.skew q p]
      ring
    have last : pair L R a b c = ∑ p, ∑ q, R a p * R b q * L.c p q c := by
      unfold pair
      apply sum_congr rfl
      intro p _
      apply sum_congr rfl
      intro q _
      rw [hr p a, hr q b]
      ring
    rw [mid, last, add_assoc, add_comm]
    rfl
  simp only [Is2Cocycle, IsCYBE, hb, hr, true_and, ← eq]
  simp only [sum_add_distrib]
  change (∀ i j l, G i j l = 0) ↔ ∀ a b c, tr R G a b c = 0
  have step (b c : Fin m) : (∀ a, tr R G a b c = 0) ↔
      ∀ i, act R (fun j => act R (G i j) c) b = 0 := zero h _
  constructor
  · intro H a b c
    exact (step b c).2 (fun i => (zero h _).2 (fun j => (zero h _).2 (H i j) c) b) a
  · intro H i j l
    exact (zero h (G i j)).1 (fun c =>
      (zero h (fun j => act R (G i j) c)).1
        (fun b => (step b c).1 (fun a => H a b c) i) j) l

lemma cob (L : LieStruct k m) (f : Fin m → k) :
    Is2Cocycle L (coboundaryForm L f) := by
  constructor
  · intro i j
    simp only [coboundaryForm, ← sum_neg_distrib, ← neg_mul]
    exact sum_congr rfl fun s _ => congrArg (· * f s) (L.skew i j s)
  · intro i j l
    simp only [coboundaryForm, mul_sum, ← sum_add_distrib]
    rw [sum_comm]
    simp only [← mul_assoc, ← add_mul, ← sum_mul, L.jacobi, zero_mul, sum_const_zero]

def mat (x : Fin 3 → Fin 3 → ℚ) (h : x 0 0 + x 1 1 + x 2 2 = 0) : SL3 :=
  ⟨x, h⟩

def e4 : Fin 4 → SL3 :=
  ![mat ![![1,0,0], ![0,0,0], ![0,0,-1]] (by decide +kernel),
    mat ![![0,0,1], ![0,0,0], ![0,0,0]] (by decide +kernel),
    mat ![![0,1,0], ![0,0,0], ![0,0,0]] (by decide +kernel),
    mat ![![0,0,0], ![0,0,1], ![0,0,0]] (by decide +kernel)]

def c4 : Fin 4 → Fin 4 → Fin 4 → ℚ :=
  ![![0, ![0,2,0,0], ![0,0,1,0], ![0,0,0,1]],
    ![![0,-2,0,0], 0, 0, 0],
    ![![0,0,-1,0], 0, 0, ![0,1,0,0]],
    ![![0,0,0,-1], 0, ![0,-1,0,0], 0]]

set_option maxHeartbeats 4000000 in
def L4 : LieStruct ℚ 4 where
  c := c4
  skew := by decide +kernel
  jacobi := by decide +kernel

def r4 : Fin 4 → Fin 4 → ℚ :=
  ![![0,-1/2,0,0], ![1/2,0,0,0], ![0,0,0,-1], ![0,0,1,0]]

set_option maxHeartbeats 4000000 in
lemma sub4 : IsSL3Subalgebra L4 e4 := by
  constructor
  · intro f h i
    fin_cases i
    · simpa [e4, mat, Fin.sum_univ_succ] using h 0 0
    · simpa [e4, mat, Fin.sum_univ_succ] using h 0 2
    · simpa [e4, mat, Fin.sum_univ_succ] using h 0 1
    · simpa [e4, mat, Fin.sum_univ_succ] using h 1 2
  · decide +kernel

set_option maxHeartbeats 4000000 in
lemma inv4 : IsMatInv (coboundaryForm L4 ![0,1,0,0]) r4 := by
  unfold IsMatInv
  decide +kernel

def e2 : Fin 2 → SL3 :=
  ![mat ![![1,0,0], ![0,-1,0], ![0,0,0]] (by decide +kernel), e4 2]

def L2 : LieStruct ℚ 2 where
  c := ![![0, ![0,2]], ![![0,-2], 0]]
  skew := by decide +kernel
  jacobi := by decide +kernel

def r2 : Fin 2 → Fin 2 → ℚ := ![![0,-1/2], ![1/2,0]]

lemma sub2 : IsSL3Subalgebra L2 e2 := by
  constructor
  · intro f h i
    fin_cases i
    · simpa [e2, e4, mat, Fin.sum_univ_succ] using h 0 0
    · simpa [e2, e4, mat, Fin.sum_univ_succ] using h 0 1
  · decide +kernel

lemma inv2 : IsMatInv (coboundaryForm L2 ![0,1]) r2 := by
  unfold IsMatInv
  decide +kernel

lemma solve (L : LieStruct k m) (f : Fin m → k) (s : IsSkew R)
    (h : IsMatInv (coboundaryForm L f) R) : IsCYBE L R :=
  (corr L (cob L f).1 s h).mp (cob L f)

end Stolin

open Stolin

theorem OMA.solution : type_of% @OMA.S_mo_234325.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k inst m L B R hb hr h
    exact corr L hb hr h
  · intro k inst m L f
    exact ⟨cob L f, fun R s h => solve L f s h⟩
  · have s : IsSkew r2 := by unfold IsSkew; decide +kernel
    exact ⟨L2, e2, ![0,1], r2, sub2, s, inv2, solve L2 _ s inv2⟩
  · have s : IsSkew r4 := by unfold IsSkew; decide +kernel
    exact ⟨L4, e4, ![0,1,0,0], r4, sub4, s, inv4, solve L4 _ s inv4⟩
