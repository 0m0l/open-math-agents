import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.Field.Defs

namespace OMA.S_mo_250441

universe u

/-- A finite free associative unital `R`-algebra of positive rank, presented by its
structure constants and unit vector on the standard basis `Fin rank`. -/
structure FreeAlg (R : Type u) [CommRing R] where
  rank : ℕ
  rank_pos : 0 < rank
  mul : Fin rank → Fin rank → Fin rank → R
  one : Fin rank → R
  mul_assoc : ∀ i j k l : Fin rank,
    ∑ r : Fin rank, mul i j r * mul r k l = ∑ r : Fin rank, mul i r l * mul j k r
  one_mul : ∀ i j : Fin rank,
    ∑ r : Fin rank, one r * mul r i j = if i = j then 1 else 0
  mul_one : ∀ i j : Fin rank,
    ∑ r : Fin rank, mul i r j * one r = if i = j then 1 else 0

/-- Matrix of the Auslander-Goldman enveloping map `A ⊗_R A^op → End_R(A)` in the
standard bases: `(d, c), (a, b) ↦` the `e_d`-coefficient of `e_a * e_c * e_b`. -/
def envMatrix {R : Type u} [CommRing R] (A : FreeAlg R)
    (row col : Fin A.rank × Fin A.rank) : R :=
  ∑ r : Fin A.rank, A.mul col.1 row.2 r * A.mul r col.2 row.1

/-- A finite free Azumaya algebra over a commutative ring `R`: a finite free
associative unital `R`-algebra of positive rank whose enveloping map
`A ⊗_R A^op → End_R(A)` is an `R`-linear isomorphism. -/
structure AzumayaAlg (R : Type u) [CommRing R] extends FreeAlg R where
  envInv : (Fin rank × Fin rank) → (Fin rank × Fin rank) → R
  env_mul_inv : ∀ p q : Fin rank × Fin rank,
    ∑ s : Fin rank × Fin rank, envMatrix toFreeAlg p s * envInv s q = if p = q then 1 else 0
  inv_mul_env : ∀ p q : Fin rank × Fin rank,
    ∑ s : Fin rank × Fin rank, envInv p s * envMatrix toFreeAlg s q = if p = q then 1 else 0

/-- An `R`-algebra isomorphism between two finite free `R`-algebras. -/
structure FreeAlgIso {R : Type u} [CommRing R] (A B : FreeAlg R) where
  toMat : Fin B.rank → Fin A.rank → R
  invMat : Fin A.rank → Fin B.rank → R
  to_inv : ∀ i j : Fin B.rank,
    ∑ k : Fin A.rank, toMat i k * invMat k j = if i = j then 1 else 0
  inv_to : ∀ i j : Fin A.rank,
    ∑ k : Fin B.rank, invMat i k * toMat k j = if i = j then 1 else 0
  map_one : ∀ j : Fin B.rank,
    ∑ i : Fin A.rank, toMat j i * A.one i = B.one j
  map_mul : ∀ a b : Fin A.rank, ∀ l : Fin B.rank,
    ∑ k : Fin A.rank, toMat l k * A.mul a b k =
      ∑ p : Fin B.rank, ∑ q : Fin B.rank, toMat p a * toMat q b * B.mul p q l

/-- The `d × d` matrix algebra `M_d(R)` as a finite free `R`-algebra of rank `d^2`. -/
def matAlg (R : Type u) [CommRing R] (d : ℕ) (hd : 0 < d) : FreeAlg R where
  rank := d * d
  rank_pos := Nat.mul_pos hd hd
  mul i j k :=
    let ei := finProdFinEquiv.symm i
    let ej := finProdFinEquiv.symm j
    let ek := finProdFinEquiv.symm k
    if ei.2 = ej.1 ∧ ei.1 = ek.1 ∧ ej.2 = ek.2 then 1 else 0
  one i :=
    let ei := finProdFinEquiv.symm i
    if ei.1 = ei.2 then 1 else 0
  mul_assoc i j k l := by
    let ei := finProdFinEquiv.symm i
    let ej := finProdFinEquiv.symm j
    let ek := finProdFinEquiv.symm k
    let el := finProdFinEquiv.symm l
    have hL :
        (∑ r : Fin (d * d),
          (if ei.2 = ej.1 ∧ ei.1 = (finProdFinEquiv.symm r).1 ∧ ej.2 = (finProdFinEquiv.symm r).2
            then (1 : R) else 0) *
          (if (finProdFinEquiv.symm r).2 = ek.1 ∧ (finProdFinEquiv.symm r).1 = el.1 ∧ ek.2 = el.2
            then (1 : R) else 0)) =
        if ei.2 = ej.1 ∧ ej.2 = ek.1 ∧ ei.1 = el.1 ∧ ek.2 = el.2 then (1 : R) else 0 := by
      rw [← finProdFinEquiv.sum_comp]
      simp only [Equiv.symm_apply_apply]
      rw [Fintype.sum_prod_type]
      by_cases h1 : ei.2 = ej.1
      · by_cases h2 : ej.2 = ek.1
        · by_cases h3 : ei.1 = el.1
          · by_cases h4 : ek.2 = el.2
            · rw [if_pos ⟨h1, h2, h3, h4⟩]
              rw [Finset.sum_eq_single ei.1]
              · rw [Finset.sum_eq_single ej.2]
                · simp [h1, h2, h3, h4]
                · intro b _ hb; simp [Ne.symm hb]
                · intro h; exact (h (Finset.mem_univ _)).elim
              · intro a _ ha
                exact Finset.sum_eq_zero (fun b _ => by simp [Ne.symm ha])
              · intro h; exact (h (Finset.mem_univ _)).elim
            · rw [if_neg (by tauto)]
              exact Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun b _ => by simp [h4]))
          · rw [if_neg (by tauto)]
            exact Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun b _ => by
              by_cases ha : ei.1 = a
              · have : a ≠ el.1 := by intro h; exact h3 (ha.trans h)
                simp [this]
              · simp [ha]))
        · rw [if_neg (by tauto)]
          exact Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun b _ => by
            by_cases hb : ej.2 = b
            · have : b ≠ ek.1 := by intro h; exact h2 (hb.trans h)
              simp [this]
            · simp [hb]))
      · rw [if_neg (by tauto)]
        exact Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun b _ => by simp [h1]))
    have hR :
        (∑ r : Fin (d * d),
          (if ei.2 = (finProdFinEquiv.symm r).1 ∧ ei.1 = el.1 ∧ (finProdFinEquiv.symm r).2 = el.2
            then (1 : R) else 0) *
          (if ej.2 = ek.1 ∧ ej.1 = (finProdFinEquiv.symm r).1 ∧ ek.2 = (finProdFinEquiv.symm r).2
            then (1 : R) else 0)) =
        if ei.2 = ej.1 ∧ ej.2 = ek.1 ∧ ei.1 = el.1 ∧ ek.2 = el.2 then (1 : R) else 0 := by
      rw [← finProdFinEquiv.sum_comp]
      simp only [Equiv.symm_apply_apply]
      rw [Fintype.sum_prod_type]
      by_cases h1 : ei.2 = ej.1
      · by_cases h2 : ej.2 = ek.1
        · by_cases h3 : ei.1 = el.1
          · by_cases h4 : ek.2 = el.2
            · rw [if_pos ⟨h1, h2, h3, h4⟩]
              rw [Finset.sum_eq_single ej.1]
              · rw [Finset.sum_eq_single ek.2]
                · simp [h1, h2, h3, h4]
                · intro b _ hb; simp [Ne.symm hb]
                · intro h; exact (h (Finset.mem_univ _)).elim
              · intro a _ ha
                exact Finset.sum_eq_zero (fun b _ => by simp [Ne.symm ha])
              · intro h; exact (h (Finset.mem_univ _)).elim
            · rw [if_neg (by tauto)]
              exact Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun b _ => by
                by_cases hb : ek.2 = b
                · have : b ≠ el.2 := by intro h; exact h4 (hb.trans h)
                  simp [this]
                · simp [hb]))
          · rw [if_neg (by tauto)]
            exact Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun b _ => by simp [h3]))
        · rw [if_neg (by tauto)]
          exact Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun b _ => by simp [h2]))
      · rw [if_neg (by tauto)]
        exact Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun b _ => by
          by_cases ha : ei.2 = a
          · have : ej.1 ≠ a := by intro h; exact h1 (ha.trans h.symm)
            simp [this]
          · simp [ha]))
    exact hL.trans hR.symm
  one_mul i j := by
    rw [← finProdFinEquiv.sum_comp]
    simp only [Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      rw [Finset.sum_eq_single (finProdFinEquiv.symm i).1]
      · rw [Finset.sum_eq_single (finProdFinEquiv.symm i).1]
        · simp only [↓reduceIte, and_self, mul_one]
        · intro b _ hb
          rw [if_neg (Ne.symm hb), zero_mul]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro a _ ha
        refine Finset.sum_eq_zero (fun b _ => ?_)
        by_cases hab : a = b
        · subst hab
          rw [if_pos rfl, one_mul, if_neg (fun h => ha h.1)]
        · rw [if_neg hab, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [if_neg hij]
      have hne : (finProdFinEquiv.symm i).1 ≠ (finProdFinEquiv.symm j).1 ∨
                 (finProdFinEquiv.symm i).2 ≠ (finProdFinEquiv.symm j).2 := by
        by_cases h1 : (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1
        · exact Or.inr (fun h2 => hij (finProdFinEquiv.symm.injective (Prod.ext h1 h2)))
        · exact Or.inl h1
      refine Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun b _ => ?_))
      by_cases hab : a = b
      · subst hab
        rw [if_pos rfl, one_mul, if_neg (fun h => by
          rcases hne with h1 | h2
          · exact h1 (h.1.symm.trans h.2.1)
          · exact h2 h.2.2)]
      · rw [if_neg hab, zero_mul]
  mul_one i j := by
    rw [← finProdFinEquiv.sum_comp]
    simp only [Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      rw [Finset.sum_eq_single (finProdFinEquiv.symm i).2]
      · rw [Finset.sum_eq_single (finProdFinEquiv.symm i).2]
        · simp only [↓reduceIte, and_self, mul_one]
        · intro b _ hb
          rw [if_neg (Ne.symm hb), mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro a _ ha
        refine Finset.sum_eq_zero (fun b _ => ?_)
        by_cases hab : a = b
        · subst hab
          rw [if_neg (fun h => ha h.1.symm), zero_mul]
        · rw [if_neg hab, mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [if_neg hij]
      have hne : (finProdFinEquiv.symm i).1 ≠ (finProdFinEquiv.symm j).1 ∨
                 (finProdFinEquiv.symm i).2 ≠ (finProdFinEquiv.symm j).2 := by
        by_cases h1 : (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1
        · exact Or.inr (fun h2 => hij (finProdFinEquiv.symm.injective (Prod.ext h1 h2)))
        · exact Or.inl h1
      refine Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun b _ => ?_))
      by_cases hab : a = b
      · subst hab
        rw [if_neg (fun h => by
          rcases hne with h1 | h2
          · exact h1 h.2.1
          · exact h2 (h.1.trans h.2.2)), zero_mul]
      · rw [if_neg hab, mul_zero]

/-- Tensor product of two finite free `R`-algebras. -/
def tensorAlg {R : Type u} [CommRing R] (A B : FreeAlg R) : FreeAlg R where
  rank := A.rank * B.rank
  rank_pos := Nat.mul_pos A.rank_pos B.rank_pos
  mul i j k :=
    A.mul (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm k).1 *
    B.mul (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm k).2
  one i :=
    A.one (finProdFinEquiv.symm i).1 * B.one (finProdFinEquiv.symm i).2
  mul_assoc i j k l := by
    rw [← finProdFinEquiv.sum_comp, ← finProdFinEquiv.sum_comp]
    simp only [Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hL :
        (∑ x : Fin A.rank, ∑ y : Fin B.rank,
          A.mul (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 x *
            B.mul (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 y *
          (A.mul x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm l).1 *
            B.mul y (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm l).2)) =
        (∑ x : Fin A.rank,
          A.mul (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 x *
            A.mul x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm l).1) *
        (∑ y : Fin B.rank,
          B.mul (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 y *
            B.mul y (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm l).2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      exact mul_mul_mul_comm _ _ _ _
    have hR :
        (∑ x : Fin A.rank, ∑ y : Fin B.rank,
          A.mul (finProdFinEquiv.symm i).1 x (finProdFinEquiv.symm l).1 *
            B.mul (finProdFinEquiv.symm i).2 y (finProdFinEquiv.symm l).2 *
          (A.mul (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm k).1 x *
            B.mul (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm k).2 y)) =
        (∑ x : Fin A.rank,
          A.mul (finProdFinEquiv.symm i).1 x (finProdFinEquiv.symm l).1 *
            A.mul (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm k).1 x) *
        (∑ y : Fin B.rank,
          B.mul (finProdFinEquiv.symm i).2 y (finProdFinEquiv.symm l).2 *
            B.mul (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm k).2 y) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      exact mul_mul_mul_comm _ _ _ _
    rw [hL, hR, A.mul_assoc, B.mul_assoc]
  one_mul i j := by
    rw [← finProdFinEquiv.sum_comp]
    simp only [Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type]
    have hF :
        (∑ x : Fin A.rank, ∑ y : Fin B.rank,
          A.one x * B.one y *
          (A.mul x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
            B.mul y (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2)) =
        (∑ x : Fin A.rank, A.one x * A.mul x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1) *
        (∑ y : Fin B.rank, B.one y * B.mul y (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      exact mul_mul_mul_comm _ _ _ _
    rw [hF, A.one_mul, B.one_mul]
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg hij]
      by_cases h1 : (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1
      · have h2 : (finProdFinEquiv.symm i).2 ≠ (finProdFinEquiv.symm j).2 := by
          intro h2; exact hij (finProdFinEquiv.symm.injective (Prod.ext h1 h2))
        rw [if_pos h1, if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]
  mul_one i j := by
    rw [← finProdFinEquiv.sum_comp]
    simp only [Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type]
    have hF :
        (∑ x : Fin A.rank, ∑ y : Fin B.rank,
          A.mul (finProdFinEquiv.symm i).1 x (finProdFinEquiv.symm j).1 *
            B.mul (finProdFinEquiv.symm i).2 y (finProdFinEquiv.symm j).2 *
          (A.one x * B.one y)) =
        (∑ x : Fin A.rank, A.mul (finProdFinEquiv.symm i).1 x (finProdFinEquiv.symm j).1 * A.one x) *
        (∑ y : Fin B.rank, B.mul (finProdFinEquiv.symm i).2 y (finProdFinEquiv.symm j).2 * B.one y) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      exact mul_mul_mul_comm _ _ _ _
    rw [hF, A.mul_one, B.mul_one]
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg hij]
      by_cases h1 : (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1
      · have h2 : (finProdFinEquiv.symm i).2 ≠ (finProdFinEquiv.symm j).2 := by
          intro h2; exact hij (finProdFinEquiv.symm.injective (Prod.ext h1 h2))
        rw [if_pos h1, if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]

/-- The trivial rank-1 Azumaya algebra `R` over `R`. -/
def trivialAzumaya (R : Type u) [CommRing R] : AzumayaAlg R where
  rank := 1
  rank_pos := Nat.one_pos
  mul _ _ _ := 1
  one _ := 1
  mul_assoc _ _ _ _ := by simp
  one_mul i j := by
    have : i = j := Subsingleton.elim i j
    subst this; simp
  mul_one i j := by
    have : i = j := Subsingleton.elim i j
    subst this; simp
  envInv _ _ := 1
  env_mul_inv p q := by
    have : p = q := Subsingleton.elim p q
    subst this; simp [envMatrix]
  inv_mul_env p q := by
    have : p = q := Subsingleton.elim p q
    subst this; simp [envMatrix]

/-- Tensor product of two Azumaya `R`-algebras. -/
def AzumayaAlg.tensor {R : Type u} [CommRing R] (A B : AzumayaAlg R) : AzumayaAlg R where
  toFreeAlg := tensorAlg A.toFreeAlg B.toFreeAlg
  envInv p q :=
    A.envInv ((finProdFinEquiv.symm p.1).1, (finProdFinEquiv.symm p.2).1)
             ((finProdFinEquiv.symm q.1).1, (finProdFinEquiv.symm q.2).1) *
    B.envInv ((finProdFinEquiv.symm p.1).2, (finProdFinEquiv.symm p.2).2)
             ((finProdFinEquiv.symm q.1).2, (finProdFinEquiv.symm q.2).2)
  env_mul_inv p q := by
    have hfac : ∀ s : Fin (A.rank * B.rank) × Fin (A.rank * B.rank),
        envMatrix (tensorAlg A.toFreeAlg B.toFreeAlg) p s =
        envMatrix A.toFreeAlg ((finProdFinEquiv.symm p.1).1, (finProdFinEquiv.symm p.2).1)
                              ((finProdFinEquiv.symm s.1).1, (finProdFinEquiv.symm s.2).1) *
        envMatrix B.toFreeAlg ((finProdFinEquiv.symm p.1).2, (finProdFinEquiv.symm p.2).2)
                              ((finProdFinEquiv.symm s.1).2, (finProdFinEquiv.symm s.2).2) := by
      intro s
      unfold envMatrix tensorAlg
      dsimp only
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      simp only [Equiv.symm_apply_apply]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      exact mul_mul_mul_comm _ _ _ _
    change (∑ s : Fin (A.rank * B.rank) × Fin (A.rank * B.rank), _) = _
    simp_rw [hfac]
    let e4 : (Fin A.rank × Fin A.rank) × (Fin B.rank × Fin B.rank) ≃
        Fin (A.rank * B.rank) × Fin (A.rank * B.rank) :=
      { toFun := fun x => (finProdFinEquiv (x.1.1, x.2.1), finProdFinEquiv (x.1.2, x.2.2))
        invFun := fun s => (((finProdFinEquiv.symm s.1).1, (finProdFinEquiv.symm s.2).1),
                            ((finProdFinEquiv.symm s.1).2, (finProdFinEquiv.symm s.2).2))
        left_inv := fun ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ => by simp
        right_inv := fun ⟨s1, s2⟩ => Prod.ext (finProdFinEquiv.apply_symm_apply s1) (finProdFinEquiv.apply_symm_apply s2) }
    rw [← e4.sum_comp, Fintype.sum_prod_type]
    have hsplit :
        (∑ sA : Fin A.rank × Fin A.rank, ∑ sB : Fin B.rank × Fin B.rank,
          envMatrix A.toFreeAlg ((finProdFinEquiv.symm p.1).1, (finProdFinEquiv.symm p.2).1)
            ((finProdFinEquiv.symm (e4 (sA, sB)).1).1, (finProdFinEquiv.symm (e4 (sA, sB)).2).1) *
          envMatrix B.toFreeAlg ((finProdFinEquiv.symm p.1).2, (finProdFinEquiv.symm p.2).2)
            ((finProdFinEquiv.symm (e4 (sA, sB)).1).2, (finProdFinEquiv.symm (e4 (sA, sB)).2).2) *
          (A.envInv ((finProdFinEquiv.symm (e4 (sA, sB)).1).1, (finProdFinEquiv.symm (e4 (sA, sB)).2).1)
                    ((finProdFinEquiv.symm q.1).1, (finProdFinEquiv.symm q.2).1) *
           B.envInv ((finProdFinEquiv.symm (e4 (sA, sB)).1).2, (finProdFinEquiv.symm (e4 (sA, sB)).2).2)
                    ((finProdFinEquiv.symm q.1).2, (finProdFinEquiv.symm q.2).2))) =
        (∑ sA : Fin A.rank × Fin A.rank,
          envMatrix A.toFreeAlg ((finProdFinEquiv.symm p.1).1, (finProdFinEquiv.symm p.2).1) sA *
          A.envInv sA ((finProdFinEquiv.symm q.1).1, (finProdFinEquiv.symm q.2).1)) *
        (∑ sB : Fin B.rank × Fin B.rank,
          envMatrix B.toFreeAlg ((finProdFinEquiv.symm p.1).2, (finProdFinEquiv.symm p.2).2) sB *
          B.envInv sB ((finProdFinEquiv.symm q.1).2, (finProdFinEquiv.symm q.2).2)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun sA _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun sB _ => ?_)
      simp only [e4, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
      exact mul_mul_mul_comm _ _ _ _
    rw [hsplit, A.env_mul_inv, B.env_mul_inv]
    by_cases hpq : p = q
    · subst hpq; simp
    · rw [if_neg hpq]
      by_cases h1 : ((finProdFinEquiv.symm p.1).1, (finProdFinEquiv.symm p.2).1) =
                    ((finProdFinEquiv.symm q.1).1, (finProdFinEquiv.symm q.2).1)
      · have h2 : ((finProdFinEquiv.symm p.1).2, (finProdFinEquiv.symm p.2).2) ≠
                  ((finProdFinEquiv.symm q.1).2, (finProdFinEquiv.symm q.2).2) := by
          intro h2
          apply hpq
          have h1a := congrArg Prod.fst h1
          have h1b := congrArg Prod.snd h1
          have h2a := congrArg Prod.fst h2
          have h2b := congrArg Prod.snd h2
          exact Prod.ext (finProdFinEquiv.symm.injective (Prod.ext h1a h2a))
                         (finProdFinEquiv.symm.injective (Prod.ext h1b h2b))
        simp [h1, h2]
      · simp [h1]
  inv_mul_env p q := by
    have hfac : ∀ s : Fin (A.rank * B.rank) × Fin (A.rank * B.rank),
        envMatrix (tensorAlg A.toFreeAlg B.toFreeAlg) s q =
        envMatrix A.toFreeAlg ((finProdFinEquiv.symm s.1).1, (finProdFinEquiv.symm s.2).1)
                              ((finProdFinEquiv.symm q.1).1, (finProdFinEquiv.symm q.2).1) *
        envMatrix B.toFreeAlg ((finProdFinEquiv.symm s.1).2, (finProdFinEquiv.symm s.2).2)
                              ((finProdFinEquiv.symm q.1).2, (finProdFinEquiv.symm q.2).2) := by
      intro s
      unfold envMatrix tensorAlg
      dsimp only
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      simp only [Equiv.symm_apply_apply]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      exact mul_mul_mul_comm _ _ _ _
    change (∑ s : Fin (A.rank * B.rank) × Fin (A.rank * B.rank), _) = _
    simp_rw [hfac]
    let e4 : (Fin A.rank × Fin A.rank) × (Fin B.rank × Fin B.rank) ≃
        Fin (A.rank * B.rank) × Fin (A.rank * B.rank) :=
      { toFun := fun x => (finProdFinEquiv (x.1.1, x.2.1), finProdFinEquiv (x.1.2, x.2.2))
        invFun := fun s => (((finProdFinEquiv.symm s.1).1, (finProdFinEquiv.symm s.2).1),
                            ((finProdFinEquiv.symm s.1).2, (finProdFinEquiv.symm s.2).2))
        left_inv := fun ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ => by simp
        right_inv := fun ⟨s1, s2⟩ => Prod.ext (finProdFinEquiv.apply_symm_apply s1) (finProdFinEquiv.apply_symm_apply s2) }
    rw [← e4.sum_comp, Fintype.sum_prod_type]
    have hsplit :
        (∑ sA : Fin A.rank × Fin A.rank, ∑ sB : Fin B.rank × Fin B.rank,
          A.envInv ((finProdFinEquiv.symm p.1).1, (finProdFinEquiv.symm p.2).1)
            ((finProdFinEquiv.symm (e4 (sA, sB)).1).1, (finProdFinEquiv.symm (e4 (sA, sB)).2).1) *
          B.envInv ((finProdFinEquiv.symm p.1).2, (finProdFinEquiv.symm p.2).2)
            ((finProdFinEquiv.symm (e4 (sA, sB)).1).2, (finProdFinEquiv.symm (e4 (sA, sB)).2).2) *
          (envMatrix A.toFreeAlg
            ((finProdFinEquiv.symm (e4 (sA, sB)).1).1, (finProdFinEquiv.symm (e4 (sA, sB)).2).1)
            ((finProdFinEquiv.symm q.1).1, (finProdFinEquiv.symm q.2).1) *
           envMatrix B.toFreeAlg
            ((finProdFinEquiv.symm (e4 (sA, sB)).1).2, (finProdFinEquiv.symm (e4 (sA, sB)).2).2)
            ((finProdFinEquiv.symm q.1).2, (finProdFinEquiv.symm q.2).2))) =
        (∑ sA : Fin A.rank × Fin A.rank,
          A.envInv ((finProdFinEquiv.symm p.1).1, (finProdFinEquiv.symm p.2).1) sA *
          envMatrix A.toFreeAlg sA ((finProdFinEquiv.symm q.1).1, (finProdFinEquiv.symm q.2).1)) *
        (∑ sB : Fin B.rank × Fin B.rank,
          B.envInv ((finProdFinEquiv.symm p.1).2, (finProdFinEquiv.symm p.2).2) sB *
          envMatrix B.toFreeAlg sB ((finProdFinEquiv.symm q.1).2, (finProdFinEquiv.symm q.2).2)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun sA _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun sB _ => ?_)
      simp only [e4, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
      exact mul_mul_mul_comm _ _ _ _
    rw [hsplit, A.inv_mul_env, B.inv_mul_env]
    by_cases hpq : p = q
    · subst hpq; simp
    · rw [if_neg hpq]
      by_cases h1 : ((finProdFinEquiv.symm p.1).1, (finProdFinEquiv.symm p.2).1) =
                    ((finProdFinEquiv.symm q.1).1, (finProdFinEquiv.symm q.2).1)
      · have h2 : ((finProdFinEquiv.symm p.1).2, (finProdFinEquiv.symm p.2).2) ≠
                  ((finProdFinEquiv.symm q.1).2, (finProdFinEquiv.symm q.2).2) := by
          intro h2
          apply hpq
          have h1a := congrArg Prod.fst h1
          have h1b := congrArg Prod.snd h1
          have h2a := congrArg Prod.fst h2
          have h2b := congrArg Prod.snd h2
          exact Prod.ext (finProdFinEquiv.symm.injective (Prod.ext h1a h2a))
                         (finProdFinEquiv.symm.injective (Prod.ext h1b h2b))
        simp [h1, h2]
      · simp [h1]

/-- Opposite Azumaya algebra `A^op`. -/
def AzumayaAlg.op {R : Type u} [CommRing R] (A : AzumayaAlg R) : AzumayaAlg R where
  rank := A.rank
  rank_pos := A.rank_pos
  mul i j k := A.mul j i k
  one := A.one
  mul_assoc i j k l := by
    have h := (A.mul_assoc k j i l).symm
    simpa [mul_comm] using h
  one_mul i j := by simpa [mul_comm] using A.mul_one i j
  mul_one i j := by simpa [mul_comm] using A.one_mul i j
  envInv p q := A.envInv (p.2, p.1) q
  env_mul_inv p q := by
    have hswap : ∀ s : Fin A.rank × Fin A.rank,
        (∑ r : Fin A.rank, A.mul p.2 s.1 r * A.mul s.2 r p.1) =
        envMatrix A.toFreeAlg p (s.2, s.1) := by
      intro s
      unfold envMatrix
      have h := (A.mul_assoc s.2 p.2 s.1 p.1).symm
      simpa [mul_comm] using h
    unfold envMatrix
    dsimp only
    simp_rw [hswap]
    let sw : Fin A.rank × Fin A.rank ≃ Fin A.rank × Fin A.rank := Equiv.prodComm _ _
    rw [← sw.sum_comp]
    exact A.env_mul_inv p q
  inv_mul_env p q := by
    have hswap : ∀ s : Fin A.rank × Fin A.rank,
        (∑ r : Fin A.rank, A.mul s.2 q.1 r * A.mul q.2 r s.1) =
        envMatrix A.toFreeAlg s (q.2, q.1) := by
      intro s
      unfold envMatrix
      have h := (A.mul_assoc q.2 s.2 q.1 s.1).symm
      simpa [mul_comm] using h
    unfold envMatrix
    dsimp only
    simp_rw [hswap]
    have h := A.inv_mul_env (p.2, p.1) (q.2, q.1)
    by_cases hpq : p = q
    · subst hpq; simpa using h
    · have hne : (p.2, p.1) ≠ (q.2, q.1) := fun h' =>
        hpq (Prod.ext (congrArg Prod.snd h') (congrArg Prod.fst h'))
      simpa [hpq, hne] using h

/-- Base change of an Azumaya algebra along a ring homomorphism `φ : R →+* S`
(corresponding to pullback along `Spec(S) → Spec(R)`). -/
def AzumayaAlg.baseChange {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (A : AzumayaAlg R) : AzumayaAlg S where
  rank := A.rank
  rank_pos := A.rank_pos
  mul i j k := φ (A.mul i j k)
  one i := φ (A.one i)
  mul_assoc i j k l := by
    simpa [map_sum, map_mul] using congrArg φ (A.mul_assoc i j k l)
  one_mul i j := by
    simpa [map_sum, map_mul, apply_ite φ] using congrArg φ (A.one_mul i j)
  mul_one i j := by
    simpa [map_sum, map_mul, apply_ite φ] using congrArg φ (A.mul_one i j)
  envInv p q := φ (A.envInv p q)
  env_mul_inv p q := by
    have h := congrArg φ (A.env_mul_inv p q)
    simpa [envMatrix, map_sum, map_mul, apply_ite φ] using h
  inv_mul_env p q := by
    have h := congrArg φ (A.inv_mul_env p q)
    simpa [envMatrix, map_sum, map_mul, apply_ite φ] using h

/-- Brauer equivalence of finite free Azumaya `R`-algebras via matrix stabilization:
`A ~ B` iff `A ⊗_R M_{d₁}(R) ≅_R B ⊗_R M_{d₂}(R)` for some `d₁, d₂ > 0`. -/
def BrauerEquiv {R : Type u} [CommRing R] (A B : AzumayaAlg R) : Prop :=
  ∃ (d₁ d₂ : ℕ) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂),
    Nonempty (FreeAlgIso (tensorAlg A.toFreeAlg (matAlg R d₁ hd₁))
                         (tensorAlg B.toFreeAlg (matAlg R d₂ hd₂)))

/-- The Brauer group `Br(R)` of finite free Azumaya algebras over `R` modulo Brauer equivalence. -/
def BrauerGroup (R : Type u) [CommRing R] : Type u :=
  Quot (@BrauerEquiv R _)

/-- The Brauer class `[A] ∈ Br(R)` of an Azumaya `R`-algebra `A`. -/
def BrauerGroup.mk {R : Type u} [CommRing R] (A : AzumayaAlg R) : BrauerGroup R :=
  Quot.mk (@BrauerEquiv R _) A

/-- The trivial Brauer class `[R] ∈ Br(R)`. -/
def BrauerGroup.trivial (R : Type u) [CommRing R] : BrauerGroup R :=
  BrauerGroup.mk (trivialAzumaya R)

/-- Base-change (pullback) map `f* : Br(R) → Br(S)` induced by a ring homomorphism `φ : R →+* S`. -/
def BrauerGroup.pullback {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) :
    BrauerGroup R → BrauerGroup S :=
  Quot.lift (fun A => BrauerGroup.mk (A.baseChange φ)) (fun A B h => by
    apply Quot.sound
    rcases h with ⟨d₁, d₂, hd₁, hd₂, ⟨iso⟩⟩
    refine ⟨d₁, d₂, hd₁, hd₂, ⟨{
      toMat := fun i j => φ (iso.toMat i j)
      invMat := fun i j => φ (iso.invMat i j)
      to_inv := fun i j => by
        have h := congrArg φ (iso.to_inv i j)
        rw [map_sum] at h
        simp only [map_mul, apply_ite φ, map_one, map_zero] at h
        exact h
      inv_to := fun i j => by
        have h := congrArg φ (iso.inv_to i j)
        rw [map_sum] at h
        simp only [map_mul, apply_ite φ, map_one, map_zero] at h
        exact h
      map_one := fun j => by
        have h := congrArg φ (iso.map_one j)
        rw [map_sum] at h
        simp only [tensorAlg, matAlg, map_mul, apply_ite φ, map_one, map_zero] at h
        exact h
      map_mul := fun a b l => by
        have h := congrArg φ (iso.map_mul a b l)
        rw [map_sum, map_sum] at h
        simp only [tensorAlg, matAlg, map_sum, map_mul, apply_ite φ, map_one, map_zero] at h
        exact h
    }⟩⟩)

/-- Multiplication in the Brauer group `Br(R)`, induced by tensor product of Azumaya algebras. -/
def BrauerGroup.mul {R : Type u} [CommRing R] :
    BrauerGroup R → BrauerGroup R → BrauerGroup R :=
  fun x y =>
    Quot.lift (fun A =>
      Quot.lift (fun B => BrauerGroup.mk (A.tensor B)) (fun B₁ B₂ hB => by
        apply Quot.sound
        rcases hB with ⟨d₁, d₂, hd₁, hd₂, ⟨iso⟩⟩
        let e1 : Fin (tensorAlg (A.tensor B₁).toFreeAlg (matAlg R d₁ hd₁)).rank ≃
            Fin A.rank × Fin (tensorAlg B₁.toFreeAlg (matAlg R d₁ hd₁)).rank :=
          { toFun := fun i =>
              ((finProdFinEquiv.symm (finProdFinEquiv.symm i).1).1,
               finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm i).1).2,
                                (finProdFinEquiv.symm i).2))
            invFun := fun p =>
              finProdFinEquiv (finProdFinEquiv (p.1, (finProdFinEquiv.symm p.2).1),
                               (finProdFinEquiv.symm p.2).2)
            left_inv := fun i => by
              simp only [Equiv.symm_apply_apply, Prod.mk.eta]
              have h1 : finProdFinEquiv (finProdFinEquiv.symm (finProdFinEquiv.symm i).1) =
                  (finProdFinEquiv.symm i).1 := finProdFinEquiv.apply_symm_apply _
              rw [h1]
              exact finProdFinEquiv.apply_symm_apply i
            right_inv := fun ⟨a, b⟩ => by
              simp only [Equiv.symm_apply_apply, Prod.mk.eta]
              exact Prod.ext rfl (finProdFinEquiv.apply_symm_apply b) }
        let e2 : Fin (tensorAlg (A.tensor B₂).toFreeAlg (matAlg R d₂ hd₂)).rank ≃
            Fin A.rank × Fin (tensorAlg B₂.toFreeAlg (matAlg R d₂ hd₂)).rank :=
          { toFun := fun i =>
              ((finProdFinEquiv.symm (finProdFinEquiv.symm i).1).1,
               finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm i).1).2,
                                (finProdFinEquiv.symm i).2))
            invFun := fun p =>
              finProdFinEquiv (finProdFinEquiv (p.1, (finProdFinEquiv.symm p.2).1),
                               (finProdFinEquiv.symm p.2).2)
            left_inv := fun i => by
              simp only [Equiv.symm_apply_apply, Prod.mk.eta]
              have h1 : finProdFinEquiv (finProdFinEquiv.symm (finProdFinEquiv.symm i).1) =
                  (finProdFinEquiv.symm i).1 := finProdFinEquiv.apply_symm_apply _
              rw [h1]
              exact finProdFinEquiv.apply_symm_apply i
            right_inv := fun ⟨a, b⟩ => by
              simp only [Equiv.symm_apply_apply, Prod.mk.eta]
              exact Prod.ext rfl (finProdFinEquiv.apply_symm_apply b) }
        refine ⟨d₁, d₂, hd₁, hd₂, ⟨{
          toMat := fun i j => if (e2 i).1 = (e1 j).1 then iso.toMat (e2 i).2 (e1 j).2 else 0
          invMat := fun i j => if (e1 i).1 = (e2 j).1 then iso.invMat (e1 i).2 (e2 j).2 else 0
          to_inv := fun i j => by
            rw [← e1.symm.sum_comp, Fintype.sum_prod_type]
            simp only [Equiv.apply_symm_apply]
            by_cases h1 : (e2 i).1 = (e2 j).1
            · rw [Finset.sum_eq_single (e2 i).1]
              · simp only [↓reduceIte, h1]
                rw [iso.to_inv]
                by_cases hij : i = j
                · subst hij; simp
                · rw [if_neg hij]
                  have h2 : (e2 i).2 ≠ (e2 j).2 := fun h2 => hij (e2.injective (Prod.ext h1 h2))
                  rw [if_neg h2]
              · intro a _ ha; exact Finset.sum_eq_zero (fun _ _ => by simp [Ne.symm ha])
              · intro h; exact (h (Finset.mem_univ _)).elim
            · have hij : i ≠ j := fun h => h1 (by rw [h])
              rw [if_neg hij]
              exact Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun b _ => by
                by_cases ha : (e2 i).1 = a
                · have : a ≠ (e2 j).1 := fun h => h1 (ha.trans h)
                  simp [this]
                · simp [ha]))
          inv_to := fun i j => by
            rw [← e2.symm.sum_comp, Fintype.sum_prod_type]
            simp only [Equiv.apply_symm_apply]
            by_cases h1 : (e1 i).1 = (e1 j).1
            · rw [Finset.sum_eq_single (e1 i).1]
              · simp only [↓reduceIte, h1]
                rw [iso.inv_to]
                by_cases hij : i = j
                · subst hij; simp
                · rw [if_neg hij]
                  have h2 : (e1 i).2 ≠ (e1 j).2 := fun h2 => hij (e1.injective (Prod.ext h1 h2))
                  rw [if_neg h2]
              · intro a _ ha; exact Finset.sum_eq_zero (fun _ _ => by simp [Ne.symm ha])
              · intro h; exact (h (Finset.mem_univ _)).elim
            · have hij : i ≠ j := fun h => h1 (by rw [h])
              rw [if_neg hij]
              exact Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun b _ => by
                by_cases ha : (e1 i).1 = a
                · have : a ≠ (e1 j).1 := fun h => h1 (ha.trans h)
                  simp [this]
                · simp [ha]))
          map_one := fun j => by
            rw [← e1.symm.sum_comp, Fintype.sum_prod_type]
            simp only [Equiv.apply_symm_apply]
            rw [Finset.sum_eq_single (e2 j).1]
            · simp only [↓reduceIte]
              have hone : ∀ b : Fin (tensorAlg B₁.toFreeAlg (matAlg R d₁ hd₁)).rank,
                  (tensorAlg (A.tensor B₁).toFreeAlg (matAlg R d₁ hd₁)).one (e1.symm ((e2 j).1, b)) =
                  A.one (e2 j).1 * (tensorAlg B₁.toFreeAlg (matAlg R d₁ hd₁)).one b := by
                intro b
                have h1 : e1.symm ((e2 j).1, b) =
                    finProdFinEquiv (finProdFinEquiv ((e2 j).1, (finProdFinEquiv.symm b).1),
                      (finProdFinEquiv.symm b).2) := rfl
                rw [h1]
                simp only [tensorAlg, AzumayaAlg.tensor, Equiv.symm_apply_apply, mul_assoc]
              simp_rw [hone]
              have hpull :
                  (∑ b : Fin (tensorAlg B₁.toFreeAlg (matAlg R d₁ hd₁)).rank,
                    iso.toMat (e2 j).2 b *
                    (A.one (e2 j).1 * (tensorAlg B₁.toFreeAlg (matAlg R d₁ hd₁)).one b)) =
                  A.one (e2 j).1 *
                  (∑ b : Fin (tensorAlg B₁.toFreeAlg (matAlg R d₁ hd₁)).rank,
                    iso.toMat (e2 j).2 b * (tensorAlg B₁.toFreeAlg (matAlg R d₁ hd₁)).one b) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun b _ => mul_left_comm _ _ _)
              rw [hpull, iso.map_one]
              have h2 : e2 j = ((finProdFinEquiv.symm (finProdFinEquiv.symm j).1).1,
                  finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm j).1).2,
                    (finProdFinEquiv.symm j).2)) := rfl
              rw [h2]
              simp only [tensorAlg, AzumayaAlg.tensor, Equiv.symm_apply_apply, mul_assoc]; rfl
            · intro a _ ha; exact Finset.sum_eq_zero (fun _ _ => by simp [Ne.symm ha])
            · intro h; exact (h (Finset.mem_univ _)).elim
          map_mul := fun a b l => by
            rw [← e1.symm.sum_comp, Fintype.sum_prod_type]
            simp only [Equiv.apply_symm_apply]
            rw [Finset.sum_eq_single (e2 l).1]
            · simp only [↓reduceIte]
              have hmul1 : ∀ x : Fin (tensorAlg B₁.toFreeAlg (matAlg R d₁ hd₁)).rank,
                  (tensorAlg (A.tensor B₁).toFreeAlg (matAlg R d₁ hd₁)).mul a b (e1.symm ((e2 l).1, x)) =
                  A.mul (e1 a).1 (e1 b).1 (e2 l).1 *
                  (tensorAlg B₁.toFreeAlg (matAlg R d₁ hd₁)).mul (e1 a).2 (e1 b).2 x := by
                intro x
                have h1 : ∀ z, e1 z = ((finProdFinEquiv.symm (finProdFinEquiv.symm z).1).1,
                    finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm z).1).2,
                      (finProdFinEquiv.symm z).2)) := fun _ => rfl
                have h1s : e1.symm ((e2 l).1, x) =
                    finProdFinEquiv (finProdFinEquiv ((e2 l).1, (finProdFinEquiv.symm x).1),
                      (finProdFinEquiv.symm x).2) := rfl
                rw [h1 a, h1 b, h1s]
                simp only [tensorAlg, AzumayaAlg.tensor, Equiv.symm_apply_apply, mul_assoc]; rfl
              simp_rw [hmul1]
              have hL :
                  (∑ x : Fin (tensorAlg B₁.toFreeAlg (matAlg R d₁ hd₁)).rank,
                    iso.toMat (e2 l).2 x *
                    (A.mul (e1 a).1 (e1 b).1 (e2 l).1 *
                    (tensorAlg B₁.toFreeAlg (matAlg R d₁ hd₁)).mul (e1 a).2 (e1 b).2 x)) =
                  A.mul (e1 a).1 (e1 b).1 (e2 l).1 *
                  (∑ x : Fin (tensorAlg B₁.toFreeAlg (matAlg R d₁ hd₁)).rank,
                    iso.toMat (e2 l).2 x *
                    (tensorAlg B₁.toFreeAlg (matAlg R d₁ hd₁)).mul (e1 a).2 (e1 b).2 x) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun x _ => mul_left_comm _ _ _)
              rw [hL, iso.map_mul]
              rw [← e2.symm.sum_comp, Fintype.sum_prod_type]
              simp only [Equiv.apply_symm_apply]
              rw [Finset.sum_eq_single (e1 a).1]
              · simp only [↓reduceIte]
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun p _ => ?_)
                rw [← e2.symm.sum_comp, Fintype.sum_prod_type]
                simp only [Equiv.apply_symm_apply]
                rw [Finset.sum_eq_single (e1 b).1]
                · simp only [↓reduceIte]
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl (fun q _ => ?_)
                  have hmul2 :
                      (tensorAlg (A.tensor B₂).toFreeAlg (matAlg R d₂ hd₂)).mul
                        (e2.symm ((e1 a).1, p)) (e2.symm ((e1 b).1, q)) l =
                      A.mul (e1 a).1 (e1 b).1 (e2 l).1 *
                      (tensorAlg B₂.toFreeAlg (matAlg R d₂ hd₂)).mul p q (e2 l).2 := by
                    have h2 : e2 l = ((finProdFinEquiv.symm (finProdFinEquiv.symm l).1).1,
                        finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm l).1).2,
                          (finProdFinEquiv.symm l).2)) := rfl
                    have h2s : ∀ r, e2.symm r =
                        finProdFinEquiv (finProdFinEquiv (r.1, (finProdFinEquiv.symm r.2).1),
                          (finProdFinEquiv.symm r.2).2) := fun _ => rfl
                    rw [h2, h2s, h2s]
                    simp only [tensorAlg, AzumayaAlg.tensor, Equiv.symm_apply_apply, mul_assoc]; rfl
                  rw [hmul2, mul_left_comm, mul_assoc]
                · intro r _ hr; exact Finset.sum_eq_zero (fun _ _ => by simp [hr])
                · intro h; exact (h (Finset.mem_univ _)).elim
              · intro r _ hr
                exact Finset.sum_eq_zero (fun _ _ => Finset.sum_eq_zero (fun _ _ => by simp [hr]))
              · intro h; exact (h (Finset.mem_univ _)).elim
            · intro r _ hr; exact Finset.sum_eq_zero (fun _ _ => by simp [Ne.symm hr])
            · intro h; exact (h (Finset.mem_univ _)).elim
        }⟩⟩) y) (fun A₁ A₂ hA => by
      refine Quot.inductionOn y (fun B => ?_)
      apply Quot.sound
      rcases hA with ⟨d₁, d₂, hd₁, hd₂, ⟨iso⟩⟩
      let e1 : Fin (tensorAlg (A₁.tensor B).toFreeAlg (matAlg R d₁ hd₁)).rank ≃
          Fin B.rank × Fin (tensorAlg A₁.toFreeAlg (matAlg R d₁ hd₁)).rank :=
        { toFun := fun i =>
            ((finProdFinEquiv.symm (finProdFinEquiv.symm i).1).2,
             finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm i).1).1,
                              (finProdFinEquiv.symm i).2))
          invFun := fun p =>
            finProdFinEquiv (finProdFinEquiv ((finProdFinEquiv.symm p.2).1, p.1),
                             (finProdFinEquiv.symm p.2).2)
          left_inv := fun i => by
            simp only [Equiv.symm_apply_apply, Prod.mk.eta]
            have h1 : finProdFinEquiv (finProdFinEquiv.symm (finProdFinEquiv.symm i).1) =
                (finProdFinEquiv.symm i).1 := finProdFinEquiv.apply_symm_apply _
            rw [h1]
            exact finProdFinEquiv.apply_symm_apply i
          right_inv := fun ⟨b, a⟩ => by
            simp only [Equiv.symm_apply_apply, Prod.mk.eta]
            exact Prod.ext rfl (finProdFinEquiv.apply_symm_apply a) }
      let e2 : Fin (tensorAlg (A₂.tensor B).toFreeAlg (matAlg R d₂ hd₂)).rank ≃
          Fin B.rank × Fin (tensorAlg A₂.toFreeAlg (matAlg R d₂ hd₂)).rank :=
        { toFun := fun i =>
            ((finProdFinEquiv.symm (finProdFinEquiv.symm i).1).2,
             finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm i).1).1,
                              (finProdFinEquiv.symm i).2))
          invFun := fun p =>
            finProdFinEquiv (finProdFinEquiv ((finProdFinEquiv.symm p.2).1, p.1),
                             (finProdFinEquiv.symm p.2).2)
          left_inv := fun i => by
            simp only [Equiv.symm_apply_apply, Prod.mk.eta]
            have h1 : finProdFinEquiv (finProdFinEquiv.symm (finProdFinEquiv.symm i).1) =
                (finProdFinEquiv.symm i).1 := finProdFinEquiv.apply_symm_apply _
            rw [h1]
            exact finProdFinEquiv.apply_symm_apply i
          right_inv := fun ⟨b, a⟩ => by
            simp only [Equiv.symm_apply_apply, Prod.mk.eta]
            exact Prod.ext rfl (finProdFinEquiv.apply_symm_apply a) }
      refine ⟨d₁, d₂, hd₁, hd₂, ⟨{
        toMat := fun i j => if (e2 i).1 = (e1 j).1 then iso.toMat (e2 i).2 (e1 j).2 else 0
        invMat := fun i j => if (e1 i).1 = (e2 j).1 then iso.invMat (e1 i).2 (e2 j).2 else 0
        to_inv := fun i j => by
          rw [← e1.symm.sum_comp, Fintype.sum_prod_type]
          simp only [Equiv.apply_symm_apply]
          by_cases h1 : (e2 i).1 = (e2 j).1
          · rw [Finset.sum_eq_single (e2 i).1]
            · simp only [↓reduceIte, h1]
              rw [iso.to_inv]
              by_cases hij : i = j
              · subst hij; simp
              · rw [if_neg hij]
                have h2 : (e2 i).2 ≠ (e2 j).2 := fun h2 => hij (e2.injective (Prod.ext h1 h2))
                rw [if_neg h2]
            · intro a _ ha; exact Finset.sum_eq_zero (fun _ _ => by simp [Ne.symm ha])
            · intro h; exact (h (Finset.mem_univ _)).elim
          · have hij : i ≠ j := fun h => h1 (by rw [h])
            rw [if_neg hij]
            exact Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun b _ => by
              by_cases ha : (e2 i).1 = a
              · have : a ≠ (e2 j).1 := fun h => h1 (ha.trans h)
                simp [this]
              · simp [ha]))
        inv_to := fun i j => by
          rw [← e2.symm.sum_comp, Fintype.sum_prod_type]
          simp only [Equiv.apply_symm_apply]
          by_cases h1 : (e1 i).1 = (e1 j).1
          · rw [Finset.sum_eq_single (e1 i).1]
            · simp only [↓reduceIte, h1]
              rw [iso.inv_to]
              by_cases hij : i = j
              · subst hij; simp
              · rw [if_neg hij]
                have h2 : (e1 i).2 ≠ (e1 j).2 := fun h2 => hij (e1.injective (Prod.ext h1 h2))
                rw [if_neg h2]
            · intro a _ ha; exact Finset.sum_eq_zero (fun _ _ => by simp [Ne.symm ha])
            · intro h; exact (h (Finset.mem_univ _)).elim
          · have hij : i ≠ j := fun h => h1 (by rw [h])
            rw [if_neg hij]
            exact Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun b _ => by
              by_cases ha : (e1 i).1 = a
              · have : a ≠ (e1 j).1 := fun h => h1 (ha.trans h)
                simp [this]
              · simp [ha]))
        map_one := fun j => by
          rw [← e1.symm.sum_comp, Fintype.sum_prod_type]
          simp only [Equiv.apply_symm_apply]
          rw [Finset.sum_eq_single (e2 j).1]
          · simp only [↓reduceIte]
            have hone : ∀ b : Fin (tensorAlg A₁.toFreeAlg (matAlg R d₁ hd₁)).rank,
                (tensorAlg (A₁.tensor B).toFreeAlg (matAlg R d₁ hd₁)).one (e1.symm ((e2 j).1, b)) =
                B.one (e2 j).1 * (tensorAlg A₁.toFreeAlg (matAlg R d₁ hd₁)).one b := by
              intro b
              have h1s : e1.symm ((e2 j).1, b) =
                  finProdFinEquiv (finProdFinEquiv ((finProdFinEquiv.symm b).1, (e2 j).1),
                    (finProdFinEquiv.symm b).2) := rfl
              rw [h1s]
              simp only [tensorAlg, AzumayaAlg.tensor, Equiv.symm_apply_apply]
              rw [mul_assoc, mul_left_comm]
            simp_rw [hone]
            have hpull :
                (∑ b : Fin (tensorAlg A₁.toFreeAlg (matAlg R d₁ hd₁)).rank,
                  iso.toMat (e2 j).2 b *
                  (B.one (e2 j).1 * (tensorAlg A₁.toFreeAlg (matAlg R d₁ hd₁)).one b)) =
                B.one (e2 j).1 *
                (∑ b : Fin (tensorAlg A₁.toFreeAlg (matAlg R d₁ hd₁)).rank,
                  iso.toMat (e2 j).2 b * (tensorAlg A₁.toFreeAlg (matAlg R d₁ hd₁)).one b) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun b _ => mul_left_comm _ _ _)
            rw [hpull, iso.map_one]
            have h2 : e2 j = ((finProdFinEquiv.symm (finProdFinEquiv.symm j).1).2,
                finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm j).1).1,
                  (finProdFinEquiv.symm j).2)) := rfl
            rw [h2]
            simp only [tensorAlg, AzumayaAlg.tensor, Equiv.symm_apply_apply]
            rw [mul_left_comm]; exact (mul_assoc _ _ _).symm
          · intro a _ ha; exact Finset.sum_eq_zero (fun _ _ => by simp [Ne.symm ha])
          · intro h; exact (h (Finset.mem_univ _)).elim
        map_mul := fun a b l => by
          rw [← e1.symm.sum_comp, Fintype.sum_prod_type]
          simp only [Equiv.apply_symm_apply]
          rw [Finset.sum_eq_single (e2 l).1]
          · simp only [↓reduceIte]
            have hmul1 : ∀ x : Fin (tensorAlg A₁.toFreeAlg (matAlg R d₁ hd₁)).rank,
                (tensorAlg (A₁.tensor B).toFreeAlg (matAlg R d₁ hd₁)).mul a b (e1.symm ((e2 l).1, x)) =
                B.mul (e1 a).1 (e1 b).1 (e2 l).1 *
                (tensorAlg A₁.toFreeAlg (matAlg R d₁ hd₁)).mul (e1 a).2 (e1 b).2 x := by
              intro x
              have h1 : ∀ z, e1 z = ((finProdFinEquiv.symm (finProdFinEquiv.symm z).1).2,
                  finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm z).1).1,
                    (finProdFinEquiv.symm z).2)) := fun _ => rfl
              have h1s : e1.symm ((e2 l).1, x) =
                  finProdFinEquiv (finProdFinEquiv ((finProdFinEquiv.symm x).1, (e2 l).1),
                    (finProdFinEquiv.symm x).2) := rfl
              rw [h1 a, h1 b, h1s]
              simp only [tensorAlg, AzumayaAlg.tensor, Equiv.symm_apply_apply]
              rw [mul_assoc, mul_left_comm]; rfl
            simp_rw [hmul1]
            have hL :
                (∑ x : Fin (tensorAlg A₁.toFreeAlg (matAlg R d₁ hd₁)).rank,
                  iso.toMat (e2 l).2 x *
                  (B.mul (e1 a).1 (e1 b).1 (e2 l).1 *
                  (tensorAlg A₁.toFreeAlg (matAlg R d₁ hd₁)).mul (e1 a).2 (e1 b).2 x)) =
                B.mul (e1 a).1 (e1 b).1 (e2 l).1 *
                (∑ x : Fin (tensorAlg A₁.toFreeAlg (matAlg R d₁ hd₁)).rank,
                  iso.toMat (e2 l).2 x *
                  (tensorAlg A₁.toFreeAlg (matAlg R d₁ hd₁)).mul (e1 a).2 (e1 b).2 x) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun x _ => mul_left_comm _ _ _)
            rw [hL, iso.map_mul]
            rw [← e2.symm.sum_comp, Fintype.sum_prod_type]
            simp only [Equiv.apply_symm_apply]
            rw [Finset.sum_eq_single (e1 a).1]
            · simp only [↓reduceIte]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun p _ => ?_)
              rw [← e2.symm.sum_comp, Fintype.sum_prod_type]
              simp only [Equiv.apply_symm_apply]
              rw [Finset.sum_eq_single (e1 b).1]
              · simp only [↓reduceIte]
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun q _ => ?_)
                have hmul2 :
                    (tensorAlg (A₂.tensor B).toFreeAlg (matAlg R d₂ hd₂)).mul
                      (e2.symm ((e1 a).1, p)) (e2.symm ((e1 b).1, q)) l =
                    B.mul (e1 a).1 (e1 b).1 (e2 l).1 *
                    (tensorAlg A₂.toFreeAlg (matAlg R d₂ hd₂)).mul p q (e2 l).2 := by
                  have h2 : e2 l = ((finProdFinEquiv.symm (finProdFinEquiv.symm l).1).2,
                      finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm l).1).1,
                        (finProdFinEquiv.symm l).2)) := rfl
                  have h2s : ∀ r, e2.symm r =
                      finProdFinEquiv (finProdFinEquiv ((finProdFinEquiv.symm r.2).1, r.1),
                        (finProdFinEquiv.symm r.2).2) := fun _ => rfl
                  rw [h2, h2s, h2s]
                  simp only [tensorAlg, AzumayaAlg.tensor, Equiv.symm_apply_apply]
                  rw [mul_assoc, mul_left_comm]; rfl
                rw [hmul2, mul_left_comm, mul_assoc]
              · intro r _ hr; exact Finset.sum_eq_zero (fun _ _ => by simp [hr])
              · intro h; exact (h (Finset.mem_univ _)).elim
            · intro r _ hr
              exact Finset.sum_eq_zero (fun _ _ => Finset.sum_eq_zero (fun _ _ => by simp [hr]))
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro r _ hr; exact Finset.sum_eq_zero (fun _ _ => by simp [Ne.symm hr])
          · intro h; exact (h (Finset.mem_univ _)).elim
      }⟩⟩) x

/-- A subcategory of affine `k`-varieties: objects carry commutative `k`-algebras `ring X`
(representing `X = Spec(ring X)`), and morphisms `Hom X Y` act contravariantly on
coordinate rings via `comap f : ring Y →+* ring X`. -/
structure AffSubcat (k : Type u) [CommRing k] where
  Obj : Type (u + 1)
  ring : Obj → Type u
  commRing : ∀ X, CommRing (ring X)
  Hom : Obj → Obj → Type u
  comap : ∀ {X Y}, Hom X Y → (letI := commRing Y; letI := commRing X; ring Y →+* ring X)

/-- A functorial Brauer class on a subcategory `C` of affine `k`-varieties: a choice of
`c_X ∈ Br(X)` for every `X ∈ C` satisfying `c_X = f* c_Y` for all morphisms `f : X → Y` in `C`. -/
structure FunctorialBrauerClass {k : Type u} [CommRing k] (C : AffSubcat k) where
  val : ∀ X : C.Obj, @BrauerGroup (C.ring X) (C.commRing X)
  natural : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    val X = @BrauerGroup.pullback (C.ring Y) (C.ring X) (C.commRing Y) (C.commRing X)
      (C.comap f) (val Y)

/-- Coordinate ring `k[x^{±1}, y^{±1}]` of the 2-dimensional algebraic torus `G_m^2` over `k`. -/
abbrev LaurentPoly2 (k : Type u) [CommRing k] : Type u :=
  AddMonoidAlgebra k (ℤ × ℤ)

/-- An affine `k`-variety equipped with a pair of invertible regular functions `(u, v)`,
equivalently an object of the slice category `Aff_k / G_m^2`. -/
structure PairUnitObj (k : Type u) [CommRing k] where
  R : Type u
  commRing : CommRing R
  algebraMap : letI := commRing; k →+* R
  u : R
  uInv : R
  u_mul_inv : letI := commRing; u * uInv = 1
  v : R
  vInv : R
  v_mul_inv : letI := commRing; v * vInv = 1

/-- Morphism in `Aff_k / G_m^2`: a `k`-algebra map on coordinate rings preserving `(u, v)`. -/
structure PairUnitHom {k : Type u} [CommRing k] (X Y : PairUnitObj k) where
  comap : letI := Y.commRing; letI := X.commRing; Y.R →+* X.R
  map_u : comap Y.u = X.u
  map_v : comap Y.v = X.v

/-- The subcategory `Aff_k / G_m^2` of affine `k`-varieties equipped with a morphism to `G_m^2`. -/
def pairUnitSubcat (k : Type u) [CommRing k] : AffSubcat k where
  Obj := PairUnitObj k
  ring X := X.R
  commRing X := X.commRing
  Hom X Y := PairUnitHom X Y
  comap f := f.comap

/-- The 2-torus `G_m^2 = Spec(k[x^{±1}, y^{±1}])` as an object of `Aff_k / G_m^2`. -/
noncomputable def torus2 (k : Type u) [CommRing k] : PairUnitObj k where
  R := LaurentPoly2 k
  commRing := inferInstance
  algebraMap := AddMonoidAlgebra.singleZeroRingHom
  u := AddMonoidAlgebra.single (1, 0) 1
  uInv := AddMonoidAlgebra.single (-1, 0) 1
  u_mul_inv := by
    rw [AddMonoidAlgebra.single_mul_single]
    have h0 : ((1 : ℤ), (0 : ℤ)) + (-1, 0) = (0 : ℤ × ℤ) := by decide
    rw [h0, mul_one, AddMonoidAlgebra.one_def]
  v := AddMonoidAlgebra.single (0, 1) 1
  vInv := AddMonoidAlgebra.single (0, -1) 1
  v_mul_inv := by
    rw [AddMonoidAlgebra.single_mul_single]
    have h0 : ((0 : ℤ), (1 : ℤ)) + (0, -1) = (0 : ℤ × ℤ) := by decide
    rw [h0, mul_one, AddMonoidAlgebra.one_def]

/-- Main theorem for `mo-250441` (*Functorial classes in Brauer group*):
Over any field `k`:
1. The Brauer group `Br(R)` of finite free Azumaya `R`-algebras is an abelian group
   (associative, commutative, unital, with `[A^op]` inverse to `[A]`).
2. On any subcategory `C` of affine `k`-varieties containing `Spec(k)` as a terminal object,
   every functorial Brauer class is uniquely pulled back from `Br(k)`; in particular,
   whenever `Br(k)` is trivial (e.g. `k = ℂ`), every functorial Brauer class on `C` is trivial.
3. Whenever `char(k) ≠ 2` (in particular in characteristic `0`, even when `Br(k)` is trivial),
   the slice subcategory `Aff_k / G_m^2` of affine `k`-varieties equipped with a pair of
   invertible regular functions admits a non-trivial 2-torsion functorial Brauer class
   (the quaternion symbol class `[(u, v)]`), which is non-trivial on `G_m^2 = Spec(k[x^{±1}, y^{±1}])`. -/
theorem main :
    ∀ (k : Type u) [Field k],
      (∀ (R : Type u) [CommRing R] (A B C : AzumayaAlg R),
        BrauerGroup.mul (BrauerGroup.mul (BrauerGroup.mk A) (BrauerGroup.mk B)) (BrauerGroup.mk C) =
          BrauerGroup.mul (BrauerGroup.mk A) (BrauerGroup.mul (BrauerGroup.mk B) (BrauerGroup.mk C)) ∧
        BrauerGroup.mul (BrauerGroup.mk A) (BrauerGroup.mk B) =
          BrauerGroup.mul (BrauerGroup.mk B) (BrauerGroup.mk A) ∧
        BrauerGroup.mul (BrauerGroup.mk A) (BrauerGroup.trivial R) = BrauerGroup.mk A ∧
        BrauerGroup.mul (BrauerGroup.mk A) (BrauerGroup.mk A.op) = BrauerGroup.trivial R) ∧
      (∀ (C : AffSubcat k) (pt : C.Obj)
          (e : letI := C.commRing pt; C.ring pt ≃+* k)
          (toPt : ∀ X : C.Obj, C.Hom X pt)
          (c : FunctorialBrauerClass C),
          (∀ X : C.Obj,
            letI := C.commRing pt
            letI := C.commRing X
            c.val X = BrauerGroup.pullback
              ((C.comap (toPt X)).comp e.symm.toRingHom)
              (BrauerGroup.pullback e.toRingHom (c.val pt))) ∧
          ((∀ α : BrauerGroup k, α = BrauerGroup.trivial k) →
            ∀ X : C.Obj, c.val X = @BrauerGroup.trivial (C.ring X) (C.commRing X))) ∧
      ((2 : k) ≠ 0 →
        ∃ c : FunctorialBrauerClass (pairUnitSubcat k),
          (∀ X : PairUnitObj k,
            @BrauerGroup.mul X.R X.commRing (c.val X) (c.val X) =
              @BrauerGroup.trivial X.R X.commRing) ∧
          c.val (torus2 k) ≠ BrauerGroup.trivial (LaurentPoly2 k)) := by
  sorry

end OMA.S_mo_250441
