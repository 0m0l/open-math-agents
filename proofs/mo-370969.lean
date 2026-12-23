import OMAStatements.S_mo_370969
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_370969.Pf

open Matrix

theorem powinj (p : ℕ) [hp : Fact p.Prime] {L : Type*} [Field L] [CharP L p] (k : ℕ)
    {x z : L} (h : x ^ p ^ k = z ^ p ^ k) : x = z := by
  have h0 : (x - z) ^ p ^ k = 0 := by rw [sub_pow_char_pow, h, sub_self]
  exact sub_eq_zero.1 ((pow_eq_zero_iff (pow_ne_zero _ hp.out.ne_zero)).1 h0)

theorem lin {L : Type*} [Field L] {n : ℕ} (M : Matrix (Fin n) (Fin n) L) (c : Fin n → L) :
    (∃! y : Fin n → L, M *ᵥ y = c) ↔ M.det ≠ 0 := by
  constructor
  · rintro ⟨y, hy, huniq⟩ hdet
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
    have h1 : M *ᵥ (y + v) = c := by rw [Matrix.mulVec_add, hy, hv, add_zero]
    have h2 := huniq (y + v) h1
    apply hv0
    have : y + v = y + 0 := by rw [h2, add_zero]
    exact add_left_cancel this
  · intro hdet
    have hu : IsUnit M.det := isUnit_iff_ne_zero.2 hdet
    refine ⟨M⁻¹ *ᵥ c, ?_, ?_⟩
    · show M *ᵥ (M⁻¹ *ᵥ c) = c
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
    · intro y hy
      show y = M⁻¹ *ᵥ c
      rw [← hy, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]

theorem main_proof (p : ℕ) [hp : Fact p.Prime] (K : Type*) [Field K] [CharP K p]
    (L : Type*) [Field L] [Algebra K L] [IsAlgClosure K L]
    (n : ℕ) (a : Matrix (Fin n) (Fin n) K) (b : Fin n → K) :
    (∃! x : Fin n → L, ∀ i : Fin n,
        ∑ j, algebraMap K L (a i j) * x j ^ p ^ (i : ℕ) = algebraMap K L (b i)) ↔
      (Matrix.of fun i j : Fin n => a i j ^ p ^ (n - 1 - (i : ℕ))).det ≠ 0 := by
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed K
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  set N := n - 1 with hN
  set M : Matrix (Fin n) (Fin n) K := Matrix.of fun i j : Fin n => a i j ^ p ^ (N - (i : ℕ))
    with hM
  set c : Fin n → L := fun i => algebraMap K L (b i ^ p ^ (N - (i : ℕ))) with hc
  have hiN : ∀ i : Fin n, (i : ℕ) + (N - i) = N := fun i => by
    have := i.2; omega
  have hrow : ∀ (x : Fin n → L) (i : Fin n),
      (∑ j, algebraMap K L (a i j) * x j ^ p ^ (i : ℕ)) ^ p ^ (N - (i : ℕ)) =
        ((algebraMap K L).mapMatrix M *ᵥ fun j => x j ^ p ^ N) i := by
    intro x i
    rw [sum_pow_char_pow]
    simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, hM,
      Matrix.of_apply, map_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, ← pow_mul, ← pow_add, hiN i]
  have hsys : ∀ x : Fin n → L, (∀ i : Fin n,
        ∑ j, algebraMap K L (a i j) * x j ^ p ^ (i : ℕ) = algebraMap K L (b i)) ↔
      (algebraMap K L).mapMatrix M *ᵥ (fun j => x j ^ p ^ N) = c := by
    intro x
    rw [funext_iff]
    refine forall_congr' fun i => ?_
    rw [← hrow x i, hc]
    simp only [map_pow]
    constructor
    · intro h; rw [h]
    · intro h; exact powinj p (N - (i : ℕ)) h
  have hbij : Function.Bijective (fun (x : Fin n → L) => fun j => x j ^ p ^ N) := by
    constructor
    · intro x z h
      funext j
      exact powinj p N (congrFun h j)
    · intro y
      refine ⟨fun j => Classical.choose (IsAlgClosed.exists_pow_nat_eq (y j)
        (pow_pos hp.out.pos N)), ?_⟩
      funext j
      exact Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (y j) (pow_pos hp.out.pos N))
  rw [existsUnique_congr hsys]
  rw [← hbij.existsUnique_iff (p := fun y => (algebraMap K L).mapMatrix M *ᵥ y = c)]
  rw [lin, ← RingHom.map_det, map_ne_zero]

theorem testMatrix_eq (p : ℕ) {K : Type*} [Field K] {n : ℕ} (a : Matrix (Fin n) (Fin n) K) :
    testMatrix p a = Matrix.of fun i j : Fin n => a i j ^ p ^ (n - 1 - (i : ℕ)) := by
  ext i j
  simp only [testMatrix, Matrix.of_apply, Fin.val_rev]
  congr 2
  omega

end OMA.S_mo_370969.Pf

theorem OMA.solution : type_of% @OMA.S_mo_370969.main := by
  intro p _ K _ _ L _ _ _ n a b
  rw [OMA.S_mo_370969.Pf.testMatrix_eq]
  exact OMA.S_mo_370969.Pf.main_proof p K L n a b
