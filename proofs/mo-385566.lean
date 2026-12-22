import OMAStatements.S_mo_385566
import Mathlib

namespace MO385566Aux

open Matrix

section Part1

variable {n : ℕ}

/-- Linear-pencil representation: `p = -(u ⬝ w)` with `D *ᵥ w = v`, `det D = 1`,
`D` affine-linear, `u`, `v` constant. -/
def Good (p : MvPolynomial (Fin n) ℚ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (D : Matrix ι ι (MvPolynomial (Fin n) ℚ))
    (u v w : ι → MvPolynomial (Fin n) ℚ),
    (∀ i j, (D i j).totalDegree ≤ 1) ∧ (∀ i, (u i).totalDegree ≤ 0) ∧
    (∀ i, (v i).totalDegree ≤ 0) ∧ D.det = 1 ∧ D *ᵥ w = v ∧ p = -(u ⬝ᵥ w)

theorem good_C (a : ℚ) : Good (MvPolynomial.C a : MvPolynomial (Fin n) ℚ) := by
  refine ⟨Unit, inferInstance, inferInstance, 1, fun _ => 1, fun _ => -MvPolynomial.C a,
    fun _ => -MvPolynomial.C a, ?_, ?_, ?_, by simp, by simp, ?_⟩
  · intro i j; rw [Matrix.one_apply]; split_ifs <;> simp
  · intro i; simp
  · intro i; simp [MvPolynomial.totalDegree_neg]
  · simp [dotProduct]

theorem good_add (p q : MvPolynomial (Fin n) ℚ) (hp : Good p) (hq : Good q) : Good (p + q) := by
  obtain ⟨ι, _, _, D, u, v, w, hD, hu, hv, hdet, hw, rfl⟩ := hp
  obtain ⟨κ, _, _, D', u', v', w', hD', hu', hv', hdet', hw', rfl⟩ := hq
  refine ⟨ι ⊕ κ, inferInstance, inferInstance, Matrix.fromBlocks D 0 0 D', Sum.elim u u',
    Sum.elim v v', Sum.elim w w', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (i | i) (j | j) <;> simp [hD, hD']
  · rintro (i | i) <;> simp [hu, hu']
  · rintro (i | i) <;> simp [hv, hv']
  · rw [Matrix.det_fromBlocks_zero₂₁, hdet, hdet', one_mul]
  · rw [Matrix.fromBlocks_mulVec]
    ext (i | i) <;> simp [hw, hw']
  · simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    ring

theorem good_mul_X (p : MvPolynomial (Fin n) ℚ) (k : Fin n) (hp : Good p) :
    Good (p * MvPolynomial.X k) := by
  obtain ⟨ι, _, _, D, u, v, w, hD, hu, hv, hdet, hw, rfl⟩ := hp
  refine ⟨ι ⊕ Unit, inferInstance, inferInstance,
    Matrix.fromBlocks D (Matrix.of fun i (_ : Unit) => v i * MvPolynomial.X k) 0 1,
    Sum.elim u 0, Sum.elim 0 (fun _ => -1),
    Sum.elim (fun i => w i * MvPolynomial.X k) (fun _ => -1), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (i | i) (j | j)
    · simp [hD]
    · simp only [Matrix.fromBlocks_apply₁₂, Matrix.of_apply]
      calc (v i * MvPolynomial.X k).totalDegree
          ≤ (v i).totalDegree + (MvPolynomial.X k : MvPolynomial (Fin n) ℚ).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
        _ ≤ 0 + 1 := add_le_add (hv i) (by simp)
        _ = 1 := by norm_num
    · simp
    · simp [Matrix.one_apply]
  · rintro (i | i) <;> simp [hu]
  · rintro (i | i) <;> simp [MvPolynomial.totalDegree_neg]
  · rw [Matrix.det_fromBlocks_zero₂₁, hdet, Matrix.det_one, one_mul]
  · rw [Matrix.fromBlocks_mulVec]
    funext x
    rcases x with i | i
    · have e := congrFun hw i
      simp only [Matrix.mulVec, dotProduct] at e
      simp [Matrix.mulVec, dotProduct, ← mul_assoc, ← Finset.sum_mul, e]
    · simp [Matrix.mulVec, dotProduct]
  · simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
      zero_mul, Finset.sum_const_zero, add_zero]
    rw [neg_mul, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring

theorem good_all (p : MvPolynomial (Fin n) ℚ) : Good p :=
  MvPolynomial.induction_on p good_C good_add (fun p k hp => good_mul_X p k hp)

theorem part1 (p : MvPolynomial (Fin n) ℚ) :
    ∃ (m : ℕ) (L : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) ℚ)),
      (∀ i j, (L i j).totalDegree ≤ 1) ∧ L.det = p := by
  obtain ⟨ι, _, _, D, u, v, w, hD, hu, hv, hdet, hw, rfl⟩ := good_all p
  let L : Matrix (ι ⊕ Unit) (ι ⊕ Unit) (MvPolynomial (Fin n) ℚ) :=
    Matrix.fromBlocks D (Matrix.of fun i (_ : Unit) => v i) (Matrix.of fun (_ : Unit) j => u j) 0
  let K : Matrix (ι ⊕ Unit) (ι ⊕ Unit) (MvPolynomial (Fin n) ℚ) :=
    Matrix.fromBlocks 1 (Matrix.of fun i (_ : Unit) => -w i) 0 1
  have hK : K.det = 1 := by
    simp only [K]
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, one_mul]
  have hLK : L * K = Matrix.fromBlocks D 0 (Matrix.of fun (_ : Unit) j => u j)
      (Matrix.of fun (_ : Unit) (_ : Unit) => -(u ⬝ᵥ w)) := by
    simp only [L, K, Matrix.fromBlocks_multiply]
    congr 1
    · simp
    · ext i x
      have e := congrFun hw i
      simp only [Matrix.mulVec, dotProduct] at e
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply,
        Fintype.sum_unique, Matrix.one_apply_eq]
      rw [← e]
      simp [Finset.sum_neg_distrib, mul_neg]
    · simp
    · ext x y
      simp [Matrix.mul_apply, dotProduct, mul_neg, Finset.sum_neg_distrib]
  have hL : L.det = -(u ⬝ᵥ w) := by
    have h1 := congrArg Matrix.det hLK
    rw [Matrix.det_mul, hK, mul_one, Matrix.det_fromBlocks_zero₁₂, hdet, one_mul] at h1
    rw [h1]
    simp [Matrix.det_unique]
  let e := Fintype.equivFin (ι ⊕ Unit)
  refine ⟨Fintype.card (ι ⊕ Unit), Matrix.reindex e e L, ?_, ?_⟩
  · intro i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    rcases e.symm i with (a | a) <;> rcases e.symm j with (b | b)
    · simp [L, hD]
    · have := hv a
      simp [L]; omega
    · have := hu b
      simp [L]; omega
    · simp [L]
  · rw [Matrix.det_reindex_self, hL]

end Part1

section Part2

open Polynomial

variable {R : Type*} [Ring R]

noncomputable def Nm (d n : ℕ) : Matrix (Fin (d + 1) × Fin n) (Fin (d + 1) × Fin n) R[X] :=
  fun p q => if q.1.val = p.1.val + 1 ∧ p.2 = q.2 then X else 0

theorem Nm_pow (d n : ℕ) : ∀ (k : ℕ) (p q : Fin (d + 1) × Fin n),
    ((Nm (R := R) d n) ^ k) p q = if q.1.val = p.1.val + k ∧ p.2 = q.2 then X ^ k else 0 := by
  intro k
  induction k with
  | zero =>
    intro p q
    rw [pow_zero, Matrix.one_apply]
    by_cases h : p = q
    · subst h; simp
    · rw [if_neg h, if_neg]
      rintro ⟨h1, h2⟩
      exact h (Prod.ext (Fin.ext (by omega)) h2)
  | succ k ih =>
    intro p q
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih]
    by_cases h : q.1.val = p.1.val + (k + 1) ∧ p.2 = q.2
    · rw [if_pos h]
      have hlt : p.1.val + k < d + 1 := by have := q.1.isLt; omega
      rw [Finset.sum_eq_single (⟨⟨p.1.val + k, hlt⟩, p.2⟩ : Fin (d + 1) × Fin n)]
      · have e1 : (q.1 : ℕ) = p.1.val + k + 1 := by omega
        simp [Nm, e1, h.2, pow_succ]
      · intro r _ hr
        rw [if_neg, zero_mul]
        rintro ⟨h1, h2⟩
        exact hr (Prod.ext (Fin.ext h1) h2.symm)
      · intro hh; exact absurd (Finset.mem_univ _) hh
    · rw [if_neg h]
      apply Finset.sum_eq_zero
      intro r _
      simp only [Nm]
      split_ifs with h1 h2
      · exfalso; exact h ⟨by omega, h1.2.trans h2.2⟩
      · simp
      · simp
      · simp

theorem Nm_nil (d n : ℕ) : (Nm (R := R) d n) ^ (d + 1) = 0 := by
  ext p q
  rw [Nm_pow, if_neg]
  · rfl
  · rintro ⟨h1, _⟩
    have := q.1.isLt
    omega

theorem part2 (n : ℕ) (P : Matrix (Fin n) (Fin n) R[X]) :
    ∃ (d : ℕ)
        (B : Matrix (Fin n) (Fin (d + 1) × Fin n) R[X])
        (C : Matrix (Fin (d + 1) × Fin n) (Fin n) R[X])
        (D E : Matrix (Fin (d + 1) × Fin n) (Fin (d + 1) × Fin n) R[X]),
        (∀ i j, (B i j).natDegree ≤ 1) ∧
        (∀ i j, (C i j).natDegree ≤ 1) ∧
        (∀ i j, (D i j).natDegree ≤ 1) ∧
        D * E = 1 ∧ E * D = 1 ∧ -(B * E * C) = P := by
  classical
  let d := Finset.univ.sup (fun ac : Fin n × Fin n => (P ac.1 ac.2).natDegree)
  have hdeg : ∀ a c, (P a c).natDegree ≤ d := fun a c =>
    Finset.le_sup (f := fun ac : Fin n × Fin n => (P ac.1 ac.2).natDegree) (Finset.mem_univ (a, c))
  let B : Matrix (Fin n) (Fin (d + 1) × Fin n) R[X] :=
    fun a q => if q.1.val = 0 ∧ a = q.2 then 1 else 0
  let C : Matrix (Fin (d + 1) × Fin n) (Fin n) R[X] :=
    fun q c => -(Polynomial.C ((P q.2 c).coeff q.1.val))
  let N := Nm (R := R) d n
  refine ⟨d, B, C, 1 - N, ∑ k ∈ Finset.range (d + 1), N ^ k, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j; simp only [B]; split_ifs <;> simp
  · intro i j; simp [C]
  · intro i j
    rw [Matrix.sub_apply]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · rw [Matrix.one_apply]; split_ifs <;> simp
    · simp only [N, Nm]; split_ifs
      · exact natDegree_X_le
      · simp
  · rw [mul_neg_geom_sum, Nm_nil, sub_zero]
  · rw [geom_sum_mul_neg, Nm_nil, sub_zero]
  · refine Matrix.ext fun a c => ?_
    rw [Matrix.neg_apply, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
    have hterm : ∀ k ∈ Finset.range (d + 1), (B * N ^ k * C) a c =
        X ^ k * -(Polynomial.C ((P a c).coeff k)) := by
      intro k hk
      have hk' : k < d + 1 := Finset.mem_range.1 hk
      rw [Matrix.mul_apply]
      rw [Finset.sum_eq_single (⟨⟨k, hk'⟩, a⟩ : Fin (d + 1) × Fin n)]
      · rw [Matrix.mul_apply, Finset.sum_eq_single (⟨⟨0, by omega⟩, a⟩ : Fin (d + 1) × Fin n)]
        · simp only [B, C, N, Nm_pow]
          simp
        · intro r _ hr
          simp only [B]
          rw [if_neg, zero_mul]
          rintro ⟨h1, h2⟩
          exact hr (Prod.ext (Fin.ext h1) h2.symm)
        · intro hh; exact absurd (Finset.mem_univ _) hh
      · intro r _ hr
        rw [Matrix.mul_apply, Finset.sum_eq_zero, zero_mul]
        intro s _
        simp only [B, N, Nm_pow]
        split_ifs with h1 h2
        · exfalso
          exact hr (Prod.ext (Fin.ext (show r.1.val = k by omega)) (h1.2.trans h2.2).symm)
        · simp
        · simp
        · simp
      · intro hh; exact absurd (Finset.mem_univ _) hh
    rw [Finset.sum_congr rfl hterm]
    rw [← Finset.sum_neg_distrib]
    conv_rhs => rw [as_sum_range' (P a c) (d + 1) (Nat.lt_succ_of_le (hdeg a c))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_neg, neg_neg, ← C_mul_X_pow_eq_monomial, ← X_pow_mul]

end Part2

end MO385566Aux

theorem OMA.solution : type_of% @OMA.S_mo_385566.main :=
  ⟨fun n p => MO385566Aux.part1 p, fun R _ n P => MO385566Aux.part2 n P⟩
