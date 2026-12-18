import OMAStatements.S_mo_193667
import Mathlib

/-!
Even matrices (entries of parity xor (p i) (p j)) are closed under products and powers, and
the supertranspose reverses products of even matrices (supercommutativity). The subgroup is
cut out by the three conditions. For a nilpotent even X with st X * J = J * (-X), the finite
exponential series is even and st (exp X) * J = J * exp (-X), so exp X lies in the group.
-/

open OMA.S_mo_193667 in
theorem OMA.solution : type_of% @OMA.S_mo_193667.main := by
  intro ι R _ _ _ _ p grade h1 hmul hcomm J
  have E1 : ∀ i j, (1 : Matrix ι ι R) i j ∈ grade (xor (p i) (p j)) := by
    intro i j
    rw [Matrix.one_apply]
    split_ifs with h
    · subst h
      rw [Bool.xor_self]
      exact h1
    · exact Submodule.zero_mem _
  have Emul : ∀ A B : Matrix ι ι R, (∀ i j, A i j ∈ grade (xor (p i) (p j))) →
      (∀ i j, B i j ∈ grade (xor (p i) (p j))) →
      ∀ i j, (A * B) i j ∈ grade (xor (p i) (p j)) := by
    intro A B hA hB i j
    rw [Matrix.mul_apply]
    refine Submodule.sum_mem _ fun k _ => ?_
    have e : xor (xor (p i) (p k)) (xor (p k) (p j)) = xor (p i) (p j) := by
      cases p i <;> cases p k <;> cases p j <;> rfl
    rw [← e]
    exact hmul (hA i k) (hB k j)
  have Epow : ∀ A : Matrix ι ι R, (∀ i j, A i j ∈ grade (xor (p i) (p j))) →
      ∀ n : ℕ, ∀ i j, (A ^ n) i j ∈ grade (xor (p i) (p j)) := by
    intro A hA n
    induction n with
    | zero =>
      rw [pow_zero]
      exact E1
    | succ n ih =>
      rw [pow_succ A n]
      exact Emul _ _ ih hA
  have Eexp : ∀ Y : Matrix ι ι R, (∀ i j, Y i j ∈ grade (xor (p i) (p j))) → ∀ m : ℕ,
      ∀ i j, (∑ k ∈ Finset.range m, ((k.factorial : ℚ))⁻¹ • Y ^ k) i j ∈
        grade (xor (p i) (p j)) := by
    intro Y hY m i j
    rw [Matrix.sum_apply]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [Matrix.smul_apply]
    exact Submodule.smul_mem _ _ (Epow Y hY k i j)
  have ST1 : superTranspose p (1 : Matrix ι ι R) = 1 := by
    ext i j
    simp only [superTranspose, Matrix.one_apply]
    rcases eq_or_ne i j with rfl | h
    · simp
    · simp [h, h.symm]
  let stL : Matrix ι ι R →ₗ[ℚ] Matrix ι ι R :=
    { toFun := superTranspose p
      map_add' := by
        intro A B
        ext i j
        simp only [superTranspose, Matrix.add_apply]
        split_ifs <;> abel
      map_smul' := by
        intro c A
        ext i j
        simp only [superTranspose, Matrix.smul_apply, RingHom.id_apply]
        split_ifs <;> simp }
  have STmul : ∀ A B : Matrix ι ι R, (∀ i j, A i j ∈ grade (xor (p i) (p j))) →
      (∀ i j, B i j ∈ grade (xor (p i) (p j))) →
      superTranspose p (A * B) = superTranspose p B * superTranspose p A := by
    intro A B hA hB
    ext i j
    have key : ∀ k, (if p i && !p j then -(A j k * B k i) else A j k * B k i) =
        (if p i && !p k then -B k i else B k i) * (if p k && !p j then -A j k else A j k) := by
      intro k
      rw [hcomm (hA j k) (hB k i)]
      cases p i <;> cases p j <;> cases p k <;> simp
    simp only [superTranspose, Matrix.mul_apply]
    rw [← Fintype.sum_congr _ _ key]
    split_ifs
    · rw [Finset.sum_neg_distrib]
    · rfl
  have STpow : ∀ A : Matrix ι ι R, (∀ i j, A i j ∈ grade (xor (p i) (p j))) →
      ∀ n : ℕ, superTranspose p (A ^ n) = (superTranspose p A) ^ n := by
    intro A hA n
    induction n with
    | zero => rw [pow_zero, pow_zero, ST1]
    | succ n ih =>
      rw [pow_succ A n, STmul _ _ (Epow A hA n) hA, ih, pow_succ' (superTranspose p A) n]
  let G : Subgroup (Matrix ι ι R)ˣ :=
    { carrier := {u | (∀ i j, (u : Matrix ι ι R) i j ∈ grade (xor (p i) (p j))) ∧
          (∀ i j, ((u⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R) i j ∈ grade (xor (p i) (p j))) ∧
          superTranspose p (u : Matrix ι ι R) * J * (u : Matrix ι ι R) = J}
      mul_mem' := by
        rintro u v ⟨hu, hu', hJu⟩ ⟨hv, hv', hJv⟩
        show _ ∧ _ ∧ _
        refine ⟨?_, ?_, ?_⟩
        · rw [Units.val_mul]
          exact Emul _ _ hu hv
        · rw [mul_inv_rev, Units.val_mul]
          exact Emul _ _ hv' hu'
        · rw [Units.val_mul, STmul _ _ hu hv]
          calc superTranspose p (v : Matrix ι ι R) * superTranspose p (u : Matrix ι ι R) * J *
                ((u : Matrix ι ι R) * (v : Matrix ι ι R))
              = superTranspose p (v : Matrix ι ι R) *
                (superTranspose p (u : Matrix ι ι R) * J * (u : Matrix ι ι R)) *
                (v : Matrix ι ι R) := by simp only [mul_assoc]
            _ = J := by rw [hJu, hJv]
      one_mem' := by
        show _ ∧ _ ∧ _
        refine ⟨?_, ?_, ?_⟩
        · rw [Units.val_one]
          exact E1
        · rw [inv_one, Units.val_one]
          exact E1
        · rw [Units.val_one, ST1, one_mul, mul_one]
      inv_mem' := by
        rintro u ⟨hu, hu', hJu⟩
        show _ ∧ _ ∧ _
        refine ⟨hu', by rw [inv_inv]; exact hu, ?_⟩
        calc superTranspose p ((u⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R) * J *
              ((u⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R)
            = superTranspose p ((u⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R) *
              (superTranspose p (u : Matrix ι ι R) * J * (u : Matrix ι ι R)) *
              ((u⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R) := by rw [hJu]
          _ = superTranspose p ((u : Matrix ι ι R) * ((u⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R)) *
              J * ((u : Matrix ι ι R) * ((u⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R)) := by
            rw [STmul _ _ hu hu']
            simp only [mul_assoc]
          _ = J := by rw [Units.mul_inv, ST1, one_mul, mul_one] }
  refine ⟨G, fun u => Iff.rfl, ?_⟩
  intro X hX hform hnil
  obtain ⟨n, hn⟩ := id hnil
  have hneg : (-X) ^ n = 0 := by rw [neg_pow, hn, mul_zero]
  have hXneg : ∀ i j, (-X) i j ∈ grade (xor (p i) (p j)) := by
    intro i j
    rw [Matrix.neg_apply]
    exact Submodule.neg_mem _ (hX i j)
  have hSX : superTranspose p X * J = J * (-X) := by
    rw [mul_neg]
    exact eq_neg_of_add_eq_zero_left hform
  have hpow : ∀ k : ℕ, (superTranspose p X) ^ k * J = J * (-X) ^ k := by
    intro k
    induction k with
    | zero => rw [pow_zero, pow_zero, one_mul, mul_one]
    | succ k ih =>
      calc (superTranspose p X) ^ (k + 1) * J
          = (superTranspose p X) ^ k * (superTranspose p X * J) := by
            rw [pow_succ, mul_assoc]
        _ = (superTranspose p X) ^ k * J * (-X) := by rw [hSX, mul_assoc]
        _ = J * (-X) ^ k * (-X) := by rw [ih]
        _ = J * (-X) ^ (k + 1) := by rw [pow_succ, mul_assoc]
  have hstexp : superTranspose p (IsNilpotent.exp X) =
      ∑ k ∈ Finset.range n, ((k.factorial : ℚ))⁻¹ • (superTranspose p X) ^ k := by
    rw [IsNilpotent.exp_eq_sum hn]
    change stL _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul]
    congr 1
    exact STpow X hX k
  have h2 : superTranspose p (IsNilpotent.exp X) * J = J * IsNilpotent.exp (-X) := by
    rw [hstexp, IsNilpotent.exp_eq_sum hneg, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, hpow]
  let u : (Matrix ι ι R)ˣ :=
    ⟨IsNilpotent.exp X, IsNilpotent.exp (-X), IsNilpotent.exp_mul_exp_neg_self hnil,
      IsNilpotent.exp_neg_mul_exp_self hnil⟩
  refine ⟨u, ⟨?_, ?_, ?_⟩, rfl, rfl⟩
  · show ∀ i j, (IsNilpotent.exp X) i j ∈ grade (xor (p i) (p j))
    rw [IsNilpotent.exp_eq_sum hn]
    exact Eexp X hX n
  · show ∀ i j, (IsNilpotent.exp (-X)) i j ∈ grade (xor (p i) (p j))
    rw [IsNilpotent.exp_eq_sum hneg]
    exact Eexp (-X) hXneg n
  · show superTranspose p (IsNilpotent.exp X) * J * IsNilpotent.exp X = J
    rw [h2, mul_assoc, IsNilpotent.exp_neg_mul_exp_self hnil, mul_one]
