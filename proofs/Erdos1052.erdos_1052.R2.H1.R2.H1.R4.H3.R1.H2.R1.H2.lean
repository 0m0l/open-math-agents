import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H3_R1_H2_R1
import Mathlib

/- KNOWN: Subbarao and Warren (1966), Theorem 4.
Credit: @adammcarter for the finite-product argument in the accepted R1 reduction;
@muhuuh for its adaptation to the R2 balance lemmas in
Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H2.R3.H2.R2.H2.R1.H2.
The two finiteness lemmas below reuse that accepted proof.
Credit: @bgross0 for the bounded-count and exact catalogue bound wrapper.
-/

-- For every k and every real r there are only finitely many k-element sets T of positive
-- naturals with prod over q in T of (1 + 1/q) equal to r.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos1052.erdos_1052.R2.H1.R4.H2.R2.H1.R1.H3.lean#L21-L73 (via LTS Wiki)
private theorem finite_finsets_prod_one_add_inv (k : ℕ) : ∀ r : ℝ,
    {T : Finset ℕ | T.card = k ∧ (∀ q ∈ T, 0 < q) ∧ ∏ q ∈ T, (1 + (q : ℝ)⁻¹) = r}.Finite := by
  induction k with
  | zero => exact fun r => (Set.finite_singleton ∅).subset fun T h => Finset.card_eq_zero.mp h.1
  | succ k ih =>
    intro r
    by_cases hr : 1 < r
    · obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add
        1).pow (k + 1)).eventually (gt_mem_nhds (by simpa using hr)))
      refine (Set.Finite.biUnion (Set.finite_lt_nat N) fun m _ =>
        (ih (r / (1 + (m : ℝ)⁻¹))).image (insert m)).subset ?_
      rintro T ⟨hcard, hpos, hprod⟩
      have hne : T.Nonempty := Finset.card_pos.mp (by omega)
      set m := T.min' hne
      have hmT : m ∈ T := Finset.min'_mem T hne
      refine Set.mem_biUnion (show m < N from not_le.1 fun hlt => ?_) ⟨T.erase m, ⟨?_, fun q hq => hpos q (Finset.mem_of_mem_erase hq), ?_⟩,
        Finset.insert_erase hmT⟩
      · refine absurd (hN m hlt) (not_lt.2 ?_)
        rw [← hprod, ← hcard, ← Finset.prod_const]
        refine Finset.prod_le_prod (fun q hq => by positivity) fun q hq => ?_
        exact (add_le_add_iff_left _).2 (inv_anti₀ (by exact_mod_cast hpos m hmT) (by exact_mod_cast T.min'_le q hq))
      · rw [Finset.card_erase_of_mem hmT, hcard]; rfl
      · rw [eq_div_iff (by positivity), ← hprod, ← Finset.mul_prod_erase T _ hmT, mul_comm]
    · refine Set.finite_empty.subset ?_
      rintro T ⟨hcard, hpos, hprod⟩
      obtain ⟨m, hmT⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
      refine hr ?_
      rw [← hprod, ← Finset.mul_prod_erase T _ hmT]
      exact one_lt_mul_of_lt_of_le (by simpa using hpos m hmT) (Finset.one_le_prod fun q _ => by simp)

-- Subbarao-Warren 1966, Theorem 4: for each fixed k, only finitely many unitary perfect
-- numbers have exactly k distinct prime factors.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos1052.erdos_1052.R2.H1.R4.H2.R2.H1.R1.H3.lean#L77-L117 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos1052.erdos_1052.R2.H1.R4.H2.R2.H1.R1.H3.lean#L119-L125 (via LTS Wiki)
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H3_R1_H2_R1.H2 := by
  intro k
  refine ((Set.finite_Iic k).biUnion fun i _ =>
    (finite_finsets_prod_one_add_inv i 2).image fun T => ∏ q ∈ T, q).subset ?_
  rintro n ⟨h, hk⟩
  obtain ⟨hpos, hs⟩ := R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect h
  rw [R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at hs
  have hself := R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hpos.ne'
  have hinj : Set.InjOn (fun p => p ^ n.factorization p) n.primeFactors := fun p hp q hq h =>
    eq_of_prime_pow_eq (Nat.prime_of_mem_primeFactors hp).prime (Nat.prime_of_mem_primeFactors hq).prime
      (Nat.pos_of_ne_zero ((Finsupp.mem_support_iff (f := n.factorization)).1 hp)) h
  refine Set.mem_biUnion hk ⟨n.primeFactors.image fun p => p ^ n.factorization p,
    ⟨Finset.card_image_of_injOn hinj, Finset.forall_mem_image.2 fun p hp =>
      pow_pos (Nat.pos_of_mem_primeFactors hp) _, ?_⟩, (Finset.prod_image hinj).trans hself⟩
  rw [Finset.prod_image hinj, Finset.prod_congr rfl fun (p : ℕ) hp => show 1 + (↑(p ^ n.factorization p) : ℝ)⁻¹ =
      (↑(1 + p ^ n.factorization p) : ℝ) / ↑(p ^ n.factorization p) by
    push_cast; field_simp [(Nat.pos_of_mem_primeFactors hp).ne']; ring,
    Finset.prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod, hs, hself]
  simp [hpos.ne']
