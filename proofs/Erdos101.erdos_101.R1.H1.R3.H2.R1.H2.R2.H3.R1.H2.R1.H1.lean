import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R2_H3_R1_H2_R1

/-!
# Detecting a low-degree curve from dependent evaluation samples

Point evaluations are linear forms on the real bivariate polynomials of
degree at most d. An independent prefix of fewer than dim V forms has a
nonzero common kernel vector. Any next evaluation that makes the tuple
dependent annihilates this vector. Counting the first dependent position
gives the singular-sample bound.

The dimension (d+2 choose 2) is read off the monomial basis, split by total
degree into the antidiagonals of Mathlib (hockey-stick identity). The best
kernel vector maximizes the number of zeros (`Nat.findGreatest`), and the
count is run by induction on the tuple length, peeling the first entry.

The ambient pencil problem is the Open Math Agents reduction in PR 59532.
For the evaluation description of multivariate interpolation see Gasca and
Sauer, *Polynomial interpolation in several variables*, Adv. Comput. Math.
12 (2000), doi:10.1023/A:1018981505752.
-/

open Finset MvPolynomial in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R2_H3_R1_H2_R1.H1 := by
  classical
  intro d U δ _ hU m V row many
  have dim : Module.finrank ℝ V = m := by
    refine (Module.finrank_eq_nat_card_basis (basisRestrictSupport ℝ _)).trans ?_
    rw [Nat.card_coe_set_eq]
    convert Set.ncard_coe_finset
      ((range (d+1)).biUnion ((univ : Finset (Fin 2)).finsuppAntidiag ·)) using 1
    · congr; ext; simp [Finsupp.sum_fintype]; omega
    rw [card_biUnion fun k _ l _ h => disjoint_left.2 fun s hk hl =>
      h ((mem_finsuppAntidiag.1 hk).1.symm.trans (mem_finsuppAntidiag.1 hl).1)]
    simpa [card_finsuppAntidiag_nat_eq_multichoose, Nat.multichoose_two] using
      (Nat.sum_range_add_choose d 1).symm
  let ev (x : U) := row x
  let Z (v : V) := #(univ.filter fun x => ev x v = 0)
  -- fewer than dim V evaluations have a common nonzero kernel vector
  have ker (n : ℕ) (hn : n < m) (t : Fin n → U) : ∃ v : V, v ≠ 0 ∧ ∀ j, ev (t j) v = 0 := by
    obtain ⟨v, hv, h⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.ker_ne_bot_of_finrank_lt (f := LinearMap.pi fun j => ev (t j)) (by simpa [dim]))
    exact ⟨v, h, congrFun (LinearMap.mem_ker.mp hv)⟩
  obtain ⟨v, hv, -⟩ := ker 0 (Nat.choose_pos (by omega)) ![]
  -- w : a nonzero vector with the most zeros on U
  obtain ⟨w, hw, hz⟩ := Nat.findGreatest_spec (P := fun k => ∃ w : V, w ≠ 0 ∧ k ≤ Z w)
    (Nat.zero_le #U) ⟨v, hv, Nat.zero_le _⟩
  have count (n : ℕ) : n ≤ m → #(univ.filter fun t : Fin n → U =>
      ¬LinearIndependent ℝ (ev ∘ t)) * #U ≤ n * Z w * #U ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      have h1 : #(univ.filter fun t : Fin (n+1) → U => ¬LinearIndependent ℝ (ev ∘ t)) ≤
          ∑ t : Fin n → U, ((if ¬LinearIndependent ℝ (ev ∘ t) then #U else 0) + Z w) := by
        rw [card_filter, ← (Fin.consEquiv fun _ => U).sum_comp, Fintype.sum_prod_type, sum_comm]
        refine sum_le_sum fun t _ => ?_
        rw [← card_filter]
        split_ifs with ht
        · obtain ⟨u, hu, h⟩ := ker n (by omega) t
          refine le_add_left ((card_le_card fun x hx => ?_).trans (hz.trans'
            (Nat.le_findGreatest ((card_le_univ _).trans_eq (by simp)) ⟨u, hu, le_rfl⟩)))
          simp only [mem_filter, mem_univ, true_and, Fin.consEquiv, Equiv.coe_fn_mk,
            Fin.comp_cons, linearIndependent_finCons, not_and_not_right] at hx ⊢
          obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hx ht)
          simp [← hc, h]
        · exact (card_le_univ _).trans (by simp)
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const] at h1
      simp at h1
      rw [pow_succ]
      nlinarith [Nat.mul_le_mul_right #U h1, Nat.mul_le_mul_right #U (ih (by omega))]
  refine ⟨w.1, fun h => hw (Subtype.ext h), (mem_restrictTotalDegree _ _ _).mp w.2, ?_⟩
  have h2 : Z w ≤ #(U.filter fun p => eval (fun i => p i) w.1 = 0) :=
    card_le_card_of_injOn Subtype.val (fun x hx => mem_filter.2 ⟨x.2, (mem_filter.1 hx).2⟩)
      Subtype.val_injective.injOn
  have h3 := (Nat.cast_le (α := ℝ)).mpr (count m le_rfl)
  push_cast at h3
  have : 0 < m := Nat.choose_pos (by omega)
  rw [div_le_iff₀ (by positivity)]
  have h5 : δ * #U ≤ m * Z w := le_of_mul_le_mul_right
    (by linarith [(mul_le_mul_of_nonneg_right many (Nat.cast_nonneg #U)).trans h3])
    (by positivity : (0:ℝ) < #U ^ m)
  exact h5.trans (by rw [mul_comm]; gcongr)
