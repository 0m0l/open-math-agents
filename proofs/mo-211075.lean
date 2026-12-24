import OMAStatements.S_mo_211075
import Mathlib

open OMA.S_mo_211075

theorem OMA.solution : type_of% @OMA.S_mo_211075.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Cech H^0 and H^1 characterization on P^1
    intro k _ e
    constructor
    · -- Nontrivial H^0(P^1, O(e)) <-> 0 <= e
      constructor
      · intro hnt
        obtain ⟨⟨f, hf0, hf1⟩, hne⟩ := exists_ne (0 : ↥(cechU0 k ⊓ cechU1 k e))
        have hfne : f ≠ 0 := fun h => hne (Subtype.ext h)
        obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hfne
        exact le_trans (hf0 i hi) (hf1 i hi)
      · intro he
        let f : ℤ →₀ k := Finsupp.single 0 1
        have hf0 : f ∈ cechU0 k := fun i hi => by
          rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hi)]
        have hf1 : f ∈ cechU1 k e := fun i hi => by
          rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hi)]; exact he
        have hfne : (⟨f, hf0, hf1⟩ : ↥(cechU0 k ⊓ cechU1 k e)) ≠ 0 := by
          intro h
          have := congrArg (fun x : ↥(cechU0 k ⊓ cechU1 k e) => (x : ℤ →₀ k) 0) h
          simp [f] at this
        exact ⟨⟨⟨f, hf0, hf1⟩, 0, hfne⟩⟩
    · -- Subsingleton H^1(P^1, O(e)) <-> -1 <= e
      constructor
      · intro hsub
        by_contra hlt
        push Not at hlt
        let f : ℤ →₀ k := Finsupp.single (-1) 1
        have hzero : Submodule.Quotient.mk (p := cechU0 k ⊔ cechU1 k e) f = 0 :=
          Subsingleton.elim _ _
        rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_sup] at hzero
        obtain ⟨u, hu, v, hv, huv⟩ := hzero
        have heval := congrArg (fun g : ℤ →₀ k => g (-1)) huv
        have hu0 : u (-1) = 0 := Finsupp.notMem_support_iff.mp fun h => by
          have := hu (-1) h; omega
        have hv0 : v (-1) = 0 := Finsupp.notMem_support_iff.mp fun h => by
          have := hv (-1) h; omega
        simp [f, hu0, hv0] at heval
      · intro he
        refine subsingleton_iff.mpr fun q1 q2 => ?_
        have htop : cechU0 k ⊔ cechU1 k e = ⊤ := by
          rw [eq_top_iff]
          intro f _
          have hsum : f = ∑ i ∈ f.support, Finsupp.single i (f i) := (Finsupp.sum_single f).symm
          rw [hsum]
          refine Submodule.sum_mem _ fun i _ => ?_
          by_cases hi : 0 ≤ i
          · refine Submodule.mem_sup_left fun j hj => ?_
            rwa [Finset.mem_singleton.mp (Finsupp.support_single_subset hj)]
          · refine Submodule.mem_sup_right fun j hj => ?_
            rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hj)]; omega
        induction q1 using Submodule.Quotient.induction_on with
        | H f1 =>
          induction q2 using Submodule.Quotient.induction_on with
          | H f2 =>
            rw [Submodule.Quotient.eq, htop]
            exact Submodule.mem_top
  · -- Part 2: Vanishing of H^1(P^1, E(d)) for globally generated split bundle E and d >= -1
    intro k _ r a d ha hd j
    have htop : cechU0 k ⊔ cechU1 k (a j + d) = ⊤ := by
      rw [eq_top_iff]
      intro f _
      have hsum : f = ∑ i ∈ f.support, Finsupp.single i (f i) := (Finsupp.sum_single f).symm
      rw [hsum]
      refine Submodule.sum_mem _ fun i _ => ?_
      by_cases hi : 0 ≤ i
      · refine Submodule.mem_sup_left fun l hl => ?_
        rwa [Finset.mem_singleton.mp (Finsupp.support_single_subset hl)]
      · refine Submodule.mem_sup_right fun l hl => ?_
        have := ha j
        rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hl)]; omega
    refine subsingleton_iff.mpr fun q1 q2 => ?_
    induction q1 using Submodule.Quotient.induction_on with
    | H f1 =>
      induction q2 using Submodule.Quotient.induction_on with
      | H f2 =>
        rw [Submodule.Quotient.eq, htop]
        exact Submodule.mem_top
  · -- Part 3: Projection away from v 0 preserves linear independence
    intro k _ m n v hv
    rw [Fintype.linearIndependent_iff] at hv ⊢
    intro g hg
    have hmem : ∑ j : Fin m, g j • v j.succ ∈ Submodule.span k {v 0} := by
      rw [← Submodule.Quotient.mk_eq_zero (p := Submodule.span k {v 0})]
      change Submodule.mkQ (Submodule.span k {v 0}) (∑ j : Fin m, g j • v j.succ) = 0
      rw [map_sum]; simpa only [map_smul, Submodule.mkQ_apply] using hg
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    let G : Fin (m + 1) → k := Fin.cases (-c) g
    have hsum0 : ∑ i : Fin (m + 1), G i • v i = 0 := by
      rw [Fin.sum_univ_succ]
      simp only [G, Fin.cases_zero, Fin.cases_succ, neg_smul]
      rw [← hc]; abel
    intro j
    exact hv G hsum0 j.succ
  · -- Part 4: Rational normal curve nu_{m-1} : P^1 -> P^{m-1}
    intro k _ m hm ν
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- (i) Homogeneity of degree m - 1
      intro c s t
      ext i
      change (c * s) ^ i.val * (c * t) ^ (m - 1 - i.val) = c ^ (m - 1) * (s ^ i.val * t ^ (m - 1 - i.val))
      rw [mul_pow, mul_pow, show c ^ i.val * s ^ i.val * (c ^ (m - 1 - i.val) * t ^ (m - 1 - i.val)) =
          (c ^ i.val * c ^ (m - 1 - i.val)) * (s ^ i.val * t ^ (m - 1 - i.val)) by ring,
        ← pow_add, show i.val + (m - 1 - i.val) = m - 1 by omega]
    · -- (ii) Projective injectivity
      intro s₁ t₁ s₂ t₂ μ h1 h2 hμ heq
      have he0 : t₁ ^ (m - 1) = μ * t₂ ^ (m - 1) := by
        simpa [ν] using congrFun heq ⟨0, by omega⟩
      have he1 : s₁ * t₁ ^ (m - 2) = μ * (s₂ * t₂ ^ (m - 2)) := by
        have := congrFun heq ⟨1, by omega⟩
        change s₁ ^ 1 * t₁ ^ (m - 1 - 1) = μ * (s₂ ^ 1 * t₂ ^ (m - 1 - 1)) at this
        simpa [show m - 1 - 1 = m - 2 by omega] using this
      have hem : s₁ ^ (m - 1) = μ * s₂ ^ (m - 1) := by
        have := congrFun heq ⟨m - 1, by omega⟩
        change s₁ ^ (m - 1) * t₁ ^ (m - 1 - (m - 1)) = μ * (s₂ ^ (m - 1) * t₂ ^ (m - 1 - (m - 1))) at this
        simpa using this
      have hem1 : s₁ ^ (m - 2) * t₁ = μ * (s₂ ^ (m - 2) * t₂) := by
        have := congrFun heq ⟨m - 2, by omega⟩
        change s₁ ^ (m - 2) * t₁ ^ (m - 1 - (m - 2)) = μ * (s₂ ^ (m - 2) * t₂ ^ (m - 1 - (m - 2))) at this
        simpa [show m - 1 - (m - 2) = 1 by omega] using this
      by_cases ht2 : t₂ = 0
      · have hs2 : s₂ ≠ 0 := h2.resolve_right (not_not.mpr ht2)
        have ht1_pow : t₁ ^ (m - 1) = 0 := by
          rw [he0, ht2, zero_pow (by omega), mul_zero]
        have ht1 : t₁ = 0 := eq_zero_of_pow_eq_zero ht1_pow
        have hs1 : s₁ ≠ 0 := h1.resolve_right (not_not.mpr ht1)
        exact ⟨s₁ / s₂, div_ne_zero hs1 hs2, by field_simp [hs2], by simp [ht1, ht2]⟩
      · have ht1_pow_ne : t₁ ^ (m - 1) ≠ 0 := by
          rw [he0]; exact mul_ne_zero hμ (pow_ne_zero _ ht2)
        have ht1 : t₁ ≠ 0 := fun h => ht1_pow_ne (by rw [h, zero_pow (by omega)])
        have hc_ne : t₁ / t₂ ≠ 0 := div_ne_zero ht1 ht2
        refine ⟨t₁ / t₂, hc_ne, ?_, by field_simp [ht2]⟩
        have hcross : s₁ * t₁ ^ (m - 2) * t₂ ^ (m - 1) = s₂ * t₂ ^ (m - 2) * t₁ ^ (m - 1) := by
          rw [he1, he0]; ring
        have hsplit1 : t₁ ^ (m - 1) = t₁ ^ (m - 2) * t₁ := by
          conv_lhs => rw [show m - 1 = (m - 2) + 1 by omega, pow_succ]
        have hsplit2 : t₂ ^ (m - 1) = t₂ ^ (m - 2) * t₂ := by
          conv_lhs => rw [show m - 1 = (m - 2) + 1 by omega, pow_succ]
        rw [hsplit1, hsplit2] at hcross
        have hne_fac : t₁ ^ (m - 2) * t₂ ^ (m - 2) ≠ 0 :=
          mul_ne_zero (pow_ne_zero _ ht1) (pow_ne_zero _ ht2)
        have hs_rel : s₁ * t₂ = s₂ * t₁ :=
          mul_right_cancel₀ hne_fac (by linear_combination hcross)
        field_simp [ht2]
        linear_combination hs_rel
    · -- (iii) Linear independence via Vandermonde determinant
      intro t ht
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hV : Matrix.mulVec (Matrix.vandermonde t).transpose g = 0 := by
        ext i
        have hi := congrFun hg i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ν, one_pow, mul_one, Pi.zero_apply] at hi
        change (∑ j : Fin m, (Matrix.vandermonde t).transpose i j * g j) = 0
        simpa only [Matrix.transpose_apply, Matrix.vandermonde_apply, mul_comm] using hi
      have hdet_ne : (Matrix.vandermonde t).transpose.det ≠ 0 := by
        rw [Matrix.det_transpose, Matrix.det_vandermonde]
        refine Finset.prod_ne_zero_iff.mpr fun i _ =>
          Finset.prod_ne_zero_iff.mpr fun j hj => ?_
        have hlt : i < j := (Finset.mem_Ioi.mp hj)
        exact sub_ne_zero.mpr (fun h => ne_of_lt hlt (ht h.symm))
      have hzero : g = 0 := by
        have h := congrArg (fun v => Matrix.mulVec ((Matrix.vandermonde t).transpose)⁻¹ v) hV
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_ne),
          Matrix.one_mulVec, Matrix.mulVec_zero] at h
        exact h
      intro j
      exact congrFun hzero j
    · -- (iv) Hyperplane meets affine rational normal curve in at most m - 1 points
      intro ℓ hℓ S hS
      let P : Polynomial k := ∑ i : Fin m, Polynomial.C (ℓ i) * Polynomial.X ^ i.val
      have hP_ne : P ≠ 0 := by
        intro h0
        apply hℓ; ext i
        have hci := congrArg (fun q => q.coeff i.val) h0
        rw [Polynomial.finsetSum_coeff] at hci
        rw [Finset.sum_eq_single i
          (fun j _ hne => by
            rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
              if_neg (fun h => hne (Fin.ext h.symm)), mul_zero])
          (fun h => absurd (Finset.mem_univ i) h)] at hci
        simpa [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using hci
      have hP_deg : P.natDegree ≤ m - 1 := by
        refine (Polynomial.natDegree_sum_le _ _).trans ?_
        refine Finset.sup_le fun i _ => ?_
        refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
        omega
      have hS_sub : S.val ≤ P.roots := by
        rw [Multiset.le_iff_subset S.nodup]
        intro t ht
        rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot, Polynomial.eval_finsetSum]
        simpa [P] using hS t ht
      calc S.card = S.val.card := rfl
        _ ≤ P.roots.card := Multiset.card_le_card hS_sub
        _ ≤ P.natDegree := Polynomial.card_roots' P
        _ ≤ m - 1 := hP_deg
