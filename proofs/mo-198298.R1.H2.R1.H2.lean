import OMAReductions.R_mo_198298_R1_H2_R1

/-!
# A Laurent polynomial test for a two-sided certificate

An integer labelling need only translate uniformly on the given support.
Projecting each translate of the generator then gives a monomial multiple
of one Laurent polynomial. An identity certificate forces this polynomial
to divide a monomial, so its two extreme exponents coincide.
-/

noncomputable section

namespace LabelProjection

open MonoidAlgebra (single single_mul_single)
open Finset

variable {K G : Type} [Field K]

private abbrev LP (K : Type) [Field K] := AddMonoidAlgebra K ℤ

private def send (K : Type) [Field K] (H : G → ℤ) : MonoidAlgebra K G →+ LP K :=
  (Finsupp.linearCombination K (fun u => AddMonoidAlgebra.single (H u) (1:K))).toAddMonoidHom.comp
    MonoidAlgebra.coeffAddEquiv.toAddMonoidHom

private lemma send_single (H : G → ℤ) (u : G) (a : K) :
    send K H (single u a) = AddMonoidAlgebra.single (H u) a := by
  change Finsupp.linearCombination K (fun u => AddMonoidAlgebra.single (H u) (1:K))
    (Finsupp.single u a) = _
  rw [Finsupp.linearCombination_single, AddMonoidAlgebra.smul_single', mul_one]

private lemma send_coeff (H : G → ℤ) (x : MonoidAlgebra K G) (j : ℤ) :
    (send K H x).coeff j =
      ∑ u ∈ x.coeff.support.filter (fun u => H u = j), x.coeff u := by
  have e : send K H x = ∑ u ∈ x.coeff.support, AddMonoidAlgebra.single (H u) (x.coeff u) := by
    conv_lhs => rw [← MonoidAlgebra.sum_coeff_single x]
    unfold Finsupp.sum
    rw [map_sum]
    simp only [send_single]
  rw [e, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_filter]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

private lemma unique_label {p q : LP K} {k : ℤ}
    (prod : p*q = AddMonoidAlgebra.single k 1) :
    ∃! j : ℤ, p.coeff j ≠ 0 := by
  have nz : p*q ≠ 0 := by rw [prod]; exact AddMonoidAlgebra.single_ne_zero.mpr one_ne_zero
  have pn : p.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr (by
    intro e
    rw [AddMonoidAlgebra.coeff_eq_zero.mp e, zero_mul] at nz
    contradiction)
  have qn : q.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr (by
    intro e
    rw [AddMonoidAlgebra.coeff_eq_zero.mp e, mul_zero] at nz
    contradiction)
  let a := p.coeff.support.min' pn
  let b := p.coeff.support.max' pn
  let c := q.coeff.support.min' qn
  let d := q.coeff.support.max' qn
  have ha : a ∈ p.coeff.support := min'_mem _ _
  have hb : b ∈ p.coeff.support := max'_mem _ _
  have hc : c ∈ q.coeff.support := min'_mem _ _
  have hd : d ∈ q.coeff.support := max'_mem _ _
  have extreme {i j : ℤ} (hi : i ∈ p.coeff.support) (hj : j ∈ q.coeff.support)
      (u : UniqueAdd p.coeff.support q.coeff.support i j) : i+j = k := by
    have e : (p*q).coeff (i+j) ≠ 0 := by
      rw [AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd u]
      exact mul_ne_zero (Finsupp.mem_support_iff.mp hi) (Finsupp.mem_support_iff.mp hj)
    by_contra ne
    rw [prod, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg (Ne.symm ne)] at e
    contradiction
  have low : a+c = k := by
    apply extreme ha hc
    intro x y hx hy e
    have h1 : a ≤ x := min'_le _ _ hx
    have h2 : c ≤ y := min'_le _ _ hy
    omega
  have high : b+d = k := by
    apply extreme hb hd
    intro x y hx hy e
    have h1 : x ≤ b := le_max' _ _ hx
    have h2 : y ≤ d := le_max' _ _ hy
    omega
  refine ⟨a,Finsupp.mem_support_iff.mp ha,?_⟩
  intro j hj
  have h := Finsupp.mem_support_iff.mpr hj
  have ja : a ≤ j := min'_le _ _ h
  have jb : j ≤ b := le_max' _ _ h
  have cd : c ≤ d := min'_le _ _ hd
  omega

variable [Group G]

private lemma factor (H : G → ℤ) (x : MonoidAlgebra K G)
    (shift : ∀ a b, ∃ t : ℤ, ∀ u ∈ x.coeff.support, H (a*u*b) = H u + t)
    (y z : MonoidAlgebra K G) : send K H x ∣ send K H (y*x*z) := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add y₁ y₂ i j =>
    rw [add_mul, add_mul, map_add]
    exact dvd_add i j
  | single a s =>
    induction z using MonoidAlgebra.induction_linear with
    | zero => simp
    | add z₁ z₂ i j =>
      rw [mul_add, map_add]
      exact dvd_add i j
    | single b t =>
      obtain ⟨k,hk⟩ := shift a b
      refine ⟨AddMonoidAlgebra.single k (s*t), ?_⟩
      rw [← MonoidAlgebra.sum_coeff_single x]
      unfold Finsupp.sum
      rw [Finset.mul_sum, Finset.sum_mul, map_sum, map_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro u hu
      rw [single_mul_single, single_mul_single, send_single, send_single,
        AddMonoidAlgebra.single_mul_single, hk u hu, mul_comm s, mul_assoc]

end LabelProjection

open LabelProjection

theorem OMA.solution : OMA.R_mo_198298_R1_H2_R1.H2 := by
  intro K G _ _ x n y z eq H shift
  have dv : send K H x ∣ send K H (1 : MonoidAlgebra K G) := by
    rw [← eq, map_sum]
    exact Finset.dvd_sum (fun i _ => factor H x shift (y i) (z i))
  rw [MonoidAlgebra.one_def, send_single] at dv
  obtain ⟨q,hq⟩ := dv
  have h := unique_label hq.symm
  simp only [send_coeff] at h
  exact h

end
