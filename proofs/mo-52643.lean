import OMAStatements.S_mo_52643
import Mathlib
-- Credit: @pankajarm
namespace OMA.S_mo_52643.Aux
open Polynomial Module Matrix

-- trace part over ℂ
theorem trace_part {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) (hm : 0 < m) (hB : B ^ m = 1) :
    (∑ k ∈ Finset.range (2 * m), (-B) ^ k).trace =
      (2 * m : ℂ) * (finrank ℂ (Module.End.eigenspace (Matrix.toLin' B) (-1)) : ℂ) := by
  set Q := ∑ k ∈ Finset.range (2 * m), (-B) ^ k with hQ
  set p := Module.End.eigenspace (Matrix.toLin' B) (-1) with hp
  have hm' : (2 * m : ℂ) ≠ 0 := by
    have : (2 * m : ℕ) ≠ 0 := by omega
    exact_mod_cast this
  have hBQ : (1 + B) * Q = 0 := by
    have := mul_neg_geom_sum (-B) (2 * m)
    rw [sub_neg_eq_add] at this
    rw [hQ, this, pow_mul, neg_sq, ← pow_mul, mul_comm 2 m, pow_mul, hB, one_pow, sub_self]
  set P : Module.End ℂ (Fin n → ℂ) := (2 * m : ℂ)⁻¹ • Matrix.toLin' Q with hP
  have hproj : LinearMap.IsProj p P := by
    constructor
    · intro x
      rw [hp, Module.End.mem_eigenspace_iff, hP]
      simp only [LinearMap.smul_apply, Matrix.toLin'_apply, map_smul]
      rw [Matrix.mulVec_mulVec]
      have : B * Q = -Q := by
        have h2 : B * Q = (1 + B) * Q - Q := by noncomm_ring
        rw [h2, hBQ, zero_sub]
      rw [this, Matrix.neg_mulVec, smul_neg, neg_smul, one_smul]
    · intro x hx
      rw [hp, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hx
      have hk : ∀ k : ℕ, (-B) ^ k *ᵥ x = x := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, ← Matrix.mulVec_mulVec, Matrix.neg_mulVec, hx, neg_one_smul, neg_neg, ih]
      have hQx : Q *ᵥ x = (2 * m : ℂ) • x := by
        rw [hQ, Matrix.sum_mulVec]
        simp only [hk, Finset.sum_const, Finset.card_range]
        rw [← Nat.cast_smul_eq_nsmul ℂ]; push_cast; rfl
      rw [hP, LinearMap.smul_apply, Matrix.toLin'_apply, hQx, smul_smul, inv_mul_cancel₀ hm',
        one_smul]
  have ht := hproj.trace
  rw [hP, map_smul, Matrix.trace_toLin'_eq, smul_eq_mul] at ht
  rw [← ht, ← mul_assoc, mul_inv_cancel₀ hm', one_mul]

end OMA.S_mo_52643.Aux
namespace OMA.S_mo_52643.Aux
open Polynomial Module Matrix ComplexConjugate

theorem roots_pow {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) (hB : B ^ m = 1) (z : ℂ)
    (hz : z ∈ B.charpoly.roots) : z ^ m = 1 := by
  have hne : B.charpoly ≠ 0 := (Matrix.charpoly_monic B).ne_zero
  rw [Polynomial.mem_roots hne, ← Matrix.charpoly_toLin',
    ← Module.End.hasEigenvalue_iff_isRoot_charpoly] at hz
  obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
  have hk : ∀ k : ℕ, (Matrix.toLin' B ^ k) v = z ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, hv.apply_eq_smul, smul_smul]
      ring_nf
  have h := hk m
  rw [← Matrix.toLin'_pow, hB, Matrix.toLin'_one, LinearMap.id_apply] at h
  have h2 : (z ^ m - 1) • v = 0 := by rw [sub_smul, ← h, one_smul, sub_self]
  rcases smul_eq_zero.mp h2 with h3 | h3
  · exact sub_eq_zero.mp h3
  · exact absurd h3 hv.2

theorem det_part {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) (hm : 0 < m) (hA : A ^ m = 1) :
    (A.map Complex.ofRealHom).det =
      (-1) ^ (finrank ℂ (Module.End.eigenspace (Matrix.toLin' (A.map Complex.ofRealHom)) (-1))) := by
  set B := A.map Complex.ofRealHom with hBdef
  have hB : B ^ m = 1 := by rw [hBdef, ← Matrix.map_pow, hA, Matrix.map_one] <;> simp
  set f := Matrix.toLin' B with hf
  have hfm : f ^ m = 1 := by rw [hf, ← Matrix.toLin'_pow, hB, Matrix.toLin'_one]; rfl
  have hsq : Squarefree (X ^ m - C (1:ℂ)) :=
    (Polynomial.separable_X_pow_sub_C (1:ℂ) (by exact_mod_cast hm.ne') one_ne_zero).squarefree
  have hss : Module.End.IsSemisimple f := by
    apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsq
    simp [hfm]
  have hfs := hss.isFinitelySemisimple
  set R := B.charpoly.roots with hRdef
  have hN : finrank ℂ (Module.End.eigenspace f (-1)) = R.count (-1) := by
    rw [← hfs.maxGenEigenspace_eq_eigenspace, LinearMap.finrank_maxGenEigenspace_eq, hf,
      Matrix.charpoly_toLin', hRdef, Polynomial.count_roots]
  rw [hN, Matrix.det_eq_prod_roots_charpoly, ← hRdef,
    ← Multiset.prod_filter_mul_prod_filter_not (· = (-1 : ℂ)), Multiset.filter_eq',
    Multiset.prod_replicate]
  set R' := R.filter (fun x => ¬ x = (-1 : ℂ)) with hR'
  suffices hR'1 : R'.prod = 1 by rw [hR'1, mul_one]
  -- conj invariance
  have hconjR : R.map conj = R := by
    have hc : B.charpoly = A.charpoly.map Complex.ofRealHom := by
      rw [hBdef, Matrix.charpoly_map]
    rw [hRdef, Polynomial.roots_map_of_injective_of_card_eq_natDegree (RingHom.injective _)
      IsAlgClosed.card_roots_eq_natDegree, hc, Polynomial.map_map]
    congr 2
    ext x
    simp
  have hconjR' : R'.map conj = R' := by
    symm
    conv_lhs => rw [hR', ← hconjR]
    rw [Multiset.filter_map]
    congr 1
    apply Multiset.filter_congr
    intro x _
    simp only [Function.comp]
    constructor
    · intro h h'; apply h; rw [h']; simp
    · intro h h'; apply h; have := congrArg conj h'; simpa using this
  have hunit : ∀ x ∈ R', x * conj x = 1 := by
    intro x hx
    have hx1 : x ^ m = 1 := roots_pow B m hB x (Multiset.mem_of_mem_filter hx)
    have hn : ‖x‖ = 1 := by
      have : ‖x‖ ^ m = 1 := by rw [← norm_pow, hx1, norm_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').mp this
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; simp
  set w := (R'.map (fun x => 1 + x)).prod with hw
  have hw0 : w ≠ 0 := by
    rw [hw]
    apply Multiset.prod_ne_zero
    intro h0
    obtain ⟨x, hx, hx0⟩ := Multiset.mem_map.mp h0
    have : x = -1 := by linear_combination hx0
    exact (Multiset.of_mem_filter hx) this
  have hcw : conj w = (R'.map (fun x => 1 + conj x)).prod := by
    rw [hw, map_multiset_prod, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro x _
    simp
  have hconjw : conj w = w := by
    rw [hcw]
    conv_rhs => rw [hw, ← hconjR', Multiset.map_map]
    rfl
  have hrel : w = R'.prod * conj w := by
    rw [hcw]
    conv_lhs => rw [hw]
    rw [show R'.map (fun x => 1 + x) = R'.map (fun x => x * (1 + conj x)) from
      Multiset.map_congr rfl (fun x hx => by linear_combination -(hunit x hx))]
    rw [Multiset.prod_map_mul, Multiset.map_id']
  have : R'.prod * w = 1 * w := by rw [← hconjw, ← hrel, hconjw, one_mul]
  exact mul_right_cancel₀ hw0 this

end OMA.S_mo_52643.Aux

theorem OMA.S_mo_52643.Aux.assemble (G : Type) [Group G] [Finite G] (n : ℕ) (ρ : G →* GL (Fin n) ℝ)
    (g : G) : ∃ N : ℕ,
      (2 * (orderOf g : ℝ) * N =
        ∑ k ∈ Finset.range (2 * orderOf g),
          (-1 : ℝ) ^ k * Matrix.trace ((ρ (g ^ k) : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) ∧
      Matrix.det ((ρ g : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = (-1 : ℝ) ^ N := by
  set m := orderOf g with hmdef
  have hm : 0 < m := orderOf_pos g
  set A : Matrix (Fin n) (Fin n) ℝ := ((ρ g : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) with hAdef
  have hpow : ∀ k : ℕ, ((ρ (g ^ k) : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = A ^ k := by
    intro k; rw [map_pow, Units.val_pow_eq_pow_val]
  have hA : A ^ m = 1 := by
    rw [← hpow, hmdef, pow_orderOf_eq_one, map_one, Units.val_one]
  set B := A.map Complex.ofRealHom with hBdef
  have hB : B ^ m = 1 := by rw [hBdef, ← Matrix.map_pow, hA, Matrix.map_one] <;> simp
  refine ⟨Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' B) (-1)), ?_, ?_⟩
  · apply Complex.ofReal_injective
    have ht := OMA.S_mo_52643.Aux.trace_part B m hm hB
    simp only [hpow]
    push_cast
    rw [← ht, Matrix.trace_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [← neg_one_smul ℂ B, smul_pow, Matrix.trace_smul, smul_eq_mul, hBdef, ← Matrix.map_pow]
    · congr 1
      simp [Matrix.trace]
  · have hd := OMA.S_mo_52643.Aux.det_part A m hm hA
    apply Complex.ofReal_injective
    rw [← hBdef] at hd
    push_cast
    rw [← hd, hBdef]
    exact RingHom.map_det Complex.ofRealHom A

theorem OMA.solution : type_of% @OMA.S_mo_52643.main := by
  intro G _ _ n ρ g
  exact OMA.S_mo_52643.Aux.assemble G n ρ g
