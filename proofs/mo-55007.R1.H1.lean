import OMAReductions.R_mo_55007_R1

/-!
# Character separation in the root-of-unity group algebra

We prove hypothesis `H1` of reduction `mo-55007.R1`: for `0 < M` and any
`u, v : R M k = AddMonoidAlgebra ℂ (Fin k → ZMod M)`, if every `ℂ`-algebra
homomorphism `χ : R M k →ₐ[ℂ] ℂ` satisfies `χ u = χ v`, then `u = v`.

We construct the `M^k` Fourier evaluation characters `χ_b` indexed by
`b : Fin k → ZMod M` sending a basis element `e_a` to
`∏ i, exp(2πi * (a i * b i).val / M)`. Averaging `χ_b (u - v)` against
`∏ i, exp(2πi * ((-a₀ i) * b i).val / M)` over all `b` isolates
`M^k * (u - v).coeff a₀` by orthogonality of roots of unity on `ZMod M`,
forcing `(u - v).coeff a₀ = 0` for every exponent vector `a₀`.
-/

namespace OMA.Proof_mo_55007_R1_H1

open OMA.S_mo_55007

private noncomputable def rootChar (M : ℕ) (x : ZMod M) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / (M : ℂ))

private lemma rootChar_zero (M : ℕ) : rootChar M 0 = 1 := by
  simp [rootChar]

private lemma rootChar_add {M : ℕ} (hM : 0 < M) (x y : ZMod M) :
    rootChar M (x + y) = rootChar M x * rootChar M y := by
  have : NeZero M := ⟨hM.ne'⟩
  unfold rootChar
  rw [← Complex.exp_add]
  have hval : (x + y).val = (x.val + y.val) % M := ZMod.val_add x y
  set q := (x.val + y.val) / M
  have hdiv : (x.val + y.val) % M + M * q = x.val + y.val := Nat.mod_add_div _ _
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hcast : (((x + y).val : ℕ) : ℂ) = (x.val : ℂ) + (y.val : ℂ) - (M : ℂ) * (q : ℂ) := by
    rw [hval]
    have hEq : (((x.val + y.val) % M : ℕ) : ℂ) + (M : ℂ) * (q : ℂ) =
        (x.val : ℂ) + (y.val : ℂ) := by exact_mod_cast hdiv
    linear_combination hEq
  have hexp :
      2 * (Real.pi : ℂ) * Complex.I * ((x + y).val : ℂ) / (M : ℂ) =
      (2 * (Real.pi : ℂ) * Complex.I * (x.val : ℂ) / (M : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * (y.val : ℂ) / (M : ℂ)) -
        (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    rw [hcast]
    field_simp [hM0]
  rw [hexp, Complex.exp_sub, Complex.exp_nat_mul_two_pi_mul_I, div_one]

private lemma rootChar_ne_one {M : ℕ} (hM : 0 < M) {x : ZMod M} (hx : x ≠ 0) :
    rootChar M x ≠ 1 := by
  have : NeZero M := ⟨hM.ne'⟩
  unfold rootChar
  intro h1
  rw [Complex.exp_eq_one_iff] at h1
  obtain ⟨n, hn⟩ := h1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero two_ne_zero hpi) hI
  have hmul : (x.val : ℂ) = (n : ℂ) * (M : ℂ) := by
    have h1' : 2 * (Real.pi : ℂ) * Complex.I * (x.val : ℂ) =
        (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (M : ℂ) := by
      have := congrArg (· * (M : ℂ)) hn
      simpa [div_mul_cancel₀ _ hM0] using this
    apply mul_left_cancel₀ h2piI
    linear_combination h1'
  have hval_int : (x.val : ℤ) = n * (M : ℤ) := by
    exact_mod_cast hmul
  have hval_pos : 0 < x.val := by
    by_contra h0
    have hz : x.val = 0 := by omega
    exact hx ((ZMod.val_eq_zero x).mp hz)
  have hval_lt : x.val < M := ZMod.val_lt x
  have hlt1 : (0 : ℤ) < n * (M : ℤ) := by omega
  have hlt2 : n * (M : ℤ) < (M : ℤ) := by omega
  have hn_pos : 1 ≤ n := by nlinarith
  nlinarith

private lemma sum_rootChar_mul {M : ℕ} (hM : 0 < M) (x : ZMod M) :
    letI : NeZero M := ⟨hM.ne'⟩
    (∑ y : ZMod M, rootChar M (x * y)) = if x = 0 then (M : ℂ) else 0 := by
  have : NeZero M := ⟨hM.ne'⟩
  by_cases hx : x = 0
  · subst hx
    simp [rootChar_zero, ZMod.card]
  · simp only [hx, ite_false]
    set S : ℂ := ∑ y : ZMod M, rootChar M (x * y)
    have hshift : rootChar M x * S = S := by
      calc rootChar M x * S
          = ∑ y : ZMod M, rootChar M x * rootChar M (x * y) := Finset.mul_sum ..
        _ = ∑ y : ZMod M, rootChar M (x * (1 + y)) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [mul_add, mul_one, rootChar_add hM]
        _ = ∑ y : ZMod M, rootChar M (x * y) := by
            exact Fintype.sum_equiv (Equiv.addLeft (1 : ZMod M)) _ _ (fun _ => rfl)
    have hdiff : (rootChar M x - 1) * S = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr (rootChar_ne_one hM hx))

private noncomputable def evalChar {M k : ℕ} (hM : 0 < M) (b : Fin k → ZMod M) :
    Multiplicative (Fin k → ZMod M) →* ℂ where
  toFun a := ∏ i : Fin k, rootChar M ((Multiplicative.toAdd a) i * b i)
  map_one' := by
    simp [rootChar_zero]
  map_mul' a₁ a₂ := by
    simp only [toAdd_mul, Pi.add_apply, add_mul, rootChar_add hM, Finset.prod_mul_distrib]

private noncomputable def evalAlgHom {M k : ℕ} (hM : 0 < M) (b : Fin k → ZMod M) :
    R M k →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ (Fin k → ZMod M) (evalChar hM b)

private lemma evalAlgHom_apply {M k : ℕ} (hM : 0 < M) (b : Fin k → ZMod M) (w : R M k) :
    letI : NeZero M := ⟨hM.ne'⟩
    evalAlgHom hM b w = ∑ a : Fin k → ZMod M, w.coeff a * ∏ i : Fin k, rootChar M (a i * b i) := by
  have : NeZero M := ⟨hM.ne'⟩
  induction w using AddMonoidAlgebra.induction_on with
  | of a₀ =>
    rw [AddMonoidAlgebra.of_apply, toAdd_ofAdd]
    have h1 : evalAlgHom hM b (AddMonoidAlgebra.single a₀ (1 : ℂ)) =
        ∏ i : Fin k, rootChar M (a₀ i * b i) := by
      simp [evalAlgHom, evalChar]
    rw [h1]
    simp [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  | add w₁ w₂ ih₁ ih₂ =>
    rw [map_add, ih₁, ih₂, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [add_mul]
  | smul r w ih =>
    rw [map_smul, smul_eq_mul, ih, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [mul_assoc]

end OMA.Proof_mo_55007_R1_H1

theorem OMA.solution : OMA.R_mo_55007_R1.H1 := by
  intro M k hM u v hχ
  have : NeZero M := ⟨hM.ne'⟩
  open OMA.Proof_mo_55007_R1_H1 in
  set w : OMA.S_mo_55007.R M k := u - v
  have hw0 : ∀ b : Fin k → ZMod M, evalAlgHom hM b w = 0 := by
    intro b
    simp [w, map_sub, hχ (evalAlgHom hM b)]
  suffices hzero : w = 0 by exact sub_eq_zero.mp hzero
  ext a₀
  change w.coeff a₀ = 0
  have hsum0 :
      (∑ b : Fin k → ZMod M,
        (∏ i : Fin k, rootChar M (-(a₀ i) * b i)) * evalAlgHom hM b w) = 0 := by
    simp [hw0]
  have hsum_eval :
      (∑ b : Fin k → ZMod M,
        (∏ i : Fin k, rootChar M (-(a₀ i) * b i)) * evalAlgHom hM b w) =
      (M : ℂ) ^ k * w.coeff a₀ := by
    simp_rw [evalAlgHom_apply hM, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ a : Fin k → ZMod M,
        (∑ b : Fin k → ZMod M,
          (∏ i : Fin k, rootChar M (-(a₀ i) * b i)) *
            (w.coeff a * ∏ i : Fin k, rootChar M (a i * b i))) =
        if a = a₀ then (M : ℂ) ^ k * w.coeff a else 0 := by
      intro a
      have hrearr :
          (∑ b : Fin k → ZMod M,
            (∏ i : Fin k, rootChar M (-(a₀ i) * b i)) *
              (w.coeff a * ∏ i : Fin k, rootChar M (a i * b i))) =
          w.coeff a * ∑ b : Fin k → ZMod M, ∏ i : Fin k, rootChar M ((a i - a₀ i) * b i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hprod :
            (∏ i : Fin k, rootChar M (-(a₀ i) * b i)) *
              (∏ i : Fin k, rootChar M (a i * b i)) =
            ∏ i : Fin k, rootChar M ((a i - a₀ i) * b i) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [← rootChar_add hM]
          congr 1
          ring
        calc (∏ i : Fin k, rootChar M (-(a₀ i) * b i)) *
              (w.coeff a * ∏ i : Fin k, rootChar M (a i * b i))
            = w.coeff a * ((∏ i : Fin k, rootChar M (-(a₀ i) * b i)) *
                (∏ i : Fin k, rootChar M (a i * b i))) := by ring
          _ = w.coeff a * ∏ i : Fin k, rootChar M ((a i - a₀ i) * b i) := by rw [hprod]
      rw [hrearr]
      have hfactor :
          (∑ b : Fin k → ZMod M, ∏ i : Fin k, rootChar M ((a i - a₀ i) * b i)) =
          ∏ i : Fin k, ∑ y : ZMod M, rootChar M ((a i - a₀ i) * y) := by
        exact (Fintype.prod_sum (fun (i : Fin k) (y : ZMod M) =>
          rootChar M ((a i - a₀ i) * y))).symm
      rw [hfactor]
      simp_rw [sum_rootChar_mul hM]
      by_cases ha : a = a₀
      · subst ha
        simp [mul_comm]
      · simp only [ha, ite_false]
        have hex : ∃ i : Fin k, a i - a₀ i ≠ 0 := by
          by_contra hall
          push Not at hall
          exact ha (funext fun i => sub_eq_zero.mp (hall i))
        obtain ⟨i₀, hi₀⟩ := hex
        have hp0 : (∏ i : Fin k, if a i - a₀ i = 0 then (M : ℂ) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
        rw [hp0, mul_zero]
    simp_rw [hinner]
    simp
  have hMk : (M : ℂ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hM.ne')
  exact (mul_eq_zero.mp (hsum_eval.symm.trans hsum0)).resolve_left hMk
