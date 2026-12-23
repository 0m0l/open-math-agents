import OMAStatements.S_mo_495968

open OMA.S_mo_495968

namespace OMA_P_mo_495968

/-! ### Part 1: Weyl commutation relation and PBW basis -/

private lemma weyl_comm_subalg (K : Type) [Field K] :
    weylD K * weylX K - weylX K * weylD K = 1 := by
  apply Subtype.ext
  apply LinearMap.ext
  intro p
  change Polynomial.derivative (Polynomial.X * p) -
      Polynomial.X * Polynomial.derivative p = p
  rw [Polynomial.derivative_mul, Polynomial.derivative_X, one_mul, add_sub_cancel_right]

private lemma d_mul_x {R : Type} [Ring R] {x d : R} (hcomm : d * x - x * d = 1) :
    d * x = x * d + 1 := by
  have h : d * x = 1 + x * d := eq_add_of_sub_eq hcomm
  rw [h, add_comm]

private lemma d_mul_x_pow_nsmul {R : Type} [Ring R] {x d : R} (hcomm : d * x - x * d = 1) :
    ∀ n : ℕ, d * x ^ (n + 1) = x ^ (n + 1) * d + (n + 1) • x ^ n
  | 0 => by
      simp only [Nat.zero_add, pow_zero, pow_one, one_nsmul]
      exact d_mul_x hcomm
  | n + 1 => by
      have ih := d_mul_x_pow_nsmul hcomm n
      have hdx : d * x = x * d + 1 := d_mul_x hcomm
      calc d * x ^ (n + 2)
          = (d * x) * x ^ (n + 1) := by rw [pow_succ', mul_assoc]
        _ = (x * d + 1) * x ^ (n + 1) := by rw [hdx]
        _ = x * (d * x ^ (n + 1)) + x ^ (n + 1) := by rw [add_mul, one_mul, mul_assoc]
        _ = x * (x ^ (n + 1) * d + (n + 1) • x ^ n) + x ^ (n + 1) := by rw [ih]
        _ = x ^ (n + 2) * d + (n + 1) • x ^ (n + 1) + x ^ (n + 1) := by
              rw [mul_add, ← mul_assoc, ← pow_succ', mul_smul_comm, ← pow_succ']
        _ = x ^ (n + 2) * d + (n + 2) • x ^ (n + 1) := by
              rw [add_assoc, ← succ_nsmul]

private lemma weylX_pow_apply (K : Type) [Field K] :
    ∀ (i : ℕ) (p : Polynomial K),
      (((weylX K) ^ i : weylAlgebra K) : Module.End K (Polynomial K)) p =
        Polynomial.X ^ i * p
  | 0, p => by simp
  | i + 1, p => by
      have ih := weylX_pow_apply K i p
      rw [pow_succ']
      change Polynomial.X * (((weylX K) ^ i : weylAlgebra K) : Module.End K (Polynomial K)) p =
        Polynomial.X ^ (i + 1) * p
      rw [ih, ← mul_assoc, ← pow_succ']

private lemma weylD_pow_X_pow (K : Type) [Field K] :
    ∀ (j n : ℕ),
      (((weylD K) ^ j : weylAlgebra K) : Module.End K (Polynomial K)) (Polynomial.X ^ n) =
        if j ≤ n then ((Nat.descFactorial n j : ℕ) : K) • Polynomial.X ^ (n - j) else 0
  | 0, n => by simp
  | j + 1, n => by
      have ih := weylD_pow_X_pow K j n
      rw [pow_succ']
      change Polynomial.derivative
        ((((weylD K) ^ j : weylAlgebra K) : Module.End K (Polynomial K)) (Polynomial.X ^ n)) = _
      rw [ih]
      by_cases hjn : j ≤ n
      · rw [if_pos hjn, map_smul, Polynomial.derivative_X_pow]
        by_cases hj1n : j + 1 ≤ n
        · rw [if_pos hj1n]
          have hsub : n - j - 1 = n - (j + 1) := by omega
          rw [hsub, Polynomial.C_mul', smul_smul, Nat.descFactorial_succ, Nat.cast_mul, mul_comm]
        · rw [if_neg hj1n]
          have heq : n = j := by omega
          subst heq
          simp
      · rw [if_neg hjn, map_zero, if_neg (by omega)]

private lemma pbw_basis_on_D {K : Type} [Field K] [CharZero K]
    {D : Type} [Ring D] [Algebra K D] (e : D ≃ₐ[K] weylAlgebra K) :
    let x : D := e.symm (weylX K)
    let d : D := e.symm (weylD K)
    d * x - x * d = 1 ∧
      LinearIndependent K (fun p : ℕ × ℕ => x ^ p.1 * d ^ p.2) ∧
      Submodule.span K (Set.range (fun p : ℕ × ℕ => x ^ p.1 * d ^ p.2)) = ⊤ := by
  dsimp only
  set x : D := e.symm (weylX K)
  set d : D := e.symm (weylD K)
  have hcomm : d * x - x * d = 1 := by
    have h : e (d * x - x * d) = e 1 := by
      rw [map_sub, map_mul, map_mul, map_one, e.apply_symm_apply, e.apply_symm_apply]
      exact weyl_comm_subalg K
    exact e.injective h
  have hli : LinearIndependent K (fun p : ℕ × ℕ => x ^ p.1 * d ^ p.2) := by
    rw [linearIndependent_iff']
    intro s g hsum
    have hzero : ∀ j : ℕ, ∀ i : ℕ, (i, j) ∈ s → g (i, j) = 0 := by
      intro j
      induction j using Nat.strongRecOn with
      | ind j ih =>
          intro i hij
          have hesum : e (∑ p ∈ s, g p • (x ^ p.1 * d ^ p.2)) = 0 := by
            rw [hsum, map_zero]
          have heval :
              ((e (∑ p ∈ s, g p • (x ^ p.1 * d ^ p.2)) : weylAlgebra K) :
                Module.End K (Polynomial K)) (Polynomial.X ^ j) = 0 := by
            rw [hesum]
            rfl
          have hsum_apply :
              ((e (∑ p ∈ s, g p • (x ^ p.1 * d ^ p.2)) : weylAlgebra K) :
                Module.End K (Polynomial K)) (Polynomial.X ^ j) =
                ∑ p ∈ s, g p •
                  (((weylX K) ^ p.1 : weylAlgebra K) : Module.End K (Polynomial K))
                    ((((weylD K) ^ p.2 : weylAlgebra K) : Module.End K (Polynomial K))
                      (Polynomial.X ^ j)) := by
            rw [map_sum]
            have hcoe :
                ((∑ p ∈ s, e (g p • (x ^ p.1 * d ^ p.2)) : weylAlgebra K) :
                  Module.End K (Polynomial K)) =
                  ∑ p ∈ s, g p •
                    ((((weylX K) ^ p.1 : weylAlgebra K) : Module.End K (Polynomial K)) *
                    (((weylD K) ^ p.2 : weylAlgebra K) : Module.End K (Polynomial K))) := by
              change (weylAlgebra K).val (∑ p ∈ s, e (g p • (x ^ p.1 * d ^ p.2))) = _
              rw [map_sum]
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [map_smul, map_mul, map_pow, map_pow, e.apply_symm_apply, e.apply_symm_apply]
              rfl
            rw [hcoe, LinearMap.sum_apply]
            rfl
          rw [hsum_apply] at heval
          have hcoeff := congrArg (fun q : Polynomial K => q.coeff i) heval
          rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hcoeff
          have hterm : ∀ p ∈ s,
              (g p • (((weylX K) ^ p.1 : weylAlgebra K) : Module.End K (Polynomial K))
                ((((weylD K) ^ p.2 : weylAlgebra K) : Module.End K (Polynomial K))
                  (Polynomial.X ^ j))).coeff i =
                if p = (i, j) then g (i, j) * (Nat.factorial j : K) else 0 := by
            intro p hp
            rw [weylD_pow_X_pow]
            by_cases hlt : p.2 < j
            · have hgp : g p = 0 := ih p.2 hlt p.1 (by rwa [Prod.mk.eta])
              have hne : p ≠ (i, j) := fun heq => by rw [heq] at hlt; exact Nat.lt_irrefl j hlt
              rw [hgp, zero_smul, Polynomial.coeff_zero, if_neg hne]
            · by_cases heq2 : p.2 = j
              · rw [heq2, if_pos le_rfl, Nat.sub_self, pow_zero, Nat.descFactorial_self,
                    weylX_pow_apply, mul_smul_comm, mul_one, smul_smul, Polynomial.coeff_smul,
                    smul_eq_mul, Polynomial.coeff_X_pow]
                by_cases heq1 : p.1 = i
                · have hp_eq : p = (i, j) := Prod.ext heq1 heq2
                  rw [if_pos heq1.symm, mul_one, if_pos hp_eq, hp_eq]
                · have hp_ne : p ≠ (i, j) := fun h => heq1 (congrArg Prod.fst h)
                  rw [if_neg (Ne.symm heq1), mul_zero, if_neg hp_ne]
              · have hgt : ¬ (p.2 ≤ j) := by omega
                have hp_ne : p ≠ (i, j) := fun h => heq2 (congrArg Prod.snd h)
                rw [if_neg hgt, map_zero, smul_zero, Polynomial.coeff_zero, if_neg hp_ne]
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s (i, j), if_pos hij] at hcoeff
          have hfac : (Nat.factorial j : K) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
          exact (mul_eq_zero.mp hcoeff).resolve_right hfac
    intro p hp
    exact hzero p.2 p.1 (by rwa [Prod.mk.eta])
  have hsp : Submodule.span K (Set.range (fun p : ℕ × ℕ => x ^ p.1 * d ^ p.2)) = ⊤ := by
    set S : Submodule K D := Submodule.span K (Set.range (fun p : ℕ × ℕ => x ^ p.1 * d ^ p.2))
    have hmem_mon : ∀ i j : ℕ, x ^ i * d ^ j ∈ S := fun i j =>
      Submodule.subset_span ⟨(i, j), rfl⟩
    have h1 : (1 : D) ∈ S := by simpa using hmem_mon 0 0
    have hmulX : ∀ b ∈ S, x * b ∈ S := by
      intro b hb
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
      · rintro _ ⟨⟨i, j⟩, rfl⟩
        have h : x * (x ^ i * d ^ j) = x ^ (i + 1) * d ^ j := by
          rw [← mul_assoc, ← pow_succ']
        rw [h]
        exact hmem_mon (i + 1) j
      · simp
      · intro u v _ _ hu hv
        rw [mul_add]
        exact S.add_mem hu hv
      · intro c u _ hu
        rw [mul_smul_comm]
        exact S.smul_mem c hu
    have hmulD : ∀ b ∈ S, d * b ∈ S := by
      intro b hb
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
      · rintro _ ⟨⟨i, j⟩, rfl⟩
        cases i with
        | zero =>
            have h : d * (x ^ 0 * d ^ j) = x ^ 0 * d ^ (j + 1) := by
              simp [pow_succ']
            rw [h]
            exact hmem_mon 0 (j + 1)
        | succ k =>
            have hd := d_mul_x_pow_nsmul hcomm k
            have h : d * (x ^ (k + 1) * d ^ j) =
                x ^ (k + 1) * d ^ (j + 1) + (k + 1) • (x ^ k * d ^ j) := by
              rw [← mul_assoc, hd, add_mul, mul_assoc, ← pow_succ', smul_mul_assoc]
            rw [h]
            exact S.add_mem (hmem_mon (k + 1) (j + 1)) (S.nsmul_mem (hmem_mon k j) (k + 1))
      · simp
      · intro u v _ _ hu hv
        rw [mul_add]
        exact S.add_mem hu hv
      · intro c u _ hu
        rw [mul_smul_comm]
        exact S.smul_mem c hu
    have hcl : ∀ f (hf : f ∈ weylAlgebra K), ∀ b ∈ S, e.symm ⟨f, hf⟩ * b ∈ S := by
      intro f hf
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hf
      · intro g hg b hb
        rcases hg with rfl | rfl
        · exact hmulX b hb
        · exact hmulD b hb
      · intro c b hb
        have h : e.symm ⟨algebraMap K (Module.End K (Polynomial K)) c,
            (weylAlgebra K).algebraMap_mem c⟩ * b = c • b := by
          have hc : (⟨algebraMap K (Module.End K (Polynomial K)) c,
              (weylAlgebra K).algebraMap_mem c⟩ : weylAlgebra K) = algebraMap K (weylAlgebra K) c := rfl
          rw [hc, AlgEquiv.commutes, Algebra.smul_def]
        rw [h]
        exact S.smul_mem c hb
      · intro f₁ f₂ hf₁ hf₂ ih₁ ih₂ b hb
        have hadd : (⟨f₁ + f₂, (weylAlgebra K).add_mem hf₁ hf₂⟩ : weylAlgebra K) =
            ⟨f₁, hf₁⟩ + ⟨f₂, hf₂⟩ := rfl
        rw [hadd, map_add, add_mul]
        exact S.add_mem (ih₁ b hb) (ih₂ b hb)
      · intro f₁ f₂ hf₁ hf₂ ih₁ ih₂ b hb
        have hmul : (⟨f₁ * f₂, (weylAlgebra K).mul_mem hf₁ hf₂⟩ : weylAlgebra K) =
            ⟨f₁, hf₁⟩ * ⟨f₂, hf₂⟩ := rfl
        rw [hmul, map_mul, mul_assoc]
        exact ih₁ _ (ih₂ b hb)
    rw [eq_top_iff]
    intro a _
    have h := hcl (e a).1 (e a).2 1 h1
    simpa [e.symm_apply_apply] using h
  exact ⟨hcomm, hli, hsp⟩

/-! ### Part 2: Canonical involutive anti-isomorphism and enveloping isomorphism -/

private lemma exists_anti_equiv {K : Type} [Field K] {D : Type} [Ring D] [Algebra K D]
    {x d : D} (hcomm : d * x - x * d = 1)
    (hli : LinearIndependent K (fun p : ℕ × ℕ => x ^ p.1 * d ^ p.2))
    (hsp : Submodule.span K (Set.range (fun p : ℕ × ℕ => x ^ p.1 * d ^ p.2)) = ⊤) :
    ∃ φ : D ≃ₐ[K] Dᵐᵒᵖ,
      φ x = MulOpposite.op x ∧
      φ d = -MulOpposite.op d ∧
      (∀ a : D, (φ (φ a).unop).unop = a) ∧
      ∃ φ_env : TensorProduct K D D ≃ₐ[K] TensorProduct K D Dᵐᵒᵖ,
        ∀ a b : D,
          φ_env (TensorProduct.tmul K a b) = TensorProduct.tmul K a (φ b) := by
  let lc : ((ℕ × ℕ) →₀ K) →ₗ[K] D :=
    Finsupp.linearCombination K (fun p : ℕ × ℕ => x ^ p.1 * d ^ p.2)
  have hbij : Function.Bijective lc := by
    refine ⟨?_, ?_⟩
    · exact linearIndependent_iff_injective_finsuppLinearCombination.mp hli
    · rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination, hsp]
  let toCoords : D ≃ₗ[K] ((ℕ × ℕ) →₀ K) := (LinearEquiv.ofBijective lc hbij).symm
  let tau : D →ₗ[K] D :=
    (Finsupp.linearCombination K (fun p : ℕ × ℕ => (-d) ^ p.2 * x ^ p.1)).comp
      toCoords.toLinearMap
  have htau_mon : ∀ i j : ℕ, tau (x ^ i * d ^ j) = (-d) ^ j * x ^ i := by
    intro i j
    have hlc : lc (Finsupp.single (i, j) (1 : K)) = x ^ i * d ^ j := by
      simp [lc]
    have htc : toCoords (x ^ i * d ^ j) = Finsupp.single (i, j) (1 : K) := by
      rw [← hlc]
      exact (LinearEquiv.ofBijective lc hbij).symm_apply_apply _
    change (Finsupp.linearCombination K (fun p : ℕ × ℕ => (-d) ^ p.2 * x ^ p.1))
        (toCoords (x ^ i * d ^ j)) = (-d) ^ j * x ^ i
    rw [htc]
    simp
  have htau_one : tau 1 = 1 := by simpa using htau_mon 0 0
  have htau_x : tau x = x := by simpa using htau_mon 1 0
  have htau_d : tau d = -d := by simpa using htau_mon 0 1
  have hspan_ind : ∀ (P : D → Prop),
      (∀ i j : ℕ, P (x ^ i * d ^ j)) →
      P 0 →
      (∀ u v, P u → P v → P (u + v)) →
      (∀ (c : K) u, P u → P (c • u)) →
      ∀ a : D, P a := by
    intro P hmon h0 hadd hsmul a
    have ha : a ∈ Submodule.span K (Set.range (fun p : ℕ × ℕ => x ^ p.1 * d ^ p.2)) := by
      rw [hsp]; trivial
    refine Submodule.span_induction ?_ h0 (fun u v _ _ hu hv => hadd u v hu hv)
      (fun c u _ hu => hsmul c u hu) ha
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact hmon i j
  have htau_mulX : ∀ a : D, tau (x * a) = tau a * x := by
    refine hspan_ind (fun a => tau (x * a) = tau a * x) ?_ ?_ ?_ ?_
    · intro i j
      rw [← mul_assoc, ← pow_succ', htau_mon (i + 1) j, htau_mon i j, mul_assoc, ← pow_succ]
    · simp
    · intro u v hu hv
      rw [mul_add, map_add, map_add, add_mul, hu, hv]
    · intro c u hu
      rw [mul_smul_comm, map_smul, map_smul, smul_mul_assoc, hu]
  have htau_mulD : ∀ a : D, tau (d * a) = tau a * (-d) := by
    refine hspan_ind (fun a => tau (d * a) = tau a * (-d)) ?_ ?_ ?_ ?_
    · intro i j
      cases i with
      | zero =>
          have h1 : tau (d ^ (j + 1)) = (-d) ^ (j + 1) := by
            simpa using htau_mon 0 (j + 1)
          have h2 : tau (d ^ j) = (-d) ^ j := by
            simpa using htau_mon 0 j
          simp only [pow_zero, one_mul]
          rw [← pow_succ', h1, h2, pow_succ]
      | succ k =>
          have hd := d_mul_x_pow_nsmul hcomm k
          have h1 : d * (x ^ (k + 1) * d ^ j) =
              x ^ (k + 1) * d ^ (j + 1) + (k + 1) • (x ^ k * d ^ j) := by
            rw [← mul_assoc, hd, add_mul, mul_assoc, ← pow_succ', smul_mul_assoc]
          rw [h1, map_add, map_nsmul, htau_mon (k + 1) (j + 1), htau_mon k j, htau_mon (k + 1) j]
          calc (-d) ^ (j + 1) * x ^ (k + 1) + (k + 1) • ((-d) ^ j * x ^ k)
              = (-d) ^ j * ((-d) * x ^ (k + 1) + (k + 1) • x ^ k) := by
                  rw [pow_succ, mul_assoc, mul_add, mul_smul_comm]
            _ = (-d) ^ j * (-(d * x ^ (k + 1)) + (k + 1) • x ^ k) := by
                  rw [neg_mul]
            _ = (-d) ^ j * (-(x ^ (k + 1) * d + (k + 1) • x ^ k) + (k + 1) • x ^ k) := by
                  rw [hd]
            _ = (-d) ^ j * (-(x ^ (k + 1) * d)) := by
                  rw [neg_add, add_assoc, neg_add_cancel, add_zero]
            _ = (-d) ^ j * x ^ (k + 1) * -d := by
                  rw [mul_neg, mul_neg, mul_assoc]
    · simp
    · intro u v hu hv
      rw [mul_add, map_add, map_add, add_mul, hu, hv]
    · intro c u hu
      rw [mul_smul_comm, map_smul, map_smul, smul_mul_assoc, hu]
  have htau_mul : ∀ a b : D, tau (a * b) = tau b * tau a := by
    intro a b
    refine hspan_ind (fun u => tau (u * b) = tau b * tau u) ?_ ?_ ?_ ?_ a
    · intro i j
      have hpowD : ∀ n : ℕ, ∀ c : D, tau (d ^ n * c) = tau c * (-d) ^ n := by
        intro n
        induction n with
        | zero => intro c; simp
        | succ n ih =>
            intro c
            rw [pow_succ', mul_assoc, htau_mulD, ih, pow_succ, mul_assoc]
      have hpowX : ∀ m : ℕ, ∀ c : D, tau (x ^ m * c) = tau c * x ^ m := by
        intro m
        induction m with
        | zero => intro c; simp
        | succ m ih =>
            intro c
            rw [pow_succ', mul_assoc, htau_mulX, ih, mul_assoc, ← pow_succ, pow_succ']
      rw [mul_assoc, hpowX, hpowD, htau_mon i j, mul_assoc]
    · simp
    · intro u v hu hv
      rw [add_mul, map_add, map_add, mul_add, hu, hv]
    · intro c u hu
      rw [smul_mul_assoc, map_smul, map_smul, mul_smul_comm, hu]
  have htau_invol : ∀ a : D, tau (tau a) = a := by
    refine hspan_ind (fun a => tau (tau a) = a) ?_ ?_ ?_ ?_
    · intro i j
      rw [htau_mon i j, htau_mul]
      have hpowX : ∀ m : ℕ, tau (x ^ m) = x ^ m := by
        intro m
        induction m with
        | zero => simpa using htau_one
        | succ m ih => rw [pow_succ', htau_mulX, ih, ← pow_succ, pow_succ']
      have hpowNegD : ∀ n : ℕ, tau ((-d) ^ n) = d ^ n := by
        intro n
        induction n with
        | zero => simpa using htau_one
        | succ n ih =>
            rw [pow_succ', neg_mul, map_neg, htau_mulD, ih, mul_neg, neg_neg, ← pow_succ, pow_succ']
      rw [hpowX, hpowNegD]
    · simp
    · intro u v hu hv
      rw [map_add, map_add, hu, hv]
    · intro c u hu
      rw [map_smul, map_smul, hu]
  let φ : D ≃ₐ[K] Dᵐᵒᵖ :=
    { toFun := fun a => MulOpposite.op (tau a)
      invFun := fun b => tau b.unop
      left_inv := htau_invol
      right_inv := fun b => by
        change MulOpposite.op (tau (tau b.unop)) = b
        rw [htau_invol, MulOpposite.op_unop]
      map_mul' := fun a b => by
        change MulOpposite.op (tau (a * b)) = MulOpposite.op (tau a) * MulOpposite.op (tau b)
        rw [htau_mul, MulOpposite.op_mul]
      map_add' := fun a b => by
        change MulOpposite.op (tau (a + b)) = MulOpposite.op (tau a) + MulOpposite.op (tau b)
        rw [map_add, MulOpposite.op_add]
      commutes' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one, map_smul, htau_one, MulOpposite.op_smul,
            MulOpposite.op_one, Algebra.algebraMap_eq_smul_one] }
  refine ⟨φ, ?_, ?_, htau_invol, Algebra.TensorProduct.congr AlgEquiv.refl φ, ?_⟩
  · change MulOpposite.op (tau x) = MulOpposite.op x
    rw [htau_x]
  · change MulOpposite.op (tau d) = -MulOpposite.op d
    rw [htau_d, MulOpposite.op_neg]
  · intro a b
    rfl

/-! ### Part 3: Koszul resolution exactness via inner derivations in `D^e` -/

private lemma tp_mul_neg {K : Type} [Field K] {D : Type} [Ring D] [Algebra K D]
    (a b : TensorProduct K D Dᵐᵒᵖ) : a * (-b) = -(a * b) :=
  eq_neg_of_add_eq_zero_left (by rw [← mul_add, neg_add_cancel, mul_zero])

private lemma tp_neg_mul {K : Type} [Field K] {D : Type} [Ring D] [Algebra K D]
    (a b : TensorProduct K D Dᵐᵒᵖ) : (-a) * b = -(a * b) :=
  eq_neg_of_add_eq_zero_left (by rw [← add_mul, neg_add_cancel, zero_mul])

private lemma koszul_comm {K : Type} [Field K] {D : Type} [Ring D] [Algebra K D]
    {x d : D} (hcomm : d * x - x * d = 1) :
    koszulElem K D d * koszulElem K D x = koszulElem K D x * koszulElem K D d := by
  have hdx : d * x = x * d + 1 := d_mul_x hcomm
  unfold koszulElem
  rw [sub_mul, sub_mul, mul_sub, mul_sub, mul_sub, mul_sub]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, ← MulOpposite.op_mul]
  rw [hdx]
  simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, MulOpposite.op_add, MulOpposite.op_one]
  abel

private lemma envMul_tmul {K : Type} [Field K] {D : Type} [Ring D] [Algebra K D]
    (a b : D) : envMul K D (TensorProduct.tmul K a (MulOpposite.op b)) = a * b := by
  rfl

private lemma envMul_mul_koszul {K : Type} [Field K] {D : Type} [Ring D] [Algebra K D]
    (z : TensorProduct K D Dᵐᵒᵖ) (a : D) :
    envMul K D (z * koszulElem K D a) = 0 := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul u v =>
      obtain ⟨v', rfl⟩ := MulOpposite.op_surjective v
      unfold koszulElem
      rw [mul_sub, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          mul_one, mul_one, ← MulOpposite.op_mul, map_sub, envMul_tmul, envMul_tmul,
          mul_assoc, sub_self]
  | add z₁ z₂ h₁ h₂ =>
      rw [add_mul, map_add, h₁, h₂, add_zero]

private lemma ad_leibniz {R : Type} [Ring R] (c u v : R) :
    c * (u * v) - (u * v) * c = (c * u - u * c) * v + u * (c * v - v * c) := by
  rw [sub_mul, mul_sub, mul_assoc, mul_assoc, mul_assoc]
  abel

private lemma ad_pow_nsmul {R : Type} [Ring R]
    (c u : R) (hcu : c * u - u * c = 1) :
    ∀ n : ℕ, c * u ^ (n + 1) - u ^ (n + 1) * c = (n + 1) • u ^ n
  | 0 => by simpa using hcu
  | n + 1 => by
      have ih := ad_pow_nsmul c u hcu n
      rw [pow_succ', ad_leibniz, hcu, one_mul, ih, mul_smul_comm, ← pow_succ', add_comm, ← succ_nsmul]

private lemma koszul_resolution_exact {K : Type} [Field K] [CharZero K]
    {D : Type} [Ring D] [Algebra K D]
    {x d : D} (hcomm : d * x - x * d = 1)
    (hsp : Submodule.span K (Set.range (fun p : ℕ × ℕ => x ^ p.1 * d ^ p.2)) = ⊤) :
    let X_e : TensorProduct K D Dᵐᵒᵖ := koszulElem K D x
    let P_e : TensorProduct K D Dᵐᵒᵖ := koszulElem K D d
    P_e * X_e = X_e * P_e ∧
      (∀ w : TensorProduct K D Dᵐᵒᵖ,
        w * P_e = 0 ∧ -(w * X_e) = 0 → w = 0) ∧
      (∀ u v : TensorProduct K D Dᵐᵒᵖ,
        u * X_e + v * P_e = 0 ↔
          ∃ w : TensorProduct K D Dᵐᵒᵖ, u = w * P_e ∧ v = -(w * X_e)) ∧
      (∀ z : TensorProduct K D Dᵐᵒᵖ,
        envMul K D z = 0 ↔
          ∃ u v : TensorProduct K D Dᵐᵒᵖ, z = u * X_e + v * P_e) ∧
      Function.Surjective (envMul K D) ∧
      (∀ a b c : D,
        envMul K D (TensorProduct.tmul K a (MulOpposite.op b) *
          TensorProduct.tmul K c (1 : Dᵐᵒᵖ)) = a * c * b) := by
  dsimp only
  set X_e : TensorProduct K D Dᵐᵒᵖ := koszulElem K D x
  set P_e : TensorProduct K D Dᵐᵒᵖ := koszulElem K D d
  have hXP : P_e * X_e = X_e * P_e := koszul_comm hcomm
  -- Coordinate map `fromCoords : ((ℕ × ℕ) →₀ D) →ₗ[K] D^e`
  let monMap : ℕ × ℕ → D →ₗ[K] TensorProduct K D Dᵐᵒᵖ := fun p =>
    { toFun := fun a => TensorProduct.tmul K a (1 : Dᵐᵒᵖ) * X_e ^ p.1 * P_e ^ p.2
      map_add' := fun a₁ a₂ => by rw [TensorProduct.add_tmul, add_mul, add_mul]
      map_smul' := fun c a => by
        change TensorProduct.tmul K (c • a) (1 : Dᵐᵒᵖ) * X_e ^ p.1 * P_e ^ p.2 =
          c • (TensorProduct.tmul K a (1 : Dᵐᵒᵖ) * X_e ^ p.1 * P_e ^ p.2)
        rw [← TensorProduct.smul_tmul', smul_mul_assoc, smul_mul_assoc] }
  let fromCoords : ((ℕ × ℕ) →₀ D) →ₗ[K] TensorProduct K D Dᵐᵒᵖ :=
    Finsupp.lsum K monMap
  have hfc_single : ∀ (p : ℕ × ℕ) (a : D),
      fromCoords (Finsupp.single p a) =
        TensorProduct.tmul K a (1 : Dᵐᵒᵖ) * X_e ^ p.1 * P_e ^ p.2 := by
    intro p a
    simp [fromCoords, monMap]
  -- Shift maps on `((ℕ × ℕ) →₀ D)`
  let shiftX : ((ℕ × ℕ) →₀ D) →ₗ[K] ((ℕ × ℕ) →₀ D) :=
    Finsupp.lsum K (fun p => Finsupp.lsingle (p.1 + 1, p.2))
  let shiftP : ((ℕ × ℕ) →₀ D) →ₗ[K] ((ℕ × ℕ) →₀ D) :=
    Finsupp.lsum K (fun p => Finsupp.lsingle (p.1, p.2 + 1))
  have hfc_shiftX : ∀ f : (ℕ × ℕ) →₀ D, fromCoords (shiftX f) = fromCoords f * X_e := by
    intro f
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f₁ f₂ h₁ h₂ => rw [map_add, map_add, map_add, add_mul, h₁, h₂]
    | single p a =>
        simp only [shiftX, Finsupp.lsum_single, Finsupp.lsingle_apply, hfc_single]
        have hcomm_P : P_e ^ p.2 * X_e = X_e * P_e ^ p.2 := Commute.pow_left hXP p.2
        calc TensorProduct.tmul K a (1 : Dᵐᵒᵖ) * X_e ^ (p.1 + 1) * P_e ^ p.2
            = TensorProduct.tmul K a (1 : Dᵐᵒᵖ) * X_e ^ p.1 * (X_e * P_e ^ p.2) := by
                rw [pow_succ, mul_assoc, mul_assoc, ← mul_assoc (TensorProduct.tmul K a (1 : Dᵐᵒᵖ))]
          _ = TensorProduct.tmul K a (1 : Dᵐᵒᵖ) * X_e ^ p.1 * (P_e ^ p.2 * X_e) := by
                rw [hcomm_P]
          _ = TensorProduct.tmul K a (1 : Dᵐᵒᵖ) * X_e ^ p.1 * P_e ^ p.2 * X_e := by
                rw [← mul_assoc]
  have hfc_shiftP : ∀ f : (ℕ × ℕ) →₀ D, fromCoords (shiftP f) = fromCoords f * P_e := by
    intro f
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f₁ f₂ h₁ h₂ => rw [map_add, map_add, map_add, add_mul, h₁, h₂]
    | single p a =>
        simp only [shiftP, Finsupp.lsum_single, Finsupp.lsingle_apply, hfc_single]
        rw [pow_succ, ← mul_assoc]
  have hshiftX_apply : ∀ (f : (ℕ × ℕ) →₀ D) (i j : ℕ),
      shiftX f (i, j) = if 0 < i then f (i - 1, j) else 0 := by
    intro f i j
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f₁ f₂ h₁ h₂ =>
        rw [map_add, Finsupp.add_apply, h₁, h₂]
        split_ifs <;> simp
    | single p a =>
        simp only [shiftX, Finsupp.lsum_single, Finsupp.lsingle_apply, Finsupp.single_apply]
        by_cases hi : 0 < i
        · rw [if_pos hi]
          have hiff : (p.1 + 1, p.2) = (i, j) ↔ p = (i - 1, j) := by
            constructor
            · rintro h
              have h1 := congrArg Prod.fst h
              have h2 := congrArg Prod.snd h
              exact Prod.ext (by omega) h2
            · rintro rfl
              exact Prod.ext (by omega) rfl
          by_cases hp : p = (i - 1, j)
          · rw [if_pos (hiff.mpr hp), if_pos hp]
          · rw [if_neg (fun h => hp (hiff.mp h)), if_neg hp]
        · rw [if_neg hi]
          have hne : (p.1 + 1, p.2) ≠ (i, j) := fun h => by
            have h1 := congrArg Prod.fst h
            omega
          rw [if_neg hne]
  have hshiftP_apply : ∀ (f : (ℕ × ℕ) →₀ D) (i j : ℕ),
      shiftP f (i, j) = if 0 < j then f (i, j - 1) else 0 := by
    intro f i j
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f₁ f₂ h₁ h₂ =>
        rw [map_add, Finsupp.add_apply, h₁, h₂]
        split_ifs <;> simp
    | single p a =>
        simp only [shiftP, Finsupp.lsum_single, Finsupp.lsingle_apply, Finsupp.single_apply]
        by_cases hj : 0 < j
        · rw [if_pos hj]
          have hiff : (p.1, p.2 + 1) = (i, j) ↔ p = (i, j - 1) := by
            constructor
            · rintro h
              have h1 := congrArg Prod.fst h
              have h2 := congrArg Prod.snd h
              exact Prod.ext h1 (by omega)
            · rintro rfl
              exact Prod.ext rfl (by omega)
          by_cases hp : p = (i, j - 1)
          · rw [if_pos (hiff.mpr hp), if_pos hp]
          · rw [if_neg (fun h => hp (hiff.mp h)), if_neg hp]
        · rw [if_neg hj]
          have hne : (p.1, p.2 + 1) ≠ (i, j) := fun h => by
            have h2 := congrArg Prod.snd h
            omega
          rw [if_neg hne]
  have hmu_fc : ∀ f : (ℕ × ℕ) →₀ D, envMul K D (fromCoords f) = f (0, 0) := by
    intro f
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f₁ f₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, Finsupp.add_apply]
    | single p a =>
        rw [hfc_single, Finsupp.single_apply]
        rcases p with ⟨i, j⟩
        cases j with
        | succ j' =>
            rw [pow_succ, ← mul_assoc, envMul_mul_koszul]
            have hne : ((i, j' + 1) : ℕ × ℕ) ≠ (0, 0) := by simp
            rw [if_neg hne]
        | zero =>
            rw [pow_zero, mul_one]
            cases i with
            | succ i' =>
                rw [pow_succ, ← mul_assoc, envMul_mul_koszul]
                have hne : ((i' + 1, 0) : ℕ × ℕ) ≠ (0, 0) := by simp
                rw [if_neg hne]
            | zero =>
                rw [pow_zero, mul_one, if_pos rfl]
                simpa using envMul_tmul (K := K) a 1
  -- Inner derivations `adPR` and `adNegXR` to prove `fromCoords` is injective
  let xR : TensorProduct K D Dᵐᵒᵖ := TensorProduct.tmul K (1 : D) (MulOpposite.op x)
  let pR : TensorProduct K D Dᵐᵒᵖ := TensorProduct.tmul K (1 : D) (MulOpposite.op d)
  let adPR : TensorProduct K D Dᵐᵒᵖ →ₗ[K] TensorProduct K D Dᵐᵒᵖ :=
    { toFun := fun w => pR * w - w * pR
      map_add' := fun w₁ w₂ => by rw [mul_add, add_mul]; abel
      map_smul' := fun c w => by
        simp only [mul_smul_comm, smul_mul_assoc, smul_sub, RingHom.id_apply] }
  let adNegXR : TensorProduct K D Dᵐᵒᵖ →ₗ[K] TensorProduct K D Dᵐᵒᵖ :=
    { toFun := fun w => (-xR) * w - w * (-xR)
      map_add' := fun w₁ w₂ => by rw [mul_add, add_mul]; abel
      map_smul' := fun c w => by
        simp only [mul_smul_comm, smul_mul_assoc, smul_sub, RingHom.id_apply] }
  have hpR_comm_left : ∀ a : D, pR * TensorProduct.tmul K a (1 : Dᵐᵒᵖ) -
      TensorProduct.tmul K a (1 : Dᵐᵒᵖ) * pR = 0 := by
    intro a
    simp only [pR, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, sub_self]
  have hxR_comm_left : ∀ a : D, (-xR) * TensorProduct.tmul K a (1 : Dᵐᵒᵖ) -
      TensorProduct.tmul K a (1 : Dᵐᵒᵖ) * (-xR) = 0 := by
    intro a
    rw [tp_neg_mul, tp_mul_neg]
    have h : xR * TensorProduct.tmul K a (1 : Dᵐᵒᵖ) =
        TensorProduct.tmul K a (1 : Dᵐᵒᵖ) * xR := by
      simp only [xR, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [h, sub_self]
  have hpR_X : pR * X_e - X_e * pR = 1 := by
    have hdx : d * x = x * d + 1 := d_mul_x hcomm
    show pR * (TensorProduct.tmul K x 1 - xR) - (TensorProduct.tmul K x 1 - xR) * pR = 1
    rw [mul_sub, sub_mul]
    have hcomm_x : pR * TensorProduct.tmul K x (1 : Dᵐᵒᵖ) =
        TensorProduct.tmul K x (1 : Dᵐᵒᵖ) * pR := sub_eq_zero.mp (hpR_comm_left x)
    rw [hcomm_x]
    have hsub : TensorProduct.tmul K x (1 : Dᵐᵒᵖ) * pR - pR * xR -
        (TensorProduct.tmul K x (1 : Dᵐᵒᵖ) * pR - xR * pR) = xR * pR - pR * xR := by abel
    rw [hsub]
    simp only [xR, pR, Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← MulOpposite.op_mul]
    rw [hdx, MulOpposite.op_add, MulOpposite.op_one, TensorProduct.tmul_add]
    have h1 : (1 : TensorProduct K D Dᵐᵒᵖ) = TensorProduct.tmul K (1 : D) (1 : Dᵐᵒᵖ) := rfl
    rw [h1]
    abel
  have hpR_P : pR * P_e - P_e * pR = 0 := by
    show pR * (TensorProduct.tmul K d 1 - pR) - (TensorProduct.tmul K d 1 - pR) * pR = 0
    rw [mul_sub, sub_mul]
    have hcomm_d : pR * TensorProduct.tmul K d (1 : Dᵐᵒᵖ) =
        TensorProduct.tmul K d (1 : Dᵐᵒᵖ) * pR := sub_eq_zero.mp (hpR_comm_left d)
    rw [hcomm_d, sub_self]
  have hnegxR_X : (-xR) * X_e - X_e * (-xR) = 0 := by
    show (-xR) * (TensorProduct.tmul K x 1 - xR) - (TensorProduct.tmul K x 1 - xR) * (-xR) = 0
    rw [mul_sub, sub_mul]
    have hcomm_x : (-xR) * TensorProduct.tmul K x (1 : Dᵐᵒᵖ) =
        TensorProduct.tmul K x (1 : Dᵐᵒᵖ) * (-xR) := sub_eq_zero.mp (hxR_comm_left x)
    rw [hcomm_x, tp_neg_mul, tp_mul_neg, tp_mul_neg]; abel
  have hnegxR_P : (-xR) * P_e - P_e * (-xR) = 1 := by
    have hdx : d * x = x * d + 1 := d_mul_x hcomm
    show (-xR) * (TensorProduct.tmul K d 1 - pR) - (TensorProduct.tmul K d 1 - pR) * (-xR) = 1
    rw [mul_sub, sub_mul]
    have hcomm_d : (-xR) * TensorProduct.tmul K d (1 : Dᵐᵒᵖ) =
        TensorProduct.tmul K d (1 : Dᵐᵒᵖ) * (-xR) := sub_eq_zero.mp (hxR_comm_left d)
    rw [hcomm_d]
    have hsub : TensorProduct.tmul K d (1 : Dᵐᵒᵖ) * (-xR) - (-xR) * pR -
        (TensorProduct.tmul K d (1 : Dᵐᵒᵖ) * (-xR) - pR * (-xR)) = xR * pR - pR * xR := by
      rw [tp_neg_mul, tp_mul_neg, tp_mul_neg]
      abel
    rw [hsub]
    simp only [xR, pR, Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← MulOpposite.op_mul]
    rw [hdx, MulOpposite.op_add, MulOpposite.op_one, TensorProduct.tmul_add]
    have h1 : (1 : TensorProduct K D Dᵐᵒᵖ) = TensorProduct.tmul K (1 : D) (1 : Dᵐᵒᵖ) := rfl
    rw [h1]
    abel
  have hadPR_mon : ∀ (a : D) (m n : ℕ),
      adPR (TensorProduct.tmul K a (1 : Dᵐᵒᵖ) * X_e ^ m * P_e ^ n) =
        if m = 0 then 0
        else m • (TensorProduct.tmul K a (1 : Dᵐᵒᵖ) * X_e ^ (m - 1) * P_e ^ n) := by
    intro a m n
    have hpR_Pn : pR * P_e ^ n - P_e ^ n * pR = 0 :=
      sub_eq_zero.mpr (Commute.pow_right (sub_eq_zero.mp hpR_P) n)
    change pR * (TensorProduct.tmul K a 1 * X_e ^ m * P_e ^ n) -
      TensorProduct.tmul K a 1 * X_e ^ m * P_e ^ n * pR = _
    rw [ad_leibniz pR (TensorProduct.tmul K a 1 * X_e ^ m) (P_e ^ n), hpR_Pn, mul_zero, add_zero]
    rw [ad_leibniz pR (TensorProduct.tmul K a 1) (X_e ^ m), hpR_comm_left a, zero_mul, zero_add]
    cases m with
    | zero => simp
    | succ m' =>
        rw [if_neg (Nat.succ_ne_zero m'), Nat.succ_sub_one]
        rw [ad_pow_nsmul pR X_e hpR_X m', mul_smul_comm, smul_mul_assoc]
  have hadNegXR_mon : ∀ (a : D) (m n : ℕ),
      adNegXR (TensorProduct.tmul K a (1 : Dᵐᵒᵖ) * X_e ^ m * P_e ^ n) =
        if n = 0 then 0
        else n • (TensorProduct.tmul K a (1 : Dᵐᵒᵖ) * X_e ^ m * P_e ^ (n - 1)) := by
    intro a m n
    have hxR_Xm : (-xR) * X_e ^ m - X_e ^ m * (-xR) = 0 :=
      sub_eq_zero.mpr (Commute.pow_right (sub_eq_zero.mp hnegxR_X) m)
    change (-xR) * (TensorProduct.tmul K a 1 * X_e ^ m * P_e ^ n) -
      TensorProduct.tmul K a 1 * X_e ^ m * P_e ^ n * (-xR) = _
    rw [ad_leibniz (-xR) (TensorProduct.tmul K a 1 * X_e ^ m) (P_e ^ n)]
    rw [ad_leibniz (-xR) (TensorProduct.tmul K a 1) (X_e ^ m), hxR_comm_left a, hxR_Xm,
        zero_mul, mul_zero, add_zero, zero_mul, zero_add]
    cases n with
    | zero => simp
    | succ n' =>
        rw [if_neg (Nat.succ_ne_zero n'), Nat.succ_sub_one]
        rw [ad_pow_nsmul (-xR) P_e hnegxR_P n', mul_smul_comm]
  have hadPR_iter : ∀ (k : ℕ) (a : D) (m n : ℕ),
      (adPR ^ k) (TensorProduct.tmul K a (1 : Dᵐᵒᵖ) * X_e ^ m * P_e ^ n) =
        if k ≤ m then
          (Nat.descFactorial m k) •
            (TensorProduct.tmul K a (1 : Dᵐᵒᵖ) * X_e ^ (m - k) * P_e ^ n)
        else 0 := by
    intro k
    induction k with
    | zero => intro a m n; simp
    | succ k ih =>
        intro a m n
        rw [pow_succ', Module.End.mul_apply, ih]
        by_cases hkm : k ≤ m
        · rw [if_pos hkm, map_nsmul, hadPR_mon]
          by_cases hk1m : k + 1 ≤ m
          · rw [if_pos hk1m, if_neg (by omega), ← mul_nsmul,
                show m - k - 1 = m - (k + 1) by omega,
                Nat.descFactorial_succ, mul_comm]
          · rw [if_neg hk1m, if_pos (by omega), smul_zero]
        · rw [if_neg hkm, map_zero, if_neg (by omega)]
  have hadNegXR_iter : ∀ (k : ℕ) (a : D) (m n : ℕ),
      (adNegXR ^ k) (TensorProduct.tmul K a (1 : Dᵐᵒᵖ) * X_e ^ m * P_e ^ n) =
        if k ≤ n then
          (Nat.descFactorial n k) •
            (TensorProduct.tmul K a (1 : Dᵐᵒᵖ) * X_e ^ m * P_e ^ (n - k))
        else 0 := by
    intro k
    induction k with
    | zero => intro a m n; simp
    | succ k ih =>
        intro a m n
        rw [pow_succ', Module.End.mul_apply, ih]
        by_cases hkn : k ≤ n
        · rw [if_pos hkn, map_nsmul, hadNegXR_mon]
          by_cases hk1n : k + 1 ≤ n
          · rw [if_pos hk1n, if_neg (by omega), ← mul_nsmul,
                show n - k - 1 = n - (k + 1) by omega,
                Nat.descFactorial_succ, mul_comm]
          · rw [if_neg hk1n, if_pos (by omega), smul_zero]
        · rw [if_neg hkn, map_zero, if_neg (by omega)]
  have hfc_inj : Function.Injective fromCoords := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    ext ⟨m₀, n₀⟩
    have h0 : envMul K D ((adPR ^ m₀) ((adNegXR ^ n₀) (fromCoords f))) = 0 := by
      rw [hf, map_zero, map_zero, map_zero]
    have hcalc : ∀ g : (ℕ × ℕ) →₀ D,
        envMul K D ((adPR ^ m₀) ((adNegXR ^ n₀) (fromCoords g))) =
          (Nat.factorial m₀ * Nat.factorial n₀) • g (m₀, n₀) := by
      intro g
      induction g using Finsupp.induction_linear with
      | zero => simp
      | add g₁ g₂ h₁ h₂ =>
          rw [map_add, map_add, map_add, map_add, h₁, h₂, Finsupp.add_apply, smul_add]
      | single p a =>
          rw [hfc_single, hadNegXR_iter]
          rcases p with ⟨m, n⟩
          rw [Finsupp.single_apply]
          by_cases hnm : n₀ ≤ n
          · rw [if_pos hnm, map_nsmul, hadPR_iter]
            by_cases hmm : m₀ ≤ m
            · rw [if_pos hmm, map_nsmul, map_nsmul, ← mul_nsmul]
              by_cases hmn_eq : (m, n) = (m₀, n₀)
              · rcases Prod.mk.inj hmn_eq with ⟨rfl, rfl⟩
                rw [if_pos rfl, Nat.sub_self, Nat.sub_self, pow_zero, pow_zero, mul_one, mul_one,
                    Nat.descFactorial_self, Nat.descFactorial_self, mul_comm]
                have hmu : envMul K D (TensorProduct.tmul K a (1 : Dᵐᵒᵖ)) = a := by
                  simpa using envMul_tmul (K := K) a 1
                rw [hmu]
              · rw [if_neg hmn_eq, smul_zero]
                by_cases hneq_n : n₀ < n
                · have hpos : n - n₀ = (n - n₀ - 1) + 1 := by omega
                  rw [hpos, pow_succ, ← mul_assoc, envMul_mul_koszul, smul_zero]
                · have hn_eq : n = n₀ := by omega
                  have hm_ne : m ≠ m₀ := fun h => hmn_eq (Prod.ext h hn_eq)
                  have hne_m : m₀ < m := by omega
                  have hsub_n : n - n₀ = 0 := by omega
                  have hpos : m - m₀ = (m - m₀ - 1) + 1 := by omega
                  rw [hsub_n, pow_zero, mul_one, hpos, pow_succ, ← mul_assoc,
                      envMul_mul_koszul, smul_zero]
            · rw [if_neg hmm, smul_zero, map_zero]
              have hne : (m, n) ≠ (m₀, n₀) := fun h => hmm (le_of_eq (congrArg Prod.fst h).symm)
              rw [if_neg hne, smul_zero]
          · rw [if_neg hnm, map_zero, map_zero]
            have hne : (m, n) ≠ (m₀, n₀) := fun h => hnm (le_of_eq (congrArg Prod.snd h).symm)
            rw [if_neg hne, smul_zero]
    rw [hcalc f] at h0
    have h0' : (((Nat.factorial m₀ * Nat.factorial n₀ : ℕ) : K)) • f (m₀, n₀) = 0 := by
      rwa [Nat.cast_smul_eq_nsmul]
    have hfac : ((Nat.factorial m₀ * Nat.factorial n₀ : ℕ) : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.factorial_ne_zero m₀) (Nat.factorial_ne_zero n₀))
    exact (smul_eq_zero.mp h0').resolve_left hfac
  -- Surjectivity of `fromCoords`: `range fromCoords` is closed under right multiplication by `xR` and `pR`
  let xL : TensorProduct K D Dᵐᵒᵖ := TensorProduct.tmul K x (1 : Dᵐᵒᵖ)
  let pL : TensorProduct K D Dᵐᵒᵖ := TensorProduct.tmul K d (1 : Dᵐᵒᵖ)
  have hPe_xL : P_e * xL - xL * P_e = 1 := by
    have hdx : d * x = x * d + 1 := d_mul_x hcomm
    show (pL - pR) * xL - xL * (pL - pR) = 1
    rw [sub_mul, mul_sub]
    have hcomm_pRxL : pR * xL = xL * pR := sub_eq_zero.mp (hpR_comm_left x)
    rw [hcomm_pRxL]
    have hsub : pL * xL - xL * pR - (xL * pL - xL * pR) = pL * xL - xL * pL := by abel
    rw [hsub]
    simp only [pL, xL, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    rw [hdx, TensorProduct.add_tmul]
    have h1 : (1 : TensorProduct K D Dᵐᵒᵖ) = TensorProduct.tmul K (1 : D) (1 : Dᵐᵒᵖ) := rfl
    rw [h1]
    abel
  have hXe_pL : pL * X_e - X_e * pL = 1 := by
    have hdx : d * x = x * d + 1 := d_mul_x hcomm
    show pL * (xL - xR) - (xL - xR) * pL = 1
    rw [mul_sub, sub_mul]
    have hcomm_xRpL : xR * pL = pL * xR := by
      simp only [xR, pL, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [hcomm_xRpL]
    have hsub : pL * xL - pL * xR - (xL * pL - pL * xR) = pL * xL - xL * pL := by abel
    rw [hsub]
    simp only [pL, xL, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    rw [hdx, TensorProduct.add_tmul]
    have h1 : (1 : TensorProduct K D Dᵐᵒᵖ) = TensorProduct.tmul K (1 : D) (1 : Dᵐᵒᵖ) := rfl
    rw [h1]
    abel
  have hrange_mon : ∀ (a : D) (m n : ℕ),
      TensorProduct.tmul K a (1 : Dᵐᵒᵖ) * X_e ^ m * P_e ^ n ∈ LinearMap.range fromCoords := by
    intro a m n
    exact ⟨Finsupp.single (m, n) a, hfc_single (m, n) a⟩
  have hrange_mul_X : ∀ w ∈ LinearMap.range fromCoords, w * X_e ∈ LinearMap.range fromCoords := by
    rintro w ⟨f, rfl⟩
    exact ⟨shiftX f, hfc_shiftX f⟩
  have hrange_mul_P : ∀ w ∈ LinearMap.range fromCoords, w * P_e ∈ LinearMap.range fromCoords := by
    rintro w ⟨f, rfl⟩
    exact ⟨shiftP f, hfc_shiftP f⟩
  have hrange_mul_xL : ∀ w ∈ LinearMap.range fromCoords, w * xL ∈ LinearMap.range fromCoords := by
    rintro w ⟨f, rfl⟩
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f₁ f₂ h₁ h₂ =>
        rw [map_add, add_mul]
        exact (LinearMap.range fromCoords).add_mem h₁ h₂
    | single p a =>
        rw [hfc_single]
        rcases p with ⟨m, n⟩
        have hX_xL : X_e * xL = xL * X_e := by
          show (xL - xR) * xL = xL * (xL - xR)
          rw [sub_mul, mul_sub]
          have hcomm_x : xR * xL = xL * xR := by
            simp only [xR, xL, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
          rw [hcomm_x]
        have hXm_xL : X_e ^ m * xL = xL * X_e ^ m := Commute.pow_left hX_xL m
        cases n with
        | zero =>
            rw [pow_zero, mul_one, mul_assoc, hXm_xL, ← mul_assoc]
            have hax : TensorProduct.tmul K a (1 : Dᵐᵒᵖ) * xL =
                TensorProduct.tmul K (a * x) (1 : Dᵐᵒᵖ) := by
              simp [xL, Algebra.TensorProduct.tmul_mul_tmul]
            rw [hax]
            simpa using hrange_mon (a * x) m 0
        | succ n' =>
            have hnegxL_Pe : (-xL) * P_e - P_e * (-xL) = 1 := by
              rw [tp_neg_mul, tp_mul_neg]
              have h : -(xL * P_e) - -(P_e * xL) = P_e * xL - xL * P_e := by abel
              rw [h, hPe_xL]
            have hP_xL : P_e ^ (n' + 1) * xL =
                xL * P_e ^ (n' + 1) + (n' + 1) • P_e ^ n' := by
              have h := ad_pow_nsmul (-xL) P_e hnegxL_Pe n'
              rw [tp_neg_mul, tp_mul_neg] at h
              have h' : P_e ^ (n' + 1) * xL - xL * P_e ^ (n' + 1) = (n' + 1) • P_e ^ n' := by
                have h2 : -(xL * P_e ^ (n' + 1)) - -(P_e ^ (n' + 1) * xL) =
                    P_e ^ (n' + 1) * xL - xL * P_e ^ (n' + 1) := by abel
                rwa [h2] at h
              have h'' := eq_add_of_sub_eq h'
              rw [h'', add_comm]
            rw [mul_assoc (TensorProduct.tmul K a 1 * X_e ^ m), hP_xL, mul_add,
                ← mul_assoc (TensorProduct.tmul K a 1 * X_e ^ m),
                mul_assoc (TensorProduct.tmul K a 1) (X_e ^ m) xL, hXm_xL,
                ← mul_assoc (TensorProduct.tmul K a 1) xL (X_e ^ m), mul_smul_comm]
            have hax : TensorProduct.tmul K a (1 : Dᵐᵒᵖ) * xL =
                TensorProduct.tmul K (a * x) (1 : Dᵐᵒᵖ) := by
              simp [xL, Algebra.TensorProduct.tmul_mul_tmul]
            rw [hax]
            exact (LinearMap.range fromCoords).add_mem
              (hrange_mon (a * x) m (n' + 1))
              ((LinearMap.range fromCoords).nsmul_mem (hrange_mon a m n') (n' + 1))
  have hrange_mul_pL : ∀ w ∈ LinearMap.range fromCoords, w * pL ∈ LinearMap.range fromCoords := by
    rintro w ⟨f, rfl⟩
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f₁ f₂ h₁ h₂ =>
        rw [map_add, add_mul]
        exact (LinearMap.range fromCoords).add_mem h₁ h₂
    | single p a =>
        rw [hfc_single]
        rcases p with ⟨m, n⟩
        have hP_pL : P_e * pL = pL * P_e := by
          show (pL - pR) * pL = pL * (pL - pR)
          rw [sub_mul, mul_sub]
          have hcomm_p : pR * pL = pL * pR := sub_eq_zero.mp (hpR_comm_left d)
          rw [hcomm_p]
        have hPn_pL : P_e ^ n * pL = pL * P_e ^ n := Commute.pow_left hP_pL n
        rw [mul_assoc (TensorProduct.tmul K a 1 * X_e ^ m), hPn_pL,
            ← mul_assoc (TensorProduct.tmul K a 1 * X_e ^ m)]
        cases m with
        | zero =>
            rw [pow_zero, mul_one]
            have had : TensorProduct.tmul K a (1 : Dᵐᵒᵖ) * pL =
                TensorProduct.tmul K (a * d) (1 : Dᵐᵒᵖ) := by
              simp [pL, Algebra.TensorProduct.tmul_mul_tmul]
            rw [had]
            simpa using hrange_mon (a * d) 0 n
        | succ m' =>
            have hX_pL : X_e ^ (m' + 1) * pL =
                pL * X_e ^ (m' + 1) - (m' + 1) • X_e ^ m' := by
              have h := ad_pow_nsmul pL X_e hXe_pL m'
              exact eq_sub_of_add_eq (by rw [← h]; abel)
            rw [mul_assoc (TensorProduct.tmul K a 1) (X_e ^ (m' + 1)) pL, hX_pL, mul_sub, sub_mul,
                ← mul_assoc (TensorProduct.tmul K a 1) pL, mul_smul_comm, smul_mul_assoc]
            have had : TensorProduct.tmul K a (1 : Dᵐᵒᵖ) * pL =
                TensorProduct.tmul K (a * d) (1 : Dᵐᵒᵖ) := by
              simp [pL, Algebra.TensorProduct.tmul_mul_tmul]
            rw [had]
            exact (LinearMap.range fromCoords).sub_mem
              (hrange_mon (a * d) (m' + 1) n)
              ((LinearMap.range fromCoords).nsmul_mem (hrange_mon a m' n) (m' + 1))
  have hrange_mul_xR : ∀ w ∈ LinearMap.range fromCoords, w * xR ∈ LinearMap.range fromCoords := by
    intro w hw
    have hxR_eq : xR = xL - X_e := by
      show xR = xL - (xL - xR)
      abel
    rw [hxR_eq, mul_sub]
    exact (LinearMap.range fromCoords).sub_mem (hrange_mul_xL w hw) (hrange_mul_X w hw)
  have hrange_mul_pR : ∀ w ∈ LinearMap.range fromCoords, w * pR ∈ LinearMap.range fromCoords := by
    intro w hw
    have hpR_eq : pR = pL - P_e := by
      show pR = pL - (pL - pR)
      abel
    rw [hpR_eq, mul_sub]
    exact (LinearMap.range fromCoords).sub_mem (hrange_mul_pL w hw) (hrange_mul_P w hw)
  have hfc_surj : Function.Surjective fromCoords := by
    intro z
    change z ∈ LinearMap.range fromCoords
    induction z using TensorProduct.induction_on with
    | zero => exact (LinearMap.range fromCoords).zero_mem
    | add z₁ z₂ h₁ h₂ => exact (LinearMap.range fromCoords).add_mem h₁ h₂
    | tmul a b =>
        obtain ⟨b', rfl⟩ := MulOpposite.op_surjective b
        have hb' : b' ∈ Submodule.span K (Set.range (fun p : ℕ × ℕ => x ^ p.1 * d ^ p.2)) := by
          rw [hsp]; trivial
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hb'
        · rintro _ ⟨⟨i, j⟩, rfl⟩
          have hdecomp : TensorProduct.tmul K a (MulOpposite.op (x ^ i * d ^ j)) =
              TensorProduct.tmul K a (1 : Dᵐᵒᵖ) * pR ^ j * xR ^ i := by
            have hpR_pow : pR ^ j = TensorProduct.tmul K (1 : D) (MulOpposite.op (d ^ j)) := by
              induction j with
              | zero => simp only [pow_zero, MulOpposite.op_one]; rfl
              | succ j ih =>
                  rw [pow_succ, ih, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
                      ← MulOpposite.op_mul, ← pow_succ']
            have hxR_pow : xR ^ i = TensorProduct.tmul K (1 : D) (MulOpposite.op (x ^ i)) := by
              induction i with
              | zero => simp only [pow_zero, MulOpposite.op_one]; rfl
              | succ i ih =>
                  rw [pow_succ, ih, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
                      ← MulOpposite.op_mul, ← pow_succ']
            rw [hpR_pow, hxR_pow, Algebra.TensorProduct.tmul_mul_tmul,
                Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_one, one_mul,
                ← MulOpposite.op_mul]
          rw [hdecomp]
          have h0 : TensorProduct.tmul K a (1 : Dᵐᵒᵖ) ∈ LinearMap.range fromCoords := by
            simpa using hrange_mon a 0 0
          have hp_cl : ∀ k : ℕ, ∀ w ∈ LinearMap.range fromCoords,
              w * pR ^ k ∈ LinearMap.range fromCoords := by
            intro k
            induction k with
            | zero => intro w hw; simpa using hw
            | succ k ih =>
                intro w hw
                rw [pow_succ, ← mul_assoc]
                exact hrange_mul_pR _ (ih w hw)
          have hx_cl : ∀ k : ℕ, ∀ w ∈ LinearMap.range fromCoords,
              w * xR ^ k ∈ LinearMap.range fromCoords := by
            intro k
            induction k with
            | zero => intro w hw; simpa using hw
            | succ k ih =>
                intro w hw
                rw [pow_succ, ← mul_assoc]
                exact hrange_mul_xR _ (ih w hw)
          exact hx_cl i _ (hp_cl j _ h0)
        · simp
        · intro u v _ _ hu hv
          rw [MulOpposite.op_add, TensorProduct.tmul_add]
          exact (LinearMap.range fromCoords).add_mem hu hv
        · intro c u _ hu
          rw [MulOpposite.op_smul, TensorProduct.tmul_smul]
          exact (LinearMap.range fromCoords).smul_mem c hu
  -- Now deduce all exactness statements cleanly from the bijectivity of `fromCoords`
  refine ⟨hXP, ?_, ?_, ?_, ?_, ?_⟩
  · -- ker d_2 = 0
    intro w ⟨_, hwX⟩
    obtain ⟨f, rfl⟩ := hfc_surj w
    have hwX0 : fromCoords f * X_e = 0 := neg_eq_zero.mp hwX
    rw [← hfc_shiftX, ← map_zero fromCoords] at hwX0
    have hsf := hfc_inj hwX0
    have hf0 : f = 0 := by
      ext ⟨i, j⟩
      have h := congrArg (fun g : (ℕ × ℕ) →₀ D => g (i + 1, j)) hsf
      rw [hshiftX_apply, if_pos (Nat.succ_pos i), Nat.add_sub_cancel] at h
      exact h
    rw [hf0, map_zero]
  · -- ker d_1 = im d_2
    intro u v
    constructor
    · intro huv
      obtain ⟨fu, rfl⟩ := hfc_surj u
      obtain ⟨fv, rfl⟩ := hfc_surj v
      rw [← hfc_shiftX, ← hfc_shiftP, ← map_add, ← map_zero fromCoords] at huv
      have hsum0 : shiftX fu + shiftP fv = 0 := hfc_inj huv
      have hrel : ∀ i j : ℕ, shiftX fu (i, j) + shiftP fv (i, j) = 0 := fun i j => by
        simpa using congrArg (fun g : (ℕ × ℕ) →₀ D => g (i, j)) hsum0
      have hfu0 : ∀ i : ℕ, fu (i, 0) = 0 := by
        intro i
        have h := hrel (i + 1) 0
        rw [hshiftX_apply, if_pos (Nat.succ_pos i), Nat.add_sub_cancel,
            hshiftP_apply, if_neg (Nat.lt_irrefl 0), add_zero] at h
        exact h
      have hfv0 : ∀ j : ℕ, fv (0, j) = 0 := by
        intro j
        have h := hrel 0 (j + 1)
        rw [hshiftX_apply, if_neg (Nat.lt_irrefl 0), zero_add,
            hshiftP_apply, if_pos (Nat.succ_pos j), Nat.add_sub_cancel] at h
        exact h
      have hfu_fv : ∀ i j : ℕ, fu (i, j + 1) = -fv (i + 1, j) := by
        intro i j
        have h := hrel (i + 1) (j + 1)
        rw [hshiftX_apply, if_pos (Nat.succ_pos i), Nat.add_sub_cancel,
            hshiftP_apply, if_pos (Nat.succ_pos j), Nat.add_sub_cancel] at h
        exact eq_neg_of_add_eq_zero_left h
      let fw : (ℕ × ℕ) →₀ D :=
        fu.sum fun p a => if 0 < p.2 then Finsupp.single (p.1, p.2 - 1) a else 0
      have hfw_apply : ∀ i j : ℕ, fw (i, j) = fu (i, j + 1) := by
        intro i j
        have hgen : ∀ g : (ℕ × ℕ) →₀ D,
            (g.sum fun p a => if 0 < p.2 then Finsupp.single (p.1, p.2 - 1) a else 0) (i, j) =
              g (i, j + 1) := by
          intro g
          induction g using Finsupp.induction_linear with
          | zero => simp
          | add g₁ g₂ h₁ h₂ =>
              rw [Finsupp.sum_add_index' (by intro p; simp)
                (by intro p a b; split_ifs <;> simp [Finsupp.single_add])]
              rw [Finsupp.add_apply, h₁, h₂, Finsupp.add_apply]
          | single p a =>
              rw [Finsupp.sum_single_index (by simp)]
              by_cases hp : 0 < p.2
              · rw [if_pos hp, Finsupp.single_apply, Finsupp.single_apply]
                have hiff : (p.1, p.2 - 1) = (i, j) ↔ p = (i, j + 1) := by
                  constructor
                  · intro h
                    have h1 : p.1 = i := congrArg Prod.fst h
                    have h2 : p.2 - 1 = j := congrArg Prod.snd h
                    exact Prod.ext h1 (by omega)
                  · rintro rfl; exact Prod.ext rfl (by omega)
                by_cases hpeq : p = (i, j + 1)
                · rw [if_pos (hiff.mpr hpeq), if_pos hpeq]
                · rw [if_neg (fun h => hpeq (hiff.mp h)), if_neg hpeq]
              · rw [if_neg hp, Finsupp.zero_apply, Finsupp.single_apply]
                have hne : p ≠ (i, j + 1) := fun h => by
                  have h2 := congrArg Prod.snd h
                  omega
                rw [if_neg hne]
        exact hgen fu
      refine ⟨fromCoords fw, ?_, ?_⟩
      · rw [← hfc_shiftP]
        congr 1
        ext ⟨i, j⟩
        rw [hshiftP_apply]
        cases j with
        | zero =>
            rw [if_neg (Nat.lt_irrefl 0)]
            exact hfu0 i
        | succ j' =>
            rw [if_pos (Nat.succ_pos j'), Nat.add_sub_cancel, hfw_apply]
      · rw [← hfc_shiftX, ← map_neg]
        congr 1
        ext ⟨i, j⟩
        rw [Finsupp.neg_apply, hshiftX_apply]
        cases i with
        | zero =>
            rw [if_neg (Nat.lt_irrefl 0), neg_zero]
            exact hfv0 j
        | succ i' =>
            rw [if_pos (Nat.succ_pos i'), Nat.add_sub_cancel, hfw_apply, hfu_fv, neg_neg]
    · rintro ⟨w, rfl, rfl⟩
      rw [mul_assoc, tp_neg_mul, mul_assoc, hXP, add_neg_cancel]
  · -- ker μ = im d_1
    intro z
    constructor
    · intro hz
      obtain ⟨f, rfl⟩ := hfc_surj z
      rw [hmu_fc] at hz
      let fu : (ℕ × ℕ) →₀ D :=
        f.sum fun p a => if 0 < p.1 then Finsupp.single (p.1 - 1, p.2) a else 0
      let fv : (ℕ × ℕ) →₀ D :=
        f.sum fun p a => if p.1 = 0 ∧ 0 < p.2 then Finsupp.single (0, p.2 - 1) a else 0
      have hfu_apply : ∀ i j : ℕ, fu (i, j) = f (i + 1, j) := by
        intro i j
        have hgen : ∀ g : (ℕ × ℕ) →₀ D,
            (g.sum fun p a => if 0 < p.1 then Finsupp.single (p.1 - 1, p.2) a else 0) (i, j) =
              g (i + 1, j) := by
          intro g
          induction g using Finsupp.induction_linear with
          | zero => simp
          | add g₁ g₂ h₁ h₂ =>
              rw [Finsupp.sum_add_index' (by intro p; simp)
                (by intro p a b; split_ifs <;> simp [Finsupp.single_add])]
              rw [Finsupp.add_apply, h₁, h₂, Finsupp.add_apply]
          | single p a =>
              rw [Finsupp.sum_single_index (by simp)]
              by_cases hp : 0 < p.1
              · rw [if_pos hp, Finsupp.single_apply, Finsupp.single_apply]
                have hiff : (p.1 - 1, p.2) = (i, j) ↔ p = (i + 1, j) := by
                  constructor
                  · intro h
                    have h1 : p.1 - 1 = i := congrArg Prod.fst h
                    have h2 : p.2 = j := congrArg Prod.snd h
                    exact Prod.ext (by omega) h2
                  · rintro rfl; exact Prod.ext (by omega) rfl
                by_cases hpeq : p = (i + 1, j)
                · rw [if_pos (hiff.mpr hpeq), if_pos hpeq]
                · rw [if_neg (fun h => hpeq (hiff.mp h)), if_neg hpeq]
              · rw [if_neg hp, Finsupp.zero_apply, Finsupp.single_apply]
                have hne : p ≠ (i + 1, j) := fun h => by
                  have h1 := congrArg Prod.fst h
                  omega
                rw [if_neg hne]
        exact hgen f
      have hfv_apply : ∀ i j : ℕ, fv (i, j) = if i = 0 then f (0, j + 1) else 0 := by
        intro i j
        have hgen : ∀ g : (ℕ × ℕ) →₀ D,
            (g.sum fun p a =>
              if p.1 = 0 ∧ 0 < p.2 then Finsupp.single (0, p.2 - 1) a else 0) (i, j) =
              if i = 0 then g (0, j + 1) else 0 := by
          intro g
          induction g using Finsupp.induction_linear with
          | zero => simp
          | add g₁ g₂ h₁ h₂ =>
              rw [Finsupp.sum_add_index' (by intro p; simp)
                (by intro p a b; split_ifs <;> simp [Finsupp.single_add])]
              rw [Finsupp.add_apply, h₁, h₂]
              split_ifs <;> simp
          | single p a =>
              rw [Finsupp.sum_single_index (by simp)]
              by_cases hp : p.1 = 0 ∧ 0 < p.2
              · rw [if_pos hp, Finsupp.single_apply]
                by_cases hi : i = 0
                · subst hi
                  rw [if_pos rfl, Finsupp.single_apply]
                  have hiff : ((0, p.2 - 1) : ℕ × ℕ) = (0, j) ↔ p = (0, j + 1) := by
                    constructor
                    · intro h
                      have h2 : p.2 - 1 = j := congrArg Prod.snd h
                      exact Prod.ext hp.1 (by omega)
                    · rintro rfl; exact Prod.ext rfl (by omega)
                  by_cases hpeq : p = (0, j + 1)
                  · rw [if_pos (hiff.mpr hpeq), if_pos hpeq]
                  · rw [if_neg (fun h => hpeq (hiff.mp h)), if_neg hpeq]
                · rw [if_neg hi]
                  have hne : ((0, p.2 - 1) : ℕ × ℕ) ≠ (i, j) := fun h =>
                    hi (congrArg Prod.fst h).symm
                  rw [if_neg hne]
              · rw [if_neg hp, Finsupp.zero_apply]
                by_cases hi : i = 0
                · rw [if_pos hi, Finsupp.single_apply]
                  have hne : p ≠ (0, j + 1) := fun h => hp (by rw [h]; exact ⟨rfl, Nat.succ_pos j⟩)
                  rw [if_neg hne]
                · rw [if_neg hi]
        exact hgen f
      refine ⟨fromCoords fu, fromCoords fv, ?_⟩
      rw [← hfc_shiftX, ← hfc_shiftP, ← map_add]
      congr 1
      ext ⟨i, j⟩
      rw [Finsupp.add_apply, hshiftX_apply, hshiftP_apply]
      cases i with
      | succ i' =>
          rw [if_pos (Nat.succ_pos i'), Nat.add_sub_cancel, hfu_apply]
          cases j with
          | zero => rw [if_neg (Nat.lt_irrefl 0), add_zero]
          | succ j' =>
              rw [if_pos (Nat.succ_pos j'), Nat.add_sub_cancel, hfv_apply,
                  if_neg (Nat.succ_ne_zero i'), add_zero]
      | zero =>
          rw [if_neg (Nat.lt_irrefl 0), zero_add]
          cases j with
          | zero =>
              rw [if_neg (Nat.lt_irrefl 0)]
              exact hz
          | succ j' =>
              rw [if_pos (Nat.succ_pos j'), Nat.add_sub_cancel, hfv_apply, if_pos rfl]
    · rintro ⟨u, v, rfl⟩
      rw [map_add, envMul_mul_koszul, envMul_mul_koszul, add_zero]
  · -- Surjectivity of `envMul`
    intro a
    exact ⟨TensorProduct.tmul K a 1, by simpa using envMul_tmul (K := K) a 1⟩
  · -- Bimodule compatibility of `envMul`
    intro a b c
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, envMul_tmul]

/-! ### Part 4: 2-Calabi-Yau duality via the canonical swap anti-automorphism `σ` of `D^e` -/

private lemma calabi_yau_duality {K : Type} [Field K] {D : Type} [Ring D] [Algebra K D]
    {x d : D}
    (hXP : koszulElem K D d * koszulElem K D x = koszulElem K D x * koszulElem K D d)
    (hker_d2 : ∀ w : TensorProduct K D Dᵐᵒᵖ,
      w * koszulElem K D d = 0 ∧ -(w * koszulElem K D x) = 0 → w = 0)
    (hker_d1 : ∀ u v : TensorProduct K D Dᵐᵒᵖ,
      u * koszulElem K D x + v * koszulElem K D d = 0 ↔
        ∃ w : TensorProduct K D Dᵐᵒᵖ, u = w * koszulElem K D d ∧ v = -(w * koszulElem K D x))
    (hker_mu : ∀ z : TensorProduct K D Dᵐᵒᵖ,
      envMul K D z = 0 ↔
        ∃ u v : TensorProduct K D Dᵐᵒᵖ, z = u * koszulElem K D x + v * koszulElem K D d) :
    let X_e : TensorProduct K D Dᵐᵒᵖ := koszulElem K D x
    let P_e : TensorProduct K D Dᵐᵒᵖ := koszulElem K D d
    (∀ w : TensorProduct K D Dᵐᵒᵖ, X_e * w = 0 ∧ P_e * w = 0 → w = 0) ∧
      (∀ u v : TensorProduct K D Dᵐᵒᵖ,
        P_e * u - X_e * v = 0 ↔
          ∃ w : TensorProduct K D Dᵐᵒᵖ, u = X_e * w ∧ v = P_e * w) ∧
      (∀ z : TensorProduct K D Dᵐᵒᵖ,
        envDualAug K D z = 0 ↔
          ∃ u v : TensorProduct K D Dᵐᵒᵖ, z = P_e * u - X_e * v) ∧
      Function.Surjective (envDualAug K D) ∧
      (∀ z : TensorProduct K D Dᵐᵒᵖ, ∀ r s : D,
        envDualAug K D (z * TensorProduct.tmul K r (MulOpposite.op s)) =
          s * envDualAug K D z * r) := by
  dsimp only
  set X_e : TensorProduct K D Dᵐᵒᵖ := koszulElem K D x
  set P_e : TensorProduct K D Dᵐᵒᵖ := koszulElem K D d
  let sigma : TensorProduct K D Dᵐᵒᵖ →ₗ[K] TensorProduct K D Dᵐᵒᵖ :=
    TensorProduct.lift
      { toFun := fun a =>
          { toFun := fun b => TensorProduct.tmul K b.unop (MulOpposite.op a)
            map_add' := fun b₁ b₂ => by
              rw [MulOpposite.unop_add, TensorProduct.add_tmul]
            map_smul' := fun c b => by
              simp [MulOpposite.unop_smul, TensorProduct.smul_tmul'] }
        map_add' := fun a₁ a₂ => LinearMap.ext fun b => by
          change TensorProduct.tmul K b.unop (MulOpposite.op (a₁ + a₂)) =
            TensorProduct.tmul K b.unop (MulOpposite.op a₁) +
              TensorProduct.tmul K b.unop (MulOpposite.op a₂)
          rw [MulOpposite.op_add, TensorProduct.tmul_add]
        map_smul' := fun c a => LinearMap.ext fun b => by
          change TensorProduct.tmul K b.unop (MulOpposite.op (c • a)) =
            c • TensorProduct.tmul K b.unop (MulOpposite.op a)
          rw [MulOpposite.op_smul, TensorProduct.tmul_smul] }
  have hsigma_tmul : ∀ a b : D,
      sigma (TensorProduct.tmul K a (MulOpposite.op b)) =
        TensorProduct.tmul K b (MulOpposite.op a) := fun a b => rfl
  have hsigma_invol : ∀ w : TensorProduct K D Dᵐᵒᵖ, sigma (sigma w) = w := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add w₁ w₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    | tmul a b =>
        obtain ⟨b', rfl⟩ := MulOpposite.op_surjective b
        rw [hsigma_tmul, hsigma_tmul]
  have hsigma_mul : ∀ w₁ w₂ : TensorProduct K D Dᵐᵒᵖ,
      sigma (w₁ * w₂) = sigma w₂ * sigma w₁ := by
    intro w₁ w₂
    induction w₁ using TensorProduct.induction_on with
    | zero => simp
    | add u₁ u₂ h₁ h₂ => rw [add_mul, map_add, map_add, mul_add, h₁, h₂]
    | tmul a₁ b₁ =>
        obtain ⟨b₁', rfl⟩ := MulOpposite.op_surjective b₁
        induction w₂ using TensorProduct.induction_on with
        | zero => simp
        | add v₁ v₂ h₁ h₂ => rw [mul_add, map_add, map_add, add_mul, h₁, h₂]
        | tmul a₂ b₂ =>
            obtain ⟨b₂', rfl⟩ := MulOpposite.op_surjective b₂
            rw [Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul, hsigma_tmul,
                hsigma_tmul, hsigma_tmul, Algebra.TensorProduct.tmul_mul_tmul,
                ← MulOpposite.op_mul]
  have hsigma_koszul : ∀ a : D, sigma (koszulElem K D a) = -koszulElem K D a := by
    intro a
    unfold koszulElem
    rw [map_sub]
    have h1 : sigma (TensorProduct.tmul K a (1 : Dᵐᵒᵖ)) =
        TensorProduct.tmul K (1 : D) (MulOpposite.op a) := by
      simpa using hsigma_tmul a 1
    have h2 : sigma (TensorProduct.tmul K (1 : D) (MulOpposite.op a)) =
        TensorProduct.tmul K a (1 : Dᵐᵒᵖ) := by
      simpa using hsigma_tmul 1 a
    rw [h1, h2]
    abel
  have hnu_eq : ∀ z : TensorProduct K D Dᵐᵒᵖ, envDualAug K D z = envMul K D (sigma z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
    | tmul a b =>
        obtain ⟨b', rfl⟩ := MulOpposite.op_surjective b
        rw [hsigma_tmul]
        rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- H^0 = 0
    intro w ⟨hXw, hPw⟩
    have h1 : sigma w * P_e = 0 := by
      have h := congrArg sigma hPw
      rw [hsigma_mul, hsigma_koszul, map_zero, tp_mul_neg, neg_eq_zero] at h
      exact h
    have h2 : -(sigma w * X_e) = 0 := by
      have h := congrArg sigma hXw
      rw [hsigma_mul, hsigma_koszul, map_zero, tp_mul_neg] at h
      exact h
    have hsw : sigma w = 0 := hker_d2 (sigma w) ⟨h1, h2⟩
    rw [← hsigma_invol w, hsw, map_zero]
  · -- H^1 = 0
    intro u v
    constructor
    · intro huv
      have h := congrArg sigma huv
      rw [map_sub, hsigma_mul, hsigma_mul, hsigma_koszul, hsigma_koszul, map_zero,
          tp_mul_neg, tp_mul_neg, sub_neg_eq_add] at h
      have h' : sigma v * X_e + (-sigma u) * P_e = 0 := by
        rw [tp_neg_mul]
        simpa [add_comm] using h
      obtain ⟨w', hw1, hw2⟩ := (hker_d1 (sigma v) (-sigma u)).mp h'
      refine ⟨-sigma w', ?_, ?_⟩
      · have h1 := congrArg sigma hw2
        rw [map_neg, map_neg, hsigma_invol, hsigma_mul, hsigma_koszul, tp_neg_mul, neg_neg] at h1
        rw [tp_mul_neg]
        exact neg_eq_iff_eq_neg.mp h1
      · have h2 := congrArg sigma hw1
        rw [hsigma_invol, hsigma_mul, hsigma_koszul, tp_neg_mul] at h2
        rw [tp_mul_neg]
        exact h2
    · rintro ⟨w, rfl, rfl⟩
      rw [← mul_assoc, ← mul_assoc, hXP, sub_self]
  · -- H^2 ≅ D: ker ν = im d_2^*
    intro z
    constructor
    · intro hz
      rw [hnu_eq] at hz
      obtain ⟨u', v', huv'⟩ := (hker_mu (sigma z)).mp hz
      refine ⟨-sigma v', sigma u', ?_⟩
      have h := congrArg sigma huv'
      rw [hsigma_invol, map_add, hsigma_mul, hsigma_mul, hsigma_koszul, hsigma_koszul,
          tp_neg_mul, tp_neg_mul] at h
      rw [tp_mul_neg, h]
      abel
    · rintro ⟨u, v, rfl⟩
      rw [hnu_eq, map_sub, hsigma_mul, hsigma_mul, hsigma_koszul, hsigma_koszul,
          tp_mul_neg, tp_mul_neg, sub_neg_eq_add]
      have h : sigma v * X_e + (-sigma u) * P_e = -(sigma u * P_e) + sigma v * X_e := by
        rw [tp_neg_mul, add_comm]
      rw [← h]
      exact (hker_mu _).mpr ⟨sigma v, -sigma u, rfl⟩
  · -- Surjectivity of `envDualAug`
    intro a
    exact ⟨TensorProduct.tmul K a 1, by
      change (1 : D) * a = a
      exact one_mul a⟩
  · -- Bimodule compatibility of `envDualAug`
    intro z r s
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z₁ z₂ h₁ h₂ => rw [add_mul, map_add, map_add, mul_add, add_mul, h₁, h₂]
    | tmul a b =>
        obtain ⟨b', rfl⟩ := MulOpposite.op_surjective b
        rw [Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul]
        change (s * b') * (a * r) = s * (b' * a) * r
        simp only [mul_assoc]

end OMA_P_mo_495968

theorem OMA.solution : type_of% @OMA.S_mo_495968.main := by
  intro K _ _ D _ _ e
  have h1 := OMA_P_mo_495968.pbw_basis_on_D e
  have h2 := OMA_P_mo_495968.exists_anti_equiv h1.1 h1.2.1 h1.2.2
  have h3 := OMA_P_mo_495968.koszul_resolution_exact h1.1 h1.2.2
  have h4 := OMA_P_mo_495968.calabi_yau_duality h3.1 h3.2.1 h3.2.2.1 h3.2.2.2.1
  exact ⟨h1, h2, h3, h4⟩
