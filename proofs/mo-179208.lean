import OMAStatements.S_mo_179208

-- Problem: Non-linearly isomorphic non-equivalent $G-$representations?
-- Upstream: formal-conjectures statements/mo-179208.lean:0 (declaration OMA.S_mo_179208.main)
-- Credit: @ACabrejas (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

private noncomputable def linCoeff {k : Type*} [Field k] {n : ℕ} (j : Fin n) (p : MvPolynomial (Fin n) k) : k :=
  MvPolynomial.coeff (Finsupp.single j 1) p

private lemma linCoeff_C {k : Type*} [Field k] {n : ℕ} (j : Fin n) (c : k) :
    linCoeff j (MvPolynomial.C c) = 0 := by
  rw [linCoeff, MvPolynomial.coeff_C, if_neg]
  intro h
  have := congrArg (fun f : Fin n →₀ ℕ => f j) h
  simp at this

private lemma linCoeff_X {k : Type*} [Field k] {n : ℕ} (j i : Fin n) :
    linCoeff j (MvPolynomial.X i : MvPolynomial (Fin n) k) = if i = j then 1 else 0 := by
  rw [linCoeff, MvPolynomial.coeff_X]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h, if_neg]
    intro h'
    have := congrArg (fun f : Fin n →₀ ℕ => f i) h'
    simp [h] at this

private lemma linCoeff_add {k : Type*} [Field k] {n : ℕ} (j : Fin n)
    (p q : MvPolynomial (Fin n) k) :
    linCoeff j (p + q) = linCoeff j p + linCoeff j q := by
  simp [linCoeff]

private lemma linCoeff_mul_of_constantCoeff_eq_zero {k : Type*} [Field k] {n : ℕ} (j : Fin n)
    {u v : MvPolynomial (Fin n) k} (hv : MvPolynomial.constantCoeff v = 0) :
    linCoeff j (u * v) = MvPolynomial.constantCoeff u * linCoeff j v := by
  unfold linCoeff
  rw [MvPolynomial.coeff_mul]
  rw [Finset.sum_eq_single (0, Finsupp.single j 1)]
  · rfl
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    have hsum : a j + b j = 1 := by
      have := congrArg (fun f : Fin n →₀ ℕ => f j) hab
      simpa using this
    rcases Nat.add_eq_one_iff.mp hsum with ⟨ha0, hb1⟩ | ⟨ha1, hb0⟩
    · have ha : a = 0 := by
        ext r
        by_cases hr : r = j
        · subst hr; exact ha0
        · have := congrArg (fun f : Fin n →₀ ℕ => f r) hab
          simp [hr] at this
          exact this.1
      have hb : b = Finsupp.single j 1 := by
        simpa [ha] using hab
      exact absurd (Prod.ext ha hb) hne
    · have hb : b = 0 := by
        ext r
        by_cases hr : r = j
        · subst hr; exact hb0
        · have := congrArg (fun f : Fin n →₀ ℕ => f r) hab
          simp [hr] at this
          exact this.2
      have hcv : MvPolynomial.coeff b v = 0 := by
        rw [hb]
        exact hv
      simp [hcv]
  · intro hmem
    exfalso
    apply hmem
    rw [Finset.HasAntidiagonal.mem_antidiagonal, zero_add]

private lemma constantCoeff_comp_eq {k : Type*} [Field k] {m n : ℕ}
    (f : MvPolynomial (Fin m) k →ₐ[k] MvPolynomial (Fin n) k)
    (hf : ∀ i, MvPolynomial.constantCoeff (f (MvPolynomial.X i)) = 0)
    (p : MvPolynomial (Fin m) k) :
    MvPolynomial.constantCoeff (f p) = MvPolynomial.constantCoeff p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hfc : f (MvPolynomial.C c) = MvPolynomial.C c := by
      simp [MvPolynomial.algebraMap_eq]
    simp [hfc]
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | mul_X p i hp =>
    simp [map_mul, hp, hf i]

private lemma linCoeff_algHom {k : Type*} [Field k] {m n : ℕ}
    (f : MvPolynomial (Fin m) k →ₐ[k] MvPolynomial (Fin n) k)
    (hf : ∀ i, MvPolynomial.constantCoeff (f (MvPolynomial.X i)) = 0)
    (j : Fin n) (p : MvPolynomial (Fin m) k) :
    linCoeff j (f p) = ∑ i, linCoeff i p * linCoeff j (f (MvPolynomial.X i)) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hfc : f (MvPolynomial.C c) = MvPolynomial.C c := by
      simp [MvPolynomial.algebraMap_eq]
    simp [hfc, linCoeff_C]
  | add p q hp hq =>
    rw [map_add, linCoeff_add, hp, hq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [linCoeff_add, add_mul]
  | mul_X p i hp =>
    rw [map_mul, linCoeff_mul_of_constantCoeff_eq_zero j (hf i), constantCoeff_comp_eq f hf p]
    have hRHS : ∀ r, linCoeff r (p * MvPolynomial.X i) =
        MvPolynomial.constantCoeff p * (if i = r then 1 else 0) := by
      intro r
      rw [linCoeff_mul_of_constantCoeff_eq_zero r (by simp), linCoeff_X]
    simp_rw [hRHS]
    simp

private noncomputable def shiftEquiv {k : Type*} [Field k] {m : ℕ} (a : Fin m → k) :
    MvPolynomial (Fin m) k ≃ₐ[k] MvPolynomial (Fin m) k :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval (fun i => MvPolynomial.X i - MvPolynomial.C (a i)))
    (MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (a i)))
    (MvPolynomial.algHom_ext fun i => by simp [MvPolynomial.algebraMap_eq])
    (MvPolynomial.algHom_ext fun i => by simp [MvPolynomial.algebraMap_eq])

private lemma shiftEquiv_X {k : Type*} [Field k] {m : ℕ} (a : Fin m → k) (i : Fin m) :
    shiftEquiv a (MvPolynomial.X i) = MvPolynomial.X i - MvPolynomial.C (a i) := by
  simp [shiftEquiv]

theorem OMA.solution : type_of% @OMA.S_mo_179208.main := by
  intro k _ G _ n m ρ ρ' φ hφ
  let a : Fin m → k := fun i => MvPolynomial.constantCoeff (φ (MvPolynomial.X i))
  have hconst_linAct : ∀ {r : ℕ} (A : Matrix (Fin r) (Fin r) k) (p : MvPolynomial (Fin r) k),
      MvPolynomial.constantCoeff (OMA.S_mo_179208.linAct A p) = MvPolynomial.constantCoeff p := by
    intro r A p
    induction p using MvPolynomial.induction_on with
    | C c =>
      simp [OMA.S_mo_179208.linAct]
    | add p q hp hq =>
      simp [map_add, hp, hq]
    | mul_X p i hp =>
      simp [OMA.S_mo_179208.linAct, map_mul, map_sum]
  have hφC : ∀ c : k, φ (MvPolynomial.C c) = MvPolynomial.C c := fun c => by
    simpa [MvPolynomial.algebraMap_eq] using φ.commutes c
  have ha : ∀ (g : G) (i : Fin m), a i = ∑ j, ρ' g i j * a j := by
    intro g i
    have h1 := congrArg MvPolynomial.constantCoeff (hφ g (MvPolynomial.X i))
    rw [hconst_linAct] at h1
    change a i = _ at h1
    rw [h1]
    simp [OMA.S_mo_179208.linAct, map_sum, map_mul, hφC, a]
  let ψ : MvPolynomial (Fin m) k ≃ₐ[k] MvPolynomial (Fin n) k := (shiftEquiv a).trans φ
  have hψ_const : ∀ i, MvPolynomial.constantCoeff (ψ (MvPolynomial.X i)) = 0 := by
    intro i
    change MvPolynomial.constantCoeff (φ (shiftEquiv a (MvPolynomial.X i))) = 0
    rw [shiftEquiv_X, map_sub, hφC, map_sub]
    simp [a]
  have hψ_symm_const : ∀ j, MvPolynomial.constantCoeff (ψ.symm (MvPolynomial.X j)) = 0 := by
    intro j
    have h := constantCoeff_comp_eq ψ.toAlgHom hψ_const (ψ.symm (MvPolynomial.X j))
    rw [AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply] at h
    simpa using h.symm
  have hψ_equiv : ∀ (g : G) (q : MvPolynomial (Fin m) k),
      OMA.S_mo_179208.linAct (ρ g) (ψ q) = ψ (OMA.S_mo_179208.linAct (ρ' g) q) := by
    intro g q
    have hAlg : (OMA.S_mo_179208.linAct (ρ g)).comp ψ.toAlgHom =
        ψ.toAlgHom.comp (OMA.S_mo_179208.linAct (ρ' g)) := by
      refine MvPolynomial.algHom_ext fun i => ?_
      change OMA.S_mo_179208.linAct (ρ g) (φ (shiftEquiv a (MvPolynomial.X i))) =
        φ (shiftEquiv a (OMA.S_mo_179208.linAct (ρ' g) (MvPolynomial.X i)))
      rw [hφ g (shiftEquiv a (MvPolynomial.X i))]
      refine congrArg φ ?_
      have hτC : ∀ c : k, shiftEquiv a (MvPolynomial.C c) = MvPolynomial.C c := fun c => by
        simpa [MvPolynomial.algebraMap_eq] using (shiftEquiv a).commutes c
      have hlinC : ∀ c : k, OMA.S_mo_179208.linAct (ρ' g) (MvPolynomial.C c) = MvPolynomial.C c :=
        fun c => by
          simpa [MvPolynomial.algebraMap_eq] using (OMA.S_mo_179208.linAct (ρ' g)).commutes c
      rw [shiftEquiv_X a i, map_sub, hlinC]
      simp only [OMA.S_mo_179208.linAct, MvPolynomial.aeval_X, map_sum, map_mul, hτC, shiftEquiv_X]
      have hsum : (∑ j, MvPolynomial.C (ρ' g i j) * (MvPolynomial.X j - MvPolynomial.C (a j))) =
          (∑ j, MvPolynomial.C (ρ' g i j) * MvPolynomial.X j) -
            MvPolynomial.C (∑ j, ρ' g i j * a j) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← MvPolynomial.C_mul, ← map_sum]
      rw [hsum, ← ha g i]
    exact AlgHom.congr_fun hAlg q
  let P : Matrix (Fin m) (Fin n) k := fun i j => linCoeff j (ψ (MvPolynomial.X i))
  let Q : Matrix (Fin n) (Fin m) k := fun j i => linCoeff i (ψ.symm (MvPolynomial.X j))
  refine ⟨P, Q, ?_, ?_, ?_⟩
  · ext i i'
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h1 := linCoeff_algHom ψ.symm.toAlgHom hψ_symm_const i' (ψ (MvPolynomial.X i))
    simp only [AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply, linCoeff_X] at h1
    exact h1.symm
  · ext j j'
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h2 := linCoeff_algHom ψ.toAlgHom hψ_const j' (ψ.symm (MvPolynomial.X j))
    simp only [AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply, linCoeff_X] at h2
    exact h2.symm
  · intro g
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    have hlin_ρ : ∀ r, linCoeff j (OMA.S_mo_179208.linAct (ρ g) (MvPolynomial.X r)) = ρ g r j := by
      intro r
      simp only [OMA.S_mo_179208.linAct, MvPolynomial.aeval_X, linCoeff]
      rw [MvPolynomial.coeff_sum]
      have hX : ∀ s, MvPolynomial.coeff (Finsupp.single j 1)
          (MvPolynomial.X s : MvPolynomial (Fin n) k) = if s = j then 1 else 0 :=
        fun s => linCoeff_X j s
      simp_rw [MvPolynomial.coeff_C_mul, hX]
      simp
    have hlinAct_const : ∀ r, MvPolynomial.constantCoeff
        (OMA.S_mo_179208.linAct (ρ g) (MvPolynomial.X r)) = 0 := by
      intro r
      rw [hconst_linAct]
      exact MvPolynomial.constantCoeff_X (R := k) r
    change (∑ r, linCoeff r (ψ (MvPolynomial.X i)) * ρ g r j) =
      ∑ r, ρ' g i r * linCoeff j (ψ (MvPolynomial.X r))
    simp_rw [← hlin_ρ]
    rw [← linCoeff_algHom (OMA.S_mo_179208.linAct (ρ g)) hlinAct_const j (ψ (MvPolynomial.X i))]
    rw [hψ_equiv g (MvPolynomial.X i)]
    simp only [OMA.S_mo_179208.linAct, MvPolynomial.aeval_X, map_sum, map_mul]
    have hψC : ∀ c : k, ψ (MvPolynomial.C c) = MvPolynomial.C c := fun c => by
      simpa [MvPolynomial.algebraMap_eq] using ψ.commutes c
    simp_rw [hψC]
    simp only [linCoeff]
    rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_C_mul]
