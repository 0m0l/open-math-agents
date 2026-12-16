import OMAStatements.S_mo_337929

-- Problem: Discrete symmetries of complex projective space (MathOverflow 337929)
-- Proves that GL(n, ℂ) acts on ℙ ℂ (Fin n → ℂ) with kernel equal to nonzero scalar matrices.

open OMA.S_mo_337929 in
theorem OMA.solution : type_of% @OMA.S_mo_337929.main := by
  intro n hn
  have hmul_ne : ∀ (A : Matrix.GeneralLinearGroup (Fin n) ℂ) (v : Fin n → ℂ),
      v ≠ 0 → Matrix.mulVec A.val v ≠ 0 := by
    intro A v hv h
    apply hv
    have h1 := congrArg (Matrix.mulVec A.inv) h
    simpa [Matrix.mulVec_mulVec, A.inv_val] using h1
  have hgl_mk : ∀ (A : Matrix.GeneralLinearGroup (Fin n) ℂ) (v : Fin n → ℂ) (hv : v ≠ 0),
      glAct A (Projectivization.mk ℂ v hv) =
        Projectivization.mk ℂ (Matrix.mulVec A.val v) (hmul_ne A v hv) :=
    fun _ _ _ => rfl
  have hgl_one : ∀ p : Projectivization ℂ (Fin n → ℂ),
      glAct (1 : Matrix.GeneralLinearGroup (Fin n) ℂ) p = p := by
    intro p
    induction p using Projectivization.ind with
    | h v hv =>
      rw [hgl_mk]
      simp
  have hgl_mul : ∀ (A B : Matrix.GeneralLinearGroup (Fin n) ℂ)
      (p : Projectivization ℂ (Fin n → ℂ)),
      glAct (A * B) p = glAct A (glAct B p) := by
    intro A B p
    induction p using Projectivization.ind with
    | h v hv =>
      rw [hgl_mk, hgl_mk, hgl_mk]
      simp [Matrix.mulVec_mulVec]
  refine ⟨hgl_one, hgl_mul, ?_⟩
  intro A
  constructor
  · intro htriv
    have he_ne : ∀ i : Fin n, (Pi.single i (1 : ℂ) : Fin n → ℂ) ≠ 0 := by
      intro i h
      have h0 := congrFun h i
      simp at h0
    have hdiag : ∀ i : Fin n, ∃ c : ℂˣ,
        Matrix.mulVec A.val (Pi.single i (1 : ℂ)) = (c : ℂ) • Pi.single i (1 : ℂ) := by
      intro i
      have hfix := htriv (Projectivization.mk ℂ (Pi.single i 1) (he_ne i))
      rw [hgl_mk, Projectivization.mk_eq_mk_iff] at hfix
      rcases hfix with ⟨c, hc⟩
      exact ⟨c, hc.symm⟩
    choose c hc using hdiag
    have hmul_single : ∀ (i k : Fin n),
        Matrix.mulVec A.val (Pi.single i (1 : ℂ)) k = A.val k i := by
      intro i k
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have hA_entry : ∀ (k i : Fin n), A.val k i = if k = i then (c i : ℂ) else 0 := by
      intro k i
      have h1 := congrFun (hc i) k
      rw [hmul_single] at h1
      simpa [Pi.smul_apply, Pi.single_apply, eq_comm] using h1
    have hc_eq : ∀ i j : Fin n, c i = c j := by
      intro i j
      by_cases hij : i = j
      · rw [hij]
      · let v : Fin n → ℂ := Pi.single i 1 + Pi.single j 1
        have hv_ne : v ≠ 0 := by
          intro h
          have h0 := congrFun h i
          simp [v, hij] at h0
        have hfix := htriv (Projectivization.mk ℂ v hv_ne)
        rw [hgl_mk, Projectivization.mk_eq_mk_iff] at hfix
        rcases hfix with ⟨d, hd⟩
        have hAv : Matrix.mulVec A.val v =
            (c i : ℂ) • Pi.single i (1 : ℂ) + (c j : ℂ) • Pi.single j (1 : ℂ) := by
          simp only [v, Matrix.mulVec_add, hc]
        have hi := congrFun hd i
        have hj := congrFun hd j
        change ((d : ℂ) • v) i = Matrix.mulVec A.val v i at hi
        change ((d : ℂ) • v) j = Matrix.mulVec A.val v j at hj
        rw [hAv] at hi hj
        simp [v, hij, Ne.symm hij] at hi hj
        exact Units.ext (hi.symm.trans hj)
    let i0 : Fin n := ⟨0, hn⟩
    refine ⟨c i0, ?_⟩
    ext k i
    rw [hA_entry k i, hc_eq i i0]
    simp [Matrix.one_apply]
  · rintro ⟨c, hA⟩ p
    induction p using Projectivization.ind with
    | h v hv =>
      rw [hgl_mk, Projectivization.mk_eq_mk_iff]
      refine ⟨c, ?_⟩
      change (c : ℂ) • v = Matrix.mulVec A.val v
      rw [hA, Matrix.smul_mulVec, Matrix.one_mulVec]
