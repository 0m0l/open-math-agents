import OMAStatements.S_mo_311922

-- Problem: Relating bordism groups of $\Omega_{d}^{Spin_c}$ and $\Omega_{d}^{(Spin \times SU(N))/\mathbb{Z}_2}$ to that of $U(N)$
-- Upstream: formal-conjectures statements/mo-311922.lean:0 (declaration OMA.S_mo_311922.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_311922 in
theorem OMA.solution : type_of% @OMA.S_mo_311922.main := by
  intro n hn
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  have unit_of_norm : ∀ w : ℂ, ‖w‖ = 1 → w ∈ unitary ℂ := by
    intro w hw
    rw [Unitary.mem_iff_star_mul_self]
    have := Complex.conj_mul' w
    rw [hw] at this
    simpa using this
  have hU : ∀ (z : unitary ℂ) (A : Matrix.specialUnitaryGroup (Fin n) ℂ),
      ((z : ℂ) • (A : Matrix (Fin n) (Fin n) ℂ)) ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    intro z A
    rw [Matrix.mem_unitaryGroup_iff]
    have hA := Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp A.2).1
    have hz : (z : ℂ) * star (z : ℂ) = 1 := Unitary.mul_star_self_of_mem z.2
    rw [star_smul, smul_mul_smul_comm, hA, hz, one_smul]
  let φ : unitary ℂ × Matrix.specialUnitaryGroup (Fin n) ℂ →* Matrix.unitaryGroup (Fin n) ℂ :=
    { toFun := fun p => ⟨(p.1 : ℂ) • (p.2 : Matrix (Fin n) (Fin n) ℂ), hU p.1 p.2⟩
      map_one' := by apply Subtype.ext; simp
      map_mul' := by
        intro p q
        apply Subtype.ext
        show ((p.1 * q.1 : unitary ℂ) : ℂ) • ((p.2 * q.2 : Matrix.specialUnitaryGroup (Fin n) ℂ) :
          Matrix (Fin n) (Fin n) ℂ) = ((p.1 : ℂ) • (p.2 : Matrix (Fin n) (Fin n) ℂ)) *
            ((q.1 : ℂ) • (q.2 : Matrix (Fin n) (Fin n) ℂ))
        rw [smul_mul_smul_comm]
        rfl }
  have hφ : ∀ p, ((φ p : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
      (p.1 : ℂ) • (p.2 : Matrix (Fin n) (Fin n) ℂ) := fun p => rfl
  refine ⟨φ, hφ, ?_, ?_⟩
  · intro U
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (U : Matrix (Fin n) (Fin n) ℂ).det hn
    have hd : ‖(U : Matrix (Fin n) (Fin n) ℂ).det‖ = 1 := by
      have := Matrix.det_of_mem_unitary U.2
      exact (CStarRing.norm_of_mem_unitary this)
    have hw1 : ‖w‖ = 1 := by
      have : ‖w‖ ^ n = 1 := by rw [← norm_pow, hw, hd]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg w) hn.ne').mp this
    have hw0 : w ≠ 0 := by intro h; rw [h, norm_zero] at hw1; exact zero_ne_one hw1
    have hwi : ‖w⁻¹‖ = 1 := by rw [norm_inv, hw1, inv_one]
    have hAmem : (w⁻¹ • (U : Matrix (Fin n) (Fin n) ℂ)) ∈ Matrix.specialUnitaryGroup (Fin n) ℂ := by
      rw [Matrix.mem_specialUnitaryGroup_iff]
      constructor
      · exact hU ⟨w⁻¹, unit_of_norm _ hwi⟩ ⟨1, one_mem _⟩ |> fun _ => by
          rw [Matrix.mem_unitaryGroup_iff]
          have hUU := Matrix.mem_unitaryGroup_iff.mp U.2
          have hz : w⁻¹ * star w⁻¹ = 1 := Unitary.mul_star_self_of_mem (unit_of_norm _ hwi)
          rw [star_smul, smul_mul_smul_comm, hUU, hz, one_smul]
      · rw [Matrix.det_smul, hcard, inv_pow, hw, inv_mul_cancel₀]
        intro h; rw [h, norm_zero] at hd; exact zero_ne_one hd
    refine ⟨(⟨w, unit_of_norm _ hw1⟩, ⟨_, hAmem⟩), ?_⟩
    apply Subtype.ext
    rw [hφ]
    simp [smul_smul, mul_inv_cancel₀ hw0]
  · have hker : ∀ p : unitary ℂ × Matrix.specialUnitaryGroup (Fin n) ℂ, p ∈ φ.ker ↔
        (p.2 : Matrix (Fin n) (Fin n) ℂ) = (p.1 : ℂ)⁻¹ • 1 := by
      intro p
      rw [MonoidHom.mem_ker]
      have hz0 : (p.1 : ℂ) ≠ 0 := by
        intro h; have := Unitary.star_mul_self_of_mem p.1.2; rw [h] at this; simp at this
      constructor
      · intro h
        have h2 := congrArg (fun M : Matrix.unitaryGroup (Fin n) ℂ => (M : Matrix (Fin n) (Fin n) ℂ)) h
        simp only [hφ, OneMemClass.coe_one] at h2
        rw [← h2, smul_smul, inv_mul_cancel₀ hz0, one_smul]
      · intro h
        apply Subtype.ext
        rw [hφ, h, smul_smul, mul_inv_cancel₀ hz0, one_smul]
        rfl
    have hpow : ∀ p ∈ φ.ker, (p.1 : ℂ) ^ n = 1 := by
      intro p hp
      have h := (hker p).mp hp
      have hdet := (Matrix.mem_specialUnitaryGroup_iff.mp p.2.2).2
      rw [h, Matrix.det_smul, hcard, Matrix.det_one, mul_one, inv_pow] at hdet
      exact inv_eq_one.mp hdet
    have : NeZero n := ⟨hn.ne'⟩
    let ψ : φ.ker →* rootsOfUnity n ℂ :=
      ((Unitary.toUnits.comp ((MonoidHom.fst _ _).comp φ.ker.subtype)).codRestrict
        (rootsOfUnity n ℂ) (fun p => by
          rw [mem_rootsOfUnity]
          apply Units.ext
          simpa using hpow p.1 p.2))
    have hψ : Function.Bijective ψ := by
      constructor
      · intro p q hpq
        have h1 : (p.1.1 : ℂ) = (q.1.1 : ℂ) := by
          have := congrArg (fun u : rootsOfUnity n ℂ => ((u : ℂˣ) : ℂ)) hpq
          simpa [ψ] using this
        have e1 : p.1.1 = q.1.1 := Subtype.ext h1
        have e2 : p.1.2 = q.1.2 := by
          apply Subtype.ext
          rw [(hker _).mp p.2, (hker _).mp q.2, h1]
        exact Subtype.ext (Prod.ext e1 e2)
      · intro u
        have hu : ((u : ℂˣ) : ℂ) ^ n = 1 := by
          have := (mem_rootsOfUnity n (u : ℂˣ)).mp u.2
          simpa using congrArg (fun v : ℂˣ => (v : ℂ)) this
        have hn1 : ‖((u : ℂˣ) : ℂ)‖ = 1 := by
          have : ‖((u : ℂˣ) : ℂ)‖ ^ n = 1 := by rw [← norm_pow, hu, norm_one]
          exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').mp this
        have hu0 : ((u : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
        have hni : ‖((u : ℂˣ) : ℂ)⁻¹‖ = 1 := by rw [norm_inv, hn1, inv_one]
        have hAmem : (((u : ℂˣ) : ℂ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ)) ∈
            Matrix.specialUnitaryGroup (Fin n) ℂ := by
          rw [Matrix.mem_specialUnitaryGroup_iff]
          constructor
          · rw [Matrix.mem_unitaryGroup_iff]
            have hz : ((u : ℂˣ) : ℂ)⁻¹ * star ((u : ℂˣ) : ℂ)⁻¹ = 1 :=
              Unitary.mul_star_self_of_mem (unit_of_norm _ hni)
            rw [star_smul, smul_mul_smul_comm, star_one, one_mul, hz, one_smul]
          · rw [Matrix.det_smul, hcard, Matrix.det_one, mul_one, inv_pow, hu, inv_one]
        let p : unitary ℂ × Matrix.specialUnitaryGroup (Fin n) ℂ :=
          (⟨(u : ℂˣ), unit_of_norm _ hn1⟩, ⟨_, hAmem⟩)
        have hp : p ∈ φ.ker := (hker p).mpr rfl
        refine ⟨⟨p, hp⟩, ?_⟩
        apply Subtype.ext
        apply Units.ext
        show ((p.1 : unitary ℂ) : ℂ) = ((u : ℂˣ) : ℂ)
        rfl
    refine ⟨(MulEquiv.ofBijective ψ hψ).trans (mulEquivOfCyclicCardEq ?_)⟩
    rw [Complex.card_rootsOfUnity, Nat.card_eq_fintype_card]
    simp


