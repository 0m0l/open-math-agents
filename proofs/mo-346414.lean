import OMAStatements.S_mo_346414

open OMA.S_mo_346414
open MvPolynomial

namespace OMA.P_mo_346414

theorem eval_comp {N n : ℕ}
    (φ : MvPolynomial (Fin N) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ)
    (x : Fin n → ℂ) (q : MvPolynomial (Fin N) ℂ) :
    eval x (φ q) = eval (fun i => eval x (φ (X i))) q := by
  have h : (aeval x).comp φ = aeval (fun i => eval x (φ (X i))) := by
    ext i
    simp
  exact DFunLike.congr_fun h q

end OMA.P_mo_346414

open OMA.P_mo_346414

theorem OMA.solution : type_of% @OMA.S_mo_346414.main := by
  intro N K n p
  let I : Ideal (MvPolynomial (Fin N) ℂ) := Ideal.span (Set.range p)
  have hzero : {z : Fin N → ℂ | ∀ k, eval z (p k) = 0} = zeroLocus ℂ I := by
    ext z
    change (∀ k, eval z (p k) = 0) ↔ I ≤ RingHom.ker (eval z)
    rw [Ideal.span_le]
    constructor
    · rintro hz _ ⟨k, rfl⟩
      exact RingHom.mem_ker.mpr (hz k)
    · intro hz k
      exact RingHom.mem_ker.mp (hz ⟨k, rfl⟩)
  rw [hzero]
  constructor
  · rintro ⟨Z, hZ⟩
    let φ : MvPolynomial (Fin N) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ := aeval Z
    have he (x : Fin n → ℂ) (q : MvPolynomial (Fin N) ℂ) :
        eval x (φ q) = eval (fun i => eval x (Z i)) q := by
      simpa only [φ, aeval_X] using eval_comp φ x q
    refine ⟨φ, ?_, ?_⟩
    · change RingHom.ker φ = I.radical
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ) I, hZ]
      ext q
      rw [RingHom.mem_ker, mem_vanishingIdeal_iff]
      constructor
      · rintro h _ ⟨x, rfl⟩
        change eval (fun i => eval x (Z i)) q = 0
        rw [← he, h, map_zero]
      · intro h
        apply MvPolynomial.funext
        intro x
        rw [map_zero, he]
        exact h _ ⟨x, rfl⟩
    · intro J hIJ hJ
      obtain ⟨M, hM, hJM⟩ := Ideal.exists_le_maximal J hJ
      obtain ⟨z, rfl⟩ := eq_vanishingIdeal_singleton_of_isMaximal ℂ hM
      have hz : z ∈ zeroLocus ℂ I := fun q hq =>
        (mem_vanishingIdeal_singleton_iff z q).mp (hJM (hIJ hq))
      rw [hZ] at hz
      obtain ⟨x, rfl⟩ := hz
      have hle : Ideal.map φ J ≤ vanishingIdeal ℂ {x} := by
        apply Ideal.map_le_iff_le_comap.mpr
        intro q hq
        change φ q ∈ vanishingIdeal ℂ {x}
        apply (mem_vanishingIdeal_singleton_iff x (φ q)).mpr
        change eval x (φ q) = 0
        rw [he]
        exact (mem_vanishingIdeal_singleton_iff _ q).mp (hJM hq)
      exact ne_top_of_le_ne_top (Ideal.IsMaximal.ne_top inferInstance) hle
  · rintro ⟨φ, hker, hproper⟩
    refine ⟨fun i => φ (X i), Set.Subset.antisymm ?_ ?_⟩
    · intro z hz
      let J : Ideal (MvPolynomial (Fin N) ℂ) := vanishingIdeal ℂ {z}
      have hIJ : I ≤ J := fun q hq => (mem_vanishingIdeal_singleton_iff z q).mpr (hz q hq)
      have hJ : J ≠ ⊤ := Ideal.IsMaximal.ne_top inferInstance
      obtain ⟨M, hM, hJM⟩ := Ideal.exists_le_maximal _ (hproper J hIJ hJ)
      obtain ⟨x, rfl⟩ := eq_vanishingIdeal_singleton_of_isMaximal ℂ hM
      refine ⟨x, funext fun i => ?_⟩
      have hq : X i - C (z i) ∈ J := by
        apply (mem_vanishingIdeal_singleton_iff z _).mpr
        change eval z (X i - C (z i)) = 0
        simp
      have h := (mem_vanishingIdeal_singleton_iff x _).mp
        (hJM (Ideal.mem_map_of_mem φ hq))
      change eval x (φ (X i - C (z i))) = 0 at h
      rw [eval_comp] at h
      simpa using sub_eq_zero.mp (by simpa using h :
        eval x (φ (X i)) - z i = 0)
    · rintro _ ⟨x, rfl⟩ q hq
      have hk : φ q = 0 := RingHom.mem_ker.mp (hker.symm ▸ Ideal.le_radical hq)
      change eval (fun i => eval x (φ (X i))) q = 0
      rw [← eval_comp, hk, map_zero]
