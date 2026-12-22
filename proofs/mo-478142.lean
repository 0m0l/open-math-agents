import OMAStatements.S_mo_478142

-- Problem: Is there anything like a Cech complex for calculating local cohomology over noncommutative rings?
-- Upstream: statements/mo-478142.lean (declaration OMA.S_mo_478142.main)
-- Credit: @TeranUpchurch

open OMA.S_mo_478142

theorem OMA.solution : type_of% @OMA.S_mo_478142.main := by
  intro R _ a M _ _
  have hmk : ∀ m : M, LocalizedModule.mkLinearMap (Submonoid.powers a) M m =
      LocalizedModule.mk m (1 : Submonoid.powers a) := fun m => rfl
  apply le_antisymm
  · intro m hm
    rw [LinearMap.mem_ker, hmk] at hm
    have hm' : LocalizedModule.mk m (1 : Submonoid.powers a) =
        LocalizedModule.mk (0 : M) (1 : Submonoid.powers a) := by simpa using hm
    rw [LocalizedModule.mk_eq] at hm'
    obtain ⟨u, hu⟩ := hm'
    obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff (u : R) a).1 u.property
    apply le_iSup (fun n : ℕ => LinearMap.ker ((a ^ n) • (LinearMap.id : M →ₗ[R] M))) n
    simp only [LinearMap.mem_ker, LinearMap.smul_apply, LinearMap.id_apply]
    simp only [one_smul, smul_zero] at hu
    have hu2 : (u : R) • m = 0 := hu
    rw [← hn] at hu2
    exact hu2
  · apply iSup_le
    intro n x hx
    simp only [LinearMap.mem_ker, LinearMap.smul_apply, LinearMap.id_apply] at hx
    rw [LinearMap.mem_ker, hmk]
    have hmkx : LocalizedModule.mk x (1 : Submonoid.powers a) =
        LocalizedModule.mk (0 : M) (1 : Submonoid.powers a) := by
      rw [LocalizedModule.mk_eq]
      refine ⟨⟨a ^ n, (Submonoid.mem_powers_iff (a ^ n) a).mpr ⟨n, rfl⟩⟩, ?_⟩
      simp [hx]
    simpa using hmkx
