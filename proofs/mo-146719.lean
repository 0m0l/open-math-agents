import OMAStatements.S_mo_146719

open OMA.S_mo_146719
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

namespace OMA.P_mo_146719

abbrev T := Π₀ n : ℕ, ZMod (2 ^ (n + 1))

lemma killed (x : T) : ∃ k : ℕ, (2 : ℤ)^k • x = 0 := by
  classical
  refine DFinsupp.induction (p := fun x : T => ∃ k : ℕ, (2 : ℤ)^k • x = 0) x ?_ ?_
  · exact ⟨0, by simp⟩
  · intro i b y _ _ hy
    obtain ⟨k, hk⟩ := hy
    have hb : (2 : ℤ)^(i+1) • b = 0 := by
      rw [zsmul_eq_mul, Int.cast_pow]
      have h : (2 : ZMod (2 ^ (i+1)))^(i+1) = 0 := by
        exact_mod_cast ZMod.natCast_self (2 ^ (i+1))
      norm_num only [Int.cast_ofNat]
      rw [h, zero_mul]
    have hs : (2 : ℤ)^(i+1) • (DFinsupp.single i b : T) = 0 := by
      rw [← DFinsupp.single_smul, hb, DFinsupp.single_zero]
    refine ⟨k + (i+1), ?_⟩
    rw [smul_add, pow_add, mul_smul, hs, smul_zero, zero_add]
    rw [mul_comm, mul_smul, hk, smul_zero]

lemma local_zero (p : PrimeSpectrum ℤ) (hp : (2 : ℤ) ∉ p.asIdeal)
    (x : LocalizedModule p.asIdeal.primeCompl T) : x = 0 := by
  induction x using LocalizedModule.induction_on with
  | _ m s =>
    obtain ⟨k, hk⟩ := killed m
    let t : p.asIdeal.primeCompl := ⟨(2 : ℤ)^k, p.asIdeal.primeCompl.pow_mem hp k⟩
    rw [← LocalizedModule.zero_mk (1 : p.asIdeal.primeCompl), LocalizedModule.mk_eq]
    refine ⟨t, ?_⟩
    simpa [t, Submonoid.smul_def] using hk

end OMA.P_mo_146719

open OMA.P_mo_146719

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_146719.main := by
  classical
  let A := CommRingCat.of ℤ
  let M := ModuleCat.of A T
  let U : (Spec A).Opens := PrimeSpectrum.basicOpen (2 : A)
  refine ⟨A, M, M, 2, 𝟙 M, ?_, ?_⟩
  · change (Scheme.Modules.restrictFunctor U.ι).map (tilde.map (𝟙 M)) = 0
    rw [tilde.map_id, (Scheme.Modules.restrictFunctor U.ι).map_id]
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro V
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change x = 0
    apply Subtype.ext
    funext p
    exact local_zero p.1 (U.ι_image_le V.unop p.2) _
  · intro k h
    have h' := congrArg (fun g : M ⟶ M => (g.hom (DFinsupp.single k 1 : T)) k) h
    have hz : (2 : ℤ)^k • (1 : ZMod (2^(k+1))) = 0 := by
      change (((2 : ℤ)^k • (DFinsupp.single k 1 : T)) k) = (0 : T) k at h'
      simpa only [DFinsupp.smul_apply, DFinsupp.single_eq_same, DFinsupp.zero_apply] using h'
    rw [zsmul_eq_mul, mul_one] at hz
    have hz' : (↑(2^k : ℕ) : ZMod (2^(k+1))) = 0 := by
      exact_mod_cast hz
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp hz'
    have hle := Nat.le_of_dvd (by positivity : 0 < 2^k) hd
    rw [pow_succ] at hle
    have hpos : 0 < (2 : ℕ)^k := by positivity
    omega
