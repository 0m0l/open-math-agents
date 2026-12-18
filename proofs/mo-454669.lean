import OMAStatements.S_mo_454669
import Mathlib

open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_454669.main := by
  intro G _ _ hyp p _ P H hHP x hx h hh
  classical
  set K : Subgroup G := Subgroup.normalizer (H : Set G) ⊓ (P : Subgroup G) with hKdef
  have hHK : H ≤ K := le_inf Subgroup.le_normalizer hHP
  obtain ⟨L, hL⟩ := hyp H K hHK
  -- for every g, K ⊓ g L g⁻¹ = H elementwise
  have E : ∀ g z, (z ∈ K ∧ g⁻¹ * z * g ∈ L) ↔ z ∈ H := by
    intro g z
    obtain ⟨k, hk, hkeq⟩ := hL g
    have hkN : k ∈ Subgroup.normalizer (H : Set G) := (Subgroup.mem_inf.mp hk).1
    have h1 : z ∈ K ⊓ (MulAut.conj g • L) ↔ (z ∈ K ∧ g⁻¹ * z * g ∈ L) := by
      rw [Subgroup.mem_inf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
      simp [MulAut.smul_def, mul_assoc]
    have h2 : z ∈ MulAut.conj k • H ↔ z ∈ H := by
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
      simp only [MulAut.smul_def, MulAut.conj_inv_apply]
      have := (Subgroup.mem_normalizer_iff''.mp hkN) z
      exact this.symm
    rw [← h1, hkeq, h2]
  -- elements normalizing K map H into H
  have step : ∀ y, y ∈ Subgroup.normalizer (K : Set G) → ∀ h ∈ H, y * h * y⁻¹ ∈ H := by
    intro y hy h hh
    have hhK : h ∈ K := hHK hh
    have hzK : y * h * y⁻¹ ∈ K := (Subgroup.mem_normalizer_iff.mp hy h).mp hhK
    have hhL : h ∈ L := by
      have := ((E 1 h).mpr hh).2
      simpa using this
    apply (E y _).mp
    refine ⟨hzK, ?_⟩
    simpa [mul_assoc] using hhL
  have stepN : ∀ y, y ∈ Subgroup.normalizer (K : Set G) → y ∈ Subgroup.normalizer (H : Set G) := by
    intro y hy
    rw [Subgroup.mem_normalizer_iff]
    intro n
    constructor
    · intro hn; exact step y hy n hn
    · intro hn
      have hy' : y⁻¹ ∈ Subgroup.normalizer (K : Set G) := inv_mem hy
      have := step y⁻¹ hy' _ hn
      simpa [mul_assoc] using this
  -- now K = P using the normalizer condition in P
  have hKP : K ≤ (P : Subgroup G) := inf_le_right
  haveI hnil : Group.IsNilpotent (P : Subgroup G) := (P.isPGroup').isNilpotent
  have hNC := Group.normalizerCondition_of_isNilpotent (G := (P : Subgroup G))
  rw [normalizerCondition_iff_only_full_group_self_normalizing] at hNC
  have hself : Subgroup.normalizer ((K.subgroupOf (P : Subgroup G) : Subgroup (P : Subgroup G)) : Set (P : Subgroup G)) = K.subgroupOf (P : Subgroup G) := by
    apply le_antisymm _ Subgroup.le_normalizer
    intro y hy
    rw [Subgroup.mem_subgroupOf]
    have hyP : (y : G) ∈ (P : Subgroup G) := y.2
    refine Subgroup.mem_inf.mpr ⟨stepN y ?_, hyP⟩
    rw [Subgroup.mem_normalizer_iff]
    intro k
    constructor
    · intro hk
      have hkP : k ∈ (P : Subgroup G) := hKP hk
      have := (Subgroup.mem_normalizer_iff.mp hy ⟨k, hkP⟩).mp (by rw [Subgroup.mem_subgroupOf]; exact hk)
      rw [Subgroup.mem_subgroupOf] at this
      simpa using this
    · intro hk
      have hkP' : y * k * y⁻¹ ∈ (P : Subgroup G) := hKP hk
      have hkP : k ∈ (P : Subgroup G) := by
        have : y⁻¹ * (y * k * y⁻¹) * y ∈ (P : Subgroup G) :=
          mul_mem (mul_mem (inv_mem hyP) hkP') hyP
        simpa [mul_assoc] using this
      have := (Subgroup.mem_normalizer_iff.mp hy ⟨k, hkP⟩).mpr (by rw [Subgroup.mem_subgroupOf]; simpa using hk)
      rw [Subgroup.mem_subgroupOf] at this
      simpa using this
  have htop := hNC _ hself
  have hxK : x ∈ K := by
    have : (⟨x, hx⟩ : (P : Subgroup G)) ∈ K.subgroupOf (P : Subgroup G) := by rw [htop]; trivial
    rwa [Subgroup.mem_subgroupOf] at this
  exact (Subgroup.mem_normalizer_iff.mp (Subgroup.mem_inf.mp hxK).1 h).mp hh
