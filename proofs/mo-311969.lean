import OMAStatements.S_mo_311969
import Mathlib

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_311969.main := by
  set S : Set (AddCircle (1 : ℝ)) :=
    {x | ∃ q : ℚ, x = (QuotientAddGroup.mk (Rat.cast q : ℝ) : AddCircle (1 : ℝ))} with hSdef
  have hSr : S = Set.range (fun q : ℚ => (QuotientAddGroup.mk (Rat.cast q : ℝ) : AddCircle (1 : ℝ))) := by
    ext x; simp [hSdef, eq_comm]
  have hmk : Continuous (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) := continuous_quotient_mk'
  refine ⟨?_, ?_, ?_⟩
  · rw [totallyDisconnectedSpace_subtype_iff]
    rw [hSr]
    exact (Set.countable_range _).isTotallyDisconnected
  · intro hd
    let x : ℕ → S := fun n => ⟨(QuotientAddGroup.mk (Rat.cast (1 / ((n : ℚ) + 1)) : ℝ) :
      AddCircle (1 : ℝ)), ⟨_, rfl⟩⟩
    have h0 : (0 : AddCircle (1 : ℝ)) ∈ S := ⟨0, by simp⟩
    have ht : Tendsto x atTop (𝓝 ⟨0, h0⟩) := by
      rw [tendsto_subtype_rng]
      have h1 : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1))) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 := (hmk.tendsto 0).comp h1
      simp only [QuotientAddGroup.mk_zero] at h2
      convert h2 using 2 with n
      simp [x]
    have hev : ∀ᶠ n in atTop, x n = ⟨0, h0⟩ := ht ((isOpen_discrete {⟨0, h0⟩}).mem_nhds rfl)
    obtain ⟨N, hN⟩ := (hev.and (eventually_ge_atTop 1)).exists
    have hx : (x N : AddCircle (1 : ℝ)) = 0 := congrArg Subtype.val hN.1
    simp only [x] at hx
    rw [AddCircle.coe_eq_zero_iff] at hx
    obtain ⟨k, hk⟩ := hx
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN.2
    have hpos : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
    have hlt : 1 / ((N : ℝ) + 1) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    push_cast at hk
    rw [zsmul_eq_mul, mul_one] at hk
    rw [← hk] at hpos hlt
    have a : (0 : ℤ) < k := by exact_mod_cast hpos
    have b : k < (1 : ℤ) := by exact_mod_cast hlt
    omega
  · intro hc
    have hcpt : IsCompact S := isCompact_iff_compactSpace.2 hc
    have hcl : IsClosed S := hcpt.isClosed
    have hdense : DenseRange (fun q : ℚ => (QuotientAddGroup.mk (Rat.cast q : ℝ) : AddCircle (1 : ℝ))) :=
      (QuotientAddGroup.mk_surjective.denseRange).comp Rat.denseRange_cast hmk
    have huniv : S = Set.univ := by
      rw [← hcl.closure_eq, hSr]; exact hdense.closure_range
    have hm : (QuotientAddGroup.mk (Real.sqrt 2) : AddCircle (1 : ℝ)) ∈ S := by
      rw [huniv]; trivial
    obtain ⟨q, hq⟩ := hm
    rw [eq_comm, ← sub_eq_zero, ← QuotientAddGroup.mk_sub, AddCircle.coe_eq_zero_iff] at hq
    obtain ⟨k, hk⟩ := hq
    rw [zsmul_eq_mul, mul_one] at hk
    apply irrational_sqrt_two
    refine ⟨q - k, ?_⟩
    push_cast
    linarith
