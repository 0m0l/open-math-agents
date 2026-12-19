import OMAStatements.S_mo_327079
import Mathlib

-- Problem: K((X)) is not locally compact for infinite K (MathOverflow 327079, comment)
-- Credit: @yhay81
-- A compact neighbourhood C of 0 contains a ball, hence every c X^N for N large; the coefficient
-- map f ↦ f.coeff N is continuous into K with the discrete topology, so it maps C onto all of K
-- as a compact, hence finite, set.

open LaurentSeries WithZero

theorem OMA.solution : type_of% @OMA.S_mo_327079.main := by
  intro K _ _ hlc
  obtain ⟨C, hCc, hCn⟩ := exists_compact_mem_nhds (0 : LaurentSeries K)
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.mp hCn
  set e : ℤᵐ⁰ := MonoidWithZeroHom.ValueGroup₀.embedding γ.1 with he
  have he0 : e ≠ 0 := by
    intro h
    have : γ.1 = 0 := by
      apply MonoidWithZeroHom.ValueGroup₀.embedding_injective
      rw [← he, h, map_zero]
    exact γ.ne_zero this
  have key : ∀ x : LaurentSeries K, Valued.v x < e → x ∈ C := fun x hx =>
    hγ (Valued.v.restrict_lt_iff_lt_embedding.mpr hx)
  set N : ℤ := 1 - log e with hN
  have hmem : ∀ c : K, (HahnSeries.single N c : LaurentSeries K) ∈ C := by
    intro c
    apply key
    have h1 : Valued.v (HahnSeries.single N c : LaurentSeries K) ≤ exp (-N) := by
      rw [valuation_le_iff_coeff_lt_eq_zero]
      intro n hn
      rw [HahnSeries.coeff_single_of_ne (ne_of_lt hn)]
    refine h1.trans_lt ?_
    rw [← exp_log he0, exp_lt_exp]
    omega
  letI : UniformSpace K := ⊥
  haveI : DiscreteTopology K := discreteTopology_bot K
  have hcont : Continuous fun f : LaurentSeries K => f.coeff N :=
    (uniformContinuous_coeff (K := K) N).continuous
  have hfin : (Set.image (fun f : LaurentSeries K => f.coeff N) C).Finite :=
    (hCc.image hcont).finite_of_discrete
  apply Set.infinite_univ (α := K)
  refine hfin.subset fun c _ => ⟨HahnSeries.single N c, hmem c, ?_⟩
  simp
