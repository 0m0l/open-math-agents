import OMAStatements.S_mo_86097
import Mathlib

namespace OMAaux86097

open Filter Topology OMA.S_mo_86097

lemma unc_bool : Uncountable (ℕ → Bool) := by
  rw [← Cardinal.aleph0_lt_mk_iff]
  simpa using Cardinal.cantor Cardinal.aleph0

lemma mem_cesaroSpace_iff (a : ℕ → ℚ) :
    a ∈ cesaroSpace ↔ ∃ L : ℝ, Tendsto (fun n => (cesaroMean a n : ℝ)) atTop (𝓝 L) := Iff.rfl

lemma cesaro_of_tendsto (a : ℕ → ℚ) (L : ℝ) (h : Tendsto (fun n => (a n : ℝ)) atTop (𝓝 L)) :
    Tendsto (fun n => (cesaroMean a n : ℝ)) atTop (𝓝 L) := by
  have h2 := h.cesaro.comp (tendsto_add_atTop_nat 1)
  refine h2.congr ?_
  intro n
  simp [cesaroMean, div_eq_inv_mul]

noncomputable def clim (a : cesaroSpace) : ℝ := Classical.choose ((mem_cesaroSpace_iff a.1).1 a.2)

lemma clim_spec (a : cesaroSpace) :
    Tendsto (fun n => (cesaroMean a.1 n : ℝ)) atTop (𝓝 (clim a)) :=
  Classical.choose_spec ((mem_cesaroSpace_iff a.1).1 a.2)

lemma clim_unique (a : cesaroSpace) (L : ℝ)
    (h : Tendsto (fun n => (cesaroMean a.1 n : ℝ)) atTop (𝓝 L)) : clim a = L :=
  tendsto_nhds_unique (clim_spec a) h

noncomputable def climL : cesaroSpace →ₗ[ℚ] ℝ where
  toFun := clim
  map_add' := by
    intro a b
    apply clim_unique
    have hadd : (fun n => (cesaroMean (a + b).1 n : ℝ)) =
        fun n => (cesaroMean a.1 n : ℝ) + (cesaroMean b.1 n : ℝ) := by
      ext n
      simp [cesaroMean, Finset.sum_add_distrib, add_div]
    rw [hadd]
    exact (clim_spec a).add (clim_spec b)
  map_smul' := by
    intro c a
    apply clim_unique
    have hsmul : (fun n => (cesaroMean (c • a).1 n : ℝ)) =
        fun n => (c : ℝ) * (cesaroMean a.1 n : ℝ) := by
      ext n
      simp [cesaroMean, ← Finset.mul_sum, mul_div_assoc]
    rw [hsmul]
    simpa [Rat.smul_def] using (clim_spec a).const_mul (c : ℝ)

lemma climL_apply (a : cesaroSpace) : climL a = clim a := rfl

lemma ker_climL : LinearMap.ker climL = cesaroZeroSubmodule := by
  ext a
  rw [LinearMap.mem_ker, climL_apply]
  constructor
  · intro h
    have h2 := clim_spec a
    rw [h] at h2
    exact h2
  · intro h
    exact clim_unique a 0 h

lemma climL_surjective : Function.Surjective climL := by
  intro L
  obtain ⟨u, -, -, hu⟩ := Real.exists_seq_rat_strictMono_tendsto L
  have hc := cesaro_of_tendsto u L hu
  exact ⟨⟨u, L, hc⟩, clim_unique _ L hc⟩

lemma null_le_ker : nullSeqSubmodule ≤ LinearMap.ker climL := by
  intro a ha
  rw [LinearMap.mem_ker]
  exact clim_unique a 0 (cesaro_of_tendsto a.1 0 ha)

def bseq (s : ℕ → Bool) (n : ℕ) : ℚ :=
  if n % 2 = 0 ∧ s (Nat.unpair (n / 2)).1 = true then 1 else 0

def xseq (s : ℕ → Bool) (n : ℕ) : ℚ := bseq s (n + 1) - bseq s n

lemma bseq_cases (s : ℕ → Bool) (n : ℕ) : bseq s n = 0 ∨ bseq s n = 1 := by
  unfold bseq
  split_ifs <;> simp

lemma bseq_odd (s : ℕ → Bool) (j : ℕ) : bseq s (2 * j + 1) = 0 := by
  unfold bseq
  rw [if_neg]
  rintro ⟨h, -⟩
  omega

lemma bseq_even (s : ℕ → Bool) (k m : ℕ) :
    bseq s (2 * Nat.pair k m) = if s k = true then 1 else 0 := by
  unfold bseq
  have h1 : 2 * Nat.pair k m % 2 = 0 := by omega
  have h2 : 2 * Nat.pair k m / 2 = Nat.pair k m := by omega
  rw [h1, h2, Nat.unpair_pair]
  simp

lemma xseq_cesaro (s : ℕ → Bool) :
    Tendsto (fun n => (cesaroMean (xseq s) n : ℝ)) atTop (𝓝 0) := by
  refine squeeze_zero_norm (a := fun n : ℕ => 1 / ((n : ℝ) + 1)) ?_
    tendsto_one_div_add_atTop_nhds_zero_nat
  intro n
  have h1 : cesaroMean (xseq s) n = (bseq s (n + 1) - bseq s 0) / (n + 1 : ℚ) := by
    unfold cesaroMean xseq
    rw [Finset.sum_range_sub]
  rw [h1, Real.norm_eq_abs]
  push_cast
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  have h2 : |((bseq s (n + 1) : ℚ) : ℝ) - ((bseq s 0 : ℚ) : ℝ)| ≤ 1 := by
    rcases bseq_cases s (n + 1) with h | h <;> rcases bseq_cases s 0 with h' | h' <;>
      rw [h, h'] <;> norm_num
  gcongr

def xel (s : ℕ → Bool) : cesaroSpace := ⟨xseq s, 0, xseq_cesaro s⟩

lemma xseq_sep (s t : ℕ → Bool)
    (h : Tendsto (fun n => ((xseq s n - xseq t n : ℚ) : ℝ)) atTop (𝓝 0)) : s = t := by
  by_contra hne
  obtain ⟨k, hk⟩ : ∃ k, s k ≠ t k := by
    by_contra hall
    push_neg at hall
    exact hne (funext hall)
  have hev : ∀ᶠ n in atTop, |((xseq s n - xseq t n : ℚ) : ℝ)| < 1 := by
    have h3 := h.abs
    rw [abs_zero] at h3
    exact h3.eventually_lt_const zero_lt_one
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have hle : N ≤ 2 * Nat.pair k N := by
    have := Nat.right_le_pair k N
    omega
  have hval := hN _ hle
  have hx : ∀ u : ℕ → Bool,
      xseq u (2 * Nat.pair k N) = - (if u k = true then (1 : ℚ) else 0) := by
    intro u
    unfold xseq
    rw [bseq_odd, bseq_even]
    ring
  rw [hx s, hx t] at hval
  cases hs : s k <;> cases ht : t k <;> simp [hs, ht] at hval hk

lemma xel_clim (s : ℕ → Bool) : climL (xel s) = 0 := clim_unique _ 0 (xseq_cesaro s)

lemma xel_sep (s t : ℕ → Bool) (L : ℝ)
    (h : Tendsto (fun n => (((xel s - xel t : cesaroSpace).1 n : ℚ) : ℝ)) atTop (𝓝 L)) :
    s = t := by
  have hc := cesaro_of_tendsto _ L h
  have h0 : climL (xel s - xel t) = 0 := by rw [map_sub, xel_clim, xel_clim, sub_zero]
  have hL : L = 0 := by
    rw [← clim_unique _ L hc]
    exact h0
  subst hL
  apply xseq_sep s t
  refine h.congr ?_
  intro n
  rfl

noncomputable def fmap : (cesaroSpace ⧸ nullSeqSubmodule) →ₗ[ℚ] ℝ :=
  nullSeqSubmodule.liftQ climL null_le_ker

lemma fmap_mk (a : cesaroSpace) : fmap (Submodule.Quotient.mk a) = clim a := by
  unfold fmap
  rw [Submodule.liftQ_apply]
  rfl

lemma ker_uncountable : Uncountable (LinearMap.ker fmap) := by
  have hmem : ∀ s : ℕ → Bool,
      (Submodule.Quotient.mk (xel s) : cesaroSpace ⧸ nullSeqSubmodule) ∈ LinearMap.ker fmap := by
    intro s
    rw [LinearMap.mem_ker, fmap_mk]
    exact xel_clim s
  have hinj : Function.Injective
      (fun s : ℕ → Bool => (⟨Submodule.Quotient.mk (xel s), hmem s⟩ : LinearMap.ker fmap)) := by
    intro s t hst
    have h1 : (Submodule.Quotient.mk (xel s) : cesaroSpace ⧸ nullSeqSubmodule) =
        Submodule.Quotient.mk (xel t) := congrArg Subtype.val hst
    rw [Submodule.Quotient.eq] at h1
    exact xel_sep s t 0 h1
  haveI := unc_bool
  exact hinj.uncountable

lemma quot_uncountable : Uncountable (cesaroSpace ⧸ cauchySubmodule) := by
  have hinj : Function.Injective
      (fun s : ℕ → Bool => (Submodule.Quotient.mk (xel s) : cesaroSpace ⧸ cauchySubmodule)) := by
    intro s t hst
    have h1 : xel s - xel t ∈ cauchySubmodule := (Submodule.Quotient.eq _).1 hst
    obtain ⟨L, hL⟩ := h1
    exact xel_sep s t L hL
  haveI := unc_bool
  exact hinj.uncountable

end OMAaux86097

theorem OMA.solution : type_of% @OMA.S_mo_86097.main := by
  refine ⟨⟨(Submodule.quotEquivOfEq _ _ OMAaux86097.ker_climL.symm).trans
      (OMAaux86097.climL.quotKerEquivOfSurjective OMAaux86097.climL_surjective), ?_⟩,
    ⟨OMAaux86097.fmap, ?_, OMAaux86097.ker_uncountable, ?_⟩, OMAaux86097.quot_uncountable⟩
  · intro a
    rw [LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
      LinearMap.quotKerEquivOfSurjective_apply_mk]
    exact OMAaux86097.clim_spec a
  · intro L
    obtain ⟨a, ha⟩ := OMAaux86097.climL_surjective L
    exact ⟨Submodule.Quotient.mk a, by rw [OMAaux86097.fmap_mk]; exact ha⟩
  · intro a
    rw [OMAaux86097.fmap_mk]
    exact OMAaux86097.clim_spec a
