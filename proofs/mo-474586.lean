import OMAStatements.S_mo_474586
import Mathlib

open Filter Topology BoundedContinuousFunction

namespace OMA.Aux474586



def c0 : Submodule ℝ (ℕ →ᵇ ℝ) where
  carrier := {x | Tendsto (fun n => x n) atTop (𝓝 0)}
  add_mem' := by
    intro a b ha hb
    simpa using ha.add hb
  zero_mem' := by simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
  smul_mem' := by
    intro c x hx
    simpa using hx.const_mul c

lemma mem_c0 (x : (ℕ →ᵇ ℝ)) : x ∈ c0 ↔ Tendsto (fun n => x n) atTop (𝓝 0) := Iff.rfl

lemma c0_closed : IsClosed (c0 : Set (ℕ →ᵇ ℝ)) := by
  rw [← closure_subset_iff_isClosed]
  intro x hx
  rw [Metric.mem_closure_iff] at hx
  show Tendsto (fun n => x n) atTop (𝓝 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨y, hy, hxy⟩ := hx (ε/2) (by positivity)
  have hy' : Tendsto (fun n => y n) atTop (𝓝 0) := hy
  rw [Metric.tendsto_atTop] at hy'
  obtain ⟨N, hN⟩ := hy' (ε/2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  have h2 : dist (x n) (y n) ≤ dist x y := BoundedContinuousFunction.dist_coe_le_dist n
  calc dist (x n) 0 ≤ dist (x n) (y n) + dist (y n) 0 := dist_triangle _ _ _
    _ < ε/2 + ε/2 := by linarith
    _ = ε := by ring

open Classical in
noncomputable def ind (S : Set ℕ) : (ℕ →ᵇ ℝ) :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun n => if n ∈ S then (1:ℝ) else 0) 1 (by intro n; by_cases h : n ∈ S <;> simp [h])

open Classical in
lemma ind_apply (S : Set ℕ) (n : ℕ) : ind S n = if n ∈ S then (1:ℝ) else 0 := rfl

noncomputable def code (r : ℝ) (k : ℕ) : ℕ := Encodable.encode ((k, ⌊r * 2 ^ k⌋) : ℕ × ℤ)

def NN (r : ℝ) : Set ℕ := Set.range (code r)

lemma NN_infinite (r : ℝ) : (NN r).Infinite := by
  apply Set.infinite_range_of_injective
  intro a b h
  have := Encodable.encode_injective h
  simp only [Prod.mk.injEq] at this
  exact this.1

lemma NN_inter_finite {r s : ℝ} (hrs : r ≠ s) : (NN r ∩ NN s).Finite := by
  have hpos : 0 < |r - s| := abs_pos.2 (sub_ne_zero.2 hrs)
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / |r - s|)
  apply ((Finset.range K).image (code r)).finite_toSet.subset
  rintro n ⟨⟨k, rfl⟩, ⟨k', hk'⟩⟩
  have h := Encodable.encode_injective hk'
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, hfl⟩ := h
  simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
  refine ⟨k', ?_, rfl⟩
  by_contra hk
  rw [not_lt] at hk
  have h1 := Int.abs_sub_lt_one_of_floor_eq_floor hfl
  have h2 : (K : ℝ) ≤ 2 ^ k' := by
    have : (K:ℝ) ≤ k' := by exact_mod_cast hk
    have h3 : (k' : ℝ) < 2 ^ k' := by exact_mod_cast Nat.lt_two_pow_self
    linarith
  have h4 : |s * 2 ^ k' - r * 2 ^ k'| = |r - s| * 2 ^ k' := by
    rw [show s * 2 ^ k' - r * 2 ^ k' = (s - r) * 2 ^ k' by ring, abs_mul, abs_sub_comm]
    simp
  rw [h4] at h1
  have h5 : 1 < |r - s| * K := by
    rw [div_lt_iff₀ hpos] at hK; linarith
  nlinarith


lemma key_bound (g : (ℕ →ᵇ ℝ) →L[ℝ] ℝ) (hg : ∀ x ∈ c0, g x = 0) (F : Finset ℝ) :
    ∑ r ∈ F, |g (ind (NN r))| ≤ ‖g‖ := by
  classical
  set σ : ℝ → ℝ := fun r => if 0 ≤ g (ind (NN r)) then 1 else -1 with hσ
  have hσabs : ∀ r, |σ r| = 1 := by intro r; simp only [hσ]; split_ifs <;> simp
  have hσg : ∀ r, σ r * g (ind (NN r)) = |g (ind (NN r))| := by
    intro r; simp only [hσ]; split_ifs with h
    · simp [abs_of_nonneg h]
    · rw [abs_of_neg (not_le.1 h)]; ring
  set x : (ℕ →ᵇ ℝ) := ∑ r ∈ F, σ r • ind (NN r) with hx
  have hxn : ∀ n, x n = ∑ r ∈ F.filter (fun r => n ∈ NN r), σ r := by
    intro n
    have := map_sum (BoundedContinuousFunction.evalCLM ℝ n) (fun r => σ r • ind (NN r)) F
    simp only [BoundedContinuousFunction.evalCLM_apply, BoundedContinuousFunction.coe_smul,
      Pi.smul_apply, smul_eq_mul, ind_apply] at this
    rw [hx, this, Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> simp
  have hgx : g x = ∑ r ∈ F, |g (ind (NN r))| := by
    rw [hx, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_smul, smul_eq_mul, hσg]
  set B : Set ℕ := {n | 2 ≤ (F.filter (fun r => n ∈ NN r)).card} with hB
  have hBfin : B.Finite := by
    refine Set.Finite.subset (Set.Finite.biUnion ((F ×ˢ F).filter (fun p => p.1 ≠ p.2)).finite_toSet
      (fun p hp => NN_inter_finite (Finset.mem_filter.1 hp).2)) ?_
    intro n hn
    have hn' : 1 < (F.filter (fun r => n ∈ NN r)).card := hn
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hn'
    rw [Finset.mem_filter] at ha hb
    simp only [Set.mem_iUnion]
    exact ⟨(a, b), by simp [ha.1, hb.1, hab], ha.2, hb.2⟩
  set z : (ℕ →ᵇ ℝ) := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun n => if n ∈ B then x n else 0) ‖x‖ (by
      intro n; split_ifs
      · exact BoundedContinuousFunction.norm_coe_le_norm x n
      · simp) with hz
  have hzc0 : z ∈ c0 := by
    rw [mem_c0]
    have hev : ∀ᶠ n in atTop, n ∉ B := by
      rw [← Nat.cofinite_eq_atTop]; exact hBfin.eventually_cofinite_notMem
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with n hn
    simp [hz, hn]
  have hy : ‖x - z‖ ≤ 1 := by
    refine (BoundedContinuousFunction.norm_le zero_le_one).2 fun n => ?_
    rw [BoundedContinuousFunction.coe_sub, Pi.sub_apply, hz,
      BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete]
    by_cases hn : n ∈ B
    · simp [hn]
    · simp only [hn, if_false, sub_zero, Real.norm_eq_abs]
      have hcard : (F.filter (fun r => n ∈ NN r)).card ≤ 1 := by
        have : ¬ 2 ≤ (F.filter (fun r => n ∈ NN r)).card := hn
        omega
      rw [hxn]
      calc |∑ r ∈ F.filter (fun r => n ∈ NN r), σ r|
          ≤ ∑ r ∈ F.filter (fun r => n ∈ NN r), |σ r| := Finset.abs_sum_le_sum_abs _ _
        _ = (F.filter (fun r => n ∈ NN r)).card := by simp [hσabs]
        _ ≤ 1 := by exact_mod_cast hcard
  have hgz : g z = 0 := hg z hzc0
  have hgxy : g x = g (x - z) := by rw [map_sub, hgz, sub_zero]
  rw [← hgx, hgxy]
  calc g (x - z) ≤ |g (x - z)| := le_abs_self _
    _ = ‖g (x - z)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖g‖ * ‖x - z‖ := g.le_opNorm _
    _ ≤ ‖g‖ * 1 := mul_le_mul_of_nonneg_left hy (norm_nonneg g)
    _ = ‖g‖ := mul_one _

lemma countable_bad (g : (ℕ →ᵇ ℝ) →L[ℝ] ℝ) (hg : ∀ x ∈ c0, g x = 0) :
    {r : ℝ | g (ind (NN r)) ≠ 0}.Countable := by
  have hsub : {r : ℝ | g (ind (NN r)) ≠ 0} ⊆ ⋃ j : ℕ, {r | 1 / ((j:ℝ)+1) < |g (ind (NN r))|} := by
    intro r hr
    have hpos : 0 < |g (ind (NN r))| := abs_pos.2 hr
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hpos
    exact Set.mem_iUnion.2 ⟨j, hj⟩
  refine Set.Countable.mono hsub (Set.countable_iUnion fun j => ?_)
  apply Set.Finite.countable
  by_contra hinf
  obtain ⟨F, hFsub, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf (⌈((j:ℝ)+1) * ‖g‖⌉₊ + 1)
  have hFne : F.Nonempty := by rw [← Finset.card_pos, hFcard]; omega
  have h1 : ∑ r ∈ F, (1 / ((j:ℝ)+1)) < ∑ r ∈ F, |g (ind (NN r))| :=
    Finset.sum_lt_sum_of_nonempty hFne (fun r hr => hFsub hr)
  have h2 := key_bound g hg F
  rw [Finset.sum_const, nsmul_eq_mul, hFcard] at h1
  have hj : (0:ℝ) < (j:ℝ)+1 := by positivity
  have h3 : ((⌈((j:ℝ)+1) * ‖g‖⌉₊ + 1 : ℕ) : ℝ) < ((j:ℝ)+1) * ‖g‖ := by
    have := lt_of_lt_of_le h1 h2
    rw [mul_one_div, div_lt_iff₀ hj] at this; linarith
  have h4 : ((j:ℝ)+1) * ‖g‖ ≤ (⌈((j:ℝ)+1) * ‖g‖⌉₊ : ℝ) := Nat.le_ceil _
  push_cast at h3
  linarith

lemma no_proj : ¬ ∃ P : (ℕ →ᵇ ℝ) →L[ℝ] (ℕ →ᵇ ℝ), (∀ x, P x ∈ c0) ∧ (∀ x ∈ c0, P x = x) := by
  rintro ⟨P, hP1, hP2⟩
  let g : ℕ → ((ℕ →ᵇ ℝ) →L[ℝ] ℝ) := fun n =>
    (BoundedContinuousFunction.evalCLM ℝ n).comp (ContinuousLinearMap.id ℝ (ℕ →ᵇ ℝ) - P)
  have hg : ∀ n, ∀ x ∈ c0, g n x = 0 := by
    intro n x hx
    simp [g, hP2 x hx]
  have hcount : (⋃ n, {r : ℝ | g n (ind (NN r)) ≠ 0}).Countable :=
    Set.countable_iUnion fun n => countable_bad (g n) (hg n)
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r ∉ ⋃ n, {r : ℝ | g n (ind (NN r)) ≠ 0} := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact Cardinal.not_countable_real (hcount.mono (fun r _ => h r))
  simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_not] at hr
  have heq : P (ind (NN r)) = ind (NN r) := by
    ext n
    have := hr n
    simp [g] at this
    linarith
  have hmem : ind (NN r) ∈ c0 := heq ▸ hP1 _
  rw [mem_c0, Metric.tendsto_atTop] at hmem
  obtain ⟨K, hK⟩ := hmem (1/2) (by norm_num)
  obtain ⟨n, hn, hnK⟩ := (NN_infinite r).exists_gt K
  have := hK n hnK.le
  rw [ind_apply, if_pos hn] at this
  norm_num at this

noncomputable instance c0_nag : NormedAddCommGroup c0 := Submodule.normedAddCommGroup c0

noncomputable instance c0_ns : NormedSpace ℝ c0 := Submodule.normedSpace c0

instance c0_complete : CompleteSpace c0 := c0_closed.completeSpace_coe

abbrev X := c0 × (ℕ →ᵇ ℝ)

def Y : Submodule ℝ X := Submodule.prod ⊤ c0

lemma mem_Y (p : X) : p ∈ Y ↔ p.2 ∈ c0 := by simp [Y, Submodule.mem_prod]

lemma Y_closed : IsClosed (Y : Set X) := by
  have : (Y : Set X) = Set.univ ×ˢ (c0 : Set (ℕ →ᵇ ℝ)) := by
    ext p; simp [Y, Submodule.mem_prod]
  rw [this]; exact isClosed_univ.prod c0_closed

def swapFun (y : Y) : Y :=
  ⟨(⟨y.1.2, (mem_Y _).1 y.2⟩, (y.1.1 : (ℕ →ᵇ ℝ))), (mem_Y _).2 y.1.1.2⟩

def swapLin : Y →ₗ[ℝ] Y where
  toFun := swapFun
  map_add' a b := rfl
  map_smul' c a := rfl

lemma swap_cont : Continuous swapFun := by
  refine Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk ?_ _) ?_) _
  · exact continuous_snd.comp continuous_subtype_val
  · exact continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)

def swapL : Y →L[ℝ] Y := ⟨swapLin, swap_cont⟩

lemma swapL_swapL (y : Y) : swapL (swapL y) = y := rfl

noncomputable def alpha : Y ≃L[ℝ] Y :=
  ContinuousLinearEquiv.equivOfInverse swapL swapL swapL_swapL swapL_swapL

lemma alpha_apply (y : Y) : alpha y = swapFun y := rfl

lemma cod : ¬ FiniteDimensional ℝ (X ⧸ Y) := by
  intro hfd
  obtain ⟨f, hf⟩ := Submodule.ClosedComplemented.of_finiteDimensional_quotient Y_closed
  apply no_proj
  refine ⟨(ContinuousLinearMap.snd ℝ c0 (ℕ →ᵇ ℝ)).comp
    (Y.subtypeL.comp (f.comp (ContinuousLinearMap.inr ℝ c0 (ℕ →ᵇ ℝ)))), ?_, ?_⟩
  · intro x
    exact (mem_Y _).1 (f (0, x)).2
  · intro x hx
    have := hf ⟨(0, x), (mem_Y _).2 hx⟩
    simp only [ContinuousLinearMap.coe_comp', Function.comp_apply, ContinuousLinearMap.inr_apply,
      Submodule.subtypeL_apply, ContinuousLinearMap.coe_snd']
    rw [this]

end OMA.Aux474586

open OMA.Aux474586 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_474586.main) := by
  intro h
  obtain ⟨β, hβ⟩ := h X Y Y Y_closed Y_closed cod cod alpha (OrderIso.refl _) (fun M hM => hM)
  apply no_proj
  refine ⟨c0.subtypeL.comp ((ContinuousLinearMap.fst ℝ c0 (ℕ →ᵇ ℝ)).comp
    ((β.symm : X →L[ℝ] X).comp (ContinuousLinearMap.inr ℝ c0 (ℕ →ᵇ ℝ)))), ?_, ?_⟩
  · intro x
    exact (β.symm (0, x)).1.2
  · intro x hx
    have h1 : β ((⟨x, hx⟩ : c0), (0 : (ℕ →ᵇ ℝ))) = (0, x) := by
      have := hβ ⟨(⟨x, hx⟩, 0), (mem_Y _).2 (Submodule.zero_mem _)⟩
      rw [this, alpha_apply]
      rfl
    have h2 : β.symm (0, x) = (⟨x, hx⟩, 0) := by rw [← h1, β.symm_apply_apply]
    simp only [ContinuousLinearMap.coe_comp', Function.comp_apply, ContinuousLinearMap.inr_apply,
      ContinuousLinearEquiv.coe_coe, Submodule.subtypeL_apply, ContinuousLinearMap.coe_fst']
    rw [h2]
