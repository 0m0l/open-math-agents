import OMAStatements.S_mo_155661
import Mathlib

/-!
# Proof of MO 155661: Largest permutation groups without "non-mixing" subgroups

Source: https://mathoverflow.net/questions/155661

We prove all five parts of `OMA.S_mo_155661.main`:
1. `¬ IsGood ⊤` (via `f₅ = h₅ * g₀`, which fixes `4^(k+1) + 1` for all `k` and acts as a single
   infinite cycle on the complement) and Zorn extension of every good subgroup to a maximal good
   subgroup (using closure of `IsGood` under unions of chains).
2. Exact membership `g ∈ finSym ↔ {n | g n ≠ n}.Finite`, normality of `finSym`, and the
   finitary-invariance theorem `IsGood G → IsGood (G ⊔ finSym)` via exact identification of
   orbits disjoint from the finite union of generator supports, yielding `finSym ≤ M` for every
   maximal good subgroup `M`.
3. Exact membership `g ∈ ultrafilterGroup U ↔ {n | g n = n} ∈ U`, goodness and inclusion
   maximality of `ultrafilterGroup U` for every ultrafilter `U` avoiding natural-density-`0`
   sets (via orbit 3-coloring of `supp(h)`, first-return bijection `τ : D ≃ D`, sparse fixed
   points `p k > k²` with `h(p k) > k²`, and a single infinite cycle on `D \ range p`), plus
   injectivity of `U ↦ ultrafilterGroup U` via derangements of infinite sets.
4. Exact cardinality `2^(2^ℵ₀)` of all maximal good subgroups via Hausdorff's independent
   family on `Finset ℕ × Finset (Finset ℕ)` transported to dyadic blocks `[2^m, 2^(m+1))`.
5. Beyond-ultrafilter maximal good subgroup `M ≥ zpowers g₀` containing the fixed-point-free
   single infinite cycle `g₀`, together with the density-`0`-supported involution `h₅` lying in
   every `ultrafilterGroup U` yet excluded from `M`.
-/

namespace OMA_Helpers_mo_155661

open OMA.S_mo_155661
open scoped Classical

private lemma perm_apply_inv {α : Type*} (g : Equiv.Perm α) (x : α) : g (g⁻¹ x) = x :=
  Equiv.apply_symm_apply g x

private lemma perm_inv_apply {α : Type*} (g : Equiv.Perm α) (x : α) : g⁻¹ (g x) = x :=
  Equiv.symm_apply_apply g x

private lemma mem_orbit_trans {G : Type*} [Group G] {α : Type*} [MulAction G α]
    {x y z : α} (hyz : z ∈ MulAction.orbit G y) (hxy : y ∈ MulAction.orbit G x) :
    z ∈ MulAction.orbit G x := by
  rcases hxy with ⟨a, rfl⟩
  rcases hyz with ⟨b, rfl⟩
  exact ⟨b * a, mul_smul b a x⟩

section Density

private noncomputable def densRatio (A : Set ℕ) (N : ℕ) : ℝ :=
  (((Finset.range N).filter (· ∈ A)).card : ℝ) / (N : ℝ)

private lemma hasDensityZero_iff (A : Set ℕ) :
    HasDensityZero A ↔ Filter.Tendsto (densRatio A) Filter.atTop (nhds 0) :=
  Iff.rfl

private lemma densRatio_nonneg (A : Set ℕ) (N : ℕ) : 0 ≤ densRatio A N := by
  unfold densRatio
  positivity

private lemma densRatio_mono {A B : Set ℕ} (hAB : A ⊆ B) (N : ℕ) :
    densRatio A N ≤ densRatio B N := by
  unfold densRatio
  gcongr

private lemma hasDensityZero_mono {A B : Set ℕ} (hAB : A ⊆ B) (hB : HasDensityZero B) :
    HasDensityZero A := by
  rw [hasDensityZero_iff] at hB ⊢
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB
    (densRatio_nonneg A) (densRatio_mono hAB)

private lemma hasDensityZero_union {A B : Set ℕ}
    (hA : HasDensityZero A) (hB : HasDensityZero B) :
    HasDensityZero (A ∪ B) := by
  rw [hasDensityZero_iff] at hA hB ⊢
  have hsum : Filter.Tendsto (fun N => densRatio A N + densRatio B N) Filter.atTop (nhds 0) := by
    simpa using hA.add hB
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (densRatio_nonneg (A ∪ B)) fun N => ?_
  unfold densRatio
  rw [← add_div]
  have hsub : (Finset.range N).filter (· ∈ A ∪ B) ⊆
      (Finset.range N).filter (· ∈ A) ∪ (Finset.range N).filter (· ∈ B) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_union, Set.mem_union] at hx ⊢
    rcases hx.2 with h1 | h2
    · exact Or.inl ⟨hx.1, h1⟩
    · exact Or.inr ⟨hx.1, h2⟩
  have hcard : ((Finset.range N).filter (· ∈ A ∪ B)).card ≤
      ((Finset.range N).filter (· ∈ A)).card + ((Finset.range N).filter (· ∈ B)).card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hcardR : (((Finset.range N).filter (· ∈ A ∪ B)).card : ℝ) ≤
      (((Finset.range N).filter (· ∈ A)).card : ℝ) +
        (((Finset.range N).filter (· ∈ B)).card : ℝ) := by
    exact_mod_cast hcard
  convert div_le_div_of_nonneg_right hcardR (Nat.cast_nonneg N) using 2
  exact congrArg (Nat.cast : ℕ → ℝ) (congrArg Finset.card (Finset.filter_congr_decidable _ _ _))

private lemma hasDensityZero_of_finite {A : Set ℕ} (hA : A.Finite) : HasDensityZero A := by
  rw [hasDensityZero_iff]
  have hbound : Filter.Tendsto (fun N : ℕ => (hA.toFinset.card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (hA.toFinset.card : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
    (densRatio_nonneg A) fun N => ?_
  unfold densRatio
  gcongr
  intro x hx
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset] at hx ⊢
  exact hx.2

private lemma not_hasDensityZero_univ : ¬ HasDensityZero Set.univ := by
  intro h
  rw [hasDensityZero_iff] at h
  have hev : densRatio Set.univ =ᶠ[Filter.atTop] fun _ : ℕ => (1 : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    unfold densRatio
    have hpos : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [hpos]
  have h1 : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (nhds 0) := h.congr' hev
  have h01 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h1
  norm_num at h01

private lemma hasDensityZero_of_sparse_seq {r : ℕ → ℕ} (hr : ∀ k : ℕ, k ^ 2 < r k) :
    HasDensityZero (Set.range r) := by
  rw [hasDensityZero_iff, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (2 / ε)
  have hMpos : 0 < M := by
    by_contra h
    have hM0 : M = 0 := Nat.eq_zero_of_not_pos h
    subst hM0
    have : (0 : ℝ) < 2 / ε := div_pos (by norm_num) hε
    linarith
  refine ⟨M ^ 2 + 1, fun N hN => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (densRatio_nonneg _ _)]
  have hsub : (Finset.range N).filter (· ∈ Set.range r) ⊆
      (Finset.range (Nat.sqrt N + 1)).image r := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_range, Set.mem_range] at hx
    rcases hx.2 with ⟨k, rfl⟩
    refine Finset.mem_image.mpr ⟨k, ?_, rfl⟩
    rw [Finset.mem_range]
    have hlt : k ^ 2 < N := (hr k).trans hx.1
    have hle : k ≤ Nat.sqrt N := (Nat.le_sqrt).mpr (by nlinarith)
    omega
  have hcard : ((Finset.range N).filter (· ∈ Set.range r)).card ≤ Nat.sqrt N + 1 :=
    (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans (by simp))
  have hN0 : 0 < N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hMreal : (0 : ℝ) < (M : ℝ) := by positivity
  have hsq : M ≤ Nat.sqrt N := (Nat.le_sqrt).mpr (by nlinarith)
  have hmul : M * Nat.sqrt N ≤ N := by
    calc M * Nat.sqrt N ≤ Nat.sqrt N * Nat.sqrt N := Nat.mul_le_mul_right _ hsq
      _ ≤ N := Nat.sqrt_le N
  have h1 : (Nat.sqrt N : ℝ) / (N : ℝ) ≤ 1 / (M : ℝ) := by
    rw [div_le_div_iff₀ hNpos hMreal]
    have : (Nat.sqrt N : ℝ) * (M : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (mul_comm M (Nat.sqrt N) ▸ hmul)
    linarith
  have h2 : (1 : ℝ) / (N : ℝ) ≤ 1 / (M : ℝ) := by
    rw [div_le_div_iff₀ hNpos hMreal]
    have : M ≤ N := by nlinarith
    have : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast this
    linarith
  have h3 : densRatio (Set.range r) N ≤ 2 / (M : ℝ) := by
    unfold densRatio
    have hc : (((Finset.range N).filter (· ∈ Set.range r)).card : ℝ) ≤ (Nat.sqrt N : ℝ) + 1 := by
      exact_mod_cast hcard
    calc (((Finset.range N).filter (· ∈ Set.range r)).card : ℝ) / (N : ℝ)
        ≤ ((Nat.sqrt N : ℝ) + 1) / (N : ℝ) := div_le_div_of_nonneg_right hc (le_of_lt hNpos)
      _ = (Nat.sqrt N : ℝ) / (N : ℝ) + 1 / (N : ℝ) := add_div _ _ _
      _ ≤ 1 / (M : ℝ) + 1 / (M : ℝ) := add_le_add h1 h2
      _ = 2 / (M : ℝ) := by ring
  have h4 : (2 : ℝ) / (M : ℝ) < ε := by
    rw [div_lt_iff₀ hMreal]
    have := (div_lt_iff₀ hε).mp hM
    linarith
  exact lt_of_le_of_lt h3 h4

private lemma sq_lt_four_pow_succ (k : ℕ) : k ^ 2 < 4 ^ (k + 1) := by
  induction k with
  | zero => norm_num
  | succ n ih =>
    have h4 : 4 ^ (n + 2) = 4 * 4 ^ (n + 1) := by ring
    rw [h4]
    nlinarith

end Density

section SingleCycleAndH5

private def zEquivToFun (n : ℕ) : ℤ :=
  if (n / 2) % 2 = 0 then ((n / 2 : ℕ) : ℤ) + ((n % 2 : ℕ) : ℤ)
  else -((n / 2 : ℕ) : ℤ) - 1 + ((n % 2 : ℕ) : ℤ)

private def zEquivInvFun : ℤ → ℕ
  | Int.ofNat k => 4 * (k / 2) + k % 2
  | Int.negSucc k => 4 * (k / 2) + 2 + (1 - k % 2)

private def zEquiv : ℕ ≃ ℤ where
  toFun := zEquivToFun
  invFun := zEquivInvFun
  left_inv n := by
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ n = 4 * q + r :=
      ⟨n / 4, n % 4, Nat.mod_lt n (by omega), (Nat.div_add_mod n 4).symm⟩
    interval_cases r
    · have h : zEquivToFun (4 * q + 0) = Int.ofNat (2 * q) := by
        simp only [zEquivToFun, Int.ofNat_eq_natCast]; split_ifs <;> omega
      rw [h]; simp only [zEquivInvFun]; omega
    · have h : zEquivToFun (4 * q + 1) = Int.ofNat (2 * q + 1) := by
        simp only [zEquivToFun, Int.ofNat_eq_natCast]; split_ifs <;> omega
      rw [h]; simp only [zEquivInvFun]; omega
    · have h : zEquivToFun (4 * q + 2) = Int.negSucc (2 * q + 1) := by
        simp only [zEquivToFun, Int.negSucc_eq]; split_ifs <;> omega
      rw [h]; simp only [zEquivInvFun]; omega
    · have h : zEquivToFun (4 * q + 3) = Int.negSucc (2 * q) := by
        simp only [zEquivToFun, Int.negSucc_eq]; split_ifs <;> omega
      rw [h]; simp only [zEquivInvFun]; omega
  right_inv z := by
    cases z with
    | ofNat k =>
      simp only [zEquivInvFun, zEquivToFun, Int.ofNat_eq_natCast]
      split_ifs <;> omega
    | negSucc k =>
      simp only [zEquivInvFun, zEquivToFun, Int.negSucc_eq]
      split_ifs <;> omega

private lemma zEquiv_pair (m : ℕ) : zEquiv (2 * m + 1) = zEquiv (2 * m) + 1 := by
  change zEquivToFun (2 * m + 1) = zEquivToFun (2 * m) + 1
  unfold zEquivToFun
  split_ifs <;> omega

private def g0 : Equiv.Perm ℕ :=
  zEquiv.trans ((Equiv.subRight (1 : ℤ)).trans zEquiv.symm)

private lemma zEquiv_g0 (n : ℕ) : zEquiv (g0 n) = zEquiv n - 1 := by
  simp [g0]

private lemma g0_fixed_point_free (n : ℕ) : g0 n ≠ n := by
  intro h
  have := congrArg zEquiv h
  rw [zEquiv_g0] at this
  omega

private lemma g0_pair (m : ℕ) : g0 (2 * m + 1) = 2 * m := by
  apply zEquiv.injective
  rw [zEquiv_g0, zEquiv_pair]
  omega

private lemma zEquiv_g0_zpow (k : ℤ) (n : ℕ) : zEquiv ((g0 ^ k) n) = zEquiv n - k := by
  have hnat : ∀ m : ℕ, zEquiv ((g0 ^ m) n) = zEquiv n - (m : ℤ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, zEquiv_g0, ih]
      push_cast; ring
  cases k with
  | ofNat m =>
    simpa using hnat m
  | negSucc m =>
    have hinv : ∀ r : ℕ, zEquiv ((g0⁻¹ ^ r) n) = zEquiv n + (r : ℤ) := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        have hg0inv : ∀ x, zEquiv (g0⁻¹ x) = zEquiv x + 1 := by
          intro x
          have := zEquiv_g0 (g0⁻¹ x)
          rw [perm_apply_inv] at this
          omega
        rw [hg0inv, ih]
        push_cast; ring
    rw [zpow_negSucc, ← inv_pow, hinv]
    omega

private lemma g0_transitive (x y : ℕ) : y ∈ MulAction.orbit (Subgroup.zpowers g0) x := by
  refine ⟨⟨g0 ^ (zEquiv x - zEquiv y), Subgroup.zpow_mem_zpowers g0 _⟩, ?_⟩
  change (g0 ^ (zEquiv x - zEquiv y)) x = y
  apply zEquiv.injective
  rw [zEquiv_g0_zpow]
  ring

private lemma isGood_zpowers_of_finite_orbits (g : Equiv.Perm ℕ)
    (hfin : Finite (MulAction.orbitRel.Quotient (Subgroup.zpowers g) ℕ)) :
    IsGood (Subgroup.zpowers g) := by
  intro H hH _ hsparse
  by_cases hbot : H = ⊥
  · subst hbot
    have hreps : smallestOrbitReps (⊥ : Subgroup (Equiv.Perm ℕ)) = Set.univ := by
      ext n
      simp [smallestOrbitReps]
    have hdens := hsparse.2
    rw [hreps] at hdens
    exact not_hasDensityZero_univ hdens
  · have hex : ∃ x ∈ H, x ≠ 1 := by
      by_contra hall
      push Not at hall
      apply hbot
      ext x
      simp only [Subgroup.mem_bot]
      exact ⟨hall x, fun hx => hx ▸ one_mem H⟩
    rcases hex with ⟨x, hxH, hxne⟩
    have hxmem : x ∈ Subgroup.zpowers g := hH hxH
    rcases Subgroup.mem_zpowers_iff.mp hxmem with ⟨k, rfl⟩
    have hk0 : k ≠ 0 := by
      intro hk; subst hk; exact hxne (zpow_zero g)
    let d : ℕ := k.natAbs
    have hdpos : 0 < d := Int.natAbs_pos.mpr hk0
    have hgdH : g ^ d ∈ H := by
      rcases Int.natAbs_eq k with hpos | hneg
      · have h1 : g ^ d = g ^ k := by rw [← zpow_natCast, ← hpos]
        rw [h1]; exact hxH
      · have h1 : (g ^ d)⁻¹ = g ^ k := by
          rw [← zpow_natCast, ← zpow_neg, ← hneg]
        have h2 : g ^ d = (g ^ k)⁻¹ := by rw [← h1, inv_inv]
        rw [h2]; exact inv_mem hxH
    have _ : Finite (MulAction.orbitRel.Quotient (Subgroup.zpowers g) ℕ × Fin d) :=
      inferInstance
    let rep : MulAction.orbitRel.Quotient (Subgroup.zpowers g) ℕ → ℕ :=
      fun q => Quotient.out q
    let φ : MulAction.orbitRel.Quotient (Subgroup.zpowers g) ℕ × Fin d →
        MulAction.orbitRel.Quotient H ℕ :=
      fun p => Quotient.mk (MulAction.orbitRel H ℕ) ((g ^ (p.2 : ℕ)) (rep p.1))
    have hsurj : Function.Surjective φ := by
      intro q
      let y : ℕ := Quotient.out q
      let q0 : MulAction.orbitRel.Quotient (Subgroup.zpowers g) ℕ :=
        Quotient.mk (MulAction.orbitRel (Subgroup.zpowers g) ℕ) y
      have hrel : (MulAction.orbitRel (Subgroup.zpowers g) ℕ) y (rep q0) :=
        Quotient.exact (Quotient.out_eq q0).symm
      rcases hrel with ⟨⟨u, hu⟩, hux⟩
      rcases Subgroup.mem_zpowers_iff.mp hu with ⟨m, rfl⟩
      have hy : y = (g ^ m) (rep q0) := hux.symm
      let r : ℕ := (m % (d : ℤ)).toNat
      have hr_lt : r < d := by
        have h0 : 0 ≤ m % (d : ℤ) := Int.emod_nonneg m (by omega)
        have h1 : m % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos m (by omega)
        omega
      let qz : ℤ := m / (d : ℤ)
      have hdiv : m = (d : ℤ) * qz + (r : ℤ) := by
        have h0 : 0 ≤ m % (d : ℤ) := Int.emod_nonneg m (by omega)
        have h1 : (r : ℤ) = m % (d : ℤ) := Int.toNat_of_nonneg h0
        rw [h1]
        exact (Int.mul_ediv_add_emod m (d : ℤ)).symm
      refine ⟨(q0, ⟨r, hr_lt⟩), ?_⟩
      change Quotient.mk (MulAction.orbitRel H ℕ) ((g ^ r) (rep q0)) = q
      rw [← Quotient.out_eq q]
      apply Quotient.sound
      change (MulAction.orbitRel H ℕ) ((g ^ r) (rep q0)) y
      refine ⟨⟨(g ^ d) ^ (-qz), Subgroup.zpow_mem H hgdH (-qz)⟩, ?_⟩
      change ((g ^ d) ^ (-qz)) y = (g ^ r) (rep q0)
      rw [hy, ← zpow_natCast g d, ← zpow_mul, ← Equiv.Perm.mul_apply, ← zpow_add,
        hdiv, ← zpow_natCast g r]
      congr 1
      congr 1
      ring
    have _ : Finite (MulAction.orbitRel.Quotient H ℕ) := Finite.of_surjective φ hsurj
    exact @not_finite _ hsparse.1 inferInstance

private lemma isGood_zpowers_g0 : IsGood (Subgroup.zpowers g0) := by
  apply isGood_zpowers_of_finite_orbits g0
  have hsub : Subsingleton (MulAction.orbitRel.Quotient (Subgroup.zpowers g0) ℕ) := by
    refine ⟨fun a b => ?_⟩
    induction a using Quotient.inductionOn with | h x =>
    induction b using Quotient.inductionOn with | h y =>
    apply Quotient.sound
    exact g0_transitive y x
  exact Finite.of_subsingleton

private def isPow4 (n : ℕ) : Bool :=
  decide (4 ≤ n ∧ 4 ^ (Nat.log 4 n) = n)

private lemma isPow4_iff (n : ℕ) : isPow4 n = true ↔ ∃ k : ℕ, n = 4 ^ (k + 1) := by
  unfold isPow4
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨h4, hlog⟩
    have hlpos : 0 < Nat.log 4 n := by
      have : 1 = Nat.log 4 4 := by norm_num
      have hle : Nat.log 4 4 ≤ Nat.log 4 n := Nat.log_mono_right h4
      omega
    refine ⟨Nat.log 4 n - 1, ?_⟩
    have : Nat.log 4 n - 1 + 1 = Nat.log 4 n := by omega
    rw [this, hlog]
  · rintro ⟨k, rfl⟩
    refine ⟨?_, ?_⟩
    · calc 4 = 4 ^ 1 := by norm_num
        _ ≤ 4 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    · rw [Nat.log_pow (by norm_num)]

private lemma isPow4_even {n : ℕ} (h : isPow4 n = true) : n % 2 = 0 := by
  rcases (isPow4_iff n).mp h with ⟨k, rfl⟩
  rw [pow_succ']
  omega

private lemma isPow4_succ_false {n : ℕ} (h : isPow4 n = true) : isPow4 (n + 1) = false := by
  cases h2 : isPow4 (n + 1)
  · rfl
  · exfalso
    have he1 := isPow4_even h
    have he2 := isPow4_even h2
    omega

private def h5Fun (n : ℕ) : ℕ :=
  if isPow4 n then n + 1 else if isPow4 (n - 1) then n - 1 else n

private lemma h5Fun_invol (n : ℕ) : h5Fun (h5Fun n) = n := by
  unfold h5Fun
  cases h1 : isPow4 n
  · cases h2 : isPow4 (n - 1)
    · simp [h1, h2]
    · have hge : 4 ≤ n - 1 := ((decide_eq_true_eq).mp h2).1
      simp only [Bool.false_eq_true, ↓reduceIte, h2]
      omega
  · have h3 := isPow4_succ_false h1
    simp only [↓reduceIte, h3, Bool.false_eq_true, Nat.add_sub_cancel, h1]

private def h5 : Equiv.Perm ℕ where
  toFun := h5Fun
  invFun := h5Fun
  left_inv := h5Fun_invol
  right_inv := h5Fun_invol

private lemma h5_pow4 (k : ℕ) : h5 (4 ^ (k + 1)) = 4 ^ (k + 1) + 1 := by
  have hp : isPow4 (4 ^ (k + 1)) = true := (isPow4_iff _).mpr ⟨k, rfl⟩
  change h5Fun (4 ^ (k + 1)) = 4 ^ (k + 1) + 1
  simp [h5Fun, hp]

private lemma h5_pow4_succ (k : ℕ) : h5 (4 ^ (k + 1) + 1) = 4 ^ (k + 1) := by
  have hp : isPow4 (4 ^ (k + 1)) = true := (isPow4_iff _).mpr ⟨k, rfl⟩
  have hps : isPow4 (4 ^ (k + 1) + 1) = false := isPow4_succ_false hp
  change h5Fun (4 ^ (k + 1) + 1) = 4 ^ (k + 1)
  simp [h5Fun, hps, hp]

private lemma h5_other {n : ℕ} (h1 : isPow4 n = false) (h2 : isPow4 (n - 1) = false) :
    h5 n = n := by
  change h5Fun n = n
  simp [h5Fun, h1, h2]

private lemma h5_supp_density_zero : HasDensityZero {n : ℕ | h5 n ≠ n} := by
  have hsub : {n : ℕ | h5 n ≠ n} ⊆
      Set.range (fun k : ℕ => 4 ^ (k + 1)) ∪ Set.range (fun k : ℕ => 4 ^ (k + 1) + 1) := by
    intro n hn
    cases h1 : isPow4 n
    · cases h2 : isPow4 (n - 1)
      · exact False.elim (hn (h5_other h1 h2))
      · rcases (isPow4_iff (n - 1)).mp h2 with ⟨k, hk⟩
        have hge : 4 ≤ n - 1 := ((decide_eq_true_eq).mp h2).1
        exact Or.inr ⟨k, by dsimp only; omega⟩
    · rcases (isPow4_iff n).mp h1 with ⟨k, hk⟩
      exact Or.inl ⟨k, hk.symm⟩
  refine hasDensityZero_mono hsub (hasDensityZero_union ?_ ?_)
  · exact hasDensityZero_of_sparse_seq sq_lt_four_pow_succ
  · exact hasDensityZero_of_sparse_seq fun k => (sq_lt_four_pow_succ k).trans (Nat.lt_succ_self _)

private def f5 : Equiv.Perm ℕ := h5 * g0

private def B5 : Set ℕ := Set.range (fun k : ℕ => 4 ^ (k + 1) + 1)

private lemma f5_fix_B5 (k : ℕ) : f5 (4 ^ (k + 1) + 1) = 4 ^ (k + 1) + 1 := by
  change h5 (g0 (4 ^ (k + 1) + 1)) = 4 ^ (k + 1) + 1
  have hev : 4 ^ (k + 1) = 2 * (2 * 4 ^ k) := by ring
  rw [hev, g0_pair, ← hev, h5_pow4]

private lemma f5_step_off_B5 {x : ℕ} (hx : x ∉ B5) :
    (g0 x ∉ B5 ∧ f5 x = g0 x ∧ zEquiv (f5 x) = zEquiv x - 1) ∨
    (∃ k : ℕ, g0 x = 4 ^ (k + 1) + 1 ∧ f5 x = 4 ^ (k + 1) ∧
      zEquiv (f5 x) = zEquiv x - 2 ∧ f5 x ∉ B5) := by
  have hg0_not_pow4 : isPow4 (g0 x) = false := by
    cases h : isPow4 (g0 x)
    · rfl
    · exfalso
      rcases (isPow4_iff (g0 x)).mp h with ⟨k, hk⟩
      have hev : 4 ^ (k + 1) = 2 * (2 * 4 ^ k) := by ring
      have hgx : g0 x = g0 (4 ^ (k + 1) + 1) := by
        rw [hk, hev, g0_pair]
      have hx' : x = 4 ^ (k + 1) + 1 := g0.injective hgx
      exact hx ⟨k, hx'.symm⟩
  by_cases hgB : g0 x ∈ B5
  · rcases hgB with ⟨k, hk⟩
    dsimp only at hk
    right
    refine ⟨k, hk.symm, ?_, ?_, ?_⟩
    · change h5 (g0 x) = 4 ^ (k + 1)
      rw [← hk, h5_pow4_succ]
    · change zEquiv (h5 (g0 x)) = zEquiv x - 2
      rw [← hk, h5_pow4_succ]
      have hev : 4 ^ (k + 1) = 2 * (2 * 4 ^ k) := by ring
      have h1 : zEquiv (4 ^ (k + 1) + 1) = zEquiv (4 ^ (k + 1)) + 1 := by
        rw [hev, zEquiv_pair, ← hev]
      have h2 : zEquiv (g0 x) = zEquiv x - 1 := zEquiv_g0 x
      rw [← hk] at h2
      omega
    · rintro ⟨j, hj⟩
      change 4 ^ (j + 1) + 1 = h5 (g0 x) at hj
      rw [← hk, h5_pow4_succ] at hj
      have h1 : (4 ^ (j + 1) + 1) % 2 = 1 := by rw [pow_succ']; omega
      have h2 : (4 ^ (k + 1)) % 2 = 0 := by rw [pow_succ']; omega
      omega
  · left
    have hpred : isPow4 (g0 x - 1) = false := by
      cases h : isPow4 (g0 x - 1)
      · rfl
      · exfalso
        rcases (isPow4_iff (g0 x - 1)).mp h with ⟨k, hk⟩
        have hge : 4 ≤ g0 x - 1 := ((decide_eq_true_eq).mp h).1
        exact hgB ⟨k, by dsimp only; omega⟩
    have hf : f5 x = g0 x := h5_other hg0_not_pow4 hpred
    exact ⟨hgB, hf, by rw [hf, zEquiv_g0]⟩

private lemma f5_same_orbit_off_B5_le :
    ∀ (d : ℕ) (x y : ℕ), x ∉ B5 → y ∉ B5 →
      zEquiv y ≤ zEquiv x → (zEquiv x - zEquiv y).toNat = d →
      y ∈ MulAction.orbit (Subgroup.zpowers f5) x := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro x y hx hy hle hd
    by_cases heq : zEquiv x = zEquiv y
    · have hxy : x = y := zEquiv.injective heq
      subst hxy
      exact MulAction.mem_orbit_self x
    · have hlt : zEquiv y < zEquiv x := lt_of_le_of_ne hle (Ne.symm heq)
      rcases f5_step_off_B5 hx with ⟨hgB, hfx, hzfx⟩ | ⟨k, hgx, hfx, hzfx, hfxB⟩
      · have hle' : zEquiv y ≤ zEquiv (f5 x) := by omega
        have hd' : (zEquiv (f5 x) - zEquiv y).toNat < d := by omega
        have horb := ih _ hd' (f5 x) y (hfx ▸ hgB) hy hle' rfl
        rcases horb with ⟨⟨u, hu⟩, hux⟩
        refine ⟨⟨u * f5, mul_mem hu (Subgroup.mem_zpowers f5)⟩, ?_⟩
        exact hux
      · have hne_mid : zEquiv y ≠ zEquiv x - 1 := by
          intro hmid
          have : zEquiv y = zEquiv (g0 x) := by rw [zEquiv_g0, hmid]
          have hyg : y = g0 x := zEquiv.injective this
          exact hy (hyg ▸ ⟨k, hgx.symm⟩)
        have hle' : zEquiv y ≤ zEquiv (f5 x) := by omega
        have hd' : (zEquiv (f5 x) - zEquiv y).toNat < d := by omega
        have horb := ih _ hd' (f5 x) y hfxB hy hle' rfl
        rcases horb with ⟨⟨u, hu⟩, hux⟩
        refine ⟨⟨u * f5, mul_mem hu (Subgroup.mem_zpowers f5)⟩, ?_⟩
        exact hux

private lemma f5_same_orbit_off_B5 {x y : ℕ} (hx : x ∉ B5) (hy : y ∉ B5) :
    y ∈ MulAction.orbit (Subgroup.zpowers f5) x := by
  by_cases hle : zEquiv y ≤ zEquiv x
  · exact f5_same_orbit_off_B5_le _ x y hx hy hle rfl
  · have horb := f5_same_orbit_off_B5_le _ y x hy hx (by omega) rfl
    exact MulAction.mem_orbit_symm.mp horb

private lemma zpow_fix_of_fix {f : Equiv.Perm ℕ} {x : ℕ} (hf : f x = x) (r : ℤ) :
    (f ^ r) x = x := by
  have hinv : f⁻¹ x = x := by
    have := congrArg (fun y => f⁻¹ y) hf
    simpa [perm_inv_apply] using this.symm
  have hnat : ∀ n : ℕ, (f ^ n) x = x := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hf]
  cases r with
  | ofNat n => simpa using hnat n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow]
    have hni : ∀ s : ℕ, (f⁻¹ ^ s) x = x := by
      intro s
      induction s with
      | zero => rfl
      | succ s ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hinv]
    exact hni (n + 1)

private lemma hasSparseOrbitReps_f5 : HasSparseOrbitReps (Subgroup.zpowers f5) := by
  refine ⟨?_, ?_⟩
  · have hinj : Function.Injective
        (fun k : ℕ => Quotient.mk (MulAction.orbitRel (Subgroup.zpowers f5) ℕ)
          (4 ^ (k + 1) + 1)) := by
      intro k₁ k₂ hq
      have hrel := Quotient.exact hq
      rcases hrel with ⟨⟨u, hu⟩, hux⟩
      rcases Subgroup.mem_zpowers_iff.mp hu with ⟨m, rfl⟩
      have heq : (4 ^ (k₂ + 1) + 1 : ℕ) = 4 ^ (k₁ + 1) + 1 := by
        have hux' : (f5 ^ m) (4 ^ (k₂ + 1) + 1) = 4 ^ (k₁ + 1) + 1 := hux
        rw [zpow_fix_of_fix (f5_fix_B5 k₂) m] at hux'
        exact hux'
      have hpow : 4 ^ (k₂ + 1) = 4 ^ (k₁ + 1) := by omega
      have := Nat.pow_right_injective (by norm_num : 2 ≤ 4) hpow
      omega
    exact Infinite.of_injective _ hinj
  · have hsub : smallestOrbitReps (Subgroup.zpowers f5) ⊆ ({0} : Set ℕ) ∪ B5 := by
      intro x hx
      by_cases hxB : x ∈ B5
      · exact Or.inr hxB
      · left
        have h0B : (0 : ℕ) ∉ B5 := by
          rintro ⟨k, hk⟩
          dsimp only at hk
          omega
        rcases f5_same_orbit_off_B5 hxB h0B with ⟨⟨u, hu⟩, hux⟩
        have hle : x ≤ u x := hx u hu
        have hux' : u x = 0 := hux
        rw [hux'] at hle
        exact Nat.eq_zero_of_le_zero hle
    refine hasDensityZero_mono hsub
      (hasDensityZero_union (hasDensityZero_of_finite (Set.finite_singleton 0)) ?_)
    exact hasDensityZero_of_sparse_seq fun k => (sq_lt_four_pow_succ k).trans (Nat.lt_succ_self _)

end SingleCycleAndH5

section Part1

private lemma part1 :
    ¬ IsGood ⊤ ∧
      ∀ G : Subgroup (Equiv.Perm ℕ), IsGood G → ∃ M, G ≤ M ∧ IsMaximalGood M := by
  refine ⟨?_, ?_⟩
  · intro htop
    exact htop (Subgroup.zpowers f5) le_top ⟨{f5}, by simp [Subgroup.zpowers_eq_closure]⟩
      hasSparseOrbitReps_f5
  · intro G hG
    have hzorn := zorn_le_nonempty₀ {K : Subgroup (Equiv.Perm ℕ) | IsGood K}
      (fun c hc hchain y hy => by
        refine ⟨sSup c, ?_, fun z hz => le_sSup hz⟩
        intro H hH hHfg hsparse
        rcases hHfg with ⟨S, hS⟩
        have hunion_mem : ∀ x ∈ sSup c, ∃ K ∈ c, x ∈ K := by
          let U : Subgroup (Equiv.Perm ℕ) :=
            { carrier := ⋃ K ∈ c, (K : Set (Equiv.Perm ℕ))
              one_mem' := Set.mem_biUnion hy (one_mem y)
              mul_mem' := fun {a b} ha hb => by
                rcases Set.mem_iUnion₂.mp ha with ⟨K₁, hK₁, ha₁⟩
                rcases Set.mem_iUnion₂.mp hb with ⟨K₂, hK₂, hb₂⟩
                rcases hchain.total hK₁ hK₂ with hle | hle
                · exact Set.mem_biUnion hK₂ (mul_mem (hle ha₁) hb₂)
                · exact Set.mem_biUnion hK₁ (mul_mem ha₁ (hle hb₂))
              inv_mem' := fun {a} ha => by
                rcases Set.mem_iUnion₂.mp ha with ⟨K₁, hK₁, ha₁⟩
                exact Set.mem_biUnion hK₁ (inv_mem ha₁) }
          have hleU : sSup c ≤ U := sSup_le fun K hK x hx => Set.mem_biUnion hK hx
          intro x hx
          simpa using Set.mem_iUnion₂.mp (hleU hx)
        have hfin_ub : ∀ T : Finset (Equiv.Perm ℕ), (∀ x ∈ T, x ∈ sSup c) →
            ∃ K ∈ c, ∀ x ∈ T, x ∈ K := by
          intro T
          induction T using Finset.induction_on with
          | empty => intro _; exact ⟨y, hy, fun _ h => absurd h (Finset.notMem_empty _)⟩
          | insert a T _ ih =>
            intro hT
            rcases ih (fun x hx => hT x (Finset.mem_insert_of_mem hx)) with ⟨K₁, hK₁, hTK₁⟩
            rcases hunion_mem a (hT a (Finset.mem_insert_self a T)) with ⟨K₂, hK₂, haK₂⟩
            rcases hchain.total hK₁ hK₂ with hle | hle
            · refine ⟨K₂, hK₂, fun x hx => ?_⟩
              rcases Finset.mem_insert.mp hx with rfl | hxT
              · exact haK₂
              · exact hle (hTK₁ x hxT)
            · refine ⟨K₁, hK₁, fun x hx => ?_⟩
              rcases Finset.mem_insert.mp hx with rfl | hxT
              · exact hle haK₂
              · exact hTK₁ x hxT
        rcases hfin_ub S (fun x hx => hH (hS ▸ Subgroup.subset_closure hx)) with ⟨K, hKc, hSK⟩
        have hHK : H ≤ K := by
          rw [← hS, Subgroup.closure_le]
          exact hSK
        exact hc hKc H hHK ⟨S, hS⟩ hsparse)
      G hG
    rcases hzorn with ⟨M, hGM, hmax⟩
    exact ⟨M, hGM, hmax⟩

end Part1

section Part2

private def finSymSub : Subgroup (Equiv.Perm ℕ) where
  carrier := {g : Equiv.Perm ℕ | {n : ℕ | g n ≠ n}.Finite}
  one_mem' := by simp
  mul_mem' := fun {a b} ha hb => by
    refine (ha.union hb).subset fun n hn => ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    apply hn
    show a (b n) = n
    rw [h.2, h.1]
  inv_mem' := fun {a} ha => by
    refine ha.subset fun n hn => ?_
    intro h
    apply hn
    exact a.injective (by rw [perm_apply_inv, h])

private lemma mem_finSym_iff (g : Equiv.Perm ℕ) :
    g ∈ finSym ↔ {n : ℕ | g n ≠ n}.Finite := by
  have heq : finSym = finSymSub := Subgroup.closure_eq finSymSub
  rw [heq]
  rfl

private lemma finSym_conj_mem {σ : Equiv.Perm ℕ} (hσ : σ ∈ finSym) (g : Equiv.Perm ℕ) :
    g * σ * g⁻¹ ∈ finSym := by
  rw [mem_finSym_iff] at hσ ⊢
  refine (hσ.image g).subset fun n hn => ?_
  refine ⟨g⁻¹ n, ?_, perm_apply_inv g n⟩
  intro h
  apply hn
  change g (σ (g⁻¹ n)) = n
  rw [h, perm_apply_inv]

private lemma mem_sup_finSym {G : Subgroup (Equiv.Perm ℕ)} {x : Equiv.Perm ℕ}
    (hx : x ∈ G ⊔ finSym) : ∃ g ∈ G, ∃ σ ∈ finSym, x = g * σ := by
  let P : Subgroup (Equiv.Perm ℕ) :=
    { carrier := {y : Equiv.Perm ℕ | ∃ g ∈ G, ∃ σ ∈ finSym, y = g * σ}
      one_mem' := ⟨1, one_mem G, 1, one_mem finSym, (mul_one 1).symm⟩
      mul_mem' := by
        rintro _ _ ⟨g₁, hg₁, σ₁, hσ₁, rfl⟩ ⟨g₂, hg₂, σ₂, hσ₂, rfl⟩
        refine ⟨g₁ * g₂, mul_mem hg₁ hg₂, (g₂⁻¹ * σ₁ * g₂) * σ₂,
          mul_mem (by simpa [inv_inv] using finSym_conj_mem hσ₁ g₂⁻¹) hσ₂, ?_⟩
        group
      inv_mem' := by
        rintro _ ⟨g, hg, σ, hσ, rfl⟩
        refine ⟨g⁻¹, inv_mem hg, g * σ⁻¹ * g⁻¹, finSym_conj_mem (inv_mem hσ) g, ?_⟩
        group }
  have hle : G ⊔ finSym ≤ P := by
    refine sup_le ?_ ?_
    · intro g hg
      exact ⟨g, hg, 1, one_mem finSym, (mul_one g).symm⟩
    · intro σ hσ
      exact ⟨1, one_mem G, σ, hσ, (one_mul σ).symm⟩
  exact hle hx

private lemma orbit_eq_of_disjoint_support {S : Finset (Equiv.Perm ℕ)}
    {gMap σMap : Equiv.Perm ℕ → Equiv.Perm ℕ}
    (hfac : ∀ s ∈ S, s = gMap s * σMap s)
    {F : Set ℕ} (hF : ∀ s ∈ S, ∀ n, σMap s n ≠ n → n ∈ F)
    {H H0 : Subgroup (Equiv.Perm ℕ)}
    (hH : H = Subgroup.closure (S : Set (Equiv.Perm ℕ)))
    (hH0 : H0 = Subgroup.closure (gMap '' (S : Set (Equiv.Perm ℕ)))) (x : ℕ) :
    (Disjoint (MulAction.orbit H x) F → MulAction.orbit H x = MulAction.orbit H0 x) ∧
    (Disjoint (MulAction.orbit H0 x) F → MulAction.orbit H0 x = MulAction.orbit H x) := by
  have hfix : ∀ s ∈ S, ∀ n, n ∉ F → σMap s n = n := fun s hs n hn =>
    by_contra fun h => hn (hF s hs n h)
  have hfix_inv : ∀ s ∈ S, ∀ n, n ∉ F → (σMap s)⁻¹ n = n := fun s hs n hn => by
    have := hfix s hs n hn
    exact (σMap s).injective (by rw [perm_apply_inv, this])
  have hH_inv_H0 : ∀ {O : Set ℕ}, Disjoint O F →
      (∀ u ∈ H, ∀ y ∈ O, u y ∈ O) → ∀ u ∈ H0, (∀ y ∈ O, u y ∈ O) ∧ (∀ y ∈ O, u⁻¹ y ∈ O) := by
    intro O hdisj hO u hu
    rw [hH0] at hu
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨s, hs, rfl⟩
      have hsH : s ∈ H := hH ▸ Subgroup.subset_closure hs
      refine ⟨fun y hy => ?_, fun y hy => ?_⟩
      · have hyF : y ∉ F := Set.disjoint_left.mp hdisj hy
        have hgy : gMap s y = s y := by
          conv_rhs => rw [hfac s hs]
          rw [Equiv.Perm.mul_apply, hfix s hs y hyF]
        rw [hgy]; exact hO s hsH y hy
      · have hsy : s⁻¹ y ∈ O := hO s⁻¹ (inv_mem hsH) y hy
        have hsyF : s⁻¹ y ∉ F := Set.disjoint_left.mp hdisj hsy
        have hgsy : gMap s (s⁻¹ y) = y := by
          calc gMap s (s⁻¹ y) = gMap s (σMap s (s⁻¹ y)) := by rw [hfix s hs _ hsyF]
            _ = s (s⁻¹ y) := by rw [← Equiv.Perm.mul_apply, ← hfac s hs]
            _ = y := perm_apply_inv s y
        have hinv : (gMap s)⁻¹ y = s⁻¹ y := (gMap s).injective (by
          rw [perm_apply_inv, hgsy])
        rw [hinv]; exact hsy
    · exact ⟨fun y hy => hy, fun y hy => hy⟩
    · intro a b _ _ iha ihb
      refine ⟨fun y hy => iha.1 _ (ihb.1 y hy), fun y hy => ?_⟩
      rw [mul_inv_rev, Equiv.Perm.mul_apply]
      exact ihb.2 _ (iha.2 y hy)
    · intro a _ iha
      exact ⟨iha.2, fun y hy => by simpa using iha.1 y hy⟩
  have hH0_inv_H : ∀ {O : Set ℕ}, Disjoint O F →
      (∀ u ∈ H0, ∀ y ∈ O, u y ∈ O) → ∀ u ∈ H, (∀ y ∈ O, u y ∈ O) ∧ (∀ y ∈ O, u⁻¹ y ∈ O) := by
    intro O hdisj hO u hu
    rw [hH] at hu
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hu
    · intro s hs
      have hgsH0 : gMap s ∈ H0 := hH0 ▸ Subgroup.subset_closure ⟨s, hs, rfl⟩
      refine ⟨fun y hy => ?_, fun y hy => ?_⟩
      · have hyF : y ∉ F := Set.disjoint_left.mp hdisj hy
        have hsy : s y = gMap s y := by
          conv_lhs => rw [hfac s hs]
          rw [Equiv.Perm.mul_apply, hfix s hs y hyF]
        rw [hsy]; exact hO (gMap s) hgsH0 y hy
      · have hgy : (gMap s)⁻¹ y ∈ O := hO (gMap s)⁻¹ (inv_mem hgsH0) y hy
        have hgyF : (gMap s)⁻¹ y ∉ F := Set.disjoint_left.mp hdisj hgy
        have hsinv : s⁻¹ y = (gMap s)⁻¹ y := by
          conv_lhs => rw [hfac s hs]
          rw [mul_inv_rev, Equiv.Perm.mul_apply, hfix_inv s hs _ hgyF]
        rw [hsinv]; exact hgy
    · exact ⟨fun y hy => hy, fun y hy => hy⟩
    · intro a b _ _ iha ihb
      refine ⟨fun y hy => iha.1 _ (ihb.1 y hy), fun y hy => ?_⟩
      rw [mul_inv_rev, Equiv.Perm.mul_apply]
      exact ihb.2 _ (iha.2 y hy)
    · intro a _ iha
      exact ⟨iha.2, fun y hy => by simpa using iha.1 y hy⟩
  have horb_inv : ∀ (K : Subgroup (Equiv.Perm ℕ)) (z : ℕ),
      ∀ u ∈ K, ∀ y ∈ MulAction.orbit K z, u y ∈ MulAction.orbit K z := by
    rintro K z u hu y ⟨⟨v, hv⟩, rfl⟩
    exact ⟨⟨u * v, mul_mem hu hv⟩, rfl⟩
  constructor
  · intro hdisj
    have hsub1 : MulAction.orbit H0 x ⊆ MulAction.orbit H x := by
      rintro _ ⟨⟨u, hu⟩, rfl⟩
      exact (hH_inv_H0 hdisj (horb_inv H x) u hu).1 x (MulAction.mem_orbit_self x)
    have hdisj0 : Disjoint (MulAction.orbit H0 x) F := hdisj.mono_left hsub1
    have hsub2 : MulAction.orbit H x ⊆ MulAction.orbit H0 x := by
      rintro _ ⟨⟨u, hu⟩, rfl⟩
      exact (hH0_inv_H hdisj0 (horb_inv H0 x) u hu).1 x (MulAction.mem_orbit_self x)
    exact Set.Subset.antisymm hsub2 hsub1
  · intro hdisj0
    have hsub1 : MulAction.orbit H x ⊆ MulAction.orbit H0 x := by
      rintro _ ⟨⟨u, hu⟩, rfl⟩
      exact (hH0_inv_H hdisj0 (horb_inv H0 x) u hu).1 x (MulAction.mem_orbit_self x)
    have hdisj : Disjoint (MulAction.orbit H x) F := hdisj0.mono_left hsub1
    have hsub2 : MulAction.orbit H0 x ⊆ MulAction.orbit H x := by
      rintro _ ⟨⟨u, hu⟩, rfl⟩
      exact (hH_inv_H0 hdisj (horb_inv H x) u hu).1 x (MulAction.mem_orbit_self x)
    exact Set.Subset.antisymm hsub2 hsub1

private lemma isGood_sup_finSym {G : Subgroup (Equiv.Perm ℕ)} (hG : IsGood G) :
    IsGood (G ⊔ finSym) := by
  intro H hH hHfg hsparse
  rcases hHfg with ⟨S, hS⟩
  have hSmem : ∀ s ∈ S, ∃ g ∈ G, ∃ σ ∈ finSym, s = g * σ := fun s hs =>
    mem_sup_finSym (hH (hS ▸ Subgroup.subset_closure hs))
  let gMap : Equiv.Perm ℕ → Equiv.Perm ℕ := fun s =>
    if hs : s ∈ S then (hSmem s hs).choose else 1
  let σMap : Equiv.Perm ℕ → Equiv.Perm ℕ := fun s =>
    if hs : s ∈ S then (hSmem s hs).choose_spec.2.choose else 1
  have hgG : ∀ s ∈ S, gMap s ∈ G := fun s hs => by
    simp only [gMap, hs, ↓reduceDIte]; exact (hSmem s hs).choose_spec.1
  have hσfin : ∀ s ∈ S, σMap s ∈ finSym := fun s hs => by
    simp only [σMap, hs, ↓reduceDIte]; exact (hSmem s hs).choose_spec.2.choose_spec.1
  have hfac : ∀ s ∈ S, s = gMap s * σMap s := fun s hs => by
    simp only [gMap, σMap, hs, ↓reduceDIte]; exact (hSmem s hs).choose_spec.2.choose_spec.2
  let H0 : Subgroup (Equiv.Perm ℕ) := Subgroup.closure (gMap '' (S : Set (Equiv.Perm ℕ)))
  have hH0G : H0 ≤ G := by
    rw [Subgroup.closure_le]
    rintro _ ⟨s, hs, rfl⟩
    exact hgG s hs
  have hH0fg : H0.FG := ⟨S.image gMap, by simp [H0]⟩
  have hnot : ¬ HasSparseOrbitReps H0 := hG H0 hH0G hH0fg
  let F : Set ℕ := ⋃ s ∈ (S : Set (Equiv.Perm ℕ)), {n : ℕ | σMap s n ≠ n}
  have hFfin : F.Finite :=
    S.finite_toSet.biUnion fun s hs => (mem_finSym_iff (σMap s)).mp (hσfin s hs)
  have hF : ∀ s ∈ S, ∀ n, σMap s n ≠ n → n ∈ F := fun s hs n hn =>
    Set.mem_biUnion hs hn
  have hH0_inf : Infinite (MulAction.orbitRel.Quotient H0 ℕ) := by
    by_contra hnotinf
    have hfin0 : Finite (MulAction.orbitRel.Quotient H0 ℕ) := not_infinite_iff_finite.mp hnotinf
    -- Split H-orbits into those meeting F (finite) and those disjoint from F
    let hitF : Set (MulAction.orbitRel.Quotient H ℕ) :=
      {q | ¬ Disjoint (MulAction.orbit H (Quotient.out q)) F}
    have hhit_fin : hitF.Finite := by
      let qMap : F → MulAction.orbitRel.Quotient H ℕ :=
        fun y => Quotient.mk (MulAction.orbitRel H ℕ) y.1
      have _ : Finite F := hFfin.to_subtype
      refine (Set.finite_range qMap).subset fun q hq => ?_
      have hne : (MulAction.orbit H (Quotient.out q) ∩ F).Nonempty :=
        Set.not_disjoint_iff.mp hq
      rcases hne with ⟨y, hyO, hyF⟩
      refine ⟨⟨y, hyF⟩, ?_⟩
      change Quotient.mk (MulAction.orbitRel H ℕ) y = q
      rw [← Quotient.out_eq q]
      apply Quotient.sound
      exact hyO
    let missF : Set (MulAction.orbitRel.Quotient H ℕ) := hitFᶜ
    have hmiss_fin : missF.Finite := by
      let f0 : missF → MulAction.orbitRel.Quotient H0 ℕ :=
        fun q => Quotient.mk (MulAction.orbitRel H0 ℕ) (Quotient.out q.1)
      have hinj : Function.Injective f0 := by
        rintro ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ heq
        have hdisj₁ : Disjoint (MulAction.orbit H (Quotient.out q₁)) F := not_not.mp hq₁
        have hrel0 : (MulAction.orbitRel H0 ℕ) (Quotient.out q₁) (Quotient.out q₂) :=
          Quotient.exact heq
        have hmem0 : Quotient.out q₁ ∈ MulAction.orbit H0 (Quotient.out q₂) := hrel0
        have hmem0' : Quotient.out q₂ ∈ MulAction.orbit H0 (Quotient.out q₁) :=
          MulAction.mem_orbit_symm.mp hmem0
        have horb_eq : MulAction.orbit H (Quotient.out q₁) = MulAction.orbit H0 (Quotient.out q₁) :=
          (orbit_eq_of_disjoint_support hfac hF hS.symm rfl (Quotient.out q₁)).1 hdisj₁
        have hmemH : Quotient.out q₂ ∈ MulAction.orbit H (Quotient.out q₁) :=
          horb_eq ▸ hmem0'
        apply Subtype.ext
        change q₁ = q₂
        rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
        exact Quotient.sound (MulAction.mem_orbit_symm.mp hmemH)
      have _ : Finite missF := Finite.of_injective f0 hinj
      exact Set.toFinite missF
    have huniv_fin : (Set.univ : Set (MulAction.orbitRel.Quotient H ℕ)).Finite := by
      have : (Set.univ : Set (MulAction.orbitRel.Quotient H ℕ)) = hitF ∪ missF :=
        (Set.union_compl_self hitF).symm
      rw [this]
      exact hhit_fin.union hmiss_fin
    have _ : Finite (MulAction.orbitRel.Quotient H ℕ) := Set.finite_univ_iff.mp huniv_fin
    exact @not_finite _ hsparse.1 inferInstance
  -- Now show smallestOrbitReps H0 \ smallestOrbitReps H is finite, contradicting ¬ HasDensityZero
  have hdiff_fin : (smallestOrbitReps H0 \ smallestOrbitReps H).Finite := by
    let bad : Set ℕ := smallestOrbitReps H0 \ smallestOrbitReps H
    have hhit : ∀ x ∈ bad, ∃ y ∈ F, y ∈ MulAction.orbit H0 x := by
      intro x hx
      by_contra hno
      push Not at hno
      have hdisj0 : Disjoint (MulAction.orbit H0 x) F :=
        Set.disjoint_left.mpr fun y hyO hyF => hno y hyF hyO
      have horb_eq : MulAction.orbit H0 x = MulAction.orbit H x :=
        (orbit_eq_of_disjoint_support hfac hF hS.symm rfl x).2 hdisj0
      apply hx.2
      intro u hu
      have hmem : u x ∈ MulAction.orbit H0 x := horb_eq ▸ ⟨⟨u, hu⟩, rfl⟩
      rcases hmem with ⟨⟨v, hv⟩, hvx⟩
      have hvx' : v x = u x := hvx
      rw [← hvx']
      exact hx.1 v hv
    let toF : bad → F := fun x => ⟨(hhit x.1 x.2).choose, (hhit x.1 x.2).choose_spec.1⟩
    have hinj : Function.Injective toF := by
      rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ heq
      have hy : (toF ⟨x₁, hx₁⟩).1 = (toF ⟨x₂, hx₂⟩).1 := congrArg Subtype.val heq
      have h1 : (toF ⟨x₁, hx₁⟩).1 ∈ MulAction.orbit H0 x₁ := (hhit x₁ hx₁).choose_spec.2
      have h2 : (toF ⟨x₁, hx₁⟩).1 ∈ MulAction.orbit H0 x₂ := hy ▸ (hhit x₂ hx₂).choose_spec.2
      have h12 : x₂ ∈ MulAction.orbit H0 x₁ :=
        mem_orbit_trans (MulAction.mem_orbit_symm.mp h2) h1
      rcases h12 with ⟨⟨u, hu⟩, hux⟩
      have hle1 : x₁ ≤ x₂ := by
        have hux' : u x₁ = x₂ := hux
        rw [← hux']; exact hx₁.1 u hu
      have h21 : x₁ ∈ MulAction.orbit H0 x₂ := MulAction.mem_orbit_symm.mp ⟨⟨u, hu⟩, hux⟩
      rcases h21 with ⟨⟨v, hv⟩, hvx⟩
      have hle2 : x₂ ≤ x₁ := by
        have hvx' : v x₂ = x₁ := hvx
        rw [← hvx']; exact hx₂.1 v hv
      exact Subtype.ext (le_antisymm hle1 hle2)
    have _ : Finite F := hFfin.to_subtype
    have _ : Finite bad := Finite.of_injective toF hinj
    exact Set.toFinite bad
  have hsub : smallestOrbitReps H0 ⊆
      smallestOrbitReps H ∪ (smallestOrbitReps H0 \ smallestOrbitReps H) := fun x hx => by
    by_cases h : x ∈ smallestOrbitReps H
    · exact Or.inl h
    · exact Or.inr ⟨hx, h⟩
  have hdens0 : HasDensityZero (smallestOrbitReps H0) :=
    hasDensityZero_mono hsub (hasDensityZero_union hsparse.2 (hasDensityZero_of_finite hdiff_fin))
  exact hnot ⟨hH0_inf, hdens0⟩

private lemma part2 :
    (∀ g : Equiv.Perm ℕ, g ∈ finSym ↔ {n : ℕ | g n ≠ n}.Finite) ∧
    (∀ G : Subgroup (Equiv.Perm ℕ), IsGood G → IsGood (G ⊔ finSym)) ∧
    (∀ M : Subgroup (Equiv.Perm ℕ), IsMaximalGood M → finSym ≤ M) := by
  refine ⟨mem_finSym_iff, fun _ hG => isGood_sup_finSym hG, fun M hM => ?_⟩
  have hsup : IsGood (M ⊔ finSym) := isGood_sup_finSym hM.1
  have hle : M ⊔ finSym ≤ M := hM.2 hsup le_sup_left
  exact le_sup_right.trans hle

end Part2

section Part3

private def ultrafilterGroupSub (U : Ultrafilter ℕ) : Subgroup (Equiv.Perm ℕ) where
  carrier := {g : Equiv.Perm ℕ | {n : ℕ | g n = n} ∈ U}
  one_mem' := by
    change {n : ℕ | (1 : Equiv.Perm ℕ) n = n} ∈ U
    have h : {n : ℕ | (1 : Equiv.Perm ℕ) n = n} = Set.univ := by ext; simp
    rw [h]
    exact Filter.univ_mem
  mul_mem' := fun {a b} ha hb => by
    refine Filter.mem_of_superset (Filter.inter_mem ha hb) fun n hn => ?_
    change a (b n) = n
    rw [hn.2, hn.1]
  inv_mem' := fun {a} ha => by
    refine Filter.mem_of_superset ha fun n hn => ?_
    exact a.injective (by rw [perm_apply_inv, hn])

private lemma mem_ultrafilterGroup_iff (U : Ultrafilter ℕ) (g : Equiv.Perm ℕ) :
    g ∈ ultrafilterGroup U ↔ {n : ℕ | g n = n} ∈ U := by
  have heq : ultrafilterGroup U = ultrafilterGroupSub U :=
    Subgroup.closure_eq (ultrafilterGroupSub U)
  rw [heq]
  rfl

private lemma isGood_ultrafilterGroup (U : Ultrafilter ℕ) (hU : AvoidsDensityZero U) :
    IsGood (ultrafilterGroup U) := by
  intro H hH hHfg hsparse
  rcases hHfg with ⟨S, hS⟩
  let A : Set ℕ := ⋂ s ∈ (S : Set (Equiv.Perm ℕ)), {n : ℕ | s n = n}
  have hAU : A ∈ U := by
    have hind : ∀ T : Finset (Equiv.Perm ℕ), (∀ s ∈ T, {n : ℕ | s n = n} ∈ U) →
        (⋂ s ∈ (T : Set (Equiv.Perm ℕ)), {n : ℕ | s n = n}) ∈ U := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        intro _
        rw [Finset.coe_empty, Set.biInter_empty]
        exact Filter.univ_mem
      | insert a T _ ih =>
        intro hT
        rw [Finset.coe_insert, Set.biInter_insert]
        exact Filter.inter_mem (hT a (Finset.mem_insert_self a T))
          (ih fun s hs => hT s (Finset.mem_insert_of_mem hs))
    exact hind S fun s hs =>
      (mem_ultrafilterGroup_iff U s).mp (hH (hS ▸ Subgroup.subset_closure hs))
  have hAsub : A ⊆ smallestOrbitReps H := by
    intro n hn u hu
    rw [← hS] at hu
    have hfix : u n = n := by
      refine Subgroup.closure_induction ?_ rfl ?_ ?_ hu
      · intro s hs; exact Set.mem_iInter₂.mp hn s hs
      · intro a b _ _ iha ihb; show a (b n) = n; rw [ihb, iha]
      · intro a _ iha; exact a.injective (by rw [perm_apply_inv, iha])
    rw [hfix]
  exact hU A hAU (hasDensityZero_mono hAsub hsparse.2)

/-- 3-partition of `{n | h n ≠ n}` into `h`-independent sets. -/
private lemma supp_three_partition (h : Equiv.Perm ℕ) :
    ∃ C0 C1 C2 : Set ℕ,
      {n : ℕ | h n ≠ n} = C0 ∪ C1 ∪ C2 ∧
      (∀ x ∈ C0, h x ∉ C0) ∧ (∀ x ∈ C1, h x ∉ C1) ∧ (∀ x ∈ C2, h x ∉ C2) := by
  let orbMin : ℕ → ℕ := fun x =>
    Nat.find (⟨x, MulAction.mem_orbit_self x⟩ :
      ∃ m, m ∈ MulAction.orbit (Subgroup.zpowers h) x)
  have horbMin_mem : ∀ x, orbMin x ∈ MulAction.orbit (Subgroup.zpowers h) x :=
    fun x => Nat.find_spec (⟨x, MulAction.mem_orbit_self x⟩ :
      ∃ m, m ∈ MulAction.orbit (Subgroup.zpowers h) x)
  have horbMin_eq : ∀ x, orbMin (h x) = orbMin x := by
    intro x
    have horb_eq : MulAction.orbit (Subgroup.zpowers h) (h x) =
        MulAction.orbit (Subgroup.zpowers h) x :=
      MulAction.orbit_eq_iff.mpr ⟨⟨h, Subgroup.mem_zpowers h⟩, rfl⟩
    apply le_antisymm
    · exact Nat.find_min' _ (horb_eq.symm ▸ horbMin_mem x)
    · exact Nat.find_min' _ (horb_eq ▸ horbMin_mem (h x))
  let color : ℕ → Fin 3 := fun x =>
    let x0 := orbMin x
    if hper : ∃ d : ℕ, 0 < d ∧ (h ^ d) x0 = x0 then
      let d := Nat.find hper
      let r := Nat.find (show ∃ r : ℕ, (h ^ r) x0 = x by
        rcases MulAction.mem_orbit_symm.mp (horbMin_mem x) with ⟨⟨u, hu⟩, hux⟩
        rcases Subgroup.mem_zpowers_iff.mp hu with ⟨k, rfl⟩
        have hdpos : 0 < d := (Nat.find_spec hper).1
        have hhd : (h ^ d) x0 = x0 := (Nat.find_spec hper).2
        let r0 : ℕ := (k % (d : ℤ)).toNat
        have hdiv : k = (d : ℤ) * (k / (d : ℤ)) + (r0 : ℤ) := by
          have h0 : 0 ≤ k % (d : ℤ) := Int.emod_nonneg k (by omega)
          have h1 : (r0 : ℤ) = k % (d : ℤ) := Int.toNat_of_nonneg h0
          rw [h1]; exact (Int.mul_ediv_add_emod k (d : ℤ)).symm
        refine ⟨r0, ?_⟩
        have hux' : (h ^ k) x0 = x := hux
        rw [← hux', hdiv, add_comm, zpow_add, Equiv.Perm.mul_apply, zpow_mul,
          zpow_natCast, zpow_natCast, zpow_fix_of_fix hhd])
      if r = d - 1 then 2 else if r % 2 = 0 then 0 else 1
    else
      let k : ℤ := (show ∃ k : ℤ, (h ^ k) x0 = x by
        rcases MulAction.mem_orbit_symm.mp (horbMin_mem x) with ⟨⟨u, hu⟩, hux⟩
        rcases Subgroup.mem_zpowers_iff.mp hu with ⟨k, rfl⟩
        exact ⟨k, hux⟩).choose
      if k % 2 = 0 then 0 else 1
  have hcol_ne : ∀ x : ℕ, h x ≠ x → color (h x) ≠ color x := by
    intro x hx
    set x0 := orbMin x with hx0
    have hx0' : orbMin (h x) = x0 := horbMin_eq x
    by_cases hper : ∃ d : ℕ, 0 < d ∧ (h ^ d) x0 = x0
    · set d := Nat.find hper with hd_def
      have hdpos : 0 < d := (Nat.find_spec hper).1
      have hhd : (h ^ d) x0 = x0 := (Nat.find_spec hper).2
      have hd2 : 2 ≤ d := by
        by_contra hlt
        have hd1 : d = 1 := by omega
        rw [hd1, pow_one] at hhd
        rcases MulAction.mem_orbit_symm.mp (horbMin_mem x) with ⟨⟨u, hu⟩, hux⟩
        rcases Subgroup.mem_zpowers_iff.mp hu with ⟨k, rfl⟩
        have hux' : (h ^ k) x0 = x := hux
        rw [zpow_fix_of_fix hhd k] at hux'
        exact hx (hux' ▸ hhd)
      have hper_inj : ∀ r₁ r₂ : ℕ, r₁ < d → r₂ < d → (h ^ r₁) x0 = (h ^ r₂) x0 → r₁ = r₂ := by
        intro r₁ r₂ hr₁ hr₂ heq
        by_contra hne
        wlog hlt : r₁ < r₂ generalizing r₁ r₂
        · exact this r₂ r₁ hr₂ hr₁ heq.symm (Ne.symm hne) (by omega)
        have hdiff_pos : 0 < r₂ - r₁ := by omega
        have hdiff_lt : r₂ - r₁ < d := by omega
        have hfix : (h ^ (r₂ - r₁)) x0 = x0 := by
          have := congrArg (h ^ (-(r₁ : ℤ))) heq
          have h1 : (h ^ (-(r₁ : ℤ))) ((h ^ r₁) x0) = x0 := by
            rw [← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero]
            rfl
          have h2 : (h ^ (-(r₁ : ℤ))) ((h ^ r₂) x0) = (h ^ (r₂ - r₁)) x0 := by
            rw [← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add]
            have hsub : -(r₁ : ℤ) + (r₂ : ℤ) = ((r₂ - r₁ : ℕ) : ℤ) := by omega
            rw [hsub, zpow_natCast]
          rw [h1, h2] at this
          exact this.symm
        exact Nat.find_min hper hdiff_lt ⟨hdiff_pos, hfix⟩
      have hex_r : ∀ y, orbMin y = x0 → ∃ r : ℕ, (h ^ r) x0 = y := by
        intro y hy
        rcases MulAction.mem_orbit_symm.mp (hy ▸ horbMin_mem y) with ⟨⟨u, hu⟩, huy⟩
        rcases Subgroup.mem_zpowers_iff.mp hu with ⟨k, rfl⟩
        let r0 : ℕ := (k % (d : ℤ)).toNat
        have hdiv : k = (d : ℤ) * (k / (d : ℤ)) + (r0 : ℤ) := by
          have h0 : 0 ≤ k % (d : ℤ) := Int.emod_nonneg k (by omega)
          have h1 : (r0 : ℤ) = k % (d : ℤ) := Int.toNat_of_nonneg h0
          rw [h1]; exact (Int.mul_ediv_add_emod k (d : ℤ)).symm
        refine ⟨r0, ?_⟩
        have huy' : (h ^ k) x0 = y := huy
        rw [← huy', hdiv, add_comm, zpow_add, Equiv.Perm.mul_apply, zpow_mul,
          zpow_natCast, zpow_natCast, zpow_fix_of_fix hhd]
      let r1 := Nat.find (hex_r x rfl)
      have hr1_eq : (h ^ r1) x0 = x := Nat.find_spec (hex_r x rfl)
      have hr1_lt : r1 < d := by
        by_contra hge
        have hmod_lt : r1 % d < r1 := (Nat.mod_lt r1 hdpos).trans_le (not_lt.mp hge)
        have hmod_eq : (h ^ (r1 % d)) x0 = x := by
          have hdiv : r1 = d * (r1 / d) + r1 % d := (Nat.div_add_mod r1 d).symm
          have h1 : (h ^ r1) x0 = (h ^ (r1 % d)) (((h ^ d) ^ (r1 / d)) x0) := by
            conv_lhs => rw [hdiv, add_comm, pow_add, pow_mul, Equiv.Perm.mul_apply]
          have hfix_pow : ((h ^ d) ^ (r1 / d)) x0 = x0 := by
            rw [← zpow_natCast]
            exact zpow_fix_of_fix hhd (r1 / d : ℕ)
          rw [hfix_pow] at h1
          exact h1.symm.trans hr1_eq
        exact Nat.find_min (hex_r x rfl) hmod_lt hmod_eq
      let r2 := Nat.find (hex_r (h x) hx0')
      have hr2_eq : (h ^ r2) x0 = h x := Nat.find_spec (hex_r (h x) hx0')
      have hr2_lt : r2 < d := by
        by_contra hge
        have hmod_lt : r2 % d < r2 := (Nat.mod_lt r2 hdpos).trans_le (not_lt.mp hge)
        have hmod_eq : (h ^ (r2 % d)) x0 = h x := by
          have hdiv : r2 = d * (r2 / d) + r2 % d := (Nat.div_add_mod r2 d).symm
          have h1 : (h ^ r2) x0 = (h ^ (r2 % d)) (((h ^ d) ^ (r2 / d)) x0) := by
            conv_lhs => rw [hdiv, add_comm, pow_add, pow_mul, Equiv.Perm.mul_apply]
          have hfix_pow : ((h ^ d) ^ (r2 / d)) x0 = x0 := by
            rw [← zpow_natCast]
            exact zpow_fix_of_fix hhd (r2 / d : ℕ)
          rw [hfix_pow] at h1
          exact h1.symm.trans hr2_eq
        exact Nat.find_min (hex_r (h x) hx0') hmod_lt hmod_eq
      have hcol_x : color x = if r1 = d - 1 then 2 else if r1 % 2 = 0 then 0 else 1 := by
        simp only [color, ← hx0, hper, ↓reduceDIte, r1, d]
      have hcol_hx : color (h x) = if r2 = d - 1 then 2 else if r2 % 2 = 0 then 0 else 1 := by
        simp only [color, hx0', hper, ↓reduceDIte, r2, d]
      rw [hcol_hx, hcol_x]
      by_cases hlast : r1 = d - 1
      · have hr2_zero : r2 = 0 := by
          apply hper_inj r2 0 hr2_lt hdpos
          rw [hr2_eq, ← hr1_eq, ← Equiv.Perm.mul_apply, ← pow_succ', show r1 + 1 = d by omega,
            hhd, pow_zero]
          rfl
        rw [hlast, hr2_zero]
        have : (0 : ℕ) ≠ d - 1 := by omega
        simp [this]
      · have hr2_succ : r2 = r1 + 1 := by
          apply hper_inj r2 (r1 + 1) hr2_lt (by omega)
          rw [hr2_eq, ← hr1_eq, pow_succ', Equiv.Perm.mul_apply]
        rw [hr2_succ]
        split_ifs <;> omega
    · have hinf_inj : ∀ k₁ k₂ : ℤ, (h ^ k₁) x0 = (h ^ k₂) x0 → k₁ = k₂ := by
        intro k₁ k₂ heq
        by_contra hne
        have hdiff : k₁ - k₂ ≠ 0 := sub_ne_zero.mpr hne
        have hfix : (h ^ (k₁ - k₂)) x0 = x0 := by
          have := congrArg (h ^ (-k₂)) heq
          rw [← Equiv.Perm.mul_apply, ← zpow_add, ← Equiv.Perm.mul_apply, ← zpow_add,
            neg_add_cancel, zpow_zero, neg_add_eq_sub] at this
          exact this
        let d := (k₁ - k₂).natAbs
        have hdpos : 0 < d := Int.natAbs_pos.mpr hdiff
        have hhd : (h ^ d) x0 = x0 := by
          rcases Int.natAbs_eq (k₁ - k₂) with hpos | hneg
          · rw [← zpow_natCast, ← hpos]; exact hfix
          · have hinv : (h ^ (-(k₁ - k₂))) x0 = x0 := by
              have := congrArg (h ^ (-(k₁ - k₂))) hfix
              simpa [← Equiv.Perm.mul_apply, ← zpow_add] using this.symm
            rw [← zpow_natCast, show (d : ℤ) = -(k₁ - k₂) by omega]
            exact hinv
        exact hper ⟨d, hdpos, hhd⟩
      have hex_k : ∀ y, orbMin y = x0 → ∃ k : ℤ, (h ^ k) x0 = y := by
        intro y hy
        rcases MulAction.mem_orbit_symm.mp (hy ▸ horbMin_mem y) with ⟨⟨u, hu⟩, huy⟩
        rcases Subgroup.mem_zpowers_iff.mp hu with ⟨k, rfl⟩
        exact ⟨k, huy⟩
      let k1 := (hex_k x rfl).choose
      have hk1 : (h ^ k1) x0 = x := (hex_k x rfl).choose_spec
      let k2 := (hex_k (h x) hx0').choose
      have hk2 : (h ^ k2) x0 = h x := (hex_k (h x) hx0').choose_spec
      have hk2_eq : k2 = k1 + 1 := by
        apply hinf_inj
        rw [hk2, ← hk1, add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
      have hcol_x : color x = if k1 % 2 = 0 then 0 else 1 := by
        simp only [color, ← hx0, hper, ↓reduceDIte, k1]
      have hcol_hx : color (h x) = if k2 % 2 = 0 then 0 else 1 := by
        simp only [color, hx0', hper, ↓reduceDIte, k2]
      rw [hcol_hx, hcol_x, hk2_eq]
      split_ifs <;> omega
  refine ⟨{x | h x ≠ x ∧ color x = 0}, {x | h x ≠ x ∧ color x = 1},
    {x | h x ≠ x ∧ color x = 2}, ?_, ?_, ?_, ?_⟩
  · ext x
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · intro hx
      match hc : color x with
      | 0 => exact Or.inl (Or.inl ⟨hx, rfl⟩)
      | 1 => exact Or.inl (Or.inr ⟨hx, rfl⟩)
      | 2 => exact Or.inr ⟨hx, rfl⟩
    · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
  · rintro x ⟨hx, hc⟩ ⟨_, hc'⟩; exact hcol_ne x hx (hc'.trans hc.symm)
  · rintro x ⟨hx, hc⟩ ⟨_, hc'⟩; exact hcol_ne x hx (hc'.trans hc.symm)
  · rintro x ⟨hx, hc⟩ ⟨_, hc'⟩; exact hcol_ne x hx (hc'.trans hc.symm)

private lemma isMaximalGood_ultrafilterGroup (U : Ultrafilter ℕ) (hU : AvoidsDensityZero U) :
    IsMaximalGood (ultrafilterGroup U) := by
  classical
  refine ⟨isGood_ultrafilterGroup U hU, fun K hK hUK => ?_⟩
  intro h hhK
  by_contra hhU
  have hfix_not : {n : ℕ | h n = n} ∉ U := fun hm =>
    hhU ((mem_ultrafilterGroup_iff U h).mpr hm)
  have hsupp_mem : {n : ℕ | h n ≠ n} ∈ U :=
    (Ultrafilter.compl_mem_iff_notMem.mpr hfix_not)
  rcases supp_three_partition h with ⟨C0, C1, C2, hpart, h0, h1, h2⟩
  rw [hpart] at hsupp_mem
  have hunion : ∀ {S T : Set ℕ}, S ∪ T ∈ U → S ∈ U ∨ T ∈ U := fun {S T} hST => by
    by_contra hnot
    push Not at hnot
    have hc1 : Sᶜ ∈ U := Ultrafilter.compl_mem_iff_notMem.mpr hnot.1
    have hc2 : Tᶜ ∈ U := Ultrafilter.compl_mem_iff_notMem.mpr hnot.2
    have hci : (S ∪ T)ᶜ ∈ U := by
      rw [Set.compl_union]; exact Filter.inter_mem hc1 hc2
    exact Ultrafilter.compl_mem_iff_notMem.mp hci hST
  have hC : ∃ C : Set ℕ, C ∈ U ∧ ∀ x ∈ C, h x ∉ C := by
    rcases hunion hsupp_mem with h01 | h2m
    · rcases hunion h01 with h0m | h1m
      · exact ⟨C0, h0m, h0⟩
      · exact ⟨C1, h1m, h1⟩
    · exact ⟨C2, h2m, h2⟩
  rcases hC with ⟨C, hCU, hCind⟩
  have hCinf : C.Infinite := fun hfin => hU C hCU (hasDensityZero_of_finite hfin)
  let D : Set ℕ := Cᶜ
  have hCinv : ∀ x ∈ C, h⁻¹ x ∈ D := fun x hx hmem => by
    have : h (h⁻¹ x) ∉ C := hCind (h⁻¹ x) hmem
    rw [perm_apply_inv] at this
    exact this hx
  have hDinf : D.Infinite := by
    refine (hCinf.image h.injective.injOn).mono ?_
    rintro y ⟨x, hx, rfl⟩
    exact hCind x hx
  -- First-return bijection τ : D ≃ D
  let τFun : D → D := fun y =>
    if hy : h y.1 ∈ D then ⟨h y.1, hy⟩
    else ⟨h (h y.1), hCind (h y.1) (not_not.mp hy)⟩
  let τInv : D → D := fun z =>
    if hz : h⁻¹ z.1 ∈ D then ⟨h⁻¹ z.1, hz⟩
    else ⟨h⁻¹ (h⁻¹ z.1), hCinv (h⁻¹ z.1) (not_not.mp hz)⟩
  let τ : D ≃ D :=
    { toFun := τFun
      invFun := τInv
      left_inv := fun y => by
        apply Subtype.ext
        dsimp only [τFun, τInv]
        by_cases hy : h y.1 ∈ D
        · simp only [hy, ↓reduceDIte, perm_inv_apply, y.2]
        · simp only [hy, ↓reduceDIte, perm_inv_apply]
      right_inv := fun z => by
        apply Subtype.ext
        dsimp only [τFun, τInv]
        by_cases hz : h⁻¹ z.1 ∈ D
        · simp only [hz, ↓reduceDIte, perm_apply_inv, z.2]
        · simp only [hz, ↓reduceDIte, perm_apply_inv] }
  -- Pick sparse sequence p : ℕ → ℕ in D_even = {Nat.nth (· ∈ D) (2 * m)}
  let eD : ℕ → ℕ := Nat.nth (· ∈ D)
  have heD_mem : ∀ m, eD m ∈ D := fun m => Nat.nth_mem_of_infinite hDinf m
  have heD_inj : Function.Injective eD := (Nat.nth_strictMono hDinf).injective
  let Deven : Set ℕ := Set.range (fun m : ℕ => eD (2 * m))
  have hDeven_inf : Deven.Infinite :=
    Set.infinite_range_of_injective (heD_inj.comp fun a b hab => by omega)
  have hpick : ∀ B : ℕ, ∃ x ∈ Deven, B < x ∧ B < h x := by
    intro B
    let bad : Set ℕ := {x : ℕ | x ≤ B} ∪ (fun x => h⁻¹ x) '' {x : ℕ | x ≤ B}
    have hbad_fin : bad.Finite :=
      (Set.finite_le_nat B).union ((Set.finite_le_nat B).image (fun x => h⁻¹ x))
    obtain ⟨x, hxD, hxnot⟩ := (hDeven_inf.sdiff hbad_fin).nonempty
    refine ⟨x, hxD, ?_, ?_⟩
    · by_contra hle; exact hxnot (Or.inl (not_lt.mp hle))
    · by_contra hle
      exact hxnot (Or.inr ⟨h x, not_lt.mp hle, perm_inv_apply h x⟩)
  let p : ℕ → ℕ := Nat.rec
    (Nat.find (hpick 0))
    (fun k pk => Nat.find (hpick (max pk ((k + 1) ^ 2))))
  have hp_spec : ∀ k, p k ∈ Deven ∧ k ^ 2 < p k ∧ k ^ 2 < h (p k) := by
    intro k
    cases k with
    | zero =>
      have hs := Nat.find_spec (hpick 0)
      change Nat.find (hpick 0) ∈ Deven ∧ 0 < Nat.find (hpick 0) ∧ 0 < h (Nat.find (hpick 0))
      exact ⟨hs.1, hs.2.1, hs.2.2⟩
    | succ k =>
      have hs := Nat.find_spec (hpick (max (p k) ((k + 1) ^ 2)))
      exact ⟨hs.1, (le_max_right _ _).trans_lt hs.2.1, (le_max_right _ _).trans_lt hs.2.2⟩
  have hp_mono : StrictMono p := strictMono_nat_of_lt_succ fun k => by
    have hs := Nat.find_spec (hpick (max (p k) ((k + 1) ^ 2)))
    exact (le_max_left _ _).trans_lt hs.2.1
  have hp_D : ∀ k, p k ∈ D := fun k => by
    rcases (hp_spec k).1 with ⟨m, hm⟩
    exact hm ▸ heD_mem (2 * m)
  let D0 : Set ℕ := D \ Set.range p
  have hD0_inf : D0.Infinite := by
    refine (Set.infinite_range_of_injective
      (heD_inj.comp fun a b (hab : 2 * a + 1 = 2 * b + 1) => by omega)).mono ?_
    rintro _ ⟨m, rfl⟩
    refine ⟨heD_mem (2 * m + 1), ?_⟩
    rintro ⟨k, hk⟩
    rcases (hp_spec k).1 with ⟨j, hj⟩
    dsimp only at hj
    have h2 : 2 * j = 2 * m + 1 := heD_inj (hj.trans hk)
    omega
  -- Define σ : D ≃ D fixing every p k and acting as a single infinite cycle on D0
  let eD0 : ℕ → ℕ := Nat.nth D0
  have heD0_mem : ∀ m, eD0 m ∈ D0 := fun m => Nat.nth_mem_of_infinite hD0_inf m
  have heD0_bij : Set.BijOn eD0 Set.univ D0 := by
    refine ⟨fun m _ => heD0_mem m, (Nat.nth_strictMono hD0_inf).injective.injOn, ?_⟩
    intro x hx
    exact ⟨@Nat.count D0 (Classical.decPred _) x, trivial,
      @Nat.nth_count D0 (Classical.decPred _) _ hx⟩
  let d0Equiv : D0 ≃ ℕ := (Equiv.Set.univ ℕ).symm.trans (heD0_bij.equiv eD0) |>.symm
  let cycleD0 : Equiv.Perm D0 := d0Equiv.trans (g0.trans d0Equiv.symm)
  let σFun : D → D := fun y =>
    @dite _ (y.1 ∈ D0) (Classical.propDecidable _)
      (fun hy => ⟨(cycleD0 ⟨y.1, hy⟩).1, (cycleD0 ⟨y.1, hy⟩).2.1⟩) (fun _ => y)
  let σInv : D → D := fun y =>
    @dite _ (y.1 ∈ D0) (Classical.propDecidable _)
      (fun hy => ⟨(cycleD0.symm ⟨y.1, hy⟩).1, (cycleD0.symm ⟨y.1, hy⟩).2.1⟩) (fun _ => y)
  let σ : D ≃ D :=
    { toFun := σFun
      invFun := σInv
      left_inv := fun y => by
        apply Subtype.ext
        dsimp only [σFun, σInv]
        rcases Classical.em (y.1 ∈ D0) with hy | hy
        · simp only [hy, ↓reduceDIte, (cycleD0 ⟨y.1, hy⟩).2, Subtype.coe_eta,
            Equiv.symm_apply_apply]
        · simp only [hy, ↓reduceDIte]
      right_inv := fun y => by
        apply Subtype.ext
        dsimp only [σFun, σInv]
        rcases Classical.em (y.1 ∈ D0) with hy | hy
        · simp only [hy, ↓reduceDIte, (cycleD0.symm ⟨y.1, hy⟩).2, Subtype.coe_eta,
            Equiv.apply_symm_apply]
        · simp only [hy, ↓reduceDIte] }
  -- Define g ∈ ultrafilterGroup U fixing C and acting as σ ∘ τ⁻¹ on D
  let gD : D ≃ D := τ.symm.trans σ
  let gFun : ℕ → ℕ := fun n => if hn : n ∈ D then (gD ⟨n, hn⟩).1 else n
  let gInv : ℕ → ℕ := fun n => if hn : n ∈ D then (gD.symm ⟨n, hn⟩).1 else n
  let g : Equiv.Perm ℕ :=
    { toFun := gFun
      invFun := gInv
      left_inv := fun n => by
        dsimp only [gFun, gInv]
        by_cases hn : n ∈ D
        · simp only [hn, ↓reduceDIte, (gD ⟨n, hn⟩).2, Subtype.coe_eta, Equiv.symm_apply_apply]
        · simp only [hn, ↓reduceDIte]
      right_inv := fun n => by
        dsimp only [gFun, gInv]
        by_cases hn : n ∈ D
        · simp only [hn, ↓reduceDIte, (gD.symm ⟨n, hn⟩).2, Subtype.coe_eta,
            Equiv.apply_symm_apply]
        · simp only [hn, ↓reduceDIte] }
  have hg_fix_C : ∀ x ∈ C, g x = x := fun x hx => by
    have hxD : x ∉ D := fun hd => hd hx
    change gFun x = x
    simp [gFun, hxD]
  have hgU : g ∈ ultrafilterGroup U :=
    (mem_ultrafilterGroup_iff U g).mpr (Filter.mem_of_superset hCU hg_fix_C)
  let f : Equiv.Perm ℕ := g * h
  have hfK : f ∈ K := mul_mem (hUK hgU) hhK
  -- First-return property of f on D:
  have hf_return : ∀ y : D,
      (h y.1 ∈ D ∧ f y.1 = (σ y).1) ∨
      (h y.1 ∈ C ∧ f y.1 = h y.1 ∧ f (h y.1) = (σ y).1) := by
    intro y
    by_cases hy : h y.1 ∈ D
    · left
      refine ⟨hy, ?_⟩
      change gFun (h y.1) = (σ y).1
      simp only [gFun, hy, ↓reduceDIte, gD, Equiv.trans_apply]
      have hτ : τ y = ⟨h y.1, hy⟩ := by
        apply Subtype.ext; dsimp only [τ, τFun]; simp [hy]
      rw [← hτ, Equiv.symm_apply_apply]
    · right
      have hyC : h y.1 ∈ C := not_not.mp hy
      have h2D : h (h y.1) ∈ D := hCind (h y.1) hyC
      refine ⟨hyC, hg_fix_C (h y.1) hyC, ?_⟩
      change gFun (h (h y.1)) = (σ y).1
      simp only [gFun, h2D, ↓reduceDIte, gD, Equiv.trans_apply]
      have hτ : τ y = ⟨h (h y.1), h2D⟩ := by
        apply Subtype.ext; dsimp only [τ, τFun]; simp [hy]
      rw [← hτ, Equiv.symm_apply_apply]
  have hσ_fix_p : ∀ k, (σ ⟨p k, hp_D k⟩).1 = p k := fun k => by
    have hnot : p k ∉ D0 := fun h0 => h0.2 ⟨k, rfl⟩
    dsimp only [σ, σFun]
    simp [hnot]
  -- Orbits of p k under ⟨f⟩:
  have hpk_orb : ∀ k, ∀ z ∈ MulAction.orbit (Subgroup.zpowers f) (p k),
      z = p k ∨ (h (p k) ∈ C ∧ z = h (p k)) := by
    intro k
    have hinv_set : ∀ z, (z = p k ∨ (h (p k) ∈ C ∧ z = h (p k))) →
        (f z = p k ∨ (h (p k) ∈ C ∧ f z = h (p k))) ∧
        (f⁻¹ z = p k ∨ (h (p k) ∈ C ∧ f⁻¹ z = h (p k))) := by
      rcases hf_return ⟨p k, hp_D k⟩ with ⟨hD, hfp⟩ | ⟨hC', hfp, hffp⟩
      · rw [hσ_fix_p k] at hfp
        intro z hz
        rcases hz with rfl | ⟨hC', _⟩
        · have hinv : f⁻¹ (p k) = p k := f.injective (by rw [perm_apply_inv, hfp])
          exact ⟨Or.inl hfp, Or.inl hinv⟩
        · exact False.elim (hD hC')
      · rw [hσ_fix_p k] at hffp
        have hinv1 : f⁻¹ (h (p k)) = p k := f.injective (by rw [perm_apply_inv, hfp])
        have hinv2 : f⁻¹ (p k) = h (p k) := f.injective (by rw [perm_apply_inv, hffp])
        intro z hz
        rcases hz with rfl | ⟨_, rfl⟩
        · exact ⟨Or.inr ⟨hC', hfp⟩, Or.inr ⟨hC', hinv2⟩⟩
        · exact ⟨Or.inl hffp, Or.inl hinv1⟩
    rintro z ⟨⟨u, hu⟩, rfl⟩
    have hstep : ∀ v ∈ Subgroup.zpowers f,
        (∀ z, (z = p k ∨ (h (p k) ∈ C ∧ z = h (p k))) →
          (v z = p k ∨ (h (p k) ∈ C ∧ v z = h (p k)))) ∧
        (∀ z, (z = p k ∨ (h (p k) ∈ C ∧ z = h (p k))) →
          (v⁻¹ z = p k ∨ (h (p k) ∈ C ∧ v⁻¹ z = h (p k)))) := by
      intro v hv
      rw [Subgroup.zpowers_eq_closure] at hv
      refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hv
      · rintro _ rfl; exact ⟨fun z hz => (hinv_set z hz).1, fun z hz => (hinv_set z hz).2⟩
      · exact ⟨fun _ hz => hz, fun _ hz => hz⟩
      · intro a b _ _ iha ihb
        refine ⟨fun z hz => iha.1 _ (ihb.1 z hz), fun z hz => ?_⟩
        rw [mul_inv_rev, Equiv.Perm.mul_apply]
        exact ihb.2 _ (iha.2 z hz)
      · intro a _ iha
        exact ⟨iha.2, fun z hz => by simpa using iha.1 z hz⟩
    exact (hstep u hu).1 (p k) (Or.inl rfl)
  -- Infinite orbits: k ↦ ⟦p k⟧ is injective!
  have hinf_orb : Infinite (MulAction.orbitRel.Quotient (Subgroup.zpowers f) ℕ) := by
    have hinj : Function.Injective
        (fun k : ℕ => Quotient.mk (MulAction.orbitRel (Subgroup.zpowers f) ℕ) (p k)) := by
      intro k₁ k₂ hq
      have hmem : p k₂ ∈ MulAction.orbit (Subgroup.zpowers f) (p k₁) :=
        MulAction.mem_orbit_symm.mp (Quotient.exact hq)
      rcases hpk_orb k₁ (p k₂) hmem with heq | ⟨hC', heq⟩
      · exact hp_mono.injective heq.symm
      · exact False.elim ((hp_D k₂) (heq ▸ hC'))
    exact Infinite.of_injective _ hinj
  -- All of D0 lies in one single ⟨f⟩-orbit!
  have hD0_single : ∀ x y : D0, y.1 ∈ MulAction.orbit (Subgroup.zpowers f) x.1 := by
    have hσ_in_f : ∀ y : D, (σ y).1 ∈ MulAction.orbit (Subgroup.zpowers f) y.1 := by
      intro y
      rcases hf_return y with ⟨_, hfy⟩ | ⟨_, hfy, hffy⟩
      · exact ⟨⟨f, Subgroup.mem_zpowers f⟩, hfy⟩
      · refine ⟨⟨f * f, mul_mem (Subgroup.mem_zpowers f) (Subgroup.mem_zpowers f)⟩, ?_⟩
        change f (f y.1) = (σ y).1
        rw [hfy, hffy]
    have hcyc_in_f : ∀ (k : ℤ) (x : D0),
        ((cycleD0 ^ k) x).1 ∈ MulAction.orbit (Subgroup.zpowers f) x.1 := by
      have hstep1 : ∀ x : D0, (cycleD0 x).1 ∈ MulAction.orbit (Subgroup.zpowers f) x.1 := by
        intro x
        have h := hσ_in_f ⟨x.1, x.2.1⟩
        have hσx : (σ ⟨x.1, x.2.1⟩).1 = (cycleD0 x).1 := by
          dsimp only [σ, σFun]; simp [x.2]
        rw [hσx] at h; exact h
      have hstep_inv : ∀ x : D0, (cycleD0⁻¹ x).1 ∈ MulAction.orbit (Subgroup.zpowers f) x.1 := by
        intro x
        have := hstep1 (cycleD0⁻¹ x)
        rw [perm_apply_inv] at this
        exact MulAction.mem_orbit_symm.mp this
      have hnat : ∀ (n : ℕ) (x : D0),
          ((cycleD0 ^ n) x).1 ∈ MulAction.orbit (Subgroup.zpowers f) x.1 := by
        intro n
        induction n with
        | zero => intro x; exact MulAction.mem_orbit_self x.1
        | succ n ih =>
          intro x
          rw [pow_succ', Equiv.Perm.mul_apply]
          exact mem_orbit_trans (hstep1 ((cycleD0 ^ n) x)) (ih x)
      intro k x
      cases k with
      | ofNat n => simpa using hnat n x
      | negSucc n =>
        rw [zpow_negSucc, ← inv_pow]
        have hni : ∀ (s : ℕ) (z : D0),
            ((cycleD0⁻¹ ^ s) z).1 ∈ MulAction.orbit (Subgroup.zpowers f) z.1 := by
          intro s
          induction s with
          | zero => intro z; exact MulAction.mem_orbit_self z.1
          | succ s ih =>
            intro z
            rw [pow_succ', Equiv.Perm.mul_apply]
            exact mem_orbit_trans (hstep_inv ((cycleD0⁻¹ ^ s) z)) (ih z)
        exact hni (n + 1) x
    intro x y
    rcases g0_transitive (d0Equiv x) (d0Equiv y) with ⟨⟨u, hu⟩, hux⟩
    rcases Subgroup.mem_zpowers_iff.mp hu with ⟨k, rfl⟩
    have hconj : ∀ r : ℤ, (cycleD0 ^ r) x = d0Equiv.symm ((g0 ^ r) (d0Equiv x)) := by
      have hnat : ∀ n : ℕ, (cycleD0 ^ n) x = d0Equiv.symm ((g0 ^ n) (d0Equiv x)) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
          simp [cycleD0]
      intro r
      cases r with
      | ofNat n => simpa using hnat n
      | negSucc n =>
        rw [zpow_negSucc, ← inv_pow, zpow_negSucc, ← inv_pow]
        have hni : ∀ s : ℕ, (cycleD0⁻¹ ^ s) x = d0Equiv.symm ((g0⁻¹ ^ s) (d0Equiv x)) := by
          intro s
          induction s with
          | zero => simp
          | succ s ih =>
            rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
            have hcinv : ∀ z, cycleD0⁻¹ z = d0Equiv.symm (g0⁻¹ (d0Equiv z)) := by
              intro z
              apply cycleD0.injective
              rw [perm_apply_inv]
              simp [cycleD0]
            rw [hcinv, Equiv.apply_symm_apply]
        exact hni (n + 1)
    have heq : (cycleD0 ^ k) x = y := by
      rw [hconj k]
      have hux' : (g0 ^ k) (d0Equiv x) = d0Equiv y := hux
      rw [hux', Equiv.symm_apply_apply]
    have := hcyc_in_f k x
    rw [heq] at this
    exact this
  -- Every x ∈ smallestOrbitReps (zpowers f) lies in {n | n ≤ base0} ∪ range p ∪ range (h ∘ p)!
  obtain ⟨base0, hbase0⟩ := hD0_inf.nonempty
  have hreps_sub : smallestOrbitReps (Subgroup.zpowers f) ⊆
      ({n : ℕ | n ≤ base0} ∪ Set.range p) ∪ Set.range (fun k => h (p k)) := by
    intro x hx
    have hy_ex : ∃ y ∈ D, y ∈ MulAction.orbit (Subgroup.zpowers f) x := by
      by_cases hxD : x ∈ D
      · exact ⟨x, hxD, MulAction.mem_orbit_self x⟩
      · have hxC : x ∈ C := not_not.mp hxD
        have hfx : f (h⁻¹ x) = x := by
          change g (h (h⁻¹ x)) = x
          rw [perm_apply_inv]
          exact hg_fix_C x hxC
        refine ⟨h⁻¹ x, hCinv x hxC, ⟨⟨f⁻¹, inv_mem (Subgroup.mem_zpowers f)⟩, ?_⟩⟩
        change f⁻¹ x = h⁻¹ x
        exact f.injective (by rw [perm_apply_inv, hfx])
    rcases hy_ex with ⟨y, hyD, hyorb⟩
    rcases Classical.em (y ∈ D0) with hy0 | hy0
    · left; left
      have hbx : base0 ∈ MulAction.orbit (Subgroup.zpowers f) x :=
        mem_orbit_trans (hD0_single ⟨y, hy0⟩ ⟨base0, hbase0⟩) hyorb
      rcases hbx with ⟨⟨u, hu⟩, hux⟩
      have hux' : u x = base0 := hux
      rw [← hux']; exact hx u hu
    · have hyp : y ∈ Set.range p := Classical.byContradiction fun hnotp => hy0 ⟨hyD, hnotp⟩
      rcases hyp with ⟨k, rfl⟩
      have hxpk : x ∈ MulAction.orbit (Subgroup.zpowers f) (p k) :=
        MulAction.mem_orbit_symm.mp hyorb
      rcases hpk_orb k x hxpk with rfl | ⟨_, rfl⟩
      · exact Or.inl (Or.inr ⟨k, rfl⟩)
      · exact Or.inr ⟨k, rfl⟩
  have hdens : HasDensityZero (smallestOrbitReps (Subgroup.zpowers f)) :=
    hasDensityZero_mono hreps_sub
      (hasDensityZero_union
        (hasDensityZero_union (hasDensityZero_of_finite (Set.finite_le_nat base0))
          (hasDensityZero_of_sparse_seq fun k => (hp_spec k).2.1))
        (hasDensityZero_of_sparse_seq fun k => (hp_spec k).2.2))
  have hsparse : HasSparseOrbitReps (Subgroup.zpowers f) := ⟨hinf_orb, hdens⟩
  have hleK : Subgroup.zpowers f ≤ K := Subgroup.zpowers_le.mpr hfK
  exact hK (Subgroup.zpowers f) hleK ⟨{f}, by simp [Subgroup.zpowers_eq_closure]⟩ hsparse

private lemma ultrafilterGroup_injective (U₁ U₂ : Ultrafilter ℕ)
    (hU₁ : AvoidsDensityZero U₁) (hU₂ : AvoidsDensityZero U₂)
    (heq : ultrafilterGroup U₁ = ultrafilterGroup U₂) : U₁ = U₂ := by
  have hderange : ∀ (B : Set ℕ), B.Infinite → ∃ g : Equiv.Perm ℕ, {n : ℕ | g n = n} = Bᶜ := by
    intro B hBinf
    classical
    let eB : ℕ → ℕ := Nat.nth B
    have heB_mem : ∀ m, eB m ∈ B := fun m => Nat.nth_mem_of_infinite hBinf m
    have heB_inj : Function.Injective eB := (Nat.nth_strictMono hBinf).injective
    let cntB : ℕ → ℕ := @Nat.count B (Classical.decPred _)
    have hcount_nth : ∀ m, cntB (eB m) = m := fun m =>
      @Nat.count_nth_of_infinite B (Classical.decPred _) hBinf m
    have hnth_count : ∀ {n}, n ∈ B → eB (cntB n) = n := fun hn =>
      @Nat.nth_count B (Classical.decPred _) _ hn
    let swapIdx : ℕ → ℕ := fun m => if m % 2 = 0 then m + 1 else m - 1
    have hswap_invol : ∀ m, swapIdx (swapIdx m) = m := fun m => by
      unfold swapIdx; split_ifs <;> omega
    have hswap_ne : ∀ m, swapIdx m ≠ m := fun m => by
      unfold swapIdx; split_ifs <;> omega
    let gFun : ℕ → ℕ := fun n =>
      if n ∈ B then eB (swapIdx (cntB n)) else n
    have hg_invol : ∀ n, gFun (gFun n) = n := fun n => by
      unfold gFun
      by_cases hn : n ∈ B
      · simp only [hn, ↓reduceIte, heB_mem]
        rw [hcount_nth, hswap_invol, hnth_count hn]
      · simp only [hn, ↓reduceIte]
    refine ⟨⟨gFun, gFun, hg_invol, hg_invol⟩, ?_⟩
    ext n
    change gFun n = n ↔ n ∈ Bᶜ
    unfold gFun
    by_cases hn : n ∈ B
    · simp only [hn, ↓reduceIte]
      constructor
      · intro hgn
        exfalso
        have h1 : eB (swapIdx (cntB n)) = eB (cntB n) := by
          rw [hnth_count hn]; exact hgn
        exact hswap_ne _ (heB_inj h1)
      · intro hmem; exact False.elim (hmem hn)
    · simp only [hn, ↓reduceIte, true_iff]; exact hn
  ext A
  constructor <;> intro hA
  · by_contra hA2
    have hBc : Aᶜ ∈ U₂ := Ultrafilter.compl_mem_iff_notMem.mpr hA2
    have hBinf : Aᶜ.Infinite := fun hfin => hU₂ Aᶜ hBc (hasDensityZero_of_finite hfin)
    rcases hderange Aᶜ hBinf with ⟨g, hgfix⟩
    rw [compl_compl] at hgfix
    have hg1 : g ∈ ultrafilterGroup U₁ := (mem_ultrafilterGroup_iff U₁ g).mpr (hgfix.symm ▸ hA)
    have hg2 : g ∈ ultrafilterGroup U₂ := heq ▸ hg1
    exact hA2 (hgfix ▸ (mem_ultrafilterGroup_iff U₂ g).mp hg2)
  · by_contra hA1
    have hBc : Aᶜ ∈ U₁ := Ultrafilter.compl_mem_iff_notMem.mpr hA1
    have hBinf : Aᶜ.Infinite := fun hfin => hU₁ Aᶜ hBc (hasDensityZero_of_finite hfin)
    rcases hderange Aᶜ hBinf with ⟨g, hgfix⟩
    rw [compl_compl] at hgfix
    have hg2 : g ∈ ultrafilterGroup U₂ := (mem_ultrafilterGroup_iff U₂ g).mpr (hgfix.symm ▸ hA)
    have hg1 : g ∈ ultrafilterGroup U₁ := heq.symm ▸ hg2
    exact hA1 (hgfix ▸ (mem_ultrafilterGroup_iff U₁ g).mp hg1)

private lemma part3 :
    (∀ U : Ultrafilter ℕ, ∀ g : Equiv.Perm ℕ, g ∈ ultrafilterGroup U ↔ {n : ℕ | g n = n} ∈ U) ∧
    (∀ U : Ultrafilter ℕ, AvoidsDensityZero U → IsMaximalGood (ultrafilterGroup U)) ∧
    (∀ U₁ U₂ : Ultrafilter ℕ, AvoidsDensityZero U₁ → AvoidsDensityZero U₂ →
      ultrafilterGroup U₁ = ultrafilterGroup U₂ → U₁ = U₂) :=
  ⟨mem_ultrafilterGroup_iff, isMaximalGood_ultrafilterGroup, ultrafilterGroup_injective⟩

end Part3

section Part4

private abbrev IndBase := Finset ℕ × Finset (Finset ℕ)

private lemma dyadic_preimage_not_density_zero {I : Set ℕ} (hI : I.Infinite) :
    ¬ HasDensityZero {n : ℕ | Nat.log 2 n ∈ I} := by
  intro hdens
  rw [hasDensityZero_iff, Metric.tendsto_atTop] at hdens
  obtain ⟨N0, hN0⟩ := hdens (1 / 4 : ℝ) (by norm_num)
  obtain ⟨m, hmI, hmgt⟩ := hI.exists_gt (max N0 1)
  have hm1 : 1 ≤ m := by omega
  have hNge : N0 ≤ 2 ^ (m + 1) := by
    have hlt : m < 2 ^ (m + 1) := by
      calc m < 2 ^ m := Nat.lt_two_pow_self
        _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  let S : Set ℕ := {n : ℕ | Nat.log 2 n ∈ I}
  have hdist : densRatio S (2 ^ (m + 1)) < 1 / 4 := by
    have h := hN0 (2 ^ (m + 1)) hNge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (densRatio_nonneg _ _)] at h
    exact h
  have hsub : Finset.Ico (2 ^ m) (2 ^ (m + 1)) ⊆
      (Finset.range (2 ^ (m + 1))).filter (· ∈ S) := by
    intro n hn
    rw [Finset.mem_Ico] at hn
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨hn.2, ?_⟩
    have hlog : Nat.log 2 n = m :=
      Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩) |>.mpr ⟨hn.1, hn.2⟩
    change Nat.log 2 n ∈ I
    rw [hlog]; exact hmI
  have hcard : 2 ^ m ≤ ((Finset.range (2 ^ (m + 1))).filter (· ∈ S)).card := by
    have h1 := Finset.card_le_card hsub
    rw [Nat.card_Ico] at h1
    have h2 : 2 ^ (m + 1) - 2 ^ m = 2 ^ m := by
      have : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
      omega
    omega
  have hpos : (0 : ℝ) < (2 ^ (m + 1) : ℕ) := by positivity
  have hhalf : (1 / 2 : ℝ) ≤ densRatio S (2 ^ (m + 1)) := by
    unfold densRatio
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hpos]
    have hc : ((2 ^ m : ℕ) : ℝ) ≤
        (((Finset.range (2 ^ (m + 1))).filter (· ∈ S)).card : ℝ) := by
      exact_mod_cast hcard
    have hpow : ((2 ^ (m + 1) : ℕ) : ℝ) = 2 * ((2 ^ m : ℕ) : ℝ) := by
      push_cast; ring
    linarith
  linarith

private lemma hausdorff_independent_inf (P Q : Finset (Set ℕ)) (hdisj : Disjoint P Q) :
    ({x : IndBase | (∀ S ∈ P, x.1.filter (· ∈ S) ∈ x.2) ∧
      (∀ S ∈ Q, x.1.filter (· ∈ S) ∉ x.2)} : Set IndBase).Infinite := by
  have hdiff : ∀ S₁ ∈ P, ∀ S₂ ∈ Q, ∃ n : ℕ, (n ∈ S₁ ↔ n ∉ S₂) := by
    intro S₁ hS₁ S₂ hS₂
    have hne : S₁ ≠ S₂ := fun heq => Finset.disjoint_left.mp hdisj hS₁ (heq ▸ hS₂)
    by_contra hall
    push Not at hall
    apply hne
    ext n
    specialize hall n
    tauto
  let witness : Set ℕ × Set ℕ → ℕ := fun p =>
    if hp : p.1 ∈ P ∧ p.2 ∈ Q then (hdiff p.1 hp.1 p.2 hp.2).choose else 0
  let F0 : Finset ℕ := (P ×ˢ Q).image witness
  let Fk : ℕ → Finset ℕ := fun k => insert k F0
  let Ak : ℕ → Finset (Finset ℕ) := fun k => P.image (fun S => (Fk k).filter (· ∈ S))
  let seq : ℕ → IndBase := fun k => (Fk k, Ak k)
  have hmem : ∀ k : ℕ,
      (∀ S ∈ P, (seq k).1.filter (· ∈ S) ∈ (seq k).2) ∧
      (∀ S ∈ Q, (seq k).1.filter (· ∈ S) ∉ (seq k).2) := by
    intro k
    refine ⟨fun S hS => Finset.mem_image.mpr ⟨S, hS, rfl⟩, fun S' hS' hbad => ?_⟩
    rcases Finset.mem_image.mp hbad with ⟨S, hS, heq⟩
    have hw : witness (S, S') ∈ Fk k :=
      Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨(S, S'), Finset.mem_product.mpr ⟨hS, hS'⟩, rfl⟩)
    have hspec : witness (S, S') ∈ S ↔ witness (S, S') ∉ S' := by
      simp only [witness, hS, hS', and_self, ↓reduceDIte]
      exact (hdiff S hS S' hS').choose_spec
    have hm1 : witness (S, S') ∈ (Fk k).filter (· ∈ S) ↔ witness (S, S') ∈ S := by
      simp [hw]
    have hm2 : witness (S, S') ∈ (Fk k).filter (· ∈ S') ↔ witness (S, S') ∈ S' := by
      simp [hw]
    rw [heq] at hm1
    exact (hm1.symm.trans hm2).mp (by tauto) |> fun _ => by tauto
  have hinf_range : (Set.range seq).Infinite := by
    intro hfin
    have hF_fin : (Set.range Fk).Finite := by
      have : Set.range Fk = Prod.fst '' Set.range seq := by
        ext F; simp [seq]
      rw [this]; exact hfin.image Prod.fst
    let U : Finset ℕ := hF_fin.toFinset.biUnion id
    let k0 : ℕ := U.sup id + 1
    have hk0_mem : k0 ∈ U :=
      Finset.mem_biUnion.mpr ⟨Fk k0, hF_fin.mem_toFinset.mpr ⟨k0, rfl⟩, Finset.mem_insert_self _ _⟩
    have hle : k0 ≤ U.sup id := Finset.le_sup (f := id) hk0_mem
    omega
  refine hinf_range.mono ?_
  rintro x ⟨k, rfl⟩
  exact hmem k

private lemma part4 :
    Cardinal.mk {M : Subgroup (Equiv.Perm ℕ) // IsMaximalGood M} =
      (2 : Cardinal.{0}) ^ ((2 : Cardinal.{0}) ^ Cardinal.aleph0.{0}) := by
  apply le_antisymm
  · -- Upper bound: {M // IsMaximalGood M} ↪ Set (Equiv.Perm ℕ) and |Perm ℕ| ≤ 2^ℵ₀
    have h1 : Cardinal.mk {M : Subgroup (Equiv.Perm ℕ) // IsMaximalGood M} ≤
        Cardinal.mk (Set (Equiv.Perm ℕ)) :=
      Cardinal.mk_le_of_injective
        (f := fun M : {M : Subgroup (Equiv.Perm ℕ) // IsMaximalGood M} =>
          (M.1 : Set (Equiv.Perm ℕ)))
        (fun _ _ h => Subtype.ext (SetLike.coe_injective h))
    have hperm : Cardinal.mk (Equiv.Perm ℕ) ≤ (2 : Cardinal.{0}) ^ Cardinal.aleph0.{0} := by
      have hinj : Cardinal.mk (Equiv.Perm ℕ) ≤ Cardinal.mk (ℕ → ℕ) :=
        Cardinal.mk_le_of_injective (f := fun g : Equiv.Perm ℕ => (g : ℕ → ℕ))
          (fun _ _ h => Equiv.ext (congrFun h))
      calc Cardinal.mk (Equiv.Perm ℕ) ≤ Cardinal.mk (ℕ → ℕ) := hinj
        _ = Cardinal.aleph0.{0} ^ Cardinal.aleph0.{0} := by simp
        _ = (2 : Cardinal.{0}) ^ Cardinal.aleph0.{0} :=
          Cardinal.aleph0_power_aleph0
    calc Cardinal.mk {M : Subgroup (Equiv.Perm ℕ) // IsMaximalGood M}
        ≤ Cardinal.mk (Set (Equiv.Perm ℕ)) := h1
      _ = (2 : Cardinal.{0}) ^ Cardinal.mk (Equiv.Perm ℕ) := Cardinal.mk_set
      _ ≤ (2 : Cardinal.{0}) ^ ((2 : Cardinal.{0}) ^ Cardinal.aleph0.{0}) :=
        Cardinal.power_le_power_left (by norm_num) hperm
  · -- Lower bound: (Set ℕ → Bool) ↪ {U // AvoidsDensityZero U} ↪ {M // IsMaximalGood M}
    have hInfT : Infinite IndBase :=
      Infinite.of_injective (fun k : ℕ => ({k}, ∅)) fun a b h => by
        have := congrArg Prod.fst h
        exact Finset.singleton_injective this
    have hCountT : Countable IndBase := inferInstance
    obtain ⟨eT⟩ : Nonempty (IndBase ≃ ℕ) := by
      have hcard : Cardinal.mk IndBase = Cardinal.mk ℕ := by
        rw [Cardinal.mk_nat]
        exact Cardinal.mk_eq_aleph0 IndBase
      exact Cardinal.eq.mp hcard
    let A : Set ℕ → Set ℕ := fun S =>
      {n : ℕ | (eT.symm (Nat.log 2 n)).1.filter (· ∈ S) ∈ (eT.symm (Nat.log 2 n)).2}
    let fam : (Set ℕ → Bool) → Set (Set ℕ) := fun ε =>
      {B : Set ℕ | (∃ S : Set ℕ, B = if ε S then A S else (A S)ᶜ) ∨ HasDensityZero Bᶜ}
    have hne_fam : ∀ ε : Set ℕ → Bool, (Filter.generate (fam ε)).NeBot := fun ε => by
      rw [Filter.generate_neBot_iff]
      intro t ht hfin
      let tFin : Finset (Set ℕ) := hfin.toFinset
      let P : Finset (Set ℕ) :=
        tFin.biUnion fun B =>
          if h : ∃ S : Set ℕ, ε S = true ∧ B = A S then {h.choose} else ∅
      let Q : Finset (Set ℕ) :=
        tFin.biUnion fun B =>
          if h : ∃ S : Set ℕ, ε S = false ∧ B = (A S)ᶜ then {h.choose} else ∅
      have hPQ : Disjoint P Q := by
        rw [Finset.disjoint_left]
        intro S hSP hSQ
        rcases Finset.mem_biUnion.mp hSP with ⟨B₁, _, hB₁⟩
        rcases Finset.mem_biUnion.mp hSQ with ⟨B₂, _, hB₂⟩
        split_ifs at hB₁ with h1
        · split_ifs at hB₂ with h2
          · rw [Finset.mem_singleton] at hB₁ hB₂
            have h1t : ε S = true := hB₁ ▸ h1.choose_spec.1
            have h2f : ε S = false := hB₂ ▸ h2.choose_spec.1
            rw [h1t] at h2f; exact Bool.noConfusion h2f
          · simp at hB₂
        · simp at hB₁
      let Z : Set ℕ := ⋃ B ∈ {B ∈ t | HasDensityZero Bᶜ}, Bᶜ
      have hZdens : HasDensityZero Z := by
        have hsub_fin : ({B ∈ t | HasDensityZero Bᶜ} : Set (Set ℕ)).Finite :=
          hfin.subset fun _ h => h.1
        have hind : ∀ F : Finset (Set ℕ), (∀ B ∈ F, HasDensityZero Bᶜ) →
            HasDensityZero (⋃ B ∈ (F : Set (Set ℕ)), Bᶜ) := by
          intro F
          induction F using Finset.induction_on with
          | empty =>
            intro _; simp only [Finset.coe_empty, Set.biUnion_empty]
            exact hasDensityZero_of_finite Set.finite_empty
          | insert B F _ ih =>
            intro hF
            rw [Finset.coe_insert, Set.biUnion_insert]
            exact hasDensityZero_union (hF B (Finset.mem_insert_self B F))
              (ih fun B' hB' => hF B' (Finset.mem_insert_of_mem hB'))
        have heqZ : Z = ⋃ B ∈ (hsub_fin.toFinset : Set (Set ℕ)), Bᶜ := by
          ext n; simp [Z]
        rw [heqZ]
        exact hind hsub_fin.toFinset fun B hB => (hsub_fin.mem_toFinset.mp hB).2
      let I0 : Set IndBase :=
        {x : IndBase | (∀ S ∈ P, x.1.filter (· ∈ S) ∈ x.2) ∧
          (∀ S ∈ Q, x.1.filter (· ∈ S) ∉ x.2)}
      have hIinf : (eT '' I0).Infinite :=
        (hausdorff_independent_inf P Q hPQ).image eT.injective.injOn
      have hnotZ : ¬ HasDensityZero {n : ℕ | Nat.log 2 n ∈ eT '' I0} :=
        dyadic_preimage_not_density_zero hIinf
      have hnonempty : ({n : ℕ | Nat.log 2 n ∈ eT '' I0} \ Z).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
        exact hnotZ (hasDensityZero_mono hemp hZdens)
      rcases hnonempty with ⟨n, hnI, hnZ⟩
      refine ⟨n, Set.mem_sInter.mpr fun B hBt => ?_⟩
      rcases ht hBt with ⟨S, rfl⟩ | hBdens
      · rcases hnI with ⟨x, hxI, hxn⟩
        have hx : eT.symm (Nat.log 2 n) = x := by rw [← hxn, Equiv.symm_apply_apply]
        cases hε : ε S
        · simp only [hε, Bool.false_eq_true, ↓reduceIte] at hBt ⊢
          have hex : ∃ S' : Set ℕ, ε S' = false ∧ (A S)ᶜ = (A S')ᶜ := ⟨S, hε, rfl⟩
          have hmemQ : hex.choose ∈ Q := by
            refine Finset.mem_biUnion.mpr ⟨(A S)ᶜ, hfin.mem_toFinset.mpr hBt, ?_⟩
            simp only [hex, ↓reduceDIte, Finset.mem_singleton]
          have hnot_in := hxI.2 hex.choose hmemQ
          have hAeq : (A S)ᶜ = (A hex.choose)ᶜ := hex.choose_spec.2
          rw [hAeq]
          change ¬ ((eT.symm (Nat.log 2 n)).1.filter (· ∈ hex.choose) ∈ (eT.symm (Nat.log 2 n)).2)
          rw [hx]; exact hnot_in
        · simp only [hε, ↓reduceIte] at hBt ⊢
          have hex : ∃ S' : Set ℕ, ε S' = true ∧ A S = A S' := ⟨S, hε, rfl⟩
          have hmemP : hex.choose ∈ P := by
            refine Finset.mem_biUnion.mpr ⟨A S, hfin.mem_toFinset.mpr hBt, ?_⟩
            simp only [hex, ↓reduceDIte, Finset.mem_singleton]
          have hin := hxI.1 hex.choose hmemP
          have hAeq : A S = A hex.choose := hex.choose_spec.2
          rw [hAeq]
          change (eT.symm (Nat.log 2 n)).1.filter (· ∈ hex.choose) ∈ (eT.symm (Nat.log 2 n)).2
          rw [hx]; exact hin
      · by_contra hnB
        exact hnZ (Set.mem_biUnion ⟨hBt, hBdens⟩ hnB)
    let buildU : (Set ℕ → Bool) → {U : Ultrafilter ℕ // AvoidsDensityZero U} := fun ε =>
      let _ : (Filter.generate (fam ε)).NeBot := hne_fam ε
      let U : Ultrafilter ℕ := Ultrafilter.of (Filter.generate (fam ε))
      have hUle : (U : Filter ℕ) ≤ Filter.generate (fam ε) :=
        Ultrafilter.of_le (Filter.generate (fam ε))
      have hUav : AvoidsDensityZero U := by
        intro Z hZU hZdens
        have hZc_mem : Zᶜ ∈ U := hUle (Filter.mem_generate_of_mem (Or.inr (by simpa using hZdens)))
        exact Ultrafilter.compl_mem_iff_notMem.mp hZc_mem hZU
      ⟨U, hUav⟩
    have hbuildU_mem : ∀ (ε : Set ℕ → Bool) (S : Set ℕ),
        (if ε S then A S else (A S)ᶜ) ∈ (buildU ε).1 := fun ε S => by
      let _ : (Filter.generate (fam ε)).NeBot := hne_fam ε
      exact Ultrafilter.of_le (Filter.generate (fam ε))
        (Filter.mem_generate_of_mem (Or.inl ⟨S, rfl⟩))
    have hbuildU_inj : Function.Injective buildU := by
      intro ε₁ ε₂ heq
      funext S
      by_contra hne
      have hUeq : (buildU ε₁).1 = (buildU ε₂).1 := congrArg Subtype.val heq
      have hm1 := hbuildU_mem ε₁ S
      have hm2 := hbuildU_mem ε₂ S
      rw [← hUeq] at hm2
      cases h1 : ε₁ S <;> cases h2 : ε₂ S
      · exact hne (h1.trans h2.symm)
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hm1
        simp only [h2, ↓reduceIte] at hm2
        exact Ultrafilter.compl_mem_iff_notMem.mp hm1 hm2
      · simp only [h1, ↓reduceIte] at hm1
        simp only [h2, Bool.false_eq_true, ↓reduceIte] at hm2
        exact Ultrafilter.compl_mem_iff_notMem.mp hm2 hm1
      · exact hne (h1.trans h2.symm)
    let toMax : (Set ℕ → Bool) → {M : Subgroup (Equiv.Perm ℕ) // IsMaximalGood M} :=
      fun ε => ⟨ultrafilterGroup (buildU ε).1,
        isMaximalGood_ultrafilterGroup (buildU ε).1 (buildU ε).2⟩
    have htoMax_inj : Function.Injective toMax := by
      intro ε₁ ε₂ heq
      have hGeq : ultrafilterGroup (buildU ε₁).1 = ultrafilterGroup (buildU ε₂).1 :=
        congrArg Subtype.val heq
      have hUeq : (buildU ε₁).1 = (buildU ε₂).1 :=
        ultrafilterGroup_injective _ _ (buildU ε₁).2 (buildU ε₂).2 hGeq
      exact hbuildU_inj (Subtype.ext hUeq)
    have hcard_dom : Cardinal.mk (Set ℕ → Bool) =
        (2 : Cardinal.{0}) ^ ((2 : Cardinal.{0}) ^ Cardinal.aleph0.{0}) := by
      rw [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_set, Cardinal.mk_nat]
      simp only [Cardinal.lift_id]
    rw [← hcard_dom]
    exact Cardinal.mk_le_of_injective htoMax_inj

end Part4

section Part5

private lemma part5 :
    ∃ (M : Subgroup (Equiv.Perm ℕ)) (g₀ h : Equiv.Perm ℕ),
      IsMaximalGood M ∧ g₀ ∈ M ∧ (∀ n : ℕ, g₀ n ≠ n) ∧
      (∀ U : Ultrafilter ℕ, AvoidsDensityZero U → M ≠ ultrafilterGroup U) ∧
      HasDensityZero {n : ℕ | h n ≠ n} ∧
      (∀ U : Ultrafilter ℕ, AvoidsDensityZero U → h ∈ ultrafilterGroup U) ∧
      h ∉ M := by
  obtain ⟨M, hleM, hMmax⟩ := part1.2 (Subgroup.zpowers g0) isGood_zpowers_g0
  have hg0M : g0 ∈ M := hleM (Subgroup.mem_zpowers g0)
  refine ⟨M, g0, h5, hMmax, hg0M, g0_fixed_point_free, ?_, h5_supp_density_zero, ?_, ?_⟩
  · intro U _ hMU
    have hg0U : g0 ∈ ultrafilterGroup U := hMU ▸ hg0M
    have hfix : {n : ℕ | g0 n = n} ∈ U := (mem_ultrafilterGroup_iff U g0).mp hg0U
    have hemp : {n : ℕ | g0 n = n} = ∅ := by
      ext n; simp [g0_fixed_point_free n]
    rw [hemp] at hfix
    exact U.empty_notMem hfix
  · intro U hU
    rw [mem_ultrafilterGroup_iff]
    have hnot : {n : ℕ | h5 n ≠ n} ∉ U := fun hm => hU _ hm h5_supp_density_zero
    have hc : ({n : ℕ | h5 n ≠ n}ᶜ : Set ℕ) = {n : ℕ | h5 n = n} := by
      ext n; simp
    rw [← hc]
    exact Ultrafilter.compl_mem_iff_notMem.mpr hnot
  · intro hh5M
    have hf5M : f5 ∈ M := mul_mem hh5M hg0M
    exact hMmax.1 (Subgroup.zpowers f5) (Subgroup.zpowers_le.mpr hf5M)
      ⟨{f5}, by simp [Subgroup.zpowers_eq_closure]⟩ hasSparseOrbitReps_f5

end Part5

theorem solution_aux :
    (¬ IsGood ⊤ ∧
      ∀ G : Subgroup (Equiv.Perm ℕ), IsGood G → ∃ M, G ≤ M ∧ IsMaximalGood M) ∧
    ((∀ g : Equiv.Perm ℕ, g ∈ finSym ↔ {n : ℕ | g n ≠ n}.Finite) ∧
      (∀ G : Subgroup (Equiv.Perm ℕ), IsGood G → IsGood (G ⊔ finSym)) ∧
      (∀ M : Subgroup (Equiv.Perm ℕ), IsMaximalGood M → finSym ≤ M)) ∧
    ((∀ U : Ultrafilter ℕ, ∀ g : Equiv.Perm ℕ, g ∈ ultrafilterGroup U ↔ {n : ℕ | g n = n} ∈ U) ∧
      (∀ U : Ultrafilter ℕ, AvoidsDensityZero U → IsMaximalGood (ultrafilterGroup U)) ∧
      (∀ U₁ U₂ : Ultrafilter ℕ, AvoidsDensityZero U₁ → AvoidsDensityZero U₂ →
        ultrafilterGroup U₁ = ultrafilterGroup U₂ → U₁ = U₂)) ∧
    (Cardinal.mk {M : Subgroup (Equiv.Perm ℕ) // IsMaximalGood M} =
      (2 : Cardinal.{0}) ^ ((2 : Cardinal.{0}) ^ Cardinal.aleph0.{0})) ∧
    (∃ (M : Subgroup (Equiv.Perm ℕ)) (g₀ h : Equiv.Perm ℕ),
      IsMaximalGood M ∧ g₀ ∈ M ∧ (∀ n : ℕ, g₀ n ≠ n) ∧
      (∀ U : Ultrafilter ℕ, AvoidsDensityZero U → M ≠ ultrafilterGroup U) ∧
      HasDensityZero {n : ℕ | h n ≠ n} ∧
      (∀ U : Ultrafilter ℕ, AvoidsDensityZero U → h ∈ ultrafilterGroup U) ∧
      h ∉ M) :=
  ⟨part1, part2, part3, part4, part5⟩

end OMA_Helpers_mo_155661

theorem OMA.solution : type_of% @OMA.S_mo_155661.main :=
  OMA_Helpers_mo_155661.solution_aux
