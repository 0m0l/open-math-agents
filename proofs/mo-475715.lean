import OMAStatements.S_mo_475715
import Mathlib

/-!
# Proof of mo-475715: Root-based link invariants on a thickened surface

We prove all four parts of `OMA.S_mo_475715.main`:
1. Invariance of `rootInvariant X L` under ambient homeomorphisms `h : X ≃ₜ Y` with `h '' L = L'`.
2. Reduction of `rootInvariant ThickenedAnnulus L` to the existence of a continuous `m`-th root of
   `angularCoord` on `L`, via real lifting of circle maps and homotopy lifting for `unitInterval × Z`.
3. Construction of an explicit topological embedding `linkEmbed w : Fin k × Circle → ThickenedAnnulus`
   with angular coordinate `t ^ w i` on component `i`, using disjoint thickness bands and the
   `(re, im)` coordinates of `t : Circle` for injectivity.
4. Exact computation `rootInvariant ThickenedAnnulus (Set.range (linkEmbed w)) = {m | 0 < m ∧ ∀ i, m ∣ w i}`.
-/

namespace MO475715Proof

open OMA.S_mo_475715

/-! ### Part 0: Elementary lifting lemmas for `Circle.exp` -/

private lemma circle_exp_pow (x : ℝ) (n : ℕ) : Circle.exp x ^ n = Circle.exp ((n : ℝ) * x) := by
  apply Subtype.ext
  change (Complex.exp (x * Complex.I)) ^ n = Complex.exp (↑((n : ℝ) * x) * Complex.I)
  rw [← Complex.exp_nat_mul]
  congr 1; push_cast; ring

private lemma circle_exp_zpow (x : ℝ) (n : ℤ) : Circle.exp x ^ n = Circle.exp ((n : ℝ) * x) := by
  apply Subtype.ext
  change (Complex.exp (x * Complex.I)) ^ n = Complex.exp (↑((n : ℝ) * x) * Complex.I)
  rw [← Complex.exp_int_mul]
  congr 1; push_cast; ring

private lemma circle_norm_coe (z : Circle) : ‖(z : ℂ)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp z.2

private lemma coe_mem_slitPlane_of_ne_neg_one {z : Circle} (hz : z ≠ -1) :
    (z : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra h
  push Not at h
  have hnorm : ‖(z : ℂ)‖ = 1 := circle_norm_coe z
  have hsq : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    have := congrArg (fun r : ℝ => r ^ 2) hnorm
    rw [Complex.sq_norm, Complex.normSq_apply] at this
    simpa [sq] using this
  have hre : (z : ℂ).re = -1 := by nlinarith [h.1, h.2]
  apply hz
  apply Subtype.ext
  apply Complex.ext
  · simpa using hre
  · simpa using h.2

private lemma circle_exp_arg (z : Circle) :
    Circle.exp (Complex.arg (z : ℂ)) = z := by
  apply Subtype.ext
  have h := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
  have hnorm : ‖(z : ℂ)‖ = 1 := circle_norm_coe z
  rw [hnorm, Complex.ofReal_one, one_mul] at h
  exact (show (Complex.exp (Complex.arg (z : ℂ) * Complex.I)) = (z : ℂ) from h)

private lemma continuous_arg_of_ne_neg_one {Z : Type*} [TopologicalSpace Z]
    (q : C(Z, Circle)) (hq : ∀ z, q z ≠ -1) :
    Continuous (fun z => Complex.arg (q z : ℂ)) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  have hslit := coe_mem_slitPlane_of_ne_neg_one (hq z)
  exact (Complex.continuousAt_arg hslit).comp
    (continuous_subtype_val.comp q.continuous).continuousAt (f := fun z => (q z : ℂ))

/-- Uniqueness of continuous real lifts of a `Circle`-valued map on a preconnected space. -/
private lemma eq_of_circle_exp_eq_of_eq_at {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {f g : C(X, ℝ)} (hexp : ∀ x, Circle.exp (f x) = Circle.exp (g x))
    {x₀ : X} (h0 : f x₀ = g x₀) : f = g := by
  ext x
  have hmem : ∀ y, (f y - g y) / (2 * Real.pi) ∈ Set.range (Int.cast : ℤ → ℝ) := by
    intro y
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.mp (hexp y)
    refine ⟨n, ?_⟩
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    field_simp [hpi]
    linarith
  have hcont : Continuous (fun y => (f y - g y) / (2 * Real.pi)) :=
    (f.continuous.sub g.continuous).div_const (2 * Real.pi)
  have hpre : IsPreconnected (Set.range (fun y => (f y - g y) / (2 * Real.pi))) :=
    isPreconnected_range hcont
  have hsub : ∀ a b : ℤ, (a : ℝ) ≠ (b : ℝ) → 1 ≤ |(a : ℝ) - (b : ℝ)| := by
    intro a b hab
    have hne : a - b ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hab)
    have : (1 : ℤ) ≤ |a - b| := Int.one_le_abs hne
    exact_mod_cast this
  have hconst : (f x - g x) / (2 * Real.pi) = (f x₀ - g x₀) / (2 * Real.pi) := by
    by_contra hne
    obtain ⟨a, ha⟩ := hmem x
    obtain ⟨b, hb⟩ := hmem x₀
    have hab : (a : ℝ) ≠ (b : ℝ) := by rwa [ha, hb]
    have hopen : IsOpen (Set.Iio ((min (a : ℝ) b) + 1 / 2)) := isOpen_Iio
    have hopen2 : IsOpen (Set.Ioi ((min (a : ℝ) b) + 1 / 2)) := isOpen_Ioi
    have hcover : Set.range (fun y => (f y - g y) / (2 * Real.pi)) ⊆
        Set.Iio ((min (a : ℝ) b) + 1 / 2) ∪ Set.Ioi ((min (a : ℝ) b) + 1 / 2) := by
      rintro _ ⟨y, rfl⟩
      obtain ⟨c, hc⟩ := hmem y
      change (f y - g y) / (2 * Real.pi) ∈ _
      rw [← hc]
      by_cases hle : c ≤ min a b
      · left; change (c : ℝ) < min (a : ℝ) b + 1 / 2
        have : (c : ℝ) ≤ min (a : ℝ) b := by exact_mod_cast hle
        linarith
      · right; change _ < (c : ℝ)
        have hgt : min a b + 1 ≤ c := by omega
        have : min (a : ℝ) b + 1 ≤ (c : ℝ) := by exact_mod_cast hgt
        linarith
    have hdisj : Disjoint (Set.Iio ((min (a : ℝ) b) + 1 / 2)) (Set.Ioi ((min (a : ℝ) b) + 1 / 2)) :=
      Set.disjoint_left.mpr fun r h1 h2 => lt_asymm (Set.mem_Iio.mp h1) (Set.mem_Ioi.mp h2)
    have hnon1 : (Set.range (fun y => (f y - g y) / (2 * Real.pi)) ∩
        Set.Iio ((min (a : ℝ) b) + 1 / 2)).Nonempty := by
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · refine ⟨(a : ℝ), ⟨x, ha.symm⟩, ?_⟩
        change (a : ℝ) < _
        rw [min_eq_left hlt.le]; linarith
      · refine ⟨(b : ℝ), ⟨x₀, hb.symm⟩, ?_⟩
        change (b : ℝ) < _
        rw [min_eq_right hgt.le]; linarith
    have hnon2 : (Set.range (fun y => (f y - g y) / (2 * Real.pi)) ∩
        Set.Ioi ((min (a : ℝ) b) + 1 / 2)).Nonempty := by
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · refine ⟨(b : ℝ), ⟨x₀, hb.symm⟩, ?_⟩
        change _ < (b : ℝ)
        rw [min_eq_left hlt.le]
        linarith [hsub b a hlt.ne', abs_of_pos (sub_pos.mpr hlt)]
      · refine ⟨(a : ℝ), ⟨x, ha.symm⟩, ?_⟩
        change _ < (a : ℝ)
        rw [min_eq_right hgt.le]
        linarith [hsub a b hgt.ne', abs_of_pos (sub_pos.mpr hgt)]
    obtain ⟨r, _, hr1, hr2⟩ := hpre _ _ hopen hopen2 hcover hnon1 hnon2
    exact Set.disjoint_left.mp hdisj hr1 hr2
  rw [h0, sub_self, zero_div] at hconst
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have := (div_eq_zero_iff.mp hconst).resolve_right hpi
  linarith

/-- Local lift of `q : C(unitInterval × Z, Circle)` over `unitInterval × U` for a uniform
partition of `unitInterval` into `N` equal subintervals. -/
private lemma lift_on_partition {Z : Type*} [TopologicalSpace Z]
    (q : C(unitInterval × Z, Circle)) (hq0 : ∀ z, q (0, z) = 1) (U : Set Z) (N : ℕ) (hN : 0 < N)
    (hstep : ∀ (j : ℕ) (hj : j < N) (t : unitInterval) (w : Z),
      w ∈ U →
      (j : ℝ) / N ≤ (t : ℝ) → (t : ℝ) ≤ (j + 1 : ℝ) / N →
      q (t, w) * (q (⟨(j : ℝ) / N, by positivity, by
        rw [div_le_one (by positivity)]; exact_mod_cast hj.le⟩, w))⁻¹ ≠ -1) :
    ∃ Φ : C(unitInterval × U, ℝ),
      (∀ w : U, Φ (0, w) = 0) ∧
      (∀ p : unitInterval × U, Circle.exp (Φ p) = q (p.1, p.2.1)) := by
  let pt : ∀ j : ℕ, j ≤ N → unitInterval := fun j hj =>
    ⟨(j : ℝ) / N, by positivity, by rw [div_le_one (by positivity)]; exact_mod_cast hj⟩
  suffices h : ∀ k (hk : k ≤ N),
      ∃ φ : C(({t : unitInterval // (t : ℝ) ≤ (k : ℝ) / N} × U), ℝ),
        (∀ w : U, φ (⟨0, by positivity⟩, w) = 0) ∧
        (∀ p, Circle.exp (φ p) = q (p.1.1, p.2.1)) by
    obtain ⟨φ, hφ0, hφe⟩ := h N le_rfl
    let e : unitInterval × U → {t : unitInterval // (t : ℝ) ≤ (N : ℝ) / N} × U :=
      fun p => (⟨p.1, by rw [div_self (by positivity)]; exact p.1.2.2⟩, p.2)
    have he : Continuous e :=
      (Continuous.subtype_mk continuous_fst _).prodMk continuous_snd
    exact ⟨φ.comp ⟨e, he⟩, fun w => hφ0 w, fun p => hφe (e p)⟩
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨⟨fun _ => 0, continuous_const⟩, fun _ => rfl, ?_⟩
    intro p
    have ht : p.1.1 = 0 := Subtype.ext (le_antisymm (by simpa using p.1.2) p.1.1.2.1)
    rw [ht, hq0 p.2.1]
    exact Circle.exp_zero
  | succ k ih =>
    intro hk
    have hkN : k < N := Nat.lt_of_succ_le hk
    obtain ⟨φ, hφ0, hφe⟩ := ih hkN.le
    let t_k : unitInterval := pt k hkN.le
    let S₁ : Set ({t : unitInterval // (t : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / N} × U) :=
      {p | (p.1.1 : ℝ) ≤ (k : ℝ) / N}
    let S₂ : Set ({t : unitInterval // (t : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / N} × U) :=
      {p | (k : ℝ) / N ≤ (p.1.1 : ℝ)}
    have hS₁ : IsClosed S₁ := isClosed_le (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)) continuous_const
    have hS₂ : IsClosed S₂ := isClosed_le continuous_const (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst))
    have hcov : S₁ ∪ S₂ = Set.univ := by
      ext p; simp only [S₁, S₂, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact le_total _ _
    let f₁ : S₁ → ℝ := fun p => φ (⟨p.1.1.1, p.2⟩, p.1.2)
    let f₂ : S₂ → ℝ := fun p =>
      φ (⟨t_k, le_rfl⟩, p.1.2) + Complex.arg ((q (p.1.1.1, p.1.2.1) * (q (t_k, p.1.2.1))⁻¹ : Circle) : ℂ)
    have hf₁ : Continuous f₁ :=
      φ.continuous.comp ((Continuous.subtype_mk
        (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
        _).prodMk (continuous_snd.comp continuous_subtype_val))
    have hf₂ : Continuous f₂ := by
      have hterm1 : Continuous (fun p : S₂ => φ (⟨t_k, le_rfl⟩, p.1.2)) :=
        φ.continuous.comp (continuous_const.prodMk (continuous_snd.comp continuous_subtype_val))
      have hqmap : Continuous (fun p : S₂ => q (p.1.1.1, p.1.2.1) * (q (t_k, p.1.2.1))⁻¹) := by
        have h1 : Continuous (fun p : S₂ => q (p.1.1.1, p.1.2.1)) :=
          q.continuous.comp ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prodMk
            (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))
        have h2 : Continuous (fun p : S₂ => (q (t_k, p.1.2.1))⁻¹) :=
          (q.continuous.comp (continuous_const.prodMk
            (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))).inv
        exact h1.mul h2
      have hne : ∀ p : S₂, q (p.1.1.1, p.1.2.1) * (q (t_k, p.1.2.1))⁻¹ ≠ -1 := fun p =>
        hstep k hkN p.1.1.1 p.1.2.1 p.1.2.2 p.2 (by simpa [Nat.cast_add, Nat.cast_one] using p.1.1.2)
      exact hterm1.add (continuous_arg_of_ne_neg_one ⟨_, hqmap⟩ hne)
    have hagree : ∀ p (h1 : p ∈ S₁) (h2 : p ∈ S₂), f₁ ⟨p, h1⟩ = f₂ ⟨p, h2⟩ := by
      intro p h1 h2
      have htk : p.1.1 = t_k := Subtype.ext (le_antisymm h1 h2)
      simp [f₁, f₂, htk, Complex.arg_one]
    let g : {t : unitInterval // (t : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / N} × U → ℝ :=
      fun p => if hp : p ∈ S₁ then f₁ ⟨p, hp⟩
        else f₂ ⟨p, by change (k : ℝ) / N ≤ (p.1.1 : ℝ); exact le_of_not_ge (show ¬((p.1.1 : ℝ) ≤ (k : ℝ) / N) from hp)⟩
    have hg : Continuous g := by
      refine continuous_iff_isClosed.mpr fun C hC => ?_
      have heq : g ⁻¹' C = Subtype.val '' (f₁ ⁻¹' C) ∪ Subtype.val '' (f₂ ⁻¹' C) := by
        ext p
        constructor
        · intro hp
          by_cases h1 : p ∈ S₁
          · left; exact ⟨⟨p, h1⟩, by simpa [g, h1] using hp, rfl⟩
          · right; exact ⟨⟨p, by change (k : ℝ) / N ≤ (p.1.1 : ℝ); exact le_of_not_ge h1⟩, by simpa [g, h1] using hp, rfl⟩
        · rintro (⟨⟨p, h1⟩, hp, rfl⟩ | ⟨⟨p, h2⟩, hp, rfl⟩)
          · simpa [g, h1] using hp
          · by_cases h1 : p ∈ S₁
            · simpa [g, h1, hagree p h1 h2] using hp
            · simpa [g, h1] using hp
      rw [heq]
      exact (hS₁.isClosedEmbedding_subtypeVal.isClosedMap _ (hC.preimage hf₁)).union
        (hS₂.isClosedEmbedding_subtypeVal.isClosedMap _ (hC.preimage hf₂))
    refine ⟨⟨g, hg⟩, ?_, ?_⟩
    · intro w
      have h1 : ((⟨0, by positivity⟩ : {t : unitInterval // (t : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / N}), w) ∈ S₁ := by
        change (0 : ℝ) ≤ (k : ℝ) / N; positivity
      simp only [ContinuousMap.coe_mk, g, dif_pos h1, f₁]
      exact hφ0 w
    · intro p
      by_cases h1 : p ∈ S₁
      · simp only [ContinuousMap.coe_mk, g, dif_pos h1, f₁]
        exact hφe _
      · simp only [ContinuousMap.coe_mk, g, dif_neg h1, f₂]
        rw [Circle.exp_add, hφe, circle_exp_arg]
        rw [mul_comm (q (p.1.1, p.2.1)), ← mul_assoc, mul_inv_cancel, one_mul]

/-- Homotopy lifting to `ℝ`: any continuous `q : C(unitInterval × Z, Circle)` with `q (0, z) = 1`
lifts to a continuous `Φ : C(unitInterval × Z, ℝ)` with `Φ (0, z) = 0`. -/
private lemma lift_unitInterval_prod {Z : Type*} [TopologicalSpace Z]
    (q : C(unitInterval × Z, Circle)) (hq0 : ∀ z, q (0, z) = 1) :
    ∃ Φ : C(unitInterval × Z, ℝ),
      (∀ z, Φ (0, z) = 0) ∧ (∀ p, Circle.exp (Φ p) = q p) := by
  -- For each z₀ : Z, find an open neighborhood U z₀ and a partition size N z₀
  have hlocal : ∀ z₀ : Z, ∃ (U : Set Z) (N : ℕ), IsOpen U ∧ z₀ ∈ U ∧ 0 < N ∧
      ∀ (j : ℕ) (hj : j < N) (t : unitInterval) (w : Z),
        w ∈ U → (j : ℝ) / N ≤ (t : ℝ) → (t : ℝ) ≤ (j + 1 : ℝ) / N →
        q (t, w) * (q (⟨(j : ℝ) / N, by positivity, by
          rw [div_le_one (Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le j) hj))]
          exact_mod_cast hj.le⟩, w))⁻¹ ≠ -1 := by
    intro z₀
    let W : Set ((unitInterval × unitInterval) × Z) :=
      {p | q (p.1.1, p.2) * (q (p.1.2, p.2))⁻¹ ≠ -1}
    have hW : IsOpen W :=
      isOpen_ne.preimage ((q.continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).mul
        ((q.continuous.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)).inv))
    have hdiag : ∀ t : unitInterval, ∃ (δ : ℝ) (U : Set Z), 0 < δ ∧ IsOpen U ∧ z₀ ∈ U ∧
        ∀ s₁ s₂ : unitInterval, ∀ w ∈ U, |(s₁ : ℝ) - t| < δ → |(s₂ : ℝ) - t| < δ →
          q (s₁, w) * (q (s₂, w))⁻¹ ≠ -1 := by
      intro t
      have hmem : ((t, t), z₀) ∈ W := by
        simp only [W, Set.mem_ofPred_eq, mul_inv_cancel]
        intro h
        have := congrArg (fun z : Circle => (z : ℂ).re) h
        norm_num at this
      obtain ⟨V₁, V₂, hV₁, hV₂, htV₁, hz₀V₂, hsub⟩ := isOpen_prod_iff.mp hW (t, t) z₀ hmem
      obtain ⟨A, B, hA, hB, htA, htB, hAB⟩ := isOpen_prod_iff.mp hV₁ t t htV₁
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hA.inter hB) t ⟨htA, htB⟩
      refine ⟨δ, V₂, hδ, hV₂, hz₀V₂, fun s₁ s₂ w hw hs₁ hs₂ => ?_⟩
      have h1 : s₁ ∈ A := (hball (by simpa [Subtype.dist_eq, Real.dist_eq] using hs₁)).1
      have h2 : s₂ ∈ B := (hball (by simpa [Subtype.dist_eq, Real.dist_eq] using hs₂)).2
      exact hsub (show ((s₁, s₂), w) ∈ V₁ ×ˢ V₂ from ⟨hAB ⟨h1, h2⟩, hw⟩)
    choose δ U hδ hU hz₀U hprop using hdiag
    have hcov : (Set.univ : Set unitInterval) ⊆ ⋃ t : unitInterval, Metric.ball t (δ t / 2) := by
      intro t _
      exact Set.mem_iUnion.mpr ⟨t, Metric.mem_ball_self (by linarith [hδ t])⟩
    obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover
      (fun t => Metric.ball t (δ t / 2)) (fun _ => Metric.isOpen_ball) hcov
    have hFne : F.Nonempty := by
      have := hF (Set.mem_univ (0 : unitInterval))
      simp only [Set.mem_iUnion] at this
      obtain ⟨t, ht, _⟩ := this
      exact ⟨t, ht⟩
    let δ₀ : ℝ := F.inf' hFne (fun t => δ t / 2)
    have hδ₀ : 0 < δ₀ := (Finset.lt_inf'_iff hFne).mpr fun t _ => by linarith [hδ t]
    obtain ⟨N, hNgt⟩ := exists_nat_gt (1 / δ₀)
    have hNpos : 0 < N := by
      by_contra h
      push Not at h
      have : N = 0 := Nat.le_zero.mp h
      subst this
      simp at hNgt
      linarith [div_pos one_pos hδ₀]
    let U₀ : Set Z := ⋂ t ∈ F, U t
    have hU₀ : IsOpen U₀ := isOpen_biInter_finset fun t _ => hU t
    have hz₀U₀ : z₀ ∈ U₀ := Set.mem_iInter₂.mpr fun t _ => hz₀U t
    refine ⟨U₀, N, hU₀, hz₀U₀, hNpos, fun j hj s w hw hs1 hs2 => ?_⟩
    let sj : unitInterval := ⟨(j : ℝ) / N, by positivity, by
      rw [div_le_one (by positivity)]; exact_mod_cast hj.le⟩
    have hcovs := hF (Set.mem_univ sj)
    simp only [Set.mem_iUnion] at hcovs
    obtain ⟨t₀, ht₀F, hdist⟩ := hcovs
    have hδ₀le : δ₀ ≤ δ t₀ / 2 := Finset.inf'_le _ ht₀F
    have hinvN : (1 : ℝ) / N < δ₀ := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < N)]
      have h1 : 1 < (N : ℝ) * δ₀ := by
        have := (div_lt_iff₀ hδ₀).mp hNgt
        linarith
      linarith
    have hsj_dist : |(sj : ℝ) - t₀| < δ t₀ := by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at hdist
      linarith [hδ t₀]
    have hs_dist : |(s : ℝ) - t₀| < δ t₀ := by
      have hsj_s : |(s : ℝ) - sj| ≤ 1 / N := by
        rw [abs_le]
        have hposN : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
        constructor
        · change -(1 / (N : ℝ)) ≤ (s : ℝ) - (j : ℝ) / N; linarith
        · change (s : ℝ) - (j : ℝ) / N ≤ 1 / (N : ℝ)
          have : ((j : ℝ) + 1) / N = (j : ℝ) / N + 1 / N := add_div _ _ _
          linarith
      have htri : |(s : ℝ) - t₀| ≤ |(s : ℝ) - sj| + |(sj : ℝ) - t₀| := abs_sub_le _ _ _
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at hdist
      linarith
    exact hprop t₀ s sj w (Set.mem_iInter₂.mp hw t₀ ht₀F) hs_dist hsj_dist
  choose U N hU hmemU hNpos hstep using hlocal
  -- Build local lifts on unitInterval × U z₀
  have hlifts : ∀ z₀ : Z, ∃ φ : C(unitInterval × U z₀, ℝ),
      (∀ w : U z₀, φ (0, w) = 0) ∧ (∀ p : unitInterval × U z₀, Circle.exp (φ p) = q (p.1, p.2.1)) :=
    fun z₀ => lift_on_partition q hq0 (U z₀) (N z₀) (hNpos z₀) (hstep z₀)
  choose φ hφ0 hφe using hlifts
  -- Uniqueness on every fiber unitInterval × {w}
  have huniq : ∀ (z₁ z₂ : Z) (t : unitInterval) (w : Z) (h1 : w ∈ U z₁) (h2 : w ∈ U z₂),
      φ z₁ (t, ⟨w, h1⟩) = φ z₂ (t, ⟨w, h2⟩) := by
    intro z₁ z₂ t w h1 h2
    let f₁ : C(unitInterval, ℝ) := ⟨fun s => φ z₁ (s, ⟨w, h1⟩),
      (φ z₁).continuous.comp (continuous_id.prodMk continuous_const)⟩
    let f₂ : C(unitInterval, ℝ) := ⟨fun s => φ z₂ (s, ⟨w, h2⟩),
      (φ z₂).continuous.comp (continuous_id.prodMk continuous_const)⟩
    have := eq_of_circle_exp_eq_of_eq_at (f := f₁) (g := f₂)
      (fun s => by rw [show f₁ s = φ z₁ (s, ⟨w, h1⟩) from rfl, show f₂ s = φ z₂ (s, ⟨w, h2⟩) from rfl, hφe, hφe])
      (x₀ := 0)
      (by simp [f₁, f₂, hφ0])
    exact congrArg (fun g : C(unitInterval, ℝ) => g t) this
  let Φfun : unitInterval × Z → ℝ := fun p => φ p.2 (p.1, ⟨p.2, hmemU p.2⟩)
  have hΦeq : ∀ (z₀ : Z) (t : unitInterval) (w : Z) (hw : w ∈ U z₀),
      Φfun (t, w) = φ z₀ (t, ⟨w, hw⟩) := fun z₀ t w hw => huniq w z₀ t w (hmemU w) hw
  have hΦcont : Continuous Φfun := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    let V : Set (unitInterval × Z) := Set.univ ×ˢ U p.2
    have hVopen : IsOpen V := isOpen_univ.prod (hU p.2)
    have hpV : p ∈ V := ⟨Set.mem_univ _, hmemU p.2⟩
    let eV : V → unitInterval × U p.2 := fun x => (x.1.1, ⟨x.1.2, x.2.2⟩)
    have heV : Continuous eV :=
      (continuous_fst.comp continuous_subtype_val).prodMk
        (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _)
    have hcontV : ContinuousOn Φfun V := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : V.domRestrict Φfun = (φ p.2) ∘ eV := by
        ext x
        exact hΦeq p.2 x.1.1 x.1.2 x.2.2
      rw [this]
      exact (φ p.2).continuous.comp heV
    exact hcontV.continuousAt (hVopen.mem_nhds hpV)
  refine ⟨⟨Φfun, hΦcont⟩, fun z => hφ0 z ⟨z, hmemU z⟩, fun p => hφe p.2 (p.1, ⟨p.2, hmemU p.2⟩)⟩

/-- If `f₀` and `f₁` are homotopic `Circle`-valued maps and `f₀` has a continuous `m`-th root
(`0 < m`), then `f₁` also has a continuous `m`-th root. -/
private lemma homotopy_has_root {Z : Type*} [TopologicalSpace Z] {m : ℕ} (hm : 0 < m)
    {f₀ f₁ : C(Z, Circle)} (H : f₀.Homotopy f₁)
    (hg₀ : ∃ g : C(Z, Circle), ∀ z, g z ^ m = f₀ z) :
    ∃ g : C(Z, Circle), ∀ z, g z ^ m = f₁ z := by
  obtain ⟨g₀, hg₀⟩ := hg₀
  let q : C(unitInterval × Z, Circle) :=
    ⟨fun p => H p * (f₀ p.2)⁻¹, H.continuous.mul ((f₀.continuous.comp continuous_snd).inv)⟩
  have hq0 : ∀ z, q (0, z) = 1 := fun z => by
    change H (0, z) * (f₀ z)⁻¹ = 1
    rw [H.apply_zero, mul_inv_cancel]
  obtain ⟨Φ, _, hΦe⟩ := lift_unitInterval_prod q hq0
  let g₁ : C(Z, Circle) :=
    ⟨fun z => g₀ z * Circle.exp (Φ (1, z) / m),
      g₀.continuous.mul (Circle.exp.continuous.comp
        (((Φ.continuous.comp (continuous_const.prodMk continuous_id)).div_const m)))⟩
  refine ⟨g₁, fun z => ?_⟩
  change (g₀ z * Circle.exp (Φ (1, z) / m)) ^ m = f₁ z
  rw [mul_pow, hg₀ z, circle_exp_pow]
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [mul_div_cancel₀ _ hm', hΦe (1, z)]
  change f₀ z * (H (1, z) * (f₀ z)⁻¹) = f₁ z
  rw [H.apply_one]
  rw [mul_comm (f₁ z), ← mul_assoc, mul_inv_cancel, one_mul]

/-- Every continuous map `f : C(Circle, Circle)` decomposes as `u ↦ u ^ d * Circle.exp (φ u)`
for some `d : ℤ` and continuous `φ : C(Circle, ℝ)`. -/
private lemma circle_map_lift (f : C(Circle, Circle)) :
    ∃ (d : ℤ) (φ : C(Circle, ℝ)), ∀ u : Circle, f u = u ^ d * Circle.exp (φ u) := by
  let q : C(unitInterval × Unit, Circle) :=
    ⟨fun p => f (Circle.exp (2 * Real.pi * (p.1 : ℝ))) * (f 1)⁻¹,
      (f.continuous.comp (Circle.exp.continuous.comp
        (continuous_const.mul (continuous_subtype_val.comp continuous_fst)))).mul continuous_const⟩
  have hq0 : ∀ u : Unit, q (0, u) = 1 := fun _ => by
    simp [q, Circle.exp_zero]
  obtain ⟨Φ, hΦ0, hΦe⟩ := lift_unitInterval_prod q hq0
  have h1 : Circle.exp (Φ (1, ())) = 1 := by
    rw [hΦe]
    change f (Circle.exp (2 * Real.pi * 1)) * (f 1)⁻¹ = 1
    rw [mul_one, show Circle.exp (2 * Real.pi) = Circle.exp 0 from
      Circle.exp_eq_exp.mpr ⟨1, by ring⟩, Circle.exp_zero, mul_inv_cancel]
  obtain ⟨d, hd⟩ := Circle.exp_eq_exp.mp (h1.trans Circle.exp_zero.symm)
  have hd' : Φ (1, ()) = d * (2 * Real.pi) := by linarith
  -- Define ψ : unitInterval → ℝ by ψ(t) = Φ(t, ()) - d * (2 * π * t)
  let ψ : C(unitInterval, ℝ) :=
    ⟨fun t => Φ (t, ()) - (d : ℝ) * (2 * Real.pi * (t : ℝ)),
      (Φ.continuous.comp (continuous_id.prodMk continuous_const)).sub
        (continuous_const.mul (continuous_const.mul continuous_subtype_val))⟩
  have hψ01 : ψ 0 = ψ 1 := by
    change Φ (0, ()) - (d : ℝ) * (2 * Real.pi * 0) = Φ (1, ()) - (d : ℝ) * (2 * Real.pi * 1)
    rw [hΦ0 (), hd']
    ring
  -- Factor ψ through the quotient map p : unitInterval → Circle, t ↦ Circle.exp (2 * π * t)
  let p : C(unitInterval, Circle) :=
    ⟨fun t => Circle.exp (2 * Real.pi * (t : ℝ)),
      Circle.exp.continuous.comp (continuous_const.mul continuous_subtype_val)⟩
  have hp_surj : Function.Surjective p := by
    intro u
    let θ := Complex.arg (u : ℂ)
    have hθ : Circle.exp θ = u := circle_exp_arg u
    let s : ℝ := θ / (2 * Real.pi) - Int.floor (θ / (2 * Real.pi))
    have hs0 : 0 ≤ s := Int.fract_nonneg _
    have hs1 : s ≤ 1 := (Int.fract_lt_one _).le
    refine ⟨⟨s, hs0, hs1⟩, ?_⟩
    change Circle.exp (2 * Real.pi * s) = u
    rw [← hθ]
    refine Circle.exp_eq_exp.mpr ⟨-Int.floor (θ / (2 * Real.pi)), ?_⟩
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    push_cast
    simp only [s]
    field_simp [hpi]
    ring
  have hp_quot : Topology.IsQuotientMap p :=
    (p.continuous.isClosedMap).isQuotientMap p.continuous hp_surj
  have hψ_compat : ∀ t₁ t₂ : unitInterval, p t₁ = p t₂ → ψ t₁ = ψ t₂ := by
    intro t₁ t₂ hpt
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.mp hpt
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hdiff : (t₁ : ℝ) = (t₂ : ℝ) + n := by
      have : 2 * Real.pi * (t₁ : ℝ) = 2 * Real.pi * ((t₂ : ℝ) + n) := by linarith
      exact mul_left_cancel₀ hpi this
    have hn_cases : n = -1 ∨ n = 0 ∨ n = 1 := by
      have h1 : (0 : ℝ) ≤ t₁ := t₁.2.1
      have h2 : (t₁ : ℝ) ≤ 1 := t₁.2.2
      have h3 : (0 : ℝ) ≤ t₂ := t₂.2.1
      have h4 : (t₂ : ℝ) ≤ 1 := t₂.2.2
      have hlo : (-1 : ℝ) ≤ (n : ℝ) := by linarith
      have hhi : (n : ℝ) ≤ 1 := by linarith
      have hlo' : -1 ≤ n := by exact_mod_cast hlo
      have hhi' : n ≤ 1 := by exact_mod_cast hhi
      omega
    rcases hn_cases with rfl | rfl | rfl
    · have ht1 : t₁ = 0 := Subtype.ext (by change (t₁ : ℝ) = 0; push_cast at hdiff; linarith [t₁.2.1, t₂.2.2])
      have ht2 : t₂ = 1 := Subtype.ext (by change (t₂ : ℝ) = 1; push_cast at hdiff; linarith [t₁.2.1, t₂.2.2])
      rw [ht1, ht2, hψ01]
    · have : t₁ = t₂ := Subtype.ext (by push_cast at hdiff; linarith)
      rw [this]
    · have ht1 : t₁ = 1 := Subtype.ext (by change (t₁ : ℝ) = 1; push_cast at hdiff; linarith [t₁.2.2, t₂.2.1])
      have ht2 : t₂ = 0 := Subtype.ext (by change (t₂ : ℝ) = 0; push_cast at hdiff; linarith [t₁.2.2, t₂.2.1])
      rw [ht1, ht2, hψ01]
  let φ₀ : Circle → ℝ := fun u => ψ (hp_surj u).choose
  have hφ₀_comp : ∀ t : unitInterval, φ₀ (p t) = ψ t := fun t =>
    hψ_compat _ t (hp_surj (p t)).choose_spec
  have hφ₀_cont : Continuous φ₀ := hp_quot.continuous_iff.mpr (by
    simpa [Function.comp_def, hφ₀_comp] using ψ.continuous)
  let φ : C(Circle, ℝ) :=
    ⟨fun u => φ₀ u + Complex.arg (f 1 : ℂ), hφ₀_cont.add continuous_const⟩
  refine ⟨d, φ, fun u => ?_⟩
  obtain ⟨t, rfl⟩ := hp_surj u
  change f (p t) = p t ^ d * Circle.exp (φ₀ (p t) + Complex.arg (f 1 : ℂ))
  rw [hφ₀_comp t, Circle.exp_add, circle_exp_arg]
  change f (p t) = Circle.exp (2 * Real.pi * (t : ℝ)) ^ d *
    (Circle.exp (Φ (t, ()) - (d : ℝ) * (2 * Real.pi * (t : ℝ))) * f 1)
  rw [circle_exp_zpow, ← mul_assoc, ← Circle.exp_add]
  have harg : (d : ℝ) * (2 * Real.pi * (t : ℝ)) +
      (Φ (t, ()) - (d : ℝ) * (2 * Real.pi * (t : ℝ))) = Φ (t, ()) := by ring
  rw [harg, hΦe (t, ())]
  change f (p t) = f (p t) * (f 1)⁻¹ * f 1
  group

/-- `u ↦ u ^ n` has a continuous `m`-th root on `Circle` iff `m ∣ n` (for `0 < m`). -/
private lemma circle_pow_root_iff {m n : ℕ} (hm : 0 < m) :
    (∃ g : C(Circle, Circle), ∀ u : Circle, g u ^ m = u ^ n) ↔ m ∣ n := by
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨d, φ, hφ⟩ := circle_map_lift g
    let α : C(unitInterval, ℝ) :=
      ⟨fun t => (m : ℝ) * φ (Circle.exp (2 * Real.pi * (t : ℝ))) -
          ((n : ℤ) - (m : ℤ) * d : ℝ) * (2 * Real.pi * (t : ℝ)),
        (continuous_const.mul (φ.continuous.comp (Circle.exp.continuous.comp
          (continuous_const.mul continuous_subtype_val)))).sub
        (continuous_const.mul (continuous_const.mul continuous_subtype_val))⟩
    have hexp : ∀ t : unitInterval, Circle.exp (α t) = Circle.exp (α 0) := by
      intro t
      have hval : ∀ s : unitInterval, Circle.exp (α s) = 1 := by
        intro s
        set u := Circle.exp (2 * Real.pi * (s : ℝ))
        have h1 : g u ^ m = u ^ n := hg u
        rw [hφ u, mul_pow, circle_exp_pow] at h1
        have h2 : Circle.exp ((m : ℝ) * φ u) = u ^ ((n : ℤ) - (m : ℤ) * d) := by
          have : (u ^ d) ^ m * Circle.exp ((m : ℝ) * φ u) = u ^ n := h1
          calc Circle.exp ((m : ℝ) * φ u)
              = ((u ^ d) ^ m)⁻¹ * u ^ n := by rw [← this]; group
            _ = u ^ ((n : ℤ) - (m : ℤ) * d) := by
                rw [← zpow_natCast (u ^ d) m, ← zpow_mul, ← zpow_natCast u n, ← zpow_neg,
                  ← zpow_add]
                congr 1; ring
        have h3 : u ^ ((n : ℤ) - (m : ℤ) * d) =
            Circle.exp (((n : ℤ) - (m : ℤ) * d : ℝ) * (2 * Real.pi * (s : ℝ))) := by
          change Circle.exp (2 * Real.pi * (s : ℝ)) ^ ((n : ℤ) - (m : ℤ) * d) = _
          rw [circle_exp_zpow]
          congr 1; push_cast; ring
        rw [show α s = (m : ℝ) * φ u - ((n : ℤ) - (m : ℤ) * d : ℝ) * (2 * Real.pi * (s : ℝ)) from rfl,
          Circle.exp_sub, h2, h3, div_self']
      rw [hval t, hval 0]
    have hα_eq : α = ContinuousMap.const unitInterval (α 0) :=
      eq_of_circle_exp_eq_of_eq_at hexp rfl
    have h01 := congrArg (fun f : C(unitInterval, ℝ) => f 1) hα_eq
    have hexp01 : Circle.exp (2 * Real.pi * 1) = Circle.exp (2 * Real.pi * 0) :=
      Circle.exp_eq_exp.mpr ⟨1, by ring⟩
    simp only [α, ContinuousMap.coe_mk, ContinuousMap.const_apply, Set.Icc.coe_one,
      Set.Icc.coe_zero, mul_one, mul_zero] at h01
    rw [show Circle.exp (2 * Real.pi) = Circle.exp 0 from Circle.exp_eq_exp.mpr ⟨1, by ring⟩] at h01
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hzero : ((n : ℤ) - (m : ℤ) * d : ℝ) = 0 := by
      have : ((n : ℤ) - (m : ℤ) * d : ℝ) * (2 * Real.pi) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right hpi
    have hnd : (n : ℤ) = (m : ℤ) * d := by
      have : (n : ℤ) - (m : ℤ) * d = 0 := by exact_mod_cast hzero
      linarith
    have hd_nonneg : 0 ≤ d := by
      have : (0 : ℤ) ≤ (m : ℤ) * d := by rw [← hnd]; exact Int.natCast_nonneg n
      exact nonneg_of_mul_nonneg_right this (by exact_mod_cast hm)
    lift d to ℕ using hd_nonneg
    exact ⟨d, by exact_mod_cast hnd⟩
  · rintro ⟨q, rfl⟩
    refine ⟨⟨fun u => u ^ q, continuous_pow q⟩, fun u => ?_⟩
    change (u ^ q) ^ m = u ^ (m * q)
    rw [← pow_mul, mul_comm]

/-! ### Part 1: Ambient homeomorphism invariance -/

private lemma rootInvariant_homeomorph_eq {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (L : Set X) (L' : Set Y) (h : X ≃ₜ Y) (hL : h '' L = L') :
    rootInvariant X L = rootInvariant Y L' := by
  ext m
  constructor
  · rintro ⟨hm, hroot⟩
    refine ⟨hm, fun f => ?_⟩
    obtain ⟨g, hg⟩ := hroot (f.comp ⟨h, h.continuous⟩)
    have hmem : ∀ y : L', h.symm y.1 ∈ L := fun y => by
      have hy : y.1 ∈ h '' L := hL.symm ▸ y.2
      obtain ⟨x, hx, hxy⟩ := hy
      rw [← hxy]
      simpa using hx
    let e : C(L', L) := ⟨fun y => ⟨h.symm y.1, hmem y⟩,
      Continuous.subtype_mk (h.symm.continuous.comp continuous_subtype_val) hmem⟩
    refine ⟨g.comp e, fun y => ?_⟩
    change g (e y) ^ m = f y.1
    rw [hg (e y)]
    change f (h (h.symm y.1)) = f y.1
    simp
  · rintro ⟨hm, hroot⟩
    refine ⟨hm, fun f => ?_⟩
    obtain ⟨g, hg⟩ := hroot (f.comp ⟨h.symm, h.symm.continuous⟩)
    let e : C(L, L') := ⟨fun x => ⟨h x.1, hL ▸ Set.mem_image_of_mem h x.2⟩,
      Continuous.subtype_mk (h.continuous.comp continuous_subtype_val) _⟩
    refine ⟨g.comp e, fun x => ?_⟩
    change g (e x) ^ m = f x.1
    rw [hg (e x)]
    change f (h.symm (h x.1)) = f x.1
    simp

/-! ### Part 2: Reduction to angular coordinate on the thickened open annulus -/

private lemma rootInvariant_thickenedAnnulus_iff (L : Set ThickenedAnnulus) (m : ℕ) :
    m ∈ rootInvariant ThickenedAnnulus L ↔
      0 < m ∧ ∃ g : C(L, Circle), ∀ x : L, g x ^ m = angularCoord x.1 := by
  constructor
  · rintro ⟨hm, hroot⟩
    exact ⟨hm, hroot angularCoord⟩
  · rintro ⟨hm, g, hg⟩
    refine ⟨hm, fun f => ?_⟩
    let mid : Set.Ioo (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
    let ret : C(ThickenedAnnulus, Circle) :=
      ⟨fun p => f ((p.1.1, mid), 0),
        f.continuous.comp ((angularCoord.continuous.prodMk continuous_const).prodMk continuous_const)⟩
    let f₀ : C(Circle, Circle) :=
      ⟨fun u => f ((u, mid), 0),
        f.continuous.comp ((continuous_id.prodMk continuous_const).prodMk continuous_const)⟩
    obtain ⟨d, φ, hφ⟩ := circle_map_lift f₀
    -- f₀ ∘ angularCoord has an m-th root on L
    let g_ret : C(L, Circle) :=
      ⟨fun x => g x ^ d * Circle.exp (φ (angularCoord x.1) / m),
        (g.continuous.zpow d).mul (Circle.exp.continuous.comp
          ((φ.continuous.comp (angularCoord.continuous.comp continuous_subtype_val)).div_const m))⟩
    have hg_ret : ∀ x : L, g_ret x ^ m = (ret.comp (ContinuousMap.restrict L (ContinuousMap.id _))) x := by
      intro x
      change (g x ^ d * Circle.exp (φ (angularCoord x.1) / m)) ^ m = f ((x.1.1.1, mid), 0)
      rw [mul_pow, ← zpow_natCast (g x ^ d) m, ← zpow_mul, mul_comm d (m : ℤ),
        zpow_mul, zpow_natCast, hg x, circle_exp_pow]
      have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
      rw [mul_div_cancel₀ _ hm', ← hφ (angularCoord x.1)]
      rfl
    -- Deformation retraction homotopy from ret|_L to f|_L
    let hdef : unitInterval × L → ThickenedAnnulus := fun p =>
      ((p.2.1.1.1,
        ⟨(1 - (p.1 : ℝ)) * (1 / 2) + (p.1 : ℝ) * (p.2.1.1.2 : ℝ), by
          have ht0 : (0 : ℝ) ≤ p.1 := p.1.2.1
          have ht1 : (p.1 : ℝ) ≤ 1 := p.1.2.2
          have hr0 : (0 : ℝ) < p.2.1.1.2 := p.2.1.1.2.2.1
          have hr1 : (p.2.1.1.2 : ℝ) < 1 := p.2.1.1.2.2.2
          nlinarith,
          by
          have ht0 : (0 : ℝ) ≤ p.1 := p.1.2.1
          have ht1 : (p.1 : ℝ) ≤ 1 := p.1.2.2
          have hr0 : (0 : ℝ) < p.2.1.1.2 := p.2.1.1.2.2.1
          have hr1 : (p.2.1.1.2 : ℝ) < 1 := p.2.1.1.2.2.2
          nlinarith⟩),
       ⟨(p.1 : ℝ) * (p.2.1.2 : ℝ),
        mul_nonneg p.1.2.1 p.2.1.2.2.1,
        by nlinarith [p.1.2.1, p.1.2.2, p.2.1.2.2.1, p.2.1.2.2.2]⟩)
    have hhdef : Continuous hdef := by
      refine ((continuous_fst.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))).prodMk
        (Continuous.subtype_mk
          (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const).add
            ((continuous_subtype_val.comp continuous_fst).mul
              (continuous_subtype_val.comp (continuous_snd.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))))))
          _)).prodMk
        (Continuous.subtype_mk
          ((continuous_subtype_val.comp continuous_fst).mul
            (continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))))
          _)
    let H : (ret.comp (ContinuousMap.restrict L (ContinuousMap.id _))).Homotopy
        (f.comp ⟨Subtype.val, continuous_subtype_val⟩) :=
      { toFun := fun p => f (hdef p)
        continuous_toFun := f.continuous.comp hhdef
        map_zero_left := fun x => by
          apply congrArg f
          refine Prod.ext (Prod.ext rfl (Subtype.ext ?_)) (Subtype.ext ?_) <;> simp [hdef, mid]
        map_one_left := fun x => by
          apply congrArg f
          refine Prod.ext (Prod.ext rfl (Subtype.ext ?_)) (Subtype.ext ?_) <;> simp [hdef] }
    exact homotopy_has_root hm H ⟨g_ret, hg_ret⟩

/-! ### Part 3 & 4: Explicit embedded links with prescribed windings -/

private noncomputable def linkEmbed {k : ℕ} (w : Fin k → ℕ) : Fin k × Circle → ThickenedAnnulus := fun p =>
  let i := p.1
  let t := p.2
  have hre_abs : |(t : ℂ).re| ≤ 1 := by
    calc |(t : ℂ).re| ≤ ‖(t : ℂ)‖ := Complex.abs_re_le_norm _
      _ = 1 := circle_norm_coe t
  have him_abs : |(t : ℂ).im| ≤ 1 := by
    calc |(t : ℂ).im| ≤ ‖(t : ℂ)‖ := Complex.abs_im_le_norm _
      _ = 1 := circle_norm_coe t
  have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  ((t ^ w i,
    ⟨1 / 2 + (1 / 4) * (t : ℂ).re, by
      linarith [(abs_le.mp hre_abs).1],
      by linarith [(abs_le.mp hre_abs).2]⟩),
   ⟨((i.val : ℝ) + 1) / ((k : ℝ) + 1) + (1 / (4 * ((k : ℝ) + 1))) * (t : ℂ).im, by
      have hi0 : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
      have him1 : -1 ≤ (t : ℂ).im := (abs_le.mp him_abs).1
      rw [show ((i.val : ℝ) + 1) / ((k : ℝ) + 1) + (1 / (4 * ((k : ℝ) + 1))) * (t : ℂ).im =
          (4 * (i.val : ℝ) + 4 + (t : ℂ).im) / (4 * ((k : ℝ) + 1)) by field_simp]
      exact div_nonneg (by linarith) (by positivity),
    by
      have hi1 : (i.val : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast i.isLt
      have him2 : (t : ℂ).im ≤ 1 := (abs_le.mp him_abs).2
      rw [show ((i.val : ℝ) + 1) / ((k : ℝ) + 1) + (1 / (4 * ((k : ℝ) + 1))) * (t : ℂ).im =
          (4 * (i.val : ℝ) + 4 + (t : ℂ).im) / (4 * ((k : ℝ) + 1)) by field_simp]
      rw [div_le_one (by positivity)]
      linarith⟩)

private lemma continuous_linkEmbed {k : ℕ} (w : Fin k → ℕ) : Continuous (linkEmbed w) := by
  have hre : Continuous (fun p : Fin k × Circle => (p.2 : ℂ).re) :=
    Complex.continuous_re.comp (continuous_subtype_val.comp continuous_snd)
  have him : Continuous (fun p : Fin k × Circle => (p.2 : ℂ).im) :=
    Complex.continuous_im.comp (continuous_subtype_val.comp continuous_snd)
  have hang : Continuous (fun p : Fin k × Circle => p.2 ^ w p.1) := by
    refine continuous_prod_of_discrete_left.mpr fun i => ?_
    exact continuous_pow (w i)
  have hcenter : Continuous (fun p : Fin k × Circle => ((p.1.val : ℝ) + 1) / ((k : ℝ) + 1)) :=
    (continuous_of_discreteTopology (f := fun i : Fin k => ((i.val : ℝ) + 1) / ((k : ℝ) + 1))).comp continuous_fst
  refine (hang.prodMk
    (Continuous.subtype_mk (continuous_const.add (continuous_const.mul hre)) _)).prodMk
    (Continuous.subtype_mk (hcenter.add (continuous_const.mul him)) _)

private lemma injective_linkEmbed {k : ℕ} (w : Fin k → ℕ) : Function.Injective (linkEmbed w) := by
  rintro ⟨i₁, t₁⟩ ⟨i₂, t₂⟩ h
  have hrad : (t₁ : ℂ).re = (t₂ : ℂ).re := by
    have := congrArg (fun p : ThickenedAnnulus => (p.1.2 : ℝ)) h
    simp only [linkEmbed] at this
    linarith
  have hthick : ((i₁.val : ℝ) + 1) / ((k : ℝ) + 1) + (1 / (4 * ((k : ℝ) + 1))) * (t₁ : ℂ).im =
      ((i₂.val : ℝ) + 1) / ((k : ℝ) + 1) + (1 / (4 * ((k : ℝ) + 1))) * (t₂ : ℂ).im := by
    have := congrArg (fun p : ThickenedAnnulus => (p.2 : ℝ)) h
    simpa [linkEmbed] using this
  have hpos : (0 : ℝ) < 4 * ((k : ℝ) + 1) := by positivity
  have hmul : 4 * (i₁.val : ℝ) + (t₁ : ℂ).im = 4 * (i₂.val : ℝ) + (t₂ : ℂ).im := by
    have := congrArg (fun r : ℝ => r * (4 * ((k : ℝ) + 1))) hthick
    field_simp [hpos.ne'] at this
    linarith
  have him1 : |(t₁ : ℂ).im| ≤ 1 := by
    calc |(t₁ : ℂ).im| ≤ ‖(t₁ : ℂ)‖ := Complex.abs_im_le_norm _
      _ = 1 := circle_norm_coe t₁
  have him2 : |(t₂ : ℂ).im| ≤ 1 := by
    calc |(t₂ : ℂ).im| ≤ ‖(t₂ : ℂ)‖ := Complex.abs_im_le_norm _
      _ = 1 := circle_norm_coe t₂
  have hi : i₁ = i₂ := by
    apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (i₁.val : ℝ) + 1 ≤ (i₂.val : ℝ) := by exact_mod_cast hlt
      linarith [(abs_le.mp him1).2, (abs_le.mp him2).1]
    · have : (i₂.val : ℝ) + 1 ≤ (i₁.val : ℝ) := by exact_mod_cast hgt
      linarith [(abs_le.mp him1).1, (abs_le.mp him2).2]
  subst hi
  have him : (t₁ : ℂ).im = (t₂ : ℂ).im := by linarith
  have ht : t₁ = t₂ := Subtype.ext (Complex.ext hrad him)
  exact Prod.ext rfl ht

private lemma isEmbedding_linkEmbed {k : ℕ} (w : Fin k → ℕ) :
    Topology.IsEmbedding (linkEmbed w) :=
  ((continuous_linkEmbed w).isClosedEmbedding (injective_linkEmbed w)).isEmbedding

private lemma rootInvariant_linkEmbed {k : ℕ} (w : Fin k → ℕ) :
    rootInvariant ThickenedAnnulus (Set.range (linkEmbed w)) =
      {m : ℕ | 0 < m ∧ ∀ i : Fin k, m ∣ w i} := by
  ext m
  rw [rootInvariant_thickenedAnnulus_iff]
  simp only [Set.mem_ofPred_eq]
  apply and_congr_right
  intro hm
  let e : Fin k × Circle ≃ₜ Set.range (linkEmbed w) :=
    (isEmbedding_linkEmbed w).toHomeomorph
  constructor
  · rintro ⟨g, hg⟩ i
    let gi : C(Circle, Circle) :=
      ⟨fun t => g (e (i, t)),
        g.continuous.comp (e.continuous.comp (continuous_const.prodMk continuous_id))⟩
    refine (circle_pow_root_iff hm).mp ⟨gi, fun t => ?_⟩
    change g (e (i, t)) ^ m = t ^ w i
    rw [hg (e (i, t))]
    rfl
  · intro hdiv
    have hex : ∀ i : Fin k, ∃ gi : C(Circle, Circle), ∀ t : Circle, gi t ^ m = t ^ w i :=
      fun i => (circle_pow_root_iff hm).mpr (hdiv i)
    choose gi hgi using hex
    let g_dom : C(Fin k × Circle, Circle) :=
      ⟨fun p => gi p.1 p.2, continuous_prod_of_discrete_left.mpr fun i => (gi i).continuous⟩
    refine ⟨g_dom.comp ⟨e.symm, e.symm.continuous⟩, fun x => ?_⟩
    obtain ⟨⟨i, t⟩, hit⟩ := e.surjective x
    rw [← hit]
    change g_dom (e.symm (e (i, t))) ^ m = angularCoord (e (i, t)).1
    rw [e.symm_apply_apply]
    exact hgi i t

end MO475715Proof

theorem OMA.solution : type_of% @OMA.S_mo_475715.main :=
  ⟨fun _ _ _ _ L L' h hL => MO475715Proof.rootInvariant_homeomorph_eq L L' h hL,
   fun L m => MO475715Proof.rootInvariant_thickenedAnnulus_iff L m,
   fun _ w => ⟨MO475715Proof.linkEmbed w,
               MO475715Proof.isEmbedding_linkEmbed w,
               fun _ _ => rfl,
               MO475715Proof.rootInvariant_linkEmbed w⟩⟩
