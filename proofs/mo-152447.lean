import OMAStatements.S_mo_152447
import Mathlib

/-!
Bounded metric: `min (dist x y) 1`. Unbounded metric: the primitive `(n p + 1)`-th roots of unity
`ζ n` in `ℂ_p` are pairwise at distance `≥ 1` (a root of unity `η ≠ 1` of order prime to `p` has
`‖η - 1‖ = 1`, by the ultrametric inequality applied to `1 + η + ⋯ + η^(M-1) = 0`). So
`n ↦ i (ζ n)` is a closed embedding of `ℕ` into `G`, Tietze gives a continuous `g : G → ℝ` with
`g (i (ζ n)) = n`, and `dist x y + |g x - g y|` is a compatible metric unbounded on torsion.
Last part: with `a ≠ b`, the open sets `{a}ᶜ` and `{b}ᶜ` force `u n = a` and `u n = b` eventually.
-/

theorem OMA.solution : type_of% @OMA.S_mo_152447.main := by
  refine ⟨?_, ?_⟩
  · intro p hp G _ _ i hi
    have hC : ∀ d : G → G → ℝ, (∀ x y, 0 ≤ d x y) → (∀ x y, d x y = 0 ↔ x = y) →
        (∀ x y, d x y = d y x) → (∀ x y z, d x z ≤ d x y + d y z) →
        (∀ x, ∀ ε > 0, ∃ δ > 0, ∀ y, dist x y < δ → d x y < ε) →
        (∀ x, ∀ ε > 0, ∃ δ > 0, ∀ y, d x y < δ → dist x y < ε) →
        OMA.S_mo_152447.Compatible d := by
      intro d h1 h2 h3 h4 h5 h6
      unfold OMA.S_mo_152447.Compatible
      refine ⟨h1, h2, h3, h4, fun s => ?_⟩
      rw [Metric.isOpen_iff]
      constructor
      · intro hs x hx
        obtain ⟨ε, hε, hball⟩ := hs x hx
        obtain ⟨δ, hδ, hd⟩ := h6 x ε hε
        exact ⟨δ, hδ, fun y hy => hball (by rw [Metric.mem_ball, dist_comm]; exact hd y hy)⟩
      · intro hs x hx
        obtain ⟨ε, hε, hball⟩ := hs x hx
        obtain ⟨δ, hδ, hd⟩ := h5 x ε hε
        exact ⟨δ, hδ, fun y hy => hball y (hd y (by rw [dist_comm]; exact Metric.mem_ball.mp hy))⟩
    -- roots of unity
    have hn1 : ∀ (x : ℂ_[p]) (M : ℕ), M ≠ 0 → x ^ M = 1 → ‖x‖ = 1 := by
      intro x M hM h
      have h2 : ‖x ^ M‖ = ‖(1 : ℂ_[p])‖ := by rw [h]
      rw [norm_pow, norm_one] at h2
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hM).mp h2
    have L : ∀ (η : ℂ_[p]) (M : ℕ), η ^ M = 1 → ¬ p ∣ M → η ≠ 1 → 1 ≤ ‖η - 1‖ := by
      intro η M hM hpM hη
      by_contra hlt
      rw [not_le] at hlt
      have hM0 : M ≠ 0 := by
        rintro rfl
        exact hpM (dvd_zero p)
      have hη1 : ‖η‖ = 1 := hn1 η M hM0 hM
      have hpow : ∀ j : ℕ, ‖η ^ j - 1‖ < 1 := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          have e : η ^ (j + 1) - 1 = η * (η ^ j - 1) + (η - 1) := by ring
          rw [e]
          refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ hlt)
          rw [norm_mul, hη1, one_mul]
          exact ih
      have hsum : ∀ k : ℕ, ‖(∑ j ∈ Finset.range k, η ^ j) - (k : ℂ_[p])‖ < 1 := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          have e : (∑ j ∈ Finset.range (k + 1), η ^ j) - ((k + 1 : ℕ) : ℂ_[p]) =
              ((∑ j ∈ Finset.range k, η ^ j) - (k : ℂ_[p])) + (η ^ k - 1) := by
            rw [Finset.sum_range_succ]
            push_cast
            ring
          rw [e]
          exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ih (hpow k))
      have hgeom : ∑ j ∈ Finset.range M, η ^ j = 0 := by
        have h := geom_sum_mul η M
        rw [hM, sub_self] at h
        exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hη)
      have hMn : ‖((M : ℕ) : ℂ_[p])‖ = 1 := by
        rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]) M, norm_algebraMap',
          Padic.norm_natCast_eq_one_iff]
        exact (Nat.Prime.coprime_iff_not_dvd hp.out).mpr hpM
      have h3 := hsum M
      rw [hgeom, zero_sub, norm_neg, hMn] at h3
      exact lt_irrefl _ h3
    have L' : ∀ (x y : ℂ_[p]) (M : ℕ), x ^ M = 1 → y ^ M = 1 → ¬ p ∣ M → x ≠ y →
        1 ≤ ‖x - y‖ := by
      intro x y M hx hy hpM hxy
      have hM0 : M ≠ 0 := by
        rintro rfl
        exact hpM (dvd_zero p)
      have hy0 : y ≠ 0 := by
        rintro rfl
        rw [zero_pow hM0] at hy
        exact zero_ne_one hy
      have hny : ‖y‖ = 1 := hn1 y M hM0 hy
      have e : x - y = (x * y⁻¹ - 1) * y := by
        rw [sub_mul, mul_assoc, inv_mul_cancel₀ hy0, mul_one, one_mul]
      rw [e, norm_mul, hny, mul_one]
      apply L (x * y⁻¹) M _ hpM
      · intro h
        apply hxy
        calc x = x * y⁻¹ * y := by rw [mul_assoc, inv_mul_cancel₀ hy0, mul_one]
          _ = y := by rw [h, one_mul]
      · rw [mul_pow, inv_pow, hx, hy, inv_one, mul_one]
    have hroot : ∀ n : ℕ, ∃ ζ : ℂ_[p], IsPrimitiveRoot ζ (n * p + 1) := by
      intro n
      have : NeZero (((n * p + 1 : ℕ)) : ℂ_[p]) := ⟨Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)⟩
      exact HasEnoughRootsOfUnity.exists_primitiveRoot _ _
    choose ζ hζ using hroot
    let u : ℕ → (PadicComplex p)ˣ := fun n =>
      Units.mk0 (ζ n) ((hζ n).ne_zero (Nat.succ_ne_zero _))
    have hu_pow : ∀ n, u n ^ (n * p + 1) = 1 := fun n =>
      Units.ext (by
        rw [Units.val_pow_eq_pow_val, Units.val_one]
        exact (hζ n).pow_eq_one)
    have hsep : Pairwise fun a b => 1 ≤ dist ((Units.val ∘ u) a) ((Units.val ∘ u) b) := by
      intro a b hab
      show 1 ≤ dist (ζ a) (ζ b)
      rw [dist_eq_norm]
      apply L' (ζ a) (ζ b) ((a * p + 1) * (b * p + 1))
      · rw [pow_mul, (hζ a).pow_eq_one, one_pow]
      · rw [pow_mul', (hζ b).pow_eq_one, one_pow]
      · intro h
        rcases (Nat.Prime.dvd_mul hp.out).mp h with h | h <;>
          exact hp.out.not_dvd_one ((Nat.dvd_add_right (dvd_mul_left p _)).mp h)
      · intro h
        apply hab
        have h2 : IsPrimitiveRoot (ζ a) (b * p + 1) := h ▸ hζ b
        have h3 := (hζ a).unique h2
        exact Nat.eq_of_mul_eq_mul_right hp.out.pos (Nat.add_right_cancel h3)
    have hvu : Topology.IsClosedEmbedding (Units.val ∘ u) :=
      Metric.isClosedEmbedding_of_pairwise_le_dist one_pos hsep
    have hcl : IsClosedMap u := fun A _ => by
      have h1 := (hvu.isClosedMap A (isClosed_discrete A)).preimage Units.continuous_val
      rwa [Set.image_comp, Set.preimage_image_eq _ Units.val_injective] at h1
    have hu : Topology.IsClosedEmbedding u :=
      Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
        continuous_of_discreteTopology
        (fun a b h => hvu.injective (congrArg Units.val h)) hcl
    have he : Topology.IsClosedEmbedding (i ∘ u) := hi.comp hu
    let f0 : C(ℕ, ℝ) := ⟨fun n => (n : ℝ), continuous_of_discreteTopology⟩
    obtain ⟨g, hg⟩ := ContinuousMap.exists_extension' he f0
    refine ⟨⟨fun x y => min (dist x y) 1, hC _ ?_ ?_ ?_ ?_ ?_ ?_, fun x => min_le_right _ _⟩,
      ⟨fun x y => dist x y + |g x - g y|, hC _ ?_ ?_ ?_ ?_ ?_ ?_, fun B => ?_⟩⟩
    · exact fun x y => le_min dist_nonneg zero_le_one
    · intro x y
      constructor
      · intro h
        apply dist_eq_zero.mp
        rcases min_cases (dist x y) 1 with ⟨hm, -⟩ | ⟨hm, -⟩
        · rw [← hm]
          exact h
        · rw [hm] at h
          exact absurd h one_ne_zero
      · rintro rfl
        simp
    · intro x y
      rw [dist_comm]
    · intro x y z
      rcases min_cases (dist x y) 1 with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
      rcases min_cases (dist y z) 1 with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
      rcases min_cases (dist x z) 1 with ⟨h3, h3'⟩ | ⟨h3, h3'⟩ <;>
      linarith [dist_triangle x y z, dist_nonneg (x := x) (y := y), dist_nonneg (x := y) (y := z)]
    · intro x ε hε
      exact ⟨ε, hε, fun y hy => lt_of_le_of_lt (min_le_left _ _) hy⟩
    · intro x ε hε
      refine ⟨min ε 1, lt_min hε one_pos, fun y hy => ?_⟩
      exact not_le.mp fun h => absurd hy (not_lt.mpr (min_le_min h le_rfl))
    · exact fun x y => add_nonneg dist_nonneg (abs_nonneg _)
    · intro x y
      constructor
      · intro h
        apply dist_eq_zero.mp
        linarith [dist_nonneg (x := x) (y := y), abs_nonneg (g x - g y)]
      · rintro rfl
        simp
    · intro x y
      rw [dist_comm, abs_sub_comm]
    · intro x y z
      linarith [dist_triangle x y z, abs_sub_le (g x) (g y) (g z)]
    · intro x ε hε
      obtain ⟨δ, hδ, hgδ⟩ := Metric.continuous_iff.mp g.continuous x (ε / 2) (half_pos hε)
      refine ⟨min δ (ε / 2), lt_min hδ (half_pos hε), fun y hy => ?_⟩
      have h1 := hgδ y (by rw [dist_comm]; exact lt_of_lt_of_le hy (min_le_left _ _))
      rw [Real.dist_eq, abs_sub_comm] at h1
      have h2 := lt_of_lt_of_le hy (min_le_right _ _)
      show dist x y + |g x - g y| < ε
      linarith
    · intro x ε hε
      exact ⟨ε, hε, fun y hy => lt_of_le_of_lt (le_add_of_nonneg_right (abs_nonneg _)) hy⟩
    · obtain ⟨n, hn⟩ := exists_nat_gt (B + |g 1|)
      refine ⟨i (u n), ⟨n * p + 1, Nat.succ_pos _, ?_⟩, ?_⟩
      · rw [← map_pow, hu_pow n, map_one]
      · have hgn : g (i (u n)) = (n : ℝ) := congrFun hg n
        show B < dist (i (u n)) 1 + |g (i (u n)) - g 1|
        rw [hgn]
        linarith [dist_nonneg (x := i (u n)) (y := 1), le_abs_self ((n : ℝ) - g 1),
          le_abs_self (g 1)]
  · intro X _ _ u hU
    obtain ⟨a, b, hab⟩ := exists_pair_ne X
    have hne : ∀ c : X, ({c}ᶜ : Set X) ≠ Set.univ := by
      intro c h
      have hc : c ∈ ({c}ᶜ : Set X) := h ▸ Set.mem_univ c
      exact hc (Set.mem_singleton c)
    have h1 := hU {b}ᶜ isClosed_singleton.isOpen_compl (hne b)
    have h2 := hU {a}ᶜ isClosed_singleton.isOpen_compl (hne a)
    obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
    exact hab ((Set.mem_singleton_iff.mp (Set.notMem_compl_iff.mp hn2)).symm.trans
      (Set.mem_singleton_iff.mp (Set.notMem_compl_iff.mp hn1)))
