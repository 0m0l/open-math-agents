import OMAReductions.R_wp_fatou_conjecture_R2

/-!
# Fatou conjecture: centers, the disk `‖c‖ < 1/4`, and the recurrence split

This reduces `wp-fatou-conjecture.R2.H2`, density of hyperbolic parameters in the interior of
the Mandelbrot set, to two cases. Two families of parameters are handled unconditionally.

* **The disk `‖c‖ < 1/4`.** Set `r = 1/4 + ‖c‖ < 1/2`. The closed disk of radius `r` is mapped
  into itself by `z ↦ z ^ 2 + c`, and on it the map is `2r`-Lipschitz with `2r < 1`. So the
  critical orbit is Cauchy and converges to a fixed point `z` with `‖z‖ ≤ r`, whose multiplier
  `2z` has norm `≤ 2r < 1`. Every such parameter is hyperbolic.
* **Preperiodic recurrent orbits are centers.** Suppose `0` is a cluster point of the critical
  orbit and the orbit is eventually periodic (`f^[j + p] 0 = f^[j] 0` with `p > 0`). The tail of
  the orbit lies in the finite, closed cycle `{f^[j + i] 0 | i < p}`, so `0` lies on that cycle.
  Then `f^[p] 0 = 0`, and since `f' 0 = 0` the chain rule gives multiplier `0`. The cycle is
  superattracting and the parameter is hyperbolic.

What is left is split by whether `0` is a cluster point of the critical orbit.

* `H1`: recurrent critical orbits that are not eventually periodic, with `1/4 ≤ ‖c‖`.
* `H2`: non-recurrent critical orbits, with `1/4 ≤ ‖c‖`.
-/

namespace OMA.R_wp_fatou_conjecture_R2_H2_R1

open OMA.S_wp_fatou_conjecture
open Filter Topology Bornology

/-- Recurrent case: `0` is a cluster point of the critical orbit, the orbit is not eventually
periodic, and `1/4 ≤ ‖c‖`. -/
def H1 : Prop :=
  ∀ c : ℂ, c ∈ interior {u : ℂ | IsBounded (Set.range fun k => (quadMap u)^[k] 0)} →
    1 / 4 ≤ ‖c‖ →
    MapClusterPt 0 atTop (fun k => (quadMap c)^[k] 0) →
    (∀ j p : ℕ, 0 < p → (quadMap c)^[j + p] 0 ≠ (quadMap c)^[j] 0) →
    c ∈ closure {u : ℂ | IsHyperbolicParam u}

/-- Non-recurrent case: `0` is not a cluster point of the critical orbit, and `1/4 ≤ ‖c‖`. -/
def H2 : Prop :=
  ∀ c : ℂ, c ∈ interior {u : ℂ | IsBounded (Set.range fun k => (quadMap u)^[k] 0)} →
    1 / 4 ≤ ‖c‖ →
    ¬ MapClusterPt 0 atTop (fun k => (quadMap c)^[k] 0) →
    c ∈ closure {u : ℂ | IsHyperbolicParam u}

lemma differentiable_quadMap (c : ℂ) : Differentiable ℂ (quadMap c) := by
  unfold quadMap
  fun_prop

lemma deriv_quadMap (c z : ℂ) : deriv (quadMap c) z = 2 * z := by
  have h : HasDerivAt (quadMap c) (2 * z) z := by
    unfold quadMap
    simpa using (hasDerivAt_pow 2 z).add_const c
  exact h.deriv

/-- The multiplier of `f^[n + 1]` at `0` vanishes, since `0` is the critical point. -/
lemma deriv_iterate_succ_zero (c : ℂ) (n : ℕ) : deriv (quadMap c)^[n + 1] 0 = 0 := by
  rw [Function.iterate_succ]
  rw [deriv_comp (x := (0 : ℂ))
    (((differentiable_quadMap c).iterate n) (quadMap c 0)) (differentiable_quadMap c 0)]
  simp [deriv_quadMap]

/-- A center: if the critical point is periodic, the parameter is hyperbolic. -/
lemma isHyperbolicParam_of_periodic {c : ℂ} {p : ℕ} (hp : 0 < p)
    (hper : (quadMap c)^[p] 0 = 0) : IsHyperbolicParam c := by
  right
  refine ⟨p, 0, ⟨hp, hper, ((differentiable_quadMap c).iterate p) 0, ?_⟩, 0, ?_⟩
  · obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
    rw [deriv_iterate_succ_zero]
    simp
  · have hk : ∀ k : ℕ, (quadMap c)^[0 + p * k] 0 = 0 := by
      intro k
      rw [zero_add, Function.iterate_mul]
      exact Function.iterate_fixed hper k
    simp only [hk]
    exact tendsto_const_nhds

/-- A recurrent, eventually periodic critical orbit passes through `0` periodically. -/
lemma exists_periodic_of_clusterPt {c : ℂ} {j p : ℕ} (hp : 0 < p)
    (hjp : (quadMap c)^[j + p] 0 = (quadMap c)^[j] 0)
    (hcl : MapClusterPt 0 atTop (fun k => (quadMap c)^[k] 0)) :
    (quadMap c)^[p] 0 = 0 := by
  set f := quadMap c with hf
  set x := f^[j] 0 with hx
  have hperx : Function.IsPeriodicPt f p x := by
    change f^[p] (f^[j] 0) = f^[j] 0
    rw [← Function.iterate_add_apply, add_comm]
    exact hjp
  set S : Set ℂ := (fun i => f^[i] x) '' Set.Iio p with hS
  have hSfin : S.Finite := (Set.finite_Iio p).image _
  have hev : ∀ᶠ k in atTop, f^[k] 0 ∈ S := by
    rw [eventually_atTop]
    refine ⟨j, fun k hk => ?_⟩
    refine ⟨(k - j) % p, Nat.mod_lt _ hp, ?_⟩
    change f^[(k - j) % p] x = f^[k] 0
    rw [hperx.iterate_mod_apply, hx, ← Function.iterate_add_apply, Nat.sub_add_cancel hk]
  have h0S : (0 : ℂ) ∈ S := by
    by_contra h0
    have hopen : Sᶜ ∈ 𝓝 (0 : ℂ) := hSfin.isClosed.isOpen_compl.mem_nhds h0
    have hfreq := (mapClusterPt_iff_frequently.mp hcl) _ hopen
    obtain ⟨k, hk1, hk2⟩ := (hfreq.and_eventually hev).exists
    exact hk1 hk2
  obtain ⟨i, -, hi⟩ := h0S
  rw [← hi, ← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hperx.eq]

/-- On the closed disk of radius `1/4 + ‖c‖`, the map `z ↦ z ^ 2 + c` stays in the disk. -/
lemma norm_iterate_le_of_small {c : ℂ} (hc : ‖c‖ < 1 / 4) (k : ℕ) :
    ‖(quadMap c)^[k] 0‖ ≤ 1 / 4 + ‖c‖ := by
  induction k with
  | zero => simp; positivity
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hn := norm_nonneg ((quadMap c)^[k] 0)
    have hcn := norm_nonneg c
    calc ‖quadMap c ((quadMap c)^[k] 0)‖ ≤ ‖(quadMap c)^[k] 0‖ ^ 2 + ‖c‖ := by
          unfold quadMap
          refine (norm_add_le _ _).trans ?_
          rw [norm_pow]
      _ ≤ (1 / 4 + ‖c‖) ^ 2 + ‖c‖ := by gcongr
      _ ≤ 1 / 4 + ‖c‖ := by nlinarith

lemma norm_quadMap_sub {c a b : ℂ} : ‖quadMap c a - quadMap c b‖ = ‖a + b‖ * ‖a - b‖ := by
  unfold quadMap
  rw [← norm_mul]
  congr 1
  ring

/-- Every parameter in the disk `‖c‖ < 1/4` is hyperbolic: the critical orbit converges to an
attracting fixed point. -/
lemma isHyperbolicParam_of_norm_lt {c : ℂ} (hc : ‖c‖ < 1 / 4) : IsHyperbolicParam c := by
  set r : ℝ := 1 / 4 + ‖c‖ with hr
  set u : ℕ → ℂ := fun k => (quadMap c)^[k] 0 with hu
  have hcn := norm_nonneg c
  have hbd : ∀ k, ‖u k‖ ≤ r := norm_iterate_le_of_small hc
  have hsucc : ∀ k, u (k + 1) = quadMap c (u k) := fun k =>
    Function.iterate_succ_apply' _ _ _
  have hstep : ∀ n, dist (u n) (u (n + 1)) ≤ ‖c‖ * (2 * r) ^ n := by
    intro n
    induction n with
    | zero =>
      simp [hu, dist_eq_norm, quadMap]
    | succ n ih =>
      rw [dist_eq_norm, hsucc n, hsucc (n + 1), norm_quadMap_sub, pow_succ]
      have h1 : ‖u n + u (n + 1)‖ ≤ 2 * r := by
        have := norm_add_le (u n) (u (n + 1))
        linarith [hbd n, hbd (n + 1)]
      rw [dist_eq_norm] at ih
      calc ‖u n + u (n + 1)‖ * ‖u n - u (n + 1)‖ ≤ (2 * r) * (‖c‖ * (2 * r) ^ n) := by
            gcongr
        _ = ‖c‖ * ((2 * r) ^ n * (2 * r)) := by ring
  have hr2 : 2 * r < 1 := by rw [hr]; linarith
  have hcauchy : CauchySeq u := cauchySeq_of_le_geometric (2 * r) ‖c‖ hr2 hstep
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hfix : quadMap c z = z := by
    have h1 : Tendsto (fun k => u (k + 1)) atTop (𝓝 z) := hz.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun k => u (k + 1)) atTop (𝓝 (quadMap c z)) := by
      simp only [hsucc]
      exact ((differentiable_quadMap c).continuous.tendsto z).comp hz
    exact tendsto_nhds_unique h2 h1
  have hzr : ‖z‖ ≤ r := le_of_tendsto (hz.norm) (Eventually.of_forall hbd)
  right
  refine ⟨1, z, ⟨one_pos, by simpa using hfix, ((differentiable_quadMap c).iterate 1) z, ?_⟩,
    0, ?_⟩
  · rw [Function.iterate_one, deriv_quadMap, norm_mul]
    norm_num
    linarith
  · simpa using hz

theorem main : H1 → H2 → OMA.R_wp_fatou_conjecture_R2.H2 := by
  intro h1 h2 c hc
  by_cases hsmall : ‖c‖ < 1 / 4
  · exact subset_closure (isHyperbolicParam_of_norm_lt hsmall)
  have hbig : 1 / 4 ≤ ‖c‖ := le_of_not_gt hsmall
  by_cases hcl : MapClusterPt 0 atTop (fun k => (quadMap c)^[k] 0)
  · by_cases hpre : ∀ j p : ℕ, 0 < p → (quadMap c)^[j + p] 0 ≠ (quadMap c)^[j] 0
    · exact h1 c hc hbig hcl hpre
    · push Not at hpre
      obtain ⟨j, p, hp, hjp⟩ := hpre
      exact subset_closure
        (isHyperbolicParam_of_periodic hp (exists_periodic_of_clusterPt hp hjp hcl))
  · exact h2 c hc hbig hcl

end OMA.R_wp_fatou_conjecture_R2_H2_R1
